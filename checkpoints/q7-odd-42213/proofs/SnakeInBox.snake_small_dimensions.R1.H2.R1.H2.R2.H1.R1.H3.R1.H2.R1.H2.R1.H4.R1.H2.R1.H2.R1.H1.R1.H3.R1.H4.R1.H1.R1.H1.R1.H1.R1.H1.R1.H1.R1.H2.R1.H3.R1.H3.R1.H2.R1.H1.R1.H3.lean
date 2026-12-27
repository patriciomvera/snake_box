import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2754804 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1638563) (lf 286725) (lf 286725)) (lf 3288702989) (lf 6376005711) (lf 16040714415)) (node (node (lf 9887797121270329483268) (lf 14227767363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 837768498751226002) (lf 52232641372183) (lf 2072701)) (node (node (lf 188423) (lf 16644923512) (lf 188423) (lf 188423)) (lf 106115557187765) (lf 123709890928845) (lf 3309863)) (node (lf 1368227) (lf 125908377182341) (lf 15906676933) (lf 3178861))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 53331750395921) (lf 811091)) (node (node (lf 1771031555610981269512) (lf 17046683715) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 4228276263) (lf 136903762043081) (lf 69827176546398)) (node (lf 1270046982634954770) (lf 8523341871) (lf 12913288357932668993614) (lf 3244349)) (node (lf 125906229469349) (lf 118211393151111) (lf 1892581) (lf 3309947))) (node (node (node (lf 13221798021) (lf 136350717116456) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 15101206673) (lf 1728691)) (node (node (lf 5570224147) (lf 14227955796) (lf 5570224147) (lf 5570224147)) (lf 4228358203) (lf 14967087323) (lf 3293443)) (node (lf 10805797015) (lf 292768064666468384) (lf 17114587351) (lf 3211591)) (node (lf 783718705347707014) (lf 876623) (lf 1007723) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 11879686313) (lf 51132995510293) (lf 16577781975)) (node (node (lf 3557007381) (lf 15772418144) (lf 3557007381) (lf 3557007381)) (lf 68723570860085) (lf 53332555767837) (lf 3195157)) (node (lf 53330676293661) (lf 811075) (lf 1013431976714764448) (lf 3162451)) (node (lf 483373) (lf 6241755205) (lf 139104127590605) (lf 15435874332)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 112161729912964) (lf 15033172035) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012692) (lf 51682885550102) (lf 68727664902204)) (node (node (lf 5838659591) (lf 17047576702) (lf 5838659591) (lf 5838659591)) (lf 139101174472885) (lf 1008927827197329612) (lf 3244331)) (node (lf 29140078370853) (lf 1630279) (lf 1892455) (lf 3309933))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 14027448521) (lf 2023669)) (node (node (lf 7674566190327676371080) (lf 15034024032) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4161159206) (lf 1117012018962530504) (lf 1148555360443678942)) (node (lf 14698111123) (lf 12953575599) (lf 15101321435) (lf 3211583)) (node (lf 8412490009117514285188) (lf 8486466154191170060422) (lf 1892521) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 5704933395) (lf 16712114357)) (node (node (lf 12013707411) (lf 139652204838996) (lf 12013707411) (lf 12013707411)) (lf 4228341787) (lf 16846151899) (lf 3211529)) (node (lf 12819112087) (lf 106115557171377) (lf 53332690051105) (lf 3162443)) (node (lf 26940786663433) (lf 1695949) (lf 2056427) (lf 286748))) (node (node (node (lf 2751537159) (lf 116561118134336) (lf 2751537159) (lf 2751537159)) (lf 106114751733905) (lf 50583239688212) (lf 2056315)) (node (node (lf 5704687637) (lf 126459138850916) (lf 5704687637) (lf 5704687637)) (lf 68723839311925) (lf 68725718556749) (lf 3244315)) (node (lf 53330676293649) (lf 1859779) (lf 1859683) (lf 3244381)) (node (lf 876591) (lf 6241755149) (lf 1957999) (lf 16912449564)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 16040730831) (lf 1958065)) (node (node (lf 9731956871) (lf 15435874371) (lf 9731956871) (lf 9731956871)) (lf 103916265447573) (lf 9076770979996205891734) (lf 1139548161054703836)) (node (lf 1543675913) (lf 1135012671898730668) (lf 69825498701915) (lf 3178801)) (node (lf 55528088969221) (lf 12027736546106338197510) (lf 61029808136231) (lf 3244399))) (node (node (node (lf 9463472261) (lf 13423149096) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 14027448465) (lf 2007219)) (node (node (lf 7674638256168252833928) (lf 1925320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115288703145) (lf 6376104027) (lf 1148553160883421374)) (node (lf 33537319477269) (lf 17114325167) (lf 140202833862863) (lf 3350935)) (node (lf 2751782919) (lf 14564270277) (lf 1876137) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 14430150867) (lf 16443547861)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 12685107355) (lf 53332555817045) (lf 3244301)) (node (lf 999903581619536014) (lf 869299194305118368) (lf 53332622934048) (lf 3293515)) (node (lf 26391030841352) (lf 1794255) (lf 59930162339885) (lf 12885426204))) (node (node (node (lf 9740061023700435124228) (lf 126456722931776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1466419) (lf 9003002018649834406084) (lf 8523833435)) (node (node (lf 83418980840616371454885892) (lf 138553766936676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538661785629) (lf 105180088500219139439820828) (lf 3326241)) (node (lf 15101075617) (lf 55531042021381) (lf 1876069) (lf 3162463)) (node (lf 1417379) (lf 15906513101) (lf 13503584176538450182190) (lf 12080021539)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992653) (lf 16040845519) (lf 130857723101360)) (node (node (lf 113811198713999) (lf 1597547) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424759956) (lf 119311441764553) (lf 1139544861982818492)) (node (lf 1476558856) (lf 4362592303) (lf 69825364451415) (lf 3309873)) (node (lf 88253503491431971867082756) (lf 127008023060679) (lf 56631426072614) (lf 3252619))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 123709085556881) (lf 2056419)) (node (node (lf 3422724115) (lf 117661971955796) (lf 3422724115) (lf 3422724115)) (lf 105565532881064) (lf 6376087635) (lf 3195139)) (node (lf 2213753419977885646860) (lf 35738356162593) (lf 14967070935) (lf 3260741)) (node (lf 6912598055) (lf 745549) (lf 1117019166727536808) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 12080472116) (lf 13355786375) (lf 13355786375)) (lf 106114751783057) (lf 14430134419) (lf 16712130791)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (lf 35738222026805) (lf 51133398294557) (lf 3211535)) (node (lf 4362346525) (lf 1597507) (lf 123709890961617) (lf 3244369)) (node (lf 12416524425) (lf 5436448837) (lf 16980484325) (lf 14227767324))) (node (node (node (lf 110512261111941) (lf 138551351017536) (lf 110512261111941) (lf 110512261111941)) (lf 483379) (lf 9003002017000365523092) (lf 16980599003)) (node (node (lf 116558232961156) (lf 136354877866086) (lf 116558232961156) (lf 116558232961156)) (lf 95507501207548606221221916) (lf 105181121531399715324264476) (lf 3309861)) (node (lf 319523) (lf 125908377215173) (lf 59380406698052) (lf 3293535)) (node (lf 1053944579064430754) (lf 15906611405) (lf 16040911055) (lf 548899))))) (node (node (node (node (node (lf 286727) (lf 14227767331) (lf 286727) (lf 286727)) (lf 7315267629) (lf 7449747535) (lf 140203773452495)) (node (node (lf 9887797121271134814221) (lf 14228676692) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1482805) (lf 51682885648454) (lf 68727732019293)) (node (node (lf 5838659591) (lf 16912449643) (lf 5838659591) (lf 5838659591)) (lf 139101174472891) (lf 139103322218709) (lf 3326247)) (node (lf 1466531) (lf 7822338331541218279556) (lf 15906676901) (lf 3195245))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 1513254010252525584) (lf 811059)) (node (node (lf 2951623176328392572936) (lf 17047249022) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228276247) (lf 123709622493385) (lf 69827176546366)) (node (lf 1270064574820999186) (lf 11732696719620923932718) (lf 12913288357382577635406) (lf 3277117)) (node (lf 125906229502117) (lf 127008023044231) (lf 15504023753) (lf 9663905808))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622121) (lf 1728595) (lf 9224480056518695862450)) (node (node (lf 3025491222364862709779) (lf 15772319828) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094124083) (lf 14832853203) (lf 3326211)) (node (lf 10805797007) (lf 35738289045536) (lf 17114587343) (lf 3227975)) (node (lf 1384489) (lf 745539) (lf 1941739) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 50583239802948) (lf 1144050661371723990)) (node (node (lf 5704491029) (lf 136354475212896) (lf 5704491029) (lf 5704491029)) (lf 68723570860061) (lf 68725987057741) (lf 3227925)) (node (lf 4362346513) (lf 1614019) (lf 1013431976714698912) (lf 3277139)) (node (lf 876589) (lf 7315497029) (lf 139104127590573) (lf 876572)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 4058707078566841466894) (lf 1958125)) (node (node (lf 1215997189231337478) (lf 15033983072) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 29140413874196) (lf 9076798002144061571270) (lf 68727664771132)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (lf 139101174472877) (lf 1135030266232520908) (lf 3260715)) (node (lf 55528357437477) (lf 56630687948871) (lf 61029808365639) (lf 3342701))) (node (node (node (lf 4630683653) (lf 105564391079976) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 114912858284177) (lf 2056437)) (node (node (lf 7674638247921714299016) (lf 15302459492) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4161159190) (lf 1117015867454570696) (lf 1148555360443678910)) (node (lf 14698373275) (lf 140200686117039) (lf 123710025162959) (lf 3244351)) (node (lf 1368103) (lf 8486466157489704943750) (lf 15503794345) (lf 98965710602256))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 35737416605713) (lf 6107619411) (lf 16980549861)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 8254906427) (lf 14698569883) (lf 3326217)) (node (lf 12819112079) (lf 106115557171361) (lf 53332555735073) (lf 3195211)) (node (lf 26940786647049) (lf 1679555) (lf 1941613) (lf 1335324))) (node (node (node (lf 1140924421) (lf 117660629778496) (lf 1140924421) (lf 1140924421)) (lf 12953460905) (lf 121510599237843) (lf 8523849851)) (node (node (lf 29139004465157) (lf 15301697636) (lf 29139004465157) (lf 29139004465157)) (lf 35738221912093) (lf 51132995575837) (lf 3277083)) (node (lf 10625756967207516209168) (lf 1613893) (lf 6913040483) (lf 3277149)) (node (lf 876603) (lf 3984911095072614285324) (lf 69826438291535) (lf 17046683676)))) (node (node (node (node (lf 1597575) (lf 15435874339) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 14966972615) (lf 1941713)) (node (node (lf 113809185431687) (lf 15436636262) (lf 113809185431687) (lf 113809185431687)) (lf 103915996881045) (lf 9076798002144061472918) (lf 1139548161054703804)) (node (lf 2214780937) (lf 1564735) (lf 53332690001999) (lf 3211569)) (node (lf 55528894341157) (lf 12027736550504384708614) (lf 60480052543558) (lf 3285391))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 123709085556937) (lf 2056439)) (node (node (lf 1204243) (lf 16644636792) (lf 1204243) (lf 1204243)) (lf 136902151184565) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 51129505521685) (lf 1581121) (lf 15101321423) (lf 3178821)) (node (lf 6912548903) (lf 7969930299079227113608) (lf 2040009) (lf 13422952464))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 11215908654132681342992) (lf 14698586323) (lf 16443547829)) (node (node (lf 1946329107) (lf 15772336214) (lf 1946329107) (lf 1946329107)) (lf 12819325083) (lf 68725987057755) (lf 3260685)) (node (lf 999903581216882830) (lf 869299194305052832) (lf 53332622835744) (lf 3342667)) (node (lf 26391030824968) (lf 1794243) (lf 13429788191944845590572) (lf 548892))) (node (node (node (lf 110510650499207) (lf 12885778496) (lf 110510650499207) (lf 110510650499207)) (lf 434227) (lf 8117540287063797563540) (lf 8523833403)) (node (node (lf 117110136283283) (lf 139653278580836) (lf 117110136283283) (lf 117110136283283)) (lf 68723570810925) (lf 105181121531399715726983196) (lf 3178789)) (node (lf 123708011454609) (lf 11953868503918561476612) (lf 59930162520133) (lf 3211615)) (node (lf 1532077) (lf 14832738501) (lf 13503516619794991923246) (lf 12080930868)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 13892968591) (lf 16644595832) (lf 13892968591) (lf 13892968591)) (lf 9002839869819446395028) (lf 136903762043093) (lf 2089087)) (node (lf 2147663880) (lf 8523358271) (lf 69825364418639) (lf 3326257)) (node (lf 88255274378863047984037892) (lf 118210990497927) (lf 60480052314150) (lf 3187075))) (node (node (node (lf 13221601413) (lf 126455112319016) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 15101206729) (lf 2056403)) (node (node (lf 5570207763) (lf 123159530176596) (lf 5570207763) (lf 5570207763)) (lf 136351858458792) (lf 8255168603) (lf 3227907)) (node (lf 3394345040695296950284) (lf 35738221944865) (lf 17114587355) (lf 3293509)) (node (lf 6912532487) (lf 876621) (lf 893035) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 12953460911) (lf 14698569875) (lf 16712130775)) (node (node (lf 46731190509587) (lf 125359358771296) (lf 46731190509587) (lf 46731190509587)) (lf 35738222026781) (lf 68725718605853) (lf 3244303)) (node (lf 6509830173) (lf 565315) (lf 123709890896033) (lf 3260753)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 16980484301) (lf 14362001436))) (node (node (node (lf 110512261177481) (lf 139650862661696) (lf 110512261177481) (lf 110512261177481)) (lf 417811) (lf 9003002018649834291348) (lf 16980598971)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 95509714830349899919622172) (lf 123709890978005) (lf 3326245)) (node (lf 417827) (lf 117111478853765) (lf 59380406698020) (lf 3318163)) (node (lf 1417261) (lf 14832738445) (lf 16040911023) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228414548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 6375989319) (lf 140203773452463)) (node (node (lf 9887797121271134789636) (lf 14362001475) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 33538661720085) (lf 51682885648406) (lf 68726792364093)) (node (node (lf 712727) (lf 16913358972) (lf 712727) (lf 712727)) (lf 139100906021045) (lf 139103322218701) (lf 3162411)) (node (lf 1859747) (lf 8412634141899923931268) (lf 15369543845) (lf 3244397))) (node (node (node (lf 1409392645) (lf 17046683683) (lf 1409392645) (lf 1409392645)) (lf 3288719375) (lf 1513262256791076880) (lf 679987)) (node (node (lf 2951695233922430500872) (lf 14228717652) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3422871575) (lf 136904298930389) (lf 69827176415294)) (node (lf 1270064576834273307) (lf 12953575611) (lf 123710025195735) (lf 3309885)) (node (lf 125906229436549) (lf 7896134315035445444742) (lf 2040039) (lf 9663963152))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 5839167571) (lf 16980582645)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (lf 8254890043) (lf 16846135515) (lf 3350935)) (node (lf 12819112091) (lf 35738154827808) (lf 1843297) (lf 3293511)) (node (lf 26940786663461) (lf 876635) (lf 1958123) (lf 138548129792016))) (node (node (node (lf 1140924423) (lf 13087801408) (lf 1140924423) (lf 1140924423)) (lf 12953460909) (lf 50583239802900) (lf 2039929)) (node (node (lf 3556941829) (lf 138553498501216) (lf 3556941829) (lf 3556941829)) (lf 35738221977645) (lf 53332555702301) (lf 3277077)) (node (lf 6509830161) (lf 1630403) (lf 1013431976446263456) (lf 3342675)) (node (lf 385059) (lf 5167947789) (lf 130307497500845) (lf 1925148)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 14027448519) (lf 16040960209)) (node (node (lf 1216014781417381894) (lf 15301640259) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 32988905898004) (lf 8191327264458147414166) (lf 68726725247036)) (node (node (lf 14429642887) (lf 139654620758136) (lf 14429642887) (lf 14429642887)) (lf 139100905971885) (lf 1826911) (lf 3309867)) (node (lf 29139809902597) (lf 56630687883271) (lf 61029808365607) (lf 3162479))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 15101206735) (lf 2007267)) (node (node (lf 7674638256168252850316) (lf 15436677222) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3355754518) (lf 1117015867454554312) (lf 1148555360443547838)) (node (lf 119859250946194) (lf 17114341567) (lf 140202833862871) (lf 3277119)) (node (lf 3154452519) (lf 119310502125765) (lf 2040037) (lf 105562780467216))) (node (node (node (lf 1543626759) (lf 13423247412) (lf 1543626759) (lf 1543626759)) (lf 35737416572945) (lf 5839151123) (lf 16980549845)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 3178765)) (node (lf 14966595727) (lf 7121298999747529801888) (lf 53332622934096) (lf 3244363)) (node (lf 26391030841380) (lf 1794253) (lf 68726792429645) (lf 11274616860))) (node (node (node (lf 2751537157) (lf 123158187999296) (lf 2751537157) (lf 2751537157)) (lf 12953460881) (lf 121510599237781) (lf 8389615707)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311917) (lf 68725718556701) (lf 3293467)) (node (lf 12953329809) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3293533)) (node (lf 10994736881380318609442) (lf 14027432133) (lf 69826438291503) (lf 11274616867)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 16040714439) (lf 1941681)) (node (node (lf 11745239183) (lf 876611) (lf 11745239183) (lf 11745239183)) (lf 6936804533563976614036) (lf 9076798001593970114710) (lf 1139548161054572732)) (node (lf 2214764553) (lf 4362592315) (lf 69825498701911) (lf 3244337)) (node (lf 55528357404677) (lf 118211393167559) (lf 60480052543526) (lf 3309935))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 114912724066449) (lf 2023635)) (node (node (lf 1543675923) (lf 16913072252) (lf 1543675923) (lf 1543675923)) (lf 136901614280873) (lf 8255152219) (lf 3162371)) (node (lf 33537050976269) (lf 35738356260913) (lf 17114603743) (lf 3195205)) (node (lf 56627600613383) (lf 647245) (lf 2039977) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 14295916691) (lf 16443416757)) (node (node (lf 3556941843) (lf 136353804124246) (lf 3556941843) (lf 3556941843)) (lf 9224227824150620029082) (lf 53332555816989) (lf 3326221)) (node (lf 1318945) (lf 869299194036617376) (lf 53332488618016) (lf 3178833)) (node (lf 12416524453) (lf 1053962173398220994) (lf 13429720636300764741676) (lf 1597468))) (node (node (node (lf 110512261111943) (lf 15772155968) (lf 110512261111943) (lf 110512261111943)) (lf 3959857203) (lf 9003002018649834406036) (lf 114248139091603012690067514)) (node (node (lf 117110136283269) (lf 15435915366) (lf 117110136283269) (lf 117110136283269)) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3227941)) (node (lf 1335331) (lf 11953940561512599404548) (lf 59930162520101) (lf 3244383)) (node (lf 1532079) (lf 15906480325) (lf 13503584176538449985582) (lf 12885426211)))) (node (node (node (node (lf 872488965) (lf 1925283) (lf 872488965) (lf 872488965)) (lf 8707709976289488437388) (lf 1712209) (lf 1007699)) (node (node (lf 44533509398541) (lf 16912449603) (lf 44533509398541) (lf 44533509398541)) (lf 9002857884217955877012) (lf 123709622509769) (lf 69827243532351)) (node (lf 2147647496) (lf 69823350956079) (lf 12913153249393756520526) (lf 3178813)) (node (lf 88255274414894044026257412) (lf 127007083520135) (lf 495452590436827174) (lf 3195259))) (node (node (node (lf 11074183301) (lf 11275165736) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 123709085524113) (lf 2056371)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 136352328261800) (lf 6376087579) (lf 3252619)) (node (lf 3394471143134332141580) (lf 35738289143856) (lf 140202699579599) (lf 3342661)) (node (lf 88859811084653856798556166) (lf 647235) (lf 909419) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 1744981) (lf 17114783975)) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311931) (lf 53332555767885) (lf 3326223)) (node (lf 35736342732817) (lf 581699) (lf 1013431976714764496) (lf 3293521)) (node (lf 385069) (lf 7315529805) (lf 16980484269) (lf 15033171996))) (node (node (node (lf 756683911430455428) (lf 1638467) (lf 756683911430455428) (lf 756683911430455428)) (lf 12550840499) (lf 1761367) (lf 17114816731)) (node (node (lf 188435) (lf 139653412798566) (lf 188435) (lf 188435)) (lf 95509714816837451367415836) (lf 139103322218715) (lf 3211559)) (node (lf 811043) (lf 125908377247941) (lf 55531914428452) (lf 3342687)) (node (lf 3288703013) (lf 1695823) (lf 17114718415) (lf 1597603))))) (node (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 7449731143) (lf 140203773255855)) (node (node (lf 112709673787525) (lf 14362894422) (lf 112709673787525) (lf 112709673787525)) (lf 32988906012708) (lf 47834259308566) (lf 68727664902236)) (node (node (lf 5838659603) (lf 17046683755) (lf 5838659603) (lf 5838659603)) (lf 106115557138605) (lf 139103053717709) (lf 3195179)) (node (lf 1351717) (lf 8412670172895966150788) (lf 9003074083391570215076) (lf 3260781))) (node (node (node (lf 2483134469) (lf 17046986878) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 123709085573321) (lf 67076786634802)) (node (node (lf 6493974569610265067656) (lf 14362935382) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228177943) (lf 1008925627905638600) (lf 69826371108926)) (node (lf 1270064576834265106) (lf 140200686117051) (lf 140202833862875) (lf 3326269)) (node (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 1892553) (lf 10939924496))) (node (node (node (lf 1543577607) (lf 105565196386356) (lf 1543577607) (lf 1543577607)) (lf 35737416605737) (lf 6107603027) (lf 16712114389)) (node (node (lf 10403094675) (lf 138552693194836) (lf 10403094675) (lf 10403094675)) (lf 4228341811) (lf 14832853147) (lf 3178761)) (node (lf 10805764239) (lf 106115691389105) (lf 53332690051153) (lf 3342663)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 1925347) (lf 139647641436176))) (node (node (node (lf 22541129293831) (lf 13423345728) (lf 22541129293831) (lf 22541129293831)) (lf 11879686289) (lf 46734747664404) (lf 1121531563521802424)) (node (node (lf 5704425477) (lf 139653010145376) (lf 5704425477) (lf 5704425477)) (lf 35738221977629) (lf 68725987057693) (lf 3195163)) (node (lf 6510092321) (lf 1728707) (lf 1013430876934635680) (lf 3178845)) (node (lf 483375) (lf 7315628109) (lf 9298226494919463764140) (lf 16643981340)))) (node (node (node (node (lf 1204359) (lf 15301640227) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 14966989007) (lf 16040960177)) (node (node (lf 1216014783430647814) (lf 15302418532) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103915996995749) (lf 9076798002144061571222) (lf 139104127525053)) (node (node (lf 2214780949) (lf 139654889193596) (lf 2214780949) (lf 2214780949)) (lf 864795044787683500) (lf 53332690034775) (lf 3326251)) (node (lf 55528894308389) (lf 12027664488512300269574) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 2508919334607006007301) (lf 13087604776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 4228243471) (lf 123709085573265) (lf 2007251)) (node (node (lf 7674638256168252850312) (lf 1638507) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4161060886) (lf 1794139) (lf 1148555359906676926)) (node (lf 33537319477275) (lf 17114325179) (lf 15101321431) (lf 3309887)) (node (lf 56628003282983) (lf 13490512069) (lf 1876169) (lf 9664225296))) (node (node (node (lf 2617368583) (lf 116560312827956) (lf 2617368583) (lf 2617368583)) (lf 11215908654132681343016) (lf 102157552558725185994768402) (lf 16980549813)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819341499) (lf 1810525) (lf 3195149)) (node (lf 999887088542466190) (lf 869299194305118384) (lf 436900847076114464) (lf 3260747)) (node (lf 22542538801160) (lf 1695939) (lf 68726792429613) (lf 12080021532))) (node (node (node (lf 2751602697) (lf 125357211287616) (lf 2751602697) (lf 2751602697)) (lf 7084346957107568115856) (lf 121510330671253) (lf 8389615675)) (node (node (lf 46732801122309) (lf 136354743648356) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311901) (lf 68725718491165) (lf 3326235)) (node (lf 15100813457) (lf 46734412128261) (lf 8634112179769926238370) (lf 3342685)) (node (lf 1433773) (lf 14832771277) (lf 13503584176538450182222) (lf 11275624488)))) (node (node (node (node (lf 1597587) (lf 876579) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 13893165199) (lf 15906513073)) (node (node (lf 13892722831) (lf 1925187) (lf 13892722831) (lf 13892722831)) (lf 9002857885867424759972) (lf 123709622509781) (lf 1139548160517701820)) (node (lf 2147663892) (lf 69823350956091) (lf 69825498701903) (lf 3260721)) (node (lf 55528894275589) (lf 113812943986823) (lf 495452590436827174) (lf 3342703))) (node (node (node (lf 10000375941) (lf 123156577386536) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 15101206733) (lf 2023603)) (node (node (lf 1812111379) (lf 17047289982) (lf 1812111379) (lf 1812111379)) (lf 136902151184553) (lf 6241869851) (lf 3187075)) (node (lf 51129237020685) (lf 35738356260897) (lf 140202699612375) (lf 3227973)) (node (lf 3154436103) (lf 630851) (lf 1646761) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 126455917625396) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 14698602707) (lf 17114800375)) (node (node (lf 5704425491) (lf 138552827412566) (lf 5704425491) (lf 5704425491)) (lf 1548349) (lf 68725718605909) (lf 3162383)) (node (lf 2214830097) (lf 869298094524989600) (lf 123710025212121) (lf 3211601)) (node (lf 12416589993) (lf 1679437) (lf 13429788191944845393964) (lf 1638428))) (node (node (node (lf 110510650499205) (lf 136352327729216) (lf 110510650499205) (lf 110510650499205)) (lf 3557187603) (lf 9002984002601856041108) (lf 17114833147)) (node (node (lf 98966046916740) (lf 15772467302) (lf 98966046916740) (lf 98966046916740)) (lf 68723570745373) (lf 105181121517887267174711324) (lf 3260709)) (node (lf 303139) (lf 117111747322053) (lf 59930162274341) (lf 3277151)) (node (lf 1532067) (lf 13758931085) (lf 17114718439) (lf 12886237248)))) (node (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 53331750412305) (lf 1007667)) (node (node (lf 44533509398537) (lf 16913031292) (lf 44533509398537) (lf 44533509398537)) (lf 9002857885867424645268) (lf 136904298930391) (lf 69826438225983)) (node (lf 50029725442067) (lf 8523341883) (lf 12913288357932669026382) (lf 3195197)) (node (lf 99517413531813) (lf 127008023109831) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 13221666949) (lf 15771959336) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 14027399313) (lf 1859763)) (node (node (lf 3422740499) (lf 126458065109076) (lf 3422740499) (lf 3422740499)) (lf 1531963) (lf 4501428942933745877018) (lf 3260675)) (node (lf 3394471143134332092428) (lf 35738289143840) (lf 14967038159) (lf 3162439)) (node (lf 96218610196615) (lf 745551) (lf 876643) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 106114751766697) (lf 51132995624981) (lf 17114783959)) (node (node (lf 1946329093) (lf 15033262176) (lf 1946329093) (lf 1946329093)) (lf 33539064504349) (lf 68725987057749) (lf 3178773)) (node (lf 53328528777233) (lf 680003) (lf 8302034753247350751392) (lf 3342673)) (node (lf 368675) (lf 5436448781) (lf 15906480301) (lf 15301640220))) (node (node (node (lf 1155085) (lf 1638595) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 52232641470535) (lf 17114816699)) (node (node (lf 5838659603) (lf 16643981419) (lf 5838659603) (lf 5838659603)) (lf 95509714830349899516968988) (lf 139103053766869) (lf 3227943)) (node (lf 1351843) (lf 117111747289221) (lf 59380406452260) (lf 3342691)) (node (lf 4094042157) (lf 5436465223) (lf 17114718383) (lf 1638435))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120a33ac5c10ce9 0x45a488c38b0a26 0x18c414f491381d2 0x19ac3524295852a) (w 0x245e2228484922b 0x2466343861d08c5 0xc9e193832b03f1 0xe1a48dc61d0d49)) (q (w 0x1a5a48ec6530caa 0xa2234bc6990c56 0x247e139869981d2 0x248632f853d0915) (w 0x248e2cc86230559 0x2496034806d0009 0x7b419081ad0551 0x1af437987090336))) (q (q (w 0x1435a86bb0d6e 0x24a60828116924f 0xf5404480930155 0x18d431d86a88127) (w 0x176401f83849257 0x19e4348847108ea 0xaaa496c4530c9a 0x24c6352892f8c3e)) (q (w 0x11ca499c6250909 0x11d2239c47b0c5e 0x11ee32686910c76 0x1a4249ac2730555) (w 0x119249bc64d0cee 0x197c2474939888a 0x123431a84929277 0x24f62958395091b)))) (q (q (q (w 0x3d449fc37b08ed 0x250e07082889283 0x193c485494585ce 0x5c443c49478c92) (w 0xca40fc494991ca 0x15ac2c9494b864a 0x253e33b8694929b 0x2546471817110ed)) (q (w 0x24da4a9c5b3116d 0x211442188390bb2 0x1e7c3a549559066 0x1dac3c9878692af) (w 0x256621d855c8f0f 0xc244adc64f129d 0x257e19881f892bb 0x1ab24b0c5411275))) (q (q (w 0xe642484963865a 0x259e322866692cb 0x1a824b4c52f091d 0xddc238496b8c3a) (w 0x25be33b869292db 0x197c2a0839b0925 0x25c61cd848c8927 0x1b9a4b9c31b0d49)) (q (w 0x97c0fc46e78f3e 0x8bc11582a884bf 0x8be1bb84728457 0xa2a4bac26b06ad) (w 0x176434b497784e6 0x18c431e869292f3 0x191432688c48c63 0x193c326884e92f7))))) (q (q (q (q (w 0x1c343bd875092fb 0x7e24bfc1ed078e 0xc0c18585c50bfe 0x260e32d86669303) (w 0xa624c2c8b3114e 0xd3a4c3c0f304fe 0xe6c00c498984d6 0x263632686949317)) (q (w 0x263e32783090d29 0x1c3e0f686c50e1d 0xc240cf8327069d 0x264e311857c9323) (w 0x7e24cac67b03f1 0x226c00c49978416 0x176c34b489b903e 0x262e1b2898a9333))) (q (q (w 0x1a924cdc5cb0d2d 0x19e4266499d8ce2 0x2686282855c933f 0x7b24d1c62508cd) (w 0x140c4a7470d8e1a 0x14d42b249a58c9a 0x26a61738288934f 0xbd434549ab84e6)) (q (w 0x150445b49ad89ce 0x26c60c7828c935f 0x190a4d9c2730511 0x133c34549b5898a) (w 0x26e6335868a936f 0xaa24ddc31b0685 0xba44dc49bd8636 0x270630f868a937f)))) (q (q (q (w 0xaa24e1c6250511 0x145424149c58626 0xf1c4ab878e938f 0x25ca4e5c5f31393) (w 0xb9c1a249cd8c3e 0x274633b86a8939f 0x1c244e9c7990d75 0xc340fc49d5800a)) (q (w 0x274c3a649d7860a 0xa1a4e9c3c7000a 0x1e643a649d984e6 0x277630d857a93b7) (w 0x15f24efc2730551 0x1b1436149e1831e 0x1b1613f80ce8d87 0x278e23186210af1))) (q (q (w 0x4824f2c18f0399 0x277a05bc465016e 0x188423341218636 0x27a633c864293cf) (w 0x1a2a4f5c61f0551 0x150435449ed85d2 0x27c60b3855093df 0x12224f9c67f03f1)) (q (w 0x123a4fac515020a 0x38c3e749f78a72 0x27ee20e855493f3 0x124fec66b0d0d) (w 0x11924ffc6bd0d76 0x6040e04a018c4a 0x2806500828a8383 0x280e11d823506a5)))))) (q (q (q (q (q (w 0xaba502c06f0235 0x1c3c3cb4a0781f6 0x282e07d81169413 0x1a8a506c3e30d0d) (w 0x3a44bb4a0f8626 0x284e1b888aa9423 0xa224eac9d503d9 0x27b417480e90c3e)) (q (w 0x1c2638481ec93db 0x1a1a50ac6230551 0x1a1a50bc4650c3a 0x186c2bc4a198c3e) (w 0x28760aa811c9437 0x7e23a6c74d078d 0x18743454a1f8602 0x1faa511c4631443))) (q (q (w 0x268c1454a2582b6 0x28a607187d6944f 0xa2a109c2130531 0x3a44fc4a2b81d2) (w 0x28b60b3855293f3 0x2492517c2710539 0x11a235dc6bd0d76 0x56c3e846bd81c6)) (q (w 0x187c352492582ce 0x12519c9bd1463 0x1fa235ac6b70d6a 0x138423246b782b6) (w 0x28de0828486946b 0x154251cc4e10aa1 0x111451b4a3b82b6 0x27ce2e489f2947b)))) (q (q (q (w 0x28fe3e880e308c9 0x1eda520c50d0aa1 0x40408d4a4380de 0x291e0b6834c948b) (w 0x3ec524c0d1022d 0x293633b86aa9497 0x2822527c313055d 0x1a9411885f3062e)) (q (w 0x9cc1564a098d42 0xfcc27f83d494a3 0x126c228847708ea 0x294e3228365074a) (w 0x295624386250559 0x47252bc5150aa1 0x27041444a5981ca 0x29760828a5494b7))) (q (q (w 0x1f7a4b0c0fb12c1 0x145442249b19362 0x139c3e74a5f906a 0x298e19786b294c3) (w 0x53a532c2710535 0x3442324a67818e 0x29ae26f868a94d3 0xd12536c451091d)) (q (w 0x255c3b94a6f849a 0x29c62918957878e 0x287a531c67f14c5 0x1bc3dc4a1f860e) (w 0x133c0aa856294e7 0x29de0c3828c94eb 0x11ca53cc52f0abd 0x114423b4a7b86d6))))) (q (q (q (q (w 0xbbc0ac834494fb 0x2a06276868a94ff 0xa2c541c6230af5 0x2a1e2768938950b) (w 0x164a544c48b10a1 0x287a545c4870c42 0x2a361aa835104b2 0xa5a543c0e3150d)) (q (w 0x18cc31b86930b06 0x260a2c1c6490cce 0x82c14b4983893e 0x2a3e10886930c7a) (w 0x2ba548c25b06a9 0x13b42324a93812a 0x127421d83b2952b 0x191c2528666952f))) (q (q (w 0x260e32489829533 0x122a54dc52b0915 0x1eca54ec4570a4a 0x241450f4a9f80de) (w 0x34414c4aa18612 0x2a9629a86ac9547 0x1cd2553c26506ad 0x2aa63ab87358f3e)) (q (w 0xa5a540c66b1501 0x7ce0f9827d0352 0x25fa555c1870529 0x1662556c5eb0bda) (w 0xc1c5534aaf8c42 0x2ac62198566954f 0x172c3494ab38a0a 0xd5c132894a956b)))) (q (q (q (w 0x10b42b24ab786a2 0x2aee29785649573 0x2af6216852b0ac9 0x167a55fc5b31149) (w 0x8d41aa4ac18712 0x8d61838a1f1296 0xd441ab82631295 0x96404a823e9587)) (q (w 0xc1c50f82351296 0x2abc24342359586 0x5cc13180ae955f 0x29b624b8a6c958b) (w 0x1a4a555c0d11555 0x8dc4cb4ac78bb2 0xa6414f827d132f 0xc9c548429f86ae))) (q (q (w 0x2b262fb86a89523 0x2ba361c6c30009 0x69414d4acb8122 0x15ac2ca4acd8ca6) (w 0x84e109829a959f 0x161a568c52d1275 0x15ac2cc4ad38bb2 0x2b5e04b841a95ab)) (q (w 0x6a256cc9f30d55 0x2b6e14d847706f2 0x2b760b8894b06a9 0x27ca56fc50308e9) (w 0xc0c0fc42398472 0x19ac3514ae18616 0x1ab42ff89f295c7 0xbbc3f04ae58d62))))))) (q (q (q (q (q (q (w 0x1f5a574c8fb15cf 0x1ab2575c8b505de 0x276c39b4aed8626 0x2b924edc375078e) (w 0x19742fb8a6312be 0x298e31c858692bf 0xcbc3564aef8d22 0x1a4a578c9f303f2)) (q (w 0xa6414f863d0b86 0x1ac214fc30906a2 0x6a2357c6af0c66 0xe60bf8039042a) (w 0x1822140c1830501 0xd941d546098b8a 0xe9e1b283a68757 0xe921b4c3690add))) (q (q (w 0xd8c1c343a586ca 0x15be1b1891c870f 0xe121c1c3630705 0x127449e438586c6) (w 0xea61b283a88d63 0x6a22f3c5c30bcd 0x5fc0d341a982fe 0x24760bf8996834f)) (q (w 0x17522ebc5bb0bad 0x16ec2e945d58b76 0x6f60bc81bc8ba7 0xdd2227c35f089d) (w 0xd741c7437586b6 0xe4e1ae8392871f 0x6621c8c35d0721 0x16f42fa419982ee)))) (q (q (q (w 0xdce1ad83728beb 0x17c22f7c5bd0bdd 0x16f42f945f18b7a 0x15b62df856c8be7) (w 0x6720cdc1770335 0x434249419d82ee 0x24f63258aee8927 0x7ca4cbc30d151d)) (q (w 0x5b456141f383ee 0x24b61e9892c951f 0x8d2556c5bd1559 0x5fc4c8423582da) (w 0x24e00980929323 0x12493c177124d 0x1ae400246c18d82 0x1635f80048d73))) (q (q (w 0x7b235fc70503d9 0x1c2c0f647058e0e 0x1c1e3a483c683db 0xf1a385c74b078d) (w 0x1d441e347498e9e 0xf1e3a983c68e97 0x113a3a7c763089d 0x1d8422747518eca)) (q (w 0x15b63bf856c889f 0x19d23a9c79d0ce9 0x1e6c36b46758f42 0x1cfe3cd873e8daf) (w 0x1e323b0c79b0ee1 0x1e6c35f47638f36 0x1c1e3cd87068d7f 0x1b3a227c79b089d))))) (q (q (q (q (w 0x1e7c37046cf8f3e 0x1c7e3cf871e8dc3 0x1ae23b2c79f0f05 0x1e7c38246b98f3e) (w 0x1c2e3cf870a8e0b 0x1b8a3a9c79f0ea5 0x1e6437a46e38f32 0x1bfe3cc86fe8deb)) (q (w 0x1d0a39bc7990e6d 0x1e4c37b47438f32 0x1ce63c987388def 0x1c5a369c7930da5) (w 0x1e4c3ad47178f26 0x163c980048eb7 0x1d220f6c79303d9 0x1dec37647498f26))) (q (q (w 0x1cee3bd873a8ddb 0x1d723a2c77b0e89 0x1dec3b6475d8ef6 0x1dc63bd87788edb) (w 0x1d2a360c77b0d81 0x1cc436e474b8ef6 0x1bee39886fa8dbb 0x1c0a377c7310ddd)) (q (w 0x1cc436547038e62 0x1c9e39887268d97 0x1bc236ac7310da9 0x1cc438d46f18e62) (w 0xf3e1e780188e37 0x621b3c3670031 0x226400c436386c6 0xd661ac80188e63)))) (q (q (q (w 0x621b2c3650031 0xf4c00c43cb8796 0x1de6417801887a7 0x623bdc88f0031) (w 0x220c00c477f90fe 0x1e3643280188f07 0x623c9c89f0031 0x221c00c47999146)) (q (w 0x1e7644980188f37 0x623cfc88b0031 0x1ec400c47a19096 0x663ea80188f63) (w 0xf5200bc01707a9 0x341ea47d58ffa 0x4e00983d4801b 0xda21eac81d0fa9))) (q (q (w 0x206c3984369830a 0xd663fd83588e63 0x1de22b6c17d0ad9 0x20443bd47798fde) (w 0x1dfe400877e8ef7 0x1e323c1c8050f05 0x208c3c9478d8fee 0x1e6641387988f27)) (q (w 0x1e723cdc8090f35 0x20343cf479d902a 0x1e863f987a08f3f 0x623d3c7a70f61) (w 0x193c4cb40198f96 0x1f561e6892c8f63 0x24a3fec2b11321 0x63c5424093800e)))))) (q (q (q (q (q (w 0x4c0068366903b 0x115449585fd105f 0x21960c7857e9097 0x21fe0c78993050d) (w 0x176c4258531105d 0x11ec22a84530b86 0x20be326850308ea 0x11cc22a837b06cd)) (q (w 0x212e326850308ea 0x220e17382e90fd1 0x221e13b827513a9 0x222e1468289031a) (w 0xa6c10980350351 0x4c00b889a911f 0x1a52449c901001a 0xf8c4bf48998436))) (q (q (w 0x15ec2be85bb0406 0xba417787ce913f 0x2406216855c9147 0x83411c492d8a62) (w 0xd541a886ad0d5e 0x8e632f8541065a 0x1a8a4c8c36b08f1 0x9c415549938bd2)) (q (w 0x2a1624c8476932f 0x9f4561c03d052d 0x1ccc1b941f383e6 0x15ec30d868695df) (w 0x112422389d295e7 0x2bde54182aa95eb 0x47235ec4e10d79 0x1a457a4af981c6)))) (q (q (q (w 0x2bf6286849495f7 0x1a5c34a82111329 0x191c24d86668423 0x19dc35649958cb6) (w 0xf410b81a895ff 0x1a5431e82970532 0x7cc14c4b018d2e 0x9640fc41f384fa)) (q (w 0x18c058425984c6 0x70c0c3803903a6 0x2c0e07e89fe84c7 0x1c32582c1b30b29) (w 0xa9c18f81cd0316 0x14444ce4b078642 0x7441538118933b 0x2c2e05e81229613))) (q (q (w 0x2c3608c81c9055d 0x2b3a587c0df0239 0xa9c0e84b118366 0x3f44e94b138236) (w 0x2c5e3348694962b 0x73258cc27913a9 0x275258dc17902ee 0x62c0c881b101ae)) (q (w 0x2c260e981d11612 0x116622c810b019d 0x2c1a58ec16d0f75 0x1b403480fd0d82) (w 0x2bea583cb13022e 0x38c08e846500da 0x43c1554afb89c2 0xa72590c465163f))))) (q (q (q (q (w 0x265e068810f132e 0x1192591c3e308d1 0xb3409184d1088e 0x1c3437582ff0ce6) (w 0xa9436080050e4a 0x6b44cb811901fa 0x61c0c581910362 0x1a0414181d303a2)) (q (w 0x1b0a4cbc15b0c9e 0x39c06b8b258202 0x45a593c11d0236 0x1b0a594c0fd01ae) (w 0x2c9c595c06d00d2 0x3f41554b279652 0x6b438786c304f2 0x7440c8818b0362))) (q (q (w 0x9ec1554b2d83a6 0x2cb2598c0fd165f 0x1c22595cb311656 0x5545054b2d835a) (w 0x2cce28885509417 0x150457f4b3589a2 0x197c57f4b378cbe 0x2cee26785509673)) (q (w 0xaaa59ec5371125 0x2aac2be4b3f8c4a 0xd6c1b0888d08ce 0x19ec34a4aab86be) (w 0xbf40f687229683 0x2d1604883629687 0x15045a3c32d1671 0x2d2e00286e49693)))) (q (q (q (w 0x2cca5a6c0f10202 0x4341b14b3389aa 0x2d3e31b827f091e 0xa74131820b0351) (w 0xdec2a8850d169e 0x70c23a8477099e 0x222131c49908a2 0x6441b94b4f87ee)) (q (w 0x4ea5a8c5790af6 0x1041c24b5381a6 0x3f4069811696ab 0x2c4c35d870896af) (w 0xbac1a183150632 0x1aee5ab8b1b068a 0x2d525acc2091685 0x6cc2cc4b5587ea))) (q (q (w 0x24c25aec56b16b7 0x122c248850d01f6 0x2482498c6610732 0x141c4b64b5f872a) (w 0x14fc29c889296c3 0x2d9606986c096c7 0x3400980170f19 0x2da607d848e96cf)) (q (w 0x5dc1568113039d 0xab25b5c17902f6 0x6c458c4b6d8362 0x2c3415782ab01ce) (w 0x4c3cc4b0d9662 0x23f258cc909001a 0xd4c4924b6f9672 0x15045b74b7182aa)))))))) (q (q (q (q (q (q (q (w 0xe241cc8b5d11fa 0x2dce0398aca96df 0x2dc25bac4cf08c9 0x56c49287eb065a) (w 0x2dde196835296e3 0x5dc0be857b101d 0x2c0e0808b0296f3 0x3c408c4b7b855a)) (q (w 0x6445bd82a304f6 0x23f2371c6e3039e 0x122c5b78399065a 0x2bfa5b7c4510932) (w 0x2dbe5b788b7065a 0x143423a8a4b091d 0x11442aa8553099e 0x25c6086897096f7))) (q (q (w 0x2d5c08d80df1649 0x1a244814b25823a 0xbe25bec5bb0b82 0x2e0635f8b7f8e3a) (w 0x35c4ff4b83858a 0x119438481b101ce 0x187c30e866f055a 0x1a2c1608b80970b)) (q (w 0xaa25c0cb0d170a 0x72c0e287090dc6 0x187c30d866f0af6 0xc8c0f6872c970b) (w 0x17045c14b878582 0xd4a5c1c68d0d0e 0x17043434b898626 0x2e3624c84749717)))) (q (q (q (w 0x26e4345866d14e1 0x1c3416086a2971f 0xdca5c8c74b14e2 0x2e4e0e9857f00da) (w 0x1a2a5cac2790c4d 0x2e661718b978cde 0x11da5cdc65f0d65 0x19544a04b9d81a2)) (q (w 0x42c086889a9283 0x1c4c18f8704973f 0x80c2dd8253161a 0x88c11386a2961b) (w 0xd7c1ad84629743 0x88c11386a69747 0xc4c3348992974b 0x1a4c30c8b711327))) (q (q (w 0x1e8c184843f06a6 0x5540ad8165124a 0x2e9e32785cb0482 0x73c0bc80510d69) (w 0x39c06b85770236 0x108c232846300de 0x1e24383875d088e 0xf7420085d70f02)) (q (w 0x16ec5d185550aa2 0x56c5d387e89753 0x2c825d3c2031752 0x1862590c61f0c3a) (w 0x2eb63518bab8bd2 0xc4c4a58b210bba 0xc2421f835316e2 0x24943e587a30fca))))) (q (q (q (q (w 0x2ebe0aa815b02ca 0x2ec60f181e904a5 0x2ce25d9cb27078d 0x2ed64b785dd064e) (w 0x1d7a5dbc0d10239 0x21cc5d94bb9964e 0x2eee5dc8423049a 0x73a5dec2bd0529)) (q (w 0x2efe034811b00a2 0x2f063f18b351765 0x1f945e08bb50fd5 0x1bc08e80e30f96) (w 0x193c1848bb90846 0x1f425e0c4010a1a 0x93408e8bc381c6 0x2e8c5dd4bc580de))) (q (q (w 0x2ee65dc84229777 0x15442008bc1178a 0x2e8c1208baf0aaa 0x2e9c4f1836d16f2) (w 0x100457d87e89783 0x240c35b85550aa2 0x2de44f1836d1782 0x1c4a5d3cba3174e)) (q (w 0x2f0612985d70eca 0x1f5a5e2c20307ba 0x1e042eb4bc782b6 0x80c1ee8bc98e0e) (w 0x80c5d44bcb8b76 0xdb457d87d69753 0x2de42aa85510802 0x2ea44f188af1746)))) (q (q (q (w 0x73a5d3cba7178e 0x16ec5e44ba980da 0x1a4c4c986189793 0x2dc43d1843f06a6) (w 0x193c0b2815b02aa 0x252c1a949938612 0x1f2c5e6c5dd16e3 0x55418489930b86)) (q (w 0x1adc4c9c92502b6 0x2f461018bc8979f 0x88c11089eb1741 0x2f4e2f986a093d7) (w 0x1c425eac61b0ad6 0x15fa5ebc2530d7e 0x2f3c5e34bd98056 0x1c1c3aa4bcf8482))) (q (q (w 0xc7c1544bdb8846 0x1c2c1b08b5097bb 0x2f7e21187570e6a 0x15fc31181c50551) (w 0x1c6c5d84be18af2 0xf642118bdf0ebe 0x2f141a9831317c2 0x2ec6199824113d6)) (q (w 0x7f45f1c31f17ad 0x2f7c1ec857f17c2 0x1e943df8bc517cb 0xccc5d8816d13d6) (w 0xe6424547a58612 0x14443d24bb18cc2 0x80c2eb47a58802 0x23f43308b6e97cf)))))) (q (q (q (q (q (w 0x2d442b58b771192 0x1d5c39a876517ce 0x2dbe12083090846 0x7f4111871704a5) (w 0x148c2bf8be10eee 0x2dbc1dc83d907ba 0x1dde19984010a1a 0x1ddc0b68b470f8d)) (q (w 0x2f723bbc7a50a1a 0x15f435f81c504f2 0x1fe41ad83610f02 0x2dbe2dd8bc90bae) (w 0x2f761b986c30e79 0x274a5f4c35b0056 0x15fc2df83610322 0x2dbc5bc8be90af2))) (q (q (w 0x274e28880b50202 0x22844128b250fd5 0x172c2eb896f0f16 0x3c25f5c3090c9e) (w 0x1ad425e86df027a 0xd840c88b8714e2 0x15e42bf8be10b7e 0x274c5f58b7917d2)) (q (w 0x47408d80b50202 0x27412482450842 0xa0c199877700de 0x2762aa85510802) (w 0x2f9c5ef85bf16a1 0x108c3ab87350eca 0x114424c848e8eef 0x26f45f18be097d7)))) (q (q (q (w 0x186c0fe81c51742 0x15e42bf8b790c46 0x1ddc1dd83d907ba 0x4744e9811a97c7) (w 0x92412289d38842 0x14445f18bed80de 0x7241564be38802 0xac08e4bef8236)) (q (w 0x644036857f17e3 0x2fbc07e81010d72 0x2f9c5bc8b510c46 0x1d5c1e187350eca) (w 0x148a5f9c4230eee 0x4045fac6b90ee6 0x188c0c88bef01fa 0xf742bc857f16f2))) (q (q (w 0x2fcc1db83b907b2 0x197c5f54bf78802 0x46c434887b01f6 0x2f8c5fb806f049a) (w 0x14342aa8ba7013a 0x1e9204ecbcf0aa2 0x28ba3d2c40117da 0x2ed445b4a2f830e)) (q (w 0xc243d288011162 0x193c2a8850d0aaa 0xc6c1ec8be08f4b 0x219c5f1c7771796) (w 0x16fc2bd4bed90fa 0x14442008bec97ef 0x2fe6126886697db 0xf74356831317c1))))) (q (q (q (q (w 0x2fcc33b865f07b2 0x2c444384bfb916e 0x197c4e885e90bee 0x2fb45fd4bfd90f6) (w 0x2e9c04e87a517f2 0x15542a884010a1a 0x9244e9409d979e 0x14442008be500de)) (q (w 0x240c199824993d6 0x10042888bcb1042 0x17cc35147a5913a 0x2fca5f2c67313a7) (w 0x93418d8be107b2 0x14445e587a510f2 0x16623d2c89d0802 0x23ec0e48be18c46))) (q (q (w 0xe241cc811b17de 0x12645f5848b01f6 0x243c32f88b508a2 0x143404e88c70f4a) (w 0x2e9c5e785550aa2 0x94c38d83c6813b 0x2e840ff85bb0b9a 0x26e428885170d0e)) (q (w 0x88415747a58cd6 0x2e065c08ba78446 0x73c389822104a5 0x11a41b885770d72) (w 0x44c08780fd0202 0x2e065d182031702 0x7fc59082231705 0x2e02590c68d0d0e)))) (q (q (q (w 0xa0c5b58b210b76 0x2c860b2816702b6 0xd845eb82c30c4d 0x7fc1af87f9112a) (w 0x19ac4dc87a51742 0x40401789fe8f4b 0x15cc2ba8113021e 0x1b3c31382ab0106)) (q (w 0x2cc438987150586 0x80c5c3825317ae 0x140c881ce805f 0xabc39181130202) (w 0x88c11082f91662 0x19b425c802f03ce 0x80c2e68a71171e 0x88c154408396d6))) (q (q (w 0x187c5c281c51703 0x1a343438af303fe 0x2e1c598844e970b 0x1c44337868b005e) (w 0x1734101825317ae 0xbe44ff8720805f 0x187c0e7868b0322 0xabc15481130202)) (q (w 0x88c1108b31179f 0x20c1df802f03ce 0x20e5b58b850406 0x20a5c2c5bb1715) (w 0x59459087a50fa6 0x2e14141815b02ce 0x73c03787a48107 0x5e40bd8177137a))))))) (q (q (q (q (q (q (w 0x2e145d183c7164e 0x173428885550802 0x2eb25c5c66b0d0e 0x2fb63358241066a) (w 0x9e42f9856b0c4d 0x1d2c3ca897f1722 0x5e40bb81ce9723 0x1d243a78b9097f3)) (q (w 0x189c32a8a2e9723 0xd7c1b088810afa 0x4045fc8be91722 0x47408d80d1016a) (w 0x2e2c5f687a500de 0xb5c0ff85cb0b9a 0x26e428886871742 0x100420e8b850cd6))) (q (q (w 0x173421147a58aaa 0x1c64337875d0d0e 0x2e2e5c2825317ae 0x7fc3464b918802) (w 0x108a5fdc5cf17db 0x2bec17c87230eb6 0x15542008b85171e 0xdb44f14bff9746)) (q (w 0x79c5ff4c018b9a 0x30042aa8bfb1722 0x2ffe3ae84229723 0x2e440f282530e32) (w 0x30042aa840117f6 0x2ffe5ff870c9723 0x10045c28b8f05ba 0xb745cb4c039746)))) (q (q (q (w 0x300e6018554980b 0x17d42cb85a71025 0x1d5439f8763071e 0xc0be84230ffe) (w 0x2e441218c0302f2 0x30042aa840117f6 0x73c15286269723 0x111c23185770ae6)) (q (w 0x38c5388b830cda 0x91408e811b17f2 0x30045c8806f049a 0x10045fd8b851746) (w 0x2fec5c54b918aaa 0xbe25c5c5550802 0x1c7c35c808116a6 0x1a421187570d9e))) (q (q (w 0x1d6421146cf80da 0x6440808b5393fe 0x1b3c08d81cf01fa 0xa0c5388b8f097a) (w 0x2dda601c401170a 0x228450f8c0782da 0x1fec44b88630f5e 0x17dc30c47fb9806)) (q (w 0x165c2bc88910b96 0xd741ad83611142 0x1fee3fd85548b2f 0x17341ec8a1b0d0d) (w 0x79c11087fa912f 0x2fec1208b8b043e 0x1fee0418555112e 0x94c1b9873b0e31))))) (q (q (q (q (w 0x5dc0be81e50afa 0x225c5fd87fb0002 0x2ffa3fdc0830aaa 0x155444b8401170a) (w 0x2aa42114b8b980a 0x5f42be83731553 0x90c5c5800102ee 0x225c2008bfb0ff6)) (q (w 0x189a3fdc0830aaa 0x2d2c0784bff8aea 0x23f43308bea9697 0x2fac3eb4c03916e) (w 0x30263ec8c030cbe 0x189c1af84b914e1 0x1a2c1618c090ad6 0x14345c2866f1732))) (q (q (w 0x4044ff4c0b81f6 0xf0c5c782f901be 0x1c243b8871d0a46 0xa0c605870d0d7e) (w 0x46c5fc80b5170a 0x1bc1268245023a 0x1e945c888970ff6 0xa0c04185550802)) (q (w 0x2f5a041c09d17f6 0x24545d282c116d6 0x150443d47fb9372 0x30360c38bbc9817) (w 0x108c1de83bf005d 0x94c5c187190eba 0x2f3a017cbfb170a 0x89c1108b310b2e)))) (q (q (q (w 0x2fec12081e70446 0x5940b3815b005e 0x2c845b58897083a 0x15340b381650ff6) (w 0x2e145fd80830aa2 0x1662017c283013a 0x884567408380a6 0x4045f7409d844e)) (q (w 0x2f5c38982790d72 0x17dc47d47fb84a6 0x2ff443c4b218d5e 0x1b4073811c979f) (w 0x303e2b5857a97fb 0x1194234836d15e9 0xc245da4c119746 0x10242c94bb58c9e))) (q (q (w 0x1b45f84c13880a 0x46c05a86c297e3 0x30560e58191023a 0x232260bc3090fd1) (w 0x1440414c039806 0xd4c19687ea8107 0xc8c57b4c19982e 0x94c0f0820303fa)) (q (w 0x1cae5d3872b0e2a 0x56c0aa8c191249 0x188c5e2857a95ef 0x46c5f78ba70396) (w 0x306e1ec83729833 0x243a60ec3dd17cd 0x2f145bc4c1f8a82 0x169c47e4c2183ca)))))) (q (q (q (q (q (w 0x15e2612c8b71847 0x6445ec4c278ad6 0x1ad460a8ba897b3 0x108a5d4c7810f16) (w 0x2f22614c3bf0772 0x227c2bd81e107ce 0xf841f3857e913f 0x35c06984f69857)) (q (w 0x1d244ff876b185b 0x2ec2274c2f8e9a 0x2f0205dc45f0966 0x11445c6445f8406) (w 0x30c607e86b89783 0x46c3898c338202 0x7f40e5819104a6 0x2c545f74c3582ee))) (q (q (w 0x15fc31185bf17e2 0x30ac5e88b790af6 0x4dc0424b15977e 0x1b3404780a307d2) (w 0x3f435c86b50db2 0x30d408d811d0202 0x5dc0fe81cb0322 0x151c2588517162a)) (q (w 0x2c342bc41378a92 0xab4371862308c2 0x7140e58119055e 0x30cc0fe82530e2a) (w 0x7f40c882530e26 0x1e3c39a837287d3 0x1ce41b946cd8be6 0x1b341df84f70ed6)))) (q (q (q (w 0x72408c8bd908c2 0xa9c0e746cd855a 0x1a9435086cd0226 0x15ec2bf86230c36) (w 0xfa4615845f181e 0x27ac0ad816516d6 0x1e4420185f287d3 0x186c5f889ff0d42)) (q (w 0x15ec2bf8bbf01fa 0x308461a8c19181e 0x15e2366c9eb178a 0x2f54371cb5108c2) (w 0x2ea439e8797183a 0x1c561ed81c5182a 0x73c58a82a71339 0x2fe408080fd0e2a))) (q (q (w 0x1bc20f811b023a 0xfa2366c5530d9a 0xfa601785490506 0xd841db845f0af1) (w 0x15245d283e906b6 0x1a5a1f4c02f02ca 0x27ac09b445f979a 0xa7431e8694826f)) (q (w 0x2c3632783090e2b 0xbc09b8ba50d99 0xc244cd413787d2 0x227443183e98af2) (w 0x133c09b835b06c2 0xf9c5e84137805e 0xc5c3c789d28d9b 0x186c2df897f0e16))))) (q (q (q (q (w 0x2d46615857b181e 0x26f406882bd14c9 0x61c0e581c5023a 0x145c3668b7916a2) (w 0xccc01781c30962 0x4dc123824302ce 0x1c3c3c54a658c9e 0x1a825b5c5bb17ce)) (q (w 0x3c25d2c5c10b7a 0x1a825e2c4d109aa 0x25fc20186e30c36 0x1c3c372873d178a) (w 0xcfc18b8b6b03da 0x34405a8bbd05ae 0x72c0c8811b023a 0x70c141818702ee))) (q (q (w 0xf6c12382430666 0x2f365d281670aa6 0x2dac36683171339 0x303c30d8a0897ab) (w 0x2f565d28bd50af6 0xc5c30d8b6b0af5 0x2f5420186a70d42 0x5ec4de4bd587b6)) (q (w 0x2f345ea8c1582f2 0x59c0178a650aa6 0x299609b82470486 0x1a8c2f9856b0dc5) (w 0x1e3c39b83170ce6 0x3066385874d12fe 0x11d460ec4991169 0x3086463865508a2)))) (q (q (q (w 0x4740688c1909ba 0x145c3668b510396 0x90c0b384cf0962 0x1b364108903048e) (w 0x30d618b86730d49 0x2f362a98bcd17a9 0xbc53288210d9a 0x4dc123824302ce)) (q (w 0xf0c5b785788d9b 0xef41ad8361076e 0x4dc12182470d9a 0x21cc4ae8906826f) (w 0x12c453846cd9206 0x2dbe2308be894cb 0x9e43898c330559 0x2bda5eacbd704a6))) (q (q (w 0x15e257bc1370482 0x13945a54c3387ce 0x1b945e283c709ba 0x3f408086c3000a) (w 0x1c5261bc11b023a 0x17dc35747158c9e 0x243c47d8c1f1873 0x2f3e6058bce9877)) (q (w 0x1abc61ec5e91621 0x243c60f832d1876 0x3445e78b0d187f 0x133c0c381cb023a) (w 0x310632a88c6979f 0x34c39b876909ed 0x1cde2308b6f06e6 0x188c13d8b6f0af9))))))))) (q (q (q (q (q (q (q (q (w 0x30ac5df8bef022e 0xb3439382fe8ed3 0x80c5f38b6b0f16 0x2f6406f84b7096a) (w 0x4746158c37162a 0x73c15282a70442 0x2dbc2bf42ff8ed2 0x2efc4ff878517ce)) (q (w 0x4743b480fd1856 0x2f9c3c384f68e4f 0x1c9c5fe8bd901be 0xa0c08e82ff077e) (w 0xbfe61584cf0d9a 0x88c19181e10ff5 0x2f9c2bd86230552 0x7240028ba90e5a))) (q (q (w 0x3f417f806d00de 0x2f3c5df8c2b0ed2 0x4dc26786cd15ee 0x25743fa42ff805e) (w 0x2282393c821104a 0xbfc44e886312ba 0x4dc01784cf0e4e 0x1c9e2b5808285ff)) (q (w 0x2f9c38585bf0dc5 0x1b8439a8765178a 0x11e2370c4230eae 0x16fc44f46e388a2) (w 0x1cb661584b114ca 0x1d941b98be70afd 0x108c06b87570e6a 0x30ac39685530dc2)))) (q (q (q (w 0x1b8608d806d022e 0x1e245d4876d1859 0xefc39b857f17ce 0x45c03681c90dc2) (w 0x1b866158bbf0236 0x1c244818b37120d 0xb5c19f8313062a 0x40406889ff052a)) (q (w 0x64408d811d01fa 0x91c12181870396 0x2f74230811c8e5b 0x1c3418a82a90392) (w 0x15fc2bd86230b7e 0x1b0c360878b17ce 0x1e1e61582470486 0xefc2588bf30aa5))) (q (q (w 0x2f9c3c4876d09ee 0x2fc408e857f01be 0x3f43c3806d17fa 0x1cb45df8c2b0dc2) (w 0xbc0e18283057a 0x9340b38333026e 0x1a4217fc2ff0486 0xefe32786770b96)) (q (w 0x1b86410882516f2 0x227445083bf0af1 0x1b8417f835b06c2 0x4de01784cf026e) (w 0x113c05d80c10231 0xb0434485750c4e 0x2e943888bd7058e 0x5942a48253122a))))) (q (q (q (q (w 0x19ac5d084d309be 0x107c5e940bb83fa 0x21412980a30a8e 0x1b943b186d30e2e) (w 0x3c402687270dbe 0x46c08e80b51696 0x7f40e581910176 0x2e8427384e309be)) (q (w 0x173c2bf404d8cd6 0x1c44399825306e6 0x154c20186a08177 0x16ec5fb42ff8a2e) (w 0x173c0ff8688877f 0x2f5c18f89148a8f 0x19ac5d081650a92 0x6cc15389d28dc3))) (q (q (w 0x94c03781cf0236 0x1c1c38587110f1e 0x1341df86e105fe 0x2e8426984e30506) (w 0x2d32026c66b0a8e 0x1b8608d811d016a 0xcfa396c1cb0322 0x25fc3428787862e)) (q (w 0xbfc39683bf16a2 0x137c141804d02ce 0x2e8427384d309c6 0xbe2026c66b0a8e) (w 0x1c4c0f58b7d0e3e 0x102a396c25317aa 0x1d1c1e383938726 0x27459881010d86)))) (q (q (q (w 0x88c1138225174e 0x152c2a4872d03d2 0x138c340828302ca 0x139c3e987c909a6) (w 0x8960c881c503fa 0x1a22205c68317fd 0x89437046839436 0x139c3e987c90506)) (q (w 0x8960c881cb09be 0x1b8629184230aa5 0x1cb63eb8beb0fb1 0xcfc34182c70815) (w 0x1b841e086bf05ba 0x1f2426984e306e6 0x1d6c3b084df09ce 0x1b7c372844f0e72))) (q (q (w 0x46c08e80b501e2 0x8940b3824d0486 0xa0c0fe81cb0322 0x1f4c3e4804d09a6) (w 0x2d2a078c4df09ce 0x1041b14225816a 0x1b7e32f872c858f 0x72431183150551)) (q (w 0x1b0408e857d0e1a 0x90c1df822517ba 0xcfa372c0fd048e 0x73c2bf82a70d0a) (w 0x1da4372806d17e2 0x138c1418167177e 0x137c27387d30f92 0x1b96017813701e2)))))) (q (q (q (q (q (w 0x7243118b810175 0x2f7435a811d0afa 0x48a05dc0fd044a 0x94c16687130dce) (w 0x186c101868517ae 0x15fc11082a5054e 0x1b45f881cf0afa 0x2ee07e83bf0176)) (q (w 0x6cc61285411811 0x2ec03781c9839e 0xa0c5df876901f6 0x1f243e984d309c6) (w 0x151a05dc4df09ce 0x722152c5cf13ba 0xe4a0e4c0fb0226 0x6c40d9808b0be2))) (q (q (w 0xab438586d70ec6 0x1d0c13c87130e22 0x2e9c3958bd704a6 0x152c2a482a50392) (w 0xefc37280bb02ca 0x1f4c3e4804d01e2 0x137c27184d309ce 0x1f7a017c02f026e)) (q (w 0x1dea026c02f09ce 0x250423a839b01e6 0x22e22884990922 0x45c0688b8d1155) (w 0x17740d440bb88a2 0x1b0416d870c81e3 0x47418d806d067e 0x11d432f80d111e6)))) (q (q (q (w 0x203c47584990116 0x3f407d8451111a 0x1f7c45580bb0202 0x193c2678243048e) (w 0x27fc0368b24826f 0xbfc080874d078e 0x135427280bb16ae 0x1a5447987df0cd2)) (q (w 0x4dc4378309129e 0x133c446880f11d6 0x1a452241378c9e 0xa9633482fe8393) (w 0x4dc45e84e10fbd 0x56c3ef413791e2 0xbc02681370727 0x22f45f588aa809b))) (q (q (w 0x151e01481ce826f 0x1b4474811d0366 0x3f409b86c10cc2 0x724446880f01f6) (w 0x9ec03686c08a97 0x1c342a58bef0236 0x724446880f11d6 0xcfc16d87de8a97)) (q (w 0x90c0b3854b062a 0x304232454b848e 0x6745df40c181ae 0x1c3438486c10dea) (w 0x1b9607187de8be3 0x189c35184470a45 0xb140d9856d0be6 0xc5413c833f0552))))) (q (q (q (q (w 0x2c9c2f8877d0f2e 0x10042a58bfd1652 0x91c2a885550a1a 0x23ac14181670486) (w 0x1f7a2a5c88d101e 0x203c361806d164a 0x15b607e81c9111a 0x166c311869f0551)) (q (w 0x23a40d9838f0b32 0x4dc32f866111e6 0x72407d856d0e8e 0x49a09bc4010a1a) (w 0x1ba43ac813d1852 0x2f5c4ff820103fe 0x9ec036806f1696 0x2fbc08d811704f2))) (q (q (w 0x15442aa8137174e 0x203c47582830392 0x1dea100c54b111a 0x15b600680170026) (w 0xbc02683930401 0x19bc2ea86868403 0x17c612985f10842 0x23ca373c20317d9)) (q (w 0x27ac50f8b1d16ee 0x2044120821f048a 0x1b9c2f8472b91da 0xd4c0fd894a8be3) (w 0xf1c2108b1d0ff6 0xc245a388f3166a 0xa0c39585f111e2 0x21bc47588ed1022)))) (q (q (q (w 0x1e2c2aa84010a1a 0x2ca435c8713164e 0x15440e4880f111a 0x8041c98bfd0482) (w 0xbe017804d0a96 0x74a026c5f70d65 0x22ba100c19100da 0x11441b584710932)) (q (w 0x240c46085790c9e 0x154a2a5c5bb0b7e 0x154a2f8c4b11852 0x13dc1da83db0a46) (w 0x1d843ad876d0be2 0xbf438e87230e4a 0x114424c89648e57 0x1ce60e382ac8e5b))) (q (q (w 0x1b045c9827b01fa 0x2c6c35f870d0e66 0xbb43e987e30402 0x1a1627184e70d0a) (w 0x45c3ab85f10e6d 0x30ac5c982a70e6a 0x62c10481cd0afe 0x17c60e482011636)) (q (w 0x1d543be83bd0dc1 0x1c3c26a86bb09ca 0x152c2f8872b0d7e 0xc6418d806f0d0a) (w 0x133c14181c91626 0xd141a182c11636 0xa9c2308116877b 0x62c10481cd0afe))))))) (q (q (q (q (q (q (w 0x2aac002872305fa 0x138459481c9057a 0xb0410083bd09be 0xd141a18b1b05ae) (w 0xbc0e182830666 0x4740288224877b 0x89658d81d10236 0x24a2f8c64f1881)) (q (w 0x1e4a342c5dd0cf2 0x1cae46386e181ea 0x1cde18488231541 0x102c34182c105f1) (w 0x1d3c0e687230316 0xa8c1538bdd000a 0x80458d81c901fa 0x1fac28689148547))) (q (q (w 0x3ec1518961091a 0x3cc1b181170736 0x250423a847101a2 0x1f2c3ec849908a2) (w 0x133c14187d30fae 0x102e32a87d88547 0x138c26984e70546 0x3cc04983628547)) (q (w 0x11d423885dd0cf2 0x1a5c34a894116c2 0x126421f826d08a2 0x1f2c3d187d90fd2) (w 0x1f4460b87e50fae 0x1f4c112806300de 0x24e2f882010506 0x4c07d85390919)))) (q (q (q (w 0x3cc1b181170736 0x2d8423a847101a2 0x21d43fb84991282 0x1d341fe886708a2) (w 0x218c439886913fe 0x1a0e2f881c910f2 0x1da63a68b1705fd 0x1fee4a788af116e)) (q (w 0x308423a83090932 0x22d244fc4510be2 0x5b456547fb8ff6 0x1f14395843f04da) (w 0x104c17f8b188e57 0x2dec2488beb0846 0x114431986690cf2 0xddc3ac86950932))) (q (q (w 0x253c228849908e2 0x3cc2f887fb0e56 0x227c068811701f6 0xc2439588b48ff7) (w 0x27fc44f80f30ff6 0xd841f4889c8e57 0xa9446443e986b6 0x1d34184894f0d2a)) (q (w 0xa962f888c1118e 0xa94031806f0e55 0x1a0c1f481c913fe 0x474068889e8e57) (w 0xfa44ff82a50e56 0x13542728b570d06 0x2c6c10082a30126 0xef4267802f0392))))) (q (q (q (q (w 0x74c0688c0c8127 0x1da43f542a3823a 0x305c3f4894f0fc6 0x2ff459481c913fe) (w 0x193c3f446839636 0x13443e883e90d06 0x24c26f84dd09c2 0x24e267802f077a)) (q (w 0x11c405780f31689 0x9b4228894108ea 0x1e8c3ec8499087e 0xef620587d70f96) (w 0x3cc00c43e980c6 0x1dc039845108ea 0x1f5c3d187d90932 0x22942d388be8817))) (q (q (w 0xef40d9840b0caa 0x59449283e903a2 0x133c1dec15502b6 0x117a1f4c093005e) (w 0x200445887b304da 0xc4c352440b916a 0x19a460b87eb06a6 0x253c3d1826d0d2a)) (q (w 0x5940ad8c170d6e 0x1adc327845f82aa 0x15241f484df124a 0xb1a049c4cf0126) (w 0x25c41b142c782fe 0x250423a847101e6 0x1f2c3ec849908a2 0xfa62a8850d0fae)))) (q (q (q (w 0x80411246838126 0x21f435d472b9102 0x114423a84990ed3 0xaf416382968ff7) (w 0x11c424686370736 0x3ec3b4849917d6 0x1fec06880f3022e 0xbbc2a585510a1a)) (q (w 0x152e22881c3068a 0x123429f85390025 0xddc1b1839b021a 0x250423a847101e6) (w 0x1fdc43a88670932 0x12322a5c4510a96 0x15443b4c0fb0a1a 0xe6c44fc1170ff7))) (q (q (w 0x344079878d12c3 0x219c24c894108ea 0x11442a582d7068a 0x230435d88688a97) (w 0xd0a2a5c54b1102 0x70c15149659626 0x274e43a8b668547 0x24c017854b0d05)) (q (w 0x1fac02688be8a97 0x8c418e8229159e 0x100421187570e0a 0x154418988970a1a) (w 0x1cac03783430aaa 0xd1417782ed05ba 0x17c440188c110d2 0x152c314862b0caa)))))) (q (q (q (q (q (w 0x152e049802f0506 0x12645ab887d13fd 0x2582341c45108ea 0x30c443e83590932) (w 0x34407a80f3022e 0x108c3ab87590d06 0x1544200806900de 0x1a0c596472b8aaa)) (q (w 0x74402880d10316 0x1cac08d811d03a6 0x2c6c5c288971732 0x15fa4b0c5550402) (w 0xf745868a1b830e 0x1a0c1b587590846 0x1a12341c6e31842 0x9b434b869507ae))) (q (q (w 0x2a7c45a877f0e56 0x18c2aa841d1162 0xe6c5ae879c8d0b 0x2fac44f86610712) (w 0x45c07d86850932 0x1a0c06880f501e6 0x1004286806900de 0x3082341c5550aa2)) (q (w 0x74c06881870e2a 0x2c6c4b08683023a 0x258461046838402 0x227e34183090d0b) (w 0x34409f83df0e55 0x15541008b1b113e 0x1a12395c68305ae 0xc24395811d01a2)))) (q (q (q (w 0xbdc59646838d06 0x108c0378b8f03a2 0x7245ab89ff0eb2 0x2e642aa85510802) (w 0x220440188970d0b 0x1cae2aa82011182 0xd4c210816d0f69 0x27fc4a5825b054a)) (q (w 0x17740e48b5703f2 0x1a5434b85110cf6 0x231c184894f1192 0x8042aa85510e56) (w 0x201444088031186 0x24c01783e90d06 0x1a143ec42a58a96 0xfa646088811006))) (q (q (w 0xfa22a5cb690235 0x17c41008555112e 0x24c01782a50caa 0x35c4ff8758854b) (w 0x1a40378c110846 0xb5c5c743e99746 0x2e141f486838546 0x10045d18bfd1802)) (q (w 0xf641ee89e28e57 0xd1438f82fc9007 0x7ac0f188730eae 0xfa603783e90846) (w 0xa8c16b83450fa1 0xfa65fe828307d2 0x1124034806f16a5 0xfa40718465023a))))) (q (q (q (q (w 0x1544200872b1006 0x2c6c5fe8ba30aaa 0x2e8c0378bb887d3 0x15542a888030802) (w 0x28604780a08e57 0x1d640d680850846 0x38c4ff86d10db6 0x474060818b00a2)) (q (w 0x2ff408d81d303a2 0x200c200872b1746 0x1b4658d85550aa2 0x1b6e4878c1f12c5) (w 0x1b46049802f0da1 0xbc1de82a5854a 0x1cae28b86a4877b 0xbe43acc2c10555))) (q (q (w 0x1a2c4ff82090e42 0x189430e84490d0e 0x1a408a811308ca 0x8040b3815b0506) (w 0xb04584489f9746 0x288c312810f0556 0x2e0c2bb846308d2 0x7445c28ba3035a)) (q (w 0x227e44f81d30316 0x25860b3815b0506 0xefc61285171821 0x189415681c70366) (w 0x1a408a811308ca 0x305c35b864f129e 0x9b43e349e382b6 0x265c18f8b08948b)))) (q (q (q (w 0x6b4522826d0f7e 0x253c22f89e303a2 0x102c35b864f175e 0x8045d18961182e) (w 0x59c0ad81551636 0xa941de892502ca 0x2ef2152c093005e 0x1b7c07d811701a2)) (q (w 0x8a40e681870fd6 0xb5c1768705063a 0x70c1a28343180a 0x2e142a8850d1636) (w 0x108c3ab802f0fa2 0x15542a88401112e 0xbbc1a243bd8126 0xbdc25e86ce88bf))) (q (q (w 0x117c4318b8f0e16 0x2c6c14183bd1732 0x108c3ab8b85005e 0x1544200889700de) (w 0x1a0a1dec0930aaa 0x10045c2896510c6 0xef42aa88970aa2 0x2aa21dec093005e)) (q (w 0x2d62341cc1b07b2 0x7341df857f0452 0x2d0a36fc2c11636 0x108c29183bb063a) (w 0x1c8c3b0875b1852 0x1b7c0c582fd0e3a 0xbf616084011636 0xefc2be83610d75)))))))) (q (q (q (q (q (q (q (w 0x108c36a875e8d77 0x108a040c3df0102 0x1bac3ad8005076e 0x4ec05e84bd024e) (w 0x2ef406881170102 0xbf417586bb030e 0xa8c034806f0d06 0xd141a182d70582)) (q (w 0x80458d81c30506 0x162aa85510802 0x1234085810d079d 0x12644e98941072a) (w 0x21e4228850709fe 0x1443487f710ce 0xa9401785510a1a 0x148a040c3bd0126))) (q (q (w 0x2f64dc868b0cda 0xbe435c82c11661 0x2bcc2be85cf06c2 0x4ee38f82011636) (w 0x189a151cc31055d 0x2e0c2ba82a306be 0x79c161866f0582 0x4ec0c581c705f2)) (q (w 0xccc1008b1b0506 0x73209dc71f00d2 0xf0c29141e7835a 0x100458d86850642) (w 0x1c145c285550aa2 0xbdc5c28b1b1732 0x15442aa8401017a 0x114424c89308547)))) (q (q (q (w 0x1c1c440887d1122 0xa8c11985ef1666 0x1c140f381c715aa 0x2f409d8b9905ee) (w 0x1d843b1808d071e 0x1d5c3aa86d70e7e 0x1a403786830846 0x154420082011636)) (q (w 0x2362aa8897170a 0x2f614187d30449 0x2284334865f12c5 0x14344dc868b171e) (w 0x6b4382413b970a 0x108c0d680a083cf 0x4d40f386d90eae 0x62c05e8b990276))) (q (q (w 0x4740e981d100a2 0x80458d808d0236 0x225c5c285510802 0x2eac2cb408d8aaa) (w 0x1ebc2be826d038e 0x1d5c2e5870b06c2 0x1bc341842317be 0x2ce461d40a1883a)) (q (w 0x189c189856b184a 0x12ec08b80b90556 0x1c2c61885110972 0x108c3ab850d0d72) (w 0x2c1c5fa40b98802 0xab4154811101fa 0x15e42bf8623038e 0x2c6c05c83b907ba))))) (q (q (q (q (w 0x1004037868300d2 0x16fc2bc40b98402 0x1a0c05c81358b76 0x2e6100840100de) (w 0x62c3ab87650bad 0xedc2bc857d0846 0x1bc34180b906c2 0x1a8a05cc4010402)) (q (w 0x2d1c36d413b8ce6 0x2f9438441e79806 0x2d459289ff0f2e 0x21f2112c11b023a) (w 0x4d2151c88117d6 0x2c94112873d1836 0x6cc0d681e70546 0xa7431b863d1626))) (q (q (w 0x80405e85f11636 0x74408d805101f6 0x62c0c3811d01a2 0x198447d40bd83a6) (w 0x231c45a8beb0366 0x74407d80bd0612 0x100428680b90236 0x2042aa8551011a)) (q (w 0x142a040c093005e 0x2742046c47707e6 0x17744b740b98bfa 0x79e327830d017b) (w 0x2494040c6d10101 0x124c0858364844b 0x197c49d848b1282 0x1f5c3f585410932)))) (q (q (q (w 0x56c3ec84510f96 0x56c0498283113e 0xbc58d808102ce 0x30fc5a487ea8547) (w 0x894040815b0546 0xd4c2f48a0e8547 0x1e8c21f826d0c32 0x19ac34385cb0fae)) (q (w 0x1e8c1368992854b 0x55415287e90fae 0x305a152c16502b6 0x56c15282d71372) (w 0x17e41cf841a854b 0xbf629f80970862 0x20411282a50545 0x3ec04540818126))) (q (q (w 0x1f7a045c6550176 0x23c4049c16708be 0x59c1a282d712b6 0xa8e00b8364844b) (w 0x14340498b3911e1 0xc4c11284cf0aa2 0x21bc01781670686 0xc6c47940938102)) (q (w 0x21bc0b383430126 0x2462049c081005e 0x1f7a112c3d907ba 0x1544200822515f6) (w 0x203c47584df0aaa 0x22c45542a5911a 0x23c415288bd0117 0x11da1dbc65f12ba)))))) (q (q (q (q (q (w 0x22ac24c848b075e 0x155409b811701a2 0x114432a85510a1a 0xa9632f82a5117a) (w 0x14341528bb511e1 0x20441db84cf0aa2 0x4dc2a842a591da 0x2ec3ef84e70aaa)) (q (w 0x175205dc45d0caa 0x8241d7c74b0f12 0x15544dc8687044a 0xede3358b3509be) (w 0x144410483dd075d 0x15542a889b90d0e 0xedc45e80bb099e 0x2234475866b05fe))) (q (q (w 0x17ca05dc2a511e6 0x2c745b843b78f2e 0xf1c26e85550842 0x22c45e8b35164e) (w 0x19ec17f81f904b6 0x1a542ee86330cd2 0x23ac47688110d2e 0x193c184888d101e)) (q (w 0x1eec58e82628117 0x46c068806f1156 0x204422e8137022e 0x1b942344137883a) (w 0x22f459383c707b2 0x15442008511026e 0xc2404584cf0aaa 0x23cc05d88f10c9e)))) (q (q (q (w 0x223440788eb054a 0xbc04080930726 0x206336868a805f 0x2932045c4e70fb5) (w 0xb5c2ff833f0626 0x22c46b895b13ae 0x24e435880911a6 0x17d412182310685)) (q (w 0x101c1c787430f22 0x7240d98b1115aa 0x2ee34d865d119e 0x256c4e885ff13ad) (w 0x90c1238b8a826f 0x1f6a131c551049a 0x235c131c26308be 0x24c2a8850d026e))) (q (q (w 0x201c40488d30176 0xb743c3409390d6 0x90c123870c854b 0xbb418e897e8727) (w 0xe4c1a283bd8686 0x134c17f874b054a 0x2f321e1c66b09c6 0x4721efc2470486)) (q (w 0x2f445a881cb1832 0x1f6a0e5c2470486 0x145c0e5445f89ca 0x26ec1e183df0962) (w 0x2214403845f0397 0xd0a1e1c86b11a2 0x1e941de43df863a 0x201c4dc8c05112e))))) (q (q (q (q (w 0x155420088d1110a 0xbc46685510a22 0x141268be2877b 0x15542008511077a) (w 0x24c46c83c30aa2 0x2334435888508ba 0x13843ed4093805e 0x2e4409b88d68787)) (q (w 0xf0c1f485510a1a 0x234c141869b0176 0x22e4466886b1012 0x72a09bc02f0126) (w 0x2344442880709ba 0x9342008bda8397 0xfa42a885551006 0x4dc46c8b350396))) (q (q (w 0x234444280931172 0x24e01788cd10d6 0x4de435880704c5 0x17dc0e5cb11119d) (w 0x2ec131c9d10bd2 0x1544286813711ae 0x23344358093099e 0x169c46740bb805e)) (q (w 0xf642bc856b026f 0x2f2c45387770787 0x15542008885049a 0x21ac26785510a22) (w 0x133c22e800508ba 0x200c5dd400590d6 0x144400288b907d2 0x100405d88d9077a)))) (q (q (q (w 0x24c26785510aaa 0xbc466880710d6 0x257404588d6800b 0x1b3c3454093899e) (w 0x1bc050866d097a 0x225c200833300da 0x1c241228c288143 0x72459289ff0ebe)) (q (w 0x47405a80df14e2 0x1f6c5cc80a10236 0x234444288070506 0x225c2a884010d36) (w 0x2e440498bfb0aaa 0x24c2a8869b0506 0x1a143ed40a1919a 0x225c4688885100e))) (q (q (w 0x28404982010aaa 0x17a40e54093919a 0x28613186af0cba 0x5c00680130f35) (w 0x13042a180bb91a6 0x79c19380a08397 0xfe40e588d31012 0x193c184895d12de)) (q (w 0x24e466809311ae 0x27fc18f8b5705f1 0x1c9410081c91656 0x173c3a6874b078e) (w 0x1a1c28887a5112e 0x22c2a885551372 0x201c141866b05fe 0x236419988d1110a))))))) (q (q (q (q (w 0xbc46680050126 0x4745ec8c368117 0x22401b8b0c8143 0x10a404c80ab0072) (w 0x18c03788a70f6e 0x7e417f825b0142 0x19a433d86790176 0x1a542e585db0bba)) (q (w 0x70c14184cf0d2e 0x2214403880911a6 0xc2432788cd11a2 0x9244018bb28133) (w 0x234444288071796 0x14442aa84010666 0x233446b80990aa2 0xf0a050c09311b2))) (q (q (w 0x27fc453874d07ba 0x221440387db16ae 0x15542a8840111a2 0x144405081c90402) (w 0x22c46b80990aa2 0x2334002809311b2 0x56c3ed4005805e 0x1f9a002c02f000a)) (q (w 0x1734346402f89ce 0x24e03781d08117 0xcfa04cc3190685 0x2b6a050c2dd062a) (w 0x195413f80f30426 0xddc1d941cb9282 0x9262288494848b 0x98e46284e10fcd)))) (q (q (q (w 0x30421dec44708c5 0xf0e071806d00d2 0xfa65cf8b630919 0x2b921fcc9cd0555) (w 0xcb4357445f864e 0x96c1938ad88927 0x15ac2be44bb84ca 0x148e1ee8686897b)) (q (w 0x15ac080838f0b31 0x15d63a687430366 0x15fe136816d06a5 0x15ac58884070b31) (w 0x11445d845978366 0x200c5ed45ef8932 0x1a0e593875f1852 0x1a1607d83890919))) (w 0xe1235dc4e10fad 0x3cc23a847707e6 0x6cf8012 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9150611980787290652713),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,80273342496796),(23,1116961435118477405),(28,125355601207437),(38,9408965512754148131006),(64,68725651497020),(65,56631425687559),(69,563005484933161020),(70,5111771402567392553612151820533908),(73,26391030841361),(76,35737349513248),(78,56631627227183),(80,68723839295520),(91,85232664866591971570057243),(92,1148557009710989519),(93,981902380337037398),(94,1148557009576493229),(96,50583239319571),(120,9335119979764321132676),(144,69823350874150),(154,7181475908),(155,117661233889366),(157,69826370846779),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(211,810742502202318980),(212,1026915284316102788),(222,10847144907794660253702),(224,95668787273862),(228,2751725575),(229,4381527900321518333217224730624147),(243,140204712566957),(246,14794766160564486242338),(249,73752887558569537844977832),(256,55528558764037),(264,626471412987466033258678304930),(265,9002839869819446468756),(274,563000536661106765),(277,3355828239),(279,8117540287063462060180),(282,71939720212592827265466513),(284,9408807857626977419424),(290,65289853509026811628535944),(292,9076798001594171441302),(300,8633945523490613641361),(303,70729281728435107755532450),(305,1117009263874285661),(320,102266662445202),(330,846777897163456660),(335,626471411474670885778612289684),(337,579421832443704368047410167940),(338,572025876515348512),(355,108312969494662),(382,127008023109777),(383,572024229395554336),(403,9408893426020367302818),(428,80273342496835),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,128658297356515),(441,1459212463857246212),(442,1459221259950268420),(449,954875284611965060),(450,1026932878649892996),(451,1026937276964839556),(455,1468220762757849094),(456,1468229558850871302),(457,122105418783587037975224354),(466,963883583378350214),(467,1035941177416278150),(468,1035945575462789254),(469,1035945575865442438),(471,269902968788186869195566759980),(475,1837529677708247086),(478,50583642480708),(479,7181475876),(481,2150185509683442860686253106634761),(483,15053020595190753755202),(485,923326993851793540),(487,932334193106534532),(489,986377388634980484),(490,119860593524899),(495,571992890025566240),(500,74961370777932934717407352),(508,572008834085142550),(517,66498299645732181343436816),(551,14351972260597132320786),(556,968371786755506323),(559,77078097852481246535712930),(569,990910679573102740),(573,9335115471769868869780),(582,999917878962077846),(585,140203706269889),(605,77078097870502242115002530),(606,56631627382820),(657,563017029805285453),(675,184668476852469765),(677,74357129233564152390483976),(694,8634103167071704154212),(695,1103494072113733764),(698,17614360282430403377808558036500160535),(703,106115624304785),(705,76473745600617077198487733),(715,56631627472937),(745,1639378441399468076),(746,1639370194458083372),(747,1639378441399271468),(755,1135037413527748780),(759,1040453574143418569),(760,134702322122836),(761,1648378493358686254),(762,1648386740299874350),(772,1144045712428351662),(792,139104060145843),(826,14905536733288342437946),(833,144296506944116850897624274296942885077008),(834,999917878961037335),(843,139104060407996),(844,46733271146546),(855,140203706269886),(856,1013428127551529110),(858,14351864145614343290884),(859,138546787393569),(860,14499438098204019703812),(861,109957673099349),(862,53332018757661),(863,14352044302795457003554),(864,14942159955973048942596),(865,15089733908562725355524),(866,7748447747163028619411),(869,3350793),(870,8117382613242311696448),(871,604183655912936430039031259283),(873,3285261),(877,76171551115762211568468092),(878,3350799),(880,76170185763930494244798588),(881,9003002018100078477460),(883,68725651152941),(886,3318043),(887,3350811),(888,3350817),(890,3252517),(891,3285285),(893,3350821),(895,3252519),(897,3350823),(898,14499618255385133416482),(899,14352044320389790793794),(900,14610298719827390726178),(901,14499618272979467206722),(902,14905446625006743552034),(903,15089914065743839068194),(906,9335043396581295685780),(907,3285297),(909,3350833),(915,56631627014151),(917,572024229395554366),(918,9076838533990817800342),(920,80273342496875),(922,3219781),(923,869298644079460476),(924,225202523840102409),(925,3318085),(927,3187015),(929,3252551),(930,3318087),(932,14794766178158820032578),(933,14942340130748496445506),(934,14610298737421724516418),(935,14757800630218742456338),(936,15052948535398095282194),(937,14499708363666732302394),(940,33539064479766),(942,3318097),(948,972895730300346391),(950,3318109),(952,3318111),(956,756685010740740136),(957,1026900988382969956),(959,109960961769604),(961,954843394345042004),(966,864771401797632064),(969,1134987379439861884),(972,1143994578694602878),(973,963850593599782998),(974,1035908187637710950),(975,1008886589873487968),(976,810728206269186100),(979,657604719426961424),(984,1139511872942645421),(1002,9335043413626075128008),(1021,65289927250907729248911383),(1022,631425893227580086235621040293),(1025,454914145604214861),(1038,486444288650321940),(1047,77078356066362584630313108),(1061,626465669925708559064981733510),(1074,486444289657053225),(1087,454900949786730537),(1089,138542827675701),(1091,2150098842092411620113824656441348),(1093,17613609731752801004877586598912491526),(1095,604183654732200676539210301577),(1097,1117012568181407864),(1099,563005484933193805),(1100,9335178535360200933549),(1101,1116972980930379896),(1105,98964435640381),(1152,1013431976714764495),(1160,463924093772251215),(1161,46732801212438),(1162,69827377741886),(1163,51682885672982),(1165,69825297276990),(1166,1053947328648847525),(1167,5704745013),(1168,9408812373322977894598),(1169,56629546762262),(1170,12885696545),(1171,172881056695185275556332245608118544809988),(1172,5838733332),(1173,140203706269907),(1174,1148541614803321039),(1175,8254898198),(1177,51682885394454),(1178,4161183766),(1179,1148557009039884501),(1180,50583374045204),(1181,9408839395470833500310),(1182,9335115476717939490980),(1183,73752444949314405024301189),(1184,7969952822025367494789),(1185,32988906012701),(1186,35737685082141),(1187,134702322122872),(1188,1134995625105686592),(1189,1053948428495978658),(1190,60480052568134),(1191,1148557009576755388),(1192,1116981226327769152),(1193,17047691390),(1194,66497118752335100499361832),(1195,12950091770787864870978),(1196,1013431976714764489),(1197,1148557007965880501),(1198,1148557007965921461),(1199,9408893446913168605346),(1201,1148555360443547841),(1203,1139547611432943800),(1204,9076811512942943682710),(1205,69826371108947),(1206,73752592536779443454714057),(1207,1148557009576886460),(1208,999917878962102407),(1209,69827176415297),(1210,869298094524932256),(1211,3557064724),(1212,139103590645948),(1213,139104663568468),(1214,139104663273524),(1215,2150158270771006118241827568320546),(1216,9408979019702189138082),(1217,1121520016703291573),(1218,9002983995453285007446),(1219,9002970478057333629075),(1220,869299194305118377),(1221,7933005284632488460420),(1222,1139548159443902652),(1223,1139548159443738805),(1224,9003002017000365129797),(1226,136903627808952),(1228,139102986543292),(1229,139102986403949),(1230,69825498669118),(1231,9335052421375286984858),(1232,9335065933273479381197),(1233,46733808001044),(1234,1148557008301629628),(1235,1148541614534820000),(1236,292763116192899092),(1237,35737684910100),(1238,563017030140600349),(1239,122609976541310),(1240,8411985542729007595540),(1241,4026966036),(1242,74357940935342691024781490),(1243,121504424476732),(1244,69827377725500),(1245,69823350833184),(1246,69823350849574),(1247,572025878327337013),(1248,68725651243059),(1249,45633759518740),(1250,12818202662),(1251,572010484829143110),(1252,13540387581146570522690),(1253,274854729019115366590001463342),(1255,292763116058705949),(1256,1148557009711120606),(1257,981897982156210240),(1258,2150098843603384418178676142686212),(1259,9335106447525834768546),(1260,4026966052),(1261,262473514794756239832709087236),(1262,67627213692964),(1263,4161183782),(1264,454917442998018089),(1266,454892702644117542),(1267,54431530385428),(1268,76473634987712128990462130),(1269,8523227183),(1270,563000536660975669),(1271,1148555360443678935),(1272,53332622934081),(1273,1148555905367113890),(1274,69825498636358),(1275,9076784491345179459734),(1276,12080291861),(1277,114905475416096),(1278,69827377856604),(1279,14647012050793696116740),(1280,414377898519330836),(1281,869298093920936096),(1282,22542136033297),(1283,10133946406),(1284,2576168109073645555588336466624546),(1285,10805764116),(1286,563017029805252677),(1288,5704687652),(1289,1026930671908069381),(1290,6644285478),(1291,563009333223923732),(1292,68726725247027),(1293,90716957876292),(1294,10804690952),(1295,8633945525140149616802),(1296,68725651431484),(1297,563000536661000252),(1298,139646433239073),(1299,382843355278901268),(1300,13422469141),(1301,46732801359908),(1302,53332622835777),(1303,9002857884215941685285),(1304,69825297104947),(1305,572008834085142566),(1306,436895898602283028),(1307,5839142982),(1308,436900846605959197),(1309,53332622934045),(1310,5839167558),(1311,864741711694938176),(1312,122602056810528),(1313,963849490866184201),(1315,7121298999747529801873),(1316,9999482902),(1317,10134659104),(1318,1148557009711120574),(1319,12818104342),(1320,3557081110),(1321,5132066194593456424918249085501574),(1322,47833453740054),(1323,572010485164728352),(1324,29139205685253),(1325,563000534983155732),(1326,5839044646),(1327,9371909852130196578344),(1328,810716658913746996),(1329,9261364533069014925476),(1331,8191075027140792705166),(1332,81919790981202),(1333,563017030140862524),(1334,9076811516241478590614),(1335,292766963879641105),(1336,311992929939422362203222278210),(1337,1008885487810977801),(1338,1013431975908450337),(1339,90713736257556),(1340,8302025743849005645984),(1341,990910679572709445),(1342,9002984003701568995476),(1343,68723839205405),(1344,572025877857533981),(1345,59380406312996),(1346,73752408055826257605591188),(1347,68725315903517),(1348,609133602681335011797570863156),(1349,495452589698629654),(1350,579414276066945884368210755729),(1351,8633945524590595031185),(1352,631420149317263367007408242848),(1353,7674638264415596716168),(1354,562996688168656916),(1355,8302003217603390636168),(1356,1121531562246709432),(1357,74357239914028594649227462),(1358,9076811514592278274246),(1359,109960826789897),(1361,9002857885867424759829),(1362,1148555360443572414),(1363,869295895300382880),(1366,2576140873485644109582156943425570),(1367,463918595072901142),(1368,8302025743848334500000),(1369,9335065929974206242976),(1370,1139548161054310509),(1371,8633945524590595031200),(1372,1013431976446255264),(1373,1013428677844271264),(1374,1013428677844263072),(1375,16711843924),(1376,9076870067985174544455),(1377,73751411801025943633567877),(1378,68009752068147399820951688),(1379,1139548161054646460),(1380,1148555360443621598),(1382,8449437547608159715461),(1383,60480052568102),(1384,9408852906269715611798),(1385,9335151505515361108132),(1386,56631627399206),(1387,8781650092566125265041),(1390,70730462351584870983368866),(1391,76473561115161943271424148),(1392,9335106449725394895010),(1393,69827377872958),(1394,9408947485158747242658),(1395,1035896640617586749),(1396,1135033556780195901),(1397,138551887405117),(1398,1148555360443547711),(1399,1747442840008957956),(1400,77078097852481245260644514),(1402,2150145892881844370974053398265860),(1404,46731391901704),(1406,9076766473646993752159),(1407,1148557009710989502),(1408,626471412766105104374633504936),(1409,1787965338231693316),(1410,60480052543529),(1413,1270064574820999191),(1414,9335043399330074755220),(1415,17594132267013),(1416,60480052568105),(1420,9371927887426608054398),(1421,3221561379),(1423,34088216174613),(1424,9408974506756511072358),(1425,490942942623146004),(1431,4160929811),(1432,507923),(1433,572010485097168925),(1434,572010485097603104),(1435,140204712845502),(1436,1148557008100319422),(1437,121502545199136),(1438,77078171589914098054824056),(1439,5570543638),(1440,1139544860908814523),(1441,2515281252579394438835855339831324),(1444,140204712845505),(1445,1703885830509216145507382959587332),(1447,108313439215748),(1450,1067478469435760805),(1453,56631426072617),(1454,56631627399209),(1455,9408812373322977894601),(1456,76473561074627897156280521),(1457,1117015317564457080),(1458,122406174359337265258348548),(1462,27490542338055),(1465,7674750854956036792455),(1466,121501739794452),(1467,1148524020469465248),(1468,15301705763),(1470,16912310332),(1471,117268165960611931365933084),(1472,27491079413798),(1474,8389484636),(1475,311992928795602618697247981602),(1476,869298093987987519),(1482,67076786634811),(1483,68725651243067),(1484,68725651234845),(1485,9408965508355497582782),(1486,9002984002601856040981),(1488,69827176046639),(1490,8523702366),(1491,3288719382),(1494,8707800048278948495422),(1497,2150158272886700134584117446852640),(1499,9999482888),(1504,9003002018100078518420),(1505,105558821044245),(1507,13422567457),(1508,37480722203628425615786028),(1515,262462633281657466569179283472),(1517,32039854998555396720312336),(1520,56629546868774),(1524,25390246427773483916345350),(1525,9076798001594171465878),(1532,2751750152),(1534,46731995906053),(1536,563005484933226573),(1538,68725651284027),(1539,1148524020469465233),(1541,1004420927289540672),(1543,59380540940324),(1544,2150185509683442860682403876225028),(1545,56631426277455),(1546,8523358243),(1547,869298644079050780),(1549,1459212464192790532),(1550,1135026417539129468),(1551,1135029716073300092),(1553,139651466641510),(1554,17046683750),(1555,59380540940356),(1556,184724061036560),(1557,55531578957860),(1559,168797668150216573936684183447023231483908),(1561,454917444675936324),(1562,69825297129531),(1564,140203236507838),(1566,131398552559657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754804,get4 s2754804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a368c3d10a15 0x151434086d10b4a 0x1b5633d86928da3 0x97430a81f913ae) (w 0x25c21880ab04ce 0xec36888b514a6 0x3d423a847707e6 0x122c02f86cf0efe)) (q (w 0x1924228849b091e 0x2ae45888010cb6 0x1a0c30ac4010aa1 0x1ffc03784df0aaa) (w 0x2bc2341c87d115e 0x79c59c89d1047a 0x13741e187d68d9f 0x1ffc28b85111766))) (q (q (w 0x15421e1c87d115e 0x22dc1e186d18d76 0x229434188b50d9e 0x18c002865b0156) (w 0x22c440088ab153e 0xf0e18d89148157 0x154426a84e517b5 0x22b45888a2d0bd6)) (q (w 0x21f403787d70b4a 0x14342a088b7115e 0x219c45580050156 0x275c2ee86928157) (w 0x126c2a5468383f2 0x15422a5c65b08a2 0x341c246d789ce 0x11d423b83f30db3)))) (q (q (q (w 0x1b961988ae48dbf 0x1bae27382ef0d15 0x1c7e28b85110e95 0x1d3204cc2430131) (w 0x26f23aac5170a22 0x152c452475b8c3e 0x1f5a2a5c0ab000a 0x133c2aa475f95f2)) (q (w 0x1d8e13c82a88ec3 0x1d9648480171631 0x152e055875f0a95 0x1b7a3afc5411191) (w 0x1b7e29c853f176e 0x114424d85411212 0x1dde324831b0ebe 0x1e1e228849b08e9))) (q (q (w 0x14343bb8a33135d 0x16944564777800a 0x22fa3d7c0050f4b 0x6cc3d747bf8b4a) (w 0x21d436f47778eee 0x192443484510936 0x152c05580050eee 0x1b7e26f85508157)) (q (w 0x152c055850d0da1 0x2a3411e8a1e8157 0x8d60b68a8f046a 0xacc4588801153e) (w 0x994196834e8a97 0x22c4400845f060e 0x1ebe21085548eef 0x144408d857509ba))))) (q (q (q (q (w 0x1ecc35d85510a2e 0x152c3bb88b7046a 0x22c443e8abf115a 0x265445588af1002) (w 0x196c05582b30b4a 0x96c0fc454b800a 0x5fc14b457584ca 0x79c19347778306)) (q (w 0x234e2ba834e913f 0x143400286d1157d 0x2ac15989950a96 0xe2424a40ab800a) (w 0x62368c0fb0a97 0x8d43d9490981ea 0x1f0211ac8011162 0xacc11a491984da))) (q (q (w 0x140558165124a 0xe541cd82a28157 0x24c6177833e8547 0x25024b0c0f306c9) (w 0x14fc245496588a2 0x3cc4844993872a 0xfe618d83f89213 0xa621b4c5c706d1)) (q (w 0x281c24645c79586 0x26be16b8ab4932f 0x2ae00285b30155 0x24da4e6c66b0d41) (w 0x229a4f1c5db0a0e 0xcc435540ab8156 0x16cc0024a0f8bfe 0x11bc14e40058156)))) (q (q (q (w 0x28b62d988a68157 0xa5a469c1f311a5 0x18dc34985c701e2 0x139c3e640f18c66) (w 0x291617683449467 0xd0a529c0e31529 0x189a532c319013a 0xfd41c24a8d8972)) (q (w 0x2a866098552952b 0x17541ba873b0f11 0x185630a85548e77 0x2aa618c81b90551) (w 0x2c0c555c1bb0559 0x2ad638687090d82 0x2b0e2c981bb071d 0x2a8420183ff0b25))) (q (q (w 0x2b2e12583449543 0x66256cc5370915 0x39c2344adb840e 0x17a42ca4af386e2) (w 0x1a2c334861b0d66 0x2bee174868895ef 0x6a2583c415074d 0xc40444b0986f2)) (q (w 0x1592018c0ad015e 0x2c562998b13884e 0x83c01b83fb0111 0xa7a01bc0a9015e) (w 0x176434840898c9e 0x12ea1fdc64b053f 0x26da58bc65d0bee 0x172c2bc49b785ae)))))) (q (q (q (q (q (w 0x177434b4b198ad6 0x123c20983a6963b 0x2c9e32d8966964b 0x2ca6553832706a1) (w 0x6a2595c6530531 0x2c222c2c0410b0a 0x1ccc1ba4b0986f6 0x84c0d44b2d8d6a)) (q (w 0x110c57e4b458536 0x2d1e228849095fb 0x1de25a6cb0908e5 0x11c25a8c0f501e6) (w 0x9641a64b5388a2 0xde42384b5782da 0x128c5a64b598946 0x140c34b4b4d8536))) (q (q (w 0x134c287855096cf 0xbb4373834496d3 0x127421d856496d7 0x12c425c846496df) (w 0x5e40bd82a896e3 0xd7c1ae8a3696f7 0xd7c07484669707 0xac44ba4b8b86b6)) (q (w 0x119c07187d292eb 0x11c401f84748fa7 0xab25c7c647171b 0xbbc5404b918366) (w 0x2e4e0ad85549503 0x56c5cfc0e1022d 0x2ea60b381169747 0x15725d5c5ff0d5d)))) (q (q (q (w 0xa725d7c43b093a 0x11042b14bb18342 0x13632e804c9767 0x271a564c65d1591) (w 0x2e525dac35f06ba 0x9cc3134bb9858a 0x2ef61b0835f1777 0x2efe1af835d090d)) (q (w 0x17f45e2c5310d5d 0x26a607689a89797 0x192c5634bcd84e6 0x2f3e3308490958f) (w 0x2f461b0835b13c1 0xd861b0835d16b5 0x20b25e9c37908ed 0x1aba5eac3610b6e))) (q (q (w 0x150c3574bd98a6a 0x9cc4a14bdd8bfa 0x2b7e3268ade97bf 0x283a4a2c2731289) (w 0x2e2c4404be38cee 0x2f9e18d833c97cb 0x12425f6c42f0ac9 0x123a5f7c48f0826)) (q (w 0xa625f8c65b0936 0x2ed44444bf38566 0x2fde18d833e97eb 0x250a5fdc15b1251) (w 0x2ffe139894385ea 0x300e23a83f308ed 0xd0a046c08d08e9 0x17a42c94c09849a))))) (q (q (q (q (w 0x304e0b78564981b 0x123a60cc10d15a1 0x123202fc48b00be 0x17a610c10d0742) (w 0x30b632d84510936 0xe12618c4370acd 0x2fca61bc5d90bb6 0x4141554bf38c92)) (q (w 0x30fe28a83c29877 0x2a12620c0d10511 0x19445e94a8588a2 0x2d863268b6097a7) (w 0x1252621c4510932 0xbd414443a18742 0x311e1898baa988b 0x11d2307c60f06a5))) (q (q (w 0x17a265c4cb098e 0xcfa624c6330c76 0x31361778c4b82b2 0x3112627c52f12e1) (w 0x14b45b74c4584e6 0x25d6184897498a3 0x194c629c1a10535 0x315e037811c98ab)) (q (w 0x14b42ae4c5981c6 0x169c5ea889098b7 0x19ec2ba4bd590fa 0x5760ae834498bb) (w 0x159236ac5d90da9 0x8dc30c4c5f8a66 0x318e292899e98c3 0x3196293867d0999)))) (q (q (q (w 0x104620784110d5d 0x11c4633c63b0d21 0xfb632683ed07e2 0x304a1f8c31b0555) (w 0x115c02f4c138a6a 0x27b626f89ec98d3 0x31ae17480d11365 0xcfa636c1c30b71)) (q (w 0xe9c2454c6f82c2 0x1046208861898e3 0x27da5a9c37916a5 0x115c24749f788ae) (w 0x192c33b829e98e7 0x31d611685f4853f 0x31de281864d08e1 0x2e263cc503126d))) (q (q (w 0xba419f40b98a62 0x31f649982ac98f7 0x4c00680170f05 0x9f414b48c39186) (w 0x97e12a825e98ff 0x32061f384b1078d 0x25fa396c6610e59 0x2b5a641c31f0642)) (q (w 0x5c45bb442b8856 0x8e60b8823895af 0x1b12511c4df1445 0x299a362c45501e6) (w 0x115c6314a67818a 0xb4c0964b7789fa 0x18ec31a8aa498c7 0x109c2198012990b))))))) (q (q (q (q (q (q (w 0x24ce49982aa990f 0xb3c0fc4c89820a 0x322e34a86910436 0x2d4a443c8870511) (w 0x115c56c4b538ca2 0x17942c34ad98cbe 0x25b6280896c8bcb 0x1bd40848b6d0335)) (q (w 0x323638687090d82 0xbcc14382070d19 0xab402a8486991f 0x4141564c918212) (w 0x325628a89169927 0x259264bc313067d 0x58436b49658932 0x32662868af68daf))) (q (q (w 0x121264dc159022d 0x25ac2424c9d8a1a 0x327e2ed896e92d7 0x328632f852d15fd) (w 0x328e0bd81790559 0xe241cc85991025 0x201c24e852f091a 0x5e465180fb020a)) (q (w 0x245a652c7ff02fa 0x5e46494ca7820a 0xac43f64c9382f6 0x16bc4de80050fea) (w 0x2dec1898b37104a 0x1ffc6518105100e 0x3294405817b02f2 0x114424c8bd29017)))) (q (q (q (w 0x328e1898b3697a7 0x17dc652c65d1499 0x2cdc08288069953 0x5e41568313104a) (w 0x9ac4694cab82f6 0x5d4184834f158e 0x234e405864f1032 0x2dea655ccab16f5)) (q (w 0x31741a74cad8626 0x202c40c817511a6 0x30543fa8cad0612 0x143435741759956) (w 0x1252405c5e90feb 0x234e35988198c76 0x317633585150d41 0x167264ac1051929))) (q (q (w 0x16762f4863b0a96 0x324c40385411871 0x30544128b7b0626 0x1abc2ce86ac9957) (w 0x150432f817d02f2 0x2dec1898c93100e 0x5ec0bc82ad01f6 0x201e60a88250b3b)) (q (w 0x201e4038cab1025 0x72a3ffc5a70ffd 0x55c08e41cb88aa 0x1d1c38d825296f7) (w 0x16640378407071e 0x5e458d8bf90b2a 0x7940ef817d0006 0x16c43f688071926))))) (q (q (q (q (w 0xdca0efc7ff1026 0x1d0439a870b088e 0x16642e68407071e 0x189c5bc857d0b2a) (w 0x40bd81790cd6 0x1fe40be81770006 0x324c0ba8821102e 0x1ffc40981df101e)) (q (w 0x1ffc2ce88128003 0x287a000c001104a 0xe5948aa71522 0x5dc14580e10f91) (w 0x60bd80010fe2 0x266a0bac4df08c9 0x34453d417785ae 0x5ee2ff8ae082f3))) (q (q (w 0x13da0bec40f0acd 0x14544f841df87b6 0x10ec251856683cb 0xffc30e89c684a7) (w 0x10742a9440f85fe 0x16760b3834489ef 0x1ab238dc4410ac9 0x1cfc39947358cd2)) (q (w 0x1f26322896e8e7f 0x2fc23c3c6470f0d 0x127462747ed88a2 0x1fe624c8b528fe3) (w 0x2d623ffc26d180d 0xfbc1f648078ca2 0x1b5632586d487db 0x1f52407c5bb1901)))) (q (q (q (w 0x128c42547d589fe 0x72e00a81ca9027 0x3c240bc4e91801 0x193c58040f18c52) (w 0x1a0e32786829043 0x2d32412c15b1471 0xf6c401484b8426 0x225e1ed88969007)) (q (w 0x1b3a112c4e90449 0x195442546cf8cbe 0x266e0c789769097 0x27c626884dd078d) (w 0x2d924f0c56b13c1 0x275253dc00101be 0x88c16080b50106 0xab40e6828b050e))) (q (q (w 0x40d9827313be 0x7340ff828693ab 0x27560d9827313aa 0x9cc4ea801f0515) (w 0x15ac0d981cf17aa 0x2c442de89d5831e 0x2c063c885f49523 0x2cb258dc1970515)) (q (w 0x2dd43484b298002 0x2d362d98866965b 0x2d4e22680ff090d 0x15842b1843b0951) (w 0xb0416182a896b3 0x285650a859496cb 0x4625bac2270446 0x19dc0264b79820a)))))) (q (q (q (q (q (w 0x15b6476856c97e3 0xc362ee830d0d2d 0x2fe621d84a30ab9 0x47408d80b517d1) (w 0x3fc2424c018002 0x1c2c3b9851e980f 0x258607a8960982b 0x258423c83ad08e9)) (q (w 0x41c13d82ac875b 0x13a45068462989f 0x324e0fe819c9903 0x31f2655c6f30339) (w 0x18143594cad820a 0x3400b87a6995f 0x1582658c7c10026 0x14b424a417d82fa))) (q (q (w 0x125c63b4cb38cbe 0x32de1968aa4996b 0x1a2a25cc4b90e9d 0x58c5654cb985da) (w 0x15c02c848c9597 0x53e0b7814e9977 0xe42497c92f0d45 0x146c4bf4cbd8e8e)) (q (w 0x1a6265fc0010a32 0xf6c2a8469984ea 0x450443db8aa6 0x2ab60008aac9413) (w 0x1ad2445c0011115 0x435c46b58002 0x2bd60008af48d73 0x27fa361c0010d85)))) (q (q (q (w 0x436049ff8002 0x1c36000870c8d83 0x1c22387c0010e1d 0x435f47098002) (w 0x1c1600087048d7f 0x30420f6c00103d9 0x44bf4c118002 0xe4e000839292ff)) (q (w 0x2d0a5ebc00117ad 0x46174b438002 0x2d2e0008b4a985f 0x2e1a5f4c00117d1) (w 0x45814b878002 0x2ad60008ab49607 0x221a641c0011905 0x464648878002))) (q (q (w 0x1b0438081bc8003 0x3306360870c991b 0x15ec2ebc3e30bad 0x330e0c7856b13c2) (w 0x1b1e03886b50d8d 0x66c662c6c10df1 0x259e24f89668337 0x196632b865911f9)) (q (w 0x5c00680130f3d 0x1b0c1e34cc791c2 0xd1418a83929993 0x188c2ca4ccb867e) (w 0x277a667c2ad199b 0x1422668c1b90642 0x142634986970cf2 0x2932669c18f0515))))) (q (q (q (q (w 0x3843ec417b82f6 0xa2466bc0e919ab 0x1c1c3b384f099b3 0xa24014819a99b7) (w 0x7d4187419b850e 0x143c3a64cdd83de 0x89c2f94cdf8a26 0x11cc01983b299c3)) (q (w 0x6ac5604ce386f6 0x33961398c3a9583 0x3392673c18f1401 0x169c4584ce98626) (w 0x1d343a1839099d7 0x1724327869299db 0x6cc15445c98b86 0x33c60d981d099df))) (q (q (w 0x1a8a677c27319dd 0x1bc48c4cf3955a 0x33d60b285549233 0x32b267bc0e90231) (w 0x246441f4cf98366 0x246641f824119e2 0xaba4f2c1b313c9 0x4145888cfb8d3e)) (q (w 0x26ca67ec1b319f2 0x9ac48c4cff85c2 0x34060b985669233 0x1aaa681c0e10519) (w 0x14546564d058cba 0x246467588f69a0f 0x3426002885a9233 0xeda65ec6c31979)))) (q (q (q (w 0xfc1c14d0b8e1e 0x343e22686269a1b 0xfe01f80c706c9 0x344628a810507f1) (w 0xbbc42d85c91209 0x9041a289cf05ae 0x33222e4c91910ea 0x13ac3a6485b8802)) (q (w 0x59c1a144d989b2 0x273e51882a8920b 0x41459fcb3f146d 0x32d62288cb49a27) (w 0x140c32684511719 0x345e24082ae9a2b 0x8242bd4d1995aa 0xba419e4d1b840a))) (q (q (w 0xb64172870e9a3b 0x6cc5f089bc9a3f 0xe3c36187469a43 0xe340848aae9a47) (w 0x19b426b8686955f 0x349e1898bd89a4b 0x2f860d98be10551 0x34a60d98d1919f1)) (q (w 0x34ae3148637052d 0xaba696c50d139d 0x5642e44d2f8366 0x17263f2891910ea) (w 0xc6c6908d17139d 0x1c3c3cb47e58366 0x18603083a690eb 0xa1a48cc66b0d11)))))))) (q (q (q (q (q (q (q (w 0xba44ec4d17831e 0x9340b189ba9a63 0x34d622184649a67 0x22c269bc05b074d) (w 0x4146844d398b6e 0x5940e7811b031e 0x10fc47687c100de 0x172430c88b10b5e)) (q (w 0x20fc0d985c30b8a 0x22c23e0c8f71a72 0x35455a483f8876 0x1f0447048b181ca) (w 0x238658187088f83 0x170c2e2883f0c31 0xf40d345c38b92 0x33ac2e187c0807b))) (q (q (w 0x170e07e8116834f 0x15e22e2c6c30ea1 0xa1a2e4c57d15b6 0x17ac35047c184ea) (w 0x125c2af483f8a2e 0x135c1de48ed8a5e 0x2b6e35f878091ef 0x33ae0c883710af9)) (q (w 0x6d60da838d15a9 0x2f02684c2d717ed 0x2c0c08b4bc18c9a 0x34ee18b813a9a73) (w 0x29e269ec22d0e1d 0x1b43604a79893a 0x1c240d889fe9a7f 0x3fc08186c29a83)))) (q (q (q (w 0x19bc17086889a87 0x351e18986ae9a8b 0x31ea6a4c2d70d2d 0x139c51d4c7b82ce) (w 0x353658182aa9a97 0x414025804914a9 0x158421e84a894ab 0xb240924d4f8ac6)) (q (w 0x6f438286fc824b 0xc7418b870c9aa3 0x35562228c809aa7 0x18626abc66114d9) (w 0x186c2ca4d598882 0x3576269897e9ab7 0x1fd23d7c4e30f5d 0x6ec55747f58626))) (q (q (w 0x8a41188594955f 0x277c0e282869abf 0xeca0e2c273067a 0xbbc6374d61883a) (w 0x1a408181189ac7 0x12c02a81d09acb 0x74a6b4c3911acf 0xe342434d6b805a)) (q (w 0xef26b6cd430d86 0x1cf41e383750962 0xdb461984629adf 0x188c2fa85949867) (w 0x1e5c15782ad0636 0x35c60828d6d0366 0x273225ac4b50c4d 0x146c2418d73880e))))) (q (q (q (q (w 0x1d243b584f49aeb 0xf1c36580709aef 0x1b0c6b384869af3 0x173c3444d679a86) (w 0x35f607187cc9af7 0x2c4462785bd1991 0xefc3854cc98366 0xe446278741038e)) (q (w 0xdc452a8cc9197a 0x119c5bc8b7107c2 0x28dc2028b8308ca 0x33260828917088a) (w 0x27fc18c831b1601 0x2c060da8d291622 0x35c07384051979 0xabc19c81d09aff))) (q (q (w 0x35fc0e481b100d2 0x332407380d71602 0x111451b84051706 0x35e2580c105122e) (w 0xf841b8816314aa 0x119c4948b7916e2 0x28dc2028b8308ca 0x35f40828917088a)) (q (w 0x1f42580cb01107a 0x350c4f84d798612 0x11942a48513022e 0x1a408c4d81888a) (w 0x121c02a81ce9b07 0x1f4a6c2c10300d2 0x1ca419147d386b6 0x8c434f82791b0f)))) (q (q (q (w 0x34a458882ad0d72 0x41448b81b3036a 0x362666480d701ce 0x30cc3828cbf1b0d) (w 0x9e40e8818b0446 0x1a46c282af0c46 0x36246bf81b11922 0x245c2228a371992)) (q (w 0x332407187e3020a 0x1f4e58084450fa6 0x9ec0ab81250185 0x1b2c36180711662) (w 0xdc452a83c70dde 0x24a45bc8b7107c2 0x28dc202846508ce 0x4960828917088a))) (q (q (w 0x35ea365c32d17e1 0x2c0628c8c831a36 0x20b441e8d7d0249 0x16bc45747d38fa6) (w 0x1b44ed88eb17e3 0x4142438119080a 0x119c5b8835b07c2 0x329c3e9844508ca)) (q (w 0x32fe1ec85549867 0x359c3618c931b09 0x163c3134d678df6 0xabc0d88cbc9aff) (w 0x1f446c4c31b0fca 0x1014258851f01c6 0x359c3be8ca7090e 0x39c06b8105177e)))))) (q (q (q (q (q (w 0x111414187d31866 0x363618d86a29b17 0x7a44398d711979 0x362c2a489f10392) (w 0x30cc07380d71ace 0x10145df82830fa6 0x329c2228105090e 0xfec33b87ea9ae3)) (q (w 0x363e5e18c329b17 0x121c2028bbf1b11 0xee46b74d89888a 0x363c6c4851f078a) (w 0x1df46538487080a 0x35c0828bbf1ace 0xa0c3e98c3301ce 0x7fc0e94d6f888a))) (q (q (w 0x362633782f9040a 0xe346c28c931ad1 0x1c7439186b50dee 0xdd237bcd670e8e) (w 0x363c0b3855507b2 0x2efc6b3873d1ade 0x30cc07380d7020a 0x35c423182830fa6)) (q (w 0xbe43444747888a 0x13d42e081eb03c6 0x36120f5c76f078e 0x333227acc91145e) (w 0x6cc15782ad0d3e 0x1f7c32984f5197a 0x7ac2748a2f982e 0x147c40783330dee)))) (q (q (q (w 0x1df424384050962 0x11141418bbf1ace 0x39c06b80e301a2 0x147c4fe8a2e83d7) (w 0x10141ba83b907c6 0x359c3be873d090e 0x11142318283177e 0x35c07180d103d6)) (q (w 0x324c0e841eb81ce 0x137c3664a2f839e 0xc8a649c4cf13e2 0x188c13c85950462) (w 0x1ca40d982af055a 0x194c27a86b9197a 0xccc2438c170fbe 0x1a3408a8d8889eb))) (q (q (w 0xf8c27a85550d0e 0x3441ba86f707b2 0x2efc6b3873d090e 0x324c23183330506) (w 0x1d1c19981eb0a2a 0x2efc24384051ace 0x38c07380d7020a 0xa0c2228ca71866)) (q (w 0x8c59441158fa6 0x101401189da83d7 0x47227ac4870232 0x11946c085490046) (w 0x13d237bc44508ce 0x119c1f0891716e2 0x4143a3c44508ca 0x1f4c41e882d13b7))))) (q (q (q (q (w 0xaba5dfc1150fa7 0x324e4978c338b22 0x32f43b9851f0636 0xc8a3b9c4050d72) (w 0x1ca439282f903ba 0x2efa666c6b90d82 0x21ca08ac1151afa 0x2efe2dd85c115f6)) (q (w 0x1c8a6b3c2e70519 0x13d20f6c2fb03da 0x13d61ad8859020a 0x17042df82770c4d) (w 0x7ae08c874703d6 0xd6c6b280ff1651 0x2dc46b284f503d6 0x119423383e106b6))) (q (q (w 0x329c08a8cc9088a 0x19ac6aa83c683d7 0x7aa27ac5190a36 0x2de20f5c11513f2) (w 0x7ae0f580e700da 0x1f4a391c1670aa9 0x4540f5882901d2 0x1d1e1768d7a822b)) (q (w 0x197430283311499 0x332618483568fa7 0x286a6b2c0231ad5 0x1c5634b87150b96) (w 0x74a2a3c01f0a8d 0x189a0e9c01f0052 0x240a50dc5c10b7e 0xa326b4c5bb13fa)))) (q (q (q (w 0x249a6b5c18905ca 0x35be0c782730312 0x35c633982c10d49 0x1f02569c64b15a5) (w 0x6344bb47c185c2 0xc643844d7b81de 0x362632e8cb69b03 0xb2e15482cb0c4d)) (q (w 0x23ea366c6cd10b1 0x29dc49e4d8f8b4e 0x29de2ec897905ae 0x36460c482f10519) (w 0x1752061c1070185 0x36563468d9387c6 0x2cba6cbc1b30b35 0x8c0e74107820e))) (q (q (w 0x2cbe62786c3005a 0x36660d985a111f5 0x1aba6cdc1b30721 0x16642f48623138a) (w 0x215a6cec1b31b2e 0xc9a6cfc8550b42 0x69c0fc4327834e 0x252e0d3894a83f3)) (q (w 0x287a3fec1a70ff9 0x69c55b4a1f834e 0x257e0d3895e956f 0x2a3a48ec1a71239) (w 0x69c56e4a8f834e 0x2b860d38ae095bb 0x2bc24ebc1a713ad 0x69c0064af1834e))))))) (q (q (q (q (q (q (w 0x8460d38210801b 0x4a12cc1a704b1 0x69c00b4013834e 0x1b3e0d386ce802f) (w 0x1a0a25dc1a70975 0x69c22f4683834e 0x1b660d386d888bf 0xa2bac1a70ae9)) (q (w 0x69c44f4003834e 0x2c5e0d38b16913f 0x2d5a151c1a70545 0x69c6454b57834e) (w 0x97e0d3825e9917 0x5ea643c1a7190d 0x9e4165417b834e 0x21843658856834f))) (q (q (w 0x2e1448142cb908e 0x1c6e0b8871a8d97 0x2e526d0c5a111b9 0x343d04b958cde) (w 0x369618c870c9b47 0x1a225bfc6bf16fd 0x5bc5d94da78c3e 0x36ae00b87929b53)) (q (w 0x10cc2138c87001a 0x5c009879c990f 0x351c68c4dad801a 0x351e58881b30bd2) (w 0x287a0f5c1c303d5 0x9cc6484daf8bfe 0x9ac5538adc9b63 0x36be6d7834e9b67)))) (q (q (q (w 0x1f726dac1710fb9 0x38c3f54db781c6 0x5c0098da29b73 0x1ff413e825e9b47) (w 0xc243bb82950532 0x227c4c447fd8c9e 0x262632783090eee 0x36ee00680170ef1)) (q (w 0x2eaa6deca0f15e1 0x37064eb8dbf8662 0x1a326e1c33103f1 0xba43464dc58b9e) (w 0x372630f82869b8f 0x28da6e5c5b71169 0x372c4214dcd880a 0x340098daa9b97))) (q (q (w 0x373e2c781bc9b57 0x374616c82e50e19 0x1a2a6e9c2ef0f99 0x2b526e4c5771b92) (w 0x2a9263ac94d18ea 0x32f432e8055149e 0x16dc3eb4a4f8fc2 0x119407181151bab)) (q (w 0x35b45274dd7888a 0x1f7c2d787d6949f 0x60c0bf829a9bb3 0x18dc1988afe9bb7) (w 0x32ba6eec29b13ae 0x1aba657c65d0662 0x29546174ddf8bd2 0x2f5408280e70236))))) (q (q (q (q (w 0x13742a484df0962 0x1bda6f0cdd70a26 0x37044ad46f797aa 0x1bde6f086f69b83) (w 0x30562228dcd1829 0x375c2748bd50962 0x13ac60a4dcd8fd2 0x375c2588dcd09d7)) (q (w 0x35c5274c1597aa 0xf843be846701ce 0x4142028d770a3e 0x12c422287dd147a) (w 0x13ac33b86811bae 0x30545ea8dd70962 0x25405344eb8dee 0x196032811a812b))) (q (q (w 0x7e2053c4ed0fb9 0x276a12bc25704c2 0x373c3134125824a 0x147e1f0846684c3) (w 0x22840f58db90249 0x9ac1a944eb89d6 0x154c0318d608def 0x1054354477d823a)) (q (w 0xeae1d5841313b7 0x293e29d854313a5 0x275c12b85ff0c31 0x1a4434983ef060a) (w 0x95e32786770bb6 0x3400b80130031 0x370429d8543182b 0x15ea12bc7cb04ae)))) (q (q (q (w 0x2741a04d61830e 0xd0629a8dc0813b 0x2b22275c4eb194d 0x4c6dd4d778a6a) (w 0x325664a84ea9b77 0xabc5808c550fbd 0x324402a82710c46 0x28dc06b80e70d86)) (q (w 0x4542228105150e 0x146c5c184f501a2 0x2c06275866b1aaa 0xd6c62ac1eb0249) (w 0x2c062228b0108ce 0x2c046aaca870f9d 0x21c42d588669603 0x49406b80e71ada))) (q (q (w 0x13d40f584450562 0x2c046aa84eb1706 0x2243f444f5822a 0x305c6da829502fe) (w 0x2265e180d101c6 0x2240f58bd50249 0x3152044cc9509ea 0x224424812593f2)) (q (w 0x1a7419082608113 0x3152130c2ab055a 0x4945ea82b11786 0x329c08a808917aa) (w 0x6f438183b68113 0x16441168055022b 0x1114243892f055e 0x7ac275831b0a36)))))) (q (q (q (q (q (w 0x16441168114824b 0xc6c35389cf080e 0x1114241805303d6 0x1b0a08ac4eb122e) (w 0xd121dbc0d701ce 0x41409244f583fa 0x245e11885f2824b 0x22604481250229)) (q (w 0xcf208ac207050d 0x158a092c6a319c2 0x2e8419e4b01885a 0x189c2c783909787) (w 0xaac380869d0e8a 0x146c2408261055a 0x9cc27581eb147a 0x329c04484451b62))) (q (q (w 0x9862ba83528113 0x13ae15881711b65 0x145418d88df10e6 0x170440d86a10d46) (w 0x7ac044883d0b7a 0x1c0627687e28d3b 0x1a76044869d10b1 0x119c47580d11655)) (q (w 0x8c5bc4745826a 0x9ec44a83c50ee6 0x121c2df85c10c4e 0xb5c3a28461088a) (w 0x16ec343868909be 0x1704313827110b2 0x1d1604485bf088a 0x119c47580d118a5)))) (q (q (q (w 0x35845944b2b826a 0x314e068802b0536 0x1434483881b1b81 0x325649c8c55899e) (w 0x240c3278b2b18a6 0x22541dd85bb0e8a 0x1a7442c81eb107a 0x1704313827b04e2)) (q (w 0x1d1622280890b7e 0x4d4595865311d5 0x1d1608287449657 0x16ec343846116f1) (w 0x2a8a629c0890b82 0x3154657846513ae 0x314c48186770c9e 0x121c1c6804b11ea))) (q (q (w 0x241c40d87450212 0x9c4595850d0d3a 0x20f42df85c10c4e 0x22442c844503d6) (w 0x16ec38086868e8b 0x29a43fe47018b82 0x1c043668903099e 0x20f4222874510e6)) (q (w 0x1a74483885903d6 0x194c5d846cd8112 0x344230813511d6 0x2954011877288c3) (w 0x137c23084670232 0x16ec344868705ae 0xac44398895078a 0x20f442c8a3d020a))))) (q (q (q (q (w 0x189c13d827103d6 0x16fc22285c10d9a 0x38c3f141eb8112 0x1a740f58903192a) (w 0x7ae653808910b2 0x16fc2e084451775 0x1f9a044c1eb0112 0x16cc42641eb9502)) (q (w 0x11160718018878b 0x1186118820916fd 0x1aba34ec1630235 0x1f9a366c26b1b5e) (w 0x14cc449470182b2 0x1dce2998b008e8b 0x1aba44ac6010c31 0x14346df4a3d8a76))) (q (q (w 0x2a066ee829494d3 0x2a02551c9ff19bd 0x67c0fc4a819bb6 0x2cae14c829504fa) (w 0x12225d8cc8319e5 0x75c0574bbb8716 0x12464641d783b2 0x1b963728af083b3)) (q (w 0x2742578c5dd0f91 0x252a301c6030cba 0x27e451a4c538bba 0x14146d14c558f9e) (w 0x9cc1f84c9589fa 0x2f0e18e8bc2995f 0x33ce27484d712fd 0xab46aac229170d)))) (q (q (q (w 0x17526b6cce51ac3 0xb5c48f4adb95b6 0x36c60828cae9b5f 0x2ba6d9c155022d) (w 0x17740fc4dcd812e 0x369618a8da49b9f 0x7b26ebc0210519 0x37861608ddd840a)) (q (w 0x24a2067c637019d 0x3a465389390a92 0x24e60c68d6e8a93 0x2192108c2370421) (w 0x23a2653c6970b96 0x15ea6b7c5a50b5a 0x12ea6f1c56b031e 0x181435546118c22))) (q (q (w 0x1f843e58ae1064e 0x252a6f2c6770616 0x1ec666483510f62 0x3a4664c16518ad) (w 0x37a60b28a049bcf 0x3c26f5c18f1421 0x222a6f6c2b30612 0x4145284d919b22)) (q (w 0xa340bb881c9bdf 0x37c62ee832682ef 0x37ce3498c53069d 0x37c66548df112dd) (w 0x32926fac30b1295 0xa0c15d46058c0a 0x18126fbc1c3194b 0x1816570830b064e))))))))) (q (q (q (q (q (q (q (q (w 0x26226f7c1b31bdd 0x16bc46d49898562 0x252c1304df99152 0x34009877e9bf7) (w 0xc344a54dfd802e 0x38062d788b69bff 0x5545c44e0391e6 0x38162678a769713)) (q (w 0x2b22703c6d50ae9 0xccc15c4e09949e 0x383619781f89c17 0x2762549c25d1525) (w 0x37bc4564e0f831e 0x13462688bc89c23 0x2cb2709c1590fb9 0xc5c5564b2d8bb6))) (q (q (w 0x370a70ac6a50d42 0x56408e4dc3865e 0x3866299855c9c2f 0x58c08e4e1b884e) (w 0x1b046e84e1d80de 0x14ec2a18dfc9c3f 0x388e49c82869c43 0x46a712c3131549)) (q (w 0x14ec6d64e2780d2 0xb3e167830e9c53 0x2d3a715c189050d 0x191464f4b4f8076) (w 0x259e32d89669c5b 0x1ff268ac4971a29 0xd7c57a47fd8562 0x1b3e2a086ce86bf)))) (q (q (q (w 0x32f257ac35b1651 0x9ec0614b2986ba 0x2cae3bb8b2a8187 0x33b21d6c6550759) (w 0xac4366435d86ba 0x2dd60dc8b748d9b 0x282265ec31f0275 0xb046664a09974a)) (q (w 0x2e3c2d98384999b 0x18d423883f50b02 0x18cc2818691094a 0x30a1fac6451532) (w 0x143464440c3889a 0xcbc34145818626 0x19dc40883311533 0x38be0ac87cc99db))) (q (q (w 0x38c629484fd0ab9 0x1a5434b867b1b9d 0x38ce1898cee9b9f 0x32a23a2c5290e89) (w 0x1f4e33b87d31532 0x2fda71ac18d0515 0x1bc34e4e3782c2 0x38e607187ca8d3b)) (q (w 0x36f44eb8e2d1c41 0x79c32b867717c6 0x193c18281f29c5b 0x58c5d987a283e7) (w 0x9e43844e3b82aa 0x38fe4eb8b2a9c7b 0x1f72720c3d915e9 0x2132721c2731352))))) (q (q (q (q (w 0x29545944e458b5e 0x193c71f4e478a26 0x275c5a081f89c7f 0x18b434a4b418c9e) (w 0x146c594462d8c72 0x2ccc1ff8bda9c93 0x5da725c3db0aa6 0x3fc08b4177831e)) (q (w 0x3936217855e81ff 0x393e27f85071b75 0xb2e28685150595 0x24da728c605129d) (w 0x226632686771132 0x2ca2729c25b06a5 0x38bc4154b29880e 0x14cc04b81509c5f))) (q (q (w 0x13f428288c29cab 0x5b4539811c9caf 0x8441ab4a7382aa 0x141c449421186a2) (w 0x141c60a4e5989fe 0xb9c3f54e5b89fe 0x397e28187d89cbb 0x398616d82eb0e19)) (q (w 0x14642258671097d 0xb7c178870c9cc7 0x176c6338b609ccb 0x39a613a82889ccf) (w 0x1c12735c44d1919 0x323437e844d1436 0x295410282c1037a 0x2de44d982290042)))) (q (q (q (w 0x9cc4bb8ce5055a 0x1ce437ec10517aa 0x1ce6082827312ee 0x1ce4736c5a71099) (w 0x39aa39cc58916f2 0x322463e84850642 0xa32735c10517aa 0x45a27ac2e509ea)) (q (w 0xc0c2ba4e6f924a 0x18163028df09ce3 0xd8a6f8ce3b067d 0xdf41ea8013002e) (w 0xd9c23c4e3b8702 0x4c00686d9002e 0x59c19f46d987aa 0x39d622184849ce7))) (q (q (w 0x12244b580691651 0x40c7134b298236 0x2f6a73bca7b1c4f 0x12144b584070896) (w 0x39e628a84891bd2 0x3840828caf0fa1 0x1f5a73dc7391cda 0x397c2b087d90946)) (q (w 0x12240aa850d0fba 0x12402a811b13ea 0x2f5404481c3191a 0xc841398105055a) (w 0x6240004e7d99ca 0xa1c3f187cd031e 0x61398bd505ae 0x31f4735805513e9)))))) (q (q (q (q (q (w 0x2a7a735c515020a 0x9b408d8e6b0b4e 0xd441a781551b6a 0xc4c190831f0002) (w 0x162473e82bb19ca 0x35407280e1020a 0x2ca2000ce7b0e72 0x11343e780df02b6)) (q (w 0xccc08282cb090a 0xc0c2ba8adc8597 0x140c0b882110616 0xaec41482cb10a6) (w 0x213c3f9897d0b52 0x16240448e7b0002 0x121a000c5a50e72 0x12aa108c4851c8e))) (q (q (w 0xffc61742cb86f6 0x38400087ea9653 0x33a465447398e72 0x141c6d147398e72) (w 0x322c29d85431b6b 0x1fcc6548ac9141e 0x213c507c65d0cee 0x4430808912fa)) (q (w 0x13fc6da40018e72 0x36d622584848e73 0x113460345198a32 0xc840d689de980f) (w 0x2a604880a89c8f 0x345a5b6c10916d9 0x236c2e5818f1506 0x2642541c3fb0d22)))) (q (q (q (w 0x19340bb887f01a2 0x21fc0bc828c9cd7 0x17746fd4179831e 0x37ee34a86970cf6) (w 0x39ee06c80eb0d81 0x399273fc38518ed 0xb9c68b4e659cf6 0x3a060758b1a9cf7)) (q (w 0x3a0e146827717d1 0x24a2742c2f1170d 0x4145d14e8781c2 0x2e461398b909d13) (w 0x2e446eacdd50f99 0x3a2e0828e890fc2 0x14ec4a789810d5d 0x278c3268dbb1c9e))) (q (q (w 0x15b24c0c32d17ba 0x19344a78ac709fe 0xe92746c9e30cee 0x6142cf85a70826) (w 0x293a0c0c0110302 0x2b240c0860513c6 0x11f432e85f70cee 0x36421d2ce8b0c9a)) (q (w 0x18626c8c0e10206 0x45a747c7c70862 0x2b226c8c0e11b22 0x19dc30285f70302) (w 0x38846df46058cba 0x303c6d64e9195c2 0x3a3427f85cb031e 0x1934748894f12de))))) (q (q (q (q (w 0x26041968bdd13c6 0x14ec7448c149d23 0xcb45ee8ae11b7e 0x253c7448e5a9d27) (w 0x2f744f1864d1d26 0x3a243e54e93865a 0x2cbc3cb4e939d26 0xac41a74e958bea)) (q (w 0xc4c4994e9784d6 0x7e429d8dbe9d33 0xc2c18187f31b46 0x3a6e1968bdd0612) (w 0x1abc60d850d0a9d 0x2c4459785e90e7a 0x303c0c88579155e 0x26042b58bd50366))) (q (q (w 0x368c1ea815f1312 0x396c2e58cb11b5a 0x1ffc74684cf09fe 0x2f7474d894f12de) (w 0x22423e89e30c0a 0x37a20c8c32d0c9a 0x21143e3854f820a 0x21841848e970afe)) (q (w 0xac40cf82969313 0x2cbc6948844965f 0xc9419486830c7a 0x19344c483131296) (w 0x26264308309104e 0x380a055c0ab0b0d 0x18f459749899312 0xac474b8df31296)))) (q (q (q (w 0x22da597c30904d6 0x26246124c1b8b4e 0xcbc5ee49898322 0x309634189d3065f) (w 0x32c623a85b70955 0x34a6185832702f5 0x195c6948af1064d 0x17741068618864f)) (q (w 0xd9c07b847895e3 0xf5400b800d0026 0x178632685e11c76 0xcc633b83311915) (w 0x345a746ca9508e1 0x26be1398de3135e 0x38b62d988011c59 0xacc33385831bd9))) (q (q (w 0x18f46f945838612 0x20842ba846d17e6 0xacc3bb858303e6 0x2d342d6864d0612) (w 0x236c6f188dc83e7 0x3da2c1c853106e 0x18ec5414bf3802e 0x2192541c64d1cd6)) (q (w 0x18ec2e5847906d6 0x2a0c16b86950d2e 0x2196326817701a2 0x1ad409780231801) (w 0x2f243c08e63023e 0x278466181b507c6 0xbc444488dd0b06 0x20dc46d818f1a06))))))) (q (q (q (q (q (q (w 0x345f9411f90a6 0x10dc541c6d90b07 0x94c2b3817d0faa 0x5f6281864d0696) (w 0x23725e4c63b08e1 0x34453b4bf39c66 0x186253bc64d08f2 0x330e2168b010832)) (q (w 0xf62c3803d08f1 0xc0c57085751129 0x3194168830e8607 0x22562938ac8861f) (w 0x2e4251865d0b71 0x22da681c503125a 0xfec31d8807053e 0x143467c4ded8a06))) (q (q (w 0x331c2fe8df38d5e 0x227c30284ff11ba 0x2034326847d12ba 0x12aa735c9e3106e) (w 0x34423a84790762 0x11f40ac8105022e 0x2f8a1d8c7dd0c9a 0x20344eb83b10c6a)) (q (w 0x186411b8bdc8763 0x1a3c66388a90852 0x275c2ff83b109fe 0x274211bc9e3101a) (w 0xaf40788a4d0b02 0x256c27f8cc70bfa 0x278c735886d046e 0x1ee44a5857e81e3)))) (q (q (q (w 0x37e211bc80d02ae 0x150c6df43b18ae2 0x36ec0b887728b03 0x2922347c98f0cf2) (w 0x128c1298adf02aa 0x161423c4a498a06 0x263c31d864d161a 0x554037840a8b0b)) (q (w 0x102e08281170232 0xc2432689910e29 0x102a38ac98f0c76 0x140c34081051492) (w 0x263c31d871501a2 0xc245b385db0d1e 0x2d54540468f8a06 0x1b64229852708f2))) (q (q (w 0x376c681882f0946 0x31e44f185030c9a 0x2a0628183409323 0x2a043fb8c9b0f95) (w 0x264615e899101a2 0x22dc42586411491 0x1fac0ac811701a2 0x41415e899110f6)) (q (w 0x2b846e749918a06 0x2d5616b8bde961b 0x4146728b89022d 0xa2407087dc9713) (w 0x193433b869505ae 0x24aa5f1c85304e6 0x3446588443193a 0x564082847d022e))))) (q (q (q (q (w 0x2f8c5a087dd0bfe 0x21b4406864d1132 0x564743885297c7 0x75414e4cb190da) (w 0x275c71f868304fa 0x19dc08b80d10b02 0x756406810502b2 0x340e27f8507198d)) (q (w 0x198a195c32b1789 0x15a414086430b52 0xdac1c285790012 0xb5c14480d108f2) (w 0x114c34886950b96 0x140c32683cd0cf2 0x1934541400983ea 0x18621e6c5030503))) (q (q (w 0x241e685db086e 0x1a42004c26b0b6e 0x140c32686790c16 0xd9c0828a488ad3) (w 0x4c0068017079a 0xc7c55a8e7c879b 0x4d467280d501c2 0x65c0c9847906d6)) (q (w 0x18ec144828701a2 0x176c5b3869105ae 0x9cc0048569079a 0x140c586821f08fa) (w 0x265ea869b0c9a 0x140c0b882531099 0x37ec5aa87de826b 0x140c09a800902e2)))) (q (q (q (w 0x3843e540098c9a 0x5c41a982d70512 0xf361398ce50626 0x60c18482b1052d) (w 0x176c36c456982fe 0x11ee3ea864d08f6 0x31941688dbf03f1 0x1aba305c4530a4e)) (q (w 0xb440fc85ff19d2 0xb46229852718ca 0x9cc1688c410db1 0x114c18742d185ae) (w 0x253c44c82d11b46 0xb46281864d13c6 0x2264326860b129d 0x140c4f182810a06))) (q (q (w 0x149c2c14281916e 0xab2187c9e3105e 0x15e4311856b191a 0x34c52a847906d6) (w 0x45c08d80d101be 0x2a0445b4453820a 0x182e71887648b07 0x1e422c1c5b70b05)) (q (w 0xb3c35746638dfe 0x253c2fe88990a62 0xb3e45b85030c9a 0x106a36cc341116d) (w 0x1974580814b0752 0x2e42fe85310d5e 0xb3c36c8011104e 0xb3e216850308fa)))))) (q (q (q (q (q (w 0x140c16784a31c35 0x19345c68e7e859f 0x6cc52e43a98a06 0xcae303832a8db3) (w 0xa24303c0e10fd5 0x181c5c446ff85ae 0x110c64e8afe8c0f 0xc4c06884790c6a)) (q (w 0x4143268ce51366 0x2a2c1898dde8f23 0x15723eac1051a26 0x31407b482f884e) (w 0x128c219855c9133 0x2976694894e8867 0x1a542ed863b0751 0x140c326817d16ce))) (q (q (w 0x2a5431d8c7682fb 0xa4407a8b670d2a 0x2a0670583f48523 0x140c23d842d1c31) (w 0x140c326829088f7 0x17846338c768523 0x1786281864d1c76 0x1222541c3d506cd)) (q (w 0x10b462f4a958a1a 0x180e298860296ab 0x395c5a0c30d1681 0x17ee40285f90bf6) (w 0x1f560828a950fa9 0x260254ac5db1185 0x20547484b898fde 0x2f1623e864d0c0a)))) (q (q (q (w 0x25bc16b8e831a2d 0x27842bd83e30b96 0x2242b5818f036a 0x31044088e909883) (w 0x19343028b89178a 0x3c4429460588fa 0x1994302819101e3 0x21bc43989d48c0b)) (q (w 0x38244384b899056 0x18144f186771712 0x2f742c08e0c8c0b 0x19344d788309713) (w 0xc4c40549af8cee 0x26be4d788aa978b 0x31962a1853b0ad9 0x20ec68b82e70fc1))) (q (q (w 0x396c73d8dba98cf 0x6042a1853b0662 0x19745648ca90bee 0x278c33b864d18ce) (w 0x23a46328ac898cf 0x19dc23e827318ce 0x18144d78c6593c6 0x1abc6df8a988c0b)) (q (w 0x20044268e210bd2 0x278c33b88311622 0x150e2a18e28935f 0x13fc341832f1b59) (w 0x215c2a18dc11b7e 0xcbe4f18677102a 0x17dc0c087d3141d 0x26bc197865d1592))))) (q (q (q (q (w 0x60633b864d08fa 0x13fc4d7c53b1b81 0x21546768bdd0ada 0x278c0c0881118cf) (w 0x2a4441841818c0a 0xa0c00088ac8c0b 0x447e46058c0a 0x211472e8d1698ef)) (q (w 0x8b44bf4c9d84e6 0x181630288aa99d3 0xc24c4c98910f5 0x3a32676c1ef04ba) (w 0x1c5434b863b01ea 0x36b6184864d131e 0x36b26e7c15b0fc1 0x1f5c255815b1676))) (q (q (w 0x199423e884d10ce 0x60430289890a2a 0x398466546059152 0x139627285549997) (w 0xd7204cc0991995 0x5844e3840707b6 0x4244ce891b0d4e 0x14541fc831b0fae)) (q (w 0x22bc41888b70fca 0x22ac45481810c0a 0x1fbc4c088448213 0x1ac36141819056) (w 0x32321aec3c717b6 0x15419080df0b22 0x322408b8c7d12d6 0x301c08289f502b6)))) (q (q (q (w 0x20b40c085150f9a 0x2fa42678ca68c0b 0x260604483db0aa2 0x301c4c080011b9d) (w 0x21c24c0c2d71336 0x31dc33b8ac91d26 0x345c5b689810a1a 0x63c1df827313aa)) (q (w 0x26240c888469303 0x26063028981138f 0x25743fb8a4f1b81 0x36fc6124c7793c6) (w 0x19dc63b84ff149e 0xa0c0c887f713c6 0x26044c4c2831312 0x9b404b80309303))) (q (q (w 0x25c01b4a4f8f4e 0x2e940828e78984b 0x2ed41ed85530a2a 0x169c6e74c778a2a) (w 0x181428a8c7719f2 0x31de0ad87ce8c0b 0x181608486051301 0x21bc4798e930321)) (q (w 0x37a472589f48323 0x223447581050a2a 0x1f7c0ad87df1072 0x23720c8c6050322) (w 0x19342d380f11882 0x236c41b81090cca 0x1f741fe811e8c0b 0x219400084cf1a06)))))))) (q (q (q (q (q (q (q (w 0x20dc04486810506 0x64430288e711b6 0x10fc0b68dcc823f 0x1c543dc8d0304da) (w 0x46c068806300de 0x17a44974865822e 0x10fc2bf86190626 0x8dc3dc82650bba)) (q (w 0x1f74082886502ae 0x42408f88530612 0x181447388db106e 0x31ba08fc19110da) (w 0x1f345ee82e70626 0xdac3c841919c9e 0x172c16b8579046f 0x2a440c889370d2a))) (q (q (w 0x327433b8c650ad6 0x2a620c8c11f0c9a 0x160633b8bdd0b02 0x16046dd8e4f135d) (w 0x1fbc422882913c6 0x2c442cb85f48c0b 0x17a451e47918f1e 0x215c5ee8b111b46)) (q (w 0x1fcc4f18a0f0662 0x15e2432c64d10c2 0x6cc58885971d2a 0x32a4197856b036a) (w 0x39cc5c183130632 0x24dc4ad85cb05ae 0x29ec5d441b590ca 0x87c66581050392)))) (q (q (q (w 0x209c3f58b4102c2 0x2e0c43281b5120e 0x6cc68c41b58c0a 0x2f7442b85510626) (w 0x1f3c6d18a0f02c2 0xcba2bcc64d10c2 0x19dc2868ac91a8e 0x1f2c2c08e5a90cb)) (q (w 0x21942a881610b03 0x1d2c6654865899e 0xabc3e383190842 0x17a41c484810856) (w 0x2e0c0d98b1115aa 0x14341fe8161120e 0x15442aa8c230a1e 0x21943f5876502c2))) (q (q (w 0x133c27f85070af2 0x2a820dac605036a 0x6440da44818ad6 0x2b2a0c8c11f0212) (w 0x103c5ed897f05d6 0x47c6888190836b 0xd141218d908323 0x2234475857985ce)) (q (w 0x1f7c08f81911072 0x20444f18c670322 0x181608f819102ce 0x2ccc1a2824d17b5) (w 0xf6c20787df05ce 0x20e444688eb0aa6 0x6d2432c51502ce 0x30d42a983db1666))))) (q (q (q (q (w 0x23ac5a0821f0a2a 0x59c3ef888d1022 0x145459d886510aa 0x6440b3860511e6) (w 0x31046324191823e 0x20dc332864d01e2 0x3c608f819111b6 0x4243f285a711b9)) (q (w 0x3c4473811f106e 0xde441840f18322 0x18ec1858309007a 0x19341fd89790c72) (w 0x133c51d41098bb2 0x1f340c085150212 0x3a2a08fc0f11056 0x6064c489c70b42))) (q (q (w 0x2db4603831f1c45 0xb5c5d28bb504e6 0xfec33486a512f2 0x39120c8c1810a2a) (w 0x219a0dac9790612 0x6460c881b50b5e 0xc0e181815b1cb5 0x1f2c1ea815f149d)) (q (w 0xc0c00a800b0022 0x55428384ff0616 0x1f2c0af87a68607 0x381c00a800b0022) (w 0x1a842f4861904da 0x17641818ac70cd2 0x864018415f8a2a 0x57c4924031815a)))) (q (q (q (w 0x133c2a8854d083a 0x47c0c085150322 0x90430c411f81e2 0x57e2a98345083a) (w 0x60635085e902ce 0x29dc1bc88b70a2a 0x19a431d85d9053e 0x6464bc82d707f6)) (q (w 0x193449e829308f1 0x9041268e8e8433 0x86471d8601068a 0x209c5a08d8b02c2) (w 0x15c4340895510c2 0x19e431d829f0bb2 0xa4e4bc82d707f6 0x602181c4f70c31))) (q (q (w 0xb5c1fd86690bb2 0x644149851512f2 0x325c5ee41818112 0x211472787cd02c2) (w 0x22846c887ea8323 0x16bc6fe85fd120e 0x904121841d0c32 0xa4e16b83450aaa)) (q (w 0x396c3f08e3317b9 0x58414944f78fd6 0xb5c2d0819109ee 0x133c28384ff0bb2) (w 0x5842bc41918302 0x211448388a10fd6 0x1764326819112de 0x6460c084cf03ca)))))) (q (q (q (q (q (w 0xcfc12083130821 0x21846d185fd068a 0x57a0f2c2d70bb2 0x275c2ff833f0fea) (w 0xb5c2ec876507aa 0x17f441389d682bf 0x27ec30c42938c02 0x57c14983450482)) (q (w 0x13fc26785d903ca 0x6040c882d70a0e 0x1fac2c087ce82bf 0x25bc70041e582c2) (w 0x176432681e502be 0xc20afc1910302 0x275c04d843104ba 0x1f3c3e58e5b0f46))) (q (q (w 0x295c0aa816102d2 0x7e2018c507099e 0x10c404b81a319da 0x1f2c72d87a30156) (w 0x5540b081690f9e 0x1b5431c863d14ae 0x6440af8031158e 0x47c0c084cf0a0e)) (q (w 0xc607885d90c9a 0xc601883b101e1 0x1f82055c25d03f1 0x1f3a078cde50cba) (w 0x2f2434a411f9af2 0x1ddc3f9415f8c9a 0x6460d98cce8303 0x4e20f2c5450061)))) (q (q (q (w 0x7606f811d003a 0x63c68b8e8310fd 0x4e60368d4281bf 0x296212ec06d161d) (w 0x103c2a9429380da 0x10465d28906881f 0x10c622581050909 0x103a27bc5150fd5)) (q (w 0x245c350440f8a2a 0x1b0a2bcc61d1236 0x21622c0c0e501aa 0x30ba302c8730ffa) (w 0xf6c24483ff09aa 0x13921ffc5530aa2 0xffc66f84d58842 0x27fc35c86c900e2))) (q (q (w 0x1f3a038c01f01a6 0x181403887d10ffa 0x45c08d80d114aa 0x4145ea81c30d02) (w 0xd4c13487a287ff 0x59408f87d1065a 0xe941ff815502b6 0x58474343a583ca)) (q (w 0x121422581de87ff 0x35fa0efc5530aa2 0x19d42fa8a8b08fe 0x1d9c0ef85130a1e) (w 0x1ae435a86c10f1e 0xc6418a8a55191a 0x46c15680e501aa 0x1a040828ba919ca))))) (q (q (q (q (w 0x2f540f281c30112 0xe941ff82730d36 0x23aa0efc3a502ce 0x16c40cc832f181e) (w 0x78c42c86f90fa6 0x1c453d85bb1036 0x7c0f281c30d02 0x396c12b41998236)) (q (w 0x2cc41898bdd0f9e 0x7c5ea81991696 0x4145d4811b14aa 0x2240f283a503be) (w 0x2ca20ccc3a502ce 0x154c2a883db0896 0x77e2088489090a 0x145448380710fd5))) (q (q (w 0x46c52a801f03be 0x70c3408105022e 0x1c60cc8bd503ca 0x16442bc86630379) (w 0x70c512896b080e 0x122402a848503ca 0x322463e8229020a 0x13dc03881050332)) (q (w 0x1c60cc807102b6 0x26e300809b047d 0x39407080d51cf9 0x77e6eb811c8333) (w 0x2fe42868e751491 0xc40f1c1050a06 0x20aa0f2c6650b72 0x2e4442341098212)))) (q (q (q (w 0x1dcc71d425790e2 0x95c1858171007a 0x18e45b381050212 0x1764348863b0cf2) (w 0xc40f285030c9a 0xf41848866807b 0x1a4431d880716ce 0x140c0f2864d0bb2)) (q (w 0x29dc6d1403d8062 0x330c2b18e3b086e 0x2f9c4b982410a1a 0xb5c18d833f02aa) (w 0x18ec33c866916ce 0x140c32685d90d22 0xf401881e51bda 0x9040aa8cc28213))) (q (q (w 0x38ec18d8be7067e 0xf40848ded0432 0x1a4416b863b0cf2 0x1764018850316ce) (w 0x20aa01ec64d03ca 0x1934733410982e2 0x39820f2c4a30a06 0xcc4642421994f6)) (q (w 0xcbe0b8825284af 0x1c401e85b71151 0xb5c11b8c268663 0x193463c894f0b96) (w 0x1bfc30342378a06 0x8de1358273046e 0x2c3400481ab0135 0x33941e682ad0626))))))) (q (q (q (q (q (q (w 0x19943268273020a 0x26141826b0a06 0x2600482371155 0x1fca04dc4eb0269) (w 0xf4004809b0ad2 0x140c19783310c9a 0x26e43380098662 0x128c7188e1b13a5)) (q (w 0x26c28181e50876 0x32c2004c3310012 0x2f8c68187dd03aa 0xccc332864d11ce) (w 0x324c689409b80e2 0x756082831b026b 0x2004168409b8136 0xccc1678283116e))) (q (q (w 0x2401e809b03c6 0x21344008582846f 0xf404d81e3046e 0xc3c305409b8012) (w 0x128c0f2843b17f2 0xb3c28182830502 0x240ea809a846f 0x40c1c684888013)) (q (w 0x2a2c34f84888137 0x220eac1051a26 0x3c2004c03d0b62 0x253c42b82d717be) (w 0x2374281864d12ba 0x1bf2078c0710012 0x24a20ccc1c30332 0x25d438a815501a2)))) (q (q (q (w 0x3c447e819910ae 0x1c446e8503007a 0x1f82078c00911d2 0x205411b419981c2) (w 0x1c400488dd01e2 0x87c12b8452846f 0x215c3f089d702b2 0x31e44a785cb046e)) (q (w 0xf40e1864d11fa 0x237428188151122 0x3c443888e900e2 0x392424242378012) (w 0x2b7c0228443090e 0x34400f80d31026 0x128c0ac8c9b0236 0x8dc08288ad0fc2))) (q (q (w 0x237440a80f110e2 0xf42d880710012 0xf61348a468013 0x2401885ab1151) (w 0x72453d403180e2 0x1c60ac8c9b0132 0x219a078c0010011 0xc4281830d0b0a)) (q (w 0x19944c8423781e2 0x14346f842578062 0xc6c19f8c8902b2 0xaf441082d704ae) (w 0x3c401885030cca 0x20e211bc2370666 0x1a04184868f0816 0x3c443380310a06))))) (q (q (q (q (w 0xa060ac87d684d3 0xb5c12b831b067e 0x140c33282bd1042 0x9a419980f10062) (w 0xc40f1823701a2 0x3c61078b4e8063 0x78e0fb81f51681 0xc601885a90011)) (q (w 0x6960d283810b0d 0x2601885a10011 0x3a243eb40319166 0x1c420fac84d1152) (w 0x1f5a107c2510d7e 0x2a04433423781c2 0x22cc25283f502fa 0x22da0bec1f50012))) (q (q (w 0x22cc0f98e2d1a22 0x7ce0be88a90012 0x12941fa829108f5 0x5f60f9817d0062) (w 0x1a920f9c2830001 0x122a0fac673063e 0xefa12bc52d093a 0x2b32134c8eb031e)) (q (w 0x125c245429181ea 0x16f42ca42cf88a2 0x18bc24542d18b7e 0xc3e4e18464861b) (w 0x157a198c1ad1a81 0x39321c0c52909f6 0x2c0c15643a58a66 0x9cc06a80e50662)))) (q (q (q (w 0xfd60dc8ace879b 0x2b741ffc3010ae9 0x2562205caa7156e 0x114e459841189fa) (w 0x13f432286130d21 0x13f42ae84530cf2 0x2421d88a488a7 0x440fc447b8112)) (q (w 0x198403083a7047e 0x229c1e88c73091a 0x50c20886170c1a 0x11ec0958141028a) (w 0x86c2ae856108a6 0x19e427e86910d2a 0x50e21d88a680c3 0x114c23d806116ee))) (q (q (w 0x50a030c4fd0aba 0x18bc2668141091e 0x114c23d80610c52 0x13f42b0855d0cf2) (w 0x50602f83a680c3 0x50e434800910d5 0x38434a82d71365 0x22e43ed88510c9a)) (q (w 0x1ed210dc4fd0cf2 0x10460aa81571a9e 0x2442787d91d0e 0x86e33284fd0436) (w 0xb5c5fb8dbf1191 0x17c434a880513ae 0x2433c84fd0d02 0x199400487d90822)))))) (q (q (q (q (q (w 0x13f410d898f0286 0xc6c46c44118cf2 0x275c16b833f1b7e 0x13f40ac86951012) (w 0x50c20887db0cf2 0x1a0410d898f0be2 0x229210dc4fd0cf2 0x18410d849d092e)) (q (w 0x1046023811c8437 0x114e0c181850c85 0x2142185c30b1639 0x25ea23dc84f0112) (w 0x1e0a272c8d50112 0x157e00484f78112 0x5400580111012 0x86e294821a8ad3))) (q (q (w 0x1f6a2bac3950915 0x14ac417457981c2 0x16166ad86a28b07 0x15d22c3c4150c31) (w 0x20c22bac52b093a 0x2c4a302c11d153e 0x230a303c49d0a56 0x2742305c0bb0112)) (q (w 0x10dc6d1460d8cbe 0x198e2958bec8c2f 0xc3233ac52500c1 0x197c12b430d8c52) (w 0x14bc0b88b6e84af 0x181c50586b08d1f 0x46c00f81168c0f 0x6560ca857a803f)))) (q (q (q (w 0x1c22364c2471489 0x304237fcb6b180a 0x2bcc08b811d008e 0x2be0b980ae8e2b) (w 0x7323b3c2f31c55 0x8c1af4777840a 0x4742348465008e 0x12c2cc47cb822e)) (q (w 0x1c9e393811b0092 0x33023facba70685 0x7c08d82790092 0x2cc43fa82ab055e) (w 0x18dc320848a8ffb 0xd941b3848a900f 0xc6c65087989023 0x22443548138626))) (q (q (w 0x20be1748d169037 0xa32432c16314dd 0x326a43fc0e105ea 0x2445d489181c2) (w 0x287c59549178112 0x1441a49378562 0x2144004847a927b 0x20be139882e92ab)) (q (w 0xd7c3a081a70e09 0x80c0e6438f871e 0x1c124acc18b181e 0x20c3c782ad04f2) (w 0xe3e044838f0bea 0xaa402580bf1a45 0x2dd46af8cf1055e 0x114a025c38f0366))))) (q (q (q (q (w 0x336a05fc4510c9a 0x19dc05f495b87ce 0x255e4ab851c817f 0x24ba4b7c52d0c19) (w 0x197c05f497b8636 0x260633b8ac6817f 0x26260c2817f15a5 0x11924c8c5eb12ad)) (q (w 0x270e06e89af8892 0x18ec2fe83a70929 0x271e32f86ad0d5e 0x11924fdc5011561) (w 0x242414e4a0b9442 0x2b0c2ca4a0f8fe6 0x28f62968a6c9443 0x1582522c1711575))) (q (q (w 0xc440c04a4787de 0x283a0c0c1f703e2 0x60c16b82e905de 0x15820bfc17f0022) (w 0xe941ea41f789f6 0x140427d83d48623 0x283e21e8a78874b 0x292632d849f0915)) (q (w 0x293e06b80e70d81 0xf252bc65508e1 0x149402f403d865a 0x29de2208d0094df) (w 0x1ae2540cda50685 0x357c04e4a9981aa 0x33945a5409d8ad6 0x2a2083cbd5020e)))) (q (q (q (w 0x270468b40a980e6 0x2b0e0b88b149563 0x56c3be8769022d 0x105420c848c8ed3) (w 0x19841cf8a9a8efb 0x25a631489689537 0xd12566c5011861 0x24d2569c2090406)) (q (w 0xf8c5f44add8626 0x2c4e1708330961f 0x27643b380d501ca 0x2c7613982ad12ee) (w 0x262058c16d0161 0x1c3c4074b2994f6 0x40c0328250901f 0x1c3438286c10e26))) (q (q (w 0x1961a2833f0446 0x15542a884010845 0x108e6b082aa8207 0x38120aec2ef02b9) (w 0x1c4e233846506d6 0xf9623483e50f95 0x1552595c2ef17ed 0x32112c4df044a)) (q (w 0x368a151c2a3072a 0x10bc6d14b3b89f6 0x28ec3e74b4f8872 0x1c07b4a3b899e) (w 0x174f 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103724535895),(1,9408708773487171616928),(2,1026920227353051177),(4,139102516093015),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(14,270233571774644229),(15,2147663877),(23,1116961435118477405),(24,1139547059462406231),(27,66800826099900788803485832),(28,125355601207437),(30,9408708775686396256401),(31,7342691439533838475398),(37,772460822341057743587189171851893318584208995117194067972),(38,1148555359436914878),(47,9076798002144061571207),(48,1139534415682822360),(50,144294180267732053650733324581469654499332),(56,3911007016938710999062),(64,68725651497020),(65,56631425687559),(68,712789),(69,563005484933161020),(70,623995532539951399431013286036),(73,26391030841361),(74,6494042131851214160008),(76,14905446628854698606621),(77,56631157776391),(78,3800484178484686872608),(80,68723839295520),(83,1008875042450939989),(84,7674750846158937096327),(85,837766849014022289),(87,68009752068149049088393352),(88,7674714826158011154568),(91,85232664866591971570057243),(92,1148557009711014095),(93,981902380337037398),(94,1148557009576493229),(95,1148557007630540963),(96,50583239319571),(97,47830500802579),(103,9113637413006729183379),(111,30528476340580330452099078),(120,13221896333),(127,47830903455763),(129,12396648917279309037584),(131,26297235908861139223625732),(132,1013402285940146216),(138,490925348289396781),(143,1139514613868953628),(144,69823350874150),(146,906210496653136089734894305340),(154,572013783363862550),(155,117661233889366),(156,15089828501748629823497),(157,69826370846779),(160,4990042282019735149658621567631559),(161,9335016377178527531072),(167,8302034716959037333646),(174,562985690770677777),(175,9335043411976606220476),(186,563003285440184340),(187,9335043348743948935188),(188,66498890031566697129222185),(189,77078356160925530878091426),(190,9335079439123485098071),(191,9002970464309477908541),(192,9298257997024158048308),(200,60480052076566),(202,486444291670253573),(204,126450682732565),(205,2028404386586195586886435954900998),(206,10773348927599370608644),(210,73753182891143744342892677),(211,53881573171238),(212,1026915284316102788),(218,1139536614571647028),(222,10847144907794660253702),(224,95668787273862),(226,292768064666509353),(228,2751725575),(229,65289853477490068022427795),(233,26391030702085),(234,69825901289542),(235,7674678793513708167310),(236,252559716987521837668862337028),(239,270245116848013317),(241,139102986395829),(242,1139534415078727881),(243,140204712566957),(245,9150157086440144150593),(246,307041168638452088749129302044),(249,139103723774005),(250,8523595835),(251,8302034752697594978464),(252,102266259734690),(256,55528558764037),(263,32038674262801896899411984),(264,252569087675446006927650267140),(265,9002839869819446468756),(268,262463238002875734110222065670),(269,1139534415480692820),(274,563003285440143392),(277,3355828239),(279,8117540287063462060180),(282,900826040695693328),(283,13422206997),(284,9408852905718483189922),(290,65289853509026811628535944),(292,9076798001594171441302),(297,1013430876733251744),(299,9408852905719624179910),(300,869296994543485073),(302,22542136090629),(303,869296994543542434),(304,7121298999747663904928),(305,1117009263874285661),(308,125351506649129),(320,13422305313),(328,8449568153646822473861),(329,29139809861637),(330,846777897163456660),(335,140204712960220),(337,8043748802220925706402),(338,572025876515348512),(355,108312969494662),(357,74961665934850811890278533),(359,9076811516241478590662),(360,7181492262),(382,127008023109777),(383,572024229395554336),(385,8781713125361339580448),(389,139102986444973),(390,1103503968993730758),(391,414377898989232148),(392,557139516642253234127217361041),(403,9408979025199747293346),(405,1148541613930717359),(407,1013430876733251777),(408,262463237744544753136515039236),(416,9408979012007419617442),(428,80273342496835),(430,2150158271677774314969486728437766),(431,32039670540121858879045636),(432,6912761897),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,15436906723),(441,1459212463857246212),(442,1459221259950268420),(448,8302021240249244057760),(449,954875284611965060),(450,1026932878649892996),(451,1026937276964839556),(455,11510563229636218303248627131739254389726381391876),(456,1468229558850871302),(457,14905446628855839596585),(464,74357129229057803783684231),(466,1013431426489106595),(467,1035941177416278150),(468,626466576952128180762808254664),(469,77078245480481431196590214),(470,544758000333999643855835906182),(471,269902968788186869195566759980),(472,15369764960),(475,1842018981268070406),(478,50583642480708),(479,7181475876),(481,69827377741889),(482,16711581748),(483,15053020595190753755202),(485,923326993851793540),(486,982956430162043181591093911573),(487,932334193106534532),(489,986377388634980484),(490,119860593524899),(493,53332622811168),(495,571992890025566240),(498,32039928803546087114833933),(500,74961370777932934717407352),(502,1139529467276435661),(504,69823350849558),(506,60480052568111),(508,69825297129494),(509,139105000005852),(511,869298644079485090),(517,8301904129064598519968),(519,572010484829118496),(520,17593729712135),(529,38085074315868360040349718),(533,8781650092015966797969),(536,6308978775),(537,8302034753247149400265),(546,657599221734219797),(551,14351972260597132320786),(553,1126035163149123747),(556,968371786755506323),(559,9408947485158948569250),(560,2251617368972795316747496375877660),(569,990910679573102740),(573,117661972725812),(576,463926293466570784),(582,999917878962077846),(585,140203706269889),(602,441403896880578610),(604,14757823148216879308818),(605,9408947493955041632418),(606,56631627382820),(613,9002997515050206584980),(616,2515288691101253948370709012561964),(618,436891497200328721),(620,119687567270473414545522717),(626,1139547061610004600),(629,1013416031178530978),(634,292763115857379348),(635,954843394345042007),(644,76473561164705937151852732),(652,69825095983126),(655,418881500093194260),(657,563017029805285453),(673,1148544363783618662),(675,22542538678277),(676,53332153114677),(677,9076798001593969721415),(679,53332152754193),(687,9334710100518767632471),(692,139102583545977),(694,1026940575633997924),(695,1103494072113733764),(698,9076811512392852299977),(700,117653515968533),(703,106115624304785),(704,1842008535035191302),(705,8302025743849005637833),(706,572017632728301606),(707,1062963875161890992),(715,56631627472937),(718,53330676514864),(737,2147647507),(738,222855202075917003446466691076),(739,9002857885867424759941),(740,88255311515560969450618884),(745,1639378441399468076),(746,1639370194458083372),(747,1639378441399214124),(752,626466879183592093268825456820),(754,73752924623204367514050724),(755,1135037413527748780),(759,1040453574143418569),(760,134702322122836),(761,1648378493358686254),(762,1648386740299874350),(765,76473376674747751675109460),(769,1148557008704381135),(770,900812294114770964),(771,1013428127551528980),(772,1144045712428351662),(773,981902380739707084),(774,1148557009174118615),(775,8818611126460476784800),(776,1148553157863153826),(778,53332488609824),(779,8302016732800855998516),(790,139103456428220),(792,139104060145843),(812,136905774579814),(817,8302007728900203085969),(826,1139534415481471191),(833,9335178503470605254818),(834,999917878961037335),(839,123709488177345),(843,139104060407996),(844,46733271195701),(846,35736879546385),(855,140203706269886),(856,1013428127551529110),(858,1751936540138848260),(859,138546787393569),(860,1769950938648330244),(861,109957673099349),(862,53332018757661),(863,1751958533056086060),(864,1823994134176776196),(865,1842008532686258180),(866,959366236768223379),(867,19948751844240868136501252),(868,562985690569449504),(869,16912310364),(870,77077212224100530763669666),(871,1148557007630278818),(872,9076798001593969074199),(873,3285261),(874,139103590383803),(875,563003286044024861),(876,56630687875113),(877,76171551115762211568468092),(878,3350799),(879,563003286044188704),(880,76170185763930494244798588),(881,9003002018100078477460),(882,1148553159809269922),(883,68725651152941),(885,563017030140698653),(886,3318043),(887,3350811),(888,3350817),(890,3252517),(891,869299194304995488),(893,3350821),(894,459414994304696340),(895,119688268305298858082418720),(896,136347495440417),(897,3350823),(898,1769972931565568044),(899,14352044320389790793794),(900,1783483730447679532),(901,14499618272979467206722),(902,1819512527466643500),(903,1842030525603495980),(905,9335083872346448502804),(906,32040260876468462656159764),(907,3285297),(909,1013431976446140561),(911,122408425186410819356295234),(913,53332488618049),(915,463926293533294599),(917,572024229395554366),(918,1040449725718405270),(920,80273342496875),(922,1148553159809417339),(923,869298644079460476),(924,9335047913926496256052),(925,4021840609817492029444),(927,2679109),(929,3252551),(930,1117016417612955768),(931,563017030409134125),(932,14794766178158820032578),(933,14942340130748496445506),(934,14610298737421724516418),(935,14757800630218742456338),(936,15052948535398095282194),(937,14499708363666732302394),(938,119688342092277903713206338),(940,33539064479766),(941,69827243286566),(942,3318097),(943,1004420928631717972),(944,121502545084448),(945,4161232934),(946,1144034165945630846),(947,562979093835259945),(948,534855084150571503190670549012),(950,3318109),(952,3318111),(953,123709823770784),(955,274745968568901670),(956,756685010740740136),(957,1026900988382969956),(958,1076479072627450006),(959,109960961769604),(961,954843394345042004),(963,1121517267924459668),(966,864771401797632064),(968,14462814863972964352041),(969,1134987379439861884),(972,1143994578694602878),(973,963850593599782998),(974,1035908187637710950),(975,1008886589873487968),(976,810728206269186100),(978,16711745638),(979,657604719426961424),(983,563003284902903825),(984,76471679380615644350529696),(991,136903425572948),(992,68723436593188),(996,1148557009912430780),(997,32039928803546090067722260),(1001,1148557008704020642),(1002,140194645467206),(1010,572013783363887145),(1014,1121518367436087446),(1016,123709488177287),(1018,292768063793922070),(1020,1031445275377049801),(1021,65289927250907729248911383),(1022,32038969482773466383122454),(1023,140200686092433),(1025,55531042119757),(1027,999917878962077875),(1029,140200484135007),(1031,2211045118801780238390740591689772),(1032,609133602681357510002217107588),(1033,626465669888513292906875330623),(1035,68726255427661),(1036,9261373532570748764310),(1037,117660629770304),(1038,486444288650321940),(1040,76472970796818191319736488),(1042,53332622876701),(1047,563005483121025065),(1055,572024229798355023),(1061,4564086918821627727067571132104852),(1069,2150170653798360943369593620054020),(1074,35738154770449),(1082,1652879341253935148),(1087,68723033800733),(1089,138542827675701),(1091,2150098844208105591415719610859524),(1093,2150098844208105591415721020260358),(1095,604183654732200676539210301577),(1096,35737684910102),(1097,1117012568181407864),(1098,1148555359436939483),(1099,68726255394893),(1100,98966181159044),(1101,1116972980930379896),(1103,9408978994413287415970),(1105,98964435640381),(1112,2150190453584585937947240675246101),(1121,981901280825409620),(1129,631423777755100336306609701014),(1136,32038969451239472898433028),(1142,8302025743299115614368),(1147,68725584339012),(1152,1013431976714764495),(1154,53330676531248),(1156,959366236432547868),(1160,463924093772251215),(1161,46732801212438),(1162,69827377741886),(1163,1139533859148005463),(1164,69827377856572),(1165,69825297276990),(1166,105015844151461),(1167,5704745013),(1168,9408812373322977894598),(1169,56629546762262),(1170,12885696545),(1171,172881056695185275556332245608118544809988),(1172,5838733332),(1173,140203706269907),(1174,1148541614803321039),(1175,69826370846742),(1176,562985691710226461),(1177,51682885484566),(1178,4161183766),(1179,73751596254952032952402068),(1180,2576128482901506729126833940480006),(1181,9408839395470833500310),(1182,8412679167448890220630),(1183,73752444949314405024301189),(1184,7969952822025367494789),(1185,68723033915421),(1186,4362510365),(1187,134702322122872),(1188,1134995625105686592),(1189,106115691282594),(1190,60480052568134),(1191,1148557009576755388),(1192,1116981226327769152),(1193,17047691390),(1194,1139528365549494324),(1195,262472306053458114634320543810),(1196,463926289976598566),(1197,2211045119104011747347490360803356),(1198,1148557007965921461),(1199,1148544913472061602),(1200,7859209291242790887558),(1201,1148555360443547841),(1202,968391031363379333),(1203,1139547610023649464),(1204,9039918024795524579478),(1205,572017632124526614),(1206,73752777004220180550230217),(1207,1148557009174143191),(1208,999917878962102407),(1209,69827176415297),(1210,1139516820744904864),(1211,3557064724),(1212,139103590645948),(1213,69826370871318),(1214,139104663273524),(1215,262470492037476332793191841836),(1216,140204712960188),(1217,1121520016703291573),(1218,9002983995453285007446),(1219,9002970478057333629075),(1220,139103590449315),(1221,7933005284632488460420),(1222,1139548159443902652),(1223,1139548159443738805),(1224,21103746043025966528323443807335579714),(1225,9076770979996205965513),(1226,136903627808952),(1227,8191327264457340993574),(1228,139102986543292),(1229,55528894308372),(1230,69825498669118),(1231,9335052421375286984858),(1232,9335065933273479381197),(1233,46733808001044),(1234,1148557008301629628),(1235,1148541614534820000),(1236,382841706011574301),(1237,35737684910100),(1238,563017030140600349),(1239,50583239294995),(1240,8411985542729007595540),(1241,4026966036),(1242,74357940935342691024781490),(1243,121508719468666),(1244,69827377725500),(1245,69823350833184),(1246,69823350849574),(1247,572025878327337013),(1248,68725651243059),(1249,50583239565331),(1250,12818202662),(1251,631418941461494533986939224198),(1252,13540387581146570522690),(1253,274854729019115366590001463342),(1254,69827377872990),(1255,69825297104934),(1256,1148557009711120606),(1257,981897982156210240),(1258,477438192128532521),(1259,1139514621721690274),(1260,4026966052),(1261,9408965512753544028359),(1262,67627213692964),(1263,4161183782),(1264,463926291520200745),(1265,140204712829133),(1266,463926290513526825),(1267,54431530385428),(1268,76473634987712128990462130),(1269,8523227183),(1270,563003285440045109),(1271,1148555360443678935),(1272,123314344747336099095494722),(1273,1148555905367113890),(1274,69825498636358),(1275,1108005919353659542),(1276,12080291861),(1277,8302007727800557576352),(1278,69827377856604),(1279,1787965337157812228),(1280,414377898519330836),(1281,869298093920936096),(1282,22542136033297),(1283,10133946406),(1284,38387896237737305700835372),(1285,563000536660934676),(1286,563017029805252677),(1287,8302025743298309914769),(1288,5704687652),(1289,1026930671908069381),(1290,60480052248614),(1291,563009333223923732),(1292,68726725247027),(1293,7181320242),(1294,10804690952),(1295,869298644079460514),(1296,12027772588649064611918),(1297,563003285440069692),(1298,139646433239073),(1299,382843355278901268),(1300,13422469141),(1301,46732801359908),(1302,16711860310),(1303,88255274414892394825711620),(1304,69825297104947),(1305,756673463385301032),(1306,436895898602283028),(1307,5839142982),(1308,436900846605959197),(1309,995394480205709364),(1310,9408947486809692741782),(1311,864741711694938176),(1312,122602056810528),(1313,963849490866184201),(1314,1013428677844271297),(1315,8302034751047857709216),(1316,9187491980683735875782),(1317,10134659104),(1318,1148557009711120574),(1319,1824004582758588422),(1320,3557081110),(1321,68725181661213),(1322,5838544903),(1323,8117540287063797563573),(1324,29139205685253),(1325,563000534983155732),(1326,77078356160953570437898402),(1327,9371909852130196578344),(1328,810716658913746996),(1329,9261364533069014925476),(1330,463926291318824992),(1331,999887088206897294),(1332,17114194015),(1333,563017030140862524),(1334,9076811516241478590614),(1335,74357239927539943622721671),(1336,311992929939422362203222278210),(1337,8265010628267090452500),(1338,1013431975908450337),(1339,1013430876934512785),(1340,8302025743298780012704),(1341,1823994134915096582),(1342,9002984003701568995476),(1343,68723839205405),(1344,14905446628855168466976),(1345,65894242622850078675615876),(1346,9002979499001624690836),(1347,68725315903517),(1348,609133602681335011797570863156),(1349,495452589698629654),(1350,549493036985049138),(1351,869298094524874897),(1352,56631627259945),(1353,936844940499099784),(1354,9335119974269716119636),(1355,8302003217603390636168),(1356,14499438108649581494276),(1357,8523409190731657134287),(1358,9076811514592278274246),(1359,109960826789897),(1360,463924644199129120),(1361,2150175607069896720337864199553028),(1362,1148555360443572414),(1363,869295895300382880),(1364,56629211316271),(1365,56628204453895),(1366,314470321470415540720478142508),(1367,6912925703),(1368,4612140932571314167849),(1369,9335065929974206242976),(1370,2150190453584585924434242635448324),(1371,869298094524874912),(1372,1013431976446255264),(1373,1013428677844271264),(1374,1013428677844263072),(1375,16711843924),(1376,9076870067985173766183),(1377,1013428677307343041),(1378,68009752068147399820951688),(1379,139105000005820),(1380,140204511650014),(1381,35738154803217),(1382,1013428677710028960),(1383,60480052568102),(1384,9408852906269715611798),(1385,59927746158624),(1386,56631627399206),(1387,1148541612991152304),(1388,1148538315999994054),(1389,32947139744644019507281964),(1390,12818227222),(1391,9335065929974743187604),(1392,1139516821281816738),(1393,69827377872958),(1394,9408947485158747242658),(1395,1035896640617586749),(1396,1135033556780195901),(1397,138551887405117),(1398,1148555360443547711),(1399,1747442840008957956),(1400,1139541561568633005),(1401,55531511914501),(1402,3689691126247949647876),(1403,5172623582532897679568312717508646),(1404,46731391901704),(1405,563017030878896181),(1406,9076766467046702309459),(1407,1148557009710989502),(1408,1013431976714690720),(1409,218257487486980),(1410,60480052543529),(1411,1076486768202145926),(1412,7859218307238809895077),(1413,1270064574820999191),(1414,9335151500565344010402),(1415,4021768548371941965830),(1416,60480052568105),(1417,20771337532983820851159295846537904132),(1418,1013428677307343008),(1419,1148544911525945506),(1420,130299040931908),(1421,454892702778163205),(1422,37782842869967503350857750),(1423,34088216174613),(1424,9408974506756511072358),(1425,490942942623146004),(1426,4990042280206309504225034221305990),(1427,1139547609419669688),(1428,262463238002785654421093261318),(1429,572025876515127325),(1430,76473782561653164801146900),(1431,9335151485721131688098),(1432,507923),(1433,572010485097168925),(1434,572010485097603104),(1435,140204712845502),(1436,1148557008100319422),(1437,68010231773583454718296116),(1438,77078171589914098054824056),(1439,47833453936662),(1440,1139531664151920802),(1441,307041168527758110209454997532),(1442,604183654732200676539210301572),(1443,9076770979996407218326),(1444,140204712845505),(1445,207993875794555023565875363844),(1446,16711680064),(1447,8302016732799110881332),(1448,7859128219301800099880),(1449,5839044627),(1450,123709555335328),(1451,58337681405932864185581713),(1452,74961702850860256048349344),(1453,56631426072617),(1454,56631627399209),(1455,9408812373322977894601),(1456,9335025395928628043977),(1457,1117015317564457080),(1458,4094124070),(1459,1139540463198052540),(1460,563003285842878496),(1461,563000535318634528),(1462,47832111587335),(1463,1013431976379097248),(1464,52232909922324),(1465,7674750854956036792455),(1466,6912614447),(1467,1139534415481462938),(1468,5838635016),(1469,15944260919304),(1470,16912310332),(1471,262462633392378466706752110620),(1472,27491079413798),(1473,712771),(1474,8389484636),(1475,38085074315869460290191404),(1476,140201625485474),(1477,5704802357),(1478,9003002018649834406021),(1479,9187469459386929922181),(1480,56628405936150),(1481,53332488618013),(1482,68726054076475),(1483,68725651243067),(1484,68725651234845),(1485,9408965508355497582782),(1486,9002984002601856040981),(1487,29139205857302),(1488,69827176046639),(1489,53329870954518),(1490,8523702366),(1491,98966046916743),(1492,53330676203540),(1493,140202632265903),(1494,8707800048278948495422),(1495,1013431976714756297),(1496,21103969149531606475260609450996088876),(1497,1013431976714305681),(1499,9999482888),(1500,53881573187643),(1501,463922444504784918),(1502,8187830325),(1503,105561505751093),(1504,9335043411426850447508),(1505,572024227247915055),(1506,140195182403647),(1507,13422567457),(1509,140202833731774),(1510,46733606690845),(1511,8523368657784919343254),(1512,55529833930793),(1513,1031442526463664276),(1514,67),(1515,32038895664264827462058000),(1516,140203706294462),(1517,32039854998555396720312336),(1519,4026966045),(1520,56629546958889),(1522,14227628085),(1523,69823350931504),(1524,3099395315889445421062),(1525,9076798001594171465878),(1527,9076770979996205965462),(1528,1876075),(1529,8486511185232728072233),(1530,123153825849411),(1531,69823350931488),(1532,1013431976714739913),(1533,53332152655892),(1534,46731995906053),(1535,8389042205),(1536,3099395315890183536646),(1537,9002984002601856114836),(1538,68725651284027),(1539,6308945939),(1540,292768063391268881),(1541,1004420927289540672),(1542,131398552535110),(1543,59380540940324),(1544,262473817100029646078455365636),(1545,1148541614534819985),(1546,119860593524764),(1547,869298644079050780),(1548,9408852906269715611783),(1549,17047543934),(1550,1135026417539129468),(1551,1135029716073300092),(1552,999917878962151559),(1554,66800826311576018872311944),(1555,59380540940356),(1556,184724061036560),(1557,55531578957860),(1558,1121518367436087431),(1561,499956188252192790),(1563,1139541011276013700),(1564,140203236507838),(1565,5838979122),(1566,131398552559657),(1567,572025878663061569),(1569,1139528917520589001),(1570,68723033743380),(1571,140202632142911),(1572,1130525566757953671),(1573,35738289143837),(1574,68723839320093),(1575,5838782483),(1576,1148541614467653792),(1577,1139541010806202530),(1578,810701264945561652),(1579,22542136016913),(1580,382828510462582801),(1581,9408852908468806017232),(1582,572025879535558743),(1583,1013428677374501024),(1584,1071986467646464175),(1585,119859586490514),(1588,9076798003793396162695),(1589,81922005409845),(1590,1117019166727536681),(1591,436884902144081949),(1592,4990042282019735149658621567631494),(1594,13503584172140067930182),(1595,98962556485665),(1597,563003284097843253),(1598,51682885287958),(1599,9002857887516893552804),(1600,563017029335531597),(1601,314468809833471633322033012780),(1603,9298172442926567202940),(1605,76473782561661418252648610),(1606,252559716987521837668862312452),(1607,563000534513369133),(1608,47834259144711),(1610,9335065932723052249140),(1612,5172623572859092946838107229487142),(1613,35736074240020),(1615,1148557009576632508),(1616,1148557008301646014),(1617,140204712845375),(1618,136351858360373),(1620,140204712976574),(1621,14315123789751604518916),(1622,6308945958),(1623,69823350874134),(1625,9408852905719624155286),(1626,1139534415213011140),(1627,1148555360443572417),(1628,563017029805154349),(1629,999917878961578119),(1630,8523726907),(1631,436899746557763616),(1632,262463237744553761983627837444),(1634,1319590975911280644),(1635,1008926177124515936),(1636,53329065574417),(1638,20936679731121633869407526882149187588),(1639,60480052051990),(1640,69825901010991),(1641,454892702778335252),(1642,116553870123029),(1643,14227513365),(1644,116552259510322),(1645,2150173130585465956269840052797468),(1646,105565801316527),(1647,119687567288493311217205314),(1648,1648378493358686257),(1649,66498890031625530464845957),(1650,5838979125),(1651,3726656680787848798228),(1652,2251609936497372893390938084573223),(1653,454917444138770437),(1655,56629010014249),(1656,56628070391816),(1657,2535563671855448907461402672087084),(1658,53332488618001),(1659,46732801130504),(1660,56631157776425),(1661,572018181947047958),(1662,572013784303591465),(1663,68723436593172),(1666,1148555359906750654),(1667,69825498636326),(1668,103912372183072),(1669,33551602663459632861003820),(1670,954875284611965077),(1671,549493036447842323),(1672,69825498636353),(1673,5839044670),(1674,1139534415213011077),(1675,454896551270432809),(1677,55531914371117),(1678,562985691710398512),(1679,15089914069593136472110),(1680,572013782223036457),(1682,68726725238869),(1683,140203706294335),(1684,9408979023550479835298),(1685,1112492474403037348),(1686,122604069830694),(1687,56629009915926),(1688,68723839246372),(1689,69823350775825),(1690,116004651442196),(1691,1035941177416278159),(1692,1787965338097451012),(1693,69826370871355),(1694,15089936610131060293671),(1695,14942159959821339664390),(1698,68726724976693),(1700,139104060407869),(1701,68725987065885),(1702,1787965340110962692),(1704,262474118076930293647676858374),(1705,14905541226988472623148),(1706,38085074315869460290175015),(1707,8523409194030192042134),(1708,1071986468787191953),(1710,20771337609745775615891122542405337132),(1711,56631426015279),(1713,563003284097843229),(1714,37936372719621),(1715,292763115253374996),(1716,138546988802140),(1717,292763115857453076),(1718,2555846079644937008643969332379670),(1719,16710942820),(1720,69825297096763),(1721,572025878461669447),(1722,572025877991931983),(1723,140204511650017),(1725,46732801286149),(1726,92364681314325),(1727,4501469469831491633191),(1728,14610298723676822388780),(1729,22541464928263),(1730,391858250309730311),(1731,14462814842529937571886),(1732,1148555359436939457),(1734,69827176546369),(1735,138551954997350),(1737,1639370194458026028),(1738,110016861721360227189096492),(1739,60480052314153),(1740,1135033008500580391),(1741,12027628455864977121286),(1742,1148539957682946089),(1743,98962892423220),(1744,125909114601568),(1745,981897982156111924),(1746,1819512527936544812),(1747,68726724984883),(1748,123709958094993),(1749,1135026966690889852),(1751,12684271669),(1752,69824827367477),(1753,10804707348),(1754,51683154124822),(1755,123151745458197),(1756,139646433140757),(1757,981897982156013608),(1758,9408965512753543741602),(1759,17114579119),(1760,9408979010358152175778),(1761,140200551743650),(1762,563005484933021741),(1763,563009333223759925),(1764,37782953708079374922121269),(1765,16912449576),(1767,126450683093025),(1768,14905446628856040955950),(1769,756673461237555240),(1770,327708),(1772,819228),(1773,1098979476296196244),(1774,307041168638452088749129244700),(1776,307041168638461097597651427356),(1777,486445391383273513),(1779,436895896656224273),(1780,53329065590801),(1781,55531041890345),(1783,56630687735849),(1785,9408911438763703066665),(1786,1139516821416157346),(1787,136351857418281),(1790,119860593524936),(1791,9335043399330745983138),(1793,17046683748),(1795,9335083931727190958242),(1799,55529364168745),(1800,1035937871296897065),(1801,123151745294369),(1802,2576168108166656024956687278940204),(1803,35736074223624),(1806,35736879530001),(1807,2150098845719558045365482201071620),(1810,1148555360443572287),(1811,47831507533831),(1815,105564390883361),(1818,238718270792957957),(1819,572010483352567837),(1820,10939441173),(1821,1031444175731146949),(1822,1783483729977917484),(1824,3689713644246086500356),(1825,1008859098793910325),(1826,15369404468),(1827,69822545518633),(1831,9335047913926496157736),(1832,77078356151939224357576866),(1833,869299194305044640),(1834,8301967182756507205777),(1835,9335065932723455115348),(1836,9335169515514951745656),(1837,1139532216055480348),(1839,1139534415614607388),(1840,14905446628856040898589),(1841,572007736318550042),(1842,262463237855265752723526688774),(1844,32989308690452),(1846,15503622196),(1847,105559626006548),(1848,1139516821281841314),(1849,53330676531260),(1851,122406949266710146943524885),(1856,454892702778236933),(1858,311992928795602618697717760029),(1859,47832312840221),(1860,53332152852509),(1867,869299194305093801),(1868,105009669398550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185a5dac4dd06bd 0x14bc2b04617885a 0x2af45668b3a9793 0x315a59dc4971792) (w 0x5540b987ab13f2 0x2f7613c83309793 0x2dfa5f1c3c510b9 0x265a5f6c31f0642)) (q (w 0x145454449978712 0x15044284a898a1a 0x1b7a611c8610112 0x217c42984df1932) (w 0xb5c0bd81551792 0x6cc196834f06aa 0x218432f87f30576 0x19940e1808910a2))) (q (q (w 0x117a0bdcbe310ae 0x1fcc0bd82651846 0x22442888610cbe 0xaee2a0886082f7) (w 0x5ec2fb8c230925 0x2b84703417b90c2 0x1324321449384b6 0x32606280c9091e)) (q (w 0xe9a264c4991099 0x1e82321cad918d2 0x10ec42646df8216 0x2f2663b885295b3) (w 0x214a391c723108d 0x10fc21d87ab19ea 0x2f8e42684cf083a 0x4725f6c31b17d9)))) (q (q (q (w 0x9603580a3004a 0x196c24d84510915 0x27e40ac87ca8147 0x20a2611c7cf10b2) (w 0x1eac70e884d0b6e 0x308c1fe8c951b52 0x21744aa852f13f2 0x2aa47304c23878a)) (q (w 0xdbc09f86c11b3e 0x11a41f280c10c4a 0x11c1da871508ca 0x56408b811d1846) (w 0x27e43e788591092 0x20e0418aaa8183 0x211c0b88b6f1099 0x21744aa852f0182))) (q (q (w 0x14fc6d140c1878a 0x127433a413f8a72 0xf1442e895510a6 0xf9651c87ce86df) (w 0x304a520c4cf1481 0x1ce45c64aab887a 0x127464a855c9847 0x21744aa88530876)) (q (w 0x6cc4144c2f878a 0x21542b585990b6e 0xe6442b83890b5e 0x30c61e2885d12aa) (w 0x214c1e4852f185d 0xf261e2885d12aa 0x140c42784cf0181 0xf246d1858310a6))))) (q (q (q (q (w 0x2554429849d06de 0xd7a060c3c510ba 0x2a844a68acf00aa 0x1d844018c5515e6) (w 0x21642678739109e 0x255430685e90182 0x215c2b583c510ba 0x16bc42a86771592)) (q (w 0x17740b0833f1a92 0x1f3c5a48dbd108e 0x3043f98b390626 0xf1442e89550cbe) (w 0x21842a088610cee 0xd7e1e2885d12aa 0xdbe24689710dbd 0x20943e743c98a72))) (q (q (w 0x308a3b0c0c10b07 0x1d84427897d08a2 0x1d861e2885d12aa 0x368c6218583109d) (w 0x30c44aa87610792 0xf261e2885d0182 0xf942c1cc770181 0x25541e48499109e)) (q (w 0xf261e2885d0182 0x12645e08b8d01ed 0x267c427897d0252 0x115c28684cf09c2) (w 0xf1442e89550f9e 0x33ea1f2c0c10792 0x215c4148b110366 0x123433080fb0b6e)))) (q (q (q (w 0x1c523b0c50d1512 0x1d8424c884f13f2 0x215442c845707ca 0xf242c185170b5e) (w 0x255461880c106be 0x1c521f2c3c510ba 0x1f3c4fc880389c2 0xf946d18c43109e)) (q (w 0xd7c1e485170b06 0x16bc42a895510b2 0xd7e06083c510ba 0x1f3c4fc815b1005) (w 0x126442783c990b2 0x30c442a89550ec2 0x16bc060835f07fa 0x18321f2c3c510ba))) (q (q (w 0xf9443045838bfa 0x21744aa835f0b06 0x338c1b743e5878a 0x133c1e4884f0932) (w 0x10ac3d581650aa2 0x10a41fe8c3110aa 0x21744aa835f0b5e 0xf6a214c0c1078a)) (q (w 0x28843a0870b18ee 0x1a8442b861b0ce2 0x212421485e90bf2 0x21841fe847d10b2) (w 0x21744aa835f0b06 0x14fc1f280c1078a 0xd7c1e2885d12aa 0x16bc1e4885487cb)))))) (q (q (q (q (q (w 0x2554228884f07fa 0x21741f2835f0182 0x14f430640c1878a 0x185c2ae435f8bfa) (w 0x306060884c8793 0xb0434384611399 0xf9633589151372 0x2f2214c65f08bd)) (q (w 0x2f632f84291a52 0x2fda1d1c3a3179d 0x9b46ac446182ce 0x4fc07b8c028b07) (w 0x3c248848d0c52 0x114424c839b000e 0xd92248c84d021a 0x28c61687ed018a))) (q (q (w 0xe8e08683a28147 0x368a2fcc50d1475 0x214c29586178a02 0x1b7a260c4c10bf2) (w 0xddc42645f9821a 0x1306260813f08e6 0xa8c24784c7019d 0xdec3d0836f0bf2)) (q (w 0x11443f9884d0922 0xdec42640cf8982 0x11d4314848f0bf2 0x33e2608451019e) (w 0x15441e1815b07c9 0xabc13c8ce886df 0x14446418ae30556 0xdbc28b849186de)))) (q (q (q (w 0x27f407d82090b9a 0x123c42f88551372 0x18a43268651099e 0x214c067847708e6) (w 0x130422888591092 0x228c5228846819f 0x114456f885f1372 0x33e06784cf17c6)) (q (w 0xdec26680cd07a5 0x17c42684510546 0x18a4315830d091e 0x1fcc067847508e6) (w 0x17e2066c4c108a2 0x18a4247847306fe 0x11440668c030982 0x145c17b8490819f))) (q (q (w 0x214c3e78a3b1372 0x3ec06784cf0a02 0x18a4326848f10be 0x130406683d71806) (w 0x33622888591092 0x216442480fb0921 0x19845d88856819f 0x2ccc28680cf091e)) (q (w 0xb8c17b855105fe 0x1f3c335815b1372 0x1404283885310be 0x114442c8849099e) (w 0x15ac5ca40cf87ae 0x1d3c42b8aad0baa 0x1e2407e866115c6 0x124424787491906))))) (q (q (q (q (w 0x82428685110e3e 0x216442489fd06de 0x26e4228845d08fa 0x214c1eb837f94c2) (w 0x11cc63b82fe88e7 0x217a239c8530cd6 0x11ce23984c18182 0x1144239896912d9)) (q (w 0x10dc4764473909a 0x3ec0688db3019e 0x45a067c0cd08e6 0x3ec067885318ee) (w 0x33e06680d108e6 0x2132239c00f174d 0xdfa263c7f30546 0x217c28b89fd07ba))) (q (q (w 0x133c39c85511726 0x3ec24684c707a2 0x56c06680d1022e 0x13321bfc0cf0f9e) (w 0xdfc01fc471007e 0x123c3148633098e 0x33c22887f3091a 0x1f3c0ad811701f6)) (q (w 0x4fc066847301a2 0x14ac6d1413f819e 0xdc476437f8a4a 0x18c3d58b4f012e) (w 0x45c08c815502ae 0x1ac4426403781a2 0x3346d1803701f6 0xde067813f10a6)))) (q (q (q (w 0x13ec067837f0ab9 0x10ec09f8853006e 0x1f3c426813f10a6 0x7fc1a140378992) (w 0x59c18d87fd08c2 0x55459d8bc8819b 0x217c3268a5c819f 0x218432f87f309ce)) (q (w 0x4fe3e784cf006e 0x125c2968ad90ab9 0x214a1bfc03710c2 0x4fe267837f027e) (w 0xaea1bfc1ff0ff9 0x8f44e842bb806e 0x131e33b86ad1916 0x126c5c780a30f0d))) (q (q (w 0x125c1e440a388a2 0x131a1e4c2bb099e 0x139c42f84c98c9a 0xdc430865f10a6) (w 0x1f3c3f984cf0576 0x217c57689308bf3 0x1f3c0ac867d00c2 0x17e424b813f108e)) (q (w 0xdc430865f0576 0x185a15dc5f90792 0xfdc1c143c989f6 0x39454c403b8076) (w 0x39401089768707 0x96405743f794b2 0x185e2bc88508bf3 0x174a36fc02306e5))))))) (q (q (q (q (q (q (w 0x2bd22e9c6bf0f02 0x1d3e233846507c2 0x13ce27c83b909e5 0x13e644e80091101) (w 0x1f6222dc45b1369 0x27a23b0c86905de 0x68c2f247a188ae 0x22446a45e58ca6)) (q (w 0x14046dd47ab918a 0x9340ae47cf89f6 0x88c1ee897e82bb 0x30141a2833f0d1a) (w 0xbac3fe47ed96d6 0x1f640ac831b067e 0x24460868109f2 0xd4a401c1050112))) (q (q (w 0x2d6412d850d1d32 0x41423e86651682 0x2404488050612 0x169c2548c5e84b7) (w 0x199412d8e57085a 0x24044800108fa 0x2a54348425b82e2 0x180c3548e570a4e)) (q (w 0x200c46486770cba 0x17ec2f8825b10d2 0x2404486810002 0x17ee0b9866284b7) (w 0x180e0b883090f61 0x27fa331c0e116f5 0x27223d8c25d1c4e 0x26e4344812507ce)))) (q (q (q (w 0x19ac34584b10cd6 0x49657189150812 0x11442ae8b5f0749 0x200e24c852d0876) (w 0x5fc451c6550fe5 0x2034476ce7318f6 0x2fe05f88231006 0xc4c19f8155134d)) (q (w 0xba445148038fee 0x128c401817f82fe 0x208c476880d0876 0xc4c05f88090abe) (w 0x1fdc008800b002a 0x157e1778018817f 0x200e008800b002a 0xcfc451c1590031))) (q (q (w 0x2c00a83131006 0xf52401c7f70022 0x114c3d08443165a 0x2243cd81850306) (w 0x61600a800b0022 0x1fcc4d982e70031 0x197c1af81850c9e 0x22433b8e390f36)) (q (w 0x2fc40288031046 0x1fdc008800b002a 0x15408340bf9002 0x344c49482af003e) (w 0x43c19f4107820a 0x114e32f8a3c830b 0x19a430d8c0d0d65 0x33844f588748f43))))) (q (q (q (q (w 0x23b608282ae9007 0xb741768d0b045a 0xc6c4248859024a 0x214433589730812) (w 0x1a22498c95510be 0x25a6176833d0406 0x267e48a82311399 0x269e27d85011125)) (q (w 0x395a272c64509c9 0xacc4c149b58a06 0x261e32a89869307 0x39524e4c52700c1) (w 0x140421949e982de 0x69632981a48867 0x29ba4b6c4a312d9 0x5bc507445788ae))) (q (q (w 0x174e2dd85d2941f 0x2cba51dc5bd1a15 0xb9c7424a3d8c9e 0x1fd618c87f494b3) (w 0x1fb237fcb850dfd 0x143436647ed970a 0x225633e889494bb 0x106a530c2ed1595)) (q (w 0x81c4ec442d885a 0x1a2a537c2f31232 0x22f2544c66d0962 0x2a664668a958112) (w 0x47408d8101076d 0x2b660fe857a9597 0x73240dc81b10d1 0xb0c3ac4aed9702)))) (q (q (q (w 0x1d665318ac68587 0x37f2325c64b0bb2 0x37f221cc42f0872 0x462531c4fb0a02) (w 0x2aea596c06d01ce 0x22fa523c52f148e 0x240259dc0890012 0x10146b94b4f8a56)) (q (w 0x4c409989b896b3 0x100c20089cc8267 0x210c00488328807 0x8a4118859a9703) (w 0x7de29481f6974f 0x14a62b083ef0ac9 0x235a0a0c1410619 0x16cc45a4bb1820a))) (q (q (w 0x2f3e0d988ec9793 0x243a491c1b31245 0x2a2c244869f0faa 0x4141c48a8b9a26) (w 0x4145454bf791ae 0x69c118870c9517 0x2c440c5847f055e 0x210c2be8cf90366)) (q (w 0x18c1d985b706d6 0x1fa408b811b14f6 0x2274481856502aa 0x22446384a3020a) (w 0x2a2c55788f10ad6 0x16dc421418b8876 0x16bc0c5850d19f2 0x1f120c5c8d717ee)))))) (q (q (q (q (q (w 0x18c03d811b02ca 0x14542c8896a80f7 0x7a0d3c10503aa 0x1ca444e86b90d6e) (w 0x35fa35bc3330646 0x113439484870ea6 0x41415086b70646 0x217a150c3330372)) (q (w 0x24cc28689350d9a 0x243c19681051046 0x1b3608289330a2a 0x1ada150c50f0541) (w 0x2abc08282a1180e 0x12f2150c1a70372 0x23c42b5857b0bae 0x18c3c481db0342))) (q (q (w 0x56c5fd811b14f6 0x276442f82b10fd2 0xafc0f082c104be 0x208c44e81ab0542) (w 0x6864218aaf020a 0x313c28a82790d6d 0x333c1188cad055a 0x1b3455781050342)) (q (w 0x14ec35641a19086 0x96404a42a18cfa 0x27647328976812b 0x175e5d187e8857f) (w 0x170a1bec37d0bc9 0x97404c86c114f6 0x1ac12845c382b2 0x1c4435bc11d00d7)))) (q (q (q (w 0x398435f86c114f6 0x40407e89bb13d6 0x118406682db05d6 0xfdc70f42eb82ce) (w 0x170c17546cd97aa 0xbae5ea80cd0202 0x6f4381879719c1 0xb145b28d3b0e56)) (q (w 0x1cac40141bd9686 0xc6c3358ae305ba 0x1b340ff81bd03fe 0x27ac5ea80cd0202) (w 0x118418d8b311376 0x472066c2eb02ce 0x21d209cc1170272 0x2f4c42a8c7514ca))) (q (q (w 0x3ec1c4811701a2 0x17bc49d848b10ae 0x30142a8850d0802 0x218432f872316d6) (w 0xaec22880370932 0x213c0b3833310b2 0x127452241bd909a 0x173c68d89188577)) (q (w 0x26e409783e488c3 0x14542698e630aa2 0x1b3628a899e87cb 0x1c0e5f58a4b17a5) (w 0x1e5a391c32d1871 0x2b5410482c31a7a 0x1a2c3438c75129a 0xcb438187a110aa))))) (q (q (q (q (w 0x2fac07d813f10b2 0x114424c848b0712 0x215c01b88610cbe 0x1554200884d0bde) (w 0x218409f85410aa2 0x2f2067c0cf006e 0xdc43087f30a82 0x33c42f845d12fa)) (q (w 0x33e3838aee817b 0x300409c873d0dbd 0x2aa09fce2717d2 0x18ac35440ab84ce) (w 0x1b7e297855c84cf 0x502381c52f10a1 0x293c38641418c5e 0x1c1e0b388468c5f))) (q (q (w 0x1e2c1e385d51a49 0x1d4e56989188e7b 0x2e4a3c4ccc5145d 0x1a6c0bd479789ce) (w 0x1e863f6855482f7 0x1ce23f6c4e705de 0x166a39cc4c906be 0x2e9c1a18221044e)) (q (w 0x138c291854c8443 0x9b421f8b72844f 0x1d3458184908a47 0x21641b785111092) (w 0x144442483af15e6 0x137c42c836f0a2e 0x2fb458f4491909e 0xf8c0ad862508d2)))) (q (q (q (w 0x137c42c82251902 0x82424882090cd6 0x137c335868b0d0e 0x30442f8491909e) (w 0x20a4427817b10c2 0x88435f40c190a6 0x2bd41ba80530e66 0x2d4383822516d6)) (q (w 0x213c26f8c0510b2 0x32e41c74053908e 0x101c2c5861f1902 0xabc49182ad0632) (w 0x118c2a38053199e 0x137c423885908ca 0x1662029c1b3109e 0x110c31082ad0da2))) (q (q (w 0x2564025417b8c4a 0x2c442cb8ad50ad6 0x118c029854706da 0x215c0d9817b08ca) (w 0x212442c884d0b4e 0x150432f84df08fa 0x11ec430884f1052 0x14e18c86be8097)) (q (w 0x30426084910095 0x391442a404b90a6 0x2c442f48df28183 0x214419685a710ae) (w 0x12c060884d017a 0x2f6430882910a6 0x6cc060c5a710ad 0x45c00f8b4b189e)))))))) (q (q (q (q (q (q (q (w 0x72442885c3020a 0x211c4268167037a 0x11744248859017a 0x2f641488530096) (w 0x27d467c8b591395 0x216462e86cd0a2a 0x214428a82271092 0x30fc1f2866b006e)) (q (w 0x20a442c803710a2 0x2f60258853017a 0x218432f85410e71 0x21743f98955006e) (w 0x2f442f41bd878a 0x12e2db804b037a 0x41405ec1a718f9 0x12e025884c834f))) (q (q (w 0x21320dec1610fd9 0x6cc49842218b6e 0x41442f8ae3055e 0xc6c01b885112aa) (w 0xde1e2885d108e 0xc6c0d989971a41 0x127429780c106eb 0x213c0448851109a)) (q (w 0x20a4423804b006e 0x306693804a806f 0x2d6c42883891965 0xabc31180fb020a) (w 0x14d4060892b0552 0x3892060c04b0366 0xaa432f8cb30c76 0x4141c4862310a2)))) (q (q (q (w 0x333c2cd859501f6 0x6cc02580c10bd2 0xdc4308e6d10ae 0x213a01bc2211052) (w 0xdc0258089065e 0x213402587030183 0x3045d788508443 0x3060258221109a)) (q (w 0x213c2518ac30791 0x30402580370112 0x88415d88508443 0x3045f1804b006e) (w 0x33ec6564037909a 0x105c69b404b820a 0x232c41287da8183 0xd441ff83548443))) (q (q (w 0xf164bc88208577 0x2ae20d6c1ad15d9 0x290c67843c98a62 0xda1f2c24104da) (w 0x15e44d943ff943e 0x33bc467441785ae 0x124c1a985a10626 0x334a231c4171012)) (q (w 0x20d423188cd0af2 0x314c34b446384e6 0x105c13583531012 0x404608447b88c6) (w 0x23445008197126a 0x2332248c3fd01d2 0x141430584910b62 0x22e423d84cf09fa))))) (q (q (q (q (w 0x105c13583530626 0xca4586447b88c6 0xd4c23d864d0a06 0x202420b846304d6) (w 0x104c2cf85b8882f 0x98405d823d1602 0x176c31986791406 0x25e43168b4103c6)) (q (w 0x140c5b38253131e 0x78e4ba83091012 0x20a11ec8091bfd 0x3044232856b0c4a) (w 0xff42d380e3119e 0x1414579860b0fb6 0xd4c11e84cf09fa 0x22e4453830911a2))) (q (q (w 0x8f41f28136847b 0x25d441a88cd114e 0x233a09bc66503c6 0x10142c9423d9952) (w 0x13f428280ba84c3 0x11ee18480368827 0x26ca1f0c3e11419 0x202450f80370c2e)) (q (w 0x14c405d449185ae 0x38c50540bb8a4e 0x1d6c35144c189da 0x31fa2ccc31b0366) (w 0x76c12a825f143e 0x23940d0807b030e 0x70c23e81050316 0xac400488230caa)))) (q (q (q (w 0x2445a800911f6 0x145427588e480f7 0x6860048823121e 0x3443e281571251) (w 0x195450f8937007a 0x2441187e90562 0x22d201eccad0342 0x243a0d0c0090b56)) (q (w 0x333c0258cad14ba 0x4140d588fb1046 0x68403d823b0012 0x68403d81ab007a) (w 0x1ee07986e0807b 0x23940d0c4a31169 0x34460e88d717f6 0x2b144a542558fd2))) (q (q (w 0x22d43e28091087a 0x24a45bc815700c6 0x97e4118bfb11ca 0x16ae45a87f111c9) (w 0x22d22dcc11702b6 0x142d545c38fe2 0x252c50f82970346 0x97c46b88230652)) (q (w 0x1954068807b0fd2 0x1954109894a84bf 0x97e421825f1046 0x2394009837d0009) (w 0x2fbc4a5852f13ee 0x95402f85b901f6 0x95623e882301a2 0x14472852f14d9)))))) (q (q (q (q (q (w 0x287c14a81a306fb 0x11f441183291296 0x1fa412a810d0b57 0x95461d88d684ab) (w 0x16ac46b42558626 0xc4c15580fb020a 0x18fc320825500f6 0x210c12f863704e2)) (q (w 0x23ec2d0837c84ab 0x3ec08281b311ae 0x22d212fc2ab0552 0x250445a437d92ca) (w 0x10d405841a18342 0x300c04384ab00ee 0x96432086650caa 0x2d5a043c27d1046))) (q (q (w 0xb2409340b19046 0x1dc021807f027a 0x10e0ad84770956 0x1ba4021837b1169) (w 0x142c06984af13fe 0xb5c60b828f17f6 0x227432a84cf0162 0x97c00d827d0cca)) (q (w 0x37a43e2827116da 0x41431b864111ca 0xb2c23c404391ae 0x1f140438043171a) (w 0x4140d088e51bd2 0x199432a837d11ae 0x1ec320827f0f26 0x1de07e8ab48087)))) (q (q (q (w 0xecc1f78c870a15 0x235c51b8389116a 0x110c22884c308d6 0x15ec1f1813e80ff) (w 0x15ac10840878afa 0x34c08d80870c42 0x23940828bfb02b6 0x22d424c84a311ae)) (q (w 0x104478807f08ee 0x117400d8291006a 0x61c14c8c17113a 0x195403d80430536) (w 0xc8c13c82ac8037 0x84428a81b311da 0xd60368105090a 0x29ec656872f08fe))) (q (q (w 0x1b6408d811700ff 0x168c47d81b3155e 0x239446b815b020a 0x22740e584a317a6) (w 0x2c645a80b31086 0xccc00d8793168a 0xa6439b821f182e 0x1ec42182550086)) (q (w 0x2543e2401b8caa 0x256411815502ae 0xccc14880b10f25 0xa6439b821f182e) (w 0x1ec42182550086 0x2ec408d40b18caa 0xe402080950dc6 0xa6c058888f168a))))) (q (q (q (q (w 0xa6439b8301182e 0x1ec42182550086 0xd201cc01b0caa 0x45c0698a7b0e5e) (w 0x56c22188d7020a 0x2c2447284790dc6 0xe403488b51096 0x84c14d889d0666)) (q (w 0xa6439b821f182e 0x1ec42182550086 0x170c00dc01b0caa 0x12641bc8768806b) (w 0x3443f488b50736 0xe623e88e5000a 0x1401c8bd31169 0x210c23e803511ca))) (q (q (w 0x34c03f40358036 0x333c08d81170462 0x22740d986d911da 0xe6472815b020a) (w 0x188415681c7010d 0x34c5a2821104e2 0x46c08b806d01a2 0xe447d85a311e2)) (q (w 0x2274472815b116a 0x2ba01cc1051086 0xecc04880a901e2 0x1bc3e28173087a) (w 0x9f42fc404180c6 0x2d14048843d00e6 0x2de40ab80d10f8a 0x168c1ce80410236)))) (q (q (q (w 0x208c251818b11f6 0x235c01c81051086 0x6c0038045006a 0x22d422e83330caa) (w 0xac06740078fd2 0x9e418f82cc8037 0x138446340358ce6 0x1060048a948073)) (q (w 0x15b2021c1ab1959 0x2cf2022c53f0a72 0x9ec5ee40738a7a 0x16b4002883080f7) (w 0x22a4253847d0b6a 0x235c04488c680ff 0x2a9c4a582ba810f 0x16cc40040918566))) (q (q (w 0x2f5a048c0370122 0xdac4f0409580de 0x2be6c984688153 0x34a4526860f0f91) (w 0x252058c657064e 0x16ec1018e4716ca 0x378c4f28e0f039e 0x23a204ac1b3031e)) (q (w 0x250c3eb40b39bd6 0x2442d980cf84e6 0xb5c5ef87d681e3 0x4f615b826b06ae) (w 0x16b445680951155 0x22dc09e88310b4a 0x200407888b50162 0x24604883330b66))))))) (q (q (q (q (q (q (w 0x1f6a058c089114d 0x2c445240f19286 0x1ecc0708cc88163 0x5c40b687d71152) (w 0x4f604885b51062 0x1f6c09fc0890fb1 0x4f62d9813c8317 0x6cc0b88d071151)) (q (w 0x169445685b51062 0x534021823e8343 0x287c22f85ff0a1a 0x1844196834f060e) (w 0x20040d088b70cae 0x4f401b82b30b66 0x265403f40438122 0x199445389851306))) (q (q (w 0x10c2d982b30c92 0x73a021c13d006e 0x40449c89770222 0x277c5c8831f01fa) (w 0x14540d3407f8366 0x6e45ba82328123 0x4f6190822b0bda 0x2e5a0a6c3f71605)) (q (w 0x63c58e41a185c2 0x6ae5ac8488834f 0xaac16182291bb9 0xf8c39d41cb855a) (w 0xb42bb873a839f 0x8464bb8a1708d2 0x216a109c501045d 0x111c01183d90202)))) (q (q (q (w 0x45c2aa811d0892 0x38c51a86bd1472 0x155210fc15b09c2 0x185438a422b8802) (w 0x8ce3d7874c845f 0xb5211fc2250205 0x9560fc832d13e6 0x250c17a84e71381)) (q (w 0x97e13b8d0e84b3 0x9de1ca852b0835 0x3352147c06f0cc5 0x1eda148c03713f2) (w 0x22e441a87db18b2 0xade0748a008537 0xaee46c80891191 0xb2640280891011))) (q (q (w 0x84a165c525175d 0x22445f42138946 0x111c1d74301919e 0x63c232846907c2) (w 0x285c3458a010412 0xbd450543278cd6 0xdf6341803686f3 0xa321cec3fd1bf9)) (q (w 0x9643eb441b840e 0x21c01e8006886b 0x139c3ec400791ae 0x63c15b403d89be) (w 0xce01983ce856f 0x232a21ecb3b119d 0x104466446b922e 0x11e616c86988083))))) (q (q (q (q (w 0x2bea23fc49f0ce9 0xbb438744a78c3e 0x129e25382888957 0x5e60bc84cf1561) (w 0xda261c0e31c2d 0xba40bc4005800a 0x22d400088a68a17 0x15b64f680048003)) (q (w 0x239a2bec8650f6d 0x2a243f645498a92 0x9fc079829c8b57 0x170e17489b28b73) (w 0x11c2287c50f1b69 0x17e632384510936 0x2f54155807b055d 0x183e17481c480f7))) (q (q (w 0x3bc5ea82f31625 0x277457d40dd81ba 0x18562678a3e8c23 0x210a30bc00d1505) (w 0x18fe415862d9ba6 0x190643582ef0fb5 0x255a324c93d1195 0xbbc3ee46638812)) (q (w 0x1a6659889fe8d07 0x34e230bc0130c2d 0x2f540e48bfd076e 0x56c270822e8dc3) (w 0x1c0e4a287da8dc7 0x2caa383c171148d 0x14e4663471582b2 0x133406383628e67)))) (q (q (q (w 0x219a063c471171a 0x2c0c49a44cd8086 0xa4614889b28e6f 0x1a2239cc0d5022d) (w 0x1c2208ac2f3022a 0x1d9c4d9873b879a 0x5023adc27317aa 0x14b4315830d13b6)) (q (w 0xad615a80368283 0x2fe23b4c52f1199 0xc5402947c98a06 0x1fb632d8a9c80a7) (w 0x13fc326803f08e9 0x393c4c6403f8cf2 0x1b3e36780368fe7 0x36ea159c2b3006d))) (q (q (w 0x4240fb8acd16aa 0x38ec23848038666 0xeae1d58ce29043 0x14f4490841513a1) (w 0x34a43f9453d8cbe 0x20d432f84510a7a 0x21043f786770012 0x1504422453d8086)) (q (w 0x1ab456e80368fe7 0x210a412c62b0caa 0x13144b1482984b2 0xdc5a8808d08ea) (w 0x14f42a288251052 0x197c24780fb00be 0x131642287f308a2 0x27fc0cd85cd0e99)))))) (q (q (q (q (q (w 0x19b406c80eb1922 0x1a2c4d9868d0c3a 0x36613982f5191e 0x364345861d1221) (w 0x20e206cc4e705ea 0x9540c381a3097a 0x36401b8a1f053a 0x23423b84cb06d6)) (q (w 0x1ab441d86350c6e 0x20f44168ac91756 0x14f442185450fde 0x19f404640d981a2) (w 0x151406880d90c76 0x3665fd853d065a 0x364314862b0d59 0x14346a540d9865a))) (q (q (w 0x210c262883501b2 0x87a06cc8450a7a 0x20cc075c83d105a 0x8cc36340d981b2) (w 0x34c52a851313fe 0x46c6a58b69003e 0x20b4082815b17f6 0x10c4208b81107a)) (q (w 0x20c20c3c83501d6 0x3ac41981870932 0xda06cc7cd01b2 0x14c43e741878b8e) (w 0x1c320cdc5650ace 0x6ec317423394f6 0x128c0cd42558372 0x22462888348337)))) (q (q (q (w 0x42421d819b1066 0x211406c88371062 0x128c40140d98666 0x1a3c41a80891066) (w 0x138465f87ca8213 0x20f43e68d7d0d7a 0x13166a587cc8337 0x20f441680911395)) (q (w 0x317428a866b044e 0x21040448b810d9a 0x143a265c0d90086 0x1de2265c4cb020a) (w 0x25944b8848d0216 0x87c3e6453d8932 0x20f4416853d1066 0x132c41a853f072a))) (q (q (w 0x14f6084883707fa 0x20cc07d84990919 0xdc3e6821f1746 0xe5441e882d0a7a) (w 0xff426588350a7e 0xd42265c109106e 0x20da29ec3551ce2 0x3ae3e6810901d6)) (q (w 0x1b341138d7112fd 0x20f4416883514be 0x1a1c34582090d36 0x24522b3c0d90cd6) (w 0xb8c3e645c79906 0x20ec2b58a21155a 0x1d042e3850d0bde 0x20f441683af0e16))))) (q (q (q (q (w 0x20cc23e820901b2 0x16bc41c45c781d6 0x1a2c2b385c70b9a 0x19ac08488370d0e) (w 0x594614456781b2 0x35c411887050eae 0x26744e685510a9a 0x1a2c104883d0a22)) (q (w 0x19ac08488370d0e 0x145c2a645c781b2 0x20dc2e385670806 0x20dc51980d90212) (w 0x25c406341098212 0x2f046dd86790a72 0x20d422884991886 0x210c5c08e4f0c9a))) (q (q (w 0x3ac08488330fde 0x31e02188410996 0x354a084c10b0919 0x25143e644038ea6) (w 0x18fa265cb51006e 0x10dc4d0454d8d02 0x17fc63086aa8acf 0x18be2a086e48b8f)) (q (w 0x296a355c4e714b5 0x14dc32146e585d2 0x14fc6dd464387a2 0x9fe13f80368e17) (w 0x2302269c4d30aa1 0x1f623a9c9030012 0x169c452475782b6 0xda3f9c0890012)))) (q (q (q (w 0xa4616b83090522 0x15fc46483130269 0x4140ab87b50ffe 0x96c21e41358112) (w 0x4d6148847d026a 0xdc51e8cfd1065 0x4fc45e81351d0e 0x24423588050b5e)) (q (w 0x22445f808908fa 0x25ec2c8804a8123 0x11f40ea80911036 0x1fcc04488bf020a) (w 0x56407084f48123 0x36ac17789d2826b 0x67c01b413f982a 0x75614b8036833f))) (q (q (w 0xda12dc299006d 0xa7401b4291860e 0xa5614a8036852f 0xda07bc28301ed) (w 0x3cc01b42998ade 0x3d607a803681e7 0xda14ec64f006d 0x194c01b43078caa)) (q (w 0xac615880368613 0xda13ec27d006d 0x68c01b4305860a 0xae614182b88347) (w 0xda2b7c947006d 0x223c01b464f93ae 0x17c62f880368ca7 0xda0f3c1e7006d))))))))) (q (q (q (q (q (q (q (q (w 0x257401b46559282 0x209648480368fe7 0xda11ac235006d 0x227c01b40038006) (w 0x20ee4c780369053 0xda362c6c5006d 0xeb401b484792ca 0x21264b08036875b)) (q (w 0x3372425cd2b006d 0x370401b484d8506 0x214614189f8909f 0xda429c975006d) (w 0x376c01b44eb89d6 0xd061a0803690ab 0xda3e9c7d3006d 0x2cbc01b48579d2e))) (q (q (w 0x178614185e090b3 0xda0d2c1a5006d 0xa0c44c440b8816 0x217652b803690b7) (w 0xda42fc983006d 0x261c01b4861968a 0x180e301803690eb 0x11ca2f2c5e5006d)) (q (w 0x1c01b44738506 0x16e62dc8036800f 0x21e2c3c5006d 0x4dc01b40018506) (w 0x78e0f18036826f 0x2c6a01bc649006d 0x289a141c3711346 0x2312011c0230042)))) (q (q (q (w 0xcb443446498f7e 0x229c58a84128f7f 0x22660808d82911f 0x55c0318c250f6d) (w 0xa6a44fc1170232 0x23b60318113184a 0x25c0a78a6718c5 0x4740ab87b713d2)) (q (w 0x38c44f80fb11da 0xa5a44fc8b90316 0x318c056821504fe 0x25c0a783471296) (w 0x55c14d40ad93d2 0x168c466414f8f6e 0x6cc60888cf042b 0x2b407d82ad165a))) (q (q (w 0x189444c889f029e 0x12a407184650c06 0x214c14e847b106a 0x22e440488d10cca) (w 0xff40c584fd099e 0x223c2ac85570826 0x25e409b40ad882e 0x5c4056841708f6)) (q (w 0x233440b897e815b 0x16c4116840916e2 0xc4c4ef86a3122a 0x2214468826b06a6) (w 0x3a40b8866b1172 0x247c17982e105ae 0x4de45c80ad010e 0x4dc15d832d0ded))))) (q (q (q (q (w 0x22e40b8891f05ae 0x245209bc80909d6 0xa6e33586a30cc6 0x21c1a3c4ed0315) (w 0x3532209c8b9015a 0x11a4312877501ce 0xee41f08c810a3a 0xbe42b98b948773)) (q (w 0x2c0c1db87210e7a 0x294c073807b0202 0xa6c2238b71077a 0x234419985450772) (w 0x82409b8835110a 0x1024209868b13fa 0x19ac45c86a3122a 0xc9a1dcc0ad010e))) (q (q (w 0x10241dc89df01ba 0x221446886a3122a 0x104c3458137106a 0x22e405680870cd6) (w 0xc9e652835081bb 0x9b4193814f17d9 0x199406e831306a6 0xb5c09b817111a2)) (q (w 0x104c34589fd0412 0x37605680870cd6 0x229a0a7cb030231 0x2e640c543278b4e) (w 0x233a1a8c0ad010e 0x4dc41a81b3064e 0x293c39282f8864f 0x189423280e30202)))) (q (q (q (w 0xc9c4ef82a9055e 0x22e444283330412 0x3624467432786a2 0x286433482a90366) (w 0x2b404383270d0e 0x37415d8137106a 0x22e40568087068e 0xd1e260818a864f)) (q (w 0xc9c05680871172 0x2c5c1f288ce864f 0x5c4404835306a3 0x37415d8137106a) (w 0xd1a06ec3270626 0x2b404380dd05ae 0x2dc44ab40ad9172 0x4de2768a0a81bb))) (q (q (w 0xd541ab83290921 0x235a193c26b02e2 0x9cc20b80f181e2 0x5c441a83270562) (w 0x5c423180f0864f 0xd1e19381c304e6 0x2382099c1330235 0xd5613982ad1c8e)) (q (w 0xd521abc0e51c69 0x6340c489df063e 0xb5c2bc8288831b 0xee607e86c086ab) (w 0xef63248089119d 0x125c22886511041 0x92632f824887c3 0x2b7c062805f1021)))))) (q (q (q (q (q (w 0x14b432f84511a2a 0x12aa062c49708a6 0x12645af43e585ba 0x34c07f441388a2) (w 0x105e29a8bf881ff 0x2fe2231c7f10f39 0x2ffc00c44ab8a5e 0xd2c2db886089d7)) (q (w 0x42c358434b8aca 0x12ac28084fb002e 0xecc65d80328aaf 0xdec231403388de) (w 0x12ac40a803308ee 0xc3454d843b0aae 0x114424e83950a56 0xa5c1a582bc88c7))) (q (q (w 0x1de41b18b9110aa 0x16dc1bd846f058e 0x1fda237c43b0766 0x1fbc03e85990bf6) (w 0xf3a03ec49d0016 0xc342288033127e 0x16dc03e4033872a 0x1ac407d85b308de)) (q (w 0x15d431b8395061a 0x14ac3f8803308c6 0x114425585570876 0xcc41385af093a) (w 0x155c255849d0fe2 0xce29584130876 0x17a421681471629 0x127429586b10066)))) (q (q (q (w 0x291409f4033872a 0x95c3b2866b0d16 0xe940068dab06ca 0x155c21d80330026) (w 0x133c28184fb0a02 0xce24e84510956 0x1f627e85050545 0xccc3ec87611895)) (q (w 0x9344dd413f8636 0x245426d8990861b 0x26e21cac9b915c6 0xe56177839509de) (w 0x118e41985b71149 0x12e0d9804b199d 0x22942d38105117e 0x12ae231846f9172))) (q (q (w 0x2162280c20315b1 0x22ea2abc29d100a 0x24423780050d1e 0x32b445c446f8b5e) (w 0x2934357865f0a1a 0x22fc0d98b110bd2 0x11bc46488291952 0x20cc40285af117a)) (q (w 0x1d7c214446f8aae 0x1aa22abc8c9100a 0x156632f867d0a6e 0xfcc31e8d0d052d) (w 0x25e456385af0c96 0x32d22b9c30908f6 0xcc5b38d15186e 0x285c59182108aeb))))) (q (q (q (q (w 0x189430a8bae8423 0x14bc24680fb055a 0xcc434849d0366 0x18de2978bae8bf7) (w 0xe245ad86210c2a 0x17ee01988690bf6 0x94404784210049 0x23e17387da804b)) (q (w 0x2bec30ac3e70ba9 0x2ada325c2e90d16 0x277a29ec53d1bea 0x1852328c22d0462) (w 0x7843e08d45031e 0xb7c17888e08c2b 0x12f406a8b0e85e3 0x15ac515857b12ee))) (q (q (w 0x16dc45344bd84e6 0x12444c080f08cc7 0xd541a740f184e6 0x229a1aac665194a) (w 0x151401b84918b5e 0xdc1398354806f 0x2f644654037865a 0xd4201bc32d006e)) (q (w 0xdc1a8c8351012 0x9740378788806f 0x1ffc0aa87db0f6e 0x233407883ff06a6) (w 0x40407e832d1622 0x17fc46781b3199e 0xd4401b85e90bee 0x22144048663106a)))) (q (q (q (w 0x10c46a403790d6 0x102a01bc86b006e 0x144c2d540f182e2 0x20dc31f87cd0aa2) (w 0xbd4355425d906a 0xd56281846a86a3 0x154a025c1050095 0x47420783db06ba)) (q (w 0x1454603815b1666 0xf6e17484a686bb 0x102e3d880d30271 0x4e609c8e270b01) (w 0x584416825d1085 0x139c41b882b0f9a 0x336a12ec5451086 0x80c2ce8a7f0112))) (q (q (w 0xf9c416883d1c2a 0x17ac335868b1232 0x2245c04203939a 0x129e62687cc881f) (w 0x12dc10145ab881e 0x18b40ac801d0d16 0x103c33586810f9a 0x20e43a38d530d82)) (q (w 0x20f434f8c070b5e 0xe34207866b105a 0x203a1c6c5ab1062 0x564345891915a6) (w 0x20b441e87cd0c5a 0xc5c18e866b0d02 0x103c4e6851b062f 0x112c2a68202896f))))))) (q (q (q (q (q (q (w 0x12dc34f838d0906 0x103c253840f0666 0xe36201833e8407 0x317a201c0331061) (w 0x20c2225c42f02de 0xc5c5044483818e 0x80e207866b0406 0xc4c1018bcb1089)) (q (w 0x120c4158c4d14c2 0x100c41a840f07fa 0x80e22587cd0f52 0xa9403281270039) (w 0xe341a286ed0496 0xe040b787a901fe 0x103c416883d095e 0x20d4004863f0f9a))) (q (q (w 0x76401882b0806 0x1894221828910b9 0xe3426d874b1aea 0xddc068866b0d16) (w 0x746dd83d70426 0x1f3c207882d107a 0x2431f87cd0406 0x200c4158403106a)) (q (w 0x200c717401d8876 0x20c200ec831003a 0x1f3c00e8845082e 0x128c418401d8406) (w 0x10c44e5401d803a 0x103c28a84c480cb 0x1f3207fc01d106e 0x11f407f80d904ba)))) (q (q (q (w 0x36600e88370012 0x1a8a07fc51109a5 0x14e438541278ca2 0x6f420086d68407) (w 0x139c345866d0aaa 0x59c3e6863f037b 0x20dc41684831056 0xbaa125c681003a)) (q (w 0x20ac00e8837107a 0x104c42287cd018e 0x20c412588431c9e 0x132a00ec0d9106a) (w 0x745e0820312e2 0x31c24c8b611056 0x114412588431062 0x210200ec0d9106a))) (q (q (w 0x76418801d0b66 0x3662d985ad02f9 0x39a2101c657098d 0x3ac418424b85b2) (w 0x18fc6be813681d7 0x210c00e88330f9a 0x25fc6798080826f 0x7f60fe89d88103)) (q (w 0xe9a12ec4010e79 0x196c24f87ed08ae 0xe9e076830e862f 0x3b44d486250e25) (w 0x186c3a08a208807 0x103e09d86a30e0a 0x1f340cd84e10455 0x20ca0cdc01d1066))))) (q (q (q (q (w 0xc5a115c01d0112 0x2dfa18bc5a507a2 0x40416182af036e 0xc840db89de8587) (w 0x277c0288934836f 0x3b4173830e80a3 0x1f340cd8a38861f 0x66e00e883302ce)) (q (w 0xf4623483d90f95 0xba46e38dc91445 0x3bc14143d989be 0xa0e29789a081df) (w 0x1ac409b86751b76 0x35f40ac811701f6 0x12743e6801d1066 0x20ac21d822b106a))) (q (q (w 0x20da063c831018e 0x20aa063c0c70336 0x7441980c701d6 0x178c0d18758803b) (w 0x11ec4c4894b053a 0x11ec2498353018f 0x18140ab87b281d7 0x13f41ce8c10826f)) (q (w 0x4dc6d484cf0a0a 0x3ac4558a131132 0x22bc400853d194a 0x7429781710d1e) (w 0x2662075c66506d6 0x10c486419b8a0a 0x236404488c90012 0xeac1b3422b8d1e)))) (q (q (q (w 0x25b4239863508aa 0xcac44983ed0426 0x1fcc7288ae11392 0x207c28189a50946) (w 0x10c27286770f56 0x117404480ac8427 0xe7619980368657 0xeae16b8cd71365)) (q (w 0x29621f6c94f0fe6 0x24d452889b30452 0x1d4c72f846f19ae 0xcac00481050d02) (w 0x1a3c1158213073a 0xfb43148cb68827 0x84c1ce80090826 0x84e347822b0cee))) (q (q (w 0x1a3c10980910159 0x8ae02187aa8427 0xcba109c68f0426 0x1dca109c2130a06) (w 0x166a1cec1710a06 0xe7411543ed8d0a 0x133c69a8a488457 0x5c45228561081a)) (q (w 0x104e074849f0a56 0x25e217809703ad 0x75e2d685b11949 0x259c40f89510a79) (w 0xccc2a2822b03ae 0x22f420988ee83af 0x75e1ce81d71532 0x20c2115c2131165)))))) (q (q (q (q (q (w 0x8ac45285b51bd6 0x75e1ce821303ae 0x5c454780971949 0x104e10987d6812f) (w 0x19940ab80970f65 0x9cc14482d71002 0x75c1ce88a501d2 0x304204bc4130426)) (q (w 0x3f4581892709b2 0x4745cf80470046 0x22dc20982df012e 0xa244bb82051692) (w 0x22bc1fe827317aa 0x229407481d70656 0x8aa011c39d0426 0xeac34b40978086))) (q (q (w 0x230a0ebc5050bb6 0x13f46fe421b8436 0x1a5c30985628457 0xb5c0b8852f0456) (w 0xcac0118213123e 0x25c01181d70436 0x178438383a883af 0xd1c22884970cea)) (q (w 0x84c04b81d70012 0xfdc49340238046 0x75e10988a4812f 0x25e4159817d03c5) (w 0x5c442983c50aea 0x140c011847b0426 0x38c5bd41d783ae 0x8c0b8885283c7)))) (q (q (q (w 0x8c42f88b28437 0x4dc3eb422b8426 0x3ac23441379452 0x84c3eb8a29099e) (w 0x3ae115821b03ae 0x37f20b9c173026d 0x10e42b1852b0bb6 0x11ec34b8173026e)) (q (w 0x86c075883b0cf2 0x3ae0eb80230426 0x20243d582b30c05 0x117404480eb0656) (w 0x18ba011c02303ae 0xc8409340eb8cbe 0x4de26f8a16824f 0x5ce07e81010d69))) (q (q (w 0xe601e80390fd1 0x720ebcde70009 0x5bc2be42138b6a 0x86e281897905ae) (w 0x278c05d8bf9114d 0x3424435422b8a06 0x169c21e432b8046 0x57c2e5836b184e)) (q (w 0x128c0aa832b16ce 0x140c46688a704a6 0x2eca0afc22b11b2 0x58c3db89730a1a) (w 0x19a416b821b067e 0x16c41fd8979003a 0x8ac46c831b02be 0x57e011886b0a06))))) (q (q (q (q (w 0xe341f28ba107bd 0x1ebc07f874b078e 0x236207fc66b02d2 0x1a3c3bf4169806e) (w 0x8ae135801c8437 0x1a32135c6bb1149 0x7217ac2f509ce 0x1504391432b8b6e)) (q (w 0xe362d388a8868f 0x4ea1cec18f0c21 0x14fc399413b8582 0x19dc32f89ee8753) (w 0x310c01f82a28757 0x87201fc39b08a2 0x102451d421d84ca 0x187c5188d8d0737))) (q (q (w 0x4d41118886878b 0x45c1a28047067e 0x11e07082e7023a 0x1ed209ac1671c25) (w 0xf1a1efc7b70112 0xf742898cdf0816 0x1a2c336868d0aa2 0x139c0ad801d0aaa)) (q (w 0xfee4ea800487cb 0x11f4398849d0f3e 0x19345ce43fd8ef6 0x75c0b28783023a) (w 0x10ec3d3879f00de 0x2a4400241d7887e 0x1e0c2618c148817 0x331c01980230bf6)))) (q (q (q (w 0x185c0eb83b300c6 0x11f43bd840b07fa 0x287455941d7803a 0x310c1e587831c72) (w 0x3e440386528827 0x18c20981d70a56 0x19d401982bd152e 0x204c677829d07fa)) (q (w 0x102c3cf80230bf6 0x1dec3ce847d0b66 0xe245f040f9803a 0x8c2fd881301f2) (w 0x11f43ce840b0f3e 0xe1a07cc01d0ef6 0x1e7c019843b0506 0x1dec07c83fd0816))) (q (q (w 0x169c3ce847d003a 0x278400240f98b5e 0xa0e20c83a483af 0xd241a582530c32) (w 0x3444308297057a 0x60c08d8b7902aa 0x16bc332843b020a 0xa0c53b42538946)) (q (w 0x602141c5830e36 0x1bc3d38283057a 0x179c0d3829904a6 0x16bc1bb84a30ef6) (w 0xd6439886650592 0xd8c0f882c7003a 0x1e6c3bf81050d02 0x7c62d9881e8303)))))))) (q (q (q (q (q (q (q (w 0x6061b1877f0302 0xcc1c383f30c6d 0x1dfa129c77f0b5e 0x16bc3bf428386ee) (w 0xe142db81808593 0x94c01187930592 0xe0418841818506 0x133c43287a702de)) (q (w 0x1fdc0bf801d1372 0x128c21d83630302 0xe142db8283070a 0x2fc44d43118506) (w 0xd8c1d285b31796 0x149c1ea40bf8302 0xd8c05f8bf9125a 0x7c205fc4a30506))) (q (q (w 0x1e6418888230012 0x94c3cd8385017e 0x13dc16483630506 0x6205fc2530f36) (w 0x2fc3cf836b0d7a 0x169c3bf41818f06 0xa0e54484d284a7 0x74188c5b70efd)) (q (w 0x94c3ce81d70693 0x1dec05f879f06d6 0x27842d388148697 0x3445fd8824870b) (w 0x661f28018870f 0xa641c3829705ae 0x226c0048793070a 0xdac1ac87310086)))) (q (q (q (w 0x1dec1b18183058e 0x70c1a580bf0f3e 0x620c1c18106ee 0x1cc4004879302fe) (w 0x6040e1834b06b2 0x60c3fb80bf0f3e 0x1dfc1b181f106c6 0x200200cc2c90692)) (q (w 0x7c40be40bf81f2 0x644c4879b0ad2 0x141450740bf817e 0x1274303867507aa) (w 0x5f63fb8e1d0f4e 0x207427a83e309a1 0x140eb822f0902 0x1e740be879f02ce))) (q (q (w 0x38e43cd877f0b4e 0x7405f87830112 0x26243bd83590e62 0xc443fb87930032) (w 0x3dc5428800817f 0x26240048569000a 0x1934011879f0032 0x10c40f417d803a)) (q (w 0x1e4c188880502fa 0x266c002417d817e 0x16dc400417f9c72 0x5f4044817f003a) (w 0x1e7c00c89890ef6 0x2fe3c980bf0046 0x29f40bec4990efd 0x120bfc01901ee))))) (q (q (q (q (w 0x215c00e81818592 0x1e4c23d80230f3e 0x31c002801c8307 0x640bf818310b2) (w 0x8c3cf864d017e 0x31e3c980090f36 0xf3c06380431125 0x31e05f83cb07a6)) (q (w 0x2444985b501b1 0xf3c1e983cb0f26 0x1fec73740d9817e 0x29f442e80d1099e) (w 0xd9c0b3864d06ca 0x1e3465a879f017e 0x1e6c3c98019018e 0x3643cd817d01b2))) (q (q (w 0x126407b8a7c818f 0x3643cd80c71bfa 0xf3c3c980190c9a 0x31e05f83cb07a6) (w 0x31c30585b701f1 0x2fc1e783cb07a6 0xf2c1e78dfd0f26 0x13e2063c0bf07a6)) (q (w 0x2243a940d98112 0x2fe00a80be81f3 0x1f620bec3070b71 0x14b405d417f904a) (w 0x60e29f8c208177 0xea20ebc43d0779 0x5b429141f18a5e 0x9de2138276845f)))) (q (q (q (w 0x190a14bc4a313f5 0x191410142998cbe 0x24600480908407 0xfd2163c5bb15b5) (w 0x32c06443118bda 0x32e2de89ca8193 0x6a1a5c5bb075d 0x197c0a0401b86b6)) (q (w 0xd663358bc28283 0x721adc56b0e4d 0x16c400e419f833e 0xd962d4801c86c7) (w 0x72158c2b10039 0x6fc00e407580ea 0x1e603c801c837f 0x7215ac2b50039))) (q (q (w 0x70c0e0401d83b6 0x6a60e181a88383 0xaf20edc1c304dd 0x70c15c426f8386) (w 0xae607186e28387 0xcfa15ec0fd0e71 0x16521b3c34306fe 0x31a1b5c6510372)) (q (w 0x18946c2437f89d6 0x1bfa06fc28701be 0x1b044ff83930c2a 0xa4c3c5888b01aa) (w 0x4e617481391c4e 0xa1e44d85b30efd 0x125c149c4450f05 0x1a3c2c480c1091a)))))) (q (q (q (q (q (w 0x14bc3c6817102a2 0x29b414940c18626 0x474060879d0cc2 0x30608d852f01f6) (w 0x18ec4e3849d15a1 0x197c3578aa50bee 0x14bc060831b0f32 0x306189811b01f6)) (q (w 0x304063855f067d 0xcb461c89c68183 0x30410d878c818f 0x5465d0820e8183) (w 0xcac2d78b5d0ef5 0x12741d9879d0712 0x643bf85a70876 0xf1200cc0c100c6))) (q (q (w 0xaac1578279045a 0x86c451878c8183 0x6041a440198032 0xdfc00c879f08fa) (w 0x100454487a08303 0x27fc37f420f8aaa 0x154210dc35b14ca 0x2243cd420f841e)) (q (w 0x2f1415742938302 0x6cc5888cf90557 0x94c3ce435b820a 0x1e6c1a4835b04a7) (w 0x101c032435b8302 0x1b3462e89f5044e 0x302032c66b0a2a 0x19ac18d8d8d0e8e)))) (q (q (q (w 0x1e6402582528183 0xd240c0879b06b6 0x304a0c0c2c90ef6 0x232445d87b50882) (w 0xac400342278952 0xe045668daa800f 0x128c21d8949162a 0x2394199847d010e)) (q (w 0xa2a129c8d7116a 0x46607281190042 0x11a164c5af1169 0x56407082e703be) (w 0x77e44e8903008f 0x18e42cf81c106c9 0x1b020e0cac90bee 0x2d321a4ca4f135e))) (q (q (w 0xac41a7435b8086 0xe1626f8dc68703 0x5c009800d050d 0x14a455e8b6f062e) (w 0x2d3a143c49f0cca 0x14bc45c4387893e 0x28dc2c78a50874b 0x12aa1d4c621020a)) (q (w 0x240eb43af8112 0x22921d9c47d03e6 0x2f4c45d43bd8012 0x2e6a1e2c0d101d2) (w 0x2d6c2f48623138a 0x2d1a1e5c1b31b2e 0x2e3442d43cf964a 0x11d44db825a87a7))))) (q (q (q (q (w 0x30f4195425b860e 0x34b41ba43d58c32 0xfce0e1821287cb 0x11441e743f5964e) (w 0x15c02c8b46879f 0xb4015897680af 0x1663828d868057 0xff624384050909)) (q (w 0x91c1c98da50ec5 0x104e0d98da08817 0x15ea20bc61b0d11 0x26a20cc5cf0326) (w 0xd1c46e409b8a2a 0x78a1a3c8e710da 0x10342c341e380de 0x109e32f8d28881b))) (q (q (w 0x3ae406829101d5 0x3ac217cbff0fb9 0xcb41c040eb91ca 0x1ae221cc22b0863) (w 0x1e3c0aa801f0392 0xc4c25d85f506a6 0x17a4203823104f6 0x248c0c882ad055e)) (q (w 0x18ec2a542318366 0x150419686ad1b3a 0x10bc21c823101f6 0xe3446e880d1112) (w 0x3ae47280eb0cbe 0x2394235880d0d9d 0x193c1f785c6885f 0x19dc2ed8c9f0d22)))) (q (q (q (w 0x2b245f94439853a 0x19dc23585371672 0x63c20188da888b 0x278c45d80ed1ace) (w 0x11ac1af8445198e 0x2394436842f0fba 0x21b44a287dc81db 0x274c2ff85588807)) (q (w 0xd7c32f84390c9e 0xe9c434442f884e 0xb5c26784ff074f 0x10bc213829f0fa2) (w 0x278c1d344459302 0xb5c267844513a6 0x109c1af829f0fa2 0x2fa1d3c981085e))) (q (q (w 0x22fa05fc00b0022 0x17dc1d5442f8322 0x4b402d81528757 0xa84086867f0492) (w 0x3c36d8c1f065a 0x307c063400f8cbe 0x307c391405b81f6 0x11b402b801c818f)) (q (w 0x60434a837d037e 0x75407a863d04fa 0xac40be884b052a 0x76115864d08f6) (w 0x15e14e847b0d25 0x6207ac1b31429 0x13f40068013002e 0x76c30c412d8a0a))))))) (q (q (q (w 0x21a20a9c60915e2 0x3064638417d8046 0x99a0dfc65f0a5a 0x10540df41db8c52) (w 0x114424b82cf0d5e 0x2ffc3f042498a5a 0x24ac659426791f6 0xabc1c485e901f6)) (q (w 0x14b40d98d9d01ea 0x13ec2938562852b 0x4c00681808543 0x174659400d802e) (w 0x24ac32e81c10b3e 0x14b456486390bee 0x10dc2ef86188027 0x4c1cf800d002f))) (w 0xbb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449175089545269),(1,9408708773485896532020),(2,1026874047126208553),(3,76170222711448091618607144),(4,139102516093015),(6,14631420108),(7,631425590295238986364229763196),(9,9408879932815282061486),(11,1071980420131061933),(12,1013428123457339524),(13,32039855012066195602448405),(14,626462647500388965716274348072),(15,2147663877),(17,16980385985),(18,3390080791251400998552736499807782449195302917),(21,4630945797),(23,1116961435118477405),(24,1139547059462406231),(25,123709488275657),(26,69823015378970),(27,140202094542912),(28,138552692973661),(29,116561655931021),(30,116556621946973),(31,626464763231352861892042875042),(32,1139536064412590180),(33,2040001),(34,1026943325017047140),(35,477417848747499549),(37,69825901289513),(38,1148555359436914878),(40,4161183751),(41,1751958533525987372),(43,1139548160517480500),(44,38085074315869460088864812),(45,5172638435698118160949304015945751),(46,5172603778213643898598333277913261),(47,9076798002144061571207),(48,1139534415682822360),(50,38388006936220545789386818),(53,91880170278820815613009925),(56,3911007016938710999062),(57,9408956492909435781240),(58,110510113611816),(59,2150190453584585924434242635489284),(60,110510113595432),(61,3910988990995329368068),(62,76472860120872193237770402),(63,4685950432912005832745),(64,20771337580030681127386425495774412844),(65,56631425908743),(67,138552828133500),(68,712789),(69,563005484933161020),(70,623995532539951399431013286036),(71,963817603619856437),(72,1139521215167144023),(73,26391030841361),(74,4685936921013477875753),(75,1416241616446957777358380671778882619976073222),(76,14905446628854698606621),(77,572013784035155975),(78,3800484178484686872608),(80,68723839295520),(81,9187478468785342161058),(83,1008875042450939989),(84,887265758219247657),(85,102266460979345),(86,8301998720050741059670),(87,110016271425549869557055508),(88,14363033800),(89,8486529150702231920681),(91,85232664866591971570057243),(92,1148557009711014095),(93,1148541615004549206),(94,4685936918816468164630),(95,1335420),(96,4686036000757518966806),(97,47830500802579),(98,9408979012007084335266),(99,77078319199895483877146748),(100,609140252142318316026823090323),(101,33551455035463848864268334),(102,4685950432364330491944),(103,13422796853),(108,68177841807427),(110,2150173131189781296628164591108116),(111,250090185171618744657963720740),(117,77078319168370286485553248),(118,77077286006536938063659049),(119,55531041890309),(120,1013416031379800116),(121,117107988783156),(122,60480052248617),(123,81923415244853),(124,68177841971287),(127,314474552821496182661750202385),(129,12396648917279309037584),(131,391859351230611484),(132,999917878962077843),(138,563017027187785773),(140,29140413759493),(143,1139514613868953628),(144,69823350874150),(146,314474552821518694062750154812),(147,69827176079407),(150,1139534415615680718),(153,4686035960620042592264),(154,15032918049),(155,563009333559468052),(156,170158797496146445116884420550341129740320),(157,69826370838587),(158,69825900986415),(159,954832948380205121),(160,77078060940980351418425544),(161,9335016377178527531072),(166,1787965339506835479),(167,1787965337292046340),(168,314473646126955815360006520848),(169,345768926414258358594878222341092171448361),(174,562985690300915729),(175,9335065928875230830678),(180,117656200593472),(185,213859440975876),(186,563003285440184340),(187,9335043348743948935188),(188,65289853135170858488602665),(189,9076798001586788524070),(190,1139534415010627648),(191,671110017394835484),(192,9798992004),(193,118761685901447),(194,292768064666263573),(195,9002857885867223064628),(197,14363033628),(198,38387305779774817938227237),(200,60480052076566),(202,486444291670253573),(204,126450682732565),(205,139103322087612),(206,10773348927599370608644),(207,95118829191208),(208,68725651234869),(209,125905692565556),(210,8707894651364685422644),(211,37782843027600637939752982),(212,1026915284114505769),(213,4686035996358533046294),(214,27490945146916),(218,1139536614571647028),(219,69822545518599),(222,37782510828580774923730973),(223,631418941572179510276503748808),(225,105565531840553),(226,292768064666509353),(228,2751725575),(229,307041168638452084350478680086),(231,490947339595644932),(233,26391030702085),(234,9002857885867223318580),(235,1139537163924963430),(236,252559716987521837668862337028),(237,140204176163038),(239,1134975280180797469),(241,46731995881489),(242,1139534415078727881),(243,140204712501300),(245,9150157086440144150593),(246,307041168638452088749129302044),(248,122609976574048),(249,139103723774005),(250,8523595835),(251,1013430327178862752),(252,102266259734690),(254,32988906004525),(256,55528558764037),(257,9408979025201693687970),(263,37782510945674915326951456),(264,4612100396325907300372),(265,2039848),(266,1040449175156457558),(268,262463238002875734110222065670),(269,2535556246633323034782296531156996),(270,8707732500884695056524),(271,477434892520013853),(272,1008923970584100949),(274,563003285440143392),(275,614082944839218275464812068880),(277,12953460776),(279,110513871790215),(280,42374132316308372414724404816747241494),(281,262463237744553761984366157830),(282,900826040694636560),(283,13422206997),(284,9408852905718483189922),(286,9408979005958091751510),(287,101554380970547025157554192),(290,65289853509026811628535944),(292,631423777459965941927145701566),(293,35738087759892),(297,1135024766794563680),(298,262474421304599456974683562005),(299,9408852905719624179910),(300,68725986730013),(301,4381527900320891116878976013778996),(302,67793163348704680956152361997153353772),(303,549493036447866899),(304,495452590437032015),(305,1117009263874285661),(307,138553900974133),(308,125351506649129),(309,116561655111773),(311,136352328261673),(315,8781663607213298098318),(318,12550823988),(319,12013690932),(320,13422305313),(321,563003285842657312),(323,1121520017173307552),(327,29139809837073),(328,106115557072948),(329,80273342496853),(330,9408852905712442392617),(331,1013427027905683616),(332,9408875425917187055816),(333,2576175536713659888931101622157374),(334,16980549684),(335,140204712960220),(336,9408852907918848819360),(337,8043748802220925706402),(338,572025876515348512),(341,1148478934250471446),(344,106115287646248),(345,136902151184436),(346,136901613223976),(347,454914145603985449),(348,477437092348731421),(349,139652339761278),(350,3557031955),(351,32038969428721474224758790),(353,262462633429285465652918976519),(355,4021840609816753848364),(356,16913309820),(357,1013430877136019657),(359,9076811516241478590662),(360,7181492262),(373,572015433302417437),(376,262463237855265752723526705156),(378,563009333559205917),(382,127008023109777),(383,572024229395554336),(384,126458200227942),(385,8781713125361339580448),(386,139100906020916),(387,16443416628),(388,16443547700),(389,139102986444973),(390,571992889555681297),(391,414377899324776477),(392,69825901404207),(395,1121520016971981000),(403,1013427576855248936),(405,1646632),(407,1013430876733251777),(408,262463237744544753136515039236),(416,9408979012007419461684),(419,8265109688217842221120),(420,14942277077604128309252),(421,32946918338680239438708780),(424,563003283292266516),(426,9335047914476721348704),(427,29140413915141),(428,572025876515356719),(429,2039872),(430,314468810091766577250571550726),(431,140204712845519),(432,6912761897),(433,1876008),(434,1892392),(435,3911007016940120309782),(436,15436906723),(437,56631425933359),(439,38388006936217796809031732),(441,1459212463857246212),(442,67103352950395507508256809),(444,4612100396325907177492),(446,9335178503470135394356),(447,80273342496821),(448,7121298999746991915048),(449,1769950940997263366),(450,4612172460519162650677),(451,1121520017039089871),(454,15503982688),(455,11510563229636218303248627131739254389726381391876),(456,1468229558850871302),(457,14905446628855839596585),(458,21104029996760417651668833476658315293),(461,4095636603756207259692),(462,4612172462716843630633),(464,74357129229057803783684231),(465,1040450275608510599),(466,1013432525932642388),(467,9408979014206107172928),(468,56631493320757),(469,140204712976599),(470,544758000333999643854560608308),(471,117661972291671),(472,15369764960),(473,1139477233024032821),(475,1842018981268070406),(476,1823994134512320516),(478,1139520665008398420),(479,7181475876),(481,69827377741889),(482,69219268282666969377185813),(483,15053020595190753755202),(484,1148541614534811808),(485,77078245372386786352349225),(486,982956430162043181591093911573),(487,609136020532996767301737037958),(488,32039928803547739469381652),(489,604181238061297200777393250357),(490,8707800062026132021349),(492,4612140935321771057205),(493,563009331411722260),(495,117661972430864),(496,69219305198682468769243342),(498,534855081420025466296696381478),(500,74961370777932934717407352),(502,67103352950386161659199511),(504,69823350849558),(505,136902084075573),(506,9335174016365934149685),(507,3557031941),(508,69825297129494),(509,68912682891703782849822761),(510,47834259382294),(511,869298643609600052),(513,123158187999285),(517,14905446628855235551270),(518,129756265242800),(519,2576138398512739563921089086472236),(520,17593729712135),(521,1031447466412941351),(523,68726725304380),(524,563005485335617581),(525,490925348289355796),(529,38085074315868360040349718),(531,9408979006508049604770),(532,9408839394919600980130),(533,8781650092015966797969),(534,8781663611061588770958),(535,8486457097506173296662),(536,9408708775685858426920),(537,1013431976244912329),(538,109959552180277),(540,9408979023551284920372),(542,1139537163924217958),(551,14351972260597132320786),(553,1148541614467752086),(556,968371786755506323),(557,74357940935342691024519315),(559,9408947485158948569250),(560,572025878931587117),(561,14227767336),(565,1139533865389334624),(567,76472380415442184244461620),(569,10000326709),(572,46733606740021),(573,139101174472756),(575,1139547610023682263),(582,999917878962077846),(584,15369683030),(585,1139536612759576738),(597,117661972291668),(602,441403896880578610),(604,14757823148216879308818),(606,463926290513428486),(608,68725181480989),(609,46733606494216),(611,77078356160953570572337314),(612,77078356160941475810156706),(614,16711745600),(618,436891497200328721),(633,12839492374438441811996),(634,292763115857379348),(640,55531914272813),(644,76473561164705937151852732),(645,65289853135170858824146985),(647,53332421566486),(652,69825095983126),(655,418881500093194260),(673,1148544363783618662),(675,22542538678277),(676,9371954865036054929461),(679,53332152754193),(683,7933054820930525577300),(684,140203706245335),(691,1139534415682797773),(694,68913383840948738905874473),(695,134698496884788),(697,9335083942172886859828),(700,117653515968533),(703,106115624304785),(704,1842008535035191302),(706,572017632728301606),(715,56631627472937),(716,572017632728326185),(718,53330676514864),(737,68723839246356),(738,222855202075917003446466691076),(740,88255311515560969450618884),(745,4575283477618826264620),(746,1639370194458083372),(747,1134975282328281110),(754,8449626711987856973876),(759,1040453574143418569),(760,134698496589876),(761,1648378493358686254),(764,1121517267924459716),(772,1144045712428351662),(774,1148557009174118615),(775,562985691710398505),(792,139104060145843),(800,963875881762865213),(804,116556286443604),(805,110016861820443816769265708),(807,1139514621251829812),(808,7449518127),(810,7969952822025367101492),(812,136905774579814),(826,1139534415481471191),(833,1008875042450710589),(839,123709488177345),(843,139104060407996),(844,1787965340110602244),(846,35736879546385),(855,140203706269886),(856,1013428127551529110),(858,1751936540138848260),(859,752682354924100121503320932357),(860,1769950938648330244),(862,53332018757661),(863,1751958533056086060),(864,1823994134176776196),(865,1842008532686258180),(866,959351393092788276),(867,19948751844240868136501252),(868,562985690569449504),(869,16912310364),(871,1148557007630123060),(872,9076798001593969074199),(873,3285261),(874,139103590383803),(876,56630687875113),(878,3350799),(879,1013430876934693072),(880,1842190506357235744),(882,563000535318700052),(883,68725651152941),(885,563017030140698653),(886,3318043),(887,3350811),(888,3350817),(890,3252517),(893,3350821),(894,459414994304696340),(896,136347495440417),(897,117653516066869),(898,1769972931565568044),(900,1783483730447679532),(902,1819512527466643500),(903,1842030525603495980),(906,69827377504285),(907,3285297),(911,122408425186410819356295234),(913,140203236507841),(917,572024229395554366),(918,1040449725718405270),(922,1148553159809417339),(923,1787965340110987268),(925,262463237744585288282276175893),(927,2679109),(929,3252551),(930,1117016417612955768),(931,563017030409134125),(932,14794766178158820032578),(933,14942340130748496445506),(934,14610298737421724516418),(935,30226281806164425760096260),(936,15052948535398095282194),(938,119688342092277903713206338),(939,116554742792225),(941,37782842842948655171092521),(942,3318097),(943,1004420928631717972),(944,954868682508107837),(947,562979093835259945),(948,1026944425064693846),(950,3318109),(952,3318111),(955,274745968568901670),(958,1076479072627450006),(963,1121517267924459668),(968,14462814863972964352041),(971,68725986951197),(978,16711745638),(981,136353804877944),(983,563003284902903825),(984,119989097627480888594112530),(991,1148534466030501952),(996,1139534415682773193),(997,32039928803546090067722260),(1001,1148557008703864884),(1002,140194645467206),(1010,572013783363887145),(1018,35737282281494),(1020,1031445275377049801),(1022,32038969482773466383122454),(1023,140200686092433),(1027,999917878962077875),(1029,140200484135007),(1035,68726255427661),(1036,9261373532570748764310),(1037,117661972824128),(1044,9408978994413287260212),(1047,563005483121025065),(1055,572024229798355023),(1059,968391031362986036),(1060,7859209280796557885492),(1062,105565801275445),(1063,9408979010358152020020),(1064,5704687637),(1069,83023128199221),(1071,1121520016703365172),(1082,959370087072161844),(1087,68723033800733),(1089,138542827675701),(1096,35737684910102),(1098,140203236532443),(1099,68726255394893),(1100,2751627271),(1112,2150190453584585937947240675246101),(1129,631423777755100336306609701014),(1147,68725584339012),(1152,1013431976714764495),(1154,53330676531248),(1161,46732801212438),(1162,69827377741886),(1165,69825297276990),(1166,105015844151461),(1167,5704745013),(1169,56629546786838),(1170,12885696545),(1171,172881056695185275556332245608118544809988),(1172,5838733332),(1173,140203706269907),(1174,1148541614803321039),(1175,69826370846742),(1177,51682885484566),(1178,4161183766),(1186,4362510365),(1188,1134995625105686592),(1189,106115691282594),(1193,17047691390),(1196,463926289976598566),(1197,2211045119104011747347490360803356),(1199,1148544913472061602),(1203,1139547610023649464),(1204,563017027993190445),(1207,1148557009174143191),(1208,999917878962102407),(1209,69827176415297),(1211,3557064724),(1212,139103590645948),(1213,69826370871318),(1215,262470492037476332793191841836),(1216,140204712960188),(1221,7933005284632488460420),(1225,9076770979996205965513),(1226,136903627808952),(1229,55528894308372),(1230,69825498669118),(1235,9150598491986426708088),(1237,35737684910100),(1238,563017030140600349),(1239,50583239294995),(1240,8411985542729007595540),(1241,4026966036),(1242,1139534415615606868),(1244,69827377725500),(1245,69823350833184),(1246,69823350849574),(1247,572025878327337013),(1249,50583239565331),(1255,69825297104934),(1256,1148557009711120606),(1258,477438192128532521),(1260,4026966052),(1263,4161183782),(1265,140204712829133),(1267,54431530385428),(1269,8523227183),(1270,563003285440045109),(1272,123314344747336099095494722),(1273,1148555905367113890),(1278,69827377856604),(1279,1787965337157812228),(1280,414377898519330836),(1282,22542136033297),(1283,10133946406),(1285,563000536660934676),(1287,1013430876867469457),(1288,5704687652),(1291,563009333223923732),(1292,68726725247027),(1293,7181320242),(1296,12027772588649064611918),(1297,563003285440069692),(1298,139646433239073),(1300,13422469141),(1302,16711860310),(1303,88255274414892394825711620),(1307,5839142982),(1309,4095636594410358423596),(1312,122610378350624),(1315,1013428677844246688),(1319,1824004582758588422),(1320,3557081110),(1321,68725181661213),(1322,5838544903),(1329,1013431426489106632),(1332,17114194015),(1333,563017030140862524),(1335,69827377405997),(1336,311992929939422362203222278210),(1337,8265010628267090452500),(1338,1013431975908450337),(1340,8302025743298780012704),(1341,1823994134915096582),(1343,68723839205405),(1344,14905446628855168466976),(1347,68725315903517),(1350,549493036985049138),(1352,56631627259945),(1353,936844940499099784),(1356,125358688600164),(1357,8523409190731657134287),(1359,109960826789897),(1360,463924644199129120),(1361,2150175607069896720337864199553028),(1364,56629211316271),(1365,1148541614534762641),(1367,6912925703),(1368,4612140932571314167849),(1370,2150190453584585924434242635448324),(1373,1013428677844271264),(1374,1013428677844263072),(1375,16711843924),(1376,9076870067985173766183),(1380,140204511650014),(1381,1842018981268160520),(1382,1013428677710028960),(1383,60480052568102),(1386,56631627399206),(1387,1148541612991152304),(1393,69827377872958),(1394,9408947485158747242658),(1395,1035896640617586749),(1396,1135033556780195901),(1397,138551887405117),(1401,55531511914501),(1403,5172623582532897679568312717508646),(1404,46731391901704),(1405,563017030878896181),(1406,9076766467046702309459),(1407,1148557009710989502),(1409,218257487486980),(1410,60480052543529),(1411,1076486768202145926),(1413,1270064574820999191),(1414,9335151500565344010402),(1416,60480052568105),(1420,130299040931908),(1421,454892702778163205),(1423,34088216174613),(1424,9408974506756511072358),(1428,262463238002785654421093261318),(1429,572025876515127325),(1432,507923),(1433,572010485097168925),(1434,572010485097603104),(1435,140204712845502),(1436,1148557008100319422),(1439,47833453936662),(1441,307041168527758110209454997532),(1444,140204712845505),(1445,207993875794555023565875363844),(1446,16711680064),(1447,1013430876934693071),(1449,5839044627),(1454,56631627399209),(1457,1117015317564457080),(1458,4094124070),(1460,563003285842878496),(1461,563000535318634528),(1466,6912614447),(1467,1139534415481462938),(1468,5838635016),(1470,16912310332),(1473,712771),(1474,8389484636),(1475,38085074315869460290191404),(1476,140201625485474),(1477,5704802357),(1478,9003002018649834406021),(1479,9187469459386929922181),(1480,56628405936150),(1482,68726054076475),(1484,68725651234845),(1485,9408965508355497582782),(1487,29139205857302),(1489,53329870954518),(1490,8523702366),(1492,53330676203540),(1494,8707800048278948495422),(1495,1013431976714756297),(1497,1013431976714305681),(1498,262472608211103522349371146244),(1499,9999482888),(1500,53881573187643),(1501,463922444504784918),(1502,8187830325),(1503,105561505751093),(1504,9335043411426850447508),(1506,140195182403647),(1507,13422567457),(1508,16913473660),(1509,140202833731774),(1510,46733606690845),(1511,56630687809577),(1512,55529833930793),(1513,1031442526463664276),(1514,67),(1516,140203706294462),(1517,32039854998555396720312336),(1519,4026966045),(1520,56629546958889),(1522,14227628085),(1523,69823350931504),(1526,38387305766268417840873500),(1527,9076770979996205965462),(1528,1876075),(1530,123153825849411),(1532,1013431976714739913),(1534,46731995906053),(1535,8389042205),(1537,9002984002601856114836),(1538,68725651284027),(1540,292768063391268881),(1541,1004420927289540672),(1543,59380540940324),(1544,262473817100029646078455365636),(1545,1148541614534819985),(1548,9408852906269715611783),(1549,17047543934),(1551,1135029716073300092),(1555,59380540940356),(1557,55531578957860),(1561,499956188252192790),(1564,140203236507838),(1566,131398552559657),(1569,1139528917520589001),(1570,68723033743380),(1571,140202632142911),(1572,1130525566757953671),(1573,35738289143837),(1574,68723839320093),(1575,5838782483),(1576,1148541614467653792),(1581,9408852908468806017232),(1582,572025879535558743),(1589,81922005409845),(1590,1117019166727536681),(1591,436884902144081949),(1597,563003284097843253),(1600,563017029335531597),(1601,314468809833471633322033012780),(1606,252559716987521837668862312452),(1607,563000534513369133),(1608,47834259144711),(1613,35736074240020),(1615,1148557009576632508),(1616,1148557008301646014),(1617,140204712845375),(1620,140204712976574),(1621,14315123789751604518916),(1622,6308945958),(1623,69823350874134),(1630,8523726907),(1632,262463237744553761983627837444),(1636,53329065574417),(1638,20936679731121633869407526882149187588),(1639,60480052051990),(1640,69825901010991),(1643,14227513365),(1644,116552259510322),(1647,119687567288493311217205314),(1648,1648378493358686257),(1650,5838979125),(1651,3726656680787848798228),(1653,454917444138770437),(1655,56629010014249),(1656,56628070391816),(1657,2535563671855448907461402672087084),(1659,46732801130504),(1663,68723436593172),(1666,1148555359906750654),(1672,69825498636353),(1673,5839044670),(1675,454896551270432809),(1678,562985691710398512),(1679,15089914069593136472110),(1682,68726725238869),(1683,140203706294335),(1684,9408979023550479835298),(1687,56629009915926),(1688,68723839246372),(1689,69823350775825),(1692,1787965338097451012),(1695,14942159959821339664390),(1698,68726724976693),(1701,68725987065885),(1704,262474118076930293647676858374),(1706,38085074315869460290175015),(1707,8523409194030192042134),(1710,20771337609745775615891122542405337132),(1711,56631426015279),(1713,563003284097843229),(1714,37936372719621),(1716,138546988802140),(1717,292763115857453076),(1718,2555846079644937008643969332379670),(1719,16710942820),(1723,140204511650017),(1725,46732801286149),(1728,14610298723676822388780),(1734,69827176546369),(1735,138551954997350),(1738,110016861721360227189096492),(1740,1135033008500580391),(1741,12027628455864977121286),(1742,1148539957682946089),(1746,1819512527936544812),(1747,68726724984883),(1751,12684271669),(1752,69824827367477),(1755,123151745458197),(1756,139646433140757),(1759,17114579119),(1761,140200551743650),(1762,563005484933021741),(1765,16912449576),(1767,126450683093025),(1768,14905446628856040955950),(1770,327708),(1772,819228),(1774,307041168638452088749129244700),(1776,307041168638461097597651427356),(1781,55531041890345),(1783,56630687735849),(1787,136351857418281),(1793,17046683748),(1799,55529364168745),(1800,1035937871296897065),(1806,35736879530001),(1807,2150098845719558045365482201071620),(1811,47831507533831),(1819,572010483352567837),(1821,1031444175731146949),(1822,1783483729977917484),(1824,3689713644246086500356),(1825,1008859098793910325),(1827,69822545518633),(1833,869299194305044640),(1836,9335169515514951745656),(1837,1139532216055480348),(1847,105559626006548),(1849,53330676531260),(1851,122406949266710146943524885),(1856,454892702778236933),(1860,53332152852509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54005801106fd 0x7dc55e800c8383 0x125c0b8837f948e 0xdfe24b837e882b) (w 0x7de0fb85330019 0xa842b285310019 0xa5e25182970876 0x7de56681f70ac9)) (q (w 0xfdc48982e500ed 0x2aa448f816708f2 0xa861398bd5115a 0x18ec6248b070915) (w 0x111632f86ad0d5e 0x112e17484df041d 0x32150c8af0541 0x197c1af82990872))) (q (q (w 0xa844538681017e 0xa660448665095a 0xfdc55484f500ed 0x23ec07484791226) (w 0xa861398b8b0896 0x240c225c21f0fd1 0x73a22bcbd508ab 0x349406b80e70436)) (q (w 0x22b453887cb11ee 0x2dac2aa85510802 0x2e145ea8089044a 0x1a6c22b816709be) (w 0x12cc25a42998532 0xf43b0820e88db 0xa64452403d9102 0xa6610f87d0841f)))) (q (q (q (w 0x83c431887310d2 0x77c3f4420f9152 0x43c12a82ae83bf 0x12062b3800c84ab) (w 0x120e26380b90259 0xd7c2ee812d0d2d 0x7e41698b76890b 0x66c24285ff001a)) (q (w 0xb4e650896f06be 0x70448f82d71106 0x22448f808f041e 0x2fc36788b4811f) (w 0x13043eb408f811e 0x23c05fc68115d6 0x2c0088018811f 0x23c4534019802a))) (q (q (w 0x14b4241408f8112 0x23c45241c18cbe 0x1504222408f90ce 0x23c33284ad065a) (w 0x1a2c1968734841f 0x6411c448385ae 0x6421382d28473 0x121616b8ad6884f)) (q (w 0xa442184487923e 0x121c047822b0863 0x14b400c822b0852 0x2e6a00cc08f041e) (w 0x2ffc3ec44878bd2 0xccc107817d118e 0x8e200cc019011e 0x23c10780190562))))) (q (q (q (q (w 0x83e04480368033 0x229404780190666 0x9cc64782108033 0x8464398298811f) (w 0x45a00cc32b0031 0x29e20a6cbd5029a 0xd7c09642398876 0x33fc16383da894f)) (q (w 0x1f640b0803c87b7 0xbbc260403d90d2 0x21cc14c886c8953 0x12b62678a0e8533) (w 0x5400580110525 0x2f5422a88e48527 0x12be10f87e088ab 0x3201ec03d118d))) (q (q (w 0xa4c40244b58a6e 0x12de0a687088527 0x321d5c3ab10f1 0xd9400c44bb886e) (w 0x10e42ac800c8033 0x27c1a144c186be 0xf1c3a58acb1b4a 0x10840b38bd5083e)) (q (w 0xf63e9803c813f 0x3ec1c488190d59 0x33bc5c88d9d0626 0xe241e5441f8cbe) (w 0x197c247848d0c76 0x10865c880fb0797 0x29aa246c1c712ed 0x131e17084c58cde)))) (q (q (q (w 0xabc0c88313090d 0x2a6c00644878366 0x95a265c63b0cfa 0x248c24383890c76) (w 0x14b41e580fb0a5a 0x11243134257893a 0x1bcc51743cb84f6 0x11262a381730222)) (q (w 0xabc156827900b1 0x239465488dc890f 0x8f611e808689a3 0x12da269cb371205) (w 0x6407481671ad6 0xc4c2698319062a 0xd7c21c84b4896f 0x2d0a21cc65f1672))) (q (q (w 0x167410f8d990eee 0x134c25b8439000a 0x645ea83130526 0x12d623e8319062a) (w 0x1d9c25bc3e3058d 0x9cc1ec83851446 0x14c655438585d2 0x137c6ca8a2287b3)) (q (w 0x154412e855489a7 0x1e042698337044a 0xc545ea80530e1e 0x1a0426f86cb0632) (w 0x2564675838e84bb 0x2c442cb856b15aa 0xbb412e43378366 0x11f4002859d0ae2)))))) (q (q (q (q (q (w 0xc5418c84b5070a 0x62403b438f8032 0xc545ea82731722 0x6cc0e680210632) (w 0x1e441ec44b599e2 0x136618c83150e0a 0xd1426dc1610fb5 0x8425a84d9040a)) (q (w 0x234467881b3039a 0xc4c34d8089047a 0x1211ec38f0032 0xe1412e84b58ae2) (w 0x97604483150632 0x22412e84db16d5 0x6411e84df071e 0xdc59b8454847b))) (q (q (w 0x8f412ec3130112 0x137c074808e871f 0x1a340e981ce89b7 0x73e26f8a0b1446) (w 0x2be26f80af026d 0x1ad411280670205 0xbe405780db0262 0x1bd43ae878b0e42)) (q (w 0x67437986f90df6 0x2f546aa81cd03a2 0xb0434084df0d96 0x74c2344067839e) (w 0x2d415640af9aca 0x12d403340b584f6 0x19e26f80af09b6 0x6c419183490e5d)))) (q (q (q (w 0x2f543468207039a 0x7740f084df015e 0x6c406b8ccc81b7 0xbdc10481cd026e) (w 0x2bc5ea80db040a 0x11f426d806709be 0xe3c11e80190d36 0x2602033c23d041e)) (q (w 0x197c20188db1a52 0x1344465843913aa 0x64149808911ca 0x2c1446e40d791be) (w 0x186c359804d0bd2 0x13a416340db8cd2 0xf62081c68b0d12 0x104c0e881cd0042))) (q (q (w 0x1e0400c88db0c96 0x2372029c8df00a6 0x4de2cb8131871a 0xc6418a8bd50102) (w 0x36c029881711be 0x19c06b865f0a82 0x14a040c0190626 0x197c2a080db026e)) (q (w 0x64033831301ae 0x111c05b84be826f 0x4dc2908cf312fe 0x2f5434d808105de) (w 0x1dc43768319062a 0x14c40b88df1b4a 0x232c32f854101b6 0x64189806701ae))))) (q (q (q (q (w 0x104c0e640538112 0x1d1c34488db040e 0x232c32f854101b6 0x35c17680190112) (w 0x2de34d80ea8103 0x2dc436808100a5 0x35c34080891196 0x1a2a029c31300ce)) (q (w 0x872033c34514ea 0x2ebc636403b8076 0x95c45a4081899e 0x68c3ef413791f6) (w 0x676332826f03aa 0xbbc0ce8b1115d1 0xccc03382d705d2 0x19f40068137086e))) (q (q (w 0x17dc315863d0cd2 0x2b9435786ad0bd2 0xa4c32f8ca10a5a 0x2332033c0191796) (w 0x6761808b110922 0x19c5ec85e90bee 0x62033c0190626 0x55437041b1826e)) (q (w 0x17542b1878b0f0a 0xf5c3458689099e 0x68c0ea41cf886e 0x21bc137841f03a7) (w 0x68c01d41dd90e2 0xee2ef8c6d0bca 0x95c0f0c5af11d1 0x9941a78df70076)))) (q (q (q (w 0x19940e782d703ba 0x18f431c862b0032 0x3435785f70cd2 0x2b945e586ad0cfa) (w 0xdc29682930cbe 0x99424241cf8112 0x2c4404088710d16 0x2b9400c86650ae2)) (q (w 0x17dc2f486690526 0x14b432f86ad0d5e 0x2060e78089006e 0x14b435785f70362) (w 0x22403380371942 0x2b92033c31300a6 0x6720d8c65f0a5a 0x14d45ec895f0bd2))) (q (q (w 0x22403381fb0362 0x64149831300a6 0x234a033c90500a7 0xabc2f4838901f6) (w 0x197c0d980f517c2 0x640338131033b 0x2c820e7c54100a6 0x15040eecb39033a)) (q (w 0x270c19842078032 0x1b2c5ea89df098e 0xea107c68109be 0x19f4002800d0b5e) (w 0x1abc35685fd0c72 0x199443884290906 0xee32f80190526 0x137c057820f1872))))))) (q (q (q (q (q (q (w 0x22434d819d068e 0x14c0e782070032 0x33bc1078346839f 0x15040e7421d9af6) (w 0x6cc08982ae839f 0x44c0e8422599e2 0x2cc4100833100f6 0x89446e85a111b6)) (q (w 0xb7446f834317aa 0x6419e833301da 0x21c2033c06700a6 0x6467788fb1692) (w 0x274406383aa8227 0x1a6c32f81130bee 0xe9c1968878818f 0x44e00c8293000a))) (q (q (w 0x44a0e8c5a10009 0x31e2a08089018e 0x5d2089c32d10e1 0x33c40d9811102f6) (w 0x4440e881128223 0x14c063865f0112 0xcb460541118032 0x1b2c057807b0222)) (q (w 0x31c34084df043a 0x640e780530d36 0x33bc414407b80ce 0x21b41a380eb015f) (w 0x1a6c0e7806700f6 0x19e02980190526 0x19c01b89051195 0x3b2033c08900a6)))) (q (q (q (w 0xccc19e82ed120a 0x1ee03380530032 0x22401b80c7040d 0x4461398766818f) (w 0x5d634582090d0d 0x150401b804d0075 0x6cc6e184df006e 0x5d430f86690552)) (q (w 0xa4c06384df0222 0x1ec03381fb00a6 0x10e201dc0190112 0xd1c075832d19de) (w 0x1ec01b803b10da 0x14c00c82930d36 0x184240403b8112 0x136296865f0172))) (q (q (w 0xd0c0aa8c511169 0x14c19e82d705a6 0x1f82030c03b0526 0x19e29686af0bee) (w 0x85c009840d0019 0x24740d481ef002e 0x19fc137818703aa 0x168456481db0c7a)) (q (w 0x2b9c29685f7112a 0x18468e82ef00ce 0xb5c1998665052a 0x14c00c803b067a) (w 0xd0c0ac818a8027 0x219a009c0530026 0x14b421384a7175e 0x7740fd808080c3))))) (q (q (q (q (w 0xdc29682930362 0x219a033c0190112 0xa5403381130b4e 0x4c01b80530032) (w 0x19c196803b0112 0x4e029803b0026 0xee50c8c81058d 0x14e59c8a41053d)) (q (w 0x1e04269833b047d 0x301438686bf0eba 0x15c42b6406789be 0x14c150406780ce) (w 0x6cc189833905a2 0x1f8400c801319de 0x17fc3274053979a 0x1ee32f89810982))) (q (q (w 0x1b0452780fd1751 0x240c20540b997aa 0x7245fe80b91b32 0xa4c029807b02ce) (w 0x107a029c0190026 0x2ce00c80b30a82 0x22400c8053000a 0x31bc2868c4680a7)) (q (w 0x36bc32787db0442 0x224149898105ae 0x3ac1fd88cc81d7 0x14c46788d1010e) (w 0x22400c833301da 0x14c12e80c680a7 0x239418980ae80a7 0x14c46e80ed01ae)))) (q (q (q (w 0x162029c0190526 0x131c1078223070a 0x1b9c34086cb1af6 0x90c03340af89be) (w 0x1a043658089049a 0x6400984df0dce 0x189413c803a80cf 0x2e1c262403b8c3e)) (q (w 0x2dd401d82a900b2 0x1b9c34086cb0366 0x2f5425740d789be 0x3ac25a80d681d7) (w 0x137c36580af00ce 0x22400c80130d36 0x150406d40678d02 0xc4c18a83350206))) (q (q (w 0x35e43682470cbe 0x101c13c8cf30075 0x35c07a8be10552 0x2dd40d988df17aa) (w 0xcda01dc86d048e 0x2dc5ba803b102e 0x19c46f88dd1196 0x1a6c04480530d02)) (q (w 0x168401dc0190026 0x176c19d830280a7 0xc4c286800d038a 0x32a4260860d0ab2) (w 0x17dc32e824106be 0x23c46f5800480cf 0x4c149805300ce 0x19e00c80890076)))))) (q (q (q (q (q (w 0x168454c8deb0fa5 0xec1498067010e 0x307c35740678032 0x31c01b83131952) (w 0xec2fb869b00ce 0x19e01d838d0112 0x1a6c05780530009 0x19c04480130032)) (q (w 0x19e0a7870880a7 0xee01d80530719 0x70414f80b30539 0x4dc01d8293094e) (w 0x22d2029c0190076 0x14c2fb85a712de 0xdb458c40538076 0x169c180833707aa))) (q (q (w 0x124454c8441114e 0x90c02988d107be 0x4c120869b049a 0x14e00c803b0112) (w 0xc4c148894906a5 0x4c1208295083e 0x18443c84290a8a 0x22402980370a5a)) (q (w 0x2be00c803b0526 0x7bc2fb889500b9 0x17405788fa80bb 0x14b403088790852) (w 0x9041498053006e 0x14e01d80890026 0x95c3f04061817e 0xec02984a900c2)))) (q (q (q (w 0x61c0d440618032 0x1a2416b826f03aa 0x10dc30c85cb15f6 0x8ec2cf839f001a) (w 0x18e431e866913e6 0x1740ed86af0b42 0x1842fb88951592 0x14c12082930cca)) (q (w 0x197c00980190666 0x62a030c03b0a5a 0x18603080530952 0xa540fd83130101) (w 0xa4c43388ad0852 0x18401b852d00a6 0x14e00c803b0112 0x95c628817110e1))) (q (q (w 0x18401b801900a6 0x10a2029c03b0112 0x169c433852d00ba 0xdc00982410526) (w 0x14c01d808900c2 0xb1c20b8aa08027 0xc4c07a403b92fe 0x14e3068b390bd2)) (q (w 0xc6418a82e90eb5 0x73403684d880c3 0x2bda040c1b319e2 0xcd4141803b09c6) (w 0x18400285710102 0x1a6c18983150632 0x6cc00988811182 0xee00c81670d92))))) (q (q (q (q (w 0xb5c138830903a5 0x39cc15480051b86 0x9bc01d8c7b033a 0xa4c3328053118e) (w 0x197c23e83330026 0x1a6c3af80190366 0x4c45f88bb0026 0x1b2412181388077)) (q (w 0x22f2029c1670b3a 0x230400c89d50b5e 0x4ac00640818026 0x2e2413e82d5193e) (w 0xa741be864f1b86 0x36fc452808103ce 0x4c45f82930cee 0x6cc2a389288103))) (q (q (w 0x2ce2058a80815f 0x1b2405980af0d81 0x6cc62788811182 0x59c0098019155e) (w 0x22ec45f8081118e 0x206009803b1172 0x6cc040850d1959 0x6445f803b1172)) (q (w 0x63c06f403b8026 0x71417387d88103 0x22f2057cca90626 0x231c698818f0b42) (w 0x6401d8013015e 0x22ec1998293007a 0xa7a01dc03b0026 0xc4c45e8bcb136a)))) (q (q (q (w 0x230400c8cef13aa 0x2e244da403d8026 0xa4c01e81e70682 0x22fa01ec013118e) (w 0x231c33b803d1aee 0x229201ec03b0026 0xec00980af84ae 0x17a469340b38032)) (q (w 0x22e40828191055e 0xec00981b30166 0x82c0ea40b38032 0x76c02e826f041a) (w 0x14d4564863d0bee 0x1a742d3822680bb 0x183c02e88b9020a 0x14d45ec895f0626))) (q (q (w 0xf405988bf0bee 0x4c149869b0cca 0xec2a280190666 0x1a6c3af841e8077) (w 0x33243ff87b4807b 0xa442b882310892 0x197c2ab803d000a 0x2204149869b08fa)) (q (w 0x6cc009803b10d2 0xcb4405403d8032 0x22e40828cad0322 0x21a445f81b3007a) (w 0x4c45d80190076 0xec3918868807b 0x17601e85410026 0x2ce009803b0f7d)))))))) (q (q (q (q (q (q (q (w 0x18e46568ac10911 0x2cc61c8d050a1a 0xf42fb865d020a 0xf6009805d1172) (w 0x6400980af117d 0x32b4155842e80bb 0x6cc02e88b9020a 0x4c01e8019117e)) (q (w 0x1761968bd88033 0x21a401e80190bee 0xe82009c0130076 0x13fc0064019821a) (w 0x278c1af84c90077 0xbbc0de403d8cbe 0x4c400803c815f 0x42c0c040b3916a))) (q (q (w 0x2f5405787d6817f 0x31e45480b302ce 0x5400580110301 0x460b080ae8017) (w 0x1f4200ac0c710d9 0x54063887904b2 0xcac0058013007a 0x3c02d85d6802b)) (q (w 0x1f5a007c0130d36 0x1ab4334800f135a 0x197c009803d065a 0x5405b832b0016) (w 0x3e0058013007a 0x23200acb0314a1 0x21241d6827f08b6 0x17c24583691316)))) (q (q (q (w 0x126402dc5af108e 0xc1c01e84510cbe 0x31c433405f8016 0x2be007801300be) (w 0x2bc115843108bd 0x3e005800f0cbe 0x3a057c0110fad 0x175c472400f86ca)) (q (w 0xd940a48248818f 0x3c019845306fe 0x99a007c0130cbe 0x18430740d78842) (w 0x36e21a80b280c3 0x3c009803d01ad 0x36c24c85ef0016 0x142c43640d78026))) (q (q (w 0x12642d788db016e 0xf406b88e51152 0x2de005800f0026 0x4c05985ef00bd) (w 0x2bc433405f816e 0x3672057c05f17aa 0x168445682310da2 0x14057845f0522)) (q (w 0x114432f869b08fa 0x2f5405b800f0026 0x17bc02d40af8016 0xc1c228865f0932) (w 0x1a04057805b8016 0x17e05b801300be 0xf6005803d0025 0x4c01e805b1151))))) (q (q (q (q (w 0x31201ec05f016e 0x248c456405b8016 0x212423a8a631536 0x3c45a80cf060e) (w 0x125c2288c190066 0xb3c1c4845301f6 0x4c01e805b0cbe 0x26ca007c5410016)) (q (w 0x54201ec9771bba 0x363202dc2a501fe 0x1a9a02fc5c10b7a 0x7b2057c3210ca2) (w 0x62417d40b38276 0x387a05bc2890516 0x391c18d81c500a2 0xa246f0828a818b))) (q (q (w 0x13244f18072819f 0x38da039c00b0cbe 0x1f9c039890d05ce 0x2d8c01f83e881af) (w 0xfe24c8c43171a 0x1f9c27080d71189 0x150410140d7899e 0x16cc13540db8016)) (q (w 0x341b480c881bf 0x2fbc62187f90193 0x216c23980f7079e 0x84c06b40eb88a2) (w 0xbe017890a81af 0x31ac3c340ed81ae 0x3b426f84cf114a 0x3207ac0ed0b66)))) (q (q (q (w 0x26ac3f440ff87ae 0x133c01c878701a2 0x35e06b80ed01ea 0x14e471d81791155) (w 0x28c2fc849b0a7e 0x1f9c452800b05d2 0x133c06b84df09ce 0x3d629c800c81db)) (q (w 0x28c2fc83771326 0x2c250865b08a2 0x1f9c34080ed0072 0x1cb2076c4cf09ce) (w 0x22cc5e0849907a6 0x11c2081c64d08a2 0x16bc24c88ef0152 0x193408188f91166))) (q (q (w 0x242c06b84cf08a2 0x35ba081c26301da 0x42e3c380d102ee 0x42c32484e10fc1) (w 0x3b406b84cf11f6 0x17e2085c1030b4a 0x3aa054c8c70152 0x114424d8787171e)) (q (w 0x3ae322865b0b4a 0x3ac086c5ad1179 0x11cc42d83ce8223 0x126c3c38b8f0b5e) (w 0x44446388f108a2 0x9aa088c65b0b4a 0x2a426785b301d6 0x3b406b84cf0222)))))) (q (q (q (q (q (w 0x37a054c10b0206 0x2a608180a908ba 0x12ec06bc2cb062d 0x1fe41bb80c881bf) (w 0x216c07b83cf17de 0x1e1c5c7864708e6 0x169422885f90936 0xe942ae40c98cb6)) (q (w 0xe1c06b800d086e 0x32445d849f08fa 0x3ae2d988a88193 0x7e430480ab002d) (w 0x1a4442681530cf6 0x342ed84370336 0x36c32285a5070e 0x133c5e4800b08fe))) (q (q (w 0x26c200bce430666 0x2ae27682e90b5a 0x14b42ae890101bd 0x2ac00b40db893e) (w 0x133c064821310a2 0x10dc36f40178152 0x2ae1c380d7001a 0x6fc21b84cb1591)) (q (w 0x1f9a064c92d18b6 0x22ca06bc0171656 0x5c05488e3093a 0x19d45a7800c81bf) (w 0x1c0406b40ed8ace 0x32448640d7802e 0x2314228803301ae 0x37c076890b09da)))) (q (q (q (w 0x2a4471852f0fce 0x3b200bc4cf002e 0x5c1ad40a98a5e 0x35e67786488193) (w 0xfa06fc32906a5 0x22cc005864d08a2 0x238c13180c9099e 0x324471802f0192)) (q (w 0x149429583e0805f 0x13b420a88c4807f 0xbc011890b0fce 0x2aa00bc01710ee) (w 0x133c0178017093e 0xbe19588b2802f 0x2ae17082f30e11 0x396403940c99606))) (q (q (w 0x25447c407386be 0x16bc4778b630bde 0x2434459802f1886 0x1f9c07089ab00e6) (w 0x1cc1a8890a80e7 0x1ce47187e701c2 0x3a42d78ce711dd 0x231401780171166)) (q (w 0x2c0fc407380e6 0x3de005894a812b 0x193a081c00b07fd 0x2c367410b8016) (w 0x44e005837c8223 0xa8a001c00b0005 0x2c427412b8016 0x4e60058b0c826f))))) (q (q (q (q (w 0x28a09dc00b0925 0x2c07840a38016 0x1f6005807c81e3 0x2e220a7c00b1315) (w 0x2c00e41518016 0x2e005807a803b 0x1ee4858bff0fcd 0x54e039841510ed)) (q (w 0x8c485801706f1 0x2314074807310ee 0x21da0a9c7e702a6 0xfc07641618d1e) (w 0x2caa01fc4970a06 0x2a20bbc7e70e02 0x2312054c4970a06 0x54c3f38033179a))) (q (q (w 0x1f5a039c0731166 0x11e455a4153861e 0x1ca0bdc2731662 0x26fc45a4189899a) (w 0x22944f688b48337 0x126c19983f4833b 0x5c0cd818900e6 0x22920cdc8b70312)) (q (w 0x84c2d688ab056e 0x66e0cd801700e6 0x6a619983f31329 0x6a40a98ca301ad) (w 0x5c0c4819b0426 0x6240d4819d00e6 0x70c333401780e6 0x84c454849f0282)))) (q (q (q (w 0xccc32d85a5002e 0x16cc039819b0312 0x9cc6b6401780e6 0x2e8c3f34073820a) (w 0x35e43b802311c6 0x1ea0a0c25f1569 0x5c46a810501ae 0x10ec25181f680f7)) (q (w 0x1ec082889081af 0x1ee3f3801711aa 0x1eaa0a9c18f07b5 0x7943a241898f92) (w 0x3dc72941898312 0x1baa09cc30b0272 0x6020cdc97f0cde 0x357203ac07900ea))) (q (q (w 0x1524464407989c6 0x1ec00b8a2c833b 0x2f628a80bc8353 0x1ea0d8c21300f5) (w 0x150c57f41bd86b6 0x19644f18ce50626 0x5c47d81d711fa 0x5e0d4807b0b4a)) (q (w 0x6fe0d48db10379 0x5c2d6882f11d1 0x6c40df807b0b4a 0x16cc4554017837a) (w 0x37bc0d4407b8b5a 0x22b200bc0170362 0x520d4c5a50b66 0x565ea87091aa2))))))) (q (q (q (q (q (q (w 0x1ba20c2c1850511 0x144449a81231606 0x19cc0fa831f059a 0x3844ec802917aa) (w 0xa6139828901aa 0x10f447d41238eb6 0x1fa400487da8363 0x3c0048036837b)) (q (w 0x16439b4037802e 0x9cc0d08c8f0e12 0x36340118872837f 0x17042de89071206) (w 0x70e011886a8383 0x31665780fd0189 0x231a033ccff00cd 0x70c46b417d82fa))) (q (q (w 0x7166d382888387 0x73647e800f119d 0x6f20e7c0470fd5 0x3c46b41d1808e) (w 0x3840de41d3921e 0x11f404386fd037b 0xa6a0ebc3b3002e 0xc7c0fa85cd0962)) (q (w 0x1f620edcd450342 0x317446f41dd808e 0x256c0d041e58b7a 0x3c43541a19a8a) (w 0x3c3f541ef90f6 0x232c00788e683ef 0x26742e28bb883f3 0x140c07641fb9662)))) (q (q (q (w 0xb8401440ed892e 0x80e13988b08403 0xfc40288e1f0309 0x394139813d0636) (w 0x2aa403b418581aa 0x3c483407784e6 0x7dc3ed420791a2 0x50e0a1887883ef)) (q (w 0x716179841b0389 0x1fe0d982d100fd 0x8164d9820512ed 0x7f617281fd17cd) (w 0xea105c56b0831 0xbc44d9403b8a0e 0x9cc0708ba31d02 0x9d416f8288841b))) (q (q (w 0x3842088b9e841f 0x8762088116842f 0x22ea0e1c1c31195 0x1a643aa422182fa) (w 0x2bc19081b71636 0x8c47340af84e6 0x6de0e981c3001e 0x88e08e83f70d8d)) (q (w 0x896479800f1199 0x22b40d88033117d 0x2bc26a8222844f 0x3841068217057a) (w 0x16bc47487e11b9e 0x3902057c365115a 0x28042aa89c3005a 0xae427086bd042e))))) (q (q (q (q (w 0x2372111c0e902b6 0x8c645688710d1e 0x8ee2f78c4303e1 0x2bc0e183650461) (w 0x5a40078c1a815f 0x2be00b80af039a 0x154406884cf1781 0x17bc07d850d022e)) (q (w 0xd943f0423d8e5a 0x2be0578047047f 0x7620e6c3650399 0xf2c5288cf70232) (w 0x17bc24a88c101f6 0x189c22186a10a1a 0x81c13983990cc2 0x16fc47a88af11a2))) (q (q (w 0x2bc2e081e90b7a 0x112057cbd5002e 0x87c3f540458b42 0x2ba0f4c8c903b3) (w 0x812057c01703ae 0x266c0f041d78332 0x22aa0ccc8ad0332 0x66411b899b0b42)) (q (w 0xd5c06241e1815e 0x345a062cbd504e6 0x1145d281f503da 0x8ec07d850d1746) (w 0x9cc39685ef1886 0x168413440459c8e 0x83c5d180fd124e 0x266c139835717aa)))) (q (q (q (w 0x1d3a11dc9771132 0x3ec07e81f515fa 0x23ac45e81cb03da 0x2264144823b0b42) (w 0xe64330899b12ee 0x11413983571c8e 0x236a0e5c04519ae 0x266c2d0886f0046)) (q (w 0x1140e5822101d2 0x1160f080af0332 0x11406285a304d1 0x1160f080af0332) (w 0x5c0078a250479 0x266c2d08224818b 0x6dc06288c901d2 0x5c23e800f10f6))) (q (q (w 0x7840228207039e 0x3c23e80af0332 0x396a022cbd5002e 0x335c2f78bc10a7e) (w 0x81406880e10fae 0x31a022c04503ae 0x316396803301f6 0x3a44cd85a111e1)) (q (w 0x22d447d80c5118e 0x852022c0af008a 0x2bc0f985791336 0x5c02281b10002) (w 0x29442468b788003 0x235c0de80c5820a 0x40578087002e 0x252414b4001808a)))))) (q (q (q (q (q (w 0x81407e8096808b 0x56c10b820f057e 0x1f5c070820d1746 0x21f44578273027a) (w 0x5c453800f116e 0x3f41fb8cc0812f 0x56c10782050202 0x2be5ea80e11746)) (q (w 0x26cc01e80cf03f5 0x31e0578bd504e6 0x31c10182850051 0x20c25e8193032e) (w 0x9cc09e8bd50ad6 0x4f405787df0053 0x1faa041c27308ba 0x380c2b5836b041a))) (q (q (w 0x2882041cbd50106 0x309c0cb83730e7e 0x16f42df88eb181e 0x20c2dd83c10776) (w 0x5c00780970b5e 0x3042041c00108ba 0x189c3ef80ef176a 0x14439585af0b1a)) (q (w 0x33c059867316ca 0x335c66c8205007a 0x9cc09e80af0fb2 0x404b80830002) (w 0x244c1538ace807b 0xd4c2d7815511d6 0x247c115831305ae 0x16f446088730d46)))) (q (q (q (w 0x404b803d0b82 0x81c0f4403d8106 0x20c5f2800f007a 0x16bc466403d802e) (w 0x117446880290107 0xf4000809702d2 0x221410f87da812f 0xf404b88b911a2)) (q (w 0x229404882ba807b 0x11f404480090026 0x1f1a01ec017007a 0x4ac29f877d0856) (w 0x34427f803b1992 0x12646218bd30ff2 0x1fc45b88d9044a 0x2e44548836101f6))) (q (q (w 0xf401b80170012 0xb0405b40378002 0x3a4111891f0e3a 0xd5c16888c902e6) (w 0x33bc5c881b300fe 0x5c5f2801304e6 0xde000803d006e 0x7f419f82d900ed)) (q (w 0x2f5402f831b195e 0x25141fb87eb007b 0xdc00b800f02ce 0xfdc01e40778002) (w 0xf601b800102ce 0x74404bc0f911a1 0x4c15d40af802e 0x2444280ae8167))))) (q (q (q (q (w 0x5c03b803d0166 0x8c4544037806e 0x237a01ec32b10ce 0x240be40778382) (w 0x2be23581c30112 0x161201ec07f0079 0x2de2f681af0642 0x7ba01ecbd50079)) (q (w 0x2bc23e803d036e 0x2a344b9403d802e 0x10941f583c70ce2 0x48413985eb0b1a) (w 0x1a9c30d8260818f 0xc6c02f8d8d081e 0x31c0b183f6819f 0x9c27980cf0ba6))) (q (q (w 0x1d743b6802b1636 0x92c6e88d1f0d82 0x26cc09e8b3100a2 0xc6c0fe818512ee) (w 0xf423e805f04e6 0x22a41e288da804f 0xf44a280268057 0x1dd2013c001006e)) (q (w 0x1014510851d0e86 0x1a9c30d86710b26 0x31e2f6831d0d46 0x119c223851d1235) (w 0x1c3401685eb0ee2 0x7f4508817b019e 0x3a4063805f0636 0x11f4013802d88f2)))) (q (q (q (w 0x9e0008037007a 0x772063c7030079 0x25c01e80c70012 0x22401640c7802e) (w 0xdc01e8027018e 0xcc44040278002 0x21f45c58889110a 0x229a016c01701b2)) (q (w 0xb401340c7877a 0xcc4644027806e 0x33e00788b711ce 0x10ec2ae89e30175) (w 0x241aa84a311b2 0x33c059846b018e 0x4c3f540b3802e 0x11740448207008e))) (q (q (w 0xf401680270166 0x9e00b8001006e 0x240c164802911e1 0xa6013847d0002) (w 0xa2016c0470fd1 0xd72014c02703be 0x240c44e87e901c2 0x9c01488d70136)) (q (w 0x2274481844b0002 0x30c3634029804e 0x2abc09781570042 0x25dc4d9892916f2) (w 0xcc46b889d01c2 0x863f488e5116a 0x231c010889d00fd 0x601380290002))))))))) (q (q (q (q (q (q (q (q (w 0x1174043868f1169 0x227401688e510f2 0x9c01480011206 0x5c74481d28003) (w 0x8601380010fd2 0x239400b80450025 0x227445a8021005a 0x9c000890f1206)) (q (w 0x8629f80f48003 0x9e453800f116d 0x5602c80510029 0x2322014c25903ed) (w 0xcac21a402d8026 0x5c406b40378002 0x33c01688cb007b 0x8c44674045804e))) (q (q (w 0x232c193886a808f 0x166347886880a3 0x11e01b8365008d 0x16203fc32b1151) (w 0x26e3eb80598066 0x8ac1a940b380fe 0x2ec11c88668177 0xa6c0aa83130fba)) (q (w 0x133c26b84e9029a 0x247c047870905ae 0x33fc0e28273027a 0x1445ea8c450166) (w 0x219c20a88a4811f 0x7bc34788e68167 0x144047800f004e 0x1140f7408f802e)))) (q (q (q (w 0xc440ed8202808b 0x26c444802b0416 0x3a4070804500a2 0x400b8047011e) (w 0x35c3eb402b806e 0x12408d81550fba 0xc842558a511aa2 0x33940828a6f063e)) (q (w 0x1bf407080e908fa 0x93c052816a808b 0x1b4c38b86f1010a 0x1004278876b0ede) (w 0x5434481a107ce 0x1874244811500e6 0x324402a811b0966 0x3234024804f037e))) (q (q (w 0x4140228a510452 0x3541398b8319ca 0x1bf407480e501c2 0x5601580370002) (w 0x29bc18f81190281 0x339408283a919a2 0x11633582731706 0x11e0e280731365)) (q (w 0xc8c27883b50341 0xe0c2c087290ede 0x6fc236804701d2 0x46452881bb0372) (w 0x339408283a917fe 0x5402282731706 0x5601b80010056 0x21cc457868f11a1))))) (q (q (q (q (w 0x22406b88c08057 0x21cc46f81710056 0x5601b8015115e 0x2fe201bc3651159) (w 0x3752022c00d09f6 0xcc2bc404781c2 0x5402385c28093 0x142c04140158002)) (q (w 0x21aa023c4a30066 0x400a8047007a 0x22bc03040478066 0x229c22e80b2809f) (w 0x400a8047009e 0x13e1748bde808f 0x714146835902a5 0xba407486e509d2))) (q (q (w 0x22e2027c04f0fb2 0x14602788690d1e 0x21aa030c3cd0155 0x71c0c64083815a) (w 0x2844015806780ce 0x2e2c0e28d7b024e 0x13c335805101d2 0xae0008015008e)) (q (w 0x35ec72380671421 0x21f445280e9038a 0x54023802b115e 0x324707402b8002) (w 0x11e1398357034e 0x13e091820100c1 0x19ac5de80470fbd 0x16bc1348e4717fe)))) (q (q (q (w 0x2ef40338976808f 0xd5c5378e470cd6 0x11c00a405184e6 0x10d445440618002) (w 0x29bc027805080cf 0x184033404f9c8e 0x2232015c0010056 0x1cea028cbd10b5e)) (q (w 0x3147238a6f063e 0xcba028c05119ca 0x1445df8b85099e 0x14423e83ae80a3) (w 0x14411b80c480a3 0x14600080150056 0x2fd4023804f1151 0x4015805103ca))) (q (q (w 0x304c3db402b802a 0x10ec01984a311b2 0x1f1c25686e4808f 0x387402380130576) (w 0x124016404f802e 0x5c015802701d2 0x7bc34781688093 0x540008049009e)) (q (w 0x12600b802b004e 0x1240fc8029002d 0xa60158001002e 0xefc024c2f300e5) (w 0x128c0c7850b02f2 0x13e00b8089005a 0x2aac3ef828f0f75 0x13c2d784a311e6)))))) (q (q (q (q (q (w 0x13e00b8089005a 0xe7455883e70101 0x63c43f87d680a3 0x540158029009e) (w 0x168470840618002 0x402780611156 0x13e0158029002a 0x14a028c2e900a1)) (q (w 0x16bc17488db111a 0xa400a800100a2 0x202028c45d009e 0x1240c78ab11856) (w 0xa401580150002 0x1f7a00ac05108ba 0x16bc00a88db04b2 0x1f8a00ac04f0002))) (q (q (w 0x542dd88df05ea 0x67200ac04f0002 0x19a00bc0170026 0x13c00b8001002a) (w 0x602000c02b0052 0x4ac29f81830212 0x11dc27f803b06f6 0x193422884991782)) (q (w 0xf245318560802b 0x310c00a40178a6a 0xc6c0d983e4802b 0xae17587e88053) (w 0x12645782eb0fad 0x14fc00c80bf0929 0x18e401d81a5081a 0x11ec02b89790c66)))) (q (q (q (w 0xec402488670276 0xfc2ec85af1c06 0x400784510ae2 0x117406340198592) (w 0x6600c85af0592 0x22ca00ec0010039 0x16b400c803f8b5e 0x418286d48033)) (q (w 0x14600080f0809f 0x25a4395805b1209 0x19ac5ea831b02ce 0x2f5405e806480a7) (w 0x2bac625405b820a 0x16bc013831b0fae 0xa02030c0190d02 0xff46cd40658b5e))) (q (q (w 0x27fc2268c4f16a6 0x19e0828bd50e86 0x1b240338bf10e11 0x1fd4050801f1c4e) (w 0x1840328019020a 0xf741a5406186c6 0x2ccc4fe817500cb 0xbfc3eb84e70f2e)) (q (w 0x11742b880b31152 0x6433585af17aa 0x662d788a7004e 0x11740598bc71151) (w 0x16bc45380190b5e 0x4cc5bc401980c2 0x16844564061820a 0x12c040c5af00e7))))) (q (q (q (q (w 0x15140f2805a810b 0x23e27789fc80b7 0x21600c808506c5 0x34bc0c88bc51959) (w 0x1684456809b8366 0x4142b885af1c06 0xfc042801906c6 0x87c0fb40198b5a)) (q (w 0x34444644085920e 0x1f62052c0890026 0x4c46488c105d6 0xbfc67040ab8032) (w 0x102c1628cbd0366 0x17c4dd833f0726 0x2143ca81670636 0x2ac0e48bfd0172))) (q (q (w 0xd8c0b3801317aa 0x2b2a042c019014a 0x27c44ff871900d6 0x7d417f87550e3e) (w 0x137c26e8b43058a 0x942035c00103fe 0xf4404f8a4f0e32 0x1ac2a885550a2e)) (q (w 0x87c4f581ff0202 0x2cd41b3833f1662 0x59c18d805f1376 0x27e00c803880d7) (w 0x6443484cf036a 0x144403240a58002 0x19617f85510aaa 0x26e44fe82090eae)))) (q (q (q (w 0x4c46485710cd6 0x11bc45240ab8032 0x2aa05cc0010032 0x21a405c88c7014a) (w 0x47c4bc40a58032 0x29426784e1013e 0x27e0008bd5010a 0x2f5404284570149)) (q (w 0x11a43128b1e8157 0x1cac1a583e31902 0x27f45f68065133a 0x2ac3358a6b02ea) (w 0x2942b886cb043e 0x404f8bd5010a 0x21410880a480cb 0x3fc1e340ab97aa))) (q (q (w 0xf4430c83b70c02 0x15540e482ff083a 0x55406f40b9966a 0x2e205dc00108f6) (w 0x19a433c80bb115e 0x16bc0278057012a 0x2ac2b9813b0346 0xd8c04f80650bb2)) (q (w 0x645ea8085014a 0x241c0ec404f8002 0x4c5ea80a5009e 0x2352027c0850032) (w 0x2314044890b0016 0xfa005c0010032 0x2292027c5ad009e 0x22451640578032))))))) (q (q (q (q (q (q (w 0x21600081d480cb 0x3ca04ac0010565 0x413f409f8002 0x2ae000829c814b) (w 0x11ea05cc001060d 0x42b740bb8002 0x30e0008102817f 0x17c2062c0010215)) (q (w 0x40f340c98002 0x3460008110819f 0x2d0a06ac0010225 0x432a40df8002) (w 0x3960008b4a81c3 0x8d2002c0010009 0x400140e98002 0x3be00081868007))) (q (q (w 0x211a078c0010d89 0x409b40f38002 0x3e60008bec81eb 0x21d207ec00110bd) (w 0x42e440ff8002 0x426000836e8207 0x11ba085c00102fd 0x416141118002)) (q (w 0x45600082b48227 0x67a08cc0010561 0x4003411f8002 0x4860008380800f) (w 0x1122091c00104b5 0x25402840018002 0xb74176839a812b 0x49e092891515c6)))) (q (q (q (w 0x4ae06e851f08c9 0x1a92097c04f0761 0x2292099c6710962 0x26f400086250256) (w 0x14341ba849d055e 0x16642de85eb139e 0x13c5ea80190ae2 0x2040d9831b08fa)) (q (w 0x4ae2d780268103 0x204095800b1219 0xd8a005c5ad08fa 0x2312040c12f0102) (w 0x12a40fb412b83d6 0x2c00c847d005a 0xfc040812f06c6 0x320406e400b8b5a))) (q (q (w 0xabc312810f007f 0x2242484081937a 0x6400982bb0956 0x224086410f8016) (w 0x642b884910f56 0x142005c00b021e 0x16f414d410d8232 0x5d425b410f95c6)) (q (w 0x8c45a413788d2 0x2c097813b90ce 0x189401f413d8b5e 0xabc15485eb0002) (w 0xb443358ae3122a 0x4dc4fe40018366 0xc843eb8a2909da 0x15c402b8001063e))))) (q (q (q (q (w 0x16bc23e804f17aa 0x1cc09e866b06c6 0x11f42d780270b5e 0x21dc34788b28003) (w 0x4bc2d680010016 0xaec1d780828003 0x206a01fc0190026 0x2a1c0c5404f8032)) (q (w 0xfc02188d5118a 0x13c00c8023010e 0x6097800b0002 0xfc2005c11512cd) (w 0xb7401a86ef1616 0x664bf83c704f2 0x333a01acbc91215 0x3f4462403f87da))) (q (q (w 0x3f447c404f90d2 0xb4462405790e2 0x1ce0fc88e2805b 0x20e46a801311b1) (w 0x19ac4dc8a6b014d 0x12644b88180814f 0x14c015411581e6 0xae000800500be)) (q (w 0x310c04f80210229 0x860158015802a 0x2c0c38882190d6d 0x1ff438486bf0202) (w 0x27ac02f81ff05b6 0xae18d89bb067e 0x1d22010c0210091 0x1c4436e86c3004a)))) (q (q (q (w 0x1422787510972 0x332012c00102ce 0xbfc0128bb90ad6 0x7fc06f867303ea) (w 0x2cc44f5899d0202 0x24140158367067e 0x230418d813f004b 0x145ea8021117a)) (q (w 0x92010c00102ce 0x2334468831b00a6 0x2f5400281670042 0xcac43340218002) (w 0x40108005004b 0x239400a88a88043 0xc6c19f86831176 0x84465886d026a))) (q (q (w 0x2f54002806a8043 0xac3ee40498002 0x840248bd5026a 0x1b0404c87dc80a7) (w 0x14c09a8bfd0392 0x12418d8b3117aa 0x27fa024c02100be 0x5d407c87550226)) (q (w 0x87c33589b9102e 0x3e4598405395e6 0x19ac4dc817500a6 0x12414c4053843e) (w 0x482010c02117aa 0x3da024c0bb0456 0x7600e8049023e 0x154c006841d0489)))))) (q (q (q (q (q (w 0x454286853f0a72 0x12640798075029e 0x1164094808c80bf 0x17c035c0a5013e) (w 0x126400a87e902b6 0x7445a407588a2 0x7601080c900ea 0x7446381111149)) (q (w 0x118403c401d8042 0x15ac188883f0212 0xe8c28687e103ea 0x1f7c3f1866b12e2) (w 0x29409140758002 0x126403a810b0302 0x1f5c228866b01e6 0xda03acbd50232))) (q (q (w 0x320c4bf86a30bda 0x3fc3cb805f07ba 0xb5c17b82e30b76 0x26e44fe85110a2e) (w 0x2f5433581190aa2 0x60201bc4e702b6 0xdc03a405f80d6 0x1fc010801d08c6)) (q (w 0xde0008005003b 0x1bc0ab8bb71805 0x8bc4b887b903e2 0x17c24c84510172) (w 0x2e40798499002a 0x22ec3ee88a908a2 0x7600e80370042 0x14c0ba80f91229)))) (q (q (q (w 0x2f5433584df14d6 0x11546b4821f0fbe 0x11745ea83330072 0x18c404240378002) (w 0x12407b811f0bba 0xe605d80ab0232 0xde010801d006e 0xd3438481551a71)) (q (w 0x8ac08783130642 0xb5c17b8af3088e 0x29c2768a531732 0x239440b87dd1b6e) (w 0xdc46f888911b6 0x4010801d0232 0x1201bc0210072 0x6b438640498002))) (q (q (w 0x14e31286c10aee 0x11a417b8af30d0e 0x294c5cc8899135e 0x1f746db80a709da) (w 0x237c44488e50cd6 0x17e000804911b6 0x19a428483ef1759 0xc9409c80d50bba)) (q (w 0x29cc189832901ee 0x2ac22e826d0afe 0x78c3dc8db70176 0x279c675406b8fba) (w 0x1ac02f406f86e2 0x7401b80210092 0x1419588a6803b 0x76000801d1196))))) (q (q (q (q (w 0x744718005005d 0x86109801d8002 0xde0d98a07091d 0x8600080050041) (w 0x7202fc24d0125 0x60200ec02101d6 0x34440a14021872e 0x21da035c08908fa)) (q (w 0x16c03540759a22 0x2d32035c01d00ea 0x74082851507f2 0x2443c406b80d6) (w 0x1c485407590ee 0xe600e847d0072 0x23e203cc04b11f5 0x41403c8009017a))) (q (q (w 0x7403580390b4e 0xe401888b48073 0x16c00e4031803a 0x24405840318062) (w 0x224462847d010e 0x7402d8031003a 0x23c2018c06b0086 0xe600088ef0082)) (q (w 0x25ec59f8c330181 0x1fa020c1050636 0x7c033405b8062 0x4c2035c1050392) (w 0x16c018801d0096 0xac69f8098803b 0x38c0ac821d023a 0x1da407688bd1bb2)))) (q (q (q (w 0xc6c475888d1662 0x233400e802310de 0xc600088f10002 0xc423e807b0071) (w 0xae0ac802a8063 0xd0a01cc68f10dd 0x15144f5822d0102 0xf0c204831b003a)) (q (w 0x1f7a025c66b1b1a 0x4018831b189a 0x233400e80390063 0xe600088ab0002) (w 0x22f40b880d71155 0xc443780390112 0x2eca018c001003a 0xe60b782fd025a))) (q (q (w 0x2f54195802b0fad 0x1e62d3822680b7 0x2aec0f1816f0f79 0xa403c85a70fc2) (w 0x7402d849d0876 0x7405488b48053 0x25645818e3c80f3 0x2dc67589bd055e)) (q (w 0x2f5418d856b0366 0x1ecc297803880f7 0x1ec4568d33116a 0x1dc0148079114a) (w 0x742a2869b00b6 0x95410d40298062 0x4cc2b580e7172a 0x6409380dd088e)))))))) (q (q (q (q (q (q (w 0x1514626804b102e 0x16f448a8409003a 0x19ac4b48bd515c6 0x6618d80311662) (w 0x16f42a283950fad 0xcc18d8bd515c6 0xe600e8019027e 0x30457480fb1aad)) (q (w 0x6409f8039024a 0x2b8c48a85bd0a1a 0x2f5418d8031003a 0x1eb200cc0290d02) (w 0x1f440b7832b03c6 0x640be868f1576 0x7421d849d0066 0xe602c801c8053))) (q (q (w 0x12e00e868f0fa1 0x26bc234817500a5 0x2e6444c806f142e 0x14e07184ed14a6) (w 0xe4195866b0096 0x1a3c439403997aa 0x6400e80290072 0x4ec00e40298062)) (q (w 0x2ca01cc0290032 0x12e00c801d0052 0x7402cc10d10cd 0x14c01487d680ef) (w 0x19ac02588af00ee 0x6401880290072 0xac0c5401997aa 0x235c00e815f110a)))) (q (q (q (w 0x87436040298032 0x564071809917fa 0x22e459880290316 0x221400e88d702be) (w 0xa618d801911a2 0xc6c3ed86411895 0x64435802910d6 0xa401e80ac8053)) (q (w 0x644538019003a 0xcac00588b28033 0x180413b400b806a 0x201c0778147018a) (w 0x4b403e83e90d62 0x2aec2978baf0ace 0x16cc24e843b04de 0xa601a8023017e))) (q (q (w 0x5bc5148e1d0f65 0x3b445288b3050e 0xd400580290a5e 0x21da005c01d0032) (w 0xd4011800b169a 0x2352005c01d0032 0x2e00c800b145a 0x58400e80330255)) (q (w 0x2c00c88b3003a 0x26e401b8ae88047 0x15a014c6810636 0xe24267802916ba) (w 0x169422882cf0146 0x7424f82130cb6 0x130c18687a28053 0x13a015ca9f114a))))) (q (q (q (q (w 0xa401587d115f2 0xa1c0aa816f153e 0x3f42d982130a5e 0x64018801d0046) (w 0x25443540238016 0x235400587db0e2a 0x2e011801d0032 0x344c2c883650361)) (q (w 0x41418d892f055e 0x104005401988fa 0x2c00c80238062 0x9608c8019804a) (w 0x62014c5cd011d 0x66012801d00a2 0x963d581891165 0xba015c36511f1))) (q (q (w 0x65435c40198032 0x17cc51d878f0ba2 0x8b431182790196 0x1464157840500aa) (w 0x344c4bd893307e2 0x4143f2831b1662 0x8c005803101b2 0x94c03a40238032)) (q (w 0x11f42a2817d015e 0x8c005801d0112 0x1f4401e87d68073 0xf44574041803a) (w 0x146c0d5404b90e6 0x1b4033804b0e9a 0x104030802900d2 0xc400e81050a32)))) (q (q (q (w 0xe42558bd50016 0x2c23e80890046 0x5dc48540198032 0x6423e801d004a) (w 0x35c45940238016 0x64011887702e2 0x224462401d803a 0x6600c800b003a)) (q (w 0x642d9805b0999 0x8e2d98018803b 0xc6c2d28bcf1159 0x7400c800b0046) (w 0x6401184cc8017 0xcac455400b8016 0x34448640198002 0x2c00a8026803b))) (q (q (w 0x3429d80f4802b 0x278c06781510076 0x2c00a88d9001b 0x372a00ac00b03a6) (w 0x9a00ac0150012 0xb404480238656 0x242a00ac00b002a 0x2c00a88d5003a)) (q (w 0x1eac006890c803b 0x242c00e800b08fa 0x2c0114015802a 0x1404119401d805e) (w 0x326c5be809d0142 0x15ac177815914fe 0x4145578dd50d02 0x7400c801517aa)))))) (q (q (q (q (q (w 0x662898bba802b 0x139c1778dc50335 0x540e6401d8116 0x5411f40238016) (w 0x28dc1fe8390804b 0x32343a082ad0c4a 0x7c0698a550d72 0x56464d811b0fea)) (q (w 0x2f5400a8105004a 0x84c00a802b0046 0xcac00588b6802b 0x6c37a81028047) (w 0x64494801f0e9a 0x15ac08281650f5e 0x34c44b8aa28033 0x39bc3cb8d4b003e))) (q (q (w 0x21c455787d1124a 0x21cc437810506ca 0x5403a8001002a 0x6e005802d17aa) (w 0xd9407480191159 0xcac45588af16d2 0x464001800702aa 0x3c0b480090036)) (q (w 0x545ea802d0046 0xe017800b0002 0xc19580591151 0x4c0174003802a) (w 0x84c001802308ba 0xabc6af84868007 0x1e001800b0366 0x1c2200ac3191ac5)))) (q (q (q (w 0x2843fa806b0d92 0xc002810502ce 0x225c66f40198002 0x1ec400dcd4b0f2e) (w 0x2408b890f01a6 0x41447988a1120e 0x2c001815b000a 0x17c00140238002)) (q (w 0x8c2d9890c804b 0x8e00588b70fd6 0xc450890700e1 0xf443d40298016) (w 0x236408287eb0052 0x239c00588b70066 0x363a011c00b0046 0x2d450d81b30032))) (q (q (w 0x7c072827b089a 0x4140b38ba91c4e 0x7e0008003000a 0x162c3ef8959000d) (w 0x6cc16887d50322 0x1408285a70fc2 0x262003c0010006 0x389c53d80111206)) (q (w 0x4140b38ba9003e 0x460008003000a 0x21cc3e8806b0035 0x1994492807510de) (w 0x6e0008003000a 0x1ffc0b68a930185 0x10fc08d8063003f 0x4143f487c502b6))))) (w 0x400180050a9e 0x53 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,40),(2,125350835830825),(3,1148528412408152092),(4,139102516093015),(5,127),(6,17114833109),(7,17114521721),(8,9298064290006667116609),(9,17114497145),(10,563003284097720349),(11,9408852906269581312160),(12,68726591070273),(13,7859177733055687704640),(14,1393940871415209492578778907756409233380589597),(15,1148532267141963912),(16,932355637140144260),(17,2080981),(18,4362387473),(19,109959619485782),(20,9408974495211840307297),(22,136353669955668),(25,123709488275657),(26,16912449656),(27,609133602681357536387609903145),(30,123709353959617),(31,8191327264451435749414),(33,2040001),(34,8302034749398388932809),(35,8301994210399303155728),(36,6510264361),(38,1148557008301654231),(46,140203706294465),(50,16711860309),(53,218258896920608),(55,454910294360227845),(57,1117015861346697302),(65,1117010369560166486),(68,712789),(75,117656066662507),(76,14905446628854698606621),(77,1148474535667114006),(80,68723839295520),(97,12953559214),(99,1139528366891671636),(109,1148554809278431447),(112,972894631594893445),(120,117108324352147),(131,391859351230611484),(174,562985690300915729),(175,9335065928875230830678),(180,117656200593472),(212,2039910),(233,1134976383652405334),(251,69277353426972),(323,1121520017173307552),(331,1148541614333436064),(454,15503982688),(476,1823994134512320516),(529,38085074315868360040349718),(534,8781663611061588770958),(537,1013431976244912329),(546,77077507502624395243356350),(614,16711745600),(647,53332421566486),(679,53332152754193),(839,123709488177345),(855,140203706269886),(868,562985690569449504),(869,16912310364),(876,56630687875113),(971,68725986951197),(978,16711745638),(1023,140200686092433),(1100,2751627271),(1172,5838733332),(1173,140203706269907),(1193,17047691390),(1235,9150598491986426708088),(1282,22542136033297),(1292,68726725247027),(1332,17114194015),(1365,1148541614534762641),(1375,16711843924),(1397,138551887405117),(1416,60480052568105),(1428,262463238002785654421093261318),(1460,563003285842878496),(1509,140202833731774),(1514,67),(1517,32039854998555396720312336),(1532,1013431976714739913),(1540,292768063391268881),(1545,1148541614534819985),(1564,140203236507838),(1566,131398552559657),(1613,35736074240020),(1701,68725987065885),(1728,14610298723676822388780),(1756,139646433140757),(1811,47831507533831),(1851,122406949266710146943524885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754804 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1a3450c82f70845 0x1b2c2008bdb07ba 0x1c27387971a96 0x143c008801b0052) (w 0x245ea81050a9e 0xc0058023000a 0x39dc64d40078002 0x26c46e40118132)) (q (w 0x1c4658105071a 0x1e0018023001e 0x7200dc0490005 0x5417785510a26) (w 0x242c5b487e709ce 0x23fc5ea8167001a 0x8c00d85b311de 0x10fc00f40298002))) (q (q (w 0x153c08d87c300c6 0x21dc3f3815b020a 0xa400180230b66 0x238a00dc0070036) (w 0x1e003801b0b66 0x1f5c0618a691a95 0x153c43387b30ffe 0xc01388af0032)) (q (w 0x3c06388b50016 0x3e00388a90046 0x2bac27380150039 0x3445a8b690fae) (w 0x21f445786d90716 0x133400281671156 0x3c45981a91152 0x400180070046)))) (q (q (q (w 0xd141268046800f 0x57c3ed81d305de 0xc005803311aa 0x1fa45948928801b) (w 0x3e0018bd5012e 0x41c050806b1b01 0x11200ac0030fc6 0xc4c5e585350866)) (q (w 0x1b2400a82ef067e 0xcc0048e27001e 0x16cc14b8155001a 0x38401040098006) (w 0x514495842d01e2 0x2f2c2fe81490296 0x128c29a8bf9134e 0x8c00482970b66))) (q (q (w 0x4145024009800e 0x55401e816f0f5a 0x240b48003052e 0x2c00380330046) (w 0x1f5c0ac80108013 0x21f44578027020a 0x1eca006c00b0006 0x6cc00b816f004a)) (q (w 0x3445984a50352 0xc00480070046 0x17a458888ac801b 0x14d402e832d1872) (w 0x219c00080031156 0x240038023001a 0x1c55f802c800f 0x1403940078016))))) (q (q (q (q (w 0x2600180010016 0x262006c45d000d 0x326c44c81590772 0x241c6dc81f700de) (w 0xc47980891142 0x21ec000800b000e 0x22007c00b121a 0x1f0a008c0070112)) (q (w 0x1f9c01a8aab02ba 0xc24e8013009a 0x22cc0088877001a 0x3e006800f0026) (w 0x1c00680890105 0x254a007c00f0016 0x22a2008c00f0016 0x16cc0008003000a))) (q (q (w 0xda002c00f08fa 0xc357892b0626 0x302460987ba802b 0x52000c0030002) (w 0x1e94001852d187a 0x156c0aa865b0002 0x111418980db050e 0x127c29685a50b66)) (q (w 0x60078011000a 0x196c00a85e9007d 0x21c400881b30a5a 0x1424f85a50002) (w 0x3c0328003001e 0x1a3c0044001800e 0x1c02180890106 0xe00680010016)))) (w 0x22ca002c00b116e 0x3400280130006 0x10086 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h116 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754804 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3994 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1079 21),(R u37 Z1960 37),(R u120 Z2842 120)⟩,⟨⟨(R Z270 u5 5),Z4081,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1282 u91 91),Z2188,Z3158⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4157,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,Z1527,Z2366,Z3505⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,(R u116 Z2579 116),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2026,(R u57 Z2926 57)⟩,⟨⟨(R Z374 u136 136),Z4101,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u27 Z1352 27),Z2257,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z639 u5 5) u15 15),(R u27 Z1571 27),(R Z2407 u15 15),Z3601⟩,⟨Z924,Z1809,(R u120 (R u116 Z2674 116) 120),Z3871⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4031,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u120 Z2057 120),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3325⟩,⟨(R u79 Z751 79),(R (R Z1630 u64 64) u160 160),(R u79 Z2427 79),Z3644⟩,⟨(R Z983 u91 91),(R u37 Z1880 37),(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1221 120),Z2135,(R u121 Z3039 121)⟩,⟨⟨(R u12 Z471 12),Z4136,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1507,Z2342,Z3413⟩,⟨Z793,(R u37 (R u1 Z1678 1) 37),(R Z2484 u128 128),Z3697⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),Z2796,(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2858⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4085,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u27 Z532 27),Z4161,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1539,(R Z2377 u78 78),Z3521⟩,⟨Z894,Z1765,Z2594,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R u121 Z2930 121)⟩,⟨⟨Z401,(R Z4105 u36 36),Z401,Z401⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2273 u76 76),(R Z3258 u128 128)⟩,⟨(R u79 Z657 79),(R u79 Z1587 79),(R u79 Z2412 79),Z3608⟩,⟨Z932,Z1815,(R u120 (R u116 Z2680 116) 120),Z3900⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,(R u57 Z2074 57),(R u121 Z2976 121)⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1461 21),(R u101 Z2316 101),Z3352⟩,⟨(R u79 Z756 79),Z1643,Z2439,Z3661⟩,⟨Z995,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4068,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1225,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨⟨(R u12 Z475 12),Z4141,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1513,Z2346,Z3445⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),Z2488,Z3745⟩,⟨(R u21 Z1052 21),(R u37 Z1914 37),Z2806,(R Z3959 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u79 Z331 79),Z4089,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1326,Z2220,(R Z3205 u128 128)⟩,⟨(R u12 Z567 12),(R Z1550 u78 78),Z2385,Z3545⟩,⟨Z899,(R Z1788 u36 36),Z2613,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4022 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R u120 Z2047 120),(R u121 Z2934 121)⟩,⟨⟨Z405,(R Z4109 u36 36),Z405,Z405⟩,Z1431,(R u37 Z2278 37),(R Z3262 u128 128)⟩,⟨Z683,(R u79 Z1599 79),Z2416,Z3613⟩,⟨(R u27 Z944 27),(R u116 Z1858 116),(R u120 (R u116 Z2686 116) 120),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1205 u56 56),(R u121 Z2093 121),(R u121 Z2980 121)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,(R u85 Z1481 85),Z2330,Z3375⟩,⟨(R u79 Z775 79),(R Z1655 u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2772,(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4072,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1235,Z2164,(R u57 Z3117 57)⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,Z1517,Z2351,Z3475⟩,⟨(R u79 Z813 79),Z1732,Z2541,Z3750⟩,⟨(R u85 Z1061 85),(R u101 Z1934 101),(R Z2828 u56 56),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z336,Z4093,Z336,Z336⟩,Z1337,Z2251,(R Z3210 u128 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u27 Z1558 27),Z2394,Z3550⟩,⟨Z904,Z1799,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2052,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z414 1),Z4114,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1441 u76 76) u91 91),(R u37 Z2287 37),Z3319⟩,⟨(R Z692 u142 142),Z1614,(R u79 Z2421 79),Z3637⟩,⟨(R u27 Z954 27),(R u37 Z1875 37),(R u116 Z2697 116),Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1216,(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨Z465,Z4132,Z465,Z465⟩,Z1501,Z2336,Z3384⟩,⟨(R u12 Z789 12),Z1659,Z2472,Z3691⟩,⟨(R u116 Z1035 116),(R u37 Z1906 37),(R u120 Z2790 120),(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z183,Z4077,Z183,Z183⟩,(R u57 (R u27 Z1248 27) 57),Z2168,(R u121 Z3137 121)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4151,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1521,Z2355,Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1752,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3755⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),(R u120 Z2838 120),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3995,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1080 21),(R u37 Z1961 37),Z2849⟩,⟨⟨(R Z271 u5 5),Z4082,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3166⟩,⟨⟨(R u12 Z521 12),Z4158,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1530,Z2367,Z3506⟩,⟨(R u85 (R u65 Z873 65) 85),Z1760,(R u116 Z2580 116),Z3811⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R (R Z2034 u36 36) u56 56),(R u57 Z2927 57)⟩,⟨⟨(R Z375 u136 136),Z4102,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u27 Z1353 27),Z2260,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1577 u15 15),(R Z2408 u15 15),Z3602⟩,⟨Z927,Z1811,(R u116 Z2676 116),(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z87,Z4032,Z87,Z87⟩,Z1187,Z2064,(R u121 Z2945 121)⟩,⟨⟨(R Z429 u137 137),Z4119,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1452 21),(R u101 Z2307 101),Z3327⟩,⟨(R u79 Z752 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3645⟩,⟨Z989,(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101),Z3915⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3050 u91 91)⟩,⟨⟨(R u12 Z472 12),Z4138,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1510,Z2343,Z3415⟩,⟨(R u12 Z794 12),(R u101 (R u65 Z1692 65) 101),(R Z2485 u128 128),Z3703⟩,⟨(R u21 Z1048 21),(R u37 Z1911 37),Z2797,(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),(R Z1983 u167 167),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4086,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2217,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z551 79),Z4165,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1541,(R Z2379 u78 78),Z3522⟩,⟨Z896,Z1782,Z2606,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4019,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),Z2044,(R u121 Z2931 121)⟩,⟨⟨Z402,(R Z4106 u36 36),Z402,Z402⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2274 u76 76),(R Z3259 u128 128)⟩,⟨(R u79 Z660 79),Z1588,Z2413,Z3609⟩,⟨Z936,Z1817,(R u116 Z2683 116),Z3901⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,(R u57 Z2076 57),(R u121 Z2977 121)⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1462 21),(R u101 Z2320 101),Z3359⟩,⟨(R u79 Z758 79),Z1644,Z2450,Z3663⟩,⟨Z1001,(R u101 Z1890 101),Z2753,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4069,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1226 120),Z2144,(R u57 Z3106 57)⟩,⟨⟨Z476,Z4142,Z476,Z476⟩,Z1514,Z2347,Z3446⟩,⟨(R Z801 u15 15),Z1712,(R u57 Z2490 57),Z3746⟩,⟨(R u21 Z1057 21),(R Z1931 u166 166),Z2823,(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z333,Z4090,Z333,Z333⟩,Z1331,Z2221,(R Z3206 u128 128)⟩,⟨(R u12 Z570 12),Z1553,Z2387,Z3546⟩,⟨Z901,(R Z1789 u36 36),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),Z2048,(R u121 Z2935 121)⟩,⟨⟨Z406,(R Z4111 u36 36),Z406,Z406⟩,Z1433,(R u37 Z2281 37),Z3263⟩,⟨Z684,Z1606,(R u79 Z2417 79),Z3632⟩,⟨(R u27 Z945 27),Z1866,(R u120 (R u116 Z2690 116) 120),(R Z3906 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1206 u56 56),(R u121 Z2096 121),(R u121 Z2981 121)⟩,⟨⟨(R u12 Z460 12),Z4128,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1487 85),Z2332,Z3376⟩,⟨(R u79 Z776 79),(R Z1656 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R Z2775 u56 56),(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z174,Z4073,Z174,Z174⟩,(R u57 (R u27 Z1239 27) 57),Z2165,(R u57 Z3118 57)⟩,⟨⟨Z495,Z4147,Z495,Z495⟩,Z1518,Z2352,Z3488⟩,⟨Z823,(R Z1734 u36 36),Z2547,Z3752⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R Z2829 u56 56),Z3984⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u85 Z1111 85),Z2009,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z346 79),Z4098,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1338,Z2252,Z3211⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u27 Z1560 27),Z2399,Z3551⟩,⟨Z906,Z1800,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4027,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u120 Z2054 120),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z415 1),Z4115,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1444 u76 76) u91 91),(R u37 Z2290 37),Z3321⟩,⟨(R Z693 u142 142),Z1620,(R u79 Z2424 79),Z3639⟩,⟨(R u27 Z956 27),(R u37 Z1876 37),(R u37 (R u21 Z2710 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1217 120),(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨⟨Z466,Z4133,Z466,Z466⟩,Z1503,Z2339,Z3385⟩,⟨(R u12 Z790 12),(R u37 (R u1 Z1666 1) 37),Z2476,Z3692⟩,⟨Z1036,(R u37 Z1907 37),(R u120 Z2793 120),(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,(R u57 (R u27 Z1251 27) 57),Z2169,(R u121 Z3138 121)⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,Z1524,Z2356,Z3496⟩,⟨(R u21 (R u1 Z847 1) 21),Z1753,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3756⟩,⟨Z1076,(R u101 Z1940 101),(R u120 Z2839 120),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3996,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z2850⟩,⟨⟨(R Z272 u5 5),Z4083,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4159,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1533,Z2369,Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),Z1761,(R u116 Z2583 116),Z3813⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4015,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1132 21),(R (R Z2036 u36 36) u56 56),(R u57 Z2928 57)⟩,⟨⟨(R Z376 u136 136),(R Z4103 u36 36),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u27 Z1355 27),Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1582 79),Z2409,Z3603⟩,⟨Z929,Z1813,(R u120 (R u116 Z2678 116) 120),Z3898⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,Z1188,(R u57 Z2067 57),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1456 21),(R u101 Z2310 101),Z3328⟩,⟨(R u79 Z753 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3649⟩,⟨Z990,(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z3916⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4066,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u120 Z1223 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3052⟩,⟨⟨(R u12 Z473 12),Z4139,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1511,Z2344,Z3417⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1698 65) 101),(R Z2486 u128 128),Z3706⟩,⟨(R u21 Z1049 21),(R u37 Z1912 37),Z2798,(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u120 Z2888 120)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4087,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2218,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u79 Z556 79),Z4166,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1544,Z2382,Z3524⟩,⟨Z897,Z1785,Z2607,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u120 Z2045 120),(R u121 Z2932 121)⟩,⟨⟨Z403,(R Z4107 u36 36),Z403,Z403⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2275 u76 76),(R Z3260 u128 128)⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1589 79),Z2414,Z3610⟩,⟨(R u27 Z941 27),Z1846,(R u120 (R u116 Z2684 116) 120),Z3903⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4038 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1199,(R u57 Z2080 57),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1470 u157 157),Z2325,Z3372⟩,⟨(R u79 Z759 79),Z1653,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2770,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4070,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1228 120),Z2156,(R u57 Z3111 57)⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,Z1515,Z2348,Z3447⟩,⟨(R u79 Z811 79),Z1729,Z2511,Z3747⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2824,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u79 Z334 79),Z4091,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1335,Z2222,(R Z3207 u128 128)⟩,⟨(R u12 Z576 12),(R u27 Z1554 27),Z2388,Z3547⟩,⟨Z902,Z1796,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2050,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z408 1),(R Z4112 u36 36),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1435,(R u37 Z2284 37),Z3317⟩,⟨Z688,Z1608,(R u79 Z2418 79),Z3633⟩,⟨Z946,(R u37 Z1873 37),(R u120 (R u116 Z2691 116) 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,(R u121 Z2100 121),(R u121 Z2982 121)⟩,⟨⟨(R u12 Z462 12),Z4130,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1496,Z2333,Z3380⟩,⟨Z777,(R Z1657 u128 128),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u116 Z1030 116),(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z177,Z4074,Z177,Z177⟩,(R u57 Z1242 57),Z2166,Z3129⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,Z1519,Z2353,Z3491⟩,⟨Z830,(R Z1735 u36 36),Z2548,Z3753⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),(R Z2830 u56 56),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1128,Z2011,(R u57 Z2924 57)⟩,⟨⟨Z369,Z4099,Z369,Z369⟩,Z1339,Z2254,Z3227⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1562,(R Z2404 u15 15),Z3598⟩,⟨Z908,Z1801,(R (R Z2620 u59 59) u179 179),Z3867⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4028,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),Z2055,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1445 u76 76) u91 91),(R u37 Z2291 37),Z3322⟩,⟨(R Z695 u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2425,Z3641⟩,⟨Z959,(R u37 Z1878 37),(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1218 120),Z2117,(R u121 Z3036 121)⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,Z1504,Z2340,Z3390⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),(R Z2482 u128 128),Z3694⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u120 Z2794 120),(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4079 u36 36),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1268 121),Z2170,(R u121 Z3143 121)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4153,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,Z1525,Z2358,Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3757⟩,⟨(R u21 Z1077 21),Z1958,(R u120 Z2840 120),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z2852⟩,⟨⟨Z286,Z4084,Z286,Z286⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u27 Z528 27),Z4160,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1537,Z2372,Z3519⟩,⟨Z883,Z1763,Z2592,Z3814⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),Z2042,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z400,(R Z4104 u36 36),Z400,Z400⟩,(R u27 Z1358 27),(R Z2271 u76 76),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z644 u5 5) u15 15),Z1583,Z2411,Z3604⟩,⟨Z930,Z1814,(R u120 (R u116 Z2679 116) 120),Z3899⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1193,(R u57 Z2070 57),(R u121 Z2975 121)⟩,⟨⟨(R u65 Z437 65),Z4122,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1458 21),(R u101 Z2311 101),Z3351⟩,⟨(R u79 Z755 79),Z1637,Z2437,Z3651⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3917⟩⟩,⟨⟨⟨Z147,(R Z4067 u36 36),Z147,Z147⟩,(R u120 Z1224 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3101 u128 128)⟩,⟨⟨(R u12 Z474 12),Z4140,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1512,Z2345,Z3443⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1703 65) 101),(R Z2487 u128 128),Z3742⟩,⟨(R u21 Z1050 21),(R u37 Z1913 37),Z2804,(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1105 85),(R u101 Z1986 101),(R u120 Z2889 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4088,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1319,Z2219,Z3204⟩,⟨⟨(R u12 Z566 12),Z4167,(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1547 u78 78),Z2383,Z3525⟩,⟨Z898,(R Z1787 u36 36),Z2610,Z3820⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4021,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1143 21),Z2046,(R u121 Z2933 121)⟩,⟨⟨Z404,(R Z4108 u36 36),Z404,Z404⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2276,(R Z3261 u128 128)⟩,⟨Z674,(R u79 Z1595 79),(R u79 Z2415 79),Z3611⟩,⟨Z943,(R u116 Z1847 116),(R u120 (R u116 Z2685 116) 120),Z3904⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1204 u56 56),Z2086,(R u121 Z2979 121)⟩,⟨⟨Z455,Z4126,Z455,Z455⟩,(R u85 Z1475 85),Z2329,Z3373⟩,⟨(R u79 Z772 79),(R Z1654 u128 128),(R (R Z2457 u44 44) u176 176),Z3666⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1894 101),Z2771,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4071,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1229,Z2161,(R u57 Z3112 57)⟩,⟨⟨Z479,Z4145,Z479,Z479⟩,Z1516,Z2349,Z3449⟩,⟨(R u79 Z812 79),Z1730,Z2537,Z3749⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),(R Z2827 u56 56),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u120 Z2901 120)⟩,⟨⟨(R u79 Z335 79),Z4092,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1336,Z2250,(R Z3208 u128 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1557,Z2390,Z3548⟩,⟨Z903,Z1798,(R (R Z2617 u52 52) u179 179),Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4025,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),(R u120 Z2051 120),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z411 1),(R Z4113 u36 36),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1438,(R u37 Z2285 37),Z3318⟩,⟨Z689,Z1609,Z2420,Z3635⟩,⟨(R u27 Z953 27),(R u37 Z1874 37),(R u120 (R u116 Z2692 116) 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4043,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨⟨(R u12 Z463 12),Z4131,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1500,Z2335,Z3382⟩,⟨(R u12 Z788 12),(R Z1658 u128 128),Z2462,Z3690⟩,⟨(R u116 Z1033 116),Z1905,(R Z2777 u56 56),(R (R Z3949 u36 36) u78 78)⟩⟩,⟨⟨⟨Z180,Z4076,Z180,Z180⟩,(R u57 Z1245 57),Z2167,(R u121 Z3132 121)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4149,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1520,Z2354,Z3493⟩,⟨(R u21 (R u1 Z836 1) 21),Z1749,Z2560,Z3754⟩,⟨(R u85 Z1069 85),(R u101 Z1938 101),(R u120 Z2837 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2020,(R u57 Z2925 57)⟩,⟨⟨Z372,Z4100,Z372,Z372⟩,Z1340,Z2255,Z3231⟩,⟨Z625,(R u27 Z1566 27),(R Z2406 u15 15),Z3599⟩,⟨Z920,Z1808,Z2646,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4029,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R u120 Z2056 120),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z420 1),Z4117,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1447,(R Z2299 u173 173),Z3323⟩,⟨(R Z697 u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3642⟩,⟨Z968,(R u37 Z1879 37),(R u37 (R u21 Z2719 21) 37),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1219,Z2124,(R u121 Z3037 121)⟩,⟨⟨(R u12 Z470 12),Z4135,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1506,Z2341,Z3412⟩,⟨Z792,(R u37 (R u1 Z1677 1) 37),Z2483,Z3696⟩,⟨(R u21 Z1045 21),(R u37 Z1909 37),(R u120 Z2795 120),(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z247,(R Z4080 u36 36),Z247,Z247⟩,(R u121 Z1271 121),Z2181,(R u121 Z3144 121)⟩,⟨⟨(R u12 Z516 12),Z4156,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1526,Z2361,Z3501⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3774⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),(R u120 Z2841 120),(R Z3993 u36 36)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
