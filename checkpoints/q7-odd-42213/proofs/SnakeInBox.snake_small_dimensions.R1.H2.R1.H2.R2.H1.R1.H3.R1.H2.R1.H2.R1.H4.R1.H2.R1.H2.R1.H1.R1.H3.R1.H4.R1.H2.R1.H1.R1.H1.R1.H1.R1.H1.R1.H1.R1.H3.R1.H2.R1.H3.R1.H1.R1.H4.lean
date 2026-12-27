import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2696128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 97318121824393) (lf 7583965261) (lf 141304224686305)) (node (node (lf 756683911430455428) (lf 15772418144) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695639569) (lf 68725987057755) (lf 3211569)) (node (lf 87421443301523) (lf 12685107381) (lf 1892455) (lf 3539297)) (node (lf 999886538786652302) (lf 1035941177349128326) (lf 132507192058031) (lf 125353990062096))) (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 1080987069898670224) (lf 3350935)) (node (node (lf 927837191354310790) (lf 16108052592) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030800529) (lf 6510338139) (lf 3178813)) (node (lf 6715326495144419672198) (lf 12819325111) (lf 136905372803303) (lf 3178861)) (node (lf 55528357437477) (lf 1695939) (lf 9445818464107210014928) (lf 125354526933016))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 1540282755446358086) (lf 3424537)) (node (lf 82814444134824463330082835) (lf 11363464594523139899412) (lf 1004422578034032798) (lf 3195211)) (node (lf 118757524684948) (lf 17181409456) (lf 1007723) (lf 3391859)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 2072805) (lf 15302115428))) (node (node (node (lf 2751537159) (lf 16107724912) (lf 2751537159) (lf 2751537159)) (lf 4228243471) (lf 136354476007638) (lf 3227943)) (node (lf 12147925139) (lf 1531963) (lf 141302345441489) (lf 3473751)) (node (lf 12684845205) (lf 125907840311429) (lf 139104396091597) (lf 3408255)) (node (lf 100616656707719) (lf 14966989007) (lf 68727731888189) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 128104984289417) (lf 7583965201) (lf 17249018097)) (node (node (lf 11611021453) (lf 126459138850916) (lf 11611021453) (lf 11611021453)) (lf 132503030849705) (lf 68725987057741) (lf 3391797)) (node (lf 100615985504407) (lf 12685058221) (lf 1612345298024710182) (lf 3375461)) (node (lf 53328528744465) (lf 180325276237892) (lf 1076488969238724782) (lf 16644177936))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 679955) (lf 3514795)) (node (node (lf 82209907429028706310520840) (lf 16913358972) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3959857203) (lf 6376087639) (lf 3309887)) (node (lf 7896026205551489900678) (lf 12819226783) (lf 132506789388457) (lf 3244399)) (node (lf 55528894341157) (lf 1925339) (lf 9445818464106941382832) (lf 131951596797976))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 122610110881991) (lf 3195163)) (node (lf 84672462880915) (lf 34638307680279) (lf 53332689952801) (lf 3342667)) (node (lf 155037179535378) (lf 680003) (lf 68727060930661) (lf 3449251)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 17249018073) (lf 16107421808))) (node (node (node (lf 2751537157) (lf 16913031292) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 1794139) (lf 3424553)) (node (lf 12147925125) (lf 4228341787) (lf 1153045214564942032) (lf 3391835)) (node (lf 120956615032972) (lf 5839118407) (lf 8855504637150434525356) (lf 3539327)) (node (lf 127005875298439) (lf 16040714439) (lf 1711436586065559612) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 11275165736) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 132505178595473) (lf 3162371)) (node (node (lf 918828891648401540) (lf 16644866148) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 16980353243) (lf 3522869)) (node (lf 118209782161559) (lf 16980091053) (lf 130857454854342) (lf 3506533)) (node (lf 303139) (lf 180325276237832) (lf 62129722499121) (lf 10939990040))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 186923151409220) (lf 3490065)) (node (lf 936828446616682632) (lf 1482805) (lf 123710025195679) (lf 3342663)) (node (lf 18143619768329) (lf 12819341489) (lf 1080992019110461608) (lf 3375473)) (node (lf 99517413531813) (lf 6241787981) (lf 1007667) (lf 1335454))) (node (node (node (lf 13355835527) (lf 15301640259) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 999917878962077846) (lf 3244321)) (node (lf 3556941843) (lf 1396146124410372118) (lf 1585320401457348640) (lf 3391829)) (node (lf 14698143899) (lf 1613893) (lf 68727060930605) (lf 3391869)) (node (lf 56628540203047) (lf 7449747535) (lf 1024123) (lf 11275624488))) (node (node (node (lf 2751668233) (lf 14362173526) (lf 2751668233) (lf 2751668233)) (lf 16040452263) (lf 6376087579) (lf 3162411)) (node (lf 47830433718291) (lf 12685107355) (lf 106993846205060452603936802) (lf 3277151)) (node (lf 87421577519247) (lf 6912794631) (lf 62129856897103) (lf 10939924496)) (node (lf 1384489) (lf 16040714383) (lf 8255168575) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 876591) (lf 132506252353681) (lf 3252619)) (node (node (lf 113810124972175) (lf 131956831289446) (lf 113810124972175) (lf 113810124972175)) (lf 16174686381) (lf 16980353229) (lf 3473719)) (node (lf 100615985488007) (lf 1564735) (lf 130857387475110) (lf 3424615)) (node (lf 1351843) (lf 1695949) (lf 1657386792661942320) (lf 10201096216))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 186923151294484) (lf 3211543)) (node (lf 1204243) (lf 33538661720085) (lf 122610245099679) (lf 3457353)) (node (lf 1261025489527668744) (lf 140750240579760) (lf 1925227) (lf 3482023)) (node (lf 125905424130181) (lf 7315628109) (lf 1666398938913718322) (lf 1294403))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 136904298930391) (lf 3178789)) (node (lf 3556941829) (lf 12752183462) (lf 141302345490653) (lf 3539285)) (node (lf 102815008776339) (lf 565253) (lf 110016824881924623630434348) (lf 3506557)) (node (lf 88859811120685952352403462) (lf 7449862223) (lf 1007675) (lf 12215148598))) (node (node (node (lf 84122371432581) (lf 138552827412566) (lf 84122371432581) (lf 84122371432581)) (lf 8781505959783715618958) (lf 14967070875) (lf 3309867)) (node (lf 47832446984211) (lf 68723570860085) (lf 1603340847750594596) (lf 3440993)) (node (lf 122606218076303) (lf 127008023109831) (lf 7449927759) (lf 9664225296)) (node (lf 1333088032240467976) (lf 7583965263) (lf 210014908956734) (lf 2031651))))) (node (node (node (node (node (lf 548869) (lf 100066832859176) (lf 548869) (lf 548869)) (lf 128104447402121) (lf 62128917192781) (lf 17249050865)) (node (node (lf 756688309476966532) (lf 131956428636256) (lf 756688309476966532) (lf 756688309476966532)) (lf 11215841098488869093392) (lf 8389369947) (lf 3309873)) (node (lf 100615582834835) (lf 1548475) (lf 61029808365607) (lf 3228003)) (node (lf 999903581552459926) (lf 5436399685) (lf 131407143362735) (lf 126453501706256))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 1080987069898653840) (lf 3416479)) (node (node (lf 1187857) (lf 2031723) (lf 1187857) (lf 1187857)) (lf 16174686353) (lf 53332690001999) (lf 3309885)) (node (lf 7895918115861830975622) (lf 12819325087) (lf 132506789404841) (lf 3309933)) (node (lf 29139809902597) (lf 1794255) (lf 9445818464107210014896) (lf 126454038577176))) (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1540282755446358038) (lf 3473689)) (node (lf 10134659219) (lf 1387141674136010772) (lf 1843297) (lf 3244363)) (node (lf 118757524684936) (lf 1597507) (lf 1941739) (lf 3506547)) (node (lf 1368103) (lf 15906611405) (lf 2072757) (lf 15436333158))) (node (node (node (lf 1140924421) (lf 2031683) (lf 1140924421) (lf 1140924421)) (lf 7449600047) (lf 123159866687640) (lf 3309863)) (node (lf 10268876933) (lf 4228358203) (lf 9445746397716005191888) (lf 3490135)) (node (lf 12684845197) (lf 112163408068740) (lf 139104396091565) (lf 3441023)) (node (lf 127005875314855) (lf 16040730831) (lf 68726792364093) (lf 15033172003)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 792726454291169416) (lf 62128917192721) (lf 17249018081)) (node (node (lf 13758505101) (lf 15301697636) (lf 13758505101) (lf 13758505101)) (lf 11879702673) (lf 8389369933) (lf 3424565)) (node (lf 118208171548823) (lf 1548469) (lf 1612349146650951718) (lf 3391845)) (node (lf 158331889188880) (lf 1477224662940811272) (lf 1974385) (lf 138548129792016))) (node (node (node (lf 10000343173) (lf 15772057652) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 6107619411) (lf 3547567)) (node (node (lf 97316511015053) (lf 16644964464) (lf 97316511015053) (lf 97316511015053)) (lf 3557187603) (lf 6376054863) (lf 3350935)) (node (lf 1253401) (lf 105015911309471) (lf 136904835899561) (lf 3285391)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 16644243480))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 119311441649815) (lf 3293467)) (node (lf 1220629) (lf 34638307581975) (lf 53332555735073) (lf 3359055)) (node (lf 155037179789339) (lf 811075) (lf 62129722662989) (lf 3187075)) (node (lf 30239321546759) (lf 1695823) (lf 16712016089) (lf 2031774))) (node (node (node (lf 22541666230281) (lf 123159664394326) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 6376104027) (lf 3457321)) (node (lf 810731505810817156) (lf 8254906427) (lf 1153045214564909264) (lf 3440987)) (node (lf 120958896783508) (lf 6912860231) (lf 9298226494919463764140) (lf 83572547584016)) (node (lf 6715398561535624495238) (lf 13893165199) (lf 14020088513050138345532) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 15771959336) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 132506252353741) (lf 3187075)) (node (node (lf 1216014783430647814) (lf 138553766936676) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 97318390276241) (lf 139103322218701) (lf 3359031)) (node (lf 100615985488019) (lf 2072765) (lf 130857454854310) (lf 3539301)) (node (lf 319523) (lf 180325276221448) (lf 1657386792662171728) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 186923151409172) (lf 3358995)) (node (lf 936845489248256140) (lf 33538661834789) (lf 123710025162959) (lf 3375433)) (node (lf 1261025489527685140) (lf 17248542897) (lf 1117020816129425576) (lf 3408241)) (node (lf 125905692598437) (lf 7315529805) (lf 811091) (lf 11275583528))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 122060287959190) (lf 3277089)) (node (lf 29138736029701) (lf 1396149973036613654) (lf 1585320401457250336) (lf 3424597)) (node (lf 12550627475) (lf 630853) (lf 68726792429645) (lf 3416479)) (node (lf 56628540137479) (lf 6375989319) (lf 8389615707) (lf 12080021539))) (node (node (node (lf 84122371432583) (lf 15772336214) (lf 84122371432583) (lf 84122371432583)) (lf 12819226767) (lf 104576584825608357357961242) (lf 3195179)) (node (lf 30238247673863) (lf 12819325083) (lf 1876069) (lf 3318163)) (node (lf 105014032031895) (lf 56630687948871) (lf 62129856897071) (lf 92368640737296)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 7449862207) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 1080987069898670284) (lf 3260675)) (node (node (lf 96217938911367) (lf 16644882534) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 1135030266232520908) (lf 3506487)) (node (lf 118208171532423) (lf 4228341815) (lf 132506789404901) (lf 3457383)) (node (lf 1368227) (lf 1679555) (lf 1657386792527724592) (lf 13087473688))) (node (node (node (lf 1543577607) (lf 125356540198966) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 1761367) (lf 3277079)) (node (lf 1543675923) (lf 1387141674136125476) (lf 122609976598687) (lf 3490121)) (node (lf 119307280507029) (lf 17181425852) (lf 893035) (lf 3506545)) (node (lf 99517413499013) (lf 14832771277) (lf 2072825) (lf 1597598))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 123709622509721) (lf 3227941)) (node (lf 10182836929063844724740) (lf 12752183446) (lf 123710025179345) (lf 3359063)) (node (lf 120409073901723) (lf 6778560517) (lf 110016824868412175078228012) (lf 3539325)) (node (lf 100617059377319) (lf 7449731087) (lf 2072701) (lf 1597475))) (node (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 122060556427418) (lf 3326251)) (node (lf 47832446984199) (lf 68723570810925) (lf 1603336999258325028) (lf 3473761)) (node (lf 105014031999119) (lf 118211393151111) (lf 7449927727) (lf 13087408144)) (node (lf 1333091880732508168) (lf 5436465169) (lf 210014103650366) (lf 2031779))))) (node (node (node (node (node (lf 155655) (lf 11274838056) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 7584096337) (lf 17249050849)) (node (node (lf 1155085) (lf 16644833376) (lf 1155085) (lf 1155085)) (lf 11216124826914795126800) (lf 6510321741) (lf 3326257)) (node (lf 118207768879251) (lf 16980091067) (lf 1612349146651181126) (lf 3309923)) (node (lf 999903581552459918) (lf 4765294601) (lf 1080995317913796782) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 712787) (lf 3449251)) (node (node (lf 26939175854089) (lf 2031851) (lf 26939175854089) (lf 26939175854089)) (lf 8855234388183685070992) (lf 6510338135) (lf 3211583)) (node (lf 7896026205551489900690) (lf 12819292335) (lf 136904835915945) (lf 3342701)) (node (lf 55528894308389) (lf 1925327) (lf 8892402629997261095088) (lf 10201423896))) (node (node (node (lf 9597689991) (lf 16644489270) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 1540278906820018198) (lf 3490073)) (node (lf 10403094675) (lf 103366241058964) (lf 53332690051153) (lf 3260747)) (node (lf 118757524668552) (lf 565315) (lf 1958123) (lf 3539315)) (node (lf 30239724216359) (lf 14832738445) (lf 1876149) (lf 1294443))) (node (node (node (lf 22541666164741) (lf 2031811) (lf 22541666164741) (lf 22541666164741)) (lf 91277957943850287122137102) (lf 136354006220952) (lf 3375401)) (node (lf 12147957909) (lf 4094124083) (lf 1013431976714764496) (lf 3539287)) (node (lf 14832607381) (lf 125357547602052) (lf 132507057627309) (lf 3473791)) (node (lf 127004935774343) (lf 14027448463) (lf 1711436586065690716) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 1044931881915957412) (lf 132506252353743) (lf 17248952545)) (node (node (lf 13758472325) (lf 15772450916) (lf 13758472325) (lf 13758472325)) (lf 16174686383) (lf 139103322218715) (lf 3473717)) (node (lf 100615582834823) (lf 16980091061) (lf 128108608413863) (lf 3424613)) (node (lf 158336117121040) (lf 1477224662940811272) (lf 62129856946257) (lf 10604445720))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 5839151123) (lf 3383707)) (node (node (lf 97316511015049) (lf 138554572243056) (lf 97316511015049) (lf 97316511015049)) (lf 3959873587) (lf 12913153249393756520526) (lf 3211591)) (node (lf 18143619768341) (lf 105015642808479) (lf 136905372803241) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 122609976533143) (lf 3326235)) (node (lf 29138736029715) (lf 1396149973036711974) (lf 1585320401457348688) (lf 3457359)) (node (lf 10671579283) (lf 1614019) (lf 62129722662957) (lf 3219847)) (node (lf 56628540153895) (lf 5436465223) (lf 141303956185305) (lf 16912728188))) (node (node (node (lf 1677860873) (lf 125358687682646) (lf 1677860873) (lf 1677860873)) (lf 12819226791) (lf 6241869907) (lf 3506473)) (node (lf 1237015) (lf 94905178124558541550665754) (lf 1153045214430691536) (lf 3490139)) (node (lf 120958896783500) (lf 6912925767) (lf 1957999) (lf 10604380176)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 1711436585126035516) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 131952670539816) (lf 1597575) (lf 1597575)) (lf 1044931881915941000) (lf 123709085556881) (lf 3195139)) (node (node (lf 87420906365063) (lf 15435915366) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833321) (lf 15101305037) (lf 3408183)) (node (lf 118208171532435) (lf 12685058221) (lf 1071984270166769830) (lf 3359079)) (node (lf 417827) (lf 745551) (lf 1657386792662171696) (lf 98966247473176))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 186922480205844) (lf 3178773)) (node (lf 936845489248256136) (lf 33538661834773) (lf 123710025162911) (lf 3408201)) (node (lf 1261021641035644936) (lf 17248526513) (lf 1117024664621465768) (lf 3441009)) (node (lf 99517145063557) (lf 6241755205) (lf 811059) (lf 12080889908))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 118761685827734) (lf 3293473)) (node (lf 1677893637) (lf 11437260579116744491030) (lf 1585320401323032608) (lf 3473749)) (node (lf 14698111123) (lf 6778626117) (lf 68726792429613) (lf 3441021)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 8389615675) (lf 12080930868))) (node (node (node (lf 92918464454791) (lf 131955757547606) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 14967087323) (lf 3244331)) (node (lf 47830433718279) (lf 104466222637210) (lf 59930162520101) (lf 3375457)) (node (lf 122606218076311) (lf 56630687883271) (lf 7584211023) (lf 98965710602256)) (node (lf 10920688686960707141640) (lf 1712209) (lf 210014909087838) (lf 16107044899)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 1008921229322190992) (lf 3293443)) (node (node (lf 113810124955783) (lf 138553901154406) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 1826911) (lf 3522871)) (node (lf 118209782210711) (lf 4228309039) (lf 136904835916005) (lf 3506535)) (node (lf 1351717) (lf 1794253) (lf 141303419347177) (lf 117657945423896))) (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 52232641470535) (lf 3375385)) (node (lf 1812111379) (lf 1387141674136125460) (lf 1008928926708973774) (lf 3539273)) (node (lf 119307280490633) (lf 140750240579760) (lf 909419) (lf 3539313)) (node (lf 125906229436549) (lf 15906513101) (lf 2040037) (lf 14362591318))) (node (node (node (lf 22541666164743) (lf 1925315) (lf 22541666164743) (lf 22541666164743)) (lf 3154436111) (lf 136903762043033) (lf 3309861)) (node (lf 10268876947) (lf 12282282134) (lf 141302345490649) (lf 3408215)) (node (lf 981886983952621714) (lf 6778626117) (lf 132507057823949) (lf 3359103)) (node (lf 96218610196615) (lf 100949364644900102929432590) (lf 68727732019293) (lf 1335363))) (node (node (node (lf 92919001325701) (lf 126458870415456) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688745) (lf 1810525) (lf 3457327)) (node (lf 10256632912558071889926) (lf 1423171021246464044) (lf 1603340847750348836) (lf 3490145)) (node (lf 122608365592719) (lf 127008023044231) (lf 110620845065368920025317422) (lf 117657408552976)) (node (lf 1333091880732491784) (lf 62128917192783) (lf 1720442135247568958) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 6510223377) (lf 141303956250849)) (node (node (lf 9731940485) (lf 138553498501216) (lf 9731940485) (lf 9731940485)) (lf 11879702697) (lf 8389402717) (lf 3375413)) (node (lf 87421443301511) (lf 16980091067) (lf 1612349146651181094) (lf 3342691)) (node (lf 999903581552427150) (lf 5436383241) (lf 1080995317913600174) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 745555) (lf 3482023)) (node (node (lf 26940249612297) (lf 16912449643) (lf 26940249612297) (lf 26940249612297)) (lf 3691421747) (lf 6510338127) (lf 3277119)) (node (lf 7896026202252887867526) (lf 12819292319) (lf 136905372803301) (lf 3211631)) (node (lf 55528088969221) (lf 1794243) (lf 9445818464107209818288) (lf 15771828248))) (node (node (node (lf 10134560903) (lf 138550679928886) (lf 10134560903) (lf 10134560903)) (lf 11611185293) (lf 1540282755446259734) (lf 3522841)) (node (lf 10403111059) (lf 1499191) (lf 53332690051105) (lf 3293515)) (node (lf 155035032051730) (lf 581699) (lf 1941613) (lf 3252619)) (node (lf 25841275035655) (lf 15906480269) (lf 17249018089) (lf 1925278))) (node (node (node (lf 1677795333) (lf 16912449603) (lf 1677795333) (lf 1677795333)) (lf 11879702695) (lf 136354476007576) (lf 3408169)) (node (lf 99516071190661) (lf 8254890043) (lf 1153045214564942040) (lf 3359067)) (node (lf 103364428988556) (lf 1630279) (lf 9298240007368016167084) (lf 3506559)) (node (lf 127005875364007) (lf 14966972615) (lf 1711436586065690684) (lf 15301640227)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 123709085573265) (lf 1157563659344281824)) (node (node (lf 13758734477) (lf 131956697071716) (lf 13758734477) (lf 13758734477)) (lf 132503030849681) (lf 15101305051) (lf 3506485)) (node (lf 118207768879239) (lf 1548461) (lf 131407143297191) (lf 3457381)) (node (lf 1335331) (lf 180324605132808) (lf 62129856946225) (lf 10200834072))) (node (node (node (lf 10000375941) (lf 16644472884) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 6241804309) (lf 3211535)) (node (node (lf 792713258540826760) (lf 16913465468) (lf 792713258540826760) (lf 792713258540826760)) (lf 3691405331) (lf 123710025195735) (lf 3227975)) (node (lf 13745439023113) (lf 860289795624386718) (lf 1117024664621465828) (lf 3342703)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 1007699) (lf 1294371))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 122060287959238) (lf 3211553)) (node (lf 1677893651) (lf 1396149973036711958) (lf 12986944728738600452128) (lf 3375445)) (node (lf 12550660251) (lf 1630403) (lf 68727060930637) (lf 3375485)) (node (lf 56627600613383) (lf 6376005711) (lf 140754200363224) (lf 11274616867))) (node (node (node (lf 2751602697) (lf 126458199326806) (lf 2751602697) (lf 2751602697)) (lf 11745419407) (lf 6376087635) (lf 3522857)) (node (lf 30238247673875) (lf 12819341499) (lf 6913040483) (lf 3211615)) (node (lf 120958896734348) (lf 5839052807) (lf 7584211047) (lf 9663963152)) (node (lf 8486322024707295297670) (lf 14966972559) (lf 1153060608667254972) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 16644374568) (lf 1335443) (lf 1335443)) (lf 483375) (lf 132505178579089) (lf 3227907)) (node (node (lf 96217938927759) (lf 15772467302) (lf 96217938927759) (lf 96217938927759)) (lf 11879686289) (lf 16980386013) (lf 3424567)) (node (lf 118209782145171) (lf 16980091053) (lf 127558852591782) (lf 3408231)) (node (lf 811043) (lf 12175328519692063703106) (lf 13577312605488510795824) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 117659958689846) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 1531274456344330260) (lf 3227925)) (node (lf 936845489248239752) (lf 29140480991253) (lf 123710025097375) (lf 3424585)) (node (lf 1261025489527685128) (lf 12752224432) (lf 1117024664621449384) (lf 3457393)) (node (lf 125906229469349) (lf 7315497029) (lf 679987) (lf 12215107638))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 122060220711062) (lf 3326241)) (node (lf 3556974613) (lf 104465886920854) (lf 123710025212121) (lf 3490133)) (node (lf 14698373275) (lf 827461) (lf 110016382146554406048989228) (lf 3473789)) (node (lf 88859811084653856798556166) (lf 5302181903) (lf 1007707) (lf 12214255651))) (node (node (node (lf 92919001325703) (lf 16644751446) (lf 92919001325703) (lf 92919001325703)) (lf 16040452239) (lf 14832853147) (lf 3260715)) (node (lf 47832447000599) (lf 1548349) (lf 1603340847750594628) (lf 3408225)) (node (lf 105014032031887) (lf 98531217821735768159698950) (lf 7584210991) (lf 100065222246416)) (node (lf 1333091880732508196) (lf 6510223439) (lf 210014909087806) (lf 16107462768)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 1080978823360118928) (lf 3326211)) (node (node (lf 927837190414786694) (lf 16107044971) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686377) (lf 53332690034775) (lf 3391803)) (node (lf 118209782145159) (lf 1432179320012849198) (lf 128108608659625) (lf 3539303)) (node (lf 29140078370853) (lf 1925325) (lf 141303419347153) (lf 123155503644696))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 52232641372183) (lf 3408153)) (node (lf 1812127763) (lf 1387137825643986964) (lf 1008928926708908190) (lf 3162443)) (node (lf 84122707067016) (lf 17181425840) (lf 876643) (lf 3359091)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 2039989) (lf 15033679968))) (node (node (node (lf 1677795335) (lf 16107044931) (lf 1677795335) (lf 1677795335)) (lf 7449468967) (lf 136904298930329) (lf 3211559)) (node (lf 99516071190675) (lf 104465886920854) (lf 141302345474265) (lf 3424599)) (node (lf 10403094669) (lf 6778560517) (lf 132507057823917) (lf 3383707)) (node (lf 127005338443943) (lf 14027448519) (lf 68727732019261) (lf 14362001443))) (node (node (node (lf 92919001391241) (lf 15033262176) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672361) (lf 6510321755) (lf 3178801)) (node (lf 10256777027746147745798) (lf 1423205656064114732) (lf 1062977070777794724) (lf 3514795)) (node (lf 855771350710796430) (lf 963883583311200390) (lf 132507192058063) (lf 123154966773776)) (node (lf 97318121824421) (lf 6510223437) (lf 17249050873) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a458c36d0881 0x1be2459c0f901f6 0x190632088b58e92 0x121c09988b789a2) (w 0xc5416248b981ae 0xb1245dc0e90376 0x17e245ec0e9036a 0x109422148bf8ba2)) (q (w 0x17942d784309183 0x189c3aa86d51187 0x13f4386870f0c4a 0x17e2462c54906ae) (w 0x1d4c38548c78b5e 0xaf2465c7331193 0x233e15388cd81ae 0x1acc468c75f0db5))) (q (q (w 0x23563af869291a7 0x4cc16788d78c7a 0x236e06b88d9854e 0x1bdc46ec7530ea1) (w 0x1344470c5e511bf 0x174032800691c7 0xc740e282cc91cb 0x196433a81ad0436)) (q (w 0x184430b86130c32 0x80419b48e7800e 0x9de13b809e91d3 0x17da475c0f70265) (w 0xbc40ae48ed8ade 0x18f2178c16902de 0x16c416748ef91a2 0x18a43b1869b0bf2)))) (q (q (q (w 0x23c636f86e30c4a 0x23ce25b84b10755 0xb3a47ac5b70885 0x109421948f7854e) (w 0x23ee3af875c91f3 0x3840b348fd8e9e 0x41c00d48ff829a 0x237439949018202)) (q (w 0x24162c985e51207 0x22ba483c5ad0bf9 0x242e2df89098b86 0x24362ff860b110d) (w 0x243e19183290459 0x1b3a488c4ef0a09 0x245636d89138ebe 0x1b02483c9070a09))) (q (q (w 0xe5c31789178e9a 0x600180010126 0x1d74001c75f0de9 0x10d2317c4d30127) (w 0x1cfc2dc4919922a 0x1d24345491b8c5a 0x247e37a84d2923b 0x248638d87390dc1)) (q (w 0x1b42491c5b309f5 0x249e37b89258ea6 0x1104001c0030db5 0x1bf637f86fc9253) (w 0x24ae3118689057d 0xafa496c5d10be9 0x1d24369401f803e 0x18a434782be925f))))) (q (q (q (q (w 0x12d422949318dae 0x24d62d785f49267 0x1d2c35049378882 0x188c37b84d49273) (w 0x17442fb493b8da2 0x19263a68648927b 0x8b207ec63901f9 0x974166493f8522)) (q (w 0xa7c1a0425d84c2 0x250634982cc84c3 0x1cc24a1c2a7057d 0x251e38a89458ebe) (w 0x16fc4a4c5bb1061 0x253614f85a29297 0x1b1a4a7c7530e65 0x86c1cb86790de6))) (q (q (w 0x170c2dd882e92a3 0xf5c1ed893692a7 0xf6e0d882c487af 0x19ee10d86210cf5) (w 0x24de19381e105ad 0x8b24aac56f0bf5 0x1d4c3444957847a 0x1fec432801a92b3)) (q (w 0x12642b085ee90cb 0x1b5c37f868e92b7 0x24c6498843492bb 0x1c3c4afc7390da9) (w 0x258e27d843512c3 0x10e24b2c1db05ad 0x1bfc36b493b9276 0x25a624387ac92cf)))) (q (q (q (w 0x11424b5c5470bdd 0x1d7c38a496d896a 0x17e24b8c70912df 0x37400d49738bae) (w 0x25de2db843492eb 0x1d7233cc6790435 0x25e62cc8945928a 0x25142fb497b8bf6)) (q (w 0x5560aa847a92fb 0x1eee3d887bb0035 0x25fe085810f020a 0x1f8442589010f79) (w 0xb743ec490192fe 0xc4c1a049818336 0x247648e87549307 0x17a24c2c7490ea9))) (q (q (w 0x38c4ba4987923a 0x26262e885e892eb 0x166a4c5c05b0289 0x99c19b498d8e66) (w 0x25d40a0498f84da 0x264e3a986669323 0x265e0fb89958d12 0x12f24ccc0e30289)) (q (w 0x5fc1f3899b88f2 0x1294220499d830e 0x268631686db133f 0x15f41cb89170e4d) (w 0x26963a486de9347 0x26a622089a78ec6 0x1be44d5c7490d6d 0x26be2698391135b)))))) (q (q (q (q (q (w 0x1a5e3b187490d2d 0x1daa4d8c5f9059a 0x1d1c30b49b380de 0x26de0038675136b) (w 0x26e639a87490cd1 0x1b0a4ddc59b03ee 0x26d61cb8007136a 0x13324dec6090f51)) (q (w 0x26fe24488e191c2 0x13544e0c8df0bd1 0x271615382ba9387 0x10c44d0c9a10d9d) (w 0x1eb43d0848706ae 0x271e21285bb0b7a 0x272636887530d69 0x11ea4e3c367138d))) (q (q (w 0x18b44a049cb8922 0x272a4e6c6b31283 0x16d416649cb82a2 0x274615382cc939f) (w 0xc1e18383170459 0x1aca4e9c1a509f5 0x188430f49d591aa 0x18862d984f68c3f)) (q (w 0x188c368870b0862 0xe242a486b513af 0x1e8430483570f52 0x1eb424383670b7a) (w 0x276420289bc93b3 0x1d9c37e84cc937b 0x276e193878c93b3 0x1d3a4dec5ff1379)))) (q (q (q (w 0x16342fa49dd91a2 0x1d3c3b184cd0bca 0x1b7c31686250dea 0x1b8a4efc4410db6) (w 0x278e34d89e18dfe 0x7da4f2c1130f19 0x17442f249e7834a 0x27ae0d284fc93d3)) (q (w 0x27a4f6c40509a5 0xc6419f8187053a 0x112c224878d059a 0x78c0ef85cf0f2e) (w 0x10c42d989d30f26 0x189434986d30e1a 0x70c3a787550c5a 0xde44de850d00ae))) (q (q (w 0x121c4e3879d06ae 0x16fc3ca85bd0f42 0xcea224c5bb0f5a 0x7ac11689c78642) (w 0x168c133829f0532 0xbdc2a385490f52 0x1e9c0cd85e90bca 0x16dc369843093df)) (q (w 0x27bc3aa84490c4a 0x26f4287850d00ae 0x1e8424383570ba2 0x11262dd87ad0b7a) (w 0xcf2494c92909a1 0x152442149bd85ee 0x109422049ef9076 0x27ce20284d493e3))))) (q (q (q (q (w 0x16824fac9c109a1 0x16842b585a90486 0x27e64f182d093ef 0x27ee07b82a7088e) (w 0x19b44fec6ff0d75 0x191e315864693ff 0x243a500c0710721 0x280e1a0833f061e)) (q (w 0x243c502c3030675 0x280c503c291045a 0x282e202859a9413 0x10e2506c40b09a5) (w 0x25344f74a0f86ae 0x20ac50387b4929b 0x15242d1882c9423 0x280c3da4a138a8e))) (q (q (w 0x20ac0ef819b1422 0xd5c2184a118b7e 0x285e1fa84d4942b 0x10e450cc92f0ea9) (w 0x16bc2194a1b8bca 0x1d5436b8a1d8bd2 0x1a2c34786250c52 0x2886507883a943f)) (q (w 0x184c32c83570359 0xb4407980070c22 0xbec0c880271442 0x16dc21482bd057e) (w 0x1b4c21c8433068a 0x18b431286930d16 0x288e06b874f0eaa 0x289624380d7141d)))) (q (q (q (w 0x28263e0888d1411 0x289e30c8617000d 0x86c2dc86750692 0x3cc0c884f50356) (w 0xb4415f831d01de 0x1a4c39f868f059a 0x1b3c36b862d0c52 0x66c1538a09144a)) (q (w 0xbe417d80d703be 0x288c2f2853b0bd2 0x121c0e181f103c6 0x17942a3894d0ba2) (w 0x14340e185d11446 0x78c0f884870a1e 0x10ca27aca110b7a 0x1d542db86250da6))) (q (q (w 0x253650f85e9057a 0x282621c89c90715 0x694508c5bd10d9 0x10944d084329447) (w 0x289623185ce9343 0x28ae2868a298986 0xce24c9c9930da1 0x1682516c26d04ce)) (q (w 0x16dc219441d883a 0x28be34486d1057e 0x1c4518c1c303f1 0x121c51786230cce) (w 0x4e2519c44901ae 0xc9c3e048b7916e 0x173c2de844b05b6 0x28d451681ea946b))))))) (q (q (q (q (q (q (w 0xbdc5158a33034a 0x143402b819b129a 0x112406b84f5090e 0xfd42d04a2b8ba2) (w 0x151c2a488150712 0x189435a87550bca 0x10e436886d30c46 0x28b62de880d06ae)) (q (w 0x28b2519c5bd1019 0xd9c06b85d11456 0x13d4243850f0a1a 0xef42b54a2b8892) (w 0x60a2b5c5a30b52 0x9ec0fd4a2d829e 0x1d4433685e51426 0x1ad435d86230c52))) (q (q (w 0x1c42e88357071e 0x16fc2de8801104a 0x143c28681c306ce 0x28ac22484f5090e) (w 0x284e25287bc89eb 0x2092515c071071d 0x19ec3974a3586ae 0x28e61ab883a946f)) (q (w 0x203251dc3b70bc9 0x28f651c81e306ae 0x19ba334c8b50cd1 0x22d60fd866f8c56) (w 0x8b234ec62b0d39 0x13dc4124a3f83be 0x1b4c386843901ae 0x29062f287550c4a)))) (q (q (q (w 0x1524521c6091059 0x274c40a4a45904a 0x2032523c5490c12 0x1ad43878a471456) (w 0x1b4436a86230c4e 0x290452280d70872 0x17441b385b30b7a 0x152440a462783c6)) (q (w 0x16f4515880d0c12 0x189435a87550bca 0x10c436886d30c46 0x78c2e883670c4e) (w 0xcdc18c85f68c4f 0x19b40fd827b0b1e 0x1aec31686290eba 0x1c420283910d66))) (q (q (w 0xd5c447458f8ba2 0x10141c8458f8b1e 0x223c523c0711483 0x10cc2db82bf034a) (w 0x189435a868b0da6 0x17943a887550c46 0x253417b86090b1e 0x70c51a8a3d01ae)) (q (w 0x189c2de84870ba2 0x163e2438367058e 0x250a313c14f02d9 0x18ac348468b81ae) (w 0x1a4636c868b0c57 0x27bc31287550bc9 0x250e51086090da6 0x28861a4834b0b71))))) (q (q (q (q (w 0x223c01384051411 0x288400380210356 0x86c33a86190c2e 0x3cc077853b0322) (w 0xb442f2868b063a 0x1cfc3aa868f059a 0x18b431286290d26 0xa9c36786d30dae)) (q (w 0x17444a682f905f6 0xcda312c48701ae 0xc643c086d3853a 0x1a5409c82cd0312) (w 0x129c4d8473f8c7e 0x1afc10d8397063a 0x4c426a4a098ce2 0x1a5437b873f05a2))) (q (q (w 0x19640d68a2f0c46 0x7ac0f88a090c26 0x222c4478405131e 0xd641ab83530fce) (w 0x10e42198345084e 0x66c1b386090c4a 0xbdc0e182a700ae 0x17444a682f905f6)) (q (w 0x86a312c48701ae 0x18944a1473f936e 0x189624385d101ae 0x101431186b50711) (w 0x18242f2882d0ea2 0x16f43128a45146a 0x121c2e883670b1e 0x179227ac4f50892)))) (q (q (q (w 0x26b426a458f8a8e 0x16c450f82bc8c4b 0x26de2028388931f 0x10ca33ac6750435) (w 0x1792510c5e51432 0x1b3c3a784330b5e 0x28f62d684f6945f 0x8b2524c6c3072d)) (q (w 0x16fc27a43018602 0x179446e86b489eb 0x10142a483570712 0xc0618a83009497) (w 0x1d4421885af0bd1 0x1cda526c6230da2 0x293e37d87378e72 0x18fa528c3570711))) (q (q (w 0x1ad2529c6890ea6 0x25dc15f4a559192 0x296634486d114af 0x4e431f8a5b8c46) (w 0x297e464866694bb 0xafa52dca5b0d69 0x1ce435c4a6181ae 0x10d2532c64314c7)) (q (w 0x1b4421c4a679392 0x1b43b94a698c46 0x190426a4a6b80e2 0x249431f4a6d8272) (w 0x29c6242843094df 0x18463098611000d 0x2972309c07103f1 0x224c06b8357034a)))))) (q (q (q (q (q (w 0x297603885bd1296 0x1f343c582a31405 0x1824454819b0312 0x15ac126834094e7) (w 0x297440c829f0b46 0x182445485bd14e6 0x2976456850f0a1a 0x121417f89391411)) (q (w 0x10e40d485af084e 0x1b4452c88cf086a 0x2734311831b0d12 0xa9c1ab8a510d6a) (w 0x16f44a5889301ae 0x229c0e18367108e 0x297420288670ffa 0x252c0d288928c47))) (q (q (w 0xc9c19b49398b7a 0x19b449c81f8939b 0x1c452086bb0c52 0x297431181e31032) (w 0x70c1b384f50b76 0x234434344498892 0x188e39c866a89eb 0x1c409c46298c86)) (q (w 0x282647784448cd7 0x23ae21280f711d6 0x267a52ec2f7066d 0x27e42224a73884a) (w 0x29de06b89a094eb 0x18ac5304a79890e 0x10cc537813294f7 0x6440ca8a6094fb)))) (q (q (q (w 0x2a06079813694ff 0x186430b88e5000e 0x2396352831e8c33 0xdfa494c4a51251) (w 0x294c15f4a83869e 0x2a1e15382d0950b 0xcda544c5b70889 0x1c409b4a8b8616)) (q (w 0x2a3e07682da951b 0x7e2548c0d30271 0xc6419b4a93834a 0x1a4c1684a9585ee) (w 0x224059462d8c5a 0x111c00184d2952f 0x2a6e53281369533 0x24a254ec4a51011))) (q (q (w 0x106a494c4810856 0x2a7e05780b50116 0x22b2550c6091159 0x13f420285470b42) (w 0x1d7c35987090712 0x24e41ab8a730db6 0x16f443c88191126 0x262a551c5c90b76)) (q (w 0x29645498aa58196 0x1ad437f87530cda 0x29661ab83890d76 0x2a9e37f871109f9) (w 0x66c22e81111321 0x2aa62248057069e 0x2962555c6dd14e5 0x1d2c3908559080a))))) (q (q (q (q (w 0xe5c15d86bf0476 0x13f423f84850b6a 0x1b44385843113a6 0xd5c55587530d12) (w 0x206444984251272 0x16f443388a710f2 0xdfc1e585c90b76 0x78c5548057069e)) (q (w 0x252c0e183670892 0x1a26076813e8ab3 0x11741bf83df1545 0xd3c1b385590b9e) (w 0x78c287850d00ae 0x16ec45445598892 0x1c2e3af86648d7f 0x26743e64aa38d26))) (q (q (w 0x9bc1368a7501da 0xd9c0cd81c303d6 0x21e442382a700ae 0xcfc50387cc9553) (w 0x185c45982d50632 0x3641cb86c30e8e 0x10c421a847f090a 0x1d7c37f86cf0d36)) (q (w 0xf2c53986db0dc6 0x2aa40ef837f06ae 0xd3c1b3819b0386 0x219c3fe84c300ae) (w 0x16f444988a9114e 0x1564423894b054e 0xb562dd8879084a 0xb5430bc45d0b9d)))) (q (q (q (w 0x1f3216ac4490a1a 0x101455046c38216 0xd9c0e1893914b2 0x16ec2e485bd1126) (w 0x70401880b69167 0x169403f82150492 0x101c456878b0542 0xac40cd83f5080a)) (q (w 0xb44076899094b3 0x294435d86ff0d36 0x70c459881914b2 0x15c1a783670336) (w 0x16f444985c9054e 0x143c28685bb108e 0xb544a585590892 0x1566065814085ab))) (q (q (w 0x70c53a80ed1342 0x109424382a706ce 0x199454948b38b92 0x1f434988090ebe) (w 0x3b4480805b05a2 0x21b44ba8991028a 0xd3c0cd81c31166 0x16f416a844900ae)) (q (w 0x2642349c2a70b92 0x17244c848b38216 0x66c1a7805714b3 0x292c3e44aa18216) (w 0x174424387c10c12 0x1a4c55083670b7a 0x2aaa349c2d50892 0x42c3a888370ea6)))))))) (q (q (q (q (q (q (q (w 0x32c4f781410bca 0x16f41b389430c12 0x1edc2e884870b92 0x1a4e16a84490d26) (w 0x250e084834f14b1 0x1792525ca1f0581 0x1f243a78a598a92 0x111c36d86090ebe)) (q (w 0x3b408887bd094a 0x1f044c884870ba2 0x16f42e486931286 0x15c1a783670336) (w 0xdfa349c2d50892 0x65c51b494387ce 0xf4413185b90afa 0x8ec2c682f9056a))) (q (q (w 0x13342fa88bf0a76 0x1d8c3a185e50bd2 0x1d2437f874f0dea 0x1b6c36f86e30ebe) (w 0x17442128a731342 0x250a371c4a5090e 0x179a226c34f089a 0x13324a1c55105f6)) (q (w 0x16c09f49918006 0x28de06580ed1343 0x1adc47c84471482 0x1d7c3a486d10db6) (w 0x1bdc37a86f90ea6 0x1bba368c405099a 0x27a377c397122e 0x22cc3da46f984de)))) (q (q (q (w 0x16fc02b834f0336 0x22ce349844908ba 0x277a48bc75914b1 0x182441685d1094a) (w 0xd9c4108487084a 0x16fc459869305aa 0x21d4462886c8d27 0xc0c187822c9167)) (q (w 0xcba550c3a513bf 0xd0419d82f3140e 0x126c550897502d6 0xdfc1d283990746) (w 0x66c0f585cf08ba 0x130c2868057069e 0x1a4c16a85db0892 0x1b8c368882c92eb))) (q (q (w 0x2022368c487094a 0x1b4441088b31446 0x121c22e83670a02 0x17d44a285948da3) (w 0x281e2bb827d1167 0xe641ef89f70da1 0x16fc22e837f074a 0xd3c0f185cf0b7a)) (q (w 0x1124287850d00ae 0x288e34982d50bb6 0x16a42de85bf0da1 0xd3c22e837f07be) (w 0x99c0ef80570b9e 0x11243498a2312ea 0xb5616a850d0a1e 0xd5c2f68a190861))))) (q (q (q (q (w 0x11264dc81fa86ff 0x1c22349c54704a1 0x16d427c46d18ebe 0x17a2511c2bf12eb) (w 0xde42314aa19432 0x2aae03881fa9553 0x14124bec97d0b29 0x2abe2228aad8b66)) (q (w 0xcfc19d828b0601 0x2ace20483909563 0x17d2550caa10865 0x25e42fa4ab58ade) (w 0x2ade3a4876292f3 0x1c3255cc9c90725 0x2aee2f38985930a 0x12cc2274abd89fa))) (q (q (w 0x2b06257844e957f 0x1b7c3a48763117d 0x230448a84328dbf 0x2b1637f871c9587) (w 0x59c0b7848f02b9 0x142a0aec3410482 0x24842224ac78ade 0x2b1435d4ac98a16)) (q (w 0x15402b82dc958b 0x2b360ce82c49597 0xe3a567c3e90b0d 0x15ec4a84ad194aa) (w 0x16cc2844ad38af2 0x2b5e469838e95ab 0x165456cc7490e69 0x9b40f64adb8e32)))) (q (q (q (w 0xc74254895095bb 0xf3c1d985510636 0x16642ca85f70bea 0x1d7c3a487310ec6) (w 0x73428587150e32 0x166256fc56f0ba2 0x2b6c2834ae18e62 0x1240a14adb8a92)) (q (w 0xb6c5658adc95c7 0x2b76088845505ba 0xdb447c89150889 0x15bc56d4ae5884a) (w 0x15bc2824adb89de 0xd0419289de95cf 0x277c4e34ae9867e 0x2ba414c828d045a))) (q (q (w 0x2bae2d68504938f 0x13da386c7490e19 0x2adc38c4aed92c2 0x1d76489875c956f) (w 0x1ed2489c5d112f1 0x23ce40f882b11e6 0xcec1a08299121d 0x1c6e39c871a92f3)) (q (w 0x2602577c4b509d5 0x2b7656e8af18222 0x2bce20684b309d5 0x139a57ac49509d9) (w 0x2be62578af7891e 0x179a385c70b0e29 0xd9c28c47158a92 0xd5c2a48abc95f7)))))) (q (q (q (q (q (w 0x2bf61c384fc957b 0x1b5e2a48aa70dad 0x44422a850d05b9 0x2bfe4a2859a954f) (w 0x502387c7390e1d 0x173a580c1430056 0x2c163038b038a42 0x166c35bcad90d6d)) (q (w 0x2b6603784090726 0x243c583c267067d 0x243a584c3090602 0x2c2e19d8341052e) (w 0x243c145809704f1 0x2c2c18483011612 0xc9414c822c8613 0x2c2619d83410642))) (q (q (w 0x2c360e183670a2d 0x8b2587c1e705b1 0x53c17a4b118642 0xac01682c49627) (w 0x2b360658acc962b 0x1b6a58bc0b30101 0x111427d86d18da2 0x1b6e277836d06ae)) (q (w 0x145a4abc26912ad 0x1aec1c84b198096 0x240c2cd46bb8dfe 0x10241c94b1b8bca) (w 0x2c7e1de84ec963b 0x2c6a30fc61f000d 0x257c2184b218ba2 0x1bc1c946b98d72)))) (q (q (q (w 0x2c8e18c833a92bf 0x2c1c16c4b2585ee 0x4243e64b27864a 0x2cae1b6850a9653) (w 0xe42596c097030d 0x15bc2cc8b2f8d6e 0x13bc2834b318812 0x2cd6533838e9667)) (q (w 0x2cde0e1831905ad 0x1d463a8894f0b29 0xcb416b826f030d 0x253e13382d684df) (w 0x2ce61b684ef0a11 0x1ea259dc1090f95 0x2b2259ec76b0502 0x22b2564c56f06da))) (q (q (w 0x2ba59fc78b0502 0x1e025a0c049009e 0x4925a1c88f0502 0xcfa092c1290022) (w 0x1b5c21a4129921e 0x1c663a487188daf 0x2bc23a4c4090ed5 0x12742734af1858e)) (q (w 0xc944a7833e968b 0x2b0e2128ac2929f 0x2d1e14084091225 0x2af25a4c32705ad) (w 0x4240a04b4b8ba2 0x2d3e1ab8892969b 0x91e0188247037d 0x1be213bc3f104ed))))) (q (q (q (q (w 0x66412343f1809e 0x16262a28588848f 0xe022c2c5450b09 0xd341b14381869e) (w 0xd361a6836486c7 0x7ba0f5c19b03d5 0x66c0f641ef8336 0xd962a2858683db)) (q (w 0x159a2b4c5430ad1 0x6640df45678a86 0x7060cc81c0837f 0x255a2c3c5bb1271) (w 0x151456746f98332 0x156e29d855a9273 0x7522abc53b0aad 0x64c0ec41d58326))) (q (q (w 0x75e0c981d683b3 0x15f21bbc34706ed 0x14fc278457d8a7a 0x6b60c881ac89e3) (w 0x24da0d7c191035d 0x12ac1eb49378232 0x255e1408ad887af 0x572567c53d15a5)) (q (w 0xb1c56e415d8442 0x239e0c888e695a7 0x1a30ec61d000d 0x186c00346158c2a) (w 0x30631980c0800f 0x86a30dc6710435 0x19dc10d46338ce6 0x99633e82648437)))) (q (q (q (w 0xe5a176c69f05d9 0x1b141cb46718d82 0x19de36383968ce7 0xf721cbc6c9072d) (w 0x1b341ee467d8d96 0x1a7e373847287bb 0x11ca360c6e908e5 0x1bac23946c58dda)) (q (w 0x1b1e38184f088e7 0x13c2364c70709e1 0x1d042dc44f18e0a 0x1b363a285b88d97) (w 0x3022dcc7430b71 0x1d7c33e40c18ebe 0x1a7e3af869e8cfb 0x1b02176c75305d9))) (q (q (w 0x1d4c36546c18ea6 0x99639c82648d97 0x18c21eec73907b9 0x1bfc32246318dfe) (w 0x1b1637f86c48c8b 0x185230dc74b0c35 0x1d3431946158e9a 0x19c63a686708c67)) (q (w 0x196a31bc7470c6d 0x1d1c330465b8e8e 0x1abe3a386ae8cc3 0x1a363c7470d8d) (w 0x1cac10d40078e56 0x19ce39586728437 0x1952325c6f30c95 0x1bcc30e46558de6))))))) (q (q (q (q (q (q (w 0x19de37986768c3b 0x195a326c6ab0c99 0x1aac34246578d56 0x1aae42e801a8d0b) (w 0x6a1d0c3a10035 0x216c00d46e78fb6 0xd0e1a1801a8dd3 0x6a1a7c34f0035)) (q (w 0xe9c00d439b8736 0x1bae403801a874f 0x6a376c8530035 0x218400d46f390d2) (w 0x1c0e425801a8dff 0x6a382c8350035 0x1e6c00d470790ae 0x1ce6427801a8e57))) (q (q (w 0x6a3a0c81f0035 0x641d5401b8ef6 0x3e00783aa8033 0x1aaa00ac0150755) (w 0x63c37343ab8fe6 0x1b9e3f886e88d57 0x1b221a1c7dd0685 0x65c27846c9832e)) (q (w 0x1b1e0cb86c689e3 0x1bb2374c7d10dd5 0x1ffc37946eb8fd2 0x1bce3fb86fe8ddb) (w 0x1c1237fc7e10e05 0x1fb438347038fb2 0x1c1e3c8872a8e0b 0x1d02395c7e50e71)))) (q (q (q (w 0x1dc400d47398faa 0x576187815c8037 0x1cfa3a0c1a51445 0x21923a1c2ab0552) (w 0x229400780150032 0x43408188648e8b 0x161c03781fc8e8f 0x1c344ba82ba8e97)) (q (w 0x179c3ad87550c56 0x145a3a6c1a50a92 0x1a74167475383c6 0xdb4413475f8ed2) (w 0x10b41b78a268ee3 0x209a3bdc443088e 0x23023cdc82d0ade 0x40c39c47db91e2))) (q (q (w 0x26e42cd47f3821a 0x1a3438784f8900f 0x1d3415d85ad103f 0x2c4241ac549034a) (w 0xd0419d828b052e 0x213e192833e9097 0x214e42583070516 0x1d363a685b11069)) (q (w 0x282a41ac56d0bed 0x91c0b748578e6e 0x109c4da485b858a 0x10141c9485d8852) (w 0x21a6537843890c3 0x18941c949758272 0xb140ce84fa8c4b 0x10e421880cb0b66))))) (q (q (q (q (w 0x282e49288c9136b 0x256449289770579 0x25364c7894c92ef 0x263e0e481cf0e7d) (w 0x288e14b828b0459 0x5b256cc0ef144d 0x12844b94add8932 0xff4201839692e7)) (q (w 0x2fe05f81489623 0x2cca0a4c54b0b25 0xb2c0fd4b51839a 0x6440fb4b53826e) (w 0x12e44e54b558326 0x2d5e323873c9397 0x2d660a681150191 0x288c3c44b5b81c2))) (q (q (w 0x2d4a5aec7fb114a 0x156a5a9c66f0c8e 0x187a5afc6770e46 0x4dc06a80cf01e6) (w 0x33c0994b618272 0x17430f4b6381de 0x2d8c5b08b6580ca 0xab407782ce96c3)) (q (w 0x72c0e2867b0c3e 0x7f40fd81a70342 0x2d9e15782ce96c7 0x2d945b14b6981de) (w 0xc9c16d4b6396d2 0x1f2c5b5c11d16cb 0x1ef25b7c84516db 0x12842684b71864e)))) (q (q (q (w 0x231c2194b7388fe 0x1bdc37a892511f6 0x8f40df4b7589a2 0x2de60e6850896ef) (w 0x1d125bdc07103f9 0x2b9a5bec4bb0972 0x16c41664ae789de 0x1c41ab839296ff)) (q (w 0x2e0e0e582d09703 0x13525c2c089015d 0x13e43f34b878806 0x2b625c4c191032e) (w 0x152427b4ad981e6 0x9ec1a04b8b90ce 0x130c2c5860f171b 0xd2c5c58850971f))) (q (q (w 0x121c26a4b8b868a 0x15042f388a69723 0x174438a4b938a76 0x2e3e1858b8e972b) (w 0x2e3a5cbc6a105f9 0xc6419e4b8f8b86 0x2e6e2a085e49733 0x27a25cec5d50bd1)) (q (w 0x2e7e44889e98a92 0x15245cf88570ead 0x170c4488b8f115e 0x45408d886490af) (w 0x22bc2438856971f 0x9642fb48578b86 0xd142184b9f84ae 0x2dfc5cf4ba18692)))))) (q (q (q (q (q (w 0x19fa5bfc25704aa 0x28aa5d1c2850c36 0x13e25d2c347068a 0x16d42844ba78a7e) (w 0x95c12a82d29753 0x2eb60d381f89757 0x7e25cdc53b1735 0x275a5d7c1930322)) (q (w 0x14225d8c55306ba 0x9545994bb38082 0xd7442e4bb584b2 0xd765d084330872) (w 0x13da5d9c03f1765 0x14f42fa4bb789de 0x17642fc4bb98a82 0x2ef618582c49777))) (q (q (w 0x179a5d3c53b174d 0xfdc1c84a3d947a 0x2a0602e8a80977f 0x1baa5e0c3ff072d) (w 0x2f0e0078019002a 0x7f25e2c6450265 0x47416f4bc78c52 0xd9c24e84509793)) (q (w 0xa8c3bb4bcb81da 0x1ca42be4bcd9086 0x2f3e25385f88e53 0x2f4629d853f09ed) (w 0x2ca5e9c5d90bed 0xfca5eac0990822 0x264208857f06f2 0x70c16f44118976)))) (q (q (q (w 0x1c8c2ab4bd781da 0x1cbc2be47238cee 0x2242b1825097b3 0x79c2894bdb921e) (w 0x5437f4bdd8b02 0x2f7e4398019001e 0x7e24d6c9ad0725 0x3a40b34bd797ae)) (q (w 0x19d45d68a2697c3 0x73c2844bad8596 0x2f96233845297c7 0x10c25f3c7690bf1) (w 0x2da430c4be9884e 0xd5434e86471492 0x1354312870106b6 0x12443a2461980e2))) (q (q (w 0x2df42284beb8932 0x298c1c94bed971e 0x16b42f54bef8c86 0x8d4118823309f2) (w 0x19ec2f5c8dd1192 0x1bdc18d831d072e 0x189426a861906aa 0x2dfc142462580e2)) (q (w 0x1acc34e85eb11f6 0xa125bfc6bd0d6a 0x18f42f588d51756 0x7e2142c1370c7e) (w 0x13bc0e684fb14be 0xd6c1c783770bd7 0x3bc0798a27034e 0x1abc3428b7f050a))))) (q (q (q (q (w 0x101c1ff8a49072e 0x1c02142c0710c4a 0x1c426a861916a6 0xc6c18e867a8c33) (w 0x188c2f28b630aaa 0x18f432188dd11aa 0xe5c5b085d10c7e 0x121c142861907fe)) (q (w 0x1fe425384a116de 0x215c43b88631146 0x67451842859122 0x32c07682c505ba) (w 0x191c3378139026e 0x13444fa870105ee 0xc6c5d64619890e 0x22fc077855504c6))) (q (q (w 0x2a0409b85e50bea 0x191c33788dd11f6 0x134438086f70dea 0xa1430c8845090e) (w 0x218c45187f90ba2 0xa1648580711122 0x19e230cc98509ed 0x15b42fa4625863a)) (q (w 0x2a061b384509463 0x5c424d83bb0165 0x21c0b3816f08ee 0x176c5f28b8f01d2) (w 0x1d12074c30b0986 0x22bc30189cb12b6 0xa8c185841101d2 0x180c5ed833c96a7)))) (q (q (q (w 0x17ac0ce80e9115e 0x22943fd8b531136 0x22441ab82a30616 0x5e45f0808281d3) (w 0x105c05980b7012a 0x1c40748b7d0116 0xa8c18581f10256 0x6243e58b6f0f12)) (q (w 0x215c43b88ab050a 0xa16491843081d3 0x215e25384a10ced 0x2d4e25384a11491) (w 0x13ea4a0c9410cc9 0x6440cb8baf14be 0x2d8647d85f694bf 0x166a314c629026d))) (q (q (w 0x9d41804b638a92 0xc2658583091562 0x2ac614c828d0459 0x134a5b7c36708ad) (w 0x211a5bfc1390c82 0x26b42664bab890e 0x275e2a489d6935b 0x232427b4bad890e)) (q (w 0x3a62df80e8975f 0x7aa5edc15102cd 0x2f8628b851104e2 0x10ca5f2c9270871) (w 0x17d25f8c4d1124e 0x5ba5f9c4d10126 0x25c0594bf58116 0x2540574bf7851e))))))))) (q (q (q (q (q (q (q (q (w 0x2fee04988be97f3 0x23125fec3e306c9 0x154c27b4bff890e 0xd9c2274c0186aa) (w 0x1c444b384309807 0x2b640e982d0980b 0x301e33c86750c3a 0xf461e883cd0a09)) (q (w 0x30261a383450711 0x1132605c1db05b1 0x18242e7444d80aa 0x62420384d2981b) (w 0x304607682d6981f 0x304e2b785d11209 0x60c0c08273013d 0x15bc2e888b2982b))) (q (q (w 0x15242e8897c9167 0x40408386e892fb 0xc1c558884e982f 0x17ea60ccb09060a) (w 0x4440a04c1b8ece 0x307e1b68b30983b 0x24ca610c04b0701 0x2c62611c45b0216)) (q (w 0xdb44d74b198092 0x1bd44688442935f 0x4442294c2589a2 0x30663018c18984f) (w 0x30a607180790289 0x1152615c09702fd 0xf9c1c04c2d8222 0x50a617c45508a6)))) (q (q (q (w 0x1412618c073020e 0x1352619c57106d6 0x51261ac599149e 0x22c261bc141008e) (w 0x1bd42664ad595aa 0x30ee0df82c49873 0x30f628882d50a25 0x22c42b789e11835)) (q (w 0x22c448a8a149837 0x17a42d68508987f 0x1b7437088dd0e36 0xdb424384251162) (w 0x38c03c813e9883 0x44c08c86e89887 0x151c1fa85a6988b 0x312602981ec988f))) (q (q (w 0x312e1818a231405 0x10ca626c51d1879 0x15d42fa4c4f81ae 0x3c407a861e98a3) (w 0x314e52483970ef6 0x15d41b483d70cf9 0x14121ebc8fb11a2 0x2484284467d9242)) (q (w 0x25164a2859298ab 0x2c2a62bc56f156a 0xd5c4b14c4b9896 0x288c19b4c5989de) (w 0x31760368b1c98b7 0x2abe468896f155d 0x1d8a62fc6b30721 0x2bb421a4c619356))))) (q (q (q (q (w 0x1886310843498c7 0x120424f842b1849 0x11ac2378432984b 0x64c0ca82cc98cb) (w 0x31a607b844498cf 0xd0419d82f30df1 0x31b615382bc98d7 0x1a3a637c1510f71)) (q (w 0x31c615e8bc5978a 0x2e92639c60b09cd 0x1c6c2844ba594c6 0x21a40994c758d32) (w 0x31de03e899890d3 0x201263cc4871741 0x1484296885516f2 0xd1c1c4840510be))) (q (q (w 0x1c6c531834b068a 0x31f62b68c4c98f7 0x31fe1a4834718d1 0x31ca640c45f09cd) (w 0x10642744c8388be 0x13ec42846018c02 0xbc604682f0990b 0x1112643c05b071d)) (q (w 0xd0a644c349068e 0x1034645c019001e 0x13ac1f28186991b 0x32462e8891a991f) (w 0x324e1a5834513a5 0xe3a64ac3130bdd 0xd141a38c979316 0xd2c1a38b789933)))) (q (q (q (w 0x32362098c8c96f3 0xc2c635cc6b0589 0x16ec4314c9b90b2 0x327e3158712993b) (w 0x328622983e708a9 0x1b72651c45f0281 0x11644994ca5975e 0x329e153891a9267)) (q (w 0xa9c654c5bf1039 0xd2c1a485d11236 0x213463c86cf10ce 0x3274431883310ce) (w 0x323642c8c8c9957 0x328c0628b010685 0x31622f87b902ea 0x2e8440e8ca70d9d))) (q (q (w 0x314641847d0b7e 0x219c1a583490ba2 0x1c744fe8c08818b 0x182c2e741758a0a) (w 0x2adc2824c0988be 0x20746538708995b 0xd242df85bd1716 0xc6419f4ca78696)) (q (w 0x32b455a4caf84f6 0x17441a583470ade 0x218c0628832995b 0x28aa062ccab193a) (w 0x20145bc871d13fa 0x32c61a283470a5a 0x326a659c2a70d95 0xa9c21a881d0196)))))) (q (q (q (q (q (w 0x110436e86cb124a 0x32c42e784591092 0xd2c1a28349068e 0x326e24e86070ba2) (w 0x27c415389e10b71 0x11642df8849103a 0xd2c1a48347160a 0x174424e8c9b10aa)) (q (w 0x2e8423e84e89937 0x212463486dd124a 0x32c61a4834708b2 0x326c658860709d5) (w 0x329a64dc607191a 0x217c653c8670ba2 0x32ac06287991936 0x218c64e886718de))) (q (q (w 0xa9c2dc40c59066 0x31be2e8834b0692 0x212463f80d71231 0x326e1a2834908b2) (w 0x3276227805508a5 0x217a655c04b0285 0xdec2284cad995a 0x6dc6424cb18236)) (q (w 0x259c63741b7833a 0xd141a480d7086a 0x50c0258454990b 0x207265ac10f08ba) (w 0x32d43cc85bf190a 0x32142dd8866990b 0x115a642c0c51066 0x116422a4cb58236)))) (q (q (q (w 0x32de1be851700a6 0x232e27b88cb0b25 0x219c4f8891518f1 0x31e625283470b76) (w 0x234e1c788d318d1 0x32e663c860b1099 0x2d12653c5bb194d 0x278421889f108fa)) (q (w 0x1b8c637884d12ce 0x16fc2dd881d10ce 0xd141a483471972 0x140464288491066) (w 0x117c64d8798968b 0x207443386e3109a 0x14041a385bf0b76 0x35c21a4c6f9092))) (q (q (w 0x2e2a64dc3450692 0xd141a3838914aa 0x20cc6428c6e9973 0x326c6544b45968a) (w 0x31fc36e892518df 0x32ee426845f0f32 0x5265ec5270b9d 0x13b423c83e10826)) (q (w 0x1dc0a1447989ce 0x2de43cc80ed100a 0x23444b78c7f1912 0x31fe65d8ba10d9e) (w 0x31fa644c06d026d 0x12746564c7f88fa 0x31fc42c84e708f2 0x213430585bb10ce))))) (q (q (q (q (w 0x2d1442488551976 0x31641980c5190a 0x11e61a48347133d 0x2de438e89e1133d) (w 0x16a263fc349068e 0x15b43bc885f0542 0x14141fa8407080a 0xd2c1a283470712)) (q (w 0x1b84531871b18f6 0x212463f880508f2 0x2d1442a8833190a 0x17fc4334479818a) (w 0x269c2528ab50ba2 0xd1c304885f133e 0x215406284790692 0x3166428849168a))) (q (q (w 0x115a23cc0770425 0x243c19b49a786f6 0x31ee1fa84cc968b 0x17ba062c0c510c5) (w 0xc2c0b54b1f963e 0x326c23e80cb103a 0xd141a48ba1086a 0x31fe00a8c8c9743)) (q (w 0xcfa642c0151915 0x31fa645c20d04da 0x1ee263fc40d10b2 0x21646424c8d896e) (w 0x1ee625887b8990b 0x13b2656c4af08f5 0x218c24a8cbb8c16 0x14845bc8854997f)))) (q (q (q (w 0x1ee46468c8496f3 0x11ea642ccbf09d6 0x182c642447b891e 0x14b442f4c8590c6) (w 0x1ee4062847a991b 0x31fc653885e88f7 0x3214431883308f6 0xd2c1a3817488f7)) (q (w 0x20ca0bac8550ade 0x217c43187b9994e 0x11ee642847b0826 0x1b7449280c51741) (w 0x21241a3834918d2 0x117c3cc883308b2 0x165a062c86308f6 0x3940a0447b8e6e))) (q (q (w 0x2e8631785fa8b2f 0x1c5c46489d31951 0x149c402885116f2 0xd1430485cf0a5a) (w 0x1ee442f88330696 0x117463c884896f3 0x2de65bc80c5109a 0x105c63fc08b016d)) (q (w 0x326c5d286d4990b 0x20d641a8c4c974b 0x2de43cc8ba51951 0xbdc3048340974b) (w 0x1b643158833119e 0xe2c20387790542 0x1e6463786d514c6 0x21341a3834516f2))))))) (q (q (q (q (q (q (w 0x20143dc885f018a 0x852062cca9174a 0x14b41a58345036e 0x16c63786d50e1e) (w 0x6de03687790542 0x2074345819d0429 0x1b43bc82a1036e 0x1b6431580c500b6)) (q (w 0x2e94402852d18de 0x1ee442f8b790f32 0xe0422740c59066 0xa86072816a836f) (w 0x218a1c5c1e50421 0x78c10840c5818a 0x1ee62de88628ef3 0x114c1f38cab0701))) (q (q (w 0x32c09f483388aa 0x2e9615b86ca96f3 0x218a606c5211819 0x15c1c04c6f98f2) (w 0x2b2c16a838098f3 0x444229845507ce 0x212443180c508ba 0x31408882dd18de)) (q (w 0x10d21f3cc6f1092 0x2012637c3450692 0x21446498b8b191a 0x117c2ac8c6e9717) (w 0xd0c0718c988ab3 0x259c2ac810d0206 0x117c5c5871113fa 0x3141f3884d0b76)))) (q (q (q (w 0x30242df881d0f72 0xf9e43183e7109a 0x30b22acc1e305b9 0x56417a47b98096) (w 0x54e0a982f482b3 0x5a25c5c8f505a1 0xd92637c4950116 0xa1c49f4c8d84d6)) (q (w 0x77c1448212927f 0xdb40f9838e8513 0xc744a84c939672 0x17444714c998636) (w 0x97c0ea4c9b890e 0x187a653c5050a12 0x2932654c0d101b2 0x643834a4d890e))) (q (q (w 0x32ae3d3800f002a 0xb3a656c48d1959 0x234446a80f711ea 0x3306177822c997f) (w 0x330e01a802b0415 0x17a23a1c7430579 0x11840a04cc585f6 0x332628f8752998f)) (q (w 0x196c07d8b830359 0x332e33c86750c3a 0xbec15d82390bd9 0x23022f6c8dd12b2) (w 0xb4434d89e1094a 0x2c0406e86aa999b 0x30a43554ccf8282 0x333e6188ccf0202))))) (q (q (q (q (w 0x1294243891b1871 0x11743ef8405084a 0x30e62e88197032a 0x1f3c311828103e9) (w 0x1aac168807d0d32 0x424080876f0fae 0x16c02387af199e 0x64c0a0814501da)) (q (w 0x1fd461c8191032a 0x17fc30487e30ffa 0x1b6a355c0cb0c16 0x248422346db884a) (w 0x1fd23b7c36d1672 0x297a61cc7e7118a 0x142252fc07106ae 0x333e0cb819306da))) (q (q (w 0x15245c489850bc9 0x2a9c56949858fce 0x33461ab84fa954f 0x1fe2669c1970322) (w 0x4243d74cd58b7e 0x24d649a844299af 0x50a66cc06b0271 0x3b40a147b98f72)) (q (w 0x27e64fc844299b7 0x166266ec27b066d 0x1a5c2fb4cdf9372 0x338e3338b5499c3) (w 0x14b461cc52b1871 0x141a672c4870322 0x1b746344ce792de 0x32bc5aa4ce98d96)))) (q (q (q (w 0x32be34e866f18ce 0x65c0ca84250d95 0xcfc2e6814299d7 0x319c168831901da) (w 0x2902633c1950326 0x333c1b6871d13fa 0x17442528ab499db 0x2ad463e87ea99df)) (q (w 0x12942fa4cf18bea 0x121c47c4cf38ba2 0x33ae2e88cea99eb 0x33de3f385491711) (w 0x33e628983e91505 0x1f9c5c485490fe9 0x2d525c4c52b0a5a 0x15b46794b5584f6))) (q (q (w 0x1294678898499f7 0x33c624387610ba2 0x33f66758c090fc6 0x1d3c2f482f712f1) (w 0x121c2e8891b0f5e 0x65c3f7818f032a 0x33f43fa8609084a 0x1ebc60487e28f5f)) (q (w 0x2ce44b88cd28f5f 0x149c29087e70fd6 0x16c66d49718326 0x14943e781f905a2) (w 0x199c38b8ccf0fd6 0x6440ca819319d6 0x319a66dc45f0f5e 0x1c7c02d866f16aa)))))) (q (q (q (q (q (w 0x14743f58ccf19da 0x2ffc67287e70f9e 0x25c43fa8cdb0fc6 0x2d563fc81910f5e) (w 0x2d565aa8ceb0d29 0x1f4c0c881951495 0x335c3eb4a4b99aa 0x12946204c6796aa)) (q (w 0x156465187eb0fc6 0x64c52580cb18ce 0x292e5aa87d70ff2 0x1fd4620cb4b0fcd) (w 0x1f8c60489710a56 0x1fe40c88a4b090e 0x30243848b889497 0x121c2f087e31236))) (q (q (w 0x30e22f0c197032a 0x1fe25c4c19112e2 0x17845c487af8f5e 0x17863fc84251496) (w 0x6542e886cb19e1 0x25c43fa8425032e 0x338a3d7c7f90f5e 0x2ba42e8827b0d96)) (q (w 0x6543d787e30c16 0x10940cb87ef031e 0x1f3c5aa87d70ff2 0x117c2e7418f8bc2) (w 0x1f4c3438a7e8bc3 0x65c0ca8c9119aa 0x63e0c7878f084a 0x15a20cbc2f712d5)))) (q (q (q (w 0x33e21e3c3c7049e 0x1ebe0f18cc90a3e 0x13323f7c485170d 0x16ec3fc496b894a) (w 0x1e3a0c7c18f0ffa 0x65453f82bf0d56 0x1aae66a87d30322 0x1b2a4b8c3e109d9)) (q (w 0xbdc1a04a4b8bae 0x1b6431582c116ab 0x1e3c24380d7141e 0x11743fe87e70fc6) (w 0x173c2dd85bd08b2 0x6440ca829f0a5a 0x63c3ef8cd50fa6 0x297c3c74b878c12))) (q (q (w 0x173c2de845d0fce 0x1f3c304818f0fbe 0x29fc3e94a5f970e 0x11745694a7f99aa) (w 0x32bc3eb8a7f0f1e 0x1f9c66987130c56 0x1f7c52f85270a42 0x2e1c3e78609031e)) (q (w 0x1f5e2e88984831f 0x1f9a3efc4871299 0x1a3438785bd19a6 0x29fa355c6ab130b) (w 0x16f46204a5f930a 0x1ff40c8818f0fea 0x9ec56d4a7f8b76 0x1fac53f82f70682))))) (q (q (q (q (w 0x16f43f381930a4a 0x1ff40c787f50d56 0xbdc5c647e78b76 0x1f9c3e782bb03ee) (w 0x1ff467b87130cde 0x6540c985bb0b7a 0x1f4c0c787f50322 0x646355898519aa)) (q (w 0x1f8c2de84870fad 0x1e3c2dd8c090ffa 0x6440c787f514be 0x16ac1f18588831f) (w 0x124c58f41918b46 0x656189895a8327 0x1fe2249c2f70675 0xf9c3cc418f831e))) (q (q (w 0x13c61a584f087cf 0x1b22355c34b0d8d 0x180c0ca434b8696 0xa262918288832b) (w 0x2ec2150c30b0541 0x4461746c78916 0x1b2629d8b5e8023 0x214a3c7c2871915)) (q (w 0x12ac1eb47998c0a 0x108c1cc842087af 0x108e2528c1a8843 0xe5a1ebc3f907ad) (w 0x274a3e7c47f090a 0x1c44d947d389de 0x1f8e5d284348faf 0x17bc1e3c3c702dd)))) (q (q (q (w 0x2ec5d9873e8fcf 0xafc15d825705c6 0x18ac4e882d103ee 0x734153869d0cde) (w 0x8cc15d473f831e 0x19bc315873f03ee 0x7da39fc1cd054e 0x7345da82631282)) (q (w 0x2ec30e47eb96a2 0x13ec16880251766 0x256446488d5057e 0x31415386670cca) (w 0x7340d284ef058e 0x7c39f4025831e 0xb1c06282a70c56 0x1c4c1c284fa803f))) (q (q (w 0x940fc87f5803e 0x13bc0e685090cf2 0x14f40d282a70fd6 0x1fd2012c18f16a2) (w 0x14240fc8b510a7a 0x1aaa3f5c4ef039a 0x98c1718675159e 0x179445f85f50476)) (q (w 0x1b2c36087671736 0x230436e89e111ba 0x31415780f9017a 0x2f60c78425058e) (w 0x8ec13182e30ce9 0x2e6c2f288bf0bea 0x1b744f088dd0ece 0x18441b780fb088a)))))))) (q (q (q (q (q (q (q (w 0xb1c06286350c6e 0xb8c3124635831e 0x2e6c2f288bf0476 0x1b744f088dd0ece) (w 0x8ec33a4625831e 0x1d843a78bb90bca 0xb8c18e86cb1236 0x36a31bc18f0592)) (q (w 0x17e43b086cb056a 0x11041b6834b0c6e 0x289c30e861f0c4a 0xb1c06280fb01ee) (w 0x11ca06dc18f0c6a 0x155c2ba8677028e 0xb8c18e861b0e42 0x179445f85f50476))) (q (q (w 0x23743b3864b1736 0x1b744f089a50c4a 0x31405e80db1182 0xd641ab8425058e) (w 0x246a05ec18f06a6 0xb2430f80db8696 0x22fc1b7836d01f2 0x234447d84410886)) (q (w 0xad60c782c7018a 0x1b3c2f480bd0865 0xd5c1ac82b50e9e 0x15242be40bd884a) (w 0x16e433d872f0696 0xb24171831d0476 0x17942f4836906da 0x110c45f85f51772)))) (q (q (q (w 0x234447d87590882 0x2f421886cf12ce 0xafa05ec18f084a 0x2ae421842b58356) (w 0x11ce21283570593 0x18960e7805d03f1 0x298c3878c9309f5 0x285436786d512de)) (q (w 0x2e2a31ac4ef084a 0x1f3a31bc8d511a2 0x63c50a84351952 0x10b407884448d83) (w 0x327c27d47f586da 0x119427347f9857e 0x4cc47788c08ffb 0x2506295820c90a7))) (q (q (w 0xb324adc0f715c9 0x141a4c2c2e305ca 0x96412b89b3939e 0x274e1b68504939f) (w 0x3dc09a4a5f89de 0x2c7e4468bc294ff 0x11125a8c0f10885 0x152c27b4b5f86da)) (q (w 0xb425c3c5b306aa 0x10c25c4c0f9055e 0x2374492848b1476 0x6be11881ae9717) (w 0x2ec608280df0281 0x2ed620284070f0d 0x5400780190035 0x25c42734bc38f0a))))) (q (q (q (q (w 0x133400188c092e3 0x12542744003890e 0x11bc2664c1b8826 0x97c2cc446d88da) (w 0x16bc6284c2f84aa 0x310646487409873 0x164c2cc82350d91 0x9cc1258cc098a3)) (q (w 0x60c0c0816902d6 0xb3401f80fe8497 0x12c2284c67859e 0x12a42fa4c8b808e) (w 0x12ac4a84c918bae 0x2332657c18f0952 0x103c00748cd8552 0xec42684cc1882a))) (q (q (w 0x63c56f4cc989a6 0x2b3e0c78ace95bf 0x18424c7c18f131d 0x63c0034611831e) (w 0x18560c78614800f 0x187a42ec18f10b9 0x63c513461f831e 0x18760c7861c944f)) (q (w 0x19ea33cc18f0cf1 0x63c33a467b831e 0x186e0c7861a8ceb 0x86a319c18f0c65) (w 0x63c3bd421b831e 0xd760c7835c8ef7 0x2e8a4a8c18f12a1 0x63c56c4ba3831e)))) (q (q (q (w 0x301e0c78c0695b3 0x3262629c18f18a5 0x63c3a14c99831e 0x32a60c78ca88e87) (w 0x16aa0c7c18f1995 0x37443245ab87ea 0x149429588889997 0x25441aa84f6999f)) (q (w 0x374071886499a7 0x335e076844299ab 0x336e30e866303ad 0x1422671c61d0cf1) (w 0x6944044ce586e2 0x1fc1054ceb90da 0x16262c485a499db 0x50a678c4051155))) (q (q (w 0x19840ea4cf780fe 0x10144bd41d58cea 0x33fe202859899fb 0x214a680c4a50bf5) (w 0x543954d0381ee 0x34164408019001e 0x32aa683c61f072d 0xe22684c4990922)) (q (w 0x34361fb8d0b86d2 0x2742687c9df0681 0x7442bd831d19c2 0x34460d282be99c3) (w 0xd5c36a870f0fa5 0xb41064d13941e 0x1d243d44d158426 0x345e22d84ec8e93)))))) (q (q (q (q (q (w 0x93e127824d02dd 0x28fe28a819b147d 0xcf2568cad109ed 0x3f268cc24d0486) (w 0xdf428b40fd8c2a 0x127c5244d1b83ca 0xd4c6834d1d8946 0x2ffe0d28bfe9a3f)) (q (w 0xb3a690c1c315f5 0x1f1a691c2a701ee 0x349642087c7864e 0xc6436c869d1a46) (w 0x34a62de888c9a4f 0x35c693843506ae 0xe941cf845f1956 0x30f2695c4250752))) (q (q (w 0x21ca696c5450b96 0x34b444084591a56 0xeaa695c5bf1056 0x50c07180dd00aa) (w 0x1c428c87a7028a 0x279c0fe81c300b6 0x6944f587130cde 0x2284409854906ae)) (q (w 0x2c7c29085251152 0x34ac2de85cf0b76 0x151413d85bf1056 0xccc1d483a5073e) (w 0x121c2f788a89a57 0x2282696c54308fa 0x101c20287850546 0x34c60258a829a5f)))) (q (q (q (w 0x1442699c1a503f9 0x34d62a2851300ae 0x229265ac37d1969 0x67436d4d2b9a56) (w 0xe7c1d481bd163e 0x6f607382c5074a 0x2f7c0858111065d 0x39c09f80ed037a)) (q (w 0xe7c1158229162a 0x22920dec3a9074a 0x129405e4d3788ba 0x1b7c5394d398ba2) (w 0x117c682836d094a 0xea41d2839f114a 0x21cc2e188a90632 0x1b7e69588971a6e))) (q (q (w 0xb140a28205037d 0x225c0de822301ca 0x171419886df1a56 0x50c0618144837b) (w 0x81655181fa837f 0x82440981cd13a2 0xb3a111c27b00b6 0x1b7e15381cd040a)) (q (w 0x6fc1d58107065d 0x8a416382230286 0x34ac44b83190456 0x22942e781bd1056) (w 0x4341d5422b8666 0x8240f6432f8206 0xcbc0a182dd0092 0x22942e7822b1082))))) (q (q (q (q (w 0x8ae69583330452 0x88c4cc432f98ee 0x223401b84fe8447 0x16c0ce81a5028a) (w 0x188c11186df03ee 0x204c0e682cf0d32 0x1f1c42082a7065e 0x9ec1158b0101da)) (q (w 0x34ac44b83190a86 0xafa0dec1bd1056 0x349415381cd132e 0x8ae0e689d08447) (w 0x341443984250845 0xe941cf845f08ba 0x17da197c3190752 0xa8c20e43ab959e))) (q (q (w 0x150c1d2839f0a8a 0xccc22f832f1142 0x22940de8d2b112e 0x34b42038472883b) (w 0x3414439806f163e 0x229422f845d0a4e 0xa8c14f8bc31026 0xea41d2839f1142)) (q (w 0x10740de83310666 0x107419788a4883b 0x6f66958897037a 0x23ec20ec5d111d9) (w 0x1f1e2b7897c8dbf 0x34ac44b831904f6 0x69406b822291db 0xa7c40985bf1056)))) (q (q (q (w 0x32ac13d88ed1142 0xe7c1d283a9037a 0x16ec4548d2b112e 0x6f64528d29114a) (w 0x2292111c0d70269 0x4d2476c88d0b7a 0x2a04285497d8c8e 0x29ce2a88950932f)) (q (w 0x1c2e285870b1555 0xaec18d823b0049 0x23544ac82a70456 0x232427c866512de) (w 0x9627781a50cce 0xb6a540c6090675 0x18d2624c2d91892 0x16fc4524d2586ae))) (q (q (w 0x6f41148c489a57 0x940fb42298a02 0x8a442081cd1893 0x9ec695882b034a) (w 0x2292114c81311da 0x2542476c8a90b76 0x13e411b82e308d6 0x1c54619825b0bca)) (q (w 0x13bc56d85491802 0x2c7c2e888590a72 0x25bc47d85f70b7a 0x1ccc39888c911ba) (w 0xe7c20489130b32 0x17442b783a9074a 0xe7c1d483a51786 0xa7413d88a51142))))))) (q (q (q (q (q (q (w 0x8a64768229053e 0x694345899503f9 0x2c7c13d85bf1056 0xe941cf83a90a3a) (w 0x225c292881300e2 0x70c16c48ed8452 0x32ec4404adb83f6 0x166c23e83f5080a)) (q (w 0x19bc46e873d0bca 0x15242e8827b0cce 0x147458f85211142 0xe7c1d48229112e) (w 0x16ec4548adb074a 0x6f413d88ed1082 0x225c292881300e2 0x124c38a48ed8452))) (q (q (w 0x199c46e81bd0ba2 0x7f44ca82ba8927 0xcea56dc1a5054e 0x7f40d2882b0616) (w 0x23b42e686bf0926 0x228458f881300e2 0x9ec290851d0a4a 0x225c1d483a5073e)) (q (w 0x173a249c1bd0452 0x220430588ed88b2 0x144469a8c3d1506 0x225c1d285450926) (w 0x3dc31b44938452 0x32ee07b84469787 0x229201bc03706c5 0xe941d48cab0926)))) (q (q (q (w 0x30f46824493873e 0x1d344154d2b9812 0xcec45482f70b7e 0x2382696c60b0b76) (w 0x34d62a485d1090e 0x341469784871635 0x22a469685490ba2 0x228458f88130b76)) (q (w 0x34ac290851d0a4a 0x124c0de854504f6 0x225c1cf83a50752 0x34ca0dec8a50452) (w 0x1aac365422980de 0x2c6e071813e8927 0x2b8a696c0f90885 0x11645414ae380a6))) (q (q (w 0x8dc11d84f89a5f 0x34ee085813e9a6f 0x234447d88c71161 0x5b4017816a9a7b) (w 0x7340d28c489a7f 0x35065138b529893 0x1f4a6a1cc9d036d 0xdb456a4d4586ae)) (q (w 0x351e24386be95ab 0x35262e984830bc9 0x1a744b78ba90599 0x304618c8c109753) (w 0x2b56468896f15a9 0x25426a5c67b0e5d 0xcbc19f4d4d8ae6 0xe941cf8d2b112e))))) (q (q (q (q (w 0x6f42d188a10752 0xcbe2e785430a8a 0x35c6a38b551299 0x1afc0de85bf1056) (w 0xcfa1cfc32f0f4e 0x35c1ab84351a4e 0x16fc2de882b111a 0x220422c8873084a)) (q (w 0x6f419787a7073e 0x1014482432f8b9e 0x15241d2c487073f 0x22a42e885bd111a) (w 0x30f444b856f0bfe 0x22842a2860b1102 0x304a197c32f0c12 0x1afe2a483a9880a))) (q (q (w 0x2282446c3190839 0x1494290881317fe 0x2b4c4204d27865e 0x3644b787a70e7e) (w 0x1c4c384887301ae 0x1f4c0d286351a26 0x228429683571026 0x13bc19788590a72)) (q (w 0x349c44b86bf112e 0x16fc2e5882b1a8e 0x14e62dd88a9065e 0x6941a082f71695) (w 0x149429088131142 0x16ec454832f037a 0x20ac29c88810c16 0x30b443946358b7e)))) (q (q (q (w 0xd9c1b688410f4e 0x27f41c685eb1702 0x6943c2871100de 0x204c1fa84190fa6) (w 0x228429685a706ae 0xcbc0de85430a8a 0x150e1b68ae6871b 0x13dc38488fb1119)) (q (w 0x1516277854906ae 0xe342a281bd067d 0x172c4158635112e 0x14e4440860b0b7e) (w 0x34a42dd88a9065e 0x22c42d989d2837b 0x33cc3b189a50e32 0x10144b5432f894a))) (q (q (w 0x13dc52a8388871b 0x23c447a875e8a73 0x179450c8a148a8b 0x18d64d48ab48bd7) (w 0x274a39fc10b08a5 0x18d43b185b30e32 0x1e161b6856f156a 0xaea3d3c0730285)) (q (w 0xbdc4a64813834a 0x14602883809057 0x19d2420c3570869 0x129465d485995b2) (w 0x2206077813290e7 0xaea446c1c31665 0x15e42fa48978552 0xd5c4bb48a1894e)))))) (q (q (q (q (q (w 0x120c5f448a981ae 0x186c39048f586ae 0x26a632a818c92ef 0x2aaa309c1cd0c25) (w 0x15d42cc49d384b6 0x1c41c94a55879e 0x2fa620284cc9703 0x30b633a81cb144d)) (q (w 0x32ee2e9846b0bc9 0x344e07880f50c3d 0x17562ea82f90bcd 0xff44a84d2792a2) (w 0x34ae2e88ab49a53 0x351e2cc82350b25 0x353e64c8ad9059d 0x197a3fec47d0ff9))) (q (q (w 0x6f44524d518c66 0xf3c1e98388837b 0x35466a881d6914b 0x2e2a6a9c327067d) (w 0x125c64a4d55884a 0x16b42834c958c0a 0x35662b78ab51aaf 0x356e30d86a105fd)) (q (w 0x289a58dc07d1635 0x98c2834d5d81f6 0x1c31d4d5f84b6 0xc7430d400798ce) (w 0x7e217fc2ff0d42 0x7e0d284ef003e 0x248a31dc3571415 0x6b2350ca1506ae)))) (q (q (q (w 0x364513492386ae 0x17407a813498cf 0x358e07d861e9ac3 0xe5a6b2c4251081) (w 0xdbc6b3c61f11ea 0x35ae49288409ad3 0x7e40fe825503b1 0x35b603581fc83b3)) (q (w 0x227a6b7cb490f99 0x6bc0fd4d718b26 0xe1409a41af83f2 0x53c0bf4385888a) (w 0xe161c284349ae7 0xdbc30f4d75884a 0x21026bcc3971aef 0xc2c42d4d7b81ae))) (q (q (w 0xda46834d7d81ca 0xb9c48d4d7f86b2 0x356459b895485cf 0xc940cd822c966f) (w 0x6f416d82dd0642 0x360e1fa83929b03 0x36162a0853f1235 0x164a0ecc65f03b1)) (q (w 0xe5a6c3c3cd07aa 0xf9c07e4d898bae 0xc9c19d40418082 0x2eea6c5c7c101fb) (w 0x67c4734d8d8636 0xd2a6c7c1a5054e 0x1626b3c61f1ace 0xb8c2fc4d91812a))))) (q (q (q (q (w 0x19dc2784d938bb2 0x9fc13e867489e3 0x122c2418a489b2b 0x225e17c88969b2f) (w 0x246a6ccc3130675 0x7b2175c2cd05d6 0xdbc6bf4d9b809e 0x66c16c4d9d86a6)) (q (w 0x7342f880da9b3f 0xe3a06dc2d1059e 0x142a2f8c36f00c2 0x3e45b34da1839a) (w 0x8b60de822c96cf 0x280a487c1bd121d 0x6f42b54a03837a 0xc1e0de83068ad7))) (q (q (w 0x277a180c1bd0601 0x6f44fb49df837a 0x2ba60de8ae893ef 0x1be24bcc1bd12f1) (w 0x6f458446f9837a 0x2c2e0de8b0a9613 0x3a094c1bd0251 0x6f4425400f837a)) (q (w 0x288e0de8a229097 0x6200ac1bd0029 0x6f41844019837a 0x2ac60de8ab08613) (w 0x271a60cc1bd1831 0x6f462d49c7837a 0x31ae0de8c6a98b7 0x1e62625c1bd1895)))) (q (q (q (w 0x6f449f4799837a 0x33060de8cc0927f 0x2d12125c1bd0495 0x6f46874b45837a) (w 0x6f60de8a3e9a1f 0xbaa51fc3b10711 0xab417342eb855a 0x3ec1b7844485cf)) (q (w 0x183418589789b47 0x369e00787389b4b 0x36a63cf8d7d1045 0x2f425cbc61b172d) (w 0xc4c3f34bd186ae 0x3c00c87029b57 0x36be00c86ec9b5b 0x3c00c80150e09))) (q (q (w 0x354e14f8d529b63 0x2d7a130c30b04c1 0x546d34db3922a 0xcda6dac0191b4f) (w 0x36e64878db7927e 0x36ee00780190dd1 0xd0419d8321127d 0xc1c49f884e9b7b)) (q (w 0x1e5a427cdbd060a 0x329a6dfc81b01ae 0x16c415d4bb39766 0x3c00a8dae994f) (w 0x1e7c06b88229b5f 0x370e27784fa9b83 0x37163d480d71059 0x20946e3c0d70f41)))))))))) (q (q (q (q (w 0x5c00687ba9b93 0x37362a484fc9b97 0x373e06e80e30e55 0x2246e8c14f0459) (w 0x374e183816f02d6 0x375616281b11b01 0xcb6196832b0459 0x92a6dbc14f1b6d)) (q (w 0x10546d7424b829a 0x36ee00a8dba9baf 0x8b26d6c0151b59 0x15cc2cc43218642) (w 0x75e12d81d69bb3 0xe5a5b3cb8916ce 0x2dcc6648d13079a 0x129409680d509a6))) (q (q (w 0x1340c14b73868e 0x53c6dc4b89830a 0x33244878b889993 0x36e6664816a9713) (w 0x35da6edc3370522 0x2426bbc0cf01aa 0x59c19b83c5053a 0x36e6664890f1b72)) (q (w 0x982427c605109d 0x41c09f42618c1a 0x4041254ddd80ee 0xd04148890e8497) (w 0x24fc0944ddf8676 0xc166ef8311060a 0xc941904de18c0a 0x347e1ac8d1e8643)))) (q (q (q (w 0x22ec180832d1815 0x35430f4c0b917a 0x3d468f4de3819e 0x15dc2fb4de581e2) (w 0x37a600b824a9bcf 0xaea525c34b1495 0x18344e342398472 0xcb4516822c9bd7)) (q (w 0x36de4ef8db6945b 0x37b6306829f1405 0xcea6f7c5770b29 0x289c6cb4df1860e) (w 0x10c46f9c0d101b2 0x2b5c2204df5886a 0xd2c3654df786da 0x1f343068d529bf3))) (q (q (w 0x2d246e54d53915a 0x8326e5c0130336 0x29226fdcd150382 0x8dc0d64dfd8cc2) (w 0x347c30f8a4a9bff 0x277a525c35906ae 0x36f45748e01850e 0x1f542df87fa9c07)) (w 0x46408988649c0b 0x382619682da9c0f 0x9bc18082c50362 0xc0660585bf1c0e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,4612122919274128474134),(3,51509329287318229683920247373133037572),(7,119860593524869),(8,1035946675980648595),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,71951727107389222510579413653704220710),(18,10957829906074121445417),(27,13691822229),(32,2619680866042317520900),(40,126457663250575),(73,3137889),(94,4612235509265148338231),(95,155037179535383),(96,124824616366432827151122451),(98,1491011),(109,68629671273067622827868845546506887190),(116,8412530502476195242009),(126,140750106321055),(146,963870386419859607),(148,1153018273174143135),(164,13577312605488041033805),(169,104466222637203),(170,122060556427411),(172,855787295844065427),(174,9445746370773809004690),(186,126451421151299),(199,28317776298909169624835092882556359134184931999748),(200,77380144848956866029813934),(201,9445872500154570481852),(202,16980517069),(203,1153060607592603709),(214,10773348923201055662084),(215,732948758531360015135107252228),(219,8486502191785355886726),(222,71939646596761015184359593),(223,118757524660360),(224,1026919682631049348),(234,262460819745340580137078677510),(235,10847144917140509089798),(236,970634455073768626038872539142),(245,819750800968704134),(246,1035923583082487942),(247,1035927981531652230),(258,1400645875143065608),(269,1806001728584532012),(273,1261037034399776776),(276,10920927384338698674193),(277,11437445230550093045801),(278,102266259734690),(284,11363685274753373192237),(291,125355601207437),(293,67103500285674912476201107),(295,130306893258900),(302,1396146124410445839),(304,132506252124329),(306,128452426897000134244352014),(311,999899734335545494),(315,131401304367238),(322,13135613059886018494500),(324,1085494515534733448),(336,120958427021465),(346,11363649242107861958661),(356,414376251064090632),(362,1121523314164293729),(371,15237452002731642806327),(373,124833028297934009629335590),(374,126035017979635242799349786),(376,66498963782545536936198277),(383,37480611401557446362587180),(384,67102135312187349051629716),(386,1153060604170485919),(387,139100905914530),(388,1153021021282099345),(400,105015642783906),(406,860288145685758111),(407,563010433473847383),(417,80273342496835),(421,224307217989731),(422,15302434948),(423,896305396087570564),(430,841831266974935051541877407748),(433,13691822212),(434,131957436039342),(443,12027736550504854511622),(447,4612172462718655807548),(448,126457663250566),(450,846853755896435891037435772948),(453,8560329674634894049415),(454,1585329197751697495),(459,15053020595190753755202),(461,923326993851793540),(463,37783433377478385121108060),(464,932334193106534532),(466,4612235519711716933729),(467,986377388634980484),(468,4612194984565821677660),(469,7748182557097684346054754070642732),(483,8855504633851362640020),(488,1612345298024800335),(491,227056735150159),(493,846776247359185044),(494,128452427041132916653998094),(499,548888),(504,113260906021007),(520,8892371093253319286929),(526,1720443784716410942),(528,131956429430928),(529,4169428084752130916414),(548,1661854653530554376),(550,14966907031),(566,1585320401255948368),(569,454914145738424328),(572,8560081976655523029127),(573,15680241429891399680048),(585,126045163959114853190877234),(632,262474119626695511910847709250),(634,2810165),(668,3984951637365066612804),(673,1612350795918647383),(674,14130629346659406372886),(683,13429734148748914294828),(684,127005875314838),(685,13429788191944442740780),(691,1135039063399366828),(692,1080994217999302828),(693,633901471333153050184327233708),(702,13503521126143398363182),(706,131957436235950),(707,136897519493157),(708,596758434119235748101247860910),(711,1711498158918287452),(715,118759403757718),(725,9445818463007429492817),(732,1927607717301207090),(746,1711436585125765173),(752,1153058409375604889),(757,4612235516962333753426),(758,15385147558008279416877),(760,1477228511097069575),(768,9335137992517187502225),(776,1751936540138848260),(777,10920936392636995239961),(778,1769950938648330244),(779,1153058409375522969),(780,1715930838434857028),(781,1751958533056086060),(782,1823994134176776196),(783,1842008532686258180),(784,13135613063734913171476),(785,3481897),(786,10920936384940078211079),(787,990895284665180300),(788,1337586683192983560),(789,3547445),(790,1860016886029533206),(791,1724931989905735712),(792,3514641),(793,1769972931565568044),(794,36876406926329292692013126),(795,15237433991081509568534),(797,1878104410854039644),(800,2892057),(802,3514649),(803,3547417),(804,3219739),(805,3318043),(806,3350811),(810,3318049),(811,3350817),(813,3252517),(816,3252519),(820,2892073),(821,1261030437799796756),(823,3547433),(824,14499618272979467206722),(825,14794766178158820032578),(826,1783483730447679532),(827,14942340130748496445506),(828,1819512527466643500),(829,1842030525603495980),(830,1544795152240623686),(834,3350833),(836,84122572750871),(837,1387138925356941337),(840,1535757713060167705),(841,6936768500367971418221),(843,3137847),(846,3547447),(847,124826092304153396034289690),(848,1603468391099367460),(853,218259904036963),(855,3252551),(859,3023177),(860,180875837456452),(861,235850613440520),(863,4612194981816908390492),(864,56494340006370119087866555004787007494),(865,1135025313866244220),(866,129661795582611912733114394),(867,229256563826765),(868,307042076661112988414421516332),(869,1878068121400131634),(870,1945622115810689074),(872,2924887),(873,104466222489745),(875,37783101282026466973089812),(877,463926292795129878),(879,1860055373164896318),(881,4612145438921532686389),(883,80273342496875),(884,756685010740740136),(885,1026900988382969956),(886,1134987379439861884),(887,12950091770787864870978),(889,1080944183911415920),(892,105015844151461),(894,3514721),(895,963850593599782998),(897,819735405523927094),(898,1035908187637710950),(899,684627416702812184),(901,33249260383959851418828825),(902,3449189),(903,3481957),(906,14020088513050473963580),(908,3449191),(909,3481959),(913,2271899778577775274351287710793772),(916,14610325770565971460142),(917,1008886589873487968),(923,3481969),(924,810728206269186100),(927,999917878961758361),(928,107605761626495690282967060),(929,51177427936563469212387987540404125700),(930,136354073264332),(931,1116993323170717828),(932,1080947483116970008),(933,10921593956116212293649),(934,4612194980714644938793),(936,1715933587817988144),(937,1044962120432017577),(942,3137877),(943,1724912745834758166),(951,3800484194429417340950),(952,1035926876180766772),(956,8560329682331811217544),(957,119998505593084561080893444),(962,549501283859152983),(967,1153049059701104804),(972,1139534413065109649),(973,1080990366486618164),(979,972861642219069575),(983,8523427204028507168902),(988,7969961814377993781383),(989,86871217586308),(995,4612194981816908103728),(999,15053020599040051101762),(1001,13134545706772720951337),(1003,83572547723273),(1005,423386197889835030),(1007,563003283762225172),(1009,1032544755960121344578873106469),(1011,77380587588826833874288788),(1013,886454532439467932373360123940),(1015,1585329197751574560),(1017,6752319063033396625460),(1018,1540287703248216083),(1020,30528992813381748808515604),(1022,77380403053828803430383709),(1027,1337631218984419376),(1033,11363649245956354228265),(1039,1391671665264181284),(1045,851249055224209428),(1049,1035946675980673174),(1050,115461603292203209733185598),(1056,186923755388948),(1061,1153024870982107281),(1063,1139534413065167010),(1065,3468379716618840883220),(1067,14942340134597927993410),(1068,2150098843603716468584700197396484),(1069,8412706192895818137748),(1070,32039596730626465721270276),(1072,1477242806694608904),(1074,136349240836228),(1076,3394507171931082637332),(1081,12618009843414642122777),(1088,10330424396850718212115),(1094,1612380483202375781),(1099,1387177408666705956),(1104,1720442134777831503),(1106,180326282944580),(1108,1878056573977665561),(1112,1540287703718486098),(1113,4612194984565821653040),(1114,1950085029682266120),(1115,29319919527889374464344072),(1116,37782510954674965541232662),(1117,12148121733),(1118,103366241099909),(1119,210015110283326),(1120,188022797295638),(1121,14021056788619290443844),(1122,563012082607030308),(1123,210013029818430),(1124,3416421),(1125,34156213174253781957345348),(1126,1387141674538803225),(1127,1387141674270367769),(1128,3383639),(1129,26297162157935633918795784),(1130,3383607),(1131,2547993),(1132,18740379584583234373206036),(1133,2287643992258695602198),(1134,3416445),(1135,3121505),(1136,37783433354953239219109968),(1137,37783433354953239219109920),(1138,1765445692438265902),(1139,3456759802112509794809503356636015011421011972),(1140,855787294636171401),(1141,3210048751038095368212),(1142,1153058409375604951),(1143,2810137),(1144,1544786353395785750),(1145,1013432525396541492),(1146,186925366157403),(1147,1396149973036736534),(1148,186923151450132),(1149,3383679),(1150,3137917),(1151,846776246419480716),(1152,84122774044758),(1153,3121521),(1154,37783433377478385121067088),(1155,115465624137406452391788606),(1156,16644481148),(1157,1482876),(1158,141303955292256),(1159,105014904504479),(1160,1612349146651205702),(1161,4612194985664729186352),(1162,2810197),(1163,15790975944126590918748),(1164,188571747647508),(1165,1860053722890649650),(1166,3121461),(1167,1855536379099480096),(1168,2941271),(1169,10773209311612607176708),(1170,3416405),(1171,2892117),(1172,4612122917624860950560),(1173,1878030185027371028),(1174,210015110414430),(1175,3449173),(1176,3025572302003441532948),(1177,1121520016703086742),(1178,14094852763866106617878),(1179,100616656642183),(1180,131957435981998),(1181,3579082725450399875092),(1182,210015110414398),(1183,102266461036706),(1184,9187509969790390550692),(1185,14020088513050473570349),(1186,1724940787072729168),(1187,3023207),(1188,136901278269492),(1189,16711122996),(1190,563000534983155732),(1191,140749770711190),(1192,262470492037476332793191841836),(1193,2072628),(1194,1720437186975481918),(1195,508966136084504593),(1196,3416373),(1197,3800443658182332719124),(1198,2793781),(1199,1477224662806372369),(1200,2924885),(1201,3726683700737352171540),(1202,855784546259771542),(1203,3514709),(1204,1134990675491397656),(1205,1585320401323090000),(1206,8302007728899599098006),(1207,3383655),(1208,1153045214430691535),(1209,210013231210558),(1210,3394507171931082620936),(1211,1643872141999194156),(1212,1153054008375787679),(1213,4169459608299785142320),(1214,1950072384023330824),(1215,118207768879236),(1216,10939973686),(1217,17181941936),(1218,1396149423549374502),(1219,1391681012522254396),(1220,208915598639164),(1221,118757524668425),(1222,1873559574641508400),(1223,2150190453584585897409895756611588),(1224,1544788004811014224),(1225,2793769),(1226,2531625),(1227,886432171481282684980134993958),(1228,118757524570245),(1229,1008928926440472731),(1230,67707742001203571594543246),(1231,1540284404713799750),(1232,84122707066889),(1233,2271904730338006202848682145497134),(1234,3449175),(1235,999917328668999815),(1236,222657547345936),(1237,3449161),(1238,3579091739247529984008),(1239,31133418946813199999303688),(1240,4501428926438655279142),(1241,108210298332287599078989862),(1242,107606942578448361570664516),(1243,1477242806694625348),(1244,3023145),(1245,34156139261147556669079588),(1246,140750240481341),(1247,37783433354953239219011661),(1248,1589839396126556220),(1249,37783433305410893599178784),(1250,1387141674270367780),(1251,140753663090850),(1252,2793801),(1253,139102919516319),(1254,103366375375007),(1255,108210298300736012535848998),(1256,1396149973036736550),(1257,10920756244804012417049),(1258,2695479),(1259,15385147569556373078084),(1260,1724931989905834064),(1261,105015642619928),(1262,3121495),(1263,12685000866),(1264,3514711),(1265,2810167),(1266,824242304827154456),(1267,10920927384338698674214),(1268,1711436585461653596),(1269,13134568224770857803817),(1270,1585329197751713824),(1271,8855464076159572877366),(1272,188022797295686),(1273,1585329197751697440),(1274,37783433305411993916112928),(1275,633901471333153050184327495884),(1276,28412966863738020437475350),(1277,28412966809694825110355993),(1278,3514697),(1279,2695465),(1280,1477224662940590105),(1281,140749300842655),(1282,17181425851),(1283,4501514520122959978537),(1284,1265559329550417942),(1285,15385431333716292763716),(1286,12987016787982039646225),(1287,186923755470868),(1288,136903559774294),(1289,117658348167263),(1290,186923755470930),(1291,1585381974309830688),(1292,3121493),(1293,4612235516961729576980),(1294,14021056788618216439828),(1295,1391681010508726292),(1296,4612235516961729691668),(1297,102266460979345),(1298,9445854489604888641688),(1299,1787965337157812228),(1300,9445854489604217045089),(1301,1477219165248233497),(1302,67102135280663800927477910),(1303,1855551773201891348),(1304,210022760923230),(1305,136900472766504),(1306,125356405727284),(1307,84114183200777),(1308,125356539945014),(1309,14020088513049064480837),(1310,114861087508179586625601596),(1311,1477231810236170308),(1312,1477242806694625288),(1313,1157562005512388660),(1314,77682671415708311308050484),(1315,12101573072442370629657),(1316,14610298737421724516418),(1317,69288159468271280823698417563470020614),(1318,1878069770600349756),(1319,3023201),(1320,180326685605958),(1321,2531609),(1322,1657386791655301168),(1323,12545173116194677620756),(1324,14020088513050473963612),(1325,1481721664357302292),(1326,12752126013),(1327,1612349146651205719),(1328,1387137825643986969),(1329,3481929),(1330,2695449),(1331,180875166253076),(1332,229254348963860),(1333,92368640614409),(1334,29319845686869884097691656),(1335,2793753),(1336,1531277205123473476),(1337,20771479616327491572077834781940203566),(1338,26297162157928486757777430),(1339,3579082729298824962073),(1340,4612122915424696705049),(1341,1950087779065298969),(1342,3394570222325865824276),(1343,10330568524683177787400),(1344,136905372451004),(1345,117661570228358),(1346,1265540635704983572),(1347,1396146124611698710),(1348,1540278906014556182),(1349,12752167088),(1350,1261030437799796758),(1351,12752183319),(1352,10330415389651463372805),(1353,10920927384338228887560),(1354,11811676221),(1355,936845491127328910),(1356,29319919505397767626555414),(1357,1481701871268839432),(1358,963862685744357416),(1359,72543814246061062355009672),(1360,4612235508164965400596),(1361,2548009),(1362,118757523628041),(1363,8597155634077945364633),(1364,8523404687681248616600),(1365,1333091880732508185),(1366,1612349146651058246),(1367,15237506057473788264470),(1368,132503634845858),(1369,1477242804882251784),(1370,1720442135448969310),(1371,3137895),(1372,187472101801992),(1373,1607853794636169276),(1374,4612235519711112560676),(1375,1013428677844263110),(1376,1013430327178879174),(1377,423388948346355732),(1378,2941257),(1379,1612350795918393382),(1380,4169428079254236872726),(1381,13356163207),(1382,103366240018453),(1383,33551491928950896100589612),(1384,3984951637364395507720),(1385,8486475169635688054937),(1386,1860043277261791270),(1387,188570942341128),(1388,14647012062339038109700),(1389,30527590802285351592599560),(1390,1139523418284310668),(1391,20771479608898944531284343423091736617),(1392,1855545176266244144),(1393,118758464233607),(1394,463921344992690196),(1395,1612350795918647366),(1396,140749770719394),(1397,1612356293946564678),(1398,1535786853340037188),(1399,9445746394417134698655),(1400,118209782243481),(1401,9445818456959042117839),(1402,1153045214162190541),(1403,1153045214564933848),(1404,1153045214363582679),(1405,130857387212871),(1406,13134568224771730079753),(1407,1724940786938282032),(1408,118757524684933),(1409,1153058409979633880),(1410,1121528813870391512),(1411,140750240473255),(1412,1153054008375959714),(1413,1153024869572796561),(1414,127558851551271),(1415,127006345191599),(1416,123314603042287727034376258),(1417,104466222637215),(1418,103366240837765),(1419,515036255277526834930227658884),(1420,127558852092039),(1421,92919001432197),(1422,1477242804748034056),(1423,1026940575633997924),(1424,4612194984565083340848),(1425,17181409343),(1426,17180385341),(1427,17181368495),(1428,1135007721680199804),(1429,1612349146651090982),(1430,8191210148874180280465),(1431,202865264607240),(1432,4169428069906106163208),(1433,1612349146651205670),(1434,369333656914919432),(1435,115465624466195064988426334),(1436,1612345298226176038),(1437,136351724019863),(1438,8855121781692070961176),(1439,9298239956233342033961),(1440,792725353370058887),(1441,8855464055267173736489),(1442,846773498512949407),(1443,4612194985664728866833),(1444,100616455315606),(1445,563012082606768164),(1446,972878135497531540),(1447,138553766936645),(1448,12617996332616565071891),(1449,14610298741271156064322),(1450,17181311037),(1451,3023129),(1452,118208171507859),(1453,118209647992979),(1454,136351925542928),(1455,1540287703248683030),(1456,227057339318334),(1457,13577366650332836921392),(1458,12282224790),(1459,767611684168205080125381959686),(1460,1396149973036507155),(1461,14429905055),(1462,16644759735),(1463,122060220317767),(1464,117660563464278),(1465,871541827770187703703688110101),(1466,3579091739246321729556),(1467,1026918033095172228),(1468,84122706968597),(1469,1333091880732491801),(1470,1117015317564457119),(1471,29319919473846178935898120),(1472,1477224662806372377),(1473,11437229051169969717255),(1474,792728651904958600),(1475,1603343596529541197),(1476,67102319739095689500811399),(1477,1878069772278186061),(1478,17181409329),(1479,1117010915759415428),(1480,1585335794821365792),(1481,208924121587772),(1482,1711436585461653564),(1483,3910984495093021786156),(1484,140750106263615),(1485,208915598762076),(1486,1711436584052031547),(1487,210014908588079),(1488,4058720597062372016160),(1489,33853833920188962826453008),(1490,126035018141776923609833493),(1491,195720251220004),(1492,130881457447797740938911782),(1493,1135007168165814326),(1494,15385147569556373119044),(1495,1878060425020194884),(1496,972895729159970963),(1497,886453927976544622506294968343),(1498,131951059804241),(1499,1603340847884836932),(1500,25636462686),(1501,210013029646395),(1502,12148048020),(1503,1477234009393643528),(1504,123314344747334449559617602),(1505,15237433991081509568537),(1506,1391629878721429524),(1507,1265537886321934344),(1508,968378385771577503),(1509,972895723387936791),(1510,819752446477123600),(1511,1720442134375030846),(1512,23891632229),(1513,210014103388219),(1514,8892262985418564313228),(1515,89467521238411842771148808),(1516,15053047628335000698926),(1517,986391683158671500),(1518,1085495069048758447),(1519,981902380337037398),(1520,8560329690579020873862),(1521,13208332681418425835527),(1522,194069976875028),(1523,237502699651134),(1524,1585329197751713884),(1525,139104865722574),(1526,74961370777932934717628548),(1527,154486752968712),(1528,3579091739247663906836),(1529,4501501003276764282912),(1530,990904630581035153),(1531,8892267488468435869836),(1532,6493970066010503446663),(1533,194072191680574),(1534,131957436063918),(1535,4612194980717127966761),(1536,1603350193599430733),(1537,122060287959111),(1538,196269000245316),(1539,3456759802610970293228846808983953707041439748),(1540,136904768757913),(1542,136905372786904),(1543,1585320401456799761),(1544,100616454529047),(1545,4612194984565821636688),(1546,67102983763327300746215558),(1547,6198822165229935296552),(1548,139104395649186),(1549,1153054010859307213),(1550,972895729294188692),(1551,4169428079251954999304),(1552,126457663250569),(1553,123709487833241),(1554,4612122917624860639254),(1555,999917878961954969),(1556,118757524643973),(1557,7010550965365929853073),(1558,17613609726801645310645872814238875652),(1559,1657386790648406055),(1560,972864940955279495),(1561,1612350795918622799),(1562,34156213124709237045723168),(1563,118757524668551),(1564,1720437186371412047),(1565,68915708509051679579209860),(1566,1121527164670107745),(1567,3800484194429753286738),(1568,126041880375618785197236244),(1569,84122707042437),(1570,6752265023136403062824),(1571,9445818464103182475345),(1572,3800484172986658979881),(1573,140748361293969),(1574,1121527164602982497),(1575,1531274456344207385),(1576,61147003104704680988997221355635703874),(1577,56826646987983072070380302455355416580),(1578,1544791303614152742),(1579,4501514520123564343376),(1580,463926292459585556),(1581,855787295776981137),(1582,1477242804748099601),(1583,226504764604424),(1584,3137865),(1585,3984951637365200814100),(1586,186923352809492),(1587,14647012061239258005510),(1588,12617964804669589348377),(1589,1153024870847832212),(1590,1387141674270367764),(1591,1013422626436186257),(1592,18135842874288826065534996),(1593,1121520017173348568),(1594,1400676115538296870),(1595,118758598451333),(1596,126457663250599),(1597,1585381974309847132),(1598,1121523316177100897),(1599,936861434247258248),(1600,9445854485756463775897),(1601,1121520017173348505),(1602,1085480221950484616),(1603,180329101443140),(1604,1261025489527685137),(1605,999917878961578119),(1606,131957436039345),(1607,633893310382795283698187231382),(1608,210014103625815),(1609,886464203846024866999950450725),(1610,16980476129),(1611,12102036973995550097476),(1612,262470492037476332793527459884),(1613,563009333559541792),(1614,122060287959175),(1615,2924853),(1616,118761685901462),(1617,1121520012542263444),(1618,1544794052594778180),(1619,1387176309222187044),(1620,1842008535035191302),(1621,981897982155882520),(1622,1139534415481462938),(1623,262472003526792244406432153644),(1624,8191327264457945768071),(1625,15385134050509878386741),(1626,1040453574142976135),(1627,9187523510829600923783),(1628,1135032458006888515),(1629,1711436585126060123),(1630,1153058409979617496),(1631,15237433991081979469849),(1632,1013429776952729733),(1633,792726454291046533),(1634,14020088513049064284205),(1635,9150593984534481649812),(1636,6936750483770304618651),(1637,1116976830227726468),(1638,3579060193707159765014),(1639,1121524411662123108),(1640,195719848542244),(1641,484580037223544979833145699940831188074540),(1642,136349710721158),(1643,1540314091997552722),(1644,10330361346455935025169),(1645,252559716987521837668862312452),(1646,12752224305),(1647,1337631219118637104),(1648,549495783079452719),(1649,262463237744553761983627837444),(1650,1612345298024448007),(1651,1860047126156558374),(1652,302086991478316147971671343129),(1653,8412679160296561352741),(1654,6494015113553259995281),(1655,14093875484396838723671),(1656,136355548766289),(1657,1720443784515035223),(1658,1531292599292977172),(1659,972870438513459345),(1660,8560329699376254730374),(1661,1720506457684451415),(1662,4169459609949992108080),(1663,1657386792662081584),(1664,1720435537305329726),(1665,3468379729263694389268),(1666,1008926177124515936),(1667,262470492037476332790507159556),(1668,1139532215585275928),(1669,1477228511902687300),(1670,1477234009930588228),(1671,140749300940962),(1672,11363649242107862130708),(1673,15089828501747556081668),(1674,1044931881915957381),(1675,9445746396616157954201),(1676,140753394712749),(1677,1044962121572753543),(1678,119687567288493311217205314),(1679,32039854985039649364393990),(1680,130857386434599),(1681,11437373172956055117849),(1682,463926293131092009),(1683,517249969098023311461261407400700556984364),(1684,18777495616067495222851165422361100332),(1685,1720443784716410974),(1686,12617996332616565317651),(1687,9187491977934352736390),(1688,117661570228361),(1689,10920927384338698674184),(1690,4612194980717128302672),(1691,1603336999258267693),(1692,563003285909987383),(1693,968361341327933576),(1694,1860043277261791294),(1695,120958896783493),(1696,262472608284849956897687650308),(1697,1035949974583173326),(1698,1603338098971156521),(1699,1657386792661942317),(1700,208915598770267),(1701,1652879341253935148),(1702,18777597050402363529304283675741339692),(1703,4427119889657407211445616782257457991342301188),(1704,262474118076930293647676858374),(1705,9298172423682428731504),(1706,1878069772278227021),(1707,1612356293946564646),(1708,14094924823110016024614),(1709,4575269945379467411500),(1710,119989097627488584571437060),(1711,1612345298024652847),(1712,10330568516986596392967),(1713,123615875086332472095555588),(1714,186923755429908),(1715,462804790350098437299586940454437241536516),(1716,462804790350095957792730910852751919562756),(1717,229254953058324),(1718,10920688686960572833809),(1719,1135007722552606844),(1720,13577884562641187070032),(1721,855786744209129614),(1722,103375702624076643029925908),(1723,15089828504499086630933),(1724,2150158273491163044394182490865668),(1725,1531279404146532377),(1726,1026941673467609241),(1727,2150158273491089234898790004178950),(1728,12282331286),(1729,180333933264904),(1730,227056332455986),(1731,1657386792527716423),(1732,15053097165180512075842),(1733,1153046861550379108),(1734,210013029621815),(1735,421967748591690496340153399992239440052228),(1736,59847953106111429574983815),(1737,210013029638203),(1738,14610330271413866733609),(1739,14610384314611744227394),(1740,17181941950),(1741,1035923583082487951),(1742,32039855025573145724076050),(1743,12752183459),(1744,13208364209364596613161),(1745,1540278906819895303),(1746,1085491217402445983),(1747,8043708269822869651508),(1748,68917036850263168278495256),(1749,9445872508401713119380),(1750,981897982156128310),(1751,1135026966690889852),(1752,1035947774888738918),(1753,1535784103621312534),(1754,981897982156111924),(1755,7010546467264397566107),(1756,56825859963046335435931780),(1757,981897982156013608),(1758,1153024870982164642),(1759,819754098428919829),(1760,1008905282778824725),(1761,1603338098971279396),(1762,1080962876816883733),(1763,1026904284635504661),(1764,1026919681288339477),(1765,12282257558),(1766,13134644792563807584292),(1767,1008890439170834528),(1768,783720904035393691),(1769,76472675441733133778714769),(1770,6936800029963745149076),(1771,76170628652454438862200956),(1772,13577312601638340788271),(1773,66497930688322263789592724),(1774,761195758468890759),(1775,1153024870042583199),(1776,1139534412125585567),(1777,1842008533156143110),(1778,262470492369526734969022652439),(1779,1720442135448633391),(1780,8191345248066505703571),(1781,132506252140706),(1782,1085491216597139615),(1783,1657386792527462447),(1784,1153060605579870370),(1785,309517049787010571166262927366),(1786,6896328782290949126344710474342406),(1787,3800452665383399751688),(1788,126045569787484474801012786),(1789,70126110063690805182537894),(1790,10884056434532395089986),(1791,10773348932546904498180),(1792,103915728478370),(1793,140749770662050),(1794,1335348),(1795,1116993323573371012),(1796,824253300681728150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696128,get4 s2696128 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696128 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24865af89211671 0x1494605ccf90a2d 0x382e49c851299f3 0x1fca281c5030bed) (w 0x2d7a706c45f18ee 0x32962a484ef194a 0x1ed2527ca4f0b31 0x14944134e0f8212)) (q (w 0x384e13a89389c23 0x1bf44608b730881 0x1f2a5b9c42513c2 0x12742df80cb0602) (w 0x8b40a981228603 0xc6416c81db03c2 0x23044f08767117e 0x360407687471c0e))) (q (q (w 0xc2c16288bd0362 0x48e2e188af0876 0x54e50a8a1914b1 0x16fc18080cb0245) (w 0x38046de41239c0a 0x1ed43058327067e 0x328a180c4a51046 0x108c52147479c1a)) (q (w 0xa44413831915d2 0x383c6c0855905b6 0x108e21287471046 0x2e5a3a3c60b1c05) (w 0xb8c131823b8476 0x22fc49685e90bca 0x2524521c5d1090e 0x208c5b987590ece)))) (q (q (q (w 0xc0421187950e8e 0x3814091882f0196 0x108e70387ca8247 0x15bc20e8ab70a15) (w 0xc2c45e84229b7b 0x21940f082dc8847 0x22f42118dd501c2 0x2b0a211c5bf0616)) (q (w 0x290a6eac4a5090e 0x1b3c4b388fb0eb2 0x380a706c4870866 0x208c70688310bfe) (w 0x1f5421287470602 0x48e0918423105e 0x2ad42fa8c7d104d 0x108e48187148603))) (q (q (w 0x219263ec06d0f11 0x290a706c101020e 0x1b744f088dd0ece 0x36e2521c4a51182) (w 0xf6e18588bd07b6 0x1462707c48f0e89 0x13940f2821d17fa 0xd9c24e889b1712)) (q (w 0x234422288c116be 0x11941ab84350d9e 0x39406584250876 0x1fec1ed80e110ca) (w 0x11f4130830b117a 0x98445585491442 0x1eac07b8a43110a 0x10941ed80cb01ca))))) (q (q (q (q (w 0x21143e585d10ff6 0x10543a242618246 0x298c64348bd881e 0x2ff662a8c689487) (w 0x285262ac4b70e89 0x1e226d9c4251b66 0x9844844e158312 0x24264f08d7484c3)) (q (w 0x1a5434d89250c8a 0x4fc03e88649c2f 0xda462f4e199bba 0x17144484e1b87ae) (w 0x15bc575426184c2 0x3876080870295d7 0x173a70fc0e51779 0x982710c52d0c0e))) (q (q (w 0x121c69c42618b7e 0x1f403b86ec9a73 0x1bac08087c09c47 0x1b7e36f874e9c4b) (w 0xe22713ca271a39 0x301427d4e298b1a 0x38ae2b68512980b 0xe32716c9271429)) (q (w 0x12945184e2f924e 0x1ea42e88ce89463 0x31a43d64ce9915a 0x1c7436589e10ba2) (w 0x13bc6748ae70e2e 0x38c60e1821099d3 0x210c41e856f065d 0x37ba719c8471072)))) (q (q (q (w 0x25f43724def973e 0x38d6118859492fb 0x29f21d5cc990755 0x7442834a7d890e) (w 0x153c5394e378ae6 0x2b445528c6294e7 0x1094413877109de 0x20bc22f8a35104a)) (q (w 0x37740808738954b 0x38e622f8c771946 0x1ce40ce80770715 0x38e406580dd0dae) (w 0x2a9429287b518ee 0x117c710882d0a92 0x209441784251046 0x206c3ca8d39146a))) (q (q (w 0x209a1c5c2610246 0x14b4292882d194a 0x24fc4878a04954b 0x8543058a058522) (w 0xd02652c7b50faa 0x702122c129048a 0x38e611e8cf90012 0x209c305824503fe)) (q (w 0x10ec652819d0db6 0x1ed407b88250faa 0x2b5c5af41ff9036 0x280a3b8c8270ee2) (w 0x1dc458c8cf90402 0x1ed40ff805b0c16 0x3dc55287d50876 0x28d4091881b0716)))))) (q (q (q (q (q (w 0x1094130882f104a 0x8060ce8e3083ff 0xe2e21286db1242 0x1dc61088e390425) (w 0x248624784950031 0x20c413081ff1045 0x48c40d8d3904c2 0x20bc2de82611062)) (q (w 0x2bb4218412384c2 0x259c2d6891683ff 0x245e2a4843103fe 0x2a961eb86b31a19) (w 0x48a56bcc4b0ee9 0x48e130882f0b76 0x1d12130c25f0bed 0x24546d14aed82a2))) (q (q (w 0x4da48ac425142a 0x298c1c84bef97de 0x1c6c3b38906994b 0x15e422086e113c2) (w 0x3882483c3730956 0x12547074d0d88be 0x2d3c643838a9c1f 0x1b84531836d1126)) (q (w 0x7fa1c5c42516be 0x24846d341ff86ae 0x24943f14c87891e 0x10945af86db0dba) (w 0x359a3f1c4ef06ae 0x13dc6c3836f01a2 0x1c3439b8445086a 0x1d543ab88d1125e)))) (q (q (q (w 0x1c543f181ab0e9e 0xdfc2458357157a 0x35a255ec4250a92 0x259c39984451b0e) (w 0x1c2438888c911a2 0x318c27b80d101b2 0xdfc2458abd0b5a 0xdfe2a4842506ae)) (q (w 0x145255ec05f0269 0x385c6914d678ada 0x13741254d6981ee 0x1fec0a08e1909be) (w 0x32c06b87ab0497 0x19144b38d749b4f 0x35d6343868f11a2 0x78c67c4e19919e))) (q (q (w 0x38e631f81349c63 0x38725b0c31916c1 0x27744604e1d820e 0x262624384a51312) (w 0x30fa4eec6b514a1 0x24644584c3f884a 0x2de271dc42506ae 0x99c0f74e3d80b6)) (q (w 0x39060e182d09c7f 0x2c6c49b8ccb0495 0x24de4428b3b0f96 0x332e084860b0f7d) (w 0x259414889df066d 0x1f94721c3271c12 0x24dc665860b0f7e 0x250c64c85f6926f))))) (q (q (q (q (w 0x12a43a78d550ece 0x2abc36e89e10956 0x15bc5af878506da 0x5aa665c5d1084a) (w 0x82a0b9cddb02e6 0xdfc0ef88910372 0x5cc17b833513be 0x31dc26f8ccb1136)) (q (w 0x4ac1f3812301c6 0x3b430688ab0ff6 0x22143e58e0d00fa 0x142c16585f69bb7) (w 0x10d4367896f11f6 0x12ac25480f91a3e 0x15bc3c2836d1996 0x2e22722c5d1084a))) (q (q (w 0x1b5a5c4c291066a 0x67428f889106ae 0x7945c4820b08f2 0x50c26e8e451136) (w 0x374432803900ee 0x376c58d8da70496 0x211430688ab0f96 0x48c21287fb110a)) (q (w 0x92e49b812b07ce 0xdfc23e82f702e5 0x48c2128357122e 0x172463b447981da) (w 0x1efc08381010e56 0x1b5236bc24b0c16 0x39146fa8b791486 0x12a407c80fb1a3e)))) (q (q (q (w 0x1e141b68ccb0956 0x174409583e7084a 0x17262e4824a926f 0x50c0a080771b9d) (w 0x92c36b860b0b92 0x5cc19a820a8497 0x2b94564847d0386 0x1de20b9c0ed084a)) (q (w 0x6e40b9889b0a3e 0x1fec43184791122 0x9ec2cc41739c0e 0x139466183f50b93) (w 0x127423e81c30e62 0xdb45728ac9155e 0x1b5e212856f0f0a 0x1b5c44d81e305b1))) (q (q (w 0xdb45578c5e8daf 0x1ebc44d47798ade 0x1ec3c484090ef2 0x11e40b9889100b6) (w 0x4641938e070dae 0x1fec43180ed0876 0x5ce2e8860d1156 0x147c16882010d15)) (q (w 0x35c4488e171aea 0x240754201854e 0x18fa36bc0c3024e 0xbec09a867b1bf2) (w 0x233c02d831b063a 0x385c6ba82011a46 0x332c44d86d708f2 0x10940b98845054e))))))) (q (q (q (q (q (q (w 0x1fec43180ed0562 0x183445587ab01ae 0x48c2e8843b08ca 0x348a0b9c24b0f96) (w 0x120c34e83d71932 0xbec36c86cf0916 0x122c24189508f5f 0x5ce30581729487)) (q (w 0xdfc51087af0869 0x35c212854906ae 0x1b2c71c437f8ba2 0x19ec107834b00b6) (w 0xc740e182fb033a 0xb44467868b0636 0x385c6ba851f1a46 0x332c44d837f1122))) (q (q (w 0x174443180d7084a 0x21f23d7c123054e 0x221421d87e31c62 0x2e262de887a95cb) (w 0x2214076811915ca 0x1b5c23c8b888233 0xac43f2843b0232 0x21343df85d1110a)) (q (w 0x221430488830246 0x1e1208cc24b02e6 0x36dc44d8183093a 0xc9c5a4896503c6) (w 0x5ce2e887fb0f96 0x23a425b83650a25 0x3324100851f0306 0xcd4199889b1122)))) (q (q (q (w 0x332c1bf8291050e 0x211407b87af0f96 0x1fec431812302e6 0x182c3d5860d1156) (w 0x22141bf8b8882e7 0x20e43cf80f7109a 0x182444187bf1c86 0x4640b988850fca)) (q (w 0x22ba08cc1230496 0x22fa08cc119121a 0x1d9c0b9c5e9152a 0xa7c36e89e111ba) (w 0x1744252860f1182 0x80645784870986 0x802125c357122d 0x5ca100c11901da))) (q (q (w 0x1b3c4b388fb0eb2 0x10ec66380cb0866 0x129414f85d1084a 0x22bc24384c30c1e) (w 0x5ce10081190f56 0x22fc14f8a950bd1 0x130c30785d1094a 0x259c3ac86cf11f6)) (q (w 0x22bc24380d70866 0x4640918173084a 0x8064bb855682e7 0x101423cc9911161) (w 0x1ebe08487c88daf 0x1f2430487f71c85 0x1ebe30487a90f5e 0x3b425284050005))))) (q (q (q (q (w 0x23a66e58e428007 0x109436b85590f85 0x163451046d7890e 0x121c21285d119e6) (w 0x249447d86f7099a 0x1b5a48bc4330d9e 0xc252811911d2 0xe08c81730f5e)) (q (w 0x19e236bcd391085 0x23ec67d47af8caa 0x38cc41d86f5189a 0x109469c824b071a) (w 0x245a474c4870986 0x23a248bc487084a 0x1b5c08c81730c12 0x5cc30481190006))) (q (q (w 0xe2401e86c08007 0x2d3c4498aa510c2 0x298c36e8925084a 0x23a62de84050dc2) (w 0x3b446088ad0246 0x12940b9860907ce 0x19f24bbc1190006 0x1e141b688b10b5a)) (q (w 0x26462b784a50cfb 0x18244568559113a 0x134c031818a952b 0x249453186f710c2) (w 0x32a430f84350daa 0x11fc3e78d7f0cae 0x10141f38425090a 0x292c218406386d2)))) (q (q (q (w 0x18c26686f7124a 0x11046d180f906d2 0x10144c888e91182 0xa9c25283e7084a) (w 0x25dc54a884700c7 0x48c2128003115a 0xe0b986090232 0x3b407b8e431085)) (q (w 0x1fdc3e484a51586 0x245a4bbc0d7090e 0x102c26a4917894a 0x245c4bb49918312) (w 0x23a4460497781ae 0x22b443380ed11d3 0x18240018977094a 0x2a5608c812302e6))) (q (q (w 0x1ffc54a8e430f99 0x5cc304800312ee 0x23a254ac1230232 0x129454a884701ee) (w 0xc4bb8867115a 0x5cc08c81230c12 0x36cc2ee84f68007 0x232427783570fc6)) (q (w 0x4662128b5f0dba 0x5ce3fd8a030f95 0x1fec0b98a050f95 0x249c26641738006) (w 0x104c27647e38866 0x13342b68c4691d3 0x17442528cf30bca 0x281624a8caa924f)))))) (q (q (q (q (q (w 0x2a5607b80d71c31 0xb72572c5250b9d 0x38f456842038406 0x2c643b84c4798c6) (w 0x1dc629281e31c62 0x23441688b0d18d1 0x1dc62de87709633 0xdb452f8e2918c5)) (q (w 0x298c3b8889d09de 0x10d436786d512de 0x10ec2de8893169e 0x30046fe4c5f884a) (w 0x2ece251849f1766 0x3e468e81ab144d 0x46461f8c01180a 0x1c3c48a835709de))) (q (q (w 0x10942438a150daa 0x3dc2528ac2922b 0x330e3f68746980b 0x80c0a14cc990fa) (w 0x1d1a101cc0908be 0x46407682030f22 0x80c3f28e028407 0x80c3b88cc88407)) (q (w 0x280a101c2b10876 0x1f0c664cddf1c02 0x1e326bfc7ed19f7 0x30243c88da79992) (w 0x9d42b54ddb8a4a 0xcfc1a0830f13be 0x13cc6fcc29f1beb 0x33243df4dfd8fca)))) (q (q (q (w 0x35fe6bf8ddb0fca 0x50c065805b1669 0x376e22f8b359946 0x37b41b6842519d1) (w 0x1e443cb82a70f1a 0xd5c10184251bb6 0x35fc08c80ed06da 0x311e1ab8c468407)) (q (w 0x1524441852d1bf9 0x3b4101879f188e 0x13bc212836d0232 0x5cc00181231afe) (w 0x311e243824a8407 0x2264493c29f124d 0x16aa674c43b0ee2 0x1d6449345ab8a8e))) (q (q (w 0x23ec49286f712ce 0x10942438a150d9e 0x48c1588ce90dae 0x1b3c47d81730006) (w 0x259c3ac89250dee 0x80c6238487142a 0x198468e46d7884a 0x4645d98c3e99d3)) (q (w 0x7c4277891506da 0x1c3c367896f0246 0x121c2128a150daa 0x80e10183e70dae) (w 0x83236bc7711985 0x37d448ac1990336 0x2ece279852d053e 0x20f41bfc0f706fd))))) (q (q (q (q (w 0x21f444c88550dae 0x80c5d982b10876 0x5cc29281230006 0x27bc5a487c89987) (w 0x31a407681c30a92 0xdb408c8b3918c6 0x25bc46884f309de 0x10941ab84350d9e)) (q (w 0xac436b411981ae 0x4ac21d85cf08c6 0xc8c69187b68daf 0xc0e181833b0632) (w 0x1e3c631cd150381 0x343c19f821d04da 0x1a741588303127e 0x33e43f643038db2))) (q (q (w 0x1b5c18180130336 0x10d45d981191986 0xc212843b06ae 0x80c06b84f302e6) (w 0x280c3df41198246 0x249a181c29f122a 0x1bdc36788fb0006 0x10cc4b38759124a)) (q (w 0x80c06b8119090e 0x46236bc123084a 0x1b5c091820312ee 0x24546f6878c8233) (w 0xc0c2968d0d053e 0x34e441d42038a5a 0x1b5e501878c8607 0x245470185bd0605)))) (q (q (q (w 0xc101829f0a5a 0x1d1a101c11902e6 0x16f443d83038fd2 0x332c07689369767) (w 0x333c41d87a1111e 0x24de1f381230a56 0x16f443d8c090f41 0x4645d98203126e)) (q (w 0x1fa4701420382e6 0xc69c85bd1076 0x80e101811902e6 0x385c54a8b25059d) (w 0xc0c41d82a701ee 0x348a181c0d710f6 0x2a5470b82f71732 0x16f4181493781ee))) (q (q (w 0x80c08c81730006 0x249c4bb41198246 0x249437b86cf11f6 0x121c21989670eb2) (w 0x80c08c842501ae 0x2d7a08cc0030246 0x376c38e80ed13c2 0x224c5a7836d0a86)) (q (w 0x22b4292852b113a 0x80e2128d0d1812 0xe2a181c7ff1c05 0x109471d8df7146e) (w 0x343a1c5c35709e6 0x227461e89278b02 0x1ffc296829f0716 0xe2e1018887094a)))))))) (q (q (q (q (q (q (q (w 0xe2c4bbc5bd1125 0xc0c4238063115a 0x48c3d68203110e 0x18e08c81730006) (w 0x233a101cc5f1aa5 0x80c4238d23164a 0xac436c869d0c56 0x16f45a7420381ae)) (q (w 0xc2128203086a 0x18c06b811902e6 0x312c3e641738246 0x3dc42981890f16) (w 0x211a101c0d70ffe 0x221c25282030606 0xc091806302e6 0x359a031c1190007))) (q (q (w 0x1814442411986ce 0x31dc706417380c6 0xe2e53388608407 0x50c663805b0196) (w 0x130c212843b0406 0x1eac30188ab0f96 0x5cc261846106ae 0x2242101c0630876)) (q (w 0x18c10188538b82 0x28de35b85928407 0x22125ccc0970459 0x18c5d9c605094a) (w 0x2bb6576818298bf 0xbd2661c7610bf1 0xcdc4b2893f1b6e 0xa744e642f5864e)))) (q (q (q (w 0x25960c487890f96 0x1a2c6c9823705fd 0x25944228a9511e2 0x18ac37a876713da) (w 0x230437288d113c2 0x176c30183131156 0x1f2c18982f485ff 0xbfc07680f7108a)) (q (w 0x48c1018c5f02e6 0xb020b9c7fb00c6 0x10d44ae89630b6a 0x74c1ba8a748407) (w 0xc4c6ef87ca85eb 0x5ce0b980630ff6 0x356a17fc3191379 0x257617188f1846e))) (q (q (w 0xce62b183210671 0x5b24b2c36f0711 0x17fc03149bd829a 0x117c275406382e6) (w 0x19f62b7867c93db 0x249453189650d81 0xd5c21286dd0dc2 0x317e30f834a92cb)) (q (w 0x348a665c90f0675 0x2a5470b82f71646 0x2c8e4b787ea952b 0x69401282bf0d0e) (w 0x68c6c74ccf854e 0xbd607d82f49a2b 0x354e0d283571261 0x1b3c34e82e71a29))))) (q (q (q (q (w 0xafc0d18c5f0db2 0xa9c36c862b057a 0x317e487818285cf 0x359e0e5836f14e9) (w 0x13326bfc5bd0f41 0x36de23e8d8f9c5a 0x24943e786f70719 0x267c1b786c11952)) (q (w 0x10942028aa512ca 0x101c4af46c186ae 0x1094717843292bf 0x37d6192833a9bb7) (w 0x1c4c384866f1645 0x2c8e27781a509f2 0x80e1ab81a50405 0x27aa175c8d505d5))) (q (q (w 0x62466c4df792c2 0x1e0462587c099b3 0x16d44b14dfd8fd2 0x35a270ccd531c03) (w 0x10946a94d6981ae 0x36a714c2a701ae 0x4d40cf863d0cf6 0x4d206dc0710d16)) (q (w 0x1b94345864703e6 0xa9c4608d7513f2 0x7ce06b842501ee 0x36a4bec97d1181) (w 0x385c6ba831b063a 0x109407b82a71ad2 0xd5c70c40db81ae 0x36c0f94d75834a)))) (q (q (q (w 0x2f1e5e3813481b7 0x347a6cfcd9f1be1 0x38a406d4d1f868a 0x18ac387874081b7) (w 0xb426f8c6d90daa 0x30f270cc2a71c2e 0x1c44be4e298ada 0x1d02716c0d7094a)) (q (w 0xafa0cbc2c3032e 0x38be31587419a2a 0x2ac2719ca530269 0x8b271cc33d1626) (w 0xb9c2194e3b8136 0x3ec0e589f885cf 0x390e07e87ca9c7b 0x3b40fe8aa3059d))) (q (q (w 0x50413d831900b6 0xc4c4c1833b028a 0x10941538d530196 0x69421d84c308c2) (w 0x1b0417b82029aa7 0x211460c88ab1c86 0x205c3fd84251aa6 0x170c417420382e6)) (q (w 0x16ec3d583e70406 0x5ac1798ab08407 0x260c24b833b0fce 0x20bc6ba80cb0626) (w 0x13cc10188850b86 0x5cc40b87fb084a 0x80e2dd88530b76 0x16c4b28cd70285)))))) (q (q (q (q (q (w 0x1b041ab838b154a 0x214a179c405084a 0xf9c17986c18b76 0x1814442843b08c2) (w 0x80c5d986031156 0x1f2a101c5bb0f56 0x80c4a942f3864e 0x118602985168407)) (q (w 0x1ac2429c3070679 0x1bdc26646b19952 0x16ec451820292cb 0x188c38d87ea8407) (w 0x356266bc1a50d32 0x23ec6ac4d538ed2 0x4244a74d5992de 0x5ce0b988169aeb))) (q (q (w 0x2112705ce0b0a2d 0xcec18c8d6905e6 0x1ff624e87fc85e7 0x233a722c3231625) (w 0x19646ffc68b1bfe 0x391e65988288cb3 0xbca647c4b7191d 0x16ec101882f0626)) (q (w 0xe2c70d8de485e7 0x1014212807112fa 0x35c0b98ddb08fe 0x20bc5d988ab110a) (w 0x80c2dd88a310c6 0x170c17986050c06 0x544047874482e7 0x168a101c16b02de)))) (q (q (q (w 0x51a179c27104ce 0x70c08c41478c92 0xe2e68a82ba8233 0x13b202ec05d026d) (w 0x11c40a545a388be 0x11c60308a408297 0xfe41eb857515c1 0x25f64ff88608c93)) (q (w 0xaea520c5711a99 0x33540b74ae1833e 0x353603988649767 0x38726b3c0fb1acd) (w 0xd2442e4ddb8212 0x9160cc824490bb 0x29ca6cec3471b39 0x14f45204a738a76))) (q (q (w 0x2f62e880bc9483 0x2d9a4e7c1d1139d 0xfe470d4b67800a 0x1fae0d287ea9bcb) (w 0x37a2525c3451495 0x1c453f4de981ba 0x10040348d0694ff 0x292e52584349a0f)) (q (w 0x347a70dc8290245 0x188c3f54e1d8952 0x12c462a4e4992de 0xcb45968a2c98ab) (w 0x1b645d486ce965b 0xe24683838e9753 0x392e316863c9a0f 0x29d2726c1a3057d))))) (q (q (q (q (w 0x2ff607b8bfd0b6a 0x2b1e1b681cd158d 0x31524bec97d03f9 0x1cdc34c4e4f8826) (w 0x394e0a681669ca3 0x6f2020c0410885 0x89c2c082891a62 0x25644648196837b)) (q (w 0x2f1415f4197834a 0x3102113c2ab01e2 0x293c269428992b2 0x2f163208132949f) (w 0x2c2620cdcb1c11 0x5c60a881711982 0x12dc660c099030d 0x61c1f080b49a63))) (q (q (w 0x1543a94e098132 0x8b2718c5251c62 0x10042c94e5584d2 0x396654185149caf) (w 0x5c2652cca50c85 0xaac15e4171810e 0x10ac5c38a489cb7 0xaf272ec4430ef6)) (q (w 0x15b428c4e5f8552 0x23ec223893506ce 0x46449a4e6191a2 0x234447d88730c6e) (w 0x2f9a08cc4a501ee 0x37440c246378d3a 0xf8e1f183e104f2 0xc6c221842d0e81)))) (q (q (q (w 0x72c16380c5094a 0x39823a0c2a705a2 0xd546bc4be781da 0x11026bcc3930722) (w 0x1ca21a3c3470692 0x111c49a877b07aa 0x76630a81d88e53 0x231a02ec0f500b9)) (q (w 0x1ca449a844304c6 0x6940cf818e8e53 0x234447d8728831f 0x314153818e8e53) (w 0x10ac221418f858e 0x34b2731c4a91cc3 0x7144e84d2d885a 0x2540584e65863a))) (q (q (w 0x399e2f98d2c8163 0x2f625c1c0fb1705 0xc8416d4bd98cf6 0x7f44ca82c29cd3) (w 0x39ae1538812932b 0x39b60998a5318d9 0x61a220c5b30881 0x25c704817f1336)) (q (w 0x382621583969337 0x23544688741197d 0x1d0631f863d12b2 0xe42652cca50271) (w 0x16cc63a4a9b9536 0x145a63aca7505a2 0x1d0453f4cbf9c82 0x31d23a0c0f7094a))))))) (q (q (q (q (q (q (w 0x2ce25fecbfd0b6e 0xd6c27d4b39839a 0x3dc5fe41a7834e 0x36aa1adc1cd06da) (w 0x2a1453f44fb8196 0x2ff664c82ce950b 0x7a6d5c0cb0269 0xe2a00fc66f039a)) (q (w 0xa9c5c18d2d0636 0x2e0c5dd8d148717 0xa9c696838b0576 0xa3c116438b9772) (w 0x2e0e68c8568851f 0x19f63c285af0cf9 0x4fa3c2c1cd1ab1 0x1946894bbb80e6))) (q (q (w 0xd1c6968d629a33 0x17d4131857c9ac7 0x39061b48e5c8beb 0x6640cd8ced0035) (w 0x33b600b800d0026 0x35c26aec0f91ab9 0x32fa6b8c53b0a7a 0x187a65fc367087e)) (q (w 0x28aa72ec0d3019a 0x104c6554a2b86da 0x3d41ba84469cdf 0x2d462168b509ce3) (w 0x25bc55782cb0a15 0x35b61408d6c9ce7 0x19f2720ce41088d 0x186c33f4e75894a)))) (q (q (q (w 0x2eb61ab8bac9cef 0x258a23bc4770935 0x6941ab87f90b6e 0x21044b08bb692c7) (w 0x12742fd496186ae 0x39e616b84530632 0x31ca73dc57f0a21 0x23245d34e7d88fa)) (q (w 0x39fe2de888a974f 0x1f12740c11d08ad 0x35c0994e8396d6 0x20fc74188709d0b) (w 0x20d641a88269d07 0x155a616c1c51859 0xf3c22043b7876e 0x12ec1c043d187a2))) (q (q (w 0x2a0a220c45308aa 0xb742bf844b1596 0xb42225c5130a2e 0x3340698c2d15b2) (w 0x15244704acb854e 0x16f422986eb093a 0x121c2038d390dfe 0x302400d872b0de6)) (q (w 0x5041048cd501ba 0x2c6c14f85d10286 0x1f9469c87e09d0f 0x36e43fd860b08ba) (w 0x34e437f4db9827a 0x374305845d1b9e 0x3a1c6dc813f19aa 0xa4419d86d31636))))) (q (q (q (q (w 0x12f258dc319066e 0xd3c19f860b08aa 0x27c1128287074e 0x5840c1817f07de) (w 0x50418c8b1b01ba 0x50c03b807f1602 0x50c0a0807719aa 0x19144b389089637)) (q (w 0x68c1ac89309213 0x2c1e1368b069b73 0x2ba743c48d09cd 0xc9c6cf4e898142) (w 0x158c18885ee9d17 0x25c51188528623 0x158c1f882de8ac7 0x56c193811d030e))) (q (q (w 0x2ac419c415b8746 0xc940048e888673 0x22451180eb0056 0x107c1e38b830ad2) (w 0x32540ab85c10672 0xe8c0ad81550626 0x116c65685c3073a 0x123430284e91d0e)) (q (w 0x18040484155895e 0x170418987e702de 0x87c00b800d01d6 0x12342e1839d02aa) (w 0x18142578e8708b6 0x55e0b9882082ab 0x1f820adc17310ed 0x90c190832582e6)))) (q (q (q (w 0x325418989830676 0x2b420aac60502aa 0xd5c5db433986ae 0x260408e87b0878f) (w 0xf1a246c2c7109e 0x380a2b1c6b51192 0x5cc302848d0fc2 0x15a63028df4891b)) (q (w 0x2dc42b486051b3d 0x207c68845698626 0x15a60b985688bdf 0x180619385bb0f95) (w 0x18fc3338bd70269 0x35c24b81a5032e 0x18042e089531122 0x16ec3c4806b0c0a))) (q (q (w 0x180625a87ca832f 0x55445e860509d2 0x125c2b485bb032e 0x1eac2dd848d102e) (w 0xbc04841978b76 0x1302246c16d02d6 0xc1c6ba894f0222 0x25c4276841f0326)) (q (w 0x30640aa860509ce 0x56a0aac1970f32 0x65c2dd815508b6 0x554578832482ab) (w 0xe020aac497032e 0x64a0cbc3df002a 0x25c42dd87450626 0x181422d84e7095e)))))) (q (q (q (q (q (w 0x15d42fd4193892e 0x8c21c4325894e 0x1c0432380d50272 0x22c220fc6f7124a) (w 0x125e21283c70da2 0x25422b4c2fb15c1 0x166c0fb83b1046e 0x7dc13f8b9683ef)) (q (w 0xec011885c83ef 0x4cc09c84390866 0xee1a7844e8047 0x156a11bc173106d) (w 0x5222adc67b0e4a 0x117c58241498806 0x181630489c68807 0xb741368ae303d9))) (q (q (w 0x1b4622f8d0d05b6 0x1dc23ccc9df0675 0x116471047718b7e 0x28d45c088008fcf) (w 0x258c2d98840903f 0x214e2968914909f 0x1fa248ac29f1229 0x4c6054ad18a56)) (q (w 0xed451f4ae18336 0x1bbe37784ac947f 0xa9c06880d9000d 0x2b8e0688c66800f) (w 0xe02578c4290865 0x12d40c3845107d6 0x1e125b8c01308b6 0x1fdc0c38665093a)))) (q (q (q (w 0x9ec15180ad03f6 0x20ac0e6805b066e 0x50c0098cf70dd2 0x5c3c881410196) (w 0x12ec04f40ad801a 0x894009817f0306 0x182458d82a4813f 0x27c0b083370676)) (q (w 0x5043ff8487015a 0x1f943fd845d0b76 0x89410f831916e2 0x5c37f87b10a02) (w 0x1e4400689010026 0x23ec281891a813f 0x3fc21484330d9e 0xbec17c86330c72))) (q (q (w 0x74c1538487129a 0x1f9207fc5d103a2 0x16ec3ff80ff1266 0x5c37f87b10fe2) (w 0x1e4400689010026 0x3400b801310ca 0x58622e886481ff 0x3fa112c29d19d9)) (q (w 0xb3c4e881d3000e 0x27e15387dd013e 0xd5c2a485630725 0x25043fb86eb0812) (w 0x4c006801710a6 0x115207fc19b0332 0x50c02d839106ce 0x1fdc20487fb08ba))))) (q (q (q (q (w 0x1ffa281c791053e 0x16c3fd85bb01fe 0x66c0cc85030416 0x3fc112801a81ff) (w 0x1e44009800d002e 0x8962de87fa81ff 0x3fc3748cd70fd2 0x1bfc04f869914c6)) (q (w 0x344808013002e 0x39d43fb409f8f22 0x1e4460489150fca 0xa9c1b68a7481ff) (w 0x2ea2281c1cd084a 0x365c21980ad0632 0x32c0408db9144e 0x1f74651845f0286))) (q (q (w 0xbd40b987ff0fe2 0x3e40e68425054e 0x1ec4374850301da 0x4c006836d0f22) (w 0x1f92056c09f002e 0x5cc3ff80ad1a72 0x27b43f240ad813e 0x14e424e83f5080a)) (q (w 0x13bc2a48357092e 0x14b403186eb0fee 0x5c1b680ff0a56 0x1e443f88013001a) (w 0x27c05681730ffe 0x1274601409f8ff6 0x3fe1ef8380815b 0x360424bcddb0f75)))) (q (q (q (w 0x4c0068703043e 0x2aba10fc791002e 0x23ec2b7841d1822 0x5c19387ba8a07) (w 0xb5a29cc013001a 0x27c3818539092e 0x66c009800d002e 0x170c3ea409f8f22)) (q (w 0x27e04f8e04892f 0x14e648885bd0fd1 0x1ffc38d87651259 0x129c3fd85bb0a72) (w 0x14e604f836b0af2 0x7340fd806f0035 0xcfc374827b0546 0x17f437983191a1a))) (q (q (w 0x1c6c33787651a56 0x4c00680170e3e 0x27c2bc87910c16 0x1f942dd87ff0ba2) (w 0x2b443e845638a72 0x11422fecda11222 0x127425586ff1202 0x18e6009800d002e)) (q (w 0xdac60485630bf9 0xf2c1c086390af2 0x1f9422f85010026 0x87c3c8809f0a72) (w 0x4c006801710ca 0x87e08e87ba813f 0x39dc141453985be 0x17f62028d348ac7))))))))) (q (q (q (q (q (q (q (q (w 0x2f4a31ccbe50999 0x35c42747b18636 0x15b457d87ec9057 0x1ad44828c1314a2) (w 0x121c5d685490ba2 0x10140cd85bb0ffe 0x4c00680170dd6 0x4c006801710ca)) (q (w 0x250618e8a7290a7 0x230e1a9854f1185 0x2192112c22510a5 0x35c24b48538b7a) (w 0x1a1c724868c892f 0x13d627a8c6895a3 0x11643f0836d0671 0x13bc29880710b9e))) (q (q (w 0x5c3758501013e 0xce60f88013001a 0x349a57dc8ed15c1 0x95413f8d870802) (w 0x2a4c0fe838f0726 0x213c065814500b6 0x6943f887dd11ea 0x1ccc4fe87130cde)) (q (w 0x1e4438787571192 0x27ac38889671056 0x16fc39c83570a92 0xce43f68afb0b96) (w 0x1ffc2a4860b0b16 0x1bac11287e50b76 0xce6009800d002e 0x33e406b89610e09)))) (q (q (q (w 0x66c21d84250246 0x5c009800d0fe2 0x139c24e8d2a8fbb 0x23ec4b3843908fa) (w 0x35c1e387090e22 0x16fc29287390e0a 0x1f7437f84590b9e 0xd5c2dd87ff0a92)) (q (w 0x3411287e50c16 0x1fb23eec0170026 0x1e4404f8c090a4a 0x1f9419c87d10fba) (w 0x3400b86eb044a 0x1a4441542258026 0x16f41124339834a 0x1a461dd84e6844b))) (q (q (w 0x15bc2e884230b29 0x1c341e347dd8a92 0x387c3c8484f8eaa 0x89443249618332) (w 0x8960098017001a 0x113a57dc11d1659 0x42c4b64b1b88b2 0xe0c27b496d88b6)) (q (w 0x1c142928510965b 0xd3c2fd89550ada 0x122c46145fb844a 0xd3c48084569187) (w 0x30cc4a84b718876 0x8941a784549707 0x18720b0c16112fe 0x6ba067c0cf01aa))))) (q (q (q (q (w 0x147443240d58396 0x14441388364835f 0x2c6c29b42718a2e 0xce43744bb7896a) (w 0x3a439c87030673 0x1ba43dd8bb71a0a 0xe6c1d381e703be 0x1bac0b087070876)) (q (w 0xd3c1d08271035e 0x21920f3c58b044a 0xe8413881eb0a4a 0x79c2c58225069e) (w 0x9c40d7853683cf 0x162c112834f0742 0x1ce20f5c1e703c6 0x2ede06b85378b7e))) (q (q (w 0x1c454989931055 0x2f4e2dd86ec9327 0x2a4c33382890a92 0x1c45db85bf0e72) (w 0x79c0f186e903d6 0x1bac0b087070386 0xd3c1d08271035e 0x14e20f3c58b044a)) (q (w 0xce20f3c1e70632 0x79c38188650a4a 0x6bc37581610e0e 0x8941d0834f04e2) (w 0x16fc43241af8b16 0x6be0d781e78e72 0x1bac0f5c4870d7d 0x1d142dd85bd0dda)))) (q (q (q (w 0x8941cd83a1074e 0xce60d787050513 0x1d8c16c87191119 0x1bb43758d2b0242) (w 0x16f424e84b508aa 0xd3c58d84590b76 0x1c142b781610632 0xe8419c8d05035e)) (q (w 0x219411283a70736 0x1a7438d8d5282c3 0x1c411141af8d32 0x115c19cc0ed0447) (w 0x25c4ef4539869e 0x115c5b284be8d7f 0xe841a784c3043e 0x20aa10fc225074e))) (q (q (w 0x2ede06b85491be2 0x1c1c5db87470dd1 0x16f439c81110dd6 0x11642df86ed08aa) (w 0xd3c10f8d0502aa 0x8941cd83a70742 0x22fc153875e843f 0x16ec2df86ed0e72)) (q (w 0x12743afc45501da 0x8941a78b1b08b2 0x2ede10f870302c2 0x1c0c0b0834f0ebd) (w 0x1bb23afc225043e 0x6c24383090bfe 0x3a25ebcc0f099a 0x1c1437482710a3a)))))) (q (q (q (q (q (w 0x1bd447d89550bf6 0x10ec1a7858b17ae 0x101422e870702c2 0xe845db8d050ebe) (w 0x2f5e11283a70736 0x255446383251495 0x1bdc37a892511f6 0x13342438bd29497)) (q (w 0x23dc5b480f31496 0xa9c20286e70d3a 0x147458f4a4b81ae 0x231c382884104e2) (w 0x292c36c876912aa 0x1c1c5eb873901ae 0x162c25f875f08ba 0x87c3818161069e))) (q (q (w 0xe6c1d08bb71a0a 0x1ba225fc225074e 0x19143b485390bf6 0x1ce447b869b0d3a) (w 0x1174383812117ae 0x12fc22b803b01da 0x87c3818161069e 0x17c68f4121844a)) (q (w 0x10cc21c81350852 0x1a6c26389250c8a 0x35c47b88db0d2a 0xcec37c8340897f) (w 0x1c1c25f85368a73 0x129c22b8b7101da 0x3414090849d0942 0x1b9c10f8703176e)))) (q (q (q (w 0xe6c1d383a1069e 0x4864328161044a 0xcf20b0c4870999 0x6a4653421f8c1e) (w 0x9c225fc94305f6 0x16f458f45378a4a 0x210237cc5490bf7 0x1d7e2128a7f14de)) (q (w 0x3e468f86b91a0d 0x2f7a35cc42501f6 0xe841d381210952 0x2f7a525c2250736) (w 0xe841d381210956 0x1ae2537c2250736 0xdb41a186e71496 0xe6c0908bdf14de))) (q (q (w 0x39f411283a70742 0x32ac682845f093a 0xe6c0908bdf01ee 0x19f411283a70742) (w 0xe6c1d0812117be 0x280a1a1c225074e 0x18c2e781430412 0x1eec22f83430dd2)) (q (w 0x2f7c37380f71956 0xe8468280ed0242 0x82611283a70736 0x1eea1a1c2250e8d) (w 0x182c4a781ed1692 0x82438183430a02 0xe9c1cd83a11a0a 0x7b614480ed044a))))) (q (q (q (q (w 0x8262028bad13b9 0x210427e82b91479 0xd5c49288c911ba 0x35c6518caa8513) (w 0x259c42043438196 0x27ac68287110686 0x1ba21a1c35717fe 0x162c1a185378a6e)) (q (w 0x10942df8739069e 0x7b438286f901da 0x4845ef81730dda 0x8941d383a10736) (w 0xe9c1cd83a10bf6 0x312c26041ed844a 0x182c22f847d18e6 0x3414462801b1956))) (q (q (w 0x2ffc0d289570446 0xa2431f835703da 0x1bb42de86eb0a92 0x4845ef842502e6) (w 0x8941d3839b0742 0x1c1429b85bf0e72 0x152414486dd16be 0x1bb40f685bd0dd6)) (q (w 0xd3c2c58173084a 0xe6c1d0812117be 0x16fc39c8225074e 0x12bc64e401b90ca) (w 0x7b62d784448243 0x7fe2d785ad03fd 0x33430a43438bca 0x109427a88ce8983)))) (q (q (q (w 0x16c42db8aa089eb 0x34b2160ca1f0582 0x89a29bcb6719d2 0xa12113c0cd034a) (w 0x1352142c9251192 0x39ea2d8c3ff0912 0x73454345fb86f2 0x1b9e1538a848d73)) (q (w 0x1ba605b83e5015d 0x114a37cc28b13bd 0xdb463a47478972 0xfdc54c48c5839a) (w 0x392c09b44a38946 0x113a4eec05f03a6 0x4da227c51107da 0x2f8250fc05f007e))) (q (q (w 0x18a4549446188c2 0xde455f462980e2 0x30c06381669497 0x29be17c8c2c818f) (w 0x138a542c6071979 0x204a543c40d0c0e 0x364254cc2a715a2 0x2544ce899b04ce)) (q (w 0x8cc11882c29337 0x8ce08284548463 0x267626986411519 0x23445e18b0d088d) (w 0x2c943e34aa181ee 0x1b7c2f347c78fba 0xd0419f82f70632 0x17442a487c704f6))))))) (q (q (q (q (q (q (w 0x13b420988f28dbf 0x103464347c789ce 0x1f7622f87c70826 0x1f744f6849511e5) (w 0x14c23e3c45f0f8e 0x20a409187dd8b7a 0x14740a9882491e7 0x1f1c41685d111e6)) (q (w 0x20c422f85cf084a 0x54e611882102e6 0x23ce20a840f1b69 0xbc61ce849505e1) (w 0x2afe41686070f8d 0x321a568c1530f69 0xbc600580e305e2 0xbe0a2802f016d))) (q (q (w 0x182c0a984b305e1 0x34944104b0d88fa 0x6da5a4c5bd104a 0x209c5a48af3161a) (w 0x2468684031002 0x6de22f860b08fa 0x17aa178ca4b05e1 0xbc4410842503fe)) (q (w 0x152423e815308be 0x16f441281b7105a 0x209a0ffc60b1296 0x182c41281ff0dbe) (w 0x6dc416894b0b7a 0x7fe30586de836f 0x102417b84230b35 0xa43ba816f0502)))) (q (q (q (w 0x1744071854900f2 0x16f4412845f028a 0xbc607181b71296 0x1c3427b85b30bd5) (w 0x1744211ca590eaa 0x6de0db8c82961b 0x102413d802f0ee9 0x127462b88b307ea)) (q (w 0x1f441385d1036e 0x152417888010a4a 0x30242de882508be 0x2b42017cabf1296) (w 0x36d20dbc4d908fa 0x182c0a942f1892a 0x255c40041538f6a 0x1cc03b8775146a))) (q (q (w 0x328c0a180dd0e72 0x206c3f985bd08be 0x16f44128549005e 0x9ec57f85f8805f) (w 0x136619d83410632 0x24b439cc5751485 0x1d3c0d088fb1b1a 0x136417b87151696)) (q (w 0x281c30584ed07ea 0x15242e881b708be 0x209424e8153005e 0xbe40e88290b7a) (w 0x302430586df1c21 0x1ed20a9c5bd104a 0x48c41081b7896a 0x2afc01788011052))))) (q (q (q (q (w 0x1b4620186d0805f 0xbc41881b702ad 0x20020abcc81005f 0x1dd459081530502) (w 0xfd42de88250a92 0xbc416847d13da 0x123c479415382ae 0x55c01789ed02a6)) (q (w 0x182c3e385bb1062 0x1ccc2d68bae805f 0x54e2a48593120a 0xea0abc11d0f69) (w 0x16b6229811b022a 0x2944430806106ed 0x1c644d947c7880a 0x104c6da47f38d3a))) (q (q (w 0x321c27348f3881a 0x23ca4d9caf31836 0x23ce27384ed095e 0x26cc47984af05e1) (w 0xfd427542f195e6 0x116430582f091e7 0x26ce36f882c85e3 0x2094305882705e2)) (q (w 0x206a503c9490b7a 0x20041ad8abf9bd6 0x2b4601787950faa 0x20944a4860b1365) (w 0x386c56888270b7a 0x26ce5038821104e 0x140e28581c30a05 0x1bba028c3eb00a1)))) (q (q (q (w 0x2cb448843eb87a6 0x1d3c3aa896f0e1a 0x23ec180491189de 0x17f426688250dea) (w 0x10144a485d1090e 0x29641808824940f 0x1bdc37a88dd11f6 0x2b4603383928603)) (q (w 0x291c562cac50a15 0x2cb62908c3c95ff 0xc064a485d10601 0x121c4e0c9c10999) (w 0x2d9e4ef833c9693 0x1a4a5b8c2ad1859 0xc745cb4693833a 0x2fa25cbc5f90636))) (q (q (w 0x121c4a443018602 0x2f0e2aa8c98975f 0x15542a989850755 0x23743b285e50bd2) (w 0x1c7c38b871b0d3a 0x1fcc3b143ab8ba2 0xea23f9c5f70ed2 0x207425084a714e6)) (q (w 0x17443f9831d0636 0x734180882d1292 0x20bc4a48487105a 0x23d445083aa8753) (w 0x1c6c4928765090e 0x149c4128b330e2e 0x20741d486090b9e 0x20bc4a485d11052)))))) (q (q (q (q (q (w 0x249447a43a9839a 0x338a1d5c7170756 0x1c3c2aa82af034e 0x1b542f5891b05d6) (w 0xbae47a84270d9e 0xb4c6008bc3078d 0x1b6436a869d0e1e 0x69c42e4b3389de)) (q (w 0x1a5446486c71787 0x2ccc50a85b705a2 0xdc422a80ed05d6 0x121c1d5850906ce) (w 0x7342e88829103a 0x3822175c4ef1292 0x69c60088b11ac6 0x1dbc38e870913c2))) (q (q (w 0x20842528b3915aa 0x149c41284ef05d6 0x15e42bd86090b9e 0x14040e683a90f36) (w 0x20bc4a48829103a 0x152451a84f6834f 0x207433b872d0afa 0x20944a48c011052)) (q (w 0x1c544c281f685d7 0x19bc399875714b2 0x1c4c464870f0d3a 0x1744414881d05d6) (w 0x15d44a488250a92 0x68413f89ba83ef 0x17cc4df8c9885d7 0x2eb434a43a98ba2)))) (q (q (q (w 0x7dc2da83a9059a 0x15dc2ba8829103a 0x20942a4840505d6 0x128447041f79292) (w 0x15242e881f70902 0x20b42028949104a 0x209c2de856d165a 0x8220fbc82f034e)) (q (w 0x70c4a4851906ce 0x15b4596882d03ee 0x69c41385bd104a 0x2c0c41641f7905e) (w 0x20944a48549148a 0x2ebc1cf42eb8b7a 0x7dc1758c0d105a 0x25242e881a7104e))) (q (q (w 0x2d943da41a7905e 0x7de40d815782ae 0x281c41742eb834e 0xbae1758821094a) (w 0x121c69281571041 0x30342de8827104a 0x69c40d82eb105a 0x37ea0abc82f1292)) (q (w 0x15b41d241a7843a 0x15242e88525187a 0x2412175c949104a 0x17442438a591222) (w 0xbac413879b0a92 0x20044178949104a 0x20bc2de858b02ae 0x182429685ce85d7))))) (q (q (q (q (w 0x2004175882d073f 0xd0a0abc82f02ae 0x151445f42eb909e 0x25e414689de874b) (w 0x1f543da83a99406 0x20d21d5c82f0c12 0x14264a485d1083a 0x2e041ac80d51a3d)) (q (w 0x1a7433789ab16d2 0x196c28487690ec6 0x153c2a88b531932 0x207452c85e5104a) (w 0x1c420285d11052 0x129c2508949090e 0x29cc48240d5940e 0x142418d831d0be6))) (q (q (w 0x1d5447d89ab103e 0x128425380d50e9e 0x174440e8487140e 0x35640084051292) (w 0x24122a2c27f0b35 0x101450384870be6 0x20b440e8a730ba2 0x20bc4a4831d0756)) (q (w 0x128418046c78636 0xc0641789490902 0x582396c36910e5 0x129c49687670dfa) (w 0x20bc4a4857507fa 0xff418086c687fb 0xe92180c3ab105a 0x20921fec4a501ee)))) (q (q (q (w 0x23ec3ac850914b2 0x25242e886cf12ce 0x18662d986188d8f 0x28d42a48a1514b2) (w 0x6cc128476f904a 0x1b4c14e890f0112 0x26442a382f70eea 0x237437e85e50bd2)) (q (w 0x1dbc28487610ece 0x1ed422e879501aa 0x17443ea8d391042 0x25240ab84870d8e) (w 0x20bc1d5882d0602 0x129450340d583ee 0x20b441780d51042 0x1be442540d58756))) (q (q (w 0x2f9c3a7415795d2 0x277c38a82db04ce 0x7de2e882f70662 0x1dd40fb840909b1) (w 0x2ba4416854902ae 0x25242e887d51bd6 0x182c4d985bd104a 0x7de41780d51046)) (q (w 0x277c38a828d1059 0x280c46e833b05ee 0x1f6c3da86dd0632 0x7dc40d80f71182) (w 0x17443ea85bd104a 0x252401787950c16 0x7de06a8823105e 0x35441187d5157d)))))))) (q (q (q (q (q (q (q (w 0xc062bf8db4851b 0x20bc06a82f11045 0x2c8413d8a0285e3 0x23cc3da8c7308fa) (w 0xbc44168549036e 0x1f5422c85bd104a 0x354411860b1292 0x255c56b41b7905e)) (q (w 0x15243da87d506ae 0x208c30585bd104a 0xbc6417894901aa 0x20a417881231001) (w 0xbc641681b71042 0x306c247830113ed 0x127423983f509d2 0xc063ca8071104a))) (q (q (w 0xa343af8d7711a5 0x1c4180848b072e 0x25242ed8829103a 0xbc25584a90f2a) (w 0x7dc51a8825084a 0xbc429081b71042 0x208c41789b30c16 0x37b4400402f81aa)) (q (w 0xbc43da87d5005e 0x20bc2de80d51046 0x3565e284d4805f 0x6de033805f144d) (w 0x6120fbc11d0305 0xb42146c3370d7e 0xbc62db8429185a 0xc061b8836b1a3d)))) (q (q (q (w 0xf22198c45d0e7d 0xd4c53843ab811a 0x142628d85fa89b3 0x2c22fac5f50bf1) (w 0xf41bb40b180e6 0x133201ec3890726 0x1bd21bbc4a707ee 0xdf422a45fb9ab2)) (q (w 0x1be6189816e8d8f 0x164a39fc11705b9 0x364c18f475f928e 0x17442fc892d04c6) (w 0x32222fcc6770d52 0x277c31346a98312 0xf22313c28b1446 0x9cc050476f8842))) (q (q (w 0x9ce037818a8143 0x1dd646488dd1479 0xce01983c106c5 0x24941ab85490c41) (w 0x34c26043639192 0x130608581428783 0x39521e6c3cd07a1 0x115211fc2ef047e)) (q (w 0x35ca1e8cca11842 0x38aa310ca230646 0xfc40bf47958386 0x4d216fc14f05be) (w 0x98c6a543f194d6 0x324445f85f51b26 0x1fe23cdc5d10952 0x6c37947b58b66))))) (q (q (q (q (w 0x89611287f68de7 0x8ea3eac1731011 0x41c5dd423b85c6 0xb3c0eb82d08fb7) (w 0x22fc131892c83af 0x20060a781848fef 0x56a40dc627016d 0x2454112481d8b76)) (q (w 0xcc625c8330903f 0x156a411c2b10245 0xde4227455b8a76 0x1ee608687b8889f) (w 0x8ea0fbc32703ed 0x14f45ec423b8a76 0x128e1b484a2904b 0x1dea142c3570509))) (q (q (w 0x8740de477b868e 0xf8e1f283e2837b 0x27721f2c0d91b71 0xd1c720482781e6) (w 0x1e1f38006868f 0x17e2178c34905e1 0xf4c64c43499772 0x14fc723883e8bf3)) (q (w 0x35c41848298a82 0x3c379482d8f5a 0x20d60a8814d105f 0x13c66c284f10d95) (w 0x1cbc1cb84a90be9 0x103458f45f59b12 0x3cc6f1472f8826 0x2202427c139026e)))) (q (q (q (w 0x19c02f861f1bc6 0x43c395484f909e 0xb8c1674873820a 0x39c16242e585ca) (w 0x234e044816c9103 0x23ce194890f13be 0x31a469185f90885 0x110e07b88d511a2)) (q (w 0x17e625a869115dd 0x1bba2adc55b0b25 0x9d42c2469198ca 0x46c1bd818707e6) (w 0x65e0cb8b1a84eb 0xdee12d82630a15 0xa9c1678b250579 0x161624a8dae87e7))) (q (q (w 0x25c427684af1bad 0x109423e887909ce 0xc0a257c8410872 0x299409a43038b8e) (w 0xfca48ac06d18ba 0x12bc36c869d0c56 0x12be06b89150f16 0x2466212891916bd)) (q (w 0x172c2578303108d 0x171c5a7852d115a 0xc0e4a585bd1126 0x3b4257c9330f99) (w 0x1f32499c3030b8f 0x3dc423894796ca 0x3b449988791293 0x109459a43038606)))))) (q (q (q (q (q (w 0x2d3c2e5887906da 0x1eb4292889d0b7a 0x14942e588330606 0x2eda419c3030f5a) (w 0x172c082810f18ee 0xc0c3d6852d115a 0x298c64b49339066 0x24645af80cb0dc2)) (q (w 0x24cc43c836d084a 0xc0c3d6883301da 0x172c2928b4f113a 0x4043e643038b7a) (w 0x20b422f81451c46 0x172e40c890b0196 0x21e422c890d0b9d 0x2d3c18184c31232))) (q (q (w 0x246443c48338b7a 0x24ce2de8b4f08b2 0x20ce2e588331031 0x11644d9c90d15c9) (w 0x32fc63449bb8986 0x1b3c34e88d11542 0x211c42082a70db2 0x26ec43c8e31084a)) (q (w 0xc0c2de88931296 0x130c22f89b29377 0x20cc44e89bb0f5a 0x12bc2e5c8190b96) (w 0x173c4168932895f 0x242c261890d1812 0x18a419c8190606 0x2c643674933914e)))) (q (q (q (w 0x20b44848d650d36 0x242c49985e10f5a 0x109418185bd1126 0x211c43c894b054e) (w 0x12bc419889d0ab2 0x21e2257c8190b96 0xc0c2e385e11266 0xc0c4a487ac8607)) (q (w 0x12bc07685c710f2 0x12c457b43039032 0x2bbc1ef8dae895f 0x117c4b683310bf2) (w 0x15660848b648663 0x2d3c3a589ff1639 0x2cfc3c5806f0b7a 0xc0c2098415115a))) (q (q (w 0x1bc23989768b8f 0x103c4b8878b08fa 0x117c18185c71b5e 0x12bc1fa833110f2) (w 0x12dc2c2433188be 0xcc427689ed0962 0x130c48687cd08be 0x2d7c47782228663)) (q (w 0x299c5154473884a 0x12ac68f44af884a 0x16d453d45858952 0x69441589630db2) (w 0xc0c4a585c781ae 0x16f444983310f5a 0xcc670089308607 0x22322e5c0ed128d))))) (q (q (q (q (w 0x6243c545e192de 0x60423a849a8e97 0x78c225449b82da 0x20b618188ae9057) (w 0x20ce07b81cd1c31 0x1f3a446c5bd115d 0x24c46548d8f154a 0x219c4538b4f080a)) (q (w 0x20b444384a5084a 0x223444981a51126 0x20b444384a51c7a 0x20c41538819084a) (w 0x23be5418be0911b 0x7344168ccd110d 0x8ac18d88e69217 0x6940cf82a7114e))) (q (q (w 0x22c2486c8670346 0x24944f084d91a3a 0x357448686950d36 0x219c453890b01f2) (w 0x20b444382a705ea 0x20c440c81a3084a 0x16c344890a89b3 0xafc0fc87ad0196)) (q (w 0x1a644ac86230d16 0xa9c40c81cd0d2a 0x25e2344c4d91062 0x243617b890b8c12) (w 0x26840fc49338ffe 0x24cc4e2868d0c46 0x389c56a49338196 0xafc343835906a6)))) (q (q (q (w 0x1f343d689331262 0x1a2416880ed01ee 0x22b44578867114e 0xbd440c81cd111a) (w 0x20b44438831054e 0x231217ac4d9084a 0xa9c40c82f501f2 0x129469642f59062)) (q (w 0x34415f868711a2 0x1366153882d110e 0x1a2641684a5110d 0x10cc23f8d9d13e1) (w 0x1a1c34788d112ce 0x10944538931057e 0x1a24153882d110e 0x15b468044d989b2))) (q (q (w 0x23ec4f883670a2a 0x1484416888711a2 0xaea28ac689115e 0xb2c28a8687121a) (w 0xa9c45787ff0f9a 0xbdc54045158386 0x18ac16782bb0632 0x145446086e50d3a)) (q (w 0x227434482a7115e 0x24cc26c45159062 0x14544fc80ed0f9a 0x1eb41538425115e) (w 0x22b417a868903e6 0x161c40c8831111a 0x22bc2df8819115e 0xbd62028d8e83e7))))))) (q (q (w 0x2064716894b115d 0x211c2e5882d110e 0xbd44bb44d983e6 0x1bb406e816f08fa) (w 0x310c044830f1682 0x10946c082dd052e 0x12940f98847115e 0xbd64168887115a)) (q (w 0x2c06e8081027d 0x224c6db816e8a2b 0xa473485bd061e 0x10943ff80e3027e) (w 0x20b444384a5115e 0xb0f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,1135000023152279639),(3,767548818549701477222871900166),(7,119860593524869),(8,1035946675980648595),(10,119860593524871),(12,119860593524883),(13,80273342496881),(15,1072164276793168497290850508841),(17,6896712543703496529115799158464532),(18,10957829906074121445417),(23,1474612),(25,1613965),(27,13691822229),(29,67103352950414751847989380),(30,99143944944950097314693188),(32,6936816843473419098913175859511300),(40,15436669071),(46,10330568516987066195975),(49,141298586435671),(73,3137889),(79,10939588632),(80,927846537203146886),(86,118761684983879),(88,7674561691126296838279),(94,563001636642545719),(95,155037179535383),(96,124824616366432827151122451),(98,1491011),(99,103364227653772),(103,1823994134646661126),(106,29319845686869884097708052),(109,3911101587034133045273),(116,8412530502476195242009),(126,140750106321055),(127,126457864577158),(140,124830151204845509595815961),(144,1013430327178879111),(145,92915846799412),(146,963870386419859607),(148,1153018273174143135),(163,216057927393298),(164,13577312605488041173069),(165,155037515333659),(169,37783101322569310590861380),(170,16980385975),(171,140749770604689),(172,855787295844065427),(173,16980574422),(174,9445746370773809004690),(176,1585335794821480528),(184,68007944116079295816859781),(185,2072663),(186,126451421151299),(199,421967749017621098016838501415330152333316),(200,77380144848956866029813934),(201,139103322169497),(202,16980517069),(203,616563661100781970225081491660),(211,70126110063690805383864486),(214,10773348923201055662084),(215,1400681613432176678),(219,1787965337627672585),(222,72846340961480784500613289),(223,118757524660360),(224,1026919682631049348),(234,262460819745340580137078677510),(235,767611684168060962188527058950),(236,49183504813245866964854251157456994308),(243,80273342496820),(245,563012082741321825),(246,1540298698364862486),(247,1035927981531652230),(249,1134999473396310071),(251,999917327058460826),(255,9187491927350575947877),(256,277331515939669825596911108140),(257,74961518311344329976963220),(258,1400645875143065608),(260,563012082607071302),(269,1806001728584532012),(271,76171477301769266567545008),(273,1261037035473543190),(274,1966243),(275,30528586917451534510006291),(276,10920927384338698674193),(277,11437445230550093045801),(278,102266259734690),(280,1387137825576951828),(281,972895730300821651),(283,139102583701558),(284,11363685274753373192237),(285,490926998093725742),(287,105016045478050),(290,140749300867231),(291,125355601207437),(293,563012082607030354),(295,130306893258900),(302,1396146124410445839),(304,1720442132025958439),(306,128452426897000134244352014),(311,999899734335545494),(312,1080991469421576390),(313,1297059234885861385),(314,4868347824397788202099940827185287),(315,131401304367238),(322,229254953140260),(324,15385147566807593926709),(326,67102393544082534356435089),(327,8892168410377017901201),(336,120958427021465),(346,11363649242107861958661),(352,4612100382582011887636),(356,414376251064090632),(362,1121523314164293729),(367,62266690315175158430744720),(370,1396149423549374486),(371,1182078347345042901431586238473354616340889606),(373,563009333962252380),(374,126035017979635242799349786),(376,6287809445507697159080203708973060),(377,9445818463007429484711),(378,623994321547803678282141892695),(383,140749300031549),(384,3911173663870832648210),(385,138555177050236),(386,1153060604170485919),(387,139100905914530),(388,1153021021282099345),(392,1153060609002799277),(400,105015642783906),(402,1720437186572705854),(406,860288145685758111),(407,563010433473847383),(408,3726611635445726216212),(412,1261090912348741657),(417,1711436585126109276),(419,7221384604042931439805398318759940),(420,7748189982017836973216184903639094),(421,224307217989731),(422,15302434948),(423,896305396087570564),(429,463918594066292761),(430,841831266974935051541877407748),(433,1878069771674361876),(434,131957436039342),(443,193520556802127),(445,1612345296145604655),(447,2535581006945598152875551228338201),(448,126457663250566),(450,846853755896435891037435772948),(453,520008287440323353934787455263730085306409),(454,1585329197751697495),(459,15053020595190753755202),(461,923326993851793540),(463,136905372663977),(464,932334193106534532),(466,4612109404625277739030),(467,986377388634980484),(468,140753662918815),(469,8707854109071898083461),(475,13429734148748914237484),(480,14499438108649850052614),(483,195720318345317),(486,13209409044479287631951),(488,1035946675980648585),(491,227056735150159),(493,815244452159545492),(494,128452427041132916653998094),(497,517521505343009488080813179039),(498,369324309858295813),(499,548888),(501,262472306053458114634186285122),(504,10330933365181262250004),(505,93703115367434910857084948),(510,4612122915424159850521),(513,1121528813870391449),(520,8892371093253319286929),(526,1720443784716410942),(527,1589821248144351237),(528,131956429430928),(529,37783433377477285139677252),(544,8486475169634077294726),(545,562164084249966782458080325710832329916441),(548,1661854653530554376),(549,8892375605649710964902),(550,14966907031),(551,1044962121640239311),(560,8560329690579020873879),(566,1585320401255948368),(568,12101573072442370629639),(569,3800421121491558670358),(571,1135030266232406171),(572,31133418946815949248544848),(573,15680241429891399680048),(582,8117486230121823289488),(585,126045163959114853190877234),(587,139099159863317),(589,5111721878919974289472678047891596),(593,436896997912608790),(599,3800421129737895878676),(607,114859316620751259287593005),(608,972895727683575944),(620,1134999473396310041),(632,567659611894114294978831787170373013356594),(634,3210048753788418170905),(637,9445872508401713119253),(641,8377521586689236659721992630100038),(644,1085494519158989007),(650,6198795141982635294854),(667,465557787682868470582723969438175038078995),(668,140750106345637),(673,1612350795918647383),(674,13577312604387119833129),(683,13429734148748914294828),(684,12282224793),(685,61147003104704680988952183158996320300),(689,32038674262801896899411984),(691,1135039063399366828),(692,11363757328498919055401),(693,633901471333153050184327233708),(702,13503521126143398363182),(706,3911137633424411607046),(707,623977093801458327458975244368),(708,596758434119235748101247860910),(711,1711498158918287452),(715,118759403757718),(721,9445854485756329459865),(725,9445818460804647592017),(726,8191327264454925869188),(728,1585335794821341216),(732,1927607717301207090),(739,55528894308377),(740,1657421977235603536),(746,1711436585125765173),(752,1860078462707753061),(757,4612235516962333753426),(758,15385147558008279416877),(759,267425577478387965482737369108),(760,1477228511097069575),(762,8276168938333729681868740755030082),(764,9445746394417134674079),(765,1589832797781737510),(766,563012082607071326),(768,136354543165655),(770,136905372393634),(776,1751936540138848260),(777,10920936392636995239961),(778,1769950938648330244),(779,1153058409375522969),(780,1715930838434734148),(781,1751958533056086060),(782,1823994134176776196),(783,1842008532686258180),(784,6530877072654057218190),(785,3481897),(786,10920936384940078211079),(787,8117364618637360636044),(788,30527332484809677464608790),(789,3547445),(790,1860016886029533206),(791,1724931989905735712),(792,3514641),(793,1769972931565568044),(794,36876406926329292692013126),(795,170982246170686),(796,3579091739247529984020),(797,1878104410854039644),(800,2892057),(802,3514649),(803,3547417),(804,62128246087728),(805,3318043),(806,3350811),(810,3318049),(811,3350817),(812,960734561463161961629331169284),(813,3252517),(816,3252519),(820,2892073),(821,1261030437799796756),(823,3547433),(824,14499618272979467206722),(825,14794766178158820032578),(826,1783483730447679532),(827,14942340130748496445506),(828,1819512527466643500),(829,1842030525603495980),(830,62129319952471),(834,3350833),(837,1387138925356941337),(840,6896281737547621384237903067496468),(841,6936768500366360551461),(843,3137847),(846,3547447),(847,124826092304153396034289690),(848,1603468391099367460),(852,1261061223655587857),(853,218259904036963),(855,3252551),(856,1472713365590810630),(859,3023177),(860,11437445226701668032534),(861,235850613440520),(863,851269400686370959),(864,2072676),(865,1135025313866244220),(866,129661795582611912733114394),(867,1040450275608019079),(868,307042076661112988414421516332),(869,1878068121400131634),(870,1945622115810689074),(872,9187564039924893294742),(873,104466222489745),(875,1153018272502972440),(877,463926292795129878),(879,1152990231667728485),(881,4612145438921532686389),(883,26296165957179615255666708),(884,932341889620869256),(885,1026900988382969956),(886,1134987379439861884),(887,262472306053458114634320543810),(889,131951194325124),(892,139102986076300),(894,3514721),(895,963850593599782998),(897,819735405523927094),(898,1035908187637710950),(899,684627416702812184),(901,33249260383959851418828825),(902,3449189),(903,3481957),(906,14020088513050473963580),(908,3449191),(909,3481959),(913,2271899778577775274351287710793772),(916,1022572326136232493918474911748),(917,1008886589873487968),(918,12618009843415246102553),(919,8892357587952733921380),(923,3481969),(924,2535581008456939921856172757729324),(927,118209782268051),(928,262472607989607468980878123028),(929,51177427936563469212387987540404125700),(930,136354073264332),(931,986407080079646870),(932,1080947483116970008),(933,9297807599672186118169),(934,4612194980714644938793),(936,1715933587817988144),(937,1044962120432017577),(942,3137877),(943,1616854396015837264),(951,594282553745472044725884289164),(952,1121523315171057833),(954,15385147566807593812028),(956,4169428079254102523912),(957,14648255077280829849604),(962,15237519568273140015145),(967,1153049059701104804),(970,127558851878951),(972,140750240465058),(973,63473172377260798487650416222160789548),(979,972861642219069575),(983,1301598570319036460),(984,210014103363639),(986,30528439411059537521967124),(988,972895729294188679),(989,86871217586308),(995,54504960172517621447189610783989858345),(999,15053020599040051101762),(1001,13134545706772720951337),(1002,139102583586856),(1003,83572547723273),(1005,716156463324733575),(1006,1121528264248836264),(1007,563003283762225172),(1009,3579091739247664300052),(1011,1121528813467656361),(1013,108209781791927237838544937),(1015,1585329197751574560),(1017,4501501006573151379494),(1018,1540287703248216083),(1019,210015110283311),(1020,30528992813381748808515604),(1022,77380403053824401222656093),(1024,999903583431549070),(1027,1337631218984419376),(1033,11363649245956354228265),(1037,66498594654009828322672776),(1038,2072790),(1039,15570641059),(1041,99517144580183),(1042,33854018585804027250196524),(1043,3800277004653611393031),(1044,1878101112252096594),(1045,8892375605649710964905),(1046,16913277052),(1047,8855419053362740609158),(1049,31133049836272646025846804),(1050,8855365009064680710278),(1056,186923755388948),(1061,1153024870982107281),(1063,15090697696477651927065),(1065,125903880372356),(1067,14942340134597927993410),(1068,2150098843603716468584700197396484),(1069,8412706192895818137748),(1070,3911083585281550499844),(1072,1477242806694608904),(1074,136349240836228),(1076,3394507171931082637332),(1081,8265109703064537825376),(1088,846776246755074181),(1099,1387177408666705956),(1104,1720442134777831503),(1106,180326282944580),(1108,1878056573977665561),(1112,1540287703718486098),(1113,4612194984565821653040),(1114,1950085029682266120),(1115,29319919527889374464344072),(1116,37782510954674965541232662),(1117,12148121733),(1118,1117016417277452433),(1119,210015110283326),(1120,188022797295638),(1121,1711554783767044173),(1122,3800421122591674408982),(1123,210013029818430),(1124,3416421),(1125,34156213174253781957345348),(1126,1387141674538803225),(1127,1387141674270367769),(1128,3383639),(1129,990895283725615249),(1130,3383607),(1131,2547993),(1132,18740379584583234373206036),(1133,2287643992258695602198),(1134,3416445),(1135,3121505),(1136,37783433354953239219109968),(1137,37783433354953239219109920),(1138,1765445692438265902),(1139,3456759802112509794809503356636015011421011972),(1140,9445818456959310561485),(1141,3210048751038095368212),(1142,1153058409375604951),(1143,70126220897294128115941510),(1144,4575269945379467411493),(1145,8117427669032143896721),(1146,186925366157403),(1147,1396149973036736534),(1148,186923151450132),(1149,3383679),(1150,3137917),(1151,846776246419480716),(1152,84122774044758),(1153,3121521),(1154,37783433377478385121067088),(1155,463918595878543422),(1156,1932092070575652884),(1157,1121528810984194207),(1159,105014904504479),(1160,14056914439506230026321),(1161,4612194985664729186352),(1162,4169270419178391765009),(1163,563012082338553876),(1164,463918594938552340),(1165,1860053722890649650),(1166,3121461),(1167,1855536379099480096),(1168,123709890871443),(1169,10773209311612607176708),(1170,3416405),(1171,9445818464656629825698),(1172,4612122917624860950560),(1173,1878030185027371028),(1174,210015110414430),(1175,3449173),(1176,3025572302003441532948),(1178,14094852763866106617878),(1179,77377746101093620651335700),(1180,131957435981998),(1181,3579082725450399875092),(1182,210015110414398),(1183,102266461036706),(1184,2535581007851886648684505389809719),(1185,14020088513050473570349),(1186,1724940787072729168),(1190,563000534983155732),(1191,140749770711190),(1192,262470492037476332793191841836),(1193,2072628),(1194,1720437186975481918),(1195,508966136084504593),(1196,3416373),(1197,3800443658182332719124),(1198,4575269946479180365861),(1199,1477234008655208465),(1200,12148039704),(1201,454917441991286804),(1202,1873550777609060432),(1203,3514709),(1204,1134990675491397656),(1205,1585320401323090000),(1207,3383655),(1209,210013231210558),(1210,3394507171931082620936),(1212,1153054008375787679),(1213,4169459608299785142320),(1214,34155733378734739530481672),(1215,118207768879236),(1216,10939973686),(1217,17181941936),(1218,1396149423549374502),(1219,1391681012522254396),(1220,563003285574221846),(1221,118757524668425),(1222,1873559574641508400),(1223,2150190453584585897409895756611588),(1224,12987016787981905371153),(1225,454892702174330905),(1226,18135842865286575351300104),(1227,886432171481282684980134993958),(1228,118757524570245),(1229,4543789646985221825997339110736007),(1230,29319919473851127208026134),(1231,1540284404713799750),(1233,2271904730338006202848682145497134),(1234,3449175),(1235,999917328668999815),(1236,222657547345936),(1237,3449161),(1238,3579091739247529984008),(1239,31133418946813199999303688),(1240,4501428926438655279142),(1242,107606942578448361570664516),(1243,1477242806694625348),(1244,3023145),(1246,990895282786033804),(1248,37783433305411993916276796),(1249,37783433305410893599178784),(1251,140753663090850),(1252,2793801),(1253,139102919516319),(1254,103366375375007),(1255,13209264929289064030255),(1256,1396149973036736550),(1257,10920756244804012417049),(1258,2695479),(1259,15385147569556373078084),(1260,1724931989905834064),(1261,105015642619928),(1263,12685000866),(1264,3514711),(1265,2810167),(1266,824242304827154456),(1267,10920927384338698674214),(1268,1711436585461653596),(1269,13134568224770857803817),(1270,9445854485756463677593),(1271,8855464076159572877366),(1273,1585329197751697440),(1274,37783433305411993916112928),(1275,633901471333153050184327495884),(1277,28412966809694825110355993),(1278,3514697),(1280,1477224662940590105),(1281,140749300842655),(1282,8302030248547540205592),(1284,1265559329550417942),(1285,15385431333716292763716),(1286,12987016787982039646225),(1287,186923755470868),(1288,136903559774294),(1289,117658348167263),(1290,186923755470930),(1291,1585381974309830688),(1292,3121493),(1293,4612235516961729576980),(1294,14021056788618216439828),(1295,1261029338288168967),(1296,4612235516961729691668),(1297,102266460979345),(1298,9445854489604888641688),(1299,1787965337157812228),(1300,9445854489604217045089),(1302,67102135280663800927477910),(1303,1855551773201891348),(1304,1720506457483124823),(1305,136900472766504),(1307,1481746407194722384),(1308,125356539945014),(1309,14020088513049064480837),(1311,180326148710470),(1312,279808000370424893023302664236),(1313,309517049787010571166598676524),(1315,12101573072442370629657),(1316,14610298737421724516418),(1317,1040455223477985487),(1318,1878069770600349756),(1319,34156213124710336557350944),(1320,180326685605958),(1321,2531609),(1322,1657386791655301168),(1323,12545173116194677620756),(1325,1481721664357302292),(1326,12752126013),(1327,1612349146651205719),(1328,1387137825643986969),(1329,3481929),(1332,229254348963860),(1333,92368640614409),(1334,29319845686869884097691656),(1335,170158797070203461017491916287379673071620),(1337,309519165997544756919495245870),(1338,26297162157928486757777430),(1339,3579082729298824962073),(1340,4612122915424696705049),(1342,37782510900620224670908436),(1343,10330568524684251570196),(1345,117661570228358),(1346,1121528813736173784),(1347,75264524615086170844102863),(1348,1540278906014556182),(1349,12752167088),(1350,1261030437799796758),(1351,12752183319),(1352,10330415389651463372805),(1353,10920927384338228887560),(1354,77374462436532210884591636),(1355,936845491127328910),(1356,3800484175735572308009),(1357,2951794321361308139528),(1358,963862685744357416),(1359,72543814246061062355009672),(1360,124830151204843860328374297),(1361,2548009),(1363,8597155634077945364633),(1364,8523404687681248616600),(1365,1333091880732508185),(1366,1612349146651058246),(1367,15237506057473788264470),(1368,132503634845858),(1369,1477242804882251784),(1370,1720442135448969310),(1371,3137895),(1372,187472101801992),(1373,1607853794636169276),(1374,1261021641035644935),(1376,1013430327178879174),(1377,423388948346355732),(1378,1481744757457207334),(1379,13208377720164619575337),(1380,4169428079254236872726),(1381,540419908405385789073630399235132445892629),(1382,103366240018453),(1383,33551491928950896100589612),(1384,1477224662806241285),(1385,8486475169635688054937),(1386,1860043277261791270),(1388,14647012062339038109700),(1389,30527590802285351592599560),(1390,1139523418284310668),(1391,20771479608898944531284343423091736617),(1392,127558852722851),(1393,1787965339506745350),(1394,1153058409308422313),(1395,1612350795918647366),(1396,140749770719394),(1397,1612356294147891270),(1398,74961592098329422049042582),(1399,9445746394417134698655),(1400,186923150901267),(1401,9445818456959042117839),(1402,1153045214162190541),(1404,1153045214363582679),(1405,67103315912816914985115793),(1406,13134568224771730079753),(1407,279807698139001511263187812377),(1408,118757524684933),(1409,1153058409979633880),(1410,1121528813870391512),(1411,17181302951),(1412,1153054008375959714),(1413,1153024869572796561),(1414,4612194984565687418948),(1415,127006345191599),(1416,123314603042287727034376258),(1417,104466222637215),(1418,103366240837765),(1419,515036255277526834930227658884),(1421,1121520017173307590),(1422,1477242804748034056),(1423,1026940575633997924),(1424,4612194984565083340848),(1425,3984960646211910934569),(1427,17181368495),(1428,1135007721680199804),(1429,1612349146651090982),(1430,1121528814340202593),(1431,202865264607240),(1432,4169428069906106163208),(1435,115465624466195064988426334),(1437,136351724019863),(1438,8855121781692070961176),(1439,9298239956233342033961),(1441,8855464055267173736489),(1442,846773498512949407),(1443,4612194985664728866833),(1444,4612235510914549940284),(1445,563012082606768164),(1446,972878135497531540),(1447,138553766936645),(1448,1540282755445891091),(1449,14610298741271156064322),(1450,17181311037),(1451,3023129),(1452,118208171507859),(1453,118209647992979),(1454,136351925542928),(1455,1540287703248683030),(1456,227061969928302),(1457,13577366650332836921392),(1458,12282224790),(1459,1153025970024071330),(1460,1396149973036507155),(1461,14429905055),(1462,16644759735),(1463,122060220317767),(1464,2150098842696874520912291057254404),(1465,129661205300313452152299541),(1466,3579091739246321729556),(1467,1026918033095172228),(1468,84122706968597),(1469,1333091880732491801),(1470,1117015317564457119),(1471,29319919473846178935898120),(1472,1477224662806372377),(1473,487303126926414804873430394193598350737452),(1474,792728651904958600),(1475,1603343596529541197),(1476,136904230862944),(1477,1878069772278186061),(1478,17181409329),(1479,1117010915759415428),(1480,1585335794821365792),(1481,208924121587772),(1482,1711436585461653564),(1483,945823066162661891742953275436),(1484,6862963503626974273679),(1485,208915598762076),(1486,1711436584052031547),(1487,210014908588079),(1488,4058720597062372016160),(1489,33853833920188962826453008),(1490,126035018141776923609833493),(1491,229255355867172),(1492,12581143367518601535526),(1493,1135007168165814326),(1494,1878069771674361953),(1496,972895729159970963),(1497,9150575955842320924806),(1498,131951059804241),(1500,25636462686),(1502,12148048020),(1503,1477234009393643528),(1504,123314344747334449559617602),(1505,7220800292717316052492988931448838),(1506,1589788262325731348),(1507,14508622630532926236950536),(1508,968378385771577503),(1509,972895723387936791),(1510,819752446477123600),(1511,1720442134375030846),(1512,23891632229),(1514,8892262985418564313228),(1517,986391683158671500),(1518,1085495069048758447),(1520,8560329690579020873862),(1521,13208332681418425835527),(1524,1585329197751713884),(1525,139104865722574),(1526,74961370777932934717628548),(1527,2951785314162053398536),(1528,3579091739247663906836),(1529,4501501003276764282912),(1530,990904630581035153),(1531,8892267488468435869836),(1532,6493970066010503446663),(1533,194072191680574),(1534,51509734994936261081140763764432666646),(1535,4612194980717127966761),(1536,1603350193599430733),(1538,3579082729297818099732),(1539,3456759802610970293228846808983953707041439748),(1540,136904768757913),(1542,136905372786904),(1545,4612194984565821636688),(1546,67102983763327300746215558),(1547,6198822165229935296552),(1548,139104395649186),(1549,1153054010859307213),(1550,972895729294188692),(1551,4169428079251954999304),(1553,123709487833241),(1554,4612122917624860639254),(1555,999917878961954969),(1556,118757524643973),(1557,7010550965365929853073),(1558,2150098843603716459575852614696964),(1559,1657386790648406055),(1560,972864940955279495),(1562,34156213124709237045723168),(1563,118757524668551),(1564,1720437186371412047),(1565,68915708509051679579209860),(1566,1121527164670107745),(1567,463926293265350743),(1568,100616857968790),(1569,84122707042437),(1570,6752265023136403062824),(1571,563012082607071314),(1572,3800484172986658979881),(1573,140748361293969),(1574,1121527164602982497),(1575,1531274456344207385),(1576,61147003104704680988997221355635703874),(1577,56826646987983072070380302455355416580),(1578,1117016417612955807),(1580,463926292459585556),(1581,855787295776981137),(1582,1477242804748099601),(1583,8191129076934062063766),(1584,3137865),(1585,574473093641755076055350427813),(1586,186923352809492),(1588,12617964804669589348377),(1589,1153024870847832212),(1590,1387141674270367764),(1591,1013422626436186257),(1592,18135842874288826065534996),(1595,118758598451333),(1596,126457663250599),(1597,1585381974309847132),(1598,136349105725449),(1599,936861434247258248),(1602,1085480221950484616),(1605,999917878961578119),(1606,131957436039345),(1607,77379554463060768196911254),(1609,886464203846024866999950450725),(1612,262470492037476332793527459884),(1613,563009333559541792),(1615,2924853),(1617,1121520012542263444),(1618,2951794321361308123144),(1620,1842008535035191302),(1623,262472003526792244406432153644),(1624,8191327264457945768071),(1625,15385134050509878386741),(1626,1040453574142976135),(1627,9187523510829600923783),(1628,1135032458006888515),(1629,1711436585126060123),(1631,767592950577297070781524009010),(1632,8191286718314182787217),(1633,228706606628926),(1634,14020088513049064284205),(1635,9150593984534481649812),(1636,140748831080607),(1637,1153024870243909791),(1639,3800484172986658922516),(1640,195719848542244),(1641,484580037223544979833145699940831188074540),(1642,136349710721158),(1643,11474338740137988890665),(1644,10330613552982870097937),(1645,252559716987521837668862312452),(1646,12752224305),(1647,1337631219118637104),(1648,549495783079452719),(1650,1612345298024448007),(1651,1860047126156558374),(1653,8412679160296561352741),(1655,14093875484396838723671),(1656,136355548766289),(1657,1720443784515035223),(1658,1531292599292977172),(1661,1153047959786766438),(1662,4169459609949992108080),(1663,1657386792662081584),(1665,3468379729263694389268),(1668,1139532215585275928),(1669,1477228511902687300),(1670,1121528813467279513),(1671,140749300940962),(1672,11363649242107862130708),(1673,15089828501747556081668),(1674,51509734935509093791522631834990166022),(1675,9445746396616157954201),(1676,123615875086324775648419849),(1677,1044962121572753543),(1679,3911115110478472429574),(1680,130857386434599),(1681,11437373172956055117849),(1683,517249969098023311461261407400700556984364),(1684,18777495616067495222851165422361100332),(1685,1720443784716410974),(1687,9187491977934352736390),(1688,8301967182756440096913),(1689,10920927384338698674184),(1691,1603336999258267693),(1692,68725987008567),(1693,968361341327933576),(1694,1860043277261791294),(1695,120958896783493),(1696,262472608284849956897687650308),(1697,1035949974583173326),(1698,1603338098971156521),(1699,1657386792661942317),(1700,208915598770267),(1702,9150274191577006022788),(1703,4427119889657407211445616782257457991342301188),(1704,262474118076930293647676858374),(1706,1878069772278227021),(1707,1612356293946564646),(1709,4575269945379467411500),(1710,14647106643980540108804),(1711,1612345298024652847),(1712,10330568516986596392967),(1714,186923755429908),(1715,3210102794234831904775),(1716,391847256133115929),(1717,229254953058324),(1718,10920981420936351916049),(1719,1135007722552606844),(1720,202326246514768),(1722,1153022121666142361),(1724,446468079719961639672241948649216935002116),(1725,1531279404146532377),(1726,1026941673467609241),(1727,136899399024664),(1728,12282331286),(1729,180333933264904),(1730,227056332455986),(1731,1657386792527716423),(1733,1153046861550379108),(1735,3726679203736405557328),(1736,59847953106111429574983815),(1737,210013029638203),(1738,14610330271413866733609),(1739,14610384314611744227394),(1740,17181941950),(1741,1035923583082487951),(1744,13208364209364596613161),(1745,1540278906819895303),(1746,1085491217402445983),(1747,1153014424212275224),(1748,68917036850263168278495256),(1749,1261089810957910024),(1750,981897982156128310),(1752,1035947774888738918),(1753,463926293131091990),(1757,981897982156013608),(1758,4612194981814827728934),(1759,819754098428919829),(1760,1008905282778824725),(1761,1603338098971279396),(1762,1080962876816883733),(1763,1026904284635504661),(1764,1026919681288339477),(1765,12282257558),(1766,13134644792563807584292),(1767,1008890439170834528),(1768,783720904035393691),(1769,76472675441733133778714769),(1770,563003285573910548),(1772,13577312601638340788271),(1774,761195758468890759),(1775,1153024870042583199),(1776,1139534412125585567),(1778,62128246087688),(1779,1720442135448633391),(1780,999920074226868371),(1781,132506252140706),(1783,14094969864054763257903),(1784,12581165902558564524052),(1785,309517049787010571166262927366),(1787,12581165902559571255337),(1788,77380550699844485642526882),(1790,140752789995536),(1791,762659319474222659128772468740),(1793,140749770662050),(1795,1116993323573371012),(1797,1080991469421314214),(1798,1116980129031184516),(1799,136354543149262),(1801,131957435982015),(1802,1116971878934913049),(1803,1400667314545934356),(1806,32040039493017731109896198),(1810,8412404431376664789092),(1812,1121523866067132513),(1815,4828533303230471600638823159468897101288718342),(1816,9187518997881305768087),(1817,1391626030229389320),(1818,13577312605488510509093),(1819,13208377720165357772847),(1820,9445818437715709149343),(1821,6862963503626974257287),(1823,1035927981732978822),(1825,140754132893879),(1826,12617998495),(1830,11363433067675876753413),(1831,9150670551780159004831),(1832,3023159),(1833,846764151053377676),(1835,1657386792662171725),(1836,71939646596769812619509894),(1837,1387141674135879699),(1838,15089733919008555704326),(1839,1387141674538803220),(1840,1540282755714834454),(1841,188022595969046),(1842,1396146124611772457),(1843,12618072893808955547667),(1844,100616857993366),(1845,11363649245956488470569),(1846,18135916674775919785852948),(1847,72846082648514208631816216),(1848,12618036868861837647879),(1849,124825649622825273462874167),(1850,62129319977047),(1852,115460385735011465050636398),(1855,16710983780),(1856,999917328065290399),(1857,7181353014),(1858,1261037034869563414),(1861,1153060605110108319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696128 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ba28ac5150dd9 0x211c73a889d03d2 0x172e416888703e6 0x7cc42385870a29) (w 0x20b4443878b0816 0x2ca445682f50b96 0x13643d681f3108e 0x18243ff89c685eb)) (q (w 0x22bc0f9884705ea 0xbd60318cc883e7 0x385c4758cbf1a05 0x229c00181f289b3) (w 0x1e403986ec8007 0x109c2148d1e83e7 0x165a28ac4390866 0xc43c88af08ba))) (q (q (w 0x161e00188790d86 0x10e442083b910b9 0x1ad458e459786ae 0x20842df88768b97) (w 0x2f0a361c5c70d13 0x22da372c5b31802 0x346409c482180e2 0x12943fb482d8266)) (q (w 0x219e657892c9063 0x141a446c4051641 0x2efa2b9c5730392 0x2a2416748b786d2) (w 0xa3a475c8d511a2 0x28644f4428f8536 0x27cc5d686f6921b 0x17f405682089267)))) (q (q (q (w 0xe5c2ab8d48815b 0x26a432e45578e4a 0x95412c850a8e4b 0x13341d985e48a17) (w 0x337467f43b38912 0x155e33d8556928f 0x15124a4c31312f1 0x1240f7494b8aa2)) (q (w 0x25c60798abc92db 0x164c2cc82350ac5 0x59c0a78c5a8ac7 0x25e619487bc92ef) (w 0x277a1dac3b51475 0x122459049a18fc2 0xab418d82ec9353 0x41c71242ad8bb2))) (q (q (w 0x8b44cd86ea820f 0x1fa40bf814f029a 0x243a176c089020e 0x12dc58f45d98fd2) (w 0x12e458f44b18962 0xf8c05a44b78976 0x14e375804700a6 0x372418583db1875)) (q (w 0x3dc56183e38196 0x5cc44984870fd2 0x1fa41f144b98256 0x2ae055862087c7) (w 0xcdc0b18c2b13bd 0x127456180ed0156 0x121c04487e9065a 0x12c443d81731126))))) (q (q (q (q (w 0xf8c04584b710da 0x21b425c883b0256 0x22c258887b096e 0x2ae0448087093a) (w 0xbb40a680730dd5 0x22c25b84b102fe 0x21c05587a1020e 0x1bac06e80c882c7)) (q (w 0x1e84083809502f2 0x58a055c0870156 0x2243f480ab121e 0x288c0298b1e8157) (w 0x20040c38151029a 0x2ac043808b030a 0x14e3f48089121e 0x25c11689df1625))) (q (q (w 0x2243f4890f00a6 0x28bc349868a80a7 0x2ae34a88d512b2 0x10e412f83b512a1) (w 0x259c3ad85f7179e 0x1a1c347862b11f6 0x151c50d41638ba2 0x6744738251004e)) (q (w 0x274407981630d16 0x253417c80ab059e 0xc9c41d85d1054e 0x594449887b052e) (w 0x222c23e84911242 0xc6405c805310a2 0xbc06e87a10196 0x9e117846901c2)))) (q (q (q (w 0xf644a88de70e45 0x23ca05cc8bf0bee 0x1fa458f85d9004e 0xf22013c099029a) (w 0xbbc116824d069a 0x58e490841502da 0x259c37e83770a29 0x23dc34580f30d1e)) (q (w 0x20ec12880ab033a 0xc9c4ef8a230786 0x121c487832311e6 0xc6402987e91116) (w 0xc1c56e40ab805e 0x58c43d80ab1126 0x37407087a1004e 0x53402987e90196))) (q (q (w 0x59a013c0970132 0x1fa404b802713be 0x2c7a013c14d00a6 0x11d405983bb07c2) (w 0x1fa40b38169047e 0x126c0b9886c82c7 0x60402984b1096e 0x224c13480aa847f)) (q (w 0xeec24c887b0166 0x32c0b2823f092a 0x23cc029818102c6 0x58c06e80e10f42) (w 0x14c3f480270302 0xca44ef4027829a 0x1fa401380c70157 0xeec58f402780a6)))))) (q (q (q (q (q (w 0x30c1f0816908ea 0xa2c0c2817f0166 0x14c3f489df012e 0x3262061c027029a) (w 0x1332070c8c71872 0x1a7437e8e651a52 0x20ec07087690ece 0x2144445842716ca)) (q (w 0x2fa20b1c94d05f6 0x58c21989250dee 0xa74170888f101a 0x224c19b8a230546) (w 0x24841d6849910f6 0x32c24e8099163e 0x5fc23e8475005e 0x5b447f81670306))) (q (q (w 0x53401380c3018e 0x3722013c0530fd2 0x188421980af00e6 0x133408d86f7124a) (w 0x130c2438405097a 0x127404a80530fd2 0x30e1ce83990562 0xf24075824f0acd)) (q (w 0x21ec24a84150162 0x1bac029834d0186 0x162c2ed82b1004e 0x24942c689648187) (w 0x31e24384331442 0x372405883e10835 0x21ec4368cf3018e 0x162c06184b1096e)))) (q (q (q (w 0x127401386eb00a6 0x5fa058c5d10562 0xa3c14d814f0bb2 0x1fa40838073015e) (w 0x9c375809500a6 0x58e63d80b2820f 0x10cc49282a30dee 0x14c24381071b92)) (q (w 0x127401386eb012a 0xa8c05941078562 0x21ec0b4c41902cb 0x14c058888f020e) (w 0x2c601386eb012a 0x1bac04a805302d1 0xa8c0b14107804e 0x14c083887b090e))) (q (q (w 0x127401386eb012a 0x21b4243838c820f 0x30c25884b710f6 0x1d9c37e8107111e) (w 0x3ac37c40b18162 0x1cc3138a9e8187 0x14c3f480c3020f 0x126425d82b1012a)) (q (w 0x9c37584b70b16 0x1fa40834163896a 0x126425d809500a6 0x30c25a84b70b16) (w 0x21b425b849900a6 0xac4058889302e6 0xf22061c0270dd6 0x223c083c4170ac2))))) (q (q (q (q (w 0x12dc24c834d0186 0x2c4449817310da 0x58c44740b180a6 0xd340298499020e) (w 0x2c4212886d096e 0x32c61c85148187 0x1bd40b7892511f6 0x2d2426682f70dee)) (q (w 0x121c2d7849d080a 0x223c20b8164820f 0xe4029888b020e 0x12dc25a887b012a) (w 0x1bac058842510da 0x30e0618893004e 0x30c1dd86210165 0x109443684b70236))) (q (q (w 0x25402987e90162 0x1bca013c0270dd6 0x2bac55a40b18d8e 0x41e1578b708187) (w 0x312413d8b551531 0x596185802e82c7 0x8ea0b4c00310f1 0xe942f285e91062)) (q (w 0x2b0c5b987590ece 0x1ac5d1423b894a 0x8fe243843280d7 0x3012126c0d70fbd) (w 0x1aa127c0d7090e 0x14ec11a8e65130a 0x9466b8a9903f2 0x7340d28b231892)))) (q (q (q (w 0x15a448e8cc480d7 0x7be13681ee846b 0x29f431f85b71255 0x99212fc0d71d0a) (w 0x9742bd81d1139e 0x253c3cc425d863a 0x60c1f7817e84cb 0x47c08b86f282ff)) (q (w 0x13ac23a84ec822f 0x12402382d6823f 0x310414c8336808f 0x2202134c3270212) (w 0x18cc47241bb8376 0x15241ab8df684db 0x21ac43d880b1aca 0xa6e47d8cf2851f))) (q (q (w 0x10e2170c055030d 0x249452b42ed9392 0xbbe39e87330c56 0x3a183c0d719e9) (w 0xc0c443432386c2 0xe761f48d2e86c3 0xb643a98e130a25 0x17f21dac1e30a4a)) (q (w 0x16f441d83bb894a 0xed442388391086 0x121c4868a0e8787 0xf0c41b845d1b7e) (w 0x20e442185bd1076 0x16ec2df83b5108e 0xa743c78d0e8787 0x31746e68777033a))))))) (q (q (q (q (q (q (w 0xd8c36a86b50e1e 0x18c0018dbf1aca 0x20dc11b83571046 0xf0c22f84590f2e) (w 0x20ec41f8525044a 0xf0e1da88430b7a 0x23ec67980ad106d 0x121c2b689e90e9e)) (q (w 0x211c3058839187a 0x20ec29285bb15ca 0xf0c1da88430b7a 0xa044038d6c876b) (w 0xf26037897c8787 0xba1f0c5c70f2d 0xfa62e383e38b7e 0x16f41da883b1006))) (q (q (w 0x5cc1dd800287df 0x360a234c5bd1076 0x11f438885a313fa 0x16c51c824b13d6) (w 0x109401781450c16 0x20ec0b980030a92 0x11a441c845f0b7a 0xed440185bf0196)) (q (w 0x11a61f787971086 0x16fc0178df11ac9 0x5cc001854908d2 0x20ec42183b51006) (w 0x308c3db44698b7a 0x11a441b83ef0f2e 0x126e2dd884688eb 0x117423a8839015a)))) (q (q (q (w 0xfbc3cb8469106e 0xfbe2de883b1086 0x33ca234c11b0d8d 0x37c43d94475928a) (w 0x12c62a485591aca 0x894574815d0549 0x12e41908b0e8973 0x1e4112860b02ba)) (q (w 0x504081801b02bb 0x32c5a68145186e 0xed42df802f0962 0x255c3b544b187de) (w 0x1e4c305835702ae 0x15241da82250962 0x9ec11444b187de 0x212c1a0866f0efa))) (q (q (w 0xd5c6e682f70e26 0x2a9c4048ceb1696 0x1f5c59e81fc8453 0x3734389866f02ae) (w 0x8a43c981a506ae 0x182c2df85cf005e 0xfbc11285bd0962 0x15643e04229876a)) (q (w 0x16f411484b18f42 0x2cf4699422987de 0x182c0ab866f0fae 0x16fc01789eb0e26) (w 0xd5c2a48793044a 0x16f4114845f0f42 0x362a114c3ef076a 0x8943058b2713be))))) (q (q (q (q (w 0x10241b1898c8973 0x2ba4425827b0ee6 0x89417b85c70c16 0xed41f784b90a92) (w 0x12f611480d70b7a 0x22a41ab8a6b0b95 0x1d3430581570ee6 0xfbc25c8225097a)) (q (w 0xf8c11485bd076a 0xc0c0aa83ee8453 0x308c3e442298452 0x40c0ae86f28973) (w 0x2d346518c37028a 0x21d421283310196 0xd5c3d4845f0972 0x223c01781a50b8e))) (q (q (w 0x16f411485bf102a 0x223a0aec3ef076a 0x16f41da881507d2 0x1ea42ac87c88453) (w 0x1a82114c3ef0452 0x259c346870f090e 0x45c05844b98d1e 0x6dc2518a488163)) (q (w 0x24ca08bc0cd025e 0x3a043d9412f890e 0x17f4104849d06ce 0x3a2a104c819101a) (w 0x474620821d0bfe 0xed42de82090f66 0x1cfa104c22907de 0x1862119c23305aa)))) (q (q (q (w 0x121c1a18c4706ae 0x12f63d082d58a92 0x4441198b010161 0x1e32058c3ef08ba) (w 0xfa405883ef16d6 0x16f45b587c10412 0x3a401740b187de 0xc1a104c5c701d3)) (q (w 0x8ce546863f124a 0xbdc3238dab12ed 0x17444b585e90e02 0x14c243896b11be) (w 0x89411981890f02 0x224c3e0832700e2 0x21b4114840502e6 0x14e1f785bd0162))) (q (q (w 0x62450686691555 0xc3c62d87811686 0xb5c11081c3094a 0xc9c02980ed1cd2) (w 0xfbc112886d0f82 0x171c2de82290162 0x9ec1e4877c80a7 0xcc2119c98302ae)) (q (w 0x8ca198c9630b66 0xd5c0b481730bfe 0x2c411281a517fe 0x14c25883ef0452) (w 0xa6a029c3ef0b7a 0xc1c06b86cf018e 0x31e2e884a5084a 0x20243ea83bb1031)))))) (q (q (q (q (q (w 0xed42de8053101a 0x14e1f180b10452 0x4443dc8dcf0281 0xfe468540b188ba) (w 0x23d4654848b072e 0xa3c21285f10862 0x27f44b380b110d6 0x21341ab8dcd0e22)) (q (w 0x21ec40581a510fe 0x21ea058c5bf005e 0x2c43cf82338b8e 0x2c640585bf005e) (w 0xfbc05885bb110d 0x16f40298229076a 0x1f94302805382ba 0x10344fb40b19072))) (q (q (w 0x14440aecd2f0732 0x2c1430385210b7a 0x346f5422980a6 0x171c3ce428f80a6) (w 0xe740ae429b90da 0x123c007415d8c0e 0xf840174399892a 0x139c2068398873b)) (q (w 0x5741ce844d13da 0xa3c41d85bf17c2 0x14c29086070b7a 0xa3e2ed81f10012) (w 0xa3c1cec5bb0605 0x12741cc84e8851f 0x23441f888c10832 0x359436c86cf0c8e)))) (q (q (q (w 0x20343c9880901ae 0x8a422c857f0ee2 0x16fc0178403160a 0x2407686070b7a) (w 0x8a6029828f0b76 0x200c68687e7024d 0x2c029828f0452 0x1540ae400b8012)) (q (w 0x1f641d48124824f 0x49605880530c0e 0x32dc38181150f6d 0x14c290800b024a) (w 0x10344f641158162 0xd3c08288ef089a 0x454686846100aa 0x14c30385210fb2))) (q (q (w 0x1c1a08ac0b10016 0x279438341258b8e 0x1f044c987b282bb 0x31144c986ea8453) (w 0x7a40ae82290226 0x116471885170386 0x16ec2018b05024e 0x2c08a85bf005e)) (q (w 0x2c402985210b7a 0x2c6e58dea8017 0x1eca005c0b100a6 0x4563e081138b8e) (w 0x47e08f8a0509d9 0x1f6420681bd1a1d 0x249c2d44127853e 0x1f9c14f81270fb2))))) (q (q (q (q (w 0x20ec01785c71006 0x1484303800b0b7a 0x49e2df80b100a6 0x2c0938c090f2d) (w 0x2e02985210162 0x1682058cb0300a5 0x1b3c2a388fb1462 0x121c21284310bd6)) (q (w 0x1e5a093c5d106ae 0x20ec41b845d0412 0x49c1fa8d8e82bb 0x2c40ae8425094a) (w 0x16f441d80530a42 0x1b92058c00b090e 0x298c387839300c2 0x1824058412786ae))) (q (q (w 0x249c59640b180a6 0x2c0298609053e 0x126c05888030fb2 0x2c441585ce8163) (w 0x2c20aec0530a42 0x148457080530c0a 0xbdc58441bd80a6 0x66c5b5878d049a)) (q (w 0x2c2e7845d0896 0x148405885bf005e 0x1eb2005c1bd00a6 0x224c40c85c70c2e) (w 0x16f42dd81bd0016 0x14c29085bf005e 0x694198400b82ba 0x182400540b186ae)))) (q (q (q (w 0x182c572400b80a6 0x57623b816680a7 0x3982029c45900a5 0xa1c106419b893e) (w 0x31342b541bd83be 0x7a6290821d0b02 0x6946888c9f1b99 0x298c29b8d788413)) (q (w 0x190c1aa88d511a2 0x309409b8bef0c7a 0x3dc16380c50946 0x4cc46b81d68453) (w 0x31433b81170cc6 0x3dc25182a7058e 0x174c4e0411780be 0x250c693428f8902))) (q (q (w 0x101471484748663 0x34e4005434f8a92 0x152430c89e88733 0x16f44368c4706ae) (w 0xe642dd8169090e 0x343a1dac5bb02d2 0x21d4304829f03d2 0x5a400583b51a72)) (q (w 0x7a6292881f0b76 0xed63ce8c0910d5 0x207c3cf860b1b4d 0xbd43df43bb8a4a) (w 0x302440f82f590fe 0x7a41da85250776 0xfc00341e98a4a 0x1e15382cf059a)))))))) (q (q (q (q (q (q (q (w 0x24e4646850f034d 0x16ec25e87ac807f 0x1ea40f480530f3e 0x1e4436b41a78b7a) (w 0x69e0d38609053e 0x7a40d3845d1819 0xfe01f8270859b 0x16f42df8c3d059a)) (q (w 0x14940d3845d089e 0x10bc14442cd83d2 0xeee2a489d706c6 0x373c63b88730281) (w 0x117468d82cd00a6 0x69e29281e9034e 0x32c0a0810b0f7d 0x1c3427b85b3086e))) (q (q (w 0x15244f48755125e 0x16f443d8c0d1106 0x7a62de887b06ae 0x16c17b8b8d1a65) (w 0x19bc31581451026 0x373410487130196 0x43c37942cd834a 0xd5c16687c88793)) (q (w 0xa9c6068c230c16 0x1f0400585bf005e 0x308c3d98c230b7a 0x7a60d381e907c3) (w 0x255c43980790efd 0x8240658141028a 0x36a41ab8549054e 0xf8443d880b1106)))) (q (q (q (w 0x16f460681e908fa 0x36520f4c1a70016 0x2a4c4f3806115c6 0x18ac2b48897185a) (w 0x34406c87130cde 0x3142a4820909fa 0x6941ab82a7058e 0x2bcc737811e8413)) (q (w 0x1e8457c82090f52 0x182c2df85bd005e 0x7a43d287930f3e 0x1e7a08fc1a70016) (w 0x47e08f845d08b2 0x7a630483a90f7d 0x11f46d443e18fca 0xf8444182090496))) (q (q (w 0x202c43f800b09e6 0x47c4358425034e 0xd5c16643e19712 0x182c2df802f054e) (w 0x2c743b942cd8016 0x50c3d98b0b00b6 0xfcc15e80ed05ee 0x1b6434a86b50c56)) (q (w 0x162c1128d6506c6 0x1ad21f7c357054e 0x312c3b98b1d0776 0xd5c2c582250c16) (w 0x32c0a2805b0f66 0xbc166880907de 0xb36005860b0b7e 0xb343d282090f25))))) (q (q (q (q (w 0x47c00585bf005e 0xa12166c1a707c2 0x199c17b816f08fa 0x2046998adb0052) (w 0x6945018c4b04f6 0x1f2402d80b10196 0x2c40658c37028a 0x2c1411287a9102a)) (q (w 0xf8c0d3860b0016 0x1e32014c3e1059a 0x117c3c8860b0752 0x1ea410483e2859b) (w 0x117c16687930f4a 0x69c1f0800b0052 0x13c4254838a8053 0x18ac5c588d111f6))) (q (q (w 0x1af435a86b30d3a 0x192428c83670722 0xa04037840904d6 0x17443e08dfd1406) (w 0x140417b89df160e 0x162c11282c7018a 0x9ae212800b054e 0x1aac6548d970a29)) (q (w 0x3144928cb30696 0x10fc45f42cd858e 0x1d84167838b8722 0x102416686950d6a) (w 0x17443248dfd00de 0x10941538d671116 0xcec1a0831904f6 0x20342df802f04d6)))) (q (q (q (w 0x2c28085bd10da 0x69c1f0860b023e 0x100c447411f8052 0xa408f85bd0f42) (w 0x16ec1b0402987c2 0x41c16940298052 0x41e16380c5059e 0x47e2a483570ee9)) (q (w 0x334a135c5e312ad 0xf2422942d39a6e 0xd5c2a484228793 0xbec53743e18ba2) (w 0x114a1f7c2c7018a 0x1ad21e4c3c9020a 0x1d321f8c95f050a 0x2a2c017440394ba))) (q (q (w 0x100e3e487b30806 0x18ac3ad84870bd1 0xc2c01782a7057a 0xcdc0a082f70196) (w 0x69c00584030216 0x1744014845d181a 0x34445d688148807 0x1da43158761054e)) (q (w 0x11a4379440d917e 0x1274206802f1762 0x2c040a083c90196 0x2b43e4440d8216) (w 0x69c18c840d0833 0xa4005845d181a 0x106622e8418881b 0x9ec2a484871119)))))) (q (q (q (q (q (w 0x32c05883e28847 0x205422e810b0282 0x103420184190846 0xa422e8c0d034e) (w 0x10364da802e8807 0x154437a88fb01c1 0x238426683ad084e 0x32c24e84b70fc6)) (q (w 0x42c58081410792 0xb1c06284870f82 0x223c202888b0ba2 0x30342de80290806) (w 0x2c02070c00b08ba 0x7cc59f43c98216 0x262c082897d028a 0x2c45a780cb0282))) (q (q (w 0x224c0d28c0d115a 0x161c017845d0b7a 0x16ec07088190b76 0x5a2070c029034e) (w 0x100e07081f38b76 0xd0c1ec81270ead 0xd5c2fe8c4702a6 0x49e20284870a92)) (q (w 0x54e30483a90f79 0x21b4104841990ea 0x21c42df802f0b7a 0x69c00587e11012) (w 0xe6401440e181c2 0x1eb2070c40301c2 0xa400581731a72 0x49c3d4439981c2)))) (q (q (q (w 0xa43d281a70f26 0x13ec058440381c2 0x69c3c985c3005e 0x100c3d685ff09e6) (w 0x1ac43e3442381c2 0x342443083cb00c2 0x69405882850d6a 0xd5c3c982c7018a)) (q (w 0xc243c6442f88fa 0x1e4435a88610fae 0x10c4186863a8863 0x108c23e842f005e) (w 0x100c3d685ff06ae 0x1e4c014800b0a02 0x3843d48399034e 0x279a186c0e11afe))) (q (q (w 0xfbc732895f1746 0x225c34a86670d6a 0x12e411a82851cd6 0x69415385d1090e) (w 0x2c406c80d106ae 0x1e842dd87ad0733 0x162c3c987a50b7a 0x2c0d385bf005e)) (q (w 0xa601480e1061a 0x38606880d907dd 0x1ef2072c0e5005d 0x5441741a781ee) (w 0x1254490848f061b 0x108e361886c8807 0x2c32186c0190619 0x361c1c4442f8a92))))) (q (q (q (q (w 0x10c639986b507f2 0x2d4c52485751741 0xf661ec86ee886f 0xd8c6e682f71599) (w 0xd8e1ab88c9023e 0x68613f81a116f5 0x1f32217c487085d 0x2e5a21fc7c905aa)) (q (w 0x12841cb444b8ba2 0x17942a8844b094e 0x237447d884f1186 0x1bdc37a8647124a) (w 0x3145c889c30e02 0x121c2e88405058e 0x6844dc85448897 0x11362a788568343))) (q (q (w 0x6dc5e88b5309a1 0x3bc1ff870f0dee 0x25d449d86d5124a 0xb1c0628a0f10d2) (w 0x15d4539446186ae 0x17944a085f688d3 0xb1c06287590ece 0x259c3d884778ba2)) (q (w 0x1452247c6cf11f6 0x1264186449b924a 0x171c40544918922 0x294c15a449f90f6) (w 0x289c0db84a39522 0x236c21b80ef01e6 0x101415382c7018a 0x35c230847f090a)))) (q (q (q (w 0x128e03384a2886f 0x15340d482ef0b25 0xbbe52486750aea 0x191402f869b03ad) (w 0x198456c8e8517de 0xc6c18e84a305de 0x1184242847f086e 0x35c15382c7018a)) (q (w 0x35ac34a42ef880a 0x2b6451381d70852 0x10de16380c50cc2 0x2af2230c7b51261) (w 0x22a456c84370c7e 0xc6c18e88f10cea 0x35c15382c7018a 0x27541c944378352))) (q (q (w 0x12c6079805f11ee 0x21041928b8710b9 0x1a7449288c90ed2 0x1adc61743258d2a) (w 0x27440988cdb0726 0x12c41928b69059e 0x101416380c5086e 0xa9c06b846105de)) (q (w 0x37f2167c4610356 0x171c40a42ef8312 0x191409a4325911e 0x34c25144378d36) (w 0x12c67198d108947 0x2b6416888d70445 0xb1c0628675185a 0x32fc55044b7854e))))))) (q (q (q (q (q (q (w 0x13d4467868711aa 0x19425844b9854e 0xebc2cd44b181a6 0x15d464c43af93d6) (w 0x113e227803e897b 0x22b2273c6090751 0x171c3e684e7059e 0xa9c2808893169e)) (q (w 0x35c45387ff0016 0x16f41f180290b76 0x13a65e28b90859f 0x23da275c3531931) (w 0x109c5248c9915b2 0xddc2f285b90aa6 0x1a7416380c50ba2 0x259c3ac89250dee))) (q (q (w 0x1a2c0d482a7056a 0x35c50786d90c56 0x2b416744f1890e 0xfa61f4802889ef) (w 0xfa43d984e71029 0xbc227bc4f7001a 0x233c2b4823f05f2 0x18f44ac892511aa)) (q (w 0x35c15382230c7e 0x127418e89b085e3 0xf8c15385af08a6 0x8d433a44fb8016) (w 0x93417c83ef09f6 0x2c1f182a70b5e 0x2b6417384870052 0xbc407680ef01e6)))) (q (q (q (w 0x222c40680d7090e 0x314280801d09ee 0xf8c167800b058e 0x62441042e78052) (w 0x1f0424e80270f02 0xa406b80ed08a6 0x29a2013c48707c6 0x88c178863f06b2)) (q (w 0x203406b8487004e 0xb3c1f1800b1116 0xb9c1f480278052 0x2b4606881485e3) (w 0xb3c173802705e2 0x30342278c3c804f 0xf8c15880270a4a 0x10e45cd84ea804f))) (q (q (w 0x31406b84870bda 0x237449282a7058e 0x1da42fb892d0942 0xb9e2e886950d3a) (w 0xb9c16880ed08ad 0x2aa41f685170386 0xac4095803f0796 0xfe2b684c3054e)) (q (w 0x2a173cc630379 0xb3c1f18029007e 0xb9a013c525004e 0xfe10e81df050e) (w 0x9e29280271879 0x9c304829f1a1d 0xac4292881f007e 0xe643f4402787c6))))) (q (q (q (q (w 0x162c27387f10fa2 0xa41f1800b022a 0x33643208990822b 0xddc236895085cf) (w 0x1c0421988c31cca 0x191c49288dd11aa 0xb1c062863f0c7a 0x2182178c405090e)) (q (w 0x128436a8d1f14c6 0x10141bb84cd0a2a 0x1c0434e8e2e87d3 0x88c07780f307d2) (w 0x222c406807105e2 0xb1c062832505aa 0xbec24380d7054e 0x2c08a824d05f2))) (q (q (w 0xb3c013802907c6 0x17e43e040278b7a 0xf8c2e38a4b163e 0x11643058af90052) (w 0x20342fc8112822b 0x44c5258dba8227 0xa41f18af9022a 0xa424f860b08b2)) (q (w 0x353c524411387c6 0x1a5421881a90356 0xeec230848b0906 0x1824441854907c2) (w 0x2c15382c7018a 0xf8c06b85bb06c2 0x4561ab887f0052 0x1efa167c29d0681)))) (q (q (q (w 0x21ec4ef81151bbe 0x1494029881f007e 0x16f41f182b10226 0x193c0c6884e80a7) (w 0x120c338839718ba 0x10c431f86b50916 0x9e01380528227 0x1df443a81a71229)) (q (w 0x277c14e829f1bbe 0x2024292803f1a1e 0xac4436842306ae 0x35c30587e10016) (w 0x16f4013802907c6 0x4563f0815280a7 0xb5443c4153804e 0x21b40a988750b76))) (q (q (w 0x9c029886b0b7a 0x179c48e8c6c804f 0x15dc4a28de680a7 0x10c3164153863a) (w 0x17c09b8a9b0c7a 0x96433c41a781e6 0x12fc2ea85930b36 0x1a644ac88dd0e6e)) (q (w 0x8a2178c5490d2a 0x309415384a3022e 0x14f423a411781ee 0x275c37b4229804e) (w 0xfa6244835513e6 0x2c2808229022d 0x10142a4802707c6 0x361208bc02907d2)))))) (q (q (q (q (q (w 0xbe431e8c2d087a 0x2a344ce82271536 0x1c43a681a10c52 0xb1c0628405022e) (w 0x9c251854901ee 0xa41f1800b054e 0x30b45d3863e822f 0x89c09b82fb05f2)) (q (w 0x1c40d2874d0c52 0x128c07b82c7018a 0x377c3e241a1854e 0x336a113c2f70c16) (w 0x1a7432382d1143e 0x2e4c029875b019a 0x86443f8811044e 0xb1c06285010a82))) (q (q (w 0x2c07b85bb054e 0x866014802707c6 0x1a5417883870ee9 0xf0430e865f03ae) (w 0x31409b813300be 0xa9c2518549058e 0x16bc2e98442844f 0x1dd425f871506aa)) (q (w 0x18fc31e895911ba 0x8a62a482c7018a 0x8a409980cd044d 0x3542113c1a101ee) (w 0x18f446a82d104b6 0x1406688d90266 0xfe41984005854e 0x368c0d381ed170e)))) (q (q (q (w 0x96c65d8cdb06de 0x234469182d1068e 0x18f446488dd11aa 0x3dc16380c50c7e) (w 0x68415384a30a92 0xbc44648afc834f 0x187432f81d70d2a 0x4cc02f82b90782)) (q (w 0xbe400281a7026e 0x68410c822705f6 0x31428084a3022e 0x9c07b82a7058e) (w 0x162c112800b0052 0x247a08bc54907c6 0x2c2928119094a 0x101451980270052))) (q (q (w 0x35c26c41a1822e 0xf8c153880d0a3a 0x2c014802701ee 0xf8c06b8e6c834f) (w 0x2c014802701ee 0x182c6ef87c083db 0x16f443d81ed05ee 0x162c11281a1034e)) (q (w 0x52c0604117822e 0x68c0c7877b085a 0x19e4565864b0dce 0x234416380c50cea) (w 0x3dc46a82d1038a 0x10946c240c1854e 0x2c01383e3054e 0x30417c88cc8297))))) (q (q (q (q (w 0x25642b4814b0183 0x1c409b863f0c7a 0x9c07b82a7022e 0x45e1f1800b0052) (w 0x18f44ac85690181 0x88a060c2a70c7e 0x2c73f80c101ee 0x3061f180270052)) (q (w 0x12044a889a50e59 0xecc18d87631286 0x33cc3a786f5099a 0x46425283fd063a) (w 0x101416380c50ba2 0x39fc28e8c4d0ada 0xa4013800b07c6 0x277c18c86d28297))) (q (q (w 0x1e04292803f07fa 0xac40c4814b101a 0x162c112800b07c6 0x3040148027022e) (w 0x182c4ef8dde822f 0x14941f182b1007e 0x162c11287c1007f 0x45c060880d10f6)) (q (w 0xd3c01340c18b7a 0x118c0318ae4822f 0x9c21d812b10fe 0x1a3c1f9414b8052) (w 0x109414489090d2a 0xf8c30580f701ae 0x152401480270016 0x110a0a5c14b0182)))) (q (q (q (w 0x1b3c245848305f6 0x1094420824b0972 0x68616380c501ae 0x45e06081170295) (w 0xf8c01481a10015 0x45c40880c1004e 0xb1c062837e822f 0xa4013800b07c6)) (q (w 0x45c29288110182 0xf8c01480c10b8e 0x4ac2928a248183 0x45e013843b0052) (w 0x10ec2dd80c102d1 0x10ec0f940c1804e 0x4ac514414b804e 0x5a6013843b0052))) (q (q (w 0x19d456589e30ef5 0x34c07b82c7018a 0x148430481688343 0x30453f81a1113e) (w 0xa4005802707c6 0xa9c31e86870ad2 0x5a60a5800b07c6 0x147444784b10e51)) (q (w 0x14040b481190a42 0x3dc15382c7018a 0xc7418d84a50182 0x52c1f1802707fa) (w 0x20520b4c00b0052 0x69e06085210a4a 0x277c15d819d0379 0x1aa43c386d305ee))))))))) (q (q (q (q (q (q (q (q (w 0x2c07b82a7102a 0x2b8401483e30182 0x6f6013843b034e 0x75a08bc609022d) (w 0x19c02f877b13c6 0xf2c72c41d781ee 0x33cc2fa81c30ada 0xe41b7876713f6)) (q (w 0x19d43bd8a2713c2 0xb1c06285010cf6 0xc7418d80f70876 0x17443a783b307fa) (w 0x33408c86f5094a 0x8e42f341ed81a6 0x75c09a421985f6 0x129407b850103da))) (q (q (w 0x18cc32f86750c7a 0x4643a786870432 0xc6c18e82a70ba2 0x45c40881d787fa) (w 0x46431e8687037a 0xff418c8169034e 0xa400583e30986 0x45e0a580c1004e)) (q (w 0x191c36e89670709 0x109436686cb0b72 0x3dc153853f01ae 0xa401383e30016) (w 0x10ec57084e682d3 0x36c1f141a7804e 0x5a401380290016 0xfa0b4c14b0ba2)))) (q (q (q (w 0x9c21d8ae10b7a 0x69c4418169102a 0xc9201fc1170182 0xfc29085250a3a) (w 0xfe060802907c6 0x3dc30380d71529 0xf8c0058029004e 0x8640d08740822f)) (q (w 0xc743a7868703ae 0xff408c87c50636 0x1efc2e882a7094a 0x2c013802907c6) (w 0x45c01f814b0182 0x2e01f80c10f92 0xfc00585210f91 0x12d4436400b8182))) (q (q (w 0xec452040278f82 0x173a014c5950b36 0x23aa01fc00b0fba 0x1cc40a18e7301da) (w 0x15bc598859900b6 0x205413d87730812 0x1f442738a031896 0x1ecc005880f06da)) (q (w 0x17741e340c188be 0x1b7415b88c90d96 0x24642228db30db6 0x1b44277835701da) (w 0x200c2de803f101a 0xd84212845f0182 0x203c1b684c302e6 0x3061f1860b0016))))) (q (q (q (q (w 0x45e3d987d109cd 0x1dcc535827b1661 0x203c3e88c4b1406 0x182c08b88150016) (w 0x203c1b680c10f26 0x116401f40c18016 0x304404860b022e 0x276469540c18f66)) (q (w 0xdc406b85148233 0xa0c10b850b05fa 0x1bf42f48cff1322 0x249446e87190e6e) (w 0x1d843b187650ece 0x304c2a885d10ade 0x10142438119094e 0x32645b588028297))) (q (q (w 0x1a0c351814b083a 0x46425384a110ae 0x121c60985510a9e 0x20243d9845d0f26) (w 0x20444028e75080a 0x304405800b101e 0x36620a5c117102a 0x16ec40c41698bfe)) (q (w 0x37fa0a5c14b0343 0x6f630e81a78cba 0x1c0420f80ef0c56 0x2e44097882709d2) (w 0x121c15380d7080a 0x1d5c588847a825f 0x121c51085e5084e 0x2494213823e83af)))) (q (q (q (w 0x34ac08c87611622 0xa0c0eb854f10ae 0x19ec33c86330d02 0x20142b785d119c2) (w 0x121c005880f1022 0x93417c82fb01ae 0x3044058117102a 0xc9c5898c5a83af)) (q (w 0x93417b81d71006 0x1dcc060880b0fa2 0x7b61858e4483af 0x6243d981d707c5) (w 0x200a0ebc0c11016 0x42c08488091a72 0x3044058b010f66 0x32c48b42178296))) (q (q (w 0x202c10b8c170282 0x52c08b88150182 0x2022112c1d70f26 0x6c025822508aa) (w 0x305c0a1814101ba 0x75c3c9814b042e 0x75e3d98117102a 0x42c03c80110075)) (q (w 0xee0058c310982 0x2732097c12f0895 0x4bc61a880304f6 0x1ecc01d8793080a) (w 0x17445f9849d153a 0x1f4440888050ade 0x20540a5800b101e 0x3044058487022e)))))) (q (q (q (q (q (w 0x9340b2412f83ae 0x85e17b80c11016 0x127454e803b0f65 0x1f442b785d117e6) (w 0x20540a5800b101e 0x3044058487022e 0x4bc10b879303ae 0xc6417b89468077)) (q (w 0x15bc2e8841d1386 0x1bd447d800b101e 0x102c26a86fb0e6e 0x121c0eb803b0ee6) (w 0x45c40a80c11016 0x11dc37e87ee8077 0x338425384a112a2 0x121c2b785d117e6))) (q (q (w 0xd7c0d587f88183 0xee01d81a0822f 0x502097c5af17e5 0xa8c63f414b8216) (w 0x22fc64c83488343 0x153471a84f883af 0x2bc02580fe842f 0x12e0288089152e)) (q (w 0xc4207fc4b3150d 0x5dc47942258c06 0x89e4878297152e 0x8a636c875b1439) (w 0xba11cc315005d 0x22ec01741b18362 0x92e162802e847f 0xba075c2b101d5)))) (q (q (q (w 0x39c01740df81be 0xa262e2802e81cf 0x7020dac1b5005d 0x2c5401741c18562) (w 0xaee5ad802e856f 0xba162ca0b005d 0x216c01742f18612 0xc26635802e85fb)) (q (w 0xba150c2a1005d 0x35f4017430b9762 0xc565de802e8623 0x3712192c2b11b81) (w 0xf6c01743478562 0xd3e6d2802e8693 0x20a21aac961005d 0x161c01742b18562))) (q (q (w 0x6ee0dd802e86bf 0xba1b1c363005d 0x5ec050402f83da 0x17dc1ec88be8143) (w 0x34841c841ed8ba2 0x67c161437f83f6 0xd044bc89a0870b 0x399442c4387867e)) (q (w 0x141a1e0c2a705a2 0x34521ecc4330b66 0x10dc16843db8636 0xfb60698e4c87d3) (w 0x67c4e8831b0781 0x122448243f38346 0x19ec4a88b1114e6 0x6bc18d84a1094e))))) (q (q (q (q (w 0x15bc1f987f319c2 0x182c43c886b0ba2 0x73442488710bfe 0x108e005886f033e) (w 0xc64189841d10f1 0x2aac13d833f0682 0x1a6434e86230ed2 0x734424887107e6)) (q (w 0x1064211800b10de 0x1f8420c44238fc2 0x274418c81688833 0x734309866511aa) (w 0x5a6211800b10de 0x19d43118625144d 0x17441e08ce10d32 0x21bc0e6884910e2))) (q (q (w 0xfb415f80cd0016 0x5a443c8569112e 0x184a0b4c2a70846 0x1a3446a862307e6) (w 0x7340b483c18d0e 0x1f8466487bc82d3 0x21ac21788748847 0x17fc305860910f2)) (q (w 0xa6c1ab88090846 0xa6e09585bd10da 0x21b436f89c710e9 0x2c305886f0b7a) (w 0x55443c87e110ee 0x1a42211c86b02ab 0x1ccc49288dd1186 0x102466f81fa885b)))) (q (q (q (w 0x9ec145877d00de 0xc6419d833f13be 0x1f8440481cd0fe6 0xa6c1da428b8ade) (w 0x21b414583e30a56 0x207443c85d10dbe 0x182c005886f0986 0x55643b8155106e)) (q (w 0xb42145c17310dd 0x1e1437a4205840a 0xe0b980028537 0x9fc3f98d551931) (w 0x368456f81cd0e2e 0x12a4255856f0ba2 0xc4623e831082e7 0xa121daccd5027d))) (q (q (w 0x2d745c24285834a 0x2242217c2210f12 0x252221bc925141e 0x58c404443d8c06) (w 0x5560aa887482c7 0x21bc1f181631a1a 0x20dc305886d0016 0x58e43b84c30846)) (q (w 0x58c22f8a8502a9 0x1c6c6ab415590ee 0xbaa0b1c6990fe6 0x1c3c6e142eb8a92) (w 0x110e2de88768847 0x21d4304852d1bf1 0x55443587e103d6 0x2c437886d0bb6))))))) (q (q (q (q (q (q (w 0x1ef2221c44310ee 0x110c43c85ff060a 0x8aa182c8770fc2 0x21da0b1c1cd02c6) (w 0x1bc45a44198832 0x312c67f877d0e7a 0x21ac3f0856f0f7a 0x20240e6841902aa)) (q (w 0xc1443b800b10de 0x3021c3c38704f6 0x195409580a30316 0x212424382350cf2) (w 0xc6c153815510d6 0x202420c856f02c6 0x17fc43c85d119c2 0xe1c182800b10de))) (q (q (w 0x2c82060c87110ee 0xa042058913089a 0x8d433c80c10efa 0x58c670831b090e) (w 0x17fc43c856f0ba2 0x212443882a7070e 0x202420c815510d6 0x21dc005886f060a)) (q (w 0x9bc6cd81868183 0xe1e193810905ae 0x101408c849d1426 0x21dc182800b10de) (w 0x55443584870832 0x284c18c8cfc860b 0x260c07e833b04f6 0xc1443c85ff0626)))) (q (q (q (w 0x10640aa886b0ade 0x55643b800b10de 0x55441b80c10d11 0x55642e8d7a8183) (w 0x68c2da85730e85 0xc1616182bd033e 0x1eb2205c27d1bb1 0x17472e44198e96)) (q (w 0x129449a405d905a 0x205a221c8fb11a2 0x10140b0403b8076 0x11161fc859282c3) (w 0xe02003c0d7000d 0x48622c8ac10242 0xe261a983ff0711 0x9565cf82551aad))) (q (q (w 0x48600583a30241 0x14521d1cd5f1705 0xefc0ae40398072 0x2b8c28a415d8066) (w 0x191c4928022877f 0x112e2f184388047 0x2072226c5bb0f55 0x1a2a0c9c44d0326)) (q (w 0x37843e5444d87e6 0x1b042e3803b0ff6 0x36c20c9c5bb0326 0x1f2a227c7450016) (w 0x11562dd87fb087a 0x254a231cbd11115 0x6d412541938326 0xd5c21186d4836b))))) (q (q (q (q (w 0x9844e84423941e 0x98618e88d511f6 0x37aa236cd390005 0x263c67244758f22) (w 0xaa415581a3060a 0xaa615e82c30b6a 0xaae07780f30c21 0x2c161c487115d)) (q (w 0xaac3158658860b 0x31426a84e90e02 0x5ba23bc0d7058e 0x4bc5f8415d82ba) (w 0x11ee4a285f6825f 0x31c20a4c14912a1 0x85401d449f81ae 0x12c60738144842b))) (q (q (w 0x12c4259c165056d 0x12c422e88848963 0x12cc0a244b18182 0x30407384b108b6) (w 0x116c18581e68963 0x1cac15d87be8617 0xc2e06084b10616 0x1dfc01d849d168d)) (q (w 0x50c03980771916 0xf8c44244b1821e 0x116c0728c368967 0xc2e060830b0966) (w 0xc5204fc09f0fd9 0x8e40dd431581ca 0xd5407283488377 0x1dc37942398256)))) (q (q (q (w 0x8e43e543499602 0xa24448423987c6 0xadc69d87ca86ab 0x39e07380c102ca) (w 0x43e082810f10c9 0x6741f8c35707e1 0x13cc188803b062a 0x1e24185823906aa)) (q (w 0xa8c4a9860e862b 0x1032259c2f1168a 0x2192206c92f0e1a 0x34ec05a80df012a) (w 0x2dbc1fa838f00b6 0x2d6060810f007a 0x14cc2d2818b142d 0x195c35680b50a02))) (q (q (w 0x151c2a983970ce2 0x17dc24e856d0686 0xd7c30785d1117e 0x28c451812b07ce) (w 0x1d5437b83770d6a 0x25cc14b82f1081a 0x12cc1108c5b0632 0xb143b087fb0986)) (q (w 0xd5c279831102ca 0xd54073830b062a 0xf8c3e589530472 0x10ec7068cc6816b) (w 0xbc55840b5816a 0x243c5a2833b0c1e 0x254c12581990376 0xb3c048402f816a)))))) (q (q (q (q (q (w 0x59c0188247078a 0x14e418482210542 0x183a018c24b0512 0x2464a9803107c6) (w 0x244018860b0f95 0x2461f187ca8063 0x2d143798159127d 0x6c40da8ddd121e)) (q (w 0x2d6018824b0332 0x5040bb84e1162d 0x1bcc08080c9027e 0x39e26f82fc81bf) (w 0xcdc1a080df186e 0xc41f1802f16ee 0x2d41258289048e 0x332c073814481bf))) (q (q (w 0xa2406f81bb056e 0x92c0cc83e3005e 0xba018c0b50062 0xc412581991216) (w 0x242017c3e30f96 0x664018802f069e 0xbe07281650496 0xea018c0770075)) (q (w 0x1eda048c2a7118a 0x2c04f8a0315d2 0x1bc59840b58256 0xec3bb884301bf) (w 0x1edc6648c4b09ce 0x2c04f883d06da 0x380c01f40e58256 0x2d413d80e50c0a)))) (q (q (q (w 0x117c095800b013e 0x9ec0378c1e816b 0x2ba4441803b0efe 0x20e43028e0302ae) (w 0x2c04f80b510fa 0xae40ec40b58256 0xdbc06880d90cde 0x245c03787011692)) (q (w 0x17441c684a50dc6 0x55c01d8e750f06 0x27c01783e71c06 0x1014243812b0016) (w 0x39473a883c81cb 0xea43db40e58016 0x2ed423c40e79086 0x39c30281571132))) (q (q (w 0x2c04f80e5094a 0x2d424384250256 0x1bd44688040816b 0x39d4371840512d6) (w 0x129448b80d101b2 0xbc24384250256 0x20c46c985568083 0x1d9c2f48cc506ee)) (q (w 0x278446e8b8b0dea 0x267c61f86dd11a2 0x227c1b685d1094a 0xf9c24380411132) (w 0x1094017800b0256 0x1efa020c0b50c12 0x19f4031849d070e 0x220c43f800b10fa))))) (q (q (q (q (w 0x10441c860b0c12 0x34e4020c0b50c16 0x1f240ff87c080c7 0x4ac005809f1992) (w 0x30242958d0d0c16 0x2c04f860b19f6 0x2c04f82f50256 0x19f205ac0630256)) (q (w 0x139c441836d02e6 0xf9c43e887f0f7e 0x18c095800b013e 0x18e02080b50076) (w 0x235415f83db0455 0x199c33289590562 0x50c065805b03f6 0x24407680f91946))) (q (q (w 0xb1c09583e7039a 0xa9c2128d6708be 0xfa068c03b005e 0x4ac005809f0752) (w 0x2d4031860b08be 0x2ea46cb88f881cb 0xcfc0658319120e 0x3b46ae827b1946)) (q (w 0x734048836d01a2 0xf9407287c30f8a 0x1094005812b07ce 0xbc15380b50076) (w 0x106031860b0082 0x3682031c49d1225 0x2462b78d2b156e 0x6a05ac1eb1071)))) (q (q (q (w 0x4443dc80111602 0xfc200dc45d0016 0x1e9c37940d1834a 0x117400580111602) (w 0x1c244b787ea81cb 0x345a012cd45004a 0x113c073c4950826 0x9443e812115e6)) (q (w 0xec304802f0016 0x104060845d073e 0x2bcc0738dac8203 0x2b4c08088390242) (w 0x1174304800b073e 0x2bd2080c0410182 0x4845798b1f0e5e 0x18242de810110f6))) (q (q (w 0x40602080c108ba 0xe620a2c4e70f81 0x56601d8025112a 0x1c3c17b87570bd1) (w 0x20f45e68d450682 0x5140d283f102b2 0xec5698101090e 0x162c304839f0b7a)) (q (w 0xbc095800b013e 0x174402080c108ba 0x210c05a883c813f 0x21f40938898816b) (w 0x2b4c05a8025112a 0xbc0f8803f0c16 0x104060845d0016 0x1dc22040b5813e)))))))) (q (q (q (q (q (q (w 0x10fc63b89010286 0x30422e85db0016 0x2d401d809f0082 0x1304008834880ef) (w 0x40622e800b0216 0x117400581050021 0x1efc0ff87c88023 0x40403b800b0f86)) (q (w 0x30404f80b50076 0x16f444740778082 0x130205ac077013e 0x4643e1810b07a2) (w 0x104060845d0016 0x49e05a8405090e 0x13045808c8b0101 0x1db414080de8103))) (q (q (w 0x11441b380810f86 0x20601d845d0016 0x734140806f0409 0x1edc3e1876d054e) (w 0x309c04080ed0216 0x1174005802f0076 0x16f408087c081bf 0x394614897e828b)) (q (w 0x49c24e814501be 0x27c02080c108ba 0x222206fc0b500ee 0x1bca093c00b0b7a) (w 0x182c25887bf0792 0x49c2b78145007e 0x4403b80b501be 0x104060845d013e)))) (q (q (q (w 0x16643c287308023 0xec0408b3f093a 0x6c08080e5108e 0x15bc1b0858b080a) (w 0x1f34085800b113a 0x4400180c10b76 0x1c244b7801e8037 0x224c3e988470e26)) (q (w 0x16f45a7803b15a6 0x229c00d88ad073e 0x30422e85bb113a 0x2c01780110006) (w 0x6e108803a8023 0x107200fc29904a1 0x23ec2ea89430746 0x1ccc39888dd12de))) (q (q (w 0x304c2c984890902 0x10142e8854909de 0x1224609403f8ade 0x18dc47b40418a9e) (w 0x206005886e80ef 0x57204fc01110c9 0x10e417b80cb0066 0x14b440f40b5949a)) (q (w 0x125c05880e881bf 0xec06f886481cb 0xc04f870701ca 0x1cac2e086eb0de6) (w 0x1d1206fc6ed0326 0xe6c37683a70b76 0x28206fc0df0742 0x12ec658404d809a))))) (q (q (q (q (w 0x39618380028143 0xa080c4170341 0x31c00141458dc6 0x56629d8200818f) (w 0x268a05ec0bd0005 0x14ec391415d8a7a 0x36606c811682e7 0x11a208bc25904a9)) (q (w 0xcac16f41778aee 0x63e0d1818e8333 0x9d20d0c53b0b2d 0x152c1d741b5813a) (w 0x7661ca879a8377 0x36cc1e385dd1749 0x324c01d812309de 0x118c370871b14c6))) (q (q (w 0x23246e1891909e6 0xc2128b5f0dba 0x14b401d412386ae 0x816148803a8403) (w 0xea108c2930075 0x6c401d4239852a 0x91e143803a8363 0xea125c29d0075)) (q (w 0x14ac01d4255853e 0xa1e294803a84eb 0xea148c51f0075 0x1fc01d42938a46) (w 0x1f603e803a80ff 0xea03dc07b0075 0x76c01d407580ea 0x7760ee803a83b7)))) (q (q (q (w 0xea0efc1df0075 0x78c01d41e583ca 0x6ce0d9803a83c7 0xea0dcc1b90075) (w 0x78401d4207840e 0x836106803a83c3 0xea105c20b0075 0x83c01d42138426)) (q (w 0x83e0f882a48077 0x14c214ac1f10a69 0x7c4041429783e2 0x1607780048107) (w 0x2e20ebcbb903ad 0x243c71c40b98a76 0xa660f1851683e3 0x1baa092c09f0249))) (q (q (w 0x22a2092c12510a6 0x35c1ab83c70896 0xe4a14ec8c9124a 0x1c3c02d83c70b56) (w 0x1ad40ce86d5042a 0xd5c14e8423141e 0x37c24382550c12 0x80404f870701ae)) (q (w 0x37e00587050de6 0x1cac14fc60711d9 0x80442986eb01be 0x37e43286f3024a) (w 0x277a092c1e305ad 0x260416b833703b6 0xa86163811d064e 0x1eea152c255067d)))))) (q (q (w 0x1bac09180ed16ca 0x1c1406f86ff0b7a 0x2d5427a41238016 0x18241b681230e06) (w 0x1c1c06f86ff04aa 0x2c38286f3013e 0x16f42e386ea81bf 0x27c383886501be)) (w 0x37e10085ce813f 0xafa091c09f03cd 0x8606981350042 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,1015895),(2,17614339893547377029035551396993376275),(3,11437368669356427747349),(5,2040039),(7,119860593524869),(8,2039961),(10,119860593524871),(12,119860593524883),(13,1044926384022028328),(15,8892393596405767504012),(16,93097618525725993520513029),(17,8783315832413866072738215888101396),(18,463926290647785513),(19,1026944425064693846),(20,61146779985817524549330004855967055916),(23,1253428),(24,84121834545192),(25,1613965),(27,13691822229),(28,12544394014352481042452),(29,8560081975006121230376),(30,99143944944950097314693188),(31,309519165886922851918857912373),(32,4612194981816639815757),(35,104465886683271),(37,1035937327514755217),(38,113262516691087),(40,15436669071),(41,37783433354932895636430868),(46,1012719580152844824450391343129),(49,8227810868957670932528),(53,33853723433382603550695449),(58,79723788034088),(59,4501428926438655303702),(61,79723788017704),(62,84121834528808),(63,84122371432488),(64,136903559790678),(65,684622468900487209),(72,37783101291040263431970857),(73,3137889),(79,80273342496821),(80,972895730904850567),(85,105016045355167),(86,7969961782489471819873),(88,55528894308372),(90,8458606680120052289717447655391300),(92,519972228317351984283084773371408185507884),(94,51683221233719),(95,155037179535383),(96,14362550358),(97,14094924823110016024646),(98,1491011),(99,508960090045718553),(103,1823994134646661126),(104,3726679202634276347921),(106,29319845686869884097708052),(108,454917441991360517),(109,3911101587034133045273),(111,1153058409979510824),(112,309517048606315360509791363093),(114,1531277205458821145),(115,9445818456958974927001),(116,8412152194057900466201),(117,684629066775560245),(126,140750106321055),(127,75264524615085071064031439),(128,132504909652104),(131,767554863178799545422083964932),(135,1117010915356762244),(137,566250630036055454814770282319175324459033),(138,136905372647510),(139,1720571877149515823),(140,37783101291041914310328400),(143,1878069771674361916),(144,136904298946775),(145,9798992004),(146,1040435979809374248),(147,16710942820),(148,1153018273174143135),(151,4058720597063177076756),(162,459420494144782389),(163,216057927393298),(164,4103490942438518049781845644519863777363345452),(165,972895727683575956),(169,4501514520122020519983),(170,6896281739058151424407939819028484),(171,140749770604689),(172,33853944789819433645621292),(173,16980574422),(174,277332120254960645426268094510),(176,1585335795895246942),(177,4058747601066272399401),(178,1548340),(180,41376562066935109343094662936440152089),(184,68007944116079295816859781),(185,277331515718263861816842534956),(186,126451421151299),(187,37783101327077308130410554),(191,932349587141902486),(199,51509734987502575441508606129801043986),(200,77380144848956866029813934),(201,2072801),(202,16980517069),(203,616563661100781970225081491660),(204,7600900832114639028368),(205,1540284404982276118),(208,102762716512357993192407044),(211,1000348642720294130426103144452),(214,10773348923201055662084),(215,1400681613432176678),(216,95118829191208),(217,125905692565544),(218,594280740282933130139152932999),(219,1787965337627672585),(220,125905155432488),(221,911231467481404650877782196265),(222,51177306242104336145063893527169122308),(223,118757524660360),(224,1026915284114505781),(234,262460819745340580137078677510),(235,7748189982017836973216184903639084),(236,7748189987458593565387013698854956),(237,100617059360808),(238,96218475716648),(239,127005338427432),(240,100616522227752),(241,127005875298344),(242,127004801294376),(244,1121528813400113248),(245,563012082741321825),(246,7748189985644835847037650700091454),(247,1035932929870848134),(248,9445818436615123779743),(249,16711860348),(251,999917327058460826),(255,9187491927350575947877),(256,136905372803112),(257,74961518311344329976963220),(258,11879686184),(259,128104178720808),(260,37783101304554909598130217),(261,792724804889280552),(262,1044931881714614312),(263,8855234388183684874281),(264,97318390079528),(265,1044931881714384936),(266,1044931881580167208),(267,111234309995293603084910637),(268,114859316620756203868667949),(269,1806001728584532012),(271,76171477301769266567545008),(273,1261037035473543190),(274,139104395952301),(275,8117504246168929165457),(276,1945623764675297300),(277,11437445230550093045801),(278,102266259734690),(280,1387137825576951828),(281,8412724156708201766937),(282,37783433282871452972195881),(283,139102583701558),(284,132503030833192),(285,20771662150583564192132732887836598294),(287,11610923060),(290,140749300867231),(291,11879702568),(293,11879456808),(294,563003283762225177),(295,4612122915423690072089),(298,16174686248),(302,128461577598983638876569647),(303,37782510770018034970206230),(304,1860053720004730927),(306,1153025970493735062),(308,1085470876571525273),(309,37783101245989972903010321),(310,3910993502292410744876),(311,999899734335545494),(312,1080991469421576390),(313,1297059234885861385),(314,136904835899432),(315,131401304367238),(322,1878056576125149225),(323,132506789388328),(324,1876020),(325,139103657705574),(326,67102393544082534356435089),(327,4612122919274396909628),(328,128108608659496),(329,132506789404712),(330,1117024664621465641),(331,1080992019110461481),(332,1044962120432017448),(333,13023910279427993821225),(334,15385147564058814619673),(335,1121528813937500375),(336,968374537011060776),(338,140753663148072),(340,487335527000796358573901588477979444715540),(341,14351864157159685283844),(342,1878034033922203674),(344,1878101107352944693),(346,11363649242107861958661),(349,118208171499572),(352,4612100382582011887636),(353,138555108892765),(356,414376251064090632),(358,567611759686275942132553377847189482938374),(361,484580037223544979833145699940831389499438),(362,68727060865121),(368,8191250689517163757703),(370,1396149423549374486),(371,34155733486817281222803473),(373,563012082741321820),(374,180875837341716),(375,9445759841436422119449),(377,9445818463007429484711),(383,140749300031549),(384,3911173663870832648210),(385,138555177050236),(386,138553968042077),(390,131956026753228),(400,105015642783906),(401,1031444175261311109),(402,1008889885857587221),(406,860288145685758111),(407,563010433473847383),(408,4237311749177297981555786200275051154778791982),(412,1261090912348741657),(419,1080947480969256981),(421,224307217989731),(422,15302434948),(429,463918594066292761),(430,841831266974935051541877407748),(432,138555176222816),(433,1878069771674361908),(434,131957436039342),(443,193520556802127),(445,1612345296145604655),(447,812178135063551497476109574152),(448,126457663250566),(450,11363464594522804396052),(452,180326417145926),(453,945885326543316805194851999752),(459,15053020595190753755202),(462,16711950460),(466,4612109404625277739030),(468,140753662918815),(469,8707854109071898083461),(473,114860939934234693262360653),(474,1116976830294851718),(475,13429734148748914237484),(477,15385147569556372881461),(479,983027153798383299427280789510),(480,6267527041948969734639529486499865),(481,34156139261143708042731537),(483,195720318345317),(486,13209409044479287631951),(491,227056735150159),(492,108211405136932023665213460),(494,128452427041132916653998094),(496,68727060865116),(497,2039860),(498,369324309858295813),(499,548888),(500,16624574865259053319356424),(501,262472306053458114634186285122),(502,11363433067675876794373),(503,2535563662182935433296210846433284),(504,3726679202633471000593),(505,6287809440369651736244738735775769),(510,4612122915424159850521),(513,131956496638158),(517,13577312601638340780073),(520,8892371093253319286929),(524,9297843639466133823521),(526,1720443784716410942),(527,1589821248144351237),(528,131956429430928),(529,463926293130674196),(534,61313176886586190051409575263242567700),(535,1116987824874258448),(536,1873559574641500228),(539,1878137399356915732),(542,139104395477151),(545,1860047125753815062),(546,1657386792662171727),(548,1661854653530554376),(550,6288309580235187063405507865002009),(554,2072817),(560,3726548576804404494356),(566,6510272567),(568,12101573072442370629639),(569,3800421121491558670358),(570,1085491217536581656),(571,170157800778038079882084915251066599317508),(573,4501514521223411400766),(582,8117486230121823289488),(583,844312889893951911843857023031),(584,139104328851662),(585,126045163959114853190877234),(589,15385061989617036853254),(591,2213848007115335213078),(593,3726481021159518445573),(599,3800421129737895878676),(603,17613447460096571398660392271306964996),(606,2292187139941215088357867642085420),(608,972895727683575944),(627,136905372221599),(632,309517050082248565380727873561),(634,3210048753788418170905),(641,8377521586689236659721992630100038),(644,1085494519158989007),(650,12544263402265765904390),(673,1612350795918647383),(685,61147003104704680988952183158996320300),(689,7464206541842064321420503518871568),(692,11363757328498919055401),(702,13503521126143398363182),(706,3911137633424411607046),(708,596758434119235748101247860910),(711,1711498158918287452),(726,8191327264454925869188),(728,1585335794821341216),(739,55528894308377),(740,1657421977235603536),(746,1711436585125765173),(752,1860078462707753061),(759,267425577478387965482737369108),(764,9445746394417134674079),(765,1589832797781737510),(768,136354543165655),(770,136905372393634),(778,1769950938648330244),(781,1751958533056086060),(782,1823994134176776196),(783,1842008532686258180),(784,6530877072654057218190),(785,3481897),(787,8117364618637360636044),(789,3547445),(791,1724931989905735712),(792,3514641),(793,1769972931565568044),(794,36876406926329292692013126),(796,3579091739247529984020),(802,3514649),(803,3547417),(806,3350811),(810,3318049),(811,3350817),(812,960734561463161961629331169284),(813,3252517),(821,1261030437799796756),(823,3547433),(824,14499618272979467206722),(825,14794766178158820032578),(826,1783483730447679532),(828,1819512527466643500),(829,1842030525603495980),(830,62129319952471),(834,3350833),(837,1387138925356941337),(840,6896281737547621384237903067496468),(843,3137847),(846,3547447),(847,124826092304153396034289690),(853,218259904036963),(855,3252551),(860,11437445226701668032534),(861,235850613440520),(863,851269400686370959),(864,2072676),(866,129661795582611912733114394),(868,307042076661112988414421516332),(869,1878068121400131634),(879,1152990231667728485),(884,932341889620869256),(887,262472306053458114634320543810),(889,131951194325124),(894,3514721),(901,33249260383959851418828825),(903,3481957),(906,14020088513050473963580),(908,3449191),(909,3481959),(914,161084896190480),(916,1022572326136232493918474911748),(923,3481969),(924,2535581008456939921856172757729324),(928,262472607989607468980878123028),(930,136354073264332),(931,986407080079646870),(932,1080947483116970008),(936,1715933587817988144),(942,3137877),(943,1616854396015837264),(951,594282553745472044725884289164),(956,4169428079254102523912),(962,15237519568273140015145),(970,127558851878951),(972,140750240465058),(983,1301598570319036460),(984,210014103363639),(988,972895729294188679),(999,15053020599040051101762),(1003,83572547723273),(1005,716156463324733575),(1009,3579091739247664300052),(1018,1540287703248216083),(1019,210015110283311),(1022,77380403053824401222656093),(1033,11363649245956354228265),(1037,66498594654009828322672776),(1040,29319919527894322736472084),(1042,33854018585804027250196524),(1049,31133049836272646025846804),(1050,8855365009064680710278),(1056,186923755388948),(1063,15090697696477651927065),(1067,14942340134597927993410),(1070,3911083585281550499844),(1072,1477242806694608904),(1074,136349240836228),(1075,63473172372309037777039007370652794924),(1076,3394507171931082637332),(1104,1720442134777831503),(1106,180326282944580),(1112,1540287703718486098),(1113,4612194984565821653040),(1115,1477234009930588168),(1116,37782510954674965541232662),(1118,1117016417277452433),(1119,210015110283326),(1120,188022797295638),(1121,1711554783767044173),(1123,210013029818430),(1124,3416421),(1125,34156213174253781957345348),(1127,1387141674270367769),(1128,3383639),(1129,990895283725615249),(1130,3383607),(1132,18740379584583234373206036),(1133,2287643992258695602198),(1134,3416445),(1136,37783433354953239219109968),(1137,37783433354953239219109920),(1140,9445818456959310561485),(1142,1153058409375604951),(1147,1396149973036736534),(1148,186923151450132),(1149,3383679),(1150,3137917),(1153,3121521),(1156,1932092070575652884),(1159,105014904504479),(1160,14056914439506230026321),(1161,4612194985664729186352),(1165,1860053722890649650),(1166,3121461),(1169,10773209311612607176708),(1170,3416405),(1172,4612122917624860950560),(1174,210015110414430),(1175,3449173),(1179,77377746101093620651335700),(1181,3579082725450399875092),(1182,210015110414398),(1185,14020088513050473570349),(1189,13577366650331427348521),(1190,563000534983155732),(1192,262470492037476332793191841836),(1193,2072628),(1194,1720437186975481918),(1196,3416373),(1197,3800443658182332719124),(1198,4575269946479180365861),(1199,1477234008655208465),(1203,3514709),(1204,1134990675491397656),(1205,1585320401323090000),(1206,1035927981531652233),(1207,3383655),(1208,1261038133911388167),(1209,210013231210558),(1210,3394507171931082620936),(1213,4169459608299785142320),(1217,17181941936),(1218,1396149423549374502),(1219,1391681012522254396),(1220,563003285574221846),(1223,2150190453584585897409895756611588),(1226,18135842865286575351300104),(1227,886432171481282684980134993958),(1228,118757524570245),(1235,999917328668999815),(1236,37783101313559911507533872),(1237,3449161),(1238,3579091739247529984008),(1239,31133418946813199999303688),(1240,4501428926438655279142),(1243,1477242806694625348),(1246,990895282786033804),(1249,37783433305410893599178784),(1253,139102919516319),(1254,103366375375007),(1256,1396149973036736550),(1257,10920756244804012417049),(1260,1724931989905834064),(1261,105015642619928),(1263,12685000866),(1268,1711436585461653596),(1271,8855464076159572877366),(1273,1585329197751697440),(1274,37783433305411993916112928),(1278,3514697),(1280,1477224662940590105),(1281,140749300842655),(1284,1265559329550417942),(1287,186923755470868),(1288,136903559774294),(1290,186923755470930),(1296,4612235516961729691668),(1299,1787965337157812228),(1302,67102135280663800927477910),(1307,1481746407194722384),(1311,180326148710470),(1312,279808000370424893023302664236),(1313,309517049787010571166598676524),(1315,12101573072442370629657),(1316,14610298737421724516418),(1319,34156213124710336557350944),(1320,180326685605958),(1322,1657386791655301168),(1325,1481721664357302292),(1327,1612349146651205719),(1328,1387137825643986969),(1329,3481929),(1334,29319845686869884097691656),(1337,309519165997544756919495245870),(1338,26297162157928486757777430),(1339,3579082729298824962073),(1340,4612122915424696705049),(1345,117661570228358),(1350,1261030437799796758),(1351,12752183319),(1352,10330415389651463372805),(1359,72543814246061062355009672),(1361,2548009),(1365,1333091880732508185),(1366,1612349146651058246),(1367,15237506057473788264470),(1368,132503634845858),(1369,1477242804882251784),(1370,1720442135448969310),(1372,187472101801992),(1373,1607853794636169276),(1376,1013430327178879174),(1378,1481744757457207334),(1379,13208377720164619575337),(1380,4169428079254236872726),(1383,33551491928950896100589612),(1384,1477224662806241285),(1386,1860043277261791270),(1388,14647012062339038109700),(1389,30527590802285351592599560),(1391,20771479608898944531284343423091736617),(1393,1787965339506745350),(1395,1612350795918647366),(1396,140749770719394),(1398,74961592098329422049042582),(1399,9445746394417134698655),(1400,186923150901267),(1401,9445818456959042117839),(1404,1153045214363582679),(1405,67103315912816914985115793),(1407,279807698139001511263187812377),(1408,118757524684933),(1413,1153024869572796561),(1417,104466222637215),(1421,1121520017173307590),(1429,1612349146651090982),(1431,202865264607240),(1432,4169428069906106163208),(1435,115465624466195064988426334),(1437,136351724019863),(1442,846773498512949407),(1444,4612235510914549940284),(1447,138553766936645),(1448,1540282755445891091),(1449,14610298741271156064322),(1451,3023129),(1452,118208171507859),(1454,136351925542928),(1456,227061969928302),(1457,13577366650332836921392),(1458,12282224790),(1459,1153025970024071330),(1461,14429905055),(1462,16644759735),(1466,3579091739246321729556),(1468,84122706968597),(1469,1333091880732491801),(1470,1117015317564457119),(1471,29319919473846178935898120),(1472,1477224662806372377),(1476,136904230862944),(1479,1117010915759415428),(1480,1585335794821365792),(1482,1711436585461653564),(1484,6862963503626974273679),(1485,208915598762076),(1486,1711436584052031547),(1488,4058720597062372016160),(1489,33853833920188962826453008),(1493,1135007168165814326),(1497,9150575955842320924806),(1498,131951059804241),(1504,123314344747334449559617602),(1507,14508622630532926236950536),(1508,968378385771577503),(1509,972895723387936791),(1510,819752446477123600),(1514,8892262985418564313228),(1517,986391683158671500),(1518,1085495069048758447),(1521,13208332681418425835527),(1525,139104865722574),(1526,74961370777932934717628548),(1530,990904630581035153),(1531,8892267488468435869836),(1532,6493970066010503446663),(1533,194072191680574),(1534,51509734994936261081140763764432666646),(1539,3456759802610970293228846808983953707041439748),(1545,4612194984565821636688),(1546,67102983763327300746215558),(1548,139104395649186),(1549,1153054010859307213),(1550,972895729294188692),(1551,4169428079251954999304),(1553,123709487833241),(1562,34156213124709237045723168),(1564,1720437186371412047),(1568,100616857968790),(1569,84122707042437),(1573,140748361293969),(1575,1531274456344207385),(1576,61147003104704680988997221355635703874),(1577,56826646987983072070380302455355416580),(1578,1117016417612955807),(1580,463926292459585556),(1581,855787295776981137),(1582,1477242804748099601),(1583,8191129076934062063766),(1584,3137865),(1586,186923352809492),(1588,12617964804669589348377),(1590,1387141674270367764),(1591,1013422626436186257),(1596,126457663250599),(1598,136349105725449),(1602,1085480221950484616),(1607,77379554463060768196911254),(1612,262470492037476332793527459884),(1613,563009333559541792),(1618,2951794321361308123144),(1623,262472003526792244406432153644),(1626,1040453574142976135),(1628,1135032458006888515),(1632,8191286718314182787217),(1633,228706606628926),(1634,14020088513049064284205),(1639,3800484172986658922516),(1640,195719848542244),(1642,136349710721158),(1648,549495783079452719),(1651,1860047126156558374),(1655,14093875484396838723671),(1656,136355548766289),(1662,4169459609949992108080),(1663,1657386792662081584),(1672,11363649242107862130708),(1673,15089828501747556081668),(1674,51509734935509093791522631834990166022),(1679,3911115110478472429574),(1681,11437373172956055117849),(1685,1720443784716410974),(1688,8301967182756440096913),(1689,10920927384338698674184),(1693,968361341327933576),(1694,1860043277261791294),(1695,120958896783493),(1696,262472608284849956897687650308),(1697,1035949974583173326),(1699,1657386792661942317),(1702,9150274191577006022788),(1709,4575269945379467411500),(1712,10330568516986596392967),(1715,3210102794234831904775),(1716,391847256133115929),(1720,202326246514768),(1722,1153022121666142361),(1728,12282331286),(1736,59847953106111429574983815),(1737,210013029638203),(1738,14610330271413866733609),(1739,14610384314611744227394),(1744,13208364209364596613161),(1745,1540278906819895303),(1758,4612194981814827728934),(1761,1603338098971279396),(1763,1026904284635504661),(1768,783720904035393691),(1769,76472675441733133778714769),(1770,563003285573910548),(1778,62128246087688),(1780,999920074226868371),(1781,132506252140706),(1783,14094969864054763257903),(1784,12581165902558564524052),(1785,309517049787010571166262927366),(1791,762659319474222659128772468740),(1795,1116993323573371012),(1797,1080991469421314214),(1798,1116980129031184516),(1799,136354543149262),(1802,1116971878934913049),(1806,32040039493017731109896198),(1819,13208377720165357772847),(1821,6862963503626974257287),(1823,1035927981732978822),(1825,140754132893879),(1831,9150670551780159004831),(1832,3023159),(1833,846764151053377676),(1835,1657386792662171725),(1837,1387141674135879699),(1839,1387141674538803220),(1841,188022595969046),(1842,1396146124611772457),(1843,12618072893808955547667),(1846,18135916674775919785852948),(1848,12618036868861837647879),(1850,62129319977047),(1852,115460385735011465050636398),(1856,999917328065290399),(1857,7181353014),(1858,1261037034869563414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696128 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33e0678af10c39 0x17ba0c2c0970309 0x37c421985b70b66 0x443d141e7834a) (w 0x11f41f842b78016 0x2ec0008a26858b 0xb944b98b530396 0x356c1718d93130a)) (q (w 0x6ec732854d0aea 0x2a45b1859b19fe 0x32c162816f010a 0x23ec318873d1a22) (w 0xbdc4ac88c911aa 0x199c332866d0cde 0x228c1408d3315b6 0x101c03782a710c6))) (q (q (w 0x1c740614001834a 0x116407f40858ece 0x2a0c02a82da8153 0x2aca02ac2990642) (w 0x211205dc78918fa 0x15c422240c385ae 0x2dc02280b281ff 0xa9c237891a808b)) (q (w 0x10c0ea83d314e6 0x2ad4283850504b6 0x23ec4b7856f083a 0x177c29d82f905f6) (w 0x6ee01580828087 0x48a0e5c4b518bd 0x4360df8143021a 0x11e08680470245)))) (q (q (q (w 0x2c043dc80dd0245 0x3682086c111183a 0x21344b7878507d6 0x6ba088c56f10fe) (w 0x178c1f98593079e 0x250c4678a611486 0x4443a786870e62 0x21fc426848b0906)) (q (w 0x174467082a7039a 0x4462b781630636 0x39e424e81c3132d 0x15bc4b788fb166e) (w 0x75625d8cc0837f 0x96e2288051030d 0xa6610a8e3f0035 0x5340a78e3b0245))) (q (q (w 0x8b2162c183030e 0x1fc09f42cf848e 0xb8e17c8e5e85bf 0x3582172c07517f1) (w 0xbc607a83751412 0x19603281a31329 0xbd62aa81a909f1 0xbf617d85551576)) (q (w 0x260a183c4a51ce1 0x6c410a430984aa 0x1260ee8049045a 0x82a0eec2050459) (w 0xd6c423430b8366 0x1241064311913a 0x5400781228093 0xfb4629400f8032))))) (q (q (q (q (w 0x5645885b70856 0x2bcc57c80e7001d 0xc403e809e8033 0x90c1248214813f) (w 0x90e06582de81cf 0x121c49283510169 0x92610282ce816b 0xa624185e30051)) (q (w 0x15e00d80570531 0x1e6214cc24b066d 0x106a167c33f048e 0x2dc3748251077a) (w 0xd5c1dd42df8112 0x1d408d8d90862b 0x11c2195c37d03ca 0x29042ad433f86e2))) (q (q (w 0x2aac07783ee8687 0x2b646ca43498446 0xb1c06282230692 0xabc214891a8693) (w 0x11e5808046855f 0x15a21a7c0990805 0xbc3d04355854e 0xdbe17c8b9c86bf)) (q (w 0x59a1bac1590bc9 0x22dc00a417982f2 0x46c4d3401580e2 0x1d403d86f28237) (w 0x340098122870f 0xb841c0400d802e 0x1abc01e401380a2 0xb863018308802f)))) (q (q (q (w 0x27a184c00d0879 0x5ae69d816b029a 0x3264053835310c1 0xc746a385990ac6) (w 0x92c15040a78636 0x7c01984fe8703 0x8b2019c55f0366 0x171c3c0438d9626)) (q (w 0x73c0fc438f8ed6 0x3460c406180c2 0xc3425d818683f3 0x374c04b810b17ea) (w 0x1242186c00d1396 0x756085830d03aa 0x204c0ac430d8626 0x9f467f43938ad2))) (q (q (w 0x257415f43958aee 0xc9c1324399857a 0x351c1a1439b823a 0x3a1415a8ad88687) (w 0x35c15386470c56 0x96612c8824856b 0x48a1cfc10b0f95 0xd416f43a1829a)) (q (w 0xb940a683870246 0xc5c10e8dd302da 0x5b600680890422 0x22cc48983f914e5) (w 0x105400742118ade 0x3430242df881e 0x37e30480de85cb 0x139c18bc4870f99)))))) (q (q (q (q (q (w 0x7a62dd81e9001a 0x18fa1d1c1cd0781 0x7a214ec139053a 0xc741cc41e9801a) (w 0xe9e15383a302c6 0xebe6288b57109d 0x11ea1ddc6bb0109 0x27f44db43bd8ade)) (q (w 0xfc3d04085810a 0x1e8c3d287ad0f52 0xf0624388ac807f 0x22721cdc00d0735) (w 0x2dac3e643c5890e 0x35c1cc43c9890e 0x1a1c24383d1914e 0x58c18e82a70f0a))) (q (q (w 0x333c62843db8ade 0x121406b868d0e6e 0x1314253848707a2 0x58c18e83db0942) (w 0xf240628bab054e 0xf2600583c50ade 0x9ec1258419149d 0x15bc20287cd0542)) (q (w 0x10641c087cc87a3 0x2c1e883c487b7 0x28b21e8c3c1090e 0x474150826f040a) (w 0xf4424e831707d7 0x18ac1cc4317801a 0x134c5d08701063a 0x1d40f743d1854e)))) (q (q (q (w 0x67414c820d042a 0x92c467868b05ee 0x9743d8834280eb 0x23544b788fb0e6e) (w 0x7be2b786870d1a 0xf440f780750831 0x2c2798275080a 0x229c15380c50ade)) (q (w 0x1d744aa434381ae 0xdc40d48c990342 0x21423088cb06d6 0x3142b7840506ae) (w 0x13bc15380d901ae 0x11fc24283431126 0x2eac00583c5114e 0x2161e0848712d2))) (q (q (w 0x356a0d0c4f3075d 0x127c10b8e370f62 0x1c4c38f873d0ed2 0x13bc06c82b515b2) (w 0x1f3c5a981a11126 0xf142b788a7090a 0x131425082a70016 0x254206cc4a7098e)) (q (w 0x68663682e305f6 0x2eac042848701b1 0x25a41e48317018a 0xbec1c240858782) (w 0x7b4630839081b3 0x1a9c1fc836b063e 0xaa20f6c21b12a2 0x19bc4b7873d0052))))) (q (q (q (q (w 0x9f40e48aab0cca 0x120c17180d903da 0x2a3a014c0710916 0x191449e82230632) (w 0xa4343868f11f6 0x20e42b7884d10fe 0x10ec005887d0222 0xa0c05283908223)) (q (w 0x19fc1fc836b07ba 0x15bc108861b12a2 0x34ac3b189ab0eca 0x250c1188750814b) (w 0x2dac3df41ed8aa2 0x7b417180a48423 0x15bc69587690c56 0x1b459740a58ba2))) (q (q (w 0x1d42f1877f01fe 0xdac1fc8839119e 0x1b42b141ed90fa 0x298c39b87b10722) (w 0x7b4343868d11f6 0x29437783f906d6 0x213443f843b04ea 0x44424584830ade)) (q (w 0x20e4005887d19c2 0x338405241ed8ba2 0x1d7c57340a58ba2 0x254405283d3079e) (w 0x152417e805305f2 0x33840f6887b09de 0x122c08882111072 0x220c2b785d10906)))) (q (q (q (w 0x1e7c43e8361064a 0x16ec042887f109a 0xa5a042c00b03d2 0xdc401e41118b7a) (w 0x128c1ab8a5102aa 0x1af436c88911146 0x129c5a986af056a 0x228c21d84c5098e)) (q (w 0xa9c448848510c6 0x1c0415a8a4883d3 0x35c1e884d30aea 0x1a141418cfc83db) (w 0x121423f87cf1932 0x2a7c02d83ba8423 0x15bc10883cb06d6 0x22c4de42118496))) (q (q (w 0x160c54f8745070e 0x84444d81df04f2 0x6a41168253012e 0xd5c48784611626) (w 0x218c451847d02da 0x101415388910626 0x1e2412588851156 0x10140f68189001a)) (q (w 0x228c3e589cb03d2 0x121423f85db10c6 0x224444288ab01ae 0x2c4c13781dc8353) (w 0x1f2c193811d0542 0x7760068313093a 0x23ec4208c3902a9 0x1bd4033805f124a))))))) (q (q (q (q (q (q (w 0x10142698b7f0dee 0x224445588a301ae 0x1f2c1c0878880bf 0x21140ee805f0312) (w 0x17e44284850352 0xc9c1508b130491 0x17a0aac00d0626 0x17e04287ab0b82)) (q (w 0x17c2e080b11121 0x17e04287ab01ae 0x34112831303e1 0x17c0d4c6030f96) (w 0x22fa02fc08508fa 0x23ec4a1892d097a 0x174437b86f511ba 0x77e625878883bb))) (q (q (w 0x32620f4c00d0751 0x7b673688d905f6 0x237446a821917f9 0x4dc31f863d12b2) (w 0x2b640f680cd036e 0x33615385d10946 0x7c61fb862f1141 0x4da066c0cd1491)) (q (w 0xc3c469413795b2 0x221402f82c28423 0x40463e405f810a 0x298c05d408580b6) (w 0x233c0c282178d1a 0x34fc17b89df0156 0x196c6ff4225801a 0x1cf433a862b0463)))) (q (q (q (w 0x14c2c982f905f6 0x85a124c0d70ba2 0x178c1d588cf117a 0x20d419182490a8e) (w 0xf2c1b5822502a2 0x15bc67080a50dde 0x218c45184c308fa 0x120c06b88ab0ba2)) (q (w 0x13cc0c988af0916 0x85e00e80090f96 0x7b40c6806d07d1 0x145c56c86570386) (w 0xf2c1bc8d97072e 0xa9c245848301ae 0xbec39c824880db 0x151c029815305f2))) (q (q (w 0x8940a8832309fe 0xa44036827106ce 0x740dc82171136 0x228c261847d0876) (w 0x22bc45585d110c6 0x1f2c27980d70326 0x604028845680a7 0xd644d588a480db)) (q (w 0x54e2c982490e6a 0x1ec405d80a30ac5 0x1a3447d8a630e6e 0x54c2f188cf0d0e) (w 0x338405286ef06d6 0x174443188a30ade 0x54e245848301ae 0x305210bc37908ad))))) (q (q (q (q (w 0x48c0a681cb0422 0xa4410b827106fa 0x14c5c781531136 0x22bc261847d0876) (w 0x1f2c27988ab0326 0x741d04053801a 0xcac0768ad90306 0x2940c6889b03da)) (q (w 0xe5c37782270cae 0x10241fc87891b2e 0x11f421d805307ea 0x22ac43188a30986) (w 0x22bc245848301ae 0x14e00687cb0326 0x1f2c02983eb1089 0x14e02f87ab001a))) (q (q (w 0x63415080cd1089 0xe5c3c486570496 0xc5435a843118ba 0x152443188a306ae) (w 0x130c3e588ab1122 0x64c457848b0906 0x180402f87ab00a6 0xd64568405380be)) (q (w 0x36841b584ac814b 0x1a640d7871b08d6 0x86c56c86f10d72 0xd541f6831b0cea) (w 0x73467083a302c6 0x3362b785d1054e 0x35c31f89590051 0x61c0288e808053)))) (q (q (q (w 0x3b43e5832700a3 0x274075820282a7 0x54c11140eb861e 0x10ec06688450052) (w 0x1eac43188a30986 0x22ac02f8193115e 0x2952014c89b00a6 0x33637783d3165e)) (q (w 0x2b6434786450445 0x15dc2ba8d970342 0x54e245848301ae 0xa0420480cd1225) (w 0xcdc35f80b28343 0x6be0068627044e 0x2b040a883670449 0x6bc62588bd09c2))) (q (q (w 0x54c0d08789010e 0x130c23e843b003a 0x122c24188631146 0x1f2c0388193115e) (w 0x178c1e141cb801a 0x6840a981a300ca 0x120c06b82810812 0xb120a9c0710916)) (q (w 0x13840d782270112 0x16b40a987891896 0x10ec3e581cb171e 0x218c45184c308fa) (w 0x22ac0c988af0f56 0x54e006805f00a6 0x67c4ac82e312a1 0x35c1118bc70c7e)))))) (q (q (q (q (q (w 0x298c1bf41a180e2 0x15dc39c41af8c46 0x9b433789d28397 0x72c2cc897b0e7a) (w 0x1d5c346894305c6 0xa0420480cd035e 0x218c451878904ee 0x122c24180d70ba2)) (q (w 0xac40d40cd80e2 0x34c445e830f0406 0x240668afb010e 0x22bc261847d0876) (w 0x47419381870326 0x1f2c42281f702a2 0x3ac0914009801a 0x61c0a68009058a))) (q (q (w 0x1f2c193811d03ee 0x17c02988ab08fa 0x343d58153108a 0xcc448e82e28013) (w 0x9f413f859112a2 0x396c30f402b8ba2 0x290c0e381a30bc6 0xb8c55581fd0b2a)) (q (w 0x2564311873701b2 0x1c406b863f0c86 0x14e2458483072e 0x17c30080090051) (w 0xa60068dea8013 0x33630681e90f95 0x350a004c05f0012 0x2c58d84e307be)))) (q (q (q (w 0x1b7c3e040eb88b2 0xc820a9c7c90f86 0x6be0068ae9040a 0x12d42de800b02a5) (w 0x182c2dd830301d6 0x3ae23e805f0012 0x44600581110b9d 0x2a409088e9001d)) (q (w 0x3ac303845908fa 0x22ba004c05f0012 0x8f40e0405f8b82 0x46c63c80570426) (w 0x23c3b7405788ae 0x91c1c640a982da 0x2df40548b45121e 0xd34465854700ae))) (q (q (w 0x38c66a813d0ade 0xc4c085815502d6 0xd5c44288ab080a 0x13bc004852f08fa) (w 0x1f2c00688911136 0x146202bc05f115e 0x16404e809b06ca 0x335409e81e506fa)) (q (w 0xc4c23e810b02d6 0x22bc02b87cb0012 0x52c0188cd480af 0x15c02cc7cb0982) (w 0x2dac42240578012 0x7541948dd28153 0x423087890196 0xc4c455847d054e))))) (q (q (q (q (w 0x340048357034a 0x224445787cb0152 0x6a4442805700be 0x2214243847d115e) (w 0x116c306801880af 0x17e61187ca8033 0x24008800900ae 0x1ec46a381488013)) (q (w 0x25bc47d87371c6e 0x13bc2b786870d1a 0x21c03d86e880af 0x2640c38b8f01d7) (w 0xd7432c40998496 0x3cc155862b124a 0x1c0437b841f094e 0x35c26a83d101aa))) (q (q (w 0x15d41a980228237 0x46c49d87010dee 0x2e62011c0d713e6 0x34fc03d8a9f029e) (w 0x243c12585ad0132 0xe64463411b801a 0x1bd4130862b11f6 0x1f8c26685af0e02)) (q (w 0x5b408d4149854e 0x119c01181890f12 0x52424e831310c6 0x35c45587cb080a) (w 0x228c44285db0f56 0x92c075411b8012 0x16b45f581890f12 0x1274233811b0046)))) (q (q (q (w 0x243e584050292 0x176c45588631146 0x343d580d7110a 0x4741028c4081d7) (w 0x21143e5811b8542 0xdba075c0eb023b 0x32644a8841d11fa 0x4642a884a1094e)) (q (w 0x2467880411826 0x22ac67088631146 0x4da0a5c89b0ba2 0x1433a81b71522) (w 0xbe417d864704c2 0x27cc4e187010dea 0x11da002c5d1080a 0x1bdc20f88dd13d2))) (q (q (w 0x228c00241379722 0x6240ef400590c6 0x1f2c0a58501000a 0x3ac45780090c1e) (w 0x343d588851156 0x10a42138300800b 0x16002811c81d7 0x31b20a5c7cb0612)) (q (w 0x107c2d84153930e 0x2dd446d885715b2 0xbe417d86790cea 0x10ba0aac5d102a6) (w 0x2fb4228807b009a 0x343c4890f16fa 0x31f42038a6c809b 0x248c434416d8f12)))))))) (q (q (q (q (q (q (q (w 0x2fb4076801d04be 0x2df404c801308a2 0xedc47140138012 0x21442b8975053a) (w 0x5b418c8013075a 0x19e42c5886302aa 0x19d430d87210cb6 0xbe444d8ce105f6)) (q (w 0x228c00485d102a6 0x7612a83368027 0x15942c4820704a1 0x2f540268101082e) (w 0xca4487804b0112 0x4c0c48789003a 0x54c17b825508ce 0x1eac44280050ba2))) (q (q (w 0x340a588af0012 0x346e8848c8027 0x134420f8ad8803b 0xfd406a404b9172) (w 0x21c03d80ed016e 0x345be85ad08a6 0x23741308374809b 0x25d431f863d06ae)) (q (w 0x1341d680850272 0xbe412a858b08ce 0x5b42e8815305f6 0x1eac442814b115e) (w 0x1a52026c0050012 0x167c16884ff086e 0x5ec01d833d0386 0x2bc05b8037006a)))) (q (q (q (w 0x21c03d816701da 0x3c2d6815108a6 0x1044149825516fa 0x5f419b4035801a) (w 0x22c059807b0b5a 0x119c01a84170202 0x95402681890f12 0x17440a982f7054e)) (q (w 0x1eac0a588af110a 0x3400280130012 0x19e442b804a800b 0xbec33a40138cea) (w 0xde56c803585f2 0x1f2c3d580d70009 0x77c3e54005823a 0x291c5e584cc8077))) (q (q (w 0x18fc35a86f70446 0x171c360404b880a 0xea026c7ab000a 0x1400480d705ce) (w 0xee00688850f56 0x1ee448854903cd 0x22ac026860f0075 0x1360068b0a8077)) (q (w 0x188c1b78ba303f5 0x338434a869911ba 0xa9c11a81cd0d72 0x179445740858ba2) (w 0x29840cf85c102e6 0x13542db85af07ee 0x2374380843318ca 0x191c1a98959124a))))) (q (q (q (q (w 0x19ac41089750c7e 0x1c406b858b10c6 0x13204cc5c71122 0x5ca057c6030626) (w 0xddc05bc42706a6 0x1c0421984390bca 0x18fc323892511ba 0x2dc2f240d58ba2)) (q (w 0x249446e84330872 0x53c00f822c816f 0x6ec0418167005a 0x22c2ae804517ee) (w 0x341518101082e 0x2f543a3800e805b 0xb419b890f0112 0xbdc06a822301da))) (q (q (w 0x2bc457824d05f6 0x6243e587890546 0x119c2e388910132 0x162c00288630012) (w 0x1eac06b88850076 0x16cc6734005801a 0xd41ac8230805b 0x256449282610872)) (q (w 0x35c0a9863f0c7a 0xbb4052403b8ba2 0x3bc0de804586b2 0x1e2463e8409026a) (w 0x20e06b897110c6 0x19e421c8359019d 0x1a1c347826112ce 0x1c946ff409981ae)))) (q (q (q (w 0xa9c06b80210266 0x63413087ae8043 0x19c21c81390d9e 0x8407781bd06b2) (w 0x8606b89710132 0x130c01080a30105 0xf8401d89710132 0x35c0a982f905f6)) (q (w 0x140c988af0ba2 0x1eac00488a310c6 0x19e24d86948043 0x10cc2f285b30085) (w 0x18fc31e892511ba 0x10e32382290ba2 0x224041c1b304a1 0x22ac010811c8147))) (q (q (w 0x10cc21484b68043 0x2564492826107da 0xa9c06b863f0c7a 0x34545518348815f) (w 0x3bc04c868b07da 0xa9c057822312e2 0x35c4a682fb05f2 0x14345e440af8ba2)) (q (w 0x13fc14a87cb1d02 0x24b40ce8319093a 0x151c0bb8a610172 0x17942db842706a2) (w 0x23ec21984391186 0x18f44ac892511ba 0xbe403d85c70c7e 0x174406b894d05f6)))))) (q (q (q (q (q (w 0x218c45580af108a 0x1f2a03dc0091146 0x1ec11180ed16ca 0x218c45180af108a) (w 0x22bc00487ab1156 0x8601080050326 0x243a03dc00d0459 0x3450140b9801a)) (q (w 0x35600689de819f 0x4a2080c00d15d1 0x34558411d801a 0x4ce0068c5a8253) (w 0x2d120a5c00d1895 0x341904155801a 0x5ee006832c82db 0x55a0bec00d1459))) (q (q (w 0x341464157801a 0x6de006881a8353 0x2aa0ddc00d0c41 0x3427340ab801a) (w 0x7060068264837b 0x1520e3c00d0589 0x341674055801a 0x77e0068b6683ab)) (q (w 0x82006c00d0091 0x33fa002c005019a 0x862b781cd0892 0xe52024c29b0999) (w 0x13320f3ce651ca2 0x120f4c49d0bf6 0x53403641ed873e 0x57c374406d8216)))) (q (q (q (w 0x27421081810376 0x27c69d8cd5036a 0x1408584bb00da 0x1b3c2f0801a813b) (w 0x4f42118a0f033a 0x5ac448852f0196 0x2404e8beb0b82 0x1444d88ab0ade)) (q (w 0x2e419d401b8626 0x91c10280d5013b 0x6ee30781b5819e 0x1402c87cb0036) (w 0x1bc14080208037 0x16618981328043 0x25c02c80d5043d 0x53c010878916ba))) (q (q (w 0xc6424e81870306 0x2442281630092 0x22140f6856f080a 0x70c0f440219156) (w 0x8419382d700a2 0x6c0f684050012 0x1f2c45588851136 0x32c01c8cd48037)) (q (w 0x37404f40219146 0x266201cc1430282 0xe4082810f013e 0x224414380328093) (w 0x2b3c17b855302aa 0x17a41b785e5198a 0x23ec3ac893d12e6 0x95443186cf12ce))))) (q (q (q (q (w 0x24c1bb40338ba2 0x276445f40599142 0x1b43c4849d080e 0x8469d809f00fe) (w 0x22bc2e880590066 0x2444d800505c2 0x12742038b488067 0x27c03f806d0f12)) (q (w 0x1d5449780211a76 0xc6419b82f70bd2 0x174402c82550066 0x226c00282e1115e) (w 0x12010c7cb0012 0x1841df40338092 0x188c2f482b9006a 0x1a6449288dd016e))) (q (q (w 0xb435940498d2a 0x215c1a9895f0592 0xb6203806f0be6 0xb44d683b711c1) (w 0xb62e8806f080e 0x71a030cb7d15d9 0xbdc18789f5093a 0x62c1518c43066e)) (q (w 0x193c390802d0f12 0xc6c31986790c36 0x3384024822b0632 0x7341538025046a) (w 0x162c09588a310c6 0xc2445785d100b2 0x226c004810b0152 0x863e580050042)))) (q (q (q (w 0xb63ed8c4310c9 0x6e44280210035 0xca010c08b036d 0x126002801b08b6) (w 0x1f2c08584b504b5 0x22ac2b781630632 0x116c0868019108a 0x226c02480050036)) (q (w 0x2df410b87448033 0x298c00b401b8032 0x18e436a84a716a6 0x12640b580cb141e) (w 0x22441ab801b075a 0x10ec18989cb0b82 0x140445188630012 0x1445584050032))) (q (q (w 0xe7c3e588850376 0x81419b4017800a 0x794109401b838e 0x1f2a024c13d19aa) (w 0x12409f809f16b2 0x64149803304aa 0x5c002839f000a 0x2c434a8006802f)) (q (w 0x10ec2e08891050a 0x32c18640338012 0x224400080b10f12 0x22ac01983190b82) (w 0x2fec0b04001800a 0xdbc46189508067 0x2542024c92511ba 0x115c17c83670712))))))) (q (q (q (q (q (q (w 0x1a5435a8007129a 0x127425384a10092 0x8d40f3843b0066 0x582019c2a70ba2) (w 0x230c213885703ba 0xa9c49288dd0d96 0xd4c42b406d8ba2 0x1bdc1bb8161007a)) (q (w 0x1ab41a5806d0d6a 0xc6c31986790cf6 0x174416a82350066 0xa9c0f38001115e) (w 0x228c43180090876 0x22ac20280190a02 0x1f2c08588850152 0xbe45394001800a))) (q (q (w 0x600080168067 0x10440d283f10f11 0x272c2e087451122 0xf600c8009032a) (w 0x1da40fa82591279 0x1a6434e84a70c46 0xafc07080071362 0x17942a384ff033a)) (q (w 0x237405a85e906de 0x1744153823512b2 0x27443ca893c800f 0x146c00386950ec2) (w 0x182003c58b0a02 0x215c47040618216 0x19e403083ad02b2 0x1c18c831d0636)))) (q (q (q (w 0x101c06888910a12 0x228c431843b00de 0x42c588850032 0x5c1538235000a) (w 0x1e00488af0ba2 0x32d40448cd517b5 0x1d1403080ab0172 0x354729406196fa)) (q (w 0x22c09e8bf7005a 0xa8c0308c85082e 0x352016c10b0822 0x1b628d826917ba) (w 0x224403680071089 0xf4016878901a2 0x221400c80050012 0x5e2016c001002e))) (q (q (w 0x2fdc0598cd501aa 0x321420b808b00e6 0x1044151806108a6 0x1c3c440618216) (w 0x434422803d00c2 0x5c4428019005a 0x17c3e580050002 0x81404e4001800a)) (q (w 0x17241a04005819e 0x283c2b786d50e6e 0x1e3420280d70f86 0x143e087c9000a) (w 0x2c18985ff0b7a 0x215c0f781a6800f 0x158a00bc4a1054e 0x23ec39b825d0f62))))) (q (q (q (q (w 0x1b3c36a869d12de 0x5c1a984390db2 0xa9c01181490312 0x35c20280450ade) (w 0xc4c00287be802f 0x2422c80070bfe 0x12462840058002 0x1cdc08b8d711a8e)) (q (w 0xd5c1a9896f11f6 0x1bd437d84a70942 0x4bc49d8c350dee 0x1e2b7840513e6) (w 0x4dc41e811b0f85 0xbec04c4019880a 0x54c4b8807505f2 0x1e0c08d883d0076))) (q (q (w 0x9d400c81890f86 0x227416a85d11112 0x6606b800b112a 0x129c250805700e9) (w 0x52c0a480170b9a 0x1f341ed878b108e 0x35c202800b114e 0x26200bc1890032)) (q (w 0x8e06b8dff12e2 0x92c14c80a30171 0x46c2a389ef0eee 0xa64051816c805b) (w 0x1f043db876d0496 0xbdc17c8023005a 0x215c32e81ad0582 0x10c29d85470aa2)))) (q (q (q (w 0x174408c80411826 0x1140c4801705d6 0x101406b8019000e 0xdc40e98dbc802f) (w 0x1e5c2478c99077e 0x2d4c2a8878d0236 0x10460980590942 0x1eb42b785d10232)) (q (w 0x5d400b87a50f46 0x2da00bc00b080a 0x270c37b835705f6 0x25c2016cb911276) (w 0xbec34780990c8a 0x17340a9807505f2 0x1e1c08d814b1086 0x217c00581890f92))) (q (q (w 0x4a01dc5d1113e 0x54c67082f905f6 0x46c3e440138ba2 0xffc009803d9086) (w 0x174402c803b005a 0x217c44f8347115a 0x2400b87a91132 0x4e00280010016)) (q (w 0x5e41c811b0f7d 0xb606b85d102a6 0x8c670865b0069 0x5c011c2f90ba2) (w 0x10c0228c130aa2 0x21fc175884d01ae 0xe0c5564017805a 0x249438c84390866)))))) (q (q (q (q (q (w 0xc6420e87610ec6 0x5c204877f0532 0x35c2b7802d05ee 0x1e7c43e8883110e) (w 0x116400580090026 0x52a002c0050002 0x72422440138bfe 0x58a00bc40b04fa)) (q (w 0xb615383a30732 0x2c3e180130f05 0x17fc0a587768027 0x1db201dc5ff0736) (w 0x17fc01d87b702ae 0xd4c25086c88077 0xddc2668d470b26 0x1ad437b87331702))) (q (q (w 0xb2c7414057880a 0x25bc1cc82230a0e 0x1cf439883bd0c8e 0x164628819f0d92) (w 0x16bc2d9842714c2 0x10e421983530b6e 0x5c02b8959124a 0x5d42ed80130ade)) (q (w 0xb9c00585c7080a 0x4e21d80d700e2 0x1f0c0578b6b1079 0x15e0058895113a) (w 0x1f340168b6b108d 0x15c00b856f114e 0x17e038840501ae 0x253402c84a10065)))) (q (q (q (w 0x17c2e881191826 0x1c40098057002e 0x2c202817501ae 0x5c1398c348027) (w 0x253417c895104fa 0x5d4338864f080a 0x164020856f0f4a 0x304c2a884a10ba2)) (q (w 0xce3d184050232 0xdc419f81cf1589 0x1045a9803315c6 0x16ec3d680338232) (w 0x4c3d287a30ade 0x4e005840502ea 0x129c1f980f300cd 0x7340a4868b07d2))) (q (q (w 0x62401d82a70746 0xee2ed807114da 0xec5da804d0f91 0x217c44f85ff0626) (w 0x350201dc00b1132 0x2804267842906e2 0x249453187010866 0xd4c31f86430c8e)) (q (w 0x11403889750272 0x14542d98be28083 0xfdc492896f0866 0x1041c1863f0c7a) (w 0x10603889750272 0x128442e81731441 0x2804266835306e2 0x174402c80451702))))) (q (q (q (q (w 0x98c0ac8a20809b 0x75c45f892d084e 0x1d8402683ff0992 0xbec05b86b50dee) (w 0x1744126805905f2 0x171c020803b115a 0x226442f889f068e 0x4e00580130f52)) (q (w 0x1efa01dcab90871 0x17fc01688390736 0x5c2b780d710fe 0x2c43e80710bb6) (w 0x20e2016c459109a 0x21342ff83a702ae 0x21f42b780d710fe 0xb4204877f0bb6))) (q (q (w 0x1164441800b0f3e 0x175c5b0402d8026 0x1a4437780510d9e 0x2802026c43b093a) (w 0x2494531843301d6 0x1c401d863f0c86 0x1a740e6844c80b3 0x73c38540618c56)) (q (w 0xfe421c85150706 0xa04031805080cf 0x3b43df818d064e 0x19e411181390caa) (w 0x15bc038801700b2 0x2134057883910fa 0x253417d82f910fe 0x109c015405181ae)))) (q (q (q (w 0x15bc06b843300ce 0x1efa015c3f90802 0x88c69580ed009a 0x1b64367864711f6) (w 0x14420083f90056 0xb444380af1072 0x21f444180d70ade 0x4c3cf884d10fe)) (q (w 0x24002800b08b2 0x6444c40058002 0x42dd800b10aa 0x35c00340138012) (w 0x1cdc05388f6800f 0x1284423869d14c6 0x1b6436a8131094e 0x10e401d86390236))) (q (q (w 0x35c4538b4f0ade 0x54a00cc4051972 0x174441d85510046 0x222c08d8c130086) (w 0x35c0228019015a 0x1f0200cc4051972 0x1c00c87cd015a 0xf2003c4051972)) (q (w 0x22b444784ef09e2 0x240098007113e 0x400285bd0b76 0x1c1f3803e800f) (w 0x400585bb0b7a 0x4e0798514800f 0x263c520836b15fd 0x23745cd82e30092))))))))) (q (q (q (q (q (q (q (q (w 0xafc0cf8429084e 0x256449284330b6e 0x15c00b805f01ae 0x11401d834506a6) (w 0x16ec038804b01ae 0xfb401b4017880a 0xe8c6368ce1010a 0x662e88071054e)) (q (w 0x1f2400c8b6b1085 0x22b406b80410312 0x5c44c885f113e 0xca00bc00b0b76) (w 0x1e8c3d283e70ade 0x1ea42dd87ad080a 0x2c0048007002e 0x283a003c0050002))) (q (q (w 0x16ec0004017864a 0x27a44888c128033 0xf845c440238a92 0xf84444402d86c2) (w 0x2bbc2fc81968067 0x2c21d87c1004e 0x15bc011860b0242 0x9e0d781d48047)) (q (w 0x2c2de80230065 0x140048361005a 0x8e00080070032 0xabc12e82e3180d) (w 0x25bc06b85d1054e 0xde3058026805b 0xbd40d5802d1086 0x1a74315870f19a2)))) (q (q (q (w 0x10e436c86cf0daa 0x16f444784ef06ae 0x220c42f889f01ae 0x2401187a91132) (w 0x1c00c83610016 0x1c7c1ec40198002 0x8e03081cd0db2 0x1b3c3238339037d)) (q (w 0xd84028802b0db2 0xc9401188390b76 0x21fc43e88830ade 0x442015c00b109a) (w 0x3bc25b402d8c16 0x15ec1aa82e307da 0x73401183a307d2 0xee06b8071054e))) (q (q (w 0x14004802d0055 0xae0008019000e 0x14015802d0f3d 0x440008019000e) (w 0x222c01140058002 0x1f0a003c2c7018a 0x1f3200cc00b037a 0x1f02011c5bb037a)) (q (w 0x1824067402b837a 0xb6000800504aa 0x13bc3c687c509e1 0x64011802b005a) (w 0x6600080050b7a 0x182406781010f6d 0x4002801904aa 0x83417981908033))))) (q (q (q (q (w 0x370c1e3819d0a8e 0x5c1ab86d50e1e 0x182422c887b10fa 0x804005825501be) (w 0x1400485bd0032 0x25b410a40178002 0x171c4444019841a 0x4a011c00b056e)) (q (w 0x1c1f486d90af2 0x222c03880d700c2 0xb1c06282a70f42 0x1e0118025039a) (w 0x21446e382ef0081 0x3a0c2e380138f42 0xa8c080402b8c12 0xac3cb80d1071e))) (q (q (w 0x1a009c0230026 0x16f400940078b7a 0x2421d80071d06 0x40028609002e) (w 0x4e035887a800f 0x16ec181888b0075 0xb1c009806b018a 0x20ea009c58b0046)) (q (w 0x4c11985c70052 0x11d43cb40138a4e 0x4c3cf87a1004a 0x8ca009c5270046) (w 0x1e7a011c5bd053e 0x1c009802311da 0x1400080090c12 0x60008011002e)))) (q (q (q (w 0x22ac00080c710ed 0x72c43340058f56 0x1d643b3868f0432 0x122c18e831b1212) (w 0x228c4318d6901ae 0x64c45785d11156 0x21dc07b82a7110a 0x1e00287ab0002)) (q (w 0xdb42b7896f0a05 0x8742c180548013 0xa440f18e0b0a26 0xb7c0a881a88027) (w 0xc9c232824b09ca 0x127435987cb0176 0x226c1b6867d0012 0x423e88770026))) (q (q (w 0x22140c988af0f56 0xb4a00bc8ab000a 0x1d9438a85d51bde 0x1c6c3a787090e62) (w 0x13bc004846b0956 0x15242e8867d0a86 0x1f2c19382d88013 0x24011c89b03c6)) (q (w 0x1c42280171122 0x144428193115e 0x21dc45588a310c6 0x40ad40058002) (w 0xec451b8a3e800f 0x296c05240098772 0x344c1fa8d1f0346 0x11cc27280f501e2)))))) (q (q (q (q (q (w 0x241cb846501ae 0x19f4442849d08d6 0x226c73a856f06da 0x379423e88a310c6) (w 0x1eac038800110ee 0x5e00383048013 0x88c0d0857700a5 0x192012c4830916)) (q (w 0x3c46898d1f04d6 0x35c140802501ea 0x1c46f28483072e 0x9f402940258916) (w 0xb8c06c81cb1486 0xa606b863f12b2 0x94014818d0cd5 0x122c24186730ca6))) (q (q (w 0x218c004801701ae 0x1c4578de51146 0x1c400088ab10ee 0x34fa002c7ab000a) (w 0x5f403d8e07029e 0xc9c06a8337040a 0xdcc25586348013 0x348c34b893c802f)) (q (w 0x1e00388ae8053 0x1d5449780d711f1 0x1eac00088770bd2 0xae00385d1000a) (w 0x32bc64c85770051 0xa617d82f90956 0x246c00982b316f5 0x123c12b86ab108a)))) (q (q (q (w 0xf5c49e89511492 0x153c0bb866f11f6 0x288444886d90d9e 0x35c21283e111f2) (w 0x218c01582f905f6 0x443b87ab1146 0x1c2e888ab000a 0x51c35240139136)) (q (w 0x1fdc17480f7063e 0x1a7c7318b51117e 0x17443a788d111f6 0x443b842b0952) (w 0x1b7424980348057 0x3dc03b8e63063a 0x10ac25485d1054e 0x22fc3fb826c805b))) (q (q (w 0x313a01dc4a911f6 0x3314016803b0d9e 0xac4f4836f0bd2 0x22ac00287ab1146) (w 0x4c21580070ba2 0x30a009c00110ee 0x3b407b81c30632 0x23ec5578b2b083a)) (q (w 0x17442f4874f12de 0x443b836d0ade 0x29cc2008c128057 0x12a42e88ce10052) (w 0xef2014c2f90956 0x25441368a730802 0xdec20e402d8ba2 0x23e4367896f11f6))))) (q (q (q (q (w 0xbec014802d01ae 0x12a4255802b05f2 0x228c431867d06da 0x4c3d5800110ee) (w 0x164558007000a 0x19bc09a82b916f5 0xbfa009c0710c8e 0x348c467860d04aa)) (q (w 0x1a6c347888501b6 0x228c4228909049e 0xc3d580d7000a 0x3752014c00110ee) (w 0x21dc00187ab01ae 0x1ff4460402b8002 0x18f449288d10866 0x183415282230c7e))) (q (q (w 0xa4193802b110a 0x1443b80d7084a 0xcda014c7ab0002 0xecc00a402b81aa) (w 0x23744688a630e02 0x18f4321864712b2 0x5fc0cc40158c7e 0xc9c1518129029e)) (q (w 0x183460d8aec805b 0xc53c87aa807b 0xfe000887706da 0x383c01e8e4f09d9) (w 0xfc442860d191e 0xc9c07680051136 0x1eac01480f7108a 0xf6000846510ee)))) (q (q (q (w 0xbec0ec83ff03ad 0xda412687e311f6 0x3940a284a50d9e 0xc21280d7090e) (w 0x183401681de807f 0x146c5ee803f110a 0x140409285c71122 0x3dc4228327007a)) (q (w 0x228c431802901da 0x162c3d5800110ee 0x1f2a002c7cb000a 0xb63078029836a) (w 0xf62ed84c30375 0xfe4a189031295 0x10607e8d7501a9 0xecc1c940438f96))) (q (q (w 0x1d3c34386f50bce 0x209424482348093 0x66c22383d502ba 0xc6c02488d10886) (w 0xa9c2e883a5063a 0x44c488768093 0x90c3c4404b800e 0x1bf42668407057a)) (q (w 0x17a43ad87590c56 0x21dc15384a50ba2 0x1400384870002 0xaa026c04b01da) (w 0xb5c0ed803d04aa 0x3b40268845064e 0xf63e580070096 0x22fc05f82ad0ec1))))))) (q (q (q (q (q (q (w 0xe5c64c89510c9a 0x1342a789a8809b 0xa3c03782811bca 0x3792028c405094a) (w 0x193c026861500d2 0x134c4b5818b0912 0x129420280fb01f2 0x237424485e8809b)) (q (w 0x14402686f703ba 0x17440f3828f007e 0x21da026c405094a 0x132028c00108da) (w 0x1409588a310c6 0x21dc455803d0096 0x10a01ec0070002 0x176c26180050c1e))) (q (q (w 0xf6003803d108a 0x121c021c1f9115d 0x13601e8051108a 0x1c9c11782e90c65) (w 0x15f46c0842b0d8a 0xb5c0e18ad502ba 0x25ac1bb831907fe 0x1bf445f892d0fee)) (q (w 0x17a43a7875911f6 0x129402185d1009a 0x21dc07688a310c6 0x144422858b0002) (w 0x71a01ec04b007a 0x183c72140438172 0xf417b80070bb6 0x1e02888450986)))) (q (q (q (w 0x211400382690f95 0xf417b800500a2 0x7ec0e2818e800f 0xf6037828103fa) (w 0x3532025c1e305b9 0x57c041404d80f2 0x60405580b90666 0xccc1854051830e)) (q (w 0x26c06a801b0172 0xef444d401b809e 0x10bc07384090522 0x14418c80b90a8e) (w 0x335409d801b030e 0x2b2444d401b81c6 0x85410582910386 0x234102801c80a3))) (q (q (w 0x92c123833502de 0x3b470681b900a2 0x285200dc01b027e 0x24bc6d184351be6) (w 0x47c21887550dba 0x22441ab8549172a 0x109445588a310c6 0x6a00ec00110ee)) (q (w 0x137426f8de9013e 0x17440da800110ee 0x22140c988af000a 0x1f44cc401b800e) (w 0x14600280391c1a 0x1ccc3b08def1485 0xc5417c82fb0862 0x741ab854907c2))))) (q (q (q (q (w 0x228c431801b1122 0x21dc21288ab108a 0x64c45785d10002 0x1f2c0288007110a) (w 0x6c30680288037 0xe200dc007110a 0x1274004802709be 0xb5c44d81db0cfa)) (q (w 0x1f2c1938109024a 0x1400d8007110a 0x2600088771156 0x6740d98c591121) (w 0xb5c0bd82390416 0x2de409f8cd503c2 0x12c44d84250f96 0x21dc002801b0012))) (q (q (w 0x1400d8b3b0002 0x53466a80c88013 0x27c08180310f96 0x26002801b0012) (w 0xfc64c82cd1985 0x174403784091bca 0x120c33e8209084a 0x843c4401b817a)) (q (w 0x136c26b83ad0036 0x228c431849d18aa 0x359c0c988af0f96 0x221442282a7084a) (w 0x240008877000e 0x1d841c581068037 0x307c16686950d6a 0x1bc14084091bca)))) (q (q (q (w 0xf946b382090ba2 0xf200ec2a7084a 0x1ccc18d85991cce 0x7434a86670dba) (w 0x102460f803f059a 0x359c10485d10502 0x766f282a7084a 0x31540c0834f1bd1)) (q (w 0x1e24026814d18de 0x14451805b003a 0x243e58007110a 0x443b88451156) (w 0x76037801c8043 0x38c0218095085d 0x50c09f83b50036 0x1f2c00e8789000a))) (q (q (w 0x22144228193115e 0x443b8009000e 0x3354010401b9146 0x743c4801b00e6) (w 0x21dc4518193115e 0x1c4428009000a 0x6e45588450002 0x3154055818501a9)) (q (w 0x21c0b88c6f02ce 0x743c480e300f2 0x21dc45187cb1c1a 0x1442280010012) (w 0x1c4428193115e 0x2214066801b1156 0x9045d94009800e 0x3540be802b009e)))))) (q (q (q (q (q (w 0xb5c26e826f030e 0x2408483270082 0x6e0028007110a 0x221400d84df0081) (w 0x2400287cb000e 0xc9c06e8046800f 0x1f2c00381090282 0x20f2002c009000a)) (q (w 0x1e00582b701ee 0x1e72004c0110f49 0x443d4401b8182 0x1cec07f8950803b) (w 0x178c17c82fb03a2 0x29d4484848b0906 0xa9c07b895b09ea 0x12010c36d084a))) (q (q (w 0x2f02014c00103e6 0x1c44d7892900ba 0x182c0da87bc8057 0x182c0ea40318002) (w 0x21c40b4886e8073 0x314002800b0002 0x1cc472b403d858e 0x9fc18d8c9914e6)) (q (w 0x36f425484ab12de 0x2446708ac715be 0xdb40e685d10ade 0x10e008878c8083) (w 0x21ac43781eb1421 0x401480050016 0x49c73a8b88808f 0xca025c047000a)))) (q (q (q (w 0xce2ed887d078a 0x15bc52f83150e2d 0x11c02584f30066 0xce01480050016) (w 0x226400e836d14ed 0x443a80050016 0xa42ed88830782 0xc400240338066)) (q (w 0x35a441e40318066 0x182c01c80270632 0x8201cc00b056e 0x31a406286dd0562) (w 0x35c1b68425058e 0x182c0da87b68043 0x1401980390042 0xcc01b80290062))) (q (q (w 0x182c0da4021800a 0x1401980430063 0xdac21640218042 0x15bc4898b310b32) (w 0x55c13d877d0812 0x182c01e88370202 0x2124438886f00e2 0xcc26180290002)) (q (w 0x35c002800b0042 0x344c01d8396806f 0x1b3c17c80130a9e 0x253451080450db2) (w 0x1024012803f11f2 0x9ec3c185d11bca 0x182c41e810102ae 0x215444a80db00e2))))) (q (q (q (q (w 0x4e21280d70016 0x174433e80171c39 0x20fc07884af084a 0xbc4014835b08e6) (w 0x4c06b8021084a 0xa40198021006e 0x307c3b64017800a 0x55c0e0827b064e)) (q (w 0x11cc076860b0202 0xdc009801700e2 0x840198029000a 0x4402087968027) (w 0x2615b800907ce 0x1d243eb80ed0ef1 0x182c4ed81570382 0x6c00482b70022))) (q (q (w 0xa400280010026 0x1f22004c0210066 0xc9c0e040118062 0x11cc42180ed0f92) (w 0x2c44c80111066 0x443a860b01ae 0x7400280330012 0x452004c0050012)) (q (w 0x4600280090002 0x62009c4a703e1 0x5e122811d043a 0x6600481bd0009) (w 0x1eda00dc0d7126d 0x6c100800b002e 0x440048255000a 0x240028609004e)))) (q (q (q (w 0x34c394863c802f 0x20f40038741151a 0x162c002800b112a 0x129406280170012) (w 0x54015401b8022 0xd6c1b68013107e 0x5c01485d10036 0x4e00884a5018a)) (q (w 0x56145835b046d 0xff402482a305fd 0x20f400387830c12 0x62425280c50b16) (w 0x2400980150622 0x1400580110002 0x163c2d34007802e 0x298c50083f50996))) (q (q (w 0x6e36e86e111ba 0x1d6c50084cb0bd1 0xaf4346862b14c6 0x34f434383ec803b) (w 0xbec01a826d144e 0x16dc096801d05f2 0xc1c45887f5088e 0x15b42bd86090036)) (q (w 0xdb4197883f179a 0xc442e8800706b6 0x40098189002a 0x242c580050016) (w 0x4425280c5002e 0x1e22a80088003 0x4444a80db1079 0x4e00b80050016)))))))) (q (q (q (q (w 0x25bc47c83cd1b2d 0x18f4513892511a2 0x4e465283590c7e 0x3c407a80d7095e) (w 0xdb403880c508e6 0x4400b835b107e 0x28041fd8d96802b 0x1b844928a6311f2)) (q (w 0x6342c288b10dba 0x3c41ac8a270ca2 0x35c23984af05e2 0xdb441f8015084a) (w 0x1c188801306b6 0x2c00880c5002e 0x12000c001000a 0x10c000800905ca))) (q (q (w 0xbc000c019000a 0x1e0008288800b 0x1eaa004c00112a5 0x8ea005c001005e) (w 0x42e888a301ee 0x4e00083e28023 0x8fa00ac00102c9 0x415d40178002)) (q (w 0x6e00080e88033 0x6c200ec00106c5 0x400640218002 0x6000835e801b) (w 0x1eaa012c0131155 0x20443b40278026 0xae00a81548053 0x1674007808f003d)))) (q (q (q (w 0x345c780a10e8e 0x88401080170246 0xac0da801908ce 0x95400280150f96) (w 0x162c016400d9156 0x21dc442801b001a 0x2400380050f56 0x24457400d8026)) (q (w 0xe001800c8013 0x4a2007c4870021 0xc9c00a89cd1626 0x3c45588450f96) (w 0x4c00680030016 0x3e00388908017 0x23ec3d58cef056d 0x44b489e90e9e))) (q (q (w 0x600385db000a 0x211464d81571c29 0x183c236800f0a92 0x42ed858b094a) (w 0x4c006800b0006 0x2242000c013110a 0x1401340038026 0x4c0668000800b)) (q (w 0xe74004400b804a 0x1c001400d8002 0xf8400e81128007 0x4c451884506ae) (w 0x152406284c3000a 0x3400580010006 0xc0098b6c8007 0xb)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224),(1,182),(2,215),(3,229),(4,2031740),(5,112),(6,124),(9,249),(10,189),(11,1417349),(14,229256563925093),(17,136351723601960),(20,14362132566),(153,104466222629009),(255,9187491927350575947877),(263,8855234388183684874281),(673,1612350795918647383),(1417,104466222637215),(1795,1116993323573371012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696128 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x2c43681ff0019 0x1400088770052 0x150c0114001800e 0xc000801d0e2e) (w 0x1c00580091122 0x381c00b820e8003 0xb6416d813304ce 0xc9c00a83371626)) (q (w 0x2c2c580010f96 0x130006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1021,(R u36 Z2023 36),Z3304⟩,⟨⟨(R Z190 u100 100),Z4136,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1201,Z2332,Z3546⟩,⟨Z539,(R u96 Z1527 96),Z2594,Z3764⟩,⟨(R Z772 u80 80),(R Z1814 u100 100),Z2839,Z3910⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R Z2062 u100 100),Z3328⟩,⟨⟨(R Z352 u69 69),Z4155,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1227,(R u63 Z2385 63),Z3598⟩,⟨Z559,(R u96 Z1580 96),Z2678,Z3810⟩,⟨Z896,(R u101 Z1894 101),Z2906,Z3932⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),(R (R Z2191 u44 44) u59 59),Z3434⟩,⟨Z429,(R Z1313 u58 58),(R Z2434 u127 127),Z3663⟩,⟨(R (R Z614 u80 80) u92 92),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨Z934,(R u101 Z1938 101),(R u122 (R u121 Z2977 121) 122),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4096,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1143 21),(R (R Z2270 u100 100) u106 106),Z3501⟩,⟨(R u78 Z491 78),Z1447,Z2478,Z3721⟩,⟨(R u78 Z703 78),Z1757,Z2793,Z3882⟩,⟨Z970,(R u101 Z1986 101),Z3168,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1034,(R u36 Z2030 36),(R u96 Z3308 96)⟩,⟨⟨(R u78 Z287 78),Z4141,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1215,Z2343,Z3564⟩,⟨Z544,(R u96 Z1537 96),(R (R Z2618 u52 52) u59 59),Z3775⟩,⟨Z795,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2858 u127 127),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u57 (R u42 Z2074 42) 57),Z3337⟩,⟨⟨Z376,Z4159,Z376,Z376⟩,(R u57 Z1242 57),(R u63 Z2394 63),Z3611⟩,⟨Z563,(R u96 Z1587 96),Z2686,Z3821⟩,⟨Z901,(R u101 Z1901 101),Z2910,Z3936⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),Z2201,Z3443⟩,⟨(R (R Z455 u89 89) u105 105),Z1353,Z2444,Z3670⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 (R u1 Z1677 1) 37),Z2764,Z3861⟩,⟨Z943,Z1957,(R u122 Z3090 122),(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4100,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1157 85),Z2276,Z3510⟩,⟨(R u78 Z502 78),(R u21 Z1461 21),(R Z2485 u80 80),Z3735⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z1770 36),Z2802,Z3886⟩,⟨Z982,(R u101 Z1996 101),(R (R Z3181 u58 58) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u92 92),Z2047,Z3317⟩,⟨⟨(R Z296 u69 69),(R Z4145 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1219 96),(R u78 Z2365 78),Z3570⟩,⟨Z548,(R u96 Z1541 96),(R (R Z2641 u113 113) u123 123),Z3782⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2875,Z3921⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3397⟩,⟨(R Z401 u80 80),Z1288,Z2412,Z3651⟩,⟨Z570,(R u96 Z1634 96),(R Z2696 u100 100),Z3826⟩,⟨Z920,(R u37 Z1907 37),(R u57 Z2925 57),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,(R Z2218 u105 105),Z3471⟩,⟨(R u42 Z469 42),(R (R Z1365 u28 28) u59 59),(R (R Z2458 u44 44) u64 64),Z3708⟩,⟨(R u78 Z648 78),Z1712,Z2768,Z3874⟩,⟨Z954,(R u37 Z1961 37),(R u63 (R u57 Z3106 57) 63),Z3982⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4127,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1168 85),(R u37 Z2291 37),Z3517⟩,⟨Z516,(R u85 Z1481 85),Z2511,Z3754⟩,⟨Z761,(R u36 Z1775 36),Z2812,Z3899⟩,⟨Z989,(R u101 Z2000 101),(R u63 Z3227 63),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1052 21),Z2057,Z3322⟩,⟨⟨Z335,Z4150,Z335,Z335⟩,(R u96 Z1223 96),(R u78 Z2375 78),Z3577⟩,⟨Z555,Z1553,(R (R Z2646 u113 113) u123 123),Z3787⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R (R Z2884 u52 52) u64 64),Z3926⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,(R u21 Z1083 21),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3424⟩,⟨Z406,Z1305,Z2421,Z3656⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 (R Z1654 u92 92) 96),Z2700,Z3830⟩,⟨Z925,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3967 u15 15)⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u21 Z1133 21),Z2255,Z3488⟩,⟨(R u42 Z479 42),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2464,Z3715⟩,⟨Z656,(R u42 (R u36 Z1727 36) 42),Z2777,Z3878⟩,⟨Z962,(R u37 Z1972 37),(R u63 (R u57 Z3118 57) 63),Z3986⟩⟩,⟨⟨⟨Z178,Z4131,Z178,Z178⟩,Z1180,(R u101 Z2317 101),Z3524⟩,⟨Z528,Z1507,(R (R Z2563 u52 52) u58 58),Z3760⟩,⟨Z765,Z1808,(R u63 Z2823 63),Z3904⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2017 36),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4011 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4018,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1025,Z2025,(R u96 Z3305 96)⟩,⟨⟨(R Z191 u100 100),Z4137,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1203 u32 32),(R u42 Z2335 42),Z3550⟩,⟨Z541,(R u96 (R u78 Z1529 78) 96),Z2607,Z3769⟩,⟨(R Z773 u80 80),(R u36 Z1819 36),Z2851,Z3911⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),(R Z2063 u100 100),Z3331⟩,⟨⟨Z353,(R Z4156 u60 60),Z353,Z353⟩,(R u96 Z1228 96),Z2387,Z3603⟩,⟨Z560,(R u96 Z1582 96),Z2680,Z3816⟩,⟨Z897,(R u101 Z1895 101),Z2907,Z3933⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R (R Z2193 u44 44) u59 59),Z3436⟩,⟨(R u65 Z434 65),(R (R Z1314 u28 28) u58 58),Z2435,Z3665⟩,⟨(R (R Z616 u80 80) u92 92),Z1659,(R u101 (R u85 Z2736 85) 101),Z3840⟩,⟨Z936,(R u101 Z1939 101),(R u122 (R u121 Z2979 121) 122),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4097 u60 60),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1144 21),(R (R Z2271 u100 100) u106 106),Z3505⟩,⟨(R u78 Z496 78),(R u21 Z1449 21),Z2482,Z3722⟩,⟨(R u78 Z705 78),(R (R Z1760 u100 100) u106 106),Z2794,Z3883⟩,⟨Z971,(R u101 Z1987 101),Z3178,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1036 u92 92),Z2031,(R u96 Z3309 96)⟩,⟨⟨(R u78 Z288 78),Z4142,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u96 Z1216 96),(R u42 Z2346 42),Z3566⟩,⟨Z545,(R u96 (R u78 Z1538 78) 96),(R (R Z2619 u52 52) u59 59),Z3776⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R (R u36 Z1840 36) u44 44),Z2859,Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R u57 Z2076 57),Z3339⟩,⟨⟨Z382,(R Z4162 u60 60),Z382,Z382⟩,(R u57 Z1245 57),(R u63 Z2399 63),Z3613⟩,⟨Z565,Z1591,Z2688,Z3823⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2911,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),Z2205,Z3447⟩,⟨Z459,Z1358,Z2450,Z3680⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),Z2765,Z3866⟩,⟨Z944,Z1958,(R u122 Z3092 122),(R (R Z3978 u15 15) u60 60)⟩⟩,⟨⟨⟨Z158,Z4124,Z158,Z158⟩,(R u85 Z1159 85),(R u37 Z2278 37),Z3512⟩,⟨(R Z509 u106 106),(R u21 Z1462 21),(R Z2486 u80 80),Z3737⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z1771 36),Z2804,Z3895⟩,⟨Z983,(R u101 Z1997 101),(R Z3183 u58 58),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1040 u92 92),Z2051,Z3318⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4146,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1220,Z2369,Z3572⟩,⟨Z550,(R u96 (R u78 Z1542 78) 96),(R (R Z2642 u113 113) u123 123),Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3922⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3401⟩,⟨(R Z403 u80 80),Z1293,Z2413,Z3652⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 Z1641 96),(R Z2697 u100 100),Z3827⟩,⟨Z922,(R u37 Z1908 37),(R u57 Z2926 57),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R (R Z2219 u105 105) u123 123),Z3472⟩,⟨Z473,(R (R Z1366 u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨(R u78 Z650 78),(R u42 (R u36 Z1723 36) 42),Z2770,Z3875⟩,⟨Z956,(R u37 Z1969 37),(R u57 Z3111 57),Z3983⟩⟩,⟨⟨⟨Z172,Z4128,Z172,Z172⟩,(R u85 Z1169 85),Z2299,Z3519⟩,⟨Z520,(R u85 Z1487 85),Z2541,Z3756⟩,⟨Z762,Z1782,Z2813,Z3900⟩,⟨Z992,Z2009,(R u63 Z3231 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2058 u100 100),Z3323⟩,⟨⟨Z343,(R Z4151 u60 60),Z343,Z343⟩,Z1224,(R Z2376 u106 106),Z3578⟩,⟨Z556,(R u63 Z1566 63),Z2674,Z3789⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R (R Z2885 u52 52) u64 64),Z3927⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4057,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),Z2170,Z3427⟩,⟨(R u1 Z408 1),(R (R Z1310 u28 28) u58 58),Z2426,Z3658⟩,⟨Z595,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u37 (R u21 Z2710 21) 37),Z3831⟩,⟨Z926,(R u101 Z1933 101),(R u122 (R u121 Z2973 121) 122),(R Z3968 u15 15)⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u21 Z1140 21),Z2256,Z3491⟩,⟨(R Z480 u14 14),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2466,Z3716⟩,⟨Z660,(R u36 Z1728 36),Z2778,Z3879⟩,⟨Z967,(R u37 Z1974 37),Z3158,Z3990⟩⟩,⟨⟨⟨Z179,Z4133,Z179,Z179⟩,Z1182,(R (R Z2325 u105 105) u125 125),Z3525⟩,⟨Z532,Z1518,(R (R Z2565 u52 52) u58 58),Z3761⟩,⟨Z767,Z1809,(R u63 Z2824 63),Z3905⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2018 36),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4012 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4020,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u36 Z2028 36),(R u96 Z3306 96)⟩,⟨⟨Z247,(R Z4138 u60 60),Z247,Z247⟩,(R Z1206 u32 32),(R u42 Z2340 42),Z3551⟩,⟨Z542,(R u96 Z1530 96),(R (R Z2615 u52 52) u59 59),Z3773⟩,⟨(R Z774 u80 80),(R u36 Z1822 36),(R Z2854 u127 127),Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),(R u57 (R u42 Z2067 42) 57),Z3333⟩,⟨⟨Z359,(R Z4157 u60 60),Z359,Z359⟩,Z1231,(R u63 Z2388 63),Z3608⟩,⟨Z561,(R u96 Z1584 96),Z2682,Z3817⟩,⟨Z898,(R u101 Z1896 101),Z2908,Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4062 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R (R Z2194 u44 44) u59 59),Z3437⟩,⟨(R u65 Z437 65),(R (R Z1335 u89 89) u92 92),Z2437,Z3666⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3841⟩,⟨Z941,(R u101 Z1940 101),(R u122 (R u121 Z2981 121) 122),(R Z3975 u15 15)⟩⟩,⟨⟨⟨Z155,(R Z4098 u60 60),Z155,Z155⟩,Z1154,(R (R Z2273 u100 100) u106 106),Z3508⟩,⟨(R u78 Z497 78),(R u21 Z1452 21),(R Z2483 u80 80),Z3724⟩,⟨(R u78 Z716 78),(R (R Z1762 u100 100) u106 106),Z2795,Z3884⟩,⟨Z972,(R u101 Z1988 101),(R (R Z3179 u58 58) u64 64),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1037 u92 92),Z2045,(R u96 Z3310 96)⟩,⟨⟨(R u78 Z291 78),Z4143,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u96 Z1217 96),Z2358,Z3568⟩,⟨Z546,(R u96 Z1539 96),Z2630,Z3778⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R u36 Z1841 36) u52 52),Z2862,(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3341⟩,⟨⟨Z385,Z4163,Z385,Z385⟩,(R u57 Z1248 57),(R Z2404 u15 15),Z3644⟩,⟨Z566,Z1596,Z2691,Z3824⟩,⟨Z906,Z1905,(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4085,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1111 85),Z2214,Z3449⟩,⟨Z462,(R (R Z1363 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3684⟩,⟨(R u78 Z645 78),(R u101 (R u65 Z1692 65) 101),Z2766,Z3868⟩,⟨Z945,(R u37 Z1959 37),Z3095,(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4125,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1166 85),(R u37 Z2281 37),Z3514⟩,⟨Z512,Z1470,(R Z2487 u80 80),Z3739⟩,⟨(R (R u78 Z721 78) u80 80),(R u36 Z1773 36),Z2806,(R Z3897 u15 15)⟩,⟨Z985,(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u92 92),Z2052,Z3319⟩,⟨⟨Z331,Z4148,Z331,Z331⟩,Z1221,(R u78 Z2370 78),Z3574⟩,⟨Z551,(R u78 Z1543 78),(R Z2643 u113 113),Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R (R Z2881 u52 52) u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3412⟩,⟨(R Z404 u80 80),Z1294,Z2415,Z3653⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1647 96),(R Z2698 u100 100),Z3828⟩,⟨Z923,(R u37 Z1910 37),(R u57 Z2927 57),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R (R Z2220 u105 105) u123 123),Z3473⟩,⟨(R u42 Z474 42),(R Z1367 u59 59),(R (R Z2461 u44 44) u64 64),Z3712⟩,⟨(R u78 Z651 78),(R u36 Z1724 36),Z2771,Z3876⟩,⟨Z957,(R u37 Z1970 37),(R u57 Z3112 57),Z3984⟩⟩,⟨⟨⟨Z173,Z4129,Z173,Z173⟩,(R u85 Z1170 85),(R u101 Z2304 101),Z3521⟩,⟨Z521,(R (R Z1496 u89 89) u125 125),Z2548,Z3758⟩,⟨Z763,Z1785,(R u63 Z2814 63),Z3901⟩,⟨(R Z1010 u28 28),Z2011,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u85 Z1060 85),(R Z2059 u100 100),Z3325⟩,⟨⟨Z344,Z4152,Z344,Z344⟩,(R u96 Z1225 96),Z2382,Z3579⟩,⟨Z557,(R u63 Z1571 63),Z2675,Z3791⟩,⟨Z883,(R u101 Z1891 101),Z2896,Z3930⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),Z2181,Z3432⟩,⟨(R u1 Z411 1),(R (R Z1311 u28 28) u58 58),(R Z2429 u127 127),Z3660⟩,⟨Z606,(R u96 (R Z1656 u80 80) 96),(R u37 (R u21 Z2716 21) 37),Z3832⟩,⟨Z929,(R u101 Z1934 101),(R u122 (R u121 Z2974 121) 122),(R Z3971 u15 15)⟩⟩,⟨⟨⟨Z149,Z4094,Z149,Z149⟩,(R u21 Z1141 21),Z2259,Z3495⟩,⟨(R u78 Z486 78),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2467,Z3718⟩,⟨(R Z670 u69 69),(R u42 Z1729 42),Z2791,Z3880⟩,⟨Z968,Z1983,Z3166,Z3991⟩⟩,⟨⟨⟨Z181,Z4134,Z181,Z181⟩,Z1189,Z2329,Z3540⟩,⟨(R Z533 u15 15),(R (R Z1521 u14 14) u32 32),(R (R Z2567 u52 52) u58 58),Z3762⟩,⟨Z770,Z1811,Z2829,Z3908⟩,⟨(R (R Z1015 u28 28) u52 52),Z2019,(R u63 (R Z3237 u59 59) 63),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1031,(R u36 Z2029 36),Z3307⟩,⟨⟨(R u78 Z284 78),Z4139,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u96 Z1213 96),(R u42 Z2341 42),Z3563⟩,⟨Z543,(R u78 Z1536 78),(R (R Z2616 u52 52) u59 59),Z3774⟩,⟨(R Z775 u80 80),(R u36 Z1831 36),(R Z2856 u127 127),Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u57 (R u42 Z2070 42) 57),Z3335⟩,⟨⟨Z370,Z4158,Z370,Z370⟩,(R u57 Z1239 57),(R u63 Z2390 63),Z3610⟩,⟨Z562,(R u96 Z1585 96),Z2684,Z3820⟩,⟨Z899,(R u101 Z1898 101),Z2909,Z3935⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1108 85),(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨(R u65 Z443 65),Z1341,Z2439,Z3668⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),Z2753,Z3854⟩,⟨Z942,(R u101 Z1941 101),(R u122 Z3089 122),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4099,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1156 85),(R (R Z2275 u100 100) u106 106),Z3509⟩,⟨Z499,(R u21 Z1456 21),(R Z2484 u80 80),Z3733⟩,⟨(R (R u78 Z718 78) u80 80),Z1765,Z2801,Z3885⟩,⟨Z980,(R u101 Z1995 101),(R (R Z3180 u58 58) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,Z2046,(R Z3311 u127 127)⟩,⟨⟨(R u78 Z293 78),Z4144,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1218,(R u78 Z2359 78),Z3569⟩,⟨Z547,(R u96 (R u78 Z1540 78) 96),Z2639,Z3780⟩,⟨Z830,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2863,Z3920⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R u42 Z2124 42),Z3384⟩,⟨⟨(R Z400 u80 80),(R Z4165 u60 60),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1251 57),Z2409,Z3645⟩,⟨Z567,(R Z1605 u127 127),(R Z2694 u100 100),Z3825⟩,⟨Z908,(R u37 Z1906 37),(R u57 Z2924 57),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4086,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),(R (R Z2217 u105 105) u123 123),Z3470⟩,⟨(R u42 Z463 42),(R (R Z1364 u28 28) u59 59),(R Z2457 u44 44),Z3707⟩,⟨(R u78 Z647 78),(R u101 (R u65 Z1698 65) 101),Z2767,Z3873⟩,⟨Z946,(R u37 Z1960 37),(R (R Z3103 u92 92) u123 123),Z3981⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4126,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1167 85),(R u37 Z2287 37),Z3515⟩,⟨Z515,(R u85 Z1475 85),(R u57 Z2490 57),Z3752⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1774 36),(R u63 Z2811 63),Z3898⟩,⟨Z988,(R u101 Z1999 101),(R Z3208 u125 125),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4031 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1050 21),Z2053,Z3321⟩,⟨⟨Z334,Z4149,Z334,Z334⟩,(R u96 Z1222 96),(R u78 Z2371 78),Z3575⟩,⟨Z554,(R u78 Z1546 78),(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64),Z3924⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4055,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R (R u42 Z2142 42) u58 58),Z3415⟩,⟨(R Z405 u80 80),Z1296,Z2417,Z3654⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2699 u100 100),Z3829⟩,⟨Z924,(R u37 Z1911 37),(R u57 Z2928 57),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R (R Z2222 u105 105) u123 123),Z3475⟩,⟨(R u42 Z475 42),(R (R Z1388 u89 89) u92 92),Z2462,Z3713⟩,⟨(R u78 Z654 78),(R u42 (R u36 Z1726 36) 42),Z2776,Z3877⟩,⟨Z959,(R u37 Z1971 37),(R u63 (R u57 Z3117 57) 63),Z3985⟩⟩,⟨⟨⟨Z175,(R Z4130 u60 60),Z175,Z175⟩,(R u85 Z1171 85),(R u101 Z2311 101),Z3522⟩,⟨Z522,Z1500,(R (R Z2562 u52 52) u58 58),Z3759⟩,⟨Z764,Z1791,(R u63 Z2815 63),Z3902⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z2016 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),(R Z2060 u100 100),Z3327⟩,⟨⟨(R Z349 u69 69),Z4154,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1226 96),Z2383,Z3591⟩,⟨Z558,(R (R Z1574 u15 15) u32 32),Z2677,Z3792⟩,⟨Z894,(R u101 Z1892 101),Z2899,Z3931⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),Z2188,Z3433⟩,⟨(R u1 Z417 1),(R (R Z1312 u28 28) u58 58),(R Z2432 u127 127),Z3661⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨Z932,(R u101 Z1936 101),(R u122 (R u121 Z2976 121) 122),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4095,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1142 21),Z2268,Z3500⟩,⟨Z488,(R (R Z1393 u89 89) u123 123),Z2473,Z3719⟩,⟨(R u78 Z702 78),(R u42 Z1732 42),Z2792,Z3881⟩,⟨Z969,(R u101 Z1985 101),Z3167,Z3997⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,Z1195,(R u42 Z2330 42),Z3545⟩,⟨(R Z534 u15 15),(R (R Z1524 u14 14) u32 32),(R Z2590 u113 113),Z3763⟩,⟨(R Z771 u80 80),(R Z1813 u100 100),Z2838,Z3909⟩,⟨Z1016,(R u36 Z2022 36),(R u96 Z3303 96),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
