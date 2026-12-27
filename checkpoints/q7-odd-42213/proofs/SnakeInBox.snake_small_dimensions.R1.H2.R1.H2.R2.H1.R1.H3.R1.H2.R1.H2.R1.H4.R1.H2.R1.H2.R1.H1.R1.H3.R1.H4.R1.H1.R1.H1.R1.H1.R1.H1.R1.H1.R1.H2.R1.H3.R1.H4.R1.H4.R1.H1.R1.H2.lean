import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751766697) (lf 16980353243) (lf 3178845)) (node (lf 927837190414786694) (lf 16980091053) (lf 61029808365639) (lf 126455917625396)) (node (lf 990895282450497676) (lf 15503909063) (lf 2072805) (lf 15772450916)) (node (lf 468400752277372964) (lf 14027448465) (lf 3162391) (lf 468400752277372964))) (node (node (lf 4630618117) (lf 32988906012708) (lf 69825364451415) (lf 3211631)) (node (lf 3025491222364862709779) (lf 17114325179) (lf 893035) (lf 16913006656)) (node (lf 1319057) (lf 876621) (lf 2089087) (lf 139654620758136)) (node (lf 876591) (lf 102157552558725185994768402) (lf 3309863) (lf 876591))) (node (node (lf 4764917767) (lf 16711688377) (lf 17114587355) (lf 126453501706256)) (node (lf 1237015) (lf 141300197695665) (lf 139104127393965) (lf 16643981379)) (node (lf 55528357437477) (lf 5436448837) (lf 141304359002337) (lf 55528357437477)) (node (lf 11611185293) (lf 122060287959238) (lf 3178813) (lf 11611185293))) (node (node (lf 9740061023700435124228) (lf 35738221977645) (lf 9445746397716005126304) (lf 117659019165736)) (node (lf 1476558856) (lf 55531042021381) (lf 17248690353) (lf 125358687682646)) (node (lf 56628003282983) (lf 7449747535) (lf 3162371) (lf 56628003282983)) (node (lf 12819226767) (lf 6241869907) (lf 3227975) (lf 12819226767)))) (node (node (node (lf 548871) (lf 11879686289) (lf 139103322218701) (lf 3342685)) (node (lf 2951695242168969035784) (lf 1432179870104240174) (lf 468430992672604198) (lf 16912908340)) (node (lf 14966513807) (lf 8486466157489704943750) (lf 1876149) (lf 15435915366)) (node (lf 97318121824421) (lf 15101206733) (lf 3195163) (lf 97318121824421))) (node (node (lf 11074084997) (lf 12685090997) (lf 12913288357382577635406) (lf 3342703)) (node (lf 5704425491) (lf 17114325167) (lf 1941739) (lf 14362001475)) (node (lf 15100813457) (lf 876635) (lf 69826438225983) (lf 15100813457)) (node (lf 1925295) (lf 50583239802948) (lf 3244331) (lf 1925295))) (node (node (lf 11208302727) (lf 1531963) (lf 17114587343) (lf 16912613392)) (node (lf 1237139) (lf 9445602264933595480224) (lf 69826438291503) (lf 17046683715)) (node (lf 29140078338053) (lf 7315497029) (lf 17249067233) (lf 29140078338053)) (node (lf 1433647) (lf 122060220711062) (lf 3326269) (lf 1433647))) (node (node (lf 11342520453) (lf 12953559227) (lf 106993846205060452603936802) (lf 11275165736)) (node (lf 155037179535378) (lf 15369609413) (lf 140753461969072) (lf 136353804124246)) (node (lf 11745435815) (lf 7449731087) (lf 3252619) (lf 11745435815)) (node (lf 35737416622097) (lf 4501428942933745877018) (lf 3195211) (lf 35737416622097)))) (node (node (node (lf 1597573) (lf 12953460881) (lf 16980353237) (lf 3318163)) (node (lf 7674638256168252850316) (lf 140200686117051) (lf 15973802150) (lf 116561118134336)) (node (lf 999903581619568782) (lf 972891882010476680) (lf 16711884985) (lf 139653412798566)) (node (lf 101716705222793) (lf 15101206673) (lf 3178789) (lf 101716705222793))) (node (node (lf 7231862348606289805445) (lf 12752191654) (lf 123710025162959) (lf 3342715)) (node (lf 5704687637) (lf 35738356162593) (lf 1639370194860736556) (lf 15301640259)) (node (lf 15101075617) (lf 1925325) (lf 69826371108926) (lf 15101075617)) (node (lf 4094042157) (lf 990910679573102740) (lf 3178801) (lf 4094042157))) (node (node (lf 13356032135) (lf 4228341811) (lf 53332690051105) (lf 14227767331)) (node (lf 14429642887) (lf 565315) (lf 17114718439) (lf 125358553464916)) (node (lf 88255274414894044026257412) (lf 14832738501) (lf 17249050849) (lf 88255274414894044026257412)) (node (lf 4228243495) (lf 136904298930391) (lf 3350935) (lf 4228243495))) (node (node (lf 11611021453) (lf 106115557138605) (lf 59930162274341) (lf 139649252048936)) (node (lf 1794203) (lf 8412670172895966150788) (lf 1007667) (lf 126458870415456)) (node (lf 15503515783) (lf 1712209) (lf 3326211) (lf 15503515783)) (node (lf 35737416572945) (lf 53332555817045) (lf 3342667) (lf 35737416572945)))) (node (node (node (lf 1089541) (lf 11289668610479358230546) (lf 69825498701915) (lf 3195245)) (node (lf 1543675923) (lf 12953575599) (lf 57731273498665) (lf 126456722931776)) (node (lf 6509830161) (lf 118761216049288) (lf 13946306040904549089338) (lf 2064619)) (node (lf 385069) (lf 6107603027) (lf 3162407) (lf 385069))) (node (node (lf 4764803079) (lf 12953526453) (lf 15101321423) (lf 116557896908816)) (node (lf 14295408787) (lf 35738289045536) (lf 16980484301) (lf 876611)) (node (lf 417827) (lf 1794243) (lf 1153061708313116862) (lf 417827)) (node (lf 3984766962290204639244) (lf 51682885648406) (lf 3195187) (lf 3984766962290204639244))) (node (node (lf 2751537159) (lf 12819325083) (lf 53332488618016) (lf 105564391079976)) (node (lf 1543675913) (lf 1614019) (lf 17114718383) (lf 136353669906516)) (node (lf 99517413499013) (lf 8707854109071898083468) (lf 17249018049) (lf 99517413499013)) (node (lf 16040468655) (lf 16711950553) (lf 3260741) (lf 16040468655))) (node (node (lf 13758734477) (lf 139101174472877) (lf 486445941139210276) (lf 116560312827956)) (node (lf 12684845197) (lf 12027664488512300269574) (lf 67076786634802) (lf 16913268832)) (node (lf 22542605918217) (lf 1712335) (lf 3293449) (lf 22542605918217)) (node (lf 11879702697) (lf 123709890978005) (lf 3260753) (lf 11879702697))))) (node (node (node (node (lf 155653) (lf 11879686313) (lf 123709890928845) (lf 3195229)) (node (lf 1187857) (lf 1564735) (lf 61029808136231) (lf 12080472116)) (node (lf 990895282853150860) (lf 14430036103) (lf 2072789) (lf 136354743648356)) (node (lf 468396903785332744) (lf 15101206733) (lf 3277079) (lf 468396903785332744))) (node (node (lf 4630683653) (lf 32988906012692) (lf 69825364418639) (lf 3244399)) (node (lf 84672462880915) (lf 1564847) (lf 909419) (lf 139650862661696)) (node (lf 1581217) (lf 745551) (lf 69827243663455) (lf 17047715966)) (node (lf 876603) (lf 1744981) (lf 3326247) (lf 876603))) (node (node (lf 4765048839) (lf 16711622825) (lf 140202699579599) (lf 9664552976)) (node (lf 5838659603) (lf 7121298999747529801888) (lf 9298226494919463764140) (lf 16644595832)) (node (lf 29139809902597) (lf 6241787981) (lf 141304359002305) (lf 29139809902597)) (node (lf 15906218149) (lf 999917878962077846) (lf 3244349) (lf 15906218149))) (node (node (lf 9731907719) (lf 1423172670715281452) (lf 9445746397715736690848) (lf 123156577386536)) (node (lf 2147663880) (lf 11953868503918561476612) (lf 140753462198480) (lf 126458199326806)) (node (lf 56627600613383) (lf 6375989319) (lf 3187075) (lf 56627600613383)) (node (lf 16040583343) (lf 8255152219) (lf 3293511) (lf 16040583343)))) (node (node (node (lf 548883) (lf 106114751733905) (lf 15101305037) (lf 3162463)) (node (lf 79724190736521) (lf 1432213954964701230) (lf 495452590436827174) (lf 139650057355316)) (node (lf 855771900466610318) (lf 14564253893) (lf 1745077) (lf 15772467302)) (node (lf 97318121824393) (lf 123709085556881) (lf 3244315) (lf 97318121824393))) (node (node (lf 13221568645) (lf 846777897163456660) (lf 123710025195735) (lf 3252619)) (node (lf 46732801122323) (lf 1581121) (lf 1958123) (lf 14362894422)) (node (lf 15101075617) (lf 12175328519692063703106) (lf 69827176546398) (lf 15101075617)) (node (lf 128655344124076) (lf 50583239802900) (lf 3260715) (lf 128655344124076))) (node (node (lf 11208351879) (lf 4228358203) (lf 9371954918371161194702) (lf 139647641436176)) (node (lf 14429642899) (lf 9445602264933327044768) (lf 69826438094895) (lf 17047249022)) (node (lf 55528894341157) (lf 7315628109) (lf 17249067201) (lf 55528894341157)) (node (lf 3288719399) (lf 123709622509781) (lf 3211583) (lf 3288719399))) (node (node (lf 11342585993) (lf 139101174472891) (lf 1876069) (lf 15771959336)) (node (lf 155037179789339) (lf 13758931077) (lf 140753327751344) (lf 16913186902)) (node (lf 11342766215) (lf 14966972615) (lf 3260675) (lf 11342766215)) (node (lf 35737416605737) (lf 14967070875) (lf 3244363) (lf 35737416605737)))) (node (node (node (lf 1597575) (lf 7084346957107568115856) (lf 16980353229) (lf 3342687)) (node (lf 7674638256168252850312) (lf 12953575599) (lf 15503769766) (lf 117660629778496)) (node (lf 999903581619536014) (lf 114362498449544) (lf 140754200232120) (lf 16643981419)) (node (lf 792726454291169416) (lf 1712273) (lf 3227941) (lf 792726454291169416))) (node (node (lf 1105927) (lf 12752191638) (lf 140202833862871) (lf 98965710602256)) (node (lf 46732801122309) (lf 35738221944865) (lf 16980484325) (lf 15302418532)) (node (lf 123708011454609) (lf 1695939) (lf 140754603065566) (lf 123708011454609)) (node (lf 7315267629) (lf 1761367) (lf 3211569) (lf 7315267629))) (node (node (lf 7305658333200028598407) (lf 4228341787) (lf 53332622934096) (lf 15301640227)) (node (lf 1761431) (lf 581699) (lf 16040911055) (lf 126458065109076)) (node (lf 99517413531813) (lf 15906480325) (lf 17249050817) (lf 99517413531813)) (node (lf 7449468967) (lf 16711885015) (lf 3178821) (lf 7449468967))) (node (node (lf 13758505101) (lf 12953559221) (lf 486445941139456068) (lf 105565196386356)) (node (lf 14698111123) (lf 1630279) (lf 811091) (lf 15033262176)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 3350935) (lf 1035923583082487942)) (node (lf 11215908654132681342992) (lf 53332555767885) (lf 3178833) (lf 11215908654132681342992)))) (node (node (node (lf 2483101701) (lf 1482805) (lf 53332690001999) (lf 3309933)) (node (lf 3422724115) (lf 140200686117039) (lf 66527500754985) (lf 12885778496)) (node (lf 6510092321) (lf 647245) (lf 141304224653533) (lf 17046683755)) (node (lf 483373) (lf 5704933395) (lf 3211559) (lf 483373))) (node (node (lf 1543626759) (lf 12416622761) (lf 17114603743) (lf 117657408552976)) (node (lf 12147925125) (lf 35738154827808) (lf 16980484269) (lf 1925187)) (node (lf 811043) (lf 1925339) (lf 1153061708313116862) (lf 811043)) (node (lf 11879686309) (lf 47834259308566) (lf 3227955) (lf 11879686309))) (node (node (lf 1140924421) (lf 104466222637210) (lf 9445746397716005191888) (lf 11274838056)) (node (lf 2214780937) (lf 1630403) (lf 9372022478413690945710) (lf 16913170516)) (node (lf 810742502202318980) (lf 1695823) (lf 141303956119745) (lf 810742502202318980)) (node (lf 12819226791) (lf 1117015867454570708) (lf 3293509) (lf 12819226791))) (node (node (lf 9731956871) (lf 16980123837) (lf 129757741613220) (lf 117659824472116)) (node (lf 846764701211852940) (lf 12027736546106338197510) (lf 2072825) (lf 139653010145376)) (node (lf 26940786663433) (lf 14027448465) (lf 3326217) (lf 26940786663433)) (node (lf 106114751783057) (lf 139103322218715) (lf 3293521) (lf 106114751783057))))) (node (node (node (node (lf 548869) (lf 106114751766673) (lf 139103322218709) (lf 3277149)) (node (lf 2951623176328392572936) (lf 69823350956091) (lf 495453140528414790) (lf 15772057652)) (node (lf 10403111055) (lf 15503777927) (lf 2072757) (lf 16913301604)) (node (lf 468400752277372936) (lf 1712333) (lf 3293463) (lf 468400752277372936))) (node (node (lf 4630814725) (lf 29140413874196) (lf 12913153249393756520526) (lf 3285391)) (node (lf 1220629) (lf 17114325167) (lf 876643) (lf 14227767363)) (node (lf 1843361) (lf 876623) (lf 69827243663423) (lf 1843361)) (node (lf 10994736881380318609442) (lf 51132995624981) (lf 3162411) (lf 10994736881380318609442))) (node (node (lf 2582715319200744800263) (lf 106115288703145) (lf 14967038159) (lf 15771762704)) (node (lf 5838659591) (lf 9445602264933595545776) (lf 1957999) (lf 2064451)) (node (lf 55528894308389) (lf 7315529805) (lf 17249067257) (lf 55528894308389)) (node (lf 15906349229) (lf 122060287959190) (lf 3277117) (lf 15906349229))) (node (node (lf 11342520455) (lf 1423171021246464044) (lf 9445746396616225063072) (lf 125355600674856)) (node (lf 2147647496) (lf 11953940561512599404548) (lf 140753462198448) (lf 14362173526)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 3195139) (lf 10846892702916925472774)) (node (lf 1450033) (lf 6376087635) (lf 3342663) (lf 1450033)))) (node (node (node (lf 9518817198302440767492) (lf 12953460905) (lf 16980386013) (lf 3211615)) (node (lf 6493974569610265067656) (lf 12953575611) (lf 131407143297191) (lf 12885450816)) (node (lf 999887088542466190) (lf 14564253833) (lf 2039929) (lf 136354877866086)) (node (lf 101716168335497) (lf 14027432081) (lf 3326235) (lf 101716168335497))) (node (node (lf 11074117765) (lf 12416508055) (lf 140202833862875) (lf 3187075)) (node (lf 3556941829) (lf 35738356260913) (lf 1941613) (lf 15033172035)) (node (lf 12953329809) (lf 1695949) (lf 69827176546366) (lf 12953329809)) (node (lf 1417261) (lf 46734747664404) (lf 3309867) (lf 1417261))) (node (node (lf 11208417415) (lf 4094124083) (lf 1843297) (lf 12080021539)) (node (lf 14429642899) (lf 9445602263833815416992) (lf 13503516619794991923246) (lf 117661971955796)) (node (lf 55528894275589) (lf 6241755149) (lf 141304358772929) (lf 55528894275589)) (node (lf 4228259887) (lf 14564384981) (lf 3277119) (lf 4228259887))) (node (node (lf 1207006484530044932) (lf 12685107381) (lf 55531981545509) (lf 136350717116456)) (node (lf 1269907) (lf 14295801989) (lf 1007715) (lf 139652339056726)) (node (lf 15503532199) (lf 16040714439) (lf 3293443) (lf 15503532199)) (node (lf 26941055115281) (lf 122060556427418) (lf 3260747) (lf 26941055115281)))) (node (node (node (lf 1597587) (lf 3959857203) (lf 1826911) (lf 3342691)) (node (lf 7674638256168252833928) (lf 1581247) (lf 130857387475110) (lf 123158187999296)) (node (lf 1318945) (lf 118760544960648) (lf 8523833435) (lf 16644923512)) (node (lf 828759099802173576) (lf 15101206673) (lf 3309861) (lf 828759099802173576))) (node (node (lf 1543577607) (lf 12349390998) (lf 15101321431) (lf 105562780467216)) (node (lf 10182981059645083369476) (lf 35738289143856) (lf 15906676941) (lf 15435874371)) (node (lf 303139) (lf 1794255) (lf 140754603065534) (lf 303139)) (node (lf 4094009381) (lf 52232641372183) (lf 3326257) (lf 4094009381))) (node (node (lf 1122313) (lf 8254906427) (lf 53332622934048) (lf 2064419)) (node (lf 14429642887) (lf 680003) (lf 16040911023) (lf 14227955796)) (node (lf 125905692598437) (lf 13758931085) (lf 141304224555201) (lf 125905692598437)) (node (lf 7449600047) (lf 15101272277) (lf 3195205) (lf 7449600047))) (node (node (lf 11610988677) (lf 139101174472885) (lf 486445941139456036) (lf 12080144436)) (node (lf 14698373275) (lf 56630687948871) (lf 811059) (lf 15772418144)) (node (lf 1384489) (lf 1513254010252525584) (lf 3178761) (lf 1384489)) (node (lf 106114751783081) (lf 1567305453124927564) (lf 3211601) (lf 106114751783081)))) (node (node (node (lf 4630585349) (lf 33538661834789) (lf 69825498701911) (lf 3342701)) (node (lf 5570207763) (lf 17114341567) (lf 66527500738601) (lf 15772155968)) (node (lf 53330676293649) (lf 630851) (lf 16980484317) (lf 17047576702)) (node (lf 385059) (lf 6107619411) (lf 3227943) (lf 385059))) (node (node (lf 2617368583) (lf 16711622837) (lf 140202699612375) (lf 123154966773776)) (node (lf 14295408773) (lf 106115691389105) (lf 15906480301) (lf 1597547)) (node (lf 1351717) (lf 1053962173398220994) (lf 140203706269886) (lf 1351717)) (node (lf 11879686285) (lf 51682885550102) (lf 3277107) (lf 11879686285))) (node (node (lf 2751537157) (lf 1548349) (lf 8302034753247350751392) (lf 13087604776)) (node (lf 2214764553) (lf 1613893) (lf 17248936145) (lf 139652204838996)) (node (lf 1026915284316102788) (lf 5436465223) (lf 17248821441) (lf 1026915284316102788)) (node (lf 11745419407) (lf 1794139) (lf 3342661) (lf 11745419407))) (node (node (lf 11745239183) (lf 12685058221) (lf 1892455) (lf 123157382692916)) (node (lf 990895282853200020) (lf 14430101703) (lf 2040021) (lf 126459138850916)) (node (lf 26940786647049) (lf 15101206735) (lf 3178765) (lf 26940786647049)) (node (lf 12953460911) (lf 15101305051) (lf 3162451) (lf 12953460911))))) (node (node (node (node (lf 155655) (lf 12953460909) (lf 15101305045) (lf 3293533)) (node (lf 2951695242168969052168) (lf 69823350956079) (lf 495453140528414758) (lf 136351522422836)) (node (lf 12819062927) (lf 127008023109831) (lf 1876181) (lf 139653278580836)) (node (lf 468400752277356552) (lf 14027432081) (lf 3326231) (lf 468400752277356552))) (node (node (lf 10000343173) (lf 32988905898004) (lf 12913288357932669026382) (lf 3309935)) (node (lf 3556941843) (lf 2089151) (lf 1007723) (lf 14228676692)) (node (lf 12953329809) (lf 745539) (lf 69827243532351) (lf 12953329809)) (node (lf 1925293) (lf 51132995510293) (lf 3195179) (lf 1925293))) (node (node (lf 10134560903) (lf 1116998273120764072) (lf 17114587351) (lf 136349106503696)) (node (lf 1252047976952643590) (lf 9445602264933595545760) (lf 69826438291535) (lf 2064579)) (node (lf 55528088969221) (lf 6241755205) (lf 141304358969537) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 118761685827734) (lf 3309885) (lf 8707709976289488437388))) (node (node (lf 9731907717) (lf 106115557187765) (lf 6913040483) (lf 126455112319016)) (node (lf 155035032051730) (lf 14295867589) (lf 130857723101360) (lf 15772336214)) (node (lf 10847144907794593103878) (lf 7449862223) (lf 3227907) (lf 10847144907794593103878)) (node (lf 35737416622121) (lf 8255168603) (lf 3162443) (lf 35737416622121)))) (node (node (node (lf 1106053) (lf 11879653521) (lf 14832804045) (lf 3244383)) (node (lf 7674566190327676371080) (lf 12953575611) (lf 15973802182) (lf 13087801408)) (node (lf 999903581619568790) (lf 118761216065732) (lf 17249018073) (lf 16913317990)) (node (lf 101716705222821) (lf 1843409) (lf 3326241) (lf 101716705222821))) (node (node (lf 13221601413) (lf 104465954029718) (lf 15101321435) (lf 3219847)) (node (lf 5704425477) (lf 35738356260897) (lf 1639370194860933196) (lf 15033983072)) (node (lf 15100813457) (lf 1679555) (lf 69827176415294) (lf 15100813457)) (node (lf 3288703013) (lf 50583239688212) (lf 3326251) (lf 3288703013))) (node (node (lf 13355901063) (lf 8254890043) (lf 53332690051153) (lf 548899)) (node (lf 1237127) (lf 1597507) (lf 13503584176538449985582) (lf 123159530176596)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 17249050873) (lf 88255274378863047984037892)) (node (lf 7449485359) (lf 15101272279) (lf 3326271) (lf 7449485359))) (node (node (lf 9731940485) (lf 16980091067) (lf 57731139018789) (lf 16912810024)) (node (lf 1532059) (lf 15369543813) (lf 1007699) (lf 125359358771296)) (node (lf 15503581351) (lf 8781650092566125265038) (lf 3318163) (lf 15503581351)) (node (lf 35737416605713) (lf 1810525) (lf 3293515) (lf 35737416605713)))) (node (node (node (lf 106662426886276) (lf 3557187603) (lf 53332690034775) (lf 3178861)) (node (lf 1204243) (lf 17114341567) (lf 66527500755045) (lf 125357211287616)) (node (lf 4362346513) (lf 118761216065672) (lf 8523833403) (lf 2064491)) (node (lf 828759099802157192) (lf 5839167571) (lf 3326245) (lf 828759099802157192))) (node (node (lf 2617319431) (lf 12752044182) (lf 140202833862863) (lf 9664225296)) (node (lf 12147925139) (lf 35738289143840) (lf 15906676909) (lf 15436636262)) (node (lf 319523) (lf 1925327) (lf 140754602934462) (lf 319523)) (node (lf 7315365933) (lf 51682885648454) (lf 3162419) (lf 7315365933))) (node (node (lf 1140924423) (lf 4501284810151336230938) (lf 53332622835744) (lf 98967321215016)) (node (lf 2214780949) (lf 811075) (lf 17114718415) (lf 15772319828)) (node (lf 99517145063557) (lf 15906480269) (lf 17249018081) (lf 99517145063557)) (node (lf 12819243183) (lf 16711885013) (lf 3227973) (lf 12819243183))) (node (node (lf 13758472325) (lf 12953559213) (lf 468429893160960036) (lf 13087703092)) (node (lf 10403094669) (lf 56630687883271) (lf 679987) (lf 136354475212896)) (node (lf 26940786663461) (lf 15101206735) (lf 3227913) (lf 26940786663461)) (node (lf 97318524493969) (lf 1567303803656110156) (lf 3244369) (lf 97318524493969)))) (node (node (node (lf 1409392645) (lf 33538661720085) (lf 69825498701903) (lf 3162479)) (node (lf 5570224147) (lf 1564859) (lf 1925227) (lf 136352327729216)) (node (lf 1297089473536073744) (lf 745549) (lf 1153060608667254972) (lf 16913465464)) (node (lf 483375) (lf 5839151123) (lf 3260711) (lf 483375))) (node (node (lf 2617434119) (lf 12953526441) (lf 14967070935) (lf 125353990062096)) (node (lf 14295670933) (lf 106115557171377) (lf 139104127590605) (lf 1925315)) (node (lf 29140078370853) (lf 1679437) (lf 17249067261) (lf 29140078370853)) (node (lf 15906250925) (lf 122610110881991) (lf 3309875) (lf 15906250925))) (node (node (lf 2751602697) (lf 35738222026805) (lf 9445746397716005191840) (lf 116559507521576)) (node (lf 2147663892) (lf 55531042086981) (lf 17248936113) (lf 123159664394326)) (node (lf 1368103) (lf 6376005711) (lf 9482770506747171569856) (lf 1368103)) (node (lf 16040452263) (lf 6376104027) (lf 3211591) (lf 16040452263))) (node (node (lf 13892722831) (lf 16980091061) (lf 61029942616135) (lf 125356405981236)) (node (lf 990895282853200012) (lf 15503843527) (lf 2039989) (lf 15301697636)) (node (lf 216195324652584968) (lf 123709085573265) (lf 3195157) (lf 216195324652584968)) (node (lf 11879702673) (lf 14832853205) (lf 3195219) (lf 11879702673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a28cc4a70a31 0x9f411547258162 0x8aa393c0bb02b2 0xee2394c0bb02ae) (w 0xa6c0d5472b872e 0x13bc29742918522 0x142428582f08e5b 0x1cc605882228e5f)) (q (w 0x402399c4430781 0x8da080c35506a2 0x6ac152853503be 0xd4628f826f0502) (w 0x1cd60c6818b0585 0x1cde21c842f0679 0x3ea39cc3970755 0xf0a39dc0ed016e))) (q (q (w 0x167a39ec43105fa 0x12cc368459f8c4a 0x141438f473f8db6 0xa640d5474189fe) (w 0x119c242428f851e 0x1d0e31785e88533 0x8ba3a2c38f08b5 0x1d260b68747854e)) (q (w 0x124a3a5c2a70465 0xc04249474d82da 0x1d463a586a28e9f 0xf123a9c301078d) (w 0x13bc2954755886a 0x1d6618183c28eaf 0x16223adc4970ddd 0x8040d545898c5e)))) (q (q (q (w 0x1d7e17383b08ebb 0x1a223b0c20d0599 0x16123b1c4ff09f6 0x140c36c456f8ade) (w 0x140c33c458589f6 0x17ba3b3c5050ecb 0x69419585ad0c22 0x141427d86868ed3)) (q (w 0x1db610682c48ed7 0x8ca3b7c303002d 0x15cc2d747718506 0x13d423b45af834a) (w 0x161e2b985868ee7 0x5a3bac1bb0355 0x12e428f46c38d86 0xf1a3bcc4130eef))) (q (q (w 0x2e41d8477b8606 0x115a3bec2e7081e 0x5a4117477f883a 0xa8615081aa8f03) (w 0x147a3b7c2db0edd 0xe5c1d64783895a 0x1e1e28a852e8f0b 0xeb23c4c40908b5)) (q (w 0x16b40d2478b89ee 0x1e361b684da8b5b 0xfb21a9c35309c5 0x83416540f381e6) (w 0x12ec10184ea8f1f 0x1e4e0a282268f23 0xb9c3cac3850631 0x1e5e27b822285cf))))) (q (q (q (q (w 0x18823ccc41d076d 0x1e6e266832b0e86 0x16a43cec62b0acd 0x1e742f5479f801a) (w 0x44a3cec32b001a 0x18ac2f547a18242 0x1e961cb87988f47 0xfb23d3c11d08b1)) (q (w 0x6aa3d4c0f10802 0x11da137c26f0502 0x15cc2b847ab828a 0x15f431685e68ae3) (w 0x11ca036c06d0656 0x6022b9c3a909e6 0xbcc3cc457d828a 0x1ebe08d84548f5b))) (q (q (w 0x138a3d8c0b10755 0x138c26184e9037e 0x1ece21f83c4837f 0xb341658277051d) (w 0xb1a3dbc1230f6b 0x1ee60d5828f04d2 0x159e2b485670019 0x15a611284f70755)) (q (w 0x3923ddc2950465 0xd3c26147bd8236 0x43a3dfc4e509d2 0x17c07147c181de) (w 0x1f162d786288f87 0x6923e3c0c101bd 0x13c4111479f8f3e 0x16a62d481a48f93)))) (q (q (q (w 0x6aa2f5c5eb0655 0x9b40d5426784ce 0x153c391426d84fa 0x3c41f647cb8a8a) (w 0x8923e7c4410f9b 0x48404a47d18f16 0x1f5605882248fa7 0xea23ebc4f10a5d)) (q (w 0x158400647d987e6 0x1f2c29d45618ac6 0xedc3cc84150e46 0x1c8c153848d05e6) (w 0x1bac17983970f32 0x2c439c453b8602 0x1f6e06083bc8ac7 0x105429ec2a70a79))) (q (q (w 0x4d409c87d48fbb 0x14ee27d853a8fbf 0x1f123f0c3970775 0x14bc0ea84cd050a) (w 0x2b407247c58a56 0x13ec29d86da8fc7 0x1f9610480908a77 0x1f9e330841d0ce1)) (q (w 0x2e43f4c0ed0145 0x1fae0b686588173 0xaea29dc4fd0a75 0x1d0c30647ed83e2) (w 0x2023a1c4290656 0x9c413347ef83ba 0x514058822684cf 0x1fce21a845c8fe3)))))) (q (q (q (q (q (w 0x11d23fac2dd0761 0x13923fbc22509ea 0xb2a1a7c4e9069e 0x10ac1e047f983fa) (w 0x1ff606683c68ff7 0x1ffe13a871904cd 0x9a613482770355 0x1752400c43b0a6d)) (q (w 0x3043a845d58c5e 0x13c02882348ea3 0x131c26487689007 0x201e1c78318900b) (w 0x1ee2404c3d90a25 0x1ed63da820703fa 0x11923dcc1fd04cd 0x1cda405c4090706))) (q (q (w 0xa3a39bc6770d0a 0x203616382cd040e 0x203e1be843108c5 0xd62408c16f0461) (w 0xa340d5481385ba 0x205e077825a902b 0xf1240cc2970461 0xa411543cb8796)) (q (w 0x3bc07e4029804e 0x1dd60eb87749037 0x3240ec4d10a65 0x12411a45718ae2) (w 0xb2c1498266903f 0x1f40894267859a 0x208e03d80929043 0x13aa150c2a50541)))) (q (q (q (w 0x76c11a4825871e 0x119c24341db8466 0x20a621983c4904f 0x1222415c5510d41) (w 0xa5c119482d88ce 0x20c61c78316905f 0x20ce024804b0119 0x9ac0d582930ff1)) (q (w 0x9ac0d547f984f2 0xc14418483584f2 0xcac3d185d6906f 0x1ee440647a385ca) (w 0x7040ae426784ce 0x12c3f7415d805a 0x136e25584da8f73 0xbc2184c2db0611))) (q (q (w 0xb6439742f185b2 0x1cf61e7873c8e5f 0x1e32261c4a90985 0x8e4417478d8956) (w 0x20be2ab88088fdf 0x12c2257c4a1095d 0x4dc0b244b18942 0x59e09b816682cb)) (q (w 0xe8209cc1390431 0xb44172421985aa 0xbe616982f885cb 0x133a17dc2d305f5) (w 0xb4417143a18946 0x133625184cc85c7 0x53a234c4a508d1 0x4d40a8414f826a))))) (q (q (q (q (w 0x133e251880482a3 0x322b6c56d0019 0x15ac00645658aca 0x15ae2d281a4801b) (w 0x6922d2c5a70349 0x16ec09c41a58b56 0x16ae2de81388b4f 0x4e22dcc5b90271)) (q (w 0x16dc09c45bb8b7e 0x16de2f3832a8273 0xcaa2dec5e90655 0x17bc19545bf8bda) (w 0xcae2f8832a8bcf 0x8622f4c5ff0431 0x185423442198bfa 0x1466318851888d3))) (q (q (w 0x16622c0c62d0b01 0x18b430545998c5a 0x17be316861e8bdb 0x4e22b5c62d0ad5) (w 0x18b42db41398c5a 0x86631682188b6f 0x180a2bfc62f0afd 0x18bc30c45f18c5e)) (q (w 0x159631785648bfb 0x16e22d2c62f0b49 0x18bc2de45b98c5e 0x17a631785e88b7b) (w 0x164a2bbc62b0aed 0x18ac2ce45938c56 0x175e31585d68b3b 0x169a2f0c62b0bc1)))) (q (q (q (w 0x18942ec45a78c56 0x17e631285f88bb3 0x692006c6250019 0x18942df41a58c4a) (w 0x15e630885788b7f 0x178a2edc6110bb5 0x18442fd45e38c22 0x17fe30886068bf7)) (q (w 0x179a2b6c6110ad9 0x17442e745e78c22 0x165e2e885968b9f 0x168a2c6c5d10b19) (w 0x17442bd45a38ba2 0x17262e885c88af7 0x16d22c7c5d10b1d 0x1afc00b45b58ba2))) (q (q (w 0xcce19980168ba3 0x5a16cc2d9002d 0xb3c00b46038d7a 0xb6e16d8016859f) (w 0x5a197c32f002d 0x197400b43398672 0x182e35980168c0f 0x5a308c6a7002d)) (q (w 0x1b1c00b46158d1e 0x187e36580168c33 0x5a312c6ab002d 0x1abc00b462b8d6e) (w 0x5e33b80168c5b 0xcf200ac0150679 0x4c19e40118022 0xcf609d84688027))))))) (q (q (q (q (q (q (w 0x882234c1450fed 0x1e7a317c1450ee6 0x1b0a318c217042a 0x1c540088013002a) (w 0x6cc1a487688cbb 0x19de23a84770942 0x1242347c37d08b5 0x1aae26886a782da)) (q (w 0xb1c0fd82051029 0xa4c1654205859a 0x81441a81fb0d5f 0x354419823483f7) (w 0x8ac0ae8102840b 0xe6c1cc879c8d67 0x1af609e84768d6f 0x1e7a35fc78b0445))) (q (q (w 0x602363c16102c6 0x10643c346cb82be 0x1e1e05b86108ee7 0x1e7e09b81350301) (w 0x28a3fbc43f0f51 0x28e05b80ed0196 0x160e063800d0b05 0x61405780a9007e)) (q (w 0x20163cf80e501c6 0x8e440ac0d30f75 0x20e608a87c69067 0x20ee1f8841908a9) (w 0x1e0a41ec4470a6d 0x6942e2483f87de 0xa7429b484184ca 0x21162a184471087)))) (q (q (q (w 0x11cc23a814705c5 0x21260908634908f 0x1972399c2fd0e65 0x1852425c445087e) (w 0x21360088013002a 0x1c7400880130c3d 0x1bc0338094909f 0x214e2a1853690a3)) (q (w 0xeaa411c0631045 0xa74164485587de 0x216611c82c290af 0x1a5a42dc2390465) (w 0x11d4329485d9066 0x1d6209dc1350276 0x564018475981a2 0xc0414c870e8063))) (q (q (w 0x3443bd415985e6 0x11e402e82e28ef7 0x344361485f830e 0x73c29640d18196) (w 0xb441d44861839a 0x73c298486385aa 0x208c30a4865839a 0x18d41c988510146)) (q (w 0x46c08a81e51066 0xfc2b048678232 0x11c40718183026e 0xea402f80af0152) (w 0x17ec1cc83750756 0x12c430b861b0b6e 0x116422a834506be 0x1862238c4a110c6))))) (q (q (q (q (w 0x28c1c988511046 0x219c23848698c92 0x12ec14744718366 0x21b62a982c890d7) (w 0x21be25384a30a59 0x164071803f0305 0x21ce153853690e3 0x46443448758a7e)) (q (w 0x48c42b4869822a 0x34c1e448778a96 0x20ec1d0815910f3 0x17d42f985bd0bde) (w 0x1a840f881e706ea 0x115420a835f1066 0x141438b886908b2 0x794238857305be))) (q (q (w 0x17f42d9447190c6 0xd1443dc1f30962 0x185c258487d8366 0x1740c1487f8b6e) (w 0x21fe250887e9103 0x152c42b48838366 0x119c266852a90af 0x6bc33b888589da)) (q (w 0x16cc31081f30336 0x15ac2d848878b7a 0x16dc2f9488983e6 0x6cc25845f386ea) (w 0xb8c2b885dc9117 0xf12446c2d10046 0x14fc299488f879a 0x224e01180e49123)))) (q (q (q (w 0x31c25285870655 0x11d22c3c87108ea 0x14fc29b4895894a 0x169e2d385a8912f) (w 0x1334296489984a2 0x1054069888e9137 0x152c421489d8db6 0x3540668618913f)) (q (w 0x1154282889c9143 0x2162238c47110ce 0x13e242cc29504e6 0x60a433c4cd08ce) (w 0x13e209bc137026a 0x49c42b489d8b72 0x229602084889147 0x209a453c059018d))) (q (q (w 0x392454c1cf0396 0x11d2455c05d015e 0xb7c35b48ad88ce 0x22be43183ab075e) (w 0x22c611c87ff0455 0xd8c459c3670909 0x22de2ee82e2916b 0x15c2449c05d1125)) (q (w 0x51c07280e30132 0xfc45248b982fa 0x1a8c153883c914b 0x22f61a082e29177) (w 0x4ea45fc4470e45 0x11ca0cec19d10fa 0x22e444048c188ce 0x220630b861d0ac2)))))) (q (q (q (q (q (w 0x22c445cc5050d41 0x230e28287169163 0x22c607280a51161 0x1fbe28287ef0e45) (w 0xc7e191831f06e9 0x231626c82a50a69 0x15fc2de83f30169 0x72404c81f30b66)) (q (w 0x230c45880e301ca 0x4f40d7817d028e 0xd2c43f41c98436 0x19de33b84750336) (w 0x231e1a3834b08f1 0x1814464c0a907ed 0x232e2f585bf0ace 0x13340cd82890a59))) (q (q (w 0x16d4313886103e6 0xcac2f384ed0b9a 0x22b423a84a50b7e 0x11440e488c71106) (w 0x1a320e4c41f07be 0x1b22dac6c50aa6 0x160c01d8085069a 0xee04c81471186)) (q (w 0xec46388830b0d 0x38c07281370132 0x107c0e4805f03da 0xee228844f07be) (w 0xe941f0809d0431 0x114054856080db 0xc8c1b4836507ee 0x13e423384cd0636)))) (q (q (q (w 0x1162f780e100da 0x22e2042c0710355 0x304119809d8472 0x14ac1418251008a) (w 0x16c428b85f10a5e 0x230c0f988890b66 0x6bc0be8177028e 0x21ea022c865026a)) (q (w 0x34c11b41358366 0x94c05085648393 0x7b60f988890b66 0xb8c05083f101d5) (w 0x172c2c485d50aca 0x4ec0f6819b0512 0x17402c80dd01b6 0xa0c0e4815f0306))) (q (q (w 0x13b427984a50a5e 0x4d423a847909ea 0x219408c8045118e 0x22641b08866808b) (w 0x17bc036852f0a56 0x3942d885170132 0x230c0f9888901c6 0x219410d81af02fa)) (q (w 0xfc42ea88bc80db 0xd8426688870c42 0x13b425288930a56 0x1b4456847508f2) (w 0xd0c432887d033a 0x2740ed406d88ae 0x17c07180c11162 0x14bc2768676813b))))) (q (q (q (q (w 0x57c11b82830ee6 0x30404e813d0306 0x17c1b980e3026e 0x2194022845700da) (w 0x16d401dc4710076 0x18142ec82e2808b 0xe9c239406d87ee 0x1604063409d908e)) (q (w 0x9d43c140a18c2e 0xb5c362868d08e6 0xfbc022803b05a2 0xd2c441403b88e2) (w 0xa14310889a808b 0x13b425287690b7a 0x3ae4638475115a 0x128444585af0c39))) (q (q (w 0x129c251852a826b 0x2d61f880b4826f 0x1dca09dc4ed0a55 0x67609a8045050a) (w 0x11d445684ed0f89 0x11d20cec137033a 0x14ac14284ed026a 0xd0c0ce83610a62)) (q (w 0x1334233809c833b 0x175c14285170a5a 0x16f42f587690c42 0x7b628586da83b7) (w 0x5f407281db07e6 0xf7c20f804501d6 0x1c5c0f581e70236 0x145c29740eb8caa)))) (q (q (q (w 0xd8409d41db850a 0x76c09a876908e6 0x142c36d883b074e 0xd0c0ce817d01ca) (w 0x1c5c32a80eb08ae 0x79c08d84710a0a 0x38a075c03b03d6 0x11cc0be888b0142)) (q (w 0xb4416b831d08ee 0x46c07580090016 0x154c351403b8076 0xf7c3a140a18a7e) (w 0x1a842a5872281d7 0x9cc11540a18142 0x22ea0cec2390277 0x11ca0f9c0a11066))) (q (q (w 0x134429c42198696 0x1c8c38788bf04a7 0x1b61d3806c84eb 0x123a0f9c03b03e5) (w 0xda6268831d8602 0x160639183a58e1e 0x119c45245878a0a 0x1c8c15382748b13)) (q (w 0x16f4252809c84eb 0x17542fe80b51116 0x2761ba85f50afe 0x161a05ac50504e9) (w 0xec04c85830b12 0x5f407180e5028e 0x19da13ac1f30236 0x231c1ef80eb094a)))))))) (q (q (q (q (q (q (q (w 0xb8c445847881d7 0x2a42fa85d50bfa 0x3ac22b809d06ea 0x38c02e80df118e) (w 0x22042ff88c8813b 0x1b423c888b0c36 0x1740bd809d0646 0x231c43880e301be)) (q (w 0x12941f885bc80db 0x222c23c8475117a 0xdd42fa85d50bfa 0x22b40b3409d918e) (w 0x18742cd888b05c7 0x39404c85710aca 0x27422b457f8306 0xe4c189409d81d6))) (q (q (w 0x1c44325830101d7 0x16c616e853f0b0f 0x186c2ff83f7075a 0x16c423c45b39116) (w 0x2d42c088c70b66 0x2d62c1809f105a 0x2d22c0c32306c6 0xc8c2c0845706ba)) (q (w 0x1540bd80d9013a 0x1b446388710afe 0x86c08d81f103ce 0x185c2cc816680db) (w 0x11e423b888b08ce 0x1b402e88930306 0x11c413a8871118e 0x7cc0f3811b0076)))) (q (q (q (w 0x1b628286548077 0xec04ec5050d89 0xd84295403b80da 0x225205ac41f08ae) (w 0x1414382417b8942 0xeaa01dc03b03e7 0x182a13ac0a9013e 0x11c600880150026)) (q (w 0xb8a23cc0b50515 0x5040db818110e2 0x172c2e685a50b3e 0x1e7c42042e38f3e) (w 0x15fe15c82bb0496 0x217c0b385a30bb9 0x6044638871115a 0xaec2bf8141036e))) (q (q (w 0x51c02e81868aff 0xf7c18f84568b03 0xd0c2148456863f 0x17fc18f83f70636) (w 0x17142e385ed0bf2 0x1d4a18fc2650b82 0x17c18f4429879a 0x66414381d1030a)) (q (w 0xaec15c824b0436 0xc7e10d88c30afe 0x59c2cd84790b79 0x22b423a84ed10e2) (w 0x21040a081b70302 0xfcc125879f05c6 0xb8e10d88c307e2 0x1414324815901d5))))) (q (q (q (q (w 0x2a41cd83ad05ba 0x15402c805f0ac2 0x75413288050b82 0x86c04e82e30332) (w 0xaec15c824b0f3e 0x56601d831f0b02 0x61a0f6c50503d9 0x134424a42e3827a)) (q (w 0xa4c1468084863f 0xe4c10882c3012a 0x141438c8649025a 0x9cc02a805f0472) (w 0x294171819c810b 0x22e4042828d81ca 0x6aa042c1590076 0xbc4189415983fa))) (q (q (w 0xb8e08d88b88527 0x464324821110d1 0x214171c2e30a0a 0x11e634e884c810b) (w 0xdd405485670bed 0x218c02c805f115e 0xd041a285728aff 0x7440a08840868b)) (q (w 0xae40c381850496 0x1c5c350857f0576 0x116422a834506be 0x86c282879f1156) (w 0x15ce0f680850076 0xd7c14688c30afd 0x22ac22c8455068a 0x7b4042803b0f3e)))) (q (q (q (w 0x107c297403b8ae6 0xee171803a810b 0x242146c5170a59 0xdba171c07f0702) (w 0x1fc1c084d3060e 0x5416d4307888a 0xee01d81f286df 0x71e03884bb038d)) (q (w 0xe4c42888230c15 0x18fc05182110ae7 0x1666268848e8aff 0x21040d688170355) (w 0x97432986ff0e02 0xaec069823702de 0xae41418285050e 0x15ca2ccc5990e0e))) (q (q (w 0x7c431f80a30242 0x1a5c2cc849d03ca 0x126c37e83010436 0x21722b9c03b093a) (w 0x21ac27545998556 0x16642b945b18592 0x1a5a2b9c03b093a 0x45408d81190afe)) (q (w 0xee01d849d0ae6 0x16b22b9c4d10921 0xae22bfc1e703d6 0x5bc2484599850e) (w 0x141437545b389aa 0x4c312403b8076 0x16d637380150022 0xa2a2eac2950589)))))) (q (q (q (q (q (w 0x18041fb45cd8b9a 0x57c0c145d98b6e 0x17be0ed87688bdb 0xb2201dc03b0e81) (w 0x16c22f8c211024e 0x154c1088393024e 0xde41c2865c8b63 0x17e603780908beb)) (q (w 0x179a1afc35f08a9 0x17aa2fec41f0832 0x14c220cc41f0832 0xbfc24a460b898a) (w 0x54427461b89a6 0x111423c46538e3a 0x34c3a54677887e 0x56610381588e83))) (q (q (w 0x19122f6c5ed0469 0xc0c1b747438422 0x7fc048436f85fa 0x1f1617583188f3f) (w 0x201617e84450781 0xae18b802b061d 0x242419c2f1061d 0x2042423c1ff00fa)) (q (w 0x22a415c48118546 0x213e43186a4909b 0xbe242ec8b508ad 0xd7c22c485f8086) (w 0xd841ae848486bf 0xe84413485d90ba 0x21a631083a090cf 0x8c2435c1ef0575)))) (q (q (q (w 0x10f41e0487182d2 0xb8405783ae90f7 0x22062ac851290fb 0x221e21c837708c5) (w 0x43c08681e10101 0x4363fc880c8103 0x147a0f0c4b509d5 0x12340b947f98976)) (q (w 0x4320efc05103be 0xdc4189410d8aa6 0x15842e982e4891b 0x123c29d84908ba7) (w 0x32406786069127 0x226e05b8606912b 0x9a2458c04d02e5 0xa74163853903b2))) (q (q (w 0xb1245ac7b70246 0x151c29b48bd83fa 0x230e202851e8a8f 0x231e117804b0225) (w 0x226a099c13303f5 0xe3c23141fb8176 0xf941d54463879e 0x3641dd43e587be)) (q (w 0xb4416a82d30f0a 0x232605883ac9137 0x19d2466c2d105aa 0x1dd2467c8cd013a) (w 0x96616682c704b2 0x4c4231c43508c5 0x46c06f47758aba 0x234e3cc86ac91a3))))) (q (q (q (q (w 0x116a46ac4d90a71 0xec246bc38f079e 0x118246cc0bd05da 0x23762a888db872a) (w 0x11da17fc2ff091d 0xb4c3cc48df893a 0xb4c1dd48e185aa 0x51446f48e385aa)) (q (w 0x147a46fc2d705a2 0x96411548e584f6 0x135c224853884b3 0x20ce015883291cf) (w 0x19d4474c8cd0d49 0xf141b583c691d7 0xf461e8875486d7 0x1a923aac1f10571))) (q (q (w 0x141447548ed919e 0xe0c22e48eb8a06 0xfbc203884e91df 0x23c61c78460909f) (w 0x1172479c05f01c9 0xff41f648f58872 0xe34039809491ef 0x23e629f88c4812b)) (q (w 0xb5c168849708e5 0x23f625b847a91f7 0x14f247fc283046d 0x12143648415098a) (w 0xb541698799076e 0x57c3a3490185ae 0xeec41686c90182 0x125c16a82d30f32)))) (q (q (q (w 0x24160b682349207 0x241e14181e50569 0x1a920e0c1c102b5 0x8da484c8cd0a0e) (w 0x1e64364890b854e 0x1a940b683d50d5a 0xb541dd80c1119a 0x243646f865b05a6)) (q (w 0x13e406b8255056d 0x169412f82150446 0x74c0a581650b36 0x125c416848508ee) (w 0x1ac446f890d0d6a 0xb5416983bb1212 0xb4400486b90c9e 0x1b2212ac6a905ae))) (q (q (w 0x131420a85230a7a 0xadc12685a68a7b 0x2c35c864f1132 0x7ac47f82b88b4f) (w 0x66c2d5859f02ca 0x57c00580090b4e 0xf54352400983a6 0x46c06b86ad075a)) (q (w 0x122429e84f90012 0xb4416a82d3090a 0x1ac2004c0c105ae 0xedc00484970a12) (w 0x1aa416a82d30776 0x18da004c2550cea 0x9f40f8810300e2 0x29406b82b9109e))))))) (q (q (q (q (q (q (w 0xf543528785024a 0x196c47081ab0d5a 0x8ec14182a3053e 0xb4435d8235046e) (w 0x30412a86750d52 0xb3c03a81aa8017 0x3f408180ed01de 0x494052884f04da)) (q (w 0x1aec35283db0f0a 0x1d6354850d05a2 0x5c403a83d511a5 0xb54169800b02de) (w 0x1ad412a86750d52 0x142c03a400b8012 0x1b24485816f02e2 0x95433a80c10016))) (q (q (w 0xb4c1dd80090d6a 0x261e686a905aa 0x23b2005c8eb0d89 0x141c47640098012) (w 0x3043a486c880eb 0x240c1dd87990d6a 0xf341ea86a90d5a 0x19d446f865b047e)) (q (w 0x1ac446786a5013a 0xb4c004868d00ea 0x54308400985aa 0x1d636b80130022) (w 0x1d7204ec2f50f49 0x7e4272419b83ea 0x95628f826f09aa 0xb3e1a583df0655)))) (q (q (q (w 0x121424481d302c9 0x169e06d84568a7b 0x193e13d85530a3d 0x1ac605580b30ae1) (w 0x88a3a4c2a10a69 0xd7417d46318c62 0x213e20a88788ebb 0x115a3abc7570771)) (q (w 0x17ec313448d891a 0x14ac05a84cd06ea 0x46c22b84550686 0x134429a45fb883a) (w 0x1b43ef864c8c4f 0x193612e878280db 0xbc1aa850105e1 0xb741d483ef0206))) (q (q (w 0x2943fa402f8746 0xd5628a84f885e3 0x11923c1c34307ed 0x4ac3efc38f07aa) (w 0xd7427787988feb 0xdc422b48cf816a 0x1b4281865091a7 0x46c15d406d8caa)) (q (w 0x19561e985128ca3 0x237e25c838909d5 0xb32470c27b0ef1 0xcf2475c20d047e) (w 0x14fc313433d85ae 0x23862a988e091db 0x209a481c4971059 0x125c2c44909892e))))) (q (q (q (q (w 0x228e10888a28b13 0x22b2167c4a1059d 0x8e4133490d892e 0x4ce2aa813284cf) (w 0xd12487c1170ea9 0x127437e43458686 0x1ac32349118936 0xfcc19549138cda)) (q (w 0x119c3d5491587e2 0x245e0a682248f57 0x24660b180590305 0x13aa2e9c06d0ba5) (w 0x119248dc4bb0412 0x1c04238491d8722 0x247e06183b888e3 0x1e72490c49d0ce1))) (q (q (w 0x1cac1db80c305ea 0x1834213479d80da 0x6bc0a844278b7a 0xa5411f822e8c1b) (w 0x8fc0b688189247 0x249605884689033 0x1fea435c11710d5 0x108429547fb8602)) (q (w 0x179417d49278a2a 0x108421187689253 0x854398492b80da 0xe2c1bf80108e63) (w 0xe2e2a0887286ff 0xd0e22b834308a9 0x1b1a267c06d099d 0x1b42b046c780da)))) (q (q (q (w 0x36036800c8ac3 0x1ada2b2c06d0ac9 0x1b42b846b780da 0x159e03685668ae3) (w 0x16b22b6c06d0ad9 0x1b42d745ad80da 0x16a603685a88b5f 0x16922b5c06d0ad5)) (q (w 0x1b40d245a580da 0x22be03688ae834b 0x17ba2c1c06d0b05 0x1b43b445ef80da) (w 0x226603688988ed3 0x22222bfc06d0afd 0x1b4420488980da 0x232e03688ca9083))) (q (q (w 0x4d2446c06d1119 0x1b4318413580da 0x1b603686b08c63 0x7be2f981ef0ed1) (w 0x1eac23a83490961 0x139a358c14508ce 0x15d20e1c1c30376 0x16522bac0610ac2)) (q (w 0x592496c14f0ada 0x14c2497c5a90b3a 0xfc422a49318846 0x4c3164933882e) (w 0x24d637a80150022 0x24de25c838509c5 0x13aa49cc0cd0789 0x514112493b8966)))))) (q (q (q (q (q (w 0x17360d285cc927b 0x24fe20d84170bd5 0x8ca4a0c1cf0999 0x83433549438486) (w 0x251e0a28568928b 0x138a4a2c49d1289 0x252625484ab071e 0x12a41f7851f0e31)) (q (w 0x253628387009297 0x178417d494f928a 0x17c3a149518bd6 0x254e2a987188e87) (w 0x25561d680b10d09 0x1c624abc0b101c1 0x256e38089598a02 0x1a124aec7430cd5))) (q (q (w 0x25740c381450472 0x256c335849903ca 0x8c4458823292bf 0x216c458823092c3) (w 0x11f414a81a91163 0x7944ae818692c7 0x19ac4ad81450932 0x8344af89630d0a)) (q (w 0x144e120851292bb 0x257e0c2815f0461 0x1bd42ad83d90a25 0x257438584ab1126) (w 0x253c2be84708a27 0x1b5c42d85070d0a 0x19ac1de87a50182 0x123c0af816d05e6)))) (q (q (q (w 0xcdc19881e50922 0x107428987150676 0x1b9c14a85350e3a 0x257438584ab063a) (w 0xcdc19d8949126a 0x15c4494455b8662 0x8dc17987da9253 0x252628187188fb7)) (q (w 0x1f844a7c0c10465 0xc7437385070dae 0x258e255848f05e6 0x11c44a2874312bd) (w 0xb040f2866b12c6 0x257438582950ab6 0xcdc19d85130e2a 0x138a160c20d0662))) (q (q (w 0x224c37a8557072a 0x1b5a238c4a90956 0x1b9a289c3970a16 0x12ac247455b8602) (w 0x138c2a887188e87 0x12a42558945872a 0xb040d481a70426 0x1cb414385fa92bb)) (q (w 0x1b9c20e879909de 0x11f438e830105e6 0x84c4ae86f50106 0x6a4160869d034e) (w 0x1f7625587dc92bb 0x1d0a289c5130d09 0x514289495d92ba 0x141c380849d0302))))) (q (q (q (q (w 0x1f741db83970dae 0x57c17984710e2a 0x25742ad84ab0922 0x84c33581e50e86) (w 0x11c60d482c1034e 0x144e08e820f0c89 0xae22adc4ab0d4d 0x156c23846a78236)) (q (w 0x83c08b864488e3 0x156e15d82c10d3a 0x21fa3a1c3ef0751 0x46c42e47dd8d76) (w 0x11c438582c10d3a 0xe661cc87dc92bb 0xe644ae85510de9 0xebc1f7834b0a3e))) (q (q (w 0x11dc239821f075a 0x1c2c23384970952 0x1c64130825d08e2 0xb0434e89490dae) (w 0x10342a8851e8733 0x1e9a4aec4a90fbb 0x83c271864506e2 0xb0434e84a90956)) (q (w 0x23fe06088fe8f4f 0x2c408d80df0572 0x1c6436b895d0dea 0x1a740f2825d1292) (w 0xf3c1e2495d8582 0x258e14181c892bf 0x1b5c05887c7046d 0x156c1418949055e)))) (q (q (q (w 0x156e160869d03ca 0x1f1e12e87dd0e31 0x794254855b056a 0x19422adc2c10d3a) (w 0x7942ad86f512ba 0x1a722adc2c10d3a 0x8c23eec2c1120e 0x156c34287dd0476)) (q (w 0x241e28487008fbb 0x1ca406480cf0ba1 0x974342823b046a 0x11d22adc55b0fba) (w 0x25323eec1b5036e 0x9842d7494d892e 0x13ec38c495d84be 0x1c624b3c71512cb))) (q (q (w 0x85c36349698a9e 0x25a4271496b842a 0x84c25484ab0726 0x156c0d482c1034e) (w 0x25b606983c292d3 0x1e14058872f0d09 0x1cbe16e83310dae 0x12a425589450de9)) (q (w 0x156c0d481a70426 0xe7c36349458582 0x1aec24f87991206 0x1ec067805292df) (w 0x13242d4405380c6 0x25c3638567104e 0xbcc02982f70ba2 0x11dc0a0814712de))))))))) (q (q (q (q (q (q (q (q (w 0x141c176870108ce 0x69c10986bb093e 0x126c20e81db0352 0x156c238870b0cd6) (w 0x1a744a289690e2a 0x1a122e8c2dd0582 0x484036802f04fe 0xea417b80a5122a)) (q (w 0xe5c3d2809d0f0a 0x127c16e85d10dae 0xe4c271855f0d76 0x12a40d481a70426) (w 0x1c2c290844d0956 0x25144b4855b08e2 0x140c1ed402f8582 0xe4c271855f061e))) (q (q (w 0x12a40d481a70426 0x156c22685210956 0xbc160894512d2 0xa0c3d0402f8dce) (w 0x13c3cc807b0e5a 0x107401782f30612 0xcec19b86e70896 0x14840d481a70426)) (q (w 0x113416084710ab6 0x258c15c402f928a 0x1a740f2802f0236 0x8da017c9450582) (w 0x14fc38c404f8182 0x12a4255839309c6 0x156c109802f0e3a 0xbe0d481a70582)))) (q (q (q (w 0x5ca04ec2a71001 0xf020c5c0490316 0xbcc4184337886a 0x62c0af870b1206) (w 0xcee0d48471005e 0x1224279890712a9 0x201c18b82dd05e6 0x62c0af838f0676)) (q (w 0x11c438581a9005e 0x11ea19dc9490dae 0x125c4ad444b8312 0xcee238870b0676) (w 0xf3c177872f0dcd 0x125c33587010896 0x11c438584a90936 0x112e19d8949005e))) (q (q (w 0x79425487c70575 0x191408b82c10d3a 0x156e160869d041e 0x1444a4846b0525) (w 0xb04109818b072a 0x5cc00781a70662 0x11c401781a90ab6 0x1c04397847a80a3)) (q (w 0x12a41e786e700a2 0x5cc007833b1292 0x60409e84710352 0x794017815f0cd6) (w 0x14637a844b0ab6 0x69e4ac83990e01 0x144270894b0f4d 0x9740d382dd0626))))) (q (q (q (q (w 0x240c17981a90316 0x57c238870b0e02 0xaea0c5c959005e 0x1440f2818b0a26) (w 0x15f433582c10d3a 0x125c017815f03ca 0x11c438589590e02 0x1a142828718805f)) (q (w 0x1392017c967005e 0x14601784a90956 0x1afa0c5c1450441 0x57c48441a78162) (w 0x84e11c88b08353 0xa4e02889530d39 0x61a160c56d0afd 0x14f2198c14103d6))) (q (q (w 0xcee2338589076a 0x38205cc0c90171 0x11da1ccc0c30152 0x240a0a3c14705c2) (w 0x11c60b1844b85ee 0x139a270c4230655 0x144e01784a90956 0xf400f834d1195)) (q (w 0x21c044818501ca 0xf7c20f81f100be 0xe4c22c84570c8a 0x1aec24f851306e2) (w 0x46c29f871d0cd6 0x1c642a886f50526 0xc743bf86e6803f 0x126c273870b06e2)))) (q (q (q (w 0xbc25484ab003e 0x46c29f871d0cd6 0x1c642a886f50526 0x7e02889650e2a) (w 0x1a144658589120d 0x1aec24f80b1015e 0x1b5c1f989650e2a 0x1c6407180e50a06)) (q (w 0xf6255831d0e16 0xb9444783ad0dad 0x27c060853d08ce 0x17842b380df05f2) (w 0x1064465859d0bae 0x10541ef86bb093e 0x14620e86e7083e 0x1b5c28388c10e01))) (q (q (w 0x1441f983470696 0x1c2c01e805b00ae 0x107c20e86e7063a 0x116422b864507be) (w 0x12ac27383710726 0x1c740ba802f0952 0x154437a811b0a7e 0x1e8c1d640518e32)) (q (w 0xfcc48a86b700da 0x253448386d70d0a 0x16c02b870b092e 0xe4c01e831d0c8a) (w 0x259438a86bb093e 0x12a4255802f09ce 0xf7c20f841d0dce 0x139c1b8845908ae)))))) (q (q (q (q (q (w 0x1c7437a811b00a2 0x12a4255853f0aa2 0x7c2728719005e 0xbc25484ab0526) (w 0xbe1e787f2803f 0x117201ec2750b05 0x7440c240518722 0x1cac06b8738810f)) (q (w 0x30c06285708113 0xa1c14285ac84eb 0xd2e1b2832a8527 0xd362aa840d11c9) (w 0x121a24fc4ed090d 0xc420eac1d103aa 0x4743aa431186e2 0x16406280e08953))) (q (q (w 0xe402181848957 0x96a289c2fb09cb 0x10ec1c5425b853e 0x92c0da85ac8717) (w 0x6140c3856d03a2 0x36406282b90576 0xbdc1dd455b81ae 0x1f822e8c2750ae2)) (q (w 0x58c17b8185006a 0x94412682b482c7 0xb3c23942518b76 0xf9c2f582df0752) (w 0x156c39583bb06c6 0x129c05480af072e 0x15b42b3825109f2 0x2a405783970ba2)))) (q (q (q (w 0x21020b1c46702c6 0x58415c82bb0496 0x226c48180d70662 0x58c16986b911c6) (w 0x1f742e3826482c7 0xae415d856d0496 0xb3e23380d70b12 0x86616f82190751)) (q (w 0x129c0d185ab09f1 0x240c1b283a08b57 0x222c4868177104e 0x175e454861d0c52) (w 0xfbc256827f0a3d 0x9fe43188fb0d8a 0x16b4195842103b5 0x5dc41384a3098e))) (q (q (w 0x18742eb888b121a 0x79c0f585d10ada 0x154413f417788e2 0x2bc0bb86ad0d8a) (w 0xe5c23382190152 0x175e1f184f884ff 0x15b4304825107ea 0x5e441342518ba2)) (q (w 0x16dc322c4a302f6 0xf941b183f50c02 0x30c1cc872b0776 0xd1c168821b04a2) (w 0xe5c1d682e10756 0x22ca128c47108ce 0x1c3a335c79d05ea 0x45c03046858a0a))))) (q (q (q (q (w 0x1ade282866e8d3b 0xf941b188831219 0xe6439583bb02fa 0xd1c16881770186) (w 0xe5c1d682e10756 0x16ac33585ea8d77 0x19ae1cb800d0ace 0x16fe2df860507e9)) (q (w 0xb02128c2510d09 0x1c4406180c503b6 0x1c2420a843b0e56 0xb0446e870e8583) (w 0x1aec32086f10252 0xb441f7825103e2 0xe5c1d682e10756 0xf9430483f484a3))) (q (q (w 0xb441dd83b704ea 0xe5c1d583ad068e 0xc4c1c783da8583 0xc8c1fa4605862a) (w 0xfd419182fa8daf 0x31413a85e50c12 0xbcc302805501c2 0x143416086e78766)) (q (w 0xd1c16882dd0746 0xe5c1d682e10756 0x17ea128c25108fa 0x1f7414584ed08ce) (w 0xaec12582650332 0xeda2fdc11b0d4e 0x24fc22b86f58eba 0x17ec35d817d02f6)))) (q (q (q (w 0x39402f83ab068e 0x172c13a85e50ace 0x30c2b685c70aca 0x46c06f80c505a2) (w 0x5ee1cb83ad05c2 0x94635b821b04a2 0x94413f821b02c6 0x15c427283ba84ff)) (q (w 0xd8c28944e584ea 0x144e1cb872b0776 0x166c0b381a10ab5 0x36406281850aca) (w 0xe5c27285e50a26 0x1172289c0a9015e 0x105409285fb8012 0x1ab41db83ef071e))) (q (q (w 0x144c1cb82d310c6 0xa9c2a485388d77 0x1c8c380c4d10876 0x1c5615388ec8e17) (w 0x1c2e34285050e15 0x1be437d87150de1 0x16a40ed870b8e16 0xe5c1db82fb064a)) (q (w 0x1c764a0828c8e33 0x16a4397c2930846 0x16ae25285aa8eab 0x1c642d587550e15) (w 0x15b400685e50c52 0x86c1cb85710ace 0x79c0f580a9015e 0x188c38e85a88e33))))))) (q (q (q (q (q (q (w 0x864276852c8c47 0x1c76314832b1282 0x188427a82190b79 0xa3428b84cd04ae) (w 0x1c742c685af01d2 0xacc385842110de 0xeec07183630562 0x1c6406280590e56)) (q (w 0x79c0f580a9072e 0x10542fd40e98d76 0xedc1f7838f025e 0xb4c43186ad0c6e) (w 0xe5c35d81f101d2 0x5da074c25104fe 0x240423381630432 0x58e05480af072e))) (q (q (w 0x11541ae83f10bd5 0xe5c22b83b70686 0x24541a2845882ef 0x16ac0bb841b127e) (w 0x31413a8567001a 0x24a2006c11b072e 0xeec071841b00b2 0x46c1cb800d0e56)) (q (w 0x86c07481630016 0x1adc12880a9015e 0x2bc1b189288017 0x10e423c40e98152) (w 0x21a0b1c8f10ef2 0x145c14480db10ca 0xa5442d408788ae 0x2c06dc5050d42)))) (q (q (q (w 0x59a128c72b0182 0x95e0c181870396 0x1914195858f023d 0x37c02f836308a2) (w 0x19ac06183990776 0x2c10d83ab07ca 0x8640a3847104a2 0x8c208fc39708ce)) (q (w 0x57c433427f8472 0x1414350829504fe 0x188427c85bb033e 0x15b419183e70842) (w 0x47c054866b0aca 0x119c23881470432 0x944005821b072e 0x18041b185b6823f))) (q (q (w 0xd1c1f283f50582 0x9fe1cb83ab075a 0x37c1a2c2751229 0xe5c1d584510836) (w 0x15c402c80e08733 0x1c17d447184ea 0x9d423885df0776 0xc2003c32b0b7a)) (q (w 0x6ac03780bb00ce 0x1ee407680ef0c2a 0x43c11b804b03ba 0x30415381250226) (w 0xd8c21183bb0d46 0xe64003869506b6 0xb741f284150d36 0xe5c1d583ad068e))))) (q (q (q (q (w 0x30442d4031803e 0xe5c1b183bb052a 0x14140188717000e 0xeb41f2834705c2) (w 0x60a003c3970756 0x31402c83bb0086 0x166c06c82568063 0xc407485650776)) (q (w 0x12e05480af072e 0x4f40ce800b1171 0x47c00380a50096 0x4ea003c00b04a2) (w 0xeb423b80a5027a 0xb4416b868d0472 0x2c1cb80070097 0xa5444a88c6800f))) (q (q (w 0x4c435980bb03f6 0x196411c846b04e6 0xeac1f784150016 0xeb417083990cc6) (w 0x196c1288669072e 0x157412c411f800e 0x8ac0ae813101f6 0x4ee00f846b04e6)) (q (w 0x4ec331889f0fcd 0x94420a811f014a 0x2c32c83b30472 0x10344784007800e) (w 0x174a005c1310aaa 0x47e16980c50186 0x16a209dc347076e 0x61c0e5859d03d6)))) (q (q (q (w 0x74012818304ae 0x31409b81db0276 0x76c2bf855a82bb 0x67606180c50ada) (w 0x77606182d10ba5 0x1a8a0fdc90b0d45 0xd0422c425190e6 0xc212cc9150752)) (q (w 0x165c27285710c1a 0x1c28481f285af 0x13361a385d2800f 0x1e8a2c6c01d0ba5) (w 0xeec0708363003a 0x165e00e80e48b1f 0xeb41d5839908a2 0xf942c74399872e))) (q (q (w 0xeac1d683470e56 0xe2c33745eb872e 0x96612c832a8bf7 0x89c10a87dd04c5) (w 0x15f2300c673028a 0x15fc2dd89270906 0x1ac2306c32903b6 0x18de0a2822704c2)) (q (w 0x18dc322c74b0d15 0x119c27c86010c1a 0xfd419183e31252 0x304169856d0b8e) (w 0xeac1d68347018a 0xb4c238861d0c12 0x1cac0618397076e 0xeac1d6872b0276)))))) (q (q (q (q (q (w 0xe2c3454471872e 0x1712300c6890cfa 0x6c40d2c263034a 0x19cc3ea8227042a) (w 0x120c29845c58d36 0xacc113860102ba 0x1cac2e283b70562 0x72c1cb83ad0756)) (q (w 0x944558183030e 0xeb423882e1003a 0x674322415d872e 0x2c405786830ce6) (w 0x1cac060824702ba 0x1c1cb83b705a6 0x9240ac415d8a1a 0xb2423384f90b76))) (q (q (w 0xc8c1f1827b1252 0xb4c2b6839707ea 0x1a242aa812b052a 0x9d4304801f0cfa) (w 0xb4c39580c3018a 0xeb41d58347076e 0x6dc258419d872e 0x6744928145044e)) (q (w 0xedc16982750c3a 0xeac1d683470e56 0xeb4395813b072e 0x5620cec3970756) (w 0x9ec16480fd01de 0x19f43448555081a 0x2c400f82950246 0xb220cec19d014a)))) (q (q (q (w 0xa542aa824984f6 0x11c608a867d0d12 0x17fc241c32907e9 0x98c2e085c70ad6) (w 0x1f5411382150362 0x72c0f282ab08e2 0xd1c0128183030e 0x17445583ab075a)) (q (w 0xe5c0ae819d015e 0x1a0c13f415d800e 0x6761cb83ad05a2 0xb4449284a104fd) (w 0x6760ce8397075a 0x12ac34181dd0b1d 0xed416041dd85a2 0x129410b84f88583))) (q (q (w 0x3842f5858d094e 0x12ac0ce81dd0582 0xeb41a382d107ca 0x1c0ae83970756) (w 0x9d42708600833b 0x119c31141dd8d06 0x7742ad821903ce 0xcc421084230526)) (q (w 0x3642b685670c02 0x19d40548397018a 0x18020eec0b10d06 0x1cbc30042c18842) (w 0x139431081eb0afe 0xcac2de85e70ba2 0xb0616086830cea 0x38c319811511b9))))) (q (q (q (q (w 0x3a4289805903e2 0xd8c160821908ce 0x1a2420681dd0776 0x19d40548415072e) (w 0x16ea074c0b10cfa 0x2c34441dd8ada 0x19f420a80e90ce6 0x140434440e98162)) (q (w 0x67405880e90cfe 0x16fa074c15d000e 0x1d1c345819d8846 0x142388683048e) (w 0xd1c0ae88ab07ca 0x57c07080c10756 0x940c1818703ca 0x1c1cb80af075a))) (q (q (w 0xb06074805d0a1a 0x91c3a8869b1255 0x11c414a823688e3 0x89c10a82b30362) (w 0x57c0e582c10faa 0x940608183030e 0xeac1d680e1068e 0x14057805d1156)) (q (w 0x1c1cb815d01d2 0x21c49840058a1a 0x23b434540878a56 0xd943398295010e) (w 0x172c0bd86810eba 0x4ec3ce85e5122a 0x31406182750aca 0x1cac34183b705a6)))) (q (q (q (w 0x1a241f983f1075a 0x21b2043c3970756 0x19cc0f2829504f6 0x9408a811b030e) (w 0x1a24043805d1156 0x5da043c397075a 0x2bc2b3868301ae 0xb4c06180c5010e)) (q (w 0x21e3958397076e 0x95a074c2df0fb1 0x166c3ce835d0b4e 0x9d42b284a1122a) (w 0x30c1708925028a 0xedc169872b018a 0xeac1f983f1075a 0x1c6a09dc3970162))) (q (q (w 0x4dc321827b1146 0x6920aec69b0e2e 0x61c10a81b10396 0x943ea82270306) (w 0x46c08c815d023e 0xfcc09d858d01ca 0x21c05883ab075a 0xedc06180c505a6)) (q (w 0x1a22043c3970e56 0x4ee339829510a6 0x9d402c80e30236 0x105449f832b0ace) (w 0x107434584170836 0x1a0c1cc80a9015e 0xe5c0748675010e 0x57608d845881d3)))))))) (q (q (q (q (q (q (q (w 0x4ea0bdc54310e5 0x24541d4834102ba 0x2a407482d70656 0x1a0c3458399015e) (w 0x106c20a83970cea 0x1c0438417083a 0x91c3a540e9800a 0x1c6c06f817b0182)) (q (w 0xeac1cc84510e2e 0x107407488cd0162 0xe5c0028087082a 0x89a002c50d000e) (w 0xd2a043c2610296 0xa4c297853107c6 0xb8404382750ada 0x31406183470162))) (q (q (w 0x47e1a3811e81d3 0x1f5411382af0fad 0x1634072811f004a 0x19642fd867101d2) (w 0xeb41a386690cb6 0xedc32b80b10756 0x1cac06280c3072e 0x56208fc005000e)) (q (w 0x155413d82c9102e 0x47c14a812b0cde 0x14331801f000a 0x4ee280866e823f) (w 0x38406f80390d39 0x95e2bd82750776 0x196c2fd819d0ce1 0xeac1d683470cd2)))) (q (q (q (w 0x47c1f28663072e 0x1c00286570162 0x5de08d8176823f 0xa24111819904c5) (w 0x14ac49884f10a2e 0x6744768670833b 0xd940bb8659052a 0x24542e585c70cce)) (q (w 0x15942b685670f3a 0xeb41a382e104ea 0xeac33783b707e2 0x1cac06280c3072e) (w 0x195c058811f0732 0x14003865b0cd2 0x1c2808664800f 0x23c2003c0050cde))) (q (q (w 0xe3c187411f8a92 0xbec24084f882ef 0x67619183e3124e 0xb0600f828f0465) (w 0xb5e09f8261044d 0x14bc1b285150655 0xd942df434b8a62 0xf9629785310a2a)) (q (w 0x11c628b824b0a5d 0x120a250c35d08ad 0x7c3a444838642 0xa8600f82a089cb) (w 0x1b5a289c40d0ddd 0x13341d6431b8636 0x93c28c44cd8756 0x140434b424f87c6))))) (q (q (q (q (w 0x1a6228cc6a107c7 0x15fa18fc6a3063e 0x494478452f842a 0x15442a986948ab7) (w 0x169e43986fa8af7 0x1bea016c02d0381 0x150434a41c18aaa 0x70435145bb8a86)) (q (w 0x108427041c18b76 0x1be4282867c89c3 0x14fc2a886fa8b77 0x17ee2a8867c8b8b) (w 0x183617285db0b29 0x6aa148c01f0521 0x7c1a841ab803e 0xa3e00f828e86a3))) (q (q (w 0x1efa311c01f0f6d 0x7c1374637803e 0x9b600f826c84df 0x6fa134c01f04d1) (w 0x7c40641bf803e 0x99e00f82668c8b 0x42335c01f1069 0x7c0094011803e)) (q (w 0x5600f80148027 0x5622d8c01f0b61 0x7c0864159803e 0x1a3600f87b4821b) (w 0x22d21b7c01f06dd 0x7c099469d803e 0x66e00f819a8267 0xdfa12ac01f04a9)))) (q (q (q (w 0x1574133401f803e 0xdfe44f86fa84cf 0x8ba358c011002d 0xdfc34a46b3819e) (w 0x1ade13982c686ff 0x186235dc12911b9 0xddc32946d7802a 0x4c31543838706)) (q (w 0x12385c011002a 0x1744195400582ea 0xea443180a905be 0x1c661cb887d0756) (w 0x212238ec89f0d31 0x1fac18f472f8246 0xeec179871d1032 0x1c6416f832b04ea))) (q (q (w 0xe5c025887d0752 0x105c20d8415000a 0xa6218fc723000e 0xb7c213836306ce) (w 0xd9e1cb83a910c6 0x9142a6829d0d6d 0x1fac0fd46b7824a 0x3041bf871d0d6e)) (q (w 0xa5412941fb800a 0x1ade153823084a7 0x109c1b181fb0775 0xd9c02583a905be) (w 0x592025c415072e 0x15b40ee85a1033e 0x119c14c848705ee 0x74c22581dc83f7)))))) (q (q (q (q (q (w 0x18a40fd83a1033e 0x21f41d5809b0ba2 0x119c002839709f2 0x1534129409b8436) (w 0x1fac11d86b683f7 0x26c1bf871d03f6 0x12c191832707ce 0x99a025c415000a)) (q (w 0x1bec351809b8256 0x12e18f80070096 0x48c11f854b0f1d 0x94e362839883f7) (w 0x7ee003829503f5 0x7ec33980b104a5 0x153434e41fb8096 0xeac058867d047e))) (q (q (w 0x12c20a8007072e 0x1ec433941fb83f6 0xc7e3d8868a84a7 0xe5c025825303f6) (w 0xb3413882908097 0xa4416341fb8596 0x7ec0fa82010ffe 0x1c122854b0246)) (q (w 0x136413441fb8e46 0x152c106853910ee 0xc7c0038415053a 0x1ac20fdc1fb072e) (w 0x23f2122c0150026 0x1424129415582aa 0x12c0fd8697072e 0x7ee15085368097)))) (q (q (q (w 0x9c620a817b0095 0xa4614a812b058d 0xe5c1388505063d 0x5430342718096) (w 0x66c35742cb8022 0x66e3b0826b0cd6 0x9c41cb850504a5 0xaa446a404b8096)) (q (w 0x15c401c83ba84a7 0x46c054827501c6 0x106c195826b872e 0xea40118863082e) (w 0xd040ae4271872e 0x1ce41cb83a904e2 0x9c611d800682bb 0x1b5a154c06b0625))) (q (q (w 0x16b2166c0110026 0x1a22191c25f04c2 0x2c433e43278162 0x186413687288683) (w 0x8c406780c902d2 0x19bc1b3c2a70e96 0xdfe1388723000a 0xe5c1bf87b10d11)) (q (w 0xf9e2a8846086ff 0x156a213c50506fd 0xd042068541082a 0x14e6058867e8897) (w 0xeac18f815d0895 0xdfc1cb804b084e 0x147c20089348097 0x135c13784bb0ef2))))) (q (q (q (q (w 0x576152853f0542 0x9aa18fc2610ed1 0x14141b3426b815e 0xdfe1388367800e) (w 0xfbc20a8125023d 0x109e060874a823f 0x1f4046444b81be 0x15061358398811b)) (q (w 0xdfc20a88750d11 0x153602b80e286ff 0xdfc46680b10731 0x105429f85a686ff) (w 0x12c08f837f0df2 0xa8c14f81aa823f 0x1c8c282868a86ff 0x181e098819a8b4f))) (q (q (w 0x704303469d847e 0x169c05883990df6 0x1433886a3047e 0xe6608f87230d92) (w 0x150620d85411229 0x1abe08f85050e45 0x9fc17085010e0d 0x12c36485410e46)) (q (w 0xe5c05883ad023e 0x47c1cc86af0d16 0x47e13d876c8097 0x47a044c08908a9) (w 0x19cc34482970a86 0x19ca08fc00706ce 0x47c13fc271047e 0x165c1d6411f800e)))) (q (q (q (w 0x9ae1cb826b04ea 0x9ac22b835d1229 0xedc169811b06cf 0xe5c044811f0e56) (w 0x1eec3a840898096 0x47e025872b0182 0x39422b80550621 0x39408c86348623)) (q (w 0x8fc18a805500d6 0xeb41db82dd05e6 0x12c1cb811f0162 0x14341d983db000e) (w 0x47e044844d0746 0xedc08d83670f61 0x22408f872b119a 0xd42044c04b072e))) (q (q (w 0x13e208fc53f0976 0x93e2b8846d049e 0xd46220844908f1 0x8941118917049d) (w 0x109c395424f875a 0x10ec2ad43678096 0xaa21ccc3ef0a92 0x9c430045418722)) (q (w 0x5a1b3c08906ce 0x8fc3a5454381da 0x180600286630d2a 0x93c357c0250999) (w 0x45c31e424f844a 0xc5402a806b01ca 0xbcc30083ad05ba 0xd0439580c1076e))))))) (q (q (q (q (q (q (w 0xe5c1d983a307b6 0xd9c10d804b0a1a 0x22604480050cc6 0x93e1d6824f0755) (w 0x2c41cb83990755 0xb2a044c3670112 0x98449642cb8026 0x3043f74341804a)) (q (w 0x1cd418a43678e56 0xbcc1ccc9230246 0xeb41db829505ba 0x1c8c395827b0182) (w 0xf6c1b3868b0162 0x14341cb83b30746 0x1404486710096 0x704335829086cf))) (q (q (w 0x30449181690e46 0x8fc1b3844d0e56 0x1a8c00286710096 0x9ac48a41c18112) (w 0x169a135c11b08aa 0x46c18842918112 0xecc1d186fb07b6 0xb741db82f30a1a)) (q (w 0xd9e1cb80b1075a 0xad410e84b11219 0x21c2d688a903aa 0x9d4266856d0c3a) (w 0x13d43d883ad068e 0x30c058824f042a 0xa44364872b018a 0x12c1cb81c10112)))) (q (q (q (w 0x45c154864a843b 0x87416e801d01ca 0xbcc2df83dd0706 0x19c41d6844d068e) (w 0xedc17a80b1000a 0xe5c3d886c906ce 0x12c04481c10522 0x7043a687108383)) (q (w 0x12c1cb83b705e6 0x12e04480050ce2 0xd0c13a835d0655 0x35c05784571076) (w 0xb12044c2d3083a 0x22439541c18aa6 0xe5c0258799083a 0x1cac06080da843b))) (q (q (w 0xe6206dc04b083a 0x19cc344827b052a 0x11341ed800701b6 0x3041d1850d0766) (w 0x1e64179841d0e56 0xe5c10e83ad05ba 0x1d3431540db8096 0x48c13385ba843b)) (q (w 0x5ac359424f81b6 0x93e12788b884cf 0x181a148c5550d39 0x19cc13f86890aaa) (w 0x1c06d824f0cfa 0x9b41bf887081b7 0x95a127c7290e4e 0x141cb83a705c2))))) (q (q (q (q (w 0x2a4057857084ff 0x9fe13f858e8553 0x32415ac9050d09 0x174410ec033043a) (w 0x93c05483970552 0x119c10e82fa86cf 0xd9c2f2832b0432 0xe5c12781f3015e)) (q (w 0xb4c02584230842 0x876284827105e6 0x1ce41a3827f0655 0xb4c2118421075a) (w 0x9fe1cb804b0776 0x1a17dc1af0575 0xe5c1dd827f043a 0xd1c2df421d81b6))) (q (q (w 0xadc12685b884ff 0x166c294852309f2 0x1a1419d829908ce 0x141cb80d703e6) (w 0x9fa06bc0c3076a 0x1ce41d6824d85a2 0x9c4284890501ae 0x36c1cb821d0182)) (q (w 0x108c210841d000e 0x10742df40d78096 0x142437e421d868e 0x14940b288268677) (w 0x1142394367850e 0xbd41678467033a 0x1a140ee81f30bca 0x142448280af0552)))) (q (q (q (w 0x10416980c103b6 0xeb404c83a9076e 0x862022c72b072e 0x9c4022421988ce) (w 0x36c06b804b000e 0x119c1aa8718808b 0x142415a81f305ea 0xfa20f9c0c1072e)) (q (w 0x9c40f942b586ce 0x1cac1cb83b7074e 0x26401181dd0096 0x10416981db000e) (w 0x36c3958397076e 0x7ce06b80450096 0x6e2167c9050675 0x4e444c8617095e))) (q (q (w 0x1454493848109f2 0x16fc14382af0562 0xb3c17a80e507ca 0x7417080250042) (w 0xd1c16981db072e 0x18240ce83f48043 0x76c2b881dd0bca 0xe5c1db804105a6)) (q (w 0xedc01080068273 0xd1c09c80c1072e 0x35c39581f30e72 0x9c4022804b01b6) (w 0x8606b872b0186 0x361cb800d0999 0x30c006801d0f79 0xb4c02281f30042)))))) (q (q (w 0x1cac1cb83b70082 0x23c2006c0db01ae 0x18ca010c67d0bf6 0x49401040458a82) (w 0x107433e8415081a 0x35e00686890096 0x8619f87370041 0xc6c494819d0f3a)) (q (w 0x7742f28609024a 0x22405782a90cfa 0xea404c83ef0d12 0x76c0068675075a) (w 0x1cac1cb83b70082 0x67602580db01ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,756671264831758421),(4,14563614787),(5,139103322226881),(6,54708357927066548812030004),(8,119860593524869),(9,119860593524871),(10,119860593524883),(11,810728206269186100),(15,1013429776952729733),(16,626465670073133870322536783924),(20,846777897163235461),(21,118761216065669),(22,98967322140813),(23,1013430876867526816),(24,3837314625581896466439),(29,1026920227353051177),(30,27808467073959402814881796),(34,68009383146780574412603408),(37,4649124500410815144021),(39,12752044055),(40,8302034753247350358161),(41,108862792409223),(54,15089819494550180372486),(58,981901280825409620),(64,67102983767830900373586054),(66,572024229395554366),(67,454899300049461268),(68,314468810091766587698750611477),(70,6494042131851214160008),(74,923334691372802184),(77,15101075637),(78,17181958369),(80,17248010304),(81,14429888659),(90,572024229395554336),(92,1745043),(104,1117010915222388856),(107,36573917221512752847822900),(109,36573917221508354666922036),(116,11601851323299260587757382152198328815997503840279),(117,108864805675144),(121,122060556427411),(128,923346238124015764),(134,139101174431904),(143,1148557007965757590),(153,1139534413736378513),(154,4021732513529488326700),(155,8523702366),(156,1416228004155907639850648471652425278173626372),(157,15369306152),(163,3837377684775725506565),(167,10773348923201055662084),(168,10773348927599370608644),(170,125907236135081),(172,12953534641),(174,9408979019704269529184),(177,5192923324204900933555203066822720),(178,1324083581899038726),(179,1324114368627269638),(187,123709555261636),(189,140204712902849),(197,454896551270432809),(205,9445872482560236658848),(206,36573917221508354666954804),(210,3910998007541573992492),(211,46733808074805),(212,752167665607172197),(213,12483674284),(223,9445868003702574022860),(224,9334921800491338236080),(225,130855843766437),(227,9334899274795613192337),(228,14429962406),(234,468430992672546863),(237,69825297129531),(238,19949416080169151068422148),(239,131404995559591),(240,1153047412648550576),(246,1482836),(247,17614096561584327188230061121174118446),(253,140754602934444),(258,64986551998826948334813319),(265,8486371573100229017768),(268,3837386693624248025165),(270,2576128491667510360076532857741378),(290,981897982156111924),(292,9445872482560639369376),(294,3911142140323983638597),(295,101167217844357),(296,1153043563283464256),(297,140754602934447),(298,9445872506202891190441),(299,1012661249297580984452618813444),(300,8275485590897981956027835883208736),(301,12617998490),(307,104465954054279),(308,12953559214),(309,2150175606767665305973203843686423),(310,12685058222),(311,16980091054),(312,6826110525332521672789),(314,1842020080779714564),(319,32040076413534073967386690),(326,69826370846779),(327,12953575596),(328,139103321989289),(329,14905541226988472623148),(332,495453140528439366),(336,17114325164),(340,1842018981268070406),(346,220008520293171431955451563350060065290628693877800966),(352,106115221520534),(357,981897982156013608),(358,138553096519884),(363,292763115857453076),(364,108311694327940),(365,109411205955716),(369,932341890627543180),(370,1459221259950268420),(371,118761551667336),(376,990910679572062229),(380,1468220762757849094),(381,292766964148117536),(383,15973802191),(387,127008023109777),(388,1035945575865442438),(392,65289300052602024003633172),(397,191321466445903),(398,15973802199),(399,17614096554156082120668584884350394414),(401,14905446628856040955950),(403,138550545391637),(405,15053020595190753755202),(407,112709740839044),(408,3837377666631099293704),(409,113809252466820),(411,123709555400902),(412,120406322233476),(414,224307217989731),(416,16616749597001832857537264390148079622),(417,53332622811168),(418,2150175606465433851069546549665796),(421,1010197459362776192571587182654),(422,139104060448961),(423,140753461944496),(424,1148540514217754688),(425,1153052360450875589),(431,53332488609824),(436,17114652887),(437,118761685901462),(439,981902929958592644),(447,1564844),(453,17114833121),(464,1648386740299874350),(466,140204645736550),(485,1013431976379195542),(488,136904298913942),(497,139101106634816),(498,2576128491969778721973088668893246),(499,9335065933273747816608),(524,119688342092277903713206338),(531,17114267671),(532,127008023158934),(549,140200080834580),(561,140752589611168),(564,3984965149811403989012),(568,69825297096763),(572,981897982156210240),(577,191322204667997),(582,7305793433489248075808),(591,554003234286264358),(592,436900846203625504),(596,436884902143926289),(597,47831507435527),(600,200118431744044),(609,1135037413527748780),(614,247613700556306142509884555268),(615,314470321470415540720478142508),(621,1144045712428351662),(624,123315119551120691188826178),(626,140754603065516),(649,1139536064882180192),(652,12885721152),(663,122105418783584289330438185),(668,1026919677798555669),(669,1121523314164293729),(670,88859885128367218314510342),(673,810733154071511092),(675,1148554809076883646),(678,17593662578695),(685,140752589668572),(688,1751936540138848260),(689,50583374045237),(690,1769950938648330244),(691,1787965337157812228),(692,414377898519330836),(693,1751958533056086060),(694,1823994134176776196),(695,3318039),(696,1842008532686258180),(697,17114652838),(698,19948751844240868136501252),(699,3252489),(700,3318025),(701,141304223498304),(702,3837377660034230853670),(703,14905446628855839596585),(704,468429889805295621),(705,3173137230899041058820),(706,16979525716),(707,76774722528260949912895504),(708,544992186538844167),(710,30225949706249592599814150),(713,3252517),(715,37935298805765),(716,571992890025566240),(718,3252519),(719,3285287),(721,3350823),(722,1769972931565568044),(724,1783483730447679532),(725,1801498680323637266),(726,1819512527466643500),(727,1842030525603495980),(728,139101174464657),(729,1892527),(730,981902380337037398),(731,14352044320389790793794),(733,15033172020),(734,14499618272979467206722),(738,141304223744096),(740,3350845),(742,4649056922773817245740),(743,3350847),(744,123616465476733269268643844),(745,30225949706249592599789572),(746,1153027620096901296),(747,441403896880578610),(748,32039965719555534293139522),(749,3318085),(752,3252551),(753,3318087),(755,14942340130748496445506),(756,14499546213186808733714),(757,32040223960462316294815764),(758,6789077416246576971784),(759,21103644601263457654040081686669410348),(760,1153027620231151761),(761,32039854998555396720312336),(762,136354073288824),(764,7674638256168252850309),(765,1157564204535513140),(766,122408425186410819356295234),(767,3318109),(769,80273342496875),(770,9150548947441716592776),(773,131400163115070),(774,1319609671501783044),(776,954843394345042004),(778,864771401797632064),(780,138548264091780),(781,15503843494),(783,1143994578694602878),(785,140750441873584),(786,963850593599782998),(787,140754603008190),(790,1008886589873487968),(791,3837377668281373466665),(792,2150098844208105591415719610859524),(795,9445868003702573760684),(802,1153027620096901280),(806,1153060607592603709),(807,139104060408001),(808,53330676514864),(809,1144034165945630846),(810,140754200223928),(814,1117012568181407864),(821,139101174472878),(827,1004420928095387712),(838,140750441873568),(839,9445746397716005191887),(851,53330676531248),(853,17114652841),(855,2028451434957370807081445693210630),(857,104465954029703),(859,17114267814),(861,1139534415682830481),(862,743151119899574340),(863,382843355748802580),(865,1116972980930379896),(867,2150190453584585897409895756611588),(869,752158315597078564),(883,2765580996633101165590055642176848905862545412),(890,98531217857769513719308294),(896,17114652897),(901,1035947774888738918),(906,17114833127),(914,46732801212438),(915,101167217877125),(917,51682885672982),(918,69825297276990),(919,10805051408),(920,46733271195701),(921,140202229817551),(923,1013432525396541492),(925,846776246486589580),(926,123709488226454),(927,130306355789908),(928,17114521784),(929,121501739794500),(930,1153045214564942040),(933,17114267798),(934,15503769769),(935,15503909030),(937,127008090284182),(939,572017632124526614),(940,122060287959175),(941,8412724170455587283040),(943,990910679573176468),(945,2039860),(946,139100301197364),(947,16979230772),(948,262470492037476332793191841836),(949,16979525684),(951,118210855846020),(952,12349259839),(953,69825498669118),(954,15101255873),(955,1153060607593390268),(956,140754468577468),(957,14497276039),(958,118761551667347),(960,855785096015585430),(961,1567303803656110161),(962,47834460618772),(963,7822234720708013883476),(964,77380587521269540660576461),(965,46733808001044),(966,1144045712428294318),(968,1153060606787821737),(969,454896551270359060),(970,118761014722696),(971,45633759518740),(972,572010484829143110),(973,274854729019115366590001463342),(974,144296839291692997547935750815164783443972),(975,7674633752568625479820),(977,262473514794756239832709087236),(978,572010484829167686),(980,16980361435),(981,3837386693623106936873),(982,896286151345365074),(983,53332622934081),(984,50583239802933),(985,120411020517526),(989,12953518230),(992,999903583431557270),(993,22542136033297),(994,972891882479747205),(996,67623992074260),(997,17249017982),(998,14899970267),(999,17114562779),(1000,382843355278901268),(1001,936845489248239752),(1002,46732801359908),(1003,69825297104947),(1005,896320790592208983),(1006,468429893160902701),(1007,1153045214430666912),(1008,47834460635158),(1009,29139205685253),(1010,7674624745369370738828),(1012,10067542163),(1013,1040437078246555688),(1014,292766963879641105),(1016,454910295635566633),(1018,1153045214430666945),(1019,16980336855),(1020,1153060607593250989),(1021,1040455223679320279),(1022,118761685827731),(1023,106115557138606),(1024,140754602959038),(1025,13356171399),(1026,14497276111),(1027,123709555245192),(1028,140754200305848),(1029,9445872500154570481824),(1031,9445746394417134690464),(1032,15503655087),(1033,8707854109071897624645),(1034,14429987000),(1035,12752224443),(1037,990895284665188500),(1038,140754603008222),(1039,101165137207431),(1040,8191210148874247389329),(1041,936845490254913671),(1042,140753327890608),(1044,1148541614534877334),(1045,141302345236544),(1046,468430992873930790),(1047,16711950520),(1048,123709555261576),(1049,8412688191693260423366),(1051,1040455223477338247),(1052,10805764116),(1053,572010485097603104),(1054,140754602877118),(1055,1153060605445120093),(1056,3910984495093021786156),(1057,140754602934465),(1058,140204712845505),(1059,936844940499099788),(1061,1117015317564457080),(1062,31435871794158843363450912),(1063,14430027871),(1064,936845490254913669),(1066,121501739794452),(1067,1148524020469465248),(1068,106115020226720),(1070,3837386691975785865248),(1071,1468220762757849127),(1072,69827176046639),(1076,1765480330611507246),(1077,35738154803217),(1081,17181958366),(1082,17114833118),(1084,14899929286),(1085,1148538315999994054),(1086,55531511914501),(1087,4021795574921199894572),(1088,136903694753976),(1090,110621398422651286210592814),(1091,1153045214162182304),(1092,32038895664264827462058000),(1094,3099395315889445421062),(1095,122060220833942),(1096,140204713033950),(1097,136905171460193),(1099,140204712902846),(1102,118781463224089148897263634),(1103,17114579137),(1104,138552894742660),(1106,468430992672219143),(1107,10256777037091996581897),(1109,46731995906053),(1110,486445941273698340),(1111,262473817100029646078455365636),(1115,1837514832556367876),(1117,1153039714992767040),(1118,9445602264933595545775),(1119,138553432137854),(1120,486445941273698372),(1121,9445872506202488479932),(1122,17181958319),(1124,46734747664437),(1125,2150165702038093121384051967574020),(1126,5704802357),(1127,4685909891720273322016),(1128,53330676203540),(1129,114905475432480),(1131,1153045214564942039),(1132,120960776315013),(1133,9445746397716004733073),(1135,1153060607928934576),(1136,16980222145),(1139,140754602811582),(1140,14227628085),(1141,1153027620096778400),(1142,140204712976574),(1143,8302034753247350726816),(1144,1153045214564941984),(1145,22542136016913),(1146,8302025743848535875744),(1147,123709958086810),(1148,17114833071),(1151,11140587543),(1153,544992186539229222),(1154,127005942423702),(1156,544996034964398118),(1157,17114120342),(1158,544994935452770340),(1159,35738288988177),(1160,1035953266741813289),(1161,1116968032187777040),(1162,123314344747336099095494722),(1163,454892702778163205),(1164,468430988847120391),(1165,1153060606787821713),(1166,9445746396616224669841),(1167,51682885648403),(1168,9371702663459204046949),(1171,69826371084375),(1172,30830486412040401280090116),(1175,32038674249289998237229062),(1177,436899197473169440),(1178,1008926177124515936),(1179,140754468847821),(1180,122060287959187),(1181,1153060608197394608),(1182,454892702778335252),(1183,119687567288493311217205314),(1185,136901949726870),(1187,3726656680787848798228),(1191,12752191511),(1192,262474119257666047147430658054),(1195,46732801130504),(1198,15089914069593136472110),(1199,123709958054038),(1200,1035932380249309352),(1205,2150190453584401461496005454520324),(1206,122060287959238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7407281170089 0xb74179867d0272 0x30c32b8397076e 0x1282022c347074e) (w 0xe5c1db826b0236 0x24a415a832a8273 0x8da0dcc5650b36 0x6e417a868102da)) (q (w 0x30416f834b0506 0x159c2c580e70552 0x1141d580410046 0x195c1db86750272) (w 0x30c1cb8005033a 0x35c0ed872b001a 0xb92073c04b01b6 0x4942ee80e70042))) (q (q (w 0xeac01182a9081a 0x1a2409c867d008a 0x1cac1db8041033a 0x12c06d839701ae) (w 0x36002800d0cea 0x8600683971191 0x8e2a8837d08c1 0x6aa022c55d0d19)) (q (w 0x20aa06bc37f0f82 0x49402240db8aba 0x108c210821c808b 0x1ec401082d10096) (w 0x89a073c397001a 0x13340728025055e 0xe5c07480c30b1a 0x1041a383a705a2)))) (q (q (q (w 0x3a61a382d107ca 0xedc006804b089a 0x676073872b072e 0x9bc46f81d9126d) (w 0x10e40b184790373 0x36c09288f1085e 0x36c34641638d42 0xfbc0b1823f024a)) (q (w 0x1bc206dc021033a 0x434482811508ae 0x676267853082c7 0xedc168813901d1) (w 0x702074c72b072e 0xa543c0866b041a 0x30437c8695047e 0x1c3c1ae81628273))) (q (q (w 0x18d20b1c9510d32 0xc44302811900d6 0xb7428683b30746 0x7061cb83b705e6) (w 0x8543eb81d50511 0x1e7401287d509ea 0x58c17a89150b9e 0x10406082d1120a)) (q (w 0xe5c1db813907e2 0x36c02580e90e56 0x340738021068e 0xf6c1d381c1047e) (w 0x4e41d1850d0766 0x34395802101d2 0x158c02580e701b6 0x53a003c007001a))))) (q (q (q (q (w 0x1c22006c223036a 0x180c24380c9120a 0x7742cf801902ca 0x128c0d081a30b56) (w 0x6633486b9094a 0x8604b824f0c05 0xbcc17b874d0e11 0x19a400c80c50776)) (q (w 0x14b414182670042 0x128c253839709f2 0x9c40028669094a 0x1c2200cc0070d06) (w 0x128c0af816d090e 0x19a435b8021894a 0x9c400c871b000a 0x8d200cc0070d06))) (q (q (w 0x19a439580c10042 0x8c2025c005000e 0xe2c38d852d0506 0x19a401084a3094e) (w 0x107435b871a81b7 0x39c06d86f281cf 0x1433480210e2e 0x120a025c04b000e)) (q (w 0x38400e82570c12 0x14b4141804f0d72 0x128c379838b0e36 0x2c41d687b10042) (w 0x12c11f869b0e2e 0x640028669072e 0x242a025c007094e 0x1c6c06f80db8182)))) (q (q (q (w 0x84025841d08a2 0x1405886690f62 0x660038019072e 0x14ac060890b0e35) (w 0x129c01080190e56 0x1400386690946 0x33c06486c2800b 0x1cac04483b6800f)) (q (w 0xff432e4019872e 0x22605b87e88097 0x1972073c5511239 0x10e401140e98872) (w 0x58e220865c8273 0x7063ce82e10759 0x77620a829d0a8d 0x7ce17a8423076d))) (q (q (w 0x11ea025c40b0095 0x58a10ec4b505d2 0x102412241638892 0xbcc1db425787f6) (w 0x3b43614267862a 0x9c61bf894284d7 0xb6a158c0250d7d 0x33c30c42b59006)) (q (w 0x11b41d642cf8192 0xc4610184e685eb 0x8da195c6f508a5 0xe14275433b8546) (w 0xd562a9869e8697 0x89426680250759 0xdf61f987a286cf 0xd9c1d683ab0006)))))) (q (q (q (q (q (w 0x894130814e86cf 0x41be414f8446 0xeb413f83aa86fb 0x88c1a087d484ff) (w 0x12ec0d543418162 0x134449b81628707 0x6e43bc4399903a 0x4e4478842f0cba)) (q (w 0x8da0dcc125081a 0x1abc11343a786fe 0x21cc39043a98d7e 0x6921dac415083a) (w 0xfa612583e5836a 0x3fa211c2431209 0x464479444981da 0x11b608c87c288a7))) (q (q (w 0x139223cc28f0591 0x1206137828109b2 0x120e113864d08d1 0xeb2250c8170355) (w 0x134c27444af88de 0x17d426984e289cb 0x138e200851d0cba 0xb2428ec81702b1)) (q (w 0xcac03685e48a47 0x198a036c3970756 0xcae289849d081a 0x144e331849d0ddd) (w 0x195a292c9210e0d 0x11a2294c67f093a 0x14722a0c3ab107e 0xa5416442bd857a)))) (q (q (q (w 0x191215ec123057a 0x154c13d82bd0246 0x233410b84cc857b 0x83411f85d4899b) (w 0x1e142cb85d28a8f 0x162e24e83e28ac7 0x1f5439588ff0fad 0x1420e878508de)) (q (w 0x3041d3458d8162 0xeec179874c8b1f 0x1a541c787910b1e 0x125c34c87eb0b1a) (w 0x162c32c8673072e 0xaf427d869f000a 0xd422c7c2bd07c6 0x1a8c40e84d1126e))) (q (q (w 0x14621a8c2bd0b1e 0xd4428cc699092e 0xaf427d869f000a 0x13961bc84e486a3) (w 0x16321a8c50506a1 0x125c34c849d0fd6 0x1a7c050857b000a 0xaf4339835109f6)) (q (w 0xd4628282bd07c6 0x163626884d30ca5 0x163e2bf82930571 0x30c1d682e10ada) (w 0x37c130825f018a 0xe5c05887f10236 0xe622cbc6c10e26 0x3d41f643998a7e))))) (q (q (q (q (w 0xbfe26982fe87db 0x12ec0d580f504b5 0x1de4271865d0a3e 0x3d62d982ff09f6) (w 0x1dac07a825d0fe1 0x15442cb86f681eb 0x1c0c1cc872101ea 0x3d61a884fb0ed6)) (q (w 0x96e15388f90941 0x15021ccc4991159 0x9743c944a18162 0x58e0b1887289a7) (w 0x128624c83970941 0x15f2271c2170449 0x30c363856d0afe 0x37c130825f018a))) (q (q (w 0x11dc170811b0fe2 0xd4424c8467028a 0x1c4c2a886f70162 0x134c25044778d82) (w 0x1c0c07a870d08ee 0x1a1c05884fb0d0e 0x258207ac50109f6 0x13ec3364477848e)) (q (w 0xdfc08940f581ea 0xdee1bd808e8943 0x115a269c37f0465 0x45c072454186e6) (w 0xdf41d6459780be 0x38a1b3c3670756 0x202c39b437d80b2 0x117e443825708be)))) (q (q (q (w 0xcea2cfc2150ed1 0x1cc1ac433b82de 0x12fc1748413070e 0x169e1e787fa897f) (w 0x1eaa2d5c23b1209 0x6cc09a45b98932 0x6ce1698928826b 0x12020cdc23f0335)) (q (w 0xb443d144818a7e 0x16fe169895085a3 0x15f2127c23b049d 0x24cc0e045d38932) (w 0x3141cb87af07e6 0x70620e811b01be 0x1aac3a687ad0e41 0x13ac0c883168bab))) (q (q (w 0xe1425c842705e6 0xed40b188d1076e 0x1c340e087210a7e 0x1c4c36083970baa) (w 0x13ec280870306a2 0xecc1d186f707b6 0x15440dc416389f6 0x3d607a816309f6)) (q (w 0x3d2074c42f01d1 0x208406b40f58a0a 0x50c112416386fe 0x6e602483128323) (w 0xdea0e0c0550625 0x494230437b80fe 0x1a1c05880f4876b 0x1de207ac50509f6))))))) (q (q (q (q (q (q (w 0x125c333442784de 0x91a2eac9110cca 0xd4415585dd8a0a 0x1f82300c0f50a1a) (w 0x13a417981d7009e 0x13e0b784d5092a 0x1f220b7c44d0655 0x14ac29880b1055e)) (q (w 0x1e641ae836508ae 0x16fa0ebc397083a 0x10403683f307e2 0x1e640eb83970772) (w 0xd9a036c397083a 0x249c29584f10162 0x10743cc81d708fe 0x1b20ebc005072e))) (q (q (w 0x23d2195c41d026e 0xbcc247436786ee 0x10542688397076e 0x142ea853f103a) (w 0x1414294437781ea 0x1e6409b82d300da 0x11f41cb8513083a 0x3d41a880050baa)) (q (w 0x45c48d863e85a7 0x3041a3856309a6 0x17ac3c283ab0186 0x127429c86ff0956) (w 0xe3c2a88601072e 0x149429488cd05a6 0x3d41a8800506ee 0x12ec09280d6891f)))) (q (q (q (w 0x147c02780c1082a 0x1b9c12e87e1076e 0xb8423782df044e 0x2c43c283ab05ba) (w 0xe8c0b7848f0cca 0x175423e850d072e 0xb4c1c78551089a 0xddc2928529119a)) (q (w 0x140428280f5000a 0x35e466832a809f 0x3b41d680a50201 0xd64175832f05ba) (w 0x12ec1c2841300f2 0x4043d4858c8203 0x30420a826f074e 0xbcc18287e1076e))) (q (q (w 0xe5c3a685b30922 0x1f82080c04f02da 0x1d34060816f85e6 0xe3c3c8816d074e) (w 0x1c42169c551009e 0x96a195c707092e 0xeac1f7811f0902 0x10541dc80c10162)) (q (w 0x47e1cb853f10e6 0x96e33f84970d01 0x40412d811f0655 0x1bc2080c0f5000a) (w 0x9d4270411f8eb6 0xb8437387e1076e 0x1e141d582dd068e 0x14341cb83a30162))))) (q (q (q (q (w 0x35c3798377919a 0xbcc24940d788fa 0xe5c33e848f8f32 0x123c37744e182da) (w 0xe5c0b684e101ae 0x3d41a88101009e 0x4a407340d785a6 0x1c2403686f081cf)) (q (w 0x35c12d88cd092e 0x3d41a88101000a 0x1bfc0eb86ee80db 0x96c03688cd0dfa) (w 0xd44080800501ae 0x1c241bb406d81ea 0x35c12d8101092e 0x1b422680f5000a))) (q (q (w 0x23c420a87d683af 0xd041d48115055e 0xfbc06280c30ac6 0x1e141d585eb068e) (w 0xe5c0eb86ff0a72 0x96c466804f02ea 0xd44080800501ae 0x1404036855101ea)) (q (w 0x1b623f83b6809f 0x1614027c505009d 0x3d612f813481af 0x18c2080c1450905) (w 0x5360438227029a 0x14a0b3c03702cd 0x942029c171060a 0x13a20ebc415083a)))) (q (q (q (w 0x16c4108866b09aa 0x926108824884a3 0x163a157c7150db9 0xabc2b6841d03b6) (w 0xb4e02786a50daa 0xd0615d817d044d 0x174061850305a5 0x12ac07280df05ae)) (q (w 0xe4c48d84d286a3 0x114c06f86330182 0x140c32f435186a2 0xaac123835106ef) (w 0xd4606b850d009e 0x192a0ebc1d708a9 0x10741b8817b04a2 0x114c22a8459082a))) (q (q (w 0x4041f141d783ae 0xf8e339858b0753 0x23b4325839304a1 0x94431c4459852a) (w 0x115c1b8804f0a06 0xf8c2298459083a 0x35c1a881d707de 0xea20ebc04f06ee)) (q (w 0x1a44339858b0822 0x18e2128c11b009e 0x140c124c2950492 0x46408a8251009e) (w 0x35c0eb804f06ee 0x1a4416b82d283af 0x39402e84ab0cf2 0x94602780df0186)))))) (q (q (q (q (q (w 0x9421a8c25f0afd 0x13c1bb42518a06 0x9460eb855304a2 0x13c1d4c5030d21) (w 0xd940d943e38236 0x75c2a983e288b3 0x79c2cc41d784a2 0xe2c19186dd04a3)) (q (w 0x1b3c348856d0682 0x17428186a50daa 0x39406280c3009e 0x120e25d88c287c7) (w 0x120c12e8771056d 0x197c32c866309a6 0x91c060804f07c6 0x97c2c743e38a1a))) (q (q (w 0x1ab416b83410ada 0x17142a8857b0de6 0x39406280c300ba 0x1544331434187c6) (w 0x35c0eb83e30682 0x4a42fd845e8683 0xf54072805f0c66 0xd0433c86570cfa)) (q (w 0xd0606f81d7009e 0x12b41f1c49d08d1 0xa04280851f0da2 0x140c36784d3081a) (w 0x1b3a22fc50d048e 0x117c28184838aa2 0x35c060804f03ae 0x23a255c04f0eca)))) (q (q (q (w 0x184446d806f0212 0x117c06780c9081a 0x75c36786390722 0x17c02a8341022a) (w 0x35c02784ab01c2 0xd06408826e8213 0x120a084c5030211 0x42422fc503009e)) (q (w 0x426027876503ae 0x3c4082801f011d 0x13c0848376803f 0x10e403f8112820b) (w 0xfec20480748213 0x10e628086d086ef 0x19e41a684ad07c6 0x13c367804f0cbe))) (q (q (w 0x35c0eb81050a06 0x2d4143831e820b 0x13bc1ce872d0446 0x123c0ed834309ee) (w 0x4d423a40b5883a 0x123c16a80b483af 0x125205ac41d026e 0x14ac14184c50fb6)) (q (w 0x107424784ef0e5a 0x37c06d86dc85ab 0x1b3c348811b016a 0x5b402785030ece) (w 0x10bc47840b5820a 0xb6c3a640db80ea 0x95425c80da863f 0x95609283770aa2))))) (q (q (q (q (w 0x140c248874d06da 0x4140b6804f016a 0x1bc092801e816b 0x89c0a58630803f) (w 0x37c060890486db 0x154c0cd8115047e 0x1a9a05ac105016a 0x5b416a410583d2)) (q (w 0x120e10a822286ef 0xbee13082fb044d 0x13c092813904a9 0x36c1a0877884ab) (w 0x49412a82470272 0x13c28186cf081a 0x6ac1bf881681b7 0x2044137851f0976))) (q (q (w 0x11541f78377048e 0x107428186910236 0xc7a06dc04f01b6 0x140c36742558192) (w 0x36a1a0c04f063f 0xe40d940db88be 0xef43ab83650367 0x107405380ad01b2)) (q (w 0x134c0d682d286cb 0xd9407180c1018a 0x140c348865f0236 0x13c06d8377048e) (w 0x2d405380ad08fa 0xd5c17f807481b7 0x2c07e810307d6 0x9ec2068131069a)))) (q (q (q (w 0x1e6401884588017 0x11d427684f30a56 0x12b439f8145093a 0x922169c41d009e) (w 0xfbc22a81150232 0x151c32f82d30c9e 0x9ec00586cf083a 0x29423e804f0a06)) (q (w 0x36c05a80a7015a 0x36c2a9804f0b0a 0x2d6062837c8017 0x13ec027800b0ecd) (w 0xadc142857e8017 0x12043bc40db8576 0xeec20d81b28493 0x140c15741b38772))) (q (q (w 0xee2005c00b009e 0x23a157c421073a 0xbc4113408f80f6 0x2232169c1450c5e) (w 0x239a178c227042e 0x10bc3e64365853a 0xee60ff81aa86fb 0x18ba1ddc1670301)) (q (w 0xbc60a2818b05e2 0x115a22cc05d0fc5 0x4dc38d445f919e 0x117e20e845e826f) (w 0x1c2223ac52f0441 0x15c2240c71b11da 0x21aa247c0ad014e 0x1f8c2b644918fba)))))))) (q (q (q (q (q (q (q (w 0x12ee0bd869a8957 0xe74493847f0f31 0x1a6424b869688ff 0xe74036892689c3) (w 0x11541a185d880db 0xde41c2801089df 0x31417b83bc86f3 0xe7e1cf891e85ef)) (q (w 0x2102028c12f00a1 0x153c1aa43bd8fba 0x13c610d800a86ab 0x144e14b854b0c4d) (w 0x1c6c15384810e2d 0xf3c06988288903 0x14be06986e48a4b 0x8d229cc5010e2d))) (q (q (w 0x14bc29c86ff0352 0x1c5a0d4c4810946 0x151e389852f89f6 0x2b444e41a98352) (w 0x26415485650bd2 0x68c253846d08a6 0x26635c84a50652 0x115c20a817b0bb9)) (q (w 0x5940ba809906ea 0x17942f085a30bee 0x121c02182f90bbe 0xc840d08325090a) (w 0x14bc38b84a50946 0x2660d484810e36 0x5ee24b85010dfd 0x14bc38987170132)))) (q (q (q (w 0x111c25d40998902 0x1c6c38b80990236 0xf3c37940998dca 0xc8624d84848353) (w 0x34c37981a91051 0x26638d86e50132 0x1b520d4c11d0fd9 0x34c39e43758a06)) (q (w 0xf2e06983ca88db 0x109414485cf0c25 0xca40d081a3064a 0x5d412382328347) (w 0x20c2192c2ab0a1a 0x1c2424582f3079e 0x8dc0c6815f02da 0x68c19286690466))) (q (q (w 0x34c29681370506 0x129425184a70a0a 0x1b9404c844d0a42 0x13ec389418d8e2e) (w 0x8ca0c6c717031a 0x129c296828301a6 0x14e401d41a38946 0x1b940d1823b0cd2)) (q (w 0x19ac2d843258de6 0x91c093811300fa 0x114c32187170346 0x14b4141850d0cd2) (w 0x1b5405884a3094e 0x4dc0698415111e 0x1c2209bc6830a42 0x8dc0b6802102f6))))) (q (q (q (q (w 0x129c29682830e2e 0xc9409b80d30946 0x1b9404c818d0de6 0x26612087ba8043) (w 0x151a09bc7970755 0x90444040218042 0x6362ab86f882f7 0x1d120d1c2090355)) (q (w 0xfec2ad432587f6 0x120601a80e48653 0xc9213cc2790ff1 0x122e2158555079e) (w 0x129633c804f0cf5 0x210a06bc0d70dd1 0xf8c33044a7885a 0x13c370819b0162))) (q (q (w 0x35c28284a5095a 0x4c4281850109f6 0x12ee2aa848b069a 0x175432f80a508d1) (w 0xfac005819b01fa 0x12ec19486cd0da2 0x12b4252850101ae 0x9ec1a681310a06)) (q (w 0xfec282848b09f6 0x12b41a640d78aaa 0x12943698145121a 0x140c1d985050016) (w 0x155420287de8017 0x1b64120810c8653 0xca432f86d10016 0x4ac28085550336)))) (q (q (q (w 0x51424e81828017 0x17c24e85ec821b 0x1b4432f81450c72 0x16143b386cd01a6) (w 0x4ce099800b0a06 0xd5c03a84310045 0x9ec1a681310206 0x12742aa8101014a)) (q (w 0x19e436c840d0da2 0x90428186cd0cbe 0x35c00585050266 0x406218868e8017) (w 0x2e14885010015 0x19ea099c49f0a59 0x66e02780b10a0a 0x19841f184b30dc1))) (q (q (w 0x12b4282867b0522 0x2c027834d0336 0x66c27d86e88337 0x203a005c00b009e) (w 0xdbc19b419b879e 0x202c0cd82918022 0xf3c06b85550262 0xf3c148400b8016)) (q (w 0x16d4027807481af 0xc9621583248523 0x66e0cd88390e79 0xb62194c3ff0f9d) (w 0x22ba1a6c0d5019a 0x21f406f80e5006a 0xdc01c848886af 0x17ca1f1c58901c6)))))) (q (q (q (q (q (w 0x45c3f643eb83d2 0x10ae28184a4880b 0xeaa218c40b11dd 0x1296055848b8736) (w 0x12ee243885f0909 0x382297c0d31215 0x34c0b14539806e 0x2a4057856c8a8f)) (q (w 0x156e05385648aab 0x75623381d51099 0x1da22b1c063011d 0x4ac443456583aa) (w 0x103c1ff80108aff 0x101c1ea845c8b17 0x6c40d7822688bb 0x6c625e834a835f))) (q (q (w 0xd2e1b782fd0021 0xb221b7c4510fad 0x111c44f42c984d2 0x9dc26a863688a3) (w 0xe140f0427784d2 0x163607780fa83c3 0x163e0698123021d 0x166634482df0ec9)) (q (w 0x1f322d8c7f70855 0x14a22d9c457082a 0x96c21583010e9a 0x91212dc7630d0e) (w 0x16c412245298fee 0x17ec1e783248b63 0x96a192c42b0cfa 0x1dc1ac425b8a02)))) (q (q (q (w 0x1f7415d45b585d6 0xfc40ed85ef03de 0x111c22a84570d16 0x12240e98081082a) (w 0x19f408e829910ba 0x96c3418675005e 0x1a0423382fd05e6 0x18cc280867f0602)) (q (w 0x19cc2818679067e 0x5c07680cb11c2 0xe1425c84130b6a 0x10ac18187f70696) (w 0x16f42f788688103 0x2302065c45507e2 0x106443f856705c2 0x1054448868b1076))) (q (q (w 0x75426284910196 0x19f41f1829910ba 0x25c0408115024a 0x19e433985b5002e) (w 0x12e428188e10826 0x1fdc1a5833f070a 0xbcc12d86830cea 0xc0434084670606)) (q (w 0x19fc3b186870856 0x116a040c6330a02 0x17ec1c783cf04ae 0xf12065c42b0cfa) (w 0x844274411d81a6 0x131404083930aa6 0xbcc280867f0532 0x10ac180868104b6))))) (q (q (q (q (w 0x47608e842a83a7 0x8240d5829f0391 0xe4c274825783fe 0x119c244815f0102) (w 0x140433f8299098a 0xc04340825b05e6 0x17cc2d9445b8856 0xf7433c82df0236)) (q (w 0x474460834b079a 0x19d425684b90a36 0x131c04080830d06 0x1a2c0e9867308b6) (w 0x32c14c84c51122 0xbcc280867f05fa 0x10ac180868104b6 0x2041c9825709ce))) (q (q (w 0x1314233848902be 0xbcc280867f0532 0x10ac180868104b6 0x83c35e81928107) (w 0x57c416411d80d6 0xc6416e8467023a 0x140433f825b00d6 0xe4c180868105e6)) (q (w 0x10ac04183bf0102 0x7fc0b98256823b 0x20421583010606 0xf7426741d3823a) (w 0x23041a581410b32 0x139c25684b9121a 0x1a2c19081db098a 0x116c2a9853f0ce6)))) (q (q (q (w 0xbcc12d867503a6 0x10ac180868108ce 0x140433f87630d0e 0x20c20a80810726) (w 0x32a040c11d0cae 0x10ac33e832d086a 0x404206867c8107 0x17ec1928083048a)) (q (w 0x20e215867d079e 0x100428f83ed0705 0x78c1378779048a 0x1a2c29f88971122) (w 0x32e215868b088e 0x13ac49b81d9084d 0x11da080c4b9070a 0xef40d4411d863a))) (q (q (w 0x13b408e81ff0c66 0x14c42958283050e 0x195c155867f0d06 0x140412d842b03b6) (w 0x16da08ec7630106 0xa1c26585c10ee6 0x74e3ee884104ca 0x1a020ecc6510105)) (q (w 0x7640e98467063a 0x19d40f284df023a 0x76c19f867f0d06 0x20c215850104b6) (w 0x1cc4098472823b 0x6a40ec8633026a 0x14ac14384ed077a 0x1a0c27384c50a62))))))) (q (q (q (q (q (q (w 0x12e41c2833f0cfe 0x96c20981db0cae 0x47608e80830a02 0x6d419884670775) (w 0xa141438293077a 0x74e2d081f10952 0x4842b1854301fd 0x9740e9863300e6)) (q (w 0x9bc22441d38d06 0x4842b18847002e 0x74c0d4863300e6 0xe1433f84130b6a) (w 0x140412d80830972 0x195c080811d0bfa 0x20c19f86830cea 0x213c21540178196))) (q (q (w 0x22143ee41018102 0x7ba08ec2650332 0x188408e82bb03d2 0x16dc2de85f30b82) (w 0x1f4a08ec45703b6 0x18cc107806b00e6 0x20ec22b811d06e6 0xcfc34186750236)) (q (w 0x19e400b8101070a 0x140433f825b0a06 0x5e2d880cb0106 0x14a400b88e10ce5) (w 0x20443c40178856 0x5c21584450856 0x135c2218890802f 0x20e09085468103)))) (q (q (q (w 0x68a00bc0170d11 0x32e03785f9108e 0x242080c2690585 0xd34214409180f6) (w 0x2b42ad411d85da 0x68e1c385628333 0x6a61b3842f0599 0x74e36285030d49)) (q (w 0xd620ecc0d30851 0x3bc088402d805a 0x7fe2a5836483c7 0x422122c4350795) (w 0x103435d41098252 0x96e14a858e84af 0x138a0b1c12102c5 0x6841f542fd814e))) (q (q (w 0x125c1f141a183de 0x1c3c24b870483df 0x3040aa83a68607 0x5b43c287e105ba) (w 0x1424193874d05e6 0xb410e4319809e 0xdf4166402d896a 0xeac16e83ef005a)) (q (w 0xe3c1cb83270f0a 0x13c284831905fe 0xff421783b485ff 0x4543a184608633) (w 0x126c32c431d8572 0x11ec16e831d0d32 0x20940f282030376 0xc420ddc2a1096e))))) (q (q (q (q (w 0xa8c1bf84db096e 0x1a417783128623 0x33c06483090c32 0x4940788311021e) (w 0x1c3c24d866f085e 0xe3c002804f0766 0x6ea184c33505fe 0x129c21685370506)) (q (w 0x141cb83090a92 0x7ea0ddc2ff071e 0x135c16682e902aa 0xa8411843098a66) (w 0x5540c781890623 0xb34174821d03c2 0x5562a48309086e 0xc9a036c42100d9))) (q (q (w 0x7cc13f41898a12 0x554391806d0312 0x1c5c0dd8397089a 0x1c3c24d866f0d8a) (w 0x1b6027800505fe 0x1e1407082dd0381 0xc0a0aac7e105e6 0x626002804f00da)) (q (w 0x63e382849d0cdd 0x11e20ddc353037d 0x13ac25e813104ee 0x7060e288ea837f) (w 0x13c0e081bf0985 0x6241c784eb00da 0x63c2ae820d0246 0x706036804f000a)))) (q (q (q (w 0x1b4002804f031d 0xaa41708784831f 0x1f5a0e2c0c504ea 0xfd43ea829307be) (w 0x15b43048689035a 0x3140e285ab074e 0x11bc16f80c10186 0x1e140aa83ab05c2)) (q (w 0x5b43628717072e 0x9520aac04f000a 0x1d3412785ab060a 0x11343508155064e) (w 0x7040c4838f009e 0x1b40278705031e 0x1c8c380818880db 0x1bc2036c06d009e))) (q (q (w 0x1b420aac6ef0b72 0x63e3708189809e 0xd620e0c5571239 0x68a03cc079097a) (w 0x90434641a380e6 0x7861ca879e838b 0x13c0f9c5030da5 0x93e21a82568483)) (q (w 0x1c2a120c2410dc5 0x1fdc20683890046 0x154420684610482 0x8e1208125086a) (w 0x90c226818d1011 0x5bc015418d8cde 0x30406982cf0dd6 0xf6427e86db071e)))))) (q (q (q (q (q (w 0x1a842cb818c82df 0xf6427f832702f6 0x7020bdc4fd0db6 0x5ec324812910aa) (w 0x5bc1e886eb072e 0x13f436d84ff064e 0x30404c416f87b2 0x5ee20388d88133)) (q (w 0x23da0c6c4310695 0x46432441c181e2 0xc9c08d844a84ab 0x1be427f84fd0db6) (w 0x1c3a12bc24302de 0x10743628423033a 0x6760b786f90e46 0x9fe0b7806d0e3d))) (q (q (w 0x1be420e87170031 0x24fc133401984fe 0x15400e83f30ace 0x3941d580c3018a) (w 0x1c5c3c282dd01be 0xe8c1ed83970d8a 0x99e13f86f90766 0x1041ae83f11195)) (q (w 0xd0c22b872b08aa 0xe5c3628717076e 0xaa6057827f0df2 0x9d42e881b301c5) (w 0x106c20b8259072e 0x99c05780a90552 0x1be41cb86c50e2e 0x110416640a984fe)))) (q (q (q (w 0x9a426c8253069e 0xa742f8821103fe 0x46c35081190c92 0x28413f86f90152) (w 0x1be4054811b0a42 0xe4c18741b384fe 0x1e1416e87a505e6 0x19241d983a307b6)) (q (w 0x9fc37c80a90232 0x660d987230032 0x2a613f845f0df1 0x71204cc0990e55) (w 0x1a840d9c1230ab2 0x1d8c00c41c58032 0x966268889284a7 0x14da133c2a70a69))) (q (q (w 0x6e40b942758882 0xeb416e823703be 0x136413a82cd070a 0xa9c473825904ce) (w 0x2a41a241b98a8a 0x6e4391845508b2 0xc9c08d80df0182 0x1be41cb86c50e2e)) (q (w 0x714129821b04fe 0xd620e2c0190cde 0x6f41d582eb07de 0xe140d884bd059e) (w 0xc9c47382cd0372 0x1f2c15381fb04ea 0x71420a841d0e46 0x6413f86f9072e))))) (q (q (q (q (w 0x620dcc2530436 0x97c0ce41bd83ba 0x6b42f38293056e 0x3041f982710152) (w 0x107449980df08aa 0x1c5c08d82570e46 0x6413f86f90d8a 0x1a82054c0b10372)) (q (w 0x26600c80a90132 0x26420e81bd0e45 0x2a4350827f0df2 0xee200cc0190ec6) (w 0x15743fa40998412 0x67603887e48153 0x11720dcc3cf0785 0xf540bd41bd824a))) (q (q (w 0x8441c9882282f7 0x6f621d81bc838b 0x1b8a0c6c3cf0319 0x3bc0ac41dd91da) (w 0x44407c884683bf 0x1e2207cc07d0242 0x140c0c441118aa2 0xe3425c83588313)) (q (w 0x2600486c084a7 0x1b6a08ec11d0629 0x6212bc6eb0032 0x6bc4444019809e) (w 0x99e15f827684b3 0x7020bfc21f02fd 0x3cc3b741c1885e 0x100c3af40f3887a)))) (q (q (q (w 0x9de1af835684e3 0x40a015c3010055 0x243405286d304ce 0x197c368814508d2) (w 0x198423486e084ff 0x157413f806d0162 0x77c07f427f8262 0x9fc2ea8267037e)) (q (w 0x1dc2da802d095a 0x157411f81310816 0x2c3ba82eb071e 0x5a016c0450436) (w 0x2a2016c02d0136 0xb601680458806 0xfe41d88027100d 0x15fc17683d50022))) (q (q (w 0x15a2013c55d07aa 0x9c12b40778162 0x9e0058775005a 0x5da016c00b04ad) (w 0x4c00a82d905b6 0x1574443409b87aa 0x11c117413187aa 0x4ac09840478092)) (q (w 0x2a204dc02d0136 0x9c016809b07f2 0xd3416d830e804f 0x9a04dc0d5019a) (w 0xf5413840278eea 0x1b8c03686d28153 0x1dd4022802c819b 0x172c1444027804e))))))))) (q (q (q (q (q (q (q (q (w 0x564134881a805b 0x84a022c12303fa 0x48c42c412b83fa 0x5de00b820d0263) (w 0x4ae14a812b0261 0x5a0dfc509002d 0x1474098412b8256 0x4ac40887ff052a)) (q (w 0x4ae00b823902ee 0x1b7a098c34b0791 0x62437041778682 0x77e1a4888c8313) (w 0x1cc2016c5a50059 0xc8c06d41fd84be 0x84e2b680db84a2 0xf1a11cc3d304ad))) (q (q (w 0x5bc37c422d845a 0xee01d801682df 0x95a133c4fb02dd 0x1954138c4fb09fa) (w 0x99c29d822c84ff 0x9c413f85110e9e 0x10042098074845b 0x9fe05d878684e3)) (q (w 0x95c3a9802b0135 0x13f4287889309ba 0x26e116854f04ce 0x8b603380630c3d) (w 0xa26348804f0d25 0x8e2136c26d002d 0x10d4370423987ae 0xafe28280168553)))) (q (q (q (w 0xb2a139c273002d 0xaf433742cb8ef2 0x13cc17a87d4859b 0x5a167c0b109ea) (w 0xe2408840bf817e 0x7ee22381fa8223 0x88a175c0190cc1 0xaec0e682fb0b3e)) (q (w 0xdd438b42ed856e 0x9e62a9827885eb 0x1de4039884704dd 0x154409c831900ea) (w 0x1d62068129072a 0x5a094c27d002d 0x1c9c00b415382a6 0x8f611e801684fb))) (q (q (w 0x5a115c22b002d 0x2ec00b42ff8e76 0x2de05b80168177 0x5a182c50b002d) (w 0x55c00b42298452 0x8ee11d801682af 0x56a123c21b048d 0xa400b415b8436)) (q (w 0x28e05180168053 0x5a0f6c1ed002d 0x9fc00b40898112 0xb843c58916802f) (w 0x7400d87d08437 0x2cc1588226803b 0x33c064862484ff 0x64605681908563))))) (q (q (q (q (w 0x14ca170c3cd0e65 0x2c1d44309887a 0x1baa18ac341061f 0xc7636d86f9048a) (w 0xc7618e830f063d 0x1a84190c0270df1 0xc5618e8315064b 0x34c12b843512bd)) (q (w 0xc761d182570df2 0x257a193c315057a 0x1a54196c43501a6 0xe8c18e83270512) (w 0x187218ac287062a 0xc7625882630b92 0x1b82193c54b1179 0x48c16443318a02))) (q (q (w 0x205a14ec54b053a 0xa5c14e815904d2 0x566349854b118a 0x89214ec1770df1) (w 0x11720bcc17912d6 0x140c33742c9871e 0x10e021892e866b 0x235a1a2c25f0905)) (q (w 0x40a1a6c551086a 0x127a1a7c06f0176 0x235a0e5c8610396 0xe8425d43538aa2) (w 0xd7e15f866e86bb 0x199433482770162 0xb3432c811b0276 0x1a9a1b2c3350cbe)))) (q (q (q (w 0x6862f382930342 0x14c403085790525 0xd40d0836106e6 0x1c9407280870436) (w 0x113c0ed835f0162 0x4ec332865b0cd2 0xfcc32c811b1076 0x25720d0c3350cbe)) (q (w 0xd40308293020a 0x394043821b05da 0x46c41d80b10e4a 0x106448a8577057e) (w 0x68422b841f0bfa 0x19a41b283f30cde 0x46c09d86650cb6 0xcd432f82cd0cb2))) (q (q (w 0x14fc13782ca8277 0x19bc3fb88f90102 0xd3209dc13b0ce2 0x6344b641a1881a) (w 0x10d4092802f07fa 0x198a165c3cf03b7 0x86a09dc13b065a 0x4ec17540b38166)) (q (w 0x1dda09dc3350cbe 0x140c36e421b8812 0xb363ba86ed009e 0x22da03ac0750c71) (w 0x116410942eb8ae2 0x70e1c981c28427 0xbb636e804f0dd9 0x13e31c804f0c75)))))) (q (q (q (q (q (w 0x18219ac9190425 0x1bb2030c0c70006 0x65c09d434d82b2 0x836106813a832f) (w 0x1f72146c24b0519 0xf940d2822509ea 0xa140f585ae86bf 0x9444ae82b70576)) (q (w 0x43c03d826a86c3 0x27436f410f8226 0x1524400409d8236 0x1b431c4113854e) (w 0x5a135c63b0c8e 0xd9606782b100da 0xdce00b806d0c49 0x1844067881f011d))) (q (q (w 0x9f4094807105fe 0xa400f80fa85ff 0x211c136401f80de 0x18440378029803e) (w 0x8cc06780c9002e 0x8ca07dc2ff06fe 0x9f4037837f0052 0x12404740298176)) (q (w 0x1c404486250093 0xac4119823506fe 0xe5407d806d0052 0x45c286811504d6) (w 0xad40dc4029860a 0x28c119837f04fa 0xa601480d3086a 0x81207dc11b0c79)))) (q (q (q (w 0x1c408d862d0412 0x28c119837f04fa 0x45c07d811501a6 0x46c14e41b98052) (w 0x1bda014c0290372 0x6e6014811b0ec6 0x81603e806f03c1 0x816102882f000d)) (q (w 0x1a00fc0bb003d 0x814136801f0ec6 0x7e08a80290372 0x81608b882f0c8d) (w 0x7e0dc8029003e 0x8160dc80290409 0x11c0748073011d 0x1ec0ce837f02c6))) (q (q (w 0x2243614047872a 0x11c119837f04fa 0x6e400f82050ec6 0xd3a00fc1150052) (w 0xa608781630252 0x9b41a780490d85 0xa40748073108e 0xe5411b81090096)) (q (w 0x41c02580fe8053 0x1c4104819d05c6 0xe54151837f04da 0xd3c0038028808f) (w 0x1cc0744029808e 0x9b407c807d03c2 0x78c0654049872a 0x3a4084807f000e))))) (q (q (q (q (w 0x1e1ca840b0096 0x12e07680b701f9 0x11c02480070052 0x1ec08540078c8e) (w 0x3f405f837306ca 0x242014c04b069e 0x11e05f837301ee 0x12606781090025)) (q (w 0x189403683050c21 0x11c08180730092 0xa407880ef0132 0xa6025834f072a) (w 0x824081804701fd 0x12c014837f00e2 0x95a014c395069e 0xafc1148029080e))) (q (q (w 0x7c11e8117000e 0x9aa003c32d022a 0x7c11e8007060a 0x46c2dd832d022e) (w 0x7e2a8821a800f 0x4ea014c41104e1 0x140c30c404786ee 0x4c420a848c8093)) (q (w 0x37c07280c100aa 0xb6c15e86150236 0xa4430880b105b2 0xcbc30c83390092) (w 0x35c316404b8666 0x186402482910096 0x12619c832f0666 0xbd2025c01903a5)))) (q (q (q (w 0x2fc00b407d8032 0x22608b80fa802f 0x68a047c1270389 0xa6c19340918242) (w 0x32e14081c68133 0x72a074c4a30f35 0x6dc18e40ef839e 0x3e6091852281ef)) (q (w 0x7ba00ec0af0039 0x80409d40af88ce 0x3f6101813a81f7 0x4ea081c1530275) (w 0x82c09d410783ea 0x43e121813a8213 0x4ea094c23f0275 0x7e409d4131841e))) (q (q (w 0x58e0fb813a82a7 0x4ea035c06b0275 0x55c09d406580ca 0x68e11d813a82af) (w 0x4ea0b4c1690275 0x1a409d416d82da 0x5ae0b5813a80d3 0x4ea0cac1950275)) (q (w 0x5d40b9413b8326 0x56e0ba815a82e7 0xafa0bac175048d 0x3e2024c6190092) (w 0x5b424940f9851e 0x3ae03580ea8327 0x8bc161816904d1 0x6de09480d3052a))))))) (q (q (q (q (q (q (w 0x88417884f70061 0x6e605a82128063 0x8920e2c9090e09 0x6e05680e10036) (w 0x133209dc16d0275 0xd1c17241c789ee 0x1220e7c3ad0397 0xdc4ab41d38172)) (q (w 0x21742b240378b12 0x46c13b83f307e2 0x4240db41e188ce 0x1554245856c8213) (w 0xf2418583c4836f 0xba417780d11096 0x13ec35040d188f6 0x131c14c41b38366))) (q (q (w 0x65e07e819683c7 0x54e07e81530355 0x9020f7c53f0491 0xbaa0fac3b309e2) (w 0x3820fbc49d0b02 0x236201cc0390082 0xffc07940418b16 0x3ce170804110f6)) (q (w 0x21d20a9c15309cd 0xc0408e41f9888e 0x8061748794823b 0x15f2101c16d0329) (w 0x1040244205893a 0x82e20e82f68413 0x5ca08fc507023d 0x81c18882c1009a)))) (q (q (q (w 0xa5c1628099041a 0xc240ae8536809b 0x24d204cc177087a 0x5dc040809903de) (w 0x4a402640818df2 0x2661bc87c4809b 0x95a0aec5070e09 0x8c20b9c3a308a2)) (q (w 0x141c181420782d2 0xfbc256864e841f 0xf2210dc3af08e6 0x46406f80c1087e) (w 0x86c16e80eb0c96 0x35a075c0b1059e 0x1a4206bc40907f6 0x1c9436d421b8016))) (q (q (w 0x5400980488443 0x10cc29b40118022 0x5ac06a82348027 0x68c3a040158346) (w 0x8a61f085d681ab 0x20637c853f0101 0x42011c0230e1d 0x1fc008422f84ea)) (q (w 0x8ee306814e846f 0xfcc0fc870f03c2 0x85c1cd848b075a 0xbec00e80350b06) (w 0x2c40fe872501ca 0x23341d980210236 0x148405088ba83c3 0x78604081e1047b))))) (q (q (q (q (w 0xeb41f980250475 0x1f541cd823b8756 0xd400e81c70b06 0x1b1424b80e501be) (w 0x111c15388970e1e 0x14641d9811b0162 0xa9c44b86f8847f 0x7860f0823f088e)) (q (w 0x782017c38f005d 0x7e436d41e18a4a 0x18a41ae41e183c2 0x2174191895d0bc6) (w 0x53211fc46703aa 0x1404370823f03aa 0x1c940728257006a 0x1b8c372811b0162))) (q (q (w 0x233429080050dbe 0x1b842808256829b 0x91e24b80190487 0x91c120c2410e1d) (w 0x95a0a6c1e1029a 0x7840a682478716 0x5341448256829b 0x239c117414d83c2)) (q (w 0x1b6c153853f03de 0xc64008414d829a 0x2bc17c853c83c3 0x53406a422f88ce) (w 0x65e081819681ab 0x53406a82bf04ad 0xc5c1fe818c81ab 0xe440358051025e)))) (q (q (q (w 0x253c06f4051879e 0x6360d88010829b 0x4a4026820704d1 0x13606a854b052e) (w 0x8ea06ac4410021 0x5b42b941b1895e 0xada026c04d0493 0x24e2135c2b906a2)) (q (w 0x18c0248879061a 0xfcc172427180ce 0x85c13ac3ad127a 0xc055839b094a) (w 0x9de17283ac8157 0xe920eec1dd04ad 0x253a140c1dd0a02 0x20408d872502ea))) (q (q (w 0x13415582830a1a 0x164c2e182648513 0x57c0c081b502a2 0x92c28082570a5e) (w 0x46c328846b1156 0x54602680190076 0xec0a8849b0501 0xa0c02682890b76)) (q (w 0x8f40ac41518032 0x21140b941b58032 0x5440ac80a11176 0x1bba0a8c5210032) (w 0x59a0b9c49d037e 0x5142be818703a2 0xda4228869882cf 0x640ac41d18936)))))) (q (q (q (q (q (w 0x4e2a48012847b 0x5442a482831001 0x9962a4862682a3 0x332140c0270d41) (w 0x13424d801304ca 0x5443538080819b 0x1484050883c84cb 0x6d2148c2650513)) (q (w 0xa9c14841b5852a 0x56435386de8523 0xa4600281510522 0x5640dac1b50511) (w 0x14941484289800a 0xa5c04e82b8852f 0xa442a4800502a2 0x140098158813b))) (q (q (w 0x4e1538291013a 0x27611e81d10099 0x3320a8c01304ca 0x4e0a88013054e) (w 0x8429081fd0b99 0x392066c1eb03ce 0x2ac0588221114e 0x46c135856f0bb6)) (q (w 0x8404080cd03f2 0x2060268013000a 0x674428807b0091 0xe4c05181210106) (w 0x148415f8649117e 0x20400981f103ca 0x75a03dc1b5009a 0x18bc27a821505be)))) (q (q (q (w 0x8fa040c1450316 0xafc0f380810566 0x148412b8501031e 0x13400281590026) (w 0x8403d86e30dbe 0x14fc49d407b800a 0x7c432083930e1e 0x1ec24d8911013a)) (q (w 0x1ee00981e5009a 0x70c065408186d2 0x77412b863b0542 0x79402681f10102) (w 0x1ec268847d0026 0x90a009c289000a 0x64026849d06d2 0x1494009c01300f6))) (q (q (w 0x1b6a009c013048e 0x35203dc01310ea 0x1b6c29f88e703de 0x4e03d82a70026) (w 0x56a018c1450061 0xd6c008407b8b6a 0x1dbc3be834a8103 0xb841e6804101e6)) (q (w 0x111c00983cd0782 0x25411b80928083 0x24e09880838242 0x20c04ec3810021) (w 0x1cc204ac131012a 0xa340d240ab88e2 0x67422284a08197 0x484069838100fe))))) (q (q (q (q (w 0x3361b0891480ff 0x35611183e90449 0x252012c02505a1 0x21c01240958242) (w 0x191a012c6bf044e 0x92079c9130106 0xfc448a876912ba 0x1b04389802587e6)) (q (w 0x25c02441318162 0x7242b780c702d6 0x3943928293006a 0x197425c85b505f6) (w 0x1fdc2fa813106b6 0xecc1418285050e 0x2c40fc87210e26 0x25e1f784fb0236))) (q (q (w 0x139a012c3450049 0x12e415c81e50c16 0x46c3fb85f50cba 0x7e4390841f06b6) (w 0x25c3608713004a 0x3ca012c4fb0162 0x1a9c2fa81e503d2 0x13ec04b80250fee)) (q (w 0x244c0498646804b 0x942c240938bea 0x63204bc71f004b 0x1ccc0fd87cf01fa) (w 0xfbc1e987cb0e46 0x12f43c6815281e7 0xa8c14f837f070a 0xdac3d982330022)))) (q (q (q (w 0x26c08780d3078e 0x25c079852107a6 0x1e403d4025804a 0x1ee281871e80f3) (w 0x16d407f80ed0091 0x197425c80730122 0x2461c987f70242 0x25e058811b11e5)) (q (w 0x191c12e807f0121 0x2c40a28097044e 0xba403c821c8123 0x19741ad80cc80f3) (w 0x24438184b300f2 0x1fdc2fa811b07de 0x1c4c36081f90e42 0x9438f807b0db2))) (q (q (w 0x24616e87d080f3 0x1c3a040c4bf0101 0x25e03c809b09f6 0x22ac07281790ba5) (w 0x79c09a84688137 0x89c130825f0136 0x26e24c81450236 0x33627e84fb0db5)) (q (w 0x80400840f380f2 0x394324805500fe 0x8e406987b308a6 0x13ec08d87050162) (w 0x4c63c5893c821f 0x1b1438b80b10135 0x3cc1f9810f09f6 0x960128079012e)))))))) (q (q (q (q (q (q (q (w 0x494017407984ce 0x1e401286f707de 0x23203cc1b3004b 0x42412a408d82c6) (w 0x9ec07c4097822a 0xfbc1aa809b84f2 0x1c7c01280790d3e 0x4a440a402580f2)) (q (w 0x103c1ff801080f3 0x3e616e825281e7 0x39402b805b0079 0xecc3fb80930e4a) (w 0x2c408d86c1004a 0x1a7c03d86d90e3e 0x82201ec0790dee 0xf3405c877b100a))) (q (q (w 0x1f5409e80d080af 0x2c401283ab09ee 0x2c44a387030966 0x15c36c80250e3e) (w 0xf638f81a1007a 0xb1a049c7710fad 0x16340d540d1851e 0x342046c08d04de)) (q (w 0x346311812301f6 0x3ee0b080ef0309 0x262084c1b30079 0x394024834b00aa) (w 0x1ecc3ac89390786 0x37c22a80c1082a 0x46c1e986db0162 0x4240b784fd09f6)))) (q (q (q (w 0x9601e84fb004a 0x40201ec38f0379 0x6436c40998246 0x1ee01286e900f6) (w 0x15b2080c16d074d 0x5ec0e9410980b6 0xadc4358292821f 0x3440838268826b)) (q (w 0x3cc02240d18c46 0x1baa022c85703fe 0x19402440f389f6 0x324024406980d2) (w 0x3263a580cf0e96 0x9603d802501e5 0x9400c80cd00f5 0x1ee17e8334804b))) (q (q (w 0x1a4a066c42f0021 0x86c36d400b8016 0x12140218486819f 0x2e00586ea8087) (w 0x1b8a079c1710d65 0x402083c7110082 0xbf409e813b01fa 0x1baa07ec0c10b06)) (q (w 0x902080c7230082 0x1bc2023c3b3008e 0x10434940238046 0x10437d413b8d46) (w 0xa1c35341518dbe 0x14040c4415381de 0x1b94020871a82b3 0x1aa402086c882b7))))) (q (q (q (q (w 0x5ae1a086f882c7 0x37a0b7c1af0349 0x2c36f41718902 0x33e06786ce8017) (w 0x2c02082cd0df5 0xf3c19b41798202 0x5c4030417b8602 0x1b82030c0df01ca)) (q (w 0x1a620c2c7070082 0x1a4a0c4c70f057a 0x6240ec818d857a 0x1394014809a831f) (w 0x63c348820d0aa6 0x1e435040298312 0xa6014809b8dd6 0x92c1f9808501d1))) (q (q (w 0x69406584a50a2e 0x20ec00e86310b06 0x2c406f80e502e2 0x88c1b78136810b) (w 0xb605881a5005a 0x14b4262816d0929 0xb410a851701aa 0x234a016c0b1010a)) (q (w 0xb742e383130bfa 0x88c1d683f304c6 0x160c10b809f094a 0x3940b88055003a) (w 0x252042c0b101be 0xf2421f80cb80d6 0x46415e80d30c6a 0x67c0c68301010a)))) (q (q (q (w 0x26c0c68301005a 0x1a52014c1890052 0x2c0c4817b00f2 0x238400840298052) (w 0xc0428186dd01d6 0x5e428084e5030a 0x40409d8041041a 0xa4083834d0142)) (q (w 0x17f42a04029804a 0x412016c3230ed2 0x88c1f9802d050e 0x160c3208217094a) (w 0x5c402a801d012a 0x7f407280df1076 0x15c3fb86d30162 0xb608d82410e1e))) (q (q (w 0x3f203cc3010325 0x37c0b88055003a 0x140c36680b101ca 0x46c01680790dd6) (w 0x24dc26a826e805b 0x78400fc551003e 0x5b41c785510c36 0x1e437586df010b)) (q (w 0xa6014802d0046 0xb60128079020d 0x25637685030025 0xa40808025005a) (w 0x1a92014c021004a 0x1ff44668069023a 0x1ad400486a90602 0x6c2004c0250a1a)))))) (q (q (q (q (q (w 0x160c10b82fd013e 0x1c940728035003a 0x140c369802d8162 0x1c3c0c480230236) (w 0x1a4204dc0090052 0x46c01640a1857a 0x26e03c809a805b 0x169c236801f0021)) (q (w 0x1fdc06540d58dde 0x1baa044c08901d3 0x1b32075c09b031a 0x3ac01680fd8a06) (w 0x26c37580090052 0xa603488368013 0x2436f80850dc5 0x43a004c09b0dd6))) (q (q (w 0x5ac1ea80b90052 0xecc1208257008e 0xa412487228053 0xecc0fa82410053) (w 0x2c40f940098012 0x9843288022808f 0x1c3c02381af0312 0x26e08b8074810b)) (q (w 0x212075c37f0391 0x23203cc00900f2 0x2e4024806f017a 0x21c198406f8242) (w 0x14c03786cd0162 0x6b4435863b00d6 0x24278818d04c2 0x1baa004c0790482)))) (q (q (q (w 0x1e412080090052 0x85c04f82748013 0x176c01a80c7036e 0x37c07286d30ade) (w 0x46c28180db08b2 0x1ad402381890046 0x8e1d980210012 0x272014c03f02fd)) (q (w 0x9c41bd4047870e 0x242035c0110cee 0x130434b8359028a 0x1c403585010826) (w 0x1fdc39784d3008e 0x2c4229863501a6 0x143415e81750d22 0x444419406b804a))) (q (q (w 0x10d41e78501071e 0x76403582bd0d2a 0x9dc3c1406b8602 0x149c22b834308aa) (w 0xcf435384f90a2a 0xbf404f893d02fa 0x39401a8213042e 0x176c1b0845901be)) (q (w 0x1be08d80db0bfe 0xfc280810d0da1 0x29c109805901c6 0x8408d806f0162) (w 0x1ac28188e90766 0xfe01280230012 0x1c6367824f0c71 0x35449e884f0125))))) (q (q (q (q (w 0x1e618080d30a02 0x101407180290425 0x1c402f811703e2 0xfc03c80b1014e) (w 0xaac0ba850311d2 0x24286802300d6 0x8e01283b30042 0x9402082bd0d45)) (q (w 0x140409881848053 0x39402a858705ba 0x1b7405885970236 0x941d980410a06) (w 0x1ff41168830807f 0x192c01f86fb079e 0x140c36e80b10b2e 0x8c08383010052))) (q (q (w 0xecc01280410012 0xa615e86968047 0x1dc382813d0439 0x9a407f83ef128e) (w 0xcec00880830116 0x21e4076843f0216 0xa5402983070092 0x76436d80b10602)) (q (w 0x8441c988511142 0x2c42298649025a 0xc8435081d90db6 0x1a84004870f004a) (w 0x14c024403f8046 0xf3c1c887fd0056 0x1bc2cb86f90c92 0x76436d80b1007e)))) (q (q (q (w 0x1c5c38781010602 0x941d980230d8a 0x13c40c640238012 0x3f2015c0230482) (w 0x1aa4372806f0162 0x4e400f80cc807f 0x18ec1c8812f07ce 0x140c36680b10b2e)) (q (w 0xac01f86df081a 0x8c12084f10012 0x942788094803f 0x7e0118241003e) (w 0x8543eb81cd04b1 0x1c140af893d040a 0x1c5c229850705aa 0x1bac20e802504ae))) (q (q (w 0xd0c30483f68057 0x37424782af08aa 0x12740c1805901b2 0xb54382815f028a) (w 0x2420e802b0a0e 0x6412b86c50482 0x7c01280230dd6 0xac013816a8057)) (q (w 0x8c00f86eb0d42 0xe7c0dc4027804a 0x243a015c41d0236 0x14c07986490506) (w 0x5d4015816b021e 0x2428680270556 0x95c38b86c50482 0x94011801f0dd6))))))) (q (q (q (q (w 0x8c2898240804f 0x7c35080270e46 0x59c1568474807f 0xbf42b685a104d6) (w 0x141c3828145093a 0x2408d80b508b2 0x1bac12b87170d8a 0xfc0128023003e)) (q (w 0x2401e816a8013 0x1bac12b80270e46 0x4ea004c023003e 0x1404014401f857a) (w 0x168c2ef822e8047 0xd5c1f989150b7a 0x119c010883b10ba 0xa63fb8082804f))) (q (q (w 0xfe08c80e90c69 0x2c401280270045 0x14c28084e080a7 0x11f405082bd007e) (w 0x94004850311d2 0x7e0c68025003e 0x7c00c85030141 0xb7c10a80f6803f)) (q (w 0x16e449e8469044e 0x2840588023028a 0x7c28180250936 0x1f4010401f8012) (w 0x119c42e822e807f 0x31c02d8217029e 0x178c2c9859d00c2 0x16b42d485790ade)))) (q (q (w 0xbec06f80e502e2 0x14e08d8025068a 0x10e202cc3230269 0x18e402c856d015e) (w 0x2b405387f70196 0x46c0a980530162 0xfc28188e90766 0x16e004801f004a)) (w 0x16c24b802d0871 0x7c1d9850311d2 0x2dc0250012 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,4362502177),(4,835637),(5,117654187327552),(6,722987208043732520057752944644),(8,14631420108),(9,17114497145),(10,118206560108584),(11,81922609545268),(12,712789),(13,29140413759493),(14,46732801024005),(15,139094730997813),(16,876630),(17,16979361856),(18,983093),(19,1416262034054337587190124413421619502018461716),(20,9335020889577939411080),(21,314468810091766577252987740201),(22,259996727874278335420918308904),(23,123709823836320),(24,257522056758416179545309093929),(27,36573806527532011868184583),(28,4764893191),(29,1026874047126208553),(30,17114603733),(31,107),(32,17114521721),(33,2231327531125884027896671372673064),(34,9408798850427991097492),(35,14631444625),(36,9798992004),(37,712771),(38,140201960611880),(39,1139528367697166352),(40,1013431976378638376),(41,17614380569793882806746269243521957908),(43,1761493),(44,1000293939048362533337138724881),(45,9335020845042416132136),(50,9195020328),(52,9799016488),(54,123703179010133),(58,1139534415010627600),(61,21103644626026187005890030216103100448),(62,876631),(63,14430101649),(64,1139536614437036111),(65,981899079788404872),(67,454899300049461268),(68,9335061425815426498593),(71,12953198727),(75,9298127393178880639009),(76,869299194036617390),(77,9335065927767061700641),(81,14429610036),(84,123709353992340),(85,572008835427295285),(87,544992186538917895),(89,55531041890309),(90,47831507533831),(91,10000425012),(92,1745043),(93,10000310324),(95,14295408692),(100,17114267780),(101,14630920232),(103,116554675683392),(104,140750441873448),(107,1139534415615680718),(109,122106193731489567057715232),(115,1139534415548579985),(117,14429814950),(119,572014334193311791),(122,32946032782365363303489582),(124,9335043405924728406085),(125,4685941425711475925000),(126,139102582915156),(128,138546921807958),(129,95118829191208),(132,14942159947176888836102),(135,15101239430),(137,2089185),(143,8486511197329034125408),(148,12953526312),(149,1581108),(153,4685968447862754230310),(155,414377898989232148),(157,864760405808562240),(163,3837377684775725506565),(166,104465952931860),(167,722987208486467894123423760388),(168,1008875593884500054),(169,4685941425714831564847),(170,69521647351997886754103337),(171,90718635196456),(172,16980295780),(173,69277353599062),(174,16913178724),(177,69277353427011),(178,1324083581899038726),(180,11745419304),(182,15503515688),(183,262462633392378467256709267476),(184,2147647495),(185,8264686338307594289193),(186,1116998273119723561),(187,139103255052384),(188,7121010732531832242240),(194,1026889992394014806),(197,454896551270432809),(200,29140413915141),(202,828759099600601128),(203,828757448319205416),(204,1769950940997263366),(205,1153045214095073300),(208,16980386007),(209,12415565864),(210,3910998007541573992492),(211,46733808074805),(212,76170628674978484984578208),(219,14942277077604128309252),(221,9445868003702574022853),(223,1876020),(224,1843419),(226,9298185900392490786854),(227,30226281675577079130800132),(229,1459221261091119108),(231,97926681156481205154250756),(234,3837386693622905561120),(237,123709555400912),(239,4021768548371941965830),(241,4685941425715100115014),(246,688180),(251,20106622167613720132847410734847639558),(254,46733606740021),(255,17114456257),(257,1040432680804614184),(259,104465954103336),(261,572013784035155975),(262,12953460776),(263,1135033564229738601),(268,3837386693624248025165),(276,53882311630898),(277,846777896022474804),(285,16617317551517594679460905620779343892),(290,15101255893),(292,17114652712),(294,3911142140323983638597),(296,571992889958408224),(299,16913187028),(301,122060220670106),(309,122105418783589237266915360),(310,12685000756),(312,122060220276873),(313,12953559092),(315,97926681120450758465191940),(318,101166680678452),(319,46733271146501),(320,138553565585472),(327,12953575596),(340,1026944425064693846),(350,2072769),(351,2072628),(356,123709958037664),(357,15101255888),(360,32040223973969267557703684),(361,544758907138607916221928480809),(363,292763115857453076),(371,118761551667336),(374,1144053407936053374),(376,257522056647699677509469937670),(380,1468220762757849094),(381,292763115857379348),(382,3557064723),(386,1744948),(391,139103321096256),(394,572023679572500527),(397,191321466445903),(399,139103254085716),(401,14905446628856040955950),(402,138546586058816),(404,17114554581),(405,9371981942711529709673),(406,1843415),(418,35738087759892),(425,1139534415682830551),(431,2150192940042986827297875802046484),(435,1013430876934627488),(438,2150185501824502583400235148558340),(447,1564844),(460,486445391383175204),(463,6308945939),(464,1648386740299874350),(498,3910998007541573992485),(514,35738154770449),(540,139102448812116),(553,53329065574417),(556,29139809861637),(559,572010484829118496),(561,140752589611168),(575,4685945929314459148375),(591,554003234286264358),(594,50583239565331),(597,122406174444907307244519430),(605,98531513050719486512644174),(607,139103590523025),(615,314470321470415540720478142508),(617,12349440150),(631,262472608248019529044683407392),(668,21441953300487),(670,88859885128367218314510342),(678,17593662578695),(688,1751936540138848260),(693,1751958533056086060),(694,1823994134176776196),(695,3318039),(698,19948751844240868136501252),(701,141304223498304),(705,3173137230899041058820),(715,35736879530001),(722,1769972931565568044),(726,1819512527466643500),(727,1842030525603495980),(732,463926291520200745),(749,3318085),(752,3252551),(753,3318087),(767,3318109),(808,53330676514864),(869,752158315597078564),(914,46732801212438),(945,2039860),(952,12349259839),(954,15101255873),(972,572010484829143110),(1002,46732801359908),(1019,16980336855),(1056,3910984495093021786156),(1064,936845490254913669),(1070,3837386691975785865248),(1106,468430992672219143),(1109,46731995906053),(1126,5704802357),(1140,14227628085),(1153,544992186539229222),(1164,468430988847120391),(1171,69826371084375),(1182,454892702778335252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x27c17e81d50475 0xb42c18053042e 0x1c94072801d006a 0x58c28186dd0162) (w 0xecc020803f00b6 0x7c08d80250012 0x1b34058805280b7 0x154255805880bf)) (q (w 0xbcc0658317009e 0xdc41ee839d0f32 0x117c1cf845709de 0x17c00c841d0416) (w 0x140c474811b02a6 0x23a401686cc809f 0x117c23f84ee80bf 0x13c02f8019083a))) (q (q (w 0x143428188e907b6 0x2400f811b089a 0x13e01f802500b6 0xbb202fc07d0dc9) (w 0x13c030c5030026 0x1ea027c02500b6 0xae202dc0250936 0x394060817d0ee2)) (q (w 0x10e2035c11b01be 0x514281806b0162 0x1434155817500b6 0x7c004803f0236) (w 0x23a2035c025009e 0xb42035c06b0a06 0xfcc1f881850102 0x12943fb893d075a)))) (q (q (q (w 0x160c3258217013e 0x2c4392859702e2 0x1040ad85030dba 0x9408d84590766) (w 0x58a037c02500c2 0x13c035806f0096 0x1f5200fc025003e 0x3605881c7001a)) (q (w 0xaf42bd84630d29 0x9424b8022809f 0x6dc04f81ce80d7 0x16442ca85610bb6) (w 0x14c2006c0b1001a 0x78c1b183e5062a 0x8a41268517099e 0xeb410c84f90296))) (q (q (w 0x27c17e84a50446 0x119c01280b1042e 0x5c400e800d0b06 0x1be05880df01ca) (w 0x2c401c80371205 0x4540274037804a 0x33c1d9806b00de 0x13e1d980210a06)) (q (w 0x5dc005806d061d 0x13c46680ce8017 0x13e012800b0a06 0x1ae12282bd0d29) (w 0x3ec0c3821502dd 0x1740a1819104fe 0x17601280b10936 0x4dc0d385db0395))))) (q (q (q (q (w 0x1be05881a50b5a 0x126c48c81c70fa9 0x4ca038c0250162 0x126c2648161062a) (w 0x89c10a835e80ef 0xfc0118145127a 0x2c03580cf0162 0x94027849b00ee)) (q (w 0x8c0bc813a8047 0x2e012800b0766 0x10c29e84c705f1 0x31c00d84f50047) (w 0x178c2b780030002 0xd142d2859b0b5a 0x14e424440018042 0x15b4001c039114a))) (q (q (w 0x40a784f5042e 0x842d6856b0b22 0x15d40704001868a 0x85c0a480030b06) (w 0x45c111822709ea 0x600082fb04c2 0x166c2d685e30045 0x68418f40038b4a)) (q (w 0x183a011c01f0037 0xd8c25d84250bc2 0x14c42768515090a 0xe626482870a5a) (w 0x119c01b80870005 0x2c4000c1fd0002 0xecc01080390046 0xe004801f0016)))) (q (q (q (w 0x3940b880c30211 0x3142a6402381be 0x8c05680a70ada 0x140c03a809b00b2) (w 0x5dc02f800b01fa 0xae4281809a809f 0x2c02780ef050e 0xe4000404f82ee)) (q (w 0x13c03680018162 0x94001805f02ee 0xe004801f0016 0x10e201cc11f0d9d) (w 0x7c23e8039048a 0x240128003092e 0x7401a800c8073 0x3605880df01ca))) (q (q (w 0xe3c0cd80d708c9 0x45404483cf0aa2 0x2c01c80b1001a 0x940018497003e) (w 0xc24b81590012 0x1a92001c009004a 0x233435686a9048a 0x1fc008401d8096)) (q (w 0x1cc07c8154806b 0x1fdc01a8413097e 0x140415440358c7a 0x15440cd80d706a6) (w 0x2c42cb80350766 0xd623e800b0036 0x51c01b82fd0ad9 0xd401cc14508ce)))))) (q (q (q (q (q (w 0x2c40fe82d70b5a 0xfc03b801d0036 0x6e012800b0936 0x3d40fb403582b2) (w 0xbf41cc834905e2 0xd40a285b91232 0x126c03b801d0016 0xe40ac4035804a)) (q (w 0x2c40fe82d70b5a 0x1dc01f801b006a 0x7400580030936 0xe0128009003e) (w 0x10437d82450db9 0xba00dc02500c2 0xe82017c40d022a 0x6dc2ff86290636))) (q (q (w 0x7542d685af0086 0x125c23380b3006e 0x1bec017800d05f6 0x741d1804d05da) (w 0x941a2801902b6 0x76005801b0162 0x103432583cf01cd 0x4c17685970df6)) (q (w 0x6c1d180b1003a 0x2400f800b0006 0x15c36d4003804a 0x5a40ca400b8006) (w 0xa5405c809900d2 0x83400186a10252 0x6e00186db0d42 0xbcc28381bb0625)))) (q (q (q (w 0x2e43cc84c500d2 0x13bc1b8839d124e 0x46c2af845f08ae 0x1b14286801b0556) (w 0x1b6c22685210e2e 0xc00586eb083a 0x2144024401b804a 0x8440478393003b)) (q (w 0x1a8409184530c92 0x7e36287170056 0x5142dc81df0731 0x2e400f85070e0a) (w 0x1074105839f0036 0xc36d800b0dd6 0x125c013400b8012 0x2c43508097001a))) (q (q (w 0x2400c83a304ae 0xc362800b004a 0xb40a980528037 0xc38b86c50036) (w 0x2400580190162 0x96c07880828037 0xe8c12b841504e2 0x14aa00fc3930422)) (q (w 0x9e2648161093e 0xae038813f00dd 0xac01b835f06d9 0x17400f80ab004e) (w 0x1b1438b849b0d42 0x9405884530c92 0xfcc04f8276803f 0x176c0db856d028a))))) (q (q (q (q (w 0x22ac06d805b02e2 0x6c00f811b0e4a 0x1b14004800b0162 0x6a2005c0030e2e) (w 0x2e403482c905ce 0x1be41ea8407024a 0x7e19280248037 0xcfc02d82b303ed)) (q (w 0x5142dc82d3073e 0xb2438284150352 0x43c09280330a0e 0x83c00d801f080e) (w 0x1b6c12283d50dd6 0x1b14012800908fa 0xc00586f90e2e 0xe8c3ba82568037))) (q (q (w 0x14200fc6f90d42 0x3408b8649086a 0x1b1400f8001092e 0x95c00c86f90e2e) (w 0x92000c0250746 0xe440ed400d8502 0x400685970c92 0xe8c0588257079e)) (q (w 0x2400586f90036 0x152c06840018006 0x1c8c350800b8252 0x16b2006c0030002) (w 0x1c1432481d50046 0xd1417d85070196 0xca408d847d041e 0x4c38b86c50202)))) (q (q (q (w 0x71200dc723004a 0x166c31081650742 0x2bc0ea885d0332 0x6c283870508ce) (w 0x83c362800d0236 0x423e87230026 0x3601280090006 0x3400dc03d0df1)) (q (w 0xc00087230026 0x23c00e400d804a 0x2e402381270422 0x4c22986490652) (w 0xc200ec6a1004a 0x1c14008825d067e 0x6428381ff008a 0x48c01280130652))) (q (q (w 0x83c350801d014a 0x34391847d0026 0x9400081010012 0x62c0ae401d8006) (w 0x1c5c191828b042a 0x7e01287230026 0x79c328821f0301 0x172c135801f02c2)) (q (w 0x53405381990ada 0x46c0ba80b508b2 0x1434153801d0556 0x4c10787170d8a) (w 0x24006847d0e46 0xc01280010202 0x439180130036 0x1b72000c0250006))))))) (q (q (q (q (q (w 0x70400840038026 0x101c1ea80a906ce 0x15c3674009824a 0x19c024400d8dbe) (w 0x413e401180c6 0x76000822a8037 0x1d8a00fc001017d 0x418240238002)) (q (w 0x9e00081be804b 0x9b2015c001057d 0x4051402d8002 0xc600081ec805f) (w 0x9ca019c0011081 0x401d40358002 0xe6000812a806f 0x2da00bc001002d))) (q (q (w 0x405d403b8002 0xfe0008156807b 0x68a003c001000d 0x408140418002) (w 0x11600081968087 0x5ca00ac0010029 0xf402440018002 0xe00186d8807b)) (q (w 0x1bb2023c1510ded 0xa2025c6e90026 0x461c9802f0022 0x10c12e80170039) (w 0x8cc2698283056e 0x34c01b8041002a 0x1b3200bc027000e 0x360068017004a)))) (q (q (q (w 0x3600680250d21 0x8cc024801b06fd 0x5402080d3005e 0x9c00bc037002b) (w 0x50436580ea8037 0x42014c1ad03d6 0x101415d863d03ca 0xbe00386f90066)) (q (w 0x7940f880110c79 0x1be401782850572 0x84014800704a2 0x6c00a80010dde) (w 0x5c34a4001804e 0x1bda000c0270002 0x60138001002e 0x4008c02b04ad))) (q (q (w 0xb0a000c00d0746 0x3601a8123051e 0x200bc03b0079 0x42000c0230072) (w 0x600083b3004a 0x5c00680430039 0x2200dc129006a 0xb2c0004009803e)) (q (w 0x1baa00fc001071e 0x80a00fc01f0056 0x38c15c805503ca 0xa0c11a80c1000e) (w 0x1e020816d0462 0xecc00880090001 0xa941034001803e 0x5437640098082))))) (q (q (q (w 0xc009832b000a 0x9c000847d004a 0x5c016801c8023 0x1c8402080c8802b) (w 0x5200bc0010022 0x2400b800f007e 0x402080110e42 0x1c4401280128013)) (q (w 0x1e00480070002 0x1c39082490e19 0x1e01180010012 0x6c00680650089) (w 0x1c351820d0252 0x2c34f40098002 0x401280028017 0xe8c009800a8007))) (q (q (w 0x8c00480070006 0x401b80468007 0x14003c003004e 0xc43908707093a) (w 0xcb401380030002 0x1c8424e80050096 0x9401880030e0e 0x1a000c0270002)) (w 0x408980310032 0x46 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h12 h15 h28 h44 h58 h59 h62 h64 h76 h78 h79 h81 h91 h100 h116 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1219,(R u78 Z2365 78),Z3742⟩,⟨(R Z349 u69 69),(R u78 Z1546 78),Z2606,Z4043⟩,⟨(R u78 Z722 78),(R u100 Z1799 100),(R u122 (R u121 Z2977 121) 122),Z4143⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2047 120),Z3422,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2394,Z3820⟩,⟨(R Z429 u137 137),(R u91 Z1592 91),(R u37 (R u21 Z2710 21) 37),(R Z4077 u62 62)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1876 37),Z3211,Z4166⟩,⟨(R u21 Z1052 21),Z2086,Z3505,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1427 91),(R u79 Z2424 79),Z3911⟩,⟨Z512,Z1650,Z2799,Z4097⟩,⟨Z896,(R u37 Z1906 37),Z3293,Z896⟩,⟨(R u85 Z1108 85),(R (R Z2217 u105 105) u123 123),Z3598,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1511,Z2485,Z4024⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1732,(R u120 Z2905 120),Z4125⟩,⟨Z943,(R u37 Z1961 37),Z3317,Z943⟩,⟨(R u85 Z1169 85),(R u37 Z2281 37),Z3645,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u120 Z1224 120),Z2369,Z3749⟩,⟨(R Z379 u136 136),(R (R Z1574 u15 15) u27 27),(R (R Z2618 u59 59) u179 179),(R Z4048 u62 62)⟩,⟨(R u79 Z768 79),Z1817,(R u122 (R u121 Z2981 121) 122),Z4148⟩,⟨Z1016,(R u120 Z2051 120),Z3443,Z1016⟩⟩,⟨⟨(R u65 Z64 65),(R u122 Z1327 122),(R Z2408 u15 15),Z3825⟩,⟨(R u12 Z463 12),(R u79 Z1599 79),(R u101 (R u85 Z2736 85) 101),Z4083⟩,⟨(R u79 Z812 79),(R u37 Z1885 37),Z3231,(R u79 Z812 79)⟩,⟨(R u85 Z1068 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3521,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1447,(R u79 Z2428 79),(R Z3916 u62 62)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1656,Z2824,Z4101⟩,⟨Z900,(R u37 Z1911 37),(R u120 Z3298 120),Z900⟩,⟨Z1129,(R (R Z2222 u105 105) u123 123),Z3604,Z1129⟩⟩,⟨⟨(R u100 Z183 100),(R u78 Z1529 78),Z2511,Z4028⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1750 100),(R u120 (R Z2910 u116 116) 120),Z4130⟩,⟨(R u91 Z967 91),(R u37 Z1974 37),Z3322,(R u91 Z967 91)⟩,⟨Z1190,(R Z2299 u173 173),Z3663,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1228 120),(R u78 Z2374 78),Z3756⟩,⟨Z403,Z1583,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4068⟩,⟨(R u79 Z774 79),(R u100 Z1866 100),(R u122 Z3094 122),Z4153⟩,⟨Z1032,(R u100 Z2055 100),Z3488,Z1032⟩⟩,⟨⟨Z87,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2413,Z3872⟩,⟨(R u12 Z475 12),Z1614,(R (R Z2777 u56 56) u62 62),Z4087⟩,⟨(R u78 Z819 78),(R u101 Z1892 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z819 78)⟩,⟨(R u21 Z1078 21),(R Z2165 u105 105),Z3545,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),Z2439,Z3995⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2837 120),Z4116⟩,⟨Z908,(R u101 Z1936 101),(R u120 Z3304 120),Z908⟩,⟨(R u21 Z1140 21),Z2255,Z3613,(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1537,Z2560,Z4033⟩,⟨(R u79 (R u78 Z648 78) 79),Z1763,(R u57 Z2925 57),Z4134⟩,⟨(R u91 Z982 91),Z2011,Z3327,(R u91 Z982 91)⟩,⟨Z1199,Z2330,Z3670,Z1199⟩⟩⟩,⟨⟨⟨Z35,(R Z1256 u27 27),Z2385,Z3811⟩,⟨(R u1 Z408 1),(R u79 Z1587 79),Z2651,Z4072⟩,⟨(R u12 Z795 12),(R (R u100 Z1870 100) u116 116),(R Z3129 u62 62),(R Z4159 u62 62)⟩,⟨(R u21 Z1044 21),(R u57 Z2070 57),Z3498,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1421 91),(R u79 Z2417 79),Z3907⟩,⟨(R u78 Z492 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2793 120),Z4091⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R Z3261 u125 125),(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z1102 u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3555,(R Z1102 u150 150)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4019⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1692 65) 101),(R u120 Z2841 120),Z4121⟩,⟨Z926,Z1957,(R u120 Z3308 120),Z926⟩,⟨(R u85 Z1159 85),(R u100 Z2266 100),Z3637,(R u85 Z1159 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1541,(R (R Z2567 u58 58) u178 178),Z4039⟩,⟨(R u78 Z705 78),(R Z1787 u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4139 u62 62)⟩,⟨Z992,(R u120 (R u100 Z2043 100) 120),Z3357,Z992⟩,⟨(R u120 Z1215 120),Z2356,Z3692,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1221 120),Z2366,Z3743⟩,⟨Z353,Z1553,Z2613,Z4044⟩,⟨(R u78 Z723 78),(R u100 Z1800 100),(R u122 (R u121 Z2978 121) 122),Z4145⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z2048 100),Z3427,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2399,Z3821⟩,⟨(R (R Z455 u89 89) u105 105),(R u91 (R u79 Z1596 79) 91),(R u37 (R u21 Z2716 21) 37),Z4078⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1879 37),Z3225,(R Z4167 u62 62)⟩,⟨(R u21 Z1057 21),Z2117,Z3506,(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1429 91),Z2425,Z3912⟩,⟨(R u12 Z516 12),Z1653,Z2804,Z4098⟩,⟨Z897,(R u37 Z1907 37),Z3294,Z897⟩,⟨(R u85 Z1109 85),(R Z2218 u105 105),Z3601,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1524 u14 14) u62 62),Z2486,Z4025⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1734 u36 36),(R u120 (R Z2906 u116 116) 120),Z4126⟩,⟨Z946,(R u37 Z1969 37),Z3318,Z946⟩,⟨(R u85 Z1170 85),(R u37 Z2284 37),Z3649,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1225,(R u78 Z2370 78),Z3750⟩,⟨Z380,(R (R Z1579 u15 15) u27 27),(R (R Z2620 u59 59) u179 179),Z4049⟩,⟨(R u79 Z771 79),(R u100 Z1846 100),(R u122 (R u121 Z2982 121) 122),Z4149⟩,⟨Z1021,Z2052,Z3445,Z1021⟩⟩,⟨⟨(R u65 Z65 65),(R Z1335 u89 89),Z2409,Z3854⟩,⟨Z469,Z1606,(R u101 (R u85 Z2742 85) 101),Z4084⟩,⟨(R u79 Z813 79),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z813 79)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3522,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1449 21),Z2429,Z3917⟩,⟨(R u79 Z551 79),Z1657,Z2826,Z4102⟩,⟨Z901,(R u37 Z1913 37),(R u120 Z3299 120),Z901⟩,⟨(R u21 Z1130 21),Z2250,Z3608,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1530,Z2541,Z4029⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1751 100),(R u120 (R Z2911 u116 116) 120),(R Z4131 u62 62)⟩,⟨(R u91 Z970 91),(R u101 Z1995 101),Z3323,(R u91 Z970 91)⟩,⟨Z1193,(R u101 Z2317 101),Z3665,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1229,(R u78 Z2375 78),Z3757⟩,⟨Z404,(R u91 Z1584 91),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4069⟩,⟨(R u79 Z775 79),(R (R u100 Z1867 100) u116 116),(R (R Z3103 u116 116) u123 123),Z4156⟩,⟨(R Z1038 u116 116),(R u120 (R u100 Z2056 100) 120),Z3491,(R Z1038 u116 116)⟩⟩,⟨⟨Z88,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2414,Z3901⟩,⟨Z479,Z1620,(R u120 Z2790 120),Z4088⟩,⟨Z823,(R u101 Z1894 101),(R (R Z3258 u123 123) u125 125),Z823⟩,⟨(R u21 Z1080 21),Z2170,Z3546,(R u21 Z1080 21)⟩⟩,⟨⟨Z139,(R u21 Z1461 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4001⟩,⟨(R u91 (R u79 Z557 79) 91),(R u37 (R u1 Z1672 1) 37),(R u120 Z2838 120),Z4117⟩,⟨Z920,(R u101 Z1937 101),(R u120 Z3305 120),Z920⟩,⟨(R u21 Z1142 21),(R u100 Z2257 100),Z3632,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1538 78),(R (R Z2562 u58 58) u178 178),Z4035⟩,⟨(R u78 Z651 78),Z1765,(R u57 Z2926 57),Z4135⟩,⟨(R Z985 u81 81),Z2020,Z3328,(R Z985 u81 81)⟩,⟨(R Z1206 u56 56),Z2340,Z3689,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1288,Z2387,Z3816⟩,⟨(R u1 Z414 1),Z1588,Z2656,Z4073⟩,⟨(R u12 Z796 12),(R u37 Z1873 37),Z3198,Z4160⟩,⟨(R u21 Z1046 21),(R u57 Z2074 57),Z3500,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1422 91),(R u79 Z2418 79),Z3908⟩,⟨(R u78 Z502 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2794 120),Z4092⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),(R Z3262 u123 123),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3557,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1496 u89 89) u125 125),Z2482,Z4020⟩,⟨(R u12 Z570 12),(R u101 (R u65 Z1698 65) 101),Z2858,(R Z4122 u62 62)⟩,⟨(R Z930 u81 81),Z1958,Z3309,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),(R Z2272 u76 76),Z3639,(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1542 78),(R (R Z2590 u113 113) u116 116),Z4040⟩,⟨(R u78 Z718 78),(R Z1788 u36 36),(R u122 (R u121 Z2973 121) 122),Z4140⟩,⟨Z995,(R u100 Z2044 100),Z3359,Z995⟩,⟨Z1216,Z2358,Z3694,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1222,Z2367,Z3746⟩,⟨(R Z375 u136 136),Z1557,(R (R Z2615 u59 59) u179 179),Z4045⟩,⟨(R u79 Z761 79),(R u100 Z1801 100),(R u122 (R u121 Z2979 121) 122),(R Z4146 u62 62)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 (R u100 Z2049 100) 120),Z3428,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3823⟩,⟨Z459,(R u91 Z1597 91),(R u37 (R u21 Z2719 21) 37),Z4081⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1880 37),Z3226,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2124,Z3517,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z113 u131 131),Z1431,(R u79 Z2426 79),Z3913⟩,⟨(R u12 Z521 12),Z1654,Z2806,(R Z4099 u62 62)⟩,⟨Z898,(R u37 Z1908 37),(R u120 Z3295 120),Z898⟩,⟨(R u85 Z1111 85),(R (R Z2219 u105 105) u123 123),Z3602,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1525 u14 14) u62 62),Z2487,Z4026⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1735 u36 36),(R u120 (R Z2907 u116 116) 120),Z4127⟩,⟨(R Z957 u27 27),(R u37 Z1970 37),Z3319,(R Z957 u27 27)⟩,⟨Z1182,(R u37 Z2287 37),Z3651,Z1182⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1226 120),(R u78 Z2371 78),Z3752⟩,⟨Z400,(R u91 Z1580 91),Z2639,Z4065⟩,⟨(R u79 Z772 79),(R u100 Z1853 100),Z3052,Z4151⟩,⟨Z1023,(R u120 Z2053 120),Z3449,Z1023⟩⟩,⟨⟨(R u65 Z67 65),(R u91 Z1375 91),Z2411,Z3866⟩,⟨(R u12 Z473 12),Z1608,Z2753,Z4085⟩,⟨(R u78 Z817 78),(R u101 Z1889 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z817 78)⟩,⟨Z1076,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3524,Z1076⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1452 21),Z2435,Z3983⟩,⟨(R u91 Z554 91),Z1658,(R Z2829 u56 56),Z4114⟩,⟨Z903,(R u37 Z1914 37),Z3300,Z903⟩,⟨(R u21 Z1131 21),(R u100 Z2251 100),Z3610,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u78 Z1532 78),Z2551,Z4031⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1753 100),(R u57 Z2923 57),Z4132⟩,⟨(R u91 Z971 91),(R u101 Z1996 101),Z3325,(R u91 Z971 91)⟩,⟨Z1194,(R (R Z2325 u105 105) u125 125),Z3666,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1242 57),Z2382,Z3774⟩,⟨Z405,(R u91 (R u79 Z1585 79) 91),(R (R Z2645 u116 116) u123 123),Z4070⟩,⟨Z777,(R (R u100 Z1868 100) u116 116),(R u57 Z3117 57),Z4157⟩,⟨(R Z1040 u116 116),(R u120 Z2057 120),Z3495,(R Z1040 u116 116)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u79 Z2415 79),Z3903⟩,⟨(R Z484 u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2791 120),Z4089⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R (R Z3259 u123 123) u125 125),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),Z2188,Z3551,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,(R u21 Z1462 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4013 u62 62)⟩,⟨(R u91 Z558 91),(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z4118⟩,⟨Z922,(R u101 Z1938 101),Z3306,Z922⟩,⟨(R u21 Z1144 21),(R u100 Z2260 100),Z3633,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1539,(R (R Z2563 u58 58) u178 178),Z4036⟩,⟨(R u78 Z654 78),Z1782,(R u57 Z2927 57),Z4136⟩,⟨Z989,(R (R Z2034 u36 36) u56 56),Z3351,Z989⟩,⟨Z1213,(R (R Z2353 u14 14) u62 62),Z3690,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1293,Z2388,Z3817⟩,⟨(R u1 Z415 1),(R u79 Z1589 79),Z2662,Z4074⟩,⟨Z797,(R u37 Z1874 37),(R u122 Z3201 122),Z4161⟩,⟨(R u21 Z1049 21),(R u57 Z2076 57),Z3501,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z100 1),(R u91 Z1424 91),Z2420,Z3909⟩,⟨(R u78 Z503 78),Z1637,(R u120 Z2795 120),Z4093⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R (R Z3263 u123 123) u125 125),Z883⟩,⟨(R u85 Z1105 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3559,(R u85 Z1105 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1500,Z2483,Z4021⟩,⟨(R u12 Z576 12),Z1712,(R u120 Z2893 120),Z4123⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),(R u120 Z3310 120),(R Z932 u81 81)⟩,⟨(R u85 Z1167 85),Z2276,Z3641,(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1543 78),Z2594,Z4041⟩,⟨(R u78 Z720 78),(R u100 Z1796 100),(R u122 (R u121 Z2975 121) 122),Z4141⟩,⟨Z1001,(R u120 Z2045 120),Z3372,Z1001⟩,⟨(R u120 Z1217 120),(R u78 Z2359 78),Z3697,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1223 120),(R u78 Z2368 78),Z3747⟩,⟨(R Z378 u136 136),Z1562,(R (R Z2616 u59 59) u179 179),Z4047⟩,⟨(R u79 Z764 79),Z1808,(R u122 (R u121 Z2980 121) 122),Z4147⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2050 100),Z3430,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3824⟩,⟨(R u12 Z462 12),(R u91 (R u79 Z1598 79) 91),(R u37 (R u21 Z2720 21) 37),Z4082⟩,⟨(R u79 Z811 79),(R u37 Z1882 37),Z3227,(R u79 Z811 79)⟩,⟨(R u85 Z1064 85),Z2135,Z3519,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1446 u76 76),(R u79 Z2427 79),Z3915⟩,⟨(R (R Z538 u15 15) u27 27),Z1655,Z2823,(R Z4100 u62 62)⟩,⟨Z899,(R u37 Z1910 37),Z3297,Z899⟩,⟨Z1128,(R (R Z2220 u105 105) u123 123),Z3603,Z1128⟩⟩,⟨⟨(R u100 Z180 100),Z1527,(R u57 Z2490 57),Z4027⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1749 100),(R u120 (R Z2908 u116 116) 120),Z4128⟩,⟨(R Z962 u27 27),(R u37 Z1972 37),Z3321,(R Z962 u27 27)⟩,⟨Z1187,(R u37 Z2290 37),Z3661,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1227 120),(R u78 Z2373 78),Z3753⟩,⟨Z401,(R u79 Z1582 79),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4066⟩,⟨(R u79 Z773 79),(R (R u100 Z1865 100) u116 116),(R u122 Z3090 122),(R Z4152 u62 62)⟩,⟨Z1026,(R u120 (R u100 Z2054 100) 120),Z3475,Z1026⟩⟩,⟨⟨(R u65 Z68 65),(R u91 (R Z1388 u89 89) 91),(R u79 Z2412 79),Z3868⟩,⟨(R u12 Z474 12),Z1609,(R (R Z2774 u56 56) u62 62),Z4086⟩,⟨(R u78 Z818 78),(R u101 Z1890 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z818 78)⟩,⟨(R u21 Z1077 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3525,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1456 21),Z2437,Z3989⟩,⟨(R u91 (R u79 Z555 79) 91),Z1659,(R Z2830 u56 56),Z4115⟩,⟨Z906,(R u101 Z1934 101),(R u120 Z3301 120),Z906⟩,⟨(R u21 Z1133 21),(R u100 Z2254 100),Z3612,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1536 78),Z2557,(R Z4032 u62 62)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1754 100),(R u57 Z2924 57),Z4133⟩,⟨(R u91 Z980 91),Z2009,Z3326,(R u91 Z980 91)⟩,⟨Z1196,Z2329,Z3668,Z1196⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u57 Z1245 57),Z2383,Z3810⟩,⟨Z406,(R u91 Z1586 91),Z2649,Z4071⟩,⟨(R u12 Z794 12),(R (R u100 Z1869 100) u116 116),(R u57 Z3118 57),(R Z4158 u62 62)⟩,⟨(R Z1041 u116 116),(R u57 Z2067 57),Z3496,(R Z1041 u116 116)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2416,Z3904⟩,⟨(R u78 Z491 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2792 120),Z4090⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R (R Z3260 u123 123) u125 125),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3553,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4017⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1678 1) 37),(R u120 Z2840 120),Z4119⟩,⟨Z923,(R u101 Z1941 101),(R u120 Z3307 120),Z923⟩,⟨(R u85 Z1157 85),(R u100 Z2263 100),Z3635,(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1540 78),(R (R Z2565 u58 58) u178 178),Z4037⟩,⟨(R u78 Z702 78),Z1785,(R u57 Z2928 57),Z4138⟩,⟨Z990,(R u100 Z2042 100),Z3353,Z990⟩,⟨Z1214,(R (R Z2354 u14 14) u62 62),Z3691,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1305,Z2390,Z3818⟩,⟨(R u1 Z421 1),(R u91 (R u79 Z1591 79) 91),Z2700,Z4076⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1875 37),(R Z3208 u125 125),(R Z4165 u62 62)⟩,⟨(R u21 Z1050 21),(R u57 Z2080 57),Z3503,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1425 91),(R u79 Z2421 79),Z3910⟩,⟨(R u78 Z504 78),Z1643,Z2796,Z4094⟩,⟨Z894,Z1905,(R u120 Z3292 120),Z894⟩,⟨(R u85 Z1106 85),Z2201,Z3560,(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1501,Z2484,Z4023⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1729,(R u120 Z2894 120),Z4124⟩,⟨Z936,(R u37 Z1960 37),Z3313,Z936⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3644,(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1545 78),Z2600,Z4042⟩,⟨(R u78 Z721 78),(R u100 Z1797 100),(R u122 (R u121 Z2976 121) 122),Z4142⟩,⟨(R (R Z1010 u28 28) u148 148),Z2046,Z3413,(R (R Z1010 u28 28) u148 148)⟩,⟨(R u120 Z1218 120),(R u78 Z2362 78),Z3699,(R u120 Z1218 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
