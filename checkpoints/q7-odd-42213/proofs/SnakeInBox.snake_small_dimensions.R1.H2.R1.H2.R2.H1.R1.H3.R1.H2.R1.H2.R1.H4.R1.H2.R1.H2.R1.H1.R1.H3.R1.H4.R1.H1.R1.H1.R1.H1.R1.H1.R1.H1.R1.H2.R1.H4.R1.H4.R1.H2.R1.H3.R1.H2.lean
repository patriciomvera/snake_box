import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354743648356) (lf 57349) (lf 57349)) (lf 368675) (lf 7449731143) (lf 8523833435)) (node (lf 110510650499205) (lf 92484965266054652776169490) (lf 51682885648454) (lf 3162411)) (node (lf 14295474325) (lf 11732696719070832541742) (lf 141302345474257) (lf 117657408552976)) (node (lf 1297071879269613584) (lf 47833655336967) (lf 7315693613) (lf 117659958689846))) (node (node (lf 1335443) (lf 401453) (lf 53331750395977) (lf 1153061709118619838)) (node (lf 9731956871) (lf 34088551858214) (lf 16846135515) (lf 3309887)) (node (lf 1237127) (lf 1581121) (lf 59930162274341) (lf 123155772080156)) (node (lf 12953329809) (lf 468414498119122952) (lf 15638077617) (lf 136352327729216))) (node (node (lf 11074183301) (lf 4228243495) (lf 15101206673) (lf 3227907)) (node (lf 7674566190327676371080) (lf 516155) (lf 6241820701) (lf 3178833)) (node (lf 87970997764232) (lf 811075) (lf 6644359207) (lf 13423108168)) (node (lf 6778429477) (lf 745551) (lf 2007267) (lf 16643981379))) (node (node (lf 11208417415) (lf 11215908654132681342992) (lf 46734814781461) (lf 3326229)) (node (lf 46731190509587) (lf 3557138461) (lf 69825498701911) (lf 3285391)) (node (lf 720662262378037388) (lf 117111747322053) (lf 8121032777) (lf 12080144436)) (node (lf 319495) (lf 6241787981) (lf 16443547861) (lf 15772319828)))) (node (node (node (node (lf 286727) (lf 17046683755) (lf 286727) (lf 286727)) (lf 483363) (lf 7449731087) (lf 8255283293)) (node (lf 1155085) (lf 12282388627) (lf 135254360342726) (lf 3309867)) (node (lf 117108525670533) (lf 140200686117047) (lf 140752589652128) (lf 136349106503696)) (node (lf 10805813393) (lf 98530627489893313900199942) (lf 15906480301) (lf 15772074038))) (node (node (lf 1409359877) (lf 368653) (lf 12396644407632502292496) (lf 17249067257)) (node (lf 13892706439) (lf 12819292327) (lf 1810525) (lf 3227973)) (node (lf 14429642887) (lf 35738289045536) (lf 486445941139210276) (lf 136349911810076)) (node (lf 319523) (lf 128106595147973) (lf 1153052362329948336) (lf 14227767363))) (node (node (lf 1105927) (lf 4058562945784431820814) (lf 6107603027) (lf 3318163)) (node (lf 1204243) (lf 4362559541) (lf 123709890928845) (lf 3211615)) (node (lf 12550643867) (lf 1859779) (lf 60480119423014) (lf 14362632278)) (node (lf 99517413499013) (lf 1695949) (lf 2023651) (lf 116561655005256))) (node (node (lf 1122313) (lf 106114751766673) (lf 46734747664404) (lf 3293463)) (node (lf 46732801187861) (lf 11658630516849915559964) (lf 12913153249393756520526) (lf 3187075)) (node (lf 12819062935) (lf 117111478853765) (lf 136355080077512) (lf 117659824472116)) (node (lf 100067236438178) (lf 7315628109) (lf 16712130775) (lf 125358687682646)))) (node (node (node (lf 9518817198302440767492) (lf 1925293) (lf 14027448463) (lf 8188166236)) (node (lf 112710479126669) (lf 3557072917) (lf 135254360244374) (lf 3260721)) (node (lf 1237015) (lf 12819325111) (lf 1859683) (lf 98966515908636)) (node (lf 1581217) (lf 927851487757353094) (lf 8523735087) (lf 13087801408))) (node (node (lf 4630683653) (lf 11611185293) (lf 14027448465) (lf 141304358772929)) (node (lf 1771031555610981269512) (lf 1499317) (lf 6241869909) (lf 3211591)) (node (lf 118209782145171) (lf 12953460897) (lf 9003074085041039229124) (lf 12214255651)) (node (lf 1368227) (lf 1044949476249747652) (lf 1007699) (lf 15033172035))) (node (node (lf 4764917767) (lf 16040452239) (lf 14430150867) (lf 3211529)) (node (lf 5570207763) (lf 483381) (lf 1008927827197329612) (lf 3178861)) (node (lf 14698373275) (lf 42336097181701) (lf 7047258185) (lf 1335403)) (node (lf 1026915284114751620) (lf 1695939) (lf 2056403) (lf 13422649416))) (node (node (lf 40133315338245) (lf 864788446912544912) (lf 1098999269653364884) (lf 3244321)) (node (lf 10537312403) (lf 35738356211759) (lf 1843297) (lf 10939924496)) (node (lf 104464343318678) (lf 125908377182341) (lf 876643) (lf 15772057652)) (node (lf 3288637449) (lf 14832738501) (lf 2039929) (lf 139652339056726)))) (node (node (node (lf 1597573) (lf 1925307) (lf 1071971074416623758) (lf 69827176546366)) (node (lf 112711552966797) (lf 1499191) (lf 6376087635) (lf 3244349)) (node (lf 1252047976952643590) (lf 140200551833775) (lf 59930162520133) (lf 13087506460)) (node (lf 15101075617) (lf 40136939708425) (lf 1144045712696787118) (lf 123158187999296))) (node (node (lf 11074084997) (lf 1433647) (lf 14027432081) (lf 1157564758855778496)) (node (lf 97316511015049) (lf 16711688373) (lf 6510321741) (lf 3244363)) (node (lf 118209782145159) (lf 1597507) (lf 9003074083391570215076) (lf 548899)) (node (lf 3557138469) (lf 1044949476249731208) (lf 679987) (lf 876611))) (node (node (lf 11208302727) (lf 35737416622097) (lf 14430134419) (lf 3178773)) (node (lf 14161240211) (lf 532533) (lf 1008927826794610844) (lf 3162479)) (node (lf 1946378261) (lf 55531042021381) (lf 860233) (lf 17046683683)) (node (lf 3154436103) (lf 1925339) (lf 1728691) (lf 117661971955796))) (node (node (lf 9731907719) (lf 3557187603) (lf 1761367) (lf 3227941)) (node (lf 117108525670547) (lf 69823216672815) (lf 436900847076114464) (lf 9664225296)) (node (lf 1318945) (lf 1630279) (lf 1925347) (lf 12214362166)) (node (lf 57177155076104) (lf 5436465223) (lf 2056315) (lf 136354475212896))))) (node (node (node (node (node (lf 155653) (lf 139653278580836) (lf 155653) (lf 155653)) (lf 483373) (lf 5302181903) (lf 8523833403)) (node (lf 13490004101) (lf 12282405043) (lf 51682885648406) (lf 3195179)) (node (lf 14295408773) (lf 12953575611) (lf 123709890896033) (lf 123154966773776)) (node (lf 1297089471455658000) (lf 4899528711) (lf 13429720636300764741676) (lf 123157516910646))) (node (node (lf 1597587) (lf 7315267629) (lf 53331750395921) (lf 1153061709118554302)) (node (lf 11745239183) (lf 34088551858198) (lf 14832853147) (lf 3350935)) (node (lf 1499287) (lf 4362592305) (lf 486445941139456068) (lf 125354795368476)) (node (lf 15100813457) (lf 468418346611163144) (lf 1153052362330144976) (lf 139650862661696))) (node (node (lf 13221666949) (lf 7449468967) (lf 8265082710607389065360) (lf 3252619)) (node (lf 7674638256168252850316) (lf 8254906427) (lf 123709890978005) (lf 3211601)) (node (lf 1269787) (lf 1614019) (lf 60480119652422) (lf 14227767331)) (node (lf 6778298373) (lf 876623) (lf 2007251) (lf 16644595832))) (node (node (lf 13355901063) (lf 106114751783057) (lf 51132995510293) (lf 3211543)) (node (lf 46732801122323) (lf 434221) (lf 69825498701903) (lf 3309935)) (node (lf 8117288054694580748428) (lf 125907840344261) (lf 16712016101) (lf 13087703092)) (node (lf 3691372583) (lf 7315529805) (lf 16443547829) (lf 136353669906516)))) (node (node (node (node (lf 548871) (lf 17047576702) (lf 548871) (lf 548871)) (lf 876603) (lf 4058707078566841466894) (lf 1007725)) (node (lf 9887797121271134789636) (lf 1482805) (lf 118211594469526) (lf 3326251)) (node (lf 117110136348821) (lf 12953575599) (lf 1153045214430625952) (lf 139647641436176)) (node (lf 12953329821) (lf 118211393167559) (lf 1067481769849749676) (lf 136351656640566))) (node (node (lf 2483101701) (lf 892973) (lf 123709085573321) (lf 141304358969569)) (node (lf 13892968591) (lf 105015642742935) (lf 53332555817045) (lf 3260741)) (node (lf 14429905047) (lf 12953575601) (lf 125909316706469) (lf 139648446742556)) (node (lf 417827) (lf 110514274869385) (lf 1153052362061512880) (lf 14228676692))) (node (node (lf 1543577607) (lf 12819243183) (lf 5704933395) (lf 3326211)) (node (lf 1543675923) (lf 4362559517) (lf 123709890928797) (lf 3293535)) (node (lf 14698127515) (lf 1613893) (lf 60479716769830) (lf 15033720928)) (node (lf 125906229502117) (lf 1679555) (lf 2023635) (lf 117661166649416))) (node (node (lf 1140924423) (lf 12953460909) (lf 50583239688212) (lf 3326231)) (node (lf 46732801122309) (lf 1564735) (lf 12913288357932669026382) (lf 3219847)) (node (lf 12819062927) (lf 125907571875973) (lf 1925227) (lf 123157382692916)) (node (lf 95668720124038) (lf 14027432133) (lf 17114783959) (lf 14362173526)))) (node (node (node (lf 1106053) (lf 1433763) (lf 16040714439) (lf 2089087)) (node (lf 112711552868493) (lf 29140413874196) (lf 1108003719927611542) (lf 3227955)) (node (lf 47832446984211) (lf 140200551866551) (lf 827491) (lf 100066027552796)) (node (lf 1843361) (lf 963883583311200390) (lf 13503584176538449985582) (lf 109964048269376))) (node (node (lf 4630814725) (lf 15906218149) (lf 123709085556937) (lf 17249018081)) (node (lf 2951623176328392572936) (lf 1581239) (lf 53332555767885) (lf 3342663)) (node (lf 12282159239) (lf 17248559281) (lf 9003074085041039229092) (lf 12215148598)) (node (lf 1466531) (lf 936859236700815496) (lf 1007667) (lf 15033983072))) (node (node (lf 4765048839) (lf 1450033) (lf 14698586323) (lf 3227913)) (node (lf 3422740499) (lf 483357) (lf 1008927827197329564) (lf 3244397)) (node (lf 981886983818403986) (lf 55531042054213) (lf 860261) (lf 1925283)) (node (lf 1026919682161262724) (lf 1794255) (lf 2056371) (lf 15772221512))) (node (node (lf 4899020805) (lf 1466419) (lf 1098995421161226388) (lf 3293473)) (node (lf 12147925139) (lf 69823350956087) (lf 53332690051153) (lf 98965710602256)) (node (lf 104464343318670) (lf 7822338331541218279556) (lf 1007723) (lf 136351522422836)) (node (lf 7046733833) (lf 15906480325) (lf 16712130793) (lf 125359358771296)))) (node (node (node (lf 1204359) (lf 1053944579064430754) (lf 1712209) (lf 69827176415294)) (node (lf 918828891648401540) (lf 34638307680279) (lf 8255168603) (lf 3162431)) (node (lf 1237139) (lf 17114325175) (lf 59930162520101) (lf 109961632350236)) (node (lf 10805813393) (lf 44535120437257) (lf 16040927441) (lf 125357211287616))) (node (node (lf 13221568645) (lf 3288719399) (lf 15101206729) (lf 3162371)) (node (lf 114908697059465) (lf 2039989) (lf 53332555702301) (lf 3260747)) (node (lf 1237141) (lf 565315) (lf 9003074085041038983332) (lf 1335363)) (node (lf 3020201989) (lf 647245) (lf 67076786634802) (lf 1925187))) (node (node (lf 13355786375) (lf 4362477613) (lf 14698569875) (lf 3227925)) (node (lf 7748434236364146507923) (lf 4362444829) (lf 53332690034775) (lf 3211631)) (node (lf 2214830101) (lf 97926090784102505085681668) (lf 66527500738633) (lf 17046986878)) (node (lf 385063) (lf 1053962173398220994) (lf 9224480056518695862450) (lf 123159530176596))) (node (node (lf 110510650499207) (lf 3959873587) (lf 52232641470535) (lf 3260709)) (node (lf 117110136283283) (lf 11732417495893935570990) (lf 53332622934048) (lf 13087408144)) (node (lf 53328528777233) (lf 47834058006599) (lf 2056427) (lf 13087719478)) (node (lf 57177826181128) (lf 6376005711) (lf 1040507) (lf 139653010145376))))) (node (node (node (node (node (lf 286725) (lf 16643981419) (lf 286725) (lf 286725)) (lf 385059) (lf 7449862223) (lf 17114816731)) (node (lf 13490069641) (lf 12550840499) (lf 47834259308566) (lf 3244331)) (node (lf 14295670933) (lf 140200686117051) (lf 140752589652176) (lf 125353990062096)) (node (lf 1297089473536073756) (lf 5839118407) (lf 15906676941) (lf 125356540198966))) (node (node (lf 873787397950718084) (lf 368677) (lf 53331750363153) (lf 1153061708850118846)) (node (lf 13892722831) (lf 30239925518358) (lf 14698569883) (lf 3178821)) (node (lf 1761431) (lf 4362592289) (lf 486445941139456036) (lf 10469859356)) (node (lf 15101075617) (lf 468418346611146760) (lf 1153052362330144944) (lf 13422362691))) (node (node (lf 13221798021) (lf 4228243471) (lf 1728595) (lf 3260675)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 123709890977949) (lf 3293521)) (node (lf 1270046982634954770) (lf 1630403) (lf 60480119652390) (lf 14228414548)) (node (lf 55528894341157) (lf 876635) (lf 2007219) (lf 17046683715))) (node (node (lf 13356032135) (lf 12953460911) (lf 50583239802948) (lf 3227927)) (node (lf 29139004465157) (lf 434205) (lf 69825364451415) (lf 3342703)) (node (lf 990879889489084564) (lf 112713432342661) (lf 15638241481) (lf 109963242962996)) (node (lf 3691307015) (lf 6241755205) (lf 16443416757) (lf 139652204838996)))) (node (node (node (node (lf 286739) (lf 139654620758136) (lf 286739) (lf 286739)) (lf 10994736881380318609442) (lf 14027448519) (lf 1007709)) (node (lf 86321394720901) (lf 3557187621) (lf 135254360342678) (lf 3178801)) (node (lf 117110136283269) (lf 140200686117039) (lf 140752589553824) (lf 10469269532)) (node (lf 15100813469) (lf 118210990497927) (lf 1957999) (lf 139650191573046))) (node (node (lf 4630585349) (lf 11879686309) (lf 14027448521) (lf 17249067233)) (node (lf 927837190414786694) (lf 9076653868811560468630) (lf 6510321755) (lf 3293509)) (node (lf 12282159251) (lf 17248559295) (lf 128108474179749) (lf 12080021539)) (node (lf 811043) (lf 128107132035271) (lf 1153051262549885104) (lf 14362001475))) (node (node (lf 4764803079) (lf 16040452263) (lf 6107619411) (lf 3350935)) (node (lf 1812111379) (lf 532539) (lf 123709890863261) (lf 3318163)) (node (lf 12550627475) (lf 46734412161093) (lf 1908841) (lf 15301640227)) (node (lf 125906229436549) (lf 1794253) (lf 2023603) (lf 123158724870216))) (node (node (lf 4899020807) (lf 11879686289) (lf 1098999269653364932) (lf 3293467)) (node (lf 10182836931262867980292) (lf 35738356244535) (lf 12913288357932668993614) (lf 85771570872336)) (node (lf 855771900466610318) (lf 125908377247941) (lf 893035) (lf 125356405981236)) (node (lf 2617548809) (lf 14832771277) (lf 17114783927) (lf 15772336214)))) (node (node (node (lf 1204357) (lf 1925295) (lf 13893165199) (lf 69826438225983)) (node (lf 95118293049477) (lf 12148056213) (lf 1794139) (lf 3277107)) (node (lf 47832446984199) (lf 17114325179) (lf 1053967672365564066) (lf 105563585773596)) (node (lf 12953329809) (lf 1646665) (lf 17114718415) (lf 116561118134336))) (node (node (lf 9463472261) (lf 15906218125) (lf 14027432137) (lf 17249018049)) (node (lf 2951695242168969052172) (lf 2039991) (lf 6510321749) (lf 3162443)) (node (lf 14429642887) (lf 17248559265) (lf 8707908163813707907236) (lf 12885426211)) (node (lf 1859747) (lf 1044945627757707400) (lf 811091) (lf 15301640259))) (node (node (lf 9597689991) (lf 4362477615) (lf 14295916691) (lf 3293449)) (node (lf 5570224147) (lf 4362510381) (lf 1008927827197264028) (lf 3309933)) (node (lf 1286173) (lf 46734143692805) (lf 8121032777) (lf 16643981347)) (node (lf 1368103) (lf 1925327) (lf 1859795) (lf 136352864600136))) (node (node (lf 4899086345) (lf 3691421747) (lf 9003002017000365523092) (lf 3178789)) (node (lf 14295408787) (lf 69823350956079) (lf 53332689952801) (lf 100065222246416)) (node (lf 104464343285902) (lf 8412634141899923931268) (lf 1941739) (lf 139650057355316)) (node (lf 26390829498376) (lf 13758931085) (lf 17249018089) (lf 15033262176)))) (node (node (node (lf 1335431) (lf 1417261) (lf 53331750412361) (lf 1153061709118619886)) (node (lf 918828892453707908) (lf 30239992635415) (lf 4501428942933745877018) (lf 3211583)) (node (lf 12282159251) (lf 17114325167) (lf 55531981545509) (lf 116558702215196)) (node (lf 12953329821) (lf 468418346611163204) (lf 17248919785) (lf 12885778496))) (node (node (lf 11074117765) (lf 4228259887) (lf 123709085524113) (lf 3187075)) (node (lf 114908697043081) (lf 2040001) (lf 6510321693) (lf 3293515)) (node (lf 1237129) (lf 581699) (lf 7449894983) (lf 1597603)) (node (lf 6778363941) (lf 745549) (lf 2023669) (lf 1597547))) (node (node (lf 11208351879) (lf 3288702993) (lf 1744981) (lf 3277077)) (node (lf 1220629) (lf 532525) (lf 69825498701915) (lf 3244399)) (node (lf 1946329101) (lf 97926681079912863791333380) (lf 8121032805) (lf 100067638165556)) (node (lf 3691307015) (lf 1679437) (lf 16712114405) (lf 125358553464916))) (node (node (lf 13490004103) (lf 3691405331) (lf 52232641470487) (lf 3309861)) (node (lf 10537312389) (lf 96114251527134608856891438) (lf 53332622835744) (lf 109960827043856)) (node (lf 53330676293661) (lf 5302198343) (lf 1941613) (lf 109963377180726)) (node (lf 57177826164744) (lf 7449747535) (lf 1007707) (lf 15301697636))))) (node (node (node (node (node (lf 155655) (lf 16644923512) (lf 155655) (lf 155655)) (lf 483375) (lf 6375989263) (lf 17114816699)) (node (lf 900799099506311300) (lf 12148170899) (lf 51682885550102) (lf 3260715)) (node (lf 99516339626117) (lf 12953575607) (lf 123709823778976) (lf 15771762704)) (node (lf 1319069) (lf 5839052807) (lf 15906676909) (lf 12214689846))) (node (node (lf 1089541) (lf 7315234853) (lf 12396576851988690042896) (lf 1148555360443678910)) (node (lf 11745222791) (lf 34088551759894) (lf 1126020867820241050) (lf 3195205)) (node (lf 12282159239) (lf 4362477601) (lf 468429893160960036) (lf 15771861020)) (node (lf 303139) (lf 114912455614661) (lf 1071986469257216176) (lf 13423370312))) (node (node (lf 7231862348606289805445) (lf 7449600047) (lf 5839167571) (lf 3293443)) (node (lf 7674638256168252833928) (lf 1126004372998078618) (lf 121510733455517) (lf 3342673)) (node (lf 10537361555) (lf 1728707) (lf 57181181886502) (lf 14362001443)) (node (lf 88255274414894044026257412) (lf 12175328519692063703106) (lf 2056439) (lf 17047249022))) (node (node (lf 7305658333200028598407) (lf 11879702673) (lf 50583239802900) (lf 3277079)) (node (lf 46731190509573) (lf 368669) (lf 69825364418639) (lf 3252619)) (node (lf 990879889489035404) (lf 125908377215173) (lf 16712016073) (lf 116560312827956)) (node (lf 819750800901554310) (lf 7315497029) (lf 17114800375) (lf 123159664394326)))) (node (node (node (lf 548883) (lf 1433773) (lf 16040730831) (lf 893021)) (node (lf 95118293082253) (lf 3557187605) (lf 1108003719927611542) (lf 3244337)) (node (lf 7822230220957683957892) (lf 17114341567) (lf 1153045214430625952) (lf 10940022812)) (node (lf 1319057) (lf 118211393151111) (lf 8523735119) (lf 12885450816))) (node (node (lf 2483200005) (lf 11879686285) (lf 15101206735) (lf 17249067201)) (node (lf 1187857) (lf 12953510069) (lf 53332555816989) (lf 3342661)) (node (lf 14429642899) (lf 141300197744817) (lf 130307497435301) (lf 12080930868)) (node (lf 1351843) (lf 128106595147913) (lf 1007715) (lf 14362894422))) (node (node (lf 2617434119) (lf 12819226767) (lf 5839151123) (lf 3178761)) (node (lf 3422724115) (lf 3959857181) (lf 121510330736797) (lf 3342687)) (node (lf 14698111123) (lf 55530505183301) (lf 8121032805) (lf 15302156388)) (node (lf 810742502000967812) (lf 1925325) (lf 2056419) (lf 125357748158536))) (node (node (lf 1140924421) (lf 12953460881) (lf 990909030104334484) (lf 3178785)) (node (lf 10182981046450943836164) (lf 69823350956091) (lf 12913288357382577635406) (lf 9663963152)) (node (lf 87971266216078) (lf 117111747289221) (lf 909419) (lf 12080472116)) (node (lf 3288653833) (lf 15906513101) (lf 16577650871) (lf 136353804124246)))) (node (node (node (lf 1335429) (lf 1532067) (lf 16040714383) (lf 69827176546398)) (node (lf 112710479093893) (lf 1098977826827436180) (lf 6376104027) (lf 3178813)) (node (lf 1252030384766599174) (lf 12819292335) (lf 1876069) (lf 10469531676)) (node (lf 15100813457) (lf 44535120453701) (lf 17114718383) (lf 117660629778496))) (node (node (lf 10000343173) (lf 1062946280693858444) (lf 15101206733) (lf 17248821441)) (node (lf 79724190736521) (lf 1581237) (lf 53332555767837) (lf 3195211)) (node (lf 14429905047) (lf 1153027620231053472) (lf 9003056068993060733092) (lf 12886237248)) (node (lf 1351717) (lf 1044949476249747592) (lf 811059) (lf 15302418532))) (node (node (lf 10134560903) (lf 3288719377) (lf 14698602707) (lf 3244301)) (node (lf 10403094675) (lf 4362510365) (lf 995415378645057692) (lf 3342701)) (node (lf 2214830107) (lf 55531042086981) (lf 991337) (lf 16644333688)) (node (lf 3691372583) (lf 1794243) (lf 1859763) (lf 139651399532616))) (node (node (lf 9740205138888510980100) (lf 3959857203) (lf 1098999269653250196) (lf 3195173)) (node (lf 99516339626131) (lf 69823216705591) (lf 53332622934096) (lf 105562780467216)) (node (lf 104463940632718) (lf 8412670172895966150788) (lf 1958123) (lf 105565330604086)) (node (lf 57177826181156) (lf 1695823) (lf 1153058410315284712) (lf 15772418144)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 53331750412305) (lf 9445881521099734106302)) (node (lf 1171471) (lf 34638307581975) (lf 14832853203) (lf 3277119)) (node (lf 14429642899) (lf 9371810785588751548590) (lf 59930430971973) (lf 117658213859356)) (node (lf 15100813469) (lf 360328107062231048) (lf 17248886961) (lf 15772155968))) (node (node (lf 13221601413) (lf 7449485359) (lf 14027399313) (lf 3195139)) (node (lf 6493974569610265067656) (lf 136352328237236) (lf 6241820749) (lf 3342667)) (node (lf 1220745) (lf 680003) (lf 7449894951) (lf 13422362659)) (node (lf 3557072901) (lf 647235) (lf 2056437) (lf 1925315))) (node (node (lf 13355835527) (lf 4362477585) (lf 51132995625029) (lf 3293461)) (node (lf 29139004465171) (lf 532509) (lf 53332690001999) (lf 3260783)) (node (lf 121506572230805) (lf 97926681115943859833552900) (lf 7047258185) (lf 105565196386356)) (node (lf 450599) (lf 5436448837) (lf 16712114389) (lf 14227955796))) (node (node (lf 9731907717) (lf 3959840787) (lf 52232641372183) (lf 3326245)) (node (lf 12147990677) (lf 11732696719620923932718) (lf 53332488618016) (lf 116557896908816)) (node (lf 53330676293649) (lf 5839069255) (lf 7315693645) (lf 116560447045686)) (node (lf 385069) (lf 6375989319) (lf 1007675) (lf 15772450916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202407c37f0901 0x186a408c38509be 0x111c24148138bf6 0x205e1188160902b) (w 0x206630885b108c9 0xc16182830d0435 0x26a186c5b10c35 0x17ac244481b87ea)) (q (w 0x151c2db82a4903b 0x20861bf8486903f 0x14d629a85c10a75 0xbe429dc1d70541) (w 0x19043218685041a 0x94405648238022 0x172c2e8861c84a3 0x11dc2e1846e904b))) (q (q (w 0x11de2e8847088df 0x119a413c2750545 0x17ac2464829888e 0x582416c1251057) (w 0x92417c14701ee 0x1242418c11b0242 0xe2c245c48b0b96 0x4341b484728923)) (q (w 0xc0c185821a821b 0x20ce28985428607 0x1ada41ac10508e1 0x177c2fb48378dd6) (w 0x20ee31885089073 0x86a41ec1930281 0x16d4293483f863a 0x12042d886169083)))) (q (q (q (w 0x20d62f288349087 0x186a422c38d0915 0x198c08b484785e6 0x212e0c3816c9093) (w 0x213638881050e39 0x11ba427c6630231 0x61c0b7436186c2 0x214e21d850e90a3)) (q (w 0x19a242ac2750525 0x4143f246498c92 0x1b3435e46698eea 0x215e10683c70d12) (w 0x100e20184091085 0x1a2a204c38d0049 0x11c2345c20d0c9a 0xc3c0ba484388a2))) (q (q (w 0x216e0c3814090b3 0x1d9a332c6e70cc9 0x213642680ff0202 0x86a335c64d0cd5) (w 0x1f0c012485d845a 0xe3424747c38eae 0xc4e189821a90bf 0x21863b581a50ebd)) (q (w 0x1e62204c3450811 0x11a2431c19f033a 0x67c0a04865888e 0x21a6300861a90cf) (w 0x832435c5b908d1 0x64c28646898d12 0x21be251850890db 0x20c242cc19910b1))))) (q (q (q (q (w 0x21c609287490f5e 0x20c63d587451061 0xd82439c4a10bb5 0x2140a04875899e) (w 0x21e61b8847290ef 0x1d9a43dc4510919 0xaec3ae487d8576 0xbcc150487f856a)) (q (w 0x220e1b385369103 0xa82442c4350771 0x1384240488785d6 0x222e0db81f69113) (w 0x211a446c6290bed 0x223e27088810b66 0x1902448c17f09f9 0x4434288938dce))) (q (q (w 0x4444986b8912b 0xcc0fc4893878e 0x226637386b8912f 0x12d444dc35308c9) (w 0x227e2238888913b 0xa82450c17f09fd 0x70429348a384ea 0x5bc162831e914b)) (q (w 0x1934325431f82ea 0x193614380da8c97 0xe7a453c0dd08d5 0x16d429148a980d2) (w 0x2041dc48ab88ca 0x22be0e081f6915b 0x33623380cd0289 0xcda458c2f31145)))) (q (q (q (w 0x15f42d148b38316 0xa8245ac5fb0c22 0x157c29348b78b66 0xd4c3c948b98382) (w 0x181c10d48bb8f36 0x22fe2fd8610917b 0x190632186410021 0x14c2321c5b908cd)) (q (w 0xd4c23548c18bba 0x190e32182929187 0xa9a462c14902e1 0xd4c3b648c78222) (w 0x1a2c37248c98eca 0x1e141a9877c9197 0x233e1f38610919b 0x13fa44ac8950419))) (q (q (w 0x1a1410648d1884a 0x234e2db82a08d0b 0x235623385b10c21 0x148a46bc5b30c21) (w 0x1ae41e348d98b5e 0x236e314880a8d73 0x2376302814b094d 0xa5a435c86b0525)) (q (w 0x16cc30d48df84e6 0x238e259846491c3 0x18ee31e863b0021 0x13ea31ec4b708cd) (w 0xc6c31348e5896e 0x22f62bd88bc91cf 0x1212474c34b08c9 0x9d415248eb888e)))))) (q (q (q (q (q (w 0x23be0a3816491db 0x2242478c26d0185 0xdc42374891884a 0x23d60a380da91e7) (w 0x115414480f981f2 0x23e618a862691ef 0x59247dc07f0181 0x51c0b648fd8296)) (q (w 0xaf416c87a291ff 0xf1c41b86c89203 0x23ea481c4ef106f 0x181c47c48fb811a) (w 0x23e608884848c0f 0x1c2a482c2e50e29 0x6c40f34907831e 0x2426206850683cf))) (q (q (w 0x1492485c45108e5 0x20a2486c2930b6e 0x2446074890f8982 0xfbe2d583ef0b49) (w 0x244e24285b50a85 0x119a48ac0a30189 0x23c0b349178982 0x246e22b84889233)) (q (w 0x17bc0988459091d 0x1a9e37586a6923b 0x215a48fc23102cd 0x151a490c58f0b22) (w 0x16342a449238b6a 0x249e217850c924b 0x1422494c4cd0a1d 0x248c242492b898a)))) (q (q (q (w 0xb1e0a482c6925b 0x21a497c14902c9 0x1212498c09d0186 0x92c42e493386fe) (w 0x217608284728497 0x4249ac5e508a2 0x1d41d2464b8c96 0x24e61bf8548926f)) (q (w 0xc4a49dc0a302e9 0x144c2a243138632 0x24f601e81668633 0xdfc49fc5130a8d) (w 0x250e45e861e9283 0x11ca4a2c0e9122d 0x17ec30c49478076 0x252e16f87129293))) (q (q (w 0x189431085971179 0x253e16f871a929b 0xd741e388990d51 0x25462e785389133) (w 0x22f410d83150c41 0x188c2e3862492a7 0xf411881d08c47 0x94620b82508c4b)) (q (w 0x189220bc03f1035 0x6c40f44625835e 0x16662bb859883d3 0xe421c9c3450725) (w 0xd2428a4391868a 0xdde1a183768693 0xdd21b9c34306e5 0x6c40f543758686))))) (q (q (q (q (w 0x7ae2ba858a8363 0x73a0e8c1af03a1 0x6bc0e941cf835e 0x14562f4883883a7) (w 0x160a125c1af0495 0x6ac14045838ada 0xd7e19d835e8503 0xe221aec33b06b9)) (q (w 0x15bc2c94389867a 0xd6e19d835a8b17 0x220a0e3c1a7038d 0x66c47d45938bc2) (w 0x20e62f2885c9037 0x100a42ec5511281 0x15bc490440389ce 0x208e0d388229107))) (q (q (w 0x42323c6470021 0x1914008463f8c7e 0x1916340820c8023 0x832340c6830419) (w 0x1a4c140420d8d0e 0xa0634a82808d07 0xf1a343c6b5078d 0x1aec1e346938d6e)) (q (w 0x1ad635e83c68d2b 0x1a6a1e3c6bf078d 0x1ba436c469b8dd2 0x191637486448d6f) (w 0x19da343c6e90d0d 0x1bac31f46778dd6 0x1a0637586808c7f 0x194a349c6eb0d25)))) (q (q (q (w 0x1b9c32d46538dce 0x19e637386788cb7 0x1a0a354c6e70d51 0x1b8433d46838dce) (w 0x1aee37086de8cf7 0x1a42355c6e10d55 0x1b8400846918dc2 0x836370820c8023)) (q (w 0x195234ac6e10d29 0x1b3432f46558d9a 0x19b6366866c8cbf 0x1ab2339c6cd0ce5) (w 0x1b3436246ad8d9a 0x1afe36686ca8d7b 0x1ad2323c6cd0c8d 0x1a8c33f46b58d9a))) (q (q (w 0x198635186608cff 0x92351c7bf0049 0xd1c01243d187a2 0xd0e1a18024868f) (w 0x92362c7bd0049 0xd1401243398672 0xf2e1e58024868b 0x921ebc3d70049)) (q (w 0x1e9c01246cb8f6e 0x1b663d580248d9b 0x9236fc7910049 0x1ebc01246e18f8e) (w 0x1ba63bd80248dcf 0x92375c7b30049 0x1bec01247638ec6 0x9638c80248df7))))))) (q (q (q (q (q (q (w 0xf6a011c02307b5 0x641ed47198e7a 0x7e00f83da8033 0x1a8a1edc7530e31) (w 0x6d41a446a38ea6 0x1b163a886c48693 0x1b2a19cc73b0671 0x1d0436646cb8e9e)) (q (w 0x1b663a286d88d9b 0x1b8236fc7370dbd 0x1d2437346e18eb6 0x1ba639986e88dcf) (w 0x1d8a375c74b0dd5 0x1bc437d47198e5e 0x9638780248de3 0x14e237dc1c11219))) (q (q (w 0x15743e7470f8afa 0xd9c1dc47338ac2 0x8c3e147378aca 0x1cf64038019003e) (w 0x159421d836b0771 0x1dee1bf87648ec7 0xb643c8c2df0e21 0x20d422a83428f4f)) (q (w 0x47438c47ab88de 0xd2c23a411d824e 0x14942d78610824f 0x112c22488928f5f) (w 0x76c0f088948f67 0x9a4131821a8f6f 0x9a60ef854484c7 0xc623dec4dd10d1)))) (q (q (q (w 0xa1416347bf83be 0x6a40d381f68f8f 0x116409780da90d3 0x224e07b8147050e) (w 0xa8a47dc3e708d5 0x14642dd490d84fa 0x250606e84689243 0x13ea255c4ab08c9)) (q (w 0xc3c3c6495589ba 0x16e41514307860e 0x2566050817492af 0x151a257c4af12a9) (w 0x256e289895583be 0x20724aec10b08e1 0x8c36f495f8716 0xa924b0c019003e))) (q (q (w 0x7c370496383ba 0x119a4b2c80b0032 0xc3c19b49678952 0x25ae04780be92d3) (w 0xba24b6c1351089 0x83434f496f8d2e 0xdd24b8c2c105fe 0x11d44b9c3f5007e)) (q (w 0x25d62f2810b02ce 0x16ea4bbc5730c21 0x17ac313497984f6 0x4362f2810c92f7) (w 0x25f609781350f85 0x25fe11e823f0c31 0x260619f833b08c9 0x260e317818b12d1))))) (q (q (q (q (w 0x26162f78137091d 0x8f411d88b712fd 0x25a63178968916f 0x1a3613086450d19) (w 0x1b024c3c0310a51 0xbdc15046c18d0e 0x6dc46f498984f6 0x262e2b8852491bf)) (q (w 0xa824c6c5b70a8d 0x15b44bb498f847a 0x6a40d381f892ef 0x15fc1ab88aa9323) (w 0x26560ca89689327 0x15fc1ef88d90c21 0x146e28d85ba91b3 0xc624cbc0510a8d))) (q (q (w 0x14924ccc23f0476 0x10142a1499b8a26 0x265a4cfc3ff133b 0x144c2914997809e) (w 0x261e0e189869343 0x268e2b9856f0c2d 0x186a4d2c5af0c2d 0x185a4d3c2ef0c06)) (q (w 0x26a627184fd07fa 0x146a4c5c56d1315 0x1141a1451b8c12 0x14a630785289357) (w 0x26aa4d6c02f03f1 0x1e7c4b049ab835e 0xf7c1f188aa92c3 0x26be1bc848a9157)))) (q (q (q (w 0x148a4d8c4e30c35 0x18624d9c56d0ae2 0xfc426a49b58c06 0x10c406149b788e6) (w 0x75415649b9814a 0x26f601183449377 0x26fe1ef83e31031 0x62c4a6826b066d)) (q (w 0x160a4e0c62f061e 0x8ac4e1c6b50daa 0x189c1558492938b 0x271e2be85ac8557) (w 0x1a224e4c2dd1129 0xca24e5c25504b6 0x7c37349cd85ea 0x273e3f680230032))) (q (q (w 0x13fa4e8c69f0601 0xbc419449d38842 0x275e2e7862693ab 0x17bc1c68139091d) (w 0xe34228881c93b3 0x12342228464903b 0x269c42b49db86a6 0x5660ac849c93bb)) (q (w 0x122a4efc44908c9 0xc144a649e192fa 0xc144a149e38c5e 0xc16317826b04ca) (w 0x12224a1c5130a4d 0xf8c30849e5904a 0x9bc0ca833693cf 0x1efc2008546832b)))))) (q (q (q (q (q (w 0x27a60ef85130aa6 0x27ae21684350e79 0x11c423983f106e9 0x5600a80fb13db) (w 0x10c426a81890181 0x204a4f7c3d3014a 0x12f427d49f185e6 0x138c26e86b493e7)) (q (w 0x27de12a89d493eb 0x13f24fcc5b31101 0x112425549fb883a 0x27f613d82a08957) (w 0x25924e9c4b313a5 0x20224b2c80b0046 0x12d427d49ff8c32 0x280e2a9895a9403))) (q (q (w 0x86a211c42309fd 0x124a132c26b04ca 0x26f2502c11106f2 0x4324dec38b071a) (w 0x17f43084a0788a2 0x10fc04083b69413 0x6a40d588809417 0x1ec21f83b6941b)) (q (w 0xd262bc834880f7 0x283e1db803b0761 0x7da508c0fb08e5 0x28560db8a1383be) (w 0x122a463c8c70915 0x185a50bc38d0272 0x2440b34a198bf6 0x22362f3888c9437)))) (q (q (q (w 0x232e0f188cb0b15 0x148a50ec9990651 0x1ea21a7c34f0afe 0x267c27e4a1f9302) (w 0x28860298388933f 0x160c1ae86ad0da9 0x119c11580311447 0x147e28f89de944b)) (q (w 0xd5e2bf83571031 0x150a29dc2f10a75 0x267c513c3fd07f2 0xcec1ce87a4933f) (w 0x104c1c84a29867a 0x13641e684d28827 0x31401a809c879b 0x5f447240358186))) (q (q (w 0x134e215850c813b 0x5c40b7824f0159 0x1366092848c849f 0x6c2515c5850b59) (w 0xd1a126c065049a 0x1a941ae4a2d80fa 0x23c0634a2f8c76 0x248e491880e9463)) (q (w 0x28ce2c381cb0a65 0x28d620e8661078d 0x217251bc451091d 0x100c2054a3983aa) (w 0x102e228846c8807 0x28da51dc36708d9 0x136c27d41398272 0x143251ec4ad146f))))) (q (q (q (q (w 0x12642334a3f8876 0x6ac1504499892e 0x17ec3e24a418352 0x29162fd85ba9487) (w 0x2602523c1df0549 0x106c1cf4a49896a 0x292e06b8338873f 0xd0419e854d12a9)) (q (w 0x293e1728716949b 0x29243d44a518296 0x1c5a52ac5df14a7 0x13044c04a5785be) (w 0x296e2cb862294b3 0x1d82525c1031495 0x1412528ca51056e 0xda42374a5d8876))) (q (q (w 0xd9c3d24a5f8212 0x298e16b871694c3 0x1d8a532c4410a15 0x10ec28347638106) (w 0x296652c87a894cf 0x295a534c19f14ad 0x2946528878f0296 0xefc19e858b0a95)) (q (w 0xb7434586e50682 0xbcc17887b90e72 0xcf4242829f05da 0x2ac0ba454b867e) (w 0x25c10d8019063a 0x51c19c8167012a 0x44438b8149030e 0x121425484b70f8a)))) (q (q (q (w 0x219406e8a1f1112 0x1eec39d833d0f52 0x149a04ac33b067e 0x1fc0a04a6b8aba) (w 0x1be40a3833914db 0x5e40be817f0e2e 0x10e400c4a6f9496 0x23405f80c7014a)) (q (w 0x1eec12f86f900fe 0x51c19c818704a6 0x29bc19482df0e2e 0x152c04a84850222) (w 0x1de4528833f067a 0x199434240958f1e 0x1ce441382c90232 0x2e007800b0f72))) (q (q (w 0x224c13989ab052d 0x1c5c2dd85e5126a 0x17ec3b087a9109a 0x22dc0058a4905be) (w 0x8843d68341067e 0x1144416400b8652 0x1f1452487a9001f 0x2e3d6800b0a97)) (q (w 0xce44d5c0fd14d9 0x5fc38b86f9028e 0x29be092817902fa 0x29bc00582f30a95) (w 0x2e3d6878f0f62 0xd0419f82750b75 0x1ec404a800a8a97 0x16f426c400b8ef2)))))))) (q (q (q (q (q (q (q (w 0x1144525809588e2 0x29c6217850694df 0x5042838069073d 0xcec19e8193024a) (w 0xcec19f89410f4a 0x621cfca6f0f52 0x49424885070866 0x29be21585068923)) (q (w 0x12463dd84910671 0x8c219c4330a0d 0xe7c3dd8a6f0922 0xcf4242439f8326) (w 0x21943d44491867e 0x20c0a080dd0206 0x22a40a04a738676 0xcec19e886501ba))) (q (q (w 0x11bc01d81409153 0x106c45487a91496 0x22a653987a50a0e 0x1a4539c5610741) (w 0x22a253ac33b067a 0x1eb40c984910222 0xe7e528800b073e 0x1c5c52c87ab057d)) (q (w 0xe7c19c80d7028e 0x188a1cfc5f10e76 0x6419c48a98b2a 0x21b252cc42f0046) (w 0x132c52b4a778c5a 0x2e3c7800b073e 0x29e63d484a91301 0x1e92005c39f0016)))) (q (q (q (w 0x6440a0808314ea 0xcf4539439f8672 0x3c5214a738676 0x1d8413a83410b76) (w 0x7045354a43867e 0x290a535c3410676 0x2c3bc8a79056e 0x29ee11981ce9487)) (q (w 0x1a42398a7314c1 0x6441cf814101b2 0x12143da81110bc2 0x292c19f833d14d6) (w 0x1eb4530c2b70ec2 0x290e0058a791486 0x11c42f08a6b0f69 0x292c53087ad08a2))) (q (q (w 0x1eb2530c2b70ec2 0xcf40888125090a 0x51c38b4a6b867e 0xcfc234839f01d2) (w 0xcf44aa439f8676 0x29ac1cf47178682 0x29843d482b70ec2 0x1ea44a0800b1486)) (q (w 0x2c19d833f14c2 0x10dc52c400b9486 0x290e1b38472873f 0xce252cca530f61) (w 0x50206bc0d70212 0x23e619f833d11f2 0x1232530c2bb0ec1 0x63c43b4a6b8bd2))))) (q (q (q (q (w 0x29e62b3888c94e7 0x11ca530c54b14c1 0x11c253ec47107e2 0x234437c49b7936e) (w 0x29fe041807f0f4a 0x17ec3e286290c41 0xb1415d87610a96 0x172c2e880d902a6)) (q (w 0x3662ef8a4b136e 0x1fc53f817f0df1 0x18a40b486209497 0x1d842a585fb0f8a) (w 0x292c0c381410576 0x2c3e0833901ae 0x5a63bc85d10b96 0x12a4237803b11f1))) (q (q (w 0xaf43c7818702d2 0xce406b84510f5a 0x1d820b4c00b0f82 0x1ed43d282bb1172) (w 0x5a4239837106d2 0x1f042ef83410676 0x1ec419c80d70016 0x294400587c101b2)) (q (w 0x1de406c81470ef2 0x35e00587c114a2 0x296206cc5590e2d 0x97c19440d781ae) (w 0xd961b2888482d3 0x21b41cfc7bb073d 0x17ec530462b8c56 0x29662fd854a91f3)))) (q (q (q (w 0x1f12530c4910f59 0x29443bc862b11f2 0x2e06b800b0f82 0x17da06bc4c908dd) (w 0x18c246462b8ac6 0x29343bc48f98912 0x4d41c7848a949b 0x36606c87a4826b)) (q (w 0x2946094848b071a 0x1de253fc2bd0f1d 0x17da528c00b14a2 0x123a540c5e90c66) (w 0x10dc2874a8380c2 0x2a1e0cf8508950b 0x22e61a0833b1171 0x2a260c9812102e9))) (q (q (w 0x7c0a980a9058a 0x26043d484c90996 0x6c3dd84a90946 0x64c28449818f62) (w 0x2c3d886331302 0x295652a888c9303 0x17ec15e88470f1d 0x29543e24a8b89c2)) (q (w 0x223a545c5671516 0x2a2c3d6488f83be 0x3644c0877914a2 0xb1441f49818ef2) (w 0x3040ba80c5045e 0x1a437c818f0142 0x28a41d0841b084a 0xcec3dd873b067a)))))) (q (q (q (q (q (w 0x1d82117c5610f4a 0xb16082810114c6 0x50241fc5e11485 0x250619d833f1282) (w 0x7a19ac3350281 0x20d41c78a7d0946 0x1d8424581050bca 0x4a43dd85fb0a96)) (q (w 0x3c3e24a4388a2 0x1de40058a531486 0x1f411787a49487 0x293c3b0422f8242) (w 0x4840a081050202 0x61c52b878e94a3 0x1ea45288a8b8322 0xcf444487c5045e))) (q (q (w 0x128c238422f867e 0x292411744a5894a 0x1f040058a430f5a 0x174447c422f9302) (w 0xb143d44a438b8e 0xcec06e8865058b 0x502546c96d0f5a 0x64c03e8a8d0242)) (q (w 0x2a36005822f0f62 0x2986088812914c1 0x29d40a089410589 0x1e940c982c594c2) (w 0x1f0411787b1151a 0x293a4a0c00b1302 0x11a43b087a90202 0xcfc0a080dd056e)))) (q (q (q (w 0x29d40d28a610676 0x1f40d28a5094c3 0x7a528ca610f4a 0x20ec266886d0856) (w 0x6943dd863110de 0x21be52c87c48857 0x1e9415b87610856 0xadc087442b94c2)) (q (w 0x294421581210282 0x69453087a500fa 0x287a215c0130036 0x1e3a528c4a90996) (w 0x8bc3d889410856 0x1de400589810f82 0x8be00f839e8017 0xe7e082836708dd))) (q (q (w 0x141a215c1930a1d 0x297431b878f14d2 0x106c51449418876 0x1e942aa81930a0e) (w 0x116406d49419282 0x260608f80f3050e 0xfb421787bb045d 0x28a65288a56845f)) (q (w 0x287c261822f0a19 0x64c514878f0c6e 0x20fa117c9410952 0x1a40a0494188aa) (w 0x28a62078622943f 0x15420880bb049d 0x291205dc16f0282 0x1432522c341067e))))) (q (q (q (q (w 0x6342834a51834a 0x22344374a57899a 0x67c531878e94bb 0x1d8411787c1057a) (w 0x8bc3e0850d0576 0x8be11787c10c66 0x36247cc45711f1 0x36611787790876)) (q (w 0x21ba117ca5d0ef1 0x20b43e2486f8c52 0x1d8411785c314b2 0x8be2b387790576) (w 0x295452cc88f0f89 0x1eb42b380d90f62 0x8be53f8779045e 0x1de415d886f0ec1))) (q (q (w 0x177445c87b490df 0x21bc15d87610bee 0x8be11787a5149a 0x1de411785e714b1) (w 0xaf43c780d90f62 0x1eb428a8a52845f 0x1ec4526886f045e 0x244063422f81b2)) (q (w 0x10b42d545158872 0x21be32d86988b57 0x22e6094811f0671 0x123c06d838d0671) (w 0x232a247c00b1172 0x17fc49f8543038a 0x153c52285bb0a4e 0x1ce419f83bf067a)))) (q (q (q (w 0x1f041a0833b0f72 0x7163bc8275045e 0x21e21a0c2d90f1d 0x17ac24688b90206) (w 0xd021dfc5e108a2 0x61c5274341861e 0x1244088834102e2 0x2c1df87ad0683)) (q (w 0x1de42a585fb0f8a 0x1e3a1dfc1c50f6a 0x1e9419c82b7058a 0x8bc3e0883f06e2) (w 0x2c4c08451020a 0x4940a042c5926a 0xdd403e83388e73 0xb1616287390076))) (q (q (w 0xb1239cc07d0281 0x29f449a800b1302 0xb1608285e508a2 0x43445c88450671) (w 0x63c37c84250f4a 0x2604162817909fe 0x3643d8800b08a2 0xce422a864c821b)) (q (w 0xc3c02a878f1496 0x2a2c0b8816f0282 0x222424887c50222 0xcfc19e810d0f5a) (w 0x41406c87b10016 0x15625483bf0ec2 0x12a402a84650f51 0x1ea202ac33b067e))))))) (q (q (q (q (q (q (w 0x29243d287b5073e 0x3643d885610aba 0x43602a822f0f82 0x1192162c7170ef1) (w 0x43416243bf896a 0xda42e2848e821b 0x114402a846f08e2 0xd9c0e287b4891f)) (q (w 0x8bc2aa87c0838b 0x217c19c422f858a 0x123c08180f51172 0x1ea4228822f0f4a) (w 0xb1606c87b11492 0xb142de81c508d9 0x29243d4805508a2 0x3643d8810d0ec2))) (q (q (w 0x1f1202ac22f0f4a 0x1eb42a585fb0682 0x2c086876100aa 0x414421400b8ef2) (w 0x3661b3840a80ab 0x14c2086c4570919 0x170c2ea853714f6 0x1e3c16c8760838b)) (q (w 0x8be00582b30562 0xab2162c0f51281 0x90c2c543398bde 0x102e2f688e68683) (w 0x73a247c5ef10f5 0x161c29944918462 0x17b418d82ac8a97 0x20604083b28c9b)))) (q (q (q (w 0xec450783f306ed 0x22f418a87c686ef 0x9b4133821b07e7 0x3c407e86d88df3) (w 0xbb406588948e2f 0x14ee150853b054a 0xfa61f48497078d 0x1de617b82f910ad)) (q (w 0x192a3d2c045039d 0x3623dac0e301d6 0x17ac48d40d98bc2 0x1f1e090885a8f73) (w 0x258a421c0f508e5 0x1a243238845822a 0xa94029848490bf 0xb643964879822a))) (q (q (w 0x22e6172870c90f7 0x151a45ec4470b75 0x232e0d681a906fe 0x193a48dc17d13e5) (w 0x100403b858b0d6e 0x232c2a2854704be 0x169a35bc86903f2 0x114441f49418876)) (q (w 0x6a42ab86b69303 0x6b40d38009000a 0xf9c1ce4009840a 0x27ce2e884928d6f) (w 0x6ac45e4a458c4e 0x138430b48bd835a 0x12d44144a4b8bf6 0x1d545068008949b))))) (q (q (q (q (w 0x2615887310576 0xaec527c5570ea9 0xde42f58a4494a7 0x1d6408882eb0b1a) (w 0xa9452085450a8e 0x6ac0d48a53141a 0x1d1c1588731035a 0x132c41a40098012)) (q (w 0xadc39a475988a2 0x44424940098012 0xe5e1cb84f6941b 0x2439681011171) (w 0x14942bf835a9173 0x6b40d380050a4e 0x157415e875494a7 0x3bc32e86ab14a6))) (q (q (w 0xb6417287350526 0x69c00680050356 0x20fc3a680090e5a 0x1aae3a188b90e7e) (w 0x2644434807504c1 0x80415e87550ac2 0x19743488735040a 0xb6414982e501de)) (q (w 0x69c00680050d56 0x2439685bb088a 0x21ea100c1ab035a 0x16542d546918012) (w 0x1aae16c87348b57 0x1cc434d82ff1481 0xb9407782b30cb2 0x3400281ab0526)))) (q (q (q (w 0x1cb41048205034e 0x1a4439a85fb0012 0xaf4355400d8402 0x1512100c0090e5a) (w 0x1aec1ae83bb0b16 0x149434e869f0d4e 0x183430582ff08ca 0x6a445e86910bf6)) (q (w 0x8140d681a7000a 0x155c00684470412 0x8043aa8a41072a 0x1cfc2ab88ca800b) (w 0x161008755000a 0x3634882b30e69 0x119a002c0050e62 0xa9439841ad896a))) (q (q (w 0x6ac0d481110256 0x1662002c0050e8e 0x8162d285ad081e 0x1cd2104c04506e5) (w 0xbac12983231166 0x68c220850c881f 0x11bc2f089728d23 0x21a234dc47102ce)) (q (w 0x1cc4520840f0aae 0x1d54172870d001a 0x36004872d0402 0x1bba100c201149d) (w 0xb5c12f870d0336 0x1419a81410e6a 0x264403481a903ee 0x6ac006829301ba)))))) (q (q (q (q (q (w 0x8040d380090e5a 0x262288a6a800b 0x24fa006c5e500a9 0x153c18c40558a9e) (w 0x6a61378994834f 0x4e20d5c5e11475 0x15b41f441398bde 0xcd62a7899a8403)) (q (w 0xd5a00ac5e50029 0x4143d54357897e 0x103e2a987be87d3 0x27ba355c5531285) (w 0x17bc15546bb8792 0x5622a80148557 0x22aa377c4bf1325 0xf8446c470d87c2))) (q (q (w 0x1cc625f89be8e5b 0x229239ac1c110a9 0x1d0e2a7873f8a26 0xb0406589971129) (w 0xa940fb8293047a 0x140ef82751146 0x1d3611081f68e8f 0x7da3a3c1df0e8e)) (q (w 0xa414947559332 0xa6400582750e8e 0x77c2a9874783f2 0x15bc3d5c1c10a26) (w 0x111c40747bf881e 0x3ac07382e890d3 0x2256223889a90f7 0x2992452c005145d)))) (q (q (q (w 0x77c42e48ab8c5a 0x22e616089fc9167 0x8f445ec8d30a89 0x14b41ba48cb847e) (w 0x150a296ca7d008a 0x111409348d386fe 0x1b82093c481073a 0x43a46cc129023e)) (q (w 0x13aa49fc01b0026 0x124a4c8c6930d92 0x54a4c9c5eb08ae 0x5de0ba8177030e) (w 0x26561e384b108c9 0x2666089827d0549 0x26fe25f88cf08c9 0x119c23280311391))) (q (q (w 0x196407649c9800a 0x71a4f7c0050c76 0x19d40e34a2f843e 0x29060bd84fe9477) (w 0x293e090811b0dd5 0x7c00c80230de1 0x4544f74a538e0e 0x17ac2494a558226)) (q (w 0x297621b892894b3 0xa8c150804f0231 0x15c02d848a94c3 0x16e1b4808080af) (w 0x215a040c9670a0d 0x259e00284e509ce 0x11d22adc55b0739 0x13ea2e0c5c10baa))))) (q (q (q (q (w 0x220a531c4fd07c2 0x143db4883800a 0x18ee002863a8f6f 0x18fa008c0050021) (w 0x143d9463f800a 0x192e002864a8f67 0x191a320c0050c81 0x143444647800a)) (q (w 0x1a2e002868a8d13 0x1912342c0050d09 0x143404645800a 0x836002820c8d03) (w 0x215a4eec00513b9 0x144e54857800a 0x1a36002868c9397 0x14ea4b8c00512e1))) (q (q (w 0x143bc453b800a 0x1ed600287b48ef3 0x215a002c00510bd 0x15942c9485f883a) (w 0x1b7632086dc94cb 0x8ce119822d0b4d 0x1baa327c63b0c9d 0x1fdc0118019003e)) (q (w 0x29ae32583c694d3 0xa442354a7587f2 0x16dc2a24a7b896a 0xbe44514a7f854a) (w 0x4c42464a8b83c6 0xa4a098c4590bde 0x6942874a8d8382 0x8d611a81668a1f)))) (q (q (q (w 0x2a3e09480570281 0x122a247c12b091d 0x90c4514a918722 0x12c43bc88571292) (w 0x2a4e17182d1097e 0x2742424c63f1091 0x32c4f749d1841a 0x2a5e20e87b2952b)) (q (w 0x2a6626f84db0d71 0x38454dc34d14d5 0x111c487846501ce 0x11ba54ec38106f6) (w 0x168a54fc3690206 0x2a862ba85770876 0xf3c29882090a65 0x204a104c5790aea))) (q (q (w 0x14d43ff4aa389c2 0x2a9e03a81fc954b 0x3fc3f0890f0e4d 0xa82554c0dd020a) (w 0x77c150453f8a7e 0x2ab627088689557 0x2aaa557c1df03f5 0x220c30c4ab184ea)) (q (w 0x17ec308822b05a2 0x2ace3dd8465069a 0x14c255ac5c30925 0x15e42ba83670bc2) (w 0x14cc15c87a4956f 0x8442ee85631182 0x13fa15cc5790aea 0x29a4393817b096e))))))))) (q (q (q (q (q (q (q (q (w 0x1f841ec83cf07aa 0x2ae626881669183 0xa5420d8aa11182 0x14cc2d182090f4a) (w 0xf641e785770422 0x1e22104c5790aea 0x7ec460c1df0566 0x159455dc7d300ea)) (q (w 0x294c10884170412 0x8261e783d907aa 0x15940db8aa70fa5 0x824553c5310a72) (w 0xf5452985790aea 0x2a9a104c3cf07b2 0x294c2bc857504a6 0xf3c1ec83d504de))) (q (q (w 0x4e448e86a2954f 0xde41bf8789139e 0xf3c0fd83a103be 0x1f4c03a83d907aa) (w 0x2a9c1a5836706e2 0x94c19983310412 0xf641ea826f14a6 0xae44038557079e)) (q (w 0x138426c89ce8413 0x106c53484b509ee 0x15dc2b285a31542 0x15d41ec83d5079e) (w 0x15ec30f880b1576 0x17843f083330aee 0x155c10485bd0b86 0x9bc52982b9100e)))) (q (q (q (w 0xf641ea83cf04a6 0x188a104c7ff0656 0xadc3b842b98aee 0x294e07a86a28663) (w 0x1a22534c1df115d 0x23040fb4aa185a2 0x8242a982530382 0x7043b842098662)) (q (w 0x14cc3d285308663 0x15e42ba82110f4b 0x2a9e08984829183 0x6c031805f02ed) (w 0x18402e81769577 0xb643b8401b8036 0x82455ec79f00c3 0x176c2f287e0957f))) (q (q (w 0x15e42bd8445088e 0x2b061588abe8bb7 0x15d41a583531549 0x2b0e1588770954b) (w 0x239e2bb857b11cd 0x50407e80f10689 0xb7c3934ac58336 0x2b264248484958f)) (q (w 0xa82565c2b100c1 0x3fc39348e191c2 0x294e0818a52959b 0x202a567c41b1141) (w 0x187a568c2f30c4e 0x11fc1534ad38c5a 0x15ec1758ad095ab 0x8ac2924ad18aee))))) (q (q (q (q (w 0x17ac4054ad7844a 0x187256ccad105e6 0x2b6e2bb857b0bd6 0x29a2186c30d101d) (w 0x2141db4a698aa6 0x29a415d877095bb 0x2302534c2530ffe 0x29a653485dd0576)) (q (w 0x29a653482b50f11 0x1f843ff89350661 0x6dc1a58aa50a6a 0xcc62ba81fd0742) (w 0x7b429a80550ffd 0x1e22552c575036e 0x2b7e0ef8acb9596 0x8243cf825303ee))) (q (q (w 0xdcc2f0853295c3 0x2a9402a80430ffe 0x50457081b703da 0x15d41e7833100d2) (w 0x1f4c2ab82530af2 0x201c09281a3135e 0xac405c831e8663 0x1dc439380ff0282)) (q (w 0x63c30982d905be 0x84410482710f3e 0x77c44040b9842a 0x48c49987890b72) (w 0xcc43f680b90222 0x29a43cf87f70fa6 0x854108820904e2 0x77c4c688808663)))) (q (q (q (w 0x2b862f784d8954b 0x2b8e1c4864b0d65 0xac13e847f0802 0x7dc15386190096) (w 0x27c45578881154a 0x155c2fd81df05e6 0x247403d834295cb 0x29ca03dc3b11416)) (q (w 0x8441388043026e 0xe545728789042a 0x94c104879f100e 0x22b41c686a30f76) (w 0x1ec1c681310d46 0xe5457287890ea6 0x84413884410662 0x29a440387f7042a))) (q (q (w 0x1eec12982090f3e 0xf541c98adc8087 0x4de16e885680f7 0x4cc05c48ad859a) (w 0x2b943c4804300f6 0x1fdc2208331072a 0x84413882530f76 0x1e7c5348807042a)) (q (w 0x18e42d140438412 0x8541088271087e 0x184c27885770aea 0x1ee104804314d2) (w 0x18205cc3530e7d 0x7043ff41338506 0x824099879e8507 0xcc631f884e8267)))))) (q (q (q (q (q (w 0x2204036807304fa 0x77c1798aaf054e 0x1eec23c8ac10f12 0x201c2ab807b0fa6) (w 0x94c104879f14d2 0x1dc40df81fc923b 0x1eec42482b100e6 0x16d422789970f12)) (q (w 0xdfc4078487154a 0x1f4c48e87ed09c2 0x201c2ab804300f6 0x8243cf825314d2) (w 0x1dc446082828087 0x1ee15682b10b8a 0xc6c09181330559 0x4ce021880b0bda))) (q (q (w 0x15dc220862d0b45 0x21743ff42838aea 0x16f42f585330fda 0x213a42ec5790aea) (w 0x9f42a3863f06fe 0xbac15382a10b6e 0x248a427c7890f76 0x213c31348c186fe)) (q (w 0x6dc036807310ba 0x1e240ef81f703f6 0x94c2bb857b0266 0x4ce021880b0aae) (w 0x44439380ff10ed 0xa9c0bc817d0ee2 0x94c56c83291146 0x1da42ec2090f3e)))) (q (q (q (w 0xa9c08a864f8c9e 0xe1c08a892c923b 0x1fb44cc864f1247 0x1f4c05787bb10ba) (w 0x48c03d485d8056 0x21743c485ed0636 0x4cc12981f703f6 0x202c14187f70aae)) (q (w 0x85410882710086 0x8243cf8adf0412 0x15ec2f3861c80f7 0x1ec40386290aee) (w 0x213a021c0431016 0x77c557806d00e6 0x1ee129831b0f12 0xae2099c1df1181))) (q (q (w 0x1ee021854d00f6 0x77c557885d03ed 0x94c2f682838f12 0x82410a821104e2) (w 0x187c18d8282909f 0x844138807b109e 0x94c10a85770af6 0x1ee021854d0412)) (q (w 0x1a8a141c17d1599 0x167c03d484f81e2 0x12c4308407b8086 0xbac569485d8bfa) (w 0x167e2cf8042925b 0x282e2bb82eb0c45 0x77c534c98d0541 0x10c2d0886c959b))))) (q (q (q (q (w 0x1ee03d87f70b3e 0x2a922cfc1250915 0x15342d0c125135e 0x202c104879f0086) (w 0x8243cf8acb00f6 0x2b2e071884890db 0xbcc5528ad511c1 0x15943ff48e183be)) (q (w 0x23843c44ad58fa6 0x10c2a68ac115bb 0x1ec40582090f3e 0x2b6a021c86d0fda) (w 0x1640d8407b8c5a 0x7a4032813880b3 0x19454141398362 0x79c1c882aa90db))) (q (q (w 0x8542bb857b10da 0x11442f5804307aa 0x189c443878883cf 0x7542bb857b11ce) (w 0x17b40f442ab8086 0x8542a385b70556 0xdfc2aa804303aa 0x79e3e981e70fda)) (q (w 0x65c02e82a902e9 0x1fdc13881b103d2 0x16d449988890222 0x854108837f0a8e) (w 0x79c405804303aa 0x79e3e985550412 0x8540f381390fd9 0x1d0c56141398086)))) (q (q (q (w 0xecc1a583670ffe 0x9c421f81e900b2 0x4e40d880650422 0x1661048043042a) (w 0xdcc29c85e300c1 0x6c40fb8013036e 0x15e42ba83cf042a 0x1e7c02181d504a6)) (q (w 0x1643e985550412 0x178c44585328027 0x75412985790aea 0x4c2b28abf0086) (w 0x94c45740138aae 0x1ffc2a7804303aa 0xac40f440138026 0x10c10a80130ee2))) (q (q (w 0x85415a81e88027 0x4e00988070086 0x4c2ba85770b49 0x236a02cc6350087) (w 0x1e243b881df1162 0x1e7c02182b50576 0x12b4441404380b2 0x19600687e080b3)) (q (w 0x119209cc4e109ed 0x2ac43c441e7888e 0xbac15a82bb0ee2 0x17d42f9880b0c3e) (w 0x10e2bb857b0086 0x2ac20f4c05f0721 0x1e7c021820985e6 0x1e2415d8771057a))))))) (q (q (q (q (q (q (w 0x163c30b4043856a 0x12c44ef427189c6 0x12022f9c3530557 0x17d61bf844d09ca) (w 0x7f230bc6450da1 0x10a230fc1bd04b6 0x4b407c46358d82 0x149a07cc4550512)) (q (w 0x152293c1c306b2 0x26d2360c1e1070e 0x12fc308486d85de 0x10f621e85069117) (w 0x22c634281dd0c81 0x184246dc31b15a5 0x236a4dac5fd092e 0x236e2f685770af6))) (q (q (w 0x2642473c5ed11cd 0x244a541c7bb0ad6 0x2a0e54183ff080a 0x2afe17a82ef0d11) (w 0x7ec08a802b0c81 0x26fa560c99903ee 0xac456e4ac3888e 0x1e2256dc79f15a7)) (q (w 0x1fb43cf82b10b42 0x59a2d0c2b715b6 0x168455e4adb8136 0x1a2445b81fc957b) (w 0x3ac0a0864700d2 0x15ac06e829101c6 0x44c40a48b78f76 0xcc549882309ce)))) (q (q (q (w 0x15ac42a882910ca 0x21e416882e30f76 0xa92432c275088e 0x44434482a30482) (w 0x38c07588b70c8e 0x15ac223887910ca 0xb4417182750f76 0x22de03c87c690cb)) (q (w 0x51c01f84170d46 0x404237816502ce 0x1f8220bc2110996 0xb94393841710ca) (w 0x1e242d08771034a 0xbac55d44178566 0x3f407886a31562 0x49424583d90432))) (q (q (w 0xebc1d5853490cb 0x6dc0e087ff1522 0xebe245857507aa 0xebc549c1df03f1) (w 0x2194547814100d2 0x1c9c2d08771024a 0x1e2420b87ed05ca 0x1dc455e81a50566)) (q (w 0x2b321d7c7f70b42 0x18b43c48a0b06fe 0x97c55744178fa6 0x105c03480850e0e) (w 0x2aa441e87890f3e 0x12c454144178562 0xbc42d989c91586 0x266415382a505da))))) (q (q (q (q (w 0x205447581df070e 0xebc3dd856b088e 0x24b415345a18222 0x4442bb857b03be) (w 0x11c42658ac6907b 0x1f842f2883d0b96 0x1e7c55484170b42 0xebc40582b10f12)) (q (w 0xae220bc2b70fee 0xafa15cc631061e 0x202c20b88db0086 0x1fdc15c87f7075e) (w 0x1fb215cc3af1016 0xebc40582b900f6 0x1584403407b8fee 0x15dc4a042b98086))) (q (q (w 0x15343fb80130aea 0x1ec15c87d300f6 0xae6569880a80f7 0xae615c82b70f3d) (w 0xb5c393406180c2 0x16bc2a243af830e 0x16860ef8998882f 0x2adc42a887b0fc1)) (q (w 0x191c3ff81bf0aca 0x77c49187bf1332 0x191434b86890f76 0xae43b8806105c6) (w 0x202c17b82f90ad6 0x1a5e03a83a28b97 0x13842e581330fa5 0x1e24558807b1016)))) (q (q (q (w 0x1e7c15c87710566 0xae6473806180c2 0x16f42e68a15052d 0x2b442e5c2b90f12) (w 0x2aa415c87890646 0x1f8444e87fe8fef 0x17142f285e30bb6 0xac48e45db80f6)) (q (w 0x2abc4cc88c103ee 0x1eec0bf832703be 0x1fdc03d82b90f12 0x12042da899e907b) (w 0x954256885707f2 0xca427e84fb14c6 0x1ec3dd856b107a 0x20f63fb82dd059a))) (q (q (w 0x21421f816b0189 0x176c26887d302ca 0x4c1ec83cf0bca 0x176e0c3807b09e2) (w 0x77c15088df03ed 0x1c1c2e586270bb6 0x15dc2bd817f064e 0x2aa415c878900c2)) (q (w 0x1fdc16f872700f6 0x1cb456a85a68af7 0x12e427f841b0842 0x15ec194825510ae) (w 0x1fdc41e84df09b6 0x15ac2bb82cd05ba 0x1dc400987bb0aea 0x12e4211457b80f6)))))) (q (q (q (q (q (w 0x96612c89d48847 0x1dc415b857b0f3d 0x172e26d83c68af7 0xafa2edc1150c81) (w 0x10c2bd872d8516 0x6444b442b98572 0x18615c80610026 0x15120f2c1e51245)) (q (w 0x1a8a15cc241048e 0x9cc4dd457b9126 0x298400886668fef 0x1a8c47f8726907b) (w 0x1f4041817b015a 0x85443b81410e0e 0x21960bc807b07aa 0x13ec39384b70fc1))) (q (q (w 0x674472872690f7 0x21ea44ec07b02f2 0x1ec08280ff0506 0x21ee500807a8507) (w 0x5e40bf88770e0d 0x12a403248db80f6 0x1ec46d84fb10f6 0x1e22032c7710506)) (q (w 0xcc246fc2b103be 0xc9c0fd806d00e6 0xa9c150827d10f6 0x1e2456c87bb11be) (w 0x1843f687710562 0xec03c857a90f7 0x5fc0a087270e0e 0x12a427d817902fa)))) (q (q (q (w 0x21ec3f08935001a 0x1843f680650fa6 0x4943b8828300f6 0x1e7c16c80610fda) (w 0xa0e14488f480cb 0xadc032428988b2 0x21ee15980648af7 0x13dc1a5841b0765)) (q (w 0x1a8c1c684b514f6 0x4fc03087ed01e2 0x237e2bd877100f6 0x237a473c2e50e4d) (w 0x37414988e701fa 0x237e2bd877104ea 0x13dc233834d152d 0x237c3e984b514f6))) (q (q (w 0x1240df87bb0ad6 0x239c07e80f10d46 0x1ec13a80dd0526 0x280246fc57b0ee2) (w 0x77c45182eb10ca 0x1ec43d878911be 0x1272432c57b0ee2 0x202c2fd87790892)) (q (w 0x108420e81430c5e 0x134439384f702ca 0xcdc17284b505c6 0x15ac1ec83cf05d6) (w 0x117427880130f76 0x1dc403d889d11be 0x1f4c55880650af6 0x1dc443d878910ca))))) (q (q (q (q (w 0x29943ff41438af6 0x3740818735039e 0x8463b885790422 0x15e60e085130e8d) (w 0x77c108883f0ffe 0x1942b582b30f12 0x1fb40a187e108a2 0x8462bd877100c2)) (q (w 0x1d1e3b8810111cd 0x51c0b680b702c1 0x1e403f832d0d46 0x106c21287070b52) (w 0x1a6c0a084a909ee 0x1d1c1728727033a 0x15d42bb82110fa6 0x1dc4032807b0026))) (q (q (w 0x50c3f084510af6 0x1fb409280610fda 0xde44c6406580c2 0x1fb40ef848b0542) (w 0xd4c42040b780c2 0x2b6405b41439136 0xac43c480610fda 0x2ae205bc79f0ee2)) (q (w 0x2b407e8211811a 0xf541e782150d46 0x117410ac4f107b2 0xebc0ba8171028e) (w 0x124a1d7c07b05d6 0x6c55d83390bb2 0x1fb42f783d90432 0xbac1d7801b80c2)))) (q (q (q (w 0x5a438343398f3e 0x20c07e8ac511b6 0x4c450b848b0d46 0xebe03087ed0ea6) (w 0x5a2249c0fd109d 0x844351416982fe 0xf641e784930512 0x1843f6807b09e2)) (q (w 0x12d45594211830e 0xe74039834d0f66 0xaa403383790746 0x106c40584dd09c6) (w 0x28400d80c50636 0x15ac10880790092 0x117403280130f76 0x1c1c0c383af0fa6))) (q (q (w 0x1e7c05b833902d2 0xb5c39382bf00f6 0x10c3cf80b70516 0x1ea00dc2b70027) (w 0x122a032c19d042a 0x5d40a380651576 0x1fb41ec821902e2 0x4c0ce845d00c2)) (q (w 0x1941758ab080cb 0xacc3c4801b0ee2 0x6c3b888e70026 0x1e24552879e8027) (w 0xde403087ed091e 0xeac1c8401b9016 0xf5454784730282 0x123400d81910b7a)))))))) (q (q (q (q (q (q (q (w 0x1f84228882b0916 0x19603087ed0026 0x54c033c05f02dd 0x19408080f514a6) (w 0x122c415801b0322 0x86400987e108a2 0x49403087ed07b2 0x201c2ab80610fda)) (q (w 0x3ac32040138086 0x10e0288a948037 0x8bc22388150902 0x19601981fc80c3) (w 0x121203dc15b0651 0x125c4ef40b7870e 0x54e35783c706ba 0xe1c0fd804b11d5))) (q (q (w 0xa042dd41e183c2 0x2652105c5730416 0x2862108c6af06ba 0x139c24082158802) (w 0x26642b78a6a8433 0x2582140c1df081e 0x1a1a144c4c5099a 0x14c0fc42a987fe)) (q (w 0xce634e82fe80a7 0x18621c3c3df09fd 0x28bc0fc43ab85e6 0x191c33e81df155e) (w 0x7e451781fa875f 0xb41cc88a4879f 0xf5616c879c8733 0x28644d1840110ad)))) (q (q (q (w 0x2b0c1e343d9867a 0x124e27284e70bf6 0x7f411d899d10ad 0x91c1ec456b83f2) (w 0x1dda1ecca191026 0xac43c145758562 0x34c30685ba8aef 0x144c1c283c70c96)) (q (w 0xf9411784b100a2 0xd6440a848108ce 0x82a2bdc44708d2 0x16ec06980110502) (w 0x15cc1e183c50ae2 0xf9411783590af6 0x1204028846708d2 0x45a105c815088e))) (q (q (w 0x45a1e1c6b90cca 0x15d43af457b8c92 0x19260e381f68c1b 0x1a6e1f283851131) (w 0x1a8e25882cd10ad 0x1a8a383c2cd0d01 0x7e411d825b070a 0xf94016803303fa)) (q (w 0x1a6e1bf869a8e4f 0x1d1e258860d0e4e 0xdfc0ef88971149 0xdec53547538732) (w 0x44c3a9477186aa 0xf9411787470f13 0x1204028846708d2 0x1d1e1058815088e))))) (q (q (q (q (w 0xadc3cfc2b30eb9 0xf9402887888f77 0x111c240822f0f76 0x119c2348747102a) (w 0x1e1a3a3c20b088e 0x6dc15881f9053a 0x243c39280ff052e 0x16ec13985e3102a)) (q (w 0xe642b984470ae2 0x1dbc3fe85bb01a6 0x82c3a385730ae2 0x119c23483e5045e) (w 0x2054223848100a2 0xe140ed88568417 0x1960168064853b 0x26b22bac2b70ae9))) (q (q (w 0x18414f87478052 0xac43bb84c11026 0x21223c4c20b102a 0xbc0fe47d381ce) (w 0x18412d87e18052 0x130425f84b107b2 0x12041058789134e 0x15ec4e54789888e)) (q (w 0x212402880cb0fc2 0x18b428487988af7 0x12a43cc87a30326 0xdec31a83a48fdb) (w 0x67c31688530efa 0x1e1c3c687830e26 0x97c25f84b10562 0x8bc03080290fc2)))) (q (q (q (w 0x111c24084630952 0x144065822f0fa6 0xdee40a84470902 0x1ffe2b985710b75) (w 0x201e014802f1525 0x1fb4260837b00c2 0xa2c15b820b0f12 0x120402888488f13)) (q (w 0xbcc4e5807a8fdb 0x1a1203dc9a3134e 0x204c16982e7048e 0x111c3f6480b9432) (w 0x202a3f6c22f102a 0x2a543f6807b0f3a 0x119401886470c82 0xa2c10580cb0f12))) (q (q (w 0x111c2408051045e 0x95c342407b902a 0x1ee15b807a8f13 0x8bc3f6c0eb1595) (w 0x144117857a9017 0xafa2bdc9a70196 0x1d7c2bd88418532 0x1ec2f8820b0ede)) (q (w 0x15ee40a84470902 0x1d4a427c22f1091 0x14408988550382 0x11a41f288150902) (w 0x2aaa3a9c44708ce 0x1c4a432c2f704f6 0x2d4327487b8566 0x8a444ec1fd016b)))))) (q (q (q (q (q (w 0x208a114c22f0442 0x1e0a411c2750372 0x14f42dd48db8566 0x204c50c879f0536) (w 0x120403d857b0bf6 0xf6203dc815088e 0x12040dc84b105a2 0x111c233846907ca)) (q (w 0x12c417183d88537 0x120414d829304ee 0x111c233846907ca 0x1204028822f0fda) (w 0x1a1214dc815088e 0x219440982e305f2 0x44c3a980eb0c82 0x1ec4d1829b07b3))) (q (q (w 0x111c40a848100a2 0x8bc3e9407b845e 0x2044349429b8196 0xa740fc457b8cc6) (w 0x12cc2bd81168ea7 0x18401884650956 0x1444d1822f0536 0x205406584470902)) (q (w 0xfe41ef84268537 0x119427b817b10d2 0x192c25b88e50d8e 0x1204028822f152a) (w 0x201c40a80cb088e 0xa6e03d820b0536 0x12ce30182c10c35 0x14411787ed1499)))) (q (q (q (w 0xf6440a84470902 0x1444d1822f0536 0x1ec40a84470902 0x10dc00f80ac80f7) (w 0x142c0ba842f0882 0x12c43b8429b8026 0x8bc0df81c1114a 0x183c37d43d987ca)) (q (w 0x11a41f2837f114a 0x111c240805108ce 0x12c43a9457b902a 0x15ec01681fd0442) (w 0x8bc1ec829304ee 0x144233846907ca 0xf6640a84470902 0x1a6a2bdc2b30f19))) (q (q (w 0xa4c0e0822f0962 0x11a41ec800304f2 0xf66223848108ce 0xf643c382b307a9) (w 0x67c42943d98416 0x1b1e2f682ac8c07 0x1ae23cfc57b0f45 0x1e223e9c4bf0962)) (q (w 0xacc3ce425d84ba 0x193c0fc47898f0e 0x1904342825d0476 0x1eec30647ed845e) (w 0x2ce05982609023 0x7da05ac0b503f5 0x98611787b70fda 0x202c1ec486585c6))))) (q (q (q (q (w 0x2054223848100a2 0x21a6065884e9017 0x2054223848100a2 0x1d9453986f291bf) (w 0x1f84232825f06f6 0x1ec1bf88df0062 0x12041ec811101ba 0x1ee4058815088e)) (q (w 0x204205ac22f0169 0x1a1203dc07b1016 0x22921bdc1f703ae 0xf66233846907ca) (w 0x2152405c1d703ed 0xf6246fc0eb037e 0x237c223873506fe 0x2276117889c87b3))) (q (q (w 0x22e444e81ef0165 0x8f434240b3840e 0xa441688864840f 0x111c13a87ff10cb) (w 0x8bc46f83d906fe 0x1e721ecc1150226 0x103a44ec76f056e 0xb0c2dd48e78b16)) (q (w 0x17f40ac42c38542 0x12041c2828102b3 0x1bbc1178815022a 0xa0622380610982) (w 0x77c32788b904b9 0x23ae1178641075e 0x566260844702b1 0x23ac0ef82e70c91)))) (q (q (q (w 0x13044bb8159153a 0x12041ec820b00c2 0x44c323867d088e 0x1ec40a8115045e) (w 0x23ae46b82a08c93 0xf6410582810c91 0x1ec40a84470902 0x12041ec820b100e)) (q (w 0x1ee223807b102a 0x120425a839708c9 0xf7c1084281888e 0x13dc07587b507f2) (w 0x12d4233846512ee 0x205424080510502 0x84603d822f088e 0x21a2140c4b500f5))) (q (q (w 0x193a1ecc0510062 0xf7c1d784f902f6 0xf641cb822f114a 0x1204018805100c2) (w 0x111c40a80cb08ca 0xa04108820b00f6 0x1204018804280c3 0x8bc223881508ca)) (q (w 0x160416882608087 0x38c25a87af1136 0x120402881ad01d6 0x111c0e088151316) (w 0x29d2108c06100f6 0x10c27b835902b2 0x12d41ab897708ca 0x2054065848100a2))))))) (q (q (q (q (q (q (w 0x18403d822f088e 0x6c2021c2110416 0x165c363805d80ba 0x17b431086230ba6) (w 0x186091831b02ea 0x7e2029c04d00a5 0x14c242804f0096 0x1ee01e849080a7)) (q (w 0xd6410082790c95 0x119c23486fb0526 0xffc56441598382 0x5641ac82790363) (w 0x8bc22384690526 0x9dc13041598382 0x1524123858a8403 0x54c1bf81df1562))) (q (q (w 0x9d43ff83c1077a 0x2b22105c6e5088e 0x9e445287890ee2 0x1522108c22f088e) (w 0x1b240ed84eb1106 0xe8a130c69310ae 0x1abc1ae854903da 0xa060ed854884f3)) (q (w 0xfec20282790d16 0x6e4168869b04c2 0x12d410887ff0526 0x126423384bf05b2) (w 0x846223822f08d2 0xe8c0fd82570851 0xe0403686c303b2 0xe5e44c869310ae)))) (q (q (q (w 0x1522146c28d00a5 0xe5c2428405009e 0xa343ff82d10d36 0x12d410880530372) (w 0x11a424c8467097e 0x15aa108c447045e 0x9dc17187890ea6 0x6fc01682930b6e)) (q (w 0x126425f82d90422 0x111c117846708d2 0x19040d887d28423 0x38c075844700a6) (w 0xa3c10841b1845e 0xa361f3858284ef 0x8bc149c8491265 0xe5e22380e301d6))) (q (q (w 0xc262f683090c41 0x38c075839710c9 0x84422382770ffe 0x9dc148805284ef) (w 0x84622380430422 0x199c1ff81170909 0x111c3da8011078e 0x4607180eb045e)) (q (w 0xcd42dd85810401 0x4444d849b0a26 0x56407580e30362 0x704377898b00a6) (w 0x4602184470422 0xfec202864b04f1 0x1a6c24282610226 0x12d425f81b905a2))))) (q (q (q (q (w 0x119c23488550932 0x9d443c87ff11be 0x77c2a44159888e 0x8061ff84050363) (w 0x38c32087ff0fa6 0x111c13a887902b2 0x82a108c8df045e 0x5643da849311be)) (q (w 0x111c13a87ff10f2 0x97440586888417 0xb8c0c0829105a2 0xf1c27583df09fe) (w 0x82c10086cf045e 0x19bc108846505b2 0x18ec32386410926 0x8bc0ac80e30f6a))) (q (q (w 0x1ffc46f89450086 0x44223827510f2 0x22bc11e88a282b3 0xb8c323868903ae) (w 0x70442a80e305a2 0x237c3ff887902b2 0x8bc223801104ea 0x1dbc15887868023)) (q (w 0xd74356867c82b3 0x12c02783a3079e 0x41ff83fb090a 0xf3c02784848417) (w 0x226433e838100da 0x846000820b0d6a 0x24ca12ec2b30ebd 0x111c14942778196)))) (q (q (q (w 0x84413b8031045e 0x9de1178447069a 0x9e6018822f1132 0x7e2149c1131219) (w 0x26643258033005a 0xe5e15b87a2866b 0x7741d7c04d079d 0x7741d784848783)) (q (w 0xebe33b863f022a 0xcd21ecc5f1057d 0x19fc1e0833583be 0xf061de83c502a6) (w 0x16342db88870c45 0xf160ef81b10a8e 0x86a1cbc3970ee9 0x4c181421b8026))) (q (q (w 0x92e009824a8607 0x254a189c0130625 0x4c00c44298026 0x98e00982628033) (w 0x8a00fc013003d 0x4c18240238026 0x124600989e2860b 0x26f2132c01304c9)) (q (w 0x4c37c44f98026 0xb0e13d82c28027 0x162c2db82470541 0x15ae0ef81b10a8e) (w 0x192c0be8387078d 0xe1e018822f13de 0xf3a113c227038d 0xffc242804f0096)))))) (q (q (q (q (q (w 0x196432e86870cf6 0x1c00080ed02b2 0x17fc4bc4001845e 0x184417385828bff) (w 0x24cc36889970b5e 0xf1c44c86870c96 0xf7c0ad84fe8c93 0x137c11780e10c92)) (q (w 0xc425a804309b6 0x3b2324c447077e 0x226433089330196 0x193e018822f078e) (w 0x1d7c3ba862f00c1 0x78433d8a2e80c3 0x3b44f7865d00a6 0x7861178011088e))) (q (q (w 0x19760db825303ed 0x16842ba80610eb9 0xf7c27f817903c2 0x227401886490c9e) (w 0x4422384b5077e 0x10c26d84e109be 0x82c434848480c3 0x2042105c3bb07fe)) (q (w 0x10142b545758022 0xf04275456b8362 0x1842b583ff06fe 0x124c1d786db0d92) (w 0x130423280430c96 0x44117874713de 0x15d40ef89991246 0x186008889d088e)))) (q (q (q (w 0x26421d7c0110c19 0x12643ce82018402 0x18423384b5097e 0xebc2238043045e) (w 0xf0419a84928783 0x11a424c84bf0422 0x111c3ce83af08ce 0x18411780110086)) (q (w 0xf062bb876a875f 0x1c622b5c2b7075d 0x20ec3ba45778032 0x12a42b5876b10c2) (w 0x442238a4d08ce 0xcd22b5c3af00c2 0x4422384930422 0x12fc02184e5045e))) (q (q (w 0xcd415b876e866b 0x111c41484690f76 0x15ac1d780610022 0x19440ed868080c3) (w 0x14c0fb81fd00ee 0x1dc0ed81fa875f 0x195432f80ed000e 0x71c33a867d0c8a)) (q (w 0x5fc16e8327075e 0x9dc1ef84ff02fa 0x136c26f801104f2 0x12d416689770086) (w 0x111c1df803100c2 0xebe16f806084ef 0xe1a249c5a103c1 0xe1e14982a703ba))))) (q (w 0xb3426d84df026d 0xf7c19284fe826f 0x29541c382f1026e 0x25dc0188277075e) (w 0x137c26d84b5077e 0x8bc0088043088e 0x13780c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1159774879056768860981799960198141502480883719),(2,17614035677211269650723988750433665028),(4,136903627808918),(5,1491011),(6,120960709206197),(7,17114521813),(8,544992735355641909),(9,9408654726442077364369),(10,1026937826452086931),(12,119860593524869),(13,119989023840511190087385094),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(26,515044718053547161499015979150),(33,544992735825420373),(41,468422195505561607),(42,66527232049190),(43,14429528199),(44,314470321249068122634845634604),(45,7859249834636969386117),(46,11678310543),(48,4464580495180378579008),(50,57179235549189),(51,896304297112944775),(61,12080947341),(64,8301971669858426437652),(74,990910129817403540),(78,436900846606229533),(89,1863592407040416548286090292146906100356448936728023056388),(90,141570758379520595152160500824996038361092),(91,47834258915335),(92,468429892288585781),(93,941340293386649748),(102,85232664866591971570057243),(107,1013427027905642644),(108,1031445275377049801),(124,117110270566547),(134,135254628819094),(142,824257697989820468),(147,40545916528959928319303275651009159238),(152,14429905043),(153,468426044132106295),(154,14430101639),(155,36573843416523159011762197),(156,572010485164728400),(161,3837377681477190885412),(169,67792777968065419576748815993490915332),(172,7181090868),(180,53330676531217),(187,8043636202331213807758),(202,140750441922705),(211,66527836282918),(212,17114341521),(213,1031445275242807497),(214,53332018872340),(216,60480119423031),(226,8560320690527531335812),(227,10773348927599370608644),(231,98967590576260),(232,125355869642884),(233,125356406513796),(240,2454429083796379087050714151796740),(242,57180443566087),(243,50583374045252),(244,113263121064079),(245,130307430383788),(256,2555846084784052486769590776905783),(258,9445877009802585309358),(259,14610298722576975142956),(260,69823350890549),(261,141574081916102050948813679164299183038468),(262,1806001728584532012),(264,1182081069604039135981493385828325281789018119),(266,69825297244231),(268,69824827506767),(269,102266259734690),(275,10773389486384832880644),(276,17281586716249165882258530119144488964),(279,67),(281,1071984268623061157),(282,8744747577974843482260),(293,105015844151461),(294,16040648871),(295,7600779218981177393286),(296,131401304367238),(300,292764215503224849),(302,100617394061364),(304,144297005485769670176552141710734460928044),(305,869296994543485073),(306,106115355779234),(308,60480119652407),(312,69827176439887),(316,9683608122196288601960394723473823922529149288469),(320,60480119423023),(321,7748456756011550802067),(324,8302030241949530955840),(326,1639370194458026028),(329,47832917008403),(333,633893310309017305255681196182),(334,2150158273491089234897140200079399),(340,117571947095157761389420610),(341,6107603012),(348,57181181829167),(353,441397847418920998),(354,125908377215123),(355,1126004372998078621),(385,106115691282594),(386,9408947493955041632418),(387,106115690905654),(388,1153061709118185655),(390,572008835561627710),(393,1148522920622260386),(396,60480119676966),(399,76773873915004057493356686),(408,3173137230899041058820),(410,21103948867122305424047530678229180471),(412,14462814842529937571886),(416,1648386740299874343),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,1868003),(423,468429893161033801),(427,6778691661),(429,11953868503918762827780),(430,11953940561512800755716),(431,11953940565911115702276),(432,990909029768831124),(434,1044947826981798021),(441,954875284611965060),(442,1026932878649892996),(443,71637415128354257066598598),(445,980480551485424971743001673764),(452,12027664488512367419398),(456,113263121064070),(457,117661570228358),(459,139646432968756),(460,247610980067397176060280905734),(463,1031445275242733749),(469,572024230267854903),(471,4464580495180378578973),(479,53332018872388),(480,123151745204276),(481,2150158270771006118239627001348102),(482,1153061699319283767),(483,15053020595190753755202),(485,923326993851793540),(486,123160135106716),(487,88255422205023813929861124),(488,932334193106534532),(490,12885778485),(491,986377388634980484),(492,105565331554425),(493,119860593524899),(500,8117526758669507674244),(503,1153052362061488304),(505,77075920897963378869551261),(513,38387453479846891496267846),(516,7933005284632488460420),(517,140204511707319),(519,7382802487),(521,131405062922374),(523,67627347935270),(529,53331481591825),(532,9445881518895878471842),(533,140752589652176),(537,1013430876196380832),(542,1013430875927609489),(567,120960574849172),(571,1130537661654278292),(581,14430027926),(583,14430150839),(584,1148553157863112866),(585,2454429083796379087065558028558340),(588,52232909922324),(594,1098998719897100436),(597,53332421550148),(599,572010485097168925),(601,8523595835),(617,1153045213558153376),(620,16510542034),(636,65894390187793823386845316),(647,1153045214430625985),(650,7563957791726800871560),(653,4021845122763840700453),(655,4021863141561068118101),(659,468429893161099269),(660,468429892825415716),(662,604185166959516967586600624276),(666,1062977070777794724),(669,17613609744132806008215147602027528196),(671,499953988624900146),(677,9003056068993060544676),(685,4464566973385440542788),(698,4464580488033418608694),(699,65894058146388948185825332),(700,3911178173516700098598),(701,139650929770550),(705,1639370194458083372),(709,1648386740299874350),(713,8560320698775009566884),(716,139654017433774),(719,1761478),(720,5838921747),(725,9445881511201511907504),(736,1022438075987951764),(741,1010191112170186332089059213378),(749,119989097627488584571437060),(761,55531444805705),(762,69825095983177),(767,53881573171255),(769,1153045214430568605),(771,140204243271867),(774,105557411676212),(779,1643872141999194156),(783,468429890946179080),(785,140754603065534),(786,15302172813),(789,1153058410315284709),(794,262472305868950137102397882384),(797,1751936540138848260),(798,436895898602283028),(799,1769950938648330244),(800,1787965337157812228),(801,414377898519330836),(802,1751958533056086060),(803,1823994134176776196),(805,1842008532686258180),(806,1148518522240155798),(809,3252489),(813,3252501),(814,97317852872742),(815,3318037),(818,3252503),(820,1143996227424780340),(821,3350807),(822,3318043),(825,3318049),(827,3219749),(828,3252517),(831,3350821),(832,1769972931565568044),(833,14646976032994075500562),(834,1783483730447679532),(835,14352044320389790793794),(836,1819512527466643500),(837,1842030525603495980),(838,32038895664264827462058000),(840,17181712529),(841,14499618272979467206722),(842,14794766178158820032578),(843,468418346611163153),(849,2150165700526935846865768452309036),(851,3219781),(852,3252549),(853,6778552356),(858,14942340130748496445506),(859,4021858626415561875526),(860,14610298737421724516418),(861,8265136754348713410696),(862,3318097),(863,3318111),(864,66527232188423),(866,80273342496875),(869,1026900988382969956),(870,900800198816596040),(876,954843394345042004),(878,1652857348336697348),(879,864771401797632064),(880,1143994578694602878),(883,963850593599782998),(884,819735405523927094),(885,1008886589873487968),(887,57181383336013),(888,657604719426961424),(899,1769972932035330092),(902,468429892288651341),(903,9003042556542897651821),(907,954849442665644116),(908,810728206269186100),(915,17614380545032059669623169420383232005),(918,136352328237109),(920,5704917069),(921,125357748330601),(922,55529028624404),(923,1031441426616492168),(924,905311496099233927),(926,1117012568181407864),(927,57181383196725),(929,66527232032821),(931,57177154953221),(934,57177624854564),(938,468429889738162212),(940,1013428127954018461),(945,125909182521477),(956,2576128490155799620174094440783916),(957,900818887359651892),(968,98966516015156),(975,139646432968758),(978,73753182904656193364852908),(979,12080873537),(981,58280894718005),(983,486445941139406884),(985,262468981064678267941168398340),(987,32038969451238373051219972),(988,140202431144134),(990,69825498669118),(991,6778445877),(993,1116972980930379896),(995,86321596006535),(1001,14610298739071461736514),(1008,57177826041861),(1014,17614380493029811979157803170913107972),(1019,9076653868809680478247),(1023,7181320242),(1027,57178295803909),(1031,51682885648457),(1032,4295409716),(1033,8523595838),(1035,6383316631413488566420),(1036,59379802611780),(1037,936835043887792261),(1038,1148536116775297159),(1039,468412847844802582),(1040,51682885574678),(1041,21103644531929143198848043130778861572),(1042,140754603065555),(1043,34088551882774),(1044,50583374045204),(1045,140202162667670),(1046,17114521810),(1047,815239504021577868),(1048,116558367064148),(1049,60480119676998),(1050,120960574963893),(1051,12950091770787864870978),(1052,117112082825397),(1053,1148541614803132576),(1054,212945636320753039272520499204),(1055,1031441426750709908),(1056,136352328220727),(1057,1098995421161226387),(1058,47832447205383),(1059,572024229194113079),(1061,855770251199168654),(1062,81919253839900),(1063,243207025469734916),(1064,86321998774414),(1065,1153045214430568608),(1066,30240126828564),(1067,262470492037476332793191841836),(1068,1148541612990840974),(1069,86321730322568),(1070,7248502869),(1071,17614238560735380151456110419145769004),(1072,810736450055700532),(1073,88521222914112),(1075,1013396237888684168),(1077,382843355278901268),(1078,69826370871355),(1079,2597141),(1080,10134519894),(1081,74357940935342691024781490),(1082,959379434061930644),(1083,905311496099233937),(1084,391858251249369095),(1085,106113341505564),(1086,136903425425460),(1087,16710549556),(1088,571992890495352870),(1089,38387490355314592152240172),(1090,1044947826982289544),(1091,105007051849766),(1092,572010484829143110),(1093,67077457748045),(1094,140204444647656),(1095,572010484829003831),(1096,436900845800923153),(1097,118209647976595),(1098,454914145738465353),(1099,468412296947892229),(1100,2150183033198643116711202311913476),(1101,454914145604223049),(1102,7181172788),(1103,572010484829167686),(1104,436899746759057425),(1105,34088551882790),(1107,81919790981188),(1108,140754602811582),(1109,1148541614802862225),(1110,32039854985043497655476270),(1111,468429890140897318),(1112,2150098843603716468584701136879620),(1113,55531176271927),(1114,9445804950007913111644),(1115,86321596080263),(1116,3959873574),(1117,8412616123095850721344),(1118,495453137776599078),(1119,8523710556),(1120,468426044132106278),(1121,454914145604149268),(1122,855786744276295830),(1123,968382775697006630),(1124,8412616116498780954676),(1125,468404601105014822),(1126,8412616117598292582454),(1127,67076383940677),(1128,436899746289025041),(1129,495453140192780361),(1130,59379802611732),(1131,7248511027),(1132,1144032512986611838),(1133,123158255108150),(1134,1148538865957093533),(1135,46732935602181),(1136,572014333119701047),(1137,436895898602676292),(1138,436900846605959197),(1139,13503584171039012610094),(1140,108308070047826),(1141,486439341452091430),(1142,30240126844950),(1143,990879889489035411),(1144,7674624745369370738828),(1145,1031445275242299525),(1146,7748434238013413949587),(1147,959367336481177747),(1148,135254628819079),(1149,490942942623146004),(1150,990912325283455124),(1152,139654687866933),(1153,311992929939422362203222278210),(1154,105563585773621),(1155,139648782286864),(1156,1013430876330582176),(1157,1098996520874180756),(1159,47834460299284),(1160,47834460495901),(1161,495453139454443542),(1162,7674638264415596716168),(1163,46734747344916),(1164,8117346603139205333137),(1165,53332622712861),(1167,8117346605888185802900),(1168,4501496501875354673202),(1170,131398619414566),(1171,140752589545632),(1172,9445746390018416705693),(1173,1153045214363123869),(1175,990894733097410708),(1176,283148828649031044570163163281741008912516),(1177,47834259333142),(1178,118211795779765),(1179,468418346611146769),(1180,495453139454468134),(1181,855780147206471825),(1182,8117310574342186369157),(1183,954862087519248519),(1185,57181383196708),(1187,9002970490149545255045),(1188,8523726910),(1189,100066027642934),(1190,9445881518896952213666),(1191,109961632350273),(1192,9261364533069014925476),(1194,57181181886519),(1195,45633893752854),(1196,855771900198133895),(1197,57181383213111),(1198,9003002017000365400221),(1199,1148536116574019785),(1201,30239925387271),(1202,1144034165945630846),(1203,2576128491667288936085707345477676),(1204,140200685994144),(1205,53199119357155448965939336),(1206,14430052487),(1207,14314961663464090992668),(1208,4649056923323908603948),(1209,125357748953229),(1210,564567156693471051243937071261),(1211,876636),(1213,1148555359906619582),(1214,1117010915222388856),(1215,69827176046639),(1216,1031442526463664276),(1217,140200685994141),(1218,118211594469559),(1219,486445941138825221),(1220,69822948237350),(1221,58830852235300),(1223,247725470584791078),(1224,311992929976338370547801489474),(1225,1148538315932745878),(1227,57181181501447),(1228,47832447107091),(1229,59380608049188),(1231,468428243826499616),(1232,59380608049220),(1233,8523702366),(1234,69826371149918),(1236,572024229395554336),(1237,720662262109577349),(1239,14429634631),(1240,572024229395554366),(1241,58830852235332),(1242,7248535643),(1243,73752740119739232385466516),(1244,932341890627543180),(1247,67075914219597),(1248,1148553157863030941),(1249,269902968788186869195566759980),(1250,32947139744651717431099458),(1251,1153049061915754605),(1253,1819512527936503857),(1254,571992890025566240),(1255,981902380337037398),(1256,38085074311363111413989420),(1257,436895898267099168),(1259,1148553160883462334),(1260,968389382095954055),(1261,74356870681846864969113673),(1262,21103644601263457654040081686669410348),(1263,50583642480708),(1264,1117010918376505464),(1266,9445881518900173791430),(1267,67076383973453),(1268,6778642487),(1269,1117012568382709880),(1270,73752887671172173986431108),(1271,19949194611137382822494212),(1272,69825297129527),(1273,1130538760830238870),(1274,122408425186410819356295234),(1275,35737819275296),(1276,572024777003687974),(1277,436900846203641888),(1278,34088820334630),(1279,1143981382944251966),(1281,6778568759),(1282,1108003719926571031),(1283,968391031363379333),(1284,7248511067),(1286,1108003719927611415),(1287,1044949476249747589),(1288,9002970490152766840979),(1289,57178296025124),(1291,118210990366855),(1292,8523726942),(1293,8117490718327281189009),(1294,3837377666632240193568),(1295,87970997764105),(1296,12027664488512367419431),(1297,32946918275626545650696196),(1298,269901155104287026273338327109),(1299,57181181976655),(1300,1153061706366836926),(1301,9445777926760882086064),(1302,7785431311700773118084),(1304,62870636653085369849487496),(1305,9003056068993060610221),(1306,685850821877394178768682688578),(1307,436899747497435168),(1308,91815999627337),(1309,14315123789751604518916),(1310,53332421566496),(1311,140752589496480),(1312,436899746758762513),(1313,16846086279),(1314,77078097870491797090189462),(1315,3691397142),(1316,6510256195),(1317,69826371133527),(1318,53332153114644),(1319,123155436830816),(1320,140752589553857),(1322,215421516141055859897210675204),(1323,123709018448029),(1324,1148536116573946006),(1325,140754602672303),(1326,1153045213423599773),(1327,990909029500035205),(1328,10256777048639016419346),(1329,53332622811168),(1330,1031448573777617060),(1331,123709823721632),(1332,468412848314703910),(1334,720658413684662405),(1335,1013430876330598560),(1336,123709823770784),(1337,110510986133649),(1339,17114603728),(1340,140204444647625),(1342,1098995421161300116),(1343,495453137306697750),(1344,1121530463204942039),(1346,1153045214430601376),(1347,140752589652125),(1348,123707809972359),(1349,69822679785519),(1350,55528894382100),(1351,118208238616711),(1352,968387183005319302),(1354,19949194611138482535448580),(1356,119687567288493311217205314),(1357,17614096571487847391846150224063021060),(1359,120960574890117),(1360,1819512527131099180),(1361,69825498636350),(1362,572014331978850359),(1363,423386199232012307),(1365,4161200178),(1366,572010484829167689),(1367,57178296025096),(1368,4161200181),(1370,1108020212937572502),(1375,14905541226988472623148),(1376,982955826473932655269106728983),(1377,67076048461901),(1382,57179302772791),(1383,941305654608928785),(1387,57181383442477),(1389,544755278848768290661585780868),(1392,14430126263),(1393,212949263467218831024366600196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a040e381db03ed 0x1afc33b89cb05ba 0x4402184eb0d92 0x119401882cd026e) (w 0x7da13bc44700c2 0x19fc345822704aa 0x24cc2dd81530a82 0x32c06782dd090a)) (q (w 0x7841de849b136a 0x8bc008804304ee 0x119401882cd075e 0xc4105844700c2) (w 0x44021844708ca 0x12141ff899082a7 0x442238a950417 0x10c24b8137045e))) (q (q (w 0x1c1c3314227897e 0xffc2428277822e 0x1f8412a825b0d46 0x12fc00082270006) (w 0x10c2238153092e 0xebc030822f0022 0x124a0a9c01102b2 0x54c1d784650062)) (q (w 0x29541054227888e 0x4dc1178011088e 0x10c24b83af02a6 0x54c4038227097e) (w 0x29744558ada82a7 0x1c940e581cd033e 0x12a426082970c5a 0x20244bb82730bc6)))) (q (q (q (w 0x1dbc3ff87fd0fea 0x374008844702a6 0xb7455f4137826e 0x12142dd853d1292) (w 0x40f08a95019e 0x17ec56184e70d6a 0x111c00884e5075e 0x184021822f026e)) (q (w 0x95412d86a28003 0x9e423280010fc2 0x13941178011088e 0x17ec561804309ce) (w 0x440ac8061026e 0x6030813711c2 0x1d40f781830651 0x1a7c1ae83010746))) (q (q (w 0x1a2410686af0ce6 0x10142a481db0d16 0x8bc4c883ff07f6 0x126423482dd059a) (w 0x12fc4878a4d0086 0x184223800108ce 0x95412d8276826f 0xb439381fd090a)) (q (w 0x11a410880030066 0x424c8467097e 0x8bc021801100c2 0xb741304003888e) (w 0x139c44c837f059a 0x11a41178003026e 0x12fc52680430932 0x184223800108ce))))) (q (q (q (q (w 0x1a22001c01102b2 0xcd4100406185e2 0x12fc526849908d2 0x4001844708ce) (w 0x27fa001c22f0086 0x29c54482eb063a 0x72c0e6821b0d8a 0x5940a48147052e)) (q (w 0x9cc2f180ff033e 0x1ffc3fe87f50e4a 0x1d442b9856f0ede 0x293448784a90006) (w 0x44223800108ce 0x7ec02584848003 0x4de56b82e88007 0x26420a9c29d0ea9))) (q (q (w 0x33c4f74183845e 0x148428c80530b76 0x786117849b136a 0x60a0f7c0cf0b75) (w 0x32c1054183892e 0x90c12089488403 0x17ec4bf81f70423 0x3b42898526844f)) (q (w 0x9fc0a9868884c3 0x149430485810b76 0x19144b741538a26 0x91c0b4807684ef) (w 0x1c0ed831903f6 0x272c16e80ed0d16 0xb341ac86530cb6 0x2a641e386b51136)))) (q (q (q (w 0x136c25a83bf149a 0x44021844709be 0x1e00086ef045e 0xa03bc22f0401) (w 0x19144e583ff03b2 0x27bc32c865f0d0e 0x22fa001c22f01da 0x33c03b85fb1242)) (q (w 0xd6416e81e10006 0x111c4148465059a 0x437780110086 0x10144194077800e) (w 0x1bbc021818307fe 0x42ba8077000e 0x54c28d8522800f 0x196c13041538a26))) (q (q (w 0x76611388ac8307 0x16ec30c827f1105 0x7640de851d157e 0x139c35a85fb088e) (w 0x10c24b80010dde 0x54c24241d9845e 0x76423480cb019e 0x1bbc27386b5088e)) (q (w 0x1c03b84970002 0x33e2ba8043045e 0x14742dd82cd0d05 0x11a41ac864100a6) (w 0x17ec35c80cf0306 0x1dc24b800709ce 0x8bc0088043088e 0xb7c2ba80010dde)))))) (q (q (q (q (q (w 0x1e00881590aea 0x81c0fd40cf8b42 0x13413d82a7037a 0x196c43c81dd00a6) (w 0x121406780ed13de 0x119c232835914aa 0x1c1178011088e 0x1de44c841538002)) (q (w 0xba404580b282b3 0x1a6434786570452 0x101c0c2822f0c82 0x190433887d307f6) (w 0x10c117844700a6 0x4425a80070dde 0xd4c1ac8153019e 0x1a6409b408b8002))) (q (q (w 0x33c008822f0c82 0x22c28e85ff06b2 0x2ce22380070002 0x121415383ff02b1) (w 0x6f4059811503ba 0x1bbc11784470116 0x125c25a8001000e 0x54a045c04302a6)) (q (w 0x2ce000808b0a52 0x3b424282a90cb1 0x11a4059802f14aa 0x54c24b80cf0116) (w 0x8bc0088043088e 0x22e00080070dde 0x8bc32087ed06f5 0x14c16982e70167)))) (q (q (q (w 0x14844da86b8826f 0x8bc32080430dde 0x245c07080e7026e 0x22c260889b08ca) (w 0x54e0038001088e 0x57405a823d11d5 0x54c1fd840702b6 0x8bc320868503ae)) (q (w 0x14742ff81bd0086 0x38407381370a42 0x111c232889b122e 0x4003808b0982) (w 0x2d446b8878816b 0x38407381370a42 0x130448b889b08ca 0x400384470116))) (q (q (w 0x1da045c011113a 0x2ca03bc08b05be 0x14e02982cd05ba 0x10140eb82f10491) (w 0x1f4c34289cb080e 0x82a059c6410c8e 0x17fc059811511c2 0xd4c02981bd0a3a)) (q (w 0x1bbc117844706b2 0x12d40458001000e 0x1dc0678043092e 0x14e3078076800f) (w 0x261c16682dd0005 0x33c003846900a6 0x111c03b84970982 0x437780110086))))) (q (q (q (q (w 0x67c04040038116 0x1f443fa87250876 0xd4c23184b50982 0x111c00189b312ee) (w 0x7c2bb40018002 0x296a003c0230007 0xc7410d4011863a 0x11e04680468087)) (q (w 0x14e16482d50d11 0x1de419834100a9 0x20608a83810909 0x22e0c381930e41) (w 0x2ce0c3818f0dd9 0x2d60d2819f0e29 0x33e18b83110435 0x212a09bc14b10a1))) (q (q (w 0x17f424e41538146 0x67c0d186ec82b3 0x76617581748307 0x86a0eec3551535) (w 0xe720f0c0cf118a 0xb7c394420187c2 0x82e1158276840f 0x4843e14227848e)) (q (w 0x131439e42298236 0x98603483a08493 0x234213cc3f30435 0xf8c1ce427f82fe) (w 0xaa61c28486853b 0x8a164c11b0e31 0x19a16ac4c5099a 0x1334124406780c6)))) (q (q (q (w 0x16141b185348493 0x131416a80028603 0xb5627389f08007 0xc46090811b0dc1) (w 0xc5e25f84b110ad 0xa9419ac24112e1 0xdee30b85828683 0x1cf21c0c3151189)) (q (w 0x52c0b14387885e 0x1861768060875f 0xefe08d81210dbd 0x2da1f0c1bf1045) (w 0x109449b40b7822a 0x101e15a877687e7 0x7042924463857a 0x98c19b44698a26))) (q (q (w 0x77619d81dc84c7 0x1e72249c1d712e1 0xde41d04497857a 0x29e053821a8937) (w 0x14da08ac1150905 0x1692275c36b039a 0x1574401451b8b1a 0x148e2ae876c8a3b)) (q (w 0x1b3205cc5590171 0x14960118019003e 0x2452294c0270c7d 0x26439e454184ce) (w 0x2660b281670296 0x266a234c55308d1 0x8b4299456b8aa6 0xc54021422d8f4a))))))) (q (q (q (q (q (q (w 0xc5620f84fc8087 0x14da029c64700a5 0x20c1b581410082 0x107e03681fa86d7) (w 0x1c5a2bac0790f85 0x159418045778202 0x16862a9873e8603 0x10f2304c62d0d21)) (q (w 0x178c275443d8346 0x185e19f87b289d7 0x2aba324c22f13dd 0x8bc54a464f8aae) (w 0xcf619e83988ca3 0x22621ccc55d03ed 0x78c465433b8676 0xcf6026833c8ca7))) (q (q (w 0x7ea32ac0f111dd 0x174c156465784be 0x24ec0f042ad8b8e 0xbac0b441e1819e) (w 0x196e0a581708ba7 0xd661ac81c30d55 0x1d3a32fc0e90e45 0x48416446618a9e)) (q (w 0x19c622a88f48593 0x273233bc04108dd 0x272c194467b84aa 0x1a1e05281748d07) (w 0x139422686010939 0xb3c17086888c03 0xdd61f58374859f 0x7f21f5c3dd10ad)))) (q (q (q (w 0x8c1a1468f84be 0xdc41b683db003e 0x9d40dc80048d37 0x120a002c2990016) (w 0x196407746a3889a 0x2a9a077c22f0c76 0xacc3cc46ab889e 0x37c07286468d5b)) (q (w 0xaf43d140df859e 0xb3e13a8a4681cb 0x4ca363c5b50901 0xadc3ba41338ab2) (w 0x1a5e21286968d93 0x203a367c23b0d19 0xc3c45446f9889a 0x1c1e1ed83468df7))) (q (q (w 0x1a222bcc1df0af1 0x262c2bc471785ee 0xacc3c947278382 0x83c13380348e7f) (w 0x108425d84fe806b 0x1a3e03a868e8977 0x11c40a084551459 0x46c1a14753953e)) (q (w 0x2a7c3a9846f0242 0x1d562c686228ea7 0xab229dc7470a75 0x99c10d477183aa) (w 0x1e260ef8a7e84cf 0xd2106c20d0d3d 0x44c2ed40358146 0xe74016835e8bb7))))) (q (q (q (q (w 0x11ec2a1469f8746 0xde42a4447b8b6a 0x1ed62a7879a8f67 0x1d923ddc5550fad) (w 0x40c0e247d38aaa 0x1ffe22988dc8fdb 0x1e4a403c9571265 0xacc3c5480b857a)) (q (w 0x208e25184d0902b 0x12a425a80d90fbd 0x7044c540d992ee 0x155c2a148298ffa) (w 0xacc1ea876e9093 0x15121eac7870562 0x212e2b8856f0aae 0xf2421a85990465))) (q (q (w 0xac0fb4233841e 0xaf416f875e8b33 0x219638882bb10a3 0x75c45848698576) (w 0x11bc3f6846c90f3 0x289c1fd86c688db 0x1fb60f183188d8f 0xb1e2e385cd058d)) (q (w 0x15461a985511341 0x1dfa44cc5bd0919 0xd4c4d0489d8566 0x14cc11887a4914b) (w 0x103400f83908f4b 0x22c621b80069157 0x28fa287c4370a1d 0xb9c4b848cb8332)))) (q (q (q (w 0x131c3ff48d185be 0xb7416689668fff 0x10fc13680c691d7 0x1bcc042876491df) (w 0x23fe25683c691eb 0x1a02486c0010f2d 0xe2430b86b10586 0x15ac11181f68587)) (q (w 0x9ec3404223837a 0x162c4cb86db054a 0x2b8a161c0010586 0xa9c150804d01a6) (w 0x77c32982b90c9e 0x170c41649158586 0x1c6248ec567111a 0x8400b801d05b2))) (q (q (w 0x5c00e82bb0dbe 0x141a490c7570042 0x179414b49238996 0xb6416f872f109a) (w 0x5c36c81af0366 0x802496c01d0042 0x20dc274420187ca 0x1b9c438848a89d3)) (q (w 0x20de00e8021002e 0x24b249bc4cb02cd 0x5c01086df08ba 0x155c000492d803a) (w 0x248449687451283 0x15542c98740925b 0x164e0da81af0a9a 0x1cbc0d781b3052d)))))) (q (q (q (q (q (w 0x1b7c16f80248367 0x3fc00e80170042 0xde441b49458e5e 0x178c36581df00aa) (w 0x8437489450366 0x1cbc496801d002e 0x6ce39782b11242 0x7400b82d90dbd)) (q (w 0xa2c1ec48378042 0x10ce266843287b3 0x9d407180eb1079 0x19841808740907b) (w 0x215a490c1af0aaa 0x20dc0d9492d87fe 0x17ac08683da8367 0x6e071801a906f))) (q (q (w 0x2516071844b08cd 0xf4c0bb84150915 0x85e17582170042 0x1b34170834d10ad) (w 0x3a425b887708d6 0x2b40a58025021e 0x5d40b882f705f2 0xf6c41b84950eb6)) (q (w 0x7400b8021042e 0xa2c3a8873b0426 0xbac22e81b30322 0x85c1e48a90842f) (w 0x8400b86e710e2 0xc043a742e1803a 0x85c49082e10af2 0x843738751035e)))) (q (q (q (w 0x85e00b8871003a 0x29cc21e815f021d 0x122c20a80ad0722 0x5c010817502e2) (w 0x1d5a056c213003a 0x1d2c10b810f857a 0x64414582eb015a 0x7401086e70366)) (q (w 0x2b622e801710e2 0x122c127841502dd 0x2b60568ab082bf 0x2992109c5930cc1) (w 0x5d20dac1b5035e 0x740da8391082a 0x64455882eb0916 0x1c9c36542178366))) (q (q (w 0xaf43e18213042e 0x7401080170366 0x1b9c43880ad0db2 0x2b600e80170042) (w 0x15dc012c2e50049 0x85e00e80170042 0x22e40df86530009 0x77c0fc864f1332)) (q (w 0x1d441098217143e 0x84e22e81b30322 0x84c3ab82bd0365 0x84c08882ce8427) (w 0x25040874213815a 0x6cc05682130e8a 0x43e2068390815b 0x8405682b30dd1))))) (q (q (q (q (w 0x2b60d9801d002e 0x6cc05682b70e5d 0x84e4a08748815b 0x6c42a283ff1349) (w 0x1ba4056858f03be 0xaf43e185570566 0x7401080170366 0x20dc1098744842f)) (q (w 0x4443a78301036a 0xfdc0d782a513d2 0xaf43e181df015a 0x1c6415986e904ea) (w 0x85c37081b3056e 0x1d0400b801d0042 0x10e42c285a8835f 0x1b9c378883704de))) (q (q (w 0xe8c240862f00ea 0x16341fe84050b6a 0x15242a381110e9e 0x6bc1be82a513d2) (w 0x155c13a82170dc2 0x1f0c38c86e903be 0xfdc15e82b70566 0x7400b8021015a)) (q (w 0x18c4286401d8366 0x15145108542815b 0x84e2568a08835f 0x142210bc4cb08dd) (w 0x130c28442e187da 0x10f6047816087b7 0x8d611a891f0a71 0xca224ac1a51075)))) (q (q (q (w 0x40c239454380c2 0x1fc03c86e68aef 0x144c15c8a1c8af3 0x19862b083a28b27) (w 0x13fa378c2bb0ee9 0x11ca393c4210972 0x1bc4406452d8a5a 0xd9c0e281aa8de3)) (q (w 0x19de02286768e77 0x2fa35dc6bb0e15 0x203205fc0c70822 0x1e32208c6f11202) (w 0xb1442a86e113b2 0x37422881b70cd2 0x1bc63f289810082 0xb5e16b82b30f45))) (q (q (w 0x1cac16b88550f19 0x1f9406e86690202 0x92c49842d7836e 0x5d40a681cb0282) (w 0x132c16c87750326 0x10543788a7d1156 0x1a6c1c786e101b6 0x173424584710986)) (q (w 0x11cc02288d9091a 0x1f9422885e105ae 0xccc3d280c2829b 0x50428682b7010e) (w 0x10540a687a3034a 0x122c34d88ab071e 0x14b453e84710986 0x2364297852b0de2)))))))) (q (q (q (q (q (q (q (w 0xb5c2288473008a 0x241a043c7e50bc2 0x5040bc84ff084a 0x11446c84710952) (w 0x1f5c2f0845108e6 0x1fec3f286f105ae 0x26bc1d04087810e 0x11cc02288d90696)) (q (w 0xb5c3eb85e108a2 0x21c03487e50de2 0x21e37884110f76 0x62061c4ef09ed) (w 0x250a0a6c4cf098e 0x6dc0e989350696 0x1044043851d1006 0x226423940878fca))) (q (q (w 0x21c020804508a2 0x2842022c7e5024a 0x132454240878bca 0xb5e2e584fa8497) (w 0x162a199c2d110f1 0x9044e8438f8dba 0x13ec1fd842689df 0x1f4370452b89fe)) (q (w 0x11c42f081d28b97 0x26e44b241d387d2 0x58a1f4c4cf098e 0x66c08083e9028e) (w 0x94c01c80790dc2 0x2143eb856103fa 0x16b20b1c069036e 0x132c2978639017a)))) (q (q (q (w 0x17840e980870a5a 0x94c0b1862500f6 0x1b842b0845503fa 0x1d6c04280790fae) (w 0x40419085f1036e 0x172a043c03900d2 0x158428e87d7058a 0x2f6034825f03fa)) (q (w 0x6dc01c80870e16 0x58e0c38654810f 0x4040e9c3110281 0x304211870a8623) (w 0x202411c80ab10ae 0xb643ba40ab8f8a 0x5240b040c18392 0x106c05580c10436))) (q (q (w 0x13fc4b284db09be 0x131c27d82dd059a 0x1d6c0b384a9099e 0x132c33b40ab807a) (w 0x61c18880ab0ff6 0xb7c3958101010e 0x10443f280450fe2 0x25940bf86ba810f)) (q (w 0x132c26784c70ff6 0xf601c803d0cee 0xf4080817903a5 0x6dc19381fc8157) (w 0x2143eb8561010e 0x2ac03480bd0e16 0x10443f281b7007a 0xb7c395403d810e))))) (q (q (q (q (w 0xa8a01ec03d010f 0xdfc33040ab8682 0x1e43eb870b084a 0x205c0a386e100fa) (w 0xa2c17281cf0e56 0x1fec0a086c900d2 0x1fc4208803d0f46 0x124c14940bd808a)) (q (w 0xb8c42280ef1332 0x1e34172885504ea 0x9c15b82b30eea 0x1e8c0db8809017a) (w 0x11602287f1007a 0x2f608082e50e55 0x2aa060c7e50cd2 0x15ec088827505c6))) (q (q (w 0x1b2401e87a31012 0x304022803d0f46 0x11601e87a30322 0x1caa077c03d072d) (w 0x1ec0d282e5126e 0x11407780bd0516 0xf63f2803d0f46 0x15da022c3df06bd)) (q (w 0x131c238407b86d2 0x3be1b88046817b 0x13fa0e4c101042d 0x1c620e9c4b50e62) (w 0xf4c26a421780fa 0xe2c00c43118792 0x2134238434189f2 0x117425484bd06bf)))) (q (q (q (w 0x35e1b680d6872f 0x21921b6c4c3000d 0x10dc2178007098a 0x64c28681930a12) (w 0x1046087848a87d3 0x5021f4c63307d1 0x22543b2449381fa 0x147653c877489f3)) (q (w 0x1a297c3e90ed5 0x226c3b645778862 0x172e21788b08af7 0x249c52e80030a11) (w 0x18962ee862a8007 0x1424493824b06d9 0x18ae03a864e86db 0x1dca32ac27b10f1))) (q (q (w 0xbe413b4661857a 0xde4463466985ee 0x1aee45987688cef 0x1a28dc57d0a35) (w 0x250433046c98296 0xde428988488dbb 0x16342c283770eda 0x198422e83ef0b5a)) (q (w 0x21840564377886a 0x24521f7c3210ed6 0x149c207854713d2 0x15943b685130446) (w 0x1dbc3b083dd06ee 0x155c3ae81df072a 0x27921bbc6610dba 0x103c02a858d06f2)))))) (q (q (q (q (q (w 0x6c22d6c1df0bd6 0x1c2c687b906f2 0x15942c385ab0b4a 0x155c3ae85ad0eda) (w 0x1da42f584910cc2 0x12422d5c72f0dba 0x17ac39785ab04d6 0x1db22d5c6dd0ed2)) (q (w 0x16340db81a70602 0xddc129830503ee 0x1cbc0ef85570b56 0x1b743b487750bd6) (w 0x1bca182c6610eba 0x1984129826f0c56 0x31c049849086ef 0x1d437981a10872))) (q (q (w 0x1da42f5872f00d2 0x174431040938dba 0x9ec15082eb105a 0xd541e740c78bd6) (w 0x1a3433c83f306a6 0x194c10f80c70d0a 0x1dbc0ef864f03f2 0x1da433085610642)) (q (w 0x1d941bb80930dba 0x1dac21b83ee8127 0x1dd43ae83050126 0x103c28d88a48127) (w 0x31e28b87650ad2 0x18144558a0d054d 0x187441285a905d6 0x264a0d0c5eb0c46)))) (q (q (q (w 0x1524003811106f2 0x6842c6859514fe 0x1d942b0858703be 0x684063876c8343) (w 0x15841bb80930922 0x1cbc3ae83050eca 0x1dd42f586610be2 0x24e15986dd0ed2)) (q (w 0x9fa063c4351455 0x114424441a1896a 0x10fc52086f2843f 0x130c2e543058836) (w 0xdde09c877486ab 0x16e422588790549 0xfbe092810c879f 0x15221cc3550ed5))) (q (q (w 0x14c43b6849183be 0x16f42e488bf0afa 0x1d74415810d0eea 0xeb424f812515c2) (w 0x1cbc1bc8341074e 0xe9e2cf83ed0952 0x43c03180a102dd 0xe9c0bc81250916)) (q (w 0xfb421880070946 0x18e254841b09fe 0x18c221840d0b3d 0x18e1d383ed09e2) (w 0x494087893f0175 0x172c25183a70b3e 0x1404281800306da 0x19a2001c0630ed6))))) (q (q (q (q (w 0x1ffc2bb406385e6 0x5fc0be86f30e22 0xfb4254841b09fe 0xc3b480010ece) (w 0x4443c440bb8aae 0x128c18481710eba 0x188c003858d0942 0x1d7c187862f1452)) (q (w 0x1dac27f80bb02f2 0xfb4254841b06aa 0xc3b480010ece 0x4e421c40bb8aae) (w 0x43b380bb0eea 0x106c2ab80030ed2 0x14bc3b940038952 0x228437940bb8006))) (q (q (w 0x2ec254841b087e 0x43c00186610ebe 0x1dcc2f388f90f72 0x10fc27c416f8006) (w 0x12a420d88a10de6 0xc05d86610ebe 0x17da0b7c16f0ed2 0x5bc3b385df0b36)) (q (w 0xc3b985e70c3a 0x179c312416f8942 0xc240b7876c8613 0xfba0b7c0030ee6) (w 0x4e43b443098bd2 0x106c0b787750612 0xc3b980bb0952 0x2b3a0b7c3ed0aee)))) (q (q (q (w 0x2ec330875f0952 0x5bc37943558006 0x17a410f416f86aa 0x1dd4447875c843f) (w 0x106c314837686ab 0xc3b980bb0952 0x87c268416f82de 0x87e1f683d3081a)) (q (w 0x1da410f8309000d 0x1dcc05d84f102de 0x258a001c3ed0006 0xc419d40bb932e) (w 0x87e0928a7282df 0x238a1b6c0831459 0x107427b4377869a 0x89c50c43a789c6))) (q (q (w 0x17ec40982c10c22 0x14340018508844f 0x10e64b6876487df 0x1c62221c103128d) (w 0xe84221834b1086 0x15c24683790b7a 0x155c03484510b3e 0xde42cf4057824a)) (q (w 0x77c3b685130a8e 0x10e40418719058a 0x1d742ab80570eca 0x243b94057891e) (w 0x762004c12500ae 0x16dc38c82a100be 0x5042a3810301ea 0xde43af819103be))))))) (q (q (q (q (q (q (w 0x1c4442687c680af 0x64c26a405f85be 0x29f423884a5028e 0x16f407a80db0282) (w 0x61c3d341d98b9a 0x76438c81030282 0x2402b845d00be 0x123424585570eba)) (q (w 0x219a02bc12508a2 0x213442d405f8202 0x117416f81d98e22 0x49412e80090873) (w 0x10e43af405780ae 0x2409280570cc2 0x15e15c86188013 0x12cc42b82dd05f5))) (q (q (w 0x17ec30d8a19048e 0xeba21cc6b50d42 0x29436443af898e 0x2702221c17502e2) (w 0xbcc0b4449f8bd6 0xfc1fa83728943 0xfd61fc86c686e7 0x21ca1adc02d06b5)) (q (w 0xb7c38e43f988b6 0x72c14b445b8f2a 0x178c51944a58bc6 0x13e6172871e8967) (w 0x1d9c3b980010ed1 0x112425881588a03 0xb7c16c81d88a07 0x23dc04187188a37)))) (q (q (q (w 0x14be16c87a70a36 0x215a105c2c10415 0x20225dc2cb0976 0x12b442f40818b72) (w 0x13f653184fb09fa 0x191c45f83510539 0x164444186890402 0x9ec29f85fe853b)) (q (w 0x201c272829d08fa 0x2c2b788130526 0xa4e0f2837f0532 0x1aac407844d0539) (w 0x79414982f70c2a 0xa64005856f06fe 0x22fc1f186b68527 0x91c50c42018402))) (q (q (w 0x5ca1a8c813053b 0x18bc37d453f8292 0x65e0cb86868aef 0x31a056c1a50159) (w 0x42407740c78aca 0x82e2b6820a81df 0x6c20f0c18903c1 0x154c11145958aae)) (q (w 0x11b62f0846c8447 0xf3a2cdc22f1079 0x268c21c433f867e 0x10e631b88ca879f) (w 0x1194233897702dd 0x217451289de82df 0xef622383bd0962 0x5be561821902dd))))) (q (q (q (q (w 0x8662f683131299 0x12c442e851f0779 0x6ec3a643138002 0xd1c4c286e88377) (w 0x25043cb43bd868a 0x16ae3d0851f8f2a 0x28622d6c98f03ed 0x131454345f79106)) (q (w 0x18962b18a808bff 0x852170c2e10a19 0xfec50c421587fe 0x91c2a443fd87fa) (w 0x1141d0462b8482 0x1dc420540458746 0x244c2da858d0a8e 0x19a61bf831b1266))) (q (q (w 0x122c205824d0c99 0x48c57085d10bb2 0x1ade0c3865a849b 0x772249c0830925) (w 0x207a363c4e509ce 0x1b762ab86c983be 0x129a370c4330681 0x23ba253c14b098a)) (q (w 0xf7c19d46f1811e 0xf7e30286208677 0x20d206fc0df10a9 0x77237dc4530986) (w 0x11ac23384490896 0x19ec16d84ba8e83 0x12ee04e817d09c6 0x47e08f84591055)))) (q (q (q (w 0x26823a2c4b90c21 0x149c30b454f8a9e 0x185e2af85b5069e 0xd3c25f85b51135) (w 0x1de43358a60869f 0x16e4224844b078e 0x1dcc2ef8a788e9b 0x146a3a7c7670eca)) (q (w 0x14ba28dc75d0246 0x48c3b3851b00fa 0x29da28dc7650eba 0x146c3af452f8876) (w 0xafa28dc75d0566 0xa643a785f10642 0xe4c1d947518a36 0xda40418a9f0006))) (q (q (w 0xb2600481210592 0xde43abc0550ed9 0x1d6e1dc83b30aca 0x1db43aac755081d) (w 0x18bc0ef875b06ce 0x76425e8305061e 0x15dc164852f0ed6 0x1a432742c98ece)) (q (w 0x27a40e1838e860b 0x77c0fc86c1081e 0x243b4876104ae 0x148c28d83050c26) (w 0x1c6406482c50eda 0x1a4041807d11ea 0x95e3b3874f0eca 0x180427d8157044d)))))) (q (q (q (q (q (w 0xd42113c4e1095a 0x1dc4e1430589c2 0x213203bc6b50dc6 0x49e27b8127097a) (w 0x162c186829f022d 0x1a5435a86670dc6 0x90c09383f50842 0x1134227899711a6)) (q (w 0x203c24388c10b6a 0xdfc3b387610ede 0x32402e8176824f 0x213c3038605055a) (w 0xa6418d85ed0816 0xa343a2405d8222 0x1d742ed86d31532 0xe74025802d00ba))) (q (q (w 0xdfc3b0876f0746 0x184202ec4e10eea 0x17421084f300ee 0x137c27087610ede) (w 0x7fc11c837f09b6 0x169202ec5130b5e 0x158c2148587045a 0x1743b985e70c52)) (q (w 0x8e427087750e5e 0x1564289876d0a22 0xdfc0ed854680bb 0x1d5a02ec05d0ab2) (w 0x78c3b985010bc2 0x102c30e875d0c52 0x156402e85bd0b7e 0xdfc270877508f2)))) (q (q (q (w 0x1634140405d9266 0x1762aa837f00ba 0x8042c788470785 0x11342d8837f0aaa) (w 0x18b41f74077889e 0x5de0c9876a8193 0x78e47c8135000d 0x8b62658a5f0e75)) (q (w 0xa0625a80090ecd 0x11ba156c57f1115 0x9b4133430d86de 0xd460c6892884cf) (w 0x18921b7c5bf0c39 0xa043b5438f8bba 0xd9438c428187d2 0x11641b6838d0682))) (q (q (w 0x1cbc246848b021a 0x17a42b3812506cb 0x1d9c09289da8787 0x17a42b1876d0012) (w 0xfd61e187650502 0xf0c3b282810af5 0x111414084648787 0x243b385e9091a)) (q (w 0xe4020885a8503 0xa041a58537038a 0x11142ea88690786 0xfd42f4848d0b86) (w 0x10609280090ece 0x1d9a0e2c88f0a39 0xa062ef85dd1192 0xd521e1c88f0ee9))))) (q (q (q (q (w 0x12d40f343f5911a 0xd52214c76703cf 0xfa43b582b50e9e 0x1da42f886610ebe) (w 0xd5622e83950082 0x17741fac2b507e9 0x17c4330875f0eda 0x1043b483e90ed6)) (q (w 0xde44aa444d8ace 0x144c2a988e9076a 0xfa43b584b510fe 0x159c0208769088e) (w 0x1a41aa8767089a 0x17742b1888c889b 0x1dd444a876d08df 0xfa43b584b5155a))) (q (q (w 0x11343b280410ed2 0x19841fa875e8a23 0x1dac02087690be2 0x14443b385df07d2) (w 0x1d9402086ba87eb 0x158c3b6887f089a 0x17740e243f587ea 0x19843af83e90ed6)) (q (w 0x1d9443f80410ed2 0x170c53c41c58be2 0x227c003877511ba 0xde4001840d086a) (w 0xd541da83b90ece 0x1043b483e90ed6 0xc0b240078ace 0x10361bc8a0282cb)))) (q (q (q (w 0x1c640a381650762 0x1c03e813f0106 0x1d942b3887f030e 0x10a2003c1c50eda) (w 0x1d94003834b06aa 0x1043b483e90ed6 0x22cc3b640078e22 0xe84140888d0ac6)) (q (w 0x1043b4877b0ab2 0x1c1ca887f07ea 0x1d7c1f4876b0786 0x17c402087690cc2) (w 0x27ea003c85110fe 0x160c42e404189be 0x22fa0b2c6d7078e 0x23c47841c58416))) (q (q (w 0xd560e487a68503 0xf0e25d817d095d 0x24a064c1770191 0x1dd2049c6130c5e) (w 0x7bc3db4177849a 0xb7416684670a26 0x12d4013876d0eb6 0xeb42b283a90bf6)) (q (w 0x285c1b2836d0e32 0x17bc3b0876f0e5e 0x122c003877302ee 0x2b8422281310246) (w 0x5d42e986f283df 0x43c38c84151036 0x6b2087c1870722 0x61c0878a8f01ba))))))))) (q (q (q (q (q (q (q (q (w 0x1d843b783c30e22 0x4c4091848b02ee 0x7bc3b28ae1088a 0x1dac003845d0a02) (w 0xec387876c821f 0x50444d88bf0072 0x1d940f1871901fa 0x43439786e114ae)) (q (w 0x175422285c30b3e 0x64c28384a909b2 0x43409885cb0f4e 0x5dc2f78123021e) (w 0x155c003845d0a02 0x1dca087c0070ee6 0x16ea0bbc0070aae 0x78e28983190fee))) (q (q (w 0x1db42b2822d0f4d 0x1da40bb847b03c6 0x17ec30c82eb1432 0x5de08787670012) (w 0x1dec10082dd12cd 0xbd40bb87650fa6 0x1dbc4368a190c32 0x242fd87690ec2)) (q (w 0x43c00387730ece 0x16d44cb807682ef 0x1d843b78821101e 0x80447580070ee6) (w 0x1dbc3b287d30ef6 0x1da400387730ec2 0x164408787670012 0x64c49187a683c7)))) (q (q (q (w 0x8b60c6892283df 0x5dc0f1843b03dd 0x85a0bbc10f0ece 0x1c440c381d90926) (w 0x2224027807683b3 0x1f4c3bd88211182 0x1d8407c81d90eca 0x138448d87110ede)) (q (w 0x43c3b380090ed2 0x138450c80070ee6 0x43c3b380090ed2 0x1c44265835e80ef) (w 0x1dc3b581770b7a 0x48c16f810f0ece 0x1d943e9866882ef 0x7620f1c0070ee6))) (q (q (w 0x7663b3871101f2 0x1dd40f183950ea1 0x1d9c004876902ee 0x215a0f1c123021e) (w 0xb74210847d00ba 0x1dbc27f8a3709f6 0x1c3b982cd0ec2 0x13c227811683df)) (q (w 0xf1c460880f0cd6 0x13d437c842109ea 0xa643b0876f03de 0x43c3b380090ed2) (w 0xb741f54117883a 0x136c23e844300ba 0x1d843b784f709be 0x1c440c3831b03c6))))) (q (q (q (q (w 0x9fc37982cd0ed2 0x1c3b981d90eca 0x48c0bb877505be 0x45c08787670012) (w 0x1dcc3e9876503c6 0x48c16f81d9000e 0x28e43b6405d821e 0x45e2e285e10c9a)) (q (w 0x49c1a584f30739 0x45c02e84a908ea 0x7643b287d30ef6 0x5dc3ba82df109a) (w 0x43c3b380090ed2 0x1dac09180070ee6 0x8ec11f854880bb 0x1dd427880c8822f))) (q (q (w 0xeca02ec05d02ee 0x32654f83690006 0x47402fc05f0f21 0xde43bd836d0192) (w 0x11443b484550e5e 0x326087876700ba 0x1154397836d00bd 0x476087876700ba)) (q (w 0x1a41d0834b06a9 0x155c08e876500be 0x43c3b380070ee6 0x249202fc1230192) (w 0x1dd4326840b03aa 0xdfc499811100ee 0x11142ec85d10aaa 0x1d9c02e84510ed2)))) (q (q (q (w 0x1dcc02f876b021e 0x4440ec4077800e 0x1da422284831236 0x17422880770eca) (w 0x17c3b5810f0ece 0x13843a887748193 0x17422887690192 0x17c3b5810f0ece)) (q (w 0x279c27b405d80ee 0x17412e405f8972 0x1de462826480bb 0x1da064c5a90656) (w 0x1d3444d4077865e 0x1924235410f9386 0x112c1d2804d00e6 0xddc210834d0402))) (q (q (w 0x1ef43b08561021e 0x8ac3b780631362 0x17ec3b384b50c22 0x1c3b9805d0eba) (w 0xde44ad876c823b 0x15343b2859f0aca 0x32403b85a7023a 0x55403189490b1a)) (q (w 0x1dbc3978003079a 0x1844115857d08f2 0x1d7409284b50bf6 0x1743b380930eea) (w 0x58c38c40038ed6 0x18e092849312da 0x220c2a385b5137d 0x167c1bc81df0aae)))))) (q (q (q (q (q (w 0x1d743b087bd1292 0x17ec003877300ba 0x18541bc859480ef 0x1dcc02e875d0b3e) (w 0xff421340c9800e 0x17c47284f702f6 0xbe434086c30192 0x18c38882d300ee)) (q (w 0x1844115876f0eca 0x1d743b384b50bf6 0x55c0ac406380ba 0x17c472810f0e9a) (w 0xe9c2fd86110456 0x56c2354077896a 0x43c25a81d3069a 0xe9c08e807709ba))) (q (q (w 0x1d843b7800300c6 0x1844115875d08f2 0x17404987750bf6 0x6443b3876b096a) (w 0xc2ab85008007 0x151a001c0070ee6 0x11142da82a5140a 0xbc432240638b72)) (q (w 0x17400382be80ef 0x1652001c0030127 0xc3c311877b0b1a 0x1c3b9805d0eba) (w 0x1dd41ca862f0ed2 0x95c16440c98012 0x174003875d0ee6 0x1dd4064845d0eca)))) (q (q (q (w 0x17400382bf0006 0x43e2fd82708193 0x77c0f281bb0c95 0x1d840878779078e) (w 0x138402f88130d56 0x1da444782270bf6 0x1dbc02e875d0012 0x155c001876b0192)) (q (w 0x2a92001c0070ee6 0xbcc0ef85570cee 0x262c688b4800f 0xc84430863707dd) (w 0xe00184f10126 0x16b202ec41503d1 0xadc001409383ae 0xc0432e80c68193))) (q (q (w 0x43e1f288ce818f 0xbcc0ef89f90c31 0x2060408844823b 0xa2c19085f11081) (w 0x55e26388fc824f 0xc320acc2b10005 0x9f432a41638992 0x6ee1a585a082ef)) (q (w 0x8120eac28d08d5 0xcac181830b0b0e 0x45400d8a4c83b3 0x24c4b841e3888e) (w 0x154c2348ab10b02 0x1de20f4c2750382 0x17ec171881300be 0x8161f38a2283df))))) (q (q (q (q (w 0x11ac01985211445 0x43210bc85511aa 0x13241b042578bd6 0xac60e9852a84bb) (w 0x1f92157c2af0005 0xafe3f882b79282 0xb2638f89410e39 0x11ac08784491385)) (q (w 0x190c11581c108ce 0xbea181c5fb11aa 0x24bc13242fb8d3a 0x17c2fb430b8316) (w 0x17ec17382d3044e 0x16625c8058844f 0x1a2a169c68105f5 0x1b430b42fb85ba))) (q (q (w 0x1b61a9855f074a 0xc6615d82d90005 0xa195c82302c1 0x3ec14b42bb8576) (w 0x1e41a340fb850e 0x1a8a197c1411356 0x534186435589b6 0x13c2cd414d8032)) (q (w 0xc3613a82a30542 0x2c1518177054d 0xc643cc41778532 0xb8c19942a3857a) (w 0x3ac199c2990016 0x7040a1435f81c6 0x2f622980bc86c3 0x5ca165c2cb10ad)))) (q (q (q (w 0x9e2051c0a3063a 0x51c051c0a3087a 0x6438340f781ee 0x1e5c16f871e82e7) (w 0xda620284e886cb 0x135a0b9c01f02e5 0xf24282850d033e 0xbb403b439187a6)) (q (w 0x19e033839280ef 0x260a1d4c10110e9 0xe2c2cf43ad84ca 0xf0e290846a8717) (w 0xf261fe84e309ed 0x22fa0c5c18b02ad 0x137425a8201138a 0xd9c23643d389c6))) (q (q (w 0xfa63ac800287cb 0xa085c10b0005 0x63c53640ff81fe 0xa1e143800287d7) (w 0x25421f7c4ad09f5 0x40c0b143f58b7e 0x416082800282c7 0xa14bc2970005)) (q (w 0x41c001440b905e 0x3ce0798002820f 0xa14ac2950005 0x178c00144158bca) (w 0xa161428002884f 0xa0e5c1cb0005 0xa2c0e741cd839a 0x10a641c8002839f))))))) (q (q (q (q (q (q (w 0xa21ac9350005 0x25d4001443d9126 0x5600a80028887 0xa1cfc39f0005) (w 0x34001444d940e 0x4e0098002801b 0xa13cc2790005 0x1294001444f89d6)) (q (w 0x11b6259800288d3 0xa23ac6fb0005 0x3dc00140fb81f6 0x28e051800281ef) (w 0xf92001c95d0005 0xda4409428b8516 0x1c021b4c5fb0c32 0x15841d18075032a))) (q (q (w 0x66431b88530f96 0xc5c1fe82150952 0xbe417b80c905c6 0x1e043d687eb05d6) (w 0x12c425f83690fb2 0x1f643d687eb09e2 0x228c1af8302832b 0x186440984050192)) (q (w 0x6543c087ad0fd6 0x2c2181c7d90bf6 0x4ec03a81610112 0x10e40b8809f0f96) (w 0x9bc38082530a7e 0x18dc19b82650292 0x10dc1a840898e92 0x13e40c28088813f)))) (q (q (q (w 0x32419084f105ca 0xbe417b86450cde 0x6643f5830305d6 0x65445f822b0f02) (w 0xff410a83a28113 0x21541af81f88277 0x61645180c882c3 0x6140cac1df0f01)) (q (w 0x9d406441858f02 0x6563c08195054a 0x188c1c0826304a1 0x18c43a4804910b2) (w 0x8e414d40498222 0x119c4b884a90d6e 0x1fac19080e301aa 0x65427c82e30222))) (q (q (w 0x18c40c282eb0192 0x1f640cc8089057e 0x35446f833081ab 0x65406484f90092) (w 0x22415f818505d6 0x6643ec87ad0f02 0x11e07e80468093 0xf82024c2b30091)) (q (w 0x246413c408985ee 0x38e142829681ab 0x191a0c2c2cd05f5 0x257a0cac879083e) (w 0x40c479419988a2 0x1f241bf8a6884a3 0x2522131c1df0aae 0x43c10b42658ef2))))) (q (q (q (q (w 0x9be2fd84b508d6 0x85e46a88fb042d 0xcc2142c17b0845 0x16e422582a50176) (w 0xa6e16487288177 0x2b605683ed0929 0xd8c2c285650a61 0x1f409481408593)) (q (w 0x3f407883ca8253 0xbee4fa84fc81fb 0x27b2181c2bd0f2d 0xc643f7433788aa) (w 0xe062da80ba86a3 0xc0e3f783510605 0x90e12182471145 0x3ba1a8c2870ce1))) (q (q (w 0x462077c1cd00fe 0x2204153805104fa 0x19940ef8557159a 0x1c7a1e5c2f30d0a) (w 0xc044e782e50cb6 0x7dc03a81b70f96 0x25a438082530c9e 0x1efc08887e90352)) (q (w 0x15dc0ef855711da 0x644064830f0606 0x6a415987808353 0x40441f41a98f2e) (w 0xf96172871287c3 0xb140da836d0e6d 0xa2e2b2828a86db 0x10161f6842d02e5)))) (q (q (q (w 0xa2c162845306da 0xa2c202839e8517 0xa2e162845306da 0xee41d8807d0689) (w 0x13fc0bc806686db 0xe7e172872080cf 0xed4251838d00ce 0x12a41f0807d003e)) (q (w 0x10ec0d583ed0836 0x1ec2b2836d085a 0x10a40da82c50bc2 0x1352033c3670516) (w 0xfb421d806707ae 0x6ac03d856506da 0x6d4162828b07c2 0x5ca033c3670bc2))) (q (q (w 0x275a03dc45508a6 0x138411341738b92 0x6d631688a88357 0x89e009808d1371) (w 0x1ef2145c4dd07dd 0x270c32289f5053a 0x160c1d386d10daa 0x133c50d429d8c1e)) (q (w 0xb04115829c858b 0x204c25a88bf00be 0xb640ac429d8bf6 0xdb61fd816486cf) (w 0xe361a684210739 0xa43238aa10c91 0x274c1d2844b02b6 0x270c1a68421137e)))))) (q (q (q (q (q (w 0x22fc1c1822b0e82 0x137427184b507a6 0x105a1d8c5fb0aaa 0x25221dac97f0476) (w 0x13c41343b98b22 0xfc4195404f9146 0xa5a195c3cd06e6 0x162c0d743cd914e)) (q (w 0x1a220d7c6b10db6 0xbb414c800b032a 0xdfc1e243d785e2 0x18d4354869e87c3) (w 0x139c20143ef8d72 0x242a1f8c3fd0b1e 0x1343244037806e 0x1361d2839d0052))) (q (q (w 0x1c5a1cec4b511a9 0x1dfa201c2f905c6 0x22fc3c64405896a 0xcae1958166883f) (w 0x10a63bf89410f01 0x2732229c1590f01 0xa2c1e3818512fe 0x11562fd817f0846)) (q (w 0x1d3223dc1a90fe1 0x7d21e4c22f0792 0x28c413c402f805e 0x223ec5410026) (w 0x133428744838aba 0x128e2708132892b 0x12963c280670ef9 0x1e643fd862f0789)))) (q (q (q (w 0x7c445183d70112 0x18ec352804503da 0x7041bf84850226 0x1fd414c800b037e) (w 0x9d417188450ac2 0x291c3a385da808b 0x1a1414c800b03be 0x1fd442a809305a2)) (q (w 0x7b613a82e30ac2 0x1142da837f12a9 0x1162b0800103da 0x1bfa0f6c26b046d) (w 0x7c638087091282 0x8de2bf810f0a9d 0x167a0b6c0a102d9 0xde4566426b868a))) (q (q (w 0xd0e00e8342868b 0xa2e4d4828b13b9 0x26aa07dc41501f5 0x4b414143d78336) (w 0x426084814c825b 0x11a001c4150005 0x15b41bd404780fe 0xa0e2c887ec829b)) (q (w 0x270a1bdc415072d 0x8407b43978ada 0x3de11f83b48043 0x28a197c19b065d) (w 0x5c11340a38312 0x3560c480d4802f 0x12113c38507e1 0x15541494005837e))))) (q (q (q (q (w 0xcc611783308527 0x15a1c2c27b0795 0x19c3ca40578b22 0x1b7a1dac79b0f26) (w 0xb6437483f18566 0xb641f844858f7e 0x90c16c897087e3 0xdfc2ca8ab105c6)) (q (w 0x1b9c00e826a8487 0x1ba4251824284d7 0x19c36686c507e2 0x724012424384d6) (w 0x961a182430dd6 0x9601284850d95 0x3240d9834708e5 0xd0c0128105082a))) (q (q (w 0x3b451a804c804b 0x226c0e180d105be 0xd4c0a185f31186 0x9aa068c357096a) (w 0x9436c85570002 0x50e0258330804b 0x1b7a0d9c4b506c1 0x943e182bd0632)) (q (w 0x7e411086ce804b 0x22fc481424383fa 0x105414b42138426 0x117c230864284d7) (w 0x9218cc1c10e86 0x66011801f0032 0x7e090811b0049 0xb22011c4590259)))) (q (q (q (w 0x221c4bd411b8baa 0x6c44aa858d0b6e 0x1740ba412d83be 0x8cc0e7405d8916) (w 0xd8c2b28884839f 0xcc61b884348467 0x1c8201bc03b006d 0x29c012434385be)) (q (w 0x5c40ba81470292 0x5261b38782814f 0xd8e356834791c2 0x191c0fc80730f99) (w 0x1fcc201808900ce 0x1efc0f28ab11332 0x3241b1878303be 0x43ed83470f32))) (q (q (w 0xa8c3fc87f50f62 0x22615187f90aae 0x1fca1a3c2d90f31 0x9ac21387db0906) (w 0x75c1508273052e 0x1fca1b1c2a30ff2 0x72c12a81d70732 0xbc41b18279036e)) (q (w 0x8e404487fb0e96 0x1e0c1a182a30ff2 0x243c39041cb82b2 0x37408280ff0fb6) (w 0x7ea0e5c1cb0687 0x157445743638aae 0x1e6416c81ca86e3 0x1fe40d387f28397)))))))) (q (q (q (q (q (q (q (w 0x155449c43998546 0xa8c3fc80670f9a 0x25043ed43998732 0x90415187f90732) (w 0x228c46d4247848e 0x91c0e580c903b6 0xcc01888548397 0xce63408338848f)) (q (w 0x1642a82d10009 0x1fcc03380450f99 0x1f6c15987830f7e 0x1fe406485570002) (w 0x155c3fc40458546 0x287c0fd43998546 0x1c0c16f825f0116 0x27f2045c7cd14e6))) (q (q (w 0xfc612d89cb00c2 0x162c52785290db5 0x103c4f489990116 0x1ec436081df1166) (w 0x1e641a181cb0112 0xa8c3fc8399008a 0xb740e3408b8782 0x191c33a83f103ee)) (q (w 0x2043fa87b10c76 0x1f6c3f980670f9a 0xa8c3fc89990002 0x225c040c0450f32) (w 0xdfc1e083a103be 0x43ed80670f9a 0x1fcc15187f90732 0x77c04041cb8116)))) (q (q (q (w 0x19c3e681cb00e6 0x1f6c1e0808b0fe6 0xa8c3fc83990002 0x116022879905b2) (w 0x24b2039c2f50771 0x18644198a190572 0x2062fd85131106 0x22e0fc806b0d19)) (q (w 0x3241cf874b093d 0x3a425b86428397 0x77c45e42a38382 0x1d412f864e8687) (w 0xe4621783908733 0xe7e3b1896d0049 0x621b7c5bd06dd 0xee60da86210c0a))) (q (q (w 0x1634088882514b1 0xf141a182a706f2 0x249c00c440383be 0x1186261850a88bf) (w 0x62239c42f0031 0x92c284842f0986 0x117a241c1a514a2 0x62170c2e107b6)) (q (w 0x694493892b092a 0x12164868794834b 0x1e0224fc0450fcd 0x1222251c77f0002) (w 0x188c2e88a430826 0x62209c5eb0c42 0x37419544b18a2a 0x12d41a5837308d6))))) (q (q (q (q (w 0x83610682fc8657 0x129a17ec62d0771 0x25ea1dcc60508ae 0x174424444b38b1a) (w 0x85e17182168913 0xe2c09282570031 0x1adc343801884af 0x173414b44bb831e)) (q (w 0xd2c2eb83cc8987 0x15f421385350a66 0x13264a08048879b 0x1882266c4370031) (w 0xbac088837913e6 0x17ac55882cf078a 0x17441bc812c89ab 0x4b62f5848d0916))) (q (q (w 0xb4434244d78222 0x136611789450c82 0xa9c3c482eb0965 0x19440d644b383be) (w 0x41c49e829689cf 0x13a655a8296820f 0x12ce2ab84d70965 0xf1425983790911)) (q (w 0xfaa244c5570bd6 0x112c2dd43eb824a 0x24c06f44b384fa 0x52c05140df84ea) (w 0xa9413d833889af 0x16640fd44eb854e 0x13de14f8ac089e7 0x13e641889590049)))) (q (q (q (w 0x6fc075806510d5 0x1bd40c7805c89fb 0x1406092839504fe 0x46e12b811b1059) (w 0x95e21385010efa 0x144c15c82dd13a1 0xf5417582570f0a 0x56425a82cd0c26)) (q (w 0x10a212bc55705b2 0xb6412b850182b2 0x6b212bc2d90782 0xae40fb85b50522) (w 0xb44171820d0f6e 0xf0625a894509fa 0x1e6a282c0c90eed 0x8bc1e0450f8192))) (q (q (w 0x155c309825707aa 0x1f9a1e0c2571022 0x1e642ab80010396 0x28ea12bc2570782) (w 0xdb427f43c180ee 0x1a2c19281d309f6 0xbc417682990016 0xb741b6c4b512ee)) (q (w 0x88c29382c28a23 0x103c4f4851300aa 0x12cc076405583be 0x17f424c851900ca) (w 0xfec42b82130956 0xb7c19284fb09fe 0xbc417680770cb2 0xa6400584b512ee)))))) (q (q (q (q (q (w 0x157428840778dde 0xb6403b836c8587 0xb0c12b82dd0002 0x237c0a1407784ae) (w 0xa4410b42c3928a 0xb0c0fd81f50ac2 0x2514171887911da 0xa6400588df05a2)) (q (w 0xe72161c4b512ee 0x14aa0eac4b503aa 0x18ec0ca81d300d6 0xba40ea80e102b6) (w 0x19e435e86d70d32 0x71c33a867d0cfe 0x2c19a81f703f6 0xb0425a89770532))) (q (q (w 0x1943f0846a832b 0x12d41e1839c86db 0x9f406582a48787 0xba443780ec8197) (w 0x240c29084aa81db 0x239427f83fb0426 0xf0c06580ed02b6 0x1bbc160833503ee)) (q (w 0x25dc14c800b032a 0x3b625a836d0586 0xe6c03a818109fd 0xeec39880c2832b) (w 0x1afc0ca80c386ba 0x1a7435086a70ce6 0x7f442e881905fe 0xdb411282e70456)))) (q (q (q (w 0x6560ff8203096a 0x6540de85810f5d 0xac2076c4b501da 0xba40ae815b0162) (w 0x1af436b869903aa 0x71c33e867f0cf2 0x15742b084b503e6 0xe74102846a8163)) (q (w 0x81446b415d896a 0x50c19f82a508ca 0x2c40fa815d0196 0x25dc19a8339048a) (w 0x157416082c3096a 0x752058c0ed0ac2 0x191413b86d101ce 0xcc01681f48197))) (q (q (w 0x11ac014802e805b 0x2c406581d7005a 0xb0c25a89770582 0x30a014c0ed0aba) (w 0x1a7435086a70d7e 0x8ac42e881905fe 0x158423c84b50c26 0xb60ff82030aba)) (q (w 0x8ac1ce80311031 0x11e40768029005a 0x12d403b82570c26 0xb44a081a8805b) (w 0x1634134402d80ee 0xbe2fc85af0c4e 0xd8c0fb802b0781 0xc63fa82d903be))))) (q (q (q (q (w 0xce12b802d13d2 0x215c22480cd0939 0xb7c01984ed062e 0xbb414c800b0c26) (w 0x18435f866d05e2 0xbc01886ef0fea 0xbac01687e70bd6 0xb4022855704ae)) (q (w 0x1f9c0e5879905ba 0xb601685570002 0xbe30884a90855 0x71c33f86d70b06) (w 0x9040fb81fb0056 0x184c16c82cd13a2 0x10dc1ee85f907aa 0x17ac31086050032))) (q (q (w 0xb417581b50c5a 0xce12081a68063 0xc41ea82cd13a2 0x18b430986230b1a) (w 0xd92018c2eb005a 0x250417582fd013e 0x17b4190802d0c5a 0xc64a080310f02)) (q (w 0xb241fa837303d9 0x173c2df87850eee 0x7dc0db8ae10b12 0x184c160820d0482) (w 0x181400c85d107aa 0x744a681b50c42 0x6a4175862d0bd6 0x1de01680311282)))) (q (q (q (w 0x1dc16080330419 0x188c2c683d50c26 0xb401882eb0c5a 0xf740a6802e8063) (w 0x181400c840f086e 0x188c310858d0bf2 0xbe0da862d0bd6 0x7dc01582d90781)) (q (w 0x163432781df081e 0xbc401787eb0c46 0xae31682eb05da 0x47c3cd839f0825) (w 0x18843028019015a 0x6a40da862d0bd6 0x18b43aa402f9282 0x2504018802b005e))) (q (q (w 0x2532015c2eb005a 0x862017c62d0bd6 0x155c015821d0c5a 0xd92018c01d005a) (w 0x77c0fb81b904f2 0x132401884290022 0x155c015821d005e 0xbac01689410c5a)) (q (w 0x1fc0124011803a 0x5d425d85150142 0x1bd409280130042 0x564389878302d2) (w 0xca40bc82d905be 0x151a015c011003a 0x16c42da810f067a 0x7ec148846708d6))))))) (q (q (q (w 0xb443db837103ee 0xb625a894509fa 0x1e643c783d50c1a 0x8bc016402f8056) (w 0xabc282402d87aa 0xac01781cb005a 0x12c03184e68057 0x12d41b6864f03be)) (q (w 0xbe03c8024805b 0x25dc1b6802d02ed 0xb7c16c85eb096a 0x44452240318022) (w 0x2b34153858d06f2 0xce2f581df0686 0x1de0db80ff052d 0xae01580110065))) (q (q (w 0x228c168894510f1 0x12d44bb82990016 0x2b60e587988067 0x13440b583ed0501) (w 0x135c051820f01aa 0x5a437a804301fe 0xb7c0ac87130f06 0x74194817905b2)) (q (w 0x30e18d87768163 0x2c4065c613060e 0xc4015c02b0022 0x9cc0db84e88063) (w 0xa840fb83790222 0x3fc0ef8acd054e 0x17ac16c82df0e42 0xc6018802b0022)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,990909030104014900),(2,32039744200983618242379794),(3,968343746993725495),(4,9445777915210573406300),(5,1491011),(6,120960709206068),(7,17114521813),(8,9408794307239032119344),(9,9408636703796895031348),(10,1026937826451808308),(11,77076658673141387415822388),(12,14631420108),(13,14647097636781151133702),(14,163),(15,1237124),(16,9408560139853779574836),(17,968374535735902355),(18,9798992004),(20,20937795345360829513076504219590459436),(21,42373686157773705848717394715433369644),(22,334873574507019250551655703796259517333527),(23,80274080735364),(24,42373686157773705848717394716171567148),(25,29319587351400705134264324),(26,7674764365205163180177),(27,1098996520873697413),(30,139649050722388),(32,436896997912944672),(33,140200551743650),(34,15033172055),(35,882795697455374469),(36,8301998720050741059670),(38,257515709381282297887949234194),(39,34088551882759),(41,262463238002839705312464781316),(42,20937795367649190976792008097907793966),(43,572024229865472047),(44,38387490386849135392669740),(45,7859249834636969386117),(46,968383883799429270),(47,67076719624269),(48,14905446628856175190060),(49,9076766415365159182374),(50,57179235549189),(51,15369674953),(54,32040260844942165887533129),(57,8523358255),(59,1098976176149790757),(61,117112150016204),(64,2576128494387888602108579734306860),(67,139648446742593),(68,123153825923159),(69,17614380473222771350600730371170795527),(73,468404601172123684),(74,990910129817403540),(76,614084758006465190029912342648),(78,436900846606229533),(79,140752589529245),(81,77074998452662305608048692),(83,57430322841327352985862276),(85,38085074315865061505466390),(86,1148541064710979648),(89,10804756496),(90,123705863176220),(91,47834259185671),(92,55531042054197),(93,2109613261022515100666508888817668),(94,1098998719897116820),(95,7637744768020833730696),(96,139647976980564),(97,1148523470914060342),(99,9445764402767389851686),(100,1581108),(101,140200550858806),(103,105015642783906),(104,2150192940044204420501378899124276),(106,631415917375819351915316256820),(107,1031448024021835924),(108,1031442525657587809),(111,262474722835028543485797179398),(113,1098981124422664244),(114,139654687866944),(119,8449568138800999211060),(121,10000425012),(123,69825968087087),(124,117110270566547),(125,117108995416116),(126,923326994590113926),(127,10537312308),(130,14295408692),(131,73752592365613516999139380),(132,981901830580838533),(133,117108525670452),(134,135254628819094),(135,8187912261),(138,423386199232012295),(139,57179302666287),(141,1148552060767756489),(142,69826370871351),(143,17114521747),(147,66524816007221),(148,968384431541878919),(150,1148536112546644023),(152,14429905043),(153,51682885574711),(154,14430101639),(155,120407060562062),(156,572010485164728400),(157,572014332582895624),(164,123151745294390),(166,4021840609816753848364),(169,7010550964266418225297),(171,986405427121201300),(172,1499188),(175,7932820612307949322374),(176,32040371525391213169770504),(177,123709353992325),(178,1010191112280821755587106193452),(180,53330676531217),(182,7010483408622471749767),(183,2576168107259887873275469148864584),(185,140203706310846),(187,3910988997042844647428),(193,123705862881296),(194,224857241952302),(197,986405429335793812),(203,1013423728363749521),(204,1148536116775346377),(208,436895897998598161),(210,140752589430941),(212,140202094542912),(213,314468810091766577252920623133),(214,53332018872340),(215,970583075800420163719220756526),(216,60480119423031),(217,3837377684225969954869),(221,13221273653),(226,38386789261939053112442908),(228,123709353918621),(229,1148541064711774304),(230,125905155432500),(231,76775349758127589429379125),(232,125355869642884),(233,53332018831392),(234,13429680098955309187092),(236,77380624446286732218327202),(238,262470492295739760873408970758),(240,6752283039184582787217),(241,982953711112097338786042011701),(242,57180443566087),(243,53332153114692),(244,4649056943664940900405),(245,130307430383788),(247,2576128492272010163367046256451637),(248,1117010369560313872),(256,572014332448677958),(259,136349911810113),(260,69823350890549),(261,4021678473082940276764),(264,8523210791),(266,8523472967),(267,3394583755116994011156),(269,102266259734690),(271,118210990080145),(273,6778363942),(275,8523538511),(276,136349576364152),(278,123709354016925),(279,67),(281,125907840344200),(282,4949474988141426546028659145416852),(283,67078330294349),(289,32040371430817269121417224),(291,37936842579973),(292,9150598491985956544632),(293,1153045213960839328),(294,17114521783),(295,7600779218981177393286),(296,125908847075461),(300,292764215503224849),(302,1013427027905683604),(304,617050328453922884),(305,64080447682188219385364535),(306,2576138398512259912545276376047660),(307,102266460979345),(309,959364588171853876),(311,314466089565883026525785522196),(312,69827176439887),(315,32038895664266476729499676),(316,9408623198495906701364),(319,436899746289295377),(320,7674624745370176069774),(321,572014334059143215),(322,53331481567249),(323,12013690932),(324,8302030241949530955840),(325,172883715272948066173715475661048672256032),(326,1639370194458026028),(329,38387859384777706301743148),(330,11074183220),(331,1098976176620339252),(333,1117010369560412188),(334,314468810202492093086023884866),(337,454916894383054877),(340,51682885623830),(341,6107603012),(342,67076987985997),(347,1144030862041358423),(348,57181181829167),(349,2039860),(351,1144031967324389497),(353,36573585099049133077340208),(354,7859236301295347466385),(355,135802438246557),(356,1099004218328064201),(357,2150158270771006118245675859017757),(359,3691421718),(361,32038895686787773938122796),(362,572004986733994039),(363,8275485590898055752009130818682912),(368,140752589594784),(381,551278538056528997677131735270465764425760),(382,1148553160010858686),(384,125907840344228),(385,14362280022),(386,69825498636335),(387,106115690905654),(388,16711901399),(389,8117436684477937197204),(390,3173222820734921252885),(392,123160135065756),(393,544985588530061384),(394,436900846203306001),(395,262471398990104467996261335084),(396,544991085953966133),(399,76773873915004057493356686),(405,554661218047874865082946822229),(407,63776814436899185663033489),(408,1031442526463107124),(409,3910957470745605849092),(411,73752887671166672938623108),(412,38085074315869460088864812),(413,262473514794769751731304177668),(414,3689691127350883926025),(416,8043748802220925706402),(417,60480119357495),(418,109408386793527),(419,123158187999285),(420,1868003),(423,468429892288618569),(424,7859020123015071555636),(426,53332421566486),(427,6778691661),(428,6778691589),(429,11953868503918762827785),(431,3911092579834878287893),(432,3837377681477190885429),(434,117660630351958),(435,1499201),(436,314468810054886610900305330238),(437,604184865318429932429323190405),(438,468424944486055941),(439,140754603122926),(440,544991083806195750),(442,1026935627428962436),(443,436895898602676297),(445,959382175861153844),(448,257517523212801139293544562692),(450,2576165633192976558400393445752876),(451,9150598490336890814584),(452,12027664488512367419398),(453,14430101705),(454,3837359663229853835334),(455,136904567431383),(456,140752589586639),(457,117661570228358),(459,32946918338680239438708780),(460,544975691448770577),(462,59380138156052),(463,1031448024156020882),(467,572010485164662857),(468,117111747322013),(469,572024230267854903),(470,1148524020335132829),(471,8080633258976881049740),(472,21103948867121096387556457705734946862),(474,864746109674258496),(476,1148541614736203933),(478,7932829615108083712054),(479,105563250786368),(480,2150183025642303247210969714434052),(482,1153061699319283767),(483,15053020595190753755202),(484,21103644608691702647850617573237776428),(485,2576165633192976558402042981629996),(486,70126146885084519554785332),(487,38386863166017186210267190),(488,932334193106534532),(489,21103644626025281455358577397369192514),(490,876598),(491,86321730297989),(492,105565331071029),(493,1153045214363558048),(495,1153061708849963198),(496,9445881440824713617463),(498,100066027552821),(500,1013428127953821748),(501,118207433285765),(503,1182081069604059418390190195560087866774667280),(504,14905446628855638269990),(505,468427692459982865),(508,74357940935342691024519315),(510,8523489359),(513,9445881501848749719607),(514,954863183070994486),(515,136902083084342),(516,7933005284632488460420),(517,720662261908209716),(518,13355491383),(519,7382802487),(520,968388832272760966),(522,16443416628),(523,67627347935270),(527,1144014368158744630),(529,53331481591825),(531,16443547700),(532,963886880704634934),(537,1013422629590401181),(538,118211795779636),(540,15101141185),(542,118208037281844),(545,564567156693471051242527760436),(550,968391031362986036),(551,8560320698774203703348),(553,117653515976756),(554,38387305919400151960002577),(557,116561118724180),(559,1153045214296375456),(560,9445746396066267922592),(561,16710631478),(564,1031422182813761588),(566,1044961022799355956),(567,17114800357),(569,123709689569484),(570,123709756710964),(571,1130537661654278292),(573,117656200593472),(574,631412290155629643059306758196),(577,140752589594817),(578,7896161332229927927872),(580,1153061706768785463),(581,14430027926),(583,14430150839),(584,66527232049207),(585,905311496569012357),(586,1153045213423870109),(587,16710983744),(589,896273505350877192),(591,15034138720),(592,572010483352526865),(593,7896161326732369788982),(594,959366782899519542),(595,1126023616599310493),(597,53332421550148),(599,572010485097168925),(600,65894058020277164241461384),(605,918838788125540497),(609,1112523259386167348),(614,123709689569486),(617,1153045213558153376),(618,9445881501848749662261),(619,77077101404006355901227060),(620,262471096758536963352227266564),(629,311992928795566581653757542422),(631,38085074311363111413973031),(633,57177826181125),(635,982955826473932659667623084055),(636,64080078922979570349015124),(640,963886876610445364),(641,51683154108442),(642,100059853537332),(647,125351036977204),(650,7563957791726800871560),(655,963886881375723584),(658,981897982156275784),(659,468429893161099269),(661,101553347930352102320373776),(662,73753072138612911082086548),(663,17114603721),(669,17614380478176647349305520354847006726),(672,936844940499099784),(673,122105418783585388640698400),(677,9003056068993060544676),(680,59380406591561),(685,4464566973385440542788),(693,7248584740),(698,9150242665829321703544),(699,17114456257),(700,963850594338021462),(705,1639370194458083372),(709,1648386740299874350),(713,468429890946195488),(719,1761478),(720,6778552373),(725,1117010369560707136),(736,1022438075987951764),(749,14647106643980540108804),(761,55531444805705),(762,69825095983177),(767,140752589643933),(769,1153045214430568605),(772,17114603665),(774,105557411676212),(783,468429890946179080),(789,57179302780975),(797,1751936540138848260),(798,436895898602283028),(799,1769950938648330244),(800,1787965337157812228),(801,414377898519330836),(802,1751958533056086060),(803,1823994134176776196),(805,1842008532686258180),(807,66524144861192),(809,57178296033327),(811,468410097924710408),(815,8412417914134711410709),(821,3350807),(822,3318043),(825,3318049),(829,69823350824992),(832,1769972931565568044),(833,14905446628856108105760),(834,1783483730447679532),(836,1819512527466643500),(837,1842030525603495980),(838,32038895664264827462058000),(839,468414497783316497),(840,17181712529),(841,14499618272979467206722),(843,468427692459999249),(845,1031444175731146949),(853,51682885427219),(858,14942340130748496445506),(859,120409275211926),(862,3318097),(864,66527232188423),(867,2576128491667288976621953020477446),(868,57179302715414),(878,66525151551510),(880,557138912068595405627115962525),(888,7416370328338242347144),(902,468429892288651341),(915,53331481927712),(918,136352328237109),(920,5704917069),(921,125357748330601),(922,55529028624404),(924,905311496099233927),(926,1117012568181407864),(927,109963444289600),(928,32039928803546089866297350),(931,57177154953221),(937,73752592523262044281241748),(945,125909182521477),(956,2576128490155799620174094440783916),(975,139646432968758),(981,58280894718005),(983,486445941139406884),(985,109408789790758),(986,1026926276277772352),(987,32038969451238373051219972),(990,69825498669118),(991,6778445877),(993,1116972980930379896),(1008,57177826041861),(1023,140202431127709),(1029,136902620020800),(1032,4295409716),(1033,8523595838),(1034,136352394838070),(1037,936835043887792261),(1038,1148536116775297159),(1044,125351507066933),(1048,116558367064148),(1058,47832447205383),(1061,8121049126),(1067,262470492037476332793191841836),(1073,88521222914112),(1080,10134519894),(1082,959379434061930644),(1083,905311496099233937),(1084,262463237744594294381683556356),(1085,106113341505564),(1086,136903425425460),(1088,571992890495352870),(1089,38387490355314592152240172),(1095,572010484829003831),(1096,436900845800923153),(1101,454914145604223049),(1102,116561185243190),(1105,34088551882790),(1110,32039854985043497655476270),(1113,55531176271927),(1115,86321596080263),(1116,3959873574),(1117,8412616123095850721344),(1119,8523710556),(1122,855786744276295830),(1126,8412616117598292582454),(1128,567511831393189917),(1129,495453140192780361),(1131,7248511027),(1135,46732935602181),(1136,572014333119701047),(1139,13503584171039012610094),(1142,30240126844950),(1151,123314344747336098625716290),(1154,105563585773621),(1156,1013430876330582176),(1157,1098996520874180756),(1160,47834460495901),(1163,46734747344916),(1165,53332622712861),(1166,140204444410057),(1171,140752589545632),(1180,495453139454468134),(1181,855780147206471825),(1184,8120885333),(1185,57181383196708),(1186,50583239565331),(1188,8523726910),(1189,100066027642934),(1191,109961632350273),(1194,57181181886519),(1197,57181383213111),(1204,140200685994144),(1205,53199119357155448965939336),(1206,14430052487),(1208,4649056923323908603948),(1209,125357748953229),(1211,876636),(1214,1117010915222388856),(1215,69827176046639),(1220,69822948237350),(1227,57181181501447),(1228,47832447107091),(1231,468428243826499616),(1243,73752740119739232385466516),(1244,932341890627543180),(1247,67075914219597),(1248,1148553157863030941),(1251,1153049061915754605),(1253,1819512527936503857),(1256,38085074311363111413989420),(1260,968389382095954055),(1264,1117010918376505464),(1268,6778642487),(1269,1117012568382709880),(1270,73752887671172173986431108),(1274,122408425186410819356295234),(1275,35737819275296),(1287,1044949476249747589),(1289,57178296025124),(1292,8523726942),(1304,62870636653085369849487496),(1310,53332421566496),(1316,6510256195),(1317,69826371133527),(1318,53332153114644),(1325,140754602672303),(1326,1153045213423599773),(1331,123709823721632),(1335,1013430876330598560),(1336,123709823770784),(1337,110510986133649),(1349,69822679785519),(1350,55528894382100),(1351,118208238616711),(1359,120960574890117),(1360,1819512527131099180),(1361,69825498636350),(1362,572014331978850359),(1365,4161200178),(1366,572010484829167689),(1367,57178296025096),(1368,4161200181),(1382,57179302772791),(1387,57181383442477),(1392,14430126263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fc23285210679 0x245c07085b311ae 0xb415081f700c6 0x12d432781df159a) (w 0xdb40bb80110bd6 0x4425a8ab112ee 0xae01880ad0056 0xb60d483670f01)) (q (w 0x1454048840b0af1 0x12ec18e80d48063 0x135c088803109a2 0xdb400980ff02ee) (w 0x1c7c01684b505b2 0x5a40bc817d0e02 0x6a43f387eb0652 0x4008801d0056))) (q (q (w 0x2042016c2dd0057 0xc6015802d05c6 0x2aaa031c22b0c21 0x4425a80630b66) (w 0x6a405680310056 0xbf2015c001005a 0xee422f402d8bd6 0x5e40ac894b14ba)) (q (w 0xac16c862d0652 0xc616c85010022 0xac018862d0805 0x16341a140918022) (w 0x7dc13980768163 0x18b41b781df0542 0xc84000836505b2 0xac01880910162)))) (q (q (q (w 0x27c38a40318022 0x21ea03bc62d005a 0xb41728077092a 0x6a4408802d8c5a) (w 0x1de01580010062 0x184c18380310186 0x6a4008840300ee 0xac31680010062)) (q (w 0x3fc10f40118aae 0x235c4df814c8057 0x1de08f839e8063 0x13fc295841d02c9) (w 0x1a2c35e832703a6 0x292425a82cd0d12 0x1edc03581f88123 0x75407582910036))) (q (q (w 0x1a14322868d0da2 0x441108945045e 0x7e2035c4b505a2 0x26fc2328291067a) (w 0x105c08b85b5035a 0x8ec25a89450a8a 0xf54008806b047e 0x1bd4015877c80d7)) (q (w 0x14ac0be81590e26 0xd5c06889cb0d7a 0x292404882cd05b2 0x95412f83d5096a) (w 0xae008814904b6 0xa3c28983190b75 0x7043d786430c16 0x2b440884b500d6))))) (q (q (q (q (w 0xd9c251402b8056 0xae000802b0352 0x97c12a825b0121 0xae2ab802a80d7) (w 0xcc11e82d90671 0x8844bb88df05a2 0x34402a40ad896a 0x97c12a809106ae)) (q (w 0x8844bb82990016 0x184c00880ad096a 0x16e413d80308123 0x25c415040318b66) (w 0x25dc0ef86530062 0x226a058c4b50442 0x144c02a85270176 0x77c32980b106ae))) (q (q (w 0x184c25a89770122 0x414c800b0022 0x2c619187988123 0x100413d83170061) (w 0x2c41a18acd0542 0x77c3fa82990016 0x2c63cc825b0ca6 0x27a402a85f30d69)) (q (w 0x1e641f880b106ae 0x1f9c0e581df0ca6 0x184c00080910fea 0xac14c800b0022) (w 0xc9c295402b8aae 0x1a241ab86bd01a2 0x97c12a806b059a 0x8844bb82990016)))) (q (q (q (w 0x15a44e34055896a 0x24628b83950aa2 0xb640ac86090de9 0x2c6015801104be) (w 0x2c405dc62d0911 0x14ec3a040b18056 0x12a41c1837d0062 0x2440ef850b078a)) (q (w 0x96c12a862d04a6 0x11044a087ad0fd6 0x4412f85f103e2 0x2c401583670852) (w 0xc429787ca8063 0x17c40f889410346 0x2c4015801104be 0x32c01640118aae))) (q (q (w 0x250400881a91022 0x2ec0d4402d8056 0xb401589410022 0x441b3877e8023) (w 0xb6092812c8057 0x48c25d40318056 0x97c037864e8123 0x5c40a384f90dfe)) (q (w 0x9e01381871062 0x28c2037c3f10a85 0x1bfc1298085087e 0x98c0b48329030e) (w 0x191c01382eb0086 0x1f7c00e82dd00de 0x7940ef89990f52 0x1fc25840278022)))))) (q (q (q (q (q (w 0x1e44b54017802e 0x13e4012804302d6 0x3fc05184d7002e 0x5fc37f80130042) (w 0x116c16c802702f2 0x1f6c0158321003a 0x8600880310fb2 0xd5435a84df0629)) (q (w 0xbc4030868509ee 0x97c0b48423059a 0x22dc012402785ba 0x9e0bf80268057) (w 0xc6c17e809f08b5 0x842f6862d0642 0x1be008877f0022 0x1f641bf852f0f91))) (q (q (w 0x18b400883c50062 0x862ab806f0042 0x4401082b30f29 0x18bc26a80c88063) (w 0x4401087950aae 0x6dc2a5821a80df 0x16f42e480df02a2 0xf7c38e8a5b02e2)) (q (w 0x15dc0c880190d6e 0x1f7408880c70aca 0x2ac43d582cf05d6 0x1ea43ef801d0192) (w 0x4401087950c5e 0x7943e481df0aae 0x1dfc03787d907c2 0x1e5431785570062)))) (q (q (q (w 0x3c008c0110042 0x860818024801f 0x2412018c19b0a29 0xb8c1cb406f85b2) (w 0x137427181b3117e 0x28e2188018813f 0x15cc2b783ab07a9 0x3c16c879e8163)) (q (w 0xddc2da80568177 0x12d414e809f0762 0x8bc1ea80b90bf6 0xacc37b40578176) (w 0x1df416c873e813f 0xacc38a405780ae 0x2b401480328173 0xa646f847905c6))) (q (q (w 0x1364199805111d9 0x237c171829d07a6 0xa45458361128a 0x8bc25a812712ee) (w 0x13c029402980ae 0xf22019ca8b05e6 0x119c171839d07ce 0x22c26c404f88d6)) (q (w 0xb8c161835f0522 0x2a2c23c82f7009e 0x12d44a287d10066 0x8bc46f800f0fae) (w 0xcc18682168067 0x15c23c8029096a 0xb6444e87948053 0x10c05340338052))))) (q (q (q (q (w 0x13e00e808d011e 0x14e22881010129 0x4a402bc4930049 0x2560cd88768117) (w 0x115c08685c7094d 0x1e5425a8798815b 0x30e31b81a48177 0x31e26784c70031)) (q (w 0x32e16882e30d09 0x1844224834d072d 0x62066c46708d6 0x7410d40d1821a) (w 0x37e00e83d081ab 0x4a070c01d0681 0x744e04013803a 0x33e00e80ce81d7))) (q (q (w 0x782076c01d04f1 0x743a94103803a 0x10e00e8042822f 0x99a08fc01d0779) (w 0x743704127803a 0x50e00e81d8825b 0xcba0a4c01d0615 0x741d64151803a)) (q (w 0x3f600e80fc82bb 0x11f20b5c01d0811 0x740534175803a 0x7600e84d6814f) (w 0x1ca20bbc6370905 0x20c0e7419585ca 0x20e2b282330602 0x69655882eb00b9)))) (q (q (q (w 0xacc3c5819d024a 0x5420d3c7a1032a 0x69a0a8c48d08b2 0x8c3e141a785b2) (w 0x278209fc07d027e 0x49424980f102d6 0x69c0ca87a1033a 0x1f0c0a3824e8353)) (q (w 0x124c0d48a730252 0x1e840ce81250716 0xeca0d4c1a7032a 0x504078816b0376) (w 0x1cf4041813f1002 0xe2c086849313d6 0x17bc0958195030e 0x6a440682090f16))) (q (q (w 0x93439640f1834e 0x3c607881a90642 0x1e82086c12500b9 0x3dc0fd413f85b2) (w 0x4d406f40f783b6 0x4d61f3885681bf 0xb9438a81870349 0xaf420382bd024a)) (q (w 0x1efc3cd416b85b2 0xe2c18480190106 0xaf43bb816b057a 0x5ac48e82d9056a) (w 0x16fc23b40f181e2 0x29e11480a682d7 0xfdc04c873d012e 0x20143e082eb0ef2))))))) (q (q (q (q (q (q (w 0x12e44098167101a 0xb8c27084a9095a 0xb94394810102ae 0x20343ea8aad0fc6) (w 0x4e204bc0f10fde 0x60427d4099884a 0xbe434486730132 0x13843ea88051026)) (q (w 0xb441718097101a 0xacc3c5819105ca 0x25e07887ef0f42 0xc3c0ae82c701d5) (w 0x25c17287290133 0x1efc40040978f42 0x78c3f140eb80ce 0x138404b87c101d6))) (q (q (w 0x1fbc40683050d0a 0xb4440282e301e2 0x52204bc7a1102a 0x4044b48577018e) (w 0x1e8209cc19d01d7 0xb9439480970132 0x8607a8020812f 0x25a03fc07f0ae9)) (q (w 0xc441c9409785b2 0x16e21f8a9f00b6 0xfc1d783870a0d 0x724265819f02c6) (w 0x5dc3fc403f8202 0x77204cc72d012e 0x44c22384650bea 0x14241c8824881eb)))) (q (q (q (w 0xb643d08637033e 0x25c3fc89110e52 0x3c43f780990fc6 0x2662ac8aae812f) (w 0x25e04b82b3027d 0x1e5209fc2bd0f35 0x19c4014149857a 0x4cc3bb415d8fae)) (q (w 0x39427082bd056a 0xb640788303012e 0x1ddc459813e82c7 0xc0c15e82b508de) (w 0x58e04b816301e2 0x58a0cac3370049 0x1efc1da416385b2 0x67616c8097057a))) (q (q (w 0x25c0ce82d908c5 0x64c170419d82c6 0x127c04b8633034f 0x5220cec0f1033a) (w 0x52604b819d05b2 0xa220cec6330a11 0x2d438a819d0722 0x52422e8911057a)) (q (w 0x58c24f86330606 0x58e16c809701e2 0xbdc342801b08cd 0x2dc54582e30c36) (w 0x1ddc07285fb09c2 0x125c09f82b508de 0x25c15e8447045e 0x3c41818045096a))))) (q (q (q (q (w 0x32a072c2d90292 0xc1408a87350036 0x125c0728447045e 0x11427080970292) (w 0xad43bb80f10606 0x101a00dc097057a 0xaf424b801b03d2 0x6e16c80e5012e)) (q (w 0x2d430184d30511 0x52440589110e2a 0x58c15e80f10606 0xb6400d80970c66) (w 0x1e04007878c8037 0xa6014877e812f 0x3962b78a4b0fe9 0x3c63d1800f0f2d))) (q (q (w 0x4563f3800f0ff5 0x202209fc43708e5 0x9920a4c7eb001e 0xdfc10082270526) (w 0x58e00d85550bea 0x6c4bf821106e1 0xc14550419d8bf6 0x1d407b88568353)) (q (w 0x158410083ef05a2 0xb4404040f78036 0x80435a81a901ee 0x158400085f5044e) (w 0x206171837f0036 0x3de401800f0fd1 0x6a63e5800f0fad 0x6ce395800f0e3d)))) (q (q (q (w 0x23fa0dac0110fc9 0x6ee16b81b98972 0x5ac03d84a70031 0x634265825d14de) (w 0x126024879682d7 0x16842b587bd0269 0xb8c16882d304e2 0x4d62fd81c1033a)) (q (w 0x27d450c85031105 0x57a0cec689045e 0x156a097c147025e 0x59a0afc21507fa) (w 0x1c41d241bd92e6 0xe2c0684071884a 0x249c29240d1824a 0x18b40c983db0496))) (q (q (w 0x69e31681a6838f 0x123c0e5c3d90035 0x4a4011811e839f 0x4ac14c81870926) (w 0x18f42228ae08047 0x8e011871501d2 0x3f44ec84450359 0x3a606e85ef01a2)) (q (w 0x1c5415180830f35 0x1e54068802301d2 0x72c2f7800f05b2 0xca011c1cf0036) (w 0x73c011801b0532 0x141a011c3470396 0xce2cf8909099a 0x14dc29c859d0a19)))))) (q (q (q (q (q (w 0xe401d88bb0836 0x1a401283a10746 0x1e4c1bc8141151e 0x218c09280ad025a) (w 0x17542e1859f09e2 0x119c25480328073 0x1e54222803901ba 0x1cb4247813115c2)) (q (w 0x17c44318125015a 0x6c16c802309e2 0x8e00d855700de 0xea4080818b0031) (w 0xb943df87228067 0xe2c01180670066 0x18f446f83808067 0x1efc3ee87230cbe))) (q (q (w 0x50a01cc22f03be 0x940a78171065a 0x16f42e4836b12da 0x20c2b280d10032) (w 0x644092801b001e 0x1f7201dc38b0046 0x1be13a826f151a 0x29cc249812f0049)) (q (w 0x49401181910252 0xb8c03780dd0072 0xec1ca84790066 0xcc09a87848067) (w 0x20a40118321045e 0x1efc3f940338076 0xce01d80330f06 0x25c3df803b01ed)))) (q (q (q (w 0x10e400d84790066 0x155c00d40338046 0xe415980328073 0x4940d280338046) (w 0x6a01cc0230322 0x1c4a014c0330052 0xa417287830186 0x126c2cf40298046)) (q (w 0x1a42de890b0696 0x1c4c0808141091a 0xcc01c877d05ca 0x11440118191024a) (w 0x8c15980390052 0x127a011c01b0aae 0xf8c1d2402982ee 0x6e445f8583051a))) (q (q (w 0xbea019c22f0276 0xcc03a81810e4e 0x191434586730da2 0xb9411782d10d12) (w 0x19c3df87e88067 0x1efc01940398046 0xe43e58a8b05c6 0x8c23d80230fd6)) (q (w 0x8540f740338642 0x1d1c14f8355090e 0x1aac34280050c82 0x2a8c27080e505a2) (w 0x13c4171822f1516 0x1c6a01cc275108a 0xee0c8806701d6 0x15dc3ff83a90031))))) (q (q (q (q (w 0x57401d87230f9e 0xb9401980390f7e 0x1f84038868c8077 0x44c2ed8005048e) (w 0x8bc16880cb0156 0x1601c82e304ea 0x60439380410375 0x8f433781fb00ea)) (q (w 0x228c0df864b0c76 0x140eb80931332 0xb9413a8845045e 0x1619080330076) (w 0x20a403388d30fa1 0xcc002856f0ae2 0xb8c0b140058052 0x140e54029845e))) (q (q (w 0x8bc04040058046 0xcc09a84a48067 0x72c190822f093e 0x8c00287810f0e) (w 0xf92019c1cb02ee 0xcc3c681cb0272 0xe341374005800a 0x5140b0819d0522)) (q (w 0x19b4476804b00a2 0x2514344887909b2 0x12d416888df1516 0x1fac3ec87f105ca) (w 0x127c1718011045e 0x6c01180050946 0x401c87e48067 0x128c008849f0066)))) (q (q (q (w 0xce00d8023000a 0x1401982d90091 0x1f2201cc0230036 0x16ac3ef80290872) (w 0x128c01c800105b2 0x8c0198011057e 0x1600d85f1000a 0x1416c82b30f2d)) (q (w 0x29c403d40298046 0x67c2f080d708e2 0x352019c4cb0202 0x10c414080cf118a) (w 0xb1400c4039814a 0x5b4012403b82ae 0xebc047808d019e 0x8d2020c0f90296))) (q (q (w 0x12634d81030b82 0x1a6a025c10102d5 0x122028c5e1017a 0x10602085e1018e) (w 0x2942a0881b005d 0x3e402084310072 0xe60cd81010246 0x249c12584610031)) (q (w 0x1cfc00240418c5a 0xdfc1d1404980ce 0xa4037c42500ea 0x124014c005013e) (w 0xe4011849f05b2 0x1f40124039800a 0x48c07c84930282 0xacc0c381010f26)))))))) (q (q (q (q (q (q (q (w 0xacc0024049800a 0xb64014804880e3 0x59c05f80c68053 0x242024c08f04da) (w 0xb140348049019e 0x1e6c0e082d10486 0x2bc4148101000a 0x127c01c80290336)) (q (w 0x2e403882d90046 0x1e4a014c2d9000a 0x14159810102d6 0x14201cc2d90052) (w 0x72408080b514e2 0x12616c80290996 0xe402483950379 0x2d408081c90996))) (q (q (w 0x1c5201cc2d90052 0xe416c802902ee 0xe60d3815c8053 0x1212014c2e50051) (w 0xb6401180050566 0x6c2ab801b0052 0x29401a831e800b 0x8e00282ba8037)) (q (w 0x198c12d84f30c7d 0x9ec06981190796 0x164444082a70706 0x8bc08e81df154a) (w 0x562014c2f30ac2 0x5643c54035800a 0x1c600281aa8093 0x2cc54780fb0049)))) (q (q (q (w 0x1416f810502d2 0x49420885a280f7 0x15f4059852d151e 0x22fc0b4807b0b1a) (w 0x41421382df1292 0x11441bd833100ce 0xc7a03dc2f3000a 0x10c411c881b10e2)) (q (w 0xb3401d83cb014a 0x2cc08286130532 0xbcc16e82df02d2 0x5a438f8701000a) (w 0x1ec18187eb05be 0x184c278863905e6 0x1ee17583448077 0x1bdc0c7805d0916))) (q (q (w 0x10d41a583f3024a 0x1e841da87970ac2 0x19c22e85170076 0xfa4103403b800a) (w 0x20600280070ff2 0xd940cf84cb14e1 0x1f9c23a80d70032 0x1401d81050102)) (q (w 0x64c03d805c8103 0x1762b081250916 0x1e841da87970f32 0x117428b803b0102) (w 0x141a8403b80ce 0x223c09983b480f7 0x20622e851709c2 0x81a041c55711c1))))) (q (q (q (q (w 0x11d400c842f045a 0x41406b8083000a 0x23e00280810112 0x15841bf82930361) (w 0x10bc28384a900c6 0x145c1da81930bf6 0x35c23a801908ba 0x23c3d08005020a)) (q (w 0x32401d80810112 0xac385403b800a 0x4140078331087a 0xc4051402b800a) (w 0x1ec2bc808182ea 0x1ffc009801710e2 0x41401587f10e02 0xf02015c005030e))) (q (q (w 0x97c34782dd00ca 0x6cc015816907e6 0x3c40a4851705be 0x19c0d485610192) (w 0x1043f8402b800a 0x140d9818307d2 0x1c2c092801a80cb 0x5540c981a70fe2)) (q (w 0x10bc064829900ca 0xe6400284750032 0x414015811501ae 0x19c0d480c901e2) (w 0x1e4040401b800a 0x5c00f807b004a 0x1ffc0c381050026 0x155c013402b800a)))) (q (q (q (w 0x1c6c3e8802b0dfa 0x1e4c14c800b05be 0x57400280c900ce 0x19601d801b0a2e) (w 0xbc42c581850dc9 0x212c49c84df159a 0x15840ef813306fe 0x2060c281b880f3)) (q (w 0x82a044c0790035 0x1a4c25c861111a2 0x18ac2d7858b0db6 0x137c26d8acd12aa) (w 0x77c099837f1272 0x142b082990016 0x6c06480890f3a 0x19601d8065000a))) (q (q (w 0x1c2a01cc5170071 0x1041758111032e 0xdfc0c98acd0dba 0x6421785610732) (w 0x1423a810501ae 0x1e8c31683e08083 0x142b080c90082 0x6c03280450072)) (q (w 0x97c04c401b8076 0xac103403980ea 0x1e8440680390e12 0x19c3ea80050192) (w 0x1c2200dc03b0036 0x252c282403b8cae 0x142294041800a 0x14421e80de80cb)))))) (q (q (q (q (q (w 0x41421a83310082 0x6c01a800500ca 0x28449d831e80a3 0x19e00281870192) (w 0x92044c00501dd 0x1ec37a808900ce 0x2a8c27082eb1122 0xb7c38981050c26)) (q (w 0x12942828479093e 0x1400d80510a2e 0x23e2b0869680cf 0x1e34015806f0de9) (w 0xb7c389856100ce 0x12942828479093e 0x1400d80510a2e 0x12a413f86f480cf))) (q (q (w 0x19c00f82510112 0x11e424f82df0e26 0x14428b84a50a0a 0x252a028c0050036) (w 0x6c28280510066 0x122019c035000a 0x8c00280330036 0x10f406f80c68037)) (q (w 0xce00284510006 0xe00284cb0005 0x22fa024c37f0d91 0x19e0028051879a) (w 0x1be3f280070efd 0x3fc044c4c301a1 0x109c18080670366 0x284a033c0050aca)))) (q (q (q (w 0x19c0db80918aae 0x115437a4067896a 0x17ec07f8271043e 0x1ac03380970e26) (w 0x145c16f80d900de 0x19e002800b0036 0x1421383010111 0x61c094802480d7)) (q (w 0x3fc03581cd087a 0x19c00282df0e52 0x1f7c01487c880cf 0xb741e5406b8fca) (w 0x1be166897700e6 0x31421881370031 0xc402380250142 0x1c2c071832b024e))) (q (q (w 0x3fc092843d030e 0x1bc0d481b304fe 0x193c0488069036e 0x15425a84f1084e) (w 0x1400d855700d6 0x112c026403185be 0x1cc44df834d008f 0xb7426e80cd072e)) (q (w 0xe9c2fd8561053a 0x1e1c04b877d083e 0xb7c018877f080a 0x14005801b0a2e) (w 0x26fc2dc88808063 0xb74308814d0bf6 0x77c1d58591059a 0x20342fd84b50a2e))))) (q (q (q (q (w 0x19c01887e30f16 0x10f404540318036 0x1409280ff030e 0x46433586b280ab) (w 0x14f413e89970712 0x2a9444082a70b1e 0xbcc0ef811d0052 0x109c08d40678162)) (q (w 0x26e4258406b800a 0x10f400e804f00fe 0x38c0cd8127024a 0x6c008842701fe) (w 0x6c0088207000a 0x25f40a88206809f 0x1c2402781cd052a 0x12d403587d504fe))) (q (q (w 0xc400885eb0fc6 0x2522018c0050036 0x13c431c84b50012 0x1c041798565087e) (w 0x443f887810942 0x1fbc00d87d90642 0xa43e540098062 0x1fac00887f10012)) (q (w 0x6c01887ef0f02 0x1e5405d80508013 0xa600284f10036 0xc600280c901e1) (w 0x9dc34682850299 0x6dc0fb88b90ca6 0x77c45f80290456 0x3243ce80bb0aae)))) (q (q (q (w 0x6c2b284f10a2e 0x11a014c031000a 0xd3421089bf02b6 0x1374066839703a6) (w 0xa741d388bf00c6 0x1e4c3ce80bb0ac2 0x17ec27885170f2a 0x1406480050036)) (q (w 0x2c01885050052 0x3243cb4029800a 0x240144031800a 0x11e06487a08053) (w 0x2600280090052 0x17ec2b0831302dd 0x1dfc2518405088e 0x11e400d8517111e))) (q (q (w 0x2400d8011056e 0x11b42eb84688053 0x113c053404f800a 0x14021818702e6) (w 0x1194073833a80a3 0x13fc25a8447149a 0x137c0be8a3d096a 0x165c02840639236)) (q (w 0x1ca407f804f01da 0x145c1ca856500c6 0x1400d87e3100a 0x3b4021815280a3) (w 0x8a4143814708d2 0x7445b8017004a 0x140c380ff0026 0x6c0d087e2802f))))))) (q (q (q (q (q (q (w 0x5c10340438faa 0x203402880430e12 0xa4004878b111e 0x11e4064851e802f) (w 0x5c00480050036 0x260028017008e 0x5e002818902e9 0xa6002801b10f9)) (q (w 0x1f62004c0230011 0x6d42ab88e1000e 0x1400d80c90f2a 0xa600d80290fc6) (w 0x102a021c005052d 0x140854047800a 0x18e00280f280a3 0x1052035c005050d))) (q (q (w 0x14213406f800a 0x24e002887c8113 0x110a04cc0050879 0x1400a409f800a) (w 0x286002844c802b 0x4a006c0050019 0x143064013800a 0x29e00283e8814b)) (q (w 0x3fa055c0050389 0x1408240ad800a 0x2d600280e2815f 0x13205cc0050191) (w 0x14135404d800a 0x30e002850e8177 0x41a062c0050a09 0x1400e40c9800a)))) (q (q (q (w 0x7600387f8800b 0x1e6401187f9022a 0x2424f80450172 0x1c04c80868197) (w 0xedc2c687b2819f 0x7e412980690b4e 0x15f402181b70122 0x26438a84c1117e)) (q (w 0x77c2ab80cf01e2 0x1ac21d84790172 0x264103404380c6 0x15941cf80430f42) (w 0x8c05c808900ee 0x5041eb802e8087 0x49404c802f815a 0x1c2c0d1808700c7))) (q (q (w 0x11e400381a90732 0x1dc02e879280ef 0xea02ec0b90022 0x2640a0802f00d2) (w 0x1e840cf80ad024a 0x77c10380b90046 0x1f542ac80b90f42 0x8c021801b00ba)) (q (w 0x220416e83848077 0xafc2d5811d0b22 0x17c4008884b1282 0x26c023404383be) (w 0x51c06d85d50592 0x1ce4539802500d6 0x2240cf80ad009e 0x11e3b1801f0aca))))) (q (q (q (q (w 0x8c02382df0535 0x1b1c13040478036 0x2dc08881130282 0x15641bf80490902) (w 0x111c01188050faa 0x3d2027c0ad033e 0xb542608049016e 0x20143ea829b0ab2)) (q (w 0x6c0238023009e 0x2032023c303088e 0x7c2024c0230a5e 0x203431686910072) (w 0x12400d80230faa 0x6c05c8043008e 0xe601480cb0076 0xec01c80230b55))) (q (q (w 0xa400d80b90196 0xe60c281648053 0x9426280e1141d 0x10ec4b68a670866) (w 0x1e0c0c680990aca 0xa44a580290012 0x334225804c8077 0x12fc4df810f0e62)) (q (w 0x252416e858f0072 0xbac08640398bf6 0x5540cf80730072 0x15843c3800b0a2e) (w 0x6c3bf803b0efa 0x243c1838f0f16 0x314014894b0052 0x8c3c540098052)))) (q (q (q (w 0x6c00484290073 0x4401c40098052 0x6c01480090f1a 0x6e0da87e28013) (w 0x1fc2014c1150ff1 0xa201cc7ef0022 0x3c43d04029808a 0x2601a80088077)) (q (w 0x502021c0b90f29 0x1040c38033006e 0x1bc00380af024a 0xde2ae80668067) (w 0xcc004877f0fba 0xde42a98acc8067 0x200417981250916 0xce00480330f16))) (q (q (w 0xc0c023c0370fd1 0xce01987810012 0x49424583790921 0x3143d087970093) (w 0xd400480330f36 0x264056808a8067 0x13d4036404d824a 0x22b444d83cf0cf6)) (q (w 0x12ac202835702be 0x61c02688cd0efa 0x1e14005845d0e26 0x1c34165404d8012) (w 0x27433d84ff09c6 0x12dc0be84af05b6 0x2c0338785009a 0x155c00480330162)))))) (q (q (q (q (q (w 0x17cc1ab8368809b 0x13400e8782809f 0x1ad41668682803b 0x2c409835709c6) (w 0x200417987bd100a 0x1ca2026c0090f16 0x1340bc817d00c6 0xcc3c584a10e12)) (q (w 0x256a00ec01d0ff2 0x1e6c245803386f2 0x1e6c2ae8009024a 0x2400e87a10eee) (w 0x11c3cb401d806a 0x194004801d0fde 0x7601180b9003a 0xbdc56b80590155))) (q (q (w 0x204c0388a190506 0x13843ce87a10f6a 0x144c14c800b003a 0xd43c5400b8012) (w 0xc1416e828a808f 0xc9427085fb00be 0x7427080e51026 0x2c3cd404d845e)) (q (w 0x1340528009009a 0x72005c0b90046 0x2002005c00b008a 0xd43c2401d8046) (w 0x8c0038800808b 0x11400480c30fd2 0x20c061404d8012 0x240228009009a)))) (q (q (q (w 0xdc00ec009003a 0x1e040538040806f 0x1060058037006a 0x1df2022c0551295) (w 0x2c2788045009e 0xaac1e3404d8162 0x1df4466834f02be 0xbd4177868b008a)) (q (w 0x2c416e877f009a 0x8bc00380350012 0x1e00e855d0082 0xdc022c0350851) (w 0x167a003c041000e 0x11a01bc01d081a 0x1c18180370046 0xce019859e800f))) (q (q (w 0x1c01880490039 0xc600380b9014a 0xde05c80230f41 0x20c003c0070062) (w 0x2bc0b5894a8063 0x3241ba40418016 0x132c00185d90a0e 0x24005806f0392)) (q (w 0xc40c980411296 0x112001c0350016 0x1c23c80030062 0x7e41ad89428007) (w 0x1a2435786470386 0x26644c480318d16 0x8dc0ef8ad71096 0x144c45986c10506))))) (q (q (q (q (w 0x1c00e855d1282 0x2e43ce40418bf6 0x8bc02080c4808b 0x742001c0350006) (w 0x59c06480bb0462 0x106004805100de 0x2e43d0804b040d 0xdd428340478016)) (q (w 0x64c01f84cb0392 0x11c10380090016 0x2e00180b90f42 0xab416e82cd1105) (w 0x186c1d584e50bf6 0xbcc2fd87c1003a 0x2c3f180b90f42 0xd400180070f16))) (q (q (w 0x27c2ec80408007 0xe0118002800f 0x6ba005c0b90f41 0x31c029401d8006) (w 0x26dc03583f8807f 0x1bc010802508e2 0x76340801c8043 0x144c1668593133e)) (q (w 0x11e0f585a88083 0x202024c4df0551 0x66401f404b84b2 0x13605c87a2807f) (w 0x2024013817f0081 0x200c0ef82230aba 0x11a020c0090006 0x66c04281270de2)))) (q (q (q (w 0x103c2c680410e16 0x203416f872b0752 0x2e43d180231006 0x10b400180090fae) (w 0xea405a80bd0032 0x1e3431c82df0e56 0x1bc01a80230f46 0x1f9401e80c10172)) (q (w 0xc11787fb0fae 0xc049801a8083 0x18426d86b48037 0x5fc21184fb05ba) (w 0x1c1425483f702d2 0xac0c381170032 0xb7c3918875017a 0x1f3c40080af01ee))) (q (q (w 0x1bc11787fd0f36 0x1f52023c0030012 0x7201fc00f007e 0x1c0200ec2f105da) (w 0xa9c0b48111012a 0x144c0ef8223003a 0xfdc2ae87cb0fd6 0x1f2c05e83a90032)) (q (w 0x144037803b0fde 0x13aa00ec003007e 0xc0ef82a70572 0x44403d80568077) (w 0x61c20c80a90076 0x14403780bd0032 0x1ec012403f8752 0x144249814100fa))))))))) (q (q (q (q (q (w 0xc2012c1550166 0xbc417685b3046e 0x9408882a7054a 0x64216803f004e) (w 0x14403780bd0752 0x2664111884b0a26 0x103c2c686c103be 0x962a9895b06f2)) (q (w 0x1e4c013802b0df9 0x77c2a9884b004a 0x1a0436d88e6804b 0xca416682f105ba) (w 0x5fc001825f100a 0xc401587088063 0x2f41d4801907ee 0x8bc012800b0faa))) (q (q (w 0x11c00e805100de 0x3c1b240198036 0x2841a48020803b 0x1fbc22885eb103a) (w 0x10400d801d0faa 0x48402d401d8012 0x1bb4539801f0043 0x11e416f8725004e)) (q (w 0x11fc01d401f815e 0x13ec289895b15ae 0x1c5425e855d02f6 0x29cc01083be804b) (w 0x7c02280250dee 0x15740578479045e 0x7c4a78792803f 0x7c103800a803f)))) (q (q (q (w 0x10400d8029008e 0x10400c8003003a 0x2e05c80030052 0xb74166859313a1) (w 0x15743c3817f02d2 0x6600480030f0a 0x1c4c00c802b0de9 0x2c3c580c505be)) (q (w 0xc020801b0052 0x21a005c0350046 0x30405c87a302d6 0x66001800b0fae) (w 0x71c00c852f0015 0x2e00d80190016 0x4c00b85150145 0xfac38540138312))) (q (q (w 0x344f684a904fe 0xc037839508a2 0x2fc084400d8012 0xbc0ca813d011a) (w 0x1bc00a80bd116e 0x1c2c05a81270012 0xb7c013872b0166 0x1bc1ca800d0fe2)) (q (w 0x157c3fd87c51012 0x24001878d1006 0x134001803d0182 0x3600580350006) (w 0x22440bf83ff0095 0xac380808f04fe 0x25c3f582df0e3e 0x1e4001800f045e))))) (q (q (q (q (w 0x2c00685f10052 0xb3427740158006 0x97c0b4861f03f6 0x1c4c01586f500ea) (w 0xb7c00a87870f0a 0xe542f887330052 0x24001800d0016 0x1e0048006802b)) (q (w 0x1c24014827f0952 0xe5401581870046 0x8c10340198006 0x3400580150032) (w 0x22cc23d4015806a 0xc06180c5001e 0x3400580370012 0x2e4052400d802a))) (q (q (w 0x6c00a800d0532 0x64c2658006801b 0x1f940018395010e 0x1e001800d0016) (w 0x3400381a70035 0x69c001804c800f 0x1e00680070086 0xcc401400b88ba)) (q (w 0x25c01c80090006 0x200c406855d0002 0x2c00380090006 0xb43c54001806a) (w 0x1fbc00580010022 0x154c00580010022 0x2c00080111002 0x124473400d8012)))) (q (q (q (w 0xd642ed40038006 0x61434286e50006 0x5fc16e89f7059a 0x10fc00b4003800e) (w 0xc384400f810a 0x1f044008805001e 0x81c004800b0022 0x1e843ea800b0022)) (q (w 0x443c587f9001a 0x4a001c00b0002 0x2b4008800500fe 0xfcc38440058016) (w 0x157c1a98099000a 0x1c00080111002 0x1e8410380090016 0x1fbc00580010022))) (q (q (w 0x1fe400580010022 0x2c00180010022 0x2004001835303ce 0x1c00080110ff2) (w 0xe01a80090016 0x67c2ff813f0a19 0x81c00080030c5a 0x2c00080110f42)) (w 0xb90046 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h30 h44 h51 h58 h59 h62 h64 h76 h79 h92 h108 h111 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4145,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1045 21),(R u37 Z1970 37),(R u57 Z3117 57)⟩,⟨Z180,Z1256,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u76 Z498 76),(R Z1579 u15 15),Z2475,Z3908⟩,⟨(R (R Z798 u12 12) u15 15),Z1774,(R u62 Z2771 62),Z4055⟩⟩,⟨⟨(R u65 Z31 65),(R u30 (R u21 Z1078 21) 30),Z2022,(R Z3260 u111 111)⟩,⟨(R u79 Z331 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3611⟩,⟨(R u79 (R u76 Z543 76) 79),Z1606,Z2560,Z3952⟩,⟨(R u76 Z820 76),(R (R Z1842 u44 44) u164 164),(R u120 Z2904 120),Z4076⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),(R u120 Z2057 120),Z3321⟩,⟨Z401,(R u30 (R u21 Z1449 21) 30),(R u62 Z2348 62),Z3689⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 (R u1 Z1678 1) 37),(R u51 Z2610 51),Z3994⟩,⟨(R u20 Z898 20),(R u37 Z1879 37),(R u121 Z2932 121),Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R Z1206 u56 56),Z2126,Z3420⟩,⟨Z466,(R u30 Z1517 30),Z2388,Z3823⟩,⟨(R Z718 u94 94),Z1749,(R u20 Z2667 20),Z4036⟩,⟨(R u51 (R u20 Z946 20) 51),(R u37 Z1907 37),(R u121 Z2980 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4160,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1053 21),(R u37 Z1974 37),(R u62 Z3166 62)⟩,⟨Z247,(R u121 Z1277 121),(R (R Z2217 u108 108) u111 111),Z3524⟩,⟨Z503,Z1586,(R (R Z2484 u108 108) u111 111),Z3915⟩,⟨(R u79 Z805 79),Z1787,(R u120 Z2795 120),Z4060⟩⟩,⟨⟨(R u1 Z37 1),(R u30 (R u21 Z1084 21) 30),(R Z2035 u56 56),(R u120 Z3295 120)⟩,⟨(R u79 Z344 79),(R u92 Z1372 92),Z2329,Z3635⟩,⟨(R u76 Z547 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3958⟩,⟨(R u21 (R u1 Z842 1) 21),Z1847,(R u120 Z2909 120),Z4081⟩⟩,⟨⟨Z88,(R Z1154 u151 151),(R u57 Z2070 57),Z3326⟩,⟨Z406,(R u30 Z1501 30),Z2366,Z3752⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1704 65) 101),(R (R (R u51 Z2619 51) u59 59) u179 179),Z3998⟩,⟨Z926,(R u101 Z1889 101),(R u121 Z2936 121),Z4103⟩⟩,⟨⟨Z141,Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3428⟩,⟨Z478,(R u30 Z1521 30),(R Z2404 u15 15),Z3866⟩,⟨(R u79 Z762 79),Z1753,(R (R Z2697 u84 84) u115 115),Z4040⟩,⟨(R (R Z984 u84 84) u115 115),(R u37 Z1913 37),(R u121 Z3028 121),Z4125⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1064 85),(R u101 Z1988 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z288,(R u30 Z1305 30),(R (R Z2221 u108 108) u111 111),Z3548⟩,⟨Z512,(R u79 Z1591 79),Z2488,Z3944⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1814 u115 115),(R u51 Z2824 51),Z4066⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R u120 Z2047 120),Z3300⟩,⟨(R Z374 u136 136),(R u92 (R u76 Z1423 76) 92),(R u62 Z2335 62),Z3644⟩,⟨Z554,(R u92 Z1649 92),Z2588,Z3985⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1865 u108 108),(R u57 Z2924 57),Z4085⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),(R u121 Z2093 121),Z3352⟩,⟨(R u1 Z415 1),(R u62 (R u30 Z1507 30) 62),(R Z2376 u126 126),Z3810⟩,⟨(R u79 Z660 79),Z1725,(R u51 Z2650 51),Z4007⟩,⟨(R Z932 u84 84),(R u101 Z1894 101),(R u121 Z2940 121),Z4108⟩⟩,⟨⟨Z154,(R Z1229 u84 84),(R Z2166 u108 108),Z3471⟩,⟨(R u76 Z486 76),Z1558,Z2435,Z3899⟩,⟨(R (R u79 Z773 79) u111 111),Z1758,(R u37 (R u21 Z2719 21) 37),Z4045⟩,⟨(R u20 Z1001 20),(R u101 Z1936 101),Z3052,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),(R Z2009 u111 111),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z293,Z1341,(R u37 Z2287 37),Z3601⟩,⟨(R (R Z534 u12 12) u15 15),Z1597,Z2547,Z3948⟩,⟨(R u79 Z813 79),Z1822,(R Z2858 u115 115),Z4070⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R u120 Z2053 120),(R Z3313 u126 126)⟩,⟨Z385,(R u92 Z1433 92),(R u62 Z2343 62),Z3665⟩,⟨Z558,Z1659,Z2592,Z3989⟩,⟨(R u20 Z894 20),(R Z1870 u108 108),(R u57 Z2928 57),Z4091⟩⟩,⟨⟨(R u65 Z117 65),Z1190,(R u121 Z2106 121),Z3412⟩,⟨(R u65 Z450 65),(R u62 (R u30 Z1513 30) 62),(R Z2381 u126 126),Z3818⟩,⟨(R u30 Z677 30),Z1732,(R u51 (R u20 Z2657 20) 51),Z4015⟩,⟨(R u20 Z942 20),(R u101 Z1901 101),(R u121 Z2944 121),Z4114⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1245 57),Z2170,Z3491⟩,⟨Z492,Z1571,(R (R Z2457 u44 44) u176 176),Z3904⟩,⟨Z777,Z1765,(R u101 (R u85 Z2745 85) 101),Z4051⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u37 Z1959 37),Z3105,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),(R u37 Z1971 37),(R u57 Z3118 57)⟩,⟨(R u76 Z182 76),(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3519⟩,⟨(R u76 Z500 76),(R u79 Z1582 79),Z2476,Z3909⟩,⟨(R (R Z799 u12 12) u15 15),(R u51 Z1775 51),(R Z2776 u56 56),Z4056⟩⟩,⟨⟨(R u65 Z32 65),(R u21 Z1080 21),Z2026,(R Z3261 u111 111)⟩,⟨(R u79 Z334 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3613⟩,⟨(R u79 (R u76 Z544 76) 79),(R u30 Z1608 30),(R (R Z2562 u58 58) u178 178),Z3953⟩,⟨(R u76 Z821 76),(R (R Z1843 u44 44) u164 164),(R u120 Z2906 120),Z4078⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1142 21),Z2059,Z3322⟩,⟨Z403,(R u21 Z1462 21),Z2356,Z3690⟩,⟨Z618,(R u101 (R u65 Z1692 65) 101),(R (R (R u51 Z2615 51) u59 59) u179 179),Z3995⟩,⟨(R u20 Z899 20),(R u37 Z1880 37),(R u121 Z2933 121),Z4098⟩⟩,⟨⟨(R u65 Z129 65),Z1216,Z2135,Z3424⟩,⟨Z469,(R u62 (R u30 Z1518 30) 62),Z2390,Z3824⟩,⟨Z719,Z1750,(R u120 Z2684 120),Z4037⟩,⟨(R u51 Z954 51),(R u37 Z1908 37),(R u121 Z2981 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4161,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1057 21),(R Z1983 u167 167),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R Z272 u5 5),Z1288,(R (R Z2218 u108 108) u111 111),Z3525⟩,⟨Z504,(R u79 Z1587 79),(R Z2485 u111 111),Z3917⟩,⟨(R u79 Z806 79),Z1796,(R Z2804 u126 126),Z4062⟩⟩,⟨⟨(R u1 Z38 1),(R u30 (R u21 Z1085 21) 30),Z2042,Z3296⟩,⟨(R u79 Z346 79),Z1384,Z2330,Z3637⟩,⟨(R u76 Z548 76),(R u92 Z1637 92),Z2577,Z3960⟩,⟨(R u21 (R u1 Z847 1) 21),Z1848,(R u120 Z2910 120),Z4082⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),(R u57 Z2074 57),Z3327⟩,⟨(R u1 Z408 1),(R u30 Z1503 30),Z2368,Z3755⟩,⟨(R u79 Z648 79),Z1712,(R (R (R u51 Z2620 51) u59 59) u179 179),Z4000⟩,⟨Z927,(R u101 Z1890 101),(R u121 Z2937 121),Z4104⟩⟩,⟨⟨(R u20 Z147 20),(R u120 Z1223 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3430⟩,⟨Z479,Z1553,(R Z2406 u15 15),Z3868⟩,⟨(R u79 Z764 79),Z1754,Z2700,Z4041⟩,⟨(R (R Z985 u84 84) u115 115),(R u101 Z1932 101),(R u121 Z3037 121),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1065 85),(R u101 Z1996 101),Z3211⟩,⟨Z289,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2222 u111 111),Z3557⟩,⟨Z528,Z1592,(R u57 (R u51 Z2490 51) 57),Z3945⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1817 u115 115),(R Z2830 u56 56),Z4067⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1109 85),Z2048,(R u120 Z3307 120)⟩,⟨(R Z375 u136 136),(R u92 (R u76 Z1426 76) 92),Z2340,Z3651⟩,⟨(R u79 Z555 79),(R u92 Z1650 92),Z2589,Z3986⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1866 u108 108),(R u57 Z2925 57),Z4086⟩⟩,⟨⟨(R u1 Z104 1),Z1182,(R u121 Z2096 121),Z3353⟩,⟨(R u1 Z420 1),(R u62 (R u30 Z1510 30) 62),(R Z2378 u126 126),Z3813⟩,⟨(R Z669 u69 69),Z1726,(R u51 (R u20 Z2651 20) 51),Z4008⟩,⟨(R Z933 u84 84),(R u101 Z1895 101),(R u121 Z2941 121),Z4109⟩⟩,⟨⟨(R u20 Z157 20),Z1235,(R Z2167 u108 108),Z3473⟩,⟨(R u76 Z488 76),Z1560,Z2437,Z3901⟩,⟨(R (R u79 Z774 79) u111 111),Z1760,(R u37 (R u21 Z2720 21) 37),Z4047⟩,⟨(R u20 Z1005 20),(R u101 Z1937 101),(R u92 Z3087 92),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R Z1075 u69 69) 85),Z2011,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z296 u69 69),Z1353,(R u37 Z2290 37),Z3606⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1598 79),Z2548,Z3949⟩,⟨(R u76 Z814 76),Z1831,(R u120 Z2891 120),Z4071⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R u120 Z2054 120),Z3317⟩,⟨Z386,(R u92 (R u76 Z1436 76) 92),Z2344,Z3666⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 (R u1 Z1666 1) 37),Z2593,Z3991⟩,⟨(R u20 Z895 20),(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4092⟩⟩,⟨⟨(R u65 Z118 65),(R u20 Z1193 20),(R u121 Z2109 121),Z3415⟩,⟨Z455,(R u30 Z1514 30),Z2383,Z3820⟩,⟨(R u30 Z683 30),Z1734,Z2661,Z4016⟩,⟨(R u51 (R u20 Z943 20) 51),(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121),Z4115⟩⟩,⟨⟨Z174,(R u57 Z1248 57),Z2181,Z3493⟩,⟨Z495,(R Z1574 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩,⟨Z792,Z1770,(R u101 (R u85 Z2746 85) 101),Z4052⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u37 Z1960 37),(R u62 (R u57 Z3106 57) 62),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4156,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1049 21),(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨(R u76 Z185 76),(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3521⟩,⟨(R u76 Z501 76),Z1583,(R (R Z2482 u108 108) u111 111),Z3910⟩,⟨(R (R Z800 u12 12) u15 15),(R u51 Z1782 51),(R u120 Z2791 120),Z4057⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u30 (R u21 Z1081 21) 30),Z2029,(R Z3262 u111 111)⟩,⟨(R u79 Z335 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3632⟩,⟨(R u79 (R u76 Z545 76) 79),(R u30 Z1609 30),(R (R Z2563 u58 58) u178 178),Z3955⟩,⟨(R u76 Z822 76),(R (R Z1844 u44 44) u164 164),(R u120 Z2907 120),Z4079⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1143 21),Z2064,Z3323⟩,⟨Z404,(R u85 Z1487 85),Z2359,Z3694⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 (R u65 Z1698 65) 101),(R (R (R u51 Z2616 51) u59 59) u179 179),Z3996⟩,⟨Z901,(R u37 Z1885 37),(R u121 Z2934 121),Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1217 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3425⟩,⟨Z476,(R u62 (R u30 Z1519 30) 62),Z2394,Z3825⟩,⟨(R Z720 u94 94),Z1751,(R u120 Z2685 120),Z4038⟩,⟨(R u51 Z956 51),(R u37 Z1910 37),(R u121 Z2982 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4166,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z284,(R u30 Z1293 30),(R (R Z2219 u108 108) u111 111),Z3545⟩,⟨Z505,Z1588,(R (R Z2486 u108 108) u111 111),Z3941⟩,⟨(R u79 Z807 79),Z1800,Z2806,Z4064⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1103 85),(R u120 Z2043 120),(R u120 Z3298 120)⟩,⟨(R Z349 u69 69),Z1393,(R u62 Z2332 62),Z3639⟩,⟨(R u79 Z550 79),(R u92 Z1639 92),Z2583,Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),Z1850,(R u120 Z2911 120),Z4083⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),(R u57 Z2076 57),Z3328⟩,⟨(R u1 Z411 1),(R u62 (R u30 Z1504 30) 62),Z2370,Z3756⟩,⟨(R u79 Z656 79),Z1723,Z2647,Z4001⟩,⟨Z929,(R u101 Z1891 101),(R u121 Z2938 121),Z4105⟩⟩,⟨⟨(R u20 Z151 20),(R u120 Z1224 120),(R Z2164 u108 108),Z3447⟩,⟨(R Z480 u12 12),Z1554,(R Z2407 u15 15),Z3896⟩,⟨(R u79 Z771 79),Z1755,(R u37 (R u21 Z2710 21) 37),Z4042⟩,⟨(R u20 Z992 20),(R u101 Z1933 101),(R u121 Z3038 121),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u101 Z1997 101),Z3231⟩,⟨Z290,(R u92 Z1328 92),Z2276,Z3559⟩,⟨Z532,(R u79 Z1595 79),(R Z2537 u115 115),Z3946⟩,⟨(R u79 Z811 79),Z1818,(R u120 Z2840 120),Z4068⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1112 85),(R u120 Z2049 120),(R u120 Z3308 120)⟩,⟨(R Z377 u136 136),(R u92 (R u76 Z1430 76) 92),(R u62 Z2341 62),Z3661⟩,⟨(R u79 Z556 79),(R u92 Z1651 92),Z2590,Z3987⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),(R u57 Z2926 57),Z4087⟩⟩,⟨⟨(R u65 Z115 65),(R u20 Z1187 20),(R u121 Z2100 121),Z3357⟩,⟨(R u1 Z421 1),(R u30 Z1511 30),(R Z2379 u126 126),Z3816⟩,⟨Z671,Z1727,(R u51 Z2655 51),Z4011⟩,⟨Z936,(R u101 Z1896 101),(R u121 Z2942 121),Z4111⟩⟩,⟨⟨(R u20 Z160 20),(R u57 Z1239 57),Z2168,Z3488⟩,⟨(R u76 Z489 76),Z1562,Z2444,Z3902⟩,⟨(R (R u79 Z775 79) u111 111),Z1761,(R u101 (R u85 Z2736 85) 101),Z4049⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1938 101),(R u92 Z3096 92),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,Z2016,(R Z3258 u111 111)⟩,⟨(R Z298 u69 69),Z1355,(R Z2299 u173 173),Z3608⟩,⟨(R u76 Z541 76),(R u79 Z1599 79),Z2551,Z3950⟩,⟨(R u76 Z815 76),(R (R Z1839 u44 44) u164 164),(R u120 Z2896 120),Z4073⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),Z2055,Z3318⟩,⟨Z392,(R u92 (R u76 Z1439 76) 92),(R u62 Z2345 62),Z3668⟩,⟨(R u92 (R u76 Z599 76) 92),(R u37 (R u1 Z1672 1) 37),(R u51 Z2606 51),Z3992⟩,⟨(R u20 Z896 20),(R u37 Z1875 37),(R u121 Z2930 121),Z4093⟩⟩,⟨⟨(R u65 Z126 65),(R u20 Z1194 20),Z2117,Z3417⟩,⟨Z459,(R u62 (R u30 Z1515 30) 62),Z2385,Z3821⟩,⟨(R u30 Z688 30),Z1735,(R u20 Z2662 20),Z4034⟩,⟨(R u20 Z944 20),Z1905,(R u121 Z2974 121),Z4116⟩⟩,⟨⟨(R u76 Z176 76),(R u57 Z1251 57),Z2183,Z3495⟩,⟨(R u76 Z496 76),Z1575,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3906⟩,⟨Z793,(R u51 Z1771 51),Z2753,Z4053⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1961 37),(R u62 (R u57 Z3111 57) 62),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4157,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),(R u37 Z1973 37),(R u121 Z3144 121)⟩,⟨(R Z190 u84 84),(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3522⟩,⟨Z502,(R u79 Z1585 79),(R (R Z2483 u108 108) u111 111),Z3913⟩,⟨(R u79 (R u76 Z804 76) 79),(R u51 Z1785 51),(R u120 Z2792 120),Z4059⟩⟩,⟨⟨Z35,(R u21 Z1083 21),(R Z2034 u56 56),(R Z3263 u111 111)⟩,⟨(R u79 Z343 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2325 u111 111),Z3633⟩,⟨(R u76 Z546 76),(R u30 Z1620 30),(R (R Z2565 u58 58) u178 178),Z3956⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,(R u120 Z2908 120),Z4080⟩⟩,⟨⟨Z87,(R u21 Z1144 21),(R u57 Z2067 57),Z3325⟩,⟨Z405,(R Z1496 u94 94),Z2362,Z3696⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1703 65) 101),(R (R (R u51 Z2618 51) u59 59) u179 179),Z3997⟩,⟨Z908,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z4102⟩⟩,⟨⟨Z139,(R u120 Z1218 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3427⟩,⟨Z477,(R u62 (R u30 Z1520 30) 62),Z2399,Z3854⟩,⟨(R Z723 u94 94),Z1752,(R u120 Z2690 120),Z4039⟩,⟨(R Z983 u84 84),(R u37 Z1911 37),(R u121 Z3026 121),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1060 85),(R u101 Z1987 101),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z287,(R u30 Z1294 30),(R Z2220 u108 108),Z3547⟩,⟨Z510,(R u79 Z1589 79),(R Z2487 u108 108),Z3942⟩,⟨(R u79 (R u76 Z808 76) 79),Z1809,(R u51 Z2823 51),Z4065⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1105 85),(R u120 Z2045 120),(R u120 Z3299 120)⟩,⟨Z353,(R u92 Z1421 92),Z2333,Z3641⟩,⟨(R u79 Z551 79),Z1641,Z2586,Z3984⟩,⟨(R u85 (R u65 Z862 65) 85),Z1854,(R u57 Z2923 57),Z4084⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1169 85),(R u57 Z2080 57),Z3351⟩,⟨(R u1 Z414 1),(R u30 Z1506 30),Z2373,Z3757⟩,⟨(R u79 Z657 79),Z1724,(R u51 Z2649 51),Z4002⟩,⟨(R Z930 u84 84),(R u101 Z1892 101),(R u121 Z2939 121),Z4106⟩⟩,⟨⟨(R u20 Z153 20),(R u120 Z1228 120),(R Z2165 u108 108),Z3469⟩,⟨(R Z481 u12 12),Z1557,(R Z2408 u15 15),Z3898⟩,⟨(R (R u79 Z772 79) u111 111),Z1756,(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨(R u20 Z995 20),(R u101 Z1934 101),(R u121 Z3041 121),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),(R u101 Z2000 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z291,(R Z1339 u94 94),(R u37 Z2278 37),Z3598⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1596 79),Z2541,Z3947⟩,⟨(R u79 Z812 79),Z1819,(R u120 Z2841 120),Z4069⟩⟩,⟨⟨(R u65 Z63 65),(R Z1128 u94 94),(R u120 Z2051 120),(R u120 Z3310 120)⟩,⟨Z380,(R u92 (R u76 Z1432 76) 92),Z2342,Z3663⟩,⟨(R u79 Z557 79),(R Z1656 u94 94),Z2591,Z3988⟩,⟨Z883,(R Z1869 u108 108),(R u57 Z2927 57),Z4088⟩⟩,⟨⟨(R u65 Z116 65),(R u20 Z1188 20),(R u121 Z2102 121),Z3375⟩,⟨(R u65 Z437 65),(R u30 Z1512 30),(R Z2380 u126 126),Z3817⟩,⟨(R u30 Z674 30),Z1729,(R u51 (R u20 Z2656 20) 51),Z4012⟩,⟨(R u20 Z941 20),(R u101 Z1898 101),(R u121 Z2943 121),Z4113⟩⟩,⟨⟨(R Z163 u12 12),(R u57 Z1242 57),(R Z2169 u108 108),Z3489⟩,⟨Z491,Z1566,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩,⟨(R (R u79 Z776 79) u111 111),Z1763,(R u101 (R u85 Z2742 85) 101),Z4050⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z1958,(R Z3099 u108 108),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),Z2020,Z3259⟩,⟨Z300,Z1358,(R u101 Z2307 101),Z3610⟩,⟨(R u76 Z542 76),Z1601,Z2553,Z3951⟩,⟨(R u76 Z816 76),(R (R Z1840 u44 44) u164 164),(R u120 Z2903 120),Z4074⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),(R u120 Z2056 120),Z3319⟩,⟨Z400,(R u92 (R Z1442 u84 84) 92),(R u62 Z2346 62),Z3670⟩,⟨(R u92 (R u76 Z605 76) 92),(R u37 (R u1 Z1677 1) 37),(R u51 Z2607 51),Z3993⟩,⟨(R u20 Z897 20),(R u37 Z1878 37),(R u121 Z2931 121),Z4094⟩⟩,⟨⟨(R u65 Z127 65),(R u20 Z1199 20),Z2122,Z3418⟩,⟨Z465,(R u62 (R u30 Z1516 30) 62),Z2387,Z3822⟩,⟨Z704,Z1737,(R u20 Z2663 20),Z4035⟩,⟨(R u51 (R u20 Z945 20) 51),(R u37 Z1906 37),(R u121 Z2975 121),Z4118⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1254 57),Z2188,Z3496⟩,⟨(R u76 Z497 76),(R Z1577 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨Z797,(R u51 Z1773 51),(R u62 Z2770 62),Z4054⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),(R u62 (R u57 Z3112 57) 62),Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
