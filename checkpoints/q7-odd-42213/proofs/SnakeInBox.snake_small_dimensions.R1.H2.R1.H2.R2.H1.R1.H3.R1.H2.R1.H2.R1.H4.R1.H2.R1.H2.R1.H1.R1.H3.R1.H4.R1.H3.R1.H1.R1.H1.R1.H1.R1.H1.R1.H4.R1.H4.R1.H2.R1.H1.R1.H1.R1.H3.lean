import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2751182 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 34638307581975) (lf 17114587355) (lf 141838207991812)) (node (lf 237587) (lf 17114325167) (lf 17114718415) (lf 237587)) (node (lf 1351717) (lf 15906480325) (lf 3178761) (lf 1351717)) (node (lf 1532077) (lf 999917878962176198) (lf 3195245) (lf 1532077))) (node (node (lf 4764803079) (lf 136901614297269) (lf 6913040483) (lf 4764803079)) (node (lf 47832446984211) (lf 13758931077) (lf 811091) (lf 47832446984211)) (node (lf 125906229502117) (lf 53331750395921) (lf 3162411) (lf 125906229502117)) (node (lf 15906349229) (lf 8255152219) (lf 123154966773776) (lf 15906349229))) (node (node (lf 2751537157) (lf 12819325083) (lf 61029808365639) (lf 2751537157)) (node (lf 12550643867) (lf 14430036103) (lf 8523833403) (lf 12550643867)) (node (lf 127005338443943) (lf 1712273) (lf 3277119) (lf 127005338443943)) (node (lf 3288703017) (lf 51132995575837) (lf 117661971955796) (lf 3288703017))) (node (node (lf 13892722831) (lf 103915929829532) (lf 57731273498665) (lf 13892722831)) (node (lf 999887088542466190) (lf 745549) (lf 1153061709118423230) (lf 999887088542466190)) (node (lf 468400752277356552) (lf 5704933445) (lf 3244369) (lf 468400752277356552)) (node (lf 12282405043) (lf 69825498701903) (lf 139653278580836) (lf 12282405043)))) (node (node (node (lf 4630585349) (lf 34088551759894) (lf 17114587343) (lf 4630585349)) (node (lf 434205) (lf 4094042145) (lf 1144045712428351662) (lf 434205)) (node (lf 55528894308389) (lf 6375989319) (lf 3277079) (lf 55528894308389)) (node (lf 3288703013) (lf 999917328870719638) (lf 3211631) (lf 3288703013))) (node (node (lf 10134560903) (lf 136351858475188) (lf 59930162274341) (lf 10134560903)) (node (lf 118209782145171) (lf 125907840311429) (lf 2056419) (lf 118209782145171)) (node (lf 1368103) (lf 14027448465) (lf 3309867) (lf 1368103)) (node (lf 4228243495) (lf 16846135515) (lf 117658213859356) (lf 4228243495))) (node (node (lf 11342520455) (lf 9224227824150620029082) (lf 495453140528414790) (lf 11342520455)) (node (lf 6241624093) (lf 14027382981) (lf 16846119099) (lf 6241624093)) (node (lf 127005875298439) (lf 6107603027) (lf 3227973) (lf 127005875298439)) (node (lf 97318524493969) (lf 123709890977949) (lf 136353669906516) (lf 97318524493969))) (node (node (lf 2951623176328392572936) (lf 4228309039) (lf 59930162339885) (lf 2951623176328392572936)) (node (lf 1318945) (lf 1794255) (lf 17249067233) (lf 1318945)) (node (lf 101716705222821) (lf 121510330785989) (lf 3162451) (lf 101716705222821)) (node (lf 12282388627) (lf 12913288357382577635406) (lf 2031736) (lf 12282388627)))) (node (node (node (lf 9463472261) (lf 100617327796375) (lf 53332622934048) (lf 9463472261)) (node (lf 696373) (lf 4161142816) (lf 17248919729) (lf 696373)) (node (lf 10773348923201055662084) (lf 16040730831) (lf 3309861) (lf 10773348923201055662084)) (node (lf 7315234853) (lf 136904298930391) (lf 3342703) (lf 7315234853))) (node (node (lf 11208417415) (lf 4094124083) (lf 486445941139210276) (lf 11208417415)) (node (lf 118209782145159) (lf 56630687948871) (lf 1859763) (lf 118209782145159)) (node (lf 56628540153895) (lf 15101206733) (lf 3309873) (lf 56628540153895)) (node (lf 12819243183) (lf 14698569883) (lf 117659019165736) (lf 12819243183))) (node (node (lf 86321394720901) (lf 4094074925) (lf 127008828350631) (lf 86321394720901)) (node (lf 846764701413228684) (lf 14564335813) (lf 69826438225983) (lf 846764701413228684)) (node (lf 1384489) (lf 14430150867) (lf 3162443) (lf 1384489)) (node (lf 11879686289) (lf 123709890863261) (lf 125358687682646) (lf 11879686289))) (node (node (lf 7674638256168252850316) (lf 69823216672815) (lf 130307430383788) (lf 7674638256168252850316)) (node (lf 270353) (lf 6241787981) (lf 3187075) (lf 270353)) (node (lf 792726454291169416) (lf 120960574963908) (lf 3244381) (lf 792726454291169416)) (node (lf 32988906012708) (lf 123710025162959) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 13221601413) (lf 828762948696850582) (lf 8302034753247350751392) (lf 13221601413)) (node (lf 5838659603) (lf 1459212463857246212) (lf 140753327751344) (lf 5838659603)) (node (lf 99517145063557) (lf 16040714383) (lf 3227943) (lf 99517145063557)) (node (lf 15906250925) (lf 16711950553) (lf 3342715) (lf 15906250925))) (node (node (lf 1122313) (lf 4501284810151336230938) (lf 125909249589412) (lf 1122313)) (node (lf 270345) (lf 14430101703) (lf 17181909208) (lf 270345)) (node (lf 10846928735012546469894) (lf 123709085556881) (lf 3178813) (lf 10846928735012546469894)) (node (lf 16040583343) (lf 53332555816989) (lf 116560447045686) (lf 16040583343))) (node (node (lf 112710479093893) (lf 103916399665309) (lf 127008761233574) (lf 112710479093893)) (node (lf 10805764239) (lf 118760544960648) (lf 69826371108926) (lf 10805764239)) (node (lf 26940786647049) (lf 14430134419) (lf 3293515) (lf 26940786647049)) (node (lf 3959857203) (lf 53332690034775) (lf 136354475212896) (lf 3959857203))) (node (node (lf 679955) (lf 17114325179) (lf 1648386740299874350) (lf 679955)) (node (lf 10805813393) (lf 7315628109) (lf 3260675) (lf 10805813393)) (node (lf 385069) (lf 51682885648454) (lf 3211615) (lf 385069)) (node (lf 101167217918116) (lf 15101321423) (lf 101167217918116) (lf 101167217918116))))) (node (node (node (node (lf 1106053) (lf 34088551858214) (lf 140202699579599) (lf 1106053)) (node (lf 434195) (lf 1144019321196298414) (lf 17114718383) (lf 434195)) (node (lf 29140078370853) (lf 5436465223) (lf 3326223) (lf 29140078370853)) (node (lf 1532079) (lf 999917878962176150) (lf 3309933) (lf 1532079))) (node (node (lf 2617434119) (lf 136901614297257) (lf 15504023779) (lf 2617434119)) (node (lf 10256777044238822162438) (lf 15369674949) (lf 811059) (lf 10256777044238822162438)) (node (lf 125906229436549) (lf 1513254010252525584) (lf 3195179) (lf 125906229436549)) (node (lf 3288719399) (lf 6376087635) (lf 136349106503696) (lf 3288719399))) (node (node (lf 2751602697) (lf 16845889723) (lf 61029808365607) (lf 2751602697)) (node (lf 14698127515) (lf 15503777927) (lf 1702429936633724986) (lf 14698127515)) (node (lf 100616656707719) (lf 15101206673) (lf 3350935) (lf 100616656707719)) (node (lf 3288702993) (lf 12839366271999406604316) (lf 123159530176596) (lf 3288702993))) (node (node (lf 13892968591) (lf 1564735) (lf 66527500754985) (lf 13892968591)) (node (lf 999903581619568790) (lf 745551) (lf 1153061708313116862) (lf 999903581619568790)) (node (lf 97318121824421) (lf 6241820741) (lf 3260753) (lf 97318121824421)) (node (lf 12550840499) (lf 69825364451415) (lf 136354877866086) (lf 12550840499)))) (node (node (node (lf 106501) (lf 101717107957927) (lf 9371954918371161194702) (lf 106501)) (node (lf 696349) (lf 34088887386144) (lf 17248936173) (lf 696349)) (node (lf 55528088969221) (lf 7449731143) (lf 3326235) (lf 55528088969221)) (node (lf 4094042157) (lf 14564384981) (lf 3244399) (lf 4094042157))) (node (node (lf 11208302727) (lf 136351858475176) (lf 486445941139456068) (lf 11208302727)) (node (lf 12282159239) (lf 125908377182341) (lf 2056403) (lf 12282159239)) (node (lf 30239724216359) (lf 15101206735) (lf 3326251) (lf 30239724216359)) (node (lf 7449468967) (lf 14832853147) (lf 123155772080156) (lf 7449468967))) (node (node (lf 9731907717) (lf 1548349) (lf 495453140528414758) (lf 9731907717)) (node (lf 103914386186381) (lf 14564253893) (lf 2089087) (lf 103914386186381)) (node (lf 819750800968704134) (lf 6107619411) (lf 3342661) (lf 819750800968704134)) (node (lf 11879702697) (lf 121510733455517) (lf 1736788) (lf 11879702697))) (node (node (lf 6493974569610265067656) (lf 8523341879) (lf 200118431744044) (lf 6493974569610265067656)) (node (lf 270365) (lf 14631420108) (lf 17249018081) (lf 270365)) (node (lf 97318121808009) (lf 990910679573217476) (lf 3277139) (lf 97318121808009)) (node (lf 12550824083) (lf 123710025195735) (lf 139654620758136) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 105015642742935) (lf 53332622835744) (lf 11074084997)) (node (lf 10182981059645553131524) (lf 4026925088) (lf 140753462198480) (lf 10182981059645553131524)) (node (lf 10773348927599370608644) (lf 14966972615) (lf 3326245) (lf 10773348927599370608644)) (node (lf 7315365933) (lf 16711885015) (lf 3252619) (lf 7315365933))) (node (node (lf 13355901063) (lf 8254890043) (lf 130307497681061) (lf 13355901063)) (node (lf 963870385950048390) (lf 56630687883271) (lf 1728691) (lf 963870385950048390)) (node (lf 56627600613383) (lf 1712333) (lf 3195187) (lf 56627600613383)) (node (lf 12819226791) (lf 9224371956933029675162) (lf 1376296) (lf 12819226791))) (node (node (lf 112709673787525) (lf 4094074909) (lf 131407143297191) (lf 112709673787525)) (node (lf 990879889489084556) (lf 14027366537) (lf 69827176546398) (lf 990879889489084556)) (node (lf 26940786663461) (lf 14698586323) (lf 3195211) (lf 26940786663461)) (node (lf 11879653521) (lf 121510330736797) (lf 136353804124246) (lf 11879653521))) (node (node (lf 7674638256168252850312) (lf 11732696719070832541742) (lf 1957999) (lf 7674638256168252850312)) (node (lf 6509830161) (lf 7315529805) (lf 3195139) (lf 6509830161)) (node (lf 828755251310133384) (lf 120960776315076) (lf 3277149) (lf 828755251310133384)) (node (lf 103916265447589) (lf 140202833862871) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 1105927) (lf 855785096552431766) (lf 9445746397716005126304) (lf 1105927)) (node (lf 3691175943) (lf 1459221259950268420) (lf 1007715) (lf 3691175943)) (node (lf 125906229469349) (lf 8781650092566125265038) (lf 3260711) (lf 125906229469349)) (node (lf 12684992677) (lf 1794139) (lf 85771570872336) (lf 12684992677))) (node (node (lf 1140924423) (lf 12819341499) (lf 129757741613220) (lf 1140924423)) (node (lf 2147663880) (lf 15503843527) (lf 17181909176) (lf 2147663880)) (node (lf 10847144907794660253702) (lf 14027432081) (lf 3277117) (lf 10847144907794660253702)) (node (lf 16040452239) (lf 53332555767885) (lf 117659958689846) (lf 16040452239))) (node (node (lf 1216014783430647814) (lf 103915996946589) (lf 130857387475110) (lf 1216014783430647814)) (node (lf 10403111055) (lf 118761216065672) (lf 141304358887615) (lf 10403111055)) (node (lf 468400752277372964) (lf 14698569875) (lf 3342667) (lf 468400752277372964)) (node (lf 3959873587) (lf 69825498701915) (lf 1835104) (lf 3959873587))) (node (node (lf 14161207443) (lf 12819292335) (lf 17114718439) (lf 14161207443)) (node (lf 15100813469) (lf 14027432133) (lf 3293443) (lf 15100813469)) (node (lf 483373) (lf 51682885648406) (lf 3318163) (lf 483373)) (node (lf 103366241173668) (lf 17114603743) (lf 103366241173668) (lf 103366241173668))))) (node (node (node (node (lf 9798992004) (lf 34088551858198) (lf 14967038159) (lf 9798992004)) (node (lf 696339) (lf 4228358193) (lf 140203773452495) (lf 696339)) (node (lf 55528357437477) (lf 6376005711) (lf 3195157) (lf 55528357437477)) (node (lf 12483674284) (lf 972895731106496662) (lf 3342701) (lf 12483674284))) (node (node (lf 4764917767) (lf 136901614280873) (lf 15436906723) (lf 4764917767)) (node (lf 12282159251) (lf 14295801989) (lf 679987) (lf 12282159251)) (node (lf 810742502202318980) (lf 15101206735) (lf 3244331) (lf 810742502202318980)) (node (lf 4228259887) (lf 8255168603) (lf 1179664) (lf 4228259887))) (node (node (lf 9740061023700435124228) (lf 12550824091) (lf 56631493189671) (lf 9740061023700435124228)) (node (lf 120407060603027) (lf 127008023044231) (lf 17114816731) (lf 120407060603027)) (node (lf 127005875314855) (lf 1728595) (lf 3178821) (lf 127005875314855)) (node (lf 3288670225) (lf 12839352759550854397980) (lf 125358553464916) (lf 3288670225))) (node (node (lf 927837190414786694) (lf 4228341815) (lf 66527500738601) (lf 927837190414786694)) (node (lf 999903581619568782) (lf 181425459019852) (lf 1148555359906676926) (lf 999903581619568782)) (node (lf 101716168335525) (lf 50583239802948) (lf 3293521) (lf 101716168335525)) (node (lf 12148170899) (lf 69825364418639) (lf 1884262) (lf 12148170899)))) (node (node (node (lf 303109) (lf 105015777091751) (lf 1843297) (lf 303109)) (node (lf 434181) (lf 4161241136) (lf 17248936145) (lf 434181)) (node (lf 55528357404677) (lf 7449862223) (lf 3178789) (lf 55528357404677)) (node (lf 7315267629) (lf 136903762043093) (lf 3285391) (lf 7315267629))) (node (node (lf 13355786375) (lf 136351858458792) (lf 486445941139456036) (lf 13355786375)) (node (lf 14429642887) (lf 1026937276964839556) (lf 2056371) (lf 14429642887)) (node (lf 56628003282983) (lf 123709085573265) (lf 3178801) (lf 56628003282983)) (node (lf 7449600047) (lf 16846151899) (lf 1277980) (lf 7449600047))) (node (node (lf 11342520453) (lf 4094124085) (lf 468430992672604198) (lf 11342520453)) (node (lf 121508719730843) (lf 13356277897) (lf 69827243663455) (lf 121508719730843)) (node (lf 1035923583082487942) (lf 5839151123) (lf 3293511) (lf 1035923583082487942)) (node (lf 11879702673) (lf 123709890928845) (lf 139652204838996) (lf 11879702673))) (node (node (lf 7674566190327676371080) (lf 8523341871) (lf 15906676941) (lf 7674566190327676371080)) (node (lf 6509830173) (lf 1679437) (lf 141304291852512) (lf 6509830173)) (node (lf 101716168319113) (lf 120960776315090) (lf 3342675) (lf 101716168319113)) (node (lf 1482805) (lf 140202833862875) (lf 2080894) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 855785096552530086) (lf 53332488618016) (lf 13221568645)) (node (lf 1237015) (lf 1613893) (lf 130857723101360) (lf 1237015)) (node (lf 99517413531813) (lf 16040714439) (lf 3162407) (lf 99517413531813)) (node (lf 11879686309) (lf 15101272277) (lf 3187075) (lf 11879686309))) (node (node (lf 13356032135) (lf 4228341811) (lf 129757741859012) (lf 13356032135)) (node (lf 270359) (lf 1468220762757849094) (lf 137454121795762) (lf 270359)) (node (lf 56628540203047) (lf 14027432081) (lf 3227955) (lf 56628540203047)) (node (lf 11745419407) (lf 1810525) (lf 139649252048936) (lf 11745419407))) (node (node (lf 95118293082253) (lf 4094009373) (lf 130857387704518) (lf 95118293082253)) (node (lf 990895282853224602) (lf 118761216065732) (lf 69827176546366) (lf 990895282853224602)) (node (lf 22542605918217) (lf 14295916691) (lf 3244363) (lf 22542605918217)) (node (lf 1466419) (lf 1008927827197264028) (lf 1753174) (lf 1466419))) (node (node (lf 7674638256168252833928) (lf 12819325111) (lf 69826438291535) (lf 7674638256168252833928)) (node (lf 794657) (lf 6241755205) (lf 3227907) (lf 794657)) (node (lf 828759099802173576) (lf 1761367) (lf 3293533) (lf 828759099802173576)) (node (lf 846777897163571364) (lf 15101321431) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 1543577607) (lf 855784546461073558) (lf 9445746397715736690848) (lf 1543577607)) (node (lf 5838659591) (lf 14295867589) (lf 1007699) (lf 5838659591)) (node (lf 125905424130181) (lf 1712209) (lf 3309863) (lf 125905424130181)) (node (lf 11611185293) (lf 6376104027) (lf 116557896908816) (lf 11611185293))) (node (node (lf 2751537159) (lf 12685107355) (lf 1892455) (lf 2751537159)) (node (lf 1270064574820999186) (lf 13893165191) (lf 16711876792) (lf 1270064574820999186)) (node (lf 10847144912193109417990) (lf 1843409) (lf 3309885) (lf 10847144912193109417990)) (node (lf 1450033) (lf 53332555767837) (lf 123157516910646) (lf 1450033))) (node (node (lf 9731956871) (lf 103916332548252) (lf 1071983720075411622) (lf 9731956871)) (node (lf 14966841487) (lf 118761216049288) (lf 1153061709118554334) (lf 14966841487)) (node (lf 468396903785332744) (lf 981902380739747986) (lf 3178833) (lf 468396903785332744)) (node (lf 3691405331) (lf 53332690001999) (lf 139653010145376) (lf 3691405331))) (node (node (lf 14161240211) (lf 140200551833775) (lf 16040911055) (lf 14161240211)) (node (lf 15100813457) (lf 14832771277) (lf 3326211) (lf 15100813457)) (node (lf 163831125229612) (lf 47834259308566) (lf 3342687) (lf 163831125229612)) (node (lf 103366442524836) (lf 140202699612375) (lf 103366442524836) (lf 103366442524836))))) (node (node (node (node (lf 73733) (lf 30239925518358) (lf 17114587351) (lf 73733)) (node (lf 237573) (lf 4228259873) (lf 140203773452463) (lf 237573)) (node (lf 29139809902597) (lf 7449747535) (lf 3277077) (lf 29139809902597)) (node (lf 1417261) (lf 999917878962077846) (lf 3162479) (lf 1417261))) (node (node (lf 4765048839) (lf 101717040857256) (lf 1876069) (lf 4765048839)) (node (lf 14429642899) (lf 15369543813) (lf 67076786634802) (lf 14429642899)) (node (lf 1026915284316102788) (lf 1712335) (lf 3260715) (lf 1026915284316102788)) (node (lf 7449485359) (lf 14967087323) (lf 139647641436176) (lf 7449485359))) (node (node (lf 9731907719) (lf 16845856923) (lf 61029808136231) (lf 9731907719)) (node (lf 1286173) (lf 1035945575865442438) (lf 17114816699) (lf 1286173)) (node (lf 127005875364007) (lf 5839167571) (lf 3195205) (lf 127005875364007)) (node (lf 11215841098488869093392) (lf 123709890978005) (lf 126458065109076) (lf 11215841098488869093392))) (node (node (lf 44533509398537) (lf 8523341883) (lf 1941613) (lf 44533509398537)) (node (lf 999903581619536014) (lf 1695949) (lf 17249067257) (lf 999903581619536014)) (node (lf 101716168335497) (lf 121510599237843) (lf 3342673) (lf 101716168335497)) (node (lf 12550856883) (lf 12913288357932669026382) (lf 139653412798566) (lf 12550856883)))) (node (node (node (lf 565253) (lf 101717107859607) (lf 53332622934096) (lf 565253)) (node (lf 696325) (lf 4161241120) (lf 17248919761) (lf 696325)) (node (lf 10773132750418941878276) (lf 14966989007) (lf 3227941) (lf 10773132750418941878276)) (node (lf 4094009381) (lf 15101272279) (lf 3309935) (lf 4094009381))) (node (node (lf 11208351879) (lf 4228358203) (lf 468429893160960036) (lf 11208351879)) (node (lf 14429905047) (lf 1630279) (lf 1859795) (lf 14429905047)) (node (lf 30239321546759) (lf 14027448465) (lf 3211569) (lf 30239321546759)) (node (lf 11879702695) (lf 14967070875) (lf 139648446742556) (lf 11879702695))) (node (node (lf 11342585993) (lf 4094124061) (lf 495453140528185382) (lf 11342585993)) (node (lf 121508719763613) (lf 14564253833) (lf 69827243532351) (lf 121508719763613)) (node (lf 1035927981531652230) (lf 12470404365078758055954) (lf 3342663) (lf 1035927981531652230)) (node (lf 11879686313) (lf 123709890928797) (lf 123159664394326) (lf 11879686313))) (node (node (lf 7674638247921714299016) (lf 69823216705591) (lf 15906676909) (lf 7674638247921714299016)) (node (lf 6509830173) (lf 5436448837) (lf 3162371) (lf 6509830173)) (node (lf 6789194545579406164104) (lf 118761551708356) (lf 3178845) (lf 6789194545579406164104)) (node (lf 4094074917) (lf 15101321435) (lf 4094074917) (lf 4094074917)))) (node (node (node (lf 11074117765) (lf 855785096552530070) (lf 9445746397716005191888) (lf 11074117765)) (node (lf 3691175955) (lf 55531042086981) (lf 140753461969072) (lf 3691175955)) (node (lf 125905692598437) (lf 16040845519) (lf 3211559) (lf 125905692598437)) (node (lf 12685025453) (lf 16711885013) (lf 3219847) (lf 12685025453))) (node (node (lf 7305658333200028598407) (lf 8254906427) (lf 129757741858980) (lf 7305658333200028598407)) (node (lf 188425) (lf 1468229558850871302) (lf 2039929) (lf 188425)) (node (lf 56628540137479) (lf 15101206733) (lf 3309875) (lf 56628540137479)) (node (lf 16040452263) (lf 53332555817045) (lf 1474612) (lf 16040452263))) (node (node (lf 112710479126669) (lf 11658617006051033448476) (lf 130857387704486) (lf 112710479126669)) (node (lf 990895282853224588) (lf 114362498449544) (lf 69827176415294) (lf 990895282853224588)) (node (lf 26940786663433) (lf 14698602707) (lf 3260747) (lf 26940786663433)) (node (lf 3691421747) (lf 1826911) (lf 139652339056726) (lf 3691421747))) (node (node (lf 188435) (lf 140200551866551) (lf 1648378493358686254) (lf 188435)) (node (lf 6509830161) (lf 7315497029) (lf 3252619) (lf 6509830161)) (node (lf 828759099802157192) (lf 52232641372183) (lf 3162463) (lf 828759099802157192)) (node (lf 103366442524850) (lf 140202833862863) (lf 103366442524850) (lf 103366442524850)))) (node (node (node (lf 2617319431) (lf 101717107974313) (lf 1859683) (lf 2617319431)) (node (lf 5838921751) (lf 15369609413) (lf 1007667) (lf 5838921751)) (node (lf 99517413499013) (lf 53331750412305) (lf 3326247) (lf 99517413499013)) (node (lf 15906218149) (lf 6241869907) (lf 117657408552976) (lf 15906218149))) (node (node (lf 1140924421) (lf 16845873339) (lf 57731273252903) (lf 1140924421)) (node (lf 10537361555) (lf 15503909063) (lf 8523833435) (lf 10537361555)) (node (lf 100617059377319) (lf 15101206673) (lf 3211583) (lf 100617059377319)) (node (lf 3288719401) (lf 53332555702301) (lf 1490998) (lf 3288719401))) (node (node (lf 11745239183) (lf 103916332482716) (lf 66527500755045) (lf 11745239183)) (node (lf 855771900466610318) (lf 647245) (lf 1153061709118554302) (lf 855771900466610318)) (node (lf 468400752277372936) (lf 1744981) (lf 3211601) (lf 468400752277372936)) (node (lf 11289668611578937106450) (lf 69825498701911) (lf 1867876) (lf 11289668611578937106450))) (node (node (lf 945853788618670227) (lf 17114325175) (lf 16040911023) (lf 945853788618670227)) (node (lf 123156108116112) (lf 14832738501) (lf 3350935) (lf 123156108116112)) (node (lf 1433773) (lf 51682885550102) (lf 3178861) (lf 1433773)) (node (lf 1499191) (lf 14967070935) (lf 1499191) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47e08f825b03f9 0x7f22f7c1e1042d 0xd1c1bd45f18232 0x17d624e84d68be7) (w 0x81a201c4030701 0x22fbc44d0946 0x80a2fcc03d0082 0x4440be82710256)) (q (w 0x13c427b850d0a4a 0x44600084ef09ea 0x115a0ddc1bb00c9 0x12ac26e45fb8962) (w 0x17fe24f82048bfb 0xdb2300c4a506f5 0x75c10246038956 0x181e05f80d08c0b))) (q (q (w 0xfc61f882b9070d 0x146a304c2a506dd 0x1084224451b8b1a 0x18362cb85528c17) (w 0x1162307c27f042d 0xafc1c24611828a 0x185624e84d28c27 0x101c30bc2c1070d)) (q (w 0x186e13584d68c33 0x156230ec29d06e5 0x5f417285290af6 0x188624181848c3f) (w 0x12311c1e503ed 0x13fc29546258582 0x128c217452b82fa 0x18a613182908c4f)))) (q (q (q (w 0x18ae1e583d305d5 0x18b616c82fb05b5 0xdca317c2c10709 0x612318c29d07a6) (w 0x12fc26b427784ee 0x14a6294817c8c67 0x124a244c3150911 0x3141d946358602)) (q (w 0x17d41bd40c586b6 0x18e6315836c8c6f 0x97c16e801303f5 0x1414e837305fa) (w 0x12cc1a9835505d6 0x18ee1d484b48967 0xa7400282eb03ca 0x12cc1b7836d054a))) (q (q (w 0xd4c31882ea8967 0x9ac10146398c72 0x18fe15184388c7b 0xb72320c4c90969) (w 0x12ca321c29d0666 0x52c0bf81830c72 0xe5c25e82250442 0x191613182028967)) (q (w 0x11dc172860d0b11 0x19260eb81f08c8f 0xde2325c1e103f1 0x3dc20a464d87be) (w 0x194613582908c9f 0x10ba329c1d70405 0x90414146558212 0x13f2070c0e701c2))))) (q (q (q (q (w 0x79403f424189fe 0xd94250842a8507 0x9d40cd818489fb 0x7842f781f903ee) (w 0x195e0f384b489ff 0x61232cc10902b5 0x3d4208465b83ce 0x125c0cc84928cbb)) (q (w 0x197e1cb84b88333 0x11c6249819908e1 0xdfa330c4c70309 0xe0a331c3df013e) (w 0x13d4000466587fe 0x304071466789ee 0x19a602180ba81c7 0x1642335c0950411))) (q (q (w 0x196c10b466d8a56 0x7840fa465b828e 0x79c12184b483eb 0x90e0a381850cb6) (w 0x5f232dc1410309 0x155417245258a4a 0x96c12c81848aab 0x19be27385ec84b3)) (q (w 0x131420080c30765 0x66e0cd81f68ce3 0x17e2060c0c10491 0x135a27ac4f709ea) (w 0x227bc63d093e 0xdf2277c4f109de 0x17e62df84f1813e 0x22c0fb82590b59)))) (q (q (q (w 0x17e40a3822103c2 0xafc2ea8347055e 0x19ce04885b68bf3 0xef420845f98bf2) (w 0x19de04a837e8ceb 0x139233cc34709e1 0x19f6262867b8802 0x92233fc09b0175)) (q (w 0x98c104468183ce 0x1a161a3837c8d07 0x6b423b82670cd9 0x81a336c4d309ae) (w 0xe405d468783ae 0xd415d84b28d13 0xe5c25e445188a2 0xdf425282068967))) (q (q (w 0x1a361ef84108d17 0x11462fc84510b95 0x18e22fcc5f90b95 0x27c3454639872e) (w 0x1a460e880708d1f 0x16b2155c2ab06e5 0xaec31c86938112 0x7a425a45f98bf2)) (q (w 0x2fc03f463986aa 0x1a5e13c84e48d2b 0x114622885f90b6d 0x91612382450969) (w 0xfa4172860d0af1 0x17e62638696848f 0xa4a032c1b500c9 0x604130460d838a)))))) (q (q (q (q (q (w 0x88425d418184ba 0x9861fa841884bb 0x1ca34bc29506e5 0x13ac25d469980be) (w 0x1a7621184588d37 0xe02243c4870309 0xe1234fc35707d6 0x12350c0a906b2)) (q (w 0x165c2a346a38152 0x862352c55f0a8f 0x115a353c033006a 0xabc22e46a98846) (w 0x4c0fe46ab88e6 0x1abe01684588d5b 0x125a358c4a909bd 0x90400046b3867a))) (q (q (w 0x1ad601582188483 0x1ca35bc05f01cd 0x9f413b46b980ba 0x17bc0d9821884ef) (w 0x108422541b383c2 0x1af616182da8d77 0x13920cdc19b03f1 0x108422646bf88e6)) (q (w 0x6ce0d984fe8d83 0x49a27fc0610635 0xcf416d46c38546 0x11b414f84348d8b) (w 0x1b2621184548d8f 0x1982362c2c30d89 0x1b2e27184e10906 0x19840c2827909c1)))) (q (q (q (w 0x6ee18c81ba8d9b 0xfc2017c02f00c9 0x2b430c4065871e 0xfc627d80008633) (w 0x2279c4f30001 0x14840be400189f2 0x13ee291817c89f3 0x77a0bec52702f9)) (q (w 0x14cc0ef45218a6a 0x77e29b81de8a47 0xb92293c55105c9 0x155c17245338aa6) (w 0x14de2ac82e48a6b 0xd3a172c55b05c9 0x15b41a745518ad6 0xd3e2b4834e8aa7))) (q (q (w 0x1452261c5990985 0x16542bb45158b2a 0x15662ca85868aaf 0x149a27cc59509f1) (w 0x16541a745278b2a 0x14162cb8504869f 0x13ca2adc5970b01 0x165c27d44f38b2e)) (q (w 0x148e2cb852289f7 0x143a299c5970a65 0x164c28c450f8b26 0x15262c985488a33) (w 0x158a290c5930a41 0x163400045638b1a 0x5f62c6817c8003 0x153229ac58d0a69))))) (q (q (q (q (w 0x15ec2b2454d8af6 0x15a62bd85748acb 0x14da1f8c57b07e1 0x150c28145378af6) (w 0x144e2a185128a07 0x147a285c5430a15 0x189c0f8451f8a86 0x94c2d645438212)) (q (w 0xcf415182dc84a7 0xcf415382dc8ad7 0x66c12f81f68adb 0x7e22bac4ad098e) (w 0x186a2bbc1e10232 0x25c333457b8982 0x161e1ed86328b03 0x28a2c6c1310d75))) (q (q (w 0x302051c0010a12 0x8040af40c183c6 0x29c03f42018176 0x142605f81e506b2) (w 0x23c04280230145 0x9022c9c0bb02be 0x2ec04780850136 0x10401e82408b2b)) (q (w 0x8122cbc0850b2a 0x186604b859983ba 0x186e1db83db0821 0x14ea252c4a50409) (w 0x141a313c25702fa 0x42c14c46338002 0x126c367c42b085a 0x1b4e1c5836c8da3)))) (q (q (q (w 0x9a410084f50a49 0xa4c12a829104ca 0x64c31344f58102 0x1b5e098844c8dab) (w 0xfc2201c2b90805 0x127c10146d98102 0x1440258074893f 0x1ae602386b88db7)) (q (w 0xbac19a805300e9 0xd641ab80050096 0x6d40a684530712 0x39c272805d00c2) (w 0x2bc203827f043a 0x6d604d858080a7 0x1b4a229c0ad0c2d 0x182c2f2458186a2))) (q (q (w 0x18ba30bc2af057e 0x10414c462f815a 0x129a369c1610862 0x1ae400246dd83b6) (w 0x2c435146b98db6 0x6940d384d48d47 0x57401184ee8dbf 0x23c04284290176)) (q (w 0xd2419183650086 0x15fc2c185270aca 0x1044179830508d6 0xd0435c4429882a) (w 0x3d421445658a12 0x7841154429831a 0x57235cc1fd03f6 0x1b8601e80bb0046))))))) (q (q (q (q (q (q (w 0x3cc2d685650b49 0x14a2b2c0e901da 0x2bc07c83890956 0x16fc2f6861703c2) (w 0x15642cb861b08f2 0x157c2ae85670a66 0x7140df85a50646 0xf5c182808b0b5a)) (q (w 0xa5c2b284150822 0x6f40a8842909fa 0x149c2bf846a80a7 0x1566020815c8853) (w 0x1b7a214c18d0851 0x127e0d281a3093e 0x15722b2c00f0861 0xe02293c3230a4e))) (q (q (w 0x634235455d857e 0xa64120854a8acf 0xe0a30bc00f0b2f 0x81a36fc3510716) (w 0x1592371c0bb02ae 0x25c04d84f30216 0x159c36784a30dc6 0xc8c2af85470ab6)) (q (w 0x8d429085248acb 0x1b96251844c8a43 0x2ec37185e502ae 0xe0404a82af057e) (w 0x1b8e1a8838b0dbe 0xe2c36f86090d45 0x1b8c1eb85bf06a2 0x3d420883d70b96)))) (q (q (q (w 0x68c104405380a6 0x1a9419146e3834a 0x18ce31980928d4b 0x1132373c1010d71) (w 0x68c35d46e9804a 0x108421646eb834e 0xc2418684488ddb 0x2ec03b8240861b)) (q (w 0x1ba2377c1590216 0xbbc14c40238046 0x1bc620385ec8dd3 0x125a379c2bf08b1) (w 0x108421546f588f6 0x13bc37785588def 0xc8a2acc57f0b0a 0x10c2377c2e305c2))) (q (q (w 0xf1217ac2f505f2 0x15cc37cc0850102 0x1bee2aa85350cce 0x1b3e36783630855) (w 0x1612214c2f90851 0x24a37ec5670a56 0x134a049c3b70772 0x187c18386cf0936)) (q (w 0x14ac283854b0126 0xa3c13386fd02fa 0x2ec03b86b90496 0x7b408081590216) (w 0xbc40e081bf02a2 0x161a0bec0f50826 0x141e37e842904ce 0x10b4376849b0cd9))))) (q (q (q (q (w 0x1bf421645078a0e 0x136426982670936 0x141e1788507060e 0x135423b84210d9d) (w 0x16242a482670982 0x19b629985550c3e 0xeec2c0c5810b95 0xe741f084290cda)) (q (w 0x19b60e081bf076a 0x1b3e13384c109ad 0x19b4209817d0a0d 0x7040df80f500a6) (w 0x91e1ce824682fb 0x10aa283c3630c2d 0x15c41e2461785f2 0x141c14c80810a92))) (q (q (w 0xd0424a450786c6 0x17b42d285e508f6 0x1152233c1bd08ce 0x15c623d8549857e) (w 0x10ac2f685e5083e 0xed4233858106c6 0x8e210802288cf 0x157c28280930a65)) (q (w 0x8c23340938646 0x5f402980770146 0x56405d810b038a 0xbd412340a381ea) (w 0xa642b38430848f 0x2142af85470ab6 0x91c20980930646 0x24e05d804105ea)))) (q (q (q (w 0x160c2ac85690df1 0xb8c28384310ace 0x2ec02081570126 0x4f2049c2f50dc2) (w 0x145c2b382478dda 0x1dc12084f30b0a 0xbd437080b702ba 0x3d40e281bf0126)) (q (w 0x145409e446783da 0x10bc2b384210afe 0x104007815d0862 0x28c37082f508ce) (w 0x6fc07a817d00a6 0xa3c13285248147 0x26c33381fd0496 0x56408580bb012e))) (q (q (w 0x5660e081bf0202 0x159c21883630b2d 0x119e17a82410b0a 0xb8c1ce85650825) (w 0x159c2c18569078a 0x23c0078431010e 0xbd4049809708ce 0x7fc11581590dc2)) (q (w 0x14c0a881ed0146 0x14e0e280f502fa 0xf84209830709a5 0x28e03b86328127) (w 0x177a0acc03d0cfd 0xbbc1b2405380a6 0x119e049827282fb 0x91a282c47b09c9)))))) (q (q (q (q (q (w 0x4140c9815b0dc2 0x14fc2a084fb0a36 0x11ac3688092848f 0x95c1dc83bf0a6e) (w 0x14a429c85450afe 0x8bc123827309f2 0x152a1dfc2910526 0x1bb4369813d0a3e)) (q (w 0x64c0ad82f50dc2 0xefe14983bf020a 0x42e085804102c1 0x14561ce86ef0825) (w 0xb7c17883e90825 0x158c2b48515078a 0x14e429d853d0aae 0xe2c309451b84ae))) (q (q (w 0x32428d454186a2 0x9b40d4815f0086 0xa4411781ed02f2 0x3260f683bf0526) (w 0x151c2af85150a0d 0x64c21882f50da6 0xbd60ac810b020a 0x10c17a84f50a35)) (q (w 0x7b4064820104d6 0x3261498291045e 0x4f428b84670a65 0x1bb4216849b0dc2) (w 0x189c082819302b6 0xef41dd822f048e 0x13ba100c1ed076e 0x164c29c803d010a)))) (q (q (q (w 0x7b4100817904ae 0x42c1498291045e 0x80602980c9077a 0x4140c983630861) (w 0x564000853b04ae 0x3241de8201010a 0xa4c148822f0216 0x116a000c05303da)) (q (w 0x1b9c0b040c988f6 0x607a80008403 0x872123c24b0525 0x54410042f5815e) (w 0x21433385608403 0xef601e80430646 0xbce17782f309f9 0x23c1de82470401))) (q (q (w 0x1054208830505e6 0x1ba417786a4848f 0x10c40d486d4877b 0x189a1dfc22f02b6) (w 0x158c37783e904da 0x95c29c853b0aae 0x8bc18283bf020a 0x146427a813c877f)) (q (w 0x10bc0d485250842 0x954373829102b6 0xf402183bd077e 0xa44125822f0402) (w 0x42c0a881ed0526 0x14c20a8411060a 0x130426a42018002 0xdbc17f83d4877b))))) (q (q (q (q (w 0x40298246877f 0x62ef80f50402 0x177a029c59108ed 0x6000820188ca) (w 0x14a2123c47b08ad 0xa421f4c1bf0382 0x51c22b443184da 0x42ea446788fe)) (q (w 0xe2425784548003 0x57a27ac2bf08f6 0x12a427244fd8086 0xb0405883848a0f) (w 0x1456367861e8163 0x17a21a4c34906c9 0x108421740018002 0xe2c1a8855c8a37))) (q (q (w 0x1d406c806e8a73 0x254157838680df 0xf5407c806c81b3 0x14ee1748061065e) (w 0x1b2a2a3c47f08b5 0xf6c29b45578502 0xf6c2aa455987c2 0xaec22d43db87c2)) (q (w 0xe341b643e188fa 0x2bc307438d86a2 0xae4175455b83c2 0x157e0e680708abb) (w 0xe022b1c3510c11 0x15722b2c2b9080a 0x1b7c1c283af053a 0x794053807f06de)))) (q (q (q (w 0x8842df43af86a2 0x158c00245698002 0x18bc1c983af0aff 0xb6a1d7c39306a2) (w 0x52a2c0c3410096 0x52e22c8455036e 0x6de00285810b49 0x30c0e6825901a1)) (q (w 0xbac2d680f90db6 0x12c16e80190542 0xae400285a50682 0x14242d641b7836e) (w 0xb6a0dbc393036e 0xb042d280470682 0x22c2e542c18726 0x41d782c1036e))) (q (q (w 0xb6c00a82d4836f 0xab615682d48583 0x139c0e286510bd9 0x12f400081b70ad2) (w 0xe4c25c80010726 0x137a000c0f50002 0x734330818504f2 0x120423841b783a2)) (q (w 0x73402f8070875f 0x120c14084de8ad3 0x160612c81f689bf 0x125a000c0010ba9) (w 0x139c25c41b7836e 0x164e37582908b07 0x80a186c30d0825 0x81a09ac269026a)))))))) (q (q (q (q (q (q (q (w 0x14941f881b5026e 0xc0c22441b58a52 0xc361868307860e 0x46039801100e1) (w 0xe02038c1c30525 0x64408741c387fa 0x187e0778674821f 0x1aba336c313058d)) (q (w 0x11b421d46758056 0x1a9615286c28cff 0x151627785450535 0xdc2357c05500e9) (w 0x48421b46c386a6 0x114422b46d188de 0x139c25d46d388aa 0x1b5621184348977))) (q (q (w 0x1ae02f81af00d5 0x29436fc0ab0009 0x1b9e1a883848dc3 0x532352c6a506e5) (w 0xafc16a414d8062 0xe4c25e46e98726 0xe54151836a8ddf 0x7e41ca86a48df3)) (q (w 0xe3c19e841c8d4b 0x1bf621184b4883b 0x105a37fc131040d 0xdca380c33d071e) (w 0xcfc20c4703854a 0x1c1e15d84548e0b 0x11ec26e4709890a 0x1b7611986dc89bb)))) (q (q (q (w 0xfde24083f709c5 0x492385c2a306dd 0xafc16c470d833e 0xab616082ac8e1f) (w 0xdba388c4230c7d 0xdb217fc36d05fe 0x3d420a43bf877e 0x1c560e282908e27)) (q (w 0xbaa38bc2bf0c59 0xe141c3830f06ae 0xc41c982db0c5a 0x13ac25c462d8056) (w 0x11621c8c3910e33 0xc41c2462d8c5a 0x1c6e1358204870b 0x27c102471d83ae))) (q (q (w 0x1c8613584d88e3f 0xdb2391c32705b9 0x114a392c3b10756 0xe3c2294727880a) (w 0xcdc20c472987ea 0x106e19e841a866f 0x1c2a395c35506d9 0x108c21c472d86aa)) (q (w 0x1cc61fc84188e5f 0x116a399c2bb05a9 0x3ec20c4735857e 0x27c38e473787a2) (w 0xafc316814a8e73 0xcec02b80748c5b 0xcee1ab866480eb 0x10d2332c3570705))))) (q (q (q (q (w 0x1c3625784390e1a 0x11e239dc27f0439 0x9fc10a473d8356 0x1d060a282188e7f) (w 0x192a0cec19d0249 0xeba3a1c21f0236 0xcae27482e70656 0x3021d7c601040d)) (q (w 0x614330825904f2 0x1d160e881cd0183 0xbe617c839d05c9 0x112422681ab0271) (w 0xca619484fe8e8f 0xbaa27fc3550505 0x812198c3250662 0x1d2604f86018c02))) (q (q (w 0x130a0e1c3570385 0xc0c15b474b874a 0x9ac1ef86368e9b 0x158e1c585628c6f) (w 0x1aa23a7c27b0435 0xafc34e46a9828e 0x185630a837a8ea3 0x17ca3a9c4230ae1)) (q (w 0x5441154755813e 0xd441c5870a8457 0x1d661c783868eaf 0xdc20a0c1410a8d) (w 0xe5c2c145478546 0x7260e486988eb7 0x19723aec4bf094d 0x1274326465d87be)))) (q (q (q (w 0xa4a3afc0930606 0xe542b5476181ea 0x1d8e10f85768ad7 0x1aea360c45f0d81) (w 0x117c011476588be 0x1c5e1c987168047 0x1c523b3c45f0dd9 0x11842c6476981e2)) (q (w 0x14ee173853a8b1b 0xbca352c19b0d49 0xeec17242f385e2 0x108432a476b876e) (w 0x1b6604386d88cab 0x5723b6c58b08f1 0x12623b7c133007a 0x2641be41d183a2))) (q (q (w 0x8c41014771869a 0xe5420b4773845e 0x2641bd4417867a 0x14cc2bc83e68eeb) (w 0x1de6165836c8eef 0xd5c1c4477b86e2 0x2840ee82068efb 0x1e060c481128eff)) (q (w 0x11723c1c09f075d 0x6442354487890e 0x11ae250842f0856 0x1c21d1c3a30aa1) (w 0xafc34f407181e2 0x12fc1f184d28aa3 0x17fe2ff84d48d3f 0xbaa3c2c54f056d)))))) (q (q (q (q (q (w 0xdc2196c339065a 0xbc42084339895e 0x147409d42f18826 0x14d42b9478787e2) (w 0x1e261f885288ae7 0x67e0cf81950929 0x11602284ef0a01 0xa3c149826507d1)) (q (w 0x81c251844a8a03 0xd6405483828f17 0xf741ec85548153 0x69e0d384768f1b) (w 0x1c7a3c7c27709c9 0x4c43c1471f83ae 0x8540a682168f23 0x1e4e2688208829b))) (q (q (w 0x1e123cac2af08b5 0xabc33b47858482 0x2841bd4677843a 0x1e661ef837e8f2f) (w 0x13c23cdc0f50521 0x1972252c09f094a 0xddc104479d876a 0x10b23d0c6c10f3f)) (q (w 0x18f23d1c18f0326 0xa4a31ec1310dca 0x143c29246e5831e 0x4c43d087908f4b) (w 0x1e861eb84f68f23 0x9ac31e879f09ed 0xd41c2479f8262 0x58e0b1843a870b)))) (q (q (q (w 0x7c2390c3df0e41 0xf7c20747a78212 0x23404181b4881f 0x10bc087842a8f53) (w 0x80e0ed8202821f 0x10be08281c102c1 0x8c1bb809f0e8d 0x29434a47478842)) (q (w 0x1b0234ac35503d2 0x14aa3d5c1330566 0xe3c13047ad8356 0x1c161ca870484c3) (w 0x1ebe292812f0ccd 0x1ec604c809d0481 0x1a2a20cc3950831 0x1ece04f8021003e))) (q (q (w 0x9b613682670a51 0x112a3dac1290411 0x6b422547b78936 0x3dc38a444b8352) (w 0x84013815e8e2b 0x14a23ddc2b70f73 0xfc40d4822f031e 0xa44149815f02c2)) (q (w 0x1ef605a80b7013a 0x56c05c86e50225 0xacc1be46e582be 0xd223dfc7b10482) (w 0x152c172829b073a 0x57c00e86848693 0xa3200ec1330566 0x4ce0ef82350462))))) (q (q (q (q (w 0xa5c1b282f90855 0xdf418483a50aaa 0x23c1a387bd0be6 0x199c09984a7010a) (w 0x23c1a387bf07e2 0x76210801d010a 0x8bc3d1853d04ad 0x8c148829307e2)) (q (w 0xd9211ac421016a 0x11e212bc2970c2e 0x1aec17cc6c10616 0x16442b3876702a6) (w 0x1b3a1d2c6eb0b0a 0x11d429482e507c6 0x159c3b381530d76 0x1efc1f88585074a))) (q (q (w 0x54e3d581bf0382 0x108412b8085011e 0xe8425343a5868e 0x14f63a6837888eb) (w 0xe961d281ed0039 0x1ec412087b906f9 0xdf418487ba8acf 0x153c3de83470be6)) (q (w 0x21404783470ace 0x9fc27484e28c2f 0x16fc2f6847b07f6 0x1b3c342c5db0bca) (w 0x69c1de46bb8a4a 0x149413683e50dd7 0xfc42c886bb0d0a 0x21404782410cce)))) (q (q (q (w 0x149235dc1bf0382 0x1352375c58b0dd6 0xb940d382570936 0x95c299449b8b22) (w 0x11dc11c85890946 0x14ac05e83bd0982 0x1a141f1849b0a16 0x2ec18482870512)) (q (w 0x27401e85f306fa 0x21404583470d76 0xe9430b81bf0382 0x7412b8152817b) (w 0x21404783470842 0xc0c1db8554803b 0x104c1bc82f10822 0xbcc20a4153868e))) (q (q (w 0x54c1ee878d0ed6 0x3d404e87b10cce 0xf7401e878482a7 0x54c2f9837d0176) (w 0x2f400e80f5068e 0x16cc042808f03da 0x9a4135876c803b 0x1eac3c8858d0cce)) (q (w 0x23c1848784817b 0xa1c0af4153810a 0x564097803d0412 0x23c04280bd02a6) (w 0x17cc1a384f10612 0x7600e85b3013e 0x5740b081a30279 0xdf4013815c817b))))))) (q (q (q (q (q (q (w 0x1cea0a9c09d007a 0x68e2df85ed03c2 0x44c0af81790279 0x1ef205ec0bd0f02) (w 0x2741f886cf07d2 0x9cc14542398132 0x44c0bd8179031e 0x4a40d141798f02)) (q (w 0x144411c817902ba 0x2dc27983f10a7e 0x740f6808f016a 0x27404c809f012a) (w 0x2642a241798be6 0xef422184a682f7 0x1e341e142398462 0x13bc2b786670116))) (q (q (w 0xe7404e808f010a 0x130411c828e8517 0x1e041f4815d04ce 0xeec11cc3e70f7a) (w 0x5e41ce828b05be 0x2f41a38579016a 0x13cc28b83f10a22 0x27404780b7010a)) (q (w 0xa2e0f6801d013e 0x8e20bdc09d02f5 0x144405e8579016a 0x2dc279851707e2) (w 0x10540f6809f013a 0x5ec16f82e105de 0x741a3828b06ca 0x2d4042808f02f2)))) (q (q (q (w 0x9043c08152817b 0x13520bdc5130ace 0xa1c0ae84c1088e 0x8e6288878107d2) (w 0x129c0c784cf0519 0x58409984450226 0x1e14288823902be 0x1baa11cc30907e2)) (q (w 0x6fc3c082870a1e 0xacc0a987bb0312 0xdf418480bb0472 0x129a0a9c17b0a9e) (w 0xef414784410462 0x7041f4826d0982 0xa1e22284a68473 0xa443728133099e))) (q (q (w 0xfc43c285110472 0x2e60a9803d0172 0x2140bd857d07ce 0xc240f6801d011e) (w 0xe741a380bd06fa 0xdf4184876b02f2 0x21405e817b02f2 0xd1c0f6801d011e)) (q (w 0x82409787848267 0x4cc097c26b0f3e 0xdf4184839d07ce 0x2f40bd857d02f2) (w 0x7b400e808f010a 0x2140bd876b068e 0xc240f6801d011e 0x5e41a380bd06fa))))) (q (q (q (q (w 0xf9c17083488267 0xdf418480b882a7 0x54c1a3808f010a 0x5ec2be837d0612) (w 0x2e61a3808f010a 0xd1c1be8309025d 0xdf418480b902a6 0x2f40bd857d02f2)) (q (w 0x7b400e808f010a 0xbbc14d40b9868e 0x152c05c80f5082a 0x74047808502f6) (w 0xd1c099836503da 0x5743c0815e803b 0x1dac0be84148173 0x7600e85b2817b))) (q (q (w 0x9ac2ff84470411 0x13cc3c2857907ce 0x2f4172412f8612 0x4ce1f881de817b) (w 0x1c4a00ec01d0ce5 0x13a420d415385de 0x5ee19e82d482f3 0x1a7c15b8441094d)) (q (w 0x11620bec2e30742 0x340b041df8292 0x40c0884239800e 0xda081c10903ae) (w 0x11ec364403780ba 0xa2e11b84a68223 0xfa2146c0c90bc9 0x5c0ce429b83b2)))) (q (q (q (w 0x6762118246802f 0x1662123c131089d 0x2ac10d40a18142 0xb8e184877685bf) (w 0x1792177c2690a51 0xbce0948131033a 0xb921a4c1510039 0xd9404282970f7e)) (q (w 0x10da1d0c347011e 0x10ea1d2c11708de 0x1b3208bc11708de 0xa040c243c389be) (w 0x904010837c87cf 0x3d404287b10176 0xf74172841b868e 0xd1c1b2800f07b2))) (q (q (w 0x54e1a3836502a6 0xb5a220c21f0039 0xa5405d80390662 0x110e27882af013e) (w 0xa54198804f05ad 0x3c42d284f1055e 0xd1c1b285db0886 0xc240a987770736)) (q (w 0x16fc1a485b309e2 0xacc0974331868e 0x46c21c84230bca 0xcc417082970bbe) (w 0x16fc04284f1013e 0xd9414a800f0b66 0x4be0a98349068e 0x54e12682510a51)))))) (q (q (q (q (q (w 0x17c2097c12f0ce5 0x29409f800504b2 0x9fc30782150156 0x22c14ac5ad03c2) (w 0x17b41a485b3052f 0x4be339812f0882 0xb86305873d0d81 0xf743b5808f0835)) (q (w 0x3ec0bc4331825e 0x16b42ed83b507ae 0xb8c33c4179825e 0xe740bc83c10b7e) (w 0x16b2097c331025e 0x110414b41798116 0x4be2db812f003a 0x61214bc03b0175))) (q (q (w 0x73e0b881cb039e 0x612097c091025d 0x17b213ac27b04ea 0x22c2d7412f825e) (w 0x7414a85be85c7 0x16fa14ac5b70116 0xa542db83318882 0x17b4048812f0eaa)) (q (w 0xa560f08740825f 0xe6e3a084b10c21 0x4ec28e854d056d 0x111c0d58027073b) (w 0xd1c1be85ff0412 0xd24097826b07ca 0x111c0d5839c8783 0x9ac26c84f70616)))) (q (q (q (w 0xd1c1bc80250692 0x902185c12f0be6 0x17921cec085011e 0x14052841b852a) (w 0xd1c1ce87bf0036 0xe6a221c577010a 0x6c00285e5014a 0xb9412b8421056e)) (q (w 0x177c04784430a9e 0xf941f183470aee 0x1d0c22082af025e 0xd1c1be85bf003a) (w 0xa3c118852284af 0x145c26884cd094e 0x17943a3860b0842 0xd241a380b50bbe))) (q (q (w 0x1d0c14a809906ee 0x95c04a85bf0882 0xf0205ac12f003a 0x10aa05ac0b5013e) (w 0x8d4210817d0852 0x4cc2ef854f0562 0x23c045839d0bca 0x2543678743052a)) (q (w 0x1dc1b28379004a 0x16fc22085f3068e 0x5f605a812f003a 0xac4210875d0741) (w 0xd1c3a1841b0bbe 0xd8c19880950b7e 0x4bc2f9834706f2 0x7403b800f0266))))) (q (q (q (q (w 0xd1c1bc80250d9e 0x2d40be812f0be6 0x2442db80b50616 0x9d40718184801f) (w 0x2d60528004803b 0x115a071c0f10175 0xf24175412f88fe 0x5f61fc82ea8267)) (q (w 0x612118c6670f19 0x7dc0fe81e3022a 0x155c36641fd84b2 0x4ce1e88132846b) (w 0x95e24181cb0d65 0xac6236829f0875 0x4be0c2865b025d 0x1215bc47308b5))) (q (q (w 0x6bc0a7430b8d4e 0x16fa0a7c17702e6 0x4dc3c441738e72 0xade15782b682ef) (w 0x40a177c26505dd 0x3cc3344103820e 0xcc604f8686820f 0x10e20e4c04f0391)) (q (w 0x11621a4c2a70246 0x47439740318062 0x4c41984363854e 0x7360e686988663) (w 0x1bb21b2c47d0e0d 0x3ac2d5439b88c2 0xade09482b6873b 0xbaa13cc27907cd)))) (q (q (q (w 0xf405d43a18802 0x1f41d8835c8783 0x1f60f386570492 0x1df2124c38f0aa1) (w 0x87c14a435d87fa 0xec62308654852b 0xb5a12bc4e904ad 0x12b410e43e7857a)) (q (w 0x5f61f7817c8837 0x7613a86b70039 0xca620484850651 0x38a214c68905ad) (w 0xaec19440438086 0x824013878481c7 0xd1c047809f09e2 0xd040e440a18142))) (q (q (w 0xc9619287308393 0x282194c4b1042d 0x1362050c75507ca 0x12c4239821d04c6) (w 0xabc04a845908b6 0xf961ef864d06f6 0x197a050c26b0141 0x4f2215c5cd0cde)) (q (w 0x11c01b413d803e 0xde0a482c30156 0x10c2220c24d07d1 0x3ec3824431837e) (w 0x111602880d68887 0x30c06d832d00d9 0xfe403080e6865b 0x6c60d8818481cf))))))))) (q (q (q (q (q (q (q (q (w 0x11cc22d85fb0ced 0x12742fa84d304c6 0x1e121f2c3df07ca 0x3ec196444f8042) (w 0x954294432d80a2 0x12c410a424f849e 0xabc239826308ba 0xdec1bf86150bea)) (q (w 0x11cc3ca84a488bb 0x27c3da809f0bfe 0xd343c3448384d6 0xebc15b86148937) (w 0x9c424d42b78cc6 0x27c3a483af06f6 0xf7c04f82b684e3 0x126e013837e856f))) (q (q (w 0x127625787790671 0xf02266c0f5051d 0x27c31b43c1813a 0xebc24d827089a3) (w 0xd540024271813e 0xb741b682c3054a 0x121d7c39705b6 0x5425783550cea)) (q (w 0xe5c1d7836d06e6 0xa3c13383e8802b 0xf7422743af8526 0xdc2227c37b06fa) (w 0xd2c1bd4371853a 0x1e5a1f1c3e306f7 0x1aac1bc449b869a 0x1b226cc5f509b2)))) (q (q (q (w 0xc44175406d80ba 0x1a5c2a142fb85f6 0x14e29580528623 0x1bfa26fc1d70f4d) (w 0x27c08344f183ae 0xfb61f684dc89ef 0xa42280c24f0a01 0x14062808269037e)) (q (w 0x10ba285c25500e1 0x1b6412740418082 0x10be04485aa849f 0xf12289c1310f15) (w 0x1d7c20943c58ae6 0x704149452387be 0x6b423b453384aa 0xa6c0f841ad89a6))) (q (q (w 0xf641dc84108537 0xabc1bb84288773 0x10a63d1807086ef 0x872269c2a305ad) (w 0x596258832902ca 0xb52194c3530ce1 0xbaa016c2dd005a 0x151619385438666)) (q (w 0x189a2a8c34d0ee9 0x13e429645578f46 0xfcc1c783808acf 0x3de07b860c8adf) (w 0x1b222b9c0af00c9 0x4ac3d7447d88fa 0x13ae27585da8257 0xc1c18284a106f1))))) (q (q (q (q (w 0xd601a821c860f 0x2ea194c3cb0651 0xacc3474007800e 0x4342164137826e) (w 0xace15d847c821b 0x336066823d04bd 0x113211ec18f02b5 0x8c05d801f0042)) (q (w 0x8e37182908043 0x2ec0ed801f0f11 0x8c1028209000e 0x42d8401f8c32) (w 0xe6c0c6815a8047 0x17f42b74105820a 0x9ac2ff420587e6 0xcde1e8833684bf))) (q (q (w 0x1cea1cdc26f0779 0x2bc00e43bd815e 0x21404783f088fb 0x15de0f084b48943) (w 0x13ca19ac33505ad 0x112c2c945798106 0x89425e444b8842 0x1c2c151870c8afb)) (q (w 0x164e2a282dc8b1b 0xdba018c0310295 0xf1c361459986aa 0xb0c02382d68b5f) (w 0x1b6428045f18682 0x71c13285668a03 0x27414b81c68acf 0x14a427d83f10a5e)))) (q (q (q (w 0x276149828f034a 0x105420883050645 0xa5e1f58664834b 0xb720bdc2bf02f5) (w 0xf3c20c4323891e 0x106627486f487d7 0xba617382e907a9 0x1b4a247c0a70c25)) (q (w 0xe4c2c144fb8d62 0xeb61d684b48a5f 0xe222fac46d0da9 0xb4c1b945fb815e) (w 0xfc005806885a7 0x1a623786d48017 0x11f20d6c1ad09ad 0xaf4269447d81f2))) (q (q (w 0x9ac26644d38092 0x135c0c5829089af 0x17f607a826b003e 0x1e3a306c18b003d) (w 0x1a8c2a0460f8c42 0xb343974611854a 0x108c0b3816d08b2 0xb36046857882db)) (q (w 0x6c2183c303060d 0x16a20cbc23b032e 0x2414c41b18112 0xc941f782ea8013) (w 0x16a616181de8af3 0x190230bc35b0c75 0x83c141462186b6 0x872141c1e103ee)))))) (q (q (q (q (q (w 0x51e0a386a90372 0x6e618a86c705d5 0x18de1ad842308b2 0x78411d820d03ed) (w 0x8ee1b282ea841b 0x7cc21c84370602 0x12ac211807d0bde 0xd6c03d835906aa)) (q (w 0x83431b845680f7 0x115a03dc42300f6 0x12d426484590372 0xa0c21181e100f6) (w 0x1ec25a8245047e 0x61203dc1e10846 0x6840fd407d8da2 0x51a0d0c121086e))) (q (q (w 0x1ec0d08185014a 0x16a203dc1e10846 0xd2403d80050846 0xb140ef41478846) (w 0x6e626384868343 0xdba0efc35306dd 0xb5424686d3095e 0xa8c03441f3872e)) (q (w 0x21c1e0866680d3 0x129421f8208841b 0xf34175423f813e 0x3f40734245878e) (w 0x3f61c7817a81cf 0x720bdc4a90371 0x1184082401d81f2 0x8622f8020820b)))) (q (q (q (w 0x6e62f2845f0bbd 0x16b42f6825704b1 0xb160a386728507 0x16fa180c29f0be9) (w 0x286162843d0142 0x8ee18084230475 0x17b427484c507d9 0x8fa050c0a10476)) (q (w 0x8ee00785e504d6 0x7ec25881e300f9 0x22c33982830236 0x9dc365407d84ae) (w 0x16cc3a1867283c7 0x3c05085e508c6 0x16fc050823a83f7 0x1f42f641fb83f6))) (q (q (w 0x179423185b303f6 0x3a03ec0a1001e 0x16ca050c07d0372 0x11c20fdc5df08ca) (w 0x7ec007423b8c6a 0x87c0fe407d80fa 0x2d20a0c6730282 0x5043b182950586)) (q (w 0x16fc04585ad0ce6 0x1f603e80a10906 0x12a433081af08ad 0x2d41fd84dc816b) (w 0xcf423d84e90832 0x2d603e85ed0142 0x66203ec07d0bd9 0x2d403e847b09d2))))) (q (q (q (q (w 0xbaa03ec33d0142 0x3f41598249053e 0x2d60c4842c8143 0x12e207ec3430abd) (w 0x506206839909d6 0x17da0ccc3cf0e05 0x18620fec4630262 0x13bc0ed80790516)) (q (w 0x644087850d09f2 0x108428d86f7001a 0x30c1e483b2801b 0xd4c1e386f880f3) (w 0x64607985a4821f 0x133211fc4470c29 0x3d400f879b0316 0x16cc08d81ce8493))) (q (q (w 0x4a43b381310bbe 0x5ec28241cf8efe 0xf5c15781cf0bca 0x126c0c1837d0252) (w 0x18cc060834d0efe 0x9540c985b70b5a 0x3c0c38251031e 0x20c313417b813e)) (q (w 0x5ec29483f10db2 0x5ee132826904c6 0xf6409d84c3050d 0x126c0ee837d02ae) (w 0xfc428c834d0efe 0x9a429485250a56 0x1ecc0bd829304ca 0x17b400380bb0072)))) (q (q (q (w 0x3d404f82490bfa 0x30407c81c882af 0x20404185ad0b6e 0x1c42d985a5008a) (w 0xa4c0ab81870382 0x1c01c87b302f6 0x17f412485ed0176 0x1d2a0abc09f01ea)) (q (w 0x1f42f4417b846e 0xedc37d41838282 0x17cc20880250606 0xd1c1bc82f10826) (w 0x9604781830bb6 0x1ec43df844f0175 0xf741ec80bd068e 0xd1c0478085004a))) (q (q (w 0x176c07a81830bb6 0xa7c19a40258306 0x2f612e85b6810b 0x60e273847b09f5) (w 0x61e262840109c1 0x17b20c9c2210979 0x17542ed8111056e 0x1d5c1ca82cf0b7e)) (q (w 0x14092872d028e 0x17c403487110096 0x118c2f281fb0546 0x79437e41118b66) (w 0xd2436180050752 0x7261a982a30846 0x16dc2a383cb0d25 0xbac1a981c9039f))))))) (q (q (q (q (q (q (w 0x17c408882d70576 0x17940fd82a30602 0x4462d9834108c6 0xffc1c485fb0061) (w 0x21417581c986ae 0x21621182b3057e 0x52c002807b0ce5 0xafc04280470096)) (q (w 0x4442e580250baa 0x16cc23185e50846 0x48c0e7407b83f6 0xc9c17583530e22) (w 0x21601285cb0602 0x4940a384f70b7d 0x1c4419e85db010a 0x172c03d85a500d2))) (q (q (w 0x16cc23185e5004a 0xd4c37e408583f6 0x61417581e70992 0x1a4211846706ca) (w 0x13dc2d241118602 0x172c08885bf00f6 0x16cc23185e5004a 0x1ccc175407b83f6)) (q (w 0x1ec2ed810f072a 0x172c1518301010a 0x118c2f281fb004a 0x444018407b8b66) (w 0xc615f84230a82 0xbac14f833305ad 0xafc0a5802b0392 0x175421182b30ea2)))) (q (q (q (w 0x118c2f281fb00f6 0xc42e582c50b66 0x118c2f2807b0baa 0x71a018c5b303f6) (w 0x127c127403f807e 0x135c2fe809b0ca2 0x16440d3407b81ea 0x1642042c13b0a3e)) (q (w 0x13a420b410f8f5a 0x1c34009863e8223 0x11bc0e8413b895e 0x73e02a86908393) (w 0x11cc094841b09c9 0x8220e8c449089a 0x4c4231863d01b2 0x3ec1f540d984d6))) (q (q (w 0x1e4c3c141e787f6 0x14ac0bd41fb813e 0x15a20bdc237099e 0x17c07c80e50196) (w 0x8de2ba85b68197 0x172a124c54d0569 0x95e2ea8255804a 0x26c08180b702b9)) (q (w 0x194c278826f012e 0xfbc03c40978262 0xff4062862480f3 0x6a40bb40b7898a) (w 0x3160eb8605040e 0xb52081c3cd0c39 0xafc160415d857a 0xac014821a82ef))))) (q (q (q (q (w 0x40e1ca810284bb 0x22137c2f10789 0x263b3851b05ee 0xa0e2188153075d) (w 0xbaa143c39304ad 0xe4c387428b8c42 0xa7e15482ea852b 0x16da154c1410bb5)) (q (w 0x12bc30942b38002 0x12e432f8286856b 0xa8615086e8857b 0xb1637784b304ad) (w 0xbac24682a10009 0x12bc20286d30342 0x2bc309833b070e 0x95c1c982bf0d42))) (q (q (w 0x7ca0d0c2bd0b7e 0x16fc15e82bf0c22 0xf92150c1a10baa 0xaa415085bf0292) (w 0xa841f285be85ef 0x1a541df42a18552 0xd54206807f0e4a 0xbdc0f982a5000a)) (q (w 0x16fc259820f0416 0xaa41508451057a 0xaf433781a1072e 0x68601285d680ff) (w 0xac0f9c48d05b5 0x1fc0ff869d0296 0x19bc25c420f8846 0x10ac0d083930543)))) (q (q (q (w 0xaf61ec837a8343 0x68438f82630305 0xbec16d418380fe 0xc0e33a86bc85ef) (w 0x7fc1c982b50c59 0xa0407242b580fe 0x15406040e580be 0x1b22140c0e501a2)) (q (w 0x15140bb420f841e 0x2b405383ff000a 0x18b42578381056a 0x95c15f807f03fe) (w 0xb620bbc5b70afa 0x38219ac2c30cea 0x7fc02580ff0376 0x1b4c23f800500fe))) (q (q (w 0xf4c03f81ff0166 0x102c2a182dd05d6 0xcd40a582bb09ce 0xd4c1a8835506d2) (w 0x15f403f81ff095e 0x1e6415040b38972 0xaa42be8023012a 0x1417583ab09fe)) (q (w 0xb0c1b7829d0546 0x182415782bb057e 0x29c15a40238166 0xa8c2be80010b62) (w 0x1a3415040e18b32 0xaa407083b501ea 0x1fc15b82a081c3 0x116c17b829481ff)))))) (q (q (q (q (q (w 0x14e41c28029074e 0x42d88005056a 0x182425c857d041e 0x38401180b301fe) (w 0xaa42db81770e32 0x8e25786088003 0x12bc1a982fb08a9 0x5600a836d06e6)) (q (w 0x1c0c00a82c30009 0x60bb80010e56 0xa1a00ac5cb072e 0x6000801506be) (w 0x561cb83930b81 0x1b52059c397050d 0x89c0b684b90646 0x40f6807f03fe))) (q (q (w 0x123436440e1897a 0x7ac14540ff8592 0x3fc1818005025e 0x89c1b183a501c2) (w 0x12f425c830106ca 0x40f681ff0846 0xadc2ea40e180fe 0x160c0d0807f0552)) (q (w 0x59c0f940ff857e 0x89c07f845508b2 0x40f6807f03fe 0xbaa07fc4bd0972) (w 0xab4187812f87fe 0x38412b82bf0702 0x89a070c0ff095e 0xc3c22d82db02ce)))) (q (q (q (w 0x40f681ff062e 0xafc1c084bd00fe 0xbac1d3838c8297 0x12bc15f83810296) (w 0x27c38e81828297 0x3fc070814b0baa 0xbfc070c00100fe 0x11cc390818281ff)) (q (w 0x12bc1a886d30baa 0xaa4000807f01fe 0x14257848e81ff 0x59c02680490de6) (w 0x12f407f82570e2e 0x89c16240e181c2 0x7b403f81ff01c2 0x16da000c0b30002))) (q (q (w 0x29c1c1407f844a 0x10241d040b386b2 0x3fe0fb85b681c3 0x16da0a5c4070469) (w 0x96c2db416783ca 0x45608a85b682db 0x16da0bbc1f90b6d 0x17bc2db411f823e)) (q (w 0x68611085b68307 0x16da08cc1190b6d 0x7842db41bb843e 0x46e08d85b683c3) (w 0x16da090c1210b6d 0x7b411641238246 0x7ae0f6822883cb 0x602092c1ed0249))))) (q (q (q (q (w 0x7d42db418183da 0x6ce0d985b683e7 0x16da0fac2590b6d 0x66c2db41f78d5a) (w 0x7e628485b68337 0x16da107c6b90b6d 0x156c2db421f8b02 0x89635285b68443)) (q (w 0x16da113c1ed0e19 0x192c2db42298e86 0x8d63a285b6845b 0x16da0d1c1a30b6d) (w 0x188c2db40c18182 0x96e1a485b684b3 0x5a143c5770b6d 0x1b442db401783da))) (q (q (w 0x51e0a385b68517 0x16da09dc1ed0275 0x7b42c641938326 0xa0614085b683db) (w 0xa562e480010b8d 0x7d2150c3f30839 0x100a072c28101ca 0x1452140c3510716)) (q (w 0xe3c1b642b585e2 0x29c03242b786a2 0xadc1e683c705d6 0x29c394857e814f) (w 0xa5c17540a7871e 0x15b400982b1052f 0x7ec3c542b7871e 0x63405a41fb8262)))) (q (q (q (w 0x16c190800a816b 0x193c2cd400b838e 0xcf41a0842f0112 0xed415182d5063a) (w 0x6361a9870a80b7 0xba4163830107aa 0x16e206805b06ea 0x176c02d87570361)) (q (w 0x6c6396800480b7 0xa8c026813b0e15 0x16c2b581b10277 0xb9c18082c680b7) (w 0x1b1c2b583d48577 0x1c2c0f684af0092 0xa8c02d800303be 0xbaa02dc2a306e6))) (q (q (w 0x1436380490e46 0x1cac2578353044e 0x77e151836b0556 0x89c002832709a5) (w 0x7b6151835505d6 0x576175832702b9 0xf4c1e581ed0e15 0x164a113c05b03be)) (q (w 0x77c1e582270276 0x1202dc2a300b6 0xccc016413b8b32 0x8c12d402d82ba) (w 0xa8c01681b08047 0x8e0c6805b0046 0xbac194840f0b4d 0x3b4079859f0b36)))))))) (q (q (q (q (q (q (q (w 0x1512016c38b082a 0xa8c01683b50d86 0xccc1a0831d0046 0xd4c175402d864e) (w 0xe5401685da80b7 0x1241f3402d8046 0x53a079c00501db 0xb5c189878f03d6)) (q (w 0x19ea0a7c48101da 0x8720aec1870916 0xae16b802b0052 0xc6c2fc80630309) (w 0xd2031c4810812 0x48421d40338066 0xe542ed403588de 0xe2c2ea41218046))) (q (q (w 0x48426881858046 0x198c11f8270830f 0x2341ef809f0f06 0x27c23181fa831b) (w 0x77e24584e48363 0x16d407082790786 0x484018815681c3 0x10242834157830a)) (q (w 0x9e20fdc48103d7 0x7ec1518157022e 0x7ec0ae82ea83f7 0x9e425482b10876) (w 0x7ee1518157022e 0x8bc2f282510189 0x20c046860503e2 0x46c0eb81010846)))) (q (q (q (w 0x6140ab81fb013e 0x7b2062c1870bda 0x9440da41ed86a6 0x8bc094819d0bca) (w 0x1c7c34381f10352 0x17b40808083011a 0x18fc08d81d7030e 0x61404f80c502ae)) (q (w 0x183c0c08680818b 0x13141e583a70756 0x122416b415784ee 0x1264249816b0396) (w 0x5a410a416b89da 0xec118416382c6 0x1c20883050a4e 0xaf404184150176))) (q (q (w 0xbac17685d501ea 0x59424a80950902 0x16fc13b815702c6 0x1b5421d84b102d6) (w 0xb41ca838b086a 0xa8c08b83b5018a 0xee01183970242 0x3b40b1c6950009)) (q (w 0x3b61d483d505d6 0x3cc17583cb04a5 0x18e425a81d503e2 0x4042df80ed0866) (w 0x11b408e80c506ce 0x8c1ca802d0076 0x19742ea40ed8546 0x53c167806281e7))))) (q (q (q (q (w 0x12a41cb815705d6 0x10441ef85ec823b 0xe2c08e85d501ea 0x1c4431f85bf076a) (w 0x45c01d846d01da 0x48401680230546 0x10243c7403b818a 0x17b40ab82eb0902)) (q (w 0x12a41c585d50f3a 0x18fc21d846f0b7e 0x31409082a30562 0x64420840ed8046) (w 0x5c2ea83df0a76 0xec1c581250026 0x48407685ed076a 0x90a08bc023072a))) (q (q (w 0xf9437e820b0422 0xb1c1d485d50846 0x4842f6811705d6 0x4c16b82bb06ce) (w 0x8c1c5802d0546 0xec07681250006 0x16cc08385a4822f 0x85c248809500de)) (q (w 0x141c0f284ad086a 0xc5418981e309ca 0x45c13b815705d6 0xc00982d70576) (w 0xb41c582a3024a 0x5c01183970242 0x53200bc03b01da 0x12c427684db03ca)))) (q (q (q (w 0x6540cf84350932 0x5c0bf806908de 0xe5c01683950546 0x16fc01d80ed0046) (w 0xed40794017818a 0x8c090838b0bda 0x18c01980048077 0xea41ea82eb0d2a)) (q (w 0xd9c1ca828704b6 0xd413b81e10046 0xb401d80170546 0x33c072406988da) (w 0x57420883d507ae 0x33407b85a501ea 0x10cc070820f0496 0x132c1ca80690952))) (q (q (w 0x8a401a8277072e 0x4841da80170076 0x1a623682a30046 0x1b841eb837703a1) (w 0xc42f280f50822 0x10d421d841f0246 0x9dc1da85d500d2 0xe2c0a382a3006a)) (q (w 0xec09080170452 0x3142df8023005a 0xc606285be802f 0xae13a80330055) (w 0x1e3c2f6864d0ba9 0xb5c157866d062a 0x11bc1b280030026 0x12ac1a2805b03da)))))) (q (q (q (q (q (w 0x151c31f84350d8e 0x8c1c582a30672 0xc400b8121005a 0xd5401580048007) (w 0xb419c854704b6 0x7841518035002e 0xe5c2f480310006 0xcf41f540038046)) (q (w 0x8e27483f6802f 0xae04683f10505 0xb6175829f0cfd 0xaa018c0910565) (w 0x46c2d940338ede 0x8d435780c08077 0xabc0644069839a 0x1e0c1bf806f8252))) (q (q (w 0xabc094868a8183 0x31604f845508ae 0x98c252806f0411 0x11ec04f80c50a0e) (w 0x85409f81f480df 0x662062c1bb03c2 0x3d41ce40cd872a 0x168c03e859c819f)) (q (w 0x1ad4036407d8b3e 0x15430380050156 0x3860f0811f02da 0x1440fb832d01a1) (w 0x3442b481f481a3 0x2ac052800500a2 0xcfc07082750306 0x3c425b80e900fa)))) (q (q (q (w 0x9ec0628224814b 0x2941e7821f01fe 0xc2c3ac40a583c2 0x7e40c18275023e) (w 0x78405280af07ea 0x31607a85a0814b 0x29605280f50bb5 0x7d4009806b0429)) (q (w 0x3fc0bb805104ea 0x3140d986e10336 0x4e07481e101e2 0x1b8402f833f0021) (w 0x78413d8215035e 0x440f0821e8023 0x168a008c01301d2 0x44028c0f10d36))) (q (q (w 0x142008c013014a 0x1b2028c013014a 0x7412e817d00ae 0xd0c02e81cf04ea) (w 0x47c12c8004803b 0x60c13d827503ea 0x4c0088051003a 0x4607585ad01d2)) (q (w 0xbaa009c0eb0b59 0x1941c783370676 0x3a400980af07ea 0x3f402b817c803b) (w 0x352028c0cb00be 0x39c175405f817e 0x35c02b80050156 0x17c22280d50186))))) (q (q (q (q (w 0x9d402a80d680af 0x9d4028405580ae 0x1461a1816d03ea 0x14402a83cf04ad) (w 0x14600e80e90026 0xbaa02ac3f9002d 0x34c02c80190b5e 0xf3c05580db000a)) (q (w 0x37410e40198d2a 0x7840178019002e 0x37c13d81f48033 0x40c175402f81aa) (w 0xf3c074802f0186 0x334002402f8026 0x15400c802f0156 0x3a4028807d0d2a))) (q (q (w 0x3c400980110342 0x4607a85db003a 0xb82009c3cf0885 0x1084010401988be) (w 0x8608a85b2803b 0x16ca017c2230b65 0x13c2d9405183a6 0x12602485b2809f)) (q (w 0x16ca02ac1190b65 0x4fc2d940578376 0x17e0a285b280b3 0x16ca026c04d0b65) (w 0x1fc2d9406b8286 0x1f60b785b280db 0x16ca03fc1750b65 0x54409340a582e2)))) (q (q (q (w 0x2fe0a881e48157 0xa3a006c45f0019 0x10e2061c2910c1a 0x1d942ef40c58076) (w 0x4431482f48197 0x3462df80bf03c2 0x34e1c482cb0705 0x86413184b109b1)) (q (w 0x17c22e80950436 0x1194085859681ab 0x36e2b1813a81af 0x10940f483ad0ab9) (w 0x184406980050dce 0x2c4152829d0d46 0x18ac38140d386a2 0x70c1e580b681bb))) (q (q (w 0x139205bc28101ba 0x1b5c23984a30c8a 0x36a06fc131048e 0xd44058800301a6) (w 0xbe01784bc81a7 0x1fa06dc03b0459 0xbbc101407f80be 0xba070c1c107d2)) (q (w 0xc2ef402f872e 0x39e00181b881cb 0x812076c03b0875 0xf24175855d0902) (w 0x62079c70107a2 0x66360860b021e 0x3de2df80570441 0x12a40a5827903bd))))))) (q (q (q (q (q (q (w 0x101c06280ed006a 0x3161cf8474806b 0x982030c06105d5 0x2442e540ed867a) (w 0x116038804481fb 0x18a07bc0fd01ed 0xb4425782eb0516 0x2b418c838906ba)) (q (w 0x7e41538625000a 0x1bc42d68035806a 0x177c045803b0562 0x92400c40638996) (w 0x1334038826505de 0x1b741b0800c8033 0x74225808b0aae 0x159a006c42101ea))) (q (q (w 0xa4c2668019016a 0x112c00e830d001a 0x18c2f2842101ea 0x3f42ed800f0996) (w 0x3ca006c25701ee 0x660bc83f309d2 0xd2006c257001a 0x6e401d82b10de2)) (q (w 0x5e407e800d0996 0xee2006c5cb04ae 0x65c03e403581de 0x17c39a40638426) (w 0x1c6006847b0b7e 0x165417780670521 0x3d418f82e50a6e 0x25434140678642)))) (q (q (q (w 0x4a420384f50a0e 0x1c423d87350ae2 0x17c39f400d801a 0x36006825680e3) (w 0x1f61488441051d 0xe1c25582af01bd 0x98c35f40ad8706 0x37e09882090a26)) (q (w 0x37c15784ab0add 0x2b404a83f303fa 0x2b6231838f07e6 0x179206fc2010019) (w 0x3ce12b80ef8ea6 0x63c08984a10a21 0x4a40af815b007a 0x95c2df81e1077a))) (q (q (w 0xacc3b08427011e 0x3ca07bc00d004a 0x176c15980f708c6 0x3ce012800d0122) (w 0x19640b081a90279 0x3bc06f40f78212 0x189a06fc00d08c6 0x1d8404582f3047a)) (q (w 0x3406f80910566 0xdd4079826904ca 0x1dc10340df84ae 0x37c2ed407783ba) (w 0x3be25486c681bf 0x32c09480d10429 0x11ec17585e501de 0x138c25684c508e6))))) (q (q (q (q (w 0x12dc1f984e10b7e 0x98c011800d09d2 0x1792011c25701be 0xfcc271847b015a) (w 0x98c12b800d09d2 0x1e6c011c0df0046 0x34613f85be815b 0xa82056c0ad0bb5)) (q (w 0x8c274829101d2 0x177a011c257015a 0x2b600684650ea6 0x73c36d805d0009) (w 0xd040fc80f908fa 0x16fc2d286f102f2 0x8c0e281bd0996 0x17612b800d0122))) (q (q (w 0x38206fc4630bc9 0x3d40ac84a105e6 0x34018800d0046 0x8e02e85db001e) (w 0x95a006c00d01be 0x64011800d015a 0x292006c5cb04ae 0x18c42ae40198076)) (q (w 0xefa011c38b016e 0x8c3bd81670c2e 0x158c1c084250c4a 0x8c34940318006) (w 0x341a8838b0702 0xe2c29c80308047 0x29c006802306a2 0xb4a011c407001a)))) (q (q (q (w 0xafc16c82d505fa 0x1ca018c29d0716 0xee07c807500c2 0x1d401d832f05d5) (w 0x1201dc0f900a2 0x1a54058856501ba 0xa5a028c38b06a2 0xbaa02ec38f00ca)) (q (w 0x1c9c002406180f2 0x14602885ac80cb 0x15941c6862b0d25 0x17a407e83510726) (w 0x1d619e81e680e7 0x1e608484610065 0x1e2052c0cd02c5 0x17c1f240798106))) (q (q (w 0x32424e8456815b 0x1042058c47b00be 0x12400240b784de 0x1cc2ea4049809a) (w 0x172c32f85e8809b 0x336012804c8193 0x32602680250191 0x32433781730099)) (q (w 0xbc12b404d8bd2 0x1362f4804d00e6 0x1792019c0830065 0x177a064c5e90002) (w 0x324026800300f2 0x1362f482a901ea 0x3d41e080830055 0x1ce03982568057)))))) (q (q (q (q (q (w 0x1d6c2f4842b009a 0x13606680730bd2 0xb7a039c0590429 0x8c2ea40798292) (w 0x2b42df40c98bda 0x6b2056c5e5031a 0x1772066c58b07b6 0x1ea206ec5cf0046)) (q (w 0x13c01d40df83ae 0xffc01882ea8077 0x1b12018c539080a 0x16b434a80a50092) (w 0xe5439c80890b7e 0x179412b80ad0bb6 0x4c2ed404f86ea 0x3c407a83d70b4a))) (q (q (w 0x1ecc01380bb06fe 0x20c34382690f0e 0x16b404f871f011a 0x4e1ba82570112) (w 0x2b6384848503d5 0x17c1f0862b0161 0x3a603a85da8163 0x16b400980b10b7d)) (q (w 0x95c02785ed0112 0x13e13a82f48027 0x179404880310b95 0x179400985d48063) (w 0x98c3b440138062 0x29401b80790b4a 0x16fc2d6802b0bb6 0x12dc39c8089017e)))) (q (q (q (w 0x175412b85e50026 0x177a01bc04d0062 0x192426f81010e22 0x20c128812a80f3) (w 0x1c7c03c868704ca 0xa6a03cc08d013e 0x147403e80f7050a 0x424232808307e2)) (q (w 0x23403c80030bbe 0x179400980f50782 0x13401885d504ae 0x17b404485ad01d2) (w 0x4e0188257006e 0x4d4128824d01bd 0x99406f403183ae 0xa4c14786490312))) (q (q (w 0x75c09a80f50062 0x13423180328063 0x22402885be8067 0xde2e580130062) (w 0xabc001823b05ad 0x1a5432684730092 0x16b418e834b0d3e 0x148c20980b70b7e)) (q (w 0x3d4018808909da 0x172c20684cb096e 0x4c01b85d507be 0xdc2ea802b009a) (w 0x190c2bc402b8122 0x3ec34a8049002e 0x1ce42d685bf079e 0x29c2ea83950112))))) (q (q (q (w 0xa2406b40378bb6 0xc442a882ed0066 0xf5c2bc81090762 0x6c00180170bbe) (w 0x1a4c1e780a501f6 0x39c01b80970b7e 0x172c05383950baa 0x176c0268013087a)) (q (w 0x32a00bc0910056 0x145c2c4813908f2 0x74225830d059a 0xc400185df0842) (w 0x17b400680e701ea 0x1340098017087a 0x22403a85ac8037 0x3400d802b8bb6))) (q (q (w 0x6e02680170bda 0x9cc0ec87a701c9 0x1342f6800d02a6 0x1d840f7815a8063) (w 0x1f4018812d037e 0x20c16683f10a7e 0x39c07a83c1011a 0xcc421e85ed001a)) (w 0x5c06480130036 0x17b4006802b009a 0x9c04d002e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,1876181),(3,2147663877),(4,802221719300356454291347898377),(5,3390080791251400998552736499807782449195302917),(6,17114497145),(7,66527433515093),(8,12281348129),(9,53),(10,136903760986196),(12,8449401510561984184360),(14,544992186538917895),(15,279253416419786774),(16,95118829191208),(17,17114521721),(18,712789),(22,1031444175261040773),(23,136903493345320),(26,53332421566493),(29,119857304707112),(31,91880170278820815613009925),(32,468429889603969029),(33,2751643665),(34,18135547681339952783736836),(36,9799016488),(39,968374537145385126),(41,4095636594410358423596),(42,90718635196456),(43,101717106917416),(44,100617059360808),(45,117112150016204),(46,123709488201878),(47,127005875298344),(48,9224385462233481183389),(49,472950223541218124266982146088),(50,972895730904744068),(51,29319771922438527444680721),(52,77076695566629534834950196),(53,100616522227752),(54,136901613223976),(55,1148544913471365175),(56,9408879910273146044456),(57,7010591510958326538280),(59,3691298835),(61,69825498374173),(63,8523224525002375233576),(66,274853519207667371243443904518),(73,572024229395554336),(78,215419702862970880196360683524),(80,127008962781399),(81,3099287206958534279172),(83,15101255893),(84,999917878961954963),(85,1026915284114505769),(86,140203236384958),(89,122060287959187),(90,468429893160804397),(91,29319919518910766068793372),(92,722988418703555085364703068164),(94,140754199961652),(96,9408879860788679335958),(97,34088551710742),(98,53882311630898),(100,8456708182),(102,119688342164338246664437836),(103,15033663521),(104,17114325046),(105,118761685950647),(106,69822255308792517060386856),(108,549710667369640007405794680873),(109,1031425482018947112),(110,1008875593884500054),(112,1819484489316114470),(113,140203236384913),(115,126458132373609),(118,123709823836320),(129,15101239501),(130,463926289976598566),(131,53329065590801),(134,3984965149814423920645),(136,1148541614937571541),(145,125905155432500),(151,122609976590540),(153,123709890871453),(155,56630687752199),(160,2040033),(163,127008962437172),(172,30239321489415),(179,12013690932),(187,101167016476724),(188,1278037),(189,553994985197125676),(201,136903694671924),(205,101167016550452),(208,136901614297140),(209,747680009971744820),(210,12396648917279309037584),(211,1648378493358686257),(216,4686017986907825692713),(217,101167351906356),(219,1153061708313002129),(228,1153047412648288401),(240,12282388532),(249,846777897297674292),(252,118208037281844),(262,14647106630235101306898),(271,828760199649271860),(277,136351858475049),(282,1148515222295814196),(283,1148555906038071348),(284,57177826205701),(288,224851335888900),(290,123709890928846),(295,33538191892486),(298,1736791),(299,1753300),(301,125909249073204),(303,69826370789398),(310,222109872152620),(315,140200551833772),(326,140201021456486),(330,116556286443604),(340,2039904),(342,8412688191693260423366),(345,1026874047126208553),(346,314466089898005497289764077600),(347,8449622213886458642565),(350,53332421566486),(352,118761216065669),(369,139648446742613),(376,53332622811168),(378,968378385771675814),(380,906210194384828244073138995238),(387,468430991934496847),(390,3837386691975785865248),(402,1013430876934627488),(404,140202431127709),(405,140203035205839),(411,8302034751047588905117),(413,120411020517526),(423,14351972260597132320786),(440,120960574963917),(456,16711950551),(461,69826370822199),(465,14757823148216879308818),(480,47831507533831),(493,1783495277937418316),(497,69825095983126),(500,222105241526313),(532,468429893160771601),(536,69822142816288),(549,468430992873742368),(551,252569087675446006927650267140),(553,122060287959175),(565,13429698115552707969092),(577,127002116546615),(591,69822679752751),(592,27179786246),(594,47833453936695),(601,16711852216),(605,17114800312),(616,69825498636343),(633,216055242866692),(638,468400752277372945),(640,247720521641467910),(641,3350799),(645,3020136465),(647,3252517),(656,19042574141505591390339090),(657,572010484829118496),(658,217707194990636),(659,405368501919383568),(660,222105241501740),(663,17114800343),(665,24741763350557),(666,220458121805900),(670,98531217857769513719308294),(676,130857387704535),(680,6308945939),(681,15052948535398095282194),(682,217709342736460),(684,1824027674583752780),(686,119861197504711),(689,14430150789),(690,118761685926095),(694,1031448024222597253),(697,123709488226487),(701,69825297080375),(705,17114800344),(707,69825498669118),(714,1842018980529963016),(767,572017629976780822),(768,423386197889835030),(769,138003475005653),(780,4161200147),(781,572010485097603104),(783,53332622876701),(787,2250764014361342476316),(789,121510330744989),(791,118761685926023),(793,3099287206958198734852),(796,1126024165952250003),(803,4095636601008770613294),(808,69822679744544),(814,69825498677335),(819,218254266122244),(821,83017289097254),(830,140203706245310),(842,117110270566547),(847,69826371084375),(867,15369781453),(871,8523595835),(876,27179327494),(877,7674638256169058181253),(878,441397847553171511),(879,100615448576132),(880,12282159236),(887,16711868600),(906,53330475032593),(909,69822679760918),(915,118761685901447),(916,15101255815),(923,8302034751047790600349),(935,828762948495523990),(941,17114800341),(946,544996034964398118),(949,1837521980522930254),(952,5839044627),(953,33539064520742),(965,4058752127205888016406),(966,1783478785128718412),(973,6510067760),(976,1004372540053184550),(978,161082346160172),(984,224855966539780),(987,554003234286264358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2751182,get4 s2751182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2751182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x104a00bc00d0b99 0x18200dc3dd060e 0x40c192860300b6 0xae07d83cf072a) (w 0xc088832b0489 0x2bc02e403187f6 0xde1c580d28067 0xdb40fc80650c55)) (q (w 0x362026c01306a2 0x14613581310f42 0x1daa02dc0030b95 0xc7401c84150b2a) (w 0x11cc09484970032 0x8cc1cd87730126 0x62c04584ed0c4e 0x194414781bd093e))) (q (q (w 0x3d4006840d04d6 0x17b4009800300b6 0x662df8003001a 0xe6c0988093034d) (w 0xa3c1f480e10466 0x163c07a826b0ca2 0x18600685ec80bb 0x564250805d0006)) (q (w 0x16fc00c80f500b6 0x14c401f85948033 0xf6c2ac876b0cce 0x189c119857b0126) (w 0xfe009818b0776 0x19c2508531038d 0x62c04d803f082a 0xa3c30c808b093e)))) (q (q (q (w 0x9ac328861b0186 0x3e4034403f81ea 0x642f4405d8026 0x114c393812e8033) (w 0x4c363825b000a 0xb4335833a80cb 0x18bc2b280050246 0xb60098065095e)) (q (w 0x2cc2d683d70c3d 0x4c4135802d03f2 0x14bc03685ed0bca 0x942ea86ef0726) (w 0x16fc009800100b6 0x942ea40018032 0x11c02580048033 0x11e0098176805b))) (q (q (w 0x782025c01302cd 0x4c08940658026 0x1a600981f280cf 0x2f203ac0130365) (w 0x4c0cd40798026 0x20e00981f880fb 0x1482044c013046d 0x4c313408b8026)) (q (w 0x2460098632811b 0xaca04bc0130145 0x4c10f40a38026 0x2c60098234814b) (w 0x68a059c0130171 0x4c0a340b98026 0x2fe0098192817b 0x1b2065c0130341))))) (q (q (q (q (w 0x4c02a406d8026 0x46009801080ab 0x8202bc01300ad 0x4c06d40218026) (w 0x1461c780508027 0x12000c0010bb5 0x20c39480490ada 0x402d8179071e)) (q (w 0xe4402885e88093 0x14405085e480a3 0x14406485e880a3 0x4024839106ea) (w 0xf242ae82c08003 0x1ca40768337000a 0x20c1fa833d071e 0xc12b404981f6))) (q (q (w 0x17a2000c5bf0002 0x5c2e440518552 0x28606e85d88107 0x34e2e9800d0bad) (w 0x4e00080570025 0x1eda065c0cb0ddd 0x11cc02784d50252 0x16941a084970392)) (q (w 0x1943cd8715037a 0x13e00984630002 0x143c059803d0941 0x109c0e083e90a4a) (w 0x19a01ec05b0026 0xa4c0ad818f0f4a 0x99c17a8129007a 0x194213804f04c6)))) (q (q (q (w 0x4402d808f0862 0x13b400984630002 0x1792009c4cb0bb6 0x17a40098001017a) (w 0x4e2f483750192 0x1ca415b80a90009 0xe3c2b980af07ea 0x406580130002)) (q (w 0xad2000c00304ae 0xe1ef8523006a 0x4e2b1838b0099 0x4e009807b0b59) (w 0x62c00f809b049d 0x9ac328828f093e 0x4e00985be803f 0x140c120800b0a69))) (q (q (w 0xd3c2a983a30a5a 0x2e00080f50146 0x107c21085490b8d 0x24c239800b0dba) (w 0x234260839b0af6 0x127c2c3809b0316 0x7c061828f0c32 0x17142dc826b0f36)) (q (w 0x4e00080f50026 0x2c36e84210109 0x1dcc1cd857b0126 0x26c0c5808d0982) (w 0xa3c30c849f0b0e 0x9ac3cd801f0186 0x3d400985bb0ba2 0x2e2ed80010146)))))) (q (q (q (q (q (w 0x28c009c05700e9 0x136000803d815e 0x2a027c055008d 0x173a026c5d5009a) (w 0x2c02685c3006e 0x28c01f85be8017 0xf400585db0002 0xd7c12b85db0002)) (q (w 0x1b4377400b8016 0xf6268800a806f 0xfe02b80590e9d 0xd4001850b0a4d) (w 0x104c01f80a50b5a 0x1b8400d844b05e2 0x39c02785df01ea 0x10f402b806507be))) (q (q (w 0xe1ba82570002 0x15c00180d50bc9 0xf42f483df0b7e 0xbc2df40038016) (w 0xdd412b8003007a 0x41404540038016 0x1a7c0628379088e 0x10841ef834b0b0e)) (q (w 0x2dc10685548037 0xbe07a82f1004a 0x33402980410ccd 0xbc25f869f0036) (w 0x1b3c291865d05e2 0x119421883c10aa2 0x3d41ef85e90bbe 0x2c268800b0002)))) (q (q (q (w 0x1f405540038006 0x2fc26885be8037 0xe001800b072e 0xe00182550015) (w 0x176a005c0010bbd 0xae409940038006 0x3ec39b80ed055a 0xbe000833d071e)) (q (w 0xfa00fc0eb003d 0x13c05286950dbe 0xbc2d6403580ca 0xc00f83f5014e) (w 0xc05385ca803f 0xcc39b8178805f 0xc1c785bf07ea 0x7c001833d005e))) (q (q (w 0x6f403f401f8baa 0x4405d82910072 0x8541318219012a 0xbe032805700be) (w 0x129422384830bc9 0x27c13585ff0412 0x15c00f80338b7e 0x2d436c85288073)) (q (w 0x2c147829304ce 0x112c00e8421049e 0x76005845f0022 0x742d6803504ad) (w 0xdd4019802f0bca 0x762f48039003e 0xa3c015824f0b59 0x9b2019c0110782))))) (q (q (q (q (w 0xac2d685330db2 0x10c41e080030066 0xdd412b801f0022 0x4342794011803e) (w 0x11dc029858908d2 0x6ac25181db0c8e 0xf8c1048309004e 0x129412f86010e36)) (q (w 0x27c0d8826b0c32 0x2c23280110b7e 0x462f4801d003e 0x6e000801b008d) (w 0xe00881410005 0x4600182f90ec9 0x5ea00ec0030191 0xd342d284a70852))) (q (q (w 0x2dc048803b03ba 0x17b41af80c70652 0x27200fc00301ea 0x16b4040824f008a) (w 0x27c07a8007003e 0xc3406180bb04ca 0x108407a82bd0896 0x7e04f845f026e)) (q (w 0x17b400f80310bb5 0x2c00e85bf0006 0x7e2f4800300c2 0x1600280890c71) (w 0x15c02786e10025 0x1ca009c01f00ca 0x7e02b806504fa 0x9dc010806300d1)))) (q (q (q (w 0x1ac10c82150052 0x19402780a5000a 0x17b2002c01f00ae 0xf5c060401f8006) (w 0x16fc2f2809f00de 0x17a400f801d0026 0x179c002800c803b 0xbc0008003084a)) (q (w 0x178a002c01d0026 0x15c00285eb00e2 0xc009801d00ca 0x4e01b8018800b) (w 0x1734002806d0965 0x1403684bb0006 0x6a002c0050026 0x17436d802d0096))) (q (q (w 0x4e058834101f2 0x6e1a0802d00b9 0x7600281c509f9 0xabc09481310519) (w 0x1c048877100ee 0x28c04f80f50782 0x25a003c001000a 0x1408381c50472)) (q (w 0x9e1e085008043 0x1405180f5000e 0x1e2df801f0002 0x1682014c0430009) (w 0x12dc11580290026 0x16f401185cf013e 0x33c0134013800a 0x173c00985ab000a))))))) (q (q (q (q (w 0x7c01180070b7a 0x7c3ad85e8800f 0x1692003c0070027 0x119434a80210036) (w 0x31c07a83c10016 0x7c00080050146 0x119422580108037 0x11ac29e4011800a)) (q (w 0xbb43c682990826 0x11ec33e80ad05d6 0x164409480110bca 0x3442a5854f0b0a) (w 0x2643d880b9041a 0x21c0ff83c1012a 0x2c23280a301ea 0x860008003000a))) (q (q (w 0x119400881550011 0xed40d24009800a 0x19f4175837105da 0x113c23d80e3068a) (w 0x152c06880090bca 0x834120858f0ac2 0x41c04086d90b4a 0x2c04380210176)) (q (w 0xf0400f81ff0b5a 0x1c00d80a301ea 0x4c2ed8001000a 0x1c018801e800f) (w 0x6dc239878a800f 0x4c400e859d0682 0x1e400a85b9013e 0x17142c184e708c2)))) (q (q (q (w 0x20c00b85cd052a 0x140008003000e 0xc05180a0800f 0x1a004c0050002) (w 0x3c004400b86be 0x1c2f585e108ca 0x4600080050006 0x4e00182e3000d)) (q (w 0x34c00980490021 0x17ac2f08465001e 0x400280070006 0x94004400f8016) (w 0x340284009800e 0x3c004800b081a 0x141ba80a28013 0xe442ee40018002))) (q (w 0x600480030002 0x64000852f0011 0xe 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h116 h120 h122 h123 h126 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751182 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1358,(R u79 Z2424 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 (R u10 Z460 10) 12),(R u79 Z1599 79),(R u120 Z2840 120),(R u12 (R u10 Z460 10) 12)⟩,⟨Z883,(R u101 Z1937 101),Z3351,Z883⟩,⟨(R u85 Z1062 85),(R Z2217 u123 123),Z3811,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1424,(R u57 Z2490 57),(R u1 Z92 1)⟩,⟨Z528,(R u100 Z1751 100),(R u57 Z2926 57),Z528⟩,⟨Z927,Z2026,Z3517,Z927⟩,⟨(R u85 Z1111 85),(R u37 Z2284 37),Z3909,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1487 85),Z2606,(R u12 Z155 12)⟩,⟨(R u79 Z647 79),(R u100 Z1800 100),(R u57 Z3118 57),(R u79 Z647 79)⟩,⟨Z969,(R u120 (R u100 Z2056 100) 120),Z3610,Z969⟩,⟨(R u32 Z1193 32),Z2347,Z4114,(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1552 u96 96) u126 126),Z2651,(R u79 Z335 79)⟩,⟨(R u79 Z772 79),(R u37 Z1875 37),(R Z3260 u123 123),(R u79 Z772 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u10 Z2126 10),Z3691,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 Z1265 121),Z2390,Z4147,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2428 79),(R u1 Z39 1)⟩,⟨(R u12 (R u10 Z471 10) 12),(R u32 Z1620 32),(R Z2858 u117 117),(R u12 (R u10 Z471 10) 12)⟩,⟨Z898,(R u37 Z1969 37),Z3427,Z898⟩,⟨(R u21 Z1077 21),(R Z2222 u123 123),Z3820,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1443 u76 76) u96 96),Z2560,(R u65 Z116 65)⟩,⟨Z554,Z1757,(R u121 Z2939 121),Z554⟩,⟨Z936,(R u100 Z2044 100),Z3524,Z936⟩,⟨(R u21 Z1140 21),(R u101 Z2310 101),Z3951,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1496,(R (R Z2615 u59 59) u179 179),(R u100 Z177 100)⟩,⟨(R u10 Z690 10),(R u100 Z1845 100),(R u121 Z3150 121),(R u10 Z690 10)⟩,⟨Z982,(R u57 Z2070 57),Z3635,Z982⟩,⟨Z1214,Z2359,Z4121,Z1214⟩⟩,⟨⟨(R Z375 u136 136),(R u32 Z1558 32),Z2772,(R Z375 u136 136)⟩,⟨Z777,(R u101 Z1895 101),(R u120 Z3298 120),Z777⟩,⟨Z1026,Z2148,Z3697,Z1026⟩,⟨(R u121 Z1277 121),(R Z2408 u15 15),(R (R Z4165 u62 62) u126 126),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1381,(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z62 65)⟩,⟨(R u12 (R u10 Z475 10) 12),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u120 Z2900 120),(R u12 (R u10 Z475 10) 12)⟩,⟨(R Z906 u17 17),(R u101 Z1987 101),Z3495,(R Z906 u17 17)⟩,⟨(R u21 Z1083 21),Z2255,Z3825,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1452 21),(R (R Z2567 u58 58) u178 178),(R u65 Z128 65)⟩,⟨Z558,Z1782,(R u121 Z2943 121),Z558⟩,⟨Z945,(R u100 Z2048 100),Z3550,Z945⟩,⟨(R u85 Z1157 85),(R u101 Z2320 101),Z4024,(R u85 Z1157 85)⟩⟩,⟨⟨Z284,(R u32 Z1511 32),Z2636,Z284⟩,⟨(R Z718 u74 74),(R u100 Z1855 100),Z3231,(R Z718 u74 74)⟩,⟨Z989,(R u121 Z2093 121),Z3661,Z989⟩,⟨(R u120 Z1224 120),Z2370,Z4125,(R u120 Z1224 120)⟩⟩,⟨⟨Z403,Z1571,(R (R Z2804 u117 117) u126 126),Z403⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 Z1907 37),Z3318,(R u32 (R u12 Z794 12) 32)⟩,⟨(R Z1038 u116 116),(R (R Z2168 u74 74) u122 122),Z3745,(R Z1038 u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1391 u123 123),Z2483,(R u65 Z68 65)⟩,⟨(R u12 Z516 12),(R (R Z1734 u33 33) u36 36),(R u120 (R Z2911 u116 116) 120),(R u12 Z516 12)⟩,⟨Z923,(R u101 Z2000 101),Z3501,Z923⟩,⟨(R u85 Z1106 85),(R u100 Z2266 100),Z3872,(R u85 Z1106 85)⟩⟩,⟨⟨Z141,(R Z1470 u157 157),(R (R Z2591 u116 116) u122 122),Z141⟩,⟨(R u12 (R u10 Z576 10) 12),(R u100 Z1796 100),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u12 (R u10 Z576 10) 12)⟩,⟨(R Z957 u17 17),Z2052,Z3598,(R Z957 u17 17)⟩,⟨(R u85 Z1170 85),Z2333,Z4054,(R u85 Z1170 85)⟩⟩,⟨⟨Z291,Z1532,(R (R Z2644 u116 116) u123 123),Z291⟩,⟨(R u79 Z755 79),(R (R u100 Z1868 100) u116 116),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z755 79)⟩,⟨Z1001,(R u121 Z2106 121),Z3668,Z1001⟩,⟨(R u57 Z1242 57),Z2383,Z4138,(R u57 Z1242 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R u79 Z1595 79),(R (R Z2830 u53 53) u56 56),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u79 Z805 79),(R u37 Z1913 37),Z3323,(R u79 Z805 79)⟩,⟨(R u21 Z1044 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3752,(R u21 Z1044 21)⟩,⟨(R (R Z1338 u74 74) u122 122),(R u79 Z2417 79),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2425,(R u65 Z19 65)⟩,⟨(R u12 (R u10 Z462 10) 12),(R Z1601 u96 96),(R u120 Z2841 120),(R u12 (R u10 Z462 10) 12)⟩,⟨Z894,(R u37 Z1959 37),Z3390,Z894⟩,⟨(R u85 Z1066 85),(R Z2219 u123 123),Z3816,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1429,(R u121 Z2516 121),(R u1 Z102 1)⟩,⟨(R Z538 u15 15),(R u100 Z1752 100),(R u57 Z2927 57),(R Z538 u15 15)⟩,⟨Z929,(R (R Z2034 u36 36) u56 56),Z3519,Z929⟩,⟨(R u21 Z1130 21),(R u37 Z2287 37),Z3915,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1488 85),Z2607,(R u12 Z158 12)⟩,⟨(R u79 Z648 79),(R u100 Z1801 100),(R (R Z3129 u53 53) u62 62),(R u79 Z648 79)⟩,⟨Z970,(R u120 Z2057 120),Z3613,Z970⟩,⟨(R u32 Z1196 32),(R Z2353 u62 62),Z4115,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z346 79),Z1553,Z2656,(R u79 Z346 79)⟩,⟨(R u79 Z773 79),(R u37 Z1879 37),(R Z3262 u123 123),(R u79 Z773 79)⟩,⟨Z1016,(R u10 Z2135 10),Z3692,Z1016⟩,⟨(R u121 Z1268 121),Z2394,Z4151,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z1369,Z2429,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u12 (R u10 Z472 10) 12),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u120 Z2887 120),(R u12 (R u10 Z472 10) 12)⟩,⟨Z899,(R u37 Z1970 37),Z3449,Z899⟩,⟨(R u21 Z1078 21),(R u100 Z2251 100),Z3821,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1445 u76 76) u96 96),(R (R Z2562 u58 58) u178 178),(R u65 Z117 65)⟩,⟨(R u79 Z555 79),Z1758,(R u121 Z2940 121),(R u79 Z555 79)⟩,⟨Z941,(R u120 Z2045 120),Z3525,Z941⟩,⟨(R u21 Z1142 21),(R u101 Z2311 101),Z3952,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1500,(R (R Z2616 u59 59) u179 179),(R u100 Z180 100)⟩,⟨Z705,(R u100 Z1846 100),Z3211,Z705⟩,⟨(R Z983 u81 81),(R u57 Z2076 57),Z3641,(R Z983 u81 81)⟩,⟨(R u120 Z1215 120),Z2362,(R (R Z4122 u62 62) u126 126),(R u120 Z1215 120)⟩⟩,⟨⟨Z400,(R u32 Z1560 32),(R (R (R Z2777 u53 53) u56 56) u62 62),Z400⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z3307 120),(R u32 (R u12 Z789 12) 32)⟩,⟨Z1027,(R Z2164 u122 122),Z3703,Z1027⟩,⟨(R u121 Z1280 121),Z2409,Z4166,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1384,(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z64 65)⟩,⟨(R u10 Z484 10),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 (R Z2906 u116 116) 120),(R u10 Z484 10)⟩,⟨(R Z908 u17 17),(R u101 Z1995 101),Z3496,(R Z908 u17 17)⟩,⟨(R u21 Z1085 21),(R u100 Z2257 100),Z3854,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1456 21),Z2574,(R u65 Z129 65)⟩,⟨(R Z562 u76 76),Z1785,(R u121 Z2944 121),(R Z562 u76 76)⟩,⟨Z946,(R u120 (R u100 Z2049 100) 120),Z3555,Z946⟩,⟨(R u85 Z1166 85),Z2325,(R (R Z4032 u62 62) u126 126),(R u85 Z1166 85)⟩⟩,⟨⟨Z286,(R u32 Z1512 32),Z2639,Z286⟩,⟨(R Z719 u74 74),(R u100 Z1857 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z719 u74 74)⟩,⟨Z990,(R u121 Z2096 121),Z3663,Z990⟩,⟨(R u120 Z1227 120),Z2373,Z4130,(R u120 Z1227 120)⟩⟩,⟨⟨Z404,(R Z1579 u15 15),Z2806,Z404⟩,⟨(R u12 Z795 12),(R u37 Z1908 37),Z3319,(R u12 Z795 12)⟩,⟨(R Z1039 u116 116),(R (R Z2169 u74 74) u122 122),Z3746,(R Z1039 u116 116)⟩,⟨Z1325,Z2414,Z1325,Z1325⟩⟩⟩,⟨⟨⟨Z88,(R Z1392 u123 123),Z2485,Z88⟩,⟨(R u12 Z520 12),(R (R Z1735 u33 33) u36 36),(R u57 Z2923 57),(R u12 Z520 12)⟩,⟨Z924,Z2009,Z3503,Z924⟩,⟨(R u85 Z1107 85),Z2276,Z3896,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1475 85),(R (R Z2593 u116 116) u122 122),(R u12 Z146 12)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z1797 100),(R (R (R Z3100 u116 116) u122 122) u123 123),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R Z959 u17 17),(R u120 Z2053 120),Z3602,(R Z959 u17 17)⟩,⟨(R u85 Z1171 85),Z2340,Z4055,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1543,(R (R Z2645 u116 116) u123 123),(R (R Z326 u5 5) u15 15)⟩,⟨(R u79 Z761 79),(R (R u100 Z1869 100) u116 116),Z3246,(R u79 Z761 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2109 121),Z3670,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1248 57),Z2385,(R (R Z4139 u62 62) u126 126),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z447 65),(R u79 Z1596 79),(R u120 Z2837 120),(R u65 Z447 65)⟩,⟨(R u79 Z807 79),(R u101 Z1932 101),Z3325,(R u79 Z807 79)⟩,⟨(R u21 Z1046 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3756,(R u21 Z1046 21)⟩,⟨(R (R Z1339 u74 74) u122 122),(R u79 Z2418 79),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2426 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 (R u10 Z463 10) 12),(R u32 Z1608 32),Z2849,(R u12 (R u10 Z463 10) 12)⟩,⟨Z896,(R u37 Z1960 37),Z3413,Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2220 u123 123),Z3817,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z103 1),Z1435,(R (R (R Z2537 u81 81) u97 97) u117 117),(R u1 Z103 1)⟩,⟨(R u79 Z550 79),(R u100 Z1753 100),(R u57 Z2928 57),(R u79 Z550 79)⟩,⟨(R Z930 u81 81),(R u100 Z2042 100),Z3521,(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),(R u37 Z2290 37),(R (R Z3916 u62 62) u126 126),(R u21 Z1131 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1490 85),Z2610,(R Z164 u36 36)⟩,⟨Z651,Z1811,(R u121 Z3143 121),Z651⟩,⟨Z971,Z2064,Z3632,Z971⟩,⟨(R u32 Z1199 32),(R Z2354 u62 62),Z4116,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1554 32),Z2662,(R Z349 u69 69)⟩,⟨(R u79 Z774 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3263 u123 123),(R u79 Z774 79)⟩,⟨Z1017,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3694,Z1017⟩,⟨(R u121 Z1271 121),Z2399,(R (R Z4152 u62 62) u126 126),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1372,Z2435,(R u10 (R u1 Z43 1) 10)⟩,⟨(R u12 (R u10 Z473 10) 12),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u120 Z2893 120),(R u12 (R u10 Z473 10) 12)⟩,⟨Z902,(R u37 Z1972 37),Z3488,Z902⟩,⟨(R u21 Z1080 21),Z2252,Z3823,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1446 u76 76) u96 96),(R (R Z2563 u58 58) u178 178),(R u65 Z118 65)⟩,⟨(R u79 Z556 79),(R Z1763 u97 97),(R u121 Z2941 121),(R u79 Z556 79)⟩,⟨Z943,Z2046,Z3545,Z943⟩,⟨(R u21 Z1144 21),(R u101 Z2316 101),(R (R Z3959 u62 62) u126 126),(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 Z1501 32),(R (R Z2618 u59 59) u179 179),(R u100 Z183 100)⟩,⟨Z707,(R u100 Z1848 100),Z3225,Z707⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),Z3649,(R Z985 u81 81)⟩,⟨(R u120 Z1218 120),Z2366,Z4123,(R u120 Z1218 120)⟩⟩,⟨⟨Z401,(R u32 Z1562 32),(R u120 Z2791 120),Z401⟩,⟨(R u12 Z790 12),Z1905,(R (R Z3313 u96 96) u126 126),(R u12 Z790 12)⟩,⟨Z1029,(R (R Z2166 u74 74) u122 122),Z3706,Z1029⟩,⟨Z1288,Z2411,(R (R Z4167 u62 62) u126 126),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1389 u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u65 Z65 65)⟩,⟨Z512,Z1712,(R u120 (R Z2908 u116 116) 120),Z512⟩,⟨Z920,(R u101 Z1996 101),Z3498,Z920⟩,⟨(R u85 Z1103 85),(R u100 Z2260 100),Z3866,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),(R (R Z2588 u116 116) u122 122),(R u65 Z130 65)⟩,⟨(R u12 (R u10 Z566 10) 12),(R (R Z1787 u33 33) u36 36),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u12 (R u10 Z566 10) 12)⟩,⟨Z954,(R u100 Z2050 100),Z3557,Z954⟩,⟨(R u85 Z1167 85),Z2329,Z4033,(R u85 Z1167 85)⟩⟩,⟨⟨Z287,(R u32 Z1514 32),(R (R Z2641 u116 116) u123 123),Z287⟩,⟨(R Z720 u74 74),(R (R u100 Z1865 100) u116 116),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z720 u74 74)⟩,⟨Z992,(R u121 Z2100 121),Z3665,Z992⟩,⟨Z1235,(R Z2379 u126 126),(R (R Z4131 u62 62) u126 126),Z1235⟩⟩,⟨⟨Z405,(R u79 Z1591 79),Z2823,Z405⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1910 37),Z3321,(R u32 (R u12 Z796 12) 32)⟩,⟨(R Z1040 u116 116),Z2170,Z3747,(R Z1040 u116 116)⟩,⟨(R Z1336 u122 122),(R u79 Z2415 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1393 u123 123),Z2486,(R u1 Z90 1)⟩,⟨(R u12 Z521 12),(R u100 Z1749 100),(R u57 Z2924 57),(R u12 Z521 12)⟩,⟨Z925,Z2011,Z3505,Z925⟩,⟨(R u85 Z1108 85),(R u37 Z2278 37),Z3907,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1481 85),Z2594,(R u12 Z149 12)⟩,⟨(R (R Z640 u5 5) u15 15),(R u100 Z1798 100),(R (R (R Z3102 u116 116) u122 122) u123 123),(R (R Z640 u5 5) u15 15)⟩,⟨(R Z962 u17 17),(R u120 (R u100 Z2054 100) 120),Z3603,(R Z962 u17 17)⟩,⟨Z1182,Z2342,Z4056,Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1549 u96 96) u126 126),(R Z2646 u123 123),(R u79 Z331 79)⟩,⟨(R u79 Z770 79),(R (R u100 Z1870 100) u116 116),(R Z3258 u123 123),(R u79 Z770 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2112 u97 97),Z3689,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),Z2387,Z4140,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z450 65),Z1597,(R u120 Z2838 120),(R u65 Z450 65)⟩,⟨(R u79 Z812 79),(R u101 Z1933 101),Z3327,(R u79 Z812 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3757,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1340 u74 74) u122 122),Z2420,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2427 79),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u12 (R u10 Z470 10) 12),(R u32 Z1614 32),Z2850,(R u12 (R u10 Z470 10) 12)⟩,⟨Z897,(R u37 Z1961 37),Z3417,Z897⟩,⟨Z1076,(R Z2221 u123 123),Z3818,Z1076⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1441 u76 76) u96 96),Z2541,(R u1 Z104 1)⟩,⟨(R u79 Z551 79),(R u100 Z1754 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z551 79)⟩,⟨(R Z932 u81 81),(R u120 (R u100 Z2043 100) 120),Z3522,(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),(R u101 Z2304 101),Z3917,(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1493 85),Z2613,(R u100 Z174 100)⟩,⟨Z671,(R Z1817 u97 97),(R u121 Z3144 121),Z671⟩,⟨Z980,(R u57 Z2067 57),Z3633,Z980⟩,⟨(R Z1205 u56 56),Z2356,Z4117,(R Z1205 u56 56)⟩⟩,⟨⟨Z372,(R u32 Z1557 32),Z2753,Z372⟩,⟨(R u79 Z775 79),(R u101 Z1889 101),(R u120 Z3295 120),(R u79 Z775 79)⟩,⟨Z1023,Z2144,Z3696,Z1023⟩,⟨(R u121 Z1274 121),(R Z2406 u15 15),Z4153,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1375,(R (R (R Z2456 u44 44) u64 64) u176 176),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u12 (R u10 Z474 10) 12),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u120 Z2899 120),(R u12 (R u10 Z474 10) 12)⟩,⟨(R Z904 u17 17),(R u101 Z1986 101),Z3491,(R Z904 u17 17)⟩,⟨(R u21 Z1081 21),(R u100 Z2254 100),Z3824,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1449 21),(R (R Z2565 u58 58) u178 178),(R u65 Z126 65)⟩,⟨(R u79 Z557 79),Z1765,(R u121 Z2942 121),(R u79 Z557 79)⟩,⟨Z944,(R u120 Z2047 120),Z3546,Z944⟩,⟨(R u85 Z1156 85),(R u101 Z2317 101),Z3960,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1503 32),(R (R Z2619 u59 59) u179 179),(R u100 Z186 100)⟩,⟨Z713,(R u100 Z1853 100),Z3227,Z713⟩,⟨(R Z988 u81 81),(R Z2086 u33 33),Z3651,(R Z988 u81 81)⟩,⟨(R u120 Z1221 120),Z2368,Z4124,(R u120 Z1221 120)⟩⟩,⟨⟨Z402,Z1566,(R u120 Z2792 120),Z402⟩,⟨(R u32 Z793 32),(R u37 Z1906 37),Z3317,(R u32 Z793 32)⟩,⟨Z1036,(R (R Z2167 u74 74) u122 122),Z3742,Z1036⟩,⟨(R u10 Z1305 10),(R u79 Z2412 79),(R u10 Z1305 10),(R u10 Z1305 10)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1390 u123 123),Z2482,(R u65 Z67 65)⟩,⟨(R u12 Z515 12),Z1729,(R u120 (R Z2910 u116 116) 120),(R u12 Z515 12)⟩,⟨Z922,(R u101 Z1998 101),Z3500,Z922⟩,⟨(R u85 Z1104 85),(R u100 Z2263 100),Z3868,(R u85 Z1104 85)⟩⟩,⟨⟨Z139,(R u21 Z1462 21),(R (R Z2589 u116 116) u122 122),Z139⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R Z1788 u33 33) u36 36),Z3052,(R u12 (R u10 Z567 10) 12)⟩,⟨Z956,(R u120 Z2051 120),Z3560,Z956⟩,⟨(R u85 Z1168 85),Z2330,(R (R Z4048 u62 62) u126 126),(R u85 Z1168 85)⟩⟩,⟨⟨Z288,(R Z1525 u62 62),(R (R Z2642 u116 116) u123 123),Z288⟩,⟨(R Z723 u74 74),(R (R u100 Z1867 100) u116 116),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z723 u74 74)⟩,⟨Z995,(R u121 Z2102 121),Z3666,Z995⟩,⟨(R u57 Z1239 57),Z2382,Z4132,(R u57 Z1239 57)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1592,(R (R Z2829 u53 53) u56 56),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u32 Z797 32),(R u37 Z1911 37),Z3322,(R u32 Z797 32)⟩,⟨(R Z1041 u116 116),Z2188,Z3750,(R Z1041 u116 116)⟩,⟨(R (R Z1337 u74 74) u122 122),Z2416,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1422,Z2488,(R u1 Z91 1)⟩,⟨(R u12 Z522 12),(R u100 Z1750 100),(R u57 Z2925 57),(R u12 Z522 12)⟩,⟨Z926,Z2020,Z3506,Z926⟩,⟨(R u85 Z1109 85),(R u37 Z2281 37),Z3908,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1482 85),Z2604,(R u12 Z152 12)⟩,⟨(R u79 Z645 79),(R u100 Z1799 100),(R u57 Z3117 57),(R u79 Z645 79)⟩,⟨Z967,(R u100 Z2055 100),Z3608,Z967⟩,⟨(R u32 Z1187 32),Z2344,(R (R Z4063 u62 62) u126 126),(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1550 u96 96) u126 126),Z2649,(R u79 Z334 79)⟩,⟨(R u79 Z771 79),(R u37 Z1873 37),(R Z3259 u123 123),(R u79 Z771 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2117,Z3690,(R (R Z1014 u28 28) u148 148)⟩,⟨(R Z1256 u17 17),Z2388,(R (R Z4146 u62 62) u126 126),(R Z1256 u17 17)⟩⟩,⟨⟨(R Z455 u74 74),(R u79 Z1598 79),(R u120 Z2839 120),(R Z455 u74 74)⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 Z1936 101),Z3328,(R (R Z829 u76 76) u96 96)⟩,⟨(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3810,(R u85 Z1060 85)⟩,⟨Z1341,(R u79 Z2421 79),Z1341,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
