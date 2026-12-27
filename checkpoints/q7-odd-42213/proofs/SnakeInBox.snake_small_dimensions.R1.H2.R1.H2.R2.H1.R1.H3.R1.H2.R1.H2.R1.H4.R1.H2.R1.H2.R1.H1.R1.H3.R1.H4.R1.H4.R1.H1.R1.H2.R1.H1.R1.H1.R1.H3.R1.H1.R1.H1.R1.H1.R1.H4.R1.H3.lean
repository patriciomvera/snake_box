import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2690492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 483375) (lf 6241787981) (lf 1049465172316979368)) (node (node (lf 110512261111941) (lf 131954281152576) (lf 110512261111941) (lf 110512261111941)) (lf 97318390276241) (lf 132505178579145) (lf 9445818464107209818288)) (node (lf 47832446984211) (lf 483379) (lf 123709622395033) (lf 141304157569216)) (node (lf 106113677861009) (lf 117111478853765) (lf 53332622934096) (lf 3326271))) (node (node (node (lf 13221568645) (lf 1376296) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 8707854109071898083468) (lf 132507057823949)) (node (node (lf 11745239183) (lf 125358687682646) (lf 11745239183) (lf 11745239183)) (lf 11289668611578937106450) (lf 5839151123) (lf 2056371)) (node (lf 14429642899) (lf 11658630518499585720364) (lf 14967070931) (lf 3326217)) (node (lf 95119098552453) (lf 56630687948871) (lf 15504023779) (lf 3260747))) (node (node (node (lf 10134560903) (lf 116559507521576) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 14966972615) (lf 7449927759)) (node (lf 7674638247921714299016) (lf 12685058197) (lf 121510599237843) (lf 16980598971)) (node (lf 7969714099905612644488) (lf 532527) (lf 12839492372788973043788) (lf 3178789)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 1062977070778040516) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 138550545711156) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605713) (lf 62128917192781) (lf 62129789829200)) (node (lf 117108257235091) (lf 12282405017) (lf 423386199232135190) (lf 141304224653501)) (node (lf 122056126677134) (lf 1613893) (lf 6376087639) (lf 3326251)) (node (lf 22542605918217) (lf 8560262142083443769540) (lf 9076870068535266394310) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 7315628109) (lf 68727060930661)) (node (node (lf 6198790635083801870468) (lf 123158724870216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030833297) (lf 132506252353737) (lf 1007699)) (node (lf 10256777044238889312262) (lf 16845873339) (lf 1008925627771322520) (lf 3187075)) (node (lf 1351717) (lf 125907840311429) (lf 123709890961569) (lf 3227973))) (node (node (node (lf 11074183301) (lf 1638472) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 7449747535) (lf 132507057627309)) (node (node (lf 13892706439) (lf 125359358771296) (lf 13892706439) (lf 13892706439)) (lf 12550856883) (lf 14698586323) (lf 1126035161941164210)) (node (lf 14429905047) (lf 139101174472891) (lf 16846119067) (lf 3162391)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 59930162520101) (lf 3211601))) (node (node (node (lf 13355835527) (lf 126455112319016) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 14966972559) (lf 132507192058063)) (node (lf 1204243) (lf 1499191) (lf 990910679573217428) (lf 68727732019293)) (node (lf 14698373275) (lf 1581121) (lf 123709890928845) (lf 3326245)) (node (lf 100617059377319) (lf 40136939708425) (lf 1062977070777794724) (lf 3228003))) (node (node (node (lf 40134926082057) (lf 117659958689846) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 62127843385361) (lf 62129655382064)) (node (lf 117110136316053) (lf 12953493673) (lf 9076770979996205891734) (lf 1153060609606779068)) (node (lf 53330676293657) (lf 55531042054213) (lf 15101321435) (lf 3227955)) (node (lf 22542538801160) (lf 8560262142083443769480) (lf 9076870068535266164902) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 15906513101) (lf 68727060930605)) (node (node (lf 1207006484530044932) (lf 138551887888456) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 132504104607889) (lf 8855446076609906966728) (lf 679987)) (node (lf 118207768879251) (lf 1548349) (lf 8255152219) (lf 3260675)) (node (lf 29139809902597) (lf 1026932878649892996) (lf 8302034753247350751392) (lf 3162439))) (node (node (node (lf 1105927) (lf 1867876) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 7449862223) (lf 1080994217999302828)) (node (node (lf 26940249612297) (lf 126459138850916) (lf 26940249612297) (lf 26940249612297)) (lf 1482805) (lf 14698569875) (lf 135805122822326)) (node (lf 2147688470) (lf 139101174472877) (lf 68725987057755) (lf 3326231)) (node (lf 1026915284316102788) (lf 127008023060679) (lf 59380406698020) (lf 3277139))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 53331750412361) (lf 131957436235982)) (node (lf 10134659219) (lf 3691307031) (lf 1761367) (lf 68727664902204)) (node (lf 10805764239) (lf 35738221944865) (lf 1008927827197329612) (lf 3260711)) (node (lf 127005875364007) (lf 40136872591368) (lf 61029808136231) (lf 3195245))) (node (node (node (lf 110510650499207) (lf 131953610063926) (lf 110510650499207) (lf 110510650499207)) (lf 91882494649641645491191824) (lf 101553901350691461298487312) (lf 132507191877809)) (node (lf 954862087049461892) (lf 105565331554472) (lf 119311441764553) (lf 1007711)) (node (lf 1297089473536073752) (lf 55531042021381) (lf 14967070935) (lf 3244349)) (node (lf 11879653543) (lf 745551) (lf 128108608659625) (lf 98965710602256)))) (node (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 4094009357) (lf 13758931085) (lf 13429734148748914294828)) (node (node (lf 1216014783430647814) (lf 126458065109076) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3557187603) (lf 5839167571) (lf 2023635)) (node (lf 100615582834823) (lf 35738221977645) (lf 14967087323) (lf 3350935)) (node (lf 55528894341157) (lf 56630151028807) (lf 9445746396616225063072) (lf 3342663))) (node (node (node (lf 2617434119) (lf 98967321215016) (lf 2617434119) (lf 2617434119)) (lf 385063) (lf 14027448519) (lf 62129856897103)) (node (node (lf 2951695233922430500872) (lf 138553901154406) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3557179428) (lf 50583239802948) (lf 8389615675)) (node (lf 10268893333) (lf 4362559543) (lf 68725987057741) (lf 3211553)) (node (lf 56628003282983) (lf 118211393151111) (lf 130307766132933) (lf 3277149))) (node (node (node (lf 13745036271621) (lf 123157382692916) (lf 13745036271621) (lf 13745036271621)) (lf 62125695688721) (lf 62127843434513) (lf 62129856946257)) (node (lf 10403111059) (lf 12282290327) (lf 51682885648454) (lf 141304224768189)) (node (lf 999887088542466190) (lf 17248559293) (lf 6510338139) (lf 3195179)) (node (lf 1035923583082487942) (lf 119310502125765) (lf 60480052314150) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 117660629778496) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783057) (lf 132506252353743) (lf 132507057660081)) (node (lf 47830433718291) (lf 1531963) (lf 119311441666201) (lf 141304224686273)) (node (lf 15100813465) (lf 117111747322053) (lf 53332690051153) (lf 3162431)) (node (lf 11342749833) (lf 1794255) (lf 132506789388489) (lf 116557896908816))))) (node (node (node (node (node (lf 155653) (lf 131951059927056) (lf 155653) (lf 155653)) (lf 163831125229612) (lf 7315529805) (lf 1080992019110232232)) (node (node (lf 110511187435657) (lf 138551351017536) (lf 110511187435657) (lf 110511187435657)) (lf 132503030833321) (lf 114912724066449) (lf 9445818464106941382832)) (node (lf 47832446984199) (lf 483355) (lf 1008925627905638552) (lf 141304157438144)) (node (lf 123705863905425) (lf 125907571875973) (lf 53332622934048) (lf 3350935))) (node (node (node (lf 10000375941) (lf 1474612) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 1695823) (lf 132507057823917)) (node (node (lf 13892722831) (lf 126458199326806) (lf 13892722831) (lf 13892722831)) (lf 12282405043) (lf 6107586579) (lf 1859795)) (node (lf 118209782145171) (lf 11658900736126696767532) (lf 16846151899) (lf 3178765)) (node (lf 125905692598437) (lf 56630687883271) (lf 15436906723) (lf 3293515))) (node (node (node (lf 11208302727) (lf 117659019165736) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 16040714439) (lf 7449927727)) (node (lf 7674638256168252850316) (lf 12148056213) (lf 121510330785941) (lf 16846119099)) (node (lf 155037179789339) (lf 483383) (lf 123709890978005) (lf 3195173)) (node (lf 10846928735012546469894) (lf 1035945575865442438) (lf 1062977070778040484) (lf 3342687))) (node (node (node (lf 22541666230281) (lf 105565330604086) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 53331750395921) (lf 62129789829168)) (node (lf 117110136283283) (lf 12953510057) (lf 9076798002144061571270) (lf 139104127525053)) (node (lf 1318945) (lf 46734412161093) (lf 6376054863) (lf 3178801)) (node (lf 26940786663433) (lf 7969930299079227113608) (lf 9076870068535266394278) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 12483674284) (lf 6241755149) (lf 62129722662989)) (node (node (lf 7379454317793297612932) (lf 125357748158536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751733905) (lf 123709085524113) (lf 1007667)) (node (lf 10256777044238822162438) (lf 12550824091) (lf 1794139) (lf 3195139)) (node (lf 29140078370853) (lf 125908377182341) (lf 141302345474209) (lf 3260741))) (node (node (node (lf 13221666949) (lf 1736788) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 6375989319) (lf 139104127590605)) (node (node (lf 113811198697607) (lf 126458870415456) (lf 113811198697607) (lf 113811198697607)) (lf 12282388627) (lf 14295916691) (lf 16577781975)) (node (lf 118209782145159) (lf 139100906021045) (lf 9224371956933029675162) (lf 3211543)) (node (lf 125905692565637) (lf 118211393167559) (lf 55531981545509) (lf 3260753))) (node (node (node (lf 13355901063) (lf 131952670539816) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 16040714383) (lf 132507192058031)) (node (lf 3422740499) (lf 3691405351) (lf 972894631594852500) (lf 68727731888189)) (node (lf 119859250946194) (lf 4362575921) (lf 139103322218709) (lf 3162407)) (node (lf 100616656707719) (lf 44535120453641) (lf 1892455) (lf 3309923))) (node (node (node (lf 79791760533807327459983364) (lf 123157516910646) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446929) (lf 62128917192721) (lf 141303419363565)) (node (lf 117110136283269) (lf 12953493657) (lf 9076798002144061472918) (lf 1139548160517701820)) (node (lf 53330676293649) (lf 46734143692805) (lf 123710025162959) (lf 3309875)) (node (lf 26391030841352) (lf 8560262142083443753096) (lf 9076870067985174806694) (lf 83572547584016)))) (node (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 14027432077) (lf 62129722466349)) (node (node (lf 94567664820356) (lf 117661971955796) (lf 94567664820356) (lf 94567664820356)) (lf 1466419) (lf 8855378520966094717072) (lf 67076786634802)) (node (lf 10268893319) (lf 35738222026805) (lf 6241869851) (lf 3293443)) (node (lf 55528894308389) (lf 1026937276964839556) (lf 9445746397716005191840) (lf 3211591))) (node (node (node (lf 1543577607) (lf 1884262) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 6375989263) (lf 1135039063399170220)) (node (node (lf 44532435656713) (lf 131956697071716) (lf 44532435656713) (lf 44532435656713)) (lf 33538661834789) (lf 981902380739747986) (lf 2056315)) (node (lf 1677901832) (lf 139100905971885) (lf 68725718605909) (lf 3293467)) (node (lf 1368103) (lf 118210990497927) (lf 55531914428452) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 109963242962996) (lf 22541666164743) (lf 22541666164743)) (lf 26941189333009) (lf 62127843434569) (lf 131957436039342)) (node (lf 10403094675) (lf 30239925518358) (lf 52232641470535) (lf 68727664771132)) (node (lf 10403111055) (lf 35738154827808) (lf 1135030266232520908) (lf 3309863)) (node (lf 127005338427527) (lf 43985364631560) (lf 60480052543558) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 138550679928886) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783081) (lf 123709085573321) (lf 132507057856721)) (node (lf 954862087250813060) (lf 100067639099544) (lf 119311441764505) (lf 909407)) (node (lf 1297089473536073744) (lf 11953868503918762827780) (lf 14967038159) (lf 3277117)) (node (lf 11342766217) (lf 181425459019852) (lf 132506789404873) (lf 100065222246416)))) (node (node (node (node (lf 9463472261) (lf 126454038577176) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 15906611405) (lf 13429788193594314162220)) (node (node (lf 9731956871) (lf 131955623329876) (lf 9731956871) (lf 9731956871)) (lf 3959873587) (lf 6107603027) (lf 2023603)) (node (lf 118207768879239) (lf 68723839311925) (lf 14832853203) (lf 3178761)) (node (lf 55528894275589) (lf 56630687899719) (lf 1859683) (lf 3162443))) (node (node (node (lf 4764917767) (lf 100066832859176) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 14966989007) (lf 62129856897071)) (node (node (lf 2951695242168969052172) (lf 138554572243056) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4026966052) (lf 6174711890) (lf 1007707)) (node (lf 10805780629) (lf 532539) (lf 68725718556749) (lf 3244321)) (node (lf 30239321546759) (lf 127007486173319) (lf 130307766132901) (lf 3293533))) (node (node (node (lf 40133315338245) (lf 125356405981236) (lf 40133315338245) (lf 40133315338245)) (lf 35737416605737) (lf 53331750395977) (lf 62129856946225)) (node (lf 12013723795) (lf 1107986125593821334) (lf 51682885648406) (lf 139105067180253)) (node (lf 122056529363094) (lf 106115557105825) (lf 53332690001999) (lf 3244331)) (node (lf 1035927981531652230) (lf 119311039013063) (lf 131407277777063) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 123158187999296) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 123709085573265) (lf 9445818464107210014928)) (node (lf 30238247673863) (lf 499771) (lf 123709622493385) (lf 141304224555201)) (node (lf 12953329809) (lf 125907840344261) (lf 53332690051105) (lf 3211583)) (node (lf 8560081976655523119240) (lf 14631420108) (lf 132506789388457) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 1433773) (lf 6241755205) (lf 1080992018976014504)) (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 132506252353741) (lf 9445818463007429755056)) (node (lf 10256632912558071889926) (lf 1007675) (lf 977398781112287384) (lf 141303352131776)) (node (lf 123708011454617) (lf 125908377247941) (lf 53332622835744) (lf 3178821))) (node (node (node (lf 11074117765) (lf 1490998) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 5436465223) (lf 139104396091597)) (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (lf 12550840499) (lf 12470404365078758055954) (lf 1859763)) (node (lf 12282159239) (lf 11658900734477227950124) (lf 14967070875) (lf 3244301)) (node (lf 125906229469349) (lf 12027664488512367419398) (lf 1876069) (lf 3342667))) (node (node (node (lf 13355786375) (lf 123156577386536) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 13893165199) (lf 7449731119)) (node (lf 7674638256168252850312) (lf 103915996881045) (lf 121510330671253) (lf 138555311210682)) (node (lf 12550627475) (lf 450607) (lf 139103322218715) (lf 3227941)) (node (lf 10847144907794660253702) (lf 1646665) (lf 1044961022799544484) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 109963377180726) (lf 40133852274697) (lf 40133852274697)) (lf 35737416572945) (lf 62128917192777) (lf 508967238280806448)) (node (lf 99516071190661) (lf 12953510041) (lf 8191327264458147414166) (lf 1153060609606910172)) (node (lf 35736342700049) (lf 55530505183301) (lf 12913153249393756520526) (lf 3211569)) (node (lf 26940786647049) (lf 8560226109437932765320) (lf 8781695141208057757862) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14027432133) (lf 62129722662957)) (node (node (lf 7379454317793767399558) (lf 126457259802696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 132504104607913) (lf 132505178546321) (lf 811091)) (node (lf 10268893331) (lf 16845856923) (lf 6376104027) (lf 3227907)) (node (lf 24741763391493) (lf 1026937276964864197) (lf 123709622460577) (lf 3293509))) (node (node (node (lf 13221798021) (lf 1753174) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 7449731143) (lf 139104127590573)) (node (node (lf 13892968591) (lf 131956428636256) (lf 13892968591) (lf 13892968591)) (lf 12550824083) (lf 14698602707) (lf 16577781943)) (node (lf 1253401) (lf 106115557138605) (lf 1810525) (lf 3277079)) (node (lf 125906229436549) (lf 127007486189767) (lf 59930162274341) (lf 3293521))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 1071953480082833550) (lf 8781650092566125265038) (lf 132507191861423)) (node (lf 5570224147) (lf 3691405335) (lf 990909030104334484) (lf 68726792364093)) (node (lf 10805797015) (lf 4362575905) (lf 139103322218701) (lf 3211559)) (node (lf 127005875314855) (lf 44535120437257) (lf 61029808365639) (lf 3342691))) (node (node (node (lf 79791760605864921497911300) (lf 125356540198966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91880723694654925561987088) (lf 101553310987325458780586000) (lf 132507192107217)) (node (lf 810731505810817156) (lf 12148088985) (lf 9076798001593970114710) (lf 1153060608667254972)) (node (lf 1297071879269580816) (lf 55530236715013) (lf 15101321431) (lf 3326259)) (node (lf 26391030824968) (lf 647245) (lf 132506789404901) (lf 1179664)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 14832738501) (lf 68726792429645)) (node (node (lf 112161729937549) (lf 123159530176596) (lf 112161729937549) (lf 112161729937549)) (lf 3691421747) (lf 8855446076609906966672) (lf 2056439)) (node (lf 12282175639) (lf 68723839311931) (lf 6376087635) (lf 3318163)) (node (lf 55528088969221) (lf 1630279) (lf 9445746397716005126304) (lf 3227975))) (node (node (node (lf 2617319431) (lf 1966192) (lf 2617319431) (lf 2617319431)) (lf 401455) (lf 7449731087) (lf 1957999)) (node (node (lf 44533509529617) (lf 138553766936676) (lf 44533509529617) (lf 44533509529617)) (lf 32988906012708) (lf 1744981) (lf 1024123)) (node (lf 17593863946248) (lf 864795044787683500) (lf 53332555767885) (lf 3326235)) (node (lf 30239724216359) (lf 127007083520135) (lf 59380406452260) (lf 3195229))) (node (node (node (lf 40133852209159) (lf 116560312827956) (lf 40133852209159) (lf 40133852209159)) (lf 62125695688745) (lf 62128917192783) (lf 131407076245678)) (node (lf 12013707411) (lf 12282388647) (lf 47834326425623) (lf 68726725247036)) (node (lf 14966513807) (lf 12953559217) (lf 1826911) (lf 3326247)) (node (lf 127005875298439) (lf 43985364615176) (lf 60480052543526) (lf 3260781))) (node (node (node (lf 110511187370119) (lf 109964048269376) (lf 110511187370119) (lf 110511187370119)) (lf 97318524493969) (lf 132505178595529) (lf 132507057856689)) (node (lf 1237015) (lf 105565331456152) (lf 123709622509769) (lf 8188182622)) (node (lf 10805780625) (lf 11953940561512800755716) (lf 1008928926708973774) (lf 3309885)) (node (lf 15637749927) (lf 1695949) (lf 132506789404841) (lf 105562780467216)))) (node (node (node (node (lf 10000343173) (lf 131951596797976) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 14832738445) (lf 13429788191944442740780)) (node (node (lf 96216999387271) (lf 138552693194836) (lf 96216999387271) (lf 96216999387271)) (lf 3691405331) (lf 5704933395) (lf 2056419)) (node (lf 118209782161559) (lf 68723839311917) (lf 16846135515) (lf 3227913)) (node (lf 10773348923201055662084) (lf 47833655336967) (lf 6913040483) (lf 3195211))) (node (node (node (lf 4765048839) (lf 105564391079976) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 16040730831) (lf 7584211023)) (node (lf 6493974569610265067656) (lf 12148170901) (lf 5704925252) (lf 1007675)) (node (lf 10268876937) (lf 4362526767) (lf 12839366271999406669900) (lf 3293473)) (node (lf 56628540153895) (lf 127008023044231) (lf 128108474179749) (lf 3342685))) (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 62127843418185) (lf 62129856716849)) (node (lf 14161240211) (lf 12953510069) (lf 47834259308566) (lf 139105067180221)) (node (lf 122056529363086) (lf 17248559281) (lf 6510338135) (lf 3260715)) (node (lf 1384489) (lf 128107132035271) (lf 128108608413863) (lf 3244399))) (node (node (node (lf 110510650499205) (lf 125357211287616) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 132505178595473) (lf 9445818464107210014896)) (node (lf 47830433718279) (lf 4094124083) (lf 123709622493337) (lf 141303419248833)) (node (lf 15100813457) (lf 112713432342661) (lf 53332689952801) (lf 3277119)) (node (lf 385069) (lf 1679437) (lf 128108474212521) (lf 123154966773776))))) (node (node (node (node (node (lf 141838207991812) (lf 1245208) (lf 141838207991812) (lf 141838207991812)) (lf 1532077) (lf 7315497029) (lf 1941613)) (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607917) (lf 123709085556881) (lf 1007715)) (node (lf 10256777027746147745798) (lf 12685107355) (lf 1008925627905540248) (lf 3162371)) (node (lf 123708011454609) (lf 117111747289221) (lf 53332488618016) (lf 3195205))) (node (node (node (lf 13221601413) (lf 1572928) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 6376005711) (lf 139104396091565)) (node (node (lf 11745222791) (lf 138552827412566) (lf 11745222791) (lf 11745222791)) (lf 12148170899) (lf 14430150867) (lf 1728691)) (node (lf 14429642887) (lf 106115557187765) (lf 14698569883) (lf 3211535)) (node (lf 125905424130181) (lf 12027736546106405347334) (lf 59930162520133) (lf 3178833))) (node (node (node (lf 11208351879) (lf 125355600674856) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 16040845519) (lf 13503521126143398363182)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 990910679573217476) (lf 2072701)) (node (lf 14698111123) (lf 1432179869768663086) (lf 139103053766869) (lf 3309861)) (node (lf 10847144912193109417990) (lf 44535120453701) (lf 1062975421309026468) (lf 3195235))) (node (node (node (lf 40134926016521) (lf 116560447045686) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446953) (lf 53331750363153) (lf 62129789599792)) (node (lf 117108257235077) (lf 12282306713) (lf 9076798002144061571222) (lf 1153060609606910140)) (node (lf 53328528744465) (lf 42336097181701) (lf 123710025195735) (lf 3326257)) (node (lf 26391030841380) (lf 8560262138234951729288) (lf 9076843046387410583718) (lf 3187075)))) (node (node (node (node (lf 9798992004) (lf 105563317338136) (lf 9798992004) (lf 9798992004)) (lf 3288703013) (lf 14832771277) (lf 68727060930637)) (node (node (lf 7379454317793767399556) (lf 131954818023496) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 132503030800529) (lf 132506252353681) (lf 811059)) (node (lf 100615582834835) (lf 1126003273486450842) (lf 6241869907) (lf 3252619)) (node (lf 55528357437477) (lf 954875284611965060) (lf 9445746397716005191888) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 1835104) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 5302181903) (lf 130307497500845)) (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 837769598330101906) (lf 14430134419) (lf 16577650871)) (node (lf 18143619768329) (lf 139101174472885) (lf 53332555817045) (lf 3293463)) (node (lf 810742502202318980) (lf 113812943986823) (lf 59380406698052) (lf 3227987))) (node (node (node (lf 7305658333200028598407) (lf 100067638165556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 1712209) (lf 131407143362735)) (node (lf 369322658980085779) (lf 30239992635415) (lf 990910679573102740) (lf 68727664902236)) (node (lf 10805797007) (lf 4362477601) (lf 139103053717709) (lf 3227943)) (node (lf 100617059360903) (lf 43985364631620) (lf 56631493189671) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 91882494649641645491191848) (lf 101553901283135817486237712) (lf 132507192107185)) (node (lf 954862087250813074) (lf 12953395353) (lf 123709622509781) (lf 1007727)) (node (lf 1297089471455625232) (lf 55531042086981) (lf 15101321423) (lf 3178813)) (node (lf 11342766245) (lf 745549) (lf 128108608659657) (lf 92368640737296)))) (node (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 15906480325) (lf 68726792429613)) (node (node (lf 112161729912964) (lf 125358553464916) (lf 112161729912964) (lf 112161729912964)) (lf 3959857203) (lf 1728595) (lf 2023651)) (node (lf 14429659287) (lf 68723570860085) (lf 4501428942933745877018) (lf 3326211)) (node (lf 29140078338053) (lf 47834058006599) (lf 9445746397715736690848) (lf 3293511))) (node (node (node (lf 4764803079) (lf 2064508) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 4058707078566841466894) (lf 7584211047)) (node (node (lf 2951623176328392572936) (lf 131956831289446) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4026966066) (lf 51132995625029) (lf 8389615707)) (node (lf 2147688456) (lf 1135012671898730668) (lf 68725987057749) (lf 3178785)) (node (lf 25841275035655) (lf 127008023109831) (lf 130307497681093) (lf 3244381))) (node (node (node (lf 40134925950983) (lf 117659824472116) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446959) (lf 53331750412305) (lf 1974385)) (node (lf 14161191059) (lf 12282388631) (lf 52232641372183) (lf 141304224768221)) (node (lf 87971266216078) (lf 12953559201) (lf 53332690034775) (lf 3162411)) (node (lf 819750800968704134) (lf 114912455614661) (lf 56631426072614) (lf 3309933))) (node (node (node (lf 110512261111943) (lf 116561118134336) (lf 110512261111943) (lf 110512261111943)) (lf 132503030849705) (lf 114912858284177) (lf 141303419347153)) (node (lf 30238247673875) (lf 105565197238424) (lf 123709622509721) (lf 141304224686305)) (node (lf 12953329817) (lf 11953940565911115702276) (lf 1843297) (lf 3326269)) (node (lf 97318121808009) (lf 1794253) (lf 128108608430249) (lf 109960827043856)))) (node (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 15906480269) (lf 139104396091621)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 3959840787) (lf 6107619411) (lf 2056403)) (node (lf 12282159251) (lf 68723570810925) (lf 14832853147) (lf 3293449)) (node (lf 10773348927599370608644) (lf 56629748359175) (lf 194620404039779) (lf 3244363))) (node (node (node (lf 9597689991) (lf 109962437656616) (lf 9597689991) (lf 9597689991)) (lf 909359) (lf 14027448463) (lf 7584210991)) (node (lf 7674566190327676371080) (lf 12685058213) (lf 6174711876) (lf 16980599003)) (node (lf 14563877013) (lf 532535) (lf 12839492374438441861196) (lf 3326241)) (node (lf 56627600613383) (lf 963883583378350214) (lf 130307497435301) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 131953475846196) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672361) (lf 44535388905489) (lf 62129722499121)) (node (lf 7748434236364146507923) (lf 12282405033) (lf 51682885550102) (lf 141304224653533)) (node (lf 122056529330318) (lf 1153027620096835744) (lf 6510338127) (lf 3309867)) (node (lf 26940786663461) (lf 119311039013001) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 126456722931776) (lf 110511187370117) (lf 110511187370117)) (lf 106114751766697) (lf 123709085556937) (lf 8892402629997261095088)) (node (lf 47832447000599) (lf 8254890043) (lf 119311307448473) (lf 141304157569248)) (node (lf 15101075617) (lf 125908377215173) (lf 53332555735073) (lf 3309887)) (node (lf 483373) (lf 5436448837) (lf 132506789159081) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136245ec39b09b1 0x136a45fc3a10ab6 0x1a2425c48c18932 0xa5415b48c38d9e) (w 0x231e1cd84de918b 0x2326029805d000d 0x1c3c3ad83450405 0x178a465c0070e1a)) (q (w 0x4c2466c69b0d4a 0x27c06048cf81fe 0xe4204fc3fb012e 0x131c264861f0056) (w 0x234625486bf0dca 0x15bc469c56907f5 0x235e34884da91ab 0x2366372869f0991))) (q (q (w 0x1b4a46dc4990975 0x44c00748dd8d6a 0x13aa086c10d11bf 0xeac272c4e50d32) (w 0xe0426544eb8ad6 0x238e34f88e181d6 0x239615582a90295 0x220a3a8c7df0ea1)) (q (w 0x20f2473c8af02fe 0x174a474c2ed05d6 0x13fc42a48eb8b3a 0x3a426448ed90a6) (w 0x23c63f4879c91df 0x5023eac7df0fa9 0x13fc44a48f382f2 0x13f444248f59112)))) (q (q (q (w 0x227a47ac8f50a02 0x221a47bc88909f2 0x23de47b84f70a02 0x21f247cc68d0b65) (w 0x23ee41e88750bfa 0x218a47ec5fd0b81 0x20ea47fc83d05ce 0x23fe47f82e505de)) (q (w 0x203440482e3101d 0xec42f348ff91fe 0x240e1d884e89203 0xae2482c6b50de9) (w 0x15b42734907852a 0x242e34486f49213 0xde4263490d89b2 0x24461d984e4921f))) (q (q (w 0x244e43284ff10cd 0x245641180e91055 0x82a083c72b020d 0xbbc410427f84fe) (w 0x241a48cc827122f 0xde4267491b8026 0x247e2448598923b 0x1cba490c61f0dd9)) (q (w 0x1a8437347158e2a 0x214417788388e5f 0x1f043d148e991d2 0x248e10183f30ebe) (w 0x10be21784351219 0x1ba2486c3b3001d 0x1c643b04925865e 0x241c41247618406))))) (q (q (q (q (w 0x24a625384c8924f 0x16ca495c4990979 0x1b04105492d8d1e 0x24c61738824925f) (w 0x10341f449339042 0x1c64398493587ce 0x214249bc1050e63 0x1bb249cc859030a)) (q (w 0x15b4272493b8c0e 0x24fe30f867a927b 0x163a4a0c6bf0a55 0x1a4425e49438a9a) (w 0x1d7e3af8202928b 0xfea4a3c4430ca9 0x18dc2e94949882a 0x1a124a6c59d1297))) (q (q (w 0x3a4a7c6270506 0x502087c119021e 0x58c1a949518106 0x9ac1a94953849e) (w 0x1aa436b84c892ab 0x255e1bf85c48daf 0xada4acc6c30d51 0x23c43ed495b8d22)) (q (w 0xd044aec64707e6 0x25861b083ce92bf 0x1c324b1c0670fd5 0x1c3ad89658fca) (w 0x1714114863292cf 0xccc10549698b82 0x25943cf496b8656 0xad24b2c3f3000e)))) (q (q (q (w 0x1f943cf496d852a 0x25c634385b092df 0x17024b9c55d09b1 0x1c6438b49758c56) (w 0x37e15380de8e2f 0x12e438cc68d0b5d 0x25e615486a892ef 0x1b3a4bdc19303cd)) (q (w 0x1a3425e497d8d6a 0x26060c985b292ff 0x260e43e836910e9 0x21c24c2c31106bd) (w 0x161a4c3c86d0c12 0x7c40eb498988ca 0xc6c1a9498b8482 0x263e07f84de931b))) (q (q (w 0x16124c8c6110da1 0x1a2425d499388d6 0x1c3c3868006932b 0xae434884ba932f) (w 0x266e120835e9333 0x4d24cec44f0d05 0x12b44ac499f80c6 0x268603483d092b3)) (q (w 0x268e429836910b5 0x1f8a4d2c31b0da5 0x3d409849a78ec2 0x21b41b488649353) (w 0x26b620386ce9357 0x26be41080691051 0x1a44d8c46507a5 0x259e4b382029367)))))) (q (q (q (q (q (w 0xc6c4dac68b056d 0x1d6c10149a5934a 0x12ec34486ce8eb7 0x26e634385ae936f) (w 0xfca4ddc163026d 0xc9c105479f8f3e 0x26f61b483ce864f 0x1fba4dfc9450571)) (q (w 0x23224e0c06900ca 0x170a386c70f0e1a 0x5a4413470f8c5a 0x1c2438380069193) (w 0x1c2607a84de8e0f 0xc3a4e1c0fb0269 0xcec4d349c58552 0x271e37a823f0c8e))) (q (q (w 0x17124e4c29505a5 0x182436749cb8716 0x1a40c981e8939b 0x27462ae8842939f) (w 0x274e25582ab0d51 0x275643181cd1079 0x2fa4ebc2671069 0x104c24849d980f2)) (q (w 0x139a209c0c5017a 0xc2c3544491894e 0xc7c368430b861a 0x23c43df430d8c22) (w 0x91c05747bf87e6 0x276e132835291e3 0x1bd2193c32d064d 0x15b42c8432d8c7e)))) (q (q (q (w 0x277e21c859093bb 0x132a4f0c6070b85 0x1a3c2d849e3894e 0x1a40f549e58572) (w 0x137434685d293cf 0x27ae23483d293d3 0x1bd24f6c0a10189 0x15ac27149ef8c6e)) (q (w 0x12b42b384e293e3 0x48c25784e893e7 0x18c3fb49f58d5e 0x16742ea49f780d2) (w 0x1e1e3f4878693f3 0x110c32949fb8f52 0x1904321892293fb 0x280634685d693ff))) (q (q (w 0x27e2501c5a10bc5 0x1a1c2e94a058c6e 0x282623f8598940f 0xb142e34a0b8a9a) (w 0x283e2b68596941b 0x284623c856b0b2d 0x17aa509c6090da1 0x11a41ea4a15872a)) (q (w 0x93250cc067142f 0xe6c2eb4a1b8142 0x280426e4a1d8b3a 0x288631a86f4943f) (w 0x1242511c52d11b9 0x280426c4a2589de 0x187c3734a278736 0x226c31b88989453))))) (q (q (q (q (w 0x22941cd888e9457 0x28be1cd84dc945b 0x132a518c0450bcd 0x18dc4824a3381d2) (w 0x28de1b083d4946b 0x166251cc4a71465 0x1c5c0034a3b8822 0x28f62b384e48e2f)) (q (w 0x16842f686ab0bcd 0x290603383d4947f 0x1762521c4690cd1 0x26c0624a458736) (w 0x29261da83e8948f 0x1aa2525c6370cc5 0x16742eb4a4d8612 0x181c35986ea949f))) (q (q (w 0x1fac134881c94a3 0x1136051844c94a7 0x226a52ac37f0361 0xfa252bc7f904d2) (w 0x1fda52cc4890be6 0x1ffa52dc88f04d2 0x1faa52ec8b304d2 0x152c2644a5f88d2)) (q (w 0x18841bd85c094c3 0xcc4194820a94c7 0x299e2d085e094cb 0x1e2252cc3b514b1) (w 0xdd44b7c3f312de 0x29ae34e85c694d3 0xda445a4a6d8dca 0x89c0d84a6f9122)))) (q (q (q (w 0x11c4784a71804a 0x13ae27a84ea91e3 0x10ba51cc4f31471 0x1c4c003442f8ac6) (w 0x1c2e38580068e27 0x80a003c711000d 0x1d6410147118eae 0x80e3ae82028eaf)) (q (w 0xa823acc7690541 0x1db4150475d8ed6 0x1da63cd83f28543 0xfca3b5c79d07e5) (w 0x1e8c1f9476d8f42 0xfce3d283f28f37 0x12923cec7af0949 0x1f242cf44a58f62))) (q (q (w 0x1e8e3e6859e8f43 0x167a3d2c7c70b3d 0x1f142cf47af8f96 0x1de63f387788b3f) (w 0x1d2a394c7e70e51 0x1f9c3c8474b8fce 0x1c463f387108f23 0x167a3b4c7e70ed1)) (q (w 0x1fa43a1459f8fce 0x1ec63f487b48e87 0x1c2a3dac7e90fa1 0x1fa43ab470b8fd2) (w 0x1dae3f4876a8eaf 0x1c723d2c7e90f49 0x1f943a2471d8fca 0x1d3e3f2874e8e8b))))))) (q (q (q (q (q (q (w 0x1e523c4c7e50f11 0x1f943ac47958fca 0x1e763f2879c8eb3 0x1e2a3d0c7e50f41) (w 0x1f7c3d5478b8fbe 0x1e3ef80068f57 0x1db2101c7df0405 0x1f0438f476d8fbe)) (q (w 0x1cce3e087328e3f 0x1e3239ec7c10e79 0x1f043cb478d8f82 0x1eb63e087ac8f2f) (w 0x1c4a3ddc7c10f75 0x1f043cd47138f82 0x1e063c187808f37 0x1cd23a4c7830e91))) (q (q (w 0x1e0c3aa47358f06 0x1c863c187208eab 0x1cfa3bbc7830eed 0x1e0c3b3473f8f06) (w 0xa863c182a08ecf 0x27a3c1c3f711a1 0x1a3c15c409f8012 0x1f160c989e48f83)) (q (w 0x133c2558381001d 0x20da3e3c54b0992 0xa5c4b347c98636 0xadc0c887cb8532) (w 0xdfc1f547cd8576 0x179a3e8c4890bf2 0x1f960e687df8d5a 0x1f9e318822d0dd1)))) (q (q (q (w 0x132426784170d3e 0x3a3f4c54b11b2 0x248a468c0e101ce 0x16c42d98213080e) (w 0x214c1cd885c93cb 0x12841ce899694e7 0x217253ac4db09be 0x1b9253bc85f0c6e)) (q (w 0x11e42c747e78fce 0x23bc255800e94f3 0x131c20b87e694f7 0x9a403181ec94fb) (w 0x2a060c982b494ff 0x2a02541c3610999 0x2622542ca130d16 0x1a1c367498982d2))) (q (q (w 0x126c4b24a878b62 0x11941ea4a89893a 0x2a3623085869517 0xada547c2290c61) (w 0x88c4974a91928a 0x1b4a497c6ed0dd2 0x6fc4b34a93936a 0x18d43314a958372)) (q (w 0x1c443b78324952f 0xa1413c820a9533 0x7b402880c69537 0x29c60ee818914e2) (w 0x175254ec0f7132d 0x2a7e2ce8637037a 0x1812550c6530bd5 0x1d7a551c5eb0762))))) (q (q (q (q (w 0xb441a181e7031e 0x11841f94aa5868a 0x1c4c5524aa788aa 0x4c402e805301ee) (w 0x1bbc3494aa5826e 0x7ac16881328ddf 0x2aae38b8aa69553 0x143c289829d019d)) (q (w 0x4bc2c083f30e26 0x1d843af805d00a6 0x144e1a18aa90de6 0x2a9c556c6bb0de9) (w 0x2ac62be865d155f 0x1e6c559c60b0cc1 0x16042af85590de6 0xd0c3b0875f1562))) (q (q (w 0x2a9c2ac8aac9563 0x2acc1f94ab58cba 0x16142af85590de6 0x2ade1a18761156a) (w 0x2ae6003872d0215 0x1ba255dc0f712c9 0x2a8c2f14abd8d66 0x6cc0ef85b10b36)) (q (w 0x195c31a865b03ba 0x199c37985849547 0x2b061338352957f 0x11542308a890975) (w 0x18f42894ac38afe 0x199c306860b0a27 0x1740298ac30cd2 0x2b0a562c3451552)))) (q (q (q (w 0x20c2561c05d00a6 0xb744128ac5958a 0x2b2654d87f2958f 0x1ffa565caa51061) (w 0x2b1c5654acd82f6 0x2b3e01c8ab8958f 0x2b1c568c2dd1049 0x1f5c30e4ac79056)) (q (w 0x101c25f4ad38f36 0x2b5e24d84ba95ab 0x1c5a56cc0f70261 0x2b6409b805d00a6) (w 0x14d42af83f295b7 0x2b7655385870b0a 0x169c3494adf95b6 0x2b8e0b189a895c3))) (q (q (w 0x160a572c52f0971 0x79a573c52f0ab2 0x2bae2d58ae9838e 0x198c19686930c6e) (w 0x1bb437486070d66 0x32c296857906ea 0x265c09884bb097a 0x1e2402e80531512)) (q (w 0x2b743cf8755026e 0x2b9c230845508ca 0x14b449d4abf957e 0x1a4a56ec5870cd2) (w 0x106c3184aed8b56 0x2a2425e4aef8dce 0x182c2d6863d15e3 0x14c56186690cce)))))) (q (q (q (q (q (w 0x2b0e0f381eb0026 0x2b0c579c1b305b5 0x218c35782a30252 0x5a443c887d158a) (w 0x2b6c5738aa69587 0x1c145618add157e 0x2b1c41586570aee 0x2b0e02881ec957f)) (q (w 0x2a32562c6c10dd1 0x26c0074ac78a6a 0x314063802715eb 0x2aa415e80510996) (w 0x1fb44148a9b09e2 0x59c0b182a5054e 0x31e232844f094e 0x49c57bc121001d))) (q (q (w 0xf8c274838115f3 0x129c35485a30762 0x2a7c4194afb89e2 0x2aa40288afb0d56) (w 0x2bee232844f1052 0x2bd60718af50189 0xd7c55486d700a2 0x20a454d84f111c6)) (q (w 0x1a5434e86c10fda 0x59c0b180c715f6 0x31e232844f094e 0x1834305823f0a25) (w 0x20c406386690cce 0x31e41688c915a2 0x144e2738127001d 0x25a36bc69b054e)))) (q (q (q (w 0xdcc2da44198832 0x16c40ca837291c7 0x2b2c5684afb8b5e 0x1502565cabf018e) (w 0x1fca57ec7690f66 0x209a57fc17b05ba 0x28144194b01867e 0x13a416d83b10366)) (q (w 0x1abc151812909e2 0x129c41288311052 0x1c1456e84651602 0x2afc06386570aee) (w 0x86c54c40c79596 0x31e063882c940b 0x243a55fc3af07c5 0x16b43344acb8a9e))) (q (q (w 0x11941ea81ed15bb 0xd4c4134b0380d2 0x31c19788c90622 0x2c162bf8ab0818f) (w 0x1984528ca510de9 0x15ec1f9863d160f 0x1d8429685350a5e 0x2c2658283431562)) (q (w 0x2c22585c3b11065 0x1c5a584c25f04aa 0xda41ea4b0d8376 0x6ec1694b0f80d2) (w 0x2c2658488309623 0x1982523c071148d 0x1af41a34b138c0e 0x232258bc781162b))))) (q (q (q (q (w 0x31c5848b1995a2 0xcbc4644b099056 0x2b444134b099612 0x2b7a58ec2671637) (w 0x31c58e8adf95ce 0x209a584cb091056 0x97c5584b1d865e 0x3ec54e4b1f84aa)) (q (w 0x654590c2d3153b 0x16bc2da8aa30d1e 0x1aac30584050cc2 0x2c8416681329647) (w 0x238a590c1e9032a 0x2c84034805d03ca 0x1e24355865b1546 0x238c556854091c7))) (q (q (w 0x1d6c38887b31646 0x20cc58f857b0686 0xb744128a9f160a 0x1b1c4648831105a) (w 0x12d4063825f04aa 0x1a409a48e39612 0x13c44d988749547 0x129c27684e7072a)) (q (w 0x1bd41828760955b 0xc162c2865d156a 0xc142aa81291559 0x1abc133825f04aa) (w 0x2ab60348136860b 0x2ada582cb0b1051 0x2432585c25f04aa 0x132427180e301d6)))) (q (q (q (w 0x2ab4585888b09e2 0x15542c3852d094e 0x7942da490d8b0a 0x131c1b08b0b826e) (w 0x18dc458888d09e2 0x1aac37586070cc2 0x14b448684a70d2a 0x1d82486caad0b0e)) (q (w 0x2ad655a8b1f8686 0x243612f8255121a 0x4c400780f51221 0x2c8e26480e301d6) (w 0x218a592c90d15a1 0x2c9e1338305860a 0x16142aa89a909cd 0x24345934b29894e))) (q (q (w 0x18dc330490d964a 0x31c486882c964b 0x21fa471c8e31612 0x2ad454f8b290d56) (w 0x13c4133825f04aa 0x23245938aad10ea 0x238c197887d10f2 0x31e06382671612)) (q (w 0x25f2471c1271221 0x21cc4c3890d8a6e 0x58c1af491190ce 0x195c37f824f130f) (w 0xb744884b098aee 0x2adc44b49118cae 0x954584891115be 0x1ad45094ab784be)))))))) (q (q (q (q (q (q (q (w 0x2ca644e8897164f 0x20dc41885371561 0xc44594891115be 0x244612f8255156e) (w 0x21f443b86091219 0x244613389111106 0x1c44558c76f0641 0x1b5436782ff156f)) (q (w 0xbfc3b08aa695bf 0x1b5436785870d6e 0x182429b8a869653 0x77c590875a950f) (w 0x1a1c35c85b103ca 0x244606389109643 0x1adc17f87691561 0x1b54367845508c2))) (q (q (w 0x2a1c304818f0cd2 0x80c3be42ff8a6e 0x20dc17f88309563 0x1612595c3490562) (w 0x2a9c1f986670862 0x24440638b2a965b 0x1adc4b78afa9657 0xbec190496f8d0e)) (q (w 0x6cc0f3818f165f 0x226435583b10bd6 0x1e1457d859b0b3a 0x14c455387690eee) (w 0x18d44b78a130d9e 0x198c442845508c2 0x225c3048b030cd2 0xac41a48b2b113a)))) (q (q (q (w 0x21f257dc911018e 0x2ca217fc16905fe 0x18240c78663047e 0xbfc4188537150e) (w 0x2cb217fc2b1106e 0x8fc3b08b290a62 0x198c18a831d08c2 0x18240b483530cd2)) (q (w 0xbfc44e889710ee 0xbfe063891115f6 0x2c8450983111611 0x95412f86091632) (w 0xc12488c8c9106e 0xc16488826715a2 0x25bc3af82fb1425 0x161433084310f36))) (q (q (w 0x2ca42988539096a 0x2a1e12a825f0c12 0x2a1c12f82551569 0x20dc4888aad060a) (w 0xc1617f80c71062 0x7b42da805d06e5 0x8fc17d87609223 0x1da43c28911031e)) (q (w 0x1b3c298857f165a 0x1154230896f1426 0x182458186690cc6 0xa6e14d869292df) (w 0x1b4a543c57309c9 0x1c4c3a34ab58d72 0x20dc4b7883095f7 0x31c17f84b5060a))))) (q (q (q (q (w 0x14642a940c7905a 0x18ec0dc85d485ff 0x1be4197835e860b 0x25be0b188351192) (w 0x2b5c3b44b03849e 0x100c213861b0f9e 0x20da56bc5870b06 0x84c56b8b039606)) (q (w 0xb1c15182f49613 0x4d401c81e89643 0x2b6c5684b2980a6 0x2b6e2138ae707e6) (w 0x11bc595c76b0f51 0x2cb41328826965b 0x160c2138adb15ce 0xf14127896f0b0e))) (q (q (w 0x31c584897706de 0x1ed43b24adb906e 0x100c584c2710c36 0x25dc11a8b318426) (w 0x5a44148369161e 0x1f3c30d4b3382ce 0x84c2018b358ed2 0x2b5e1098ad6966f)) (q (w 0x25dc59cc3691051 0x31c56d8b3315ae 0x2b6e37c835e95af 0x1bd2599c2131669) (w 0x2794343859d0c8e 0x1f6c13881ff041e 0x1d8a59dc76b0eca 0x2cfe1388b3d8e22)))) (q (q (q (w 0x21c2581c0c71605 0xd0c59f4b4195b6 0x16d45a2c20f1687 0x2cc45a3cb2d07fe) (w 0x93c5a08b49846a 0x2d2457f4b4b8692 0xcbc1a482dd1696 0x1aac1d884e29693)) (q (w 0x2d36109861a9697 0x4da5a7c3ab07f5 0x13c42734b5180c6 0x74450d4b53894e) (w 0x79409b4a1b8c96 0xffc2018b0a96ab 0x15645a883c5165a 0x78c1694b0b884e))) (q (q (w 0x17409b4b57826a 0x161c0638b0a96b3 0x2d02585cb030b06 0x2cb257fc32f15fe) (w 0x2d062ac8427155a 0x109c5a0845b1691 0x160c2c38b510ab2 0x1afc1db83fa9693)) (q (w 0x166c2ce86a9111a 0x1abc15185af09da 0x129c09483fd07fe 0x22145968865166e) (w 0x109c2aa80c7155a 0xcfc43a4b5b8ab2 0x21d25adcb5b155a 0x1d6a5aec26508ce)))))) (q (q (q (q (q (w 0x2d6a5afc3010eb2 0x31c5858b4916ba 0x2c0c2c3858315ae 0x109c5a88b469617) (w 0x116c5a04b478ab2 0x21cc11a8b4708ce 0x156459b834905ba 0x2ab44484b37884e)) (q (w 0x21cc357812916a6 0x155459b8883067e 0x48c0074b37913a 0x2c2c59b4b418256) (w 0x2b5c58185870b06 0x1d9c1f94ad7818e 0x8d4108861504e2 0x23742ac855f0d9e))) (q (q (w 0x5a40b38b038d6a 0x2c0c18a89229617 0x109c46e8211046a 0x1b3c30a85590b0e) (w 0x1a4a581cb510d6a 0x31c5814b378b3a 0x185c10886d49607 0x18541b78976968f)) (q (w 0x2d6e18a8ab49693 0x18541ff89b90d9d 0x27ee4fd846e96bb 0x2b5c0638b0b1605) (w 0x8d417d8b3e9607 0x160c0b4816711ba 0x31c56b8b471606 0x2c0e01d85d695af)))) (q (q (q (w 0x8de11b823313f1 0x2a22585c59d0b61 0x2d1e25d84bf06de 0x10ac5b0c4310ba5) (w 0x4dc034837296c7 0x20da5b2c7170f1e 0xe45814b67865e 0x1a3c59885b09607)) (q (w 0x4d45ab823503ca 0x2dae1ff837296d3 0x7a25b6c59d0b5d 0xb1a5b7c1c700d2) (w 0x11ba5b8c88312d6 0x16d21f7c3f107de 0xd1a5b9c4050812 0x1d9c11a827103fe))) (q (q (w 0x2dcc3b683f30efa 0x157c286857b16aa 0x2c223b3c57b16a2 0x4a416d4b098426) (w 0x2daa5bbc6af16eb 0x14bc3c3875516de 0x191c59d87db0fc6 0x1a1c5ac86f50852)) (q (w 0x2ca458585b10b6a 0x100411a8b3116aa 0x1d9c58c8b510b0a 0x1c2a3b3c0c715ae) (w 0x1d943c3c0fb01ee 0x7940ca8271026a 0x2aec5ab4b3b841e 0x2ccc2d8868f16b2))))) (q (q (q (q (w 0x24255dcb2916e6 0x1c8c04c80b70816 0x3dc38587070e4e 0x65459d813501f6) (w 0x157c55d820f03ca 0x2662bd85790a1a 0x1d943c381e50265 0x2de107819504e2)) (q (w 0x102e16981e30265 0x4bc393c2d103d1 0x2c242d8868f0816 0x8d40b380b716e6) (w 0x1f742148646816f 0x1a1c5ac89970dea 0x2c2c2d88b2901ee 0x8d45988b3b16d2))) (q (q (w 0x26405b858516a2 0x2b5c0638767046a 0x2de35086e88133 0x1d96197840b858e) (w 0x248a3b3c16916a9 0x2aee5b987878676 0x2b5c286855f0ece 0x2c2604c825b04a2)) (q (w 0x2cc65a687610fb1 0x1a1c4e34b3b8676 0x2cee59d85b11616 0xcec3438b310b61) (w 0x100459d84290dea 0x31c58485850ece 0x96c128816915ae 0xec42f040998132)))) (q (q (q (w 0x2c262ce8b028ecf 0x1b92598c4a70999 0x1a41e94b3b8c0e 0x2d5e30b85b4969b) (w 0x157c2c284290de9 0x185c10886d096d3 0x59c5a18b1896df 0x2d441384b43846a)) (q (w 0x2d0c5b487690ec6 0x2dbc11a85310a72 0x2d5455d42718d6a 0x14c4138816916d2) (w 0x9c635a8b6f046a 0x1b242d4c5a90d25 0x2d0e4dc86d09577 0xf525aac02d001d))) (q (q (w 0x25c45b74b7988ce 0x9c404c49718c2e 0x26641880c715ae 0x248a138c0531385) (w 0xd4c17d8ad796d2 0x1b2c1a9831d0682 0x2dbe1a985390a62 0x2dee1a982fb1531)) (q (w 0x24440e387550f1d 0x2dcc5948aad1616 0x2dec0c7821b03ce 0x1740f6491186a6) (w 0x13c44814b7b832a 0xd044884b7d894e 0xb4a488c2b116de 0xb440984b6f83c2))))))) (q (q (q (q (q (q (w 0x24425bfc18f03ce 0x2da43b54911867e 0x1a1c59481c70e9a 0x86c0f38b0b0b62) (w 0x14dc17d8a99031e 0xd04158852f0a6a 0x2ca604c891106a6 0x1c3b98b7f0649)) (q (w 0x14dc5948ad904e2 0xd4c17d8b7b1222 0x3a488c0990562 0x244458d4b2981d6) (w 0x2aec5978b4296ff 0x12940f38773031e 0xb341688b65000e 0x4c45bd827101ee))) (q (q (w 0x2d0e29c85310562 0x1afc071809f001d 0x238456584c90c4e 0xa4425386ed0dd2) (w 0x20dc37c84f1091a 0x20d441487ed1056 0x1a4031882716ce 0x2da204fc13700a2)) (q (w 0x2af637c879f157a 0x31c5bf8b43013d 0x27e488852d0132 0x20d25a1c1d505b5) (w 0x265c5b38837157a 0x209c5ac8ad904e2 0x14dc29a852f16fe 0x14b40638911013e)))) (q (q (q (w 0x238457a84c8813f 0x13c42468291094e 0x20d441487ed1056 0x2c62138c05100d2) (w 0x59c46482711552 0x31c296827182c6 0xd7a488c09f0132 0x1fb437c829116ce)) (q (w 0x58c0b38837106a 0x244429b88c91553 0x2c8a04fc0c7013e 0x20a441584f1094e) (w 0x2ab404f85830aaa 0x2af62aa84e49223 0x16d256cc5590ed5 0x14c5a34af58312))) (q (q (w 0xffc20189769647 0x2d64591813696cb 0x2c8e2c38583084e 0x2af607a83951579) (w 0x2444591c09f1645 0x21c414887f29223 0x191c17d89a696ff 0x114437a823f0ba2)) (q (w 0x16b41e883d50afa 0x7ac46e86b50d9e 0x2e0603481ed031e 0x24425c1c7dd0c8d) (w 0x9c6063809904e2 0x2cba5c2c2890d01 0x1b4c4cb821b0ee2 0x12ec344849d0d9e))))) (q (q (q (q (w 0x2dec0b482b100a6 0x2b7c2d684be970f 0x7b40c781eb036a 0xac45c38b1915bf) (w 0x9c44648aa902d2 0x27c04c80c71222 0xc741a0875684e3 0x264413835316b6)) (q (w 0x109c5ae846f0f52 0x31c04f85870b06 0x244609b806900c6 0x27ee5b583ff13f5) (w 0x79c2da82391409 0xd0454c4a0585f6 0x27ec17d8a05031e 0xac41a9813700c6))) (q (q (w 0x161c2c1842716f6 0xeac57c84e493f7 0x151c27883fb11c2 0x21d444184a70a9e) (w 0x160c2aa89fb10ee 0x27c1388099018e 0x1ea2488caad1222 0x109c031846f15b2)) (q (w 0x4dc2c38b5d0b06 0x1fcc1488afe93f7 0x18c552887310e2 0x2ab44fd813705ba) (w 0x27c04c80c71222 0x18d45c249119646 0x2816464891093f7 0xb1c20a82ff0dad)))) (q (q (q (w 0xf8a17fc4a70996 0x131400783b300e2 0x238453882ff01c6 0x1fb41ae84f1091a) (w 0xbfe25386ff1052 0x20d43f6829106bd 0x25ba17fc6c705fe 0x20dc41a87ed0522)) (q (w 0x58c2bb82ff06bb 0x23745b342ff82ce 0x2e1c56f46d78622 0x5a41588b191056) (w 0x1b5c0b382ff06ba 0xa4456d883685ff 0x20d40b387ed02c6 0x281436b82ff1702))) (q (q (w 0x31c04f82711222 0x3d457940998132 0x26604c8830813f 0x31e1ff84031185) (w 0x9c63cd87d70c31 0x160a17fc7e30c8d 0x1adc369435d8a6e 0x94412d875e8daf)) (q (w 0x192c0e885e28dff 0x26604c882c9187 0x1abc1d9812b09d1 0x25be24d84b89223) (w 0x7a2502c36d07a1 0x1f843234a71837a 0xa440bd835e954b 0x16c256cc6f91553)))))) (q (q (q (q (q (w 0x129c5a54adb8426 0xe542724adf89e2 0xec41f44af381ea 0x2c661fc855295ff) (w 0x160a591c6c10dcd 0x189c3734b5b884e 0x2e16105896b1703 0x16d25c3c36107a1)) (q (w 0x25242654b89831e 0x15643cd49498992 0x15643cf4b8b8abe 0x126c5724b8d8abe) (w 0x2e3e2b983fa95cb 0x118c2c34b918ae2 0xa1c13d820a88c7 0x2e5623385849727))) (q (q (w 0x3d45cbc39509d9 0x13b435185e69733 0x2e760938b289737 0xfaa5cfc4a711c1) (w 0x1adc3674ba186fa 0x2e9618e83529747 0x2ca25d3c3b109c9 0x841f04b2981c6)) (q (w 0xe4c1f04ba987d2 0x2eae07184ca8727 0x1f41be848307c5 0xecc09584e480fb) (w 0x120e257800e86fb 0x194a5d6c4c5058d 0x1945bc4baf887a 0x2ec61cc8b6096f3)))) (q (q (q (w 0x2ece1b286150b5d 0x2ed614182770415 0x16125dbc4170721 0xf41d24b6396c6) (w 0xdd43c687d69773 0x161a5dec6191777 0x1440fd4b5b96b6 0x2f060e082d2977f)) (q (w 0x1d7c3ad8713153a 0x10a421285d29787 0xf3a5b1cb63178b 0x9841a94bc7872a) (w 0x2f261b884be84c3 0xfea5e5c31b0da1 0x1f3c30c4bcd8a86 0x1cb40824bcf8e22))) (q (q (w 0x59c5ca4007800e 0x31400d8096972b 0x11cc2cb401b8186 0x25a5e9c56f17a3) (w 0x3141108023083a 0x11041e14023817e 0x2f5e03a800e97ab 0x133a5ecc6f70dc9)) (q (w 0x187c3724bdb8a96 0x2f7e1b484be97bb 0x24225f0c36907a1 0x28c25f1c4f7022e) (w 0x4742734a318086 0x2f9e07a84da97cb 0x161a5f4c4650b09 0xe642e94beb88d6))))) (q (q (q (q (w 0x15544714bed8c72 0xb42de81b097df 0x16f61c08a548363 0x2956383878506e9) (w 0x57a5f8c6071495 0x6a42e140af815e 0x14dc46e4bf38c46 0x2fde232858097eb)) (q (w 0x3a5fcc5a10b85 0x2ff608f8bfb824a 0x133a5ffc4a709d1 0x18f437a4c018b7a) (w 0x301610b8b349807 0x301e07c80fd0e2d 0x30263cf83f314ea 0xe5c217c42f086d))) (q (q (w 0x129c26344378c7a 0x303601280bc9817 0x303e27d837f098d 0x285a600c4fb1801) (w 0x152c3764c1180ca 0x27ae03289ea9827 0x12f260ac12b17fd 0x12242cb4c178e32)) (q (w 0x145425d4c1989ea 0x3fc26e4c1b8a1a 0x307e2d086a8983b 0x1a4a542c31b1509) (w 0xac2644c218d6a 0x5a40984c23898e 0x309e14a8692984b 0x23ba614c1790b25)))) (q (q (q (w 0x13d42c74c2b89fa 0x123c2ca4c2d8912 0xeb42f04c2f8dee 0x30ce056815e9863) (w 0x1d9a4efc56b13bd 0x11e41fd4c358d56 0x30e602883d0986f 0x30ee2cb843f02bd)) (q (w 0x6ba61ec6ab09d1 0x1aac4814c3f8452 0x31062df84cc9207 0x30ca621c37f0995) (w 0x2ea41c94c338ade 0x242607a89088727 0x165a622c095005d 0x11042744c4788f6))) (q (q (w 0x5a42c14c4989ce 0x25460ba89509897 0x313626484150995 0x139a627c549099d) (w 0x1392628c4e30096 0x23121dcc1270772 0x111c3294c538636 0x49e09384ec98ab)) (q (w 0x163a62bc61f0b85 0xe4262cc44f0aaa 0x1a0a62dc61f0c4a 0x3fc09a428f851e) (w 0x129c2788aca98bb 0x31861da83e698bf 0x164a51dca3b0dd9 0x238a631c6fb030a))))))))) (q (q (q (q (q (q (q (q (w 0xa343424c658ada 0x31a61bf84ce98cf 0x5e42cc4c6b81d2 0x2c8e30f8b2298db) (w 0x1712637c4ab1885 0x159c4a04c718b42 0x31ce37d89249283 0x131c63ac69f0dc9)) (q (w 0x17a263bc40d0822 0x165a63cc6ab0762 0xc744c84c7b830a 0x31f623486669323) (w 0x8b43194c7f84d6 0x320e13386669903 0x240a642c31b0569 0xdfc1f04c87895e))) (q (q (w 0x32261d584750bf2 0x19f2645c1890b91 0x10ec1f14c8d8c9a 0x323e08d84e500ea) (w 0x24a2635c4ff18d5 0x302a494c0e909e6 0x12b42734c9186fe 0x12b42b884e69927)) (q (w 0x325e35185c0992b 0x1a8c2e28c3f0b81 0x32660708c6e987f 0x165264dc16b06a5) (w 0x1bdc4904c9d889e 0x328635782da993f 0x1242651c54b098d 0x14b437544918d5e)))) (q (q (q (w 0x329e3a781c6994b 0xc3a654c227035d 0x5fc2ca4cab828a 0x32be46b82d2995b) (w 0x139427383bd0905 0x91432944838d56 0x9ce139827e9963 0xfac22180450785)) (q (w 0x14341f9427f87c2 0x1aac5be4cb38812 0x25e6356897896fb 0x32d61a183451245) (w 0x70a65bc02d035d 0x32e62e985d7047a 0x113265dc5a10fc9 0x4bc2c2444d88ee))) (q (q (w 0x37a65fc3d3197b 0x1872660c4ab01c6 0x2502661c1930636 0xfea4a0c545095a) (w 0x1baa662c47308fe 0x2836351869f141a 0xaf606a82bd055d 0x1b4a3e5c7cb056d)) (q (w 0x640034cc7863e 0xadc15d82950532 0x68414081fa9993 0x13dc272407b80f6) (w 0x18bc2e34281823a 0x32ee2f88cba8c5f 0x2f3a487c549121d 0x2c440ce4ccb842e))))) (q (q (q (q (w 0x1d6c38987450206 0x85c36a4ccd8ebe 0x1372667c31f056a 0x334608182d3007a) (w 0x2e7a669c425074d 0x59c2c24b9f89e2 0x280e0e88a0299ab 0x1f8266bc90b09b5)) (q (w 0x2da4323846f0f5a 0x16142c184010dea 0x24a266cc55d02d2 0x6a43874cdb8a96) (w 0x129c2788c4299bb 0x3386390806a99bf 0x1d9a671c3110dd5 0x101c1e747678b42))) (q (q (w 0x339e20b838e99cb 0x33a635a855d0de9 0x1b42675c53711b5 0x3d42764ced8c32) (w 0x178c22183be99df 0x33ce1bf84cc99e3 0x1702678ccf10fc9 0x140448f4cf58822)) (q (w 0x24ee188893a923f 0xc8c1ba878b0ee5 0x33e613a89ec99ef 0x160a67dc43b0b31) (w 0x10042a04cfd8aba 0x312e2ae8c4a99ff 0x340624484fb0b31 0x2da4212868912e5)))) (q (q (q (w 0x280e3568a029a07 0x1554682c44f0b09 0x321e0888c869a0f 0x1a12684c02d071d) (w 0x240a685c625090a 0x153451d490389f2 0x60c24785969477 0x319627a8c649a1b)) (q (w 0x3262648c4f11921 0x13e46434c9989fe 0x1f4627d87d0990f 0x305263bc40f18ed) (w 0x13c46444c158d5e 0x1e0e2a387829913 0x2d223e3c4fb0f8d 0x3445ce4b498a76))) (q (q (w 0x330e10a8cc2973b 0x2c624b8c20f12e1 0x158c21b4b1987ea 0x234004808e886f) (w 0x3bc00580f2811b 0x179434b85e8811f 0x3ce2008b6481df 0x31a2f2c40116b9)) (q (w 0x114c21b40c78a76 0x17a60c98906886f 0x2d76297853507e5 0x31025b2c59d1301) (w 0x1ba4376840b0d3e 0x27dc4b188109883 0x8de11b81e692c7 0x1c5c687c7a30d25)))))) (q (q (q (q (q (w 0xe741cd8101059a 0xae2688c4d909b6 0x14c0f44d138336 0x6f41694d15837e) (w 0x346620b86ec9a2f 0x16624cec6351339 0x3e426e4d1b8916 0x347e1cd8d1d8942)) (q (w 0x1bd4389863f0ebd 0xae43458299052e 0x174a690c60d0b5a 0x34962ce8d238736) (w 0x13641e784971505 0x34a607f81329a4f 0x1bb25d7c245175d 0xfea695c6270666))) (q (q (w 0x163a696c5450a9a 0x12ea697c48909f6 0x3e426d4d318d1a 0x3e41d089649a67) (w 0x16ba69ac8c109b2 0x1a341b28d378c16 0x40414e82d29a73 0x14ec4d684b89a77)) (q (w 0x34fe107819e9a7b 0x186a6a0c0ff195d 0x350e2d985af042e 0x160267dccfb0b25) (w 0x14542c04d458a6e 0x1a246014d478a1e 0x35262778ca29807 0x1984333821315a5)))) (q (q (q (w 0x129628a84a49a97 0x1392130c16504c1 0x120a28ac041008a 0x3536005856d0242) (w 0x16c4203860d1245 0xec44f94d4f8b66 0x158437a49f38d56 0x1e641d34d518d76)) (q (w 0x15842b189229aa7 0x355e14b82b69aab 0x121e243847b07f5 0x35663f3862d0dc9) (w 0x160a6adc6a30999 0x7126aec5850802 0x1ee26afc7130ea6 0x1d9a6b0ccff0eda))) (q (q (w 0x119c40247678bde 0x112c0604d639122 0x30631382270cfe 0x876114821d0cfd) (w 0x1b4113c7070e35 0x2bee57d819c9acb 0x359e3ad874f0385 0xf3a6b4c4650ccd)) (q (w 0x17526b5c451072e 0x6f46b6c2d30d1e 0x1abc09184e69adf 0x105468c4d71895e) (w 0x35ce0c982b89a33 0x20426bac6a10dc9 0x52a52fc81d14be 0x5026bbc0dd0a4e))))) (q (q (q (q (w 0x12426bcc11b0a2a 0x1ecc29e4491823a 0x88c1af4d7b8ed2 0x14cc65a4223845a) (w 0x19826bec31f0a76 0x35fe31e86f5084e 0x13626c0c3690979 0xcd26c1c563072e)) (q (w 0xad26c2c2050412 0x155c3cf4d878332 0xd8c4b24d898ab6 0x363627f84ce9b17) (w 0x28526c7c38101ce 0x14dc25d4a158366 0x364e0c981ec9b23 0x36562f1804d0bc1))) (q (q (w 0xe9a6cbc0691a51 0x49a6ccc79f0f2a 0x6f450e4127877a 0x36760de81ea9b37) (w 0x161a5f5c16717d5 0x2cac2364d9f82ce 0x368e30889229b43 0x7aa6d2c1bd1a81)) (q (w 0xc5c4624da780c6 0x36ae1ca80ee9b53 0x28da6d6c17f02bd 0x1c5c6a94a3780d2) (w 0xb6c1ca87089aa7 0x36be35685eb0e13 0x36c616986911839 0x32dc2e04db381fe)))) (q (q (q (w 0x12843494cb78b86 0x36de3d086929b6b 0x136a6dcc6f10d25 0x19c0f54dbb8202) (w 0xac069800e9b7b 0x370600384dc9b7f 0x308a6a4c4a71a91 0x1d5a6e1c54b094e)) (q (w 0x361a6e2c74d042a 0x371e6b38d878632 0x372610a821b0b61 0x372e18983190ec1) (w 0x373614b82991529 0x373e18a831d1245 0x41a6e8c36916c9 0x6440f641078e16))) (q (q (w 0x89e113806a9ba7 0x287e1d18103143d 0x1b3a6eac7450eb5 0x13926ebc6b70a66) (w 0x1a40f64dd9822e 0x377626986929bb7 0x2c2a6efc04d0781 0x1ad43684de18326)) (q (w 0x37962ae8be89bc7 0x27fa6f3c7130ea5 0x62415d4de98a62 0x37b62ae85809bd7) (w 0x182c4914def88ca 0x125c25d4df18c1a 0x37d602483c09be7 0x1d6a6fbc05f1539))))))) (q (q (q (q (q (q (w 0xa40d74df9953a 0x263e2ae898e9bf7 0xad26fec5310b01 0x190437a4dff852e) (w 0x1e3c1bb4e018abe 0xda45484e038e2e 0x15b427785909c0b 0x3826299896e9c0f)) (q (w 0xa6455c4e0b86d2 0x383e2e881e89c1b 0x38460c7825b03d9 0x4ca595cb2b08e1) (w 0xdc42d94e1381f2 0xe8c5274e15832a 0x10142c34e17837e 0x4c270cc45b07aa))) (q (q (w 0x13d44ee4e1b953a 0x109460184d893bb 0xfcc39f81729c3b 0x388618b8d569c3f) (w 0x1b3a711c0690265 0x18c2364e258a76 0x38a631e86669c4f 0x7aa715c06907a9)) (q (w 0x6ec4cb4e2d8472 0x10242c34e2f8eb6 0x38ce07f88c09c63 0x1b3a71ac1bd195d) (w 0x1b4271bc6b70a1a 0x187271cc6b9062e 0x18fc3ad4e3b8806 0x38fe10889229c7b)))) (q (q (q (w 0x390633382130cc1 0x390e3b687b90a7d 0x14d42c34e45880a 0xdc01a8db09c8f) (w 0xc0c0a14db181fe 0x1cd438b829d019e 0x1d5c3a64e4987e6 0x1b3c20086609c97)) (q (w 0x4a45124e4d8c1e 0x392e72581c49c9f 0x1d7a727c6af1c9d 0x394e1a08e518676) (w 0x231269ec4991a79 0x62c3e64e558622 0x1bc0a04e578576 0x396e34385d49cb3))) (q (q (w 0xc8a72ec63713de 0x118a72fc7110ede 0x70450f44638a72 0x8e411f85d4943f) (w 0xda43e089809cc3 0x113c1f147c18326 0x398e10d86689303 0x562732c36911f1)) (q (w 0x10b43334e678092 0x1e4c66983a71cd3 0x136407c80fd0e16 0x4ca735c4991182) (w 0x7aa736c05301fa 0x39be1d38037007a 0xfcc3c98c0709ba 0x109c3334e718ed6))))) (q (q (q (q (w 0x306c7388e738862 0x3cc3068d549ceb 0xd0437986670cc6 0x39d47354e778676) (w 0x126425d84bd080a 0x1a4c31f8aea9cd7 0x1d5406586bb1aa2 0x1e4c3cc870b0ed6)) (q (w 0x39a2575c03b1cde 0x39d626c8aeb1c3a 0xdc425d84051182 0x39da73cc499097a) (w 0x39de1338e7904ce 0x39a273cc01903d9 0x1c5c3cc8e6f19a6 0x126446084d90076))) (q (q (w 0x20c42e58e769cd3 0x39de41a83c51042 0x39a646081011cd1 0x137273dc1030e2d) (w 0x39f660387170746 0x39fe1ba878d1ca5 0x3942740c3010eb9 0x385c128825b0e26)) (q (w 0x3a0e28886929ca3 0x1c4c3de8e810a7e 0x10ac7214e819cfa 0x3e446084dd1836) (w 0x12ec20282b11d02 0x167424c84bd06e2 0xe845b04e819c2e 0x126473e83f31a6a)))) (q (q (q (w 0x248c30b8b0a96c3 0x27fa73ec1b903c2 0x3a164fc81e7031e 0x1ad4349829f1cfa) (w 0x230426e842b0b3a 0x14cc5b080f91c26 0x3a0470b859d0932 0x12f41b884bb080a)) (q (w 0x10b44824e7d8932 0x3a1e2b184d91d03 0x306c2158b331615 0x384c46084dd03ca) (w 0x12ec2028e5101f2 0x394624c84bd06e2 0x2794364829f0d25 0x13740f2842b1616))) (q (q (w 0x2d8407c8e131182 0x167470b8e510a66 0x12f41b884bb080a 0x20ca5b0c2510932) (w 0x26c1e14e519cfa 0x39f61f280c5088a 0x39441338b611065 0x306c3de853e9ca3)) (q (w 0x101426e84d9180e 0x3a2624c84bb097a 0xf9c1f284890a05 0x3a361f8853e9d17) (w 0x39be3cc87bd1cde 0x230460d842b1ce1 0x10147448e6f180e 0x39be24c84bb097a)))))) (q (q (q (q (q (w 0x39c2740c42b1d01 0x101473785331d0e 0x12f41b883690976 0xe9a737c5cb0932) (w 0x1e643de853f07e2 0x14409980fd180e 0x4b426883951d16 0x10141b084b51d12)) (q (w 0x12f41b883690976 0x39c62f985cb0932 0x1ae40f485ad0da1 0x1c4c3a6875f038e) (w 0x4dc07e83510e16 0x96c1b88e130266 0xc043494e1384a2 0xc5436885a71d1f))) (q (q (w 0x3e4389875f0d72 0x14c745839509ba 0x17cc7388e1300a2 0xd8409684d1096a) (w 0x172c24c84bd06e2 0x39bc73b825104b6 0x12f22d3c5a51ca2 0x169e2d384991672)) (q (w 0x3724343859d19b1 0xd4c17d832503fa 0x334c26c432582d2 0x2d846c485851673) (w 0x14dc1b48405064a 0x265c09b80630976 0x1c4c3ba8c070f32 0x5a409880fd01f2)))) (q (q (q (w 0xc9624c84bd06e2 0x99c73588bf16b9 0x5a40988c07064a 0x12f41b883690976) (w 0x10ac3b443258932 0xac419285a696c3 0x14cc36b43259042 0x336630b86d08b4f)) (q (w 0x36640de8d3b12c9 0x10141b483711b62 0x12ec25e8d291836 0x230424c8c1d0856) (w 0xc944108e1381fe 0x394616e8826864b 0x38b2192c3251635 0x8cc0e34e6b846a))) (q (q (w 0x1eca737c1e903da 0x306c29f8e8916c2 0x126425d84bd080a 0x39c66038b5c96c3) (w 0x12ec2bd855b0262 0x14c0994e778932 0x3a4601e81e89d13 0xc964108e130649)) (q (w 0x10141b88db11c91 0x12ec25e8d291836 0x230424c8c1d0856 0x1ecc29f4e1381fe) (w 0x1b1c6a88e429c93 0x2d7458b86f49d27 0x7a40dc85d11d26 0xe8452a80150032))))) (q (q (q (q (w 0x136407e80f90736 0x126425d84bd080a 0x1d72749c8c101fe 0x39bc349819f03fe) (w 0x30243a687470a22 0x1c4c3d18069072e 0x3fc6038a550e16 0x101426c80fd01f2)) (q (w 0x17bc0d985e69d2b 0x5400c887503d2 0x1ab42d08e9506d6 0x126426c839510fe) (w 0x3a5e07f886310fa 0x126425d84bd1d26 0x1bd2749c2b11182 0x3a6e3758e998d66))) (q (q (w 0x174474989051105 0x295400a801903d2 0x3e41588e970736 0x101426c88c101fa) (w 0x3a4e24c84bb097a 0x645ac834f03d9 0x3a5e1cd8a55002a 0x1f3c74ec6b919d9)) (q (w 0x3a7e29987691246 0x1b4274bc4051d2d 0xfc429f8ea18d72 0x1e5c30c83a70eae) (w 0x99c12d87b10f6a 0xd44119874d0ea6 0x7a473781ed02d2 0xdac00a801916b2)))) (q (q (q (w 0x10147498e971d2a 0x136415884bb097a 0x3f407c80ff0932 0x7f40e34e939182) (w 0x39bc69f819f03d6 0x3a4e1928e929d2f 0x3a8e46080ff15a1 0x3e474a839b14a9)) (q (w 0x3a5620284d901fa 0xfca749cea31d25 0x301c52a8b4d084e 0x3922751c4d701f2) (w 0x158c724c7691d3e 0x209c1a8826704b6 0x7b40f482330af6 0x3a8c5ac80150032))) (q (q (w 0x12f460d8e6d080a 0x3a4c24c84bb064a 0x248c17d8e489d3f 0x1cfc0b9826904ba) (w 0x7a4119857b07e6 0x3a7c1a4856303da 0x3a8c00a801916b2 0x39b47498c1b064a)) (q (w 0x126425d84bd080a 0x1a402e8a6884bb 0x97426e81330856 0x12ec25e8c1b080a) (w 0x97674983250932 0xd7a192c3151d39 0x6b40074e93849e 0x1d343a38e969d3b)))))))) (q (q (q (q (q (q (q (w 0xfca74fc70b0e26 0x34fc0f54ea58ac2 0x8540f64d3f83d2 0x97612e88209d4f) (w 0x3aa600a83c914a9 0x10ac00a83c914d1 0x4da755c4dd0266 0x39dc2bd8ead802a)) (q (w 0x39de24c84bd0976 0x10144608c1b1d55 0x3abe24c84bb097a 0xaea758c5d112f5) (w 0x208c3e281930d9a 0x1dce10187729d67 0xaec14b82111cbd 0x97417b4eb58572))) (q (q (w 0xa5c1914eb7825a 0x64c15c82bb0436 0x1dd41a488230f8a 0x230407e80f90e26) (w 0x7ac11d80b88eeb 0x1a4c14b875f04a6 0x14fc04881730a22 0xf1c3d78e6f0316)) (q (w 0x3aa452a81370736 0xd2407f87751d2a 0x1ce460387bd0e26 0x1c1c391870b0e9a) (w 0x230407e84d901f2 0x126425d84bd080a 0x29541cb8c088477 0x101411d85331d66)))) (q (q (q (w 0x3f407c84bb097a 0x8ee24c84d91182 0x208a391c23f068d 0x248a3bac3491d6a) (w 0x248a74ac905085a 0xc7c74a4eb58742 0x208c15c82bb052e 0x7b411987750a66)) (q (w 0x12f4202801903d2 0x3adc11d805d0976 0x8ee12e849909b2 0x1dd67368ea31d55) (w 0x2d8424c8eb30975 0x1dd2751c25d0476 0x12ec25e84051836 0x95473947758932))) (q (q (w 0x8ec75187749d57 0x1d76389875c8eeb 0x158c35a8d3d07e5 0x9744114ea38ac2) (w 0x1d342e98e6e9d67 0x8cc49187570862 0x84475bc1e903da 0xae415d868f052e)) (q (w 0x6426b81ed1d66 0x306c6948133080a 0x402e84bb097a 0x8ee24c823b0eea) (w 0x39ba3bac4250b09 0x1d3469a8425197a 0x64c603870b16ba 0x3f407c80ff06e2))))) (q (q (q (q (w 0x14bc25e84d91182 0x32f624c84bb0a6a 0x301c52a839707e5 0x397a759c0fd01f2) (w 0x7b414b82110466 0x6415c82bb03d2 0x3aa409b81691d66 0x14bc29a8537197a)) (q (w 0x3f441184bb097a 0x126446084d901f2 0x8ee11d825d1cee 0x97618c81990575) (w 0x97465ec7131ca5 0x39de07e80f906e2 0xb6a759c23b1041 0xd7c34a892f1336))) (q (q (w 0x3a5275cc6fb0dd2 0x2d8274ac905047e 0xe9c14c859d1842 0x137409980370e2e) (w 0xfcc3cf8c070f2a 0x306c25d84050ac6 0x126425e836906e2 0x3aee3c0834696c3)) (q (w 0x1f8437f8e750c8d 0x1a4c2ce83a70f2e 0xcfc1a080070196 0x136401d833b1aa2) (w 0x1264288882707e2 0xdc420288c11d66 0xc7466c4ebd86d2 0x3afe170886299b3)))) (q (q (q (w 0x2b6c0f34ec18202 0xb441a2875f031e 0x3afc37a86870d7a 0x1c4c38b83f3085a) (w 0x126426c803b1d82 0x63c0f34adb86e2 0x394c37f81c71d7f 0x247a760c33b0ea6)) (q (w 0x99c73a4ec38dee 0x21cc76188709ceb 0x169417089ab02f2 0x3b14170886a9d8b) (w 0x390c1d0833f1cea 0x1364202852d15b6 0xda41b888c10932 0x32c59b83a695b7))) (q (q (w 0xfcc3cf87170f2a 0xec48286b5085a 0x217c0bc8ec2966f 0x390c1d0833f1cea) (w 0x21644d1885110c2 0x3af44038b3715b6 0x12ec202852d1d66 0xdc42d288c109b2)) (q (w 0x2b6e24c84bd06d2 0x27e273aceb3100d 0x12ea0efcb0b03be 0x3af624c84bd1c8a) (w 0x3b162f9848907c1 0x2baa763c3430ebd 0x199c21686371cd2 0xdc424c84d91182)))))) (q (q (q (q (q (w 0x122c3f8826906d2 0x1bec42f8599089e 0x218449c85011d86 0x201c17588591346) (w 0x21861a485a51d66 0x2b6c4308533166d 0x101429684d91182 0x12f41b483710976)) (q (w 0x173434948618932 0xfc42888d51074e 0x1e443db853f15b7 0xdd406587850f12) (w 0x136401d840514aa 0x2bae3a487a28f23 0x1e7c3a0874f1d2d 0x17e43424b378ed2))) (q (q (w 0x40474b4e698c3e 0xfcc3a487550e2e 0x3b0e1cb83c90736 0xf241cd8d111d2d) (w 0x1d543a486b514d2 0x383c6cc4d1187e6 0x34441b580150032 0x34462998905085a)) (q (w 0x383e34982cf1a7d 0x1e8c3a087551d2d 0xe6c3498ec98b3e 0x1c3c880cb0792) (w 0x3b2e26c803b067e 0x3b2c2888ec30f21 0x209c26c803b080a 0x218a3c8c4991182)))) (q (q (q (w 0x3b0e42882e105a2 0x1d640e38adb1d69 0xcfc3ab874d0eb6 0xcec12d86ff0f2e) (w 0x7b40f482331d86 0xc1b580150032 0x136401d84050f22 0x101468888c10932)) (q (w 0x230424c84d90076 0x1a4c2888b368f23 0x2b6e74f80cb1d92 0x1e8c3a385111c1d) (w 0x248c18a8e48966f 0xc547504d118a66 0x1ed419287569c1f 0xe84737874d064b))) (q (q (w 0x8cc12d82671a22 0x5400c81ed03d2 0x640f447b5880a 0x3aa41cd81bd14aa) (w 0xdac1cb89649a23 0x12ec3c884bc9c93 0x3acc43088070932 0x1d2c3a48e968f23)) (q (w 0x3a7e1ba87850f1e 0x3ad617582e5109d 0x3aa452a80190e4d 0x1014393c03b0202) (w 0x1c5c3898b369d87 0x3aa424c836b1c92 0x101401d81011a22 0x136475a8ec3166f))))) (q (q (q (q (w 0x201c3c888c10932 0x126425d84bd1d66 0xd3c2c2479190c2 0xcec1288923084a) (w 0xe840dc892290c3 0xd04653875a9a23 0x21840f58d11194f 0x3b0e413833b1c22)) (q (w 0xb443af818f03d1 0x40438983450686 0x126426c803b1d86 0x2182761c52f1182) (w 0x326c035486184b6 0x2d7468887211b92 0x14bc2ce83a11d0a 0x1ac38f8ec08e43))) (q (q (w 0x10942c2816b0682 0xcec43087211b32 0x126426c803b104e 0x1ae761852f1182) (w 0xd0c1688ebf0eb5 0x10942c280b1068a 0x89c38b899716ba 0xec761806b0202)) (q (w 0x1014460849909b2 0x1ae759836906e2 0x29a439880030209 0x2cdc56d472196ba) (w 0x22f41b583970792 0x2b6e01d84050932 0x1c8629784050e41 0xdd474f8ce10f1d)))) (q (q (q (w 0x326e00a8e78966f 0x10942c2816b166e 0xec4308721117e 0x10142978adb0e4e) (w 0x209c460849909b2 0x3662035ceb300d6 0xbac4114721885a 0x3acc430c8070e4f)) (q (w 0x12ec25e879100d6 0x7542f3406b8932 0x102c3038af48f23 0xb844394adb8dda) (w 0x1d347374b37903e 0x1094216866099c3 0x3a1601d80069cf3 0x3a7e460849909b2))) (q (q (w 0x3afe0c583190575 0x6415d834b03d9 0x12f475f8cbd002a 0x62c10882ba9d83) (w 0x3b2635d83f29d87 0x12ca765c21303d9 0x1b0418789790292 0x17ac16a81d10416)) (q (w 0x21d41e386610c6a 0x171c2f786070c5a 0xe5435685a10b8a 0x35445344ecd86c2) (w 0x3b3e1cd83a10c6e 0x22047678ecd10fd 0x1344431887d193e 0xe6c0e381ea9d9b))))))) (q (q (q (q (q (q (w 0x1e343a783750792 0xd2c1a08e530eb6 0x3b34769c33b1da3 0x6240c9818b0622) (w 0x32414c82b9056e 0x136401d84b51d3e 0x12f4202852d1182 0x232a766c4990976)) (q (w 0x404483818b0686 0x126446084d90076 0xadc0c98ed09dab 0x3afc76082990572) (w 0x3b54766887b0676 0x101446084d90076 0x3b3624c84bb097a 0x22043a789ef1cdd))) (q (q (w 0x8441198c9f0eb6 0x21f434582970622 0xaec0f681e910f6 0x5476089070572) (w 0x3b34001819106e2 0xec25d84bd0a5a 0x1ac460849909b2 0x15141fd4ecd9d66)) (q (w 0xaec10d861a9da3 0x3ae276bc1930f8a 0x64476a40b7816e 0xb944364eb9920e) (w 0x327c17288709dab 0xbec3ad4ed59daa 0x1acc349832d0f42 0xc4476a8ecf0dd2)))) (q (q (q (w 0xae415b81930316 0x1bec26c8e9f0532 0x12ec25e84050a5a 0x27bc0e3432d8932) (w 0x8cc3ab8ed50e9a 0x1a2c14b83110422 0xae415d81ed03d2 0xcb40c88371002a)) (q (w 0x12f446084d90076 0x3ae424c84bb0a5a 0x2ee05d8226865b 0x866108821903da) (w 0x39d2113c18b1195 0x1ac7668eb3065a 0xae414c8e9e865b 0x126425e819306e2))) (q (q (w 0xcb6196882e9d9b 0x136401d8ed31105 0x12ec25e84051182 0x3a52767c2b70932) (w 0x3b3c769c533062e 0x62c74f8299056e 0x101426c81910326 0x3b3e24c84bb097a)) (q (w 0x220c299831f1d29 0xaec14c82971d82 0x136401d8ecf0572 0x12ec25e84051182) (w 0xb944394e958932 0xa6415b8ed3103e 0x12ec25e840509b2 0xc8a767ce950932))))) (q (q (q (q (w 0x1dbc73785d1120a 0x3b0c3ad87110e9e 0x7a40f682970466 0x64400a82b90576) (w 0x12f446084d90076 0x62c7674ec38932 0x3b0c74f82990572 0x13a74ace950692)) (q (w 0x3ae474a4ecf8136 0xcb6759832d00d6 0x3a5640582dd1019 0x1d6c688874f1cdd) (w 0x394c1914ed383d2 0x14bc5ae879b0eee 0x3b5617d85370a6a 0x3b541cb8e7f19ed))) (q (q (w 0x3a7c14c82b705f6 0x12f426c81910316 0x12ec29b8ecd0a6a 0x3b0c74f4cf78932) (w 0x33dc15c82991d82 0x230424c84d90076 0xcb4759806b1d72 0x7ac11e866480d7)) (q (w 0x12141fd432d84aa 0x33de2ca84790ccb 0xdd273fc191000d 0x1ee43b4878b072e) (w 0x1e2e202853f0f66 0xe6c74fc79b0f5d 0xe842cf4eb9872e 0x3ae41ba8a690f0a)))) (q (q (q (w 0x10143c586cb0d26 0x97c12a875a9d83 0x3b36204861c9d87 0x3b5629d85330f3d) (w 0x3b6630f85f90b91 0x3a326ffc3171bfd 0x2ec0f54e8d87da 0x12f42028a548177)) (q (w 0x6444834edb8976 0x2dc65b888509dbb 0x24841888deb14d9 0x1afc1fd4edf8c3e) (w 0x3a4601b8e909dc3 0x137401c803303d1 0x1be443d4e919d22 0x946544ee38dee))) (q (q (w 0x338c15b4ca98b8e 0x15842b18ebc99c7 0x1c5a75ec06b0aba 0xdc46598ee58532) (w 0x12ec25e87c50572 0x10ac6e04ee78326 0xae477383710532 0x3a440c98499097a)) (q (w 0x1bcc2ec4ee78326 0x1bc46874ee9837a 0x3702687c2d3037a 0x126414c8a551c92) (w 0x6e44ff85d89b83 0x39263cf89230f42 0xdd42ec81e107a5 0x1762775c78f0f46)))))) (q (q (q (q (q (w 0x158c7244eed8372 0xc5c3658ec10d26 0x370415c82b70316 0x306c25d853b0a6e) (w 0x11c26e0c499097a 0xf4c0f5825504a6 0xe7402b87a9036e 0x6de534876b1246)) (q (w 0x1e243eb8ec319d9 0xf4c0f583750f1a 0x109c26e80330072 0xa5c15981b70856) (w 0x94e748818b0d16 0x17641ba878d0f5d 0x10c4019803907a6 0x6dc34984dd084e))) (q (q (w 0xadc18b86cb1d82 0x3704748818b04a6 0x306c25d853b0a6e 0x3ada0dbc499097a) (w 0xa5c18f82331da6 0xaec0f481ed0d1e 0x40c880150572 0x12f460d853b036e)) (q (w 0xf420dbc4990976 0x394a129c39d00ae 0x14ec28682b38f36 0x1ac75981b699db) (w 0x3acc24c8ee71d7a 0x1c5c77541b780d6 0x392408084270862 0x1b2c760869309ba)))) (q (q (q (w 0x14dc29d818b062e 0x12f44838c1b056e 0xa546688edd0976 0x6f42ec44318932) (w 0x3af4218806a8d97 0x6de0db85e9036e 0x137451783c91d2d 0x10c61ba87170196)) (q (w 0xdd4517c78d0e8d 0xcc01c83d31a7e 0x4215842709ba 0x34fc01c84dc9b83) (w 0x29a43a3839d00ae 0x37060008dc10f36 0x21c274bc69d0b81 0x1702759c86b0dee))) (q (q (w 0xa746dc4eb78bda 0xe9c16784dc853b 0x641b5801503d2 0x1ebc14e86930e2e) (w 0x7a214ec5630932 0x34ec38b8019002a 0x3b4e31681ae9d83 0x3ada773c2670cd1)) (q (w 0xb2c3494eb78b42 0x7742ae806a9dd7 0x2ba610a8ae89ddf 0x3bc616e82eb1019) (w 0x205a14dc6b90535 0xa72779c17702fe 0xa767608795037a 0xa72760cef11045))))) (q (q (q (q (w 0x3a8c76a879b1b82 0x158c2b081b70932 0x14ec35a81dd00d6 0x236c25e8ec1053b) (w 0x209c0db823b0932 0x3b060ee8ebd03ba 0xc9608283250e55 0xd4a395cdb70eb5)) (q (w 0x99c1924ef182de 0x7b426e825104b6 0xc00c80150f6a 0x14ec25e8dc119d6) (w 0x6dc7608c1b0976 0x12640ee823b00d6 0xc5418e8e4884a3 0x7b4033816e864b))) (q (q (w 0x1b4412d821706a6 0x1a4c75c832519da 0x1d5439f87890862 0x3a8c3cf8a690e92) (w 0x370412885630d6a 0x306c25e823b036e 0x12ec29d8ceb00d6 0x9460ee8ec10932)) (q (w 0x126425d829d0979 0x9460ee8ebd04a2 0x8da14ecdc90641 0x8e40f342379a22) (w 0x8dc3af4321846a 0x1b2430b8693053e 0x2b8211bc59d0b62 0x16b411b43258d92)))) (q (q (q (w 0x32c14e84dd0da2 0xa762ce8693053e 0x79c4b882fb0ebd 0x1b442d58321038e) (w 0x137406583250d26 0x1ad4002829d1b32 0xbf4150429d8f36 0x16ac2d686930da2)) (q (w 0x1ddc14e87171d22 0x158c35a8ea30eaa 0x14ec25e837106d2 0x1ac24c88db0a1a) (w 0xa7612881dd036e 0x143cd82371b31 0xc946e786d0846f 0xc8411b84dd0196))) (q (q (w 0x63c72942378d6a 0x1e6c24c8369046e 0x14341288b490ac6 0x126425e81dd00d6) (w 0x1d6211bc29d11b6 0x16b434986d1062a 0xdc44cb8e910b56 0x1ad43cf8237097a)) (q (w 0x126446d850d0ac6 0x9445a481b700d6 0x2d5a11bc1dd053a 0x36641b48cb5031e) (w 0x34ec26e81bd0856 0x2d2424c80050202 0x1ac2868251046e 0xb34192429d83ba)))))))))) (q (w 0x1b4410c8b2e853f 0x16c434389970ee2 0x10cc26e8171053e 0x1cec76a842b084e) (w 0x1ac24c8e91132e 0x8ec0db8537046e 0xdc446d829d03ba 0xdbc25106d2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1992356458997280194564),(13,62871669684270893737582734),(17,66800826099900788803485832),(53,756656420283916329),(61,8560068465856640852101),(62,7969916788280344584325),(70,900812294652559497),(71,116560313385109),(76,8412530502476195242009),(79,1107986125592780823),(87,67102983830884593691656326),(91,5192923324204900820963013023760534),(93,892127817239097803535266416473704962937896964),(96,42041724001879494541936253008205717640),(99,68725181653069),(111,7748447747163028619411),(119,1071984270166769830),(121,55531042119757),(131,3172948079714691497988),(134,10268893316),(135,100615582834820),(147,9076838537839242788999),(216,1049447026616762533),(219,37782141979269892944502820),(239,4058770141607484596265),(257,220455974060076),(270,8892402627796626940069),(273,1153051809688166560),(275,143617669242663352779558404100),(283,562997787881816105),(285,756652571858640921),(296,54981420556329),(297,391853304319385607),(302,55529699713069),(304,292766964148019217),(312,33853944789827131569438764),(313,106115355779241),(319,591805464962424588981524570308),(320,8302034750497363517593),(327,77380144857964063808102545),(333,563003834994483255),(334,4612104901027193757715),(345,405366852517634092),(350,102266796662933),(383,15053047628335000698926),(386,508963389318750249),(389,1108009767241474203),(390,563017031214342189),(402,37782953708079925550424114),(403,106115557138606),(406,4169450593401734242312),(430,563003286044188704),(446,8191327264457543311495),(457,574473094970082798742581878982),(476,999917878962151559),(503,12396716470724299653136),(505,224306412503116),(517,77380587498732848476881044),(521,4868332964281059952614886513688712),(524,108313439215748),(535,4058707082415199346758),(539,62128246087753),(550,8781650092015966797969),(561,563003284902903825),(577,8523395679932774531204),(579,123709689569425),(584,8191327264458348617881),(594,14757823148216879308818),(626,999917878962077846),(629,1013428127551529110),(649,74357129233564152391417988),(650,999917878961578119),(719,213861857525859),(723,68725584339004),(724,4501496501875354517541),(734,7859218307238809895077),(754,68726255394893),(756,55529028624425),(791,8449626711987856973988),(818,1085491219885859022),(869,495452588557656105),(875,68725651497020),(887,61029472682034),(895,1819489987478298665),(899,213856219611140),(900,74356280534697630130487383),(901,216055242866692),(902,1787951593732325385),(903,9335097462319832473764),(904,213858904293420),(905,222652312633348),(906,3318039),(907,224851335888900),(908,59380406575172),(910,3252489),(911,3318025),(912,33551455035462749084246022),(913,1432205708694601782),(915,12953264180),(916,3186967),(917,302088200883751101919889047596),(919,1153060608666992819),(920,3350807),(921,3318043),(922,3350811),(926,3318049),(927,3350817),(929,3219749),(930,3252517),(932,3350821),(933,3186983),(935,3252519),(936,3285287),(938,3350823),(939,216057927548972),(940,14646976032994075500562),(941,217707194990636),(942,17531416866987303042596868),(943,222105241501740),(944,224854020571180),(946,77380587498735597255950484),(947,9076870067985376272585),(948,213861052039244),(949,216060075294796),(950,220458121805900),(953,174276485693484),(954,436900846203625504),(955,3350845),(956,3187007),(960,3350847),(961,77380587593325485431103688),(963,3320765255824458498092),(964,3252549),(965,2515266407878315379145049138307076),(966,3318085),(968,74357498236005667501957255),(970,3252551),(971,3318087),(973,222657145061452),(974,14647120165776485146642),(975,217709342736460),(976,218259904036963),(977,224307217989731),(978,216060880781411),(981,3285329),(982,3318097),(983,222108194734179),(984,3219805),(989,3318109),(991,192970331111500),(992,454910296507981865),(994,59380406329385),(995,9335065928324669931654),(996,138542827675701),(997,2213848004917117108228),(998,2213848004917117394950),(1000,8892362091552025682056),(1002,3285357),(1007,8560329705973257527462),(1010,8560329705973257527465),(1011,77380587633869427754893516),(1012,633901773527669425848832401556),(1072,12952436760),(1118,463922444504809545),(1119,463924093772251215),(1120,51682885672982),(1121,74357830281905344559374511),(1122,4026982453),(1123,463922444504735766),(1124,105559626096665),(1125,2140070034720277184516),(1126,1071984270166614182),(1127,47832447057945),(1128,117108257235078),(1129,123710025089228),(1130,15101321420),(1131,51682885394454),(1132,77380587570808037050065044),(1133,6174728277),(1134,8389361724),(1135,84122774159492),(1136,7969952822025367494789),(1137,999917878962102407),(1138,119859049816219),(1139,1134995625105686592),(1140,84116934918184),(1141,60480052568134),(1142,8006697660041149349940),(1143,8117540287063797440665),(1144,113260906021007),(1145,8302007694811517321352),(1146,977365238222061640),(1147,977365238222078024),(1148,55530907795492),(1149,8597047484457519939624),(1150,8707894651363880632489),(1151,35187996295192),(1152,74357498236005668642955430),(1153,8523364151435908554902),(1154,8389509214),(1155,3691421732),(1156,9076811512942943682583),(1157,7382745171),(1158,68726725288021),(1159,8302007727800893153481),(1160,7969961829224622252167),(1161,8006706667240404090934),(1162,84122639433780),(1163,12953264168),(1164,10268180520),(1165,30240126607365),(1166,8117540287063462060180),(1167,77380144799410671112683673),(1168,9445872508951536042172),(1169,3320765255823988736044),(1170,9445872513898734166197),(1171,12214247460),(1172,990910129817165977),(1173,5839167556),(1174,55529901023268),(1175,9445872497403912134830),(1176,11342651446),(1177,10268098600),(1178,8560262140434176327816),(1179,15089679859869974413318),(1180,6641553030194527731764),(1181,1153060607592603709),(1182,1013428677844189334),(1183,77380587593335931865440464),(1184,1139534415481462938),(1185,77380587521269540660576461),(1186,5704810547),(1187,131407076188334),(1188,8043753310768959438996),(1189,62129319985222),(1190,62129320009798),(1191,77380587593332631719485609),(1192,7969898747490334834833),(1193,97317584117820),(1194,508942496047562769),(1195,8560320698775009566884),(1196,9076816018191838306482),(1197,5570527285),(1198,33854018585810625662386222),(1199,33854018585810625662386241),(1200,108307264643142),(1201,900803498021822473),(1202,3320765255821304053764),(1203,2140029502323630850052),(1204,76171182117838041390874820),(1205,139100905971886),(1206,32989040255012),(1207,50583642480708),(1208,68726255132717),(1209,53332153090118),(1210,9335097462319832735940),(1211,486444291267928132),(1212,9224412492627606724791),(1213,454892702644117542),(1214,8389492828),(1215,6644473924),(1216,7969898772232433369169),(1217,8412616123095850721344),(1218,1153027619291398205),(1219,1153027620096835617),(1220,4169401060404647960601),(1221,100067437764742),(1222,562985691106377760),(1223,436896997308817433),(1224,563017031214440493),(1225,508960090515308561),(1226,8255144021),(1227,218254266122244),(1228,50583239565348),(1229,9445602263833211363488),(1230,9445818460804647608401),(1231,184665178586136593),(1232,328801260268757017),(1233,8412616116498780954676),(1234,68725651284021),(1235,201764276387884),(1236,10133700633),(1237,8412616117598292582454),(1238,563017029805252677),(1239,109962437271561),(1240,508960089106333704),(1241,4169401049959085973529),(1242,8254881845),(1243,68726725247061),(1244,67627213692996),(1245,10804731912),(1246,454910296977907782),(1247,46733808017444),(1248,756683907134595081),(1249,247715573369208839),(1250,1126003273486491802),(1251,36876370028337545041420332),(1252,30240126844950),(1253,8560320698775009263749),(1254,563017031214735452),(1255,3726571094801937383449),(1256,963862685744357416),(1257,9224480046622218576019),(1258,8523260544995784310824),(1259,131945757810729),(1260,62870046267194771252543621),(1261,292766963879641105),(1262,8302025743298780012704),(1263,68010194893611054185111712),(1264,1044961022799282285),(1265,972895731307806868),(1266,250093509938992619872183500836),(1267,328789163828887577),(1268,495452589698629654),(1269,508946894765105169),(1270,7674638264415596716168),(1271,67077793439838),(1272,74357239914028594649227462),(1273,8523409192380991725769),(1274,972895730301067411),(1275,900799093062967305),(1276,60480052568102),(1277,77380144848943668064821359),(1278,131957435981998),(1279,4095641104608263618604),(1280,56630419439654),(1281,8781695141208258961583),(1282,454903699236519941),(1283,67627347927110),(1284,77379554481080115515695264),(1285,77380587521266241387438240),(1286,626468994951359375908892221589),(1287,9445746394417134698656),(1288,77380144799408473029337248),(1289,563017031214735420),(1290,9076870067985173766183),(1291,508946894630821896),(1292,508946894631018513),(1293,8892371075659052998801),(1294,463926292795432998),(1295,56630687752199),(1296,16040018014),(1297,14832083004),(1298,9076811516241478590614),(1299,463922444504735782),(1300,9445872513900143747260),(1301,1080990368634101844),(1302,8855401035659521876039),(1303,2662693),(1304,9076843046387410083975),(1305,7969952822025031950489),(1306,68727060881502),(1307,887253111956381721),(1308,968391031027835033),(1309,77380587521266241387331744),(1310,8302021240249378193558),(1311,8892371100950437871782),(1312,360328106927792145),(1313,508966136420106257),(1314,495452589698654246),(1315,7674750854956036792455),(1316,70126220906302428157116551),(1317,62129655570480),(1318,9076816013242291151026),(1319,56631627399206),(1320,9335043396576530505822),(1321,8855121781692070961176),(1322,30225949719762040749342724),(1323,8855391997672062066729),(1324,72846304040972138493051015),(1325,8855337954475728314409),(1326,8855464055267173736489),(1327,8855337958878606925848),(1328,9335065929974743187604),(1329,8892375604550803497161),(1330,139101174472878),(1331,9076870068535266418886),(1332,30226466255621554296102916),(1333,1130533264211607716),(1334,77380587570812985120686244),(1335,9298185943824139460677),(1336,463901000940683272),(1337,8486403092793753395252),(1338,14647138180724011745284),(1339,1080990366486618164),(1340,77380144799411771899838671),(1341,66498890031610683836121220),(1342,42540427933789595742189732397735125202),(1343,508929300297359377),(1344,454896551270432809),(1345,990909030103941189),(1346,4612194980714980483113),(1347,972895730905170070),(1348,3136320334185749331972),(1349,508960089106317320),(1350,508960090381459488),(1351,1080994217999302821),(1352,46733808074805),(1353,68725651243061),(1354,31131979875570177766735876),(1355,131399223705648),(1356,4575067281746565644332),(1357,106115355779217),(1358,1787959290313760772),(1359,508963389520142377),(1360,609139043400997661833436709030),(1361,328785314934104086),(1362,14905473675745324285998),(1363,1837530776884428881),(1364,1153054008711544977),(1365,34155733477832071730741252),(1366,40134926139417),(1367,15053052131384536842321),(1368,175375997321260),(1369,508967237811044429),(1370,68725651243067),(1371,2361457992901419450412),(1372,3173083187703512612868),(1373,37782953708079925550268453),(1374,972895723387936791),(1375,65289669037080275546341511),(1376,508942496047636512),(1377,75319768064036),(1378,1153060607593251003),(1379,508960089911697440),(1380,7121280982050014674960),(1381,9335025395928628043977),(1382,1026926828717899792),(1383,3173083196499941277700),(1384,12953493558),(1385,37480722248671019093557292),(1386,59929558425677),(1387,302086689357514680561196957728),(1388,1139543209829433489),(1389,633901772789619494721535385668),(1390,4169419068205819101221),(1391,1040453574143418569),(1393,10805764121),(1394,53332421550148),(1395,53332421550112),(1396,5963280981679716535897700746731526),(1397,161085299392611),(1398,4501460462632102674469),(1399,633901773896658352168154661036),(1400,3136297815087563980804),(1401,999917878961037335),(1402,90716957876292),(1403,118207634522244),(1404,14429642884),(1405,30224768984008543076139012),(1406,4575211414528975290444),(1407,70126220906306276918108296),(1408,1572919),(1409,56631425687559),(1410,118210855485512),(1411,76472675504756587238244432),(1412,56631627014151),(1413,59380540940324),(1414,15089684372816524361732),(1415,3726625152843020312601),(1416,247725470047715335),(1417,130299712094288),(1418,1432212305764335662),(1419,1842039871855050798),(1420,138553499295951),(1421,12147228726),(1422,139100905971776),(1423,224853819244588),(1424,58035376132517817715196052),(1425,9445872508951535780027),(1426,62129655570512),(1427,68727060865084),(1428,117110136283270),(1429,33853465129440271045066768),(1430,33853243727977340482420752),(1432,990910129817288852),(1433,37480832969667857997201457),(1434,37480832969667857997201452),(1435,1135006620221620248),(1436,807167736690847856388574085126),(1437,1153060609606778989),(1438,167679415926828),(1439,33852284393686771224117264),(1440,118209782145156),(1441,9076838516396282527879),(1442,33852284380175972341948432),(1443,3726656680789526233092),(1444,68726255427661),(1445,8523395679932775022793),(1446,360328107062009881),(1447,981902929958609095),(1448,22542136057873),(1449,9076798001594171465878),(1450,108312969494662),(1452,22542136057861),(1453,53332488609824),(1454,1837521980522930254),(1455,1992482575181888716818),(1456,30528919148021337955934233),(1457,463924644199129120),(1458,463926291520200745),(1459,106115557138556),(1460,67076719501344),(1461,11953868506667541897220),(1462,59380540940356),(1463,2029367050631890780169),(1464,475422778704764485921533329460),(1465,55531578957860),(1466,1108003718115508390),(1467,118209782366374),(1468,436889300592959505),(1469,454889953395154949),(1470,1040449725718405270),(1471,7121262964898364047376),(1472,9445872513900143411373),(1473,14610325770565971460142),(1474,77380587633869974691815598),(1475,108306794856456),(1476,486444289656987689),(1477,222657614962764),(1478,217709812637772),(1479,122610177990860),(1480,14967038156),(1481,132504104681649),(1482,436900845800595473),(1483,9076798001593969721415),(1484,9076798001593969074199),(1485,609136625549340423124380074134),(1486,968391030020956309),(1487,968391031363379333),(1488,70125667467949770584162437),(1489,68726725247067),(1490,562985690770808864),(1491,8523395679932774949014),(1492,8560262142083443769477),(1493,7969952822025031950483),(1494,66801010733996155004666020),(1495,131957436063921),(1496,463924644064911433),(1497,563005485335814217),(1498,132503634845865),(1499,1067478469435760772),(1500,12027664488512367419431),(1501,13466573575556983988228),(1502,277331515718200808123054522372),(1503,8560081976655523119113),(1504,463901001544548359),(1505,2089231806845254059076751080964100),(1506,56631426162767),(1507,109406776270916),(1508,55531511914501),(1509,563017030878896181),(1510,1013431426489106636),(1511,33853944789819433645621292),(1512,77379554490087314904653984),(1513,9445746394416597770400),(1514,1035950524204638342),(1515,905307647540011140),(1516,9335178533710866424028),(1517,9335065929974743072916),(1518,9445872513900143747292),(1519,55531511914569),(1520,454910296508121096),(1521,1108009217821393049),(1522,74357129233564152391721113),(1523,83019436843090),(1524,508960090515644448),(1525,508960090381033489),(1526,508963389319012425),(1527,972895730502000735),(1528,130299712036912),(1529,8892375604550803300525),(1530,68725986992188),(1531,508960090515800137),(1532,1062977070912282788),(1533,100615448576132),(1534,12282159236),(1535,9076770979996407218326),(1536,557139516457718221803860828308),(1537,62128715882575),(1538,37480832969667857997201445),(1539,1842020078028251140),(1540,232759931426677612220204130308),(1541,990910679707459780),(1542,53198824209243672341971077),(1543,8449622216635707965641),(1544,508946894630887441),(1545,9445872506202488479932),(1546,7969961830873688367239),(1547,59380406591556),(1548,77380144799411771564171424),(1549,6376087637),(1550,391858252256043033),(1551,9224480049372071608498),(1552,68726054076466),(1553,990910679573217413),(1554,53330676228118),(1555,549493036112338997),(1556,9445746397716005191833),(1557,8302025742199402438809),(1558,77380144799411771899830473),(1559,76473450434700800018350225),(1560,74357719601440902302261449),(1561,1013423727357198486),(1562,8781695141208057897161),(1563,1085491219885859020),(1564,75321446023236),(1565,77379554490087314904318102),(1566,8523368657784919343254),(1567,70126147096801536703266948),(1568,633901773121805020831254225044),(1569,8449581680390569533588),(1570,505138779740014902056903049349),(1571,77379554490087314904318097),(1572,9076770979996205965462),(1573,436899747228819481),(1574,972894631594926228),(1575,8302007727800557535380),(1576,9076798002144061571207),(1577,68723839262773),(1578,131957436178606),(1579,9335137996365948010660),(1580,9445746396616224137297),(1581,9335137999112780685444),(1582,391843406298685448),(1583,1139528917520589001),(1584,70126220906298579530875015),(1585,76472860125378542650794137),(1586,123709488177287),(1587,77380144848956864553558185),(1588,8449599696438547783828),(1589,8449599694788474871961),(1590,9445746396616225063065),(1591,8449581680389965119635),(1592,1044962122512498852),(1593,9335178524913699397813),(1594,1153060608667254995),(1595,9445872495206566863053),(1596,8781695141207319584934),(1597,77379554490087314971697305),(1598,508967235931734033),(1599,508967235931873297),(1600,1135039063399170237),(1601,508967236401635369),(1602,562985691106394148),(1603,1040449724912705683),(1604,8892362086054467592393),(1605,1062977070777794597),(1606,77380144848956864486310063),(1607,534855084371945943980223701127),(1608,1031445275377049801),(1609,9076798003793396162710),(1610,1108005919353659542),(1611,1062977070777917636),(1612,1031441426146336915),(1613,37936372719621),(1614,9445746397716004733009),(1615,9335137994716412084412),(1616,968374537145335958),(1617,9335065929974743187652),(1618,1139548160517439581),(1619,30830006738141094351265798),(1620,71335072983970160288530573),(1621,1126003273486450835),(1622,9445746397716005126337),(1623,423386197419933718),(1624,131957436039345),(1625,1837528577726980174),(1626,405366852517552172),(1627,71335183677961894102401192),(1628,88859848212345678522023942),(1629,1040457421293019305),(1630,292758166242902020),(1631,29319919473868721944207383),(1632,959366236768223379),(1633,901253294632539205489865859109),(1634,123709689569481),(1635,563017029805056045),(1636,2545920927288229289990),(1637,33853944789819433645621285),(1638,16617114660564635238629881849370001412),(1639,563000534513369133),(1640,391858251249369095),(1641,12027736547755672788998),(1642,436900846270357521),(1643,60479448473622),(1644,563017030409134125),(1645,9335065929424987136153),(1646,9335097462319832539309),(1647,1031442526463664276),(1648,118478493701241618152095750),(1649,9335178530961012203570),(1650,490936345016475718),(1651,1067469673342738564),(1652,68726859505751),(1655,9076798001593970114583),(1656,40878466961410820634091620507504132230),(1657,8449599694789079015572),(1658,8560320698774741164228),(1659,77380144799411771899855008),(1660,7674633757517434462344),(1661,9445746396616225054880),(1662,53332488675360),(1663,12839492372788973043793),(1664,77380144799410671918325920),(1665,436896998047211552),(1666,114905475432480),(1667,122609573044256),(1668,954875284611965093),(1669,77380587593332632860598448),(1670,77380144799411771630887057),(1671,1010189298707611369461237751830),(1672,2089311044680134223620899460161575),(1673,55528894382085),(1674,463893304023654407),(1675,463901001544704022),(1676,1153060606586691772),(1677,77379554481080115246923921),(1678,47833453633555),(1679,463918595274121235),(1680,279807395833746119963223048196),(1681,495452590436966473),(1682,495452590638293065),(1683,544757998046121431976292982854),(1684,47832447000584),(1685,9445872508950931742893),(1686,139103322218702),(1687,77380144799411771899814089),(1688,6644531285),(1689,423386199231766547),(1690,17115717215089039464917264092310323204),(1691,508962289807368260),(1692,508962288800735305),(1693,47832447107091),(1694,563017029469773901),(1695,88255274414892394825711620),(1696,423386197419933721),(1697,110016824881920225047052356),(1698,563003286044188752),(1699,53332421533776),(1700,1139534415213011140),(1701,307043285955912527111399260236),(1702,1040455223477985427),(1703,279804977871408416812245041188),(1704,7382720599),(1705,30830486416546749686530052),(1706,3505273228957730586668),(1707,4027015221),(1708,77380587633869427217891501),(1709,1022438075987951764),(1710,53332622811168),(1711,30829305680793252013326340),(1712,37480131907821365780660300),(1713,9298059812248247607377),(1714,21762140573662811898560516),(1715,17531416839961858464342022),(1716,508967237542551600),(1717,436896997912944708),(1718,495452587550883862),(1719,495452587550908438),(1720,999917878961954963),(1721,55528894382121),(1722,1153060608667254963),(1723,14161494171),(1724,67103352950413652806238343),(1725,3542193746401240399948),(1726,37782363340203725060235317),(1727,67077793480783),(1728,55531042127945),(1729,47834259382345),(1730,105565801316527),(1731,454899300049502253),(1732,1783478785128718412),(1733,222854899623056136557652131844),(1734,8117526769666905809044),(1735,990909029500002437),(1736,68725986992210),(1737,454892702644117512),(1738,9076870068535266394247),(1739,391853303446970393),(1740,30830929165428868883472390),(1741,3800484190580187258921),(1742,463901001410486280),(1743,436899746758729745),(1744,29017540449518823783596048),(1745,309519165997544756920166334510),(1746,3800452665381587591193),(1747,216195324652494865),(1748,68723436609589),(1749,1071984270166507591),(1750,1013431974902284430),(1751,589329282504676333603024257111),(1752,391843405828792327),(1753,391851654179504153),(1754,549493036447842323),(1755,14647264289761727758386),(1756,53882445774898),(1757,423386199232012307),(1758,328789163828887569),(1759,108312298430598),(1761,9335065929974877429893),(1762,1328595429071634469),(1763,16782821947026167265237107175562993670),(1764,55531914371117),(1765,1842007985816510510),(1766,31131795439656287464644612),(1768,3800484189480675614761),(1769,238717171281231877),(1770,161082346160172),(1771,68726725238869),(1772,999917878962077849),(1773,328789163828871193),(1774,4501446958981254275122),(1775,1035941177416278183),(1776,486445391383273513),(1777,8389492796),(1778,508960090045882400),(1779,162179173105668),(1780,309518561313305554164793163820),(1781,11073454133),(1782,53332488675408),(1783,508960090381541449),(1784,34156176249234388490338350),(1785,14160724053),(1786,1035941177416278159),(1787,14647043587536429703177),(1788,17531453733450004876681220),(1789,810742502202318997),(1790,563003286044237904),(1791,68723436593188),(1792,67077122302031),(1793,30226244885681618611650564),(1794,454910296508039221),(1795,8302025743299115614368),(1796,68725584339012),(1797,563005484866117705),(1798,25993897608793307228454916),(1799,68726725025851),(1800,454899299512557576),(1801,454911396824932377),(1802,454917444138770437),(1803,463926292795170823),(1804,436891499951816712),(1805,1787959290783539204),(1806,508958440778506319),(1807,29017540436006924584230928),(1808,8389091381),(1809,40134926082070),(1810,563017030879060045),(1811,6815127335798129937043953392230409),(1812,62127776325680),(1813,360328106927792153),(1814,26391433519112),(1815,143617668984422448746939432964),(1816,490945691066671136),(1817,423386199433338905),(1818,3800452665381587591190),(1819,68726725271643),(1820,68726724976693),(1821,13429788191944442781740),(1822,1783487582295244844),(1823,27203708975711765798461486),(1824,62129789599789),(1825,4575224926977527496780),(1826,4575224926977527496773),(1827,436895898468458528),(1829,30829748429675369062522886),(1830,563017031214809165),(1831,1013431976379195575),(1832,12282404928),(1833,27112513580),(1834,12684025909),(1835,270245117787709446),(1836,65287897906426778783719559),(1837,67627347927078),(1838,62129319952422),(1839,4575080794195117850668),(1840,6913015855),(1841,508950742452011053),(1842,454910297179234340),(1843,8191250673024153862279),(1844,77380587593330982452273328),(1845,3154452488),(1846,47831507476487),(1847,88859811120683203371794438),(1848,240188478356786131135161884676),(1849,62128782958640),(1850,92369177993301),(1851,250090185208480710356770168855),(1852,62129655373895),(1853,15089828495700107870212),(1854,38552277361872608571644550915801882760),(1855,133713544022730623951749398534),(1856,8389255239),(1857,441403896880578610),(1858,2619680866042317520900),(1859,68725315878991),(1860,22541666271239),(1861,4888635183343634662821144357437576),(1862,1567320846489067599),(1863,67076786634811),(1865,1153027620096704561),(1866,869278294590521368),(1867,1130533264413204676),(1868,16845226078),(1869,9335115471767988977758),(1870,1031423831544316038),(1871,3763586205431351590988),(1872,68726724984891),(1873,1837537373819953237),(1874,1837520880608591948),(1875,274745968568901640),(1876,30225949715258441121996806),(1877,508958989997170729),(1878,37935298846725),(1879,450407797197316118),(1880,33551491978487742350098473),(1881,9482765964655509372982),(1882,106113140178996),(1883,1085497268072390852),(1885,1842007435859378222),(1887,35737685041193),(1889,1783487578738401321),(1890,72846304040972138493558980),(1891,222105040175148),(1892,224308627095628),(1893,490917101146767368),(1894,13429788191944442880044),(1895,7305658333200229924999),(1896,1139534415615606988),(1897,76473302878739515617616004),(1898,1783494178157273166),(1899,110016824881920223570468905),(1900,9335137994714801275044),(1901,30226281806193013062418436),(1902,30240126869509),(1903,77380587593330983257538613),(1904,139105066926284),(1905,1157564208629153856),(1906,1842001388075270148),(1907,508966136890007593),(1908,463922993119551529),(1909,549493036112338983),(1910,495452588557590569),(1911,53332153114665),(1912,87046201079882417162092560),(1913,106113677393944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690492,get4 s2690492 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690492 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea10cc68b0da1 0x10cc0da8171046a 0x3b543ad8091084e 0x1ac4cb87250e76) (w 0x77411d85371692 0xda41b888db053a 0x6dc2d5829b031e 0x24624c823704a2)) (q (w 0x40c26e842b1969 0x12640db818f0122 0x143412882371692 0x12f40ee806b11b6) (w 0xcfc11b40918932 0xdbc25e40918122 0x24412884991c86 0x158c46d850d1dde))) (q (q (w 0x1fb2035c1dd00d6 0x2082048c82702f6 0xa5466840bb80d6 0x6de0bf882e82e3) (w 0x57a11bc03307a5 0x32e2054c1130152 0x16b40ce423b9606 0xa6e34582b484a3)) (q (w 0xa7617082df1ce9 0x31c214fc7610f45 0x173c0e242a18be2 0xc4c18c875e859b) (w 0xc8608f800e85fb 0x1fb214dc29b0da5 0x18ac1fd443182ca 0x164c5058ed08d93)))) (q (q (q (w 0x20ba3dacbd30e4b 0xc644914ae182f2 0x2d5e7098eae965f 0x2d5a638c4050979) (w 0x20ba5abc80b01fe 0xb343494cd18a6e 0x33ae2ce8cb8859b 0x33b614e82e910c5)) (q (w 0x370642782e310a1 0x3ab425e4ced99da 0x26026e7c499180e 0x260609b858500a2) (w 0x17dc1b88d3510fd 0x34d643a849911f6 0x1bb2709c16b1325 0x25ac3744e49844a))) (q (q (w 0xa7614e88249ceb 0x3a4624485ff0d05 0x22a2756c0191db5 0x1fb275cc8ab1976) (w 0x373c5ae41838306 0x199a6e7c1690b06 0x8e40e2463b8c76 0x3a5674a880e9d7b)) (q (w 0x21aa760cc071d45 0x9fc7484eef82fe 0xb3213fc28d0bfe 0xb3616986f1068a) (w 0x2d5c748c2e9104d 0x1eba5abc0bb19da 0xc0419286930b9a 0x1ad437a82fb1d42))))) (q (q (q (q (w 0x1ac4748b56864b 0x2d5e008871691d3 0x362a676c36b0979 0x83c1a94d8b86d6) (w 0x206c65d88189d43 0x3bde20083d49deb 0x208c474833f0539 0x373c0b48774853b)) (q (w 0xad23bac49909b2 0xc3472948e9842e 0x11e42ca4dcf8d6a 0x1bdc4414ef98dee) (w 0x15847224efb8dfa 0x942722c55d0ac6 0x1b4415d82170032 0x18fc33142518636))) (q (q (w 0x1ab40e682da9dfb 0x1a3c65c887f1dff 0x3f400c82b90526 0x3abc07a84d71d82) (w 0x1ac12888ff16c2 0x1d543a4855d053a 0xb8c49586b51d46 0x1d24722892a8e93)) (q (w 0x1ac410882511b6 0xc9412883468e93 0x1dac3cd87450ef6 0x1ad469e85331daa) (w 0x241421684bd047e 0x126425d849909b2 0x9463a4829d00d6 0x1c18c82990e55)))) (q (q (q (w 0x1e2c1a086bb1992 0xdac19d803b0932 0x3a5a003c39b06d2 0xc965ee85fb0c3e) (w 0xd0460382ff1aa1 0xda41b580070f16 0x85c33442ff8736 0x32f41a6834f0576)) (q (w 0x1c17f80f9026e 0xdac1e38d830792 0x230424c84d90076 0xaea003c29d0e92) (w 0x3b6c09b8019069a 0x126473b80f91d52 0xfea17fc03b080a 0xbfc40343c98ade))) (q (q (w 0x13642bb829d000e 0x1e3a488c10932 0x354a395c2e3104d 0x21f41b88d211cf2) (w 0x203c07c887f1976 0x136401d8395053a 0x2c5a3c5c8c10932 0x39744f783f30472)) (q (w 0x10143c583a1162f 0x1d2424c84d91256 0x1d5c3bd83468f17 0x944003872a96c3) (w 0xae2003c2e71256 0xc646644251833a 0xe84202879b1ca6 0x302477a4cbb8076)))))) (q (q (q (q (q (w 0xe541cd8eb90a5e 0xda424c84d91b06 0x205a690c40506d6 0xd3466442ff85fe) (w 0x32ec6cc84250b0a 0x101417f852f0eea 0x230424c84d90076 0x1dd6171887a85ff)) (q (w 0x3a2c0b380850fe9 0x203c4408d351302 0xe541b084d1096a 0x230424c84d90076) (w 0x1014035882905c6 0x14bc25a84d10a06 0x24ac69082ff0eea 0x1d2400382e7053a))) (q (q (w 0x140c171878a8a07 0x348417f87750a5e 0x24ac00382e7053a 0xd1a003c8250e92) (w 0x236a17fc781052e 0x672003c0bb000e 0x140e15b80bb842a 0x1bc43498d810f45)) (q (w 0x135c1cd82cd0eaa 0xf3a3a4c2950932 0x362c1f984018802 0x137467681010e2e) (w 0x12640b8806b0e92 0x158c2b0829d000e 0x1a4c2e783a68e93 0xb4c3a986f10f2e)))) (q (q (q (w 0xb362b184d7059a 0xae4202801912c9 0xb3426e8101097a 0x1ac2b085630e92) (w 0xa7424c8171052a 0x854465406b800e 0x332415c82fb0032 0x38cc46081011256)) (q (w 0x12640b8829500d6 0x126425d8007053a 0x1ae5c9835e800f 0x8fc0b8c21b156d) (w 0xb360d1870e853b 0x3be23a4c64b0bc5 0x10442ca47758ade 0x230632686808f17))) (q (q (w 0x2f72465c403079d 0x18dc50348db8dee 0x32ee316820a9303 0x2732664c415071d) (w 0x339c2e149b99372 0x10446364ced8b8a 0x3bf2636c7e70dca 0xac6734d21846a)) (q (w 0x368a673c5c50b86 0x12c7334d358c1e 0x19a421486629a7b 0x2f1e2278bc69b07) (w 0x368e310837b0b91 0x3bf2719c3af07f5 0x1540994e4584ae 0x39de54b85e29ccf))))) (q (q (q (q (w 0x253273cc63501dd 0x645484e8b8736 0x3abe34b85c49d47 0x3ae629d85331245) (w 0x16022d5c5ab0979 0x12142cc4b399672 0x3b5624086849d83 0x3bd6028839507c9)) (q (w 0x259a780c4790ca9 0xe5473c41c18382 0xae418c819c92cf 0x37540ce4e79856e) (w 0x12ec1b88e709bab 0x1dca738c499097a 0xf3a3b9c323068a 0xefc2f54f03889e))) (q (q (w 0x3c1e02c81369e0b 0x82a784c8f105b5 0xb6c35282a90e92 0x3ab415d4f0b8d5a) (w 0x3a5c3724ead9522 0x397a74bc62b06f6 0x3c3e17d8f0d842a 0x390a73ec0851cf9)) (q (w 0xd443344e4388ba 0x3f41d189e89e23 0x37166e281c49e27 0x1362113c191044d) (w 0x93c0f64ee99dd2 0x3c5e2338a409e2b 0x24ba4cfc167133d 0x9e414286c115de)))) (q (q (q (w 0x2d42142c35f1536 0x1d3c7614aef82ce 0x1ed278cce6f03da 0xc4415d47b59dde) (w 0x3c767778bd29e37 0x1ed678e88d30f69 0x234e15d893b0f89 0x33e249dc1d11e15)) (q (w 0x8940d74cf9810a 0x170476985c49e3b 0xe0c0d685c49da7 0xfec23a86849e3f) (w 0x170435f8b9306f6 0x187c5148b230d3a 0x3c8e37c88349e43 0x2392792c919100d))) (q (q (w 0x3c9e0af81570ad2 0x27ba790c5f91e41 0x12247344f298d0e 0x3b6e14c8eda9cd3) (w 0x3cae48380bb1189 0x2e4a61dc56f1875 0x3d47854f2d9646 0x25d61bd89749e5f)) (q (w 0x82a798c1d5001d 0x230c3768f338c4e 0x3cd6374869d0d82 0x30c279bc27d13d9) (w 0x90433e4c318c92 0x6cc4b34f398492 0x1bd419d89fe92cf 0x1b04461820a9e77))))))) (q (q (q (q (q (q (w 0x17b45fc4f3d8d3a 0x3a6674c86e897f3 0x11cc79fc56f0b1d 0x18c0b281369e83) (w 0x1b9434e8cb69e87 0x3d1e1a087cc9e8b 0x2b4a7a4c2270569 0x14c09a4f4b8806)) (q (w 0x164c50588d49e9b 0x3d465e98d2d1e9f 0x3d4e37284110fcd 0xb6a7aacf4b1905) (w 0x39243874f5783a2 0x8942e3470f8c5a 0x3d6602b89b09c93 0x17127adc18b0569))) (q (q (w 0x1fc1c181410052 0x3d5e3568f569ebb 0xc3c06e85270965 0x7aa06ec2a912f2) (w 0x92c7824f5f80ae 0x1062125c0ad014e 0x13d44f94419804e 0x1d9e355876693e7)) (q (w 0x370a248c4f30921 0x17e46d14dc389de 0x342e37b8d0a9b47 0x230a734c6f71cd1) (w 0x17cc61848c38d5a 0x2e6e3558b9a9863 0x302125c2470495 0x109c70e40c18512)))) (q (q (q (w 0x1ed62bb87b49c3b 0x302754c0371d51 0x1bec3da40c188fa 0x3d8613389e68f6b) (w 0x3d8e2b485450b1d 0x259622e806112c9 0x3cca7a5cf4b0ccd 0x3cce37486ed0d82)) (q (w 0x5947b2c065026d 0x1afc2a28c6c9ecf 0x1a5435082da98db 0x18f431b8d529ed3) (w 0x3db610d86629ed7 0xf427b7c1bb1b31 0xae24b2c3cf12ca 0x5a44034f718322))) (q (q (w 0x3dd623288349ee7 0x26d267cc48d19f1 0x3d8c1fd4f77869a 0x3de661883fa9ec7) (w 0x3dee1eb840d071d 0x3df62a285690b25 0x32da7bfc6950e91 0x3e062d08bf9044a)) (q (w 0xb6a7c1c3b5001d 0xe5407a85e70d4a 0x1574356897309b6 0x25cc74284da9f0b) (w 0x39c2742c55d067e 0x25cc2c28ea9084a 0x160c07c8535026e 0x12640b4892b0262))))) (q (q (q (q (w 0x2b1410544998aba 0x1a743744ac592d6 0x3aa618982b69ce3 0x257e37a8b6912bd) (w 0x234a7c3ce11138d 0xa6415c48d38326 0x3e2e07c81309f13 0x97415d819b0f95)) (q (w 0x334c28784d89f1b 0x136a669c7970f36 0x1e6c669850f01fa 0x3e462508f6a9f1f) (w 0x33ec7c9cc7707f5 0x23527cacf7d0b32 0xd40e348d598ee 0x1f9e35f87e69f2f))) (q (q (w 0x2f6a7ccc6bf0dc9 0x255c27d8ed30052 0x3e6e2d085ef06fe 0xfea7cec47b0b21) (w 0x3b3a7cfc5470a9e 0xed4092807180e2 0x192c3414ecf83aa 0x2b6656c829114ca)) (q (w 0xe2c4e58029099d 0xd7c13c892e9f43 0x3cd27d1c31104f3 0xbda7d2c6ad0be6) (w 0x17cc56c4fa78692 0x1a0c3458a2095b3 0x3e941888355056e 0x27b45324fa98be6)))) (q (q (q (w 0x5ec13c835513db 0x3ea62ae8fa91006 0xa440bd89ed04f1 0x1fc24f6c88f0fee) (w 0x27b47d4885f15b2 0x1442ae8585089e 0x27b65568aef026e 0x354c4b9849f1555)) (q (w 0x2aae2ae858508aa 0x4dc098805d01f2 0x2ab42e589ed1cda 0x27b667e852d05ee) (w 0x3e94198893b14c9 0x127c4b9493b8be6 0x17c22883cb1812 0x5ec7d182ba9f4b))) (q (q (w 0x11ac55587ef0026 0x3e9441f893b1096 0x161401980f50a5a 0x4dc09885831aba) (w 0x20e441e89d11f16 0x3e9c2e584d113da 0x2b6441a493b904a 0x286c53249ed8fda)) (q (w 0x1fb441a829106be 0x25e426083e09437 0x16841bf85ef0d82 0x25e61af82851536) (w 0x25e419883550035 0x25e62a783ad08ee 0x28c4bc8def1051 0x153c2a387ed07f6)))))) (q (q (q (q (q (w 0x14b450d86571056 0x15746d74979800e 0x1ba412281d10d42 0x286e738835f125e) (w 0x299441182311cad 0x25e47368a1b0622 0x20840b381631192 0x209a49dc93b104a)) (q (w 0x20c24bcc52d1896 0x1f144594a1b8f8a 0x2aac41a4ad990be 0x4dc098805d01f2) (w 0x1be42e58aad1cda 0x1a2c39186f49caf 0x1dfc15d82b905f6 0x11545558cd30026))) (q (q (w 0x160c6ae85850066 0x3e2c5f481370262 0x395c41c89d11096 0x134417b83490df2) (w 0x3c62391c93b0b96 0xdda555c2bb05f6 0x395e6f78a8b080a 0x160459c849f154d)) (q (w 0x3b0c17d87cc9673 0x15fc7668669065a 0x265c3c987cf1672 0x157438587070e2e) (w 0x7541da8070865b 0x2ce614982da80e3 0x157426f8f6b19ad 0x3c662ae84db0942)))) (q (q (q (w 0x301c196878f1cad 0x2aac0c581910326 0x1c36380f9025e 0x1a402e8f90865b) (w 0x4cc26d84df19ae 0x20d4411855d065a 0x172c46486f91cda 0xcb641087231276)) (q (w 0x299415b81d11671 0x82a391c6ad0622 0x196474d493b83a2 0xcb44034aab8c0e) (w 0x395e0c88e6e865b 0x346a74dc0071055 0x10ac6a94d1b89f6 0x1a4414c88d709ba))) (q (q (w 0x20a47cd88309f17 0x3e8e051815e9f23 0x17bc4ab4fa58ade 0x10ec0624fa78b42) (w 0x171a7d4c0a302be 0x3da27d5c62b070a 0xd7c374892f03a2 0xcb6196882e9f5b)) (q (w 0x152c07a87231f59 0x152c13c47238df6 0x3e6c3ff4faf8df6 0x64c1888faf12c6) (w 0x1747c582b9056e 0x1c8c099806900c6 0x3d42391ce6d0b96 0x3c9c1258f8b89f6))))) (q (q (q (q (w 0x3eb45328f570d4a 0x152c35684d101ea 0x346c3f84fad8df6 0x4cc034806310a6) (w 0x1bec2a587231f5a 0x85c10786688e47 0x5fc39188209f5b 0x209417b8e9b065a)) (q (w 0x5be39e816e865b 0x7ea196c32d100d 0x3d5c4fe47239962 0x1a842f187e51f63) (w 0x73435686e91ce2 0x7343568cf09f67 0x3ed622e866099e3 0xadc5b48341165d))) (q (q (w 0x35743488689093e 0x5a42ae8f850676 0x14b4625882e965f 0x3ee63568f351f6f) (w 0x3ee443d89791e69 0x93c5df49798d5a 0x20ba5dfc353026e 0x6245df8fb982d2)) (q (w 0x3ef60e68fbb8576 0x113c4a789a91e15 0x21640b4855d0b0a 0x3e127dec1cd1f7a) (w 0x3ef4428887b12b6 0x25e60e689790622 0x3da407a834d0261 0x3eec0e68fb70dd2)))) (q (q (q (w 0xc447dd4fbd839a 0x3eca7ddc1cd1f7a 0x5a4625852d1352 0x3ef61318e529f67) (w 0x119422a83531f1e 0x157462585851aba 0x3ecc18881690b96 0x25e47dd885910be)) (q (w 0x7345974979904e 0x2efe6f58bbe965f 0x257a597cb2f105d 0x35747c28689093e) (w 0x2cbc42c81690aba 0x257e0e685cb0cae 0x2cbe2d081a71395 0xcb44bc895f0e09))) (q (q (w 0x3bc466870892bf 0x3e1434486f50c6a 0x21ec384c6ad0aba 0x257e19681cd12be) (w 0x1ba24bcc54b1055 0x37ae4bc81cd1ed2 0x1f940c484430e45 0xa4c35288cd0572)) (q (w 0x14477f8723839a 0x2efc1888deb0dee 0x1c098813701ea 0xf6c2ca48cd839a) (w 0x137c67885550b26 0x3d43f283950096 0x25e42688deb1ce2 0x1ab416d47e5800e)))))))) (q (q (q (q (q (q (q (w 0x3bc3388bae977f 0x15541ca81fb0b2a 0x4cc46b84dd00a2 0x3d477f4baf8d22) (w 0xaec1498189175e 0x25e43f28311056e 0x3a3f2c007039a 0x1c8c5188cf10102)) (q (w 0xaae35686a50556 0x2fa391c4d11dfe 0x54c3188487083e 0x1b0418786eb0292) (w 0x28460681fa82a7 0x1ec0a9820b04ea 0x7340078b2f0fda 0x25e4415811f024a))) (q (q (w 0x18d4333883480f7 0x354c1e5824f01de 0x7ec1ca842b006e 0xa6446b818909ba) (w 0xc4415b82bb0d22 0x144007801100f6 0x3d4092811f0266 0x7342e580070e46)) (q (w 0x1f9437b84d10556 0x208c466816302ca 0x1ee4af832d104e 0x265c1e783651b11) (w 0x3e407e84d700be 0x11945f48131026e 0x225c44d888502d2 0x29f46ba4153912a)))) (q (q (q (w 0x379213ac6a10d4e 0x9d45df42ab82d2 0x4c213acfb70e0a 0x73413a80f51f72) (w 0x1c268850702a6 0x9d61dd83fa82a7 0x3c12187c2fd1f19 0x3c9c050809b0ca6)) (q (w 0x3d9c3f6817d1f4a 0x73435684d11052 0x17dc2fa8eff0d4a 0xd041a68f8c883f) (w 0x20c441480550e47 0x107c07a81310266 0x107e19685f10bee 0x208a3f2cfbd06a5))) (q (q (w 0x17dc2fa8153083e 0x1ee03d832d0be2 0x35441f9860b1f69 0x344c1b6892c82a7) (w 0xa64067441f8336 0xb8c03d8826919b 0x542d9407b865a 0x2b2c34f8bd8865b)) (q (w 0x7f417e492d8c4a 0x334a4afce530fca 0x25e62ae895f08aa 0x3d5a03dc07b1049) (w 0x1ec4034a7d824a 0x2ebe15482da80f7 0xd141a18db11b89 0x241c1698d29118a))))) (q (q (q (q (w 0x21425dfc0ff052a 0x7742e58bbf067e 0x8e402a8dc4981b 0xb4c69488c505f6) (w 0x33c607f8295120e 0x208a606cc0d00f5 0x77403d85cb19e2 0x354e37d8f8a99e3)) (q (w 0x32bc6c4c96719ad 0x21642ae8dc5931e 0x3fc09881631aa6 0x3b26f2c00710aa) (w 0x152c60784cf0956 0x30326f5c37f09f6 0x2efc42985f71bca 0x33c42e5807b03ba))) (q (q (w 0x241c5b78bbe981b 0x21625b7c0ff052a 0x17cc42f8d531e32 0x4c40b18db11bca) (w 0x214c003885501fe 0x172c6948b6f10a2 0x20e46cb805d067e 0x172c6068d2916de)) (q (w 0x3a8415d407b80f6 0x3fc6e248558632 0x1ec4034b6f8aba 0x15dc7798f5080f7) (w 0xbec3b94c0d8df6 0xb4c01e84de8ee7 0x3bcc7ca4cf18206 0x3d126a9c54b0aee)))) (q (q (q (w 0x10f42f5470f8e1e 0x371621c83fa9b63 0x36ba634c4fb18d1 0x1a7435086b31442) (w 0x30be0be8c2e9443 0xfea6d7c26503d9 0x7343844de5870a 0x29d42168b829d43)) (q (w 0x33825c1c4df19ae 0x3f47a64ce18e16 0x10b424f8b2c9dff 0x137c4cf84db19ae) (w 0x8fc66b499f8aba 0x62c6664b839706 0xcec37f4ccd8326 0xa546664f0586a6))) (q (q (w 0x17ac0fa85e0999b 0x3d3624f84da9e33 0x184c71e4f518ac2 0x3b0c22e86690cce) (w 0x12846dd4e3d8f3e 0x113c3798c829b77 0x3e162aa8ae10b22 0x3c9a7c5cebf1e8d)) (q (w 0x290c16d87ed0136 0xc44375860715c2 0x99c7c28a211f16 0x4640ea82e71042) (w 0x1ab400788350062 0x39c070854b09fa 0x3e4459c8d729443 0x4640ea82e71042)))))) (q (q (q (q (q (w 0x2884356807b001e 0x1ec07080e7105e 0x276422485908233 0xe1c013848707f6) (w 0x13f426484a9099e 0x3c0878e58804f 0x28643f68183004e 0x12ac41a82e71042)) (q (w 0x13f426783610992 0x46403d882f0a96 0x13c22583fa821f 0xed41bc81d50bd6) (w 0x1ab4414800f00ea 0x12a425586a317b6 0x363c414404f94c2 0x23d408a854b009e))) (q (q (w 0x46403d8007021e 0xb94413404f905e 0x13e027807b021f 0x38f208cc2691b79) (w 0x60e26d849f14ea 0xe1e03d80071229 0x12ac007802111e5 0x1ec27e8bdb14c2)) (q (w 0xe1c53086a71686 0x216403d84fd0d5a 0x13e03d8115009e 0x20921c3c09b017d) (w 0x23ce0278449867e 0x1ec09681dd1e49 0x124c04e80bc91eb 0x3e6c53283550832)))) (q (q (q (w 0x31b43748d591946 0x31dc1fd86bf0952 0xbc437d859919f6 0x4f409d800f11ea) (w 0x39c07084fd0a96 0x276479804f00f6 0x2f6c0a08021001d 0x8627e8a610956)) (q (w 0x16e446c86fb05e1 0x1cc03a8a310c0a 0x2f6c2a581410042 0x13f453086a30d32) (w 0x13c03d809d02f2 0x318c46a85988043 0x1ce42889390df6 0x27607080e711bd))) (q (q (w 0xfec21e8f1905e1 0x15541ca8591081a 0x5e41a484db09ba 0x1a645ed80f50a96) (w 0x298425486a3092e 0x13c03d84fd013a 0x6cc6d840bd8042 0x103414a82d307f6)) (q (w 0xe54631859110c6 0x3d426d84dd0aaa 0x1a645ed854b02f2 0x298425486a3092e) (w 0x13c05e809d09fa 0x1ca010c02100f6 0x13f4010884f067e 0x86027807b0a96))))) (q (q (q (q (w 0x36ec68782390ec1 0x89c25081011a76 0x231410a82950bd2 0x40c588404f920e) (w 0xd0c14a804f00e7 0x86010882e809f 0x166467d87830cc9 0x13f42a5891f013b)) (q (w 0x4060bc80bd8dee 0x82a010c07b0042 0x1b0431381039eae 0x4f637486ed0d42) (w 0x1aa206c1930575 0x20ba2dcc6e90d82 0xe4465146658042 0x1bac1258cba91ab))) (q (q (w 0xb6c7b482a91e4e 0x20aa46cc5a10d5a 0x40a332c0070cca 0x1ba431686a10d82) (w 0x17bc1f348df8dda 0x13fc1bf8083075a 0x14b47cf8def1052 0x23ce3f6811511be)) (q (w 0x11946f78ecd1dcd 0x3e9c3b088290fb2 0x23d62d281890316 0x310a48fc3311e89) (w 0x187c1bf85f9192e 0x151c25484c693b3 0x29d614a8d169443 0x57c0ab85250295)))) (q (q (q (w 0x1324070800f014e 0x17b47c045259846 0x35dc0ab4ae18c3e 0x2ce60bb835e9623) (w 0x29d2631c1bd144d 0x2eb42e34c9781fe 0x13340058bb6975b 0x1a0215ec2bd055e)) (q (w 0x1ffa10fc627043e 0x2edc2634cbb88d6 0x345e34889729a1f 0x3792119c233167d) (w 0xc965ee83250d7e 0x21144548de11155 0x61405e485990b2 0x276680809c9b63))) (q (q (w 0x20c46dec54b11a5 0x152c1ab809c9bc3 0x34944ce8b4c813b 0x20e4300885d14e6) (w 0x131a300c85310b6 0x111c340499d8d3e 0x396623c8ef91c7b 0x3b362e38dfb0999)) (q (w 0x1dd272cc17f1cb1 0x23021adce5906b6 0x23061948a651726 0xd6e766835b1bc9) (w 0x1afc1fd817f0ee9 0x3bcc3ba4e59924a 0x34040b181309e33 0x6c42664f278a96))))))) (q (q (q (q (q (q (w 0x6c6492869f0eca 0x1a7c1978a8315b5 0x189472c4a83924a 0x2b6e2a5832f1826) (w 0x82a72cca651e65 0x1b041668bb5191a 0xb362fd861f0d3a 0x1ba4646c311056d)) (q (w 0x1a02799c54b0d7e 0x3ccc1fd8625090a 0x1f1c15e4f33851a 0x1aa4157800d01aa) (w 0x152c35f84a917b2 0x206c6928810855f 0x18946468c12857b 0x168c35882af07f6))) (q (q (w 0x134414a8f330c96 0xb242a58e590412 0xabe17188251046 0x1f72358ceef0ee9) (w 0x308c46a47dd8e9e 0x3d943fa48d58a96 0xb361668324991b 0x36ca192c4ff1595)) (q (w 0x3e4a565c1bd0736 0x13f40c2859918da 0x61467d4c6d8a96 0x3640a54f3389fa) (w 0x36ca06cc15f02ba 0x28b626881bd145a 0x193c0e983bb0bd5 0x36ce171887083a7)))) (q (q (q (w 0x3b27c0c4730b1d 0x3ccc6364f8581a2 0x32c42f14c6d8a96 0x36c443f4f8b86be) (w 0x1a7c46a4f919036 0x27460986e90c4a 0xd5c2cc409d8a96 0x3e4e3748f5306af)) (q (w 0x131c63b83571a31 0x2747c9869f11aa 0x1954340409d8a96 0x3cfe23c8f3e86af) (w 0x37943648c751945 0x372459a46c98a96 0x2d945408b0b06ca 0x2b1259ac59d0326))) (q (q (w 0x28047744c759a56 0x2082500c1bd0736 0x190459a4ee98bd2 0x22f46928691093e) (w 0x32fc22d876a9f27 0x127c32088090e9a 0x22f469282e50476 0x20f44e8839b118e)) (q (w 0x1674268883f1076 0x32fe7c9882893a3 0x274432b86c70aba 0x3e56172807a93a3) (w 0x3e6e424883b107a 0x16042338b7f1671 0x103418885b90a5a 0x20cc03d82e502ee))))) (q (q (q (q (w 0xac42ae8f9b0cae 0x3e5443a4b39904e 0xac459c888d10ca 0x3b9459a49d193a2) (w 0x101c1b6856107e6 0x21645b28e171f26 0x3e7c33284231156 0x2744422888911a6)) (q (w 0xac432b86c71dd2 0x1a446e346659062 0x22f432188599612 0x20fc50e8d25118e) (w 0x1b1c2ae8cbf0676 0xa4c54049d18cae 0xd342c14b358622 0x209408a813d0a5a))) (q (q (w 0x20cc03d840d0622 0x2744410855d0562 0x20c44178665067e 0x21d41758810827b) (w 0x19966cd8da510a6 0x2746102827d0035 0x343a59cc2eb104d 0x2a0c376869f01d6)) (q (w 0x6a541c32f124a 0xa4405186810c4e 0x2dfe1fd87eb0c92 0x136c1e3819511f1) (w 0x2dfc07f898f1706 0x113c23381631066 0x14b42a785810b06 0x1e0c2ae86571506)))) (q (q (q (w 0x1a44648c5c878f 0x2ce428383c7101e 0x208433284d11046 0xf1e414813d0aba) (w 0x18045ca82910fe1 0x2144172807b1016 0x15741e38b1b109e 0xb7443a4665827a)) (q (w 0xf1c332886510a6 0x271a1e3c82f027a 0x199624f86bb117a 0x20941708aad100d) (w 0x23e617088248f07 0x2ce60b48a83900e 0xcfc41188210f06 0x4f6414813d078e))) (q (q (w 0x20ba1e3c0671b5d 0x2f5a09ec831027a 0x1e0e26481410956 0x160c5bfc52d11a5) (w 0x13fc6c7878298bb 0x32fe17288248f07 0x59c4608aa90fd9 0x160422788071f3e)) (q (w 0x2c2c30388d30a5a 0xac465f807b1066 0x209c2ae8c5d0326 0x3fc4cf4d0f8bd2) (w 0x363c0868782933f 0x14940538b108f07 0x1e0c0708139001e 0x5dc6c78e590412)))))) (q (q (q (q (q (w 0x14b44cf880709fe 0x195c6ae85850b06 0x217209cc55d078a 0x1496405807b1b4a) (w 0x36940b389ed1065 0x14b42c0844f100e 0x1c9c292832f0b72 0x157432b813902c6)) (q (w 0x4e64108d0f104e 0x343c292cad11045 0x4f441381391042 0xfea09cc82f1062) (w 0xd44206413d8952 0x7b401a87228f07 0x64c62e878312f6 0x38423c1c55d1042))) (q (q (w 0x267e5af875d00ba 0x20cc07c859d0d26 0xb841518f57100e 0x3d4411882518ea) (w 0x25cc26d83410076 0x340c6b0849f0d76 0x16142c18d5d0a5a 0x157419d80070d8e)) (q (w 0x27b619f87831042 0x208a588c2e1100d 0x27b40b48a839506 0x20c409c833f0f06) (w 0xe6c7814139905e 0xdfc6f2883f1182 0x2b84766884906c2 0x1a7c35f8331065e)))) (q (q (q (w 0x187c5ee89210d3a 0x36ec1a18f488f07 0x3624f6c29500e6 0x10fc21d858502c6) (w 0x231a06cc8c1089e 0x21fc43a8a27013e 0x37944f680d910c6 0xac476f8ae106fe)) (q (w 0x1b0434a861f1aea 0x2f7449083110d7e 0x29cc781409f8aba 0x17e41b0868110a6) (w 0x2b847a28ecd1726 0x248430f832f0662 0x2f74360869f0d3a 0x36458e885081b3))) (q (q (w 0x1acc37a8635013e 0x27e2ae8bdd1242 0x1a0206cc8c11f3d 0x1acc37a86351e5a) (w 0x157430f80d91452 0x30c115801a81b3 0x8ae18381568187 0x1acc10589fb0de9)) (q (w 0x209a460ca291646 0x14b42c0844f01b2 0x4e4410855d013e 0x113c1278680813f) (w 0x57a06cc58506a6 0x10ec23e87eb021a 0x87c19a443b887e 0x58c0b4816b0876))))) (q (q (q (q (w 0x157437a863501b2 0xac476f838b1bca 0x1b04359861f0692 0x24841888bdd0d7e) (w 0x29b416284cc843f 0x87e10f88228877 0xcfc31a8b3901b1 0xc4410f855d0dea)) (q (w 0x187c5ee89210d66 0xcd408a822a81b3 0x30c4f68289104a 0x274446082b10622) (w 0x3e7c40387ed0146 0x113c0b1816b1042 0x157462585810b06 0x153c29683490c3e))) (q (q (w 0x9f4061411581b2 0x1fb44b580ad08fa 0x58c0b588231f3e 0x30e2a7852d19fa) (w 0x28c0d489d10415 0x3e7c3f68bad08fa 0x33f40b1816b1046 0x28a4591869d0d42)) (q (w 0x14b42a781150186 0x4e430f809f01b2 0x2ff416d409f905e 0x79a061c33f10d6) (w 0x20c206cc1ed1f2e 0x18dc0ef411591a6 0x45441141399496 0x6a08acb1d1042)))) (q (q (q (w 0xca45328a9b014a 0x11ac3f880a58662 0x32ea0efc44f10be 0x77c20688b3014a) (w 0x58c227882707f6 0xc442ae85830b02 0x151c2a78821163a 0x29604f81150a5a)) (q (w 0x1ec08ac18104f1 0x27bc4c988b10ffe 0x1ba4359855d1166 0x1ec08a87f08303) (w 0x234c42f8a771326 0x1acc2ae86f50302 0x27bc45841818dd2 0x1ec53b88d315b2))) (q (q (w 0x346426684c7027e 0x6040b182230c62 0x1bb4303855d0dea 0x4fe37486b30d3e) (w 0x60640e89930fd5 0x4c457780ff0fe5 0x9e20c0c55d0302 0xb740c081df82f6)) (q (w 0x8a42de85068303 0x87e3b284c9099a 0x90c1fa857502b9 0x88c1af820b0c62) (w 0x38c0c0814b02c6 0x1afc09f82eb043e 0x1bb4374869f0d82 0x27c052882109a2))))))))) (q (q (q (q (q (q (q (q (w 0x8ae1118630827f 0x7b405985e91591 0x1fc2121c24f0326 0x9f642f846b050a) (w 0x90c45982851975 0x8ac37386c104fa 0x90e0b1835f05ca 0x1ec41986371069)) (q (w 0x1acc37a824304fb 0x16040b1822b0dce 0x1fb2121c55d0b06 0x10fe403828982ce) (w 0x160c0b182eb050a 0x4fc296854f0486 0x27c052855d1042 0x35443cd40a5904e))) (q (q (w 0x20d41a987e50cba 0x15742c28d5d1a06 0x2a0c2068830827f 0x90a142c1690487) (w 0x4fc0b48821067e 0x90e04f80a50622 0x334c54c875315d1 0x25cc26d803b12f2)) (q (w 0x27bc6b08575893e 0xcfc1a5883517d2 0x14b468186e90d66 0xd042c185851aba) (w 0x208400386c7027e 0xa1209fc55d0676 0x208409f833f069a 0x29604f80a50486)))) (q (q (q (w 0x208a09fc09f1069 0x2c544f74243963a 0x1ec4f78832850b 0x26d437a45bd8d76) (w 0xc442ae8cbf04fa 0xc442ae89ed065e 0x23063598b3a8fcb 0x27c41087e50485)) (q (w 0x125c5f347e5904e 0x27bc34488bc92f3 0xdfc27f84c6936b 0x274408a87f693a3) (w 0x200208ac6e90d3e 0x60403d41df83be 0x1acc4f7811503be 0x160c4c9852d0dd2))) (q (q (w 0x27c410813f17d2 0x4563f2855d014a 0x1bb43038e930cd1 0x6062328def0a5a) (w 0x25ca0efc99d0dd1 0x8c1ca8c43092e 0x264e04180a307c6 0x1604227846b0fde)) (q (w 0x13fc0ef852d1f3e 0x15740c0883f06fe 0x264c3f9499d82c6 0x16041fd844f08d6) (w 0x28840ef852d0a9e 0x1c489886506fe 0xb94489c1630aba 0x58c4ce804f0302))))) (q (q (q (q (w 0x23b41bf81de933b 0x27b600382eb10a6 0xfec3f8837f1325 0x1c175885311da) (w 0x113c2a7854702c6 0x1574296858108d6 0x58c4ce818113da 0x59c13c880091db)) (q (w 0x1ba435989ef1036 0x1e04142499382c6 0x354411c81bd154e 0x1604419827d1cba) (w 0x157403d89930a5a 0x26760e983fa84fb 0x38c07589ed801e 0x1afc562821f13f7))) (q (q (w 0x18b431586950d3e 0x1bb43748e711326 0x208413e855d09a2 0x1f9404f883511da) (w 0x397210fc115014a 0x14478a4993837a 0x6240d483e50036 0x28c7d385ef075a)) (q (w 0x6e40883fb06fe 0x2dbc513c5ef1051 0x15744c988330036 0x113c16e882502c6) (w 0x151c2a7843f0b02 0x60413e821f0a5a 0x27c41a88ed1042 0x58c3f2855d014a)))) (q (q (q (w 0x2324407401b822a 0x6e00d8826822b 0x1eb43cd866508dd 0x16146ae8e531a06) (w 0x15741a9825b04ca 0x87e71983e28303 0xc4400d8ac11041 0x38ec333427d827e)) (q (w 0x20ca21fc6371496 0x1d843ec843f11ea 0x169436382bb0316 0x99c05283410676) (w 0x6c188813f1042 0x6c19f88f91046 0x6c13e8169100e 0x1a5435f89fa84fb))) (q (q (w 0x16843748c41158a 0x3584525857488df 0xcfc29684551556 0x2fa42c18d5d0b0a) (w 0x1c3638ac10682 0x151e2ae833b04ce 0x201c48988f31065 0x18dc773833f08ca)) (q (w 0x384c3768e990c0e 0x15d62a381690aba 0x8c0a089791885 0x11dc05184ff0106) (w 0x1fb46f788071052 0x5a42ba852d1f3e 0x2084709854702c6 0x6c13e813f0aba)))))) (q (q (q (q (q (w 0x292a00dc82f014a 0x353a052c9ef1182 0x18dc2ce81b91aa2 0x9f63798d40827f) (w 0x1df22a3c6371add 0x3fc14281c30ea2 0x27e466b83a30472 0xfba2bac637129a)) (q (w 0x1c4c45e83ef9e0e 0xc6417e89c70f5a 0x3e41a086bb02d2 0x2bf2332c49f09b6) (w 0x1be4413475196e6 0x23062bb801b0fcb 0x1c9c027c04f197d 0x301a476c821104e))) (q (q (w 0x36ec73d48f380ba 0x23d446b8cf091eb 0x353a47acdbb0e2e 0x36644b9868d0686) (w 0x2a7c47a8001032a 0x18fc31e88f587e6 0x16042968b069227 0x244c1a288f508aa)) (q (w 0x18e41d088ea91eb 0x2dec59985b48c73 0x2cb4604836d032a 0x2bf42c1858102ce) (w 0x25e668185849227 0xa124fdc8c11069 0x20cc2f4859d1cc2 0x2b4253bc07b1046)))) (q (q (q (w 0x1df453b8b1d11ea 0x1b1c57e876d1bde 0x208447689fb000e 0x1af438887b291eb) (w 0x1bd42a0825504be 0x115431e85810cce 0x208400386c711ea 0x2b442de48f593f6)) (q (w 0x201c24f84db01fe 0x3daa2dec8ed13f6 0x25cc26d803b01f2 0x65471585af0d1a) (w 0x16043308751080a 0x23d41f684610c16 0x1b1c4fd88070b7a 0x209c41088ed000e))) (q (q (w 0x208a2dec55d1062 0x1f3c19f8ed711f2 0x20842de86c70ed2 0x1d547cb47518cae) (w 0x63c70887e303ce 0x23b619f89c70c8e 0x79c06581950eb9 0x23b42ce85d10d26)) (q (w 0xec1a7834d081a 0xd0419f84db09b2 0x22f41e58f868ebb 0xd2c7588cd291db) (w 0x160c1a0818105fa 0x23b454181818b0a 0x354419f875d0b0a 0x136c01d833b0d76))))) (q (q (q (q (w 0x16f43a8849f09b2 0x1d4632b812d1042 0x63c343859d138d 0x2dcc20285af11eb) (w 0x23d42da48f98812 0x160420183ff0b5e 0x20842de875111f2 0x3b5c54145af8cae)) (q (w 0x15043dc87d5067e 0x208400386c70b02 0xfc41f68657025a 0x25ca3a8c5bd0b5e) (w 0x1d4421284291216 0x15dc00d87050b5e 0x16be2ae85bd0692 0x1c3638913100d))) (q (q (w 0x1d4632b85af1042 0x144437a833b0eb9 0x1ee624f85850b02 0x13623eac5af100d) (w 0x3e3c55248ed91da 0x6044cf86930b3a 0x23b419d8d510682 0x14443ea80ff01f2)) (q (w 0x136426d803b0b06 0x195c3a887b9093e 0x35420c0c8210b7a 0x60419d86bb0eba) (w 0x20842de8751093e 0x16f47b989790cae 0x3dcc6ae41818b5e 0x15742d785bd0302)))) (q (q (q (w 0x6c2de83490e0a 0x18345c441818aee 0x6060c088308b5f 0xa122dec1691559) (w 0x191a142ce5d0472 0x1a24323c6f5047e 0x23047ba85848ea3 0x1ee62f788328ebb)) (q (w 0x20a41bf84ff07c2 0x62456183e48fab 0x23b61bf8fa70bde 0x301c0e3805d03d5) (w 0x20a4476881b01fe 0xe9c3a987990faa 0x20d44f7865d19a6 0x8fc1ca803b0eba))) (q (q (w 0x1aec6a884d909b6 0x113c4bc8d61093e 0x1c36385830b0a 0x15740c088211182) (w 0x1d742ae8d5c8ebb 0x265c39d816c8ebb 0x94c5458a1900c2 0x127c2508afd080a)) (q (w 0x18412f81ea84a7 0x5b23eac70b0eae 0xd0c3ea87390232 0xd1a08ccdbb05a2) (w 0x1cdc3d287791d1e 0x1de6096816d0e72 0x171c2e485a10c05 0x7b41b086070312))))))) (q (q (q (q (q (q (w 0x9a40338a410cd2 0xaec75a47d5878a 0x5b439c875705f6 0x18fc12f81e50232) (w 0x101433086691516 0x13641ce8afd0812 0x160421b825309b6 0x1b1c003812d08ca)) (q (w 0x8fc08c87789183 0x1f5446086bb1aa2 0x94c26c84db073a 0x11942c08437136a) (w 0x169400386c71e46 0x2084096875d0302 0x15742bb801b0df2 0x3c8c00d4119904e))) (q (q (w 0x28dc263439d8aee 0x14b4232849704a6 0x20cc568807a84a7 0x94c26d880701fe) (w 0x1b1c2c08437136a 0x141c4108465000e 0x15741e2857709a2 0x45408c875d073a)) (q (w 0x2c5a08cc75d0232 0x18dc4c988bf1aa2 0x133c027891484a7 0x27ba027c4ff06fe) (w 0xe5441989730d12 0x11dc1f583e30bde 0x13c3f68f9f0106 0x13e27f837f000e)))) (q (q (q (w 0x274463587b9187d 0x199c29686371b1e 0x13c23582690b02 0x20844fd882906fe) (w 0x209c2ae81810232 0x27bc3448252809f 0x118458340838aba 0xd642ae86370106)) (q (w 0x1ec5b78ad084a7 0x201c12988330bde 0x464414839d1042 0x13c2bb801b0302) (w 0x16842f785c084a7 0x208423080831066 0x94c29686df0b02 0x464414839d06fe))) (q (q (w 0x15740c085770036 0x13e3ae804f022a 0x137a041c18917f1 0x22f41cd868d0476) (w 0xe545eb83e2822b 0x363c4e8849709b2 0x160c2c2852d089e 0x46664c84ff06fe)) (q (w 0x271c12d8ea706a5 0x136445e83cb1042 0x11446b0849f0a22 0x160c6ae80070d8e) (w 0x15744148585009e 0x94c5f4882884a7 0x1024773882086b3 0x1b1c232858715fa))))) (q (q (q (q (w 0x156c2ab8829000e 0x94e027825306b2 0x604129855d0231 0x1b1c4bc8afc8233) (w 0x20a2129cd5d000e 0x202a1acc8070b7a 0xc4416281370576 0x1a746ad80510dd6)) (q (w 0x3b642e083e50312 0xe541ac837f0bf2 0x187c129849f09b2 0x161422785830a5a) (w 0x4640c08821106a 0x195c3824119809e 0x15dc00d811904a7 0x4662ae804f0692))) (q (q (w 0x5425080570e0d 0x35ac3d984d907a6 0xb1657e8541072e 0xe2c0648f310e11) (w 0xcfc2e08e85104a 0x2e0c2f685a109aa 0x1841acc39b1066 0xb1420283cf07aa)) (q (w 0x5a400386c70b02 0x187c410804f0232 0x20c0f642c58302 0x20e1cd83cb1066) (w 0x1d4419f8b030209 0x136426f868d0942 0x1f8419d86ff0106 0x116c3cd876d0e5a)))) (q (q (q (w 0x4640b482c508a2 0x60430f8821009e 0xd3c0c681ec8107 0x5a41ac89c700c2) (w 0x127c45e84d907e2 0x60404186bb0c3e 0x20a4410804f0232 0x1d406083fa8107)) (q (w 0x3c0d787ed064a 0x170407480e70d46 0x17e476c89d91442 0x20c1bf84ff1932) (w 0x4640b581810c3e 0x3632041c835009e 0x94c04140c186fe 0x13c1a485770036))) (q (q (w 0x13c08c8169100e 0x20e177804f8aba 0x2c02082c6371aa1 0x1ec467f40838106) (w 0x22f408a849f0e9a 0x1d3c700879e8233 0x22f408a8689093e 0x94e17d8d568303)) (q (w 0x20e02780831261 0x319a162c34d1189 0x8543b943598df2 0x208a1cec8c5120e) (w 0x17f41f542ed85da 0x15061bf84ff010e 0xdda36fc47707f5 0x1c161e983cf002a)))))) (q (q (q (q (q (w 0x34a2396c6a312e9 0xf41cd8d5f00be 0x1db604188068ebb 0x17443a887dd0389) (w 0x13c0ee8cd7085a 0x3fc26f803d09b6 0xe9c3cb87528ef3 0x1de460189ef038a)) (q (w 0x8e401e86890eba 0x32bc6dd84df09b6 0x1db407f804f03ba 0xdfc1f241c58aba) (w 0x134c2e9475d8bfa 0x7740c044d38d1a 0xfba0c0c1c5009e 0x1dec3be870b0f56))) (q (q (w 0x3e43498297068e 0x136411f85cd01fa 0x127c2888d5109b6 0x35740c089791ac2) (w 0x1b1c00385850b06 0x1daa0c0c1c50eda 0xa1431b877b1aa2 0x35740c0845507df)) (q (w 0x13c6e081c50b0a 0xb8c43f4181838a 0x714027818110de 0x35820c0c08300f6) (w 0x1de6346849f16c6 0x19fa3bdc1c51049 0x3e3444585fb0c3e 0xd0431a8353049e)))) (q (q (q (w 0x3f42278d510cca 0x16146ae81311ac2 0x160c36380070742 0x4dc0cd832c8ccb) (w 0x1f645b58d42865b 0x167419687170f1e 0x1d740fc85c88efb 0x17fc418861f06fe)) (q (w 0x3f43be844f0cca 0x46409880f9072a 0x357402781dd038a 0x1c3b685830b0a) (w 0x27ba08cc8350d8e 0x136408c8d610a22 0x1c3638779117e 0x208c2c185851aba))) (q (q (w 0x20c03d88330302 0x1934056824c8107 0x20e2ae80828233 0x20c3bd82df009d) (w 0x6062fe89568107 0x20c0b4872b009d 0xf9a027c77b0eda 0x21c64c837f1f06)) (q (w 0xc92041cb2f09fe 0xf9c21c83fb0e5a 0x13fc04385411442 0x7bc16d408786fe) (w 0x1baa0e2c6a50d2e 0xc960c4869d1e36 0x3e9c04181a500f5 0x20f46de887c8107))))) (q (q (q (q (w 0x3b8c05e8db11272 0x20646de880a817b 0x2f677180bd1012 0x2f40808adb101d) (w 0x19960278ee3013e 0x1cae332812d05e5 0x1cb643e8dbd10a1 0x1634341864d1dc1)) (q (w 0x9ec685869f11aa 0x21fc56588748b1b 0x1cac56d883d10c6 0x13c771809f0cca) (w 0x20246de88188e57 0x36f4445476d8dee 0x21aa3bcc6f7107e 0x20623bdc04f067e))) (q (q (w 0x2024406881b1b36 0x1124395477d9022 0x36940bc880e8e57 0x5fc41e886310fe) (w 0x152c6808d2f0aaa 0x1cac0278ee3013e 0x1bdc07f8f26813f 0x1db63b6880a8e57)) (q (w 0x13c00d877b1dc5 0x1bdc56d88628037 0x27e224809e8ef7 0x3e4441e8a0110e9) (w 0x1a7c607812d1b62 0x27c2a5861f17b2 0x280440447ab8036 0x303c3d588111f22)))) (q (q (q (w 0x27c30f8bd90d3e 0x20f23d5c01b0a96 0x29d442847838f06 0x1dd46f247b190fe) (w 0x1ee6198817f1d9a 0x1eac07f87830f62 0x1a7c35f869d1826 0x27c2a5861f17b2)) (q (w 0xd6a3c1c01b0dee 0x304c3c188630662 0x1a7c35f869d0dee 0x152c04f861f17b2) (w 0x2b2c40747838036 0x20f4431887f10ea 0x304c3c1832f1856 0x2f6434f8c0f0dee))) (q (q (w 0x6c2a5809f0c3e 0x20341b089a08f07 0x213c1cd81011dbe 0xcfc41d886f10ca) (w 0x2f6434f8c0f0dee 0x6c2a5809f0c3e 0xe6c4d047ab8f06 0x21bc432880d0f63)) (q (w 0x10ec1b0833f1076 0x303c3c187ab1856 0x1bdc6098bd90d3e 0x27c30f801b0a96) (w 0x27e027882e8037 0xad23c1c0c9001d 0x1a342508b031cfe 0x1eae45e88c70d22)))))))) (q (q (q (q (q (q (w 0x11c41bb82651ba5 0x1dac3cf87a90f12 0x1f761e883d307fe 0xd6a427c5630ac2) (w 0xcc434e869f0d7e 0x203c30f8c9f11b6 0x1bdc2a5804f017a 0x37845c98600817b)) (q (w 0x180637b832906b7 0xd6a396c6f70e59 0x1cb430086e90d82 0x2f441086f70a96) (w 0x1ee21adc09f0202 0x1a7c34e8c9f0c3e 0x18062a588db0d7e 0xe6c0348b871dbd))) (q (q (w 0xd6c300887510a2 0x152c08080bd1042 0x6c728809f0dee 0x21fc300835a817b) (w 0x21fc16e809f017a 0x1f7205ec01b017a 0x22f4346849f178a 0xe6c0348b4d109e)) (q (w 0x13c0038dbd0ef2 0x2a521adc6f70cae 0x2684300c36d0676 0x1a468f8a4f1c22) (w 0xd6c4298a7310b6 0x2f4080876d1042 0x36f4458435b813e 0x20841ad86f710ba)))) (q (q (q (w 0x5f43f7435b813e 0x37941e8877500ca 0x20e41cd8edf06c2 0x1bdc424883f1012) (w 0x1cb62a588db0d7e 0x379477c817d12c5 0x3b7c1cd8555109e 0x202c408881b0f56)) (q (w 0x1bdc32b804f000e 0x1afc64f83110b4a 0x1fda3b6c54b11b6 0x58c0be835304ca) (w 0xd846f287b10eea 0x236c35f8c9f0622 0x392476647758a96 0x1de43ba88328ef3))) (q (q (w 0x1a7434f872d0eda 0xd6c30f8c9f11b6 0x152c00d82c90202 0x2c441adc0bd013e) (w 0x3844300472d8036 0x1ec44188601943a 0x20a43b6c0691a3e 0x2f4410872d1066)) (q (w 0x19341208680817b 0x11e45fe8c751ed2 0x1afc21d838b1bca 0x187c64f88db0d3e) (w 0x152c00d835b017a 0x20f200dc09f0dee 0x152c49640bd82fe 0x3cfc7b1435b89f6))))) (q (q (q (q (w 0xd6e27d848906b6 0x27c2a586f70036 0x212c74588468037 0x113c589870e8877) (w 0x2f4387c5950b36 0x26d431b85551a46 0x20f442586fb0876 0x6c3018849107e)) (q (w 0x2062396c09f0a96 0x1dd6636881d1d16 0x1de64408e8b10f9 0x3a2c2aa8acd0b29) (w 0x113c41a8469136a 0xe6c3bc8775169a 0x6c41988290a96 0x328a3bac72d013e))) (q (q (w 0xf3c45e8361092e 0x16642c9844f0aaa 0xe6c2a5818509fa 0x348c779870e8ef3) (w 0x20744da86370aaa 0x1c3e2a5804f0ef2 0x19841fd86071f31 0x13f42cc844f18ee)) (q (w 0x204431b81851e66 0x1c3e2a5870f111e 0x6fc1f98b571da5 0x10dc69185d90b36) (w 0x347c5a6836107fe 0x18dc6a8839b0f62 0x1af412f8ab08ef3 0x27bc05282850372)))) (q (q (q (w 0x247c60942859cba 0x165422786610c0e 0x325c0bf82850aaa 0x20d431b877910a6) (w 0x30a2387c54b0e1e 0x152c27e89b50aaa 0x1eac3bc880e8f57 0x20cc387888110ea)) (q (w 0x27c00d86030eea 0x2584769470f8e5a 0x5e42c88fa1089e 0x166c3bc880f09fa) (w 0x15547458d2310fa 0x21d431b839b136a 0x1c3c37d887f1102 0x152c00d86030e5a))) (q (q (w 0x10ec41f470f813e 0x21c409c886c8877 0x28b407f85468e5b 0xb743be843b0e5a) (w 0x30ac1978c130c0e 0x27c2a58c730d3e 0x2f40ae443b8036 0x2b144da80ab0aaa)) (q (w 0x152c41f83fb1652 0x294c0c3835e8157 0x1712396ca4b049e 0x39c43d883610586) (w 0x61c7d74775865e 0x1cb43ba8a4b14b6 0x20d4071814b0156 0x10ec620862b0c5a)))))) (q (q (q (q (q (w 0x181c35f86c10c06 0x1a7c615832f1826 0x27c387854b18e6 0xb7443740ab8036) (w 0x2124446881b1b2e 0x31cc34f8c2b0156 0x2ae387809f0a96 0x26d42aa817d0b29)) (q (w 0x2d3422784690fea 0x21d41cd87ab101e 0x2ac41e887f1102 0x2ae04f854b0036) (w 0xd842e282c30999 0xb8434c880f0f62 0x21f42cd81b305b6 0x3a2c69185d901ea))) (q (q (w 0x1b2c43182a313d2 0x220443a86370736 0x2ac37d883d10fe 0x152c00d86030e1e) (w 0x13f43f440ab813e 0x2534423443b81d2 0x1bcc7c9470f9096 0x1cb642f88b31a4a)) (q (w 0x5e422784fd0b21 0x26d464188190aaa 0x1b1c39686371d16 0xe6c387876d0a96) (w 0x1cb604f801b0156 0x64c31c833b027d 0x214c445826712f6 0x6c396883f111e)))) (q (q (q (w 0x18043d8413f8156 0xb8440e8d1f00d2 0x1c3c4598d9b10e2 0x376c40c46018736) (w 0x100c56982e1042e 0x292c6418d5110da 0xcfc31b8e8b086e 0xe6c387860104ce)) (q (w 0x4fc055801b0d8e 0x354419d8d10827f 0x1834305894d0baa 0x18062ce86370272) (w 0x4fc41f888f1116 0x1daa09fc0ab0036 0x1d3452586670806 0xcfc6b381c304c6))) (q (q (w 0x354401c833b0682 0x10dc31b89e90bb2 0x380a387c39b1096 0x7b422e81bf0032) (w 0x1a43d88b4d13ce 0x30fa396c39b1a3e 0x86c778476d81ce 0x100c1f98ad30e7e)) (q (w 0x1cb463f8d511906 0x99c21b86371496 0x1c363870f106a 0x7b2387c5a5009e) (w 0x85c23683530166 0x1dac56987a90436 0x292c64184031c3a 0x2ce31b82671aa2))))) (q (q (q (w 0x1694387883f111e 0x6c02786c7027e 0x6ba055c8330156 0xc046ee4025804a) (w 0x182c68883ef0d7a 0x2a7c4fc8d510c1a 0x167431b8139129a 0x389c0f6413f8c72)) (q (w 0x2b4c3b582170f52 0x292c33384031c3a 0x31b2180c6371aa2 0x220440e83ef8df6) (w 0x21f463688188e1f 0x203c21d88508e5b 0x152c39688d31aa6 0x1034428443b89f6))) (q (w 0x218c68882e105f6 0x253454f89f91aa2 0x18dc09c860d0c16 0x10ec37d880f10fa) (w 0x1398e1e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,712789),(13,9335137995265362165847),(16,76473081499814375340114007),(17,66800826099900788803485832),(18,810742502202318989),(19,557139516457533563772435832965),(39,139102515896407),(53,9445818439364976787616),(56,8523301086194295775367),(57,391843407506776071),(61,1139537711398584407),(62,7969916788280344584325),(65,626467786099367271071049130071),(67,76473118411316922678583449),(70,900812294652559497),(71,116560313385109),(72,10805051408),(76,8412530502476195242009),(78,633901773084934052332917293249),(79,139103255044183),(82,77380587498691611555774512),(84,999912927468396679),(85,9335088446322739839063),(87,67102983830884593691656326),(89,2515298596435215264796427336294441),(91,5192923324204900820963013023760534),(93,10773348932546904498180),(94,1013402285940146216),(96,8449599694788474642580),(97,74357202849376718119764033),(99,68725181653069),(108,88859811120687052333850660),(110,619039843447665090482226553015),(111,7748447747163028619411),(119,1071984270166769830),(121,55531042119757),(128,1139543211977121945),(129,8523233532201764487318),(130,62129319927895),(131,3172948079714691497988),(134,10268893316),(135,12282175552),(138,88859848194340627136561192),(140,1085481321462358182),(147,9076838537839242788999),(156,344405636788809799534097444231665202569240),(158,117112150016204),(159,4169428086951154024489),(169,123314603060304324365762633),(183,1824010627857973264),(184,4021678471983831351342),(192,8449626716386238996644),(193,2292145044237039006886065057480708),(216,42540427891693588891787366936845025428),(219,12953329760),(224,255033179546521786635035754500),(226,1022417732069793942),(233,9076838540037728886919),(239,77380587498748243787415740),(257,220455974060076),(268,68726724984883),(270,8892402627796626940069),(271,539807146797449369332682391687),(273,1153051809688166560),(275,17531453764973553806098438),(277,77380107959970117470134432),(281,33852284393686771089858576),(283,360328107061862407),(285,88859848212345678522023959),(289,139100905013300),(293,74357461319992925010387087),(296,88255274419400942658322436),(297,483381),(302,55529699713069),(304,292766964148019217),(312,33853944789827131569438764),(313,106115355779241),(314,1040451374381850759),(316,77380587498735597725679761),(318,499947391085232153),(319,348489191385925354324619846342153684394153),(320,8302034750497363517593),(322,5192923322689795537837301214658601),(324,79171347030041),(327,77380144857964063808102545),(333,563000534983155748),(334,4095668111911370047540),(335,3763586205429203845164),(336,1040457421158686884),(341,4169401057655868891161),(343,348491185451032967698879480630983112597591),(345,405366852517634092),(350,69520614010078284644802584),(354,35737819324449),(358,633901773933556344464890044585),(374,11342651444),(382,1819489987679658030),(383,15089724912360936071214),(384,20605326101997283449212332737783210009),(386,508963389318750249),(389,1108009767241474203),(390,563017031214342189),(391,14905424110857367175174),(400,100615448477828),(402,9335115475618427609141),(403,106115557138606),(406,3726683684792017559557),(427,633898146602645627224366383278),(428,76473450484245892672528553),(429,77380587593328784234422473),(430,563003286044188704),(446,8191327264457543311495),(451,7674566190327542120583),(457,574473094970082798742581878982),(462,68174016340021),(476,999917878962151559),(483,328798509677707281),(484,123710025187532),(503,76473413554725100279308441),(505,224306412503116),(512,418877101442646084),(517,77380587498732848476881044),(518,55529364168745),(521,4868332964281059952614886513688712),(524,13221855373),(527,55530236583941),(535,4058707082415199346758),(536,79169199546393),(539,62128246087753),(543,110016824886424924320038956),(548,1491009),(550,8781650092015966797969),(561,563003284902903825),(567,42540427886744549076084480422830317740),(577,8523395679932774531204),(579,123709689569425),(584,999917329071923353),(588,436896998315532313),(594,14757823148216879308818),(617,495452590235639891),(626,999917878962077846),(629,1013428127551529110),(641,88255274419400942389862404),(649,74357129233564152391417988),(650,999917878961578119),(658,12952453172),(672,8449568166842304110745),(675,508963386433019926),(698,279805582445016707915804114969),(710,2854839792876660754780907741059520296247484577),(719,213861857525859),(723,68725584339004),(724,4501496501875354517541),(725,454917993894920229),(727,508962287793840169),(732,77380587593326033643208864),(734,436889300391763993),(754,68726255394893),(756,55529028624425),(768,4169428086951154032681),(791,8449626711987856973988),(796,508963389520404559),(797,508963388110798895),(803,13503566162689428013134),(818,626470506071708857203734085656),(856,5132046384833003023617717185544246),(868,633901773121827541580049457358),(869,495452588557656105),(875,68725651497020),(879,981899631423725713),(887,61029472682034),(895,1819489987478298665),(898,97926681115946059326627910),(899,213856219611140),(900,8560329682331609342039),(901,216055242866692),(902,1787951593732325385),(903,626470203840308021482658201624),(904,213858904293420),(905,222652312633348),(906,3318039),(907,224851335888900),(908,59380406575172),(910,3252489),(911,3318025),(912,33551455035462749084246022),(913,454899300049362950),(914,633901772974240077091308118176),(915,12953264180),(916,3186967),(917,626470505961028410903418560537),(919,1153060608666992819),(920,3350807),(921,3318043),(922,3350811),(926,3318049),(927,3350817),(929,3219749),(930,3252517),(932,74357830281905344559308966),(933,3186983),(935,3252519),(936,13503521121195059208270),(938,3350823),(939,216057927548972),(940,14646976032994075500562),(941,217707194990636),(942,69218862422772157221511304),(943,222105241501740),(944,224854020571180),(946,77380587498735597255950484),(947,1071983720276877513),(948,213861052039244),(949,216060075294796),(950,4706086068968265545804269367795861),(953,558481542260121644),(955,3350845),(957,626470505961028400464366403638),(960,3350847),(961,8993669139),(963,3320765255824458498092),(964,3252549),(965,77379997225459182223335584),(966,3318085),(968,74357498236005667501957255),(970,3252551),(971,3318087),(973,222657145061452),(974,14647120165776485146642),(975,217709342736460),(976,218259904036963),(977,224307217989731),(978,216060880781411),(982,3318097),(983,222108194734179),(986,626465669925668026670416052278),(989,3318109),(991,192970331111500),(992,454910296507981865),(994,59380406329385),(995,9335065928324669931654),(996,138542827675701),(997,2213848004917117108228),(998,2213848004917117394950),(1000,8892362091552025682056),(1002,594280436058770428981498159121),(1007,8560329705973257527462),(1010,141304224686144),(1011,77380587588826833874542796),(1066,35737685041184),(1068,140213118358474378349418364937538652921879),(1072,12952436760),(1118,463922444504809545),(1119,463924093772251215),(1121,8892375605650314944687),(1122,4026982453),(1123,463922444504735766),(1124,105559626096665),(1125,490934695480574020),(1126,369324308247527443),(1127,47832447057945),(1128,117108257235078),(1129,9445872497398072647721),(1131,51682885394454),(1132,2821358726574874240806849203805260363081187478),(1133,9335178533710396661980),(1134,8389361724),(1135,633901773195632533371029479574),(1136,7969952822025367494789),(1137,999917878962102407),(1138,119859049816219),(1139,1134995625105686592),(1140,490925348289396781),(1141,60480052568134),(1143,8117540287063797440665),(1144,113260906021007),(1145,15089828488003660734473),(1147,977365238222078024),(1149,8597047484457519939624),(1150,8707894651363880632489),(1151,35187996295192),(1152,74357498236005668642955430),(1153,8523364151435908554902),(1154,8389509214),(1155,3691421732),(1156,9076811512942943682583),(1158,68726725288021),(1159,8302007727800893153481),(1160,7969961829224622252167),(1163,12953264168),(1164,10268180520),(1165,30240126607365),(1166,8117540287063462060180),(1168,9445872508951536042172),(1169,3320765255823988736044),(1170,9445872513898734166197),(1171,12214247460),(1172,990910129817165977),(1173,5839167556),(1175,9445872497403912134830),(1177,10268098600),(1178,8560262140434176327816),(1179,15089679859869974413318),(1181,1040433780786299047),(1182,1013428677844189334),(1183,77380587593335931865440464),(1184,1139534415481462938),(1185,77380587521269540660576461),(1186,5704810547),(1187,131407076188334),(1188,8043753310768959438996),(1189,62129319985222),(1190,62129320009798),(1191,77380587593332631719485609),(1192,7969898747490334834833),(1193,97317584117820),(1194,508942496047562769),(1195,8560320698775009566884),(1196,9076816018191838306482),(1197,5570527285),(1198,33854018585810625662386222),(1199,1819516376227160096),(1201,900803498021822473),(1202,2292135137996457148764911801876486),(1203,1044962114592628775),(1204,76171182117838041390874820),(1205,139100905971886),(1206,32989040255012),(1207,50583642480708),(1208,68726255132717),(1209,53332153090118),(1210,9335097462319832735945),(1211,486444291267928132),(1213,454892702644117542),(1214,8389492828),(1215,6644473924),(1216,67627549253702),(1217,8412616123095850721344),(1218,1153027619291398205),(1219,1153027620096835617),(1220,4169401060404647960601),(1221,100067437764742),(1222,562985691106377760),(1223,436896997308817433),(1224,563017031214440493),(1225,508963389050380329),(1226,8255144021),(1227,218254266122244),(1228,50583239565348),(1229,9445602263833211363488),(1230,74357461319995124302078087),(1232,328801260268757017),(1233,8412616116498780954676),(1234,68725651284021),(1235,201764276387884),(1236,10133700633),(1237,8412616117598292582454),(1238,563017029805252677),(1239,109962437271561),(1240,508960089106333704),(1241,4169401049959085973529),(1242,508963389050642505),(1243,68726725247061),(1244,4612194984565687418948),(1245,10804731912),(1246,454910296977907782),(1247,46733808017444),(1248,756683907134595081),(1249,247715573369208839),(1250,1126003273486491802),(1251,36876370028337545041420332),(1252,30240126844950),(1253,8560320698775009263749),(1254,563017031214735452),(1255,3726571094801937383449),(1256,8449599694789079015577),(1257,9224480046622218576019),(1258,8523260544995784310824),(1259,131945757810729),(1260,76473450452711899523522708),(1261,292766963879641105),(1262,8302025743298780012704),(1263,68010194893611054185111712),(1264,1044961022799282285),(1265,972895731307806868),(1266,250093509938992619872183500836),(1267,328789163828887577),(1268,495452589698629654),(1269,508946894765105169),(1270,609136323133400058282623778948),(1271,67077793439838),(1272,74357239914028594649227462),(1273,1040455223679312073),(1274,972895730301067411),(1275,900799093062967305),(1276,60480052568102),(1278,131957435981998),(1279,4095641104608263618604),(1281,8781695141208258961583),(1282,454903699236519941),(1283,67627347927110),(1284,77379554481080115515695264),(1285,77380587521266241387438240),(1286,626468994951359375908892221589),(1287,9445746394417134698656),(1288,77380144799408473029337248),(1289,563017031214735420),(1290,9076870067985173766183),(1291,508946894630821896),(1292,508946894631018513),(1293,125351573757993),(1295,56630687752199),(1296,1139531116745236676),(1297,14832083004),(1298,9076811516241478590614),(1299,128108608659528),(1300,9445872513900143747260),(1301,1080990368634101844),(1303,2662693),(1304,9076843046387410083975),(1305,7969952822025031950489),(1306,68727060881502),(1308,968391031027835033),(1309,77380587521266241387331744),(1310,8302021240249378193558),(1311,8892371100950437871782),(1313,508966136420106257),(1314,495452589698654246),(1315,7674750854956036792455),(1316,70126220906302428157116551),(1317,62129655570480),(1318,9076816013242291151026),(1319,56631627399206),(1320,9335043396576530505822),(1322,30225949719762040749342724),(1323,8855391997672062066729),(1324,72846304040972138493051015),(1326,8855464055267173736489),(1327,8855337958878606925848),(1328,9335065929974743187604),(1329,8892375604550803497161),(1330,139101174472878),(1331,9076870068535266418886),(1332,30226466255621554296102916),(1333,1130533264211607716),(1334,77380587570812985120686244),(1335,9298185943824139460677),(1336,463901000940683272),(1338,463901001746030614),(1340,77380144799411771899838671),(1341,66498890031610683836121220),(1342,1040432131183337607),(1343,508929300297359377),(1344,454896551270432809),(1346,4612194980714980483113),(1347,972895730905170070),(1348,3136320334185749331972),(1349,508960089106317320),(1350,508960090381459488),(1351,1080994217999302821),(1352,46733808074805),(1353,68725651243061),(1355,131399223705648),(1356,4575067281746565644332),(1358,1787959290313760772),(1359,508963389520142377),(1360,609139043400997661833436709030),(1361,328785314934104086),(1363,1837530776884428881),(1364,1153054008711544977),(1366,40134926139417),(1367,15053052131384536842321),(1369,508967237811044429),(1370,68725651243067),(1371,2361457992901419450412),(1372,3173083187703512612868),(1373,37782953708079925550268453),(1374,972895723387936791),(1375,65289669037080275546341511),(1376,508942496047636512),(1378,9445872497403442348204),(1379,508960089911697440),(1383,3173083196499941277700),(1385,37480722248671019093557292),(1386,59929558425677),(1387,302086689357514680561196957728),(1390,4169419068205819101221),(1391,1040453574143418569),(1393,10805764121),(1394,53332421550148),(1395,53332421550112),(1397,161085299392611),(1398,4501460462632102674469),(1399,53329065615377),(1400,3136297815087563980804),(1401,999917878961037335),(1402,90716957876292),(1403,118207634522244),(1404,14429642884),(1405,30224768984008543076139012),(1406,4575211414528975290444),(1407,70126220906306276918108296),(1408,1572919),(1409,56631425687559),(1410,118210855485512),(1412,56631627014151),(1413,59380540940324),(1414,15089684372816524361732),(1415,3726625152843020312601),(1420,138553499295951),(1421,12147228726),(1423,224853819244588),(1424,58035376132517817715196052),(1425,9445872508951535780027),(1426,62129655570512),(1427,68727060865084),(1428,117110136283270),(1429,33853465129440271045066768),(1430,33853243727977340482420752),(1432,990910129817288852),(1434,851278742642139177),(1435,1135006620221620248),(1438,167679415926828),(1439,33852284393686771224117264),(1440,118209782145156),(1441,9076838516396282527879),(1442,33852284380175972341948432),(1443,3726656680789526233092),(1444,68726255427661),(1445,8523395679932775022793),(1446,360328107062009881),(1447,981902929958609095),(1448,22542136057873),(1449,9076798001594171465878),(1450,108312969494662),(1452,22542136057861),(1453,53332488609824),(1454,1837521980522930254),(1456,288262265613172780),(1457,463924644199129120),(1458,463926291520200745),(1459,106115557138556),(1460,67076719501344),(1462,59380540940356),(1463,8560329635047307403289),(1464,475422778704764485921533329460),(1465,55531578957860),(1466,1108003718115508390),(1467,118209782366374),(1468,436889300592959505),(1469,454889953395154949),(1470,1040449725718405270),(1471,9445872431976593924137),(1472,9445872513900143411373),(1474,77380587633869974691815598),(1477,222657614962764),(1478,217709812637772),(1479,122610177990860),(1480,14967038156),(1481,132504104681649),(1482,436900845800595473),(1483,9076798001593969721415),(1484,9076798001593969074199),(1485,70126220933327874010955926),(1486,968391030020956309),(1487,968391031363379333),(1488,70125667467949770584162437),(1489,68726725247067),(1490,562985690770808864),(1491,8523395679932774949014),(1492,8560262142083443769477),(1493,7969952822025031950483),(1494,4787215711312250152694669966196900),(1495,1107988324952621206),(1496,463924644064911433),(1497,563005485335814217),(1498,132503634845865),(1499,1067478469435760772),(1500,12027664488512367419431),(1501,13466573575556983988228),(1502,277331515718200808123054522372),(1503,3763527634444456624153),(1504,463901001544548359),(1505,2089231806845254059076751080964100),(1507,114912320364612),(1508,55531511914501),(1509,563017030878896181),(1510,1013431426489106636),(1511,33853944789819433645621292),(1512,77379554490087314904653984),(1513,9445746394416597770400),(1514,1035950524204638342),(1515,905307647540011140),(1516,9335178533710866424028),(1517,9335065929974743072916),(1518,9445872513900143747292),(1519,55531511914569),(1520,454910296508121096),(1521,1108009217821393049),(1522,74357129233564152391721113),(1524,508960090515644448),(1525,508960090381033489),(1526,508963389319012425),(1527,972895730502000735),(1528,130299712036912),(1529,8892375604550803300525),(1530,68725986992188),(1531,508960090515800137),(1532,1085497268072390820),(1533,100615448576132),(1534,12282159236),(1535,9076770979996407218326),(1536,557139516457718221803860828308),(1537,62128715882575),(1538,37480832969667857997201445),(1539,1842020078028251140),(1541,990910679707459780),(1542,9335065929973937741848),(1543,8449622216635707965641),(1544,508946894630887441),(1545,9445872506202488479932),(1546,7969961830873688367239),(1547,59380406591556),(1548,77380144799411771564171424),(1549,6376087637),(1550,391858252256043033),(1551,9224480049372071608498),(1552,68726054076466),(1553,990910679573217413),(1554,53330676228118),(1555,549493036112338997),(1557,8302025742199402438809),(1558,77380144799411771899830473),(1559,9335137992517187502225),(1560,9076883578784056991945),(1561,1013423727357198486),(1562,8781695141208057897161),(1563,1085491219885859020),(1564,75321446023236),(1565,9445746394416597434518),(1566,8523368657784919343254),(1567,70126147096801536703266948),(1568,633901773121805020831254225044),(1569,8449581680390569533588),(1570,505138779740014902056903049349),(1571,77379554490087314904318097),(1572,9076770979996205965462),(1573,436899747228819481),(1574,972894631594926228),(1575,8302007727800557535380),(1576,9076798002144061571207),(1577,68723839262773),(1578,131957436178606),(1579,9335137996365948010660),(1580,9445746396616224137297),(1581,9335137999112780685444),(1583,1139528917520589001),(1584,70126220906298579530875015),(1585,3800452665382795665449),(1586,123709488177287),(1588,8449622216635707891860),(1589,8449599694788474871961),(1591,8449581680389965119635),(1592,51132995616845),(1593,9335178524913699397813),(1594,9445872508950931742894),(1596,8781695141207319584934),(1597,77379554490087314971697305),(1598,508967235931734033),(1600,1135039063399170237),(1601,508967236401635369),(1602,562985691106394148),(1603,1040449724912705683),(1604,8892362086054467592393),(1605,1062977070777794597),(1606,7084198282787278815257),(1607,534855084371945943980223701127),(1608,1031445275377049801),(1609,9076798003793396162710),(1610,1108005919353659542),(1612,1031441426146336915),(1613,37936372719621),(1614,9445746397716004733009),(1615,9335137994716412084412),(1616,968374537145335958),(1618,1139548160517439581),(1619,30830006738141094351265798),(1620,71335072983970160288530573),(1621,1126003273486450835),(1622,9445746397716005126337),(1623,423386197419933718),(1624,131957436039345),(1625,1837528577726980174),(1626,405366852517552172),(1627,71335183677961894102401192),(1628,88859848212345678522023942),(1630,292758166242902020),(1631,12953264182),(1632,959366236768223379),(1633,901253294632539205489865859109),(1634,123709689569481),(1635,563017029805056045),(1636,995412079304810628),(1637,33853944789819433645621285),(1638,1764713253186938012756388855562244),(1639,563000534513369133),(1640,123153691680853),(1642,436900846270357521),(1643,60479448473622),(1644,563017030409134125),(1645,9335065929424987136153),(1646,9335097462319832539309),(1647,1031442526463664276),(1648,252556090025577527100190015492),(1649,9335178530961012203570),(1650,490936345016475718),(1651,70126147164364328548991125),(1652,68726859505751),(1653,88859848225856477404135430),(1654,70126147164364328548991108),(1655,9076798001593970114583),(1657,8449599694789079015572),(1658,8560320698774741164228),(1659,77380144799411771899855008),(1660,8892235963271715487889),(1661,9445746396616225054880),(1664,77380144799410671918325920),(1666,114905475432480),(1667,122609573044256),(1668,954875284611965093),(1669,9335137996365679403184),(1670,77380144799411771630887057),(1673,55528894382085),(1674,463893304023654407),(1675,53332152991795),(1676,1153060606586691772),(1677,77379554481078465979482257),(1678,47833453633555),(1679,463918595274121235),(1680,7584186415),(1681,495452590436966473),(1682,495452590638293065),(1683,544757998046121431976292982854),(1684,47832447000584),(1685,9445872508950931742893),(1686,139103322218702),(1688,6644531285),(1689,423386199231766547),(1690,37783101318059662709833774),(1691,508962289807368260),(1692,508962288800735305),(1693,47832447107091),(1694,999908529421893767),(1695,88255274414892394825711620),(1696,423386197419933721),(1698,563003286044188752),(1699,53332421533776),(1700,1139534415213011140),(1701,307043285955912527111399260236),(1702,1040455223477985427),(1703,279804977871408416812245041188),(1704,7382720599),(1705,77380587521266241924243480),(1706,3505273228957730586668),(1707,4027015221),(1708,77380587633869427217891501),(1709,1022438075987951764),(1713,9298059812248247607377),(1714,21762140573662811898560516),(1715,17531416839961858464342022),(1716,508967237542551600),(1718,495452587550883862),(1720,999917878961954963),(1721,55528894382121),(1722,1153060608667254963),(1723,14161494171),(1724,67103352950413652806238343),(1725,3542193746401240399948),(1726,37782363340203725060235317),(1727,67077793480783),(1728,55531042127945),(1729,62129655373872),(1730,105565801316527),(1731,454899300049502253),(1732,70126220356796744439488534),(1733,27203967239142594794635270),(1735,990909029500002437),(1736,68725986992210),(1737,454892702644117512),(1738,9076870068535266394247),(1739,391853303446970393),(1742,463901001410486280),(1743,436899746758729745),(1744,29017540449518823783596048),(1745,1085493418036633764),(1747,216195324652494865),(1748,68723436609589),(1749,1071984270166507591),(1750,1013431974902284430),(1753,1080970024783314998),(1754,549493036447842323),(1755,14647264289761727758386),(1756,53882445774898),(1757,51682885427219),(1759,108312298430598),(1761,1139534415213011077),(1762,119860794851527),(1763,16782821947026167265237107175562993670),(1764,55531914371117),(1765,1842007985816510510),(1766,31131795439656287464644612),(1767,1819522976518250549),(1768,3800484189480675614761),(1770,30225285519868054475153412),(1771,68726725238869),(1772,999917878962077849),(1773,328789163828871193),(1775,1035941177416278183),(1777,8389492796),(1778,1031444175731146949),(1779,162179173105668),(1780,309518561313305554164793163820),(1781,626466879183569567022136361092),(1782,53332488675408),(1784,34156176249234388490338350),(1785,14160724053),(1786,1035941177416278159),(1787,14647043587536429703177),(1788,17531453733450004876681220),(1789,810742502202318997),(1790,563003286044237904),(1791,68723436593188),(1792,67077122302031),(1794,454910296508039221),(1795,8302025743299115614368),(1796,68725584339012),(1797,563005484866117705),(1798,25993897608793307228454916),(1799,68726725025851),(1802,454917444138770437),(1803,463926292795170823),(1804,436891499951816712),(1805,1787959290783539204),(1807,29017540436006924584230928),(1808,8389091381),(1809,40134926082070),(1810,563017030879060045),(1812,62127776325680),(1813,360328106927792153),(1814,26391433519112),(1815,143617668984422448746939432964),(1816,490945691066671136),(1818,3800452665381587591190),(1819,68726725271643),(1820,68726724976693),(1822,77380144848951916751347888),(1823,27203708975711765798461486),(1824,62129789599789),(1825,307043285439372167850207330377),(1826,62129655259183),(1827,436895898468458528),(1829,30829748429675369062522886),(1830,563017031214809165),(1831,1013431976379195575),(1832,12282404928),(1833,27112513580),(1834,12684025909),(1835,727939572700690847966047551493),(1836,9445872508950931841198),(1837,67627347927078),(1838,62129319952422),(1839,4575080794195117850668),(1840,6913015855),(1841,508950742452011053),(1842,454910297179234340),(1843,40133852315655),(1844,9335137994716411928752),(1845,3154452488),(1846,47831507476487),(1847,88859811120683203371794438),(1848,1153060608063275196),(1849,62128782958640),(1850,9445872513898734067886),(1851,609136625549358410579149946928),(1852,88255274473445787856863236),(1854,38552277361872608571644550916405985425),(1856,8389255239),(1857,441403896880578610),(1859,68725315878991),(1860,22541666271239),(1861,508963389520404553),(1862,1567320846489067599),(1864,12148088896),(1865,1153027620096704561),(1866,684582331356708888),(1867,77380587552798586611278025),(1869,1736791),(1870,1031423831544316038),(1871,3763586205431351590988),(1872,8560329682331810668631),(1873,382838957232398341),(1874,1837520880608591948),(1876,35738087759922),(1877,508958989997170729),(1878,247613700556333186100230242310),(1879,1112516666678870180),(1881,9482765964655509372982),(1883,1085497268072390852),(1884,37782363340203724858834988),(1885,1842007435859378222),(1886,1324114368224616454),(1887,35737685041193),(1888,77380144799410672119685280),(1889,1783487578738401321),(1890,72846304040972138493558980),(1891,222105040175148),(1892,224308627095628),(1893,490917101146767368),(1895,1040442027123286151),(1896,1139534415615606988),(1897,626467786025566774630070681732),(1898,77380144848956864352297136),(1900,9335137994714801275044),(1901,247613700556333182251805229060),(1902,30240126869509),(1903,77380587593330983257538613),(1905,1157564208629153856),(1907,508966136890007593),(1909,549493036112338983),(1910,495452588557590569),(1911,869294794445946934),(1913,106113677393944),(1914,8560226109437797523465),(1915,418877101442629640),(1916,76473450434700800018735264),(1917,1157557610485874752),(1918,62129655119919),(1919,391835709717291015),(1920,8892407130297883828398),(1922,1819489987612450848),(1924,74356538789114660990877839),(1925,72846340961463739788607638),(1926,4575080794195117850661),(1927,558481542260047909),(1928,4169450593402942365729),(1929,495452589698260999),(1931,436889300593090577),(1932,626470505961059939406458912792),(1934,851279296895164548),(1935,8560320698774204096645),(1936,77380587593330981982445756),(1938,4295295000),(1939,633901773564549396599291453462),(1940,62129319993438),(1941,10773348929249242054660),(1942,77380587593330981445533873),(1943,72846340961463739788607511),(1946,5192923330552536312854939442839735),(1947,8892267488468502978696),(1948,9445818463007429484711),(1949,36876037950913222093053996),(1950,626473529050466816413817823404),(1952,9445746396616225054921),(1953,35736879570961),(1955,2398346974699895201798),(1957,2515298598551167508531403343396908),(1958,51683154124822),(1959,77380587521268441148891296),(1960,6107619350),(1961,77380587633869427754893521),(1962,20605326119331164229889256190248321065),(1963,1040432131183337622),(1964,4169401049959085973511),(1965,270245118056177705),(1966,4706086072897458949499553295024261),(1967,328789163828887559),(1968,4169292959168036388889),(1970,40134322102289),(1971,40136536694801),(1974,508967235126427693),(1975,2069028632356399463574783756935207),(1976,29140413915141),(1977,83569393803297),(1979,67624327618593),(1980,74357830277398995616235721),(1981,954878033323925636),(1982,9445872500154771898528),(1983,75868987556423631027691686),(1984,77379554490089514531938505),(1986,810731505945059460),(1988,3557064723),(1989,348490022356264151628021647185918056251552),(1990,3726535069854014488582),(1995,10847144912193109417993),(1998,68010268698602297288294545),(1999,139103053717710),(2000,70126147164368727669645445),(2001,999912927468372113),(2002,1013423726350483601),(2003,1040457422299799716),(2004,7637744768021169315976),(2005,9335083949870810767524),(2006,62127776047141),(2008,72544367760985911259971734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690492 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d441886011041 0x2ac04f88210272 0x3d041fd41398036 0x29462c86668877) (w 0x135c14240a58c6e 0x27e405281e30266 0x208431b894d153e 0x20d405584fb0a96)) (q (w 0x29600d809f0272 0xc0452e817f1a35 0x1b1c41a80a510fa 0x208405583c5009e) (w 0x6c04f81390a96 0x220409f887c814b 0x208400d80a50df6 0x1141f040a5813e))) (q (q (w 0x6c41a413987d6 0x20840528601027f 0x1b1c052813f0166 0x208405583c5009e) (w 0x15544c98284814b 0x18dc330844f0b1e 0x1a7c27d86e50c0e 0x2ce41a854b181e)) (q (w 0x2cc09fc6fb104d 0x1bac1128dfa8167 0xac452586070b8e 0x1baa112c26706fe) (w 0xfec3158fab1e3a 0x1d466283e3075e 0x28846c78c6b001e 0x1a8c34f84fb06fe)))) (q (q (q (w 0xa162a58c0f0956 0xa144058bf11419 0x31a441a8267044a 0x303c351869f06fe) (w 0xb6a112c0b30a96 0x99c1804285824a 0x16940598225106a 0x1b1c410809f014a)) (q (w 0x2ac1e2801b009e 0x3c64157401b9066 0x3b8c174854b009e 0x296080880f009e) (w 0x6a055c17f1a01 0x209a052c09f014a 0x2ce052809f07de 0x18dc15e84fb1819))) (q (q (w 0x2cc40c881d101e 0x462052c09f014a 0xb4c72c82af0366 0xa342a5829501fe) (w 0xb8c35840b38562 0xac42a5804f055e 0xba441140b38166 0x29400d80b30233)) (q (w 0x209c0278ee3013e 0x8962a5835a8167 0xabe69286f3118d 0x18dc2ba84d31b71) (w 0xa542ce82af111e 0x21c215ec1dd01fe 0xaf417188651d16 0x214c745885e857b))))) (q (q (q (q (w 0x27a215ec2bd05d2 0xe6c171886d01fe 0xaf4459888b0c6e 0xc063788eea857b) (w 0x1bec27d817f1e9d 0xaf404f835b8a96 0x209c05980a50036 0xaba059c33f014b)) (q (w 0x8ee2ce839b0476 0x201a112c6f70449 0x292a15ec09f0202 0x37c46a78d67041e) (w 0x18e44fc8d510746 0x16744388637129a 0xcec1a082e707df 0xb9c436457583ba))) (q (q (w 0x66440545758aea 0xd0416f8d671a9e 0xe8c40681dd0676 0x253431c89f91aa2) (w 0x292a300c6370b3a 0xe8c6b38df104c6 0x253431c89f91aa2 0x18e61a0833b0c6e)) (q (w 0x15d440c86011039 0x29400d80b3057a 0xe8c3458dc68167 0xcec4fc88eb0dea) (w 0x216426c42bd8682 0x359a2bac5d109be 0x27e447583a304ba 0x18061a0833b0de6)))) (q (q (q (w 0x235c2508d871979 0x1c4c18746b189b6 0x175c1d186b101f2 0x167419f82bd0aea) (w 0xcb215ec3410676 0x180415e80010e46 0x379a15ec59d067e 0x347c157823b1612)) (q (w 0xabe16f88648477 0xe6c11d805f1409 0x89415788528477 0x77415e81dd0476) (w 0x2cc19f801b013e 0x137a112c831014a 0x34ca07ec0fd0746 0x77415e423b8942))) (q (q (w 0x18e416f885e855f 0x77419d834107de 0x6c41882af067e 0x2960598225014a) (w 0x2ce2a582cd11b5 0x1762112c5fd010d 0x18dc157c9e905a2 0x21ec1778816857b)) (q (w 0x2ca166c01b009e 0xbbc440430f9dc6 0xbbe17788748747 0xbbc1cd82bd0745) (w 0x6c052830f044a 0xe6c40842bd809e 0x18dc6a984fb055e 0xaf4407881d0df6)))))) (q (q (q (q (q (w 0x6c05282cd061e 0x6c0ee88ff009e 0x2ce37b80b2857b 0x359c22782630ccd) (w 0x17642aa80390b22 0x21c431b89b513d2 0xb9c1cd83410676 0x2192166c4fd03ba)) (q (w 0xcfc0bc82cd05ce 0x2cc15e82250a96 0x89600d80a5013e 0x98c3b586131495) (w 0xb360e18d670e9a 0x10dc4f485d90072 0xcec31b8d510736 0x3e8407642e78682))) (q (q (w 0x303c63486a30956 0xbbe2a584fb0bfa 0xcfc17782e71021 0x27c0598225103a) (w 0x29400d81dd057a 0x1a8c0c042bd8562 0xb7c4064181981e 0x202c174880f067e)) (q (w 0x89600d82bd044a 0x3fc46386f313d1 0x36cc44042bd8736 0x117402f83d285df) (w 0x70c3a6876b0e16 0x3c4c6a885d90472 0xaf41778637086e 0x2cc0ee839b1a3e)))) (q (q (q (w 0x69c0c042ef813e 0x3df421d430f9bd6 0x5fc27d85fd1d2e 0x152c440888f0df6) (w 0x134c18043a38166 0x18dc1578cd70b9e 0x3fc14a82d30746 0x1ed2180c09f05de)) (q (w 0x219427d85fd1d2e 0xe8e17186fb0a96 0x69c00781cb0509 0x60434c86a70956) (w 0xe8c43a8863181e 0x27c2a582ef0602 0x27a437984de8397 0x6940c0430181fe))) (q (q (w 0x214a1d1c85110ea 0xbbc1d182e9061e 0x27c2a5812d0396 0x72e00d80a5044a) (w 0x10fa174c2971d51 0x1c4415b87cf0696 0x23a452542ef85d2 0xbbc131c2630632)) (q (w 0xba416685d50d1e 0x3d2c72242ef8c6e 0xbbc12bc1fd04ae 0xbbe31b8d510742) (w 0x158c187c3410599 0xbbc2ec85d31e52 0x18dc7898d5105d2 0x774363833f106a))))) (q (q (q (q (w 0x29404f80b30b4a 0xbbe11281cb0036 0x214c3f8848b0eb9 0x6940c088288747) (w 0xe5402881650746 0x6064f481330262 0x95c72e833b0599 0x18dc6a883a109ae)) (q (w 0x158c19d830e84af 0x95c2ec85d31e52 0xb9c7898d510302 0xbbc19f88350c6e) (w 0x152c2d281dd0d8e 0x6c052809f0166 0x20cc00dc2250396 0x112c223815c814b))) (q (q (w 0xb4c0a581b30bd6 0xa4c35282a7054a 0x2bd416340b38d36 0x133c30386a706c2) (w 0x60607486eb11de 0x27c052804f0041 0x43451881408043 0x1fd40bc802714f6)) (q (w 0x199438786051432 0x1a6409680a510ea 0x3a45ed83610d46 0x1a7c639883d09fa) (w 0x27c010854b1856 0xde44ce87c68397 0x21f40c0896b0396 0x13f40748bdb014a)))) (q (q (q (w 0x31cc25486a30d32 0x842a58c2b0d3e 0x40404f41cb813e 0x72e19f81ca844b) (w 0x92c013810d02ad 0x25ac3f981791aee 0x21940c08a190656 0x72c438883b10da)) (q (w 0xb8405284d1044a 0x30ac351869f0d32 0x3a45ed83610a96 0x9e04f84fd0042) (w 0x4363758a8f058d 0x4343e3899d12d5 0x9c1bc8101021b 0x1a7c35386a30952))) (q (q (w 0x3a46158bdb0d32 0x842a580a509fa 0x16341af4027813e 0x152c1978c7304f6) (w 0x1bdc63a88270dee 0x406010809f0a96 0x34ac08081b1104d 0x8404f854b0dee)) (q (w 0x201a0c0c33f0203 0x254c2ca41b1804e 0xefc23c84410d06 0x356c1888bb70012) (w 0x230c79a80ef17b2 0x1bdc2a584d11e7a 0x72e0e8864b0d5a 0x7447ab81550499))))))) (q (q (q (q (q (q (w 0xb6c0a8824c82ab 0x5440aa859482a3 0x1bdc5ec86730cea 0x5560e8864b0d5a) (w 0xd8441089a11051 0x1a7c2f584cd072a 0x6c40e581550d3a 0x34ac63a864b03a2)) (q (w 0x209415180a50d5a 0x152c37b81010302 0x21d2080c021013e 0x34a20aac83d1b2e) (w 0x6060138807135e 0x3a0e5cbfd1ead 0x1afc31285eb04ea 0xb0437486ed1ce2))) (q (q (w 0x1ab463a864b03a2 0x38c0758181104a 0x152c05286f70202 0x1332080c09f0042) (w 0x8a434f86311a32 0xcbc3b28c730dda 0x209c0c0c54b0df6 0x896080809f0042)) (q (w 0x95e4cd81d31f15 0x3bcc12b82231589 0xcbc73886ed001e 0x88e63986950df6) (w 0x1bcc2f181b3195d 0x93c1fa86631962 0x233c0b1835f0456 0x1a54303822301fe)))) (q (q (q (w 0x31cc41a86ed1ce2 0x29402786fb065e 0x38c302809f0a96 0x203a027c02101d6) (w 0x9c112804f02aa 0x13e0108b1b0202 0x55603489d703d9 0x71a111cd971051)) (q (w 0x1c5c3a98153047a 0x10dc5bd89e70e26 0x3e4418883504ce 0x20a473680690266) (w 0x13c40388210446 0x9c05285cb0202 0x406606880e809f 0x31d40e88f2f1e4d))) (q (q (w 0x17cc695872b0ef6 0x13ec08080a50dee 0x152c0108027009e 0x60417a4153813e) (w 0x166435f8cc48303 0x13ec2a586fb18e6 0xf8c11084188447 0x122c04d80c5017e)) (q (w 0x88c00787f5076a 0x1440b1882100c6 0x38c0758d29119e 0x13ec05282c90302) (w 0xde40864181813e 0x1a7c35386a30952 0x152c5308bdb0d32 0xb743da410d89f6))))) (q (q (q (q (w 0x1bec19781df1a32 0x60441384fb0a96 0x9c010810102a6 0x40604f804f09f6) (w 0xbd420588c312d5 0x13ec5308c010d46 0x1bdc2a58d2b0be6 0x14452c8b2882a7)) (q (w 0x58c0d88153026e 0x152c05286f71a02 0x13c27d80270042 0x54e0808349013e) (w 0x1fb20c0c1d50509 0x3d4594882500e2 0x1c609b813100c6 0x2ca44128ecf0fd9))) (q (q (w 0xcfc410807102ca 0x2940a98807021a 0x27c02780270042 0x82463a40278202) (w 0x1c67488020809f 0x2092080c33f004e 0x9c010810105be 0x1bac2df82c6804f)) (q (w 0x2dc42df86ea8203 0x3c1fd81d312d6 0x12ac25483850716 0x2f6c34c869f0d4e) (w 0x13f40748c2b05d6 0xac42a585a10d8e 0x20f46cb880e821b 0x18ac316846e82a7)))) (q (q (q (w 0x54c37d832f0dda 0x27c010810d0a96 0x5720a9c0a5004e 0x125c6bb84db0aaa) (w 0x3c0b1838b099a 0x3d408f8125026a 0x1ab4151824b1eae 0x25ac41e886300d2)) (q (w 0x1344620832f0656 0x43474a854b0b42 0xac40a980a5004e 0x171a0d8c09f0042) (w 0x4fc0d841df8716 0xb7441d413f813e 0x27b410541b1907a 0x1b0435f862b0c5a))) (q (q (w 0xcbc63986ed0d2a 0x25ac46f42238b42 0xa8c09980f51eae 0x88c407886300d2) (w 0xa8c0c041b18362 0x88e00781818d5a 0x3ac0d886fb10c6 0x4342a5813f01c6)) (q (w 0x294013809f0042 0x74c562410d82a6 0x18ac316800f07f6 0x1a5435f80e301d6) (w 0xcbc6398c410dda 0x8408688750df6 0x152c05280270b42 0x74c4b5410d813e)))))) (q (q (q (q (q (w 0xe2c6f28101001e 0x1a7c35384ab0952 0x3a46158bdb0d32 0x4062a585a109fa) (w 0x17b430f8f391efd 0x43209fc5a111b6 0x35dc0ae4153867e 0xe2c0c184cd0aaa)) (q (w 0x47c092800f0022 0xcec1258f5701ea 0x1ab4151835302c6 0x20744068267086e) (w 0x40441085a109a2 0x27c2a5813f0042 0x4fe08680a5004e 0xa8c7ab80f50265))) (q (q (w 0x208409f8069104a 0xcac1888153014a 0x77a09fc02112d6 0xa8c0e54183835a) (w 0x29f400741b19076 0x1ab415189d30397 0x1b8436c8183104a 0x842d0896b027e)) (q (w 0x4fe0a980a5004e 0x2ff44e98b43001d 0x1ab4151820b0d82 0x9c2d0883b0362) (w 0x3240e541b1814a 0x8c47cb874d0e16 0x39da0e5c80d0b96 0x1b0437586070b76)))) (q (q (q (w 0x15c0d981cb0416 0xa8c0f681e700c2 0x207440682670d5a 0x152c64f80a50b42) (w 0x6a40d681b10312 0x6c40aa8021004e 0x2c840c481a9035a 0x152c0a9813f193e)) (q (w 0x4341a480210202 0x4360528027013e 0x203209fc2c10041 0x54c07580e30446) (w 0x2940108101021a 0x2362080c09f004e 0x3d4594882503aa 0x1a4556813302c6))) (q (q (w 0x54c09f81011042 0x842a584d1021a 0x20a40528027013e 0x1122038c0710203) (w 0x404010807105be 0x33141da83e080e3 0x300451080e3001e 0x6b404f854b09f6)) (q (w 0x1704041862d0042 0x1c47d3837f0bde 0x8605280270b42 0x1fb2013c17d1939) (w 0x14dc369407182d6 0x129c27784e28107 0x30ec784815e813f 0x1bdc68681790d4e))))) (q (q (q (q (w 0x47435784f717c6 0x4060b589da814b 0x3a086c64914cd 0x125c276413f9752) (w 0x556253850882a7 0x8720d8c95b0975 0x8141fa84810caa 0x74e0da8e2e8397)) (q (w 0x16420efc6071795 0x131a111c5690a86 0x3e72112c4cf0eda 0x1f44448424b8ade) (w 0x95e457889d116a 0x75a13ac4070c31 0xa162f185e1009a 0x1c166c0211055))) (q (q (w 0xbae4aa88a485cf 0xf746498e9d1d5d 0xbbe63284e507ae 0xbae43c82eb0ff5) (w 0xb9c2448f5305de 0xc442c7817d02c6 0x52419a814d028e 0x1b94116859302fe)) (q (w 0xbbe35f85450dd2 0x1aac6ef824d0415 0x20b41fc8c9309ca 0xbbc24986790cda) (w 0xfe40a4814d029e 0x164c0be82e707ee 0x1b94374822d0b1e 0x20b20a6c6bf0a8a)))) (q (q (q (w 0x536173814d1282 0x53e43b802110f1 0x93609a8b9907a5 0xcc02f82951c19) (w 0xbbe0988137056e 0x20aa187c2cd1059 0xcd60a6830f09de 0x1c0a684f71059)) (q (w 0x1c41643a3866a 0xfbe019813687bb 0x8aa205c3dd0669 0x5f43fa422b82fe) (w 0xf3c22784690b2a 0x8ac43a89831102 0x260c548422b8c4e 0x1bb4188833110a2))) (q (q (w 0x9c1e7422b8456 0x20c2013ca910fe2 0x9e7b3802706d2 0x9c4058e051031) (w 0x248a013c3951052 0x39144de845301e6 0x106618988351062 0x10ee4d18c1710b5)) (q (w 0x189c21d84191051 0x9c18886ed0c0e 0x15141fb850b0456 0x13b41ca814d09ea) (w 0xcd435784ad0252 0x3562013c20d0746 0x39d4105802717ba 0x5242a286bf07ee)))))))) (q (q (q (q (q (q (q (w 0xbda013c40b1282 0xb6c0e482471b5a 0x1a4414c8eac8393 0x1c094882c8457) (w 0x23427a82ea8817 0x168c2db802f17ba 0x5f4354800f012a 0x57c293814702c6)) (q (w 0xafc0e7824702c2 0xb7c16d8f570582 0x8140038c730546 0x102c37483110dca) (w 0x53419a83a3004e 0x2361fb86bf0a8a 0x1d2204ac2b710ad 0x13b424983c10ce6))) (q (q (w 0x284053809509ea 0x5fc2ca815f05aa 0xa4c35286a71b0a 0x1c1fc808d0392) (w 0x102c37483110dca 0x53419a83a3004e 0x9e1fb86bf0a8a 0x1c01386af1059)) (q (w 0x13416d4027866a 0x1bec2b38026811b 0x2562b48334804f 0x252013c0271059) (w 0x9e37d8027000e 0x3a053c3ab09c5 0x317c4888b4f13ea 0x129c2778dc3013a)))) (q (q (q (w 0x20ac41680270df6 0xcc4012409d859a 0x18ac21086ed14da 0x9637d847f06f6) (w 0x144a0e7c56b1f01 0x370c364856b1ae2 0x20b435784a709de 0x27441586fb004e)) (q (w 0xda45b6409d859a 0xb3622186808583 0x272175cfa507f5 0x13d4053433587ba) (w 0x35c409f40a78ad6 0x13d423983ab06fa 0x64c4cc437d8ad6 0xf062b685948747))) (q (q (w 0x1bb425e86070e31 0x10661b48a910622 0x10ee2d0893b0bd5 0x10fe4e08963107d) (w 0x724532446f826e 0x4a40ad80b711ca 0x9c37d856d02fe 0x2de16e83350d5e)) (q (w 0x7aa0e4c2dd1045 0x93c1648133159e 0x11fc175896288ff 0x127415b831106be) (w 0x26640c884bb0d22 0x9c37d88210252 0x2dc2a6852d066a 0x72404e800705c6))))) (q (q (q (q (w 0x58c0c3846e816f 0x2de1718807016e 0x37ca012c54d0049 0x73c05382eb8a5a) (w 0x94053c3fb09ea 0xb8c01386fb05ba 0x27405b83350d5e 0x1ffc46987f0804b)) (q (w 0x153416e80bd16a2 0x58c0c38025014e 0xb8c01386fb0692 0x27419a80b70d5e) (w 0x13d42b58bd0804b 0x9450583fb013b 0x2dc27a80270df6 0x2dc27a8c0d066a))) (q (q (w 0x17aa012c2e5066a 0x9e35584e30d46 0x1bec2cb8dc51bb1 0x13dc2a68545030a) (w 0x29c2b583fa814f 0x164a053c5450a9a 0x61405380b78ada 0x311a053c6fb09ee)) (q (w 0x28f41fd40bd8ad6 0x5362b3814c839f 0xcd637d84f507f6 0x11be04e8ae309d5) (w 0x7c609481f11941 0x4c409b8033168d 0xca4655447f9792 0xc7c7ad44938d82)))) (q (q (q (w 0x144e30386d489a7 0x2a22293c53107e5 0x12fc25d8033002a 0x175a2bac131026e) (w 0x2c2409a8035006e 0x21a400388668b1b 0x16ee00388788b6f 0x18722dfc4690fa9)) (q (w 0x2aca300c7610fb2 0x158445e461388c2 0x77c2e44631893e 0xaec15b81890d16) (w 0x8444a41df8636 0x187c5fc4639800e 0xe466f283908ccb 0x19ce24f850d09b1))) (q (q (w 0x1c12200c4050801 0x35ea32fc6090cbe 0x1efc2b246758812 0x1ac618d8bf48d37) (w 0x12ea364c42b1245 0x1ddc19146d9893a 0x57a372cb5d0dc3 0x152450446f1888a)) (q (w 0x4c46fb81368e1f 0x9b659e826c8e2f 0x1c8e2ea8bb90ba5 0x283a395c5311745) (w 0x150c2c9472d82fe 0x25f23b2c5670ea7 0xd4099476d8c0e 0x122e24589dc8eeb)))))) (q (q (q (q (q (w 0x1de627b81171279 0x179c2f082490ca5 0x1df635a89cc8ef7 0x1ea63cf87950e45) (w 0x348a3d5c6090f89 0x8e46aa47b18c6e 0x13623dac5d91c9a 0x16023dcc49f1c6e)) (q (w 0x5e405447bf8aae 0x1a2426e40a98ade 0x17142f68c808d13 0x6b40c182dd1642) (w 0x1f1e2d082df0716 0x1f5666084ab0615 0x24123eeccf512d1 0x132a3f4ce730c7a))) (q (q (w 0x1bc00740e781ce 0x399425c407980f2 0x116c29c85868973 0x4361db810c8fdf) (w 0x1fc6621837f187d 0x3792405c26703cd 0x120c27485190882 0x29c241cc6ab094e)) (q (w 0x15c41fd483f80d2 0x15401c81349093 0x1554034824c9097 0x1aac1db89f0909f) (w 0x214e2a48ec090a3 0x2844429876507f5 0x86c10983528ecb 0x216602a89c290af)))) (q (q (q (w 0x2eaa42dc5a10fbd 0xc5c0e9485d8956 0x23061ff837690bf 0x324a463c4531c85) (w 0x15c46f248d58ace 0x39e1c080e691b3 0x132246dc36116c9 0xaea46fc4ab01c6)) (q (w 0x3a472c211041e 0x161a476c02901aa 0x3b52063c537018e 0x44427446298c52) (w 0x23be1c28c4e8223 0x1dac5c686bb13dd 0x1ea247ac7930f2a 0x13a23d4cac716c6))) (q (q (w 0x317c5a98571169e 0x120a47cc129094e 0x24076448395f2 0x244e51185949217) (w 0x5fc3b2c4ef0ec9 0x247e1de8c14922b 0x2ada496c2691b4d 0x19a2498c343068a)) (q (w 0x1abc5d7493984be 0x9ec5328f2c9277 0x139c29186a8927b 0x1aa206ac0d101aa) (w 0x132c28e883901b6 0x1aac25380d50992 0x1aac08640d58b42 0x4363108eb681b7))))) (q (q (q (q (w 0x19fa06ac00b01a9 0x1abc2764839849e 0x1544cb49418252 0x1abc5f2494d80be) (w 0x2556207855292a7 0x103c1fd84730aa5 0x256e04d815888e7 0x3ada498c33f1261)) (q (w 0x1e2438249618c46 0x25a65818bc08e0b 0x25e6375866b0dd1 0x26763518c350d3e) (w 0x7c65da82a903e1 0x254249ec6f91279 0x9242f3499f822e 0x1aac1d885a10bde))) (q (q (w 0x2f5a328c6510ca6 0x2b9c3d449a380fe 0x12342ff828e8f53 0x36e2f680da851f) (w 0x114437a842d079d 0x1bc1c349af8abe 0xf5401b83a880df 0x11442c04387879e)) (q (w 0xa7448249b58abe 0x1ad446e82fb0d9e 0x27061de8c3c853b 0x1d7214ec1690539) (w 0xfea3aec077075e 0x8542da49c38a92 0xa7614e85828b6b 0xbec491831d068d)))) (q (q (q (w 0x1e6c3bf8905047e 0x242e006890a8eff 0x14ae2638dbf0a55 0x36024e6c38b1661) (w 0x1c661b486090e32 0x275e4c8868b09a5 0x10824edc91b026d 0x10fc09949e99952)) (q (w 0xbec11f89a6887f 0x1ad42b08d510c8e 0x27b600a8372934f 0x1e4212bc2571175) (w 0x3de21dac6ad076a 0x133420d86330a3a 0x38c4e985c10352 0x1ab41bf8fa70956))) (q (q (w 0x16841da8f1f001e 0x229c54b8c3493e3 0x220c42682671256 0x188c16e82df1176) (w 0x17142e183610c0e 0x27c444e85a10352 0xb6406f492b8bde 0x6a44958cec81bf)) (q (w 0x3de431942d98b42 0x170c20b838f1257 0x37419582bf0b8a 0x81c00585a10d5a) (w 0x12c425784ab0d3e 0xfec53183be81bb 0xb6c22189fd0246 0x1b0c00687df0bc6))))))) (q (q (q (q (q (q (w 0x168415180dd0d52 0x24aa258c2090d5a 0x339c2e285c3082e 0x12c406f80e30586) (w 0x1aa418586c10d86 0x1684356820701ba 0xfe436240dd8546 0x1b3c668882a81bf)) (q (w 0x1dec1ec83d70b1e 0xfec28e85230e02 0xb6435486b301be 0xb7407180d719ce) (w 0x181c1168623058e 0x33742e285c3082e 0x1ab40e8820b0352 0x37400582a30b42))) (q (q (w 0xa8c06882da8017 0xb1a005c6ad0016 0x35e0d485c3045a 0x35c105811f1ead) (w 0xa8c2d080dd0016 0x82c2598a4c8017 0x339c31183f9058e 0x6b478f85c3077e)) (q (w 0x33242e040dd8012 0x25ac30f8f3d12f2 0x12c1dd8f570ca6 0xed40ea87df0bc6) (w 0x168466e82a30d5a 0x3a06fc00b001e 0x225216cc3b51e3e 0x248a1ddcce9000e)))) (q (q (q (w 0x15642af831d018e 0xd7419d83410da6 0x21e444f81690a6e 0x1ad41dd88151126) (w 0x1f7a063c2e105ba 0x744501864f077e 0x3c7c67382c712d6 0x168406f8009035a)) (q (w 0x126459b40df8546 0x22744538883115e 0xb2416e80c701be 0x18cc195820a818f) (w 0x339c1c480d7058e 0x3c7c06e85c50b86 0x280c0ea800f035a 0x168435685e30bc2))) (q (q (w 0x3a06ec00b0546 0x17140158ce7076a 0xa8c2d081a901ae 0x12c16d40d78016) (w 0x1ab40ea87df06bb 0x2c00782a30b42 0x148428d858e876b 0x19ac33686a907f6)) (q (w 0x141431983090c92 0x339c1c482c7018e 0x6b478f85c50b86 0x1ab410583b505c2) (w 0x37431a82a30b42 0xefa063c0d701be 0x1f7c025800f1e3e 0x31c0e8864f1eae))))) (q (q (q (q (w 0x37400582a30b42 0x177c1ae83be818f 0x37632486ad0546 0x3a06fc1d51d39) (w 0x75406f835d9396 0x2c06e85e701bf 0x37635680c70b42 0xd7600781ad06b9)) (q (w 0x2c2d080df0bc5 0x3ec206fc6ad018e 0xd740ea87df0096 0x31c00582a30b42) (w 0xb6406e40c781be 0x2c2d080df018e 0x1684005835c818f 0x1ab41de879081bb))) (q (q (w 0xcac324863281bf 0xe2416385c307f6 0x1684007802b16aa 0xb6474e85c485b3) (w 0x74406b820b12b2 0xa8c35685e70bc2 0x31c06f80dd0016 0x1b7431942d98b42)) (q (w 0x82c35481d10e92 0xb1c1fd8959095a 0x17142e18ce70712 0x1ab406b800f035a) (w 0x37c06e800b0546 0xb641db83b10b42 0x17b441a400b818e 0x48c65040c78016)))) (q (q (q (w 0x1ab45ba40d7801e 0x37600585dd0546 0x1da4603849f09b9 0x117422987850f1e) (w 0x376c5a680191182 0x21da06fc2671342 0xe5440980df05ba 0x210444282e11126)) (q (w 0x2c2f885ef0b4a 0x3741ee42d981ba 0x268444342d985b2 0x22921c4c843102a) (w 0x37416c889b000e 0xc8206ec00b0bda 0xa8c0d682db0096 0x20a406f880685b3))) (q (q (w 0x17c42f785a51042 0x12d400582e1072a 0x4ca06fc0c701ba 0x198c11e81c70072) (w 0x171c3c286070e96 0x2d340c480191182 0x1a41b089e71bb6 0x2054443838904ce)) (q (w 0x169416480df1086 0x17c42f785a10b96 0xb8406e84b5072a 0x39ba06fc0c70016) (w 0x1e141bb80010032 0x71e3b587690e9a 0x1ee430382d90b8d 0x2d3422e8453038e)))))) (q (q (q (q (q (w 0x220c03489a106c2 0x20f40a7887510f2 0xb7406380df101e 0x16842e585a50592) (w 0xb841ca85f10bde 0x12d4356800b0bba 0x106c1fd40df81ba 0x35c4e681830a3a)) (q (w 0xedc2538b290d52 0x177406e80df077a 0x2c15185a10d5a 0x13342a786c481af) (w 0x2e3c29484a7070a 0x33043ea84ed0a52 0x129c35480d70246 0x37635685a10546))) (q (q (w 0xb1c36d841b1901 0x37e4e681ad0306 0x48e09581d51941 0x37206fc0eb01bd) (w 0x48c06f800f01c6 0x168435684a70d52 0x37600585ed0546 0x37e0d48333058d)) (q (w 0x1b12081c2a30205 0x1f54294810301be 0x274c07182a31982 0x47e08f85a10d5a) (w 0x17ac36283f90ca5 0x8b40c1800f03aa 0x81410381a9058e 0x17b415185a10d5a)))) (q (q (q (w 0x48e08f80d70016 0x1b141fb87c717f5 0xa8c354811f0206 0x2fea095c6ad0b42) (w 0xb1c16d81c7835a 0x1aa408f812b0612 0x4ae35685a10546 0x10ec1848e9d058d)) (q (w 0x48c09585db03aa 0x1aa408f80d70016 0xb8435685a10546 0xfec2a784cc8247) (w 0x10ec105864f1bca 0x48c35f86c101be 0x168415186a901ae 0x3eac1fd40df8d5a))) (q (q (w 0x48e25482bf066e 0x193c09181c7058d 0x1ab421d81030416 0x47c06b82a30b42) (w 0x114c77340df81be 0x208441488351af6 0x20dc36a86d10a22 0x106c26785070aee)) (q (w 0xb1c2e383110c0e 0xe141fe84b50b42 0x6a431741238042 0x1ab40ea8aa08257) (w 0xfd406b800b0bda 0xe1409580df0412 0x20b20e3c2dd0b42 0xb840d68e510246))))) (q (q (q (q (w 0x17bc15181c7001e 0x37400585ed0be2 0x82432940dd823e 0x48c09281028247) (w 0x3ac00781d50bd6 0x2c2f686ad01ba 0x4ac1fa811f01ae 0x37a06bc5a1070a)) (q (w 0xb74163862d0656 0xb840d681830f8e 0x35c0c0800f01d6 0x35e08f82a30b42) (w 0x32840d989e7100d 0x102c1ee82670546 0x2a063c0c705c2 0x2082063c0c7144e))) (q (q (w 0x31c00580dd8be2 0x2e72880d71056 0x209a063c3dd1055 0x242c26540d78f92) (w 0xda44bb40df8952 0xb6c15182f68207 0x48e1bf8960823f 0xfaa092c1790445)) (q (w 0xbec0b8412b8902 0x2f20c0c6d302e3 0x3af416940bd830e 0x75646a8486838f) (w 0x232a116c6010cc1 0x1004389897d06ce 0x127c32189ff0ebe 0xd0c3798dbb117a)))) (q (q (q (w 0xf3a15fc39b143e 0x10dc214861906da 0x100c67242d98f36 0x265a16ec40112fa) (w 0x248c16c8429046e 0x137c26c849f0942 0x1d6c6aa87d9120a 0x241211bc75f0ec2)) (q (w 0x172c00d42d9847e 0xc862b68e4e8037 0x243a199c17d1f49 0x5f4245433789f6) (w 0x446257811086cf 0x39621b6c6f91e41 0x1a5479e43898df2 0x2962b680a4876b))) (q (q (w 0x10fa1ddc3690971 0xfe405943bf825a 0xf5e0ee85be8167 0xa121ecc37b0219) (w 0x90633f85e30482 0xa1618886071bc5 0x191a205ce9f0d25 0x105e76487e31d4a)) (q (w 0xc7c6f1821712d9 0x34d429e897c8877 0x1b4a21fc7690f66 0x1cb2245c6b70a1a) (w 0x1c44b4499998a 0x12c622d8e46895b 0x1712259c5bb10ed 0x24021c1c5ef0706))))))))) (q (q (q (q (q (q (q (q (w 0x12e635585a10bde 0x1be430f8a6b1451 0x136637b8c12899b 0x6b40d28f7b0481) (w 0x2fe42d086ab0bc2 0x2262120c5ed1d6e 0x21ba282c0070042 0x306c34d45078d5e)) (q (w 0x141628288a28a1b 0x10a621484271209 0x6e415801b106d 0x144642680211081) (w 0x146e11c823f0bb1 0x14861e988c107a1 0x165a291c5690ea5 0xe4a294c593081e))) (q (q (w 0x303a1c9c3e1082a 0x20122b4c4a90a86 0x174466b458f82ce 0xc0607f83010aba) (w 0x267a2ddc4f9174d 0x157471a45bf89f2 0x3afc56945db81fe 0x12a42a18c2a8bbb)) (q (w 0x126c24e8d8a8bbf 0x120a2f0c4bf0976 0x102454445eb8ada 0x17c61b484bf1b02) (w 0x18be67d8a3b07f5 0x4da335c49b1969 0x2e9235bc13111e6 0x13d439646c384b6)))) (q (q (q (w 0x378a362c6fd0912 0xb6236ac6171b92 0x1e3c4f646dd8aba 0x25f235bc1370d6e) (w 0x17941ea47498a5a 0x2045d0436586ca 0x30fc00f89568bcb 0x11442c247538d46)) (q (w 0xfcc30c8dd68ef7 0x215c6f147918fb2 0x1ad40c0897c8f67 0x2ae37e80aa8303) (w 0x7ac2be80b508e1 0xea401d803d026a 0x1f843ca87a70c8e 0x10943cd879f0ed2))) (q (q (w 0x1a45878e0b1342 0x1e9e5a486b506d2 0xa061db856b0501 0x1b3a3b6c52d0ed9) (w 0x1ee629c85810806 0x291a035c6f900d5 0x38aa148c291091a 0x24e23e3c45b06c6)) (q (w 0x213665a87d58c22 0x34d2180c301195d 0x156c2c048578ab2 0xe540a948bd88aa) (w 0xf520a9c9bd1b02 0x3ec73348cb80be 0x183c78886d091e7 0x6cc013490188ba))))) (q (q (q (q (w 0x45c3788d2c804f 0x243e2228df48de3 0x3712495c6f7127d 0x17f447e83e70822) (w 0xc9e193882291fb 0xcbc2a5804f00d5 0x9fe244827e809f 0x26b2197c32f1045)) (q (w 0x150c61b4939880a 0x25860108836927f 0x1ada4bbc0f71785 0x16ce2d985b1080e) (w 0x1ade2d085ed17e5 0x12b24a1c6f71285 0x300c65a44ad8042 0x267e2328d4492f3))) (q (q (w 0x27024c0c98113dd 0x308c00749ad8236 0x270654e8b8c937b 0x241a33ecf010cf9) (w 0xd0c07b80fb044e 0x3194007422794ea 0x274e4ed8a9c939b 0x3c324f8c3171569)) (q (w 0x27d616982fb0472 0x2ef24fdc4071779 0x26dc25f80190b5a 0x8e40e04a01920e) (w 0x248a0e0c29505a6 0x2472501c3451c02 0x1404074891d8a92 0x281609084ea8a03)))) (q (q (q (w 0x11fa504c3af07c1 0x13c447c447f96b6 0x282e14c8db491f3 0x136026804307c5) (w 0x18a2506c0630ff1 0x1b140634287850e 0x28742a480aa943b 0x287e1d68ec4943b)) (q (w 0x2f4a510c3611915 0xfec0bf84fb0dfa 0x150c0554a23818e 0x2ae41a80c71446) (w 0x2aa511c8d507f5 0x2472055c8350d8a 0x2874055491d89f6 0x9c2055c829106a))) (q (q (w 0x12ec25f89390936 0x1b4c4cc821b0326 0x248a50ec6b5136e 0x2e144114a279c72) (w 0x378c10b82ba945b 0x15744164a37863e 0x28f629b882a9477 0x1a02520c01d001d)) (q (w 0x111c36086db1726 0xeac16b84e30d52 0xe247cf84751892 0x1abc37c84a709e2) (w 0x111e5bf899885af 0x22a40c982d7112a 0x227a16bc6f9108a 0x2bbc3fd46a98c72)))))) (q (q (q (q (q (w 0x16ca523c843102a 0x1fe42ce819302ce 0x1c25685111026 0x14143548a470042) (w 0x42c09945b38d8e 0x1e341b989ed0006 0x186c3e787d70e52 0x2c2c203840d1b92)) (q (w 0x16740c98b651a2a 0x23e635788f886e7 0xdce4208373112d 0x2bbc3ff8193088d) (w 0x1b1c1b98821088f 0xc8a1b9c8350df2 0x265c52a8dc90ee2 0x1a44346849d056e))) (q (q (w 0x266425f84bb0032 0x189468c84210a5a 0x108636383fd0902 0x24c21085510711) (w 0x5240ec80090062 0x81c17c89c51276 0x23e409486f90692 0x81e5c0820a8127)) (q (w 0x1be41718aa90126 0xfd424083568127 0xe245c985510db6 0xd5e37c86c10d7e) (w 0xdb455480930b65 0x2262049c6f905c6 0xd5c049881306e6 0x16cc26882d711f2)))) (q (q (q (w 0x72405582c91552 0xdb437c82e30b46 0x24e17288351052 0x1b9c312851f0aa1) (w 0xe2441686f911f2 0xac4172807b138a 0xfea103c6f9040e 0x1afc1da8c31050e)) (q (w 0x17cc35682070d3a 0x1be40e480ab0126 0x542049c8351052 0x230c32581d10d4a) (w 0x22520a8c5f30d5a 0x74642288a90746 0x202440c83a31025 0xa1e2238a0c840f))) (q (q (w 0xa1c420847f108d 0x23e410381d1026e 0x2ac296817b0b66 0x54417281630392) (w 0x24c13d820900d6 0x20a41b686f905c6 0x2c2c41941d1906a 0x72441088310326)) (q (w 0x9ec104806b02a2 0x20a41b682e30126 0x1be40e886ed0c0e 0x10344104093906a) (w 0x22820a8c3111062 0x54404941d1895a 0xb9c41641518392 0x3ce43528b77040f))))) (q (q (q (q (w 0x5442fc861f196e 0x1be40e482b11052 0x20d40498a650662 0x14e46f4409385c6) (w 0xd0417e8f0482a3 0x9ee3458bca8413 0x1d82143cb8b12bd 0x9ec15b42d7863a)) (q (w 0x4a40ea859084f7 0x2a1441343318ada 0x1f0441843579062 0x26604c882286db) (w 0x8da1b9c84b19c1 0x3ba11bc9c7072e 0x71a1c4c649076e 0x38c163439781ea))) (q (q (w 0x155c7a642a7854e 0x108630489b8876b 0x217a223c30d144d 0x45c543447f863e) (w 0x1be0ba806e895b 0x25a2a8ca311491 0x25e06280bf0442 0x34d205fc5571bf9)) (q (w 0x2d6470d40c58c7a 0x121c69685988443 0x1b422abc187017a 0x22822ccc31f11d2) (w 0x33e432a45a38ada 0x58c0b387f5051e 0x1b6e0de880a8b67 0xf0a3b8cde5098d)))) (q (q (q (w 0xfdc3f348099a7a 0x5560aa84e487ef 0x12b23f3c05f0265 0x1602405c3ab09f2) (w 0x1642420c4290abe 0x211e2b484fb198a 0x39342b18345087d 0x1ad46a889050686)) (q (w 0xeae1d58c8e9097 0x1a3c34685ab0571 0x18fc11a86668b57 0x1ece3d98e5290bf) (w 0x892288c0070a21 0x250a112c4ff06fe 0x379475b48c3890a 0x156e2ad877a91d3))) (q (q (w 0x16623bdc5310b05 0x85c52545998d22 0x250e23287d49277 0x26e649c845d07a9) (w 0x208a074c0e91045 0xac407642c7858e 0x3c615880f081db 0x208a071c0e31045)) (q (w 0x3ac41140e581ca 0xb0e161882281d7 0x208a16fc2df1045 0xa8c41142e185c2) (w 0xa9615288228547 0x208a195c32b1045 0x6a441141a5834a 0x6b60d688228353))))))) (q (q (q (q (q (q (w 0xbca17bc2b105ed 0xac417842f38562 0x6be15881ae85e3 0x208a4e2ca331045) (w 0x25ac41149ed9472 0x2386470882292d7 0x208a506cb671045 0x2e744114a279652)) (q (w 0x28ce63588229463 0x208a492c9251045 0xac461f4a3999b6 0x29265cf8822948f) (w 0x23a494c9291045 0xac4769408f8562 0x294e78f8822949b 0x208a52acbad1045))) (q (q (w 0x60c41140b38166 0x1ee158807a8307 0x208a52cc2b11f09 0x217441148df91be) (w 0xd761ae882290bb 0x37a4f4c2b113d1 0xac448540df8562 0x2e00588229217)) (q (w 0x208a2efc5df1045 0xac43a942418482 0xa9e15388228ea7 0x208a3f8c2b10fe1) (w 0x13c41145018a02 0x1ade35b8822809f 0x26fa112c2b10449 0x3a2200ac0150026)))) (q (q (q (w 0x16841c142b181f6 0xa842d085ef149a 0x167431b87228543 0x375c69084468707) (w 0x1c8e35a86091afe 0x3a041e948239692 0x2a740994a4d8852 0x229452187fa94b7)) (q (w 0x297675182ba9487 0xf4a530c65707ad 0xaea50ac1eb142a 0xd146fc4a638316) (w 0x62c1a1829505a6 0x122c69a4a678322 0xbec11a8e3e94d7 0x378c6bf86631c6e))) (q (q (w 0x29b635a8e4d120a 0x1082317c6fb0c5d 0x375c75c892306de 0x13d457f44218c12) (w 0x13bc253877094e3 0xd743518c428ee3 0xf841f58045144e 0x157472e404590ba)) (q (w 0xb5e18a82d694e7 0xcda53bc60914d9 0x14ac1fd4337894e 0x1a546118a5909d6) (w 0x14ae19b84a709ea 0xecc27a84eb039d 0x159c2958c92839f 0x237c06884eb07f6))))) (q (q (q (q (w 0x3619b84f5001a 0x319425384f51379 0x46c0e7400d801a 0xcdc6c780e1001e) (w 0x129c27a84c9001a 0x150c50283fa801b 0x2902070c00d0a92 0x73e26283e30a2a)) (q (w 0x73c26583811399 0xfec6628b4f0ad6 0x15242a184a709ea 0x19d2006c0e1001a) (w 0x38646e8de30916 0x73e6578d8909bd 0xcde0de827d1ad9 0x73e07f86f3039d))) (q (q (w 0x224a1c0cce91095 0x316c6a444c59d36 0x132e00684d91b86 0x842db8025029d) (w 0x21ca26cc4d10c72 0x227445788a70642 0x21dc190814e89bf 0x34641c8414f804a)) (q (w 0x299437d814d19f6 0x342a58dc302fe 0x21a443184ef1a92 0x137c417814f10ce) (w 0x53c26c8836829f 0x2744f38864829f 0x24bc2a2854d07f6 0x20ec4068a6506be)))) (q (q (q (w 0x9437d80a71dde 0x205a1c8c4b5018e 0x13660f5806905ca 0x14c25e849d0e0d) (w 0x1e341ba82e5102e 0x100c30e87cf0fae 0x79c33186670322 0x1364049897b03d6)) (q (w 0xe4443588450392 0x1366171886a8723 0x27627a809d0e49 0x1fcc04e8c7d10c9) (w 0xd7c146828b10e2 0x1bec777856d14ca 0xe4426c80c7004a 0xe460a78837096a))) (q (q (w 0x16543fa83331a59 0x2204333844f08d2 0xe347d48c4489b3 0x7cc2a68d2d001e) (w 0x328467b804703de 0x5240a2808f1452 0x82c36082a9060e 0x4a40ad815f05be)) (q (w 0x12cc0f880a50ada 0x7d433e894e811f 0x7744318ca113aa 0x111469640a58c4e) (w 0x2943538d7509da 0x13640f8808f0c4e 0x15b40af88750d5e 0x23e43184b30252)))))) (q (q (q (q (q (w 0x29614986a119c5 0x275443f850d1cb9 0xccc69680a51942 0x114c20184690fea) (w 0x220433186670c0e 0x21ec003808f1df6 0x4a416f81dd10ea 0x218c25a88370966)) (q (w 0x5f4646880e811f 0x21ec047816302f2 0x1bc4198408f90ea 0x1fd40bc877909ee) (w 0x7ac0348067101e 0x15b443a808f107a 0x20dc25986af10f6 0x1792047c863096a))) (q (q (w 0x1a9c65081d903ea 0x3c66283fb0762 0x35c464984e509ce 0x23c27a8c6509d6) (w 0x21ec2b686af0252 0x12d41c888630966 0x8d411c823f029e 0x8c40fe8341068a)) (q (w 0x312446a8de4811f 0x29625384ef1a92 0x28020a2c6510ecd 0x1ad429b84bf1272) (w 0x26dc56a8a008293 0x7c60c58eca829f 0xdec31085f90b81 0xc8c3bb87d883e7)))) (q (q (q (w 0x102430c41f58c36 0xc6c3698bcb0553 0xe3634d8f3a860f 0x17221c8c05303d9) (w 0x215a26cc5fd034a 0x8fc33344e790be 0x1b8c319423f84aa 0x38e40c982a88a2b)) (q (w 0x3602154c1ff1bfe 0x113c66a452b9512 0x17fc14786830ff6 0x171c117802e851f) (w 0x6f4419402f8356 0x331c3da41ab9392 0x138431b86b51bfe 0x6ac434886f10e6))) (q (q (w 0x154a0d5c4a7092e 0x6ac07a8141030a 0x12a431985c70312 0x6ae351802f0a5a) (w 0x6ac117c0211059 0x129c1ca8821106a 0xebc468800f0182 0x17e42f783f507c6)) (q (w 0x268c2a084ff07d6 0x1504178837f1932 0x20f44d285108357 0x1a3c4a544e19086) (w 0xa6c15a82571172 0x25cc31985c70312 0x95e25a85a50042 0xd0420182630c01))))) (q (q (q (q (w 0x320c19d868f1496 0x18dc2e9826711ba 0x95c45188a510f2 0x8406b42578b4a) (w 0x13842968257105a 0x17e424b83c50a5a 0xbc06083f5072a 0xebc468800f0d46)) (q (w 0xdfc1f183eb0bde 0x129c64c89a30a82 0x35e0d582e509fe 0x6b40c18515058d) (w 0x3c060802f01ae 0x1a9c1fa83af11a2 0xfac2fc83e30d46 0xdfc64c89a309fe))) (q (q (w 0x20cc36d8824805f 0x79a060c821106a 0x6f436585870cba 0x21fc43d888110c6) (w 0x1c9c0c480c111f6 0x106c0a085c702c6 0x28cc07485010a5a 0x1a8c1e285a505c2)) (q (w 0xfec1ca85f90a82 0xbc1e1804b0952 0xf8c1f585ef094e 0x32644d184ff06fe) (w 0x5040bb82f08183 0x35e08784ff0986 0x35c1a482db05e1 0x12c02686a70d32)))) (q (q (q (w 0xfac2f784a70786 0x268c27f837f07c6 0x150464c802f0182 0xadc10c887281af) (w 0x146c666410f918a 0xc5c41981bd1a76 0x241c0c88837105a 0x43c25388251042)) (q (w 0x18ac353869905b6 0x30406b89e90c0e 0xfec1e1804d0096 0xf8c2f78395005e) (w 0x13fc1bf854107d6 0x268c25384a90d46 0x12a4239802f9932 0x1a3c18287ca809b))) (q (q (w 0xaec15b818b0322 0x35e12a863a8183 0x43e36687bf1a69 0x248c3f683fd0dbd) (w 0x43c33480bf04d2 0xc7c41688bf01ae 0x113c24b80c1062e 0x20bc4198821106a)) (q (w 0x17e42f78031106e 0x1346c78225001e 0x12a40178cc5094e 0xdfc47e40319932) (w 0x268c25486a309fe 0x8ba026c02f1932 0xc60268031094e 0x28cc416802112a9)))))))) (q (q (q (q (q (q (w 0x129c0178cc50062 0x8bc58c402f8952 0x19a2018c40f092a 0x11ac13480d7021e) (w 0x208441a87ed117a 0x20dc54983171066 0xebc7cf882d105e 0xc6296803107c6)) (q (w 0x15a42a48cc5043d 0x3c03a89d106fe 0x13fc01780e71932 0x2fe23b8abe809b) (w 0x3061f180490045 0x146428f811312b5 0x3e7c0ba80c112aa 0x1d427f8031017e))) (q (q (w 0x2fe2f78c608063 0xf8c7cf851912a9 0x46c1d983ab09ca 0xc6018807509fe) (w 0x146428f813b02b1 0xf9c4aa804b0092 0xc42fe80870a82 0x1d405f8c43138a)) (q (w 0x39c64c800f009a 0xdfc01789d109fe 0x1265eb83ea8063 0x20bc2c381631011) (w 0x146428f83b3009b 0x1d41fd80bf07ce 0x2744207844f0a5a 0x17e402484750912)))) (q (q (q (w 0xbc0188c9901ce 0x39c007837f09fe 0xbe64c84ff005e 0x20bc4038d9f0fd9) (w 0xf842278489091a 0x14b42fc802f06fe 0x307c35689268063 0x12a428e8c4311da)) (q (w 0x3e9c1ec81890aa6 0x13440108b190786 0x21ca024c5770062 0x3b46b8897d120e) (w 0x154c014882d0a32 0x310c0c486070c3e 0x1a6475785c103e6 0x17e4017837f0d2e))) (q (q (w 0x6ba03ac5770a5a 0x32542a982e30396 0xa44838a59104a 0x25f430385c90312) (w 0x77c41385770a5a 0x20dc01785f919be 0xec41bf8c891f3e 0xc40248075105a)) (q (w 0x1d62a586a88093 0x562043c049105d 0x110c34180bf8b16 0xfec0fb8441088a) (w 0x3b452c81af01a6 0x1704621801f0452 0xdfc34b86991d5e 0x15a424485f9005e))))) (q (q (q (q (w 0x9fa060c7d10a92 0x7404440e78dfa 0x165c3a981871886 0xbc1bf8bd501ce) (w 0x1bf43e884890bf2 0x39e2d08f788113 0x122405f89bb0b2d 0x31bc06980d100a2)) (q (w 0xf0c2228bd5001e 0x15a42a480c101ce 0x2fe01880870fa2 0x20400e87531885) (w 0x77c40740c186fe 0xfec40f8a1f0112 0x15a42a480c1017e 0xdfc03a80870fa2))) (q (q (w 0x12401885f9005e 0x21e006882e8063 0xf0a018c0490062 0x154a024c3f507b2) (w 0x1a8c03b81f30fa2 0x37c62189d90fe2 0xdfc01880091216 0x3b2018c5f9005e)) (q (w 0x133c35184ab1f42 0xbc1bf8031098e 0x11d43ae40318bf2 0x12ac1fd8a47001e) (w 0x2822044c5f906fe 0x3a05fc3fb08ea 0x3061bf803110ba 0x2fe05f84810271)))) (q (q (q (w 0x34652986a311c1 0x3441bf80bf0181 0x13205fc5f90062 0x14b42b483f9089e) (w 0x31442d081390a3e 0x17e4068800f0d2e 0xc4263851910ba 0x13605f84a906fe)) (q (w 0x201c09b816302b1 0x131c28c851f005e 0xfc02080510952 0x2fc007804d07ce) (w 0xc442e85f901a2 0xb0c4ab403f86fe 0x2fc2548c43007e 0x201a018c5f90062))) (q (q (w 0x123401fc289005e 0x4dc03187ec809b 0x123402688071042 0x7bc077404d805e) (w 0xdfc7d38eb70cda 0x13401883db0bf2 0x200451b8150817f 0x1574674858502ce)) (q (w 0x201c6ff882d1bda 0x123422784f1005e 0x6940c48031017e 0x233c41240c1809a) (w 0xbc01f8807105a 0x1fca01fc2df09e2 0x3461478d4102ce 0x203435a8a371405)))))) (q (q (q (q (q (w 0x14e42bd80d11036 0xb8c2d988fe81a3 0x77c2c280d10592 0xfc71c897d1476) (w 0x19dc28581fb0366 0xfec30386790cda 0x17e401780c10b92 0x11d4240848d089e)) (q (w 0xdfc02681dd07be 0xfe01884f1017e 0x1fea05fc58f103d 0x2fc010881502ce) (w 0x136419285c08183 0x17e41bf861f1db2 0x113c2c3852d106e 0x123401f80c1009a))) (q (q (w 0x20bc017803109e2 0x20ba01fc03109f6 0xaea026c03109f6 0x10416d40c18636) (w 0x232020c3e50086 0x17444ae404b8096 0x35044c78cd71d02 0x25f41a285390a62)) (q (w 0x20b2046c0ff0aba 0x201a068c03109e2 0x181c32b802f011a 0x22e2046c04d01a2) (w 0x35044c78cd70ba2 0x23440f80ff16de 0xbc30f80d10aba 0x1362046c04d0bf2)))) (q (q (q (w 0x2342e48189120e 0x175a069c5f906fe 0x228c0de81e91dea 0x3fc19b40df9086) (w 0x335c0dd872081cf 0x32bc3dc898f076a 0x157407388b90d6a 0x841e2882101fe)) (q (w 0x62406980df100e 0x170475b85c90b36 0x17e4017837f011a 0x13401f803109e2) (w 0x2262548088811b 0xc6c0c485130b91 0x14b42fc837f0182 0x13c440a8021103e))) (q (q (w 0x23447f802f0062 0x33a441640c183ba 0x25f4303867f0c6a 0x39f405f40d3851a) (w 0x1574750858302c6 0xa3406988a710e6 0xc427885f9005e 0xdfc046804d007e)) (q (w 0x187c1ac40bf8a5a 0x2fe01f85f9017e 0x34e01884f1045d 0x7dc13b894707c9) (w 0x172438186850cf6 0xfc27d85f91d6e 0xc405f80d306fe 0x229c625888281bf))))) (q (q (q (q (w 0x14b4278897d01db 0x13406980c10062 0x2fe06f8607017e 0x17243038749106d) (w 0x3062fc837f1db2 0x34e01884fb1631 0x1c2435682d5183d 0xfec1e1851d105a)) (q (w 0x124260804d01a6 0x17e41bf801f07ca 0x2401884f1007e 0x2605f80c1035e) (w 0x874024cb190ca9 0x17e400482050246 0x304018803f09f6 0x2601884f1045e))) (q (q (w 0x209205fc7b90efd 0x21ca004c08d0012 0x2034010855d053a 0x134278802f10d2) (w 0x24018852d011a 0x19ec12280488183 0x14b44be86070d0a 0x124076881e8093)) (q (w 0x20e2024c7030a5a 0x6cc2ea81e70c6a 0x1a5c2cd8bfd023e 0x17040c481ad1086) (w 0x187c76c80210a0a 0x2c0e482df0092 0x13ec278802f0182 0x24018804d007e)))) (q (q (w 0x2092004c37f0bf2 0x12c0204049811a 0xe5468b82b88083 0x7e41f2404b905a) (w 0xc4278803f0096 0x188c0d7804d0312 0x255c014837f0b82 0x7140d7404b8bf2)) (q (w 0x235c31a80f5043a 0x1a2c068855d0dea 0x12401f85f90572 0x13401481890096) (w 0x53 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,712789),(4,1085493419110473929),(5,127008962437172),(6,123709488275657),(10,46732801024005),(13,68176633847892),(16,16980287575),(17,66800826099900788803485832),(18,139103321989303),(19,71939609662750368669941799),(20,72846230199944399373377589),(23,125908377215129),(24,1085493418774929609),(31,1085493418573570249),(32,609136624700695609695198920839),(34,574473397201542205999301558324),(36,1085493418573504694),(37,72846230258497794014879797),(38,1085493418573504608),(39,633901773564549396598755688500),(53,9335137974922719477920),(55,936832844864520327),(56,79171347292193),(57,391843407506776071),(58,1139532216122646624),(60,84122438606985),(61,1139537709519003701),(62,7969916788280344584325),(65,563017030140862524),(67,118211795820640),(68,596756317797989577106949963829),(71,8322285615),(72,10805051408),(73,1139516820878655560),(74,1153060607929049172),(75,62871669612198455084646532),(76,8412152194057900466201),(78,77380587521269540593410208),(79,9076811516241478590662),(82,76473634920157584555679894),(83,1139534415212847257),(84,123708950913159),(85,123708011053128),(87,67102983830884593691656326),(89,571990867366727629550089830422),(91,9445746396616225120416),(93,10773348932546904498180),(94,77379554463065167384551569),(95,309521885637935053062493675574),(97,74357202849376718119764033),(98,37783101327077308130345006),(99,1753300),(106,69823915677937673894011027),(107,508963388110790697),(108,88859811120687052333850660),(109,1085494519158989007),(110,128108608659496),(112,4612118416224055574588),(113,117107988783156),(114,84122639835188),(115,463918594066292761),(116,117108257234996),(117,117107988668468),(119,1071984270166769830),(120,954845044417790005),(121,55531042119757),(126,463922444504342535),(128,436884902009708561),(129,486444291267928137),(130,62129319927895),(131,3172948079714691497988),(134,1085494519158907076),(136,9076770979995400216723),(138,88859848194340627136561192),(140,12953395252),(146,8302021240249244057753),(147,9076838537839242788999),(149,72846340893921841952358536),(158,117112150016204),(159,70125667467947571359662214),(162,8855477612803018834121),(164,309518863323345474195762356268),(166,9445872500154771898583),(167,309518863138878033458666840108),(168,37783027504065619404734508),(169,609133602644171254339820191817),(170,554664240915889296254937792662),(183,1824010627857973264),(184,490927547849539630),(192,563000535251583022),(212,125905692565556),(214,125905155432500),(215,774711505958502453),(216,50583239622709),(219,12953329760),(224,255033179546553311831286497284),(227,88859811125191751070040070),(228,12953509940),(229,72846340956972236735357093),(231,8560329642743888797721),(232,139103523487844),(233,17531453724441157293981700),(234,74357239914028594581651601),(248,490921499461754888),(249,1085493419445952713),(250,307042983687456034620703195180),(257,220455974060076),(259,2072790),(260,1819489987142688800),(272,1787959291387576345),(273,8302021240249244057760),(275,463901001746030617),(277,30226281761150422068125702),(278,2515298598550835377058386100469804),(279,16980295893),(281,33852284393686771089858576),(283,11419342039569402597539461141567576391942203097132),(285,51682885181459),(287,62127776063529),(288,4888650045273899197649841059971124),(289,139100905013300),(293,8302025743848468381841),(294,4990022472863264430258459691393032),(296,88255274419400942658322436),(297,483381),(302,55529699713069),(304,292766964148019217),(310,19344953156848290564997136),(312,33853944789827131569438764),(313,106115355779241),(314,13429734148748914237484),(316,77380587498735597725679761),(317,563009331411779637),(318,499947391085232153),(320,8523409190181364228249),(322,15906349181),(323,34155733500347324243025952),(328,8892235973166716035207),(334,4612122919274463789081),(335,3763586205429203845164),(336,76473081517822177854128181),(337,12282388532),(338,12550823988),(339,959370085729984564),(340,110016861775403971802210345),(341,4169401057655868891161),(343,495452589698629687),(344,30239321432071),(345,405366852517634092),(350,463918595274367001),(351,37783027504060120504393772),(352,486445391383535689),(353,11074183220),(354,35737819324449),(355,846774597487591476),(358,77380144848943670346965168),(363,1842040971433844782),(364,8389378095),(366,68724644716614),(367,12282306612),(368,12282175540),(371,2072663),(372,4362559541),(373,14832787541),(374,11342651444),(375,3173168776439746789401),(376,105565331456053),(377,100066833662005),(379,105564391800885),(382,1819489987679658030),(383,15089724912360936071214),(384,31133418946813198321524758),(387,901258132033129809411611992108),(389,1108009767241474203),(390,563017031214342189),(391,16980295764),(400,123709488275639),(403,106115557081140),(405,139100906020916),(406,3726683684792017559557),(407,139101174472756),(408,609134509523300706302943297681),(409,123708950888593),(410,76472860093845647872565441),(427,8412580057467071143977),(429,1139534415078695105),(430,70126147164364874680680500),(434,563005483926495240),(435,1013430876867469457),(438,1026867449184034857),(441,138847336004556071919163742092154506379268),(446,8560302678328783478967),(448,4612194985664259457079),(449,98531623726679228825583688),(451,98531217821736868141146180),(452,8892375605649576943782),(454,2474709016311137052095015796875308),(456,216195324518277127),(457,574473095154568256077478568134),(459,88861619117782906542817286),(462,68174016340021),(465,454914145603985449),(476,999917878962151559),(477,454914145604149284),(479,900812294114713622),(480,9445746396616157954208),(483,328798509677707281),(484,123710025187532),(491,8855468541822558871569),(494,1753173),(503,17593863954439),(505,224306412503116),(507,9445872508401713119451),(512,51132458672198),(517,302088200883787143912926838834),(518,55529364168745),(521,4868332964281059952614886513688712),(523,15053047623386191741004),(524,77380587498685013277876277),(527,55530236583941),(528,309519165702374333741468598316),(532,8389271631),(535,4058707082415199346758),(536,79169199546393),(539,62128246087753),(541,68723168157741),(543,2535581003922877761965156278419502),(547,2535603291982183741980529763196974),(548,1491009),(550,8781650092015966797969),(561,563003284902903825),(567,9445746393866841956377),(575,309503447969474753250602401796),(577,1040453574210543748),(579,123709689569425),(581,68725852823612),(584,999917329071923353),(585,1139516821147631763),(588,77379554472072916932042945),(594,14757823148216879308818),(598,972895730905170073),(600,436895898267099168),(601,117661972824128),(604,1040457422434017446),(610,14363033684),(613,9335137992516717682876),(614,76473450452700903064961188),(617,562979093835259945),(623,9297717512285738139702),(626,999917878962077846),(627,309519165997576291463675363386),(629,1013428127551529110),(641,88255274419400942389862404),(642,139103657705574),(643,1112515566226948150),(646,3542202751401538994252),(653,6912786479),(656,97926681115942210632744964),(657,9445746396066469290144),(658,12952453172),(659,15053106167432971141196),(660,9445746397715736666272),(661,30528513243084474560856068),(675,508963386433019926),(680,609136625549358438073316745351),(683,633901772974222062693402550417),(685,436896997912944672),(698,3394583758416938008601),(710,3800484196624749502471),(716,563017029201076269),(719,213861857525859),(721,1026944425064693846),(723,68725584339004),(724,4501496501875354517541),(725,55531981676597),(727,508962287793840169),(730,486444289657118765),(731,117661972742198),(732,77380587593326033643208864),(733,8523395679382079217814),(734,436889300391763993),(735,968384431072116881),(749,3800466176180469702681),(750,2515288692007837601090940994756649),(751,1013430326977044532),(752,414377900197355526),(756,55529028624425),(757,1040455223477985412),(760,32946955209650388519141380),(768,37480722248663321169739820),(777,508967237811183693),(788,77380144830927622167199917),(791,626465670073305037901212909728),(792,56630956449865),(803,13503566162689428013134),(808,8855513641600037798089),(815,6571810230749138735093132105924657),(818,1139543212379906212),(821,3136320334185749733420),(825,51133398310982),(826,4021822604766240997454),(836,67625804152854),(845,3542202753600629358668),(852,139103255052384),(856,563003285440045109),(859,1085494519158644788),(865,562985690569449504),(866,1085491219684466881),(868,28715308972093318854197292),(869,495452588557656105),(874,68726255534125),(875,68725651497020),(876,6174711827),(878,68725987008559),(880,15089995133836673368108),(882,2515258979331090100191407926362156),(887,61029472682034),(895,1819489987478298665),(898,119989577323913041765015622),(899,213856219611140),(901,216055242866692),(902,1787951593732325385),(903,77379554463064067738771616),(904,213858904293420),(905,222652312633348),(906,3318039),(907,1787969187931750425),(908,563012082606973001),(910,3252489),(911,3318025),(913,4612194980716322848821),(915,12953264180),(916,3186967),(917,68726725288027),(918,9445746394417134698689),(919,1153060608666992819),(920,3350807),(921,3318043),(922,3350811),(926,3318049),(927,3350817),(929,3219749),(930,3252517),(932,14832083052),(933,3186983),(935,3252519),(936,13503521121195059208270),(938,3350823),(939,216057927548972),(940,14646976032994075500562),(941,217707194990636),(943,222105241501740),(944,224854020571180),(946,9445818456958974992544),(947,1071983720276877513),(948,213861052039244),(949,216060075294796),(950,15906611325),(952,69219305198682468769243342),(953,558481542260121644),(954,21442154643463),(955,3350845),(956,123709488152729),(957,563003286044237856),(958,68727060865116),(960,3350847),(961,8993669139),(963,3320765255824458498092),(964,3252549),(965,77379997225459182223335584),(966,3318085),(968,1010196855121254340687550840876),(970,3252551),(971,3318087),(973,222657145061452),(974,14647120165776485146642),(975,217709342736460),(976,218259904036963),(977,224307217989731),(978,216060880781411),(979,2535578529856593758007219196338201),(980,2292184663154737395378114083225632),(981,563012082606710825),(982,3318097),(983,222108194734179),(984,508963389319077961),(985,1819522973296984096),(988,563017030140936269),(989,3318109),(992,454910296507981865),(994,59380406329385),(995,3579051198604076458009),(996,138542827675701),(997,2213848004917117108228),(998,2213848004917117394950),(1002,563012081197359145),(1006,76171182117838041390915780),(1007,8560329705973257527462),(1010,141304224686144),(1011,40133852315653),(1012,68727060684848),(1015,563003284903239712),(1029,118211393167513),(1041,563012082606972981),(1055,3800358072196287201305),(1056,68725987049551),(1059,69219305207690767401296032),(1060,122609976590540),(1062,309519165296523446122929643561),(1063,4990005140187314409279372042436633),(1064,8523409190731657134287),(1065,77380144799408472895103136),(1066,35737685041184),(1068,328793011515498503),(1069,8560329707622524969126),(1071,7583957039),(1072,12952436760),(1120,11953940565911451246596),(1121,9335137992517187469517),(1122,4026982453),(1123,37480869804610860333277257),(1124,105559626096665),(1125,360328106927661061),(1126,369324308247527443),(1128,117108257235078),(1129,9445872497398072647721),(1130,9076811514592278274198),(1131,51682885394454),(1132,8449613206687674122437),(1133,887265758219247657),(1134,8389361724),(1137,999917878962102407),(1138,3557171245),(1139,1134995625105686592),(1140,72846488535441621319852238),(1141,60480052568134),(1143,8449622214436684669076),(1144,113260906021007),(1145,40135865606151),(1146,12064679587595298652236),(1147,977365238222078024),(1148,1139528917520556215),(1151,35187996295192),(1152,37783433377460240830177313),(1153,8523364151435908554902),(1154,8389509214),(1155,3691421732),(1156,9076811512942943682583),(1157,83572884037685),(1158,68726725288021),(1159,126457260597391),(1160,7969961829224622252167),(1161,77379554490082913703403580),(1162,9445818456958974992577),(1163,12953264168),(1164,10268180520),(1165,30240126607365),(1166,1013427027905683604),(1167,8523368657785120546951),(1168,9445872508951536042172),(1169,3320765255823988736044),(1170,9445872513898734166068),(1172,990910129816936500),(1173,76473450493253093336817872),(1174,508929300431577105),(1176,33538796060716),(1177,10268098600),(1178,8560262140434176327816),(1179,15089679859869974413318),(1180,68727664648261),(1181,508963385963290661),(1182,1139543212245393585),(1183,8892344074954493010124),(1184,999917328870719671),(1185,4612194978516494032937),(1186,5704810547),(1188,8043753310768959438996),(1190,1787969185918369801),(1192,7969898747490334834833),(1193,8191327264458147291289),(1195,8560320698775009566884),(1196,9076816018191838306482),(1198,33854018585810625662386222),(1199,1819516376227160096),(1200,14295203927),(1201,900803498021822473),(1202,2292135137996457148764911801876486),(1203,1044962114592628775),(1204,463924641380319239),(1205,139100905914420),(1206,32989040255012),(1207,50583642480708),(1208,68726255132717),(1209,53332153090118),(1210,9335097462319832735945),(1211,2089231806845254059076751081005060),(1212,34155622797368732877774892),(1213,454892702644117542),(1214,8389492828),(1215,6644473924),(1216,62129319952454),(1217,8412616123095850721344),(1218,1153027619291398205),(1219,1153027620096835617),(1220,4169401060404647960601),(1221,100067437764742),(1222,562985691106377760),(1223,436896997308817433),(1224,563017031214440493),(1225,508963389050380329),(1226,8255144021),(1227,218254266122244),(1228,50583239565348),(1229,9445602263833211363488),(1230,5132046386949029094871831582154940),(1231,4612194978517903646793),(1232,328801260268757017),(1233,110511187443849),(1234,68725651284021),(1235,309518863507839944778502873132),(1236,10133700633),(1237,8412616117598292582454),(1238,8523368657784918974599),(1239,549492486155345988),(1240,508960089106333704),(1241,4169401049959085973529),(1242,53332488609865),(1244,4612235519709502054408),(1247,46733808017444),(1248,29319956349332572229263364),(1249,1013431426824708302),(1251,36876370028337545041420332),(1252,30240126844950),(1253,8560320698775009263749),(1255,3726571094801937383449),(1257,14646962521644095184919),(1259,4612194960922965811241),(1261,247727118711201797),(1262,8302025743298780012704),(1263,68010194893611054185111712),(1264,1044961022799282285),(1265,972895731307806868),(1266,250093509938992619872183500836),(1267,328789163828887577),(1269,508946894765105169),(1270,968391031027605556),(1271,67077793439838),(1272,68725651234869),(1273,1040455223679312073),(1274,37479061866044756433608726),(1275,900799093062967305),(1276,60480052568102),(1277,33853944789817235360546820),(1278,131957435981998),(1279,4095641104608263618604),(1283,67627347927110),(1285,549493036447866899),(1286,106115556671540),(1287,9445746394417134698656),(1288,77380144799408473029337248),(1289,563017031214735420),(1290,4990062091780815136696132941717512),(1291,508946894630821896),(1292,508946894631018513),(1293,125351573757993),(1294,37783064348007572846321705),(1296,1062977070776754213),(1297,74357239914028594380767382),(1298,9076811516241478590614),(1299,117107988676660),(1300,9445872513900143747260),(1301,1080990368634101844),(1302,77380587633869974691758132),(1303,2662693),(1304,968391028007673908),(1306,68727060881502),(1307,8389042221),(1308,9335065929424986906676),(1310,116556621946973),(1311,8892371100950437871782),(1313,72543445031919023911673904),(1314,495452589698654246),(1316,968391031362986036),(1317,62129655570480),(1318,68724778934280),(1319,56631627399206),(1320,9335043396576530505822),(1321,8560320698774203703348),(1322,4787215711312250152694669764755508),(1323,8855391997672062066729),(1324,684630166488514613),(1325,1787959290313637892),(1326,46733271146501),(1327,8855337958878606925848),(1328,1031386441974095889),(1329,32988905971753),(1330,139101174472878),(1331,2029380561430840123417),(1332,30226466255621554296102916),(1333,309519165997567274917229445166),(1334,68727060938860),(1335,9298185943824139460677),(1336,70126220946838673564442760),(1337,508963389251969062),(1338,463901001746030614),(1339,68727060938853),(1340,77380144799411771899838671),(1343,508929300297359377),(1344,454896551270432809),(1348,3136320334185749331972),(1349,508960089106317320),(1350,508960090381459488),(1352,46733808074805),(1356,4575067281746565644332),(1358,1787959290313760772),(1359,508963389520142377),(1361,328785314934104086),(1363,1837530776884428881),(1364,1153054008711544977),(1366,40134926139417),(1367,15053052131384536842321),(1371,2361457992901419450412),(1372,3173083187703512612868),(1373,37782953708079925550268453),(1374,972895723387936791),(1376,508942496047636512),(1379,508960089911697440),(1385,37480722248671019093557292),(1387,302086689357514680561196957728),(1390,4169419068205819101221),(1391,1040453574143418569),(1394,53332421550148),(1395,53332421550112),(1397,161085299392611),(1398,4501460462632102674469),(1399,53329065615377),(1400,3136297815087563980804),(1401,999917878961037335),(1403,118207634522244),(1405,30224768984008543076139012),(1406,4575211414528975290444),(1408,1572919),(1409,56631425687559),(1410,118210855485512),(1412,56631627014151),(1414,15089684372816524361732),(1415,3726625152843020312601),(1420,138553499295951),(1423,224853819244588),(1425,9445872508951535780027),(1426,62129655570512),(1427,68727060865084),(1429,33853465129440271045066768),(1430,33853243727977340482420752),(1432,990910129817288852),(1434,851278742642139177),(1439,33852284393686771224117264),(1440,118209782145156),(1442,33852284380175972341948432),(1444,68726255427661),(1445,8523395679932775022793),(1446,360328107062009881),(1450,108312969494662),(1452,22542136057861),(1454,1837521980522930254),(1456,288262265613172780),(1457,463924644199129120),(1458,463926291520200745),(1460,67076719501344),(1462,59380540940356),(1465,55531578957860),(1467,118209782366374),(1468,436889300592959505),(1469,454889953395154949),(1470,1040449725718405270),(1477,222657614962764),(1478,217709812637772),(1480,14967038156),(1482,436900845800595473),(1483,9076798001593969721415),(1485,70126220933327874010955926),(1496,463924644064911433),(1497,563005485335814217),(1501,13466573575556983988228),(1503,3763527634444456624153),(1505,2089231806845254059076751080964100),(1507,114912320364612),(1509,563017030878896181),(1510,1013431426489106636),(1511,33853944789819433645621292),(1518,9445872513900143747292),(1519,55531511914569),(1520,454910296508121096),(1521,1108009217821393049),(1524,508960090515644448),(1525,508960090381033489),(1526,508963389319012425),(1527,972895730502000735),(1531,508960090515800137),(1532,1085497268072390820),(1534,12282159236),(1535,9076770979996407218326),(1537,62128715882575),(1538,37480832969667857997201445),(1541,990910679707459780),(1544,508946894630887441),(1545,9445872506202488479932),(1548,77380144799411771564171424),(1549,6376087637),(1550,391858252256043033),(1552,68726054076466),(1553,990910679573217413),(1554,53330676228118),(1555,549493036112338997),(1558,77380144799411771899830473),(1559,9335137992517187502225),(1560,9076883578784056991945),(1561,1013423727357198486),(1564,75321446023236),(1572,9076770979996205965462),(1573,436899747228819481),(1574,972894631594926228),(1577,68723839262773),(1578,131957436178606),(1579,9335137996365948010660),(1583,1139528917520589001),(1585,3800452665382795665449),(1592,51132995616845),(1596,8781695141207319584934),(1597,77379554490087314971697305),(1601,508967236401635369),(1602,562985691106394148),(1603,1040449724912705683),(1608,1031445275377049801),(1610,1108005919353659542),(1613,37936372719621),(1615,9335137994716412084412),(1616,968374537145335958),(1618,1139548160517439581),(1619,30830006738141094351265798),(1622,9445746397716005126337),(1625,1837528577726980174),(1626,405366852517552172),(1628,88859848212345678522023942),(1631,12953264182),(1633,901253294632539205489865859109),(1634,123709689569481),(1637,33853944789819433645621285),(1638,1764713253186938012756388855562244),(1639,563000534513369133),(1643,60479448473622),(1644,563017030409134125),(1647,1031442526463664276),(1648,252556090025577527100190015492),(1652,68726859505751),(1653,88859848225856477404135430),(1655,9076798001593970114583),(1657,8449599694789079015572),(1661,9445746396616225054880),(1666,114905475432480),(1667,122609573044256),(1668,954875284611965093),(1669,9335137996365679403184),(1673,55528894382085),(1674,463893304023654407),(1676,1153060606586691772),(1678,47833453633555),(1680,7584186415),(1683,544757998046121431976292982854),(1684,47832447000584),(1686,139103322218702),(1688,6644531285),(1690,37783101318059662709833774),(1691,508962289807368260),(1692,508962288800735305),(1695,88255274414892394825711620),(1699,53332421533776),(1700,1139534415213011140),(1701,307043285955912527111399260236),(1702,1040455223477985427),(1704,7382720599),(1706,3505273228957730586668),(1707,4027015221),(1709,1022438075987951764),(1713,9298059812248247607377),(1714,21762140573662811898560516),(1715,17531416839961858464342022),(1716,508967237542551600),(1718,495452587550883862),(1720,999917878961954963),(1721,55528894382121),(1723,14161494171),(1724,67103352950413652806238343),(1725,3542193746401240399948),(1726,37782363340203725060235317),(1727,67077793480783),(1728,55531042127945),(1729,62129655373872),(1733,27203967239142594794635270),(1736,68725986992210),(1737,454892702644117512),(1738,9076870068535266394247),(1739,391853303446970393),(1742,463901001410486280),(1744,29017540449518823783596048),(1745,1085493418036633764),(1748,68723436609589),(1749,1071984270166507591),(1755,14647264289761727758386),(1757,51682885427219),(1761,1139534415213011077),(1764,55531914371117),(1765,1842007985816510510),(1766,31131795439656287464644612),(1767,1819522976518250549),(1768,3800484189480675614761),(1770,30225285519868054475153412),(1771,68726725238869),(1773,328789163828871193),(1775,1035941177416278183),(1777,8389492796),(1778,1031444175731146949),(1779,162179173105668),(1791,68723436593188),(1792,67077122302031),(1794,454910296508039221),(1795,8302025743299115614368),(1796,68725584339012),(1797,563005484866117705),(1799,68726725025851),(1802,454917444138770437),(1803,463926292795170823),(1804,436891499951816712),(1807,29017540436006924584230928),(1808,8389091381),(1809,40134926082070),(1810,563017030879060045),(1812,62127776325680),(1813,360328106927792153),(1814,26391433519112),(1816,490945691066671136),(1819,68726725271643),(1820,68726724976693),(1822,77380144848951916751347888),(1824,62129789599789),(1826,62129655259183),(1829,30829748429675369062522886),(1830,563017031214809165),(1833,27112513580),(1834,12684025909),(1835,727939572700690847966047551493),(1837,67627347927078),(1838,62129319952422),(1839,4575080794195117850668),(1840,6913015855),(1841,508950742452011053),(1844,9335137994716411928752),(1845,3154452488),(1846,47831507476487),(1849,62128782958640),(1852,88255274473445787856863236),(1856,8389255239),(1857,441403896880578610),(1859,68725315878991),(1861,508963389520404553),(1862,1567320846489067599),(1865,1153027620096704561),(1869,1736791),(1877,508958989997170729),(1879,1112516666678870180),(1881,9482765964655509372982),(1883,1085497268072390852),(1884,37782363340203724858834988),(1885,1842007435859378222),(1887,35737685041193),(1889,1783487578738401321),(1891,222105040175148),(1895,1040442027123286151),(1896,1139534415615606988),(1900,9335137994714801275044),(1901,247613700556333182251805229060),(1902,30240126869509),(1903,77380587593330983257538613),(1905,1157564208629153856),(1907,508966136890007593),(1910,495452588557590569),(1915,418877101442629640),(1916,76473450434700800018735264),(1917,1157557610485874752),(1918,62129655119919),(1919,391835709717291015),(1925,72846340961463739788607638),(1926,4575080794195117850661),(1927,558481542260047909),(1929,495452589698260999),(1931,436889300593090577),(1938,4295295000),(1941,10773348929249242054660),(1947,8892267488468502978696),(1949,36876037950913222093053996),(1953,35736879570961),(1955,2398346974699895201798),(1960,6107619350),(1962,20605326119331164229889256190248321065),(1963,1040432131183337622),(1964,4169401049959085973511),(1966,4706086072897458949499553295024261),(1967,328789163828887559),(1968,4169292959168036388889),(1970,40134322102289),(1971,40136536694801),(1974,508967235126427693),(1975,2069028632356399463574783756935207),(1976,29140413915141),(1977,83569393803297),(1979,67624327618593),(1988,3557064723),(1990,3726535069854014488582),(1999,139103053717710),(2001,999912927468372113),(2006,62127776047141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690492 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f451b815119d1 0x20b441b8e391066 0x306020800e811b 0x3b642e486070119) (w 0xdfc02585a10052 0x13401884f10bf2 0x54477687608053 0x14c429c831f07e6)) (q (w 0x210c71c897d1bc6 0xe544b988a71146 0x108c618801f07ca 0x2240d386070c3e) (w 0x7cc34c8497027a 0x356c67989570b82 0x13c42fc837f0052 0x24026803f0062))) (q (q (w 0x1a6425580c0803f 0xfc6ad8cf314a6 0xa8c1bf85f90012 0x3aba004c049003e) (w 0x17e401f80410586 0x2402482a306fe 0x2400f8a27003e 0x2924071800e8013)) (q (w 0x157466b401f99be 0xc635a82368053 0x1e0426d80ff068d 0xfe4ae8417093e) (w 0x14c4109833b15ad 0x5a41a083530a72 0x1ad418d88dd1796 0x1262ac877a8083)))) (q (q (q (w 0x1b5a01ec03d1acd 0x1844025c9231d72 0x119433040899bc6 0x30627b8952811b) (w 0x170c1b08189137d 0x1bdc61640d18b82 0x17045aa85c281a7 0x3b61b184be81bf)) (q (w 0x43e25f83ff0ae9 0x1082089c6370f51 0x26447078e451afe 0x231a08dc6090d6a) (w 0x26bc3cf411f88ca 0x4e610d85b48247 0x2f8209dc3950ef1 0x1de209ec3d5084a))) (q (q (w 0x108c1fd41518762 0x14b42a685450bc2 0x15b437d809c82b3 0xcbc49e835e813b) (w 0x13d40a684988307 0x6961ad80c70df6 0x1bec2a5817f19f5 0x6ac277822e8357)) (q (w 0x6ac05380c68357 0x2bcc2ec41c5900e 0x574090814a83bf 0xca453280ad1866) (w 0x15ac1fc86fb06be 0x5760d5882a815b 0xbcc36082730159 0xc4447981590dd2))))) (q (q (q (q (w 0xa5437d82c9056e 0x7140ae83dd025a 0x2b60d2882902fe 0x15343128e550dd9) (w 0x2541fd41598df6 0x165433c835e82bb 0x5fc2b68ed10dda 0x2b437d88c50622)) (q (w 0x1bec0ac815d07ba 0x395468c4159815a 0x3524277814d07f6 0x8441680ad0df6) (w 0x151435f86e882bb 0xc4405686fb07f6 0x168c65641ab918a 0x1534376862b0822))) (q (q (w 0xc4426886fb0356 0x1e2c37641ab918a 0x15141fb41c58a9a 0x5fc2b681c507f6) (w 0xc440d585a50df6 0x2b60ac80ad118a 0x57405684c507ba 0x20820acc727015b)) (q (w 0x46440988851c46 0x5760d280ad02b2 0x4644108e931bb5 0xcbc0bf81a5110a) (w 0x2b437d81591026 0xbe40e981ea8357 0x63c1af806b049e 0x60c44b81ab032a)))) (q (q (q (w 0x464410806901ee 0x22140ae817f065e 0x69405681591026 0x2b7444b406b8df6) (w 0xf5c50c846914fe 0xccc44d87f914ae 0x71441083fb00d6 0x5fc2b680950232)) (q (w 0x2214262815d01ea 0xcbc0d286fb1026 0x221a035c159015a 0x9e412780211486) (w 0x69431784ef06be 0x1afc1978c130c0e 0x5fc37d854b124a 0x1bec0bf804f015a))) (q (q (w 0x18ba027c06b015a 0x534056832f02fe 0x28441fd406b8df6 0x153437d814d02fe) (w 0xda440c409580d6 0x1fac0aec3d507ae 0x258c0998811103a 0x10e441084e501ea)) (q (w 0x2b43968119089e 0x15ac0d28159009e 0x53404a83fb017a 0x1ae37d806b0a9a) (w 0x20743f58a5f02b9 0x46204ac9631022 0x6ec7af40bd815a 0x13c211852d0bc2)))))) (q (q (q (q (q (w 0x162474980bd1042 0x2b437d832f00d6 0x15141fd81a51052 0x5fc0e2415d8a9a) (w 0x1afc19783fb0ada 0x1bec056815d124a 0x6ae0bf8ef88307 0xefa0e2c83f1065)) (q (w 0x11ec21c809519de 0x6940ac817f0b2a 0x574492869f0d2a 0x208402786fb015a) (w 0x6ac0c1856b017a 0xf740ae81830ad6 0x1c4c104404f809e 0xd046aa409596b2))) (q (q (w 0x18dc51a8e4d0676 0x1c12056c6b51322 0x10ba05ec79f1656 0x56621486410ac6) (w 0x1c1a0aec2df1041 0x71a0c1c0f701f6 0x60c4e48133006a 0x69679587410e96)) (q (w 0x6ae1a2843b1d8d 0x6920e3ca3d106d 0x345404a41ef852a 0x13c012886883e7) (w 0x42c001806c83ef 0x8160ba8fa283f3 0xfcc3d9834105ad 0x5ac23180490f36)))) (q (q (q (w 0x101c420866a82d7 0x158c2148d268427 0x230426a89648433 0x8fc3c289c908a6) (w 0x64c666870708fe 0x128414a80730322 0x23144838317093e 0x1d6c3d08c2080e7)) (q (w 0x372210ec193052a 0x3c3472f82b90d1e 0xcec12d8760843f 0x8961a08dcb06a6) (w 0x20ba114c60f1649 0xd3453542579ee6 0x27bc525833b0682 0x46c418800b1066))) (q (q (w 0xb7c41082670fd2 0x376a08dc82b0d6a 0x20a41a7833b1996 0xd04296853b06ce) (w 0xd342188de311ba 0xd9c5d8882884c7 0x169c2968f3b071a 0x2d2466c834d11ba)) (q (w 0x1ad421882630b3a 0x17cc1c9426389a2 0x20a4582836709ea 0x20cc00588310f4e) (w 0x46c41a848f04c6 0x208426883211056 0x10c412b8f7305be 0x1924226411b85c2))))) (q (q (q (q (w 0x24741fd856f075a 0x3b3c27d8a270446 0xd346f14263891e 0xc616c833b0062) (w 0xc42b1834d01c1 0x98c414806906ca 0x10c47b98163106a 0x208412b8007018e)) (q (w 0x2c4188cd905be 0xb8408d882d1066 0xd3450940318d6a 0x20cc00588310062) (w 0x24e45b640318d6a 0x8ec4cb40e18c2a 0xcec6aa875b16f6 0x33640708341069e))) (q (q (w 0x2372131c6b51c2e 0x56405e834d0ce6 0x134414839b05ba 0x2b441a82631062) (w 0x20b406380070062 0x3dcc16f88210236 0x20a2018c2e102ca 0x30bc1b388351ec2)) (q (w 0x328419981b31a5a 0x20dc10381290ada 0x208415184310062 0x201c170825705be) (w 0x15b44a0403185c2 0x12242fc892a809b 0x21a401085b68237 0x2534581813284c7)))) (q (q (q (w 0x12741b1879f0bc2 0x12ec25f8c1b17da 0x1243c342739a62 0x17c4160404996d2) (w 0x9fe2ff882084f3 0x20aa144c2ad0925 0x15cc1dc428f944e 0x6e003801a8537)) (q (w 0x1c3a148c17b0521 0x5f412542ad89f6 0xb060a685568497 0x9ea062c63f0189) (w 0x86c0fa427b8636 0xb0e357833083eb 0x33320acc3a102b1 0x183c32f42d58322))) (q (q (w 0xb6e2ce858c85af 0x208216fc3f1134d 0x68441042838506 0xa2e14588208343) (w 0x2082146c28d1041 0x17d441042f98bf6 0xc962fb8820860b 0x2082171c2e31041)) (q (w 0x9dc41041198232 0x216042882084ef 0x208203bc0771041 0x68c41041cd839a) (w 0x69e0d388208347 0x2082040c0811041 0x7ec41042ed85da 0x75e0ee81d683f7))))))) (q (q (q (q (q (q (w 0x6ba0ecc1dd03b1 0x77417a41af83ba 0xca60ee860485eb 0x22a198c1dd0c05) (w 0x77417b408b83ba 0xbce0ee82f285ef 0xe020eec1dd05e1 0x7c46f142f1800e)) (q (w 0x7342f341f1863e 0x21d401788768667 0x1ab4199433790fa 0x7a44b882328667) (w 0x28dc5b0423383da 0x25677f8094868f 0x1ee41a1842d007d 0xcfc36e8ce9131e))) (q (q (w 0xae201fc6b50aba 0x7ea1acc1330026 0x3b6a1adc1cd060a 0x10141ba43678d22) (w 0x12245384381897a 0xe4e5848774871b 0x27d213cc39904f1 0x1b6438943a18306)) (q (w 0xa0c13b820a8757 0xeb62b6889284ef 0x3fc60e85cf1391 0x239c1e043af8d1a) (w 0x7404543b38aee 0x134403d85048117 0xee67108756876b 0x194421e8551027d)))) (q (q (q (w 0x1aac3b385ef0b42 0xe4670413f8762 0x107c09982991b9a 0x273c03481931ae6) (w 0xdc01d8132877f 0xf0618d840c806f 0x3742d081a71395 0xf0e1c589e2834f)) (q (w 0xf5e272890f02bd 0x4aa0d7c1cb035d 0x27b2095c37b0bf2 0x77407241cb8716) (w 0xafc15740e58282 0x6448341dd8736 0x231418b82d4855f 0x10ac26d42d5920e))) (q (q (w 0x1004367437b89ba 0x2f3a1ecccb50c1e 0x37442d43db8812 0x143e543dd839a) (w 0x241473086c887bf 0xfae2ce89ff11d6 0xfd630b81990b61 0x13b2166c4390599)) (q (w 0x6840fd43f79c7a 0xfe61b58afa8343 0x1b9a166c2cd07ed 0x342c68443f7865e) (w 0x1a7413b85c118ae 0x187c4908bdd0612 0x15ac53c427785f2 0x13c012886485f3))))) (q (q (q (q (w 0x13c01288668613 0xd84548440190ee 0x10464908edf0622 0x2f3220ac4150b29) (w 0x13f463d4417989a 0x214c49f85928837 0x106e27e81850836 0x214c1e4c5230791)) (q (w 0x6160c284fd0836 0x106e0d1862317f1 0x165c2c985431989 0x68c2e1441f89f6) (w 0x1a3c73c41a38c5a 0x10961088e628843 0x4c24d811f07a9 0xabc48384bf097a))) (q (q (w 0x3cac1d08740885f 0x6743a287d28743 0x110642a89768873 0x1d6a221c50f1d05) (w 0x113619e834d0e2e 0xe82183c439060d 0xe8648388c5052a 0x16c50b4439885e)) (q (w 0xabc48d8a8a80b7 0x446088800e88c7 0x53e14a8ccf029d 0x2772239c9d30261) (w 0x2f3c13d4475998a 0xe9465c44779c42 0x34da240c59d05b6 0xd8425f449386de)))) (q (q (q (w 0x12662cd89e0892b 0x241c710831f1ba9 0x14e454644a9918a 0x12fc24d811e8957) (w 0xabc0d2411f9b02 0x14dc48684bf0c12 0x6964528815052a 0x114c3a6839702a5)) (q (w 0x127469c8a890e16 0x29bc45a84bd1a26 0x10e20a9c891052a 0x224447981530b4a) (w 0x3a0a9c81f1176 0x3d7a03bc0770102 0x288425f4397837e 0xe7c7ac44398572))) (q (q (w 0x76612381d88983 0x20a261c1e1120d 0x1d6a262c3170d72 0x133e36c899713e2) (w 0x279c71180f703a5 0x279c07b847e83a7 0x2a74761447f9c46 0x25d223fce2308fe)) (q (w 0x11b226ac5a10bde 0x2eec572446d9b06 0x115410d8ad30c3a 0x13663338d690cc6) (w 0x367226dc0311581 0x137645c889100d2 0x259a152c2a512b1 0x279c5a686670652)))))) (q (q (q (q (q (w 0xca6134846914c2 0x320a270caad1051 0x1a422983d3085a 0x11e02381d889ff) (w 0x7664eb831d09b5 0x2f3a18ec3750979 0x136e36986d10a76 0x1b3a280c29509a5)) (q (w 0x2062288c6d30436 0x17a445a45138e4e 0x144e289887c8a2b 0x309228cca5b0eb5) (w 0x5a414a833d0882 0x23140b4831313b6 0x11060b38f64867b 0x272228ecc53104d))) (q (q (w 0x9c471c451f953a 0xc4556452383fe 0x13cc0748c4c8a83 0xc6c4134543894e) (w 0x103c52c84c88a8b 0x2df41f383e10102 0xde427884a70762 0xf8642a8e5286f3)) (q (w 0x1d144a680bb1f11 0x542af8b8d0a56 0xf3457840bb80aa 0xf9e2c28451079b) (w 0x32d2264c2e31049 0x14ae48388c5042a 0x161422888550565 0x2312228c4b115ce)))) (q (q (q (w 0xbba2a4c9071e1a 0x4dc25884d10176 0x32fc40340bb87ce 0x1e6c1f088270a56) (w 0xf8625885590abe 0xf861f084511e49 0x17c02a84b10175 0x20a441583e1026e)) (q (w 0x94c75d8b5c8177 0xda41d043e190be 0x27d409783d506d6 0xa540b4857f0a6e) (w 0xfe21d0c907118a 0xf9e36c84bf17be 0x1bd21fcc5370739 0x24cc12b44b19eee))) (q (q (w 0x95e05d88ff0aee 0x2ec12b84c91191 0x201c48c833f04af 0x23cc10a83e68a57) (w 0x231415c88290742 0x2ec12b82950a56 0x18457840bb9056 0xf3c1ea83fd0732)) (q (w 0x17040168361071e 0x14bc28b402d8b86 0x2a2435e83030ab2 0xd8c1b5860115a6) (w 0x2fb42ea81e307aa 0x3904303802d0b36 0x18dc06b8d69011a 0xb623285a50982))))) (q (q (q (q (w 0x287423284e7133d 0x14dc262897d136a 0x78e17d8e5e80c3 0x20da016c6c70059) (w 0xcc4419802d00c2 0xb605d8829106a 0x20cc4148dd11061 0x232016c0bb005a)) (q (w 0xa4c650425794a2 0x5b41338a148607 0x178431a873700ae 0x3b42ac8d4b0ed2) (w 0x16944da85870b02 0x1772076c4650b42 0x18f4076852f0a6a 0x16942328ee71906))) (q (q (w 0x232455640ed94c2 0x209c03080ed06c7 0x62c72f40ed8d56 0x3e2442f8253056e) (w 0xdc1b58ab90532 0x201c71189b31c56 0x2094076834905ca 0x1344016846500c2)) (q (w 0x20d405d836d0176 0x8945ae402d9052 0x27fa030c55f0af6 0x12c429a852f1d7e) (w 0x3b603084510676 0x6c42f08351072d 0x8941f9436d8b0e 0xdb42ac845b0afa)))) (q (q (q (w 0xe5c2f04225936a 0x26d41128451069e 0x64c1dd422581da 0x362c08480ce86db) (w 0x248c11e868b1ebe 0x12c43238751070e 0x1bfc3c981431d7e 0x1dac39a87310fc2)) (q (w 0x14d42978b5d0f36 0x184228857f0676 0x4240a188cc819f 0x15c38a8733132e) (w 0x1d7c3ad836b096e 0x10b432283cf07a6 0x15fc0678ebf0962 0x14bc03084510676))) (q (q (w 0x33e0c5832280af 0x38043208399140d 0xadc06782b88213 0x3b42de8056819f) (w 0x209c37c841080af 0x71c3e0883100ae 0x195c26880bb0a5a 0x125475b4057805a)) (q (w 0x20c430f82251066 0xb41b686b1106e 0x209a076c0bb00ae 0xc4441b8831099a) (w 0x6c450e83610312 0x26d407684bf1332 0xb432b805706da 0x1522016c8290176)))))))) (q (q (q (q (q (q (q (w 0x119411f88c505f6 0x28dc109890c80af 0xd1425f84bb0a92 0xcfc1fc40ed867e) (w 0xd0c0764143805a 0x2f3a016c02d0286 0x35a2076c4d31502 0xae20a1c63f04aa)) (q (w 0xd1a109c2b71e1e 0xddc4d742259c42 0x1f5c0c882710f1a 0xc5c1548dff1502) (w 0x1ad40ff82971c72 0x170a0ffc5310a72 0x15cc46c423d81ba 0x17b430f80d0847f))) (q (q (w 0x17cc4ce42a98b42 0xdb6221853e868f 0x2772183c36b060d 0xbe41fd438f8912) (w 0x53637b88c3029a 0x199a17cc31f14c5 0x641bb425984b2 0x49c0d3800e8743)) (q (w 0x49a1fcc4a70d56 0xe8415c41278d56 0x159c2b58770885b 0xdae1b588ca88a3) (w 0x104a244c6fd0ec9 0x2040d044138142 0xc5c18f875a8103 0x125664a83fa8343)))) (q (q (q (w 0x1b3c3488f7113f5 0x12de4ca84bb097e 0x250435380471941 0x13ac5114047921e) (w 0x11440a644c589ea 0x35a2266c4ef0a96 0x11c0af44d38c6e 0x139e08e8179008f)) (q (w 0x4ac6d1807f035d 0x9a4269407f8bf2 0x6be18b8d348257 0x7aa023c129008d) (w 0x1142134c1b9046a 0xe92228c56b1386 0x2a9c11440fb81f6 0x21ba269c5591716))) (q (q (w 0x2d82275c8ab0642 0x8f228bc56105b2 0x3742f1423d8b42 0x2f0a295c5a1039a) (w 0x19d436845499416 0xc1a2a6c6b511ba 0x2a4470282bb042e 0x3c2a10bc31b04f6)) (q (w 0x2c41364307839a 0x16b433086690c7e 0x109472f40b18332 0x4147aa8a4a8333) (w 0x1e6a136c2670c6e 0x6bc46245518d76 0x8a42ac855f088e 0x28d435a834508ca))))) (q (q (q (q (w 0x1ad418687cc835f 0x8a61cf846501ae 0x76a180c55d0601 0x37520edc1fb1e6e) (w 0x1e7409141fb868a 0x14e42988abb0b5a 0xa5446e8de30d6a 0xd0c0fd412392da)) (q (w 0x28410541fb88c6 0x484144817b02be 0x8fc5bc83f91006 0x16842e281a306c2) (w 0x22dc452888101ba 0xae410a818903f6 0x7ec15c40a1852a 0x22ec0d1c465084a))) (q (q (w 0x1d42050c2950142 0xabc34989af094a 0x7ec3d087e30006 0x1d6c10187610952) (w 0x1ad41a2843b177e 0xc5c25a82950572 0x22ca050cbbf0142 0x20bc14a80a10346)) (q (w 0x1dbc17d83228143 0x68e10a89f50306 0x6840fdce4b0a3d 0x8540d18317068a) (w 0xa5447982b91a26 0x1d6a050c0a10347 0x35fc3cd41fb83f6 0x18243af85390a62)))) (q (q (q (w 0xa2635a83170efa 0x28646280a1100d 0x224c0d283450425 0xf1405d8295177e) (w 0x126c4bc41a58142 0x120c25e845d0aaa 0x7bc00882af06d6 0xae40d1889f042a)) (q (w 0x22544558007118a 0x142414a81a5115a 0x2052008c3c50142 0x205c4098007005a) (w 0x461e280a10022 0x8d419c885903f5 0x276c1a9896d041e 0x4619f80108143))) (q (q (w 0x6bc23283430331 0x38645c64199868a 0x66441a41a5953a 0x10b20ccc33d118a) (w 0x18243668c1104e6 0x28d453681731c9a 0x2314239839d0d6a 0x1d7c39e875b0f12)) (q (w 0xa541a286370686 0x8461088f6c835f 0x460088199105d 0x201a0ccc4d31469) (w 0x355c5b040118022 0x18f42af86f484e7 0xce642f82728647 0x1ab4295442d88ca)))))) (q (q (q (q (q (w 0x20cc4188825088f 0x126c30685b08937 0x18d47d682b50d1e 0xad6232842d1c82) (w 0x10b602f80191515 0x147e02a803707a5 0x2d82295c31716c1 0xad421282fb10be)) (q (w 0xad6008883508ca 0x157c3cb8405070d 0xaac5f4895f050e 0xaae0b484651312) (w 0xe1e5ca85550499 0xaae15a82ab1069 0x119431b8e410671 0xad417d8b60856b))) (q (q (w 0x119431b885f1c82 0x102414342b5906a 0x18dc4c48be9011a 0xaac15a883502d2) (w 0x46403882f0022 0x1a455181a517d1 0x15e02b8010834b 0x15c462831708fd)) (q (w 0x2fa202bc01108c6 0x2092155c465109e 0x5544a0405780ae 0x104c53241558252) (w 0xbfc10942b586aa 0x95c31e83a90f32 0x147c485808b056a 0x50c1b089b31662)))) (q (q (q (w 0x1fb423283b502c6 0x14b41e28aad02ce 0x22e0348a8b17ee 0x22c15ac02d1055) (w 0xe540aa85550ae6 0x20b41e282c91366 0x15c0088837076a 0x5567108b608117)) (q (w 0x22c23287d50286 0x209c00880570592 0x22e016889a80af 0x442de80571069) (w 0xf8435d8afc80af 0xe6423289ef17ee 0x89c55681691366 0x2a2c31b808d080e))) (q (q (w 0xbec540414380d2 0x15644918ad3052e 0x23472084070286 0x119406b8a8b0c6e) (w 0x50e4d9839900d2 0x1045b082fb0451 0x1f5406b89b3044e 0x4402b814308ca)) (q (w 0x1f32008c82f106a 0x38b202bc9e70072 0xc6c04440d784aa 0x1d5c39c817309fe) (w 0x35c4dc830d1c42 0x201a044c0690d6a 0x141445c40118022 0x8a611788368287))))) (q (q (q (q (w 0x8be001810b0fcd 0x2fb424f830d07b1 0x3fc1d78c1d0d12 0x26a451242ff8736) (w 0x1ac45c86ab0ada 0x1aac283433989de 0x13bc4d48bfe86ab 0xf6617188728753)) (q (w 0xe541e783611a92 0xce619c83550752 0x61c70382231385 0x1ac45c880510a2) (w 0x1fca111c4a709de 0x13bc37d80250582 0xd5448481308583 0xce422784690446))) (q (q (w 0x1e0a19cc4a709de 0x17c2758ab9077a 0x370c09b813100aa 0xd541d484df0aee) (w 0xce425a85771602 0xd0c05889068673 0x22d41ca83cf07a6 0x35342b683f9013e)) (q (w 0x13bc03588b90d56 0xd84608406b904e 0x15dc26f8d490582 0x11a411140b1896a) (w 0x209c058806b089e 0xe542b6809e80d7 0x137c6a48361079e 0x12d42bb82c506aa)))) (q (q (q (w 0x152c703409f8022 0x1ac04f844f106e 0x4419c81630022 0x7bc0d188c480d7) (w 0xbba058c9db013f 0x1fcc0c3828b130a 0x61e7b286fb004a 0x88e229845d0799)) (q (w 0x209c1ec81870021 0xc6422640b18162 0xdb2050c0a10626 0x1d043a3859f0f76) (w 0x12f46c08405033a 0xa647c4849d0db2 0x61e1b5851f1572 0x61c02a805f0445))) (q (q (w 0x20ac098813710aa 0x442bb80b10142 0x10bc04f40a180d6 0x15b40a9409f8802) (w 0x27c45c889d0d56 0x209204fc011078a 0x27c41383d9004a 0xb14412409f8022)) (q (w 0x198430380d08163 0x20c431a85a101ba 0x37641983690936 0xf3c24b83950099) (w 0x2c416280dd097a 0x126c31a84b0809b 0x2c41b4811e8163 0x134229845d0a1a))))))) (q (q (q (q (q (q (w 0x27c2bb882b058a 0x20b4008806b0142 0x209c01282f2809b 0x7dc43c406b8022) (w 0x1ae035804c813f 0x268407a839517fd 0x13bc6a483610266 0x74c65340a180d2)) (q (w 0x279c71182e90072 0x99c6ed81910316 0x28635580a08073 0x20dc026803900d5) (w 0xd1471081fa8073 0x1ad4186885913b6 0x194c304849a809b 0x1ae11882351dfa))) (q (q (w 0x134058c3211049 0xabc02d817281bb 0x23cc3af81fb0e7a 0x16e1a2843b1c42) (w 0x1ac0aa411f8aee 0x13ac42886b5061a 0x129c2bb80dd023e 0xc7c0fd406b89de)) (q (w 0x2da08fc8c511e6 0xc6c38088dd0a5a 0x13bc363806b0692 0x2412035c0dd02c6) (w 0x196c3b08e811966 0xd0446e878d05ae 0x373c5e5898d0676 0x2de35a830d0636)))) (q (q (q (w 0x16a035c06b1059 0x2bac349405b867e 0xa647c4849d033a 0x4dc02a805f1572) (w 0x1ad418687190262 0x54e264882681bb 0x2da0c3c039009a 0xe40c3804d01ba)) (q (w 0x3a0475c84ce809b 0x27ac1b5885f0a3e 0x388435a830d08d2 0x209c02d84c8816f) (w 0xe40088577009a 0x142c243891280b7 0x12c2a683ad0ff2 0xd041a7833b0fd2))) (q (q (w 0xc6c0b289010e02 0x1ad4186805b0692 0xe403586c70aee 0x13602681630022) (w 0x3dc402dce210a31 0xc34058806b852a 0x4403486b501ae 0x22206ec039009a)) (q (w 0x442bb882b016e 0x13401c8aad01ba 0x99c18d80568073 0x4cc3af873d02e6) (w 0x20b2026c0691c42 0x27e473c40398072 0x11cc4a681c30532 0x1d6c72f87450e9e))))) (q (q (q (q (w 0xbbc02a805f05f6 0xbba02bc637026e 0x15dc04780570422 0x17c3e540578c6e) (w 0xaea044c13700aa 0x2de10888e51276 0x15c00840dd8c6e 0x100444e40578072)) (q (w 0x355c6ea82ba830f 0x74e0f182728387 0xf42ea41f7835e 0xd3415b403d8ba6) (w 0xcec19f803d0d1e 0x23c31b81f70423 0x2de31b80b70aee 0x420fbc6370421))) (q (q (w 0x15e02b8039016e 0xadc34782970079 0x27c45340b783c6 0x217c1e5851a813f) (w 0xbbc18d81af16c2 0x1ad41868e21026e 0x1ca4117819c8423 0xae439c87370e86)) (q (w 0x11a4347839f02e6 0x2d8442f8e610a36 0x182435a830d035e 0x3884108863714da) (w 0xc341a081f6835f 0x15dc0d782110d6a 0x15e01c801100ae 0x6be1cf81bf0bb1)))) (q (q (q (w 0x6bc0dfc1e30f99 0x3742bb808f0c6e 0x292c22e8cc283ef 0x3e240fb82671906) (w 0x1d8438a87d90216 0x3743e682fb0ebe 0x6bc11380690266 0x442bb808f0c6e)) (q (w 0x2d820fbc0570072 0x2ab4710804d02ca 0x89c35a830d01ae 0x15dc02b81f700d2) (w 0x20da01cc0390022 0x15e01c804d876a 0x7de3a78e57132d 0xbec5b0826d1acd))) (q (q (w 0x3c4c34782b7011e 0x10dc3d880dd148a 0x15c15e86371d16 0x15e01c80110aee) (w 0x54a108c2e3104d 0x19641ea4223977e 0xe8429e8d51129a 0xd043c687bb0eb6)) (q (w 0x182430880071b9e 0xadc15d82990c1e 0x88c18d827b134a 0x279a117ce210aee) (w 0x7dc3ad8ec30472 0x365c736813301f2 0x3884117806905f2 0x28dc28d8b6083ef)))))) (q (q (q (q (q (w 0xbfc1cd822f9c42 0x1a3c3d8426d83ee 0x7dc136831b056e 0x4601c801100ae) (w 0x181c419823d1061 0x1a2c0c48a130da2 0xe62a282b70576 0x3a008c0111069)) (q (w 0xd140354057824e 0x28dc28d892283ef 0xe6c0ac863105ba 0x44403423d9c42) (w 0x370c5a080a48023 0x1cc10e40a58d5e 0xd1428089071c42 0x5be0b78dce80e7))) (q (q (w 0x8760b38467070d 0x241c10a833f0ee5 0x2ec449426d918a 0x9b441240bb912a) (w 0xd6c141830684e7 0x2ae47c4828b8312 0x14402a805f01ea 0xc1416481370262)) (q (w 0x20cc108882f02d2 0x20c215ec2730022 0x9dc37b882b0832 0xe2469683c50dee) (w 0x20dc0088305039a 0x9cc15e88330642 0x2262139c04d105a 0xe5451f4277805a)))) (q (q (q (w 0xd840f489a10366 0x187c3328eb70312 0xbcc13942bd80d2 0x1a45ac83728583) (w 0xb160c98f89139e 0x1fb45bb8b351551 0xb140b388c90df2 0xaf441889cf0366)) (q (w 0xb0441782c90022 0xb06416883304e6 0xaf441887c11055 0x20cc160882d0142) (w 0x13441b82730022 0x12941f887508143 0xc08f42738f3a 0x80c3d0869304e6))) (q (q (w 0x1f6c46283170342 0xd1421d82950772 0x68c09142c18d6a 0xd0c08f412381ee) (w 0xb0208fc1230fce 0xcfc25a811f096a 0x23cc1f3411f868a 0x47c05d89070a6e)) (q (w 0x284417843b078a 0x378a05dc0110cae 0x209208fc31f0c2e 0x10410840bb8176) (w 0x1a142d68bc68247 0xa0c6428333179e 0xc1c14986a5041a 0x181c204812916ee))))) (q (q (q (q (w 0xd0419d8bcb11ba 0xb8c381887b0636 0x22ac44f8305039a 0x4432b80bb0246) (w 0x2ee05086b50d8e 0x209403481f103ed 0x552091c0bb0142 0x68e0348e6b03e2)) (q (w 0x68c0fbc34905ed 0x2ec09180a10592 0xa340db89848177 0x4441388c50dfa) (w 0x209405d833f0aee 0x85a0dbc2110247 0xc84415420d8d6a 0xf4210bc657041a))) (q (q (w 0x16b44a68f8d006e 0xaec3ad8bcf0532 0x10241a08a37056e 0xc6c46e86b51796) (w 0x69c5fe83068527 0x271a0d3c3050836 0x1ef429e83f10916 0x69c4508cd90ec2)) (q (w 0x85c44988a30676 0x23741a08409041a 0x48c0db831b1796 0x28435a80110cae) (w 0x55205dc0bb0aee 0x28473581f100d6 0x2092035c0bb00d2 0x48e050806b18a6)))) (q (q (q (w 0x2f3c6c9834f0589 0x2f2c46e84090676 0x48c164806b0636 0x2ec03481f11cd6) (w 0x28435a80110cae 0x1ac5df882480d7 0x365c0d140bb8422 0x1ae03580a10176)) (q (w 0x195c05dce210525 0x1ae050801100d6 0x54a032c0650439 0x152c0a640a1873a) (w 0x1a4c25183ea8247 0x704254859d1766 0xd1421d86b50fce 0x2f3c4be414d852a))) (q (q (w 0x344c1ea845b0afe 0x53454e812f055e 0xa541a2875b08e6 0x110a0d1cda90876) (w 0x38dc4be89050b9a 0xe6422f879b179e 0xabc68983d107aa 0x11cc54e812f02e6)) (q (w 0x1d7c3ad814d0e7a 0x10ec14a83451c42 0x4432b84c90346 0x28641380a100d6) (w 0x39e42ce86ef13f1 0x3343ad8d670e8a 0x22455c83130532 0x15442a8131067e))))))))) (q (q (q (q (q (q (q (q (w 0xd040b4813700be 0x2c242108b0280ab 0x2534099810b0002 0x132c415405f8e8a) (w 0x33ac13c84df105e 0xa641ef8e790622 0x1d3c02f8003000a 0x1d7c3ad87150e8a)) (q (w 0x16050806b0022 0x2840358055011d 0xba402a833f000a 0x16416806b0142) (w 0x10c441b856d185d 0x2c441584bb0a5a 0x1a440508011105e 0xc6442a882d056e))) (q (q (w 0x28402a833f000a 0x195c05080bb00d6 0x98c43940058022 0x1411e801a80ab) (w 0xbec15b400580d6 0xe5c5818b3f0d1e 0x23946ed401b837e 0x55400d405f8316)) (q (w 0x4cc556844102d2 0x1a4134822700be 0x17c1cf81be8037 0x1f341a6806904d2) (w 0x9a402f8aad073e 0x1a3c581408980d2 0x78c050c7cd056e 0x1a4099805f04d2)))) (q (q (q (w 0x11c474686d88177 0xe5c64d89970a42 0x1d6c3c687ad0f76 0x3d9c17482fd06a2) (w 0x2d344d083ff0176 0x6c1df8aad0112 0x17c11382690142 0x14aa00dc0690266)) (q (w 0x9a4050801b0636 0x17c0348133044e 0x15b4023401b8cae 0x1ac00d8010808f) (w 0x241a002c807000a 0x8da008c8c5042a 0x1e4200dc6b51aaa 0x16741fa405f8c82))) (q (q (w 0x1ad42cc897280d7 0x8d411c897a8113 0x2ee0ff89f08143 0xd0419d84090035) (w 0x1d7a00dcde311ba 0x4be00386dd0176 0x148c03382691245 0xfaa0a6c2dd017a)) (q (w 0x4bc0a681931bfe 0x18c40ac82dd0f36 0x2f2097c39b000e 0x1ac0f8808900ce) (w 0x18c40ac82dd025e 0x21b2033c39b000e 0x219443788690ece 0x20043b387fe80d7))))) (q (q (q (q (w 0x2312044c7f70ff6 0x126a05ecb611cbe 0x78c6ab412f8c6a 0x11b433440bd817a) (w 0x9445a414d8c02 0xf7441841559152 0x20cc24d89fd104a 0x2f41188657068a)) (q (w 0x69e08583588347 0x4c20dbc5a90571 0xc9463c41bf87de 0x7c604f889e8383) (w 0x9620ffc1871129 0x15f4196420d88d6 0x344c345868f0dea 0x4dc0df806c842f))) (q (q (w 0x8765c6857d0e3a 0x1aec15b86e1154d 0x85c10e86f50d16 0x184c10082350cce) (w 0x2f4047863f041a 0x1da05ec0050346 0x15b427183e9095e 0x1aac27a89f3198a)) (q (w 0x7e203bc3b1064a 0x68e0988137037e 0x19820fcc6bb154d 0x1d843008287155e) (w 0x38c433042018676 0x4be097820108c2 0x20a2106c1cd1049 0x20cc106882d0382)))) (q (q (q (w 0x7e42c241c18c6a 0x184c3b082870dea 0xcfc09781c10676 0x3314538412f82d2) (w 0x222c454832513e6 0x7e603584471142 0x22422380851115 0x1542035c06b03f2)) (q (w 0x39e430581b708b2 0xa6406686630cce 0x68c085826b00b2 0x4dc09887150e3e) (w 0x20a2044c745037e 0x1d442341b795be 0x6dc44388a1113e 0x8b203ac4df1056))) (q (q (w 0x306c2b283ed084e 0x20b203ac55500ea 0x6c20dbc82b036e 0x1e6c29f8e7306a2) (w 0x6dc2d584931836 0x58c258855500ea 0x1f0c19f81c10112 0x1d843af875b0f7a)) (q (w 0x1d6097883305d2 0x1d2044c003034d 0x1d600280bd0682 0x2f643a82e310c9) (w 0x4be4128093104d 0xf6444141a7873a 0x1d4002839d034e 0x21fc36288aa834f)))))) (q (q (q (q (q (w 0x317c5c841b7911a 0xb8c43541c195be 0x31520fcc07710f6 0x3bc5cd86a51eae) (w 0xec40e687df0252 0x22dc4528871064a 0x26a45be40ef911e 0xf9468384ec841b)) (q (w 0x14b41888361068e 0x33436c82b7097a 0x5407a8ab90532 0x4dc09881bf00a2) (w 0xec4182820d1056 0xa0c3148848841b 0x4a418383891736 0x8343818873039a))) (q (q (w 0x15dc1aa88290762 0x3bc419882d060a 0x3be1a48169067e 0x223c45280771159) (w 0x3e24145886a841b 0x14400a8ab9071a 0x4c409b81bf01ea 0x15b460c4051860a)) (q (w 0x8764358eb3042f 0xa0c040856d0185 0x4a41838b9b0d4a 0x58c10e81cd0666) (w 0xec4355830500a2 0x20a441b81c11056 0x20cc19f882d041a 0x69c03a800501de)))) (q (q (q (w 0x14d42bd897880a3 0x276c57284bd097e 0x219a03ac1ef055e 0x24c433408187ba) (w 0x1a2c10940c390ee 0x15c41bc83fa81df 0x225a0d3cadf0ae6 0x13402840818102)) (q (w 0x1460028828809b 0x1320d3c325034d 0x9441340118022 0x1e243db4025905e) (w 0x10141ba8c1b0a7e 0x6c454886350dea 0x204035868b032e 0x97415b82bb02d2))) (q (q (w 0x984268883310aa 0xec40d381530632 0x14026883300a2 0x1ec41640118022) (w 0x20dc008804d8286 0x1ae2b98fa28023 0x209203dc02d1109 0xd84150408191f2)) (q (w 0x266425f886d0312 0xc8c37241438746 0x69e15d868b052e 0x20c40c98d730746) (w 0x4a40bd806b028a 0x2bbc32b882b0fda 0x112c2b9815e839b 0x24a0f7c767028a))))) (q (q (q (q (w 0x20944138005039a 0x1354469886c839b 0x1bec296846f066a 0x94431886b0286) (w 0x7dc0e081cd03fe 0x9b4008883300a2 0xe4402e8de6804b 0x7f412f81ed01b2)) (q (w 0x24c43e40d98316 0x86c3e2814390da 0x20d406182a90576 0x62c7c481c101b2) (w 0x1441980511d7e 0x20dc012826d0022 0x69c4cc4011809a 0x4441b40258572))) (q (q (w 0x27242618d288023 0x8ec04a404d81fe 0x20a2028c55d02d2 0x37405b40818102) (w 0xdc1d240958c6e 0x118422a88f50a36 0x44002809510be 0x10e41888ca4816f)) (q (w 0x366068869d056e 0x29a4375831114b9 0x12ec202852d0a5e 0x1a2c3488e01097a) (w 0x187c068869d01b2 0x4ba068c8350286 0xb9c1ce8005016e 0x2dc1138080816f)))) (q (q (q (w 0x8441680050022 0x1dbc17d80ce825f 0x29d47b88183118a 0x4bc4154183852a) (w 0x79426c82b6834f 0x44c56381370d1e 0x44e0c881930c6e 0x95442f846109b1)) (q (w 0x27ba0e0c63703c6 0xadc0d8868b0af6 0x64c0c881130382 0x69c012c0dd004a) (w 0x1400880b709a2 0x3442fc81428227 0xa5c0fa40d1906a 0x35cc3e282bb06de))) (q (q (w 0x30c068819316ca 0x4bc0c1807b0226 0x30e0028011016e 0x3ba012c0251125) (w 0x157453989ef0372 0x12cc02a8093004a 0x2dc09781830186 0x1202012c011000a)) (q (w 0xa6473c859d16c6 0x1d3c0d1810b00b2 0x1c7c38a87970e8a 0x4dc0df875f0eb6) (w 0x5a417488550262 0x9419e84d10682 0x15610380050022 0x118422a83830401))))))) (q (q (q (q (q (q (w 0x18dc56086670632 0x166104879704ce 0x7ca040c0050101 0xd9c06c40b79f12) (w 0x20c42fc861f037e 0x1ec002882b106a 0x16405b81930102 0x5a41a08b59000a)) (q (w 0x1540128011067e 0x251406c408189a2 0x17e430f889306c2 0x64c0e880091db2) (w 0x2dc44388a50312 0x5a41a0805100b2 0x9400880050102 0xc24444402580aa))) (q (q (w 0x166043805590ea 0x2061b385030571 0x276431809d10d5 0x24c771821710f5) (w 0x24e02a809d106a 0x1e341d580cd0701 0x2043a087470e0e 0x1af40478f0c8103)) (q (w 0x3347c482b70d26 0x20455c859d0532 0x4c409b81bf002a 0x24c0478094813b) (w 0xdc1c98a4e812b 0x2740b18094816f 0x1640ff84d1073a 0x1c010818680b3)))) (q (q (q (w 0x164010c6a903e2 0x89c47c886a80b3 0x33a04ac055001a 0xdd43c7877704a6) (w 0x33436c84bd080a 0x6fc5ac83671572 0x74a04ec2270262 0x89c04980dd011e)) (q (w 0x2540ff809d02c6 0x8601084d100b2 0x35cc15d8297043d 0x16404780210326) (w 0xe9202cc33f0043 0xf601e8cb90c82 0x408583590d1e 0x1d7c3cb87150006))) (q (q (w 0x24e17487570e9a 0xdc58187750bad 0x1a3c14c8713012b 0x1c443a080931cf2) (w 0x4ca049c2e90ebe 0x65c04a8ab91aca 0xadc15d868f0532 0x24c42a831902ca)) (q (w 0x1d7c3cb803c8127 0x24a01ec7570e9a 0x25601084d100b2 0xba412e80b70079) (w 0x2542ce802109a2 0x14008802500b2 0xf612e803c80b3 0x94010834100b1))))) (q (q (q (q (w 0xf202cc011000a 0x24c05b859d05d2 0xc3c003833f0682 0x44012802100b2) (w 0xcc040403d800a 0x560988137002a 0x221443280a51115 0x166006882a8067)) (q (w 0x221401988db1a91 0x8419f882f00b2 0x199c201814c8067 0x20613386371496) (w 0x34b406984110b45 0x20441a86f708de 0x1d7c3d684d11052 0x3d0c1748ebf105e))) (q (q (w 0x206010808f0066 0x385405b8f890e25 0x1d7c04081930b3a 0x23c01982e91d7e) (w 0x9401e82070042 0x4641b80050022 0x190c0dc8e5b0de9 0x107c15683c88043)) (q (w 0x19644be402589f6 0x12942988d47120a 0x1e8400186930f3a 0x80c1448745033a) (w 0xa5451b8e210342 0x1ad41a288c5120e 0x2a7401a89c88067 0x68471081fb00b6)))) (q (q (q (w 0x9cc6db4035918a 0x1f6c01a80031a26 0x6843ab82030066 0x231414a8a371c42) (w 0x1d2019c6b5068a 0x231451b80330512 0x28dc0198149068a 0xce0a98011000a)) (q (w 0xcc5df86dd0449 0xce00880410022 0x344c4b4806d00b5 0x10ec14a83450b3a) (w 0xa4424681da807b 0x21dc3fc828d010a 0x9fc01e88310012 0x58c0b388350292))) (q (q (w 0x1c6c23981990312 0x1d6c3b0875f120e 0xd1416485cb0e22 0x54c4148da90876) (w 0x10400280110066 0x14e429340338022 0x28dc1a28034807b 0x1b60088153006b)) (q (w 0x1b603689db02a5 0x20c2012c17f0049 0x20cc416882903de 0xd4689835901ea) (w 0x54c32b8163052a 0x1d603680050022 0x2412040c1b71145 0x10a405c8433086a)))))) (q (q (q (q (q (w 0x9bc139814f1afa 0x1cf43b1869302e6 0x4c00b87e30f46 0x1d6c38882030006) (w 0xd468987610ebe 0xa544628907068a 0xe7108a370d6a 0x20b400181f90179)) (q (w 0x1b403a88350102 0xe00280330022 0x21da009cd4d027d 0x3a041d240178d8a) (w 0xd643cb82d10bb2 0xd1425481ab0002 0x2240ce4001852a 0x1e6415c87430e62))) (q (q (w 0x39841d2868f0f26 0x8bc1128e81006e 0x29b43048a370002 0x3400b40018c6e) (w 0xd7a00bc82f1052 0x21d201ac28d0dfa 0x58c4178035071e 0x1d6c188852d08e6)) (q (w 0x28dc1a288c5029e 0x20d441680171c42 0x1bf441340358002 0x58c41788291832) (w 0x8e42aa89f9002a 0xd45b08643120a 0x20b451b8e21002e 0x140018001106a)))) (q (q (q (w 0x21d2000c0330022 0x2ac41340038156 0x5e1118000802b 0x152200ac015105d) (w 0xd1421d834306b2 0x1ad414a80ff075e 0x1a3c1ac8250806b 0x1d841178e6109ae)) (q (w 0x1e7c1f98e210e8a 0xc345368e4d0c12 0x1ad40828637146a 0x5600a803502b2) (w 0x5a001c0031111 0x440028001002a 0xd2401c40018066 0x3a1c4e34015815a))) (q (q (w 0x28dc15b8d550d22 0x10241a086b50676 0x5418d88dd1bc6 0x1f2a00bc0110002) (w 0x66c491856101fa 0xba451b82bb179e 0x378c20481590682 0x5c00a831b11ba)) (q (w 0x20b200ac0110002 0xd64158017801a 0xaec2d683410385 0x297451b827b1522) (w 0x231443240378636 0xd444388850642 0x1400a80370636 0xcc41780110002))))) (q (q (q (q (w 0x1400b88288003 0x3ae413387e8802b 0xaec1a0819308ee 0x269429d8a3705d2) (w 0xce41580178636 0x8ac0298e6b16c1 0x28dc15d82b70326 0x2ac2a240379c42)) (q (w 0x20ca01cc011000a 0x13941ca83b1045e 0x1b627a856d0252 0x2d847268eab0a19) (w 0x28dc35a8637146a 0x4c43740759c42 0x208c03a806d10da 0x15dc01b80390cae))) (q (q (w 0x20ac01980c709ea 0x140088001002a 0x16c0f08a668067 0xde76e8345120e) (w 0x440008a370066 0x2414726850c8067 0x2d8412a863f0fd2 0x388451b86b50006)) (q (w 0xde51b80368007 0xcc44280170006 0x40028577002a 0x10441740038022) (w 0x8cc38681a0802b 0x64c050840d1f12 0x244178aef1062 0x5e7108015106a)))) (q (q (q (w 0xa64066822f0815 0x1e544cb8131074a 0x39342ac8b8d0afa 0x217c02e8053120a) (w 0x28dc5b08e6b0c7e 0x1ad419187ab1c42 0x5400b882f0067 0x37fc5b04015806e)) (q (w 0x64c00bc0a1023e 0x14dc51b84b68073 0xcc02080391056 0x400a882f0082) (w 0xdc0018011000a 0x1441480110002 0x64c1e080168007 0x5e18d8f46802b))) (q (q (w 0x20d400480ab10f9 0x102451b84768067 0xc6c46e8bcb0682 0x5635a80150066) (w 0xc3473680170449 0x39346d040338d6a 0x18fc42f856300c6 0x145c01982d901ae)) (q (w 0xc347368e21002e 0x1342bb80150d6a 0x158c6018e86802b 0x20a400a8e9a802f) (w 0x1400880010006 0x14401b8224800b 0xc002882f0dba 0x640380010022)))))))) (q (q (q (q (q (q (w 0xe09486af0989 0x161be82450ca9 0x1b2a008c4f50025 0x4e4c98a75157a) (w 0x24ca00ac6fd0309 0xf3a019c001067e 0x49201bce810852 0xcc413403989fa)) (q (w 0x1252019c001122e 0x10627c81171016 0x2092026c2e7106d 0xbc41840519602) (w 0x20bc053883680b7 0x21ea036c00100bb 0xad203ac86b067e 0x2012040c4f309f2))) (q (q (w 0x1f2408087ff0782 0x244446888f90b7e 0x42538033005e 0x8fc7cf84c6810b) (w 0x35cc15b88310f92 0x2ffc0198ddf0606 0x1abc08e84a71892 0x21604280010922)) (q (w 0x247c4688c951291 0x4742538c49010a 0x209c02886af0002 0x1e6c22b87ec810b) (w 0x2e2c4158ae70b0a 0x4744a880710412 0x1abc02083fd0066 0x186c50d40898002)))) (q (q (q (w 0x1d8441a87d900fe 0x1ac441980211302 0x13a42aa83951056 0x408e86af12a6) (w 0xcc75f82e907fa 0x1a1c2588b628127 0x8479d89ff1246 0x12ec41980610a5e)) (q (w 0x3afc04984971056 0x402083fd05d2 0x21401980510d5e 0xf8c0388d048043) (w 0x224078802b00fa 0x16ec4d185550082 0x1abc0108c870762 0x2140008051023a))) (q (q (w 0x20bc04282b5104e 0x8404080008043 0x12143804021905e 0x277c2c9859107f6) (w 0x15b4000877909ee 0x14b446e88368057 0x14435788d50056 0x5e408b84f70f92)) (q (w 0x2ba015c0010042 0x268c27382811eae 0xcc0a08d7900f2 0x13dc08b8d7102f2) (w 0x42b680c10d4e 0x2ddc22288f080c3 0x28c696407182be 0x1c416184870046))))) (q (q (q (q (w 0x1a9c03080f1003a 0xc846b880c111aa 0x13dc01580510d5e 0x40bc81170ef2) (w 0x7641380210ada 0x4e31b80130065 0x20c2010c5150065 0x56a011c0330bd2)) (q (w 0x3d74471800f028e 0x1041fd86970ae2 0x13e4019807f0bf2 0x202c00e8177022e) (w 0x8e41280230002 0x427c80131065 0x8c015c825106a 0xd146c882128047))) (q (q (w 0xa542f488a9112e 0x125c5be83490066 0x268c49a85ef003a 0x13e464381171206) (w 0x435580410762 0xaa011c023104a 0x8c3bc86c50762 0x4172801d0002)) (q (w 0x1bc6b14023803a 0x107420788d10b02 0xfec26389e30a5a 0x15cc2b8823f115e) (w 0x841eb85550ada 0x40bb81170046 0x16e2010c4a7003a 0x1be400081771caa)))) (q (q (q (w 0x3e7c2b983d68057 0x45c01180210056 0x8600e800102ee 0x174015c0230569) (w 0x7401080010083 0x18613b88aa8043 0x401084f30081 0xff45e74021803a)) (q (w 0x15c401e83fb12fa 0xd0c1eb87610ae6 0x140401185e91c02 0x45c35a8033068a) (w 0x10600e800102ee 0x20ca037cf1702d9 0x2f3c3a440718082 0x22a46f283fd098e))) (q (q (w 0x15b42b985711722 0x8c2f4834307ae 0x45c01983450a02 0x129c00e800102ee) (w 0x1e632b807180e2 0x1f6011804104ed 0x241444a83fd00bd 0x1d842aa856d1722)) (q (w 0x8c2f4834307ae 0x45c01983450a02 0x17e00e800102ee 0x195c03c807d1066) (w 0x9d403787ee80f3 0x1f3c01e897d179e 0x1d7c38887610e7a 0xb408480bb0bd2)))))) (q (q (q (q (q (w 0x4096807b04ee 0x1404011801d0692 0x1b2a037c033068a 0x1f60198e810c82) (w 0xd0c03e8eb91439 0x13cc03788951156 0x41a2807909ee 0xcc01085010cae)) (q (w 0x153c1c28c0a8043 0x15c445683fb0116 0x22ec1eb80a70ae6 0x8c2f480131166) (w 0x40bb81170066 0x1e60108833003a 0x4c020807100bd 0x37a009c0791066))) (q (q (w 0x181c2cd809b0192 0x17543fc810702be 0x118c44b8555011a 0x397431b812b0982) (w 0x4b4045807b005a 0x5dc08b802309a2 0x17a453a801d0002 0x13cc02e8033037a)) (q (w 0x182016c01d0002 0x427984f70046 0x1bc26989ee8083 0x14043b086b50356) (w 0x17601983450686 0x3ae431b81af0bc1 0x17447b8895115a 0xb41a1850100fa)))) (q (q (q (w 0x4c27b84f30082 0xcc42688001068a 0x209401180330042 0x325462489488027) (w 0x26b446886ab022e 0x42798013094e 0x8e1db84ac8043 0x72015c0210055)) (q (w 0xfea016c02b00da 0x45c3558c950046 0xac41740238002 0x14a437e88348057) (w 0xac27b856d0046 0x7400081770026 0x309c1a1829e8083 0xff439183450d6a))) (q (q (w 0x13dc5f18023092e 0x1404020882b0056 0xcc0008021005a 0x209400986ab0b96) (w 0x4172801c8027 0x7611480138026 0x72010c0131059 0x24dc01e40238a3a)) (q (w 0x235c4b98e870076 0x31407686910532 0x378c3dc833b0a62 0x1ad4674855d11ba) (w 0xcc000812d0dba 0x8c412402b8636 0x15746dd82d48047 0xb60108033068a))))) (q (w 0x20bc00080151069 0x16c4144015805a 0xb40ee8072805b 0xcc3d58501096a) (w 0x8c01080150002 0xac825003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,1013428127350202551),(2,591805464962465121927456809137),(3,712789),(4,132506520821961),(5,127008962437172),(6,123709488275657),(8,8855477612803689996489),(9,1761333),(10,14295679029),(11,68727060750415),(13,309518863507821922682539573292),(14,14295203893),(15,8449577176790337634356),(16,704565),(18,1153045213960806593),(19,71939609662750368669941799),(20,60479649800214),(21,4612122915424361168949),(23,125908377215129),(24,100609676443681),(25,434216),(26,123708547711060),(27,68724778934340),(28,1013430326977495193),(30,1837537373954220110),(31,37783064393050166793789465),(34,574473397201542205999301558324),(35,69521536631058230173499433),(36,309521885637853974523158036512),(37,309510702373046261654355296300),(38,1015895),(39,139103321989175),(40,1573046),(42,1139520663330553920),(43,8523395679382683140228),(44,123709488177236),(50,74356870952060642312527889),(51,37783064397548267923480617),(53,968387730076778641),(58,123158188703840),(59,1040455223410761768),(65,563017030140862524),(67,118211795820640),(70,508967238280945737),(71,8322285615),(72,10805051408),(75,62871669612198455084646532),(76,8412152194057900466201),(79,1013427572224737344),(82,9335083949321189236919),(84,123708950913159),(86,563012082741207105),(88,123709488275510),(89,571990867366727629550089830422),(95,309521885637935053062493675574),(99,1753300),(106,69823915677937673894011027),(107,62125561421832),(109,1085494519158989007),(112,563017030543646797),(113,117107988783156),(114,4381475898375874837300597534793769),(115,463918594066292761),(116,117108257234996),(117,117107988668468),(121,55531042119757),(125,807162900397206027469699883031),(129,486444291267928137),(134,1085494519158907076),(135,3394583760066339667993),(136,74356907868122318575288452),(138,88859848194340627136561192),(140,12952436776),(141,9335137999664482885833),(145,76473450434700799750365397),(147,1040453574143393927),(156,55529901105197),(157,123709487784007),(158,3726625152293264719880),(162,8855477612803018834121),(168,1040455223410761881),(170,8412584592953274302560),(172,68726389661775),(174,12281348136),(181,563003284970283025),(183,309519165517816807266252423184),(184,490927547849539630),(192,563000535251583022),(195,1013426472713093184),(210,279803768023093952167924670468),(212,125905692565556),(214,125905155432500),(226,8485831066918513311769),(227,138552692973661),(228,12953509940),(229,8449577176787116400692),(231,8560329642743888797721),(234,74357239914028594581651601),(235,819750800901324841),(236,6752071343057886617641),(239,67103352950386161659199511),(255,954831297166606400),(258,999912926998610065),(264,12281446440),(268,544757998046261043564674359366),(272,1787959291387576345),(276,14363041916),(285,51682885181459),(287,1031446924644491461),(288,4888650045273899197649841059971124),(289,139100905013300),(293,1013430876934627473),(294,4990022472863264430258459691393032),(299,626464157734965962655899828297),(308,56628003282952),(312,33853944789827131569438764),(318,499947391085232153),(322,15906349181),(327,81922609545268),(333,118761685901447),(334,4612122919274463789081),(337,12282388532),(338,9076816018191838306356),(339,959370085729984564),(341,4990005140187978568627219251593241),(344,30239321432071),(345,405366852517634092),(350,626470506182461405077612863513),(351,37783027504060120504393772),(355,846774597487591476),(358,42540285934638239735802494555430191254),(365,463926289104052231),(366,68724644716614),(367,37783064393046868258955308),(368,12282175540),(373,14832787541),(374,10268082216),(376,563012083210969143),(378,105565331324969),(384,3800466176180469571606),(389,1108009767241474203),(398,97926681120450758465617924),(400,123709488275639),(403,106115557081140),(404,594281041702271853163058503697),(405,139100906020916),(407,139101174472756),(408,1080992019110232105),(411,7084238830028674629696),(427,8412580057467071143977),(430,70126147164364874680680500),(433,864744459668365337),(434,563005483926495240),(437,382849953690755077),(445,47834259382294),(456,216195324518277127),(469,1824008432324231172),(470,1013432525932642388),(473,633901470742776165685137473600),(477,454914145604149284),(480,563005483121025065),(481,8449581681490282053765),(483,328798509677707281),(491,69521425955105635021619350),(493,33853944789828779494457388),(501,37782732347149391365619756),(505,224306412503116),(507,9445872513899807907892),(522,77379554490082916723892384),(523,68010231787098102293971092),(532,8389271631),(534,4169401049956871249925),(543,2535581003922877761965156278419502),(548,1491009),(552,8449622218285310992597),(570,8302025744948517216416),(577,1040453574210543748),(580,8892344071655957995680),(588,1044961018638082147),(597,563012082338471968),(604,1040457422434017446),(614,9335137994716412043477),(618,1139537714687353033),(621,2535603291679657116643798167175212),(622,623991300413715605804110127129),(624,109953914503193),(626,999917878962077846),(648,68727664771117),(649,1026875694917255192),(658,12952453172),(672,6751837129488111837209),(673,968391031631585332),(675,508963386433019926),(685,436896997912944672),(727,508962287793840169),(731,117661972742198),(734,436889300391763993),(749,3800466176180469702681),(751,1013430326977044532),(757,1040455223477985412),(845,3542202753600629358668),(859,1085494519158644788),(865,562985690569449504),(866,1085491219684466881),(869,495452588557656105),(874,68726255534125),(878,68725987008559),(895,1819489987478298665),(905,222652312633348),(908,563012082606973001),(915,12953264180),(917,68726725288027),(919,1153060608666992819),(926,3318049),(927,3350817),(930,3252517),(938,3350823),(939,216057927548972),(940,14646976032994075500562),(941,217707194990636),(943,222105241501740),(944,224854020571180),(946,9445818456958974992544),(947,1071983720276877513),(950,15906611325),(956,123709488152729),(958,68727060865116),(964,3252549),(966,3318085),(975,217709342736460),(978,216060880781411),(983,222108194734179),(988,563017030140936269),(995,3579051198604076458009),(1002,563012081197359145),(1006,76171182117838041390915780),(1010,141304224686144),(1055,3800358072196287201305),(1062,309519165296523446122929643561),(1064,8523409190731657134287),(1072,12952436760),(1121,9335137992517187469517),(1124,105559626096665),(1134,8389361724),(1139,1134995625105686592),(1140,72846488535441621319852238),(1143,8449622214436684669076),(1154,8389509214),(1162,9445818456958974992577),(1168,9445872508951536042172),(1169,3320765255823988736044),(1172,990910129816936500),(1174,508929300431577105),(1176,33538796060716),(1180,68727664648261),(1182,1139543212245393585),(1185,4612194978516494032937),(1198,33854018585810625662386222),(1200,14295203927),(1205,139100905914420),(1207,50583642480708),(1214,8389492828),(1215,6644473924),(1217,8412616123095850721344),(1219,1153027620096835617),(1221,100067437764742),(1223,436896997308817433),(1224,563017031214440493),(1225,508963389050380329),(1227,218254266122244),(1229,9445602263833211363488),(1232,328801260268757017),(1237,8412616117598292582454),(1238,8523368657784918974599),(1240,508960089106333704),(1241,4169401049959085973529),(1242,53332488609865),(1244,4612235519709502054408),(1248,29319956349332572229263364),(1262,8302025743298780012704),(1266,250093509938992619872183500836),(1267,328789163828887577),(1270,968391031027605556),(1273,1040455223679312073),(1275,900799093062967305),(1286,106115556671540),(1287,9445746394417134698656),(1299,117107988676660),(1300,9445872513900143747260),(1301,1080990368634101844),(1302,77380587633869974691758132),(1303,2662693),(1304,968391028007673908),(1306,68727060881502),(1308,9335065929424986906676),(1310,116556621946973),(1318,68724778934280),(1321,8560320698774203703348),(1322,4787215711312250152694669764755508),(1328,1031386441974095889),(1334,68727060938860),(1335,9298185943824139460677),(1339,68727060938853),(1348,3136320334185749331972),(1349,508960089106317320),(1356,4575067281746565644332),(1359,508963389520142377),(1366,40134926139417),(1371,2361457992901419450412),(1376,508942496047636512),(1398,4501460462632102674469),(1401,999917878961037335),(1403,118207634522244),(1408,1572919),(1410,118210855485512),(1414,15089684372816524361732),(1415,3726625152843020312601),(1420,138553499295951),(1423,224853819244588),(1425,9445872508951535780027),(1427,68727060865084),(1430,33853243727977340482420752),(1432,990910129817288852),(1442,33852284380175972341948432),(1444,68726255427661),(1445,8523395679932775022793),(1452,22542136057861),(1460,67076719501344),(1465,55531578957860),(1467,118209782366374),(1469,454889953395154949),(1477,222657614962764),(1478,217709812637772),(1480,14967038156),(1483,9076798001593969721415),(1524,508960090515644448),(1525,508960090381033489),(1527,972895730502000735),(1531,508960090515800137),(1538,37480832969667857997201445),(1549,6376087637),(1553,990910679573217413),(1559,9335137992517187502225),(1564,75321446023236),(1572,9076770979996205965462),(1573,436899747228819481),(1585,3800452665382795665449),(1592,51132995616845),(1608,1031445275377049801),(1615,9335137994716412084412),(1626,405366852517552172),(1634,123709689569481),(1644,563017030409134125),(1652,68726859505751),(1678,47833453633555),(1680,7584186415),(1686,139103322218702),(1688,6644531285),(1695,88255274414892394825711620),(1701,307043285955912527111399260236),(1706,3505273228957730586668),(1718,495452587550883862),(1723,14161494171),(1725,3542193746401240399948),(1727,67077793480783),(1733,27203967239142594794635270),(1738,9076870068535266394247),(1739,391853303446970393),(1742,463901001410486280),(1749,1071984270166507591),(1771,68726725238869),(1773,328789163828871193),(1777,8389492796),(1778,1031444175731146949),(1796,68725584339012),(1797,563005484866117705),(1802,454917444138770437),(1807,29017540436006924584230928),(1810,563017030879060045),(1812,62127776325680),(1813,360328106927792153),(1826,62129655259183),(1833,27112513580),(1844,9335137994716411928752),(1856,8389255239),(1859,68725315878991),(1869,1736791),(1883,1085497268072390852),(1884,37782363340203724858834988),(1915,418877101442629640),(1917,1157557610485874752),(1919,391835709717291015),(1931,436889300593090577),(1960,6107619350),(1975,2069028632356399463574783756935207),(1999,139103053717710),(2006,62127776047141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690492 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4e00a8013018d 0xb24417802b0039 0x6a00ac0210026 0xcc1e3818b00ce) (w 0x20a400e831b0042 0x23a200dc001005e 0x181c419824b0072 0x23746f180670a5a)) (q (w 0x20a400d87ed091e 0x84019802f106a 0x5427e801d0636 0xcc1e088310002) (w 0x29840b7401b803a 0x2b041ab802f1052 0xc6c00a85770036 0x40968349003a))) (q (q (w 0xb9400940158066 0x20ac00a88270002 0xbb4000c021000e 0x45c11f82048027) (w 0x112443a8f170fea 0x3e7c01787270026 0x27b41b088371252 0x20dc51c80750002)) (q (w 0x442009c0010e4e 0x5635589ad076e 0x8a400082e10025 0x6e00082a48027) (w 0x13ec2f787dd0089 0x7600085a106fe 0x512010c0010231 0x360068c911632)))) (q (q (q (w 0x209a009c013100d 0xcfc011c0010232 0xb6000815c8057 0xe60158033904a) (w 0x7c278829b1f3d 0x24414403b9922 0x20a4000803a8013 0x151c4e089928077)) (q (w 0xe2c11f80568083 0x49c57b4045894e 0x20da02bc57300d6 0xc2c0a5403b8076) (w 0x71202dc1570ae2 0x1cbc34e8a550312 0x1be419789211452 0x430f85bd104e))) (q (q (w 0x1a0423e87f280bb 0x6a4105864d0392 0x1a747cf806514aa 0x28a439786ed0d2a) (w 0x1be449e832f1646 0xd8c000861f094e 0xe400982bd00ba 0x10202ec8370076)) (q (w 0x2a2c216808d080e 0x1a441f88350c6e 0x3d405982c680bf 0x3e7c02b806b035a) (w 0x15e00084a71662 0x13b402dc09b00b5 0x15c0718a31051e 0x2a2c0bd839506c2))))) (q (q (q (q (w 0x19441a87ed1366 0x17c41986ab0b42 0x12d419f88270486 0x17e0008069094e) (w 0x5a435782ab1069 0x18602f84a7104a 0x218c35788c90555 0x1492032c4a71102)) (q (w 0x18403280678002 0x4c41b805d00be 0x20ba02ec0390076 0x17e41b805d099a) (w 0xa9c0af809b06b9 0x62407a85550b36 0x151c4c983310baa 0x172c31b81bd107e))) (q (q (w 0x2e5a030c001078a 0x8fc02289a10242 0x11635584a706c2 0x3c07a805b024d) (w 0x129c07180eb0266 0x3e7a02dc0010d56 0x16c02b8b31076e 0x18445585a1008a)) (q (w 0x22b453087fd02f6 0xcfc413804f065e 0xec0098069106e 0x402f805d0072) (w 0x20bc05288248027 0x8a441b805d0026 0xee07583c28027 0x15e000832b1645)))) (q (q (q (w 0x17600082ed100d 0x2e440ba848307ad 0xd8478b81170fea 0x13cc4f685430396) (w 0x169419f833710f2 0x4017805d096a 0x35400a8de480bf 0x13cc25389ad001e)) (q (w 0x3e00081cb13da 0x114408b817907ad 0x21ec279800f0bbe 0xbc02f833f10f2) (w 0x3a0410c400f8002 0x248c4a1895c802b 0x6042968531002a 0x318c1a183450f72))) (q (q (w 0x157419f8337120a 0x4c35a84b50b4a 0x1b2a00ac00101d2 0x36aa017c39b057e) (w 0x9c433f82dd1316 0x21fc16f86490bda 0x14440548607005e 0x1644296897d11ba)) (q (w 0x1ad4164865708f2 0x15bc0bc80130846 0xfec25a85a5066e 0x13f407488ef0bbe) (w 0x11ec3fa402f8002 0x1c04440859714c2 0xcdc0bc856f005e 0x177c47783fb067e)))))) (q (q (q (q (q (w 0x3c00a882f09fa 0x1b1c25a85a501d2 0x201c000805d0026 0x560008860801f) (w 0x1c9c413400f801e 0x8443a402f8002 0x3fc180803e80bf 0x1860048834807f)) (q (w 0x2d1201dc0010075 0x1a441f8d9d04d2 0x34fc517837680cb 0x2d471580191272) (w 0x6f441f8d9d00ca 0x20cc00086b500d2 0x12d40098061155a 0x2ab403040198b4a))) (q (q (w 0x3adc3b68b3080cb 0x4c3f6804500b6 0x59c0b185a100d2 0x12244174045905a) (w 0x58c022882d104e 0x66030801900ca 0xee277803b0bd5 0x20a200cc0191069)) (q (w 0x2fbc51a4045810e 0x3ea00fc01f09e2 0x1a3c3ab82d30f26 0x17642ea86111d02) (w 0x18dc1a1834514da 0x20ca02dc8a3037a 0x40098829003e 0x7e009801900b6)))) (q (q (q (w 0x6432b800d1051 0x20b400986c7003e 0x36007802b067e 0x7e41f842d0081) (w 0x62453684990ba9 0x1060de883f0c6e 0xcc400980191066 0x6400683c50cae)) (q (w 0x16e007802b067e 0xf2032c0010301 0x11943ea8065163e 0x1ae03480d7149a) (w 0x64035803b105d 0x3402d882d0026 0x36007802b067e 0x666bd89391ded))) (q (q (w 0x9c420189391c55 0x6435a897d0a22 0x1840348a4d007e 0x3d4435a84b50b4a) (w 0x3dba00cc01301fe 0x263c2ae827d0f72 0xa635a80ff0052 0x22242f781cf05e1)) (q (w 0xec00e88288077 0xa432b86c71066 0x3fc7a88019002e 0x213200ec01301ce) (w 0x4d44dc8e1f08ca 0x5c00e806914c2 0xac35a8f510032 0x3c00680ff067e))))) (q (q (q (q (w 0x4544ae400d8026 0x1b7401e85310eaa 0x33a43dc85830ab6 0xb82007c6b50aba) (w 0x6640380178002 0x209200ec00d104a 0x2fa4007400d801a 0x42a0400f8aba)) (q (w 0xf6022882c8077 0x394c51a84ab1715 0x20d40ec8833007a 0x400580130062) (w 0x40e48826807b 0xb4004803d008b 0xf601d80448013 0x74006802d0012))) (q (q (w 0x23741ed8de28013 0x184056883280b7 0x11400080130016 0xb401e800d0012) (w 0x722004c01d001a 0x24415400d8002 0x201c224802e8027 0x157c2bc8d4a803b)) (q (w 0x175201ec6371326 0x18631b81bd1a62 0x71a035c0091d35 0x1f94490406d8012) (w 0x1124296806d0486 0x1444498406d8002 0x20dc35a808300df 0x1c6000806d0026)))) (q (q (q (w 0x1ce2c38b69021d 0x437c832f130d 0x1be41fb86b300e6 0x1c430f8051127a) (w 0x400e801300da 0x1bc46e406d904a 0x2441b8a3d0d6a 0x8843cf406f8002)) (q (w 0x18d42118d4a80e3 0x1ce2d28767028a 0x3dc12b863d1b15 0x69415881330af6) (w 0x1a42328e2b06d6 0x1c203ac52f0a5a 0x51403984230afe 0x1d4414803d1066))) (q (q (w 0x14d41218835105a 0x1c36385a50a5e 0x10c0eb403d8002 0x10f43278a53012e) (w 0x12e426a85ef0896 0x20cc2d08767028a 0x1c41680611052 0x9c69f40438002)) (q (w 0x352c3a288330c6a 0x15645c68395003e 0x1f1c284836b0aaa 0x11945fb89b1136a) (w 0x24402183c500d2 0x15dc2d2882d0fda 0x2fac09680070d8e 0x1bc011803d106a))))))) (q (q (q (q (q (q (w 0x112403680130012 0x764128001003a 0xa8a00fc3611c11 0x40cf40238002) (w 0xf60008326804f 0x1d62021c00112d5 0x451640618002 0x1be0008a9880db)) (q (w 0x262038c0011419 0x469f40738002 0x1e60008ab680eb 0x5c203dc0011261) (w 0x414e407d8002 0x2060008a2680ff 0x902005c0010015 0x435b40838002))) (q (q (w 0x21e0008a38810b 0xc2044c0010e4d 0x428940318002 0x22e00e882e8003) (w 0x23640380891601 0x75a048c009018d 0x24e2f18d951336 0x16a04acc710975)) (q (w 0x1e202dc34300f6 0x7a411882fb042a 0x181c0d981d71bc6 0x240418d950bc6) (w 0x25e35585ed0b42 0x22c09686c505e9 0xd7a04cc08d0056 0x5fc26e824f00e2)))) (q (q (q (w 0x3bec2e58827009e 0x1c6046833f0116 0x21fc44182bd10e9 0x27602788368137) (w 0xcfc04580710136 0x1c604680990056 0x3674134820f00b5 0x16944148069107e)) (q (w 0x1c4046802b0132 0x43400f869a80b7 0x82c00d83fb07fa 0x25c31a864b120a) (w 0x36c3558069149a 0x21fc43a85a1010a 0x24a00fc4d1003a 0x16840048083050a))) (q (q (w 0x3ada041c6ab0bda 0x19bc33883fb082a 0xf4105835f0036 0x15b40bf80830c96) (w 0x168404280db0d56 0x4c00f86fd1066 0x1c419f808b00b6 0x244046802b0132)) (q (w 0x2574482401b906a 0x7e29d85330d36 0x6c412403d80ca 0x1a3404a869a8037) (w 0x1b2c2ea8c1b0856 0x16e0de86371326 0x22c19f809d104d 0x18dc09d86ca80e3))))) (q (q (q (q (w 0x44414408390fe 0x15602a88908023 0x2ab2042c4531c51 0x1d7a046c73d02e6) (w 0x4d2049c25f04aa 0x1aec0b98693059e 0x265c544879f0e76 0x1d7c7d6818d08ba)) (q (w 0x376c4f381bb036a 0x2340348093010a 0x25607b8132810b 0x35b2041c0890105) (w 0x6f436584f515e6 0x22645158885075a 0x77c6b6409789a2 0x25c02d88328133))) (q (q (w 0x134432b801d0012 0x25e00d808b0056 0x2440980411131 0x10632b83c50662) (w 0x21204dc05b1035 0x2541a1808d0f5e 0x26c02d808580d2 0x20c04b8a610082)) (q (w 0xcfc268801d0b4a 0x22c01580710036 0x195c04580110083 0xb2c0f540118036) (w 0x1cf43d280930d26 0x1940b9850f0e72 0x10fc1a186b501ae 0x35c4dc8a4d0686)))) (q (q (q (w 0x204c5308069155a 0x242d288770112 0x1c419f86b5003a 0x6c02085cb0056) (w 0x45c0ea40098022 0x5e438087f5141e 0x1aac403808909ee 0x298404286570d8e)) (q (w 0x1042e580110012 0x22c015801d0b4a 0x24419f801b00e2 0x460168009904a) (w 0x201c00dc0170011 0x14d424e831c803b 0xae3c683ab0e26 0xac3a2805300e9))) (q (q (w 0x169412d86ff0eb6 0x394a020c0130022 0x79c02982150056 0x6cc020835303d6) (w 0x8c2d2833b16ee 0xc40098b590682 0x42015c0110012 0x74018802b155a)) (q (w 0x1ba015c82f0012 0x17e400240418676 0x24005811b1cd2 0xb3434f806c800b) (w 0x30bc3408d2d0c9a 0x93c13287eb091e 0x3122032c56d0dee 0x11c696869f0b12)))))) (q (q (q (q (q (w 0xd4c1888c9f1452 0xc4094806500db 0x2400580110d5e 0x1bdc02b801b0c3e) (w 0x11e4166401b800a 0x327c5148d2d0d3e 0x187c37b80090d5e 0x27dc12687f680cb)) (q (w 0x5840be844f1aee 0x92412380470d02 0x994032804316ee 0xc40058023049e) (w 0x15c30f80110d5e 0x15b400481290dee 0x1400d812900da 0x1abc01888370dee))) (q (q (w 0x20d4004800b0022 0x85402040058056 0x2e5bb81b303ce 0xc401183530682) (w 0x1400882670012 0x127429d831c800b 0x169438983ab155a 0xd2c1c8401b8022)) (q (w 0x9c3c4875f0036 0x136c5ac875b0e8a 0xcec36186b50b4a 0xc4009801d0682) (w 0x6a015c0110012 0x9c01582670722 0x1d6c3af87450f12 0x1b0c19d834116b2)))) (q (q (q (w 0x4c01885a5003a 0x20b400280110012 0x22002c82700d6 0xb2002c005001a) (w 0x144002801900e6 0x144184009905e 0x2374288807a8023 0x2bb425e40138d6a)) (q (w 0x265c098849d0196 0x6e0f581e700a6 0x5200ec0210011 0x74002800900e6) (w 0x2545864009905e 0x8840b98063125a 0x761f9879f0e7e 0x9e1b8897f1c29))) (q (q (w 0x2cb2015c04d0011 0x1614007816b0a62 0x5a43dc8b691896 0x209c35a80090aba) (w 0x3e015805d1602 0x122020c9610011 0x1ad43dc86dd0d86 0xc441240438aba)) (q (w 0x209c004833f0086 0x52007c02b001e 0x3c0208009007e 0x16da021c00f00ce) (w 0x5401f84d1001a 0x3c00480430056 0x2c9c39580be801b 0x182435a855d1afe))))) (q (q (q (q (w 0x24580800f8022 0x84015c02b001a 0x14c431e8028807f 0x15746cb807f05e2) (w 0x10400a803f0bb6 0x3c004800d0056 0x3a6c020800d0012 0x2792004c82f0012)) (q (w 0x6545bd8693093e 0xe9a006c71300c2 0x347409a837b00d2 0x3e77f80f90942) (w 0x201c19f80171049 0x5e403802f002b 0x13d446180031049 0xe00488370ada))) (q (q (w 0x1382014c33f0065 0xa4412802b8062 0xe19f80170006 0x219a019c0590011) (w 0xaca01fc0090162 0x21944d58e0b006e 0x145a486b519b2 0xfac29983aa8083)) (q (w 0x13945828b4905b6 0x2d643af856d0252 0x2094018833b0682 0x241e284f50066) (w 0x2212021c6b519b2 0x2401f83210076 0x2c3c414403b802e 0xd2c025803f8852)))) (q (q (q (w 0x1d6c5bb81b30036 0xc419d834116b2 0xec5a480410046 0x5c66c80290086) (w 0xc35a833f0022 0xc36288268007 0x15b4091401b8012 0x7fc277876511ce)) (q (w 0xee0048efb0aee 0x40c1dd896f1809 0x113c07983b30a5a 0x840348b0f027a) (w 0xec1b48827009e 0x242bb8efb00aa 0x6c0088003002e 0x3841a183ea8077))) (q (q (w 0x1062ce86d50d6a 0x209c37e89151055 0xf2021c0090006 0x382c1a280370082) (w 0x242bb805f06d2 0xfc00f40378022 0x4c2998041068a 0x4400b80090aee)) (q (w 0x6c01d8043006e 0xc41340138006 0x20d4416801300ce 0x20420b8c228007) (w 0x15b4093848310a2 0x3892009c4ef094e 0x134001401b8c2a 0x355411d800c803f)))))))) (q (q (q (q (q (w 0x442ce80e102b2 0x1d7c3ad80030d6a 0x3c5ac8996801b 0x3bfc3b0875b0f32) (w 0xd0419d800d001f 0x1ad466c80311dfe 0x209419f80030022 0xe400f8015067e)) (q (w 0xbe0178806801b 0x293465a4037801a 0x94414806906ca 0x3d4400488270dfa) (w 0x96001801101fe 0x2dcc6bd868d1d0d 0x940c785110daa 0x1ad400480070aee))) (q (q (w 0xc00880ff1ea2 0xdc4158045104a 0xc003800d003e 0x2b02001c8350072) (w 0xb413383410016 0x112401880230006 0x391475c80348017 0x44304877d1afe)) (q (w 0xc004833b1322 0xa4015800b0d6a 0x2e4168449002a 0x21f40aa804f10d9) (w 0x360028577116a 0x218a00ac00b104d 0x27400a401f8042 0x844005801f0012)))) (q (q (q (w 0x2a7c412401f8016 0x2c0068003003e 0x30e407240218012 0x120c02a8983072a) (w 0x5442b681170ef2 0x13dc043818702f2 0x20dc027880f10fe 0x8e00280090aee)) (q (w 0x27c2bb801303fd 0x2d2c17589dc804b 0x15b427a89f3198a 0x234047875e8057) (w 0x16bc1a180090aee 0xac02a8a6f0652 0x13c45c802511ce 0x27c32b8023002a))) (q (q (w 0x2c0068003003e 0x1401080090aee 0x360058045104a 0xc31b8a770021) (w 0x1dc0044015801a 0x4c415401f9066 0x8600a88330012 0x7c01087191051)) (q (w 0x3400a80110006 0x225c2778098802b 0x264c02d81bd0aaa 0x2400185770c6e) (w 0xd1403e401f800a 0x11d429688dd12fa 0x21f400689f302fe 0x7c45880090016))))) (q (q (q (w 0x4c44b4021800a 0xca404280050012 0x7c45880211116 0x242bb800110da) (w 0x5400580030cae 0x9c00e4001800a 0x242bb801b1bae 0x1ad43048d7f0016)) (q (w 0x7b2002c003001a 0x1a403d818f04be 0x2c9c00280331052 0x3400a8001002e) (w 0x112000c8250006 0x641680010016 0x3c00c4005809a 0xd4c18a8341015a))) (q (q (w 0xc4014826703b2 0x1400080030892 0x1e449c81388017 0x240038577087e) (w 0x182435a8d211afe 0xbec0018001000a 0x378c00580ff1ea2 0x400280030c12)) (q (w 0x20940058011005e 0x400580448003 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h31 h44 h52 h58 h59 h60 h63 h64 h78 h79 h92 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),(R u37 Z1907 37),(R Z2697 u124 124)⟩,⟨⟨Z183,Z4075,Z183,Z183⟩,Z1220,Z2049,Z2909⟩,⟨Z528,(R u31 (R u21 Z1458 21) 31),Z2267,(R (R Z3312 u124 124) u127 127)⟩,⟨Z820,Z1753,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3943 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),Z1957,Z2791⟩,⟨⟨(R u79 Z334 79),Z4125,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1256 u17 17),(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨(R u79 Z551 79),(R Z1521 u14 14),(R u101 Z2313 101),Z3359⟩,⟨Z921,Z1782,(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u63 Z2823 63)⟩,⟨Z402,(R u92 Z1326 92),Z2144,(R u121 Z3138 121)⟩,⟨Z613,(R u63 (R u31 Z1562 31) 63),(R Z2354 u14 14),Z3488⟩,⟨Z956,(R Z1814 u97 97),(R Z2588 u122 122),Z3756⟩⟩,⟨⟨⟨Z157,Z4048,Z157,Z157⟩,Z1196,Z2025,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z489,(R u92 Z1423 92),(R (R Z2196 u59 59) u171 171),Z3199⟩,⟨(R (R u79 Z776 79) u95 95),Z1712,(R u63 Z2394 63),Z3525⟩,⟨Z992,Z1865,Z2641,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2764⟩,⟨⟨Z188,Z4105,Z188,Z188⟩,Z1224,Z2054,(R u57 Z2924 57)⟩,⟨(R Z537 u15 15),(R u85 Z1482 85),(R Z2275 u124 124),Z3318⟩,⟨Z883,Z1757,Z2474,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3949 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2795⟩,⟨⟨(R u79 Z344 79),Z4133,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z557 79),Z1530,(R u101 Z2322 101),Z3422⟩,⟨Z927,(R Z1791 u33 33),Z2548,Z3690⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z2838⟩,⟨Z406,Z1341,(R Z2166 u122 122),Z3166⟩,⟨(R u79 Z660 79),Z1606,Z2366,Z3496⟩,⟨Z967,Z1822,(R Z2593 u122 122),Z3769⟩⟩,⟨⟨⟨Z161,Z4055,Z161,Z161⟩,Z1201,Z2030,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z501,(R u92 Z1431 92),Z2220,(R Z3207 u122 122)⟩,⟨Z796,Z1726,(R u79 Z2412 79),Z3557⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1869,Z2645,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3928,Z35,Z35⟩,(R u21 Z1078 21),(R u101 Z1934 101),Z2768⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4112,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1228,Z2058,(R u57 Z2928 57)⟩,⟨Z542,Z1500,(R u37 Z2284 37),Z3323⟩,⟨Z897,(R Z1761 u97 97),Z2483,Z3642⟩⟩,⟨⟨⟨Z88,(R (R Z3953 u14 14) u78 78),Z88,Z88⟩,Z1129,(R u37 Z1972 37),(R Z2802 u117 117)⟩,⟨⟨Z370,Z4141,Z370,Z370⟩,Z1288,(R u121 Z2109 121),(R (R Z3050 u124 124) u127 127)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1541,Z2332,Z3430⟩,⟨(R Z932 u81 81),Z1799,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨Z141,Z4035,Z141,Z141⟩,Z1187,Z2016,(R (R Z2853 u117 117) u127 127)⟩,⟨(R u65 Z434 65),(R u31 Z1358 31),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z755 79),Z1620,(R Z2377 u78 78),Z3503⟩,⟨Z980,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2613,Z3811⟩⟩,⟨⟨⟨Z174,Z4061,Z174,Z174⟩,Z1206,Z2035,Z2895⟩,⟨(R Z510 u78 78),(R (R u92 Z1442 92) u124 124),Z2251,(R u63 (R u31 Z3227 31) 63)⟩,⟨(R (R Z800 u14 14) u15 15),Z1732,(R u79 Z2421 79),Z3601⟩,⟨(R u92 Z1020 92),(R u37 Z1879 37),Z2677,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3932,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1084 21),(R u101 Z1938 101),(R Z2776 u53 53)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4117,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1245 57),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨Z546,Z1511,(R u101 Z2304 101),Z3328⟩,⟨Z901,Z1771,Z2487,Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u31 (R u21 Z1140 21) 31),(R u101 Z1985 101),Z2812⟩,⟨⟨(R Z376 u136 136),Z4152,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u92 Z594 92),(R u31 Z1554 31),Z2343,Z3470⟩,⟨Z943,Z1809,Z2579,Z3746⟩⟩,⟨⟨⟨Z152,Z4041,Z152,Z152⟩,Z1192,Z2021,Z2862⟩,⟨(R u65 Z443 65),(R u92 Z1375 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3188⟩,⟨(R u79 Z772 79),(R u92 Z1645 92),(R u63 Z2385 63),Z3519⟩,⟨(R Z985 u81 81),Z1846,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨Z178,Z4069,Z178,Z178⟩,Z1216,Z2045,Z2901⟩,⟨Z516,Z1447,Z2258,Z3305⟩,⟨(R u79 Z810 79),Z1749,Z2437,Z3606⟩,⟨(R u92 Z1029 92),(R u101 Z1895 101),Z2685,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3914,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1908 37),(R Z2698 u124 124)⟩,⟨⟨Z185,Z4077,Z185,Z185⟩,Z1221,Z2050,Z2910⟩,⟨Z532,(R u31 (R u21 Z1461 21) 31),(R Z2272 u124 124),(R (R Z3313 u124 124) u127 127)⟩,⟨Z821,Z1754,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3944 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),Z1958,Z2792⟩,⟨⟨(R u79 Z335 79),Z4126,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1265 121),(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨Z554,(R Z1524 u14 14),(R u101 Z2316 101),Z3372⟩,⟨Z922,Z1785,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R u63 Z2824 63)⟩,⟨Z403,(R u92 Z1328 92),Z2150,(R u121 Z3150 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u63 (R u31 Z1566 31) 63),Z2356,Z3489⟩,⟨(R Z957 u17 17),(R Z1817 u97 97),(R Z2589 u122 122),Z3757⟩⟩,⟨⟨⟨Z158,Z4050,Z158,Z158⟩,Z1197,Z2026,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z495,(R u92 Z1425 92),Z2217,Z3204⟩,⟨Z777,Z1723,(R u63 Z2399 63),Z3545⟩,⟨Z995,Z1866,Z2642,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1914 37),Z2765⟩,⟨⟨Z191,Z4106,Z191,Z191⟩,Z1225,Z2055,(R u57 Z2925 57)⟩,⟨(R Z538 u15 15),(R u85 Z1490 85),Z2276,Z3319⟩,⟨Z894,Z1758,Z2477,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3950 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z2796⟩,⟨⟨Z345,Z4134,Z345,Z345⟩,(R u121 Z1277 121),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z558,Z1533,Z2325,Z3424⟩,⟨Z928,Z1796,Z2551,Z3692⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z2839⟩,⟨(R u1 Z420 1),(R u31 Z1352 31),(R Z2167 u122 122),Z3168⟩,⟨(R (R Z669 u69 69) u78 78),(R u31 Z1608 31),Z2367,Z3498⟩,⟨Z970,Z1825,Z2594,Z3773⟩⟩,⟨⟨⟨Z163,Z4056,Z163,Z163⟩,Z1202,Z2031,Z2887⟩,⟨Z505,(R u92 Z1432 92),Z2221,(R Z3209 u122 122)⟩,⟨Z797,Z1727,Z2413,Z3560⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1870,Z2646,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u101 Z1935 101),Z2769⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4114,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1235,Z2060,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z543 79),Z1501,(R u37 Z2285 37),Z3325⟩,⟨Z898,(R Z1763 u97 97),Z2484,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3954 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R u37 Z1973 37),(R Z2803 u117 117)⟩,⟨⟨Z371,Z4144,Z371,Z371⟩,Z1293,(R Z2112 u97 97),Z3105⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1544,Z2335,Z3447⟩,⟨Z936,Z1800,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨Z149,Z4038,Z149,Z149⟩,Z1188,Z2017,(R (R Z2856 u117 117) u127 127)⟩,⟨(R u65 Z437 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2181,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z761 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2379 u78 78),Z3505⟩,⟨Z981,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z175,Z4063,Z175,Z175⟩,Z1213,Z2042,Z2897⟩,⟨(R Z511 u78 78),(R (R u92 Z1444 92) u124 124),Z2253,(R u63 (R u31 Z3231 31) 63)⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1734 u33 33),(R u79 Z2426 79),Z3602⟩,⟨(R u92 Z1023 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2679,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3933,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R Z2777 u53 53)⟩,⟨⟨(R u79 Z331 79),Z4120,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1248 57),(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨Z547,Z1513,(R u101 Z2307 101),Z3351⟩,⟨Z903,Z1773,Z2488,Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),(R u101 Z1986 101),Z2813⟩,⟨⟨(R Z377 u136 136),Z4163,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u92 Z603 92),(R u63 (R u31 Z1557 31) 63),Z2346,Z3471⟩,⟨Z944,Z1810,Z2580,Z3747⟩⟩,⟨⟨⟨Z154,Z4042,Z154,Z154⟩,Z1193,Z2022,Z2863⟩,⟨(R u65 Z446 65),(R Z1393 u95 95),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3192⟩,⟨(R (R u79 Z773 79) u95 95),Z1646,Z2387,Z3521⟩,⟨(R Z988 u81 81),Z1849,Z2627,Z3820⟩⟩,⟨⟨⟨Z179,Z4070,Z179,Z179⟩,Z1217,Z2046,Z2906⟩,⟨Z520,(R u31 (R u21 Z1449 21) 31),Z2260,Z3306⟩,⟨(R u79 Z811 79),Z1750,Z2439,Z3608⟩,⟨Z1038,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2686,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R Z2699 u124 124)⟩,⟨⟨Z186,Z4103,Z186,Z186⟩,Z1222,Z2051,Z2911⟩,⟨(R Z533 u15 15),(R u31 (R u21 Z1462 21) 31),(R Z2273 u124 124),(R (R Z3315 u124 124) u127 127)⟩,⟨Z822,Z1755,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3945 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2793⟩,⟨⟨Z336,Z4129,Z336,Z336⟩,(R u121 Z1268 121),(R Z2086 u33 33),(R u121 Z2943 121)⟩,⟨(R u79 Z555 79),(R Z1525 u14 14),(R u101 Z2317 101),Z3375⟩,⟨Z924,(R Z1787 u33 33),Z2541,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R u63 Z2826 63)⟩,⟨Z404,Z1331,Z2161,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u79 Z656 79),(R u63 (R u31 Z1571 31) 63),Z2358,Z3491⟩,⟨(R Z959 u17 17),Z1818,(R Z2591 u122 122),Z3765⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,Z1199,Z2028,(R (R Z2882 u52 52) u184 184)⟩,⟨Z499,(R u92 Z1426 92),Z2218,(R Z3205 u122 122)⟩,⟨Z794,Z1724,(R Z2404 u15 15),Z3546⟩,⟨Z1001,Z1867,Z2643,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 Z1932 101),Z2766⟩,⟨⟨Z192,Z4107,Z192,Z192⟩,Z1226,Z2056,(R u57 Z2926 57)⟩,⟨(R u79 Z539 79),(R u85 Z1493 85),(R u37 Z2278 37),Z3321⟩,⟨Z895,(R Z1759 u97 97),Z2479,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3951 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2797⟩,⟨⟨(R u79 Z346 79),Z4137,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨Z565,Z1537,Z2329,Z3427⟩,⟨Z929,Z1797,Z2560,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1180 u95 95),Z2009,Z2842⟩,⟨(R u1 Z421 1),(R u31 Z1353 31),(R Z2168 u122 122),Z3178⟩,⟨(R u79 Z751 79),(R u31 Z1609 31),Z2369,Z3500⟩,⟨Z971,Z1831,Z2606,Z3774⟩⟩,⟨⟨⟨Z164,Z4057,Z164,Z164⟩,Z1203,Z2033,Z2888⟩,⟨(R Z506 u78 78),(R u92 Z1434 92),Z2222,(R Z3210 u122 122)⟩,⟨(R (R Z798 u14 14) u15 15),Z1728,(R u79 Z2415 79),Z3561⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2674,(R (R Z3896 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u101 Z1936 101),Z2770⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4115,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1239 57),Z2061,(R u121 Z2935 121)⟩,⟨(R u79 Z544 79),Z1504,(R u37 Z2287 37),Z3326⟩,⟨Z899,Z1765,Z2485,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3957 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u31 (R u21 Z1131 21) 31),(R u37 Z1974 37),Z2806⟩,⟨⟨Z373,Z4146,Z373,Z373⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2117,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1547 u78 78),Z2340,Z3449⟩,⟨Z941,Z1801,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3743⟩⟩,⟨⟨⟨Z150,Z4039,Z150,Z150⟩,Z1189,Z2019,(R (R Z2858 u117 117) u127 127)⟩,⟨(R u65 Z440 65),(R u92 Z1369 92),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z768 79),(R u92 Z1643 92),Z2382,Z3506⟩,⟨Z982,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3814⟩⟩,⟨⟨⟨Z176,Z4067,Z176,Z176⟩,Z1214,Z2043,Z2898⟩,⟨Z512,(R (R u92 Z1445 92) u124 124),Z2254,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z808 79),(R Z1735 u33 33),(R Z2429 u127 127),Z3603⟩,⟨(R u92 Z1024 92),(R u101 Z1889 101),Z2680,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R Z2778 u53 53)⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,(R u57 Z1251 57),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨Z548,Z1515,(R u101 Z2310 101),Z3353⟩,⟨(R Z906 u17 17),Z1774,(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4019,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u63 Z2814 63)⟩,⟨Z400,(R u92 Z1317 92),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u92 Z605 92),(R u31 Z1558 31),(R Z2351 u14 14),Z3473⟩,⟨Z945,Z1811,Z2583,Z3749⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,Z1194,Z2023,Z2869⟩,⟨(R u65 Z450 65),(R u92 Z1421 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3193⟩,⟨(R (R u79 Z774 79) u95 95),(R u92 Z1650 92),(R u63 Z2388 63),Z3522⟩,⟨Z989,Z1850,Z2630,Z3821⟩⟩,⟨⟨⟨Z180,Z4071,Z180,Z180⟩,Z1218,Z2047,Z2907⟩,⟨Z521,(R u21 Z1452 21),Z2262,Z3310⟩,⟨(R u79 Z812 79),Z1751,Z2444,Z3610⟩,⟨(R u21 Z1044 21),Z1905,Z2689,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3918 u14 14) u78 78),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2753⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,Z1223,Z2052,(R u57 Z2923 57)⟩,⟨(R Z534 u15 15),(R u85 Z1481 85),(R Z2274 u124 124),Z3317⟩,⟨Z823,Z1756,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3946 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z2794⟩,⟨⟨(R u79 Z343 79),Z4131,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨(R u79 Z556 79),Z1527,(R u101 Z2320 101),Z3384⟩,⟨Z925,(R Z1788 u33 33),Z2547,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4026,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R Z2829 u53 53)⟩,⟨Z405,(R Z1339 u122 122),(R Z2164 u122 122),Z3158⟩,⟨(R u79 Z657 79),(R u31 (R Z1574 u15 15) 31),Z2361,Z3495⟩,⟨(R Z962 u17 17),Z1819,(R Z2592 u122 122),Z3767⟩⟩,⟨⟨⟨Z160,Z4054,Z160,Z160⟩,Z1200,Z2029,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z500,(R u92 Z1428 92),Z2219,(R Z3206 u122 122)⟩,⟨Z795,Z1725,Z2409,Z3551⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1868,Z2644,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3925,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1077 21),(R u101 Z1933 101),Z2767⟩,⟨⟨Z193,Z4110,Z193,Z193⟩,Z1227,Z2057,(R u57 Z2927 57)⟩,⟨Z541,(R Z1496 u95 95),(R u37 Z2281 37),Z3322⟩,⟨Z896,(R Z1760 u97 97),Z2482,Z3641⟩⟩,⟨⟨⟨Z87,(R (R Z3952 u14 14) u78 78),Z87,Z87⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2798⟩,⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1282 u81 81),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨Z570,Z1539,Z2330,Z3428⟩,⟨(R Z930 u81 81),Z1798,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3701⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,Z1182,Z2011,Z2851⟩,⟨(R (R Z429 u10 10) u137 137),Z1355,(R Z2169 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z752 79),(R u31 Z1614 31),Z2372,Z3501⟩,⟨Z979,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2610,Z3810⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,Z1204,Z2034,Z2889⟩,⟨(R Z508 u78 78),(R u92 Z1437 92),Z2250,(R u63 (R u31 Z3226 31) 63)⟩,⟨(R (R Z799 u14 14) u15 15),Z1729,(R u79 Z2417 79),Z3598⟩,⟨(R u92 Z1017 92),(R u37 Z1875 37),Z2676,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3931,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R u101 Z1937 101),Z2771⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4116,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1242 57),Z2064,(R u121 Z2936 121)⟩,⟨(R u79 Z545 79),Z1507,(R Z2299 u173 173),Z3327⟩,⟨Z900,Z1770,Z2486,Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3959 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R Z1983 u167 167),(R u63 Z2811 63)⟩,⟨⟨(R Z375 u136 136),Z4150,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2122,(R u57 Z3111 57)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1550 u78 78),Z2341,Z3469⟩,⟨Z942,Z1808,Z2573,Z3745⟩⟩,⟨⟨⟨Z151,Z4040,Z151,Z151⟩,Z1191,Z2020,Z2859⟩,⟨(R u65 Z441 65),(R u92 Z1370 92),Z2188,Z3187⟩,⟨(R (R u79 Z771 79) u95 95),(R u92 Z1644 92),Z2383,Z3517⟩,⟨(R Z983 u81 81),Z1845,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z177,Z4068,Z177,Z177⟩,Z1215,Z2044,Z2899⟩,⟨Z515,(R (R u92 Z1446 92) u124 124),Z2256,Z3304⟩,⟨(R u79 Z809 79),(R Z1737 u33 33),Z2435,Z3604⟩,⟨Z1027,(R u101 Z1891 101),Z2683,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),Z2790⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,(R u57 Z1254 57),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨(R u79 Z550 79),Z1518,(R u101 Z2311 101),Z3357⟩,⟨(R Z908 u17 17),Z1775,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4022,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u31 (R u21 Z1144 21) 31),(R u101 Z1988 101),(R u63 Z2815 63)⟩,⟨Z401,(R u92 Z1325 92),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u92 Z607 92),(R u63 (R u31 Z1560 31) 63),(R Z2353 u14 14),Z3475⟩,⟨Z946,(R Z1813 u97 97),Z2586,Z3752⟩⟩,⟨⟨⟨Z156,Z4046,Z156,Z156⟩,Z1195,Z2024,Z2875⟩,⟨Z455,(R u92 Z1422 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3198⟩,⟨(R (R u79 Z775 79) u95 95),(R Z1656 u95 95),(R u63 Z2390 63),Z3524⟩,⟨Z990,Z1862,Z2639,Z3823⟩⟩,⟨⟨⟨Z182,Z4072,Z182,Z182⟩,Z1219,Z2048,Z2908⟩,⟨Z522,(R u21 Z1456 21),Z2264,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u79 Z813 79),Z1752,Z2450,Z3611⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),Z2692,Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
