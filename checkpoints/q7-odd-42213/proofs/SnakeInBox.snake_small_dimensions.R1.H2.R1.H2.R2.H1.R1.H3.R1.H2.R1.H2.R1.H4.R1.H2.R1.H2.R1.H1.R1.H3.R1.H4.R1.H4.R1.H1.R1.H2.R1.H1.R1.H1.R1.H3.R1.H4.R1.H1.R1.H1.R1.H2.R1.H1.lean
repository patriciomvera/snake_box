import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342715) (lf 57349) (lf 57349)) (lf 6912548903) (lf 14564237449) (lf 15638257893)) (node (node (lf 10268778629) (lf 139653010145376) (lf 10268778629) (lf 10268778629)) (lf 4228259887) (lf 14027448465) (lf 8389615707)) (node (lf 14295408787) (lf 3422871575) (lf 6241869907) (lf 3227913)) (node (lf 990895282450497676) (lf 11732696719620923932718) (lf 17114587343) (lf 3326271))) (node (node (node (lf 4630683653) (lf 123155503644696) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 5436448837) (lf 1957999)) (node (lf 1216014783430647814) (lf 12819226767) (lf 14430134419) (lf 68727664902204)) (node (lf 47830433718279) (lf 4094124083) (lf 68725718556749) (lf 3211543)) (node (lf 1297089471455625232) (lf 35738289045536) (lf 9445746397715736690848) (lf 3244363))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123400) (lf 15906611405) (lf 1007667)) (node (lf 2951695242168969052172) (lf 106114751783057) (lf 8117540287063797563540) (lf 69827176546398)) (node (lf 18143619768329) (lf 68723839311925) (lf 15101305037) (lf 3178789)) (node (lf 12953329809) (lf 55531042021381) (lf 486445941139210276) (lf 3293533))) (node (node (node (lf 13745036271621) (lf 123159530176596) (lf 13745036271621) (lf 13745036271621)) (lf 7315234853) (lf 14966989007) (lf 2056371)) (node (lf 7748434236364146507923) (lf 1482805) (lf 9076770979996205891734) (lf 141304291885280)) (node (lf 155037179535378) (lf 12953559213) (lf 12913288357382577635406) (lf 3178801)) (node (lf 125905692598437) (lf 1468229559387742214) (lf 495453140528414790) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 105562780467216) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 1044953874094915720) (lf 128108541542568)) (node (node (lf 11342585993) (lf 139653278580836) (lf 11342585993) (lf 11342585993)) (lf 3154436111) (lf 15101206673) (lf 13946306041455445753914)) (node (lf 14295441557) (lf 3355754518) (lf 8255168603) (lf 3244301)) (node (lf 14966546583) (lf 140200686117039) (lf 53332690051105) (lf 3227973))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 468396903785332744) (lf 7315497029) (lf 1648386740300070958)) (node (lf 13892722831) (lf 35737416622121) (lf 51132995625029) (lf 141304224653533)) (node (lf 10256777027746147745798) (lf 8254906427) (lf 12839492372788973043788) (lf 3326231)) (node (lf 1319057) (lf 141300197728417) (lf 194620404039779) (lf 3178833))) (node (node (node (lf 4765048839) (lf 1474612) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 1695823) (lf 67076786634802)) (node (lf 7674638256168252850316) (lf 106114751733905) (lf 9003002018649834291348) (lf 572024230268092478)) (node (lf 17593863946248) (lf 11658900736126696767532) (lf 16980353237) (lf 3309861)) (node (lf 1351717) (lf 15369609413) (lf 8707908163813707907236) (lf 3244383))) (node (node (node (lf 9739988966106397196292) (lf 138552693194836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12685025453) (lf 13893165199) (lf 9224480056518695862450)) (node (lf 46732801122323) (lf 29140413874196) (lf 14564384981) (lf 3162371)) (node (lf 1794203) (lf 139100905971885) (lf 123710025162959) (lf 3309873)) (node (lf 99517413499013) (lf 15503909063) (lf 131407143297191) (lf 3162479)))) (node (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 745549) (lf 1639378441399468076)) (node (node (lf 9731940485) (lf 2064508) (lf 9731940485) (lf 9731940485)) (lf 4058562945784431820814) (lf 5704933395) (lf 17114816731)) (node (lf 12147925125) (lf 101716973658265) (lf 9224371956933029675162) (lf 3211535)) (node (lf 999903581619568782) (lf 1144019871287689390) (lf 436900847076114464) (lf 3162439))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 128104447402149) (lf 3984911095072614285324) (lf 140203773452463)) (node (lf 927837190414786694) (lf 26941055115281) (lf 50583239802948) (lf 9445872513900345131196)) (node (lf 14429659287) (lf 12819325083) (lf 15101305051) (lf 3277083)) (node (lf 12953329817) (lf 9445602264933595545776) (lf 59930162520101) (lf 3293521))) (node (node (node (lf 10134610055) (lf 117660629778496) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 6375989319) (lf 2007251)) (node (lf 3422724115) (lf 3959857203) (lf 52232641372183) (lf 9445881521099733975230)) (node (lf 119309428007063) (lf 12953559227) (lf 69825498701915) (lf 3309863)) (node (lf 55528894308389) (lf 117111747289221) (lf 1892455) (lf 3342687))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 8781650092566125265038) (lf 16443547861)) (node (lf 46732801122309) (lf 6936804533563976614036) (lf 14564384921) (lf 3252619)) (node (lf 12684845197) (lf 1564735) (lf 15101321423) (lf 3244349)) (node (lf 810742502202318980) (lf 127008023044231) (lf 9076843046387410583718) (lf 3309935)))) (node (node (node (node (lf 1409392645) (lf 92369177608216) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 1794253) (lf 139104127590573)) (node (lf 13758472325) (lf 16040468655) (lf 14430150867) (lf 68727732019261)) (node (lf 1237015) (lf 101716906541208) (lf 68725718605909) (lf 3227925)) (node (lf 53328528744465) (lf 35738356162593) (lf 9445746397716005191888) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 138549740404776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 14027432077) (lf 131407076245678)) (node (lf 44533509398537) (lf 11215841098488869093392) (lf 50583239688212) (lf 9445872510601273245884)) (node (lf 963853893275631750) (lf 35738222026805) (lf 123709890928845) (lf 3211553)) (node (lf 15101075617) (lf 9445602263833815416992) (lf 59930162274341) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 1572928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 6375989263) (lf 2023635)) (node (lf 3025491222364862709779) (lf 12550840499) (lf 51682885550102) (lf 141304359002337)) (node (lf 7969822186296669536392) (lf 16980091067) (lf 69825364451415) (lf 3244331)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 61029808365639) (lf 3309923))) (node (node (node (lf 11342520455) (lf 125359358771296) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 1513262256791076940) (lf 17114783959)) (node (lf 10268876947) (lf 9002857884217955877012) (lf 15101272217) (lf 3326211)) (node (lf 846764701211852940) (lf 8523358271) (lf 17114587355) (lf 3211583)) (node (lf 3154452519) (lf 14027382921) (lf 7047274597) (lf 3195259))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 1044953874766020804) (lf 128108608659625)) (node (node (lf 11342520453) (lf 126459138850916) (lf 11342520453) (lf 11342520453)) (lf 3288719375) (lf 123709085573265) (lf 8389615675)) (node (lf 117110136283283) (lf 4228177943) (lf 8255152219) (lf 3326217)) (node (lf 990895282853150860) (lf 12953575611) (lf 9371954918371161194702) (lf 3350935))) (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 6241787981) (lf 69826438291535)) (node (lf 9731956871) (lf 16040583343) (lf 14698569875) (lf 68727664771132)) (node (lf 5838675991) (lf 8254890043) (lf 12839366271999406669900) (lf 3227927)) (node (lf 1297089473536073752) (lf 35738154827808) (lf 9445746396616225063072) (lf 3260747))) (node (node (node (lf 1543626759) (lf 123157382692916) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034107016) (lf 14832738445) (lf 811091)) (node (lf 6493974569610265067656) (lf 106114751766697) (lf 9003002018649834406036) (lf 69827176546366)) (node (lf 18143619751945) (lf 68723839311917) (lf 16980386013) (lf 3195173)) (node (lf 15101075617) (lf 1459212463857246212) (lf 130307497435301) (lf 3342685))) (node (node (node (lf 22541129293829) (lf 125358553464916) (lf 22541129293829) (lf 22541129293829)) (lf 4094009357) (lf 16040730831) (lf 1859795)) (node (lf 1220629) (lf 33538661720085) (lf 9076798002144061472918) (lf 141304291885248)) (node (lf 155037179789339) (lf 139101174472877) (lf 123710025195735) (lf 3211569)) (node (lf 99517145063557) (lf 14430101703) (lf 495453140528414758) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (lf 10847144907794660253702) (lf 1044953874766020744) (lf 1941613)) (node (node (lf 11342651529) (lf 1884262) (lf 11342651529) (lf 11342651529)) (lf 7449468967) (lf 1728595) (lf 17114833147)) (node (lf 99516071190661) (lf 4161060886) (lf 6376087579) (lf 3260685)) (node (lf 855771900466610318) (lf 17114341567) (lf 53332689952801) (lf 3260741))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 468400752277372936) (lf 5167947789) (lf 1648378493358686254)) (node (lf 11745222791) (lf 26941189333009) (lf 51132995624981) (lf 141304224653501)) (node (lf 10268893331) (lf 4501284810151336230938) (lf 12839492374438441812044) (lf 3162395)) (node (lf 1581217) (lf 141300197695665) (lf 15504023779) (lf 3211601))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 163831125229612) (lf 5436465223) (lf 2023669)) (node (lf 7674638256168252850312) (lf 797232803100295312) (lf 1761367) (lf 141304358887615)) (node (lf 17593863929864) (lf 11658900734477227950124) (lf 16980353229) (lf 3326245)) (node (lf 29140078370853) (lf 15369674949) (lf 9003056068993060733092) (lf 3277151))) (node (node (node (lf 9740061023700435124228) (lf 139652204838996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686285) (lf 16040845519) (lf 16980549861)) (node (lf 29138736029701) (lf 32988905898004) (lf 119311441764505) (lf 3187075)) (node (lf 12550627475) (lf 16980091061) (lf 140202833862871) (lf 3326257)) (node (lf 125906229502117) (lf 14430036103) (lf 9076870068535266394310) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 1179664) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 745551) (lf 1639370194458083372)) (node (node (lf 11611021453) (lf 2080894) (lf 11611021453) (lf 11611021453)) (lf 11879702695) (lf 6107619411) (lf 17114816699)) (node (lf 14295408773) (lf 106115288604825) (lf 1810525) (lf 3244303)) (node (lf 999903581619536014) (lf 1581121) (lf 53332622934048) (lf 3211591))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 14027432133) (lf 131407143362735)) (node (lf 18143082831881) (lf 35737416605713) (lf 50583239802900) (lf 9445872513900345000124)) (node (lf 118207768879239) (lf 12550824091) (lf 139103053766869) (lf 3293467)) (node (lf 15100813465) (lf 9445602264933595545760) (lf 55531981545509) (lf 3342673))) (node (node (node (lf 11208351879) (lf 123158187999296) (lf 11208351879) (lf 11208351879)) (lf 12483674284) (lf 7449731143) (lf 2007219)) (node (lf 5570207763) (lf 3557187603) (lf 51682885648454) (lf 9445881521099197104318)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 53332690001999) (lf 3326247)) (node (lf 55528088969221) (lf 125908377182341) (lf 61029942616135) (lf 3162467))) (node (node (node (lf 9731907719) (lf 1753174) (lf 9731907719) (lf 9731907719)) (lf 15906218149) (lf 1712209) (lf 16443547829)) (node (lf 10182836929063844724740) (lf 9002857885867424759972) (lf 15101272277) (lf 3260675)) (node (lf 14832328845) (lf 4362592315) (lf 17114603743) (lf 3277117)) (node (lf 1026915284316102788) (lf 14027382981) (lf 9076870068535266164902) (lf 3342703)))) (node (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (lf 26940786663461) (lf 1794255) (lf 139104127393965)) (node (lf 918828891648401540) (lf 12819226791) (lf 14698586323) (lf 68727731888189)) (node (lf 1677910035) (lf 105565532782744) (lf 53332555767885) (lf 3277077)) (node (lf 53330676293657) (lf 35738221944865) (lf 8302034753247350751392) (lf 3342663))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 14832738501) (lf 139654017433774)) (node (lf 1771031555610981269512) (lf 11215908654132681342992) (lf 121510330785941) (lf 2089087)) (node (lf 1253401) (lf 68723839311931) (lf 139103322218709) (lf 3244321)) (node (lf 10805780625) (lf 1613893) (lf 486445941139456068) (lf 3178845))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 7449731087) (lf 2023603)) (node (lf 10134659219) (lf 12148170899) (lf 9076798002144061571270) (lf 141304359002305)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 69825364418639) (lf 3260715)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 61029808365607) (lf 3342691))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 1513254010252525584) (lf 16577781975)) (node (lf 99516071190675) (lf 9002857885867424645268) (lf 1008925627905638552) (lf 3350935)) (node (lf 990879889287708812) (lf 69823350956079) (lf 140202699579599) (lf 3244351)) (node (lf 25841275035655) (lf 15637995657) (lf 57731273498665) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 3154436103) (lf 972891882010476680) (lf 15638257833)) (node (node (lf 92919001391241) (lf 1867876) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 15101206733) (lf 8523833435)) (node (lf 10268876933) (lf 4161159206) (lf 6241869851) (lf 3178765)) (node (lf 14966595739) (lf 140200686117051) (lf 1843297) (lf 3178821))) (node (node (node (lf 2508919334607006007301) (lf 126454038577176) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 216195324652584968) (lf 7315529805) (lf 69826438291503)) (node (lf 113809185431687) (lf 16040452239) (lf 981902380739747986) (lf 563017030879117372)) (node (lf 5838659603) (lf 4228341811) (lf 12839492374438441861204) (lf 3277079)) (node (lf 1297089473536073744) (lf 141300197744817) (lf 1859683) (lf 3293515))) (node (node (node (lf 2617434119) (lf 125356405981236) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 15906480269) (lf 811059)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 9002984002601856041108) (lf 69827176415294)) (node (lf 17593863946260) (lf 68723570810925) (lf 139103053717709) (lf 3227941)) (node (lf 123705863905425) (lf 1459221259950268420) (lf 9003074085041039229124) (lf 3162463))) (node (node (node (lf 22541666164741) (lf 126458065109076) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 14027448463) (lf 1859763)) (node (lf 29138736029715) (lf 32988906012708) (lf 9076798001593970114710) (lf 141304291655872)) (node (lf 1269907) (lf 16980123837) (lf 140202833862875) (lf 3244337)) (node (lf 125906229469349) (lf 15503843527) (lf 468430992672604198) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 1044953874766004360) (lf 68726792429645)) (node (node (lf 1207006484530069517) (lf 138553901154406) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228243471) (lf 5839167571) (lf 16980599003)) (node (lf 117108257235077) (lf 106115288703145) (lf 4501428942933745877018) (lf 3326221)) (node (lf 999887088542466190) (lf 17114325179) (lf 53332555735073) (lf 3293509))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 468400752277356552) (lf 7315628109) (lf 1648386740299874350)) (node (lf 13892706439) (lf 35737416622097) (lf 46734814781461) (lf 139104127525053)) (node (lf 118207768879251) (lf 12819341499) (lf 123709890978005) (lf 3195163)) (node (lf 1843361) (lf 141300197695649) (lf 1876069) (lf 3244369))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 6376005711) (lf 2056437)) (node (lf 7674638256168252833928) (lf 1466419) (lf 52232641470535) (lf 9445881521099734106334)) (node (lf 88520954929301) (lf 11658900736126696718380) (lf 1826911) (lf 3211559)) (node (lf 55528357437477) (lf 14295801989) (lf 9003074083391570215076) (lf 3293535))) (node (node (node (lf 9740061028098481635332) (lf 123159664394326) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 15906250925) (lf 14966972559) (lf 16980549845)) (node (lf 46730922074117) (lf 99517816152213) (lf 15101272279) (lf 3195139)) (node (lf 14698111123) (lf 16980091053) (lf 15101321431) (lf 3178813)) (node (lf 125905692565637) (lf 15503777927) (lf 9076870068535266394278) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 138548129792016) (lf 2483101701) (lf 2483101701)) (lf 95668787273862) (lf 181425459019852) (lf 1639378441399271468)) (node (node (lf 13758505101) (lf 139654889193596) (lf 13758505101) (lf 13758505101)) (lf 12819243183) (lf 5839151123) (lf 2072701)) (node (lf 14295670933) (lf 105565532881064) (lf 53332555817045) (lf 3178773)) (node (lf 1318945) (lf 35738356260913) (lf 53332622835744) (lf 3227975))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 101716705222821) (lf 14832771277) (lf 140203773255855)) (node (lf 26939175854089) (lf 35737416572945) (lf 46734747664404) (lf 9445872513899808129212)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 14832853205) (lf 3326235)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 59930430971973) (lf 3162451))) (node (node (node (lf 11208417415) (lf 125357211287616) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 5302181903) (lf 2056439)) (node (lf 1812127763) (lf 483379) (lf 51682885648406) (lf 9445881518900173848766)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 69825498701911) (lf 3162411)) (node (lf 55528894341157) (lf 1026937276964839556) (lf 61029942616103) (lf 3195235))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 53331750412305) (lf 16443416757)) (node (lf 10182981044251920580612) (lf 9002857885867424759956) (lf 123709622493337) (lf 3293443)) (node (lf 12684894357) (lf 69823350956091) (lf 140202699612375) (lf 3309885)) (node (lf 1026919682631049348) (lf 14564253893) (lf 9076870067985174806694) (lf 3252619)))) (node (node (node (node (lf 4630618117) (lf 105563317338136) (lf 4630618117) (lf 4630618117)) (lf 22542605918217) (lf 14631420108) (lf 130307430383788)) (node (lf 1171471) (lf 11745419407) (lf 14295916691) (lf 68726792364093)) (node (lf 47830433718291) (lf 1531963) (lf 68725987057749) (lf 3293461)) (node (lf 53330676293649) (lf 35738289143856) (lf 9445746397716005191840) (lf 3162443))) (node (node (node (lf 1543577607) (lf 105565196386356) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 15906480325) (lf 1007715)) (node (lf 2951623176328392572936) (lf 106114751783081) (lf 121510330671253) (lf 69827243532351)) (node (lf 18143619768341) (lf 68723570860085) (lf 15101305045) (lf 3277089)) (node (lf 12953329817) (lf 55531042086981) (lf 486445941139456036) (lf 3244381))) (node (node (node (lf 13745036271623) (lf 139650862661696) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 4058707078566841466894) (lf 2056419)) (node (lf 10403111059) (lf 12550824083) (lf 8191327264458147414166) (lf 141304358772929)) (node (lf 7969822190145161560200) (lf 12953559221) (lf 12913153249393756520526) (lf 3309867)) (node (lf 10773348927599370608644) (lf 1468220762757849094) (lf 56631493189671) (lf 3178861))) (node (node (node (lf 9731907717) (lf 1835104) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 1513262256791076880) (lf 2056315)) (node (lf 117108257235091) (lf 4228276263) (lf 1794139) (lf 3178761)) (node (lf 990895282853200020) (lf 8523341883) (lf 14967038159) (lf 3277119)) (node (lf 56628003282983) (lf 14564335813) (lf 7047274537) (lf 3277179))))) (node (node (node (node (node (lf 141838207991812) (lf 98965710602256) (lf 141838207991812) (lf 141838207991812)) (lf 6912598055) (lf 1044949476048404616) (lf 15638241449)) (node (node (lf 10268844169) (lf 138553766936676) (lf 10268844169) (lf 10268844169)) (lf 4228243495) (lf 14027432081) (lf 8523833403)) (node (lf 12147957909) (lf 4161159190) (lf 6376087635) (lf 3195149)) (node (lf 12819112087) (lf 12953575599) (lf 53332690051153) (lf 3195205))) (node (node (node (lf 9463472261) (lf 1245208) (lf 9463472261) (lf 9463472261)) (lf 468400752277372964) (lf 6241755205) (lf 1648386740300070990)) (node (lf 11745239183) (lf 1450033) (lf 1744981) (lf 68726725247036)) (node (lf 5838659591) (lf 4228341787) (lf 12839492374438441861196) (lf 3293463)) (node (lf 1319065) (lf 141300197728433) (lf 6913040483) (lf 3342667))) (node (node (node (lf 4764917767) (lf 126455917625396) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 8707854109071898083468) (lf 679987)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 9003002017000365523092) (lf 69826371108926)) (node (lf 13745371906056) (lf 11658630518499585720364) (lf 14832804045) (lf 3260709)) (node (lf 123708011454617) (lf 14295867589) (lf 9003074085041039229092) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 1736788) (lf 22541666230281) (lf 22541666230281)) (lf 11879686309) (lf 16040714439) (lf 1728691)) (node (lf 46730922074131) (lf 32988906012692) (lf 123709622509781) (lf 141304157438144)) (node (lf 1532059) (lf 12685058221) (lf 15101321435) (lf 3260721)) (node (lf 125905424130181) (lf 13893165191) (lf 495453140528185382) (lf 3342701)))) (node (node (node (node (lf 9798992004) (lf 123154966773776) (lf 9798992004) (lf 9798992004)) (lf 127005338443943) (lf 647245) (lf 68726792429613)) (node (node (lf 1207006484530044932) (lf 139653412798566) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449600047) (lf 6107603027) (lf 16980598971)) (node (lf 117110136316053) (lf 106115288703129) (lf 14967087323) (lf 3162383)) (node (lf 999903581619568790) (lf 17114325167) (lf 53332622934096) (lf 3342661))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 6241755149) (lf 140203773452495)) (node (lf 13892968591) (lf 35737416605737) (lf 51132995510293) (lf 9445872513900345131228)) (node (lf 10268893319) (lf 12685107355) (lf 139103322218715) (lf 3244315)) (node (lf 10805780625) (lf 7121298999747529801888) (lf 59930162520133) (lf 3260753))) (node (node (node (lf 13355786375) (lf 116561118134336) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 7449747535) (lf 2007267)) (node (lf 1543675923) (lf 434227) (lf 52232641470487) (lf 9445881521099734106302)) (node (lf 101715094462601) (lf 106115557187765) (lf 53332690034775) (lf 3227943)) (node (lf 29139809902597) (lf 15369543813) (lf 9003074085041038983332) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 125358687682646) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 16040714383) (lf 16980549813)) (node (lf 46732801155093) (lf 101716973625493) (lf 123709622509721) (lf 3227907)) (node (lf 10403094669) (lf 9298023808194401697964) (lf 140202833862863) (lf 3195197)) (node (lf 125906229436549) (lf 127007486173319) (lf 8781695141208057757862) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 139647641436176) (lf 4630585349) (lf 4630585349)) (lf 126455515504774) (lf 1695949) (lf 139104127590605)) (node (lf 11610988677) (lf 11879702671) (lf 12470404365078758055954) (lf 68727732019293)) (node (lf 117110136283269) (lf 105565532881048) (lf 68725987057755) (lf 3195157)) (node (lf 35736342700049) (lf 35738356260897) (lf 53332488618016) (lf 3260743))) (node (node (node (lf 13221798021) (lf 1376296) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 15906513101) (lf 139654017630414)) (node (lf 44531361898505) (lf 11215908654132681343016) (lf 414377900465750036) (lf 9335178535360133824700)) (node (lf 14429642887) (lf 1548349) (lf 16980353243) (lf 3178785)) (node (lf 15100813457) (lf 9445602264933327044768) (lf 57731139018789) (lf 3277139))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 7449862223) (lf 2023651)) (node (lf 5570224147) (lf 417811) (lf 47834259308566) (lf 9408965512754617893054)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 69825498701903) (lf 3195179)) (node (lf 55528894275589) (lf 1630279) (lf 57731273252903) (lf 3228003))) (node (node (node (lf 10268778631) (lf 139652339056726) (lf 10268778631) (lf 10268778631)) (lf 15906349229) (lf 53331750395921) (lf 17114783975)) (node (lf 10182981059645083369476) (lf 9002839869819446395028) (lf 14564368537) (lf 3318163)) (node (lf 14832279693) (lf 4362592303) (lf 14967070935) (lf 3326269)) (node (lf 1368103) (lf 14564335815) (lf 1908841) (lf 3187075)))) (node (node (node (node (lf 2483200005) (lf 117657945423896) (lf 2483200005) (lf 2483200005)) (lf 57727112241189) (lf 1679437) (lf 138554371571884)) (node (lf 1215997189231337478) (lf 16040452263) (lf 14698602707) (lf 68727664902236)) (node (lf 1677910023) (lf 4228358203) (lf 68725987057741) (lf 3326229)) (node (lf 1297071879269580816) (lf 35738289143840) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (lf 8560118005452542083208) (lf 13758931085) (lf 1007699)) (node (lf 2951695233922430500872) (lf 97318524493969) (lf 9003002018649834406084) (lf 69826438225983)) (node (lf 13745439023113) (lf 35738221977645) (lf 139103322218701) (lf 3293473)) (node (lf 15100813465) (lf 46734412128261) (lf 468429893160960036) (lf 3277149))) (node (node (node (lf 22541666164743) (lf 117661971955796) (lf 22541666164743) (lf 22541666164743)) (lf 3020201997) (lf 14027448519) (lf 2056403)) (node (lf 12013756563) (lf 102266662445202) (lf 9076798002144061571222) (lf 141304224555201)) (node (lf 155035032051730) (lf 139101174472885) (lf 12913288357932669026382) (lf 3326251)) (node (lf 99517413531813) (lf 1468229558850871302) (lf 61029808136231) (lf 3195245))) (node (node (node (lf 92919001325701) (lf 138553498501216) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 15101206735) (lf 8523849851)) (node (lf 12147925139) (lf 4228276247) (lf 6376104027) (lf 3211529)) (node (lf 990895282853200012) (lf 8523341871) (lf 17114587351) (lf 3309887)) (node (lf 2751782919) (lf 14027366537) (lf 7047258153) (lf 3309947))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225e1ec855309a5 0xbea44cc0ef0289 0xd9c178c2f10ca6 0xbc20f4c11103d2) (w 0x1b12329c11103c6 0x123426a489b8cfe 0x1a7c31f84b0913b 0xe141c48252913f)) (q (w 0x228631f86c4870b 0x15c40c9805708e1 0x101a451c2950532 0x1b742d148a58c0a) (w 0x22a621f809a914f 0x1ad635c864d0d69 0xb3c35cc0ef05cd 0xd7418782f49157))) (q (q (w 0x19e42bd84da915b 0x17943228308915f 0x172432785ce9163 0xdfc0fc83048b93) (w 0x1d043ac81db0496 0x1ba437786eb0de2 0xa9405845cf800e 0x196c33285ec9167)) (q (w 0x22de0918144916b 0x22e632c865f0d99 0x107245dc641060d 0x135245ec5710ace) (w 0x194426048bf8c8e 0x197c26144c18992 0x230633686af0993 0x1aba461c2cf060d)))) (q (q (q (w 0x12ca462c66d0d16 0x19e426f48c7891a 0x42c00748c98262 0x19fc35148cb81f6) (w 0xbe411b82f4919b 0x233e097800e846f 0x196427148d18256 0x15a41f184dd89ba)) (q (w 0x23561e684c491a7 0x6e442d48d7822e 0x6cc0ad48d990fe 0xc44187882e91b7) (w 0xe0c1c3825291bb 0x23860d8815a91bf 0x2382471c5a70bc1 0x13dc41f48e58626))) (q (q (w 0x1a2c36d86b291cf 0x23ae08784c291d3 0x1e7a476c48d09a5 0x1fbc3f148ef8ff6) (w 0x1a2c35947e38f7e 0xd7c33788e891e3 0x43c0d9886091e7 0x55247ac15b02b2)) (q (w 0x20d408788f78366 0xc4447a48f99062 0xda435948f591f2 0x218247cc6d90d16) (w 0x21b247dc4f909ee 0x214a47ec4f909e2 0x56c0d9883511ca 0x232e1f588ca91cb))))) (q (q (q (q (w 0x213a47fc3eb00b1 0x181c2e2490189ee 0x24161f485f09207 0x1b02483c3e909c1) (w 0xb3c17449098cfe 0x243631f86c09217 0xc3440e490f89a6 0x12fa488c8dd1032)) (q (w 0x13e44294913878e 0x245e27c8880922b 0x1ac248cc67f0d85 0xfac271491b8d16) (w 0x23aa271c6790afe 0xfac26e48eb8cea 0x247e1bc86c4923b 0x23c2490c4a1001d))) (q (q (w 0x1fec39648f18db2 0x248e0d3815a8e5b 0xbd2492c1a70315 0x1c8409449278cb6) (w 0x24ae08381529253 0x41c496c1a702a5 0x24c61618252925f 0x24ce00a80131215)) (q (w 0xa2614682890609 0x130249ac38b1099 0x69c0c64937878e 0x24ee22286b69273) (w 0x24f6418810f1059 0x20b237bc6f70e4d 0x1c9e46e883d0626 0x24fe337866d107d)))) (q (q (q (w 0x2506424810f10cd 0x10543ae87cf0f49 0xb6c17a49438496 0x115422d890e928b) (w 0x243e1f5800e88b7 0x251e337835f0d65 0x25260d8838b076d 0x1d7e12586fb0ebd)) (q (w 0x248c4a5c90b0e4d 0x18c00a801300b6 0x1264261494d8232 0x239e48588e6929f) (w 0x15342aa89350325 0x54c08388410b2a 0x24bc41e4935837a 0x123425a4935926a))) (q (q (w 0x16c485893492a3 0x2cc04e80150026 0x64a49ac119016e 0x13c449a49538716) (w 0x54009894b129a 0xe141d8493580c6 0x16fa1d8c35f03be 0x19bc359494d8c8a)) (q (w 0x1a3c129495586d6 0x46402d892292af 0x239c08c892e9247 0x54009805b1246) (w 0x23262bf88c8925f 0x4244acc1a702a9 0x256e08c8311107e 0x4644ad893d12b1)))))) (q (q (q (q (q (w 0x18c497805b1266 0x20cc1888840927b 0x256e3fa87229083 0x13dc418831111cd) (w 0x54009892f127a 0x19b4261483180c6 0x10cc20548e78a92 0x1fd43e4492f8812)) (q (w 0x116409485610e46 0x1654246850106f2 0x425a84b90742 0x2cc00b80130006) (w 0x24d405b80b500c2 0x1bec39440b39062 0x2de1338252816b 0x1302391c3eb09c1))) (q (q (w 0x1ca61e385470202 0x2552418c3790741 0x24f62a489358d16 0x131a4aec16501c1) (w 0xf2c4afc2f90cce 0x209a4b0c67503ca 0x20f2059c0610166 0x16fa4b1c843038e)) (q (w 0x16c47249658b4e 0x252c059811900c6 0x252e03180150026 0x259e0df81bd10a5) (w 0x23da4b4c60b0d69 0x16c49988431282 0x248c18880b30232 0x1074242840a91ef)))) (q (q (q (w 0x137402c85630466 0x55407c800f07d6 0x210442188d3037e 0xc4447b89511266) (w 0x4c02d80111246 0x464031809d002e 0x23d418a409d8166 0xe4c08c805b1246)) (q (w 0x2cc031809d1296 0x55446584dc8467 0x24cc41681b30ada 0x20d411989511066) (w 0x5c009805b013a 0x18e059811900c6 0x18c47d895111f9 0x18e05980170026))) (q (q (w 0x1b1204ec56d09b9 0x191c25a40b38d0a 0x1d763ae824a8467 0x210630282110481) (w 0x1442465c54312a9 0x209a0b6c4a302da 0x90a031c06100c6 0x254a251c2c303be)) (q (w 0xee2469c1b90ae6 0x24da47ac1bd06ca 0x21c0aa48f78a8e 0x248e1bc830491f7) (w 0x172a499c10502b9 0x23bc3f5494b8796 0x25ae3158953882a 0x1bba4b6c68b0d99))))) (q (q (q (q (w 0x1c3ac896f8fea 0x172c139861e92e3 0xda412949738b8a 0x25bc3d0435786ae) (w 0x1a824b7c415000e 0xb3c17249758c16 0x25e63fa87a092ef 0x134a4bdc63d0b79)) (q (w 0x14dc288497d8aaa 0x185c2e2497f82d2 0x260e30b85c69303 0xb7616e868f0cd1) (w 0x94a4c2c2cf0609 0x16fa1acc35906da 0xcc41c8436d83a2 0x1be21c8c193031a))) (q (q (w 0x190c2dd46f98df6 0xeec2e246fb8962 0x3fc4a249878962 0x26260e88226928b) (w 0x26124c5c67f0d3d 0x1a4c129498d86f2 0x263e09184d88d27 0x237a4c8c2a70745)) (q (w 0x6ac1dc83b706c2 0x26560d583b29327 0x1bbe37886ef000d 0x1bc617486470965) (w 0x1a8a4cbc0670291 0x1d7c3f949998682 0x2676214869e9337 0x94a4cfc0e30971)))) (q (q (q (w 0x3bc48549a1841e 0x25c64b8824a9347 0x3bc4d2c64105cd 0x26924d3c9990682) (w 0x92a4ccc9990682 0x191418247598eb2 0x12cc31f869e9353 0x26b631e85ba9357)) (q (w 0x94a3d0c7a10829 0xd5412949af869e 0x18fc351435586ce 0x198417c49b18962) (w 0x26d60b485109367 0xbd24dbc6910af2 0x3bc17449b984de 0x37e06f82de9377))) (q (q (w 0x171a16fc2cd05f1 0x190436249bd8c32 0x270628a896e937f 0x1ba637586e9000d) (w 0x522375c55511d9 0x6d41d749c3823e 0x271e0718144938b 0x266a4e4c68b0d9d)) (q (w 0x1b14147862b06ea 0xb3c18449cb8d82 0x135c3238308939b 0x27461e985ca939f) (w 0x5f24e9c0eb0295 0x1fdc39549d582ca 0x20cc2aa883a8e57 0x276616682f693af))))))) (q (q (q (q (q (q (w 0x130a03dc07b0189 0x5a40be49db8a92 0x277e07184b293bb 0x23be20a88ef0f8d) (w 0x24403d49e18ac2 0xcbe197836e80f7 0x572058c29d0161 0xad41d1429d8116)) (q (w 0x26be1ad89ae86df 0x13124f1c56d0b35 0x19142de49e58932 0x17824f4c2e913cf) (w 0xbca4f5c4d70c86 0x9b4358866104ce 0x27be0f588de93db 0x60a4f8c0af0321))) (q (q (w 0x18c412949f38126 0x127c2b184da93eb 0xee413382f093ef 0xd441b0825293f3) (w 0x27f62d385e293f7 0x1eac3c3c7fb0f0d 0xb640f982f293ff 0x18944a1424f849e)) (q (w 0x190c2f24a018c46 0x281624285a29407 0x15b42d04a078a7e 0x282e04089329413) (w 0xa60ad802902ad 0xbc2506c5130981 0x198417a4a0f820e 0x12d428980e30d66)))) (q (q (q (w 0x280c26b4a118962 0x284e0b383349407 0x85250ac16702f9 0x2da14dc29b00aa) (w 0x13c2f840b7852a 0xbec16c80b6809f 0xbca05bc3b905ea 0x17c217dc64f0cca)) (q (w 0x199417b4a178cee 0x1be40034a198c9e 0x286e2b584dc8df3 0x32a50ec5ff1109) (w 0x28c0654a1f8912 0x288e1eb84d29443 0xbda512c3ed0815 0xad440949b99372))) (q (q (w 0x28a60178182944f 0x11c2515c5a70bc9 0xf2c0f944718152 0x28be17b84c5145b) (w 0x28c602680530185 0x1a4a519c53b0985 0xd4c1294a358532 0x18842fa4a3786c6)) (q (w 0x28ee1eb84049473 0xf1420a89790f11 0x94c1c686d092f3 0x2dc1d94a3d8d26) (w 0x195436a40b786be 0x9c40f946d38da6 0x11bc45946d5805e 0x22a601888a89167))))) (q (q (q (q (w 0x37a029c0530161 0x41c45640b18666 0xcce33788f881bf 0x2102271c13709c5) (w 0xc34251484180f2 0x22b633589828947 0x26f247cc6711295 0x6ec03d494b8cd6)) (q (w 0x6ee33889d080f7 0x116a1b4c36913d9 0xa5c451445b8ab6 0x260e3378a109147) (w 0x1a37ac6f5000d 0x1bcc00346ed8dda 0x1bce3aa824a800f 0x92a3aac7570495))) (q (q (w 0x1e7420a424b8eb6 0x1d6e3cf84148eaf 0x10523cec7a30829 0x1e9c20a479f8f4a) (w 0x1e8e3dc8496882b 0x125a3d2c7b7092d 0x1f5c2d444978f6a 0x1ed63ed85a88f4f)) (q (w 0x16a23dbc7d50b51 0x1f4c2d447b98fb2 0x1f4e3fe86888b53 0x1a223eac8010d11) (w 0x1ffc34447d78ff2 0x1c3e3fb870e8d13 0x1f123c8c7f70f21 0x1fdc3f447c58fee)))) (q (q (q (w 0x1bce3fb86f28fb3 0x125a3abc7f70ead 0x1fdc2d444978fee 0x1c1e3fd87068b53) (w 0x1d0a38bc7fb0e2d 0x1fec3b747438ff6 0x1f6e3fd87de8edf 0x1d52376c7fb0dd9)) (q (w 0x1fec3ad47558ff6 0x1ede3fd87b68eb7 0x1c023ebc7fb0fad 0x1fd438c47018fea) (w 0x1d163fa87448e33 0x1e223a7c7f50e9d 0x1fd43ca47898fea 0x1e9e3fa87a68f2b))) (q (q (w 0x1e2a3a3c7ef0e8d 0x1fbc385478b8fde 0x1d9e3f787668e17 0x1eba3cbc7ef0f2d) (w 0x1fbc00347af8fde 0x92e3f7824a800f 0x1c723cec7ef0f39 0x1f3c399471d8f9e)) (q (w 0x1cfe3e7873e8e67 0x1e623c6c7cf0f19 0x1f3c3d847998f9e 0x1f063e787c08f63) (w 0x1bd23e6c7cf0f99 0x1f3c3cf46f58f9e 0x1e8e3e787a28f3f 0x1d2a3c0c7830f01)))))) (q (q (q (q (q (w 0x1e0c39a474b8f06 0x1d4e3c187528e6b 0x1c7a381c7830e05 0x1e0c3bb471f8f06) (w 0x1c363c1870c8eef 0xda23b5c7830ed5 0xc341d843698cde 0x1e0e0e889e88763)) (q (w 0x1f3e353860b0b99 0x130426285130cc6 0x7442e047df8ce2 0x7444a682e48fd3) (w 0x1fd61e6800e8fdf 0x14ec26184c1093a 0x15bc20e47f78cda 0x1aca3fdc5650ff3))) (q (q (w 0x197c3fec61d04ee 0x19b426184c1087a 0x7d23ffc53b1182 0x1814420823f04ce) (w 0xb3c17341f58422 0x79416d82f69003 0x25362fc888a9183 0x3a3fec7fd0d5d)) (q (w 0x9a451a49bd893a 0xedc1d986d10da6 0x9a633c857f0716 0x131a4e8c1d105c9) (w 0x46427049e98776 0x284601982f293db 0x94c127c24f05b2 0xee41d98369052a)))) (q (q (q (w 0x1b540c14a35816e 0x1a7a520c2f1147f 0x25ba521c5bd0c7a 0xc1a522c491091e) (w 0x9cc30e4a4793ce 0x8ce11982e69493 0x1ad4359826d12ad 0x26964d286a292af)) (q (w 0x292e0fe820312e1 0x28d2526c68b0da1 0xd2a51ac35f0cde 0xbd2527c6f30eda) (w 0x94a127c2d9049e 0x332528c2c70582 0x72436a822d00b6 0x46c3774a538432))) (q (q (w 0x89c0e6875c94ab 0x295e1bf830306fa 0x1432059c5510165 0xc0c0a3450d8d0a) (w 0x3540b04a598456 0x187433086b681ab 0x1b54049809505f2 0x29763378a5b8306)) (q (w 0xc2a52fc65f09c1 0x27f2530c1470442 0xe4c18d4a638402 0x299e16c8a1294cb) (w 0x29a61da8a510d1e 0x29ae0a483030455 0x25c2536c11b12dd 0x39c4b84a6f85aa))))) (q (q (q (q (w 0x29640e681d303fe 0x25fa52cc22d0456 0x25fe3468577093e 0x386250813501c1) (w 0x29c607f816505b6 0x93e1d5824f14a1 0x17c08d86f514ad 0x295e535814500ca)) (q (w 0x29ce259813d060d 0x3b4073811f0df1 0x51253ac14b0292 0x1be253bc11b01ce) (w 0x29dc53a806500be 0x29ee16b830694f3 0x16bc3244a7d8236 0x2a0607184b494ff))) (q (q (w 0x12c2541c1610655 0x15442c94a858a2a 0x19e45264a878a2a 0x2a2e32383069513) (w 0x131c52e82791151 0x152408a86b70306 0x1b5417c48a98cde 0x19bc2a481150306)) (q (w 0x2a22454c8a90cc2 0x2a3636d857f0716 0x454547c4e90985 0x126433785491523) (w 0x2a5609b800e9527 0x2a5e32d82db09be 0xbe4529826703e5 0xf342c9854d152e)))) (q (q (q (w 0x86426184c50a26 0xf0a0f9c4e90932 0x99e2dd85bd03a6 0x14a2454c4991151) (w 0x2022529c7570f76 0x9945274a978352 0x2a6e2a486b69533 0x169c54ec2010bc9)) (q (w 0x27b64f68144953f 0x1524550c1150985 0xf8c4574aa38cde 0x2a9e2a28912954b) (w 0x8a2554c6410609 0x7fc1844aab8282 0x3b40ff8a6e955b 0x29f4530830b060e))) (q (q (w 0x24403e80cc94c3 0x2ac636d8a4c955f 0x15fc44788570cf2 0xf5c1f48a9f111e) (w 0x28860398a20953f 0x23fa559c5130965 0x33255ac0730146 0x24403e841d0902)) (q (w 0x2adc2a58a5c956f 0x24c0614ab78222 0xf040124ab98146 0x2aee0e9806501da) (w 0x295254bc1ab152d 0x2af61848a55823e 0xbfc16b80f7028d 0x1c6411481d3157a)))))))) (q (q (q (q (q (q (q (w 0x126427484de957f 0xfa41c5888e9583 0x126427484db153e 0xfa431c4a9f94c6) (w 0x13a41c484db154a 0x222436d896d149a 0x27b21c4c499153e 0x223c26183e901c6)) (q (w 0x23a44448a6309d2 0xe242a685930a26 0x223a1c4c4990cde 0x19e433d888914c6) (w 0x4dc48e43898712 0x27b628e8596923b 0x2a7e379876d068d 0x39c3774ac38646))) (q (q (w 0x12cc3ac81ff01da 0x190431f86830612 0x1a8c18f8a9e958b 0xc12562ca61158a) (w 0x88c10d8759157e 0x190431e86830b7a 0xe04125877c958f 0x1a7a565c31f1593)) (q (w 0x2a42561c6a71586 0x2782566c4990cea 0x2b3e46686a30d02 0x27843ae831f0d85) (w 0x4dc3914ad18f3e 0x170403283c28e47 0xb543244ad3845a 0x2b5e2be84dc95ab)))) (q (q (q (w 0x2b6609b83eb083a 0x1b5a56dc6830d45 0x19d446b4add8cf2 0x1d8c1be875491af) (w 0x298612d82bb14c2 0x2b7e14082850d85 0xef425c813d14c1 0x2b7c15d87630eb6)) (q (w 0x2b860cc819b04b6 0x190431f86bd14e5 0x15445704ae38b1e 0x2b862c78ae30aae) (w 0x2b8e14082850d8d 0x18543f3876b0576 0x96c57084250b16 0x246a570c1990336))) (q (q (w 0x2b844498ae58db6 0x21641b5866f0c16 0x1143744ae18336 0x39c2dc81490452) (w 0x12cc258806701da 0x1d5c3d8848f08f6 0x113430a87dd0fca 0x2b9e2cb8593084a)) (q (w 0x96c5738ae11121 0x64c04988de95c3 0x28c09b88ff1462 0x204c55b800f00e6) (w 0x28c64bf8a7106d6 0x29ce320863f14e5 0x3a518c1951461 0x11cc4098ab71442))))) (q (q (q (q (w 0x25fc518854d0b1e 0x6640ca821914e2 0x28860cd885906d6 0x28c623d8a790f65) (w 0x2a1c53cca790829 0xc0c2d98228956f 0xd3416a832b0c92 0x142c28487730eba)) (q (w 0x47c4f080070dea 0x12b455b839305c2 0xaac0a5814901ce 0xef451880670562) (w 0xbc2518c44d0782 0x1141144ab78636 0xcaa573c05f0292 0x8a41a6875d0606))) (q (q (w 0xad415882ab0292 0x1dcc3d9847b00ce 0x2b9c00386f90dea 0x2adc0e485bd0c8a) (w 0x142425980e301ce 0x28c453c848f0a16 0x864170813b06d6 0x2b8437d83c1077a)) (q (w 0x28842cb8593089a 0x1d8a285c891054e 0x28c615d86150fb6 0x1852570c25b084a) (w 0x1094574c7570fba 0x1941144aeb84b6 0xaec1e1827f15db 0x1f9c3f2876b0f1a)))) (q (q (q (w 0x96c2dc84290c2a 0x66c549884e95df 0xd7c454886695e3 0x22a6448819515e2) (w 0x2b7a578c25b15d1 0x2aa6140827f1552 0x169c579c62b0d81 0x1bcc3b04af58c7a)) (q (w 0x842e04af78576 0x142c10c88a895f3 0x11ec3ab87a89153 0x2bdc1be830495f7) (w 0x170432282570436 0x2bf657d84210b76 0x1704322821b0609 0x2b8457e4aff8b76))) (q (q (w 0x2bda580c3931552 0xfa426d4b0386fa 0x15445804b058cf6 0x96c30a4b01889a) (w 0xe4c1c48866960f 0x99c2d3862706be 0x1e1c3ed87d9160e 0xe2623d87ab0f52)) (q (w 0x95c14087670575 0x15842e08aff0f96 0xe242088421084a 0xe265808393089a) (w 0x2c061e186f90f1d 0x74c4b74b098042 0x47c5748b090b82 0x21aa585c551019e)))))) (q (q (q (q (q (w 0x19bc3058ae51526 0x1c5407b4b0d86be 0x17040e98b0f8dd2 0x47c5858b0d1612) (w 0x11dc0a58149019e 0xb841c480670562 0xe262cb8593089a 0x2bfa586cac110cd)) (q (w 0x86c56f89231606 0x1704322863d04ae 0x2bec21084250b76 0x52c58581489607) (w 0x2c2e03382b108ee 0x2c0e22685511606 0x2c460a482210611 0x1704589c0210295))) (q (q (w 0x47c37681d300ca 0x99c3228b110236 0x1eac3c387db160e 0x1f1c2b04b1588f6) (w 0x46c08f8b178dda 0x170432281d31622 0x104421084250b76 0x2b0258cc44d162a)) (q (w 0x217408c8b1b8cf2 0x19c15a8149109e 0x142c1c48b031632 0x22a42c9854d0b2e) (w 0x2c0e0e482de8713 0x15442268b0b15f9 0x154457583931552 0x18ac3614afd889a)))) (q (q (q (w 0x2bfc2108b149617 0x2bf442d82b506f2 0x2bae226855115d6 0x88457ec6450bc9) (w 0xfa40a48b11111a 0x2b0426d811907ae 0x225433c849909d2 0x15341c4886915d6)) (q (w 0x142c45485970b26 0xaec3b584148713 0x1a7c56f82590c1a 0x19fc46685510aae) (w 0xa0413f830a8a17 0xaea454cac50ed7 0x1bb4114876304fe 0x47c25c83c10b72))) (q (q (w 0x22a40a0813d0236 0xa0456148a984b6 0x1a9c34f825914e6 0x6640cd82e11152) (w 0x29ce19086489153 0x4f408f80250ddd 0x2342d785b10282 0xc843838649060e)) (q (w 0x2bdc53e87630eca 0x9612d8acb0576 0x47c00381d30451 0x29f418587730282) (w 0x924140827f068e 0x2b3c3408507004a 0x23612d860d13c2 0x86c383c2810609))))) (q (q (q (q (w 0x290c12c8641158e 0x125a562c6a70d3e 0x1a8c0128acb14fa 0xaec57b87610d06) (w 0x1dc2012c60d04b6 0x1a8c0e983470dde 0x50408f86410452 0x9fc53e830b060a)) (q (w 0x94563c2490502 0x2b1412d808d0826 0x66c0cc88a90a16 0x113453c408d85c2) (w 0x1a7c30685510b2e 0xcec4a14ac58cfe 0x2bae12c867f15be 0xb5431585a70c91))) (q (q (w 0x1e7c3f8894315a2 0x524067879d0f4a 0x2bac28580670296 0x2b7c12c860d158a) (w 0x19fc46685510d3e 0x11ea285c597089a 0x1a0c3d8869f0c1a 0x1e9615d8af70ed2)) (q (w 0x9643534ac5889a 0x11ea575c60f15a3 0x2b3c1a387730f5e 0x2c762cb844d1633) (w 0x2c7e30683bd0df5 0x2bac56282491639 0x11ea562cb1f0b2e 0xcec58ec75d0f62)))) (q (q (q (w 0x2b6a590c44d159e 0x2c842cb4b238676 0x2c7c5758ac50552 0x8a41808648958b) (w 0x123c25885b90b5e 0x5244f08ac30d02 0x2b1403382b50556 0x165c2268aeb163e)) (q (w 0x113457587a4958b 0xb8458c47a58b2e 0x1a7a58cc597089a 0x2c863068421135a) (w 0x2bac3d282491631 0x1e9604685971642 0x165c590844d1639 0x27fc23d4b199646))) (q (q (w 0x1e941548b1893ff 0x2b023d2c08d15d6 0x219c58d888f0cf6 0x192428389e09633) (w 0x1a8c1908b190b4e 0x2c6e08c854d0d06 0x1bcc3b68347159d 0xaac0a482e11636)) (q (w 0x2c843d28067056a 0x165c226850b158a 0xe2457582e1011a 0x2b8c18f8af6811b) (w 0x2ada285c8cd1136 0x104c01247a58392 0x2b0c3b487b108f6 0x2b1a012caeb0576))))))) (q (q (q (q (q (q (w 0x6640cd802515d6 0x66428588a91642 0x2342c9858f0336 0x96170838915d6) (w 0x27f2046c0470bc9 0x2c421c4c28504fe 0x1d8c16a86ed023e 0x52a285c2bb15ee)) (q (w 0x16f2454c06501da 0xef45224ac58b4e 0x1782563c4b30972 0x2bfa571c45108ae) (w 0x2c1c1334aeb960e 0x74c37c878f0fce 0x16f457785be9637 0xc1408f86451636))) (q (q (w 0xa0413f8a7d0616 0x2c243f38aea95df 0x88c0e9814b0df2 0x1945894aeb94fa) (w 0x52406786f89627 0x2c6e11181d30296 0x2f2046c0450119 0x2a4c44a4b1d811e)) (q (w 0xd741da88670716 0x95c1c08a469527 0x1d9415d824704b6 0x213a523c76b0ef6) (w 0x2a4c42d885d127a 0x2b842de4a93832a 0x2c443b582230c8a 0x2c1c2de4b258292)))) (q (q (q (w 0x2ca621083c2964f 0xc12595c425160d 0xca41c04b2d86e2 0x2cc62d385ba965f) (w 0x2bb257cc1d315f1 0x1f743f386e91636 0x104c208847a95db 0x109c21685c09667)) (q (w 0x2cde0738528966b 0x1e843ce86ef0f7e 0x140406984969673 0x96c51844ab8956) (w 0x28c624c8a8e8a03 0x1bb259dc36b156d 0x2cfe08f8b3d8236 0x74c15d81490ec6))) (q (q (w 0x2c425a0c2570446 0x17043228b1314da 0x2b9c59a8af10b7a 0x2f4217808e94db) (w 0x1ba438887050142 0x52408f811b0dda 0x95c11181d31682 0x161c27f855714da)) (q (w 0x29842dd4b438b12 0xc2455f8645095e 0x86c11181470616 0x2cfc12b82bb0eca) (w 0x95c0e982bb0ec6 0x1fac3c383c294c3 0x1e2c1e14b458c56 0x104c5a3c5290f7e))))) (q (q (q (q (w 0x51c57c84af168a 0x8a25a2c3090442 0x2d140a08b498606 0x191431e86c50d82) (w 0x140456285bd0b82 0x2aa40cc8a61166a 0x1fb4227862a94c3 0x18f458986ef0d82)) (q (w 0x16f42e08ae70236 0x2b845a08b25158a 0x12bc2dd4ae19552 0x2cac57a826784ce) (w 0x2c6c576878f0fe6 0x2ca57ac4230436 0x2bd41148a6d0606 0x5240a5811f0236))) (q (q (w 0x1654570806708ea 0xb845548b4314c2 0x19843594a61804a 0x19bc1af8ae185f2) (w 0x2c6e2168af095eb 0x1d6c1ba87eb1615 0x16f4562863d1286 0xc6c4ec4b25966a)) (q (w 0x86c0a5892301c6 0x2c6c59281c90446 0x86409d84ff0aae 0xaa40cd8393004a) (w 0x27663378a61055e 0x2cae583875f0fcd 0x1b025a0c51501ed 0x250c22782670c7a)))) (q (q (q (w 0x1d7c38d878f1682 0xe7c1ba8b2b0496 0x38c0678ab7066e 0x88c0e981490296) (w 0x864170813b0392 0x108c15782a90726 0x2ca5a1c19b0b2a 0x2d165958b1b06ea)) (q (w 0x16f4562863d1395 0x2cac2de49cb968a 0x1b1c36083750c7a 0x2d0c21189cb089e) (w 0x944ec89cb8b2a 0x298415782a90336 0x18ac2d3826693b3 0x1e241ba86870d86))) (q (q (w 0x1d6c3d089430fd6 0x21a433a8a309687 0x52c0718b430a36 0x155c58d8b250446) (w 0xaa40cd851309fe 0x1a1c3624b43855e 0x272a5a5c375168b 0x66c01289d91686)) (q (w 0x272e53082af0552 0x1f9c22c870d1639 0x10b45838af10a02 0x1b6c42c470d89fe) (w 0x23a530c89313b3 0x142c37780bd0e12 0x5240a580cf023e 0x116411181d304ae)))))) (q (q (q (q (q (w 0x162427f858713c2 0x1c543e28560963b 0x13fc207851b01ee 0x52c58e8b43819e) (w 0x74c2c482230292 0x19142dd4b1d85c2 0x2c1c5758305095e 0x33c10d811f15da)) (q (w 0xa0411181490296 0x5240a58b43163a 0x1624170822303a6 0x2c7627f89e095d7) (w 0x1c3428080190179 0x2c262578b088e1b 0x2c242e0825b0e19 0x52c0678b1d08b2))) (q (q (w 0x2242386cb350292 0x2cf43b14b4394c2 0xe041824b4d8576 0x91c08d86ef0ef6) (w 0x16f43228b11169a 0x19403382210a02 0x162457385870e1a 0x2c9a386caeb166a)) (q (w 0xc1453e864515da 0x2cd4386828104fe 0x1c362c48aeb15ce 0x140c16a8abf0655) (w 0x1d6c1a685150a0a 0xaec3b187650ede 0x95c0cc82e115ee 0x2bba55fc21b0446)))) (q (q (q (w 0x1dac53e811f1382 0x74c0cc8abf0502 0x1d8c59f83089383 0x2afe57b82bb05aa) (w 0x27041f0c3e108b9 0x1e6c1c48283050a 0x47c1408a7d0df2 0x95c10d8abf0ed6)) (q (w 0x11760e9858d0332 0x1174213842d15fd 0x86c0e98abf0502 0xf0a22ec19904ae) (w 0x1e240a38af9095e 0x27061848a470442 0x1e843c785150785 0x2242575c6ef0df2))) (q (q (w 0x2aec4498a9313b2 0x46c08f8aeb003a 0x2cd40cc82a71382 0x2c6c2de86450b82) (w 0xa9c5a18a930a2a 0xc241108146803b 0x27c31483e09383 0x1c4c3f6879b013f)) (q (w 0x46c08f86ef0df2 0xf0425786451382 0x14042e085bd158a 0x2aac3b54501966a) (w 0x2a4c00e850104fe 0xa9c0cc858d08ba 0x272c5a180250e1a 0x1176566884e803b))))) (q (q (q (q (w 0x16ea280c35d05e1 0x146c5874629885a 0x1c38d8b41082a 0x52c08d811f0df2) (w 0x19bc570470d8292 0x216457a88909383 0x724111814b01c6 0x21a2549cb430a26)) (q (w 0x12bc5a34aab8cea 0xb5c58485be9577 0x2b9c58881450c8a 0x1ddc1a64acd966a) (w 0x2c1c59587e70656 0x2be4282850304b6 0x52c59a870d14da 0x8a4180830304fe))) (q (q (w 0x12bc5804505959a 0x1bbc3f08b070b82 0x2b3408d8b3515ce 0x1f8c294470d8296) (w 0x1c344548af9160e 0xb840a585050826 0x91c2854505966a 0x191418282810702)) (q (w 0x2bb43be8b070b7a 0x1940338221000e 0x2cd4566811b0a0a 0x272c00e8a9315ce) (w 0xfa42f5401d804a 0x142e2d3808c8a0b 0x1d6a386c36b1381 0x11ec3d587171682)))) (q (q (q (w 0x1df659a8b1c8e2f 0x1f6c1e18b070b81 0x11ec07387ab0f0e 0x2cd43be85950e2e) (w 0x1c5e0a48065028a 0x1f9457687c1166d 0x104c55d85c1160e 0x51403282210e2e)) (q (w 0x1c5e59a8ae70292 0xe7c3bec3730eb1 0x38c37782f1066e 0x5240a5811b023e) (w 0xaa40e4822303a6 0x12bc0a547db855e 0xdcc18282211602 0x17042de86450eba))) (q (q (w 0x1be437a87e7160e 0x1f8e59a82af0552 0x104c27f8b150b29 0x2c1c3f287c10a52) (w 0x1f8c4548b130b82 0x2b9c59a87170236 0xb8409d831b0fb6 0xe4c4e580250432)) (q (w 0x7600e82b50336 0x125c25580d7028d 0xc7c35085b10c92 0x226c3b08af7064a) (w 0x14740cc85890576 0x95c33f8adf0a2e 0x161c23a8af28957 0x1d9c04782bb017a))))))))) (q (q (q (q (q (q (q (q (w 0x1c5438d87d90e16 0x2c3c07b80430a16 0x12ac0a4814b019e 0x147412b822303a6) (w 0x10e33f8adf0a3e 0xaec1e1860f0b81 0x1b02255c7610f0a 0x161e2ab8595089e)) (q (w 0x1c2e30782590d41 0x162457b837d1135 0x1c5e33f8adf0332 0x52410083031615) (w 0x1fac15d80670452 0x161c3ab875b0ec2 0x147c17080430e2e 0x19fc3858adf0a2e))) (q (q (w 0x33c08f8b0e8087 0x74c38bc1490296 0xdd41cf47db8446 0x2c944a1869d0fc7) (w 0x10c0cd85870fb6 0x145c28f851d05c2 0x10e33f870b15be 0x10523edc4991521)) (q (w 0x47c37c879b07c2 0xa0c3b5838914fa 0x162455f8281050a 0x145c28f81990b1a) (w 0xa0e0e9821b04ae 0xf8634b85b10c91 0xf842d8c9ad0d41 0xb841418716935b)))) (q (q (q (w 0xa0e0e982230a3a 0xe7c2d8832507c1 0x147c1e186f30676 0x1c6c24b878b0a3a) (w 0x52c06780f70e2a 0xa0c0cd82a90292 0xb8412b822303a6 0x2c3a07bc51d0a2e)) (q (w 0xdc0074283819e 0x19141b98304864b 0x52c2df875d0442 0xaa41418b010dea) (w 0xe7a1e1c11b055e 0x8a42e083030d3a 0x2b341e180651626 0x147c170819b15ce))) (q (q (w 0x9400e80f70a3a 0x191438384aa8787 0x1ba40a585bf0442 0x125e08d82831602) (w 0xcac3b1872d02c1 0x96c34e8af70576 0x9fc18083030c7a 0x2c4c11485bf0b82)) (q (w 0x125e08d849700ca 0x804449857f1631 0x125c03384ab8452 0xb845738acd0232) (w 0x125e28e85170a3e 0x1c2e307897b0e15 0x12ae08c81410955 0x1f640ff8201013d))))) (q (q (q (q (w 0x1d84184875b0e1e 0xaec3ca82d50ec6 0x12ac3b58a4715ee 0x6642c685890e16) (w 0x10c07b83c3092e 0x7428e851f0a2e 0x17c4e1401d804a 0x10e00f8228804b)) (q (w 0x27e07380d70965 0x221207bc25b15a1 0x45455b401d803a 0x19d443343c390d6) (w 0x74c032822c892f 0x13fc59985948957 0x108c2b085948b1b 0x1f042c68529081e))) (q (q (w 0x1dcc3ba87c50f5e 0x241a385c34b0eda 0xc22387c49909d2 0xb5c08d8717843a) (w 0x1d743c286f515a6 0x1a741a184ab0de6 0x163455d47d98a3e 0xc0c3c381450f56)) (q (w 0x89c2e08b3515a6 0x1c2c25581cd04ca 0xddc1bc80670fb2 0xc7c170802514d6) (w 0x5122c6c3a30742 0x89c2e08303095e 0x1dcc1a581cd04ca 0x147453b8025000e)))) (q (q (q (w 0xe8418f84ab0b1a 0x163600e82e10746 0x5240a580450505 0x19bc55542838456) (w 0x38c51888668e17 0x112420e4787828a 0x5a404a87a10fb3 0x28c40be81831016)) (q (w 0x219a405c1ab06ba 0x46c377880b022a 0x117403380250f0e 0x144c17084ab0506) (w 0x117628f8517092e 0x1c2c3c3c7db10cd 0x1634289801d08ba 0x2d0c49a885c88bb))) (q (q (w 0x38c3d2470b90b6 0x295a3d2c14b045a 0x113c30586c704ce 0x19f431e85950d6e) (w 0x1e843c285870aae 0x1bbc374836b0e16 0x94289885b0cde 0x204c0e08a5c84cf)) (q (w 0x165422786c68383 0x224c53c8a570aae 0x19c10c81c101c6 0x1c2e1ae889111d2) (w 0x1c2e385866f1121 0x16ec31e832b0eb1 0xc040b0834d0c2a 0x8ac25781cd03f2)))))) (q (q (q (q (q (w 0x29ac0a4814b045a 0x1cc43b987e10e16 0x29dc13380070dde 0x146c28a80251152) (w 0xb842c6845d0a3a 0x1e1a133c513003a 0x125e289845d892e 0x21622c6ca3f156d)) (q (w 0xdfc4b8470b8336 0xc2c0e682d505ae 0x23fc0fb82270612 0x224c00781370146) (w 0x16c02f81411026 0x70407f81110956 0x3a3c3c21906ba 0x7dc08c8813156a))) (q (q (w 0x3fc3c3822b028e 0x8640e080e30222 0xd7444888e906ba 0x706448866f0332) (w 0x99c24b851d0e16 0x1e92133c01d0a26 0x170224bc2190276 0x1bbc3d647878392)) (q (w 0x19c563847b01ce 0xcdc56747a580be 0x109437d47db892e 0x22a43d246fb8842) (w 0x165c2c986fb089a 0x11ec05080ba8f4b 0x1c4c3d681f9011e 0x73402286ef0e12)))) (q (q (q (w 0x524116822b013e 0x1bec22687a51152 0x99c00e85970b26 0x1b1205dc45d013f) (w 0xc7c18347a58aae 0x9943b883470f5b 0x124434f86a30dde 0x50425986470c7e)) (q (w 0x66c170805f0286 0xc7c52c41418956 0x26c4323813d060e 0x2b0c2dc84b10972) (w 0x8b40e6822b03f2 0x66c17081418282 0x2ec22e870b0382 0x2c3205dc267003a))) (q (q (w 0x38c55b41c18cf2 0xf0c0e08119028a 0xdec14382270392 0x2c8c19b83430eaa) (w 0x86409d83a30742 0x7ca0e0c5930a9a 0x2b3c0d48115066e 0x70442788090cea)) (q (w 0x11ec3d58473003a 0x165c2c9844d1642 0x1f6a0e0c06704ce 0x165c5908593089a) (w 0x706133801d0382 0x7ce594842113fd 0x89c2e082871531 0xdec52743c3863e))))) (q (q (q (q (w 0x1f143d78b330ac2 0x7341a5876d0ee6 0x7cc18f844d0786 0xe8419b849700ce) (w 0x113425582e10746 0x2a521e1c5970b26 0xf8c26e845d826a 0x14cc274841d11ae)) (q (w 0x213c42d84990a8a 0x742c9854d0786 0x7060e082670176 0x233435186810ac1) (w 0x1bb418f8a7c8787 0x12ac521860f068e 0x2cf418544978ede 0x73410e8347063e))) (q (q (w 0xe4c25582e1092e 0x1f141e1876f00be 0x19c23d87ab0f52 0x165c5908593089a) (w 0xa0e17082828787 0x22421e1c4ab0786 0xc1c1b888931512 0x15440a28b4301a2)) (q (w 0x1534376875b167a 0x125e226847b0f56 0x4fc08d8a57162d 0x191410e8309060a) (w 0x104421285bb0b82 0x19c0f9805f092e 0x7ce1c984ab089a 0xa0a24bc6870d85)))) (q (q (q (w 0x164c1e181f30956 0x99c00e81c10b2e 0x7ce16682f48383 0x1c2c04fc09f0381) (w 0x235c56c800e8383 0x14d42a38a7109d2 0x50443342838932 0x29a20a0c19b05c2)) (q (w 0x204c1278a510706 0x504448866f1442 0x6640ca82190506 0x2ec04f81c106ba) (w 0x227a00ec01d04ce 0x18aa04fc421084a 0x7444240bb8fe6 0x5061a18970803b))) (q (q (w 0x720e0c51d0b25 0x1a04351401d943a 0x99e19d87e2849f 0xa0e15482af0eb9) (w 0xe821e1c1151675 0x74439454586f6 0x158632e86d6803b 0xb6c08189b9145d)) (q (w 0x12c2385c8d70cea 0x190448f476f891e 0x114c2f247ab860e 0x8042d385fb14c6) (w 0x1f1612d85bc8f5f 0x1f6e27484991609 0x1e7a3f1c44d0b25 0x1e82405c5570aa2))))))) (q (q (q (q (q (q (w 0x2a122a8c5570aa2 0x188436348ff891e 0x15dc2be841c926b 0x26e623b859692f7) (w 0x270e08c83d709c9 0xe8a4e5c3e30839 0xfa426e49ff8686 0xf8c2be84da9443)) (q (w 0x24bc1ea8408945f 0x1eae1bc87aa9463 0x17c42f5829f0429 0x102c0168402842b) (w 0x291e15a8858947f 0xbd252bc3370d4d 0xa8c31c4a119422 0x2966544896d0547))) (q (q (w 0x297626e81190615 0x18ea535c2db05f1 0x1dac1d04a6d88c6 0x29e61c483a094ef) (w 0x8f2542c5070c91 0x2b8c2ca4a898392 0x2a4e02483dc9523 0x184c1e2878d0fc9)) (q (w 0x12cc1328021152b 0x18341de889e9533 0x1f8e3f185969557 0x2ad61bb82070609) (w 0x295455dc2090611 0x2afe3ae87590dea 0x2a44227844b0bc1 0x28c048800e9523)))) (q (q (q (w 0xbda561c0cb019a 0xacc1d14acd8392 0x2b462ba84da959f 0x12e2569c26103b1) (w 0x1a8256cc3c101da 0xd7c17a4ae18682 0x2b9e1bc839e95c7 0x1682575c10705e9)) (q (w 0x2bbe2b88aed88fe 0x3ec579c077001d 0x57257ac15702b6 0x27e257fc0810216) (w 0x27e636e838506b6 0x246a05bc66f016d 0x12943344b0184e6 0x2c162a684d2894b))) (q (q (w 0x13a584c53b0981 0x1b6c4e4404d809a 0x2c2e08c889c809f 0x56a586c2db001d) (w 0x4ac0074b11825e 0x2c562a6891c9627 0x27f2165c2990595 0x12c0ae4b17840e)) (q (w 0xf345164b1982ae 0x2c7650c85ca945b 0x2c8637487850789 0x131a592c0e3118d) (w 0x4140074b278936 0x3fc0074b2981f2 0x28b651684c0966f 0x23a2063c04b018d))))) (q (q (q (q (w 0x135259ec3650a92 0x3bc2594b3f8246 0x2d1e24c84be9683 0xecc369829913f5) (w 0x2d364c981ab0716 0x2d3e27983cb097d 0x2cda516c4f31459 0x3dc1d14b378222)) (q (w 0x81c5374b518686 0x29be185830714fa 0x141e27f85070965 0x5125a9c12309ad) (w 0xb3c3244b558336 0x1b4c152819296af 0x23ae27a88ea96b3 0x2d6e08983cd0981))) (q (q (w 0x1f4a5aec3650d65 0xf942f547d38496 0xbc25afc6770c5e 0x2b525b0c31103ca) (w 0x19cc4604b638646 0x2d9633d84e09183 0x131633883cb0989 0x1ad23efc3cb0fbd)) (q (w 0x6c40ae4b6786ca 0x2dae045815896d3 0x2db6189808b16d1 0x2d72483c67b120d) (w 0xbc25b7c6db0cd6 0x131a5b8c1e5061a 0x19b454d4b738b86 0x1a2c1b186b09537)))) (q (q (q (w 0x232a5bac6190cd6 0xf2c2e44b778d16 0x28ce3368a3296f3 0x5525bdc6070b95) (w 0x2df60828183004e 0x54a5bfc1af11f5 0xe82042c1af010a 0x19fc48f41af856a)) (q (w 0x136c02b84de9703 0x2e1621e861c9707 0x13925c3c3411155 0x6b42ce4b89826e) (w 0x1b3415186d09717 0x2e362aa8b808547 0x13a4553c66d154d 0x7dc1854b8f8932))) (q (q (w 0x2e4e35d86e49723 0x276e336810913b5 0x2e560aa83ad02b1 0x5525cbc8df075d) (w 0xc3c05b4b9980ee 0x2e7627c859c9737 0xfb42d58211142d 0x1b7c0e3859c973f)) (q (w 0x15b4276891c9743 0x2e96242859a9747 0x5f25d3c35d16e1 0xbda5d4c1c306ba) (w 0x52a5d5c67303ca 0xf2c2604bad80ce 0x168a5d8c10f175f 0x12742614bb38366)))))) (q (q (q (q (q (w 0x2ede13c861e976b 0x172a5dcc49d0989 0x15c42cd4bbb8b56 0x2efe1bc839c977b) (w 0x1aba59ec66d1679 0x10cc21b84bf0cbe 0xde41834bc18cda 0xb925e2c2cf1787)) (q (w 0x12844834bc78682 0x2f2e08381569793 0x5f25e6c1c90b91 0x2ec25e7c1bd020e) (w 0x14742584bb189ee 0x2f4e1f685ea97a3 0x253e08784eb129d 0x137a5a3c3cb168d))) (q (q (w 0x15dc26f4bd5893e 0x3f45dc4bd7893e 0x2f6e03b815a97b3 0x2f7629d86d91189) (w 0x2f7e0ab840102a5 0x19cc0f280fb05ed 0x2f8e045815a97c3 0xe7a5f2c27103e1)) (q (w 0x3bc45b4be78682 0x2fae45f830897d3 0x2482533c38d14cd 0x19ec26e84df07e2) (w 0xdcc06789709243 0x2fb61828ab50612 0xbca5f7c2990c75 0x24c25f8c1e505b2)))) (q (q (q (w 0x123426b4931857a 0x2fd633b85ea97e7 0x2fde21684ff0829 0x250a387c67b0e1d) (w 0x7c25fcc37d06fe 0x12042384037806e 0x1b740dc826888e3 0x3a407886f897f7)) (q (w 0x2ffe28e89b097fb 0x11fc600c4850839 0x48c45f83069807 0xcb61968252917f) (w 0x301635986af04ee 0x301e077854910cd 0x1a8400f86f917ed 0x302617286a305ce))) (q (q (w 0x302e2a385350839 0x9e01780270471 0x2b425a3c671168d 0x2562568c679093e) (w 0xd143514959825e 0x22c27b815c981b 0x21e0438152981f 0x24c2608c4af1001)) (q (w 0x19740d583b51426 0x14e44894c138cca 0x49c55681da982b 0x1d743ac86f50e8a) (w 0x306628487d4982f 0x1924173889d17fa 0x1a9a60dc48d0bba 0x1d742908c1d84c2))))) (q (q (q (q (w 0x3a45fe86f5082a 0x306c17382e501e2 0x1774324850908a2 0x306e44e848d17e6) (w 0x306c19f83410fa5 0x12342ee86490a12 0x18e23e9c89d17e6 0xb92152c2a508de)) (q (w 0x135a31cc345183a 0x306e09383090092 0x135260ec44b07bd 0x308636b8c1f8a9a) (w 0x2da486c90d09a9 0x14ec4a74c23820e 0x1874358494f8cde 0x7ac4a546b18a7e))) (q (q (w 0x309e0d883b2984b 0x30a624c84e90989 0x30ae30583370d6d 0x22d2282c5ab0a09) (w 0xd6c1c248b58532 0x19fc2aa86c0985b 0x30c628e88c6985f 0x24b2619c6130d41)) (q (w 0x19dc3684c358116 0x1c2e24e870a986f 0x2fc25cbc1b1172d 0x30e61868673069e) (w 0x131a61dc313181d 0x17c261ec6710796 0x171261fc21107da 0xcdc4b44c41886e)))) (q (q (q (w 0x310e13c861c92d3 0x60c3358c45888a 0xa72623c6b30d6a 0x22c0a9429d89f2) (w 0x312e3c983de9893 0x1aca626c19f0b29 0x197c2634c4f8a92 0x309e1898c2698a3)) (q (w 0x1672627c68b189d 0x31560d98c538ae6 0x276a62bc08b02a9 0x168a62cc65f09ee) (w 0x1a143244c5b88c2 0x14a6211852898bb 0x161c225863f12f9 0x3186239859498bf))) (q (q (w 0x1022631c19b0745 0x14744d24c6587ae 0x28ae2fc8a2a98cf 0x23525e4c12d1791) (w 0x19b45474c698932 0x31ae2a48a8f8932 0x2eda636c0e31215 0x1b6c5ba4bb7888a)) (q (w 0x2d1e2748b4696eb 0x2f225ecc4f717b1 0x17e42854bc989e2 0x2d3e3388b4e8a17) (w 0x2f3a5e0c4351781 0x19cc5f84bcf86ba 0x2f861888be097e3 0x2b123fbc4f30fed)))))))) (q (q (q (q (q (q (q (w 0x14845554c6f8bf2 0xec636d83b09557 0x29620fac00903e9 0x6a45614a598cf2) (w 0x29a60d58a689587 0x17be2f786570be5 0x298a2f9c2db17c1 0x1e40fa4a638bf6)) (q (w 0x2c7e2908b1e83eb 0x27a37dc4230df5 0xd94534409f8a42 0x102401a8a3094d3) (w 0x28c60e8890a806b 0x2f8628a851b0829 0x2dca638c5a706d9 0x1acc35a89c10cbe))) (q (q (w 0x2dce08a836b0a92 0x197c1398b85098d 0xdac4aa89c10d6a 0x31ce3368549022a) (w 0x60a63ac5f918e1 0x31de35a8c45988a 0xc7c067808d12e1 0x89c17482e50502)) (q (w 0x80416789850612 0x89c12c82e498f3 0x31e610082cf18f2 0xba21c4c389044d) (w 0x8a41678c790026 0x31e62d382010bf6 0x1fb43164c7b83a2 0x31fe3da864898fb)))) (q (q (q (w 0x25b20ebc1d705d1 0x804184496d8db2 0x320e3d887e49903 0x135a642c43d0d69) (w 0xc12643c495023a 0x178a644c31f0642 0x26a614282811352 0x30da645c123028d)) (q (w 0x2d9a61bc68b0db6 0xc445754c8d8db6 0x323e08e84d495d7 0x32463ad87c70abd) (w 0x324e20a85190961 0xc2264ac6f91642 0x12c264bc12505ae 0x50264cc521133a))) (q (q (w 0x12cc25886a30042 0x1ba438a80f28283 0x32761888c489937 0x55a64fc25703b9) (w 0x2faa650c12d01f6 0x78c2804ca38246 0x17ba280c30f021e 0x18c436b4ca58c62)) (q (w 0x3c0d88b18994f 0x43c33a82f505b6 0xd7427b8501061e 0x19dc4fa85f48a03) (w 0x316e62d859c93eb 0x48c09281271935 0x32ae1a186a29953 0x27c2656c197159d))))) (q (q (q (q (w 0x9d419649f1871e 0x24e40bd817d0542 0x1140944275831e 0x2482150c307060a) (w 0x2e005856d026a 0xcb633d83e913ed 0x27de34285590d81 0xf7a657c8bb0d85)) (q (w 0x2acc2cd4cb18f36 0x15642ad89429567 0x1ae616886b89967 0x32d63278663098d) (w 0x32de2ca84230b25 0x222a65cc101001d 0x1d441054cbb8c46 0x1e743df4cbd8dea))) (q (q (w 0x18042824cbf8a52 0x2bec15989428a0b 0x33065fe84148567 0x1d22661c6e90df9) (w 0x1b1a662c1db0dea 0x14dc20e4cc78ab6 0xdcc1414cc98a96 0x1072665c39f0746)) (q (w 0x19142f1450f8a1e 0x333e1008309199b 0x2612668c5810839 0x60a669c20706fe) (w 0x32120c2c181030a 0x18142f6443b8876 0x60a642c6650cb6 0x17ba66ac27904ee)))) (q (q (q (w 0x1eec2914cd79342 0x7c66245238eae 0x2bfa66cc2e505ce 0xa2c4c24cdb861e) (w 0x14645fc89431232 0x33761a2833d0a42 0x23ea66fc1d505c9 0x33c64d48fb89e2)) (q (w 0x154c2a787a099c3 0x3396142862a99c7 0x434673c4f70981 0x48c1834ce9879a) (w 0x14742594ceb859e 0x1e843ca83de99db 0x33c6100830499df 0x33c2679c2010455))) (q (q (w 0x4644614cf1859e 0x33de07c815699eb 0x36e0ad80db02b9 0x25e267cc12712dd) (w 0x8046514cfb8042 0x33fe19e880099fb 0x34060a280e31879 0x17ba681c0e31001)) (q (w 0x12545874d0587ae 0x342637c8cb09a0f 0x2d4a685c1231399 0x48c686c3090c8e) (w 0x171c01b85c49a1f 0x344624a8648806f 0x1922689c7a70c91 0x4140a94d158d7a)))))) (q (q (q (q (q (w 0x346609284d49a2f 0x12c2027c677009d 0x48c3d54d1b948a 0x3e400747ab8aaa) (w 0x347e4df83049a3b 0x2a2e0918a8b16a5 0x24aa66fc33f19bd 0x144c258492b8116)) (q (w 0x348e07881d69a43 0x28ac692c4d10615 0x24ae188892a9a4f 0x34a612e82650b79) (w 0x34ae19c833f0ebd 0x78c11f4d2d97c2 0x2bf44914d2f80fe 0x1bb44944afd8402))) (q (q (w 0x330c034492985ae 0xf6c0938a029987 0x34c60cd83a09407 0x34ce34085190d3d) (w 0x33f61008d2719f9 0x347a69ac13109b9 0x349468f4d378a9a 0x3496100837915fa)) (q (w 0x269a69cc99b0c59 0x19fc3504d3b8a3a 0x34fe28b8a009a7b 0x24826a0c5550b1d) (w 0xa60d981310052 0x350e07580e5157d 0x263a6a2ca550eb1 0x2b4c2dd498f8aaa)))) (q (q (q (w 0x14745a04ad38b7e 0x352616a83049a8f 0x352e2ab86230d81 0x14f42b684e70b35) (w 0x353628c876e89cf 0x8b26a7c5df0451 0x16fa6a8c1cd055e 0x28aa6a9c1d30782)) (q (w 0x125a515c20307b6 0x13b44f14d5586ea 0x141633d850493c7 0x179a6abc2d70c91) (w 0x39c5904d598402 0x12242cd4d5b8962 0x1d640ff86ee9abb 0x35862a48b469abf))) (q (q (w 0x22726b1c37d092d 0x13fc34f4d658246 0x48437c46818d02 0xeec4a84d67823a) (w 0x2f9e0cd8be69ad3 0x35ae3ce87bf0a4d 0x35aa6b6c4f30b35 0xfc6864d6f884e)) (q (w 0x167a686c1230082 0xc9c0b14d718912 0x29f416b80d9064f 0x35ce20a87350df2) (w 0x35d610587550e99 0xdd61bd83750eb9 0x8ac09380150ddd 0x32626bbcc97044e))))) (q (q (q (q (w 0x13e40ab4d79891a 0x1b7c2a18b669af7 0x35f629e84c096cf 0x25226bfc3110539) (w 0x95c1724d818dba 0x4640de892a9b07 0x1bcc3b683489b0b 0x36261008c969b0f)) (q (w 0x250a68bc07f1a2d 0x147c4dc4d8b8a9e 0x363609386ee9373 0x178a6c7c2091405) (w 0xb926c8c287051e 0xe746c9c9850436 0x1c3924d95859e 0x11cc20247258542))) (q (q (w 0x6be0ce81ae9b2f 0x1bba6ccc4f118ad 0x6c46074d9b81e2 0x17c0908146981f) (w 0x367e024822a9b3b 0x33826d0c3df0082 0x22742698da3808e 0x33c5f94da5891a)) (q (w 0x1c7c3ca80f31b42 0x8b26d3c4150f42 0x157a0e9c01303a6 0x49c37c4da98f96) (w 0x36b636c8a4c9b57 0x135a6d7cb210961 0x36c66b386f907b6 0x10541e284ff0edd)))) (q (q (q (w 0xf45f94db38f1e 0x80e10183db0456 0x18a61de86290961 0x324e3c783c51925) (w 0x134c6dac4531211 0x104c2934db78ab6 0x36ee60e84d29b73 0x1be426b805f1b3d)) (q (w 0x339424b4d9f9ace 0x36fe1ba855b1b7b 0x36f63f68dbd0eb1 0x3394314863d0d85) (w 0x1d6a6e0c7f3082a 0xcac3f586450c52 0x58424b86870c56 0x37066e087350ebe))) (q (q (w 0x3242127c519049d 0x14543d04dc19b82 0x134c65b85930896 0x165a6e1c48d0b2a) (w 0x150c2c646fb8df6 0xe4c09d81ad06d6 0x371630786a08b1b 0x10546e3c3bd0961)) (q (w 0x80464b896e9b93 0xf046868cef1b97 0x12d46458507084e 0x12345a984510966) (w 0x31f26e6c123113a 0x298c377837706f2 0x342263eca2b19fa 0x373e07380ed08a2))))))) (q (q (q (q (q (q (w 0x17c18583990455 0x31f46e7802503fe 0x11446e680ed01ce 0x48c44e848d16a6) (w 0x37461bb8a6e98fb 0x300a6e9cc7d106d 0x1b740c7859f02d2 0x10726eac1b90ae6)) (q (w 0x37662988dd78a82 0xeca6edc6950a4d 0xd7446c88950dba 0x11443ab4ddd90fe) (w 0x5146b38be09bbf 0x123425985890aa6 0x378e02482289bc3 0x3796090805f09ae))) (q (q (w 0xb546f3c7790701 0xc24376828f0d7e 0x8045158cfd14c6 0x39c0768123113a) (w 0x32cc6f34cfd9b9a 0x73414086290eaa 0xc2c32282d50456 0x7fc60d805f1bca)) (q (w 0x2d4c6e68cfd1b9e 0x33f6091889d091a 0x34346b94dcf9ba6 0x322c28384270782) (w 0x2d4c22884b3096a 0x35ce091889d091a 0x31da6e9ca1304a5 0x379e0e186df0a86)))) (q (q (q (w 0x371261bc38b186d 0x37a62ac8bf91a52 0x149a6e7cdcf106d 0x1cc5614deb8f76) (w 0x4745904ac3801e 0x1f743418c32823b 0x30ce28c87571286 0x37aa6f6c5db0c91)) (q (w 0x25e2619c7571866 0x135c0a3845100ca 0x12d428384270246 0x35946e7848d0966) (w 0x1be464f8de49bd7 0x19226cfc74b1b3e 0x228c5614def8bba 0x3c129841d0912))) (q (q (w 0xb6416d81690136 0x5f40c181ef03d6 0xdac0d68b3b05ea 0x2154429885b0ce6) (w 0xc2c0ff8d089147 0x228c561c3791a4a 0x144c071841f0a42 0x13fc2af813b0636)) (q (w 0x1f446b284d708a2 0x3b407381231b3e 0x12341708dcf1bd6 0x37c61bc86c29677) (w 0x135c2288b3b0829 0x3b407381231b3e 0x12341708dcf1bd6 0x367c5f08d6509fe))))) (q (q (q (q (w 0x373c6f580ed01ce 0x48c26b845105c2 0x192259dcd65091a 0x10446d94df38d12) (w 0x228a6fbc55f1beb 0x10a44c5885b0a86 0x214c2ac8415083e 0x38c09d831b1bee)) (q (w 0x1f446b284d708a2 0x3b407381231b3e 0x12c41708dcf1bd6 0x2b0a451c48d1676) (w 0x2b0e24684d708a2 0x135c22888a31bee 0x48c6cf87d11aca 0x373c6f580ed01ce))) (q (q (w 0x8b2451c48d05c2 0x1a0c1a3825d04b2 0x37ee0a185969bf3 0xf6c6f28c9f1b41) (w 0x1db43b986e90e8e 0x8a26fecd9f0f36 0x37fe1008cf3193e 0x380637a8d090e92)) (q (w 0x306c6f282cd1599 0x10846fd831b1c02 0x38c42a8673082a 0x48c6cf84d708a2) (w 0x373c6f580ed01ce 0x123459d84b105c2 0x4ec4518d650a9e 0x165c21083c4959b)))) (q (q (q (w 0x1e3c4518acd0336 0x37ac07680e71b3e 0x2cec25882e11b9e 0x379c44348a3891a) (w 0x2c0c6f24acd90f2 0x1afc6664b039836 0x3424100830b0612 0xd7456686731606)) (q (w 0x157c20a8521159b 0x1f4426b845109fe 0x38c24682e11b3e 0x2b3259dc0ed01ce) (w 0x1044214855f1316 0x1e3c26b8451078a 0x12c41708d9f0fa2 0x39c0718b3b091a))) (q (q (w 0x327c1154acd81da 0x9b41654b3b8452 0x2b941da86d314d2 0x6ac1c5866f0db6) (w 0xb2e1ae8889110e 0x178c534c28f0701 0xc2c184864505aa 0x1bb468487790402)) (q (w 0xd7416586731606 0x37e2165c39309ae 0x165c34f86a70286 0x37f421084290596) (w 0x1e3c26b80e3078a 0x12c41c982e11b3e 0x228c566855517c2 0x48c26b84511b3e)))))) (q (q (q (q (q (w 0x15346f580ed01ce 0x373c170848d1aca 0xb2e2138b208287 0x25e2451c0171641) (w 0x135c0a38451002e 0x162400b814a959b 0x123425a84b31bc2 0x141c0918acc95cb)) (q (w 0x12d42138dcf1aca 0x62a581c48d0966 0x141c5664ccd82ce 0x12cc25a8427113a) (w 0x37860918dcf891a 0x379665785df0615 0x34243e3855f06f2 0x20da6f5c4510dda))) (q (q (w 0x92c3b941438286 0x37e612c8d868ee7 0x141c6ce811d1599 0x123425984b5084e) (w 0x379a566cd651b9a 0x31f467e4d9d86ca 0xc2c0ff83de98fb 0x48c3cd83791a4a)) (q (w 0x33f62468b5308a2 0x114467e87d11bed 0x3bc63e8d9f16a6 0x105267ec48d01ce) (w 0x15642ad867f1af2 0x359467e883c9b9b 0x33f6566814301de 0x185c346847f0839)))) (q (q (q (w 0xd9433586b30b3e 0x70c36f854316ce 0x37d62098df49bcf 0x47425885131ba9) (w 0x135c42681190242 0x123420a84510ab6 0x474207855e823b 0xe2c3e888431bea)) (q (w 0x379c4258dcd109a 0x31f44228d9f19fa 0x2b3407780e71086 0x35942a68143091a) (w 0x3b40328c8a823b 0x66c2cb411d823a 0x31f60a18848959b 0x3bc259858917d1))) (q (q (w 0x123408e8d6518fa 0x20b40778b02823b 0x20720a1c143023a 0x29ac0074b03923e) (w 0x5540c180770daa 0x41c337836b16fa 0x214c42d8915037e 0x2c0c48f883d14d7)) (q (w 0x4640a185030a32 0x2c0e2d68513113a 0x89a5f4c3431b89 0xdfc3ae81cd0f8a) (w 0x331c31e86870606 0x1be420a84530d82 0x134c02381250dea 0x227421383c1091a))))) (q (q (q (q (w 0x123425a84b31606 0x2c0e36c8b768f8b 0x206c410882b1052 0x7341a5839c96ef) (w 0xbfc16a8283044e 0x1dd42d382010c92 0x29ac09286f51a12 0x134c02385130232)) (q (w 0x10721a5cb770b5a 0x1b640df8c5b140e 0x210c425884d09f2 0x140c28c8b770696) (w 0x50c246841309fa 0xd2e1e08513113a 0x19dc318838f1391 0x31f60a188269393))) (q (q (w 0x245442e86d918a9 0x33f614789fc98ab 0x9d42cd81691801 0x6cc2b9810709f2) (w 0x1be420a84491126 0x109c2898119024a 0x227424684d3008e 0xa9436b4c018782)) (q (w 0x30044244d9f8326 0x1f1463e887d0696 0xd2e24684b50966 0x71c27c8cdb15e9) (w 0x227408c887d061e 0x1f160a188271092 0x20ac600c38b1ba9 0xd745204dc59042)))) (q (q (q (w 0x37561878a41820e 0xe4c18789671481 0xd2e3e2834a9483 0xf7c2ecc5d90c91) (w 0x37de209850313ee 0x17ba6fdc1251641 0x80442b8601126a 0x134c1eb88550606)) (q (w 0x216a49ac1f7091a 0x1e643dc4c5598aa 0x104c28183df0c92 0x250c19d8c328827) (w 0x8c1144c338a32 0x37f645182011642 0x41c5bfc4f916fd 0x21f44248119144e))) (q (q (w 0x2c84011822d10b2 0x12d421381251146 0x123426980470966 0x50c1a58827113a) (w 0x33bc2298cc6944f 0x8a418183010826 0x37f44518b210046 0x134c2138047024a)) (q (w 0xf12209c89d091a 0xee2700c7490f1a 0x2252701c35f0dbe 0xc3c0e38e031b02) (w 0x21fc47988809b03 0x15cc5d04d819b02 0x210c425884d09f2 0x8c11682a71b02)))))))))) (w 0x104c09288a31642 0x134c02384270a26 0x209c89d091a 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1040455223477985427),(14,8412530502476195242009),(18,22542136057863),(19,6789194545579405975685),(20,69823768117495883099472025),(26,70126110225840184721842312),(27,604186074354943536044875022504),(33,3837107435808439205893),(38,9076843046387410083975),(39,9408979019154983493822),(41,113260906021007),(49,103592138285064197),(61,936832844864536709),(66,6789163011584847675537),(67,6789122479188201341073),(70,468430992672219143),(78,1013428677844189334),(79,68725181653069),(88,12081062043),(89,69825498669118),(90,3350807),(91,77380587377133459514589332),(93,1837529677708247086),(99,62870636553997930703454343),(106,155037179535383),(109,7969822190145161552008),(111,1098984424098644121),(112,968371786755506323),(123,68725651152941),(142,6198574430962116272153),(160,20771662115917615945649282286008549382),(161,756661917842055193),(182,1126021967399051411),(194,1004423675800354956),(215,436884902143926289),(221,8560320698775009263749),(224,563003286044188704),(233,3837377657284981858309),(235,454892702778163205),(244,101167217877125),(249,9002857885867424514099),(250,8523422683936004055175),(257,31435871731119442756968455),(266,74357498236005667501834374),(281,382843355748802580),(283,73751411787513494880026761),(293,220455974060076),(295,68725584339004),(307,572025876515348512),(308,9445881501854723408032),(314,67103500276664964442407060),(321,1819489987478298665),(324,3355828239),(333,105014636109975),(334,8301863588420205617300),(336,10256777048638680662034),(337,77380661420849021262217422),(338,16040902799),(345,222853690697250030531020988462),(357,3689767687441614946308),(366,76473634987712128386293907),(367,9002857884217016221747),(376,846777897163456660),(381,1022420481855627428),(402,108312969494662),(403,155037179830299),(406,1040455223679320279),(407,9298023808193998979227),(409,9408979012007419617453),(421,27915897532174918728401351167548137492),(426,12685058222),(427,139100905971886),(428,16980091054),(436,9445872477612233072813),(438,3837377684774584754217),(439,292766963879641105),(442,1819524072808636460),(450,140200686117036),(452,31435871794148946349441060),(456,76774980764684476340158606),(472,77078355922228152618000549),(481,76472417268391341102235800),(496,37782953708079925550268453),(521,17631069676109040028711630827167658911098370162729),(522,224306412503116),(541,1153060606586691772),(557,69824827482127),(558,14429642884),(568,1071978770998018193),(587,69826370846779),(593,8560158544446727987336),(594,5071211541165059919798140304507026),(597,3837377657284981891077),(608,990910679573102740),(610,1031443076219551892),(612,9261364524272049627284),(622,999917878962077846),(625,140202229817479),(627,1013428127954239648),(640,959372835650085017),(642,130857387729111),(643,52232909922324),(645,56631627014151),(646,4685896383670841393178),(647,122610379243724),(657,3542193746401240399948),(660,12839492372788973043793),(674,571992890025566240),(680,1783495277937418316),(688,9408947493957323702462),(707,572024229395554336),(710,626466576951970530032676773913),(724,213861857525859),(728,4612172464368527114300),(740,1062977070777794724),(743,2576113625202888476894500503994372),(748,4501505510174121058354),(759,1071984270166769830),(761,1031423831812808851),(788,3837377684775725842509),(796,563000534513369133),(809,846777897163497605),(832,68726725271643),(836,14905536733288342437946),(841,140204578291884),(856,5192923331761572794916313897599148),(858,1153060608667254972),(860,382838957635182617),(873,1153061708313116862),(874,125355601207437),(884,213856219611140),(885,572010484829167686),(886,216055242866692),(887,218254266122244),(888,414377898519330836),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,31435797989182994966487072),(896,3252489),(897,3350793),(899,27491079413798),(901,7969952807730374049939),(902,9445872497403442266260),(903,127008023158934),(907,225202523840102409),(908,3252501),(910,3318037),(911,3350805),(913,1108004270019068039),(914,25994192743172843956649988),(915,833250047998459944),(916,118761551667347),(917,3186971),(918,3219739),(921,3318043),(922,3350811),(927,3318049),(929,3219749),(930,3252517),(931,3285285),(933,3350821),(935,3252519),(937,3350823),(938,216057927548972),(939,213861052039244),(940,217707194990636),(941,216060075294796),(942,222105241501740),(943,224854020571180),(947,3285297),(949,3288719382),(951,50583642480708),(953,174276485693484),(955,3350845),(958,1783461190794854444),(960,3350847),(961,3984965149811403989012),(963,743153319124181060),(964,3252549),(965,3285317),(966,3318085),(968,3187015),(970,3252551),(971,3285319),(972,3318087),(974,220458121805900),(975,222657145061452),(976,217709342736460),(977,14942268070955837972498),(978,572024229395554366),(979,218259904036963),(981,572010484829003801),(982,33539064479766),(983,56631627472937),(984,3318097),(986,224307217989731),(987,216060880781411),(988,222108194734179),(992,3318109),(994,477895633885935765115099586612),(998,3318111),(999,604183958513249628683049336892),(1001,1405087158299679304490704158393970906173194246),(1002,15053110685878018850874),(1003,14499708363666732302394),(1004,14631403599),(1005,127008492937429),(1007,69218973125734253294755900),(1009,53332488609824),(1012,3984965149812410720297),(1015,3837377668281373466665),(1018,117111210000518),(1019,1139534415078260870),(1020,1148541615004664012),(1021,140202833862860),(1022,77380587633871626778149068),(1023,77380587534781988810170516),(1024,4026966036),(1029,1824027674583752780),(1048,69823350833184),(1056,1040432680804884615),(1099,463924093772251215),(1100,382835107532316694),(1101,69827377741886),(1102,51682885672982),(1103,563009333223923780),(1104,69825297276990),(1105,3689691126247949672454),(1106,8523332619641111781512),(1107,77077323026176458423279776),(1108,382828510462550021),(1109,46733271146521),(1110,9335097462319832735908),(1111,9408812373322977894598),(1112,468430990793293846),(1113,131401304367238),(1114,8560329680133324923046),(1115,47830903496724),(1116,1153061708313116883),(1117,8254898198),(1118,15101321420),(1119,51682885484569),(1120,8449437547607555735699),(1121,4161183766),(1122,9445881522748330311893),(1123,50583374045204),(1124,1148536666665402521),(1125,1153060609606820021),(1126,69827377725500),(1127,84122774159492),(1128,10268893316),(1129,1148541612990840974),(1130,9002984002601855647877),(1131,972894631594729605),(1132,1134995625105686592),(1133,8302007711854148894856),(1134,833265447134036008),(1135,12953575596),(1136,7969862735735947444360),(1137,495453140528439366),(1138,534845713204365852970920181800),(1139,1139529467276443796),(1140,9408979022452780179644),(1141,8302025742199402438809),(1142,51682885673030),(1143,192970331111500),(1144,9408979022453115945148),(1145,1148557007965921461),(1146,9445872482560236716185),(1147,118761551667348),(1148,1044961022799683748),(1149,7932820611758193541265),(1150,119307280056406),(1151,53332421550148),(1152,977386682524008512),(1153,9003074083391570215081),(1154,9076843046387410722982),(1155,1040450275608510614),(1156,69827377872990),(1157,3557064724),(1158,572017632124526614),(1159,118210855846020),(1160,833265441161150488),(1161,9003002018649834406093),(1162,977386682524106816),(1163,1144033612632408160),(1164,69827377872958),(1165,9445881522748867313852),(1166,122060287959175),(1167,69827176415297),(1168,8523395679932774531204),(1169,69823350849574),(1170,855768601864618126),(1171,9113790554088039424148),(1172,3173069677454721859588),(1173,815244452025278614),(1174,828746454143238280),(1175,1044953874564694152),(1176,106115355779241),(1177,7969822190145161461893),(1178,31904048012474065535788519493984378903),(1179,990910679573176468),(1180,999883789940473998),(1181,76473782561661419192287373),(1182,1153061709319676085),(1183,139104663273524),(1184,84122639433780),(1185,3320765255823988736044),(1186,1098981675520925843),(1187,9445872513898734166197),(1188,9445881489759491457177),(1189,9335097462319832473764),(1190,15435898981),(1191,9335065929424987136153),(1192,47834460618772),(1193,201766424133708),(1194,1153060609606779061),(1195,77380587606836832189685934),(1196,972861642084778119),(1197,3252503),(1198,945853788350218387),(1199,604181237950540163048856125588),(1200,69219120699700039325655188),(1201,6641553030194527731764),(1202,468430992873914404),(1203,88520954478656),(1204,1153060607592603709),(1205,4095636601008770613294),(1206,9408979023553500029150),(1207,3320765255821304053764),(1208,2140029502323630850052),(1209,76171329691790631067287748),(1210,130300517498940),(1211,4026966052),(1212,3689754181594427990020),(1213,14967038156),(1214,572010484829143110),(1215,16980336855),(1216,76473561146694288360972484),(1217,633901771609009859601386586180),(1218,4161183782),(1219,604186074354943536038968729682),(1220,3837377660034230853670),(1221,69827377856604),(1222,69823350874150),(1223,572010484829044761),(1224,97311141625888),(1225,140750441873584),(1226,1153027620231151800),(1227,184665178586136593),(1228,563000535318700052),(1229,201764276387884),(1230,563017029805252677),(1231,81919790981188),(1232,1040433780048076967),(1233,46732801245209),(1234,563000534983155732),(1235,4612100396326712680473),(1236,468430989384081446),(1237,563009333223923732),(1238,2535558722513438571090238933188645),(1239,106115557138606),(1240,563000536661000252),(1241,9261364506677514371220),(1242,1126021967399051474),(1243,140202498285778),(1244,563003284902903825),(1245,382835108740366361),(1246,117112149426308),(1247,69825297104947),(1248,77380587498732848476881044),(1249,9076798001593969074199),(1250,7121298999747529801873),(1251,81915763957782),(1252,1153061709319823535),(1253,119861197504711),(1254,3557081110),(1255,47833453740054),(1256,454896551270432809),(1257,238708374114467845),(1258,990895282853150867),(1259,9371909852130196578344),(1260,141304359002176),(1261,1139529467276443801),(1262,990912327162527892),(1263,81919790981202),(1264,4649007398023202455628),(1265,1013430876867526816),(1266,9002984003701568995476),(1267,486445941139071012),(1268,9003002017000365129797),(1269,4058752127208035762198),(1270,563003285440167968),(1271,1031430430359199909),(1272,9408839390520346411162),(1273,8117414164280642797713),(1274,77077544414117043620905126),(1275,69826371084375),(1276,631417429234200764237563035796),(1277,12953559214),(1278,495453140528439334),(1279,562985690770808864),(1280,38387490413869084560539692),(1281,468430991934144519),(1282,9445746396616225038496),(1283,9445872500154570481824),(1284,9445746394417134698656),(1285,972878685320454277),(1286,972894630654935133),(1287,846777897163456665),(1288,9002857885867424759941),(1289,1126004373065261234),(1290,990895284665188500),(1291,9408884439714182512806),(1292,1022418282630906004),(1293,9408852906269715513494),(1294,15301681193),(1295,8301827554674377605256),(1296,1040453574210543766),(1297,109407715909714),(1298,8560329700476370092167),(1299,31904879601171940289732186621866221588),(1300,8117414159882596286597),(1301,463926292795170823),(1302,68010194880076613185478804),(1303,1108004270019068111),(1304,55528894308372),(1305,9335065929974743187604),(1306,633901773084789919550507647136),(1307,139101174472878),(1308,9076838540037124833391),(1309,972891881875767367),(1310,9445881518899099713708),(1311,1044953874766020741),(1312,68916889154720540321325152),(1313,4612172464368527310884),(1314,3136320334185749331972),(1315,105556404936721),(1316,130307430383781),(1317,31131979875570177766735876),(1318,9445881522749001416894),(1319,4575067281746565644332),(1320,106115355779217),(1321,4575211414528975290444),(1322,218254736023556),(1323,103912238317660),(1324,77380661434351023514378446),(1325,42041784839208411259169566986350002321),(1326,8191327264457340993574),(1327,9261373529272213880982),(1328,141304223744064),(1329,60480052568105),(1330,101716101103681),(1331,1148555356550946997),(1332,11732696745459514335290),(1333,37887460485406590922970499125783298112),(1334,139654017458350),(1335,31132127449513970209177604),(1336,14429888659),(1337,549493036112388155),(1338,1842018978986401800),(1339,292768063793922070),(1340,31435871794158843363450912),(1341,4160929811),(1342,4160954387),(1343,4501496501875354673202),(1344,81919321194564),(1345,698235057715145910666859528210),(1346,549493036985049138),(1347,572010485097603104),(1348,8560081976655522889765),(1349,47833453936665),(1350,140204712845505),(1351,1139531666433941652),(1352,3837386691975785865248),(1353,1468220762757849127),(1354,4021840609817492029444),(1355,10805051408),(1356,269901155104287026273338302525),(1357,1139548160517644476),(1358,468430992672604201),(1359,2361457992901419450412),(1360,9003002018649834406069),(1361,1139529467276443829),(1362,1148536666665402575),(1363,1139529467276443853),(1364,8523227183),(1365,68726255427661),(1366,27490542338055),(1367,936845490254913669),(1368,9408979023552426025150),(1369,557140121031340012155456602132),(1370,56629211316271),(1371,58035376132517817715196052),(1372,6494033124651959386247),(1373,56628204453895),(1374,1787956542407122948),(1375,255033179362054345897000714244),(1376,1108007568553975958),(1377,21103604038919223993110147059335446532),(1378,486445941273698340),(1379,30528771529027799841030148),(1380,4648867771589467684908),(1381,4648867771589669011500),(1382,436899746759057433),(1383,292766964148076561),(1384,1148538315999994054),(1385,722988418740655753939327975428),(1386,67076786634811),(1387,972895730905170070),(1388,454914145603756037),(1389,68725651243067),(1390,9408965508355497582782),(1391,69827176046639),(1392,563017030878896181),(1393,76473560971029160861778068),(1394,3579096240098713477140),(1395,69823350931488),(1396,4575283472122610548780),(1397,9002857884217955917977),(1398,9445746397715736682656),(1399,1153045214162182304),(1400,4575283472122610548785),(1401,84122438541444),(1402,65288783476248604302295172),(1403,2361444477154332344336),(1404,3984965149810598518789),(1405,405368501919383568),(1406,4685941425713019625513),(1407,7969822201690503454853),(1408,77380661434358717813727397),(1409,140204712927413),(1410,122601385640006),(1411,1639378441399271473),(1412,9335065929974743072916),(1413,83019436843093),(1414,99517815898244),(1415,3099287203109908037636),(1416,7969822190145161461895),(1417,84122774061188),(1418,118761685311583),(1419,495453140528439343),(1420,7969822190145161560199),(1421,4575283473772683313201),(1422,604184865318294815096062640276),(1423,563007134804648013),(1424,3689691126247949647876),(1425,68725651284027),(1426,81919790997589),(1427,9003002020299101733012),(1428,10268876934),(1429,37480722140567033904218156),(1430,12818202662),(1431,11732696752056584101934),(1432,486445941273698372),(1433,184724061036560),(1434,468429892825489444),(1435,12147925126),(1436,2515249074903823188992562502352900),(1437,722988418703555085364703068164),(1438,140204712829121),(1439,51682885648409),(1440,414377900465627161),(1441,141295700901952),(1442,69825297104955),(1443,125908847091925),(1444,3837206516650515554312),(1445,69825297129531),(1446,1153061707239137464),(1447,1031448024491663570),(1448,563000535318634528),(1449,47834259308569),(1450,436884899660742676),(1451,67076786634805),(1452,77380661294717441678770326),(1453,120960776315013),(1454,9445872513900345000129),(1455,1148545463832297679),(1456,8449455562006065258644),(1457,53881573187643),(1458,8523368657784919343254),(1459,139104060448961),(1460,7969862735735947427976),(1461,7969822195092963901588),(1462,972883633726759060),(1463,9408979025751919263937),(1464,8449478083853298245780),(1465,9445872510600803426485),(1466,1148557008569901229),(1467,5608377720136916172824),(1468,1062977070777933988),(1469,9003042556542897692836),(1470,66498889919009148279898245),(1471,1013394038865428625),(1472,69827377741889),(1473,9076798002144061571207),(1474,130307430326444),(1475,562996687028002841),(1476,9076798001593970114695),(1477,1153045214564942040),(1478,572025878663061569),(1479,139102651064525),(1480,11207688214),(1481,141302278127743),(1482,77681453772958617790742664),(1483,7121289990348714901657),(1484,7969714099905612644487),(1485,77380587377131808837804180),(1486,9445746397716004733081),(1487,9408884439714383601799),(1488,76472860125378542650794137),(1489,15101255815),(1490,8302034753247350726816),(1491,1031430429688012948),(1492,8302025731202339782804),(1493,8449437547608159887508),(1494,184665178586120209),(1495,1031445275444158612),(1496,1031445275242569881),(1497,9445746396616225063065),(1498,9003002018649833898131),(1499,16913375373),(1500,1031443076219043987),(1501,9003056070092773687460),(1502,8302025743848535875744),(1503,69823350931504),(1504,9445872495206566863053),(1505,69823350849558),(1506,69823350874134),(1507,562985691106394148),(1508,127008022667411),(1509,7969822201690503454870),(1510,1062977070777794597),(1511,990898033041555609),(1512,563003285440184388),(1513,9076870068535266394247),(1514,9076798003793396162710),(1515,1108005919353659542),(1516,125908376821907),(1517,7969822190145161576583),(1518,1148557009039925461),(1519,7268845915344198615188),(1520,1837521980522930254),(1521,7969822195093433688214),(1522,810740302977540228),(1523,4612122903329531928601),(1524,563017030409134125),(1525,51682885287958),(1526,255035294982229660999998291972),(1527,139654017433777),(1528,8449455565305607004329),(1529,47834460635158),(1530,9408911461862038323398),(1531,1837528577726980174),(1532,4685878361574743728172),(1533,1148541614467588280),(1534,1842018980395655174),(1535,563003285440069692),(1536,1148541614803132566),(1537,15101280465),(1538,77380587633871626241040558),(1539,1139532205316579349),(1540,2535603286540910613948541442342918),(1541,14832804046),(1542,563017029805056045),(1543,7859182271294763901076),(1544,418881499220639797),(1545,9445755388970327834793),(1546,9003024536647971258573),(1547,2028456379463271964571826162647044),(1548,15053110685878018891834),(1549,47834259144711),(1550,1468229559052197894),(1551,122601385639958),(1552,631424986976139899957829845014),(1553,77380587377133459514589337),(1554,9335097462319832539309),(1555,9445602264933595422873),(1556,125908511531156),(1557,9335178535359059173437),(1558,1148524020670898357),(1559,572025879535558743),(1560,563003285574426644),(1561,20771215912812273885561248038315737132),(1562,828755250437603476),(1563,1148557008704356545),(1564,1031430430090764457),(1565,7859182263047822712980),(1566,1031445275242807444),(1567,9076843046387410346119),(1568,73753035317191154398240964),(1569,130307430383757),(1570,8744783632612264771732),(1571,77380587633858429953769620),(1572,6789163015433339715732),(1573,1765467134257324038),(1574,87046238103985949964959760),(1575,9445881522748867125436),(1576,9261364524271848161428),(1577,9445881507354093748384),(1578,557139515682738772634225082432),(1579,7969754636150751019156),(1580,139105066983577),(1581,9445746396616225054880),(1582,572011034853392434),(1583,4685909891720273322016),(1584,114905475432480),(1585,436884902009765913),(1586,1044953873960206407),(1587,4612122914324513988628),(1588,9002984003701568602245),(1589,139102651064468),(1590,9999654948),(1591,59380540940324),(1592,3837386693623106936873),(1593,1153060608130326709),(1594,463926291520200745),(1595,77380587534779238151618708),(1596,463926290513469476),(1597,56631627259945),(1598,756688307261988949),(1599,15053092659383337893938),(1600,56628204609558),(1601,2990417),(1602,1071983716921057446),(1603,47833453633555),(1604,4094124070),(1605,47830433693704),(1606,1148557009039884481),(1607,423386199231766547),(1608,4649011904371877331020),(1609,1010196854678464927274843602948),(1610,2535548814157015163209898149330948),(1611,5838782483),(1612,563017029335531597),(1613,1918569481602930360324),(1614,6678482550991082406036),(1615,10773348927599706152964),(1616,65289927187903518518485139),(1617,51682885287961),(1618,9408884439712303276198),(1619,77078245480481981489201327),(1620,391841756427231236),(1621,563017029805154349),(1622,292766964148019217),(1623,69826370846742),(1624,1837524728295251974),(1625,38386900045993434027507756),(1626,1022438075987951764),(1627,53332622811168),(1628,117107988676740),(1629,126452360929359),(1630,30829305680793252013326340),(1631,37480131907821365780660300),(1632,27203967239144242988359686),(1633,885524789128048197636),(1634,30224768984008543076139012),(1635,572017631654699070),(1636,16980353230),(1637,1819489987612450848),(1638,855786744276238478),(1639,495453140527947798),(1640,140202699604172),(1641,69825901010991),(1642,1067474069577007252),(1643,71939646596761015184359593),(1644,247606143699950350403966746630),(1645,7969862734087149789317),(1646,38388006877664403509452853),(1647,454899300049502253),(1648,1918569482702643314692),(1649,1783478785128718412),(1650,1648378493358686257),(1651,990909029164458132),(1652,120960574496901),(1653,47832916992025),(1654,563003285440184340),(1655,3763541157889266212870),(1656,56629010014249),(1657,468430989316923400),(1658,10133946421),(1659,7969822190145161576595),(1660,27204041026120535813275652),(1661,3689754181594427990037),(1662,3837386693622771343398),(1663,68723436593172),(1664,69219120699712123953160214),(1665,9999712309),(1666,1071984270166507591),(1667,26297236003449925537939460),(1668,3763487110841554223108),(1669,47832312889369),(1670,47830433603591),(1671,47833453740057),(1672,549493036447842323),(1673,14647264289761727758386),(1674,4685914399718014181426),(1675,6789163015433339715717),(1676,51682885648403),(1677,27808430148951558582222852),(1678,84122639843460),(1679,69825297104934),(1680,121501739794500),(1681,454910295165779973),(1682,4685941425714160476201),(1683,3800484194979173351462),(1684,468429893160902701),(1685,1842007985816510510),(1686,240188478282967622498522669102),(1687,70124486754712069675884677),(1688,436884902143983641),(1689,68726725238869),(1690,999917878962077849),(1691,122604069830694),(1692,4649079449018291306540),(1693,4612122914324849532953),(1694,69827377856572),(1695,2576175538225075449395465706487852),(1696,572010485164728400),(1697,255033179472752825838554259477),(1698,2140029502324100751364),(1699,4612122914325990383641),(1700,4161232934),(1701,572024229798355023),(1702,68725584339012),(1703,33551528880983088218537992),(1704,3837377666631099293704),(1705,3837377684775725506565),(1706,69826370871355),(1707,67076786634771),(1708,495453140528185385),(1709,2028468767025094827491581881270276),(1710,8302034753247350358161),(1711,17531121683047830522052612),(1712,139103590605013),(1713,8523726907),(1714,51682885672985),(1715,1842020078028251140),(1716,108307734503444),(1717,4575224926977527496780),(1718,8302034753247149424800),(1719,4575224926977527496773),(1720,9445746397716004733073),(1721,454911396824686612),(1722,30829748429675369062522886),(1723,119989724911358835788398615),(1724,563017029469773901),(1725,8301863583471933505684),(1726,1013428677709955220),(1727,8301850077621323505812),(1729,270245118056210477),(1730,869294245227470871),(1731,4575080794195117850668),(1732,56630687637523),(1733,240189082819664412155060797484),(1734,1787976882365546500),(1735,57181517570055),(1736,468430992672546863),(1737,2287666510258040610857),(1738,292768064666509353),(1739,972886384317628497),(1740,7932861148003331915924),(1741,14647097629632178044934),(1742,1139536065151377556),(1743,631424986976103888759909777558),(1744,98531291680769657035685929),(1745,2619671858843062804484),(1746,28412966877247168307175428),(1747,9500898103172103200294135469250187886761919815684),(1748,14757962765303624187982),(1749,1842020077893992452),(1750,9408979023552627589310),(1751,247615816287243020933561106436),(1752,123616465476733266517180420),(1753,123314123377395616809844740),(1754,572025878461669447),(1755,572025877991931983),(1756,12839492374438441771084),(1757,98531217857769513719308294),(1758,980486898272281048092235907116),(1759,67133437463520789185177407016944410668),(1760,5223173977608334417053136836360970976406827531616642388033554),(1761,14610258207224705490976),(1762,66498041206646671684665368),(1763,454914145604223053),(1764,123314160257375714595717198),(1765,255042852133814457166240727044),(1766,15053115190025522962517),(1767,3689740674640413638676),(1768,255035294871549189410982510596),(1769,9224227824150016016556),(1770,68916889154720540321382553),(1771,123709890969806),(1772,15101305038),(1773,12840073338790372655180),(1774,5111645122406150752355639408459840),(1775,1751952487889862727),(1776,450407797197316116),(1777,3837242545447534395399),(1778,572013782290120726),(1779,1139536614907429057),(1780,172884214057982372452576508377031131103295),(1781,1947346557761475254684861759275012),(1782,4501505510174120886311),(1783,4501469469831491633191),(1784,69827176546369),(1785,1000293637481139055464473378866),(1786,15052993576342641090564),(1787,6612379995671306050116424070217734),(1788,4575080794195117875246),(1789,30226355566146061204504580),(1790,257522661700905300129759772678),(1791,722988418814451728636589441028),(1792,1319609671501783044),(1793,76472859994754359898800288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e540118d4f07bd 0x242422987a112f2 0x227424684d3008e 0x2f2e48b8bca9a9f) (w 0x1b741dc8c2d076d 0x2f2e18781c71796 0x285e30085ab142d 0x29045e5888110f6)) (q (w 0x290624684d307ae 0x29044218c011099 0x8a415381f71483 0x37f45908023045a) (w 0x144c08c8d4f024a 0x12342698047084e 0x104e2098519113a 0x289c20981251145))) (q (q (w 0x12d42138143104e 0x123426980470966 0x250a1a5c34b113a 0x16f2209c3d903fa) (w 0xcac182863d0436 0xa0c1cc839b05aa 0xe741918648944f 0xc0c18085b30eba)) (q (w 0x289c115822d03f2 0x6746618d510c2a 0x1cbc06a88591b86 0x1be437786f50fce) (w 0x134c0238427024a 0x147428a889d091a 0x331a397c1430782 0x8c22982290606)))) (q (q (q (w 0x37f44518b2119de 0x109c513c047024a 0x227424684d30a2a 0x221450b888a9803) (w 0x7dc616c893142f 0x228c59080230452 0xf5c21381251bfa 0x134c3978c01008e)) (q (w 0x3752397c89d091a 0x209c4248c01837a 0x1cbc28981430b5a 0x289e51384d29a9f) (w 0x16540ca8b430771 0x8c225822d054e 0x37f44518b2119de 0x109c1ae830f024a))) (q (q (w 0x227424684d3008e 0x35461c9851d0a2a 0x2134422868b16dd 0x289c4138d511096) (w 0x22740a1872f1a9e 0x14542138513091a 0x12cc25a834b0a3a 0x3004413434b891a)) (q (w 0x270430587868e5f 0x144c53547878d6a 0x50c40e889d0232 0x8a24e0c6950b5a) (w 0x2274009801f126a 0x1234269804719c2 0x50c1a589c1113a 0x10e0098042926b))))) (q (q (q (q (w 0x2706009801f0459 0x2704157899b19c9 0x347c229828b1b4a 0x134c69283790d8e) (w 0x2d22513cb4b091a 0x226c6d28013003e 0xd2c0a1893510b6 0xd2c0a18a27113a)) (q (w 0x28c0378058926b 0x7dc0078a471012 0x270413a822902ca 0x36940088013003e) (w 0x207442e81b30ae6 0x46428980e310a6 0x227424684d307ae 0x232e36c88ca80df))) (q (q (w 0x224c1b588f110f9 0x2dfc4094a478cde 0x209c43e8a6b8232 0x38c6d289c1056a) (w 0x24d40378b49913a 0x23d249ac34b0286 0x21ea5b7c6df061e 0x196c33286c71472)) (q (w 0xc3c4c182f50dbe 0xd7c1818201104e 0x123426983d70cde 0xc0c44d498383ee) (w 0xeba51cc2291052 0x23641788c0113de 0xc3c181889b06ba 0x8a415389831472)))) (q (q (q (w 0x3694009801f1382 0x12bc28980e30286 0x24d41c9889d0696 0xaac3ac493585c2) (w 0x134c0108da28557 0x260e246889d0962 0x24d4170834b0286 0x8b41ca89be926b)) (q (w 0x5c01182e905d6 0xa0c19f8bbe872b 0x27be37786f50eb2 0x27bc07883950969) (w 0x2d2c092898d03f2 0x24d40a1881b103a 0x227424684d3008e 0xd2c513883c872b))) (q (q (w 0x1052513c9350286 0x1b142298a398d0a 0x7445904d4f8d8e 0x134c02381251216) (w 0x12cc25a8427113a 0x73c4854d51891a 0x55a6a8cd511b03 0x368e0718967122a)) (q (w 0x2d2c4c681f913dd 0x46449a83151b46 0x227424684d3008e 0x24d651380e901e2) (w 0xe561ca8a271aa2 0x99430a47c58f8a 0x7443c182eb0c2b 0x289e0608cc293df)))))) (q (q (q (q (q (w 0x9641318b4b845a 0xdf434386c89b47 0x114c22a8da30692 0x1bbc3b88c1d1a12) (w 0x74463c82e50d93 0xb926eac2cf0d2a 0x1d6405081cb1b46 0x3424678837f06fa)) (q (w 0x1e3c1e2840f0842 0x3c4377871317fa 0x2d12702c2cf01d2 0x72c2e74e0786fa) (w 0x8043644e09859e 0x1b261a48259044e 0x37547038e0905ca 0x1cec3b882cf0346))) (q (q (w 0x3a45fe86ef0f36 0x11c0a18d5101e2 0x1a5444e848d09a6 0xe563e283950726) (w 0x20a26eac1d11c11 0x1f141ca8d51126a 0xdfc3ac43958286 0x1b2249ac89b068a)) (q (w 0x24d41ca83930346 0x1dc47038dd505ca 0x2ff4377879b0e76 0xb3c0928d5101e2) (w 0x227426980470f8a 0x33921cac143091a 0x1b1c229879f0fe2 0x23fc18182010a36)))) (q (q (q (w 0x7c4e082290962 0xd2c6d280130042 0x1234269889d0286 0xc7c3624395872a) (w 0x96411346c98d0e 0x1f161bc83030692 0x1b1c704c4531a11 0xb9449a87c519e2)) (q (w 0x1bbc3b88e071baa 0xb3c0928d5101e2 0x12342698047072a 0x1e2c1e24395913a) (w 0x1e2e21385270f7e 0x25e43c283d90b51 0x1e2c34d8649078a 0x11e406045a9884e))) (q (q (w 0x1e82060c22b00d2 0xaaa3e2c5210a32 0x150c42942ab8562 0x9fc66182288563) (w 0x382e37787590556 0xaea6dcc40f1b71 0x383e23c8e0d817a 0x89a513ca270455)) (q (w 0x36e2525ca4b1c16 0x31c43f78d090d3a 0x1f0c07884af0fd2 0x7e43ac4c7197fa) (w 0x12d2709c2271c23 0x2fb2165c4b30596 0x36e46d74bed8402 0xc8c3ea4daf881e))))) (q (q (q (q (w 0x315440e4e158a06 0x214c42d854310a6 0x385e0fc822698ab 0xb2a6c0c0f11b01) (w 0x38666c0848d1462 0xcfc19c82831c25 0x36ba70dc2cf05ca 0x3026d7c6f90f86)) (q (w 0x108c51340c1811e 0xa24060c0c1085e 0x1bbc38486f90f66 0x30270ec6ed0dfe) (w 0x1be43d98e1d0142 0x1bfc37787130e12 0x30668482010dda 0x3832707c08f1c1d))) (q (q (w 0x284707842f0846 0x1ecc06089a90446 0x1d9438987090df2 0x1cec0d18d090402) (w 0xa3405040c18dde 0x26a41118e0c851b 0x2c84210842b144e 0x2fb40d180c10962)) (q (w 0x1d9439d82cf0396 0x3424678828d0402 0x1bbc389848d1b5e 0x9646448e0a8183) (w 0x30411382e50447 0xb3c6d78d090402 0x88470640c1891a 0x92464487139696)))) (q (q (q (w 0x368c04783490493 0x30740d183bd08aa 0xb9470d84b11a12 0x3040e88c7118f2) (w 0x1e6c37a848d059e 0x1d9439d87090df2 0x1d62060c6ef0ee2 0x19241ce832906ee)) (q (w 0x2fb40d087b9056a 0x386c1a081cb1996 0x289a706c73b059e 0x192404786831c22) (w 0x30743dc840f08aa 0x1be43cd86f51a12 0x1a9a708c6ef0e12 0x1f1464a84b10852))) (q (q (w 0xa043ac4e1d8dde 0x86c34189851c3f 0xf643dc8e110c92 0xb3c0e582e31c3a) (w 0x387637a86ef091a 0xd147058a4b1c21 0x68c70e82e5067a 0x1bd424682cf1c1a)) (q (w 0x2d2a708c6ef0e76 0xcf40d184551c16 0x18e46848c1d011e 0x31e455582e51c36) (w 0x30470881d118e2 0x1e6c384873b1c32 0x360437c86ef0dea 0x49c0928143059e))))))) (q (q (q (q (q (q (w 0xc0414887588183 0x192217fc2d505fe 0x38461828c718652 0x369270cc6410d3d) (w 0x134c060834b0286 0x371270ec89d091a 0x50c5a4806f1482 0x7dc4e082a70232)) (q (w 0x7c00982290402 0x387401084b10a26 0x227426980c10696 0x3542037c48d072a) (w 0xc0c1ce40c1895e 0x330c70d822b05c6 0x1bd43778dc3033a 0x134c02380cf01e2))) (q (q (w 0x364a520c89d091a 0x370c16883390732 0x3c437a86ef0506 0x12342698047019e) (w 0x30425a889d1482 0x2fc6264a41891a 0xb944c2808f043a 0x1f5470a8329048e)) (q (w 0x11543dc82cf0c92 0x1c2437a88970896 0x11c06786ef0e76 0xca46c9421d89a6) (w 0xb3c32487d51c2a 0x2f8444b821d0f72 0x3c45fe86f51482 0x146c06084b5019e)))) (q (q (q (w 0x123426980470a2a 0x10842c740c1913a 0x12c406780f11642 0x134c02380c10966) (w 0xe54037889d091a 0x108464940c18286 0x163c0788bfd0896 0x30428e84b30962)) (q (w 0x123444e84d3008e 0x80461640c180de 0x8a426981f707ae 0x12346d28013003e) (w 0x3041a583950286 0x21244a388588183 0x1f9c4f7421d9686 0x14741e082d30df2))) (q (q (w 0x12cc25a82e90a36 0x1bbc70d49ef83a2 0x123426980470dea 0x18543f74a41913a) (w 0x1f9c28d84af0fd2 0x227402389ef17fa 0x31da30ac48d09a6 0x16440ca88911992)) (q (w 0x342460e83370892 0x2d0c1678c7905ca 0x1e6c07185ad072a 0x3c40748a4117fa) (w 0x134c44e804713de 0x1234037861503a2 0xcf412743958182 0x112c60e8a4b082a))))) (q (q (q (q (w 0x2aac521858f0c1e 0x3a43cd83950a3a 0x11c4f780f117fa 0x12340e8889d09a6) (w 0xe56060806f0286 0xcac1a6839b0b29 0x1cac3bb830301aa 0x2cac22587dd0fce)) (q (w 0x96c13f8af1160e 0x2be411486450c7a 0x4c00f81d31aa6 0x50c28a851b1b4a) (w 0xe541a580c100de 0xd3624684d3113a 0xd3425883c11b49 0xe541a580c10286))) (q (q (w 0x14744c140c1891a 0x1bc0a180c1069b 0x21f2037c3950696 0x1046f140c18db2) (w 0xe5601e82288697 0xd2e1a584d7008a 0xe741cf82b50341 0xdd60e582e306ea)) (q (w 0x2f922c8c1b31739 0x27be2e68615805e 0x1672520c6df1101 0x1b644294a4b8a86) (w 0x290442e4b498db6 0x13e45d04a419692 0x2e8609280d89693 0x1e2c5f2c55312f1)))) (q (q (q (w 0x12cc25a8507084e 0x157a3c5c48d1b02 0x1424616c7d11b5e 0x2fb43da864906ea) (w 0x1bd45fe8e1b0396 0x3a437487370dde 0x12341678c1b0f16 0x80468443759b02)) (q (w 0xca43ea4c4d8612 0x26142f387b50c92 0x37d46164c79859e 0x324e24680e917fa) (w 0x173c1be86870655 0x173e16781cb05c6 0x80467886bf0bcd 0x9140508da29987))) (q (q (w 0x1ed432483230692 0x173c1728cc39986 0x156c0b084150842 0x68c6498e050ab2) (w 0x1cdc5fe848d059e 0x1c39886e90eda 0x324e07486ed0e22 0x3a45fe848d1859)) (q (w 0x80435e8c7e985b 0x330a63fc309060e 0x173c1728c7f09a2 0x108c61681a302c2) (w 0x12c427f85271b72 0x2ff43e183751926 0x1cc4374876d0e6e 0x3a43768711000e)))))) (q (q (q (q (q (w 0x306c6c0806f0f16 0x5860a1848d059e 0x31e4181821b0739 0x2fb41ef862709ae) (w 0x1bd470d81cb05c6 0x153c2aa87f30f36 0x3a43778bfd0aa6 0xb3c60d8d810f16)) (q (w 0x1344626421b891a 0x224c61b888a86eb 0x18b22e7c89110b2 0x80467885e7051e) (w 0x155410d83750b9e 0x2ff43f981610aa6 0x1bc2a6878b01d2 0x12341678c1b1b02))) (q (q (w 0x2d2c1108e0e82c3 0x1c1423c8da3011e 0x21ea10dc6e90ec2 0x192c33b86b30a86) (w 0x86a110c68b0da2 0x1c440e881f90142 0x1cdc0d183bd0dda 0x88c4c440a18dd2)) (q (w 0x1ecc050421b83a2 0x23c38940a18436 0x28422684591b46 0xef40d1821b03f2) (w 0x1cdc3828bfd03a2 0x28607486e90ec2 0x86e59a84ff0a4d 0x123410d80a10961)))) (q (q (q (w 0x2865fe87c303a2 0x154c6718be11b8d 0x1bd43778e1b0142 0x242c17280e917fa) (w 0x360460d816103a2 0x1bc0a1848d059e 0x1a9c21486128143 0x5863f383410c72)) (q (w 0x25e210dc5090c91 0x1f82111c6a70852 0x192435086130f4e 0x16a46fd84d686eb) (w 0x141c173851d0a42 0x306c6c084b3096a 0x289a23cc48d059e 0x305c0fc89850502))) (q (q (w 0x1c1416781cb011e 0x1a6c17245278dd2 0x1ed432486830a4e 0x115c70681a31ab2) (w 0x1f14228844d08b2 0x1bd45fe851d0a42 0x3a437487370dde 0x12341678c1b08f2)) (q (w 0x36046fa45279b02 0xb3c60d847917fa 0x385c3ae45cf891a 0x67c171833d0556) (w 0x10a42cb86390d4e 0xb3c20a855f0842 0x103c1e245e78fa2 0x12c40b085cf0bce))))) (q (q (q (q (w 0x1e3c6e687370a4e 0x2ff437486f50dde 0x1bc0a1847901d2 0xb3c60d8d810142) (w 0xa044c24161891a 0x1bd43ae81f91312 0xb94074833d068a 0x306c0b081d11216)) (q (w 0x123405082cf1b02 0x1147008b3a8143 0x422884d7007a 0x11e6000897902c3) (w 0x20f2293c65d0b89 0x18c44b645cf9692 0x189e1ab85e78cee 0x19bc34586b31116))) (q (q (w 0x356444980c110fa 0x32442a6845108ae 0x1c4e0928a7a8e0b 0x8b41578dbf0505) (w 0x1fc437c8023002e 0x156c23c879f082a 0x1c141bc8d250e26 0x23c431388568e0b)) (q (w 0x2172313c66f11e6 0x189e313882b1692 0x189c44088f310a5 0x324422884571ab2) (w 0x345438946278a9a 0xc0426b476185ae 0x8c00b822907be 0x1ee43b086490df2)))) (q (q (q (w 0x8a23c5c55b091a 0x325c37c8023002e 0x21f45b788589313 0x8b453dc2a7104e) (w 0x1d8437c8023002e 0x10544c482010f72 0x156c24684790f3e 0x141c42487050c4e)) (q (w 0x12cc25a84270a26 0x3422313c891091a 0x71c5cd47058042 0x2904415888110ba) (w 0x71c4fc83b29697 0x10459d49f9861e 0x135a5cdc1ff16df 0x1bb409381ff16de))) (q (q (w 0x18640f84b6f8e86 0x2fb6050884883e3 0x1e4460bc20107bd 0x1d2c3c28b9b1312) (w 0x1d2e2088db3078a 0x2cb436947918042 0x35642f286210c8a 0x32a426b4c2d8402)) (q (w 0x1bc2468791189b 0x135a3c8c0210142 0x140928c97182e 0x1f1c3e58b6f0f2e) (w 0x1bc24687910abe 0x2c823c8c0210142 0x11440b084d7019e 0x843c88161881e)))))))) (q (q (q (q (q (q (q (w 0x1bc0508627091a 0x144c52347918286 0x2fb43c8848d0962 0xde43898ac28f23) (w 0x2b0e0108ca9148f 0x1fac4e082af0ea9 0x7fc0fc862b1936 0xc1c1858caf05aa)) (q (w 0x6841cf4bed86f2 0x1a1c1258a4f0e7a 0xc046de87a70c92 0x8a415482af056a) (w 0x32a4009801f1382 0xde43898d2517da 0x1cf6313848d0ab6 0x2dbc3e3874b0abd))) (q (q (w 0x1e444484c79891a 0x50c03780a10e7a 0x19dc1b588468e7b 0x2132110ca4d0442) (w 0xdc411047919696 0x842a68c790e26 0x88607187911482 0x325c003874b1b51)) (q (w 0x84110820107b6 0x584010848d189a 0x2bda003c021091a 0x1d143b582ab04ae) (w 0xd2c5cd8da105aa 0x2dbc3c987051836 0xf7a0b0c021091a 0x1d843dc82218f32)))) (q (q (q (w 0x12340b08b4b800a 0x189c00384d10ab6 0x12c4289821c98f3 0x12343c880070d16) (w 0x1a5431380e30e7a 0x86408e806f0142 0x210c2e7881a800f 0x27022e7c513043b)) (q (w 0x173c654879194f6 0x189c39e854d09ae 0x12c4037811d0142 0x173e24682190d2a) (w 0x1d143b582570eb1 0xd2c5cd8da105aa 0x2dbc68487931836 0x1234003855b0f22))) (q (q (w 0x189c39e85cf09a2 0x47403780a10d2a 0x1c2ad8b4b0432 0x86403785cf091a) (w 0x12342588513043a 0x1cf408e80a10a9a 0x1e10c806f0d2a 0x1c0108c791899)) (q (w 0x4740508627091a 0x86403786950e7a 0x8760218c9a800f 0x173e1008c971406) (w 0x2840378627000e 0x1e10c8695023a 0x326a39ec2d51c21 0x47405087918042))))) (q (q (q (q (w 0x58426b4a7b8432 0x2842468a7b024e 0x86403780070aa6 0x213461b884682c3) (w 0x2cbc3244a7b907a 0x1e6c3db8781165f 0x135c0fc83df0f26 0x4940688c970e26)) (q (w 0x154c2468161000a 0x86403780070aaa 0x325c5018c9a82c3 0x8410080a1023a) (w 0x224a0b0c1610432 0x3ca5a5c85911e6 0x29ea5cdcc970086 0x2e6c5a5c2011696))) (q (q (w 0x144c28d87570e2a 0x28424681610962 0x15542a9854d023a 0x86403780070a9e) (w 0x2f845a5898882c3 0x12d4289851b08f2 0x28424681610966 0x153c2aa85530a9a)) (q (w 0x58610c806f000e 0x10842cb83991b41 0x7fc23c84d70616 0x2dbc3c98791024e) (w 0x154c08e80a1091a 0x58410c806f0a9e 0xe6601084af000e 0x312c3db87d70c91)))) (q (q (q (w 0x34438984d706e6 0x12341cc8005024a 0x153c2aa85530d2a 0x58410c806f000e) (w 0xe8417e86488733 0x1f5e5b182830d12 0x1c7c3dc8ccb1736 0x162428d8be10f3e)) (q (w 0x28424683990962 0x5842a78553023a 0x1bc34a80070aaa 0x1f5c4c443998432) (w 0x1e7c23c87b91996 0x12d42c4851b17c2 0x28424683990966 0x153c2aa85530d2a))) (q (q (w 0x1c0b0821900de 0x12d428d8dfc82c3 0x325c501821d0966 0x123400381610402) (w 0x1e10c811d0142 0xeec20f860112e5 0x1c4a0b0c5ab0ce6 0x1be40fc80d1165e)) (q (w 0x8763c080211312 0x105467187a708f2 0xe662a785550aa6 0x212c44381611119) (w 0x87465884d682c3 0x190431e8c1b1952 0x28424681611af2 0x1bc2aa8553000e)))))) (q (q (q (q (q (w 0x12341cc80210432 0x58610c80a100de 0x77638d874703b9 0x12340b08bd11121) (w 0xf459d4161800e 0x327c6d084d7008a 0xf7c26b43998696 0x1f5e2288cee8f73)) (q (w 0x49c23c874b09ad 0x864050806f091a 0xe0418f86a28e97 0x142432487b50f02) (w 0x9945fc4a039922 0x280c2ac88cd1316 0x34464b871303f2 0x135c228874b1936))) (q (q (w 0x284037848d1952 0x12bc0b08219023a 0x18c44d7474b8042 0x1b741c586d30766) (w 0x1be43d387609407 0x156c23c84150f42 0xc3c50188950ab2 0x216c446887f11b2)) (q (w 0x12343a5884b1052 0x1bc2a6811d0142 0x840b080070432 0x1e5c1cc821c8e97) (w 0x1f2c3e887430f6e 0xe66010855f0f8e 0x1d0e58c8b1302ad 0xc3c27c879799b6)))) (q (q (q (w 0x20a442d887f11b2 0x10a41cc898b1096 0x12343a5840f0822 0x86408e80a100de) (w 0x12bc0b080e3000e 0xedc14c89ae8733 0x1b7418781c713f2 0x22541878a028e97)) (q (w 0x216c446887f11b2 0x32442908b771096 0x1b0a3dbc4ff0a9a 0x326c17e89c119ca) (w 0x7fc3f887610c92 0x1c7c5cd879f0f4e 0x373433f85210f8a 0x13fc08e80a1091a))) (q (q (w 0x35aa3b0c21900de 0x1bc24684b109fe 0x29445cb47c78432 0x59c01782710136) (w 0xd745e7818305e2 0x1f1c20f884b061e 0x1d84414885b11b2 0x284037811d0f6e)) (q (w 0x58407180070432 0x12341cc84b10a26 0x5541fc85f084e3 0x16ac33b86010b36) (w 0x217442b89150366 0x1ede40e885510a6 0x21244138bcb10f9 0x10c15381f70f6e))))) (q (q (q (q (w 0x4740508ca91382 0x144c0b080e30a9a 0x4641cc855b0962 0x1bc138845109ae) (w 0x2b520b0c48d0432 0x19cc06f42718d06 0x80c3a38c9e8733 0x3cc64d871b0696)) (q (w 0x86408e80a1091a 0x2842e742039b12 0x5860b08219023a 0x173e0d881b91041) (w 0x2aca38dc74b0da5 0x5a420e8915090a 0x114426b811904ea 0x141c2a68c910892))) (q (q (w 0x214c290851300de 0x259c050883d020e 0x58424684b30a3a 0x47440e800710b6) (w 0x8043c547478432 0x1e7c3a5c9890f2a 0x156c33f8dcd0f8a 0x141c29084790e8e)) (q (w 0x123442d84b3096a 0x1c10c80a100de 0xa9c1d7474782c2 0x8c1ae838b045a) (w 0x55c02d82cb122e 0x6f418784b502a6 0x135c08c8125020e 0x28423c8c9108a2)))) (q (q (q (w 0x14840378507096a 0x86424684b31862 0x47441381610e8e 0x1b745ce478b8432) (w 0x206c4b1884d0f6f 0x12cc289878b1086 0x474050848d1862 0x58410c806f0a9a)) (q (w 0x2d0c1d9478b8e8e 0xc3c0d8838b06ba 0x1e2c4258829112a 0x1c10c811d0142) (w 0x11e43a547478e8e 0x12346e687c50f3e 0x1bc2ad85590142 0x1d2e290867f0432))) (q (q (w 0x58424688c7096a 0x1d1c2aa86270e8e 0x284037811d02c2 0x7fc3c841618432) (w 0x2f92313c7130616 0xe5c35347478a9e 0x1d1c21084290b2e 0x2f440108ca90c4e)) (q (w 0x284037848d0a3a 0x189e0b08219023a 0x141a581dd01e5 0x135c2288c9083bb) (w 0x1e9c10d855e8e8f 0x7e412587590f96 0x77464d80d1192e 0x77665484d708a2))))))) (q (q (q (q (q (q (w 0x93c35384291921 0x2c8c31381dd0686 0x32a426b84510406 0x47405084b10042) (w 0x864037848d02c2 0x1234654874683bb 0x1bc27f86270142 0x80e0ee85210432)) (q (w 0xcec34d8d130eb1 0x68439f82828437 0x86c1ba839f0d06 0x135c10dc3010606) (w 0xad41008c3308a2 0x270402182a9055e 0x12340ee85210406 0x58410c811d00de))) (q (q (w 0x1d8425841dd8c4e 0x7742ad8ac31a4a 0x864050806f091a 0x6841d141dd82c2) (w 0x92e1bb875c8407 0x49405084790595 0x1d2c648845109ae 0x14846188507096a)) (q (w 0x86403781dd0966 0xad410d4301891a 0x8b411482a9055e 0x35641808023002e) (w 0x3244228845709ae 0x30c428384b50e96 0x58424684b30a42 0x86408e806f03ba)))) (q (q (q (w 0x12cc67d84b082c3 0x584003889083bb 0x8ac01e84d6800f 0x86e694834682c3) (w 0x33bc20983891285 0xd2c67084d708a2 0x1a9c34185b90c1e 0x284037824f0d46)) (q (w 0xf0458f8219023a 0xc06003848d0962 0xd2c32480d11935 0x142434085b90b5e) (w 0xe26067874686eb 0xeca209c69714fd 0x6bc034447986ba 0x7f44fe822b051e))) (q (q (w 0x3cc6d3875f000a 0x1c0438c82830686 0x1e7c59183c10602 0x2f446188ce3082a) (w 0x12342a9854f0a3a 0x2c7c08e80a100de 0x582034c219000e 0x1bcc141845103f6)) (q (w 0x326c38a871d0eae 0x29fc4c5416181e6 0x58406883890cfe 0xc041e0834306ea) (w 0x123446384b11646 0x2c7c050806f023a 0x1a60348219000e 0xe042d7831f0d49))))) (q (q (q (q (w 0x14242ac8781043a 0x7e41008cef1962 0x2c7c0028c970e26 0x123400384b10966) (w 0x7ee10c806f08a2 0xc2c0e68e1f0455 0x7fc1a5804105aa 0x3cc64d87191836)) (q (w 0xf0465484d703f6 0x28424684b30962 0x7ee0038219023a 0x1f5a0fecbf91921) (w 0x49464b84d70402 0x1c58f848d000a 0x87610c806f09fe 0x104c1388e0b05fd))) (q (q (w 0xbfe37785af0c1e 0x368c1a3808f0491 0x1dc43b287090d42 0xbfc2de863d0dde) (w 0x116422b84d70346 0x1cec3e28451089a 0x1bc246834b0dde 0x474050851d163e)) (q (w 0xf040fd821d0432 0x19043504249800e 0x68c5138281060a 0x86c226845903f2) (w 0x1dc43e28759011e 0x1bc37787090e76 0x474050851d163e 0xf040fd821d0432)))) (q (q (q (w 0x16cc13885b9039a 0x23e24680070492 0x135c185845103f9 0x734047812703fe) (w 0x1c58f848d0492 0x1bc0fd84ff0a3a 0x7f46e0408f8432 0x2c7c10c806f091a)) (q (w 0x68c05e4249800e 0x1d7457b873f0347 0x1cdc0d182ba85ff 0x354398872b0ece) (w 0x135c18182ff0656 0x924228844d08b2 0x640e9804303f2 0x19142d38c9b0026))) (q (q (w 0xd2c34b860f0d3a 0x47405085c10b7e 0x86403784ff0a3a 0x23c25a81fb043a) (w 0x1c520d1c007091a 0x32a407984d71bbe 0x23c25a81a3003e 0x12340fd84ff043a)) (q (w 0x86408e80a100de 0x384a047c007163e 0x183c13881a39c16 0x68a0fdc6ef0b5e) (w 0x1a404741a38dde 0x16e41a581fa80d3 0xcec1a181a283f7 0xd2c2de863d0d42)))))) (q (q (q (q (q (w 0x7e41bb82908347 0x1d64141845908ae 0xaee37786f50f8a 0xaec0938a470e8d) (w 0x68c0e685b304e2 0x47424683c103f6 0x14740478007163e 0x87410c806f09fe)) (q (w 0x2a0c3aa41a380d2 0xe7c0d087390e5a 0x92422884d70606 0x74c02182a9056a) (w 0xd2c32285a71936 0x23c08e80a10b7e 0x86403784ff0a3a 0x12340d184b5043a))) (q (q (w 0x1a74003860f0d2e 0xb540b041fb80d2 0x183c0fd801f07c2 0x23c58f80a1023a) (w 0x87410c806f09fe 0x12340d184b500d2 0xd0c0b041fb800e 0x7ec2d88af90676)) (q (w 0x13fc10e81a3096a 0x1bc08e848d00d2 0x1c58f82190142 0x372c3dc4069811e) (w 0x1d72047c005024a 0xc2c0e68da10502 0xd2c51584d705aa 0x1bbc0938c1b03fe)))) (q (q (q (w 0x338c3cf8795011e 0x3772047c5530a9e 0xd7418783b31482 0x68e53d884a82c3) (w 0x31545bb85cf02c2 0xdc42288cef0ab2 0x325c38984d70402 0x15342468005024a)) (q (w 0x1cf45348d2682c3 0x7ee2d38a630402 0x21fc44a8a031119 0x8745208a34843b) (w 0x68c41385cf061e 0x86424681fb18aa 0x1dec10ec5ad0a9a 0x1d543bc821c8493))) (q (q (w 0x7342288da10502 0x28ac26b82d50616 0x49c60d81ff0696 0x58412487950dde) (w 0x12c41de83c1011e 0x2840348007091a 0x87610c811d00de 0xc2c0e6837f1965)) (q (w 0x306c0ff834b05aa 0x156c3d086ef024e 0x23c0b0821d0ab2 0x123425883c1077a) (w 0x86408e80a100de 0x212a0b0c069000e 0x736421881b1692 0x7ec0d1872f10b1))))) (q (q (q (q (w 0x154c2aa8be10f02 0x153408e80a1091a 0x58428980690b5a 0x68e003821900de) (w 0x47400385ad0e5d 0x7ee10c81610a26 0x372a10ec36518ed 0x1ebc51586291aa6)) (q (w 0x926003848d0b4e 0x47405081fb0399 0x58428980690a9a 0x216410c806f0346) (w 0x111466a861c82c3 0x23a0d1c1830d6e 0x123425883c1077a 0x73610c800700de))) (q (q (w 0x1bc24683c1011d 0x73428d80070432 0x74c5838af883f7 0x1f940fd84b5011e) (w 0x153c0e6851b0f3e 0x1c037848d0aa6 0x1872047c21900d2 0xccc2cc86af090a)) (q (w 0x73633786d90d16 0x12c41de808f1921 0x1bc2288007091a 0x1a444841d38432) (w 0x1884531882483f7 0xaee52686d30cee 0xd5c1298b01156d 0x1b6415d838f071a)))) (q (q (q (w 0x206c410882b0cde 0x1bc2a680a1023a 0x7ec0478393000e 0x58424684b301c6) (w 0x23c43e42ff8432 0x1a2c33781a28603 0x300c2cd41a386d6 0x245c0d9854306eb)) (q (w 0x6cc27c8a4a8713 0x13f41c484138db2 0x28465484d703a6 0x7ec047806f0a9a) (w 0x86425883c10966 0xc0417f8007091a 0x41c0d381a283a7 0x208442188810a26))) (q (q (w 0xaec1c78a3c85ff 0x209436c83330cee 0x1ff215dc81b1056 0x1abc0d9859f086e) (w 0x224c345866f0db2 0x28404782ff0576 0x144c27f8249023a 0x1c2d681fb03a6)) (q (w 0x212410c806f0a9a 0x291a0e9c2190142 0x1c1e083bd19f2 0x1c4c037855b0ab2) (w 0x8640b081d306f2 0x32a400f8b3483f7 0x12c425a8bed1ad6 0xde4692871303f6))))))))) (q (q (q (q (q (q (q (q (w 0x23c0e985590ab6 0x284037848d02c2 0x1a40038219023a 0xef46d88414800f) (w 0x2b6425984b101ce 0x6ac42c4069891a 0x76457485bc80df 0xe0410d82450d46)) (q (w 0x1ddc320864505aa 0x306c18587450f02 0x33bc02487a1082a 0x12c40348b53077a) (w 0x209c0918ae501da 0x1c24685530a9e 0xe2c23c408f85c2 0x2860d6830d0dba))) (q (q (w 0xedc1d9834f1261 0x173c1c586dd023b 0x244440e882b1042 0x286050887e82c3) (w 0x29bc3ae82fd19f9 0x1db410d86a50c1e 0x192437486f505aa 0x74e09185a707b6)) (q (w 0x4740ecc6dd10f9 0x524185819506e2 0x74c6848d0d0092 0x48c170830d0142) (w 0x12cc0738b5315b2 0x14244498859091a 0x2d4c1de84511922 0x123404781610962)))) (q (q (q (w 0x135a047cc7d000e 0x3bc42440a187ae 0x58660d8cc0823b 0x2f4461882cf077a) (w 0x74e24688291036 0x7ee413811d0965 0x20aa047c08f091a 0x20da10dc84d1682)) (q (w 0x1a0c3af4245800e 0x1a9c351827d0c1e 0x78c1788337135e 0x3274095812f001e) (w 0x2f441de84150362 0x1c46e8891091a 0x9142a7855301c6 0x1c6a124c8c7011e))) (q (q (w 0x2c940ec887d0716 0x926047854d0492 0x1bbc15dc2cf1835 0xef407482ff99c6) (w 0x2d0c5e888490782 0xc062a68b4d091a 0xc02199c2bb17f9 0x2c7c0b042498492)) (q (w 0xc4c3938839059e 0x23c003848d0492 0x586463854f0aa6 0x1534124c1d91699) (w 0xc4c41b416182c2 0x23c0b080070603 0x2212047c89310b2 0x2c720b0c0e3174e))))) (q (q (q (q (w 0x58463e43898ce6 0x586047848d0966 0xf060718ba71111 0x58408ec11d104d) (w 0xee4161838482c3 0x58446344798766 0x4bc03f800e82c3 0xea414f8c9d0472)) (q (w 0x19841c286d10dae 0xbdc1ad89af0cb6 0x7943398b711262 0x153444285f31872) (w 0x30821adc0e30626 0x464097865b1166 0x59c0c78191066a 0xb2416189310d26))) (q (q (w 0x6f418983af057a 0xcdc11143358716 0x154c2a78bd1066a 0x924448854d091a) (w 0xc4c2a6884901e2 0x92631c8cd88447 0x584122835b0445 0x1f3a047c893011e)) (q (w 0x231a0b0ca19066e 0x584178408f811e 0x295c17c41618ce6 0x172c2e486650c16) (w 0x5860f281608447 0xcd64b3829d10a5 0xd6e20784110abd 0x7ca047c08f10b1)))) (q (q (q (w 0x29ec60d866f06be 0x12c426b80690e0a 0x39c071848d0246 0xc340348a7a83e7) (w 0x1a663e882703e6 0x1a415d8bfd1b91 0x154c2a788c7091a 0x2d32034c54d011e)) (q (w 0x367442141f38db6 0xc340f943a981c6 0x31f42a683a903e7 0x367441045b18b5a) (w 0x16b407185b101de 0x23c24680690966 0x16c649883ae80d3 0xb640d585bf91be))) (q (q (w 0x38c17882f503be 0x36722f9c8c7061a 0xd7c2f9462781c6 0x1234034821b0cde) (w 0x2122034cc7d011e 0x153441380ef03e6 0x7ce04788c718fa 0x7cc10d83c10965)) (q (w 0x1a62468c7d00d2 0xbd41d882d91261 0x7ce337835f05e2 0x252423c83531261) (w 0x86e18986db0362 0xe141d8c931076d 0x11e41b18353076f 0x86c12243c18db6)))))) (q (q (q (q (q (w 0x3a2f9c08f00d2 0xbc416d812f03c6 0x2c9434bc2f5193a 0x20ec189866f06be) (w 0xbfa352c1b1000e 0x3c424684b1077a 0x78412142ff81d2 0x2fa368c313172e)) (q (w 0xb241838817051a 0x1b442108119054e 0x1b4045860702a6 0x105437e87110856) (w 0xaec5fe86e90dda 0xbfc44484b1059e 0x38c07880e906ca 0x20ec189813b091a))) (q (q (w 0x6c42a78553000e 0xa3646386a5109a 0xecc0be83311261 0x38c1b2854311ea) (w 0x22040e38a410626 0x30e434786b085ff 0xaf41b4893112ae 0xcc6337835f1c06)) (q (w 0x20ec14682ff0965 0x1c24680690be6 0xef46714069811e 0xa361c78252811f) (w 0x311a034c06910b1 0x192c49342ff8d16 0xcce246833286d3 0x29540a48d0d0ddd)))) (q (q (q (w 0x17ce199881b01ce 0xe8437781270ed5 0x1d72352c3770e26 0x17cc20a46b196a2) (w 0x154c210858b19c6 0x9222f9c0210a9e 0xd0415d80e9059e 0x2b3441481d31036)) (q (w 0x153c2a980070be6 0x74e24684b1118e 0x1a94124cb230d61 0x1a9a358c8390be7) (w 0x33ec32486890c1e 0xe5c10585dd0eba 0x1c4c64b837706e6 0x1d3c079800505ae))) (q (q (w 0x154c671879f0e32 0xe2384c0210a9e 0x16e40ed47118122 0x338c17286390e8a) (w 0x1a9c35184290c82 0x1c6e41c882d0682 0xccc35282491095 0x231c24684b10042)) (q (w 0x338c20a879f0493 0x153c2a984210b16 0x135a2c5c48d0962 0xccc352cca90e12) (w 0x1cb61a086a68e13 0x35e435383971175 0x844258ca90e5f 0x1cc624684b10852))))) (q (q (q (q (w 0x338c3cf86a50d61 0x1ac6010854f0aa6 0x1a9c1cb8ca91175 0x10842148d790b2e) (w 0xc44358c8390d62 0x1234258802105c2 0x50c35847378276 0x12342588021000e)) (q (w 0x135a358c069118e 0x359c0a486f90082 0x1cf6246819b01ce 0x1cf441486a50be5) (w 0x154c67184150f3e 0x123425880210a9e 0x20a40b088228e8f 0xeec1de8421159a))) (q (q (w 0x12c407180070e8e 0x1ac403488c7091a 0x17cc448416185c2 0x231c24684b10042) (w 0x1c671879f0d4a 0x12c4010854f0aa6 0xb8403488c7091a 0x1cba352c1610276)) (q (w 0x1cbe24684b10852 0xe260f286070711 0x327408c872f110e 0xef42108597032a) (w 0xeec46380e30d4a 0x1ac424680690962 0xb920b0c16105c2 0x1c2420a46a58c82)))) (q (q (q (w 0x12c4010854f0aa6 0x1f4a358c13b091a 0xc24382837706e6 0x464382c4d71186) (w 0xb3c3968815010a 0x10a439880e90576 0x162c2cb819d0d62 0x1c6c071855303a6)) (q (w 0x12c4463802102c2 0x2160038069091a 0x165c4148ca90e5d 0x1cdc3a38421159a) (w 0x12c4010800705c2 0x58603488c7091a 0x10543cf87090491 0x153c2a9800719c6))) (q (q (w 0x231c24684b10042 0x1a40b081d30276 0x3a4246870483a7 0x1cb44484249859e) (w 0x108421485970e62 0x1234258816103a6 0x2160428069118e 0x2b3439e84210829)) (q (w 0x231c24684b10042 0x74e0d38c9c82c3 0x31322c5c19d102d 0x374468446b188a2) (w 0x32ac5918d0d0282 0x284a0a0c48d09ae 0x28645bd4705871a 0x1bcc1bb830a8e13))))))) (q (q (q (q (q (q (w 0x3cc64d87150092 0x17743af87b48e37 0x325c32483770b5e 0x1c6c398c0d10e26) (w 0x1a046558ca909ae 0xa7239bcc910a12 0x1f342f947478366 0x32a42af872f0f92)) (q (w 0x12c4208840f0042 0x29bc684440f891a 0x5241cb830b0092 0x93c65581418282) (w 0x1ac22f9cc910a12 0x231c24684b10042 0x1cc40a0871a8d63 0x93c6558ca909ae))) (q (q (w 0x1ac464885090d02 0x12c401082e1010a 0x1a459188c7091a 0x4ec35887368283) (w 0x1a420781408d03 0x50646382e1010a 0x224238dc6031775 0x16e466c41418282)) (q (w 0x1cb41a0863905ca 0x12cc07482bb059e 0x17ca397c48d0962 0x1ac40738b530246) (w 0x12cc25880211036 0x1cbc3408069091a 0x12c40108085000e 0x504591848d0966)))) (q (q (q (w 0x1cb420745f380d2 0x12cc04285f30852 0x103e24680690962 0xe722f9c4f918ad) (w 0x1a061728cd904ae 0x135c358c1190be5 0x123464884510e63 0xd6c43f80071072)) (q (w 0x177410547378fa2 0xc1c18483770e97 0xcfc3ae476189a2 0x1d8439847658672) (w 0x1d4439b85090c92 0xb3c41486f5037e 0x3bc07483330576 0x103c41c884b10fe))) (q (q (w 0x840718085000e 0x1a40a084b30962 0x3bc4214085891a 0x1a9435141419042) (w 0x582398c5b9081f 0x21f20b0c5530a9e 0x584042868b1196 0x5864498069104e)) (q (w 0x135c3b083731be5 0x32a400280d10e26 0x1a5400380d181e6 0x231c01082e1010a) (w 0x1c642a785530f3e 0x12c41de8ce30e9e 0x58409d848d00d2 0x1d9e1b58b608e6f))))) (q (q (q (q (w 0x91446380e3110a 0x1cde0b080850e6e 0x13e40d98aef0839 0x13e40e6852f0a7e) (w 0x1c41d88350db2 0x1cdc0b080850a9a 0xdac0d38696839b 0x21407183110cde)) (q (w 0x231c0b085ad039a 0x196c1c78a4c839b 0x19bc5b082f706ae 0xe3c5ac42f783ca) (w 0x20ec58188348d2f 0x1aac2e6476d800e 0x7945b082f71432 0x21e217bc3110cde))) (q (q (w 0xbde18882f70e8e 0xbdc44481e50e11 0x19bc2a6876d0622 0x12cc25883bb01c6) (w 0x2142468737039a 0x12340fd816182c2 0x24c04a861c839b 0x135a0fdc1830d6e)) (q (w 0x54608c815118ca 0xbde33b838f194d 0x342384c4810195 0x105438c874f0666) (w 0x154c2468ce30f3e 0xef444247378a9e 0x8434a80070e6e 0x4ec24684b30962)))) (q (q (q (w 0x1d1e0348085039a 0x21c15d81190491 0x123418a882d100a 0x6740ca80e30726) (w 0x1ec1f3800e8edb 0x107424080a9080e 0x10723bbc16502d2 0x9d449c85370152)) (q (w 0x204c04586070eee 0x212415d82490232 0x165c0ca819d0eda 0x1c39b841f0842) (w 0xeec07186950a9a 0x123425984b10042 0x5840e685530276 0x9263a38069010a))) (q (q (w 0x20d239bc4131085 0x17cc43e44138826 0x11443a3c4d70232 0x19243b087468edb) (w 0x104c3b68c910a12 0x38c042854d000e 0x1d4419987d106b6 0x12c401082bb0dea)) (q (w 0x69c24684b301d2 0x7341248069059e 0x7340b0854d0e6e 0x1072034c249010a) (w 0x1a44494085936e 0x5246868b3880d3 0x20a40b0c12301da 0x5860b0881c839b)))))) (q (q (q (q (q (w 0x58441380ed0e79 0x13fc28981cd11e6 0x2f8428d85890a3a 0x216a0b0c0690aa6) (w 0x44329835d01a2 0x3274095812f001e 0x38c41c81a70622 0x2d8441b40d18276)) (q (w 0x69c1b581cd8346 0x12340b080d101c6 0x1e7c28e8513000e 0x1c7c3a9851b09fe) (w 0x3462a9806917c2 0x9a0b0cae5104d 0x27c40c8829700a6 0xd540b88091071e))) (q (q (w 0x1fc0f186530072 0x3274095812f001e 0x20e41888107034e 0x41c0d381cc804f) (w 0xeec0b0802706d6 0x1c24680d1096a 0x1a428e85130a9a 0x14e2468b52804f)) (q (w 0x11442468b53104d 0x1a429084ff1922 0x58630385c881a3 0x2552068c0d11121) (w 0x9c03485130182 0x34601380d10d16 0x21fa0b8c1070539 0x68a0e6c8391afe)))) (q (q (q (w 0x38c0e684130ece 0x32442908427096a 0x144c2a68007091a 0x9c0d3806909fe) (w 0x327441a41cd81a2 0x5a427c83748493 0x144c2a6829784ea 0x9242288bf30232)) (q (w 0x4640d38007020e 0x1a40e6845117e6 0xe7a013c0d1004e 0x79438d40d18676) (w 0x148464841cd8ce6 0x114403484ff0a3a 0x9c424424980a6 0xd441b083b6804f))) (q (q (w 0xbfa1a8c6dd08f2 0x52217fc6d906b2 0x147443e405d80ba 0xc9c5d0435b80d2) (w 0x12d401186ef0e26 0xaec167833305d2 0x2f84193c735091a 0x13fc2a9851b19c6)) (q (w 0x37821b0c02700d2 0x59c12943759ae6 0x60c0be8093076f 0x2ff425a441386b2) (w 0x32442af84270fa2 0xc9c3de447989fe 0x13fc23c8db90f86 0xf02193c48d0576))))) (q (q (q (q (w 0xd8419343c18626 0xd6e013806906b6 0x17ca1a8c1ad06a1 0x13e46ae436181c6) (w 0x1c3db882e88f3 0x92441381bf0a26 0x14261ad854d00d2 0x13e40ad831310b1)) (q (w 0x114426b81190116 0x12342c284ff1922 0x92441381bf0a42 0x1426284835b00d2) (w 0x2fa38fc249104d 0x336439bc25f04ae 0x1b438f8a6b135a 0x38c07886e90dfa))) (q (q (w 0x20041728c11024a 0x113422c834109ae 0x924648850908a2 0x1a427f80070a42) (w 0x123415d835b0b0a 0x1922124c027059e 0x92419345098e96 0x9c1ad858500d2)) (q (w 0x1a60df8170804f 0x189a0b8c1670b61 0x7940fd42499bce 0xdac17a82f10cc2) (w 0x9c44941fb8cde 0x165402d8d96804f 0x359441343278296 0x12344c184b286b7)))) (q (q (q (w 0x189e013835a8b63 0x312238fc13b0b61 0x231c0718593032a 0xc4c39ec89d0232) (w 0x16cc70a86488e8f 0x8c165874b8df2 0x1d864858801096a 0xb3c045815301c6)) (q (w 0x86c0d8892b1096 0x227408c8125024e 0x1d1c28e8313091a 0x86e0138627048a) (w 0x33423a3c1a71255 0x5a413a47678af2 0x86e10d88588edb 0x1d2a3b0c2cf0ec1))) (q (q (w 0x12d417482e703ae 0x112c3d9847a8e97 0x16c40ce8bfd0842 0x164c463858f0962) (w 0x227424684d3008e 0x20dc3a388488b63 0x9c44e80070232 0x2ac02c47778c4e)) (q (w 0x14744484059841a 0x4ec013821b0b62 0x6746e140ab8c4e 0x3c404386ef100a) (w 0x1d8418a81a701c6 0x4641c98007024a 0x227402382e10a3a 0x16c43bb848d09a6)))))))) (q (q (q (q (w 0x189c09d80270436 0x60c15f8358810f 0x1e062438095019a 0x1e0420e85790ed9) (w 0x67404581191026 0x2f846e18449032a 0x38c0788bfd0dde 0x147428981250ec2)) (q (w 0x1234269889d008e 0x9c10d85b10eee 0x21c05586270276 0x2ae013889c810f) (w 0x9d210dc0e31891 0x1d1c41a427582ca 0x41c2b982968ec3 0x4640038761034e))) (q (q (w 0xa5e38f8513113a 0x212238fc4f911b5 0x9c0438627052e 0xd860d98360852f) (w 0x164636c85730b21 0x1d2c3b0c0230595 0x16cc2d4476d85d2 0x8c34d85190c92)) (q (w 0xb9c25984b509a6 0x16e416545a99216 0x190416980230d42 0x123417382eb096a) (w 0x95c05f82028b67 0x115466c806d04be 0x30443e289ad0896 0x1ce4167872f05ca)))) (q (q (q (w 0x3c437686ef0dfe 0x12341a085b3019e 0x80e023813b000e 0x97e25a876d0965) (w 0x115666c83390eb9 0xed22d9c08710f9 0x1a6e4fd81671262 0xbfe2a1869705fd)) (q (w 0x94c1358dd70305 0x27ec0b38169076a 0x1a5c0c786d308de 0x1b742b9838b11a6) (w 0x227408c85f3105e 0x6fc0718027000e 0xe2135c5b30c4e 0xb3c2d446978132))) (q (q (w 0xa5c0438027091a 0x1d2c66245a984d6 0x12cc25a802304ba 0x2274092890b05ce) (w 0x9ac2d482cf0576 0xa5c0138007091a 0x68605f81a084d7 0x20e436c857305fd)) (w 0x46400382030be6 0x123426981a701c6 0x9c135889d0b66 0xbfe3138087052e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,57180443811881),(5,1040455223477985427),(14,8412530502476195242009),(18,22542136057863),(19,567510734029381717),(20,69823768117495883099472025),(26,70126110225840184721842312),(27,604186074354943536044875022504),(33,468396903785209861),(38,9076843046387410083975),(39,9408979019154983493822),(41,47834460635161),(44,7305698876042572267655),(46,144128933447737351),(49,103592138285064197),(52,1013411083376205977),(55,1318976),(61,936832844864536709),(66,1148538865353081036),(67,9408406988326034923605),(70,468430992672219143),(71,119687382821052574121762885),(78,1013428677844189334),(79,68725181653069),(80,109407246106646),(85,567510733492494358),(88,12081062043),(89,69825498669118),(90,3350807),(91,77380587377133459514589332),(93,1837529677708247086),(96,141304359002208),(99,62870636553997930703454343),(104,562985691710447648),(106,155037179535383),(109,7969822190145161552008),(111,1098984424098644121),(112,968371786755506323),(123,68725651152941),(142,98966247743509),(160,8264952076524132671509),(161,756661917842055193),(168,574463422419562005420531441746),(176,1062975419295539364),(182,1126021967399051411),(184,58337681405931763667304603),(194,1004423675800354956),(208,5841571674519511303465231395684360),(209,77078356079875580388180116),(215,436884902143926289),(221,8560320698775009263749),(224,563003286044188704),(230,1040457421158785193),(233,815244451555491988),(235,454892702778163205),(236,141304358510688),(238,30226540096645993136242764),(244,101167217877125),(248,76473302878739515617616004),(249,77078355922229802220986516),(250,8523422683936004055175),(253,626464157587698287280705929361),(254,29017724957491957525372972),(257,25424020978107518129234465544296898583),(266,74357498236005667501834374),(269,6789163015433339715605),(270,77380587534779238487163028),(272,1824013929413140486),(273,4949482416687471111746799344263260),(281,382843355748802580),(283,73751411787513494880026761),(290,92365956767829),(292,1139534415682609173),(293,1819489987813916716),(295,68725584339004),(303,2555890644882552419282756357472262),(307,572025876515348512),(308,9445881501854723408032),(309,9408406988325363818560),(312,68726054076475),(314,67103500276664414485250195),(321,1819489987478298665),(324,3355828239),(326,140200551858348),(331,9408406988325363818548),(333,105014636109975),(334,8301863588420205617300),(336,10256777048638680662034),(337,77380661420849021262217422),(338,16040902799),(341,1783457341564592145),(344,1139532214645293120),(345,222853690697250030531020988462),(349,47834259169287),(357,30226281806164425760096260),(366,76473634987712128386293907),(367,9002857884217016221747),(376,846777897163456660),(379,1148555359436914863),(381,1022420481855627428),(383,9408406988325363818517),(384,106115288473640),(402,108312969494662),(403,534849946030915780637762986004),(406,1040455223679320279),(407,9298023808193998979227),(408,633901772974109455108250345632),(409,1842020082055028757),(410,58035228504513785098928192),(421,3837314625581896466439),(422,309514329740850469239978655765),(424,1148541612991119529),(426,12685058222),(427,139100905971886),(428,16980091054),(429,83569192656981),(432,1013402835159793685),(436,1112492474403037332),(438,3837377684774584754217),(439,292766963879641105),(442,47834460266516),(450,140200686117036),(452,8449491592453157101716),(456,76774980764684476340158606),(458,3837107435809445961735),(460,1031430429688086681),(468,76472970675216597427585045),(472,77378373754334915199312032),(475,11678351515),(480,9408978994411810848921),(481,76472417268391341102235800),(496,37782953708079925550268453),(519,563000534983155748),(521,9335043388883304874129),(522,224306412503116),(541,1153060606586691772),(554,67128042189046841967775577988491526150),(557,69824827482127),(558,14429642884),(568,1071978770998018193),(572,8302034753243592204433),(587,69826370846779),(593,8560158544446727987336),(594,5071211541165059919798140304507026),(597,3837377657284981891077),(608,990910679573102740),(610,1031443076219551892),(612,9261364524272049627284),(622,999917878962077846),(625,140202229817479),(627,1013428127954239648),(640,959372835650085017),(642,130857387729111),(643,52232909922324),(644,5963330505628775702391204922843142),(645,56631627014151),(646,4685896383670841393178),(647,122610379243724),(657,3542193746401240399948),(659,9261364533069216522436),(660,12839492372788973043793),(674,571992890025566240),(680,1783495277937418316),(688,9408947493957323702462),(707,572024229395554336),(709,9371594577066536214561),(710,626466576951970530032676773913),(712,1148557008301686937),(728,29319919527919615061008408),(735,58337607609948269775757472),(740,1062977070777794724),(743,106113677393944),(748,4501505510174121058354),(755,9408979015306290380975),(759,1071984270166769830),(761,8301796029477522948244),(778,98967322140813),(787,684616419572899925),(788,3837377684775725842509),(796,563000534513369133),(809,846777897163497605),(832,2028401911310838193864330094723078),(836,14905536733288342437946),(841,140204578291884),(843,7564047865917767483525),(845,77378373754328317122838683),(850,67623992074276),(856,8301796029477522931735),(858,1153060608667254972),(860,382838957635182617),(868,69825297096763),(872,574473396352879371023644041352),(873,1153061708313116862),(874,125355601207437),(884,213856219611140),(885,572010484829167686),(886,216055242866692),(887,218254266122244),(888,414377898519330836),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,31435797989182994966487072),(896,3252489),(897,3350793),(898,1148555356550946994),(899,27491079413798),(900,7637744768020833747080),(901,7969952807730374049939),(902,9445872497403442266260),(903,127008023158934),(904,7231862348606625349765),(905,5838979091),(907,225202523840102409),(908,3252501),(909,9003051565391419875492),(910,3318037),(911,1013411081497002120),(913,1108004270019068039),(914,25994192743172843956649988),(915,833250047998459944),(916,118761551667347),(917,3186971),(918,563009333223759925),(920,37782953708079374922121269),(921,3318043),(922,3350811),(923,2951681734118866010120),(926,455613017218039246647708016725),(927,3318049),(929,7969822190145161560196),(930,3252517),(931,99517144965270),(933,171522918010841304290395776262076853534726),(935,3252519),(937,3350823),(938,216057927548972),(939,213861052039244),(940,217707194990636),(941,216060075294796),(942,222105241501740),(943,224854020571180),(944,247613700556319662654749818886),(946,1819489987679658030),(947,17114587340),(949,3288719382),(951,50583642480708),(953,174276485693484),(958,1783461190794854444),(960,626464158362407490232370995336),(961,3984965149811403989012),(963,5192923322692562900758818080989252),(964,3252549),(966,3318085),(970,3252551),(971,65289115531164275298214036),(972,3318087),(974,220458121805900),(975,222657145061452),(976,217709342736460),(977,14942268070955837972498),(978,572024229395554366),(981,572010484829003801),(982,33539064479766),(984,3318097),(986,224307217989731),(992,3318109),(994,1783494178157273166),(998,3318111),(1002,15053110685878018850874),(1004,14631403599),(1005,127008492937429),(1007,69218973125734253294755900),(1009,53332488609824),(1012,3984965149812410720297),(1015,3837377668281373466665),(1018,117111210000518),(1019,1139534415078260870),(1020,1148541615004664012),(1021,140202833862860),(1022,77380587633871626778149068),(1023,77380587534781988810170516),(1024,4026966036),(1029,1824027674583752780),(1048,69823350833184),(1056,1040432680804884615),(1099,463924093772251215),(1100,382835107532316694),(1101,69827377741886),(1102,51682885672982),(1103,563009333223923780),(1104,69825297276990),(1105,3689691126247949672454),(1106,8523332619641111781512),(1107,77077323026176458423279776),(1108,382828510462550021),(1109,46733271146521),(1110,9335097462319832735908),(1111,9408812373322977894598),(1112,468430990793293846),(1114,8560329680133324923046),(1115,47830903496724),(1116,1153061708313116883),(1118,15101321420),(1119,51682885484569),(1120,8449437547607555735699),(1121,4161183766),(1122,9445881522748330311893),(1123,50583374045204),(1124,1148536666665402521),(1126,69827377725500),(1127,84122774159492),(1128,10268893316),(1130,9002984002601855647877),(1131,972894631594729605),(1135,12953575596),(1136,7969862735735947444360),(1137,495453140528439366),(1138,534845713204365852970920181800),(1139,1139529467276443796),(1140,9408979022452780179644),(1141,8302025742199402438809),(1142,51682885673030),(1143,192970331111500),(1144,9408979022453115945148),(1145,1148557007965921461),(1147,118761551667348),(1148,1044961022799683748),(1149,7932820611758193541265),(1150,119307280056406),(1151,53332421550148),(1152,977386682524008512),(1153,9003074083391570215081),(1154,9076843046387410722982),(1155,1040450275608510614),(1156,69827377872990),(1157,3557064724),(1158,572017632124526614),(1159,118210855846020),(1160,833265441161150488),(1161,9003002018649834406093),(1163,1144033612632408160),(1164,69827377872958),(1165,9445881522748867313852),(1166,122060287959175),(1167,69827176415297),(1168,8523395679932774531204),(1169,69823350849574),(1170,855768601864618126),(1172,3173069677454721859588),(1174,828746454143238280),(1175,1044953874564694152),(1176,106115355779241),(1177,7969822190145161461893),(1178,119688342177844645083955253),(1179,990910679573176468),(1181,76473782561661419192287373),(1182,1153061709319676085),(1183,139104663273524),(1184,84122639433780),(1185,3320765255823988736044),(1186,1098981675520925843),(1187,9445872513898734166197),(1189,9335097462319832473764),(1190,15435898981),(1191,9335065929424987136153),(1192,47834460618772),(1193,201766424133708),(1194,1153060609606779061),(1195,77380587606836832189685934),(1196,972861642084778119),(1197,3252503),(1198,945853788350218387),(1199,604181237950540163048856125588),(1200,69219120699700039325655188),(1201,6641553030194527731764),(1202,468430992873914404),(1204,1153060607592603709),(1205,4095636601008770613294),(1206,9408979023553500029150),(1207,3320765255821304053764),(1208,2140029502323630850052),(1209,76171329691790631067287748),(1210,130300517498940),(1211,4026966052),(1212,3689754181594427990020),(1213,14967038156),(1214,572010484829143110),(1215,16980336855),(1216,76473561146694288360972484),(1218,4161183782),(1219,604186074354943536038968729682),(1221,69827377856604),(1222,69823350874150),(1223,572010484829044761),(1224,97311141625888),(1225,140750441873584),(1226,1153027620231151800),(1227,184665178586136593),(1228,563000535318700052),(1229,201764276387884),(1230,563017029805252677),(1231,81919790981188),(1232,1040433780048076967),(1233,46732801245209),(1234,563000534983155732),(1235,4612100396326712680473),(1236,468430989384081446),(1237,563009333223923732),(1239,106115557138606),(1240,563000536661000252),(1241,9261364506677514371220),(1242,1126021967399051474),(1243,140202498285778),(1244,563003284902903825),(1245,382835108740366361),(1246,117112149426308),(1247,69825297104947),(1248,468400752277233669),(1249,9076798001593969074199),(1250,7121298999747529801873),(1251,81915763957782),(1252,1153061709319823535),(1253,119861197504711),(1254,3557081110),(1255,47833453740054),(1256,454896551270432809),(1257,238708374114467845),(1258,990895282853150867),(1259,9371909852130196578344),(1260,141304359002176),(1261,1139529467276443801),(1262,990912327162527892),(1263,81919790981202),(1264,4649007398023202455628),(1265,1013430876867526816),(1266,9002984003701568995476),(1267,486445941139071012),(1268,9003002017000365129797),(1269,4058752127208035762198),(1270,563003285440167968),(1271,604186074244249544311061151885),(1273,8117414164280642797713),(1274,77077544414117043620905126),(1275,69826371084375),(1277,12953559214),(1279,562985690770808864),(1280,38387490413869084560539692),(1282,9445746396616225038496),(1283,9445872500154570481824),(1284,9445746394417134698656),(1285,972878685320454277),(1286,972894630654935133),(1287,846777897163456665),(1288,9002857885867424759941),(1289,1126004373065261234),(1290,990895284665188500),(1291,1148526767771533412),(1293,9408852906269715513494),(1294,15301681193),(1295,8301827554674377605256),(1296,1040453574210543766),(1297,109407715909714),(1298,8560329700476370092167),(1300,8117414159882596286597),(1302,68010194880076613185478804),(1303,1108004270019068111),(1304,55528894308372),(1305,9335065929974743187604),(1307,139101174472878),(1308,1837538475210555468),(1309,972891881875767367),(1310,9445881518899099713708),(1311,1044953874766020741),(1313,4612172464368527310884),(1314,3136320334185749331972),(1316,130307430383781),(1318,9445881522749001416894),(1319,4575067281746565644332),(1320,106115355779217),(1321,4575211414528975290444),(1322,218254736023556),(1324,77380661434351023514378446),(1325,42041784839208411259169566986350002321),(1326,8191327264457340993574),(1327,9261373529272213880982),(1328,141304223744064),(1330,101716101103681),(1331,1148555356550946997),(1334,139654017458350),(1336,14429888659),(1337,549493036112388155),(1338,1842018978986401800),(1339,292768063793922070),(1340,31435871794158843363450912),(1341,76472749255711231345950772),(1342,4160954387),(1344,81919321194564),(1346,549493036985049138),(1347,572010485097603104),(1348,8560081976655522889765),(1349,47833453936665),(1350,140204712845505),(1351,1139531666433941652),(1352,3837386691975785865248),(1353,1468220762757849127),(1354,4021840609817492029444),(1355,10805051408),(1356,269901155104287026273338302525),(1357,1139548160517644476),(1358,468430992672604201),(1359,2361457992901419450412),(1360,9003002018649834406069),(1361,1139529467276443829),(1362,1148536666665402575),(1363,1139529467276443853),(1364,8523227183),(1365,68726255427661),(1366,27490542338055),(1367,936845490254913669),(1368,9408979023552426025150),(1369,557140121031340012155456602132),(1370,56629211316271),(1372,6494033124651959386247),(1373,56628204453895),(1374,1787956542407122948),(1375,255033179362054345897000714244),(1376,1108007568553975958),(1378,486445941273698340),(1379,30528771529027799841030148),(1380,4648867771589467684908),(1381,4648867771589669011500),(1383,292766964148076561),(1384,1148538315999994054),(1385,722988418740655753939327975428),(1387,972895730905170070),(1388,454914145603756037),(1389,68725651243067),(1390,9408965508355497582782),(1391,69827176046639),(1392,563017030878896181),(1393,76473560971029160861778068),(1395,69823350931488),(1397,9002857884217955917977),(1398,9445746397715736682656),(1399,1153045214162182304),(1400,4575283472122610548785),(1401,84122438541444),(1402,65288783476248604302295172),(1404,3984965149810598518789),(1405,405368501919383568),(1406,4685941425713019625513),(1407,7969822201690503454853),(1410,122601385640006),(1412,9335065929974743072916),(1413,83019436843093),(1414,99517815898244),(1415,3099287203109908037636),(1416,7969822190145161461895),(1417,84122774061188),(1418,118761685311583),(1419,495453140528439343),(1420,7969822190145161560199),(1421,4575283473772683313201),(1424,3689691126247949647876),(1425,68725651284027),(1427,9003002020299101733012),(1428,10268876934),(1429,37480722140567033904218156),(1430,12818202662),(1432,486445941273698372),(1433,184724061036560),(1434,468429892825489444),(1435,12147925126),(1436,2515249074903823188992562502352900),(1438,140204712829121),(1439,51682885648409),(1440,414377900465627161),(1441,141295700901952),(1442,69825297104955),(1443,125908847091925),(1447,1031448024491663570),(1448,563000535318634528),(1449,47834259308569),(1450,436884899660742676),(1451,67076786634805),(1453,120960776315013),(1454,9445872513900345000129),(1455,1148545463832297679),(1457,53881573187643),(1458,8523368657784919343254),(1459,139104060448961),(1460,7969862735735947427976),(1461,7969822195092963901588),(1462,972883633726759060),(1465,9445872510600803426485),(1466,1148557008569901229),(1468,1062977070777933988),(1470,66498889919009148279898245),(1471,1013394038865428625),(1472,69827377741889),(1473,9076798002144061571207),(1474,130307430326444),(1475,562996687028002841),(1476,9076798001593970114695),(1477,1153045214564942040),(1478,572025878663061569),(1479,139102651064525),(1480,11207688214),(1481,141302278127743),(1482,77681453772958617790742664),(1484,7969714099905612644487),(1487,9408884439714383601799),(1489,15101255815),(1490,8302034753247350726816),(1492,8302025731202339782804),(1493,8449437547608159887508),(1494,184665178586120209),(1495,1031445275444158612),(1496,1031445275242569881),(1497,9445746396616225063065),(1498,9003002018649833898131),(1499,16913375373),(1500,1031443076219043987),(1502,8302025743848535875744),(1503,69823350931504),(1504,9445872495206566863053),(1505,69823350849558),(1506,69823350874134),(1507,562985691106394148),(1508,127008022667411),(1510,1062977070777794597),(1512,563003285440184388),(1513,9076870068535266394247),(1514,9076798003793396162710),(1515,1108005919353659542),(1516,125908376821907),(1517,7969822190145161576583),(1518,1148557009039925461),(1519,7268845915344198615188),(1520,1837521980522930254),(1521,7969822195093433688214),(1523,4612122903329531928601),(1524,563017030409134125),(1525,51682885287958),(1527,139654017433777),(1528,8449455565305607004329),(1529,47834460635158),(1530,9408911461862038323398),(1531,1837528577726980174),(1532,4685878361574743728172),(1533,1148541614467588280),(1534,1842018980395655174),(1535,563003285440069692),(1536,8412706195644597207193),(1537,15101280465),(1538,77380587633871626241040558),(1539,1139532205316579349),(1540,2535603286540910613948541442342918),(1541,14832804046),(1542,563017029805056045),(1543,7859182271294763901076),(1544,418881499220639797),(1545,9445755388970327834793),(1546,9003024536647971258573),(1547,12027628455864977121286),(1548,15053110685878018891834),(1549,47834259144711),(1550,1468229559052197894),(1551,122601385639958),(1552,631424986976139899957829845014),(1553,77380587377133459514589337),(1554,9335097462319832539309),(1555,9445602264933595422873),(1556,125908511531156),(1557,9335178535359059173437),(1558,77380661294670157846200361),(1559,572025879535558743),(1560,563003285574426644),(1562,828755250437603476),(1564,1031430430090764457),(1565,7859182263047822712980),(1566,1031445275242807444),(1567,9076843046387410346119),(1568,73753035317191154398240964),(1569,130307430383757),(1570,8744783632612264771732),(1572,6789163015433339715732),(1575,9445881522748867125436),(1576,9261364524271848161428),(1577,9445881507354093748384),(1580,139105066983577),(1581,9445746396616225054880),(1582,572011034853392434),(1583,4685909891720273322016),(1584,114905475432480),(1585,436884902009765913),(1586,1044953873960206407),(1587,4612122914324513988628),(1588,9002984003701568602245),(1589,139102651064468),(1590,9999654948),(1591,59380540940324),(1592,441397847687389234),(1593,1153060608130326709),(1594,463926291520200745),(1595,77380587534779238151618708),(1597,56631627259945),(1598,756688307261988949),(1599,1010197459141419770583825326102),(1600,56628204609558),(1601,2990417),(1602,1071983716921057446),(1603,47833453633555),(1604,4094124070),(1605,47830433693704),(1606,1148557009039884481),(1607,423386199231766547),(1608,4649011904371877331020),(1610,2535548814157015163209898149330948),(1611,5838782483),(1612,563017029335531597),(1614,6678482550991082406036),(1616,65289927187903518518485139),(1617,51682885287961),(1618,9408884439712303276198),(1620,391841756427231236),(1622,292766964148019217),(1623,69826370846742),(1625,38386900045993434027507756),(1626,1022438075987951764),(1627,53332622811168),(1628,117107988676740),(1629,126452360929359),(1630,30829305680793252013326340),(1631,37480131907821365780660300),(1634,30224768984008543076139012),(1635,572017631654699070),(1636,16980353230),(1637,1819489987612450848),(1638,855786744276238478),(1639,495453140527947798),(1641,69825901010991),(1642,1067474069577007252),(1643,71939646596761015184359593),(1644,247606143699950350403966746630),(1646,38388006877664403509452853),(1647,454899300049502253),(1648,1918569482702643314692),(1649,1783478785128718412),(1650,1648378493358686257),(1651,990909029164458132),(1652,120960574496901),(1653,47832916992025),(1654,563003285440184340),(1655,3763541157889266212870),(1656,56629010014249),(1657,468430989316923400),(1658,10133946421),(1659,7969822190145161576595),(1663,68723436593172),(1664,69219120699712123953160214),(1665,9999712309),(1666,1071984270166507591),(1667,26297236003449925537939460),(1668,3763487110841554223108),(1669,47832312889369),(1670,47830433603591),(1671,47833453740057),(1672,549493036447842323),(1675,6789163015433339715717),(1676,51682885648403),(1677,27808430148951558582222852),(1678,84122639843460),(1679,69825297104934),(1680,121501739794500),(1681,454910295165779973),(1682,4685941425714160476201),(1684,468429893160902701),(1685,1842007985816510510),(1686,240188478282967622498522669102),(1687,70124486754712069675884677),(1688,436884902143983641),(1689,68726725238869),(1690,999917878962077849),(1691,122604069830694),(1692,4649079449018291306540),(1693,4612122914324849532953),(1694,69827377856572),(1695,2576175538225075449395465706487852),(1696,572010485164728400),(1697,255033179472752825838554259477),(1698,2140029502324100751364),(1699,4612122914325990383641),(1700,4161232934),(1701,572024229798355023),(1702,68725584339012),(1703,15053115172981817532478),(1706,69826370871355),(1707,67076786634771),(1708,495453140528185385),(1709,2028468767025094827491581881270276),(1711,17531121683047830522052612),(1712,139103590605013),(1713,8523726907),(1714,51682885672985),(1715,1842020078028251140),(1716,108307734503444),(1717,4575224926977527496780),(1718,8302034753247149424800),(1719,4575224926977527496773),(1720,9445746397716004733073),(1722,30829748429675369062522886),(1723,119989724911358835788398615),(1724,563017029469773901),(1725,8301863583471933505684),(1726,1013428677709955220),(1728,46732801286149),(1729,270245118056210477),(1730,869294245227470871),(1731,4575080794195117850668),(1733,240189082819664412155060797484),(1734,1787976882365546500),(1735,57181517570055),(1736,468430992672546863),(1738,292768064666509353),(1740,7932861148003331915924),(1741,14647097629632178044934),(1742,1139536065151377556),(1743,631424986976103888759909777558),(1749,1842020077893992452),(1750,9408979023552627589310),(1752,123616465476733266517180420),(1754,572025878461669447),(1755,572025877991931983),(1756,1567320846489067599),(1757,98531217857769513719308294),(1761,14610258207224705490976),(1766,15053115190025522962517),(1767,3689740674640413638676),(1769,9224227824150016016556),(1770,314454301358410541687518576644),(1772,15101305038),(1773,12840073338790372655180),(1778,572013782290120726),(1779,1139536614907429057),(1780,172884214057982372452576508377031131103295),(1781,1947346557761475254684861759275012),(1782,4501505510174120886311),(1783,4501469469831491633191),(1784,69827176546369),(1787,6612379995671306050116424070217734),(1788,4575080794195117875246),(1791,722988418814451728636589441028),(1795,8523595835),(1796,4095636590559383044100),(1804,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c011833f1989 0xb3c092890b05ce 0x80c17f84b3096a 0x9ac44e84d3008e) (w 0x123404382970c4e 0x1cf2043c027000e 0x361405542038a3a 0x2174003883b0c4e)) (q (w 0x2f8a055c087109a 0x71c44e8119122e 0x6f442e426b8b0a 0xaec092825e852f) (w 0xa5c62480e3059e 0x2204101889d0232 0x189c1898027091a 0x21c42e80071076))) (q (q (w 0x189c189826b0156 0x1c41d802710ba 0x30d441d40ab810e 0x227408c8627000e) (w 0xc440838087004e 0x21c003883b0c4e 0x83c15f8a888407 0x5f419b835905ca)) (q (w 0x18143c0841d02d2 0x225c0ce888f102e 0x370c28988950892 0x22042d8851d17c2) (w 0x1c41d808b0be6 0x2ff407181190276 0x134c02380f10dde 0x69c16780e9091a)))) (q (q (q (w 0x189c01380ab113a 0x9ae0438203109a 0xa5e1ac8a1504a5 0x494173834104bd) (w 0x12342698047059e 0x21c101884d113a 0x9e13580270156 0xd3441c866f15c5)) (q (w 0x20403b800f05b6 0x227408c81b102a6 0x20b463e81430aaa 0x2c4a043c0e3000e) (w 0x13e40ab8aff1632 0x38c0438835038e 0x21e003882d18fa 0x37c04080771619))) (q (q (w 0x19bc08381bd02a6 0x30c444e88390232 0x2ae0038c7d0aaa 0xbc40c181eb0135) (w 0x1214083835d1802 0x12cc2898ab308f2 0x71c27c8aff091a 0x46457a414398fa)) (q (w 0x2bfc0a1854d113a 0x2ac41a81c709f2 0x1c4168c7d010e 0x2ae143820a810f) (w 0x21a0a1cc970e26 0x1c63e882f0e4e 0x198449d4087804e 0xbd40fd81df0136))))) (q (q (q (q (w 0x194c33782f10306 0x9c2aa835a83f7 0x16bc53983468407 0x262c46683c50c1e) (w 0x5f212fc67f0962 0x144c1b8835d02e2 0x1be4024825f0616 0x2d4c07380ed0356)) (q (w 0x21c24688270246 0x1e7c3ba8dcd01c6 0x35e42ad87570f0a 0x5c601385590cfe) (w 0xc2c6f48bab10a9 0x306c02482cd0c8a 0x2d4c07380ed0df2 0x37340b8881d0246))) (q (q (w 0x156c043848d01c6 0x5c6013867f1af2 0x97e0c88051031d 0x97a135c1670b7d) (w 0x209a12fc26b11be 0x5c60b882ff86ea 0x5f21a3c3751039 0x5c4424434d84d6)) (q (w 0x171c19b897482e3 0x19cc0f285ab05f2 0x19143028de910aa 0x306c42b830b059a) (w 0x3b437c8db10092 0x48c5a980e301ce 0x1234488830d06ea 0x19fc6bc855b000e)))) (q (q (q (w 0x5c442480271b9a 0xb2404d4171810e 0xd340bc83af0886 0x78c0bcc26b11be) (w 0x6ac1a6c2f103be 0x7ea221c0e306ba 0x216c1b582b1035a 0x7ee071844310a6)) (q (w 0x20a4198c6df0661 0x7ec0d583751042 0xd1c043820302e2 0x5c4101808703f6) (w 0x210c6f383a883f7 0x20f440d884b06ea 0x153410181fb068f 0x120c06541fb82e2))) (q (q (w 0x8d60ef82350136 0xc2435e837f0a11 0x8dc11a43a9860e 0x2b41d482cd05f2) (w 0x10543a6841f083a 0x3c01d86f90dda 0xc1c1b88192815b 0x107412982cd015e)) (q (w 0x26404b813905f2 0x594056800903c6 0x60c0be816702d2 0x19bc1b582b1035a) (w 0x216c07180e701da 0x48c029837510a6 0x12342658911061a 0x156c2ac854d000e)))))) (q (q (q (q (q (w 0x5c40fd8347004e 0xd6c10180870a9a 0xd740d8834c812f 0x181c4988242815b) (w 0x2b2057c1e51872 0x25c3938087020e 0x4ac13a40ad800e 0x9c2aa833482e3)) (q (w 0x1c9c04380ad020e 0xa72056c097000e 0x21c42180070e4e 0x9c2aa809712c6) (w 0xb0c46f41fb815a 0x8d661383b90407 0x1d409784f911c9 0x7ec08280f9001e))) (q (q (w 0x9c2aa80ad1086 0x25c0038727010e 0x227408c8746815b 0x21240568097010e) (w 0x25e145820a810f 0x12410587530175 0x32bc18585df0516 0xde42ad848d09ae)) (q (w 0x5c2056c007004e 0x31f446381fb8a26 0x840fd84b0846f 0x7ee63e848d046e) (w 0x3c11bc4f91731 0x373437c801103f6 0x20d463e81b30a9a 0x7ee00380270aaa)))) (q (q (q (w 0x3c0d9854302e1 0x13e411b81550102 0x31f40fd88390366 0x9c2aa88350a9a) (w 0x4640938107000e 0x21c1bc8713015a 0x1d420fdcc7d004e 0xa2c10582218442)) (q (w 0x1b1c68f84530bbe 0x134c023800706f2 0x9d6013889d091a 0x287a0fdc08703f6) (w 0x29e04480a7057e 0x209a158c2570745 0x21c05682bf8246 0x3ce00080f2866b))) (q (q (w 0x74a1a3c08b0e3d 0x21c05681fb0232 0x74e19a8107066a 0x9d20fdc5a70c51) (w 0x376a0e9c08703a6 0x16743ce86e30f7e 0x231c25a8513084e 0x13e40d985f301c6)) (q (w 0x210c08c81231036 0x15542ac855b015a 0x74c41682750a9a 0x1c24680870726) (w 0x24b2043c0270d76 0x33941ce40ad81c6 0x3bc41341d38d86 0xd6e56f839c866b))))) (q (q (q (q (w 0x15542ad85591add 0x1bbc3e24443804e 0x12d425880e901e2 0x14260df85f28907) (w 0xb9c2d4c25d03b5 0x19242ee83de8b5f 0xc1c3a886bd0f32 0x156c26883a90612)) (q (w 0xa240d083a08753 0x11520d0c3791552 0x7ec22ac681067e 0x1d3403681a10416) (w 0x108c217873b0dfa 0x1bbc37486ed0dea 0x12d424180f11ad6 0x7ee1678379131a))) (q (q (w 0x7ec2218cdd1821 0x135c092855b0ab2 0x9c16782bb0752 0x7ee2468087000e) (w 0xb3c33f8cdd1811 0x109c011896e8847 0xd84217c4b505d2 0xea426b8119024a)) (q (w 0xb3c00385590ab6 0x21c013848d0576 0x261404b86c68887 0xd861b084b4812f) (w 0x1bbc3ac837f1a9d 0x1b24011825d0df2 0x109c60882e90b63 0x4941b085b3895e)))) (q (q (q (w 0x110c476889d0232 0x9c24682bb059e 0x379c6ce4361810e 0x20a4124842e8887) (w 0x7ec092881d0846 0x156c1d4805309ae 0x9c003854d0ab2 0x21c24682bb059e)) (q (w 0x114c24144238b0a 0x107c45e44839212 0x36e44148d6b0492 0x1e6c3e18df70906) (w 0xaec16784b50666 0x16cc4768585091a 0x9d444e881d024a 0xd842118d6511da))) (q (q (w 0x9c24682bb059e 0x2b42174361810e 0x494429808b0626 0x135c0fd88210232) (w 0x15642ad83a900a6 0xaec16780070aaa 0xd840438027091a 0xb9c21385b080a7)) (q (w 0x2b616784b505d2 0x214c0d383131891 0x98c12c80be83f7 0x98c39b82e484c7) (w 0xdf42ca8759033e 0x353c225845b06fe 0x23b4167851b17c2 0x7ec0a042638e76))))))) (q (q (q (q (q (q (w 0x1ba437e806d04c6 0x38c07883330dde 0x227408c8125015a 0x14c6b288ed04ea) (w 0xaec170800706c2 0x14e0438027091a 0xb3c1bc81a108a9 0x69c2f981fa8343)) (q (w 0x2074124882883f7 0x4640d081fb1042 0xef4215842109ae 0x373420a83a900da) (w 0x15342aa85590ab6 0x2d0401382cf000e 0x1bd419980e30962 0x1ba437e86ef0e76))) (q (q (w 0x12cc07482bb01e2 0x1e043848d00a6 0x226c466837d1269 0x614222841c8343) (w 0x2d9c1b285710ace 0x207441482490a86 0x61607181fb1042 0xf1420a85a718b9)) (q (w 0x163c2258421183a 0x227408c81a1030a 0x1e6c00388ed04ea 0x3c419986ef0f1e) (w 0x2d0425884b301d2 0x123415d82cf00a6 0x1e1228087004e 0x9e28989df03e5)))) (q (q (q (w 0xe2029c3bb080d 0x2a7a043c5c9176e 0x7844a5418584ca 0x7ee1ae834c8343) (w 0x916129869314cd 0x1ff435784370b3d 0x92634586d90ae6 0x2ae2131c10703f5)) (q (w 0xdac507427580e2 0xd8630c8252869b 0x2fc417d894b04a5 0x8fc121829306ae) (w 0x79404586070753 0x10be09788e48847 0x1156083835505e1 0x1ff435784371765))) (q (q (w 0x120e5f785ea88b7 0x34221d4c1e50751 0xf5445245b18092 0xa645f78a6d082e) (w 0x84442083ed0bde 0x77c12943d580f2 0x16ce17a82f105b2 0x178a13ac2c504e9)) (q (w 0xd9441e45bf840e 0x12c41dd82228c4f 0x18a631a86d68447 0x25b2329c5431715) (w 0x1072349c62f0cee 0x14fc20e46dd8a62 0xdec1ad46ff8a5e 0x1c7e31085ee86b7))))) (q (q (q (q (w 0x1c9e32586570b95 0x227418484510b61 0x85a397c48d09ae 0x90c11f82178526) (w 0x1ce60fb83088e6f 0x97e16183a704bd 0xb0c1d3826b02fd 0x11a62348404874f)) (q (w 0x1cf618482871595 0x6423a3cdbb0b1d 0x974565469b8d36 0xf6c1ec896e8e97) (w 0x1c7e1eb871e8edb 0x12d23bac51b1401 0x1dde17482cb0046 0x106429b809b074d))) (q (q (w 0x9ac492846d0b06 0xb0c16483a504be 0x6f468b83650da2 0x172c2d5873684bf) (w 0xe963038b9e84d7 0x14540b1872b0e81 0x36419f833903b6 0xba42598003024a)) (q (w 0x1234167877705ce 0xba419f81da81b3 0x177c04b416385ce 0x25e4c686eb0d8e) (w 0x9741a4837f0ee5 0x92e1b9824a874f 0xd8c1a988df0761 0x23c211ac1b1046a)))) (q (q (q (w 0x9aa1a9c54306b2 0x79c03f8607079e 0xec630c891a84d7 0x8ce119876105d5) (w 0x185c1e485270d5d 0x9746c344198cd6 0xa9415e869a88db 0x1b4c0d58365076a)) (q (w 0x149e1c58ab10cee 0x12922c1c3590d65 0x2d52058c0b102ca 0xeca252c12301de) (w 0x80c1d9469b91be 0x1bae0d582039326 0x3752101c1b90405 0xa544ab472b839e))) (q (q (w 0x11ac2378390852b 0x2dd41c243918c66 0x1cde1b288e888df 0x1a2c367846b1499) (w 0x1d860cc89968d9f 0x1e0a3b9c1991759 0x28f23c0c2eb12d2 0x29341c783570762)) (q (w 0x1e2e0dc869a8763 0x1e46685821f1345 0xdc41d98195116d 0xb3c1738ceb066e) (w 0x1aa40c147a781de 0xbe2e585c5005e 0x308a3d7c12709a9 0x41401747b3837a)))))) (q (q (q (q (q (w 0x17c2017c66b079e 0x1ede12983ed0426 0x19ac2e281f10b95 0xf3c0f785ca83e3) (w 0x1ef602a85f08f73 0x12cc3a38bfd0f35 0x193c2414747891a 0x65435983b50c96)) (q (w 0x1b042ca83710cfa 0x1124229844b198e 0x144c28d851519de 0x22741eb80470e8e) (w 0x1aec246855512fa 0x1e6e50e88368907 0x1074346852f0d65 0x21f427c8a0715de))) (q (q (w 0x120c2e7879b0cd6 0xd9400388270bee 0x8d618982348907 0x902241c8270906) (w 0x120c44545cf9262 0x2934367850e8907 0x23a448d844108de 0x1e6c33588930cee)) (q (w 0x13e318804e8883 0x1e6c449846f146e 0x18c42f644418882 0x222c11a84408a1f) (w 0x110600388270906 0x209c424830f0f65 0xd7c42444418882 0x24c44d0823a8907)))) (q (q (q (w 0x16ac61c81e50342 0xf244ee841c8477 0x1ddc0f8844901c6 0x1454092802f19de) (w 0x1d1c44e85130a36 0xb3c15d855512fa 0xb842d6848d10fa 0x224c36f85f7075a)) (q (w 0x2f7a3d9c79b0db6 0xbc0f883bb1502 0x155444e8119037a 0xb8436f848d10fa) (w 0x224c3cd85f70f66 0x1edc00747b38db6 0x37c4a2865b05b2 0x16ac3dc8c25061e))) (q (q (w 0x21242fb879b0cd6 0x37e3cd85ab0f66 0xd8c1af86ab006d 0x19ac44585ab01be) (w 0x1c2fb879b104e 0x79c38d40df8882 0x4ac624471b879e 0x2c2c68b47b381f2)) (q (w 0xc4c0de87b3001e 0x2b23d9c87d0aaa 0x1d1c08c81250436 0xb3c60d897d113a) (w 0x2b60de8555091a 0x86e18981f50f65 0x2ca4097c12f04bd 0x1b7c26581bd02f2))))) (q (q (q (q (w 0x22c38d83130db6 0x17dc2d581a10cd6 0x1b6c44986df0436 0xf5407d800e8437) (w 0x97e2fb8a1105ea 0x97c16c89a10b9d 0x19bc11d808b0946 0x129c41383130436)) (q (w 0x17dc06f84410db6 0x2b4423421b800e 0xc4c0458883015e 0x20944a6887b111e) (w 0x2b41b2821a815b 0x1b6c36f800701be 0x8d441b40ad8882 0x3e40bc40df904e))) (q (q (w 0x4bc13582c3001e 0x17dc26581b10da2 0xc4c36f86db000e 0x209c442808b0cd6) (w 0x17f42fc80df106e 0x2b61b280ad000e 0x28dc1b18385009d 0x37e16982ca809f)) (q (w 0x1a097c44310f9 0xff42e541798f22 0x150c32982ef0b3e 0x1e2c0dc866f025e) (w 0x22142d585f7184a 0x17fc43e85fd1116 0x15540bc88490a9a 0x2932097c0071aca)))) (q (q (q (w 0x224c442867708de 0x35942a6812f1116 0xd9400385fd0bfe 0x268c2d488aa825f) (w 0x242c2db895082f3 0x1d040bc421b800e 0x7f43798951077e 0x33ac12e837f06fa)) (q (w 0x212410d88ab1346 0x21f4101830d023a 0x1554097813b106e 0x80e6b285590ab6) (w 0x4ec41683190f4d 0x224a11ac0ad025e 0x80c6b2854d0a4e 0x23ca11ac0ad046a))) (q (q (w 0x20dc1868893004e 0x4bc1018235091a 0x3592013c365015a 0x1b7c056887d0aaa) (w 0x1b6c44940ad804e 0x9e42c80ad004e 0x19dc12989a10a1d 0x4be1e48980815b)) (q (w 0x1ada101c5fb1589 0x1c7a11ac68d0a6e 0xe34146423b83ee 0x11fc2b8859884bf) (w 0xa3623a859484d7 0xbbe03381970295 0xd821b1c6f50ec9 0x152c35743618d1e)))))))) (q (q (q (q (q (q (q (w 0x1cac17243858c2e 0xefe02f8148871b 0xf5663b89c906b1 0xd6435983610d69) (w 0x121c04a844686c3 0xff630b83c90a96 0xcb2220c1cb05c9 0x19cc5b9432d89da)) (q (w 0x143e1888d2e8947 0x1a2273c1ad09cd 0x71423c40698622 0x7ce18681f2838b) (w 0xe1223cc6730f71 0x96c59543858cd6 0x14de2fe8cf28a4f 0x912057c30d015d))) (q (q (w 0xc34198424586aa 0x108e18884228663 0xa21b0c66b06c1 0xc340fd40298ada) (w 0xe46317839083f7 0x26a2131c30f04c5 0x140a1459f840e 0x53e0a781508287)) (q (w 0x25120a8ca451929 0x2e122d4c66f06d6 0x199c26385c304e6 0x152417a86610d6e) (w 0xdac08a82f10cde 0x128e2518c728b87 0x9d22fdc0411145 0x13bc01442758352)))) (q (q (q (w 0x5c607c81708053 0x98a0fdc1ab03f5 0x179c6024263837a 0x144c4aa45e7949a) (w 0x1a3e1bc8cea8cc3 0x116a058c1690161 0x1ada22dc68d0a5e 0x18bc23846d18cba)) (q (w 0xb6405646db8b02 0xd3457581df0cca 0x63a38fc66f06d6 0x73c174478b82d2) (w 0x1e9e2b78aec8f23 0x18a23d9c36b14b5 0xc2a314c581071e 0x3b40918b530b62))) (q (q (w 0x3a2d8c713091a 0x23041d483cf00f2 0xd5c2d943898712 0x1ede2fe88368753) (w 0x1b1a3dcca65004d 0x15544be8d1f0476 0x15345118bf48f7f 0x123412282f70c62)) (q (w 0x16ac1c98315184a 0x17dc3cd87b71116 0x9c00388930d16 0x7140c48b7e8f87) (w 0x150c0be81830136 0x6260d9810706d6 0x71629785670b39 0x19ac28986a9130d))))) (q (q (q (q (w 0x1f3e23f8bbc8f8f 0xde43df818910f9 0xc5423c8c250f86 0x19ac44585ab025e) (w 0x12343dc879b0f6e 0x9c1c980070bee 0x1f0e1bc87be8f73 0xd842a685130e8d)) (q (w 0x19dc3cd89c9147a 0x1f4600387b71116 0xbc0718d6903e1 0x1f443e386ab02fa) (w 0x123415d85f70c32 0x2c42528827034e 0x16ac33b866b0d16 0x21243cd87b71116))) (q (q (w 0x129c2658007004e 0x10741378234805f 0x4bc01785c7006e 0x16ac2fb8b5f0cd6) (w 0x1c3cd87b71116 0x19ac4e48352805f 0x1c3db888b0f36 0xbe017887d0db2)) (q (w 0xde2fb848d0f85 0x38c6bd40b1800e 0x4643bb8827035a 0x2f1415d871319d6) (w 0x2c443e8379059e 0x1234424802f1126 0x222c2d687b9004e 0xbe003879b0f6e)))) (q (q (q (w 0x2fd4058c3ed001d 0x1ee42d482450c62 0x1e6c2d58479184a 0x1edc44588930bee) (w 0x222a11ac007005e 0x8d400387b7006e 0x156c2d84037804e 0xd4e6b281231b9e)) (q (w 0xde41a98189104d 0x11e411a803710fa 0x16ac097802f184a 0x1edc2d6866b1116) (w 0x1c2fb80270f36 0x4641eb8bf2805f 0x6262e984d2806f 0xde416782bb0d01))) (q (q (w 0x154c6868d08846b 0x35940918b530292 0x123407380ed0336 0xea633783a886a7) (w 0xd4c21085f91641 0x2d4c0a485970082 0x1c073819b0246 0x123425984b10042)) (q (w 0xd4c0cd88b6894b 0xd4e41380270ba2 0x1aca2e9c94d1109 0x36b2340c65d0c9e) (w 0xdc41bc88930cee 0x2d4c2a684510b62 0xd4c43e82ff1aca 0x1744013848d104e)))))) (q (q (q (q (q (w 0x10221a9c0070ba6 0xaec06c45b1806e 0x28206cc48d0436 0xeec3bb8409024a) (w 0x12344a8821b0576 0x13e416780070bee 0x86442480d910fa 0x9c1a9802f0116)) (q (w 0x1f0c38f88928143 0x9c2e985f7091a 0xbc1a980a10622 0x4641a3421b800e) (w 0x2fcc1dd8c64868f 0xd1c00385f712a2 0xc4410d887d09f2 0xbc1a9808b0142))) (q (q (w 0x12c404787468143 0x27cc14b408f891a 0x674409808f0a26 0x9f413f83590742) (w 0x92c0d38985197a 0x1bbc071821919be 0x21f424682bb0dea 0x3c407485d30ba2)) (q (w 0xbc1a982cf0142 0x22140038849004e 0x1cbc0d386b0811f 0x3a407882cf011e) (w 0x174c2e8802f1092 0x2840718353000e 0x4640ca8c9c811f 0xbd419b8bf30746)))) (q (q (q (w 0xa6466b8c8507ae 0x9441078241054e 0x19bc18883a9049a 0x22c05080e3011e) (w 0x17dc01385d306a6 0x3362047c02f000e 0x1dba050c2470672 0x1f542088515078a)) (q (w 0x1f542d28b568437 0x2c840e484110b96 0x12c411a82e50776 0x225c55a8be10eca) (w 0x28400385f7091a 0x3c437a85ad059e 0x25a11ac0d901d2 0x2d5c10d83790aaa))) (q (q (w 0x1e3c3a682350f6a 0x3c419980a10dda 0xaec2d680d901d2 0x212443e848d059e) (w 0xbc10c80270d2a 0x92a04bc08f0cd6 0x109c38983c50f1a 0x12cc3bb8023067e)) (q (w 0xaec4a8890b1002 0x2f1206cc48d059e 0x47444985090232 0x150c2c8421b81c6) (w 0x212406c811d0436 0x25c04785ad005e 0x159420e4097804e 0x25c6b481cc81b3))))) (q (q (q (q (w 0x209a10dc02f011e 0x108c41342358116 0x25c047802f06ea 0xe4c372870c848f) (w 0x1234258851303ca 0x23c07181cd0776 0x91c013802f012e 0x1aac16d8704849b)) (q (w 0xe94330800f015a 0x79433585c70e36 0x1234258824d0d16 0x16ac0d081cd0776) (w 0x17dc0178097011e 0x36c45f040ad800e 0x225c25280e701da 0x123443e888b104e))) (q (q (w 0x9341888388849b 0x9c12380e3015a 0x23c04b80070bee 0x29c04d4027805e) (w 0x6b414b836b0306 0x16ac45681a1004e 0x12c428981e50bee 0x7341dd848d01c6)) (q (w 0x1c6c00380970436 0x9e017808f0cd6 0x175c1b582df0611 0x222c413812316a6) (w 0x38c0f2866b091a 0xbc0478097048e 0xbc2118027000e 0x149a013c097011e)))) (q (q (q (w 0x7443c0402f8672 0x25e24e895c811f 0x168c2ce8bc11179 0x29ea053c53b032a) (w 0x23a2056c54d0aaa 0xcc514404f809e 0x18041e588f903e2 0x255a019c5ab0a92)) (q (w 0x219a0d0c3b50582 0x1e0c44241cd804e 0xaa42a241f19092 0x24408981828437) (w 0x16ac30088f88123 0x64c23080ca848f 0xa541dc42518152 0x9b411e42958766))) (q (q (w 0x79c0dd426d84e6 0x10468442738b56 0x1564249850c852f 0x1b642b985e685bf) (w 0xb9a199c68b0cee 0x3414545434785a2 0x2e440918caf0c42 0xc7c6ba43538246)) (q (w 0x20041438d0d04ba 0x242c67583091916 0x24321c4c123059e 0x8ee4c78beb0476) (w 0xe965a7865f16b9 0xb3c48587170711 0x174464588490246 0x129608089d48773))))))) (q (q (q (q (q (q (w 0xac619f82b105d5 0x8ee2aa81230475 0x10721dcc3b9104d 0x22843df45098c36) (w 0x12426c450d8aaa 0x160a293c1270612 0x1ffa2a2c66d0a92 0x13cc5d7458389e6)) (q (w 0x160e29d85830b23 0x169629d865f169d 0x31da2f3c19b073d 0x16960e186b30b4a) (w 0xefa14ac1c30529 0x126c4da43bf8242 0x2162330c5490d1a 0x1ac64248123178a))) (q (q (w 0x19b426384a50fe9 0x110c43083650a92 0x263c26c81950a9a 0xfc024848b0292) (w 0x86465e803b0576 0xb3c0918309004e 0x2652221cceb06fe 0x3822382c87d0dbe)) (q (w 0x15544c7890d0a4e 0x110c18c83650e0a 0x48c0718ceb06e2 0x1c1607280eb059e) (w 0x15241b286df0b49 0xd9436f82948b4b 0xebc1608412852b 0x1ac42e887048e1b)))) (q (q (q (w 0x38c2d247178772 0x1696013893f107e 0x169442186050475 0xa5629d82948b4b) (w 0x6d41b285490e19 0x22fc40383710e1b 0x48c07180ad0ec2 0x2b6013883f0726)) (q (w 0x20b405682951085 0x20fc49f85a50632 0x174401386b10e2e 0xe1c0d040ad8772) (w 0x1a2c4e485448343 0x15160b6841c852b 0x1bd465e87651995 0x3042c145a59a1a))) (q (q (w 0x2b4071889310fa 0x19ac1ea45838772 0x1b642a18333035a 0x9c2c1886b10c2) (w 0xcce1dc80ad01c6 0x52418483770b49 0x66c09182cf19d6 0x39407585d110ba)) (q (w 0xf5605683330772 0x3c24583cd098d 0x205a2c1c03b0576 0x8643b083190e1a) (w 0x6ac2528583197a 0xdc41b285490cda 0x48c1678309050e 0x38c2e883d519d6))))) (q (q (q (q (w 0xee407280eb015a 0x343465e40ad8666 0xf560a4830906ee 0x135426b8553052d) (w 0x2a6c136861c852f 0xfd41e38ca506b2 0x19b426388e7187a 0x100430285490d16)) (q (w 0x152433684c711ce 0x2a6c621818084db 0x83c007835902ca 0x9b41e683c703ea) (w 0x1a2c33684c7187a 0xa1c65e41818a92 0x33ac24583090576 0xc5c2e88181059e))) (q (q (w 0x38c0918219167a 0x22120c0c0e501d6 0x30f43cd883706da 0x122c32184c70776) (w 0x15243368149052e 0x3ac07181230336 0xf1c26341f581ca 0xbdc61087670916)) (q (w 0x202454b84130c62 0x48c675876106e2 0x17440c081f5105e 0x19dc345866d01c6) (w 0xee41998b3d0a92 0x186c12940ad815a 0x2b443341819426 0x112c59c40ad804e)))) (q (q (q (w 0xa5e056884883eb 0x1f3a199c49309a9 0x3d21b6c41d035a 0x34621dcc6e90e2a) (w 0xa5c4134401892a 0x104e0d484128b07 0x16961bf81f91309 0x3f607e810d001d)) (q (w 0x1072062c0a30189 0x1d7a086c43308c6 0x1c4c2008c7f050e 0x1cac24a8125192e) (w 0x200412e82cf1462 0x49c55644339216 0x10ce16784330d63 0x744386c9e713a1))) (q (q (w 0x1c6e07189e88e2f 0x1c7e336808f0fde 0x31da05dc75f0175 0x12fa3a3c1090a92) (w 0x14ce33685330936 0x32023a6cb3d10b1 0x1e060918767859e 0x1d8238dc71b0fd1)) (q (w 0x128c42647838246 0xc3c08780b68f6b 0x1ce42f840b78362 0x1a36346841c8e73) (w 0x271a3dcc3bb0fd1 0x27a43c347bf832a 0x251c32f835f0cda 0x3ac68686f48f0f)))))) (q (q (q (q (q (w 0x1d3c3f647c381ca 0xdcc3e1875c8f8f 0x337c0a2814906ee 0x1f0e167812319d6) (w 0x2a9a3e8c4f304d5 0x2f0420e47d389ee 0x13d40e385a308b6 0x1ff222dc53b0cda)) (q (w 0x70c10e468d8d1a 0x876442808f01c6 0x10ec32f84f3097d 0x874424835f128e) (w 0x14ec33688370d1a 0x71c62d421d8f36 0x14ec3e8443b89ea 0x84c1f785f4897f))) (q (q (w 0x19b41d242138c66 0x307c52643a58a76 0x38c26386590916 0x19b4675880106e2) (w 0x10ec22d43ef8246 0x15bc349443b8a76 0x15be1be875c88b7 0x84141834b0de9)) (q (w 0xbac32382d105a6 0x17fc0e889d10fde 0xee46fc89c085a3 0x15542d286c90802) (w 0x21121a5c2cf0d62 0x127457946338946 0x1be2349c4c302aa 0x182c38647d180c2)))) (q (q (q (w 0x19b435988c5066e 0x1a4a386c68b03a2 0x2344349c4f719d2 0x1f5e08487d599d2) (w 0x25043ea47e59032 0x1fa633684a31036 0x1fb608485490fa9 0x1ac4200837d0719)) (q (w 0x2d14395438d859e 0x10041c682e50d62 0xd94417438d859e 0x1fd61b288548fdf) (w 0x182c3cd83370e2e 0x1fd238bc7ef0c4e 0x20dc42483370e3e 0x19b438b86af0cbe))) (q (q (w 0x1c5e2a4836b0f36 0x1c6e336871b011d 0x1c6c424471f8f6a 0x197c35a860b110a) (w 0x128c33686b30f36 0x1c5e2a48717106e 0xb4644282d11091 0x1c6e25183a3106e)) (q (w 0x1f923fac717066e 0x1c3444947e58cda 0x131a386c8851092 0x1e6c38647fd8212) (w 0x6540cd87e50946 0x1c362a487170fea 0x65433687ed1031 0x21223f2c71b0336))))) (q (q (q (q (w 0xe343f447f58946 0x66c0ca8555004e 0xcdc3f2871b0fd3 0x1c3638b870d0a92) (w 0x247a38dc66d189d 0x164c28986b30cfa 0x66c3a388188fcb 0x20ec4eb87e5032a)) (q (w 0x1c6e33684cb0e36 0x1d1e3368c4f1125 0x197c345871f1111 0x19b435a86b30c16) (w 0x1c7e38d879b0a92 0x1f962aa866d0fc9 0xe5c3f448058e3e 0x19b4359867d0d8a))) (q (q (w 0x1c7c40285490aaa 0x19f638b870d0e36 0xee2386c74d1125 0x1ac43c08201192e) (w 0x8044008043059e 0x189e1b586268e2f 0x320238dc4010771 0xe3238fc88b0232)) (q (w 0x1c343f783370aaa 0xf2c3fe46278c4e 0x164c28986b30cbe 0x1e0444546b38cda) (w 0x209c17087e9815a 0x20dc2aa86b30fea 0x1ace33e870d0c4e 0xe34364834b0865)))) (q (q (q (w 0xcc445434b8aaa 0x1a54170834b0f6e 0xce41b8195004e 0x4ec01980b71091) (w 0x15240d083608067 0xcc41381991026 0x1072019c1950cda 0xcc33e40b78426)) (q (w 0x216435986270e1a 0x222c3db87168067 0x9c49e82951092 0x68619b8893106e) (w 0x84e41387e91091 0x1554251838d1091 0x68619b88370342 0x1d1a14ac4f70989))) (q (q (w 0x68601981a10fca 0x6540cd87ed104d 0xce019866d0342 0x6862a481a70fad) (w 0x2a6a019c03310f9 0x4240de8c4518b2 0x2a6a1a5c3650a92 0x60c62286d51366)) (q (w 0xd862e18115075a 0x32fc1c6c493167d 0x152408a81a2875b 0x10ce59a8a528347) (w 0x189e2a48c451535 0x36aa0d0c66d0341 0x17c59c467d8802 0x1ace6b381450292))))))))) (q (q (q (q (q (q (q (q (w 0x1eca36ac3d911c5 0x29840194747822a 0x66457d47b38b0a 0x1f5e52985930b1e) (w 0x1d1a3f2cc5f0b29 0x1b523a3c5490cda 0x1d1c2c1888b1976 0x1f940ca81991026)) (q (w 0x31ba36ac8270f36 0x222c0e88c750852 0x204c3a385831092 0x20dc65b81950332) (w 0x1f5a3f4c1a1104e 0x1b543f4838d871a 0x6840138695104e 0x19b41b046d58f66))) (q (q (w 0x220a1b0c3650a92 0xd842c188450f02 0x68436a88551046 0x1b562c28033106e) (w 0x1b543d9c5551685 0x1b562c280330d2a 0x11ea359c6b30829 0x1ea46b385970ec2)) (q (w 0x1ace3ab84150d66 0x12ac0a58af115f1 0x1962ff86b300ca 0x165c21284210b81) (w 0x1a541c688268957 0x160a1c6c1a1004e 0x204c44581a90e8e 0x112c227847511c6)))) (q (q (q (w 0x1706413819b0b2a 0x32dc359c19b104d 0x17fc36a85c1071a 0x1921c6c1a1106e) (w 0x68434a88270336 0x153c2a986d5106e 0xf0c4244065871a 0x12aa1c6c1c903a2)) (q (w 0x209c0cd838d166a 0x17fc0d080650726 0x19644286d5106e 0xe36360828f0c55) (w 0x33ba1e1c63f1142 0x12ae26984d5008e 0xafc08481bd0d25 0x130215fc1190cda))) (q (q (w 0x18ae27b85c18212 0x32fc24982bf09a9 0x298435d87e50dca 0x1a542c985950a26) (w 0xafe2c28033004e 0x133e24584cf1a01 0x104c065829908e1 0x135c071805b07ae)) (q (w 0x1a4e05481450292 0xcc34a87b3057d 0xf9c23842bf8b0a 0x1a4e240869288e3) (w 0x1a5415f87b3196d 0x107215fc5850066 0x1702360c4870902 0x1941e584f70a92))))) (q (q (q (q (w 0x107408c82508b83 0x126c1c382c109aa 0x19b426384130916 0x45410942518a92) (w 0xff4007807304a2 0xd944098091094a 0x20dc2aa81990a92 0x65434a8b43104e)) (q (w 0x1941e585850066 0x215a109c2bf0b82 0x170c2c1883d0f02 0x84c417881d0636) (w 0x359c3b042138b82 0x212128c41515f6 0x134c409848b07fa 0xeb4224844b08ea))) (q (q (w 0x9c34a86e5104e 0xe4c03285850066 0x164c2898cb70b82 0x1dca042c5950426) (w 0x11ec12882b51382 0x1d5c52987a90b2e 0x204c0d4869284a3 0x107c20e81230ec2)) (q (w 0x152433084cf04a2 0x15340138695104e 0x21441b854f0aa6 0x21610980650b82) (w 0x1072128c3cb19cd 0x196424d82bf8c52 0x1a2c2a48c3d0826 0xe5c67842c187fa)))) (q (q (q (w 0x160c40d88250e2e 0x200c37282c1022a 0xcc01385c11032 0x66c1c980650b0a) (w 0x2161098085033a 0xb0633482ed1879 0xb04176c49b0839 0x4bc2e28b5f0d52)) (q (w 0x16ac33b82470b06 0x1b9444583cb0d16 0xcc33685c10f6e 0x84c1c980650b0a) (w 0x2162032c0850bee 0x1b9435a40858696 0x13dc303840c8427 0xb0609d82350796))) (q (q (w 0x36321d6c4f716d5 0xdcc6ba444b824a 0x133e461830906ee 0x13461eb84d10e71) (w 0x4ba2e0c65d0be9 0x684413465d8cc6 0x135424985288cd3 0x37ba294c5950b26)) (q (w 0x1a2431689eb099a 0x1eec29485530a9e 0x1bb437486f50fd6 0xddc1b98d0d197a) (w 0x52418480eb01ca 0x19a40918b5519d6 0x19410c80270d2a 0x1acc3a682cf0d76)))))) (q (q (q (q (q (w 0x2c3a266c1a10e9a 0x222a294c0130802 0xbe42ee866704da 0x10cc21381c90b76) (w 0x7dc336869514a6 0x22143458a9b0c16 0x9b61b5854912c2 0x250c1d185dd1a51)) (q (w 0x165c23b82b319de 0x189c0d4881304da 0x15241b58961110a 0x135c14383731092) (w 0x2c3c24a8c9714fa 0x154c00980e30d16 0x52468685290a9e 0x1334334812316aa))) (q (q (w 0x9b601380650e9a 0x152408a836b12c1 0x6540cd881b0346 0x1943a684cd04da) (w 0x1764269426d8342 0x294c249850313ee 0xb841678583104a 0x164c3f280270d2a)) (q (w 0x9b44158555196e 0x24442e142b38342 0x19410c82b31036 0x124c0fa42b38342) (w 0x13542ca8593196e 0x2d0c1da41f589b2 0x59c675893106e2 0x7ec0d5817d109a)))) (q (q (q (w 0x155442e854906ca 0x38c686801303ea 0xacc09181450292 0x7d613680650d2a) (w 0x177c68480eb0711 0x224a159c04908a6 0x19410c82b3121a 0xace09184d90802)) (q (w 0xed634a8b430f69 0x177c1e187c70415 0xacc1da890d08a6 0x12426a80650432) (w 0x1d421dac12309b2 0xa1c1da43c38f32 0x48c13688bf17d6 0x1b0406543b58cd2))) (q (q (w 0x24400780710146 0x152425286610592 0x155442e881706ca 0x19a40cc83b50a9a) (w 0x9b403281f5032a 0x160c5c984a280e3 0x1b1c26985df104a 0x15541bc8d1f1142)) (q (w 0xe4c13685851056 0xe8a0fac1a100e2 0x32f455f87651b06 0xc2405083770dea) (w 0xb3c3e18ceb01ca 0x128a050c1230336 0x4c050884d0dca 0x2d543d581491a1a))))) (q (q (q (q (w 0xe4c0fa819b0246 0x8642c2826d00e2 0x20c007407180ca 0x10468340a180f2) (w 0x51426a84d90026 0xc342e141f58292 0x7241dd895e84db 0x1adc3058c6f0b76)) (q (w 0x23e21dac5a70cda 0x79412344338c0e 0x174c63082c088a7 0x1c403285d1104e) (w 0x134e2aa870c899b 0x160c41244cd899a 0x1022266c4cd0342 0x22c5ec83cb0162))) (q (q (w 0x2faa058c27309ee 0x21242aa81230566 0x9ce59e84cd1126 0x38c07580e50885) (w 0x9ce13988588567 0x230c07580e507a9 0x211c09182cf0712 0x30f42458b5287ab)) (q (w 0x2d542a485d701c6 0x221409182cf0612 0xa5c1ea85f91092 0x86413986690276) (w 0x2d4a139c07100ca 0x2c3c24a81430442 0x7d40098d0d0aa6 0x7d609181450292)))) (q (q (q (w 0xd7c18682fb0865 0x8862e9885903ca 0xbee413850110b1 0x7ce42c89c703e5) (w 0x7cc1afc23b1125 0xbec09182210bee 0x8820f9c06500e2 0x7cc13942fb88a6)) (q (w 0x17bc1f68b1283e7 0x83c28782410532 0x13dc04583a902b2 0x7d2120c10f0622) (w 0x90441385d30ba2 0x19410c80270ba6 0x7d617080710bee 0x9065f585d709b1))) (q (q (w 0x1aac17c42998246 0x2d5444980e30762 0x19b414c854d0aaa 0x17dc1e587270b92) (w 0x108c41381230cca 0x1c403281e50866 0x79412381f51116 0x9cc0f9806503ea)) (q (w 0x215c2fc885483e7 0x107432e87d283eb 0xb04299840908be 0xf2c33684f70116) (w 0x1c4269824084e7 0x2cf4382888e8533 0x48c14c88570712 0x8844248273104e))))))) (q (q (q (q (q (q (w 0x17dc03282190ba6 0x6540d1422180e2 0x2142c1882706be 0x8840f980710bee) (w 0xbec0588582810b 0x17dc0328221010a 0x66c334406580e2 0x27da032c1f300ca)) (q (w 0x160a038c4930312 0x21612380b103ca 0x26da058c06510f9 0x1b7c21d41a38936) (w 0x25020f9c859104e 0x9c4428827011e 0x14ec27987ff01c6 0x23e41b80b10f6e))) (q (q (w 0x1edc110cd251125 0x300c20641f383e6 0xeec02d85330533 0x13cc0e88c75045a) (w 0x23c36c81f2845b 0x872047c0b1106e 0x7ce0588859097e 0x2c40f986df10b1)) (q (w 0xb44214802e83e7 0x31d411682030552 0x20dc34a82e103a2 0x7cc3db80b10c12) (w 0x4542c6402f910a 0x23c0f9802f1092 0x1b7c1d2402f8162 0x9ac20e408f90b2)))) (q (q (q (w 0x19b4357861703e7 0x197c27983cb0a66 0x2c4017853b169e 0x80c36c82208407) (w 0x20dc058802f011e 0x3f2017c88b0f6e 0xc4c10c8b69085e 0x13dc045806510a6)) (q (w 0x1a32047c0651042 0x19b40dc8a0718b6 0x2c436f84f30a76 0x112c55d420390b2) (w 0xdcc12587590dea 0x19b40d68248843b 0x379454542218a76 0x1bd2116c12306f2))) (q (q (w 0xb9c12580e501d6 0x1f0c167839719be 0x125464742499b1e 0xdac08a83b484d7) (w 0xbee42182d18a92 0x194440868b0492 0x19467582fa86bf 0x194440868b06be)) (q (w 0x19a42e9824885f7 0xb4442442498406 0x21342798aa285a3 0x924168865f0d16) (w 0x174c101866905f6 0x92467586688493 0x224c34582d08493 0xfba124c5d30492))))) (q (q (q (q (w 0x222447883370db2 0x19443c853b0cda 0x9dc30e843d0c66 0x14ec5ee86d911e2) (w 0x19b412488791112 0x19a4116866900ca 0x181c13942038406 0xbc10180651042)) (q (w 0x9ce07185908493 0x14cc331812f06d9 0x13cc1e58607169e 0x92429d82d18cda) (w 0x10ca124c203005e 0x22da17dcb4f0cc6 0xd7e6758801072e 0x181c20c81c503e5))) (q (q (w 0x216436f81b909e6 0x13620e2c0b10a76 0x48c54589eb0d7e 0xbc0e2820283e7) (w 0x14ec139835e838b 0x71412482030162 0x213436c80a684e7 0xbec07181e5116e)) (q (w 0x2c429d84f30b22 0xbc1018273045a 0x2092053c249038a 0x1cda0e2c0a70342) (w 0x29c43d853b0cda 0xacc1c4420380ca 0x38c45b422d8432 0x211c1988787032a)))) (q (q (q (w 0x1b7c101888f045a 0x19443d853b005e 0x80e0e280a71106 0x194053822110f5) (w 0x1072110c0a7111e 0x239c584849b078e 0x1a3c110422d89e6 0x29c0e2820310ae)) (q (w 0x6b43e7822c838b 0x71442384f3022a 0x194053887b0a76 0x14ec168802e838b) (w 0x29c0e2806510f6 0xa62101c5d3038b 0x12740f3800f00f2 0xf2c5a782fb0a66))) (q (q (w 0x7142fb820309e6 0xbc053887b0a76 0xd2c410402f80ca 0x199410a40a780ca) (w 0xd8414b41c58cb6 0xbc01980a70276 0x23c019c06510a6 0x29e16489c4811f)) (q (w 0x23c09d826d052d 0x19401788530066 0x23e6948a4e8067 0x68601781a10b05) (w 0x68425180c11101 0x6842518b9300ca 0xd4a019c0330726 0x181461f406586f2)))))) (q (q (q (q (q (w 0xbe2060c6630cb2 0xd5a101c6b71492 0xf1c10187f7016e 0x197c33386630936) (w 0x19b45198b090cb2 0xbc08a84f30a76 0xee2019c0330342 0xf4c2e640b7819e)) (q (w 0xfb4201420383de 0x14cc081800f1806 0x2c429d84f3145a 0x21430c81a103de) (w 0x91c1e586010b8a 0x19b401780330b56 0x15ac27684da805f 0xfa430285f08067))) (q (q (w 0x2c628e86a2810b 0x136a0d0c19d06dd 0x7e46af42218ca2 0x9263058ae0845b) (w 0x9b62b3852d0b35 0x394075822d1579 0x195c4b94273859e 0x1b6452c42978c96)) (q (w 0xace2978b8a8533 0x8ce32382d30465 0x15a427683e309b5 0x13b42b48aec8593) (w 0x136c33185f485a3 0x19e44b643318cf6 0xd7e2b6859c8697 0x56a110c64b0441)))) (q (q (q (w 0x19e401943618262 0xdb632a8a5e8067 0x5120d1c5350345 0x343a009c1490026) (w 0x1d621b7c20907b6 0x36b21d2cb511646 0x2b1a1d4c6790ad6 0x2b640a2814b007a)) (q (w 0x1adc34586e48763 0xd1422043b58d6a 0xf4e30586a68773 0x29121eac5170829) (w 0x12e4259803d002e 0x17921edc1450296 0x142c0a4803f0082 0xb5401f897087df))) (q (q (w 0xc1c18580130292 0x136a206ca7d14ee 0x148a20cc65b0cce 0x63a211c5590ab6) (w 0xf243cd442f8afa 0x10ce00388508793 0x72432082490b91 0x9261a082eb05ce)) (q (w 0x10ee013802f10c1 0xd2a220c8ef0ab9 0x15045d2434b8ad6 0x3a407887248887) (w 0x366418a444b859e 0x3a46cd445382ae 0x12fe24884b28947 0x2812266c313181d))))) (q (q (q (q (w 0x2a4c2f044d38a72 0x14744d545038bc6 0x143e0dc8a088a17 0xc6a291c52d0b39) (w 0x19ec04245298432 0x6dc2a189e2810b 0x12244f1458d8912 0x13bc098809c8b77)) (q (w 0x39c07686f4813b 0x17ac14f863a8b8b 0x38c50645d98be2 0x178e27a8d7c8bbb) (w 0x2e0a2b4c5691705 0x19d459345eb8ac6 0xace36c82b28beb 0x18262018c4112e5))) (q (q (w 0x2c3a30ec0e50dd9 0x29e2319c71319d6 0x31232ec5a71b22 0x147444a40c580e6) (w 0xbd445a85b28cc3 0x19a61678bc68b67 0x119e233846b09b9 0x34e2235c7bd0429)) (q (w 0x169c2f288e30516 0x99412d83a28d13 0x1a3619e822c84cb 0x25dc1dc80e501d6) (w 0x1a4e16783091216 0x1d8c090805d0571 0xa043ae87550dea 0x5c202ec3a3073e)))) (q (q (q (w 0xcbc0c14171834e 0x1cf4183417b82f6 0x20ac084886a865f 0x1aae37083b28d53) (w 0x130a357c56317a9 0x4242f146b38a6a 0x1ad629e8d6c8bc7 0x19d424e81030985)) (q (w 0x130c01689bc8207 0x14f42f18b1902ba 0x27c2cb402d837e 0x4b427046bf8a3a) (w 0x1c1608281548dab 0x204240846900f5 0x11a60c385a080f7 0xe822d0c45d1241))) (q (q (w 0x1072386c6c70b12 0x6640a5471782d2 0x131e08084c68e4b 0x22ba39bc3ff0981) (w 0x1ce6231845f1172 0x18405e80190295 0x2360468aba8033 0x2f633c846f0d9d)) (q (w 0x16ac300829f0be1 0x18dc31d867b07d2 0x11be03b8404853f 0x2bca14cc56b0531) (w 0xb5419546378102 0xe361c686c48657 0x2d9231dc0ed1a35 0x66c573473d87e2)))))))) (q (q (q (q (q (q (w 0xf2c24e84c68e8f 0x19ec26f449d8ce2 0x1d360898cb8898f 0x25ea3a8c54712f5) (w 0x6323a8c751126e 0x28c13a8059076e 0xe8202cc1a9026e 0xde4206874704b2)) (q (w 0x28c064418d8336 0xa8e34882a28193 0x18721dbc2590819 0x4c4470440d81d6) (w 0xfee1fd84e08c3b 0x274c07580151215 0x31624380c48eaf 0x6a452883831999))) (q (q (w 0x1e1e4f784468707 0x184637987dd0c21 0x149629584110a49 0x7ac2e3827705f1) (w 0x13fc4b542778ce6 0x1b14361828508ae 0x19fc570842d073a 0x612142c341119a)) (q (w 0x18fc34f86a3063e 0x22fc65184d5050e 0xfc4e741858246 0xf0c055403f8082) (w 0x190449140ab87be 0x74c21689528787 0x13fc33f88cd0d42 0x226c22b867f0d46)))) (q (q (q (w 0x12431941d39232 0x2a2c45b830b0026 0x4f41cf43df8246 0x18ce31d84b88a57) (w 0x18ee6728aa91335 0xd0c1ce825b0d41 0x226c1478908873b 0x1ea60b381908d43)) (q (w 0xaca3d5c7b71115 0x19ac09742b38aca 0x80e3398202825f 0x17aa2b2c4f31829) (w 0x6dc2dd45eb893e 0x16ee25086d4836f 0x2aa36ac57b0e71 0xddc53b40ab8092))) (q (q (w 0x114e27884528e73 0x24da1f7c5f907dd 0x35a420447b38202 0x1c2fb800f00ae) (w 0x36c0ae810501c6 0x13e4045831302b6 0x4ac67b47b5838e 0x2c142cd47bb801e)) (q (w 0x376401b815507f2 0xf941f6800f01f2 0x1eac0e384f907ae 0xde3da8007091a) (w 0x71410a865912b9 0x17dc00680f90256 0x1c3d5879b0b56 0x25440718958801b))))) (q (q (q (q (w 0x3c03b84090776 0x13e42fb8037001a 0x552006c7b5000e 0x20408283cf0b62) (w 0x17dc3da879b001a 0x360e384f9000e 0xd44536805312a1 0x1e400385f701c6)) (q (w 0x193c2f84037801e 0xd3c01b85b306d2 0x21042e785ef057a 0x2bc2e983ed0422) (w 0x1c2fb800f00f2 0x70c1d74037861a 0x8bc091830b06e2 0x7dc10789af05e2))) (q (q (w 0x716003830d0ba6 0xde01b80ff03f5 0x2bc4138b370389 0x240f18083047e) (w 0x1c2fb830d006e 0x17ec5f94009801a 0x12342598427028e 0x11444bc403792a2)) (q (w 0x2fcc01b889d0006 0x47400682fe81ff 0xe22004c009001a 0xb3c184890b043e) (w 0x476091800701de 0x32cc5d4851301ed 0x1dac33b889302ca 0x17c112800f042a)))) (q (q (q (w 0xf5c22881510076 0x17dc5f98d651af2 0x20dc09187ab0b56 0xb5432080e701da) (w 0x19cc16682f90392 0x47442480e306ba 0x9c448879b0b5a 0x17e00382fd0f6e)) (q (w 0x3764129816b1751 0x17b41f6800f0c62 0x3de33b8b5f142e 0x7dc07b83531125) (w 0x11e4091805f0616 0x1eac2d582cd04ee 0x16b408e88490bee 0x1edc00688270f36))) (q (q (w 0x1cbc0718009000e 0x1edc09180ed01ce 0x1c004800d104e 0x109c28c80fe80bf) (w 0x123402f84b50966 0x3441385ad0246 0x243cd80271122 0x35a41244009800e)) (q (w 0x1c2fb80ef001b 0xbd4071803680bf 0x13441aa82cd05ae 0x224c5fa86770c62) (w 0x35945a9806507ae 0x2124339831b0246 0x17dc246813b00be 0x16ac2d680271122)))))) (q (q (q (q (q (w 0x1c42c879b0f56 0x1c6400280f2806f 0x148428c87c519de 0x114430483bb0962) (w 0x9c5f9889d07ae 0x17e00385f7091a 0x33840b880211a41 0x10a45904065904e)) (q (w 0x15cc5c0889281e7 0x8dc00780650a9a 0x17c08c81270366 0x22443db848d01c6) (w 0x209c27c8859004e 0x11e43398009006e 0x1e6c42485f70b56 0x23b202fc0070f56))) (q (q (w 0x6fc22183d70a9a 0x25441dd89730c12 0x17dc424867300be 0x1e6c3d585ab004e) (w 0x2401b882709f2 0x17dc006405f800e 0x182c5e6400d800e 0xeec257872d081e)) (q (w 0x9bc0c140658682 0x5ea07bc61502f6 0x55208ecbb719aa 0x5ae1ff83f308d6) (w 0x166c3718b5f01b1 0xf24325816b0b46 0x3dc08e85c90b8e 0x38c03284b10a26)))) (q (q (q (w 0x17c17081bf001a 0x216401b882709f2 0x1e6c3d588910b56 0x2400385f7091a) (w 0xaec6f54037804e 0x216442480e901e2 0x12c427f889d091a 0x2fcc44e83bb12a2)) (q (w 0xa742f98119029e 0x1c2fb848d0b0a 0x17e01b80690012 0x21242e9800d1121) (w 0xeec20483ed10b2 0x3e40828951001e 0x17dc034805f01c6 0x13e40138009000e))) (q (q (w 0x360d980370116 0x3fa02fc0271121 0x109c2db82330242 0x93c17582e712a2) (w 0x209c1a080ef134e 0x3402f800710b2 0x10467740698012 0x12cc2138519028e)) (q (w 0x174402f848d12a2 0x2fcc44e84510ba6 0x1c00688270246 0x324435d86e281b3) (w 0x144c07bc5191ae2 0x122445283bb0962 0x161455588130112 0x148407b411d8a9a))))) (q (q (q (w 0x22941dd84b10a26 0x47440880890912 0x1040a48195032e 0x36407680e71a12) (w 0x22741eb854d08a2 0x174c2e8812317e6 0x1c2c28859104e 0x3402f8027091a)) (q (w 0x157a020c009006e 0x1243e5830b06f2 0x148428c81510f3a 0x3b4073822308a2) (w 0x1c2fb848d01c6 0x19cc44e8bf30b5a 0x109c07f404983ca 0x1244a884b30a0e))) (q (w 0x161444e88591092 0x2401b805f091a 0x48c02085ad00d2 0x2400688268013) (w 0x34cc54c876e8013 0x12342088519049e 0x6f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,6980034645),(4,15100207189),(5,1040455223477985427),(6,123705326493781),(9,17593863946245),(12,2951623180726640427013),(14,8412530502476195242009),(18,22542136057863),(19,16979255381),(20,1040455223410622617),(22,73752777004220178804973716),(23,16980287575),(25,1148541614467727558),(26,70126110225840184721842312),(27,563004935110320213),(31,47830232276999),(33,468396903785209861),(38,9076843046387410083975),(39,9408979022453518598337),(41,1044949476047913029),(44,67103315980369258987192455),(46,14456672959355533238530143528209760260),(47,8322211925),(49,103592138285064197),(50,574473393843658247406673633301),(55,1318976),(56,4685945929314257821783),(61,7969925792727800356997),(66,1040455773166313638),(67,623991905946860888497117528197),(70,468430992672440327),(71,307040565540767977725334290478),(72,8117526762517664243845),(75,959364587232329875),(78,123709488152729),(79,68725181653069),(80,11342594185),(83,7121298999747529744529),(85,3763487110844574400551),(86,76473081297118850762317849),(87,1031430429688012936),(88,563017030140862524),(89,69825498669118),(90,3350807),(91,3099161103420054618116),(93,4095636594410358423596),(94,77380661434350473288736961),(96,127007754363015),(98,923325894273106055),(99,62870636553997930703454343),(100,7674638256168252833927),(104,562985691710447648),(106,155037179535383),(109,7969822190145161552008),(111,247613700556247612757293187076),(112,968371786755506323),(121,4021840605965778468868),(126,117108257235078),(129,990910679572979859),(134,131406270963909),(151,1139538264443338957),(160,8264952076524132671509),(161,1324114371378741267),(176,1062975419295539364),(177,722987208486467894123423760388),(182,1126021967399051411),(188,88255274563517779733061636),(192,626473226486808366750536974510),(194,37782400265222017874559001),(196,4095650118955552137298),(198,572010483352281110),(208,436884902009708561),(209,17114554581),(215,436884902143926289),(219,123709823836305),(221,8560320698775009263749),(224,563003286044188704),(230,16980279383),(233,4686036000755103023164),(235,454892702778163205),(236,141304358510688),(238,30226540096645993136242764),(244,101167217877125),(248,8412526004925089783828),(249,4685941425714160517145),(250,1035953271506542656),(253,106115020169364),(254,29017724957491957525372972),(257,8707894651364685815941),(265,76776124661002921754230972),(267,126455716831366),(269,571992889958408224),(270,2089303610390326793530683911454724),(272,1103503968993730758),(278,2140020493476518051844),(282,11342520344),(285,8560329651540653170713),(288,472934592031678486),(290,140199880671404),(291,127008962683044),(293,222105711403052),(294,69521499453781177245638677),(296,1031445275242340500),(303,17114325164),(305,106115020169369),(306,59927746158624),(307,572025876515348512),(308,9445881501854723408032),(309,51682885181459),(310,8302021240249244057760),(312,68726054076475),(313,119988027657779468155691029),(314,95119098388615),(321,1819489987478298665),(322,4686036000755103023157),(324,3355828239),(326,436900846203306001),(330,1031441426750316692),(331,9298271529816292950212),(332,9408979014756534509774),(333,105014636109975),(335,1144045712361316558),(336,10256777048638680662034),(337,77380661402825826122817742),(338,16040902799),(341,1783457341564592145),(344,292763115857379348),(345,1148557008301678808),(349,47834259169287),(351,9408965512753275568303),(352,1031441426616230041),(356,1108009217821393103),(357,30226281806164425760096260),(360,1153045214095073440),(366,76473634987712128386293907),(367,572007736318550042),(374,117112150016204),(375,292756517445337105),(376,846777897163456660),(379,1148555359436914863),(381,8449622216635707629732),(384,106115288473640),(402,108312969494662),(403,534849946030915780637762986004),(405,549473243426676762),(406,127008694296791),(407,4648867770489419169814),(408,71939609662750368669941926),(409,51683154124822),(410,83568588398613),(419,32989308690452),(421,1148557009174143191),(422,1139511872942538905),(426,12685058222),(427,139100905971886),(428,16980091054),(429,572024227247915055),(431,9445746396616225120416),(432,7969961814928219381896),(433,19647295310230786880356356),(436,1112492474403037332),(438,1130522268155822230),(439,56630687506439),(442,47834460266516),(449,869292044929081486),(450,1153060609606852813),(452,3763527633344072458260),(454,13503588686185123004494),(456,8818584112559427944598),(458,3837107435809445961735),(460,1031430429688086681),(462,563017027993190445),(466,14610384306913283522592),(467,38387969853559771127824421),(468,1148557008301646014),(470,7859141730650706591892),(472,30528771529027800646492180),(474,76473561164705937688625340),(475,19647332239749381525544982),(476,562979093835259945),(479,391835709717291015),(480,9408978994411810848921),(481,69827243286566),(489,130300517253180),(490,15053106167432971141196),(493,27808430148951556166459412),(495,391859351230611481),(496,37782953708079925550268453),(503,3800484196624749502471),(509,74357535061933774001586313),(510,139103590523025),(512,6308945939),(518,1769943792292634630),(519,563000534983155748),(521,1139531663681945745),(522,224306412503116),(524,999917878962077875),(529,38386936975519726260879436),(535,7933032301282316206230),(537,963875880353570880),(541,139103254085719),(544,3542202753600629358668),(545,1013431976446238880),(549,25995041347459373445849094),(553,64986847164746526734074004),(554,828761848916770969),(557,1148557008704381135),(558,14429642884),(563,1076479072627450006),(564,77379554490087314971680919),(566,4575080794195117850661),(567,7969930297429825101959),(568,1071978770997584007),(572,1044961022799421573),(577,139101174472756),(587,69826370846779),(590,125908847075475),(593,1787975784867209222),(594,990909028627644563),(597,30831076793430702073430092),(607,50583239294995),(608,990910679573102740),(610,1031443076219551892),(611,8523395679932775022742),(612,9261364524272049627284),(614,959372834844647572),(615,252559415014366389790031659014),(616,609136625549358371544742027314),(617,9445746394417000456352),(622,999917878962077846),(625,140202229817479),(627,123709488275664),(640,959372835650085017),(641,98531513050719486512644174),(642,130857387729111),(643,52232909922324),(644,1139541012484047021),(645,563009333559468052),(646,8560329651540653170750),(647,9445746394417134698689),(657,77379554490088964776173728),(658,1567320846489067604),(659,51682885386247),(660,105565532651561),(661,2398355985746165424149),(665,1139531116745236676),(667,56628070391816),(674,9224371956932157210771),(680,1783495277937418316),(688,9408947493957323702462),(690,1099002018432434381),(692,74357239914028594649227399),(695,1819524072674279468),(705,1139537711398584407),(707,572024229395554336),(709,9371594577066536214561),(710,139103322169489),(712,1031448024491663508),(719,57181517258799),(720,1040453574210543748),(722,69822545518633),(724,139100570427539),(727,722987208043732520057752944644),(733,9076770979995400216723),(735,495453140528414767),(736,9261373541367915528358),(737,139102516609205),(738,1824004580007124998),(740,1062977070777794724),(745,15436906601),(748,76775866388575340004491462),(750,972894630654484501),(753,123709353918617),(755,436884902144081945),(757,9076811514592278274183),(759,1071984270166769830),(762,8117553797861740028052),(772,623995532835148849704026554564),(776,4575283477618826264620),(782,7969961819877632319624),(787,76473782489599975722582164),(788,1148555360443424943),(789,120960574849177),(793,27808430148951558582378502),(795,10268852361),(796,563000534513369133),(797,38387490409358886655369260),(809,1153060607929073880),(814,3837386693622905561120),(816,9372080965826292457557),(820,68723839246372),(830,1842023930479697924),(832,1153060608063275196),(836,311992325771709995265305296940),(838,309503447895647244559117860868),(839,572004985794371609),(841,4611924731750043033622),(843,7564047865917767483525),(845,9445602263833815384224),(848,69827377741871),(850,67623992074276),(852,1143996227424780312),(853,628949710548619545502945837216),(855,9076811514592278274198),(856,47832111587335),(857,9002997515050207035540),(858,1013431976244936864),(860,382838957635182617),(863,563003285440143392),(864,14631444625),(868,69825297096763),(871,9445881522749001294014),(872,9335151509363719110844),(873,1153061708313116862),(874,9445881502405955821775),(877,1148544912465641617),(878,123709890871500),(884,213856219611140),(885,1153027620096901289),(886,216055242866692),(887,218254266122244),(888,414377898519330836),(889,213858904293420),(890,222652312633348),(891,3318039),(892,224851335888900),(893,31435797989182994966487072),(895,139103322218702),(896,3252489),(897,3350793),(898,7969714099905612546181),(899,27491079413798),(900,7637744768020833747080),(901,7969952807730374049939),(902,38387453493360987906490416),(903,127008023158934),(904,7231862348606625349765),(905,5838979091),(907,13826097307),(908,3252501),(909,28412966872728175315566596),(910,3318037),(911,126453971042345),(913,1108004270019068039),(914,436862909092601864),(915,1112516666678870180),(916,118761551667347),(917,38385534833790349327089670),(918,563009333223759925),(919,30830818516475327010717700),(920,37782953708079374922121269),(921,3318043),(922,3350811),(923,8117540287063730061449),(924,35737282281494),(926,8523368657784918950023),(927,3318049),(929,7969822190145161560196),(930,3252517),(931,572010483352567833),(933,4648867771589669011493),(934,14295408774),(935,3252519),(936,1004421478589571220),(937,3350823),(938,216057927548972),(939,29139205824517),(940,217707194990636),(941,216060075294796),(942,222105241501740),(943,224854020571180),(944,436871705521209361),(946,1819489987679658030),(947,56628405936150),(950,31133160660864922755940356),(951,50583642480708),(953,436871705521192977),(954,2576140873485902440573578494033964),(955,247613700556247612207537471494),(958,1783461190794854444),(960,463918593932075033),(961,436896995362414609),(963,40546241087151246336802813209816236200),(964,3252549),(965,999919526551486614),(966,3318085),(968,238718270792957957),(970,3252551),(971,65289115531164275298214036),(972,3318087),(973,15302197353),(975,222657145061452),(976,217709342736460),(977,14942268070955837972498),(978,572024229395554366),(979,9445881507353825239200),(980,999903583431557262),(981,15436415081),(982,33539064479766),(983,51682885648391),(984,3318097),(985,990910679573176467),(987,11275149415),(988,7268503610982702424105),(989,7969822190145161445508),(991,88520685461526),(992,3318109),(998,3318111),(999,1013430876934627488),(1000,15089549252181843058694),(1002,9003002016997009727636),(1004,14631403599),(1005,127008492937429),(1007,69218973125734253294755900),(1009,53332488609824),(1018,140754468642868),(1020,1148541615004664012),(1021,140202833862860),(1024,4026966036),(1029,1824027674583752780),(1048,69823350833184),(1099,463924093772251215),(1100,382835107532316694),(1101,69827377741886),(1102,51682885672982),(1103,563009333223923780),(1104,69825297276990),(1107,77077323026176458423279776),(1108,382828510462550021),(1109,46733271146521),(1112,468430990793293846),(1121,4161183766),(1124,1148536666665402521),(1126,69827377725500),(1127,84122774159492),(1128,10268893316),(1130,9002984002601855647877),(1131,972894631594729605),(1135,12953575596),(1141,8302025742199402438809),(1142,51682885673030),(1144,9408979022453115945148),(1147,118761551667348),(1148,1044961022799683748),(1149,7932820611758193541265),(1150,119307280056406),(1151,53332421550148),(1152,977386682524008512),(1153,9003074083391570215081),(1154,9076843046387410722982),(1155,1040450275608510614),(1156,69827377872990),(1157,3557064724),(1158,572017632124526614),(1159,118210855846020),(1161,9003002018649834406093),(1164,69827377872958),(1166,122060287959175),(1167,69827176415297),(1168,8523395679932774531204),(1169,69823350849574),(1172,3173069677454721859588),(1175,1044953874564694152),(1176,106115355779241),(1177,7969822190145161461893),(1179,990910679573176468),(1184,84122639433780),(1185,3320765255823988736044),(1190,15435898981),(1191,9335065929424987136153),(1196,972861642084778119),(1197,3252503),(1202,468430992873914404),(1209,76171329691790631067287748),(1211,4026966052),(1212,3689754181594427990020),(1213,14967038156),(1215,16980336855),(1218,4161183782),(1221,69827377856604),(1222,69823350874150),(1224,97311141625888),(1225,140750441873584),(1228,563000535318700052),(1230,563017029805252677),(1231,81919790981188),(1233,46732801245209),(1234,563000534983155732),(1237,563009333223923732),(1240,563000536661000252),(1243,140202498285778),(1244,563003284902903825),(1245,382835108740366361),(1247,69825297104947),(1249,9076798001593969074199),(1253,119861197504711),(1254,3557081110),(1256,454896551270432809),(1260,141304359002176),(1261,1139529467276443801),(1262,990912327162527892),(1264,4649007398023202455628),(1265,1013430876867526816),(1266,9002984003701568995476),(1270,563003285440167968),(1274,77077544414117043620905126),(1277,12953559214),(1279,562985690770808864),(1280,38387490413869084560539692),(1283,9445872500154570481824),(1285,972878685320454277),(1291,1148526767771533412),(1293,9408852906269715513494),(1294,15301681193),(1296,1040453574210543766),(1298,8560329700476370092167),(1300,8117414159882596286597),(1303,1108004270019068111),(1304,55528894308372),(1308,1837538475210555468),(1309,972891881875767367),(1311,1044953874766020741),(1313,4612172464368527310884),(1319,4575067281746565644332),(1320,106115355779217),(1322,218254736023556),(1326,8191327264457340993574),(1336,14429888659),(1338,1842018978986401800),(1342,4160954387),(1346,549493036985049138),(1347,572010485097603104),(1350,140204712845505),(1351,1139531666433941652),(1352,3837386691975785865248),(1354,4021840609817492029444),(1357,1139548160517644476),(1358,468430992672604201),(1360,9003002018649834406069),(1362,1148536666665402575),(1364,8523227183),(1365,68726255427661),(1367,936845490254913669),(1368,9408979023552426025150),(1370,56629211316271),(1375,255033179362054345897000714244),(1376,1108007568553975958),(1379,30528771529027799841030148),(1380,4648867771589467684908),(1381,4648867771589669011500),(1383,292766964148076561),(1384,1148538315999994054),(1385,722988418740655753939327975428),(1387,972895730905170070),(1388,454914145603756037),(1389,68725651243067),(1390,9408965508355497582782),(1392,563017030878896181),(1401,84122438541444),(1405,405368501919383568),(1406,4685941425713019625513),(1407,7969822201690503454853),(1415,3099287203109908037636),(1416,7969822190145161461895),(1418,118761685311583),(1419,495453140528439343),(1420,7969822190145161560199),(1421,4575283473772683313201),(1424,3689691126247949647876),(1425,68725651284027),(1428,10268876934),(1430,12818202662),(1432,486445941273698372),(1433,184724061036560),(1435,12147925126),(1436,2515249074903823188992562502352900),(1438,140204712829121),(1441,141295700901952),(1443,125908847091925),(1447,1031448024491663570),(1448,563000535318634528),(1449,47834259308569),(1450,436884899660742676),(1453,120960776315013),(1455,1148545463832297679),(1457,53881573187643),(1462,972883633726759060),(1468,1062977070777933988),(1470,66498889919009148279898245),(1472,69827377741889),(1475,562996687028002841),(1476,9076798001593970114695),(1478,572025878663061569),(1479,139102651064525),(1482,77681453772958617790742664),(1489,15101255815),(1496,1031445275242569881),(1498,9003002018649833898131),(1500,1031443076219043987),(1503,69823350931504),(1505,69823350849558),(1506,69823350874134),(1508,127008022667411),(1510,1062977070777794597),(1512,563003285440184388),(1513,9076870068535266394247),(1515,1108005919353659542),(1516,125908376821907),(1517,7969822190145161576583),(1520,1837521980522930254),(1523,4612122903329531928601),(1524,563017030409134125),(1525,51682885287958),(1529,47834460635158),(1531,1837528577726980174),(1532,4685878361574743728172),(1533,1148541614467588280),(1535,563003285440069692),(1537,15101280465),(1539,1139532205316579349),(1541,14832804046),(1542,563017029805056045),(1545,9445755388970327834793),(1547,12027628455864977121286),(1548,15053110685878018891834),(1556,125908511531156),(1557,9335178535359059173437),(1558,77380661294670157846200361),(1559,572025879535558743),(1560,563003285574426644),(1565,7859182263047822712980),(1566,1031445275242807444),(1576,9261364524271848161428),(1577,9445881507354093748384),(1581,9445746396616225054880),(1585,436884902009765913),(1587,4612122914324513988628),(1588,9002984003701568602245),(1589,139102651064468),(1590,9999654948),(1592,441397847687389234),(1594,463926291520200745),(1597,56631627259945),(1601,2990417),(1603,47833453633555),(1604,4094124070),(1606,1148557009039884481),(1611,5838782483),(1612,563017029335531597),(1616,65289927187903518518485139),(1617,51682885287961),(1620,391841756427231236),(1622,292766964148019217),(1625,38386900045993434027507756),(1626,1022438075987951764),(1628,117107988676740),(1630,30829305680793252013326340),(1636,16980353230),(1639,495453140527947798),(1641,69825901010991),(1646,38388006877664403509452853),(1647,454899300049502253),(1649,1783478785128718412),(1650,1648378493358686257),(1652,120960574496901),(1653,47832916992025),(1654,563003285440184340),(1656,56629010014249),(1658,10133946421),(1663,68723436593172),(1665,9999712309),(1670,47830433603591),(1672,549493036447842323),(1678,84122639843460),(1681,454910295165779973),(1685,1842007985816510510),(1686,240188478282967622498522669102),(1688,436884902143983641),(1689,68726725238869),(1690,999917878962077849),(1691,122604069830694),(1693,4612122914324849532953),(1694,69827377856572),(1695,2576175538225075449395465706487852),(1696,572010485164728400),(1697,255033179472752825838554259477),(1698,2140029502324100751364),(1699,4612122914325990383641),(1700,4161232934),(1701,572024229798355023),(1702,68725584339012),(1706,69826370871355),(1707,67076786634771),(1708,495453140528185385),(1709,2028468767025094827491581881270276),(1712,139103590605013),(1713,8523726907),(1722,30829748429675369062522886),(1723,119989724911358835788398615),(1724,563017029469773901),(1728,46732801286149),(1731,4575080794195117850668),(1733,240189082819664412155060797484),(1738,292768064666509353),(1740,7932861148003331915924),(1743,631424986976103888759909777558),(1754,572025878461669447),(1755,572025877991931983),(1769,9224227824150016016556),(1772,15101305038),(1782,4501505510174120886311),(1784,69827176546369),(1791,722988418814451728636589441028),(1795,8523595835),(1804,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2020c1891211 0x35e40ee40498ab2 0xdc2da876e80d3 0xde00385191a66) (w 0xe32038c15f05bd 0x28e43f984150ab2 0x34f4130897681b3 0x300c28740f7868a)) (q (w 0x218a07fc32d09da 0x24428411d804e 0x1c1c1134121909e 0x18041e785ca828f) (w 0x54619087ac829f 0x19ec2d586011209 0x31604a80c482bf 0x237c4fd809302fd))) (q (q (w 0x4045da416b870e 0x5ee2eb872e82e3 0x2d4c26a85530155 0xbc432417f8246) (w 0x141c2204189804e 0x6260c48870838b 0x36d210ac5630839 0x1134484422388a2)) (q (w 0xc34053422f889e 0x8ce0d3878a814f 0x159c29142378af2 0x93e04087048493) (w 0x22c2137c53d16b5 0x29f213bc5fd0402 0x1ba416a80d318e2 0x98456987410de6)))) (q (q (q (w 0x169c4b28b31003e 0x98622189ca81a7 0xa760b485310a21 0xb7e24d852d169d) (w 0x7cc2aa85df1219 0xca460c41f38246 0x4c42788a2085d7 0x175c05542fd8afe)) (q (w 0x49464b871317e6 0x2ad410e4125800e 0xfe01e803e843b 0x23aa081c53d0205) (w 0x297217fc49b0a5a 0x2f6a18dcafd07ae 0x3a190c13309e2 0xd8a190c3211942))) (q (q (w 0x1fcc67243298eae 0x35543d2820b0ea6 0x82e52783231912 0x246419d87a50c75) (w 0x82c12c83790cfe 0x63408f832904b2 0xde453e88311552 0x2cc20c6c19b0e8e)) (q (w 0x2d4150420b8bf2 0x123c248841517f2 0xabc4ff40b58c8e 0xd3e0d3815c8653) (w 0x1a821a8c10902b9 0x1d3461443538aaa 0xf260cd89ec870f 0x282c06d8057001d))))) (q (q (q (q (w 0xf44260405782b6 0xf462e2875c81b7 0x1f9c20a86131a65 0x13942f486d687db) (w 0x113e34586e687ff 0x1a7a235c1ad0d69 0x122628f858f084a 0x190c18489c30bc9)) (q (w 0x1bca257c6470916 0xdf4195450786ee 0x2d46f6432b8d0e 0x148e654889c8a1f) (w 0xc6a2acc1f702bd 0xc6e1bc82010bfa 0x1c12235c57308d5 0x4c42d0831500fe))) (q (q (w 0x106c151455f8052 0x98627682608547 0x10720a3c1f9028d 0x11442f0441b8f4e) (w 0x1686213899c8ae7 0xde410083c30d85 0x4fe09f82288787 0x10722d8c11b157d)) (q (w 0x27d22b4c5eb0ad2 0x30a400e43f187e2 0xddc3be45b38996 0x1d1438e80f50e26) (w 0x16de00f81db0e92 0x4722e7c5270e35 0x14d44ee411d805e 0xb1c46f87a88baf)))) (q (q (q (w 0x14e406d42c794a2 0x15546db84aa8bbf 0x179603b8b108957 0x106a1eec79907b9) (w 0xa8a2f4c5410a62 0x44c46a42a38aea 0x17b60778c668bd7 0x30c22f9c0ef1861)) (q (w 0x17ee24687af0946 0x1f8434f8d790c25 0x19fc2aa83b90bf6 0x219a2fdc51d059e) (w 0x7642578ac11a8e 0x2a34134857f1122 0x80433c87670232 0x9a60d5878110e6))) (q (q (w 0x47c395813f1215 0x26143b3837d0236 0x1eac13488930402 0x4ec1708319106e) (w 0x2e8c007413f9116 0x151c14b8a2e84d3 0x12645a383cb1816 0x116405f429789d2)) (q (w 0x28040d2822f1212 0x123c290851d19ba 0x5400d87770972 0xc00080230eae) (w 0x1cfc3b18179056e 0x1d643ae87550e8a 0x3bc4d188ab067a 0x61678cd301ee)))))) (q (q (q (q (q (w 0x14f416f87cf0839 0x7f443e841f09e6 0x12412085550ab6 0xa5c439812319d6) (w 0x174c4a6800110ce 0x1bc44580f70bee 0x72463640499122 0x21ca0bcc2fb0b22)) (q (w 0x129424a800f1746 0x75c19b833d157e 0x14f4279826f05ce 0x159c14e41a5859e) (w 0x130c20e864d03fb 0x122c0d280e311ee 0x5e444285a70c92 0xb3c279853d0f9e))) (q (q (w 0x226c2448bf882f3 0x3820d2c67f01ee 0x4040b28ac10cb6 0x28bc60540e1826a) (w 0x3c2f58b5b0c96 0x13a424c891d01c2 0x15540f98ca281c3 0x164c0cc8b3283e7)) (q (w 0x1d7428b87b10b1e 0x3842a68e07034a 0x21f46a581f310e6 0x19fc66980f702f2) (w 0x2afc248864882f3 0x40eb833d0b4e 0x5e443380ef1156 0x19fc669806f0092)))) (q (q (q (w 0x222c167889101ee 0x82a000c8930432 0x2b1c37c84a917ee 0x1b7c329404983ae) (w 0x1c9443e417989da 0x2240bc805b1026 0x1244428607047a 0x8242ed84570c92)) (q (w 0x24c42a68a7d03ee 0x1b2418f8c891ac6 0xe4c6698d87063a 0x21cc0778695059e) (w 0x268c12e81c9004e 0x167c14840499156 0xdfc1448625040e 0x696017887282f3))) (q (q (w 0x38c6038867151e 0x8be48589a303e7 0xb3c45581f305cd 0x219c070887283e7) (w 0xc7c024854d19d6 0xe4c23683230d92 0xb3c44581790d2a 0x2952024c1f3045e)) (q (w 0x12409f42418eae 0x81c55482908093 0xa461bf82890c4a 0x11b464485d51ac5) (w 0xb3c11781f30522 0xbc0e642978d2a 0x414b8048839b 0x4fc44583931126))))) (q (q (q (q (w 0x12654688728003 0x138c0074297839a 0x2a946058b5b0f66 0x243a14ec4e90932) (w 0x5b6348857502da 0x2d6c14e841d15a2 0x13a424c8aa51816 0x16e40b08884856f)) (q (w 0x72430584b90776 0x224428e890b1356 0xb7e2f4835e82c3 0x21f40ec84ed0386) (w 0xadc43380ef02c2 0x14f462942b7852e 0x2443384f30386 0xe0217dc87d03b2))) (q (q (w 0x1db43bf80eb19fe 0x124c1ec84890f3e 0x135413584d90c7e 0x48c184820719d6) (w 0xcf456d426b859e 0xe061c0851f063b 0x103437787790f42 0x20021ecc0e501d6)) (q (w 0x154c1ec890b0e96 0x81c104826b0a9e 0x48c17d8ceb0612 0xa5c44882b710e6) (w 0x222c09f80010d76 0x2b2a000c2cf0726 0x5242c486a30c72 0x18fc65e85271a1a)))) (q (q (q (w 0xe240bf80e501d6 0xb3c0918309050e 0x91c442413f99d6 0x4fc34981c903a2) (w 0x174409185f310ce 0x744349417f9122 0x9ae2ba841c848f 0x58214bc7db053a)) (q (w 0x18bc14b886701de 0x91c41b86050bde 0x174418481f7142e 0x91e1f48891059e) (w 0x3bc272848b19d9 0x46438788670afe 0x5fc43983e9048e 0x5fe33b86bb1122))) (q (q (w 0xe4c0bf80ad0091 0x126000813b05c2 0x13cc0e1853d0b39 0x13043df88a682ff) (w 0x1fec24283c70a72 0x2443384f302fe 0x76407f88730246 0x126000804910fa)) (q (w 0x316c24282490839 0x70c0bfc53d0b46 0x2407f8872848f 0x136207fc24710ce) (w 0xdf43af80d90446 0x226c20f80f706fe 0x159c439841d0246 0x1b7c448856d0ae2))))))) (q (q (q (q (q (q (w 0x2443340d98a9a 0x13b42798873048f 0x337207fc0ff0493 0x110c259841d0892) (w 0x219c07788ab0386 0xcb426d87db0916 0x70e124867b07d2 0x6440b88051001d)) (q (w 0x7f40b4864d031e 0x110c3e7841d0936 0xc1c1b8853d04de 0x48c00488670372) (w 0x36444881c310e6 0xb3c12480ff0dbe 0x11b2028c8930ba2 0xc241838151050e))) (q (q (w 0x1544703834881b3 0x8c06c8a550ee2 0xb3c25a84b3084e 0x228207fc25d05c6) (w 0x13942a68e07074e 0x1c3c43380ff0916 0x19ec1f480d90232 0x2b411781f310e6)) (q (w 0x4ec16782e10d2a 0xcf43958836815b 0x3bc2f681611346 0x47c439870f10ce) (w 0x224408c81230236 0x8ec042887281ff 0xecc18c86051826 0x7dc037813b05c2)))) (q (q (q (w 0x3fc18383710612 0x2161678393015a 0xf843d18cb30a4d 0x76c28b851f0dea) (w 0x34f407280eb04e6 0x22ac40089770d46 0x1d643a28085066e 0xc1c143837d0eba)) (q (w 0x19fc07b80ff0612 0x21f405688910dc2 0x4024889300a2 0xeb2000c2cf0726) (w 0x2a52024c8370626 0x1a9c2dc80518852 0x3c42588639081e 0x147405889a50c7e))) (q (q (w 0x133441b4085859e 0x38c3ef888513a2 0x13dc4bb82e70392 0x209c167808510ce) (w 0x1302056c8910002 0x2c6289869d0f72 0x202c1c685d70fb1 0xf942e086d681ff)) (q (w 0x10740fb862f0b02 0x2b2c1c581a3060a 0x3fc44986770726 0x2c452186990c1a) (w 0x1d7c63d87f31116 0x1e6c0e881470eba 0xcf419b82cf0b5a 0x20dc27b88f7068a))))) (q (q (q (q (w 0x2b40de81091876 0x2c600088271122 0x25cc0aa86010e3d 0x13145dc86630c6e) (w 0x3fe27b86710796 0x20dc07f80b11109 0x13dc08488f71876 0x441381bd059e)) (q (w 0x1bd41ca83088163 0x3a4078875d045a 0x17fc0e88a31028e 0x16841e240ff859e) (w 0x1e2467684b90c7e 0x8a415582e3039e 0x2f2444582010a6e 0x16c03b8813001e))) (q (q (w 0x1474127815511f6 0x21cc19e834501fe 0x57c4454147800e 0x46418481f70402) (w 0xb3c0038873028e 0xcf41a280ff110a 0x1d64251890a828f 0xc2414381ff043e)) (q (w 0x10720a8c2cf1186 0x5a61c5823716be 0x2f2443985fb1126 0x93c0aa8077001e) (w 0x1eac2d581510232 0x209c0de81470bee 0x3fc44282190002 0xcf41a280b110ce)))) (q (q (q (w 0x5a20a3c891015a 0x54444985ab0232 0x1c2fd85f70f56 0x22140a384f110e6) (w 0x4413821901fe 0x22440568345067a 0x1a0a3c0b110ce 0x21cc1848bf302f6)) (q (w 0x3c40a8c4f10232 0x5840ae815301d2 0x51c41b8313046a 0x441381bd059e) (w 0x2c820a3c0b110ce 0x10a401185b90076 0x26ac25c800f0922 0x3e4082890b19da))) (q (q (w 0x2a52082c51d01c6 0x26ac25c80230b72 0x89441b41619216 0xa0408c803d1b32) (w 0x1bcc10289850612 0xf1415d878510e6 0x3a416784ad1642 0x2324449416981e2)) (q (w 0x1bcc102898506fe 0x184c27887dd0dd2 0x122c246869f10e6 0x3a40b484b10c7e) (w 0x54a0b4c16101e2 0xc4c11a815d02a2 0xb8c0b480ff106e 0x107c0b080e901e2)))))) (q (q (q (q (q (w 0x219c28e8105028e 0xcf41a281bd0162 0x209c1678891015a 0x11bc00740ad8002) (w 0x2c62788bc907d2 0x221433586d10f0d 0x20dc058888b18f6 0x111421c809916da)) (q (w 0xd942a58183087e 0x13c417080e3037a 0x358c6a5850e8133 0xa4423683231912) (w 0x182c0f840b184ba 0x32341c288370f6e 0x224c5a183c10d16 0x73434a83930162))) (q (q (w 0x152c41381bd083e 0x185c2fb81f081ff 0x1adc2ec88370c16 0x194433180c1009e) (w 0xfa4483800f06da 0x3fc4458bc90cf6 0x152c06c8119049e 0x13c434a8393037a)) (q (w 0x105c41381cd10e6 0x2a34449404f866e 0x242c027880081ff 0x21cc16782e10132) (w 0xa8a027c827039a 0x1c9a04cc67913b2 0x221441b84df0c0e 0xeec1de8cf10a9a)))) (q (q (q (w 0x12e418f86c90916 0xa4428d846d0966 0x209c43984f10162 0x36408c82e30392) (w 0x169423640b1859e 0x153406086c9106e 0x2f244838921001e 0x46412780b11116)) (q (w 0x21cc27882cf01b2 0x2bcc0aa40b1904e 0x10bc20e40c1849e 0x33c41b8897f02ca) (w 0x30441b8bc91116 0x2002082c4f11b32 0x414071890b0162 0x73443986950262))) (q (q (w 0x2b4420e40b1904e 0x3c44283eb017a 0x13c407180f91462 0xf0441b81cd10e6) (w 0x2644e540bd837a 0x19e42788bc90b76 0x93c05e80c08133 0x21cc04c81bd09e2)) (q (w 0x9aa04cc393039a 0x230c1b88ab10d9e 0x2d0c33c80990232 0x13c0de80b11126) (w 0x21cc34a88270726 0x31a4007404f839a 0x13c4099812d01fa 0xeec63a80488133))))) (q (q (q (q (w 0x13c461489e5110a 0x12604c870f1116 0x22141058c2b1001 0x19b41dd83cb097a) (w 0x1072058c0e31116 0x2c4299840508c2 0x1dc1f584dd06da 0x264387804901fa)) (q (w 0x13c433866d171e 0x209c0e6887309e2 0xd7a024c001015a 0x13e41af86dd0a82) (w 0x93c68e404f87c6 0x8044588119172a 0x15c18988370f56 0x166c1fc888b07ae))) (q (q (w 0x13e40e385630a62 0x110a02bc3eb07d2 0x13c02b89cb0ada 0x13e43e84f9038e) (w 0x1f3c1f9826d0839 0x42429e85e311ee 0x3443381c709f2 0x13e43e804f10e6)) (q (w 0x55428880dd119d 0x4243ea87370c9a 0x71c2cd8ce90936 0x15e2b384f90a5a) (w 0x266004809d10e5 0x15e413805710ce 0x21f4413804f0131 0x764269841a8133)))) (q (q (q (w 0x14f43e7409d90fa 0x2c627c81c7015b 0x1014260807701f9 0x10742428539078e) (w 0x15c04c88670162 0x12443e84f9009e 0x24da000c001104e 0x13e408780498a72)) (q (w 0x15e57f8320809f 0x14043858b19001d 0x21cc00688671282 0x71c27c8aff00ae) (w 0x28ea006c849061e 0xcdc17c8b530056 0x11fc449867f0d46 0x130420e809d0a26))) (q (q (w 0x177c333848b0936 0x161408b88d7079a 0x219c33a81cd1122 0x40c00740998012) (w 0x212400488670132 0x266000800d104e 0xbe4192802b0809 0x1074110841908fe)) (q (w 0x2772015c00f1396 0x2cdc221802b0a62 0x21cc538856d06ba 0xae00088490132) (w 0x2443380ad0839 0x2642968aa08133 0x2443386750aca 0x153429c859a813b)))))))) (q (q (q (q (q (q (q (w 0x126c26a8c030132 0x24433809d0916 0xac5d188730246 0x400688271092) (w 0x148a006c2490372 0x12342588c310042 0xae0e688910a3a 0x134204ccca910e5)) (q (w 0x1eac1cc85ab059a 0xd7413183690f36 0x1c2fb809917e6 0x840718849061e) (w 0x147424684b11862 0x21cc01581cd1122 0xae000800d10fa 0x1eac33985ab0c11))) (q (q (w 0x30c407181fb0f36 0x12c45f983bb07ae 0xac41384fb0246 0x1474003848d0bee) (w 0x21f40008849094e 0x21cc0e68891001a 0x28c03987088057 0x2540078a51083a)) (q (w 0x60c04884a502ce 0x144c1ae85d702fa 0x18d42384099836a 0x24c0078253083a) (w 0x2442528167012a 0x2462eb817d0306 0x5cc0b280c70271 0x2a40c88193058e)))) (q (q (q (w 0xe2c0488c0b0902 0xd742a685551126 0x209c4398393030a 0x204c4248099036a) (w 0x224401588670002 0x3443e8873039a 0x1e0c0fd88368123 0x209c00088490122)) (q (w 0x454006887d10e6 0xac43380011092 0x13dc0d887968123 0x219c048830f1282) (w 0xae00088490056 0xc3c27881b100ad 0x26608a85b28123 0x204c21e8199064d))) (q (q (w 0x19bc2a580c50d6e 0x15f42bb86e1083a 0x138c09b836d0a9a 0x2cdc37583eb123a) (w 0x38c43e8091104e 0xac1ae883703f6 0x27600680011092 0x7bc3338723001d)) (q (w 0x19cc1b482f105ea 0x15dc062841c8153 0x1dcc48e88130afa 0x29c405480e3166e) (w 0x132c1ae809d003a 0x21240158091104e 0x276006887d0002 0xf5c445811904ed))))) (q (q (q (q (w 0x199c20c814f09be 0x2cdc0f782f90cca 0x15fc33c84e3001e 0x1072054ca710ce6) (w 0x4645eb83fb0d2e 0x28bc44582010612 0x19943338479029e 0x7bc17c865b059a)) (q (w 0x2ce2056c673079e 0x164c543859508ea 0x6643b980430382 0x222c3d588130402) (w 0x1074282841f018a 0x15342be8577053e 0x224c41b803b123a 0x2cdc056800e8087))) (q (q (w 0xd7453880a90086 0x2741868837003a 0x44248091104e 0xac265800d10fa) (w 0x10c04c88668087 0x209c04e830d106e 0xac00088490122 0xe4c037800d10fa)) (q (w 0x2663f183b08087 0x11d420e80c51025 0x1f445f0409d8892 0x145401d809d15f6) (w 0x18c00c40a98a36 0x154402c8a551026 0x25fc05485950a9a 0x147428d88911686)))) (q (q (q (w 0x5140a5811b0132 0x9d446f401987d6 0x640cc8813014e 0x2cdc05080af110a) (w 0xc340fd86eb01c6 0x29c41c9806f06ba 0x209c02184e910ce 0x2124006887d0122)) (q (w 0x62a00cc02b0002 0x30c0bb816f02d6 0x204c03980a30706 0x38c59b8773026e) (w 0x64a02cc091104e 0x120446f841d0aee 0xe0c06180cb0126 0x4dc03980a3018a))) (q (q (w 0x7bc03e871080c7 0x29c4031800f079e 0x17dc6ff888a80c7 0xbe43328479029e) (w 0x212433985ad03de 0x2c845f0863280fb 0x224204ec477013a 0x27b428d855101fe)) (q (w 0x1e82050c5970b2a 0x11dc23a809d09fa 0x1d2403e800f0142 0x29d407385c514aa) (w 0x1dcc3b088a9004a 0x18c409819900ce 0x20dc00e85ad00b2 0xd740378a710032)))))) (q (q (q (q (q (w 0x209c02184e910ce 0x442483930122 0xac265800d10fa 0x363b988128003) (w 0x344200cc1cd1121 0x3bc378402b85a6 0x21dc004886a8087 0x182c1dd8bcc80b3)) (q (w 0x126279804880c7 0x184a033c2230175 0x1be212847b1906 0x21b203ec9cb09c9) (w 0x47443740918876 0x28628f8d3e813b 0x219a051c3390d71 0x29e41388911a76))) (q (q (w 0x1d7a054c1370e79 0x7442440ad8686 0x9c6188890803b 0x2c62a78332815f) (w 0x2f620e8c0b01b5 0x3d2061c37301a1 0x43420540c58286 0x112a063c4090bde)) (q (w 0x263417480d1808a 0x36e1678379178a 0xb3c18380d10609 0x376099800e81a3) (w 0x248207fc3411b29 0xd1434640dd81ba 0x37409689208207 0x4160988ad681bb)))) (q (q (q (w 0x1b6a086c49b0d65 0xde407f411787ca 0x1360268a24823b 0x31a09ccc03147d) (w 0x2142025c04b00aa 0x200202ac84f004e 0x9cc3ac40c78682 0x50e16783b91002)) (q (w 0xd2c36a846908cd 0x2f420a3c56b0532 0xdcc2834151891a 0x59e1ae884882c3) (w 0x7720b4c10911ed 0x12346bc869f0b6a 0x19040bd830882d7 0x4945f9802102d6))) (q (q (w 0x14740038151015e 0x5ae3268c50824b 0x5be103820907a1 0x4161f184f10209) (w 0x226a0b8c5b90971 0xc540ae417397f2 0x45608a884882ef 0x18a2083c1071091)) (q (w 0x21220bdcaa50cbe 0xc3c424418585b6 0x2b8412b86a48317 0x66619f82650746) (w 0x1c3a0dac61b088d 0xd9c42441b98266 0x71e0ef88488387 0x21220e8c2f31091))))) (q (q (q (q (w 0xbd442441d983d2 0x43e087884883bb 0x21220efc2f91091 0x44442441e985e2) (w 0x3ee07d88488223 0x2122085c10b1091 0x19d442441f18cde 0x7ee339884883e7)) (q (w 0x21220ffc30d1091 0x78c42442058622 0x87e16c884883c7 0x21220f2c1e51091) (w 0x7bc42441eb83d6 0x88e170831883df 0xc52114c2e1062d 0xdac424422d85c2))) (q (q (w 0x8d61aa8848845f 0x212211bc3571091 0x2ec4424423b94e2 0x98e59b88488493) (w 0x2122132c94f1091 0xb840a0426b9942 0x9b61cc88488283 0x2122122c2451091)) (q (w 0xd34424426f88aa 0x9d62e1884884e7 0x212214bc5a91091 0x80c424429988f2) (w 0xa7617085828407 0x2122151c2e108a5 0xbfc42442ab8bea 0x15e02b8848856f)))) (q (q (q (w 0x2122163c2e10abd 0xb840bb404f809e 0x12d432389ba82ef 0x53a00bc017002a) (w 0x115c220414f8b56 0xb4e33f86c31136 0x351216cc5470839 0xb6e16783090b4a)) (q (w 0xb6a170c0eb0f21 0x73c0e5898506fa 0x1b5c22786d285b7 0x13b40a342f18cee) (w 0x9a20a3c3a90db2 0x13d401642f38476 0x2b619d80ac805b 0x1b5a17ac57f1a69))) (q (q (w 0x18bc30283310536 0x198c32f84dd16be 0xa6e1f4867b09b6 0xbe624c84e91549) (w 0x139a17dcb5b1971 0x2d6c13442ff890a 0x1512080c10109da 0x13041e6800f042a)) (q (w 0x192c2b482c90c9a 0xbfc24c81010986 0x442c410189da 0x40629e8100842b) (w 0x9a6297853f1395 0xbfe18286451539 0xb1a184c49f03f9 0xa8a163c4ef0ada))))))) (q (q (q (q (q (q (w 0xc3e098830d834e 0x55217fc20105fd 0xc4603b84f10266 0x12cc25c84290169) (w 0xc4e100898c816b 0x34ca18ac5871285 0xa5218bc411152a 0x43c33881dd0cce)) (q (w 0x21440b388510316 0xd040328bfe821f 0x772032c51d1332 0x26120c5c22f020e) (w 0x25a147c28b051e 0x1ab430f4097830a 0xc7e0c281dc8633 0x4a2190c10702b9))) (q (q (w 0x248c185804705ae 0x256c10085fd05fe 0x11e1bc87590176 0x5da14ac1090529) (w 0x9e401c4177830e 0x5da01cc1ed0b9a 0x8b41a7417791be 0x10141f380fd0002)) (q (w 0x2f6431b82c10796 0xc640ef41ed89ee 0xe40f681ef0406 0xf9c07e800f04a2) (w 0x198c3338671082e 0x2f6431b84f7080a 0x18ac24d82d90796 0x117c20e40fd8796)))) (q (q (q (w 0x103c1a0821483db 0x1b5c44a41ef8392 0x6546a080c102ee 0x7bc43a887f0b2e) (w 0x13dc01c861f0b9a 0x11cc31b865f0cb2 0x118c60184bb0a26 0x19c41e5866308c2)) (q (w 0x2f6424d8435083a 0x3a01cc49901fa 0x13dc25d803912b2 0xf2c3158bd90c6e) (w 0x102421b81ec8073 0xf2c33886071206 0x18dc24d866309ee 0xe2060c0fd17b2))) (q (q (w 0xe60608499034a 0x165c6a0858b10b9 0x144c239826d10fa 0x6bc406417790e6) (w 0x1b9c01780911066 0x9b437341ed8726 0xdc40f6810f005e 0x11840bb86cd0dae)) (q (w 0x10d420e84630902 0x300c06080390492 0x199c24d849901fa 0xe614a86590cbe) (w 0x1582060c53b0121 0x172207ec5810cae 0x7ac0ef410f87a6 0x2b60568ace82ef))))) (q (q (q (q (w 0x145c12d82670629 0x66c1ad83a30a3e 0x19fc1a088cd15c2 0x7be14786c283db) (w 0xc22101cc030b31 0x95c4bb42498d22 0x34607780d084a3 0x140a12dc4911aad)) (q (w 0x1b0c3aa863d0f26 0x114461426d892e 0x190431c4045930a 0x12e421083da84f3) (w 0x8ec188800e852b 0x69c278824f020e 0x267c0ef42c18262 0x17c246806885af))) (q (q (w 0x1cb43988bfe80d3 0x140a16cc51d0682 0xbfe3c987eb0c5a 0x492184cc0313c5) (w 0x2bc654889d0aa6 0xacc101412580be 0x80e276856b0db2 0xb3c00280cf099d)) (q (w 0x33e1bf81ee800b 0x1ba20f7c3790509 0x15ba142c11b023e 0x21da188c37f01ee) (w 0xca18ac86b004e 0x90c41b431987d2 0x10f421b84048487 0x193c33281dc864b)))) (q (q (q (w 0x7960f2883683bb 0xc7a193c4f10c39 0x243c27040fb81f6 0x42c0408158863f) (w 0x5460a8805e82b3 0xb203ac075106d 0x8fc41b402d8212 0xcc65e4800e847f)) (q (w 0xcce1bb83731a89 0x37c405dc4570175 0xd2e32089bf067b 0x11405bc01f016d) (w 0x1484169434d9186 0x66c40742d38a32 0x674410434f9006 0x1af41754355832e))) (q (q (w 0xd3e1aa834e85d7 0xa6a05ec1130179 0x13b416f41138af6 0x62e0f8818a8537) (w 0x15a16fcd7900bd 0x19e40bd405789e2 0xd563128b1682f7 0xffa01bc03700bd)) (q (w 0x2412643578cee 0x5e0768016849b 0x20da1adc5a707dd 0xb1441b42c38586) (w 0x71e0e38836858b 0x20da15ec2bd106d 0x181c41b435d8c06 0xd9e302883686bf)))))) (q (q (q (q (q (w 0x20da0ffc1ff106d 0x22c41b40898112 0x1fe03f88368117 0x20da03cc079106d) (w 0x83441b41e383c6 0x83e1078836841b 0x20da108c211106d 0x79c41b41e183c2)) (q (w 0x20e041883683cf 0x20da118c231106d 0x8e441b4205840a 0x8f611e88368473) (w 0x8b2111c2190445 0x2c6c25c42198432 0x34e2fc80d30416 0x8b61d083b7073d))) (q (q (w 0x172a023c2d5008d 0x10221b4c1fb03ca 0x213a1b5c4f10116 0x16fa1b6c8550072) (w 0xa2c1a5437d851e 0xd2e183830b05aa 0xd6c32e86ef0749 0x37c45f4834a8707)) (q (w 0x37a1a5c67f06f2 0x109c1e240df8c8e 0xd3c0a54385896a 0xe560f981de871b) (w 0xbc61c7863105e1 0xe3e2e284bf0de9 0xe6627283f509bd 0x4a43a0800303b5)))) (q (q (q (w 0xce419f86f70de6 0x82417382e90eca 0xb3c18280d1060e 0x4a628e872c8007) (w 0x55c0aa82190115 0x79c1e7808683b7 0x132c14e8188810f 0xba603a800e8413)) (q (w 0x118c0268a3f001d 0x141430085ab053e 0x2d6a026c3e90cf6 0x14d40b6429f9816) (w 0x5b617c829f15a2 0x38c0778c2910c1 0x19145968adc874f 0x8046ac8a9d0c42))) (q (q (w 0x534333831e875b 0x3ec0f481d10216 0x16ac0f381ba81f7 0x34dc18d414d86ba) (w 0x78c0f441bb8402 0x1284487410b8216 0x90c10b823e8637 0x8c010890a842f)) (q (w 0x135c22884d4863f 0xa0c1258d488763 0x7542de42af855e 0x22c19343b38c1e) (w 0x61c50d43278602 0xea4101826909da 0xb1413d41878536 0x171a134c1e10126))))) (q (q (q (q (w 0x786335861903c2 0x1d403fc07f001d 0x9ee219884e80eb 0x3c16681e303bd) (w 0x46409b830704c6 0xac42d8429b8476 0xc140378e18860f 0xddc1d082ad04fe)) (q (w 0x165c22683ed0ebe 0x2c8c2c986bf16a2 0x18c25c406f8a3a 0x147407780430a16) (w 0x254052841c8087 0xc2a031c0c90196 0x912052c13d02de 0x6ac1d782c3057a))) (q (q (w 0x3260ff81670716 0x2b720b3c31f0971 0x197c26d416f8c42 0xab60de893283ff) (w 0x138c0988b2903b5 0xe2e0d3830589e2 0x4641d4c1a703b5 0x2a445f08ac6875f)) (q (w 0xb3c0b185a7011a 0x46c3a086f91116 0x52c0a28285007a 0x209c0cd80ef0eae) (w 0xa9c12583a0811b 0x46c02d86f50486 0xac40a581c9023e 0x3bc3ab89a31132)))) (q (q (q (w 0x2342fb88270336 0x7dc11c408d8452 0xdc412f8985058a 0x8e608c8d9e82c7) (w 0x512046c08d10b1 0x58c11c42418482 0xd3c1cb80891186 0x15fc3ac8241032a)) (q (w 0x21fc19f81c90d16 0x2e1c45589a30146 0x214c4108141156a 0xb3c114808d10f6) (w 0x61a046c6790716 0x6fc18241418db2 0x9241844163811a 0xe5c67a4187835a))) (q (q (w 0x1d6413082411436 0xcfc55a81ad0492 0x2e1c45580a3111a 0x504167882701de) (w 0x2340b184ed0ad6 0x12cc24582c88283 0x19e40c385131bb2 0x5040b1881d01de)) (q (w 0x21ca046c867011a 0x19402f4141800e 0x17dc2e9887d10e6 0x21ca0a0c08d0282) (w 0x2340a081638012 0x261414080be8283 0x67c103828900da 0x1ba439d87590dfa))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c31c82bb0946 0x1afc04f842b0c82 0x844bc80e900d2 0xdc0a880af112e) (w 0x1a628e848d0276 0x224403480431039 0x214c2fb81f50bf2 0x48413d805510a2)) (q (w 0x10e046814110ae 0x18e2034c61904d1 0x1cb2036c1990b12 0x10c433408d8c1a) (w 0x16dc03685ce8087 0x31c334801f059e 0x8fc149823680db 0xd7c0f2824301f6))) (q (q (w 0x814278808b03e2 0x25fc15f8244817f 0x19e411783fd00d2 0x121c38b40698d16) (w 0xa9406581910902 0xe8c1b882a715ba 0x82a065c1a9073e 0xc6a0a0cb1b0952)) (q (w 0x4c417a88c902b2 0x2e220acc20509e2 0x7a4333826307d6 0x4dc1cc418783a2) (w 0x6141b48299001e 0x6161af86650cce 0xfdc2a580950369 0x137c1cc807d04be)))) (q (q (q (w 0xa6c2458d9f09ca 0x32c047837316c6 0x19e4117897f0352 0x2242bf81f10d16) (w 0x81405f805680fb 0x139424582ca812b 0xfac09b811b00c2 0x98c5aa814b0076)) (q (w 0x6140ef881301c6 0xee2bf822f00d2 0x79404a88270336 0x224433c81f1110a) (w 0x92c1ee868880d3 0x2562f38cad06e6 0x50406984ad0131 0xdcc5b18d31091e))) (q (q (w 0x1f44098095011e 0x66c32e835b1522 0x222c2d38159104e 0x224403480070d76) (w 0x65419b899080d3 0x81402b80fb0486 0x7ec02bc08b09e2 0x2214413835f03ca)) (q (w 0x8418b407d8cf2 0x11344f082951a9a 0xf240e086bf16a2 0x1c35d807d0336) (w 0x564413407d8a3a 0x39c1c1888a811f 0x23c0cd8ad90132 0x21f4034851d00fa))))) (q (q (q (q (w 0x1c43988590086 0x98c041808680d3 0xb5a03ecba305e6 0x17242e383bb0cca) (w 0xd7c03e408783f6 0x21e305808680fb 0x10640bd823503bd 0x98420e81e30442)) (q (w 0x2e8c12482f304c6 0x13b42b581ad0886 0xc82034c0690086 0x1a4439408f837e) (w 0x17dc02b4069800e 0x7ec0f288590cf2 0x209c02180690ba6 0x1bc01d889080af))) (q (q (w 0x7940cd894d0cf2 0x216443e85d303f6 0xee034804300ae 0x1a4021807d0ba5) (w 0x85a01dc03b028e 0x814137823f041a 0x9341ba40578116 0x17dc02b882710e6)) (q (w 0x43a02bc5d303ca 0x15a037c9b10776 0x15e01d80690086 0x54405780210249) (w 0x21444298069806e 0x58c01d804300ae 0xee00088670076 0xcc2021c337010d)))) (q (q (q (w 0xfa41b3836b079e 0x53a02bc15f0422 0x127c16e800f03ce 0x19ac0f0841d04a6) (w 0x8442d58367025e 0x107203ec15f041e 0x13c45688113125e 0x21e1f483670116)) (q (w 0x1a0435b86cb0301 0x17c42f7864f0cca 0x2561ac868b0cee 0x194433381810d6d) (w 0x27341b8811906ae 0x107404a81f7130a 0xd642bf868b1992 0x21c413409592fe))) (q (q (w 0x16c044838c817f 0x32e12087588113 0x7dc4c28377072e 0x9740e48089047e) (w 0xd9c05188ab1216 0x21c11480bf01de 0x374a044c03b10b2 0xbc412f866706b2)) (q (w 0x332420e89b70af2 0x224434581e1025e 0xd9c2d5806516be 0x3ca05fc87d0076) (w 0x4a415d80e901e2 0x17c24680af02a2 0x6443940d390de 0x21f405f80d305b2)))))) (q (q (q (q (q (w 0x3a044c8590112 0x286c09c84a10096 0x13b419683e90632 0x2401d836710e6) (w 0xd22044c089017f 0x34e3b881f71912 0x1d2079c0010111 0x3ee0ab815d0256)) (q (w 0x71c11883f1001d 0x9cc08581dd043e 0x8bc083818b052e 0x43e079803b040a) (w 0x3c129863117a5 0x42c0ee821f038e 0x41c0c5829704e6 0x43c1028677045e))) (q (q (w 0x42e079803b1122 0x19dc2d58b5f00f9 0xeec44f407d86ce 0x7ec2e385cb0c16) (w 0x3a087c5ab03ca 0xe8203cc0790106 0x1e7c53a824b0172 0x20e0cd8475082a)) (q (w 0x27841da84490a11 0x165428985150173 0xef420384730b2e 0x146c05c41258776) (w 0x2e62cb85950a26 0x6a404982c50199 0x20e23b80828127 0x2e423980931026)))) (q (q (q (w 0x91412a812511fe 0x8ec4bf82f100f2 0x209c0cd822f0afe 0x42c26586bb110a) (w 0x3cc0f883e906ce 0x21f442c803b00fa 0xd74087407d9122 0x1e40298d4c8127)) (q (w 0x11cc226823b13c2 0x2aac0cd83c90382 0xfa40438885104e 0xec35d809306ce) (w 0x216428e84cb01e6 0x21ca029c87d00fa 0x21f402980f300d2 0x14e05f80f30192))) (q (q (w 0x3d41a681610e29 0x1b40ea8005003e 0x219a002c669018e 0xe4c1c5405380a6) (w 0x209c19a800c80d3 0x4646cf81a70352 0x1d9c33c857f06e2 0x14c445887319e2)) (q (w 0x3643e80270d16 0x3444883410109 0xf5c1d6400d90fa 0x19e426f84dd0cbe) (w 0x21e07484be80fb 0x1f2006c00d0429 0x15ac3b3811909da 0x24e02985fd001a))))) (q (q (q (q (w 0x222a05cc11900f9 0x3400488730126 0x1d62049c2fd001b 0x2fe04386ef063a) (w 0xfa430081170129 0x1a60348214812b 0x204c2bf82f70129 0xcd451888850ee6)) (q (w 0x22443458069104e 0x1a643e800d00a6 0x1a5404980a70429 0x80a034c87d00d2) (w 0x216204ac45b0dfe 0x209c1118b8717f6 0x1a404a88910126 0x852006c00d00a6))) (q (q (w 0x21f42fb8a1d00ca 0x21cc004800700be 0x5ba006c053001a 0x8041858ccf06e2) (w 0x3c4878b8880d3 0x44451481de8127 0xf5c32f8032812b 0x4642b5827700d2)) (q (w 0x5da019c56b00fa 0x1a203ec1fb0386 0x15fc053c5fd0172 0x7fa05cc68b09e2) (w 0x19e461680a707ae 0x1b9c278857f0bfa 0x14c17e888b0172 0x1bd41578226814f)))) (q (q (q (w 0x1a40c3811b0392 0x15fc33c868b045e 0x33b2034c2010bfa 0x224428e86bf1ab6) (w 0x17f410084af00d2 0x9445485290cf2 0x740fd85ad0336 0x15fc43e800d0996)) (q (w 0x216402980a7104e 0x744333809280d3 0x91411a81eb03b2 0x8ec034888b05e2) (w 0x14a400e81fb0afe 0x3402980a7104e 0x443e86790996 0x17f4276803280d3))) (q (q (w 0x110c20e40339116 0x9240d684ed0226 0x1a42b580530066 0xacc503841a8067) (w 0x19f43c740698db2 0x25e41e285530762 0x2bc4b98021083e 0x16ac01b84b10776)) (q (w 0x287428e888b03f6 0x21f42fb85fd0bfe 0x1c02f848d004e 0x3401988730012) (w 0xc0c6bb400d80a6 0x3600688668043 0x9e31c80510251 0xce28e81710a15))))))) (q (q (q (q (q (q (w 0x1bd42e2811b16a9 0x26141408aca80a3 0xdcc1a0814280a7 0x154c146409386ee) (w 0x1d6401080b10f3e 0x26e419d83770496 0xca415a81a1035e 0xd343344021833a)) (q (w 0x2ad41838b54814f 0x31a058c19b059e 0xce405840a7814e 0x2c60cd87571002) (w 0x5b448787291395 0x136c17c84e9053e 0x3424c867909d2 0x24e04980fe8173))) (q (q (w 0x2e2064c52904e9 0xbec39b40b98afe 0x1024201804b086a 0xf1c27483e90e1e) (w 0x242c23688008097 0x3a60b28074819b 0x3ce1bf828f0d8d 0x1bb2074c0e9031d)) (q (w 0x34439084b9063e 0x21c16780450542 0x3654022836281eb 0xd8207fc5a506f2) (w 0x19540fe410b834e 0x2192087c49f0d5e 0x21aa088c88d0a3a 0x43c18441138cc2)))) (q (q (q (w 0x3e403a410f8262 0x1a6a08bc15b02ae 0x4964c981ab0586 0xb3c53e80a3157d) (w 0x4ae1f284068253 0x11aa097c64d0991 0xaf44fd41379806 0xd42092c993024a)) (q (w 0x1d40a9413989ee 0x185c30c809a8283 0xc40b586268137 0x104a018c183029a) (w 0xf3403d41438a92 0x26c416c802680f7 0x14744cc80f10682 0x3a60748154804f))) (q (q (w 0x3c64148039110d 0x3ee08481a701f5 0xb9a0a3c0451ae9 0x1b84092414d8a56) (w 0x2f605e800e82af 0xc720acc1891119 0x3fa0adccff0bba 0x21c207fcbc50236)) (q (w 0x21d208dc88f0172 0x21420aec8950172 0x22020b0c85d0172 0x350a0b6c86d0172) (w 0xce41a3416f859e 0x1141b1814c82e3 0xb3c0bc83791786 0x242a075c0e501d6))))) (q (q (q (q (w 0x3420a6c80104ba 0x9445df417786f2 0x5dc05b417b867e 0x2f140638977008a) (w 0x21aa0bbc34106f2 0x1e20c0c87718d6 0x15b426d840b0942 0x19ec276832d1806)) (q (w 0x263203cc3e906ce 0x32a0a3c379028e 0x2e443740cb82e2 0x1e443e41859112) (w 0x8540c6888b10e6 0x21cc05c8892830f 0x219a0c3c1870313 0x12c20e418b8202))) (q (q (w 0x12e3ed857d0aee 0x61e0c382091121 0x3f65af862f01f9 0x219209bc1a3026d) (w 0x63607180ef18d6 0x8520c7c3670095 0x63448581cf01fe 0x3fa0c6c4cb0236)) (q (w 0x25ea07fc2cf05c2 0x8520c8c7db171e 0x340a07fc18701fe 0x1c3c08c8181065e) (w 0x2e426582cf094e 0x2954069815e833f 0x268c51880d9030a 0x67c43580ef1156)))) (q (q (q (w 0xb3c26580b905c2 0x176422e839081a7 0x1414300814f0352 0x61440b85ab0cd6) (w 0x268c51882ef0392 0xe4c0c8886b01de 0x19ec1f480ff01a6 0x2e42658187031a)) (q (w 0x38c077818081a7 0x34c0e580ff1216 0x34e05c84cb030e 0x36643e858d1025) (w 0x28bc09a85770179 0x1c3c3ed84e90152 0x221a054c67b0932 0x268c51882db0ab2))) (q (q (w 0x574054886901de 0x34c0c3888d0996 0x56414e88728153 0x5ba054c8910152) (w 0xb3c55a833f0672 0x95c1b9816e817b 0x2f41d1839f12ee 0xb3c55a819b0162)) (q (w 0x2f600683148163 0x34e10a80b10151 0x3bc06f85af1375 0xe3c06b838481bf) (w 0x1d043a486e90f1a 0x247a06bc0ef01be 0x10c420a8685150a 0xb3c31185db08fa)))))) (q (q (q (q (q (w 0x18f42b940df931a 0xde46f8826d0d8e 0x37c0cb875681ff 0x6c29280ff0c22) (w 0x1ec43e0831f03ae 0x5c43b28d2b0dea 0x20040bc8a7d008a 0xde40bd80eb1216)) (q (w 0x6e10a84cb059e 0x6a06fc3a710f1 0x1f2200dc0a901a6 0x1144281855d0f2a) (w 0x1b1c31e86850bc2 0x4d6312837b0d86 0x12d4247855d1141 0x1d7401186230f9a))) (q (q (w 0x5ec4d1812901fe 0x28c077813506f2 0x34c10a84cb0036 0x1a3c439401b8152) (w 0x21f200dc01b042a 0x35a011c0d30316 0x5140a58017007a 0x65c06c401781de)) (q (w 0x34c10a8023002e 0x6e054801b0bf2 0x6e00d81cd10e5 0x6b4011c97f0611) (w 0xc4c10a40a38a86 0x21aa00dc0a90036 0x36605c88810202 0x16643fd81750091)))) (q (q (q (w 0xacc36c80691806 0x304279887711e2 0x2f4048802f0cda 0x654011406981b2) (w 0x197406540238a86 0x8c00b82b10bf2 0x129c04483151102 0x8541c9806901de)) (q (w 0x150c0db8816802f 0x3418a82ef1102 0x1a425380ef002e 0x2a406982150036) (w 0x6e0588214802f 0x1b8c011c4f302fd 0x5e00b889080d3 0x2abc007807300c5))) (q (q (w 0x13a43a880e080c7 0x5c0f6821480e7 0xcc0b380d68113 0x2e4025886b0226) (w 0x242c00b83670d2a 0x5341978873023e 0x224167811b1002 0x2e4025886a8067)) (q (w 0xcc077887306ce 0x522019c0890236 0x16c5f387570666 0x72415382570486) (w 0xe4c334822918c6 0xcc0cd80170682 0xce044811b06ce 0x12e00b8089027e))))) (q (q (q (q (w 0x172044c00d10d5 0xe243ab837301ca 0x66c0cc8be70682 0x3f40d1841c80bb) (w 0xcc02e804a8123 0xd7c5bc4033802e 0x6e00d80328097 0x3032019c51f07a9)) (q (w 0x2c026405d84f2 0x21b40c788608017 0x7f420e404d90f6 0x1243e7812f05da) (w 0x1260d6853d09e6 0x4dc44940a981c6 0x21f400480890163 0x32e10a801b0d1e))) (q (q (w 0x2a607780a910cd 0x37c02685f901d5 0x3bc054886d02da 0x6e06582150036) (w 0x6c00b80c70429 0x6c04982148037 0x1b040314017802e 0x5e00b88268037)) (q (w 0x302c20e864b1225 0x1d342be85770e46 0x13a424c807301c2 0x18e0bd80fe809b) (w 0x106003848d0081 0x13b4005407380be 0x24e0df82c68017 0xa642c83010051)))) (q (q (q (w 0x4cc03a82ad001d 0x1d61808117025a 0xa400b83930125 0x21f44458873002e) (w 0x24e19380168053 0x85203ac075002d 0xa4017889103de 0xa443e800910ce)) (q (w 0x6cc35d80688153 0x32e18080fa80d3 0xe4c01181370dc5 0x5a011c0170366) (w 0xbc01140d38212 0x21f400480a90112 0x32c42e40238052 0x21f4004808909ea))) (q (q (w 0x4dc43e40cb802e 0x2a404480230196 0x8e014887d0012 0x6e41b583cd0661) (w 0x12054c36707d2 0x1601180170276 0x4ec17280b705cd 0x4240a140b7802e)) (q (w 0x131a065c017101a 0x21d206bc4eb0932 0x6742a680d70196 0x9fc14583a10d8e) (w 0x2dc19c814704fa 0x4640bd8923008a 0x174401180171186 0x7bc1bc82cf094e)))))))) (q (q (q (q (q (q (w 0x33d40ed40cb8ba2 0x42404881a706e2 0xbc002889502d2 0xe4c25385d10312) (w 0x2461b3801709ee 0x2441bc850d0196 0x2462e8802306ce 0x21cc03ac4eb00e9)) (q (w 0x2440b08017037a 0x1c643a780c48197 0xb3c09380b6818b 0x5c09d85ce81af) (w 0xb3c17382e5003e 0x3641c08ce281b3 0x35c46189cd050e 0xb9c00f80c50ef6))) (q (q (w 0xb3c00b813b05ca 0xebc197401f8046 0x5c27b82cf01a6 0x7e253801f068a) (w 0x31618081bd0271 0x7e00b808b003e 0x22c00f80c510b5 0x174400b80cb005e)) (q (w 0x24040ed401f8122 0x35d40d38beb0232 0x216c069835301ee 0x149c01784a7002e) (w 0x8c2aa8e07059e 0xdc419b86aa8197 0x161444d80d90362 0x5c18085550d76)))) (q (q (q (w 0x1aec2c2815681af 0x5c01780230602 0x1744048801f0196 0x5c05488508197) (w 0x492048c0cb0122 0x161437080170602 0x7c35d85d10046 0x50200fc0910d2a)) (q (w 0x5f400b88d102ca 0x21d42a483650062 0x424180801f0196 0x1d40488017037a) (w 0x7e0488017037a 0x34435802710b9 0xb7c2554027859e 0x213c428848d006e))) (q (q (w 0x9e013867f03de 0x51c153828b0e19 0x3d40e48171047a 0x7dc42f80db01a2) (w 0xde40bd89230a1a 0x9c4488055062a 0x5c09d808b06ce 0x7c00685d10046)) (q (w 0xd41874031859e 0xfa427880570116 0x7c0188367002e 0x381c03388ec803f) (w 0x8c2aa8c2f01ae 0x19fc06780f70d2a 0x7e000801e8047 0x1d7c3cf80330119))))) (q (q (q (q (w 0xdcc12585530a9e 0x337c1a080a701b2 0x5c09d8ab500da 0x1442b4031859e) (w 0x2b22002c01f111a 0x234446183cd02b6 0x13dc0d381db0232 0xdf41d980d3002e)) (q (w 0x129c0fa836d0b4e 0x7c01880170072 0xc6253802f000a 0xc443e80d30091) (w 0x1004175802a8063 0x441b9821d0ebe 0x5c08c88d11186 0x5c1d482cf156a))) (q (q (w 0x216c1678cdf0b4e 0xc4078801181a6 0x13dc253813b000a 0x22c062802f002e) (w 0x108a015c189002e 0x34f4466889b085a 0x1c2018c3790682 0x352c05081730e66)) (q (w 0x3dc2008e070622 0x19fc3628c2f000a 0x155424480058aaa 0xd633f802f094e) (w 0x21f400b802f00d1 0x22c062802b006a 0x13dc008402b802e 0xbc00b813b01e2)))) (q (q (q (w 0x22c0158159018a 0x46439801f002e 0x7c008803b1125 0xd60f788568057) (w 0x122401a80730009 0x19fc34a801f0aaa 0xc409040058056 0x44002887d0012)) (q (w 0x17c43340058056 0x1600880050063 0x8e00280230055 0x155434a804101ad) (w 0x1601580050046 0x44002824710f9 0x1643980110062 0x1400b80d3061d))) (q (q (w 0x18c0b887748023 0x223406880f50522 0x132c00b813b10d2 0xde4059817b059e) (w 0x2802011c01f000a 0xce4082841d083e 0xae00b80b712fe 0x34407a8d2d1001)) (q (w 0xa4403186230056 0x132c16780170276 0x2cc0228bc502f6 0x3ca015c00506f2) (w 0xa8c0a38b29162a 0x219406881a702e2 0x2f1408c80230056 0x44278837902f6)))))) (q (q (q (q (q (w 0x14265801f002e 0xcdc19282128047 0x2ca42a5880107d6 0x25fc151841d01c6) (w 0x57409881a7020a 0x161405c84cb0046 0x5c002808b09e2 0x5c09d81768047)) (q (w 0xac042886a8057 0x2e426580230682 0x1b22011c011000a 0x2004066891d0a9a) (w 0x69c15180e31652 0x2174167817909e2 0x4c400f80b910ae 0xae00b80050046))) (q (q (w 0x69c05a80e30545 0x3dc4c58d4b0262 0x2174015851d0cfe 0x4ec011884f10ae) (w 0x1405c84cb002e 0x82a011c011003e 0x250c1de84b7085a 0x1bd4248825b0d0a)) (q (w 0x5c400187651a46 0x188c2ed88671002 0x4ec15180ff01c6 0x5e44c6817b0022) (w 0xde40228029059e 0x8c0d38bc50232 0x216400b80050996 0x150c0df810e8053)))) (q (q (q (w 0xa40ae816d09de 0x142658023002e 0x15b41b880e88057 0x38c0df80d10262) (w 0x5840b680c709de 0x8c015802910d6 0x2e426580170022 0x276c4484011800a)) (q (w 0x8e00280170932 0x8c43382910005 0x5c09d85f909e2 0x142658379059e) (w 0x3e4487892e8007 0x41412782a3083a 0x69c4bf84f10116 0x5c001888d0262))) (q (q (w 0x442fb8005003e 0x175448c400390b2 0x7c4c6803506f2 0x62442c80030022) (w 0x12001c0050996 0x5a001c0030126 0x1600182190216 0x5c09680f90619)) (q (w 0x140408077001e 0x400b84f1002e 0x69c5058742800b 0x86400b84f701a6) (w 0x1443940118006 0x460008010803f 0x4400f800710cd 0x22440e6801e8047))))) (q (q (q (w 0xd4c35880be8053 0x44416780f71b02 0x17f44328871111e 0x3400186950046) (w 0x852015c0050022 0xa40018031823a 0x1074232812a806b 0x16c2a682330326)) (q (w 0x27c1b882250b1e 0x4644c28053083e 0x40c1dd8b2105c6 0x9c35881b1065e) (w 0x2bc02e8087059e 0x1940428d8102a2 0x7c01a886b0226 0x17fc2fb80170056))) (w 0x3400180230bfa 0xa434a80050022 0x2f 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,193),(1,434216),(2,1761333),(3,6980034645),(4,15100207189),(5,1144041314314887383),(6,2089172),(8,1744949),(9,17593863946245),(11,15368724533),(12,1015895),(13,981881486528626833),(14,8412152194057900466201),(16,37782769222621490269462545),(17,852021),(18,22542136057863),(20,1015861),(22,1099002018432221337),(23,16980287575),(24,69827377405993),(25,1837537373954220110),(28,15369674905),(31,5838544903),(33,574473395282612384192801513524),(35,21103745993500808026639326233357525016),(36,15101239444),(37,1062975420436348968),(38,1761493),(39,1013427027905290292),(40,122407318287173207724179460),(44,1144038014773264510),(47,8322211925),(55,70126146885093315647807548),(60,127008694263848),(61,7969952820372878532741),(62,1031422182813761588),(63,689131016531525672),(65,240187571588616422324382670865),(68,14228111444),(69,10268778536),(71,8302007711854148780084),(74,73752592410659409078820916),(75,959349193935314996),(76,30528956027997583424299028),(77,9335119980312466137220),(78,139103523487844),(81,16980386007),(82,255041340054112645609024593941),(85,3763487110844574400551),(86,123617277034373528068292625),(88,15101239422),(92,2089175),(93,4095636603756207259692),(94,139102583947390),(95,309512818251381413798393987076),(96,1139532216122646624),(97,68723839295520),(100,9335011873580980273193),(106,155037179535383),(110,8523395679932774555780),(123,69827377405997),(128,15101255893),(131,10268876852),(134,1098998720098902164),(138,14295408692),(144,1013427578131185728),(156,959367886438342792),(174,138546921832534),(177,15101247573),(180,118761551667353),(181,1130524467044843668),(182,123153758814294),(196,1032278),(197,15101255764),(210,16980295893),(221,65289926931155452428795945),(226,29017724939481407440912404),(233,4686036000755103023164),(241,90718635196456),(242,125905154768936),(249,16443416628),(253,16443547700),(258,101715093651496),(266,64),(269,571992889958408224),(278,292768062787231766),(279,16980090932),(285,14429610036),(295,972865490711134341),(306,9335065929424986906676),(307,572025876515348512),(309,65289927187891973176582196),(312,68726054076475),(313,1139511871801598004),(314,139102516609076),(321,1819489987478298665),(330,27808430162463454560198676),(341,8117553797861739757620),(343,1819489986874253350),(347,1013430326977044532),(349,47834259169287),(352,14429659188),(360,1153045214095073440),(361,38388006891179600975142974),(372,689131016531509288),(383,970583075800442688314964295726),(404,562985690569449504),(405,69823015378970),(414,314473645979548504753575411756),(421,4686036000757518966806),(425,572025878663061551),(426,572014334193737775),(429,463926289104052231),(431,15638241320),(439,56630687506439),(449,20771297059784267152073342979095543812),(451,125908511531142),(458,7859159749997756579892),(462,563017027993190445),(466,14610384306913283522592),(472,47834259382294),(479,391835709717291015),(481,572017632728326185),(495,391859351230611481),(522,224306412503116),(577,139101174472756),(590,125908847075475),(680,1783495277937418316),(707,572024229395554336),(712,1031448024491663508),(738,1824004580007124998),(745,15436906601),(754,972878685320454279),(814,3837386693622905561120),(852,1143996227424780312),(858,1013431976244936864),(886,216055242866692),(887,218254266122244),(893,31435797989182994966487072),(896,3252489),(897,3350793),(913,1108004270019068039),(915,1112516666678870180),(922,3350811),(924,35737282281494),(940,217707194990636),(941,216060075294796),(970,3252551),(989,7969822190145161445508),(1018,140754468642868),(1020,1148541615004664012),(1029,1824027674583752780),(1048,69823350833184),(1101,69827377741886),(1108,382828510462550021),(1128,10268893316),(1148,1044961022799683748),(1150,119307280056406),(1164,69827377872958),(1169,69823350849574),(1172,3173069677454721859588),(1185,3320765255823988736044),(1221,69827377856604),(1244,563003284902903825),(1285,972878685320454277),(1319,4575067281746565644332),(1338,1842018978986401800),(1342,4160954387),(1347,572010485097603104),(1352,3837386691975785865248),(1357,1139548160517644476),(1364,8523227183),(1365,68726255427661),(1388,454914145603756037),(1415,3099287203109908037636),(1420,7969822190145161560199),(1438,140204712829121),(1448,563000535318634528),(1450,436884899660742676),(1470,66498889919009148279898245),(1472,69827377741889),(1478,572025878663061569),(1505,69823350849558),(1520,1837521980522930254),(1524,563017030409134125),(1537,15101280465),(1547,12027628455864977121286),(1556,125908511531156),(1566,1031445275242807444),(1603,47833453633555),(1611,5838782483),(1612,563017029335531597),(1626,1022438075987951764),(1650,1648378493358686257),(1712,139103590605013),(1713,8523726907),(1728,46732801286149),(1733,240189082819664412155060797484),(1772,15101305038),(1784,69827176546369),(1795,8523595835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x5c43e803100b1 0x3400180050052 0x147405f40178022 0x3dc15d887d06a6) (w 0x12340048d811122 0x218c04e886f1112 0xc01185ff002e 0xe0028011001a)) (q (w 0x1fd2002c3790375 0xc2c286bb0dca 0xc1178a9a8023 0x7e08a8c28802f) (w 0x13a41af87270e45 0x79424c83cb070e 0x8e44881a50006 0x26a013cd611121))) (q (q (w 0x5c00d8667012a 0x5ac1d58c3d0306 0x1fd424e81ab0556 0x7ec2a48275022a) (w 0x4400184830796 0xc06440119122 0x21dc01c8023167a 0x9c448802f0022)) (q (w 0xc08a85908023 0x9c008886d0182 0x209a008c891005e 0xc04b40178072) (w 0x32d42a3861e8037 0x4434a811500fa 0x12c47c80030cca 0xc0f283cb06be)))) (q (q (q (w 0x99c19e8b808047 0x21ca013c67f0436 0x12200fc003003e 0xec460b4029822a) (w 0x1bbc24a8c97190e 0xca43ac81230f2a 0x1ce40618013077e 0x4600881230057)) (q (w 0xa6001802910f9 0x5c00f80110336 0x262a008c2150046 0x5e001806f0086) (w 0x9ca00fc0030581 0x7c41340238006 0x6201ac8730063 0x3401a8893171a))) (q (q (w 0x339201ac2150022 0xc8c6b182010b0e 0x20c41cf8283055e 0xde3f8819b06f2) (w 0xae201cc01110cd 0x1bbc3b48a7500c2 0x161c2a8880b17c2 0x146c52783231c0e)) (q (w 0xee00182590a3a 0x20c2e287690571 0x164c2cb8557052a 0x2aa412c811f0076) (w 0x2a1c116839f14fa 0xee0cd83791062 0x4401c800d1126 0x14401b88928083))))) (q (q (q (q (w 0xe402080251152 0xd40cd8011001a 0xc08a4025842a 0xde00181f2806b) (w 0x8ea01cc003045d 0xc58740418006 0x76001801c8087 0x13a022c00304d5)) (q (w 0xc13a404b8006 0x1460018264809f 0x41a029c003056d 0xc0f240558006) (w 0x16e001820480af 0x23a02ec00303c5 0xc1ca40618006 0x248c1ce80468007))) (q (q (w 0xde41e186250c46 0x2402c81210cfe 0x1eea02cc201001a 0x21f2031c5e51416) (w 0xd0c05d4065804a 0x74c44d89190676 0x15b45be80dc80cf 0xe40df84ef0262)) (q (w 0x13fc36240398a86 0xb4c00b40698d0a 0xde4012801110ce 0x4f464c81c4802f) (w 0x96491830b0c8e 0xd7c00b80a31121 0x13b4265800500ae 0x2c445401780ca)))) (q (q (q (w 0x85435d8065002e 0x219c0b184cb0312 0x2f0a005c01100ca 0xcec195873501aa) (w 0x464a1841505aa 0x21da00bc0a302b9 0x344154057801a 0x1b605e889080cb)) (q (w 0x69c02e82e902a5 0x4c4011804100aa 0x134433402380b6 0x8c448404190e6) (w 0x13628d86fa8047 0x21f4005801d0075 0x21cc42c80410062 0xee00c80318002))) (q (q (w 0xc401d8b8d10b1 0x1fa018c87d0002 0x15403080451632 0xc4277805b037e) (w 0xa2c01283a08077 0xde401885851552 0x19fc6f88b8108ae 0x1060058884804b)) (q (w 0x209a022c0350091 0xb2028c87300a2 0xdc080881f00b6 0x11c491402d8062) (w 0x246422b820106aa 0x17fc5f483791136 0xa023c0410cfe 0x248c0e48035059a)))))) (q (q (q (q (q (w 0xe6c19b81f9044e 0x11c01381d300ce 0x19fc01685ff17d2 0xc41bc80511122) (w 0xec41340038082 0x1401c888a804f 0x9c413803109de 0x18a002c8731122)) (q (w 0xc42c281b311fa 0xf4494402780b6 0x8ac1138923002a 0x19c1a582a903f2) (w 0xe4c018837900b2 0x10401385ff000a 0x209c001801f10be 0x2941c14003842a))) (q (q (w 0x1a42d380ed04e2 0x4403381c5091e 0xc42c280251556 0xe7448c889b08ae) (w 0xc0208a7d0cfe 0xe018818b06f2 0x224401880a310e5 0xe10a88730006)) (q (w 0xc2ff80790ba5 0x2c43980410062 0x219c02280308007 0xe00180310012) (w 0x69c02d808b0271 0x207c05c882a800b 0xbc027800300b6 0x8c03640099122)))) (q (q (q (w 0x26001800900ca 0x2242008c0030311 0xbfa00ac011005e 0x39c37640238006) (w 0x1d6c28a809915b2 0x19741ad8a910046 0x169c0b6819b009a 0x5c00180410bf2)) (q (w 0x22402f806d0012 0x250a004c003002a 0x5e28b8033015a 0x5c2c98b511b15) (w 0x30c32e8a911372 0x209a00bc5f90b4e 0x1c0448005800a 0xc00880410bf2))) (q (q (w 0x5e0ce80168047 0x1c0c38080330749 0x524009801700d6 0x169c0cd8a910cba) (w 0xa42fc836f0246 0x17e400380890046 0xc00880410012 0x5e00188928013)) (q (w 0x1600b80050019 0x321c64b83b10155 0xf7c01f8043092a 0x66c5aa81490026) (w 0x3425380290246 0x1400b80110012 0xc0444005842a 0x1dc00d800e8013))))) (q (q (q (w 0x13dc01a824f02aa 0x1ec20e400f834e 0x4340b4881311a2 0x17fc27b8021001e) (w 0x2e442c882710e6 0x240208037006a 0x5c0048015000a 0x122007c00110fa)) (q (w 0x46001800f0d52 0x12c60187f90d69 0x4400781bf00a6 0xaa004c009104e) (w 0x1400e81230336 0x8540c480190016 0x2c4001800910fa 0x2600180890006))) (q (q (w 0x3e001801f1055 0x14005801d02d9 0x129c00440118006 0x15c008800e8027) (w 0x2444485ff000e 0x2c00280030026 0xb446ec859c801f 0x15b427680a30dc6)) (q (w 0x1c02b800f035a 0x2400188890bfe 0x34009800b000a 0x10026) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h33 h44 h56 h58 h59 h60 h64 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3872,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z945 27),(R u100 Z1859 100),(R u100 Z2676 100)⟩,⟨⟨(R u100 Z182 100),Z4140,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1131 21),(R u100 Z2044 100),(R u57 Z3111 57)⟩,⟨(R u78 Z492 78),(R u27 Z1355 27),(R u37 Z2281 37),Z3353⟩,⟨(R u78 Z722 78),(R Z1577 u15 15),(R u79 Z2428 79),Z3612⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3931,(R u1 Z44 1),(R u1 Z44 1)⟩,Z995,(R u37 Z1906 37),Z2806⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1169 85),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z521,(R u21 Z1452 21),Z2346,Z3424⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1040,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨(R Z377 u136 136),Z1216,Z2165,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z570,Z1513,(R u78 Z2370 78),Z3488⟩,⟨(R u78 Z817 78),Z1732,(R (R Z2567 u58 58) u178 178),Z3747⟩⟩,⟨⟨⟨Z152,Z4115,Z152,Z152⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨Z455,Z1288,Z2220,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1540 78),(R Z2408 u15 15),Z3545⟩,⟨Z922,(R (R Z1789 u33 33) u36 36),(R (R Z2615 u59 59) u179 179),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3903,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R u100 Z1868 100),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u100 Z186 100),Z4147,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1141 21),(R u100 Z2055 100),(R Z3129 u53 53)⟩,⟨(R u78 Z498 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3375⟩,⟨(R u79 Z763 79),Z1588,Z2439,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1911 37),(R (R Z2828 u53 53) u56 56)⟩,⟨(R u79 Z335 79),Z1187,Z2122,Z3198⟩,⟨(R Z534 u15 15),(R u21 Z1462 21),(R Z2354 u14 14),Z3430⟩,⟨(R u79 (R u78 Z805 78) 79),Z1648,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4046 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z403,Z1225,Z2169,(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1524 u14 14),(R u78 Z2374 78),Z3495⟩,⟨Z883,(R u100 Z1750 100),Z2590,Z3753⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4122,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u121 Z2945 121)⟩,⟨Z469,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3317⟩,⟨(R u79 (R u78 Z648 78) 79),Z1544,Z2413,Z3550⟩,⟨Z926,(R u100 Z1799 100),Z2639,Z3818⟩⟩⟩,⟨⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z972,(R u37 Z1875 37),(R (R Z2775 u53 53) u56 56)⟩,⟨⟨(R u78 Z284 78),(R (R Z4163 u56 56) u120 120),(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1154 u151 151),(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨(R u78 Z502 78),Z1434,Z2325,Z3384⟩,⟨(R u79 Z774 79),(R Z1601 u91 91),(R (R Z2457 u44 44) u176 176),Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1019,(R Z1931 u166 166),Z2850⟩,⟨(R Z349 u69 69),Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3206⟩,⟨(R u79 Z545 79),(R u85 Z1487 85),(R u78 Z2359 78),Z3446⟩,⟨(R u79 Z809 79),Z1654,Z2548,Z3694⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4069,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R u121 Z2933 121)⟩,⟨(R u1 Z414 1),(R u57 Z1242 57),Z2188,Z3260⟩,⟨Z601,(R u78 Z1529 78),Z2385,Z3505⟩,⟨Z898,Z1756,Z2594,Z3757⟩⟩,⟨⟨⟨Z173,Z4126,Z173,Z173⟩,(R u85 Z1108 85),Z2009,(R u121 Z2980 121)⟩,⟨Z479,Z1335,(R u100 Z2258 100),Z3322⟩,⟨(R u78 Z705 78),Z1553,(R u79 Z2417 79),Z3601⟩,⟨(R Z930 u81 81),Z1811,Z2644,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3922,(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,(R u101 Z1891 101),Z2797⟩,⟨(R u78 Z291 78),(R u85 Z1159 85),(R u121 Z2093 121),Z3167⟩,⟨Z512,(R (R Z1444 u91 91) u124 124),Z2335,Z3415⟩,⟨Z795,Z1614,Z2482,Z3649⟩⟩,⟨⟨⟨Z87,Z4032,Z87,Z87⟩,Z1036,(R u101 Z1935 101),(R (R Z2855 u117 117) u120 120)⟩,⟨Z372,(R Z1205 u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3210⟩,⟨(R Z562 u91 91),Z1501,Z2366,Z3470⟩,⟨(R u79 Z813 79),Z1658,Z2560,Z3704⟩⟩,⟨⟨⟨Z139,(R (R Z4075 u56 56) u120 120),Z139,Z139⟩,(R u21 Z1078 21),(R u37 Z1973 37),(R u121 Z2937 121)⟩,⟨(R Z429 u137 137),(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3293⟩,⟨Z615,(R u78 Z1536 78),Z2394,Z3521⟩,⟨(R Z904 u17 17),Z1782,Z2606,Z3773⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4133,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1112 85),(R (R Z2032 u36 36) u56 56),(R u121 Z3037 121)⟩,⟨(R u78 Z486 78),Z1339,(R u100 Z2267 100),Z3327⟩,⟨(R u78 Z718 78),(R u27 Z1560 27),(R u79 Z2424 79),Z3608⟩,⟨(R u27 Z941 27),(R u100 Z1851 100),(R u60 Z2649 60),Z3867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,(R u100 Z1865 100),Z2677⟩,⟨⟨(R u100 Z183 100),Z4141,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1132 21),Z2046,(R u57 Z3112 57)⟩,⟨Z495,(R u27 Z1358 27),(R u37 Z2284 37),Z3359⟩,⟨(R u78 Z723 78),(R u79 Z1582 79),Z2429,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3932,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,(R u37 Z1907 37),Z2823⟩,⟨(R u79 Z331 79),(R u85 Z1170 85),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z522 27),(R u21 Z1456 21),(R Z2351 u14 14),Z3425⟩,⟨(R (R Z800 u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2487,Z3666⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4041,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1041,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨Z400,Z1219,Z2166,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z576,Z1515,(R u78 Z2371 78),Z3489⟩,⟨(R u78 Z819 78),(R (R Z1734 u33 33) u36 36),Z2586,Z3749⟩⟩,⟨⟨⟨Z153,Z4116,Z153,Z153⟩,(R u21 Z1084 21),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨Z459,Z1305,Z2221,(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1541,Z2409,Z3546⟩,⟨Z923,(R u100 Z1796 100),(R (R Z2616 u59 59) u179 179),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z959 u17 17),(R u100 Z1869 100),Z2753⟩,⟨⟨(R u100 Z187 100),(R (R Z4150 u56 56) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1142 21),Z2064,(R u121 Z3132 121)⟩,⟨Z499,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3376⟩,⟨(R u79 Z771 79),(R u79 Z1589 79),Z2444,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1912 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u79 Z343 79),Z1188,Z2124,Z3199⟩,⟨(R u79 Z539 79),(R Z1470 u157 157),(R Z2355 u14 14),Z3441⟩,⟨(R u79 (R u78 Z806 78) 79),Z1650,(R u121 Z2516 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),(R u121 Z2930 121)⟩,⟨Z404,(R Z1231 u120 120),Z2170,Z3246⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1525 u14 14),(R u78 Z2375 78),Z3496⟩,⟨Z894,(R u100 Z1752 100),Z2591,Z3754⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4123,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨Z473,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2253,Z3318⟩,⟨(R u78 Z650 78),(R u78 Z1545 78),Z2414,Z3551⟩,⟨Z927,(R u100 Z1800 100),Z2641,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3914 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u37 Z1879 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u78 Z287 78),(R (R Z4164 u56 56) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨(R u78 Z503 78),Z1437,Z2329,Z3385⟩,⟨(R u79 Z775 79),Z1606,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1024,(R u101 Z1932 101),Z2851⟩,⟨Z358,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3207⟩,⟨Z547,(R u85 Z1490 85),Z2361,Z3447⟩,⟨(R u79 Z810 79),Z1655,Z2551,Z3696⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4070,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨(R u1 Z415 1),(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3261⟩,⟨Z612,Z1530,Z2387,Z3506⟩,⟨Z899,Z1758,Z2600,Z3765⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4129 u56 56) u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1109 85),Z2011,(R u121 Z2981 121)⟩,⟨(R Z480 u14 14),Z1336,(R u100 Z2260 100),Z3323⟩,⟨(R u78 Z706 78),(R u27 Z1554 27),(R u79 Z2418 79),Z3602⟩,⟨(R Z932 u81 81),(R u100 Z1845 100),Z2645,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3923,(R u1 Z41 1),(R u1 Z41 1)⟩,Z990,(R u101 Z1895 101),Z2799⟩,⟨(R Z296 u69 69),(R u85 Z1166 85),(R u121 Z2096 121),Z3168⟩,⟨(R u27 Z515 27),(R (R Z1445 u91 91) u124 124),Z2340,Z3417⟩,⟨Z796,Z1620,Z2483,Z3651⟩⟩,⟨⟨⟨Z88,Z4033,Z88,Z88⟩,Z1037,(R u101 Z1936 101),(R (R Z2856 u117 117) u120 120)⟩,⟨(R Z374 u136 136),(R Z1206 u56 56),Z2150,Z3211⟩,⟨Z565,Z1504,Z2367,Z3471⟩,⟨(R u78 Z814 78),Z1712,(R (R Z2562 u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,(R u21 Z1080 21),(R u37 Z1974 37),(R u121 Z2938 121)⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),Z2217,Z3294⟩,⟨Z616,Z1537,Z2399,Z3522⟩,⟨(R Z906 u17 17),Z1785,Z2607,Z3774⟩⟩,⟨⟨⟨Z178,Z4134,Z178,Z178⟩,Z1128,(R (R Z2034 u36 36) u56 56),(R u121 Z3039 121)⟩,⟨Z488,Z1340,(R Z2272 u124 124),Z3328⟩,⟨(R u78 Z719 78),Z1562,Z2425,Z3609⟩,⟨Z942,(R u100 Z1854 100),Z2651,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z953 27),(R u100 Z1866 100),(R u100 Z2683 100)⟩,⟨⟨Z184,(R (R Z4144 u56 56) u120 120),Z184,Z184⟩,(R u21 Z1133 21),(R u100 Z2048 100),(R u57 Z3117 57)⟩,⟨(R u78 Z496 78),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3372⟩,⟨(R u79 Z754 79),Z1583,Z2435,Z3632⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3933,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1908 37),Z2824⟩,⟨Z333,(R u85 Z1171 85),(R Z2112 u97 97),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u27 Z528 27),(R u21 Z1458 21),(R Z2352 u14 14),Z3427⟩,⟨(R (R Z801 u14 14) u15 15),Z1641,Z2488,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨Z401,Z1220,Z2167,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,Z2372,Z3491⟩,⟨Z821,(R (R Z1735 u33 33) u36 36),Z2588,Z3750⟩⟩,⟨⟨⟨Z155,Z4117,Z155,Z155⟩,(R u21 Z1085 21),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨Z462,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2222,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1542 78),Z2411,Z3547⟩,⟨Z924,(R u100 Z1797 100),(R (R Z2618 u59 59) u179 179),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,(R u100 Z1870 100),Z2770⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4152,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u21 Z1143 21),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨Z500,Z1431,(R Z2299 u173 173),Z3380⟩,⟨(R u79 Z772 79),(R u79 Z1595 79),Z2450,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1913 37),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u79 Z344 79),Z1190,Z2126,Z3204⟩,⟨Z542,(R u85 Z1475 85),Z2356,Z3443⟩,⟨(R u79 (R u78 Z807 78) 79),Z1651,Z2541,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1960 37),(R u121 Z2931 121)⟩,⟨Z405,Z1235,Z2181,Z3258⟩,⟨Z592,(R Z1526 u14 14),Z2382,Z3500⟩,⟨Z896,(R u100 Z1753 100),Z2592,Z3755⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4124,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u121 Z2978 121)⟩,⟨Z474,Z1322,(R u100 Z2254 100),Z3319⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),(R u79 Z2415 79),Z3598⟩,⟨Z928,(R u100 Z1801 100),Z2642,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z983 u81 81) u91 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u78 Z288 78),Z4167,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z3158⟩,⟨(R u78 Z504 78),(R (R Z1442 u91 91) u124 124),Z2330,Z3412⟩,⟨Z777,Z1608,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1026,(R u101 Z1933 101),Z2852⟩,⟨Z359,Z1199,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3208⟩,⟨(R u79 Z551 79),Z1496,(R u78 Z2362 78),Z3449⟩,⟨(R u79 Z811 79),Z1656,Z2553,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4071,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨(R u1 Z417 1),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3262⟩,⟨Z613,(R u78 Z1532 78),Z2388,Z3517⟩,⟨Z901,(R Z1763 u97 97),Z2601,Z3767⟩⟩,⟨⟨⟨Z175,Z4131,Z175,Z175⟩,(R u85 Z1110 85),Z2020,(R u121 Z2982 121)⟩,⟨(R Z481 u14 14),Z1337,Z2262,Z3325⟩,⟨(R u78 Z709 78),Z1557,Z2420,Z3603⟩,⟨(R Z934 u81 81),(R u100 Z1846 100),Z2646,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3925,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2802 u117 117) u120 120)⟩,⟨Z300,(R u85 Z1167 85),(R u121 Z2100 121),Z3178⟩,⟨Z516,Z1447,Z2341,Z3418⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2484,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨(R Z375 u136 136),Z1213,Z2161,Z3227⟩,⟨Z566,Z1507,(R u78 Z2368 78),Z3472⟩,⟨(R u78 Z815 78),Z1729,(R (R Z2563 u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨Z146,Z4078,Z146,Z146⟩,(R u21 Z1081 21),(R Z1983 u167 167),(R u121 Z2939 121)⟩,⟨(R u65 Z443 65),(R u121 Z1280 121),Z2218,Z3300⟩,⟨Z617,(R u78 Z1538 78),(R Z2404 u15 15),Z3524⟩,⟨(R Z908 u17 17),(R (R Z1787 u33 33) u36 36),Z2610,Z3810⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4137 u56 56) u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1129,(R (R Z2036 u36 36) u56 56),Z3105⟩,⟨Z489,(R u27 Z1352 27),Z2276,Z3351⟩,⟨(R u78 Z720 78),(R u27 Z1566 27),(R u79 Z2426 79),Z3610⟩,⟨Z943,(R u100 Z1855 100),(R u60 Z2656 60),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3901,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u27 Z954 27),(R u100 Z1867 100),(R u100 Z2689 100)⟩,⟨⟨(R u100 Z185 100),Z4146,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1140 21),(R u100 Z2050 100),(R u57 Z3118 57)⟩,⟨(R u78 Z497 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3373⟩,⟨(R u79 Z756 79),(R u79 Z1587 79),Z2437,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3936 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1910 37),(R (R Z2827 u53 53) u56 56)⟩,⟨(R u79 Z334 79),Z1182,Z2117,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),(R u21 Z1461 21),(R Z2353 u14 14),Z3428⟩,⟨(R u79 (R u78 Z804 78) 79),Z1647,(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),Z1957,(R u57 Z2928 57)⟩,⟨Z402,Z1222,Z2168,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1521 u14 14),(R u78 Z2373 78),Z3493⟩,⟨Z822,(R u100 Z1749 100),Z2589,Z3752⟩⟩,⟨⟨⟨Z158,(R (R Z4120 u56 56) u120 120),Z158,Z158⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨Z463,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2250,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1543 78),(R u79 Z2412 79),Z3548⟩,⟨Z925,(R u100 Z1798 100),(R (R Z2619 u59 59) u179 179),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3909,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z969,(R u37 Z1873 37),Z2771⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4153,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨Z501,Z1432,(R u101 Z2304 101),Z3382⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u37 Z1914 37),Z2849⟩,⟨(R u79 Z346 79),Z1193,Z2135,Z3205⟩,⟨(R u79 Z543 79),(R u85 Z1481 85),Z2358,Z3445⟩,⟨(R u79 Z808 79),Z1653,Z2547,Z3692⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u121 Z2932 121)⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1239 27) 57),Z2183,Z3259⟩,⟨Z599,Z1527,Z2383,Z3501⟩,⟨Z897,(R u100 Z1754 100),Z2593,Z3756⟩⟩,⟨⟨⟨Z172,Z4125,Z172,Z172⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R u121 Z2979 121)⟩,⟨Z475,Z1328,Z2256,Z3321⟩,⟨(R u78 Z702 78),Z1548,Z2416,Z3599⟩,⟨Z929,Z1810,Z2643,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3917,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z988 u81 81) u91 91),(R u101 Z1889 101),Z2796⟩,⟨(R u78 Z290 78),(R u85 Z1158 85),(R Z2086 u33 33),Z3166⟩,⟨Z505,(R (R Z1443 u91 91) u124 124),Z2332,Z3413⟩,⟨Z794,Z1609,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4030 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,(R u101 Z1934 101),(R (R Z2853 u117 117) u120 120)⟩,⟨Z360,(R Z1204 u56 56),(R (R Z2142 u58 58) u170 170),Z3209⟩,⟨(R u79 Z556 79),Z1500,(R u78 Z2365 78),Z3469⟩,⟨(R u79 Z812 79),Z1657,Z2557,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨(R u1 Z421 1),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263⟩,⟨Z614,Z1533,Z2390,Z3519⟩,⟨Z903,Z1765,Z2604,Z3769⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4132,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1111 85),Z2026,(R u121 Z3036 121)⟩,⟨(R Z484 u14 14),Z1338,(R u100 Z2264 100),Z3326⟩,⟨(R u78 Z715 78),(R u27 Z1558 27),(R u79 Z2421 79),Z3604⟩,⟨Z936,(R u100 Z1849 100),Z2647,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3930,(R u1 Z43 1),(R u1 Z43 1)⟩,Z993,Z1905,(R (R Z2803 u117 117) u120 120)⟩,⟨(R (R Z321 u5 5) u15 15),(R u85 Z1168 85),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z520 27),(R u21 Z1449 21),Z2343,Z3420⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨(R Z376 u136 136),Z1214,Z2164,Z3231⟩,⟨Z567,Z1511,Z2369,Z3473⟩,⟨(R u78 Z816 78),Z1730,(R (R Z2565 u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨Z149,Z4114,Z149,Z149⟩,(R u21 Z1082 21),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨(R u65 Z449 65),(R (R Z1282 u81 81) u91 91),Z2219,Z3306⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1539,(R Z2406 u15 15),Z3525⟩,⟨Z920,(R (R Z1788 u33 33) u36 36),Z2613,Z3811⟩⟩,⟨⟨⟨Z181,Z4139,Z181,Z181⟩,(R u21 Z1130 21),(R u100 Z2042 100),(R u57 Z3106 57)⟩,⟨(R u78 Z491 78),(R u27 Z1353 27),(R u37 Z2278 37),Z3352⟩,⟨(R u78 Z721 78),(R u27 Z1571 27),(R u79 Z2427 79),Z3611⟩,⟨(R u27 Z944 27),(R u100 Z1857 100),(R u60 Z2662 60),Z3871⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
