import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772467302) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 6241787981) (lf 8188166204)) (node (lf 92918464454789) (lf 12819226767) (lf 51682885550102) (lf 3309863)) (node (lf 12147957909) (lf 35738221977645) (lf 17248805081) (lf 126453501706256)) (node (lf 12684796045) (lf 1613893) (lf 1941739) (lf 116560312827956))) (node (node (lf 1089541) (lf 483375) (lf 7449747535) (lf 1153061708313116862)) (node (lf 9731956871) (lf 106114751733905) (lf 16711884953) (lf 3309885)) (node (lf 10256632912558071889926) (lf 35738356211759) (lf 59930162520101) (lf 126454038577176)) (node (lf 14966841487) (lf 1026932878448541828) (lf 8523735119) (lf 15772074038))) (node (node (lf 13221666949) (lf 4094042157) (lf 16040714383) (lf 3350935)) (node (lf 114908697043081) (lf 29140413874196) (lf 14832853205) (lf 3293515)) (node (lf 14429642887) (lf 17114341567) (lf 495453140528185382) (lf 14227767331)) (node (lf 1351717) (lf 1035945575865442498) (lf 7449747505) (lf 14362894422))) (node (node (lf 13355901063) (lf 3288719399) (lf 46734814781461) (lf 3293467)) (node (lf 29138736029715) (lf 12282282134) (lf 1827035) (lf 3285391)) (node (lf 972861642219094152) (lf 35738289045536) (lf 8121032805) (lf 12215189558)) (node (lf 8412526040113556504708) (lf 876623) (lf 2039989) (lf 14227955796)))) (node (node (node (node (lf 548883) (lf 16644923512) (lf 548883) (lf 548883)) (lf 128104447402121) (lf 7315628109) (lf 69827243663455)) (node (lf 756688309476966532) (lf 1450033) (lf 122060287959238) (lf 3244331)) (node (lf 12147925125) (lf 11658630518499585720364) (lf 17248755921) (lf 139647641436176)) (node (lf 103364428988556) (lf 6778691653) (lf 7315693613) (lf 12080472116))) (node (node (lf 2483200005) (lf 10994736881380318609442) (lf 7449862223) (lf 17249067201)) (node (lf 13892722831) (lf 3959857203) (lf 6241869907) (lf 3326271)) (node (lf 100615582834835) (lf 69823216672815) (lf 486445941139456036) (lf 139648178307096)) (node (lf 122058542629006) (lf 6912860231) (lf 69826438291503) (lf 13087801408))) (node (node (lf 2617319431) (lf 7315365933) (lf 663629) (lf 3178773)) (node (lf 936845489248256140) (lf 1499191) (lf 1810645) (lf 3293533)) (node (lf 1253401) (lf 12819292335) (lf 130857454854342) (lf 15301640227)) (node (lf 10773348927599370608674) (lf 4765294601) (lf 60480388137008) (lf 15436636262))) (node (node (lf 13745036271623) (lf 3154436111) (lf 46734747664404) (lf 3244321)) (node (lf 46730922074117) (lf 4094124059) (lf 17114587343) (lf 3219847)) (node (lf 118757524668552) (lf 106115624304816) (lf 128108608659625) (lf 14228455508)) (node (lf 56628540137479) (lf 1695949) (lf 2039929) (lf 125358687682646)))) (node (node (node (lf 1335429) (lf 792726454291169416) (lf 14027432077) (lf 69827176546366)) (node (lf 95117487743109) (lf 4362477585) (lf 122060220711062) (lf 3178801)) (node (lf 1237015) (lf 106115557138605) (lf 140752388325584) (lf 98966247473176)) (node (lf 120958896734348) (lf 46734412128261) (lf 7315693613) (lf 105565330604086))) (node (node (lf 9463472261) (lf 1433763) (lf 14966989007) (lf 3187075)) (node (lf 927837190414786694) (lf 3959840787) (lf 4501428942933745877018) (lf 3227973)) (node (lf 14429659287) (lf 106115691405495) (lf 1892455) (lf 12214255651)) (node (lf 158333969637392) (lf 56630687948871) (lf 131407143362735) (lf 126456722931776))) (node (node (lf 4765048839) (lf 12684992677) (lf 114912791199888) (lf 3162391)) (node (lf 1543675923) (lf 34088551858214) (lf 69825364451415) (lf 3293535)) (node (lf 18143619751945) (lf 9371810785588751548590) (lf 130857387475110) (lf 1925155)) (node (lf 125905692598437) (lf 43985163288584) (lf 1007699) (lf 1925315))) (node (node (lf 1140924421) (lf 4058562945784431820814) (lf 1761367) (lf 3195173)) (node (lf 10182981044251920580612) (lf 12819341499) (lf 14967070935) (lf 98965710602256)) (node (lf 1269907) (lf 140750441906352) (lf 128108541542568) (lf 1376363)) (node (lf 127005338443943) (lf 1695939) (lf 1007675) (lf 136353804124246)))) (node (node (node (lf 1597575) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 141304358887615)) (node (lf 11610988677) (lf 106114751783057) (lf 14564384921) (lf 3227955)) (node (lf 47830433718279) (lf 864795044787683500) (lf 106993846205060452603936802) (lf 13087473688)) (node (lf 14966841499) (lf 117111747289221) (lf 1957999) (lf 117659958689846))) (node (node (lf 10000375941) (lf 1925307) (lf 16040714439) (lf 3260675)) (node (lf 2951695242168969035784) (lf 33538661834773) (lf 1810525) (lf 3162443)) (node (lf 12282159251) (lf 12953575607) (lf 61029808136231) (lf 548899)) (node (lf 417827) (lf 127008023109831) (lf 1144045712696787118) (lf 139650862661696))) (node (node (lf 10134610055) (lf 15906349229) (lf 6107619411) (lf 3293463)) (node (lf 10403094675) (lf 105015642742935) (lf 1576329145188302926) (lf 3195235)) (node (lf 17593863929864) (lf 35738356162593) (lf 7047274597) (lf 16644333688)) (node (lf 99517413499013) (lf 647245) (lf 679987) (lf 17047249022))) (node (node (lf 84122371432583) (lf 16040468655) (lf 52232641372183) (lf 3162407)) (node (lf 117108257235091) (lf 1548349) (lf 17114587351) (lf 13087408144)) (node (lf 10403094669) (lf 680003) (lf 893035) (lf 100067638165556)) (node (lf 127005875364007) (lf 1925339) (lf 8255283261) (lf 15772450916))))) (node (node (node (node (node (lf 155653) (lf 136354877866086) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 7315529805) (lf 8188035132)) (node (lf 92919001325701) (lf 16040583343) (lf 122610110881991) (lf 3326247)) (node (lf 14295441557) (lf 4362575925) (lf 14832836817) (lf 9664552976)) (node (lf 14832279693) (lf 5704884293) (lf 1958123) (lf 117659824472116))) (node (node (lf 1409359877) (lf 876591) (lf 6375989319) (lf 140203706269886)) (node (lf 96216999387271) (lf 864788446912544936) (lf 1117012018962530456) (lf 3211583)) (node (lf 10256777027746147745798) (lf 69823350956087) (lf 55531981545509) (lf 10201423896)) (node (lf 104463940632718) (lf 1026937276495052932) (lf 8523735087) (lf 136351656640566))) (node (node (lf 7231862348606289805445) (lf 7315267629) (lf 8781650092566125265038) (lf 3211529)) (node (lf 114910844559501) (lf 270245118056103956) (lf 1810651) (lf 3342667)) (node (lf 14429905047) (lf 12819325111) (lf 131407277777095) (lf 14228414548)) (node (lf 55528894341157) (lf 963883583311200390) (lf 7315726385) (lf 15301640259))) (node (node (lf 13356032135) (lf 4228259887) (lf 51132995510293) (lf 3326235)) (node (lf 46730922074131) (lf 104465886920854) (lf 14967038159) (lf 3342703)) (node (lf 118757524684948) (lf 35738154827808) (lf 860261) (lf 12886278208)) (node (lf 1368103) (lf 745539) (lf 1876181) (lf 15772319828)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683755) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 14027432133) (lf 69827243532351)) (node (lf 1155085) (lf 4362477615) (lf 999917878962077846) (lf 3260715)) (node (lf 14295408773) (lf 106115557187765) (lf 1153043565163249872) (lf 10200834072)) (node (lf 120956615032972) (lf 5704818693) (lf 893005) (lf 15772057652))) (node (node (lf 4630683653) (lf 1433773) (lf 7449731087) (lf 17249018049)) (node (lf 11745222791) (lf 3557187603) (lf 6376087635) (lf 3350935)) (node (lf 118207768879251) (lf 11732417495893935570990) (lf 468429893160960036) (lf 1376419)) (node (lf 122058542596238) (lf 6912925767) (lf 110621361574202983892762670) (lf 116561118134336))) (node (node (lf 4764803079) (lf 11879686309) (lf 663569) (lf 3277077)) (node (lf 936845489248256136) (lf 34638307680279) (lf 1810637) (lf 3211615)) (node (lf 18143619768341) (lf 140200551833775) (lf 130857454854310) (lf 15302156388)) (node (lf 10773348923200854310916) (lf 5436399625) (lf 60480119504944) (lf 876611))) (node (node (lf 1140924423) (lf 7449468967) (lf 50583239688212) (lf 3293473)) (node (lf 46732801155093) (lf 4228341811) (lf 1827023) (lf 83572547584016)) (node (lf 1269787) (lf 140750441922748) (lf 136904835915945) (lf 14362673238)) (node (lf 10846928735012479320070) (lf 1679555) (lf 140754200363224) (lf 126458199326806)))) (node (node (node (lf 1597573) (lf 1044931881915957412) (lf 13758931085) (lf 69827176415294)) (node (lf 112709673787525) (lf 11215908654132681342992) (lf 14564384981) (lf 3211569)) (node (lf 30238247673875) (lf 12953559221) (lf 140752388292816) (lf 100065759117336)) (node (lf 10403111055) (lf 55531042021381) (lf 130307497500845) (lf 12214362166))) (node (node (lf 10000343173) (lf 1532079) (lf 16040730831) (lf 3195139)) (node (lf 1187857) (lf 92484965266054652776169490) (lf 14967087323) (lf 3293509)) (node (lf 100615582834823) (lf 12953575611) (lf 61029808365639) (lf 12215148598)) (node (lf 1335331) (lf 56630151012359) (lf 140203773255855) (lf 12885778496))) (node (node (lf 10134560903) (lf 11611185293) (lf 5839167571) (lf 3211543)) (node (lf 3422724115) (lf 34088551858198) (lf 69825364418639) (lf 3318163)) (node (lf 17593863946260) (lf 1581121) (lf 1908841) (lf 1335403)) (node (lf 99517145063557) (lf 57179302821896) (lf 1007667) (lf 16643981379))) (node (node (lf 1677795333) (lf 11879702695) (lf 52232641470535) (lf 3227941)) (node (lf 10182981059645083369476) (lf 12685107355) (lf 17114587355) (lf 100065222246416)) (node (lf 1532059) (lf 1597507) (lf 136355080093864) (lf 1925288)) (node (lf 100616656707719) (lf 1794255) (lf 8523833435) (lf 139652339056726)))) (node (node (node (lf 1335443) (lf 483373) (lf 1695823) (lf 140754603065566)) (node (lf 13758472325) (lf 106114751766697) (lf 136903762043033) (lf 3277107)) (node (lf 47832447000599) (lf 1564735) (lf 1876069) (lf 116558433779736)) (node (lf 12819030159) (lf 125907840311429) (lf 8523735143) (lf 125356540198966))) (node (node (lf 11074117765) (lf 1053944579064430754) (lf 13893165199) (lf 3293443)) (node (lf 97316511015053) (lf 33538661720085) (lf 6241869909) (lf 3195211)) (node (lf 14429642899) (lf 140200686117047) (lf 495453140528414790) (lf 1597475)) (node (lf 811043) (lf 118211393151111) (lf 7449976937) (lf 14227767363))) (node (node (lf 11208351879) (lf 15906218125) (lf 5839151123) (lf 3326231)) (node (lf 10403111059) (lf 104465886920854) (lf 1576329145188270158) (lf 3228003)) (node (lf 119307280507029) (lf 35738221944865) (lf 8121032807) (lf 17046683683)) (node (lf 125905692565637) (lf 745549) (lf 67076786634802) (lf 117661971955796))) (node (node (lf 92918464454791) (lf 12819226791) (lf 51682885648454) (lf 3211559)) (node (lf 12147925139) (lf 35738222026805) (lf 17114587343) (lf 116557896908816)) (node (lf 12684845205) (lf 811075) (lf 909419) (lf 105565196386356)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 8255152189) (lf 136354743648356))))) (node (node (node (node (node (lf 155655) (lf 139653412798566) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 6241755205) (lf 7248511036)) (node (lf 92919001391241) (lf 16040452239) (lf 119311441649815) (lf 3162411)) (node (lf 99516071190661) (lf 4362575917) (lf 17248788697) (lf 15771762704)) (node (lf 14832607381) (lf 6778626117) (lf 1941613) (lf 125356405981236))) (node (node (lf 2483101701) (lf 483363) (lf 7449731143) (lf 17249067257)) (node (lf 113809185431687) (lf 864788446912544912) (lf 1794139) (lf 3244351)) (node (lf 10256777044238822162438) (lf 69823350956079) (lf 59930162274341) (lf 15771828248)) (node (lf 122056126677134) (lf 1630279) (lf 7449731119) (lf 139650191573046))) (node (node (lf 1105927) (lf 4094009381) (lf 1712209) (lf 3178765)) (node (lf 792713258540826760) (lf 32988905898004) (lf 14832853205) (lf 3178845)) (node (lf 118209782145159) (lf 140200551866551) (lf 128108608413863) (lf 14362001443)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 7315529777) (lf 15302418532))) (node (node (lf 7305658333200028598407) (lf 7449485359) (lf 50583239802948) (lf 3178785)) (node (lf 46732801122323) (lf 4228358203) (lf 17114587351) (lf 3252619)) (node (lf 972861642219094152) (lf 141300197744817) (lf 8121032805) (lf 1376323)) (node (lf 56628540203047) (lf 876635) (lf 1876149) (lf 136353669906516)))) (node (node (node (node (lf 1106053) (lf 17047576702) (lf 1106053) (lf 1106053)) (lf 128104984289445) (lf 14832771277) (lf 69826438225983)) (node (lf 1207006484530069517) (lf 3288719377) (lf 122060287959190) (lf 3309867)) (node (lf 14295670933) (lf 12953559227) (lf 122060556402896) (lf 10939990040)) (node (lf 120958896783508) (lf 6778560517) (lf 892973) (lf 136351522422836))) (node (node (lf 4630814725) (lf 1417379) (lf 4058707078566841466894) (lf 141304291852480)) (node (lf 13892706439) (lf 3959873587) (lf 8255168603) (lf 3178821)) (node (lf 10268893319) (lf 11732696719620923932718) (lf 486445941139210276) (lf 12080021539)) (node (lf 35736342700049) (lf 5839052807) (lf 140203773452495) (lf 117660629778496))) (node (node (lf 2617434119) (lf 12685025453) (lf 14027448465) (lf 3293461)) (node (lf 936845489248239752) (lf 30239992635415) (lf 14832804045) (lf 3244383)) (node (lf 13745439023113) (lf 17114325175) (lf 1071984270166769830) (lf 15436374118)) (node (lf 99517413531813) (lf 5436383241) (lf 59380607877168) (lf 1925187))) (node (node (lf 1677795335) (lf 4228243471) (lf 119311307415701) (lf 3326241)) (node (lf 46732801122309) (lf 4228341787) (lf 2089183) (lf 10939924496)) (node (lf 155037179535378) (lf 1153027620231151792) (lf 136904835899561) (lf 15302197348)) (node (lf 10847144907794593103878) (lf 1794253) (lf 1040507) (lf 14362173526)))) (node (node (node (lf 1204359) (lf 1044928033423917192) (lf 14832738445) (lf 69826371108926)) (node (lf 11611021453) (lf 106114751783081) (lf 119311441764505) (lf 3260721)) (node (lf 47830433718291) (lf 12953559213) (lf 140752254075088) (lf 105563317338136)) (node (lf 12819062935) (lf 97926681115943859833552900) (lf 130307833233580) (lf 13087719478))) (node (node (lf 11074084997) (lf 1925295) (lf 14027448463) (lf 3227907)) (node (lf 26940249612297) (lf 1482805) (lf 14832853147) (lf 3342661)) (node (lf 118207768879239) (lf 140200686117051) (lf 61029808365607) (lf 12885426211)) (node (lf 303139) (lf 56630687883271) (lf 1144045712696983726) (lf 15772155968))) (node (node (lf 11208302727) (lf 15906218149) (lf 6107603027) (lf 3227927)) (node (lf 3025491222364862709779) (lf 30239925518358) (lf 12913288357382577635406) (lf 3342687)) (node (lf 13745371906056) (lf 35738356260913) (lf 7047274597) (lf 1925283)) (node (lf 125906229469349) (lf 57179973926920) (lf 811091) (lf 16644595832))) (node (node (lf 1677860873) (lf 12819243183) (lf 52232641470487) (lf 3309861)) (node (lf 10268876947) (lf 12819325083) (lf 140202699579599) (lf 105562780467216)) (node (lf 1794203) (lf 565315) (lf 136355080077480) (lf 16644374648)) (node (lf 127005875314855) (lf 1925327) (lf 8523833403) (lf 126459138850916)))) (node (node (node (lf 1597587) (lf 876589) (lf 5436465223) (lf 140754603065534)) (node (lf 13758734477) (lf 97318390276241) (lf 16711885013) (lf 3309875)) (node (lf 47832446984211) (lf 35738356244535) (lf 57731139264549) (lf 117657945423896)) (node (lf 14966513807) (lf 125908377182341) (lf 7449927759) (lf 126456051843126))) (node (node (lf 13221601413) (lf 1417261) (lf 16040845519) (lf 3318163)) (node (lf 114908697059469) (lf 32988906012708) (lf 6241820749) (lf 3244363)) (node (lf 118209782145171) (lf 12953575599) (lf 495453140528414758) (lf 1335363)) (node (lf 1351843) (lf 127007486173319) (lf 7449976913) (lf 14228676692))) (node (node (lf 13355835527) (lf 8707709976289488437388) (lf 1744981) (lf 3195163)) (node (lf 84672462880915) (lf 12752183462) (lf 14967070935) (lf 3309923)) (node (lf 119307280490633) (lf 35738289143856) (lf 860263) (lf 17046986878)) (node (lf 125906229436549) (lf 876621) (lf 2040037) (lf 125358553464916))) (node (node (lf 92919001325703) (lf 11745419407) (lf 51682885648406) (lf 3227943)) (node (lf 14295408787) (lf 4362575931) (lf 14967087321) (lf 117657408552976)) (node (lf 14832328853) (lf 1614019) (lf 876643) (lf 12080144436)) (node (lf 6715398561535624495238) (lf 1679437) (lf 7315628093) (lf 139653278580836))))) (node (node (node (node (node (lf 548871) (lf 16643981419) (lf 548871) (lf 548871)) (lf 128104984289447) (lf 7315497029) (lf 2089087)) (node (lf 684626317392527492) (lf 8781505959783715618958) (lf 122609976533143) (lf 3195179)) (node (lf 117108257235077) (lf 4094074925) (lf 17248788689) (lf 136349106503696)) (node (lf 14832607373) (lf 5167947781) (lf 893029) (lf 126455917625396))) (node (node (lf 4630585349) (lf 876603) (lf 5302181903) (lf 141304358969537)) (node (lf 11745239183) (lf 3691421747) (lf 6376104027) (lf 3277119)) (node (lf 10268893331) (lf 69823216705591) (lf 486445941139456068) (lf 136349643374616)) (node (lf 122058542629014) (lf 5839118407) (lf 69826438291535) (lf 12885450816))) (node (node (lf 1543577607) (lf 7315234853) (lf 663631) (lf 3293453)) (node (lf 936828446616682632) (lf 103366241058964) (lf 14832804045) (lf 3244381)) (node (lf 7896026202252887867526) (lf 17114325179) (lf 131407143297191) (lf 14362632278)) (node (lf 10773132750418740527108) (lf 5436399685) (lf 60480388137040) (lf 15435874371))) (node (node (lf 1122313) (lf 4228243495) (lf 50583239802900) (lf 3211553)) (node (lf 29138736029701) (lf 4094124083) (lf 1827031) (lf 3187075)) (node (lf 118757524684936) (lf 141300197728433) (lf 991337) (lf 1597608)) (node (lf 56628003266567) (lf 12175328519692063703106) (lf 1745077) (lf 139652204838996)))) (node (node (node (node (lf 1204357) (lf 139654620758136) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 15906513101) (lf 69827176546398)) (node (lf 9731940485) (lf 4362477613) (lf 118761685827734) (lf 3326251)) (node (lf 7822230218758660702340) (lf 12685107381) (lf 140752388325592) (lf 11275534360)) (node (lf 120958896783500) (lf 55531042086981) (lf 7315693645) (lf 139650057355316))) (node (node (lf 2508919334607006007301) (lf 1925293) (lf 14027448519) (lf 3162371)) (node (lf 13892968591) (lf 3691405331) (lf 6376087579) (lf 3195205)) (node (lf 12282175639) (lf 11732696719070832541742) (lf 1062977070777794724) (lf 12080930868)) (node (lf 158331889188880) (lf 6912794631) (lf 140203773452463) (lf 125357211287616))) (node (node (lf 4764917767) (lf 15906250925) (lf 14027432081) (lf 3326229)) (node (lf 1204243) (lf 34638307581975) (lf 1826911) (lf 3277151)) (node (lf 18143619768329) (lf 17114325167) (lf 127558852591782) (lf 876579)) (node (lf 95119098552453) (lf 57179973926980) (lf 1007715) (lf 1597547))) (node (node (lf 13745036271621) (lf 7449600047) (lf 990910679573102740) (lf 3178789)) (node (lf 10182836929063844724740) (lf 4501284810151336230938) (lf 140202699612375) (lf 11275468816)) (node (lf 155037179789339) (lf 140750441922736) (lf 136355080093924) (lf 15436415078)) (node (lf 100617059377319) (lf 1925325) (lf 1007707) (lf 15772336214)))) (node (node (node (lf 1335431) (lf 1044931881915957384) (lf 15906480269) (lf 141304358887647)) (node (lf 13758505101) (lf 97318524493969) (lf 16711885015) (lf 3309873)) (node (lf 30238247673863) (lf 12685058221) (lf 6913040483) (lf 10201096216)) (node (lf 12819062927) (lf 125908377247941) (lf 130307833036972) (lf 116560447045686))) (node (node (lf 13221568645) (lf 1532067) (lf 14966972615) (lf 3252619)) (node (lf 44532435656713) (lf 33538661834789) (lf 122060556427418) (lf 3342663)) (node (lf 118209782161559) (lf 106115691372719) (lf 56631493189671) (lf 12886237248)) (node (lf 319523) (lf 98531217821735768159698950) (lf 1076488969238724782) (lf 136352327729216))) (node (node (lf 13355786375) (lf 12684992653) (lf 5704933395) (lf 3277079)) (node (lf 10134659219) (lf 34088551759894) (lf 1576312102422495310) (lf 3162467)) (node (lf 17593863946248) (lf 35738356260897) (lf 66527500755045) (lf 16643981347)) (node (lf 125905424130181) (lf 57179973910536) (lf 811059) (lf 17046683715))) (node (node (lf 9739988966106397196292) (lf 11879702671) (lf 47834326425623) (lf 3326245)) (node (lf 99516071190675) (lf 104466222637210) (lf 14967038159) (lf 9664225296)) (node (lf 14698111123) (lf 581699) (lf 1925227) (lf 17047027838)) (node (lf 127004935774343) (lf 1794243) (lf 8255283293) (lf 15301697636)))) (node (node (node (lf 873787397950718084) (lf 385059) (lf 6376005711) (lf 140754602934462)) (node (lf 918828891648401540) (lf 106114751766673) (lf 14564368537) (lf 3178813)) (node (lf 47832446984199) (lf 69823350956091) (lf 59930162520133) (lf 125354526933016)) (node (lf 14966841495) (lf 954875284410613892) (lf 7449927727) (lf 12214689846))) (node (node (lf 11074183301) (lf 3288703013) (lf 14966972559) (lf 3326211)) (node (lf 114908697059465) (lf 32988906012692) (lf 1567303803656110156) (lf 3260747)) (node (lf 12282159239) (lf 140200686117039) (lf 468430992672604198) (lf 1597603)) (node (lf 1368227) (lf 127008023044231) (lf 7449976881) (lf 14362001475))) (node (node (lf 11208417415) (lf 1433647) (lf 51132995624981) (lf 3277083)) (node (lf 1220629) (lf 12752183446) (lf 17114587355) (lf 3342691)) (node (lf 84122707067016) (lf 35738289143840) (lf 8121032807) (lf 12080971828)) (node (lf 8412490009117514285188) (lf 745551) (lf 2040021) (lf 126458065109076))) (node (node (lf 84122371432581) (lf 16040452263) (lf 47834259308566) (lf 3260711)) (node (lf 10268876933) (lf 4094124085) (lf 14967054545) (lf 125353990062096)) (node (lf 12684845197) (lf 1630403) (lf 1007723) (lf 13087703092)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 8188166236) (lf 15435915366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb1a408c3ab08f5 0x76608481d9062e 0x204e08481d3058d 0x11f240ac5ed0c25) (w 0x1744232481788a6 0xcfc11d48198bfe 0x17443094335866a 0x6ac03084429037)) (q (w 0x207613a827909d6 0xafa40fc413013d 0x208e153882181d6 0xb5227ac4f50911) (w 0x72a412c53f0bae 0x2c31786310cde 0x20a61028368904f 0x1842415c11b02a5))) (q (q (w 0x1d40ab482d8b36 0x20c62e982d2905f 0x20ce27584e107f5 0xb4a41ac5d908f9) (w 0x114c2334837854e 0x20ee098848c9073 0x20f60b880fb0311 0x20fe093812d003d)) (q (w 0x8ea33fc6e10cfd 0x14ea420c333067a 0x1ba435d48438a2e 0x211e24f8768908b) (w 0x143a424c45308f5 0x2136276884b8c52 0x187a427c55b0b95 0x175423d48518682)))) (q (q (q (w 0xd0419c87a490a7 0x215e1a682da90ab 0x1eba42cc34d05bd 0x216e3b187b70ada) (w 0x21763dc88590f21 0x123242fc5ed0c1d 0x1744307486189ce 0x11a2432c47b10c7)) (q (w 0x17b4308486788a6 0x7543fc823a90d3 0x184a435c1bd039a 0x21be2f6886d8646) (w 0x1972438c1f700c9 0x194c090465d8dd2 0x21ce14d823a8ca7 0xb4243ac2a70581))) (q (q (w 0x1962134c26d04d2 0x166c427426d8c7a 0x1a3436986c08c7b 0xb8232cc22907ce) (w 0x10ac432487783e6 0x7341634427884e 0x219618d82de8857 0x1a3a43cc34106dd)) (q (w 0xb6a347c2290c82 0x21f619c887b83e6 0x19243fc3410355 0x175c295488183e6) (w 0x20ee27c883a9107 0x1e0232ac6e50ca9 0x196a442c1010206 0x92c11d465b8c82))))) (q (q (q (q (w 0x1d643ea801e910f 0x22262b0871e8fab 0x3f4445c17101b9 0x223e0f782da911b) (w 0xb7a1a2c3450475 0x6fc10a48918672 0xc8c1b04893837a 0x225e273848a912b)) (q (w 0x8a244cc5d908d1 0x13b4289468d8d1a 0x12d625a850e9137 0x21fa0bbc177096d) (w 0x4ac00f487f89da 0x1f0441f489d826a 0x1cca41fc1310e8e 0xb5a44fc1bf05c2))) (q (q (w 0x161c30248a18646 0x229603381689147 0xb42453c5ed0c05 0x3d400f48a98646) (w 0xc0c45348ab81fe 0x22be07f8168915b 0x22a4458c5d310d9 0x22d637286349167)) (q (w 0x1af245bc00b0d12 0x22d61f3800b116a 0xb5245cc3030c01 0xa9c15e48bb83c6) (w 0xf4603383d0917b 0x180245fc5cf0a51 0xe2423248c185f2 0x23160ba84b69187)))) (q (q (q (w 0xb42463c5d705a1 0x158c1e748c9854e 0x69417a83509197 0x190431f48cd8356) (w 0x19062ea85268c7f 0x17b42ff48cf88ca 0x234e19188c891a3 0x180a46ac5d508d1)) (q (w 0xe243d748d78606 0x236e1bf83c291b3 0x237603184f9086e 0x186a46fc5870f35) (w 0xf0a46ec54711ba 0xc0c1b143c3886e 0x238e08d848091c3 0x1802472c58d0c01))) (q (q (w 0xc5442048e78b7e 0xdaa474c37106de 0x4440ab48eb861a 0x23be1c4846a91db) (w 0x17b4478c5870bfd 0x23d6181882291e7 0x2a477c0eb11dd 0x119a31ac6370c6a)) (q (w 0x119a31bc5ff0ba2 0x69a47bc2c10bb2 0xe243c248f982e6 0x23f61c4879a91f7) (w 0x1e1247fc4070bfd 0xc6c30849018b0e 0x24160b9818e9207 0x332483c0eb10e9)))))) (q (q (q (q (q (w 0x22dc11449098542 0x240648085fe916f 0xafa485c14f07a5 0xc0c075890d8ba6) (w 0x1d8c3af890f91ae 0x1a2634482289223 0xf9a489c5cf0a4d 0xc2c11d46bd8d7a)) (q (w 0xc5c187823a922b 0x180a48cc7b5122f 0x2476232891b8ba2 0x2312465c3891195) (w 0xa441b0491f89e6 0x248e07582c09243 0xbda492c08f0321 0x1d4377492782e6))) (q (q (w 0x24ae2e986129253 0x18be318862f0015 0x11fa318c33906d1 0xbe41b4492d8236) (w 0x24c619d861c925f 0x248a499c0eb1071 0x119249ac1b50372 0x7d43bb49378702)) (q (w 0x24ee0ba83fa9273 0xb5249ec31b05ad 0x176416a493f854e 0x11fa4a1c47f1283) (w 0x46c4a149458bb2 0x251e1a686229287 0x236a4a4c0e702b1 0x5c40c6494b80c6)))) (q (q (q (w 0x253e1488362929b 0x180a4a8c0950191 0xafa4a9c2bf0ba6 0x2640c849558606) (w 0x25661a3862292af 0x234a4adc1750319 0x3640d2495d83c6 0x258603383d492bf)) (q (w 0x11924b1c0df08cd 0x121c1e1496591b2 0xc1c30043c386fe 0x19c0af44878b1a) (w 0xf9c42286ca92cf 0x25a61798318908b 0x24524b5c11108fd 0x161430249158622))) (q (q (w 0xc3418a823a92db 0x25c625085ea92df 0x186a4b9c4531259 0x25cc3f3497589da) (w 0x17ac24b849d0fe6 0x237439487a5074a 0x237449c854512e2 0x69c21d893a91bb)) (q (w 0x24e61bf88330356 0x1e942ef88230fcd 0x1ee4181877703ea 0x11fa49dc8dd0c56) (w 0x22743f9897788a6 0x5a40b180830222 0x1e9415382bf01be 0x177c3f3877703ea))))) (q (q (q (q (w 0xc0c49d87290942 0x1ee41bf83a5037e 0x11ba44ec8dd0c56 0x10bc286493b8702) (w 0x22742f0878e92f3 0x14a244ec8dd0c4a 0x175429d48dd8bae 0x112c1ea497b88fe)) (q (w 0x25fe05380ca92fb 0x6424c0c59b0c1d 0x16bc11d4983812a 0x261e2718488930b) (w 0xb1a4c4c4dd0911 0x187a4c5c3710496 0x112c378498d89da 0x264646c8468931f))) (q (q (w 0x1aba4c9c5170a79 0x44442e46af8dd2 0x18403182e090bb 0x265e0e082c6932b) (w 0x19624ccc4390b71 0x14fa4cdc5a70b52 0x78c29e499d8baa 0x268602a8166933f)) (q (w 0x25ba4d1c59b1325 0x26961b78371066e 0x20ca4d3c5cf0a75 0x11a2419c77f0f16) (w 0x144a4d4c45311f6 0x4dc44f49ab89ce 0x1374261850e935b 0x26c62c38600935f)))) (q (q (q (w 0x14b24d9c4450a29 0x26de1c489b58b0e 0xb821e6c3cd0a59 0x26e624785458a8a) (w 0x26ee0b3803302c5 0x22ae39b87a91155 0x21024dec4b908dd 0x26fe1b58371053e)) (q (w 0x11fa4e0c1f905b9 0xeac240499d933a 0x271619d82dc9387 0xb1a4e3c4930919) (w 0x265a4e4c033006a 0x17c0fe49cb81be 0x11fa4e6c27b05b2 0x9d444349cf8756))) (q (q (w 0x274602b854e910f 0x14b24e9c5510ae5 0x112c1eb49d5932e 0xdbc13c861c93af) (w 0x18fc00549d9866a 0x276e272848a8c7f 0x277617c831b06d5 0x15024efc05505c1)) (q (w 0x29c0d549e18756 0xd161a5834493c7 0x279616f827b05c1 0x279e225859b0b95) (w 0x17224f4c4e50919 0xbe44cb49eb8b36 0x27b62cc8622932f 0xd2416d827d0355))))))) (q (q (q (q (q (q (w 0x27c622585cc93df 0x14fa4f9c34505bd 0x27de1d589f58a2e 0xf4a4fcc33b05bd) (w 0x166c4f049fb8756 0x27fe420836e93fb 0x26b2500c3ab12ed 0xce416d49ad8592)) (q (w 0x281618d861e9407 0x2162503c5d305a6 0xd1c30f4a09825e 0x94c0ef4a0b8476) (w 0xf440f403b8076 0x207e0df89cc83bf 0x16da01dc1bd0075 0x160c2da45b78b06))) (q (q (w 0xf061bf83c08b6b 0xe7a1e2c37f0789 0xdf41d0439f86fa 0xe8e1be83a28743) (w 0x8020fec1bf03f9 0x6fc0ff4201837e 0x16e62c185b883ff 0x16522cbc5810b2d)) (q (w 0x6f40f045958b02 0x221e0de888683c3 0x7aa4ccc5831331 0x6dc0f641eb836e) (w 0xace0dc82b283db 0xeda1cac3750729 0x6d40e343b786ee 0x16ae2bd85aa838f)))) (q (q (q (w 0x72a28cc57d0a31 0x6d40e441cb836a 0x21f609f887c8393 0x27da48cc7371231) (w 0x46c42e49cd8ab2 0x27de2aa89a290bb 0x27f2213c4d3084d 0x15ec4cd4a0d8aba)) (q (w 0x207613b881c9337 0x21024f3c55d13cd 0x344554a0f8f42 0x209e0da88269157) (w 0x2a31dc63b0015 0x18e400546338c66 0x18e634282288017 0x8a2342c6870451))) (q (q (w 0x1a6415942298d16 0x1a2e34d82b28d0f 0xf9a159c69d0565 0x1aec1f346998d72) (w 0x1a7635f83e68d37 0xf9a35cc6c107cd 0x1b6c28c43e78d86 0x1afe36f85188d77)) (q (w 0x1462360c6d90a31 0x1b5c28c46c38dba 0x194637386508a33 0x18e233cc6e70cf1) (w 0x1b9c34c46398dce 0x146637385188d33 0x18ca338c6e90ce1 0x1ba434246338dd2))))) (q (q (q (q (w 0x1a6e374869a8d0b 0x19ca360c6e90d81 0x1b9433e46738dca 0x1ac637286b08cfb) (w 0x1aea343c6e50d0d 0x1b8434a46bb8dca 0x2e370800a8d2b 0x1a72114c6e10451)) (q (w 0x1b4c323469d8dc2 0x1936369864c8c8f 0x19aa330c6d30cc1 0x1b4c359466b8da6) (w 0x1b2636986c88d67 0x18ea368c6d30da1 0x1b4c35c463b8da6 0x1aa635586a88d73))) (q (q (w 0x198a33bc6ab0ced 0x1aac34146638d56 0x193e355864e8d07 0x7a336c6ab0cd9) (w 0xfc400f46ab8fa2 0xdf61be801e87e3 0x7a369c73b003d 0xdcc00f46d78f9e)) (q (w 0xdfe1bf801e86e7 0x7a1f5c3eb003d 0x1d9c00f43f787ee 0x1b6e3e2801e8db3) (w 0x7a36ec7bd003d 0x1f6400f46df8f52 0x1b963e0801e8dc3 0x7a373c795003d)))) (q (q (q (w 0x1c6400f46e98f92 0x1cee3bf801e8e33 0xfea00fc6f9003d 0x1cfc1fd401d803a) (w 0x4e00983fa8df3 0x1be200cc01907f5 0x1d5435543fb8eaa 0x1b4e0d986d28d57)) (q (w 0xdca36bc7530dad 0x6ec35f43738e7a 0x1b0e0dd86c28d7f 0x1b0228cc1bb0a31) (w 0x6ec35d46c18376 0x1b6639586d88d77 0x1b7236dc74b0db5 0x1cdc36f46dd8e86))) (q (q (w 0x1b863ae86e08dbf 0x1b9a372c7470dc9 0x1d3437446e78e66 0x1be638687188dd3) (w 0x7a38cc72f0e75 0x1ccc507401f8dda 0xaac15488b68ddb 0x6400e87d48e77)) (q (w 0x153a39fc8090026 0x13a400c476783ea 0xa9c15f477f89be 0x3e408386d88f2b) (w 0x1ef62c389f08f53 0xeac3c347c18522 0x116c1d686348f8b 0x1e1a3e4c47d0902)))))) (q (q (q (q (q (w 0xe243fe47cf8b36 0x1f662b087848fa3 0x1f72507c5610f35 0x4a436c4a118aca) (w 0x159c4f84a138266 0x28560fa854a93e3 0x184250bc4f910a1 0xec0c84a198b32)) (q (w 0x173c2ff403b858e 0x115445a4a1b8a52 0x23741694a1d88ae 0x287e0e0852a91bb) (w 0x119406f85d5058e 0x226415f4a2188d6 0xa7c14c823a9133 0x289608986349447))) (q (q (w 0x1722513c0fb0db9 0x372514c5790af6 0x28ae07d81710276 0x28b6092800b0cad) (w 0xb4a517c45508cd 0x28ce0898a31855e 0x176a51ac1431121 0x37c2344a378a3e)) (q (w 0x28ee016846a9473 0x192a51ec5d905a5 0x166c29d464b8016 0x1b7a520c517147f) (w 0x290e0098019003a 0x1b82522c08f0199 0x291e40680130032 0x292605080950189)))) (q (q (q (w 0x292e2bc857b0b8d 0x6d40dd85290e91 0x293e21485c6949b 0x171a512c1171449) (w 0x161c2934a518b36 0xdd41bd87c314a7 0x15e42bf860094ab 0x29662f689b094af)) (q (w 0x1a7c1844a5b8fba 0xcb411486a694bb 0xf41d04a5f85ca 0x15fc2ff4a618826) (w 0x299615685da94c7 0x1f52533c5f10c05 0x1842534c13b0282 0x1192535c26304ca))) (q (q (w 0xf52536c37906ea 0xd3430f4a6f874a 0x29ce2be852894e3 0xbac343c6870d11) (w 0x98c13082d694eb 0x298e2bc8a6294ef 0x233a53cc2410c09 0x299a53dc58f071e)) (q (w 0x244c2ff4a7d85fa 0x2a062c783ff14ff 0x14fa325c64b01e5 0x10a429d4a83809e) (w 0x1345414a858846 0x2a1e28b85269507 0x2a2620284090a59 0x2a2e18f85f50c25))))) (q (q (q (q (w 0x29ca546c5171505 0x9043004a738af2 0xc7c1af4a8f8b22 0x17dc29085da9523) (w 0x244e48986009527 0x2a562c888bf151d 0x4c00e80190db5 0x29e61218a78952f)) (q (w 0xb8a54cc1110915 0x1ed45214a9b8286 0x15e42be85269487 0x2a7e2fa8610953b) (w 0x2062481c5991205 0x1242550c3ff0806 0xc1445b481f903e 0x2a4617e8a90916f))) (q (q (w 0x7400980190dc9 0x1a9c1974aa38fde 0x2a9617c88a6865f 0xb4a553c45508c9) (w 0xe341e948b19162 0x2aae1c083d29553 0x291e406801d148d 0x2162556c4f90fad)) (q (w 0xb2c2ed4aaf8286 0x288417c891c9563 0x2ace18982c69443 0x22c255ac30506c5) (w 0x9fc0fe48b18646 0x16da55bc54f0a92 0x2ae630f861b0506 0x64255dc5ed1059)))) (q (q (q (w 0xd244e04abd812e 0x2afe05080c49383 0x71a560c4330b71 0x163c2934ac38cee) (w 0x29b43dd4ac5870a 0x2b2633981c6958f 0xf3a565c4f90c45 0x2062566c37706ea)) (q (w 0xb42567c58f071e 0xb52568c32103ca 0x18ec5128ad383d2 0x14ea56ac68d0d12) (w 0x1b7a56bc421083a 0x32c06680a1011e 0x2b6e1d283ce95b3 0x322510c3891441))) (q (q (w 0x1cfa56ec0cb0062 0x7bc16e4adf8816 0x2b8e2f7860295c3 0x71a572c4ef0911) (w 0x22742a54ae7848e 0xf12574c6070a92 0xf0a2a1c5430872 0x195c09043c380c2)) (q (w 0x44416d4aeb8016 0x69414080b095db 0x166c42f4aef834e 0x2bce0c180c695e3) (w 0x262a57ac5870b91 0x262e31483350622 0x143a57bc5871225 0x4dc0b14af98972)))))))) (q (q (q (q (q (q (q (w 0x2bf61c483d295f7 0x123c27180570789 0x4c44304aff891a 0x14ba581c4991603) (w 0x1544e84b058b0a 0x2c1e02a855093a3 0x228a584c30315ed 0x4dc24648a38606)) (q (w 0x2c362b0876c9617 0x18c13f854703fd 0x26407f8190961f 0x2c4e09b848e9623) (w 0x276618a89d912dd 0x123c24684370789 0x2c5e03f86d8962b 0x1e458cc12d02cd))) (q (q (w 0x16741d4853a9637 0x2c7e02986d8963b 0x2c860b1805302d1 0x1b62591c13102c5) (w 0x2882592c0f501fe 0x114c4084a218aca 0x4e409f86d8964f 0xc3451188e89653)) (q (w 0x2cb614485c89657 0x10b2597c5a10c1d 0x16841d38427884e 0x2cc633986bc885b) (w 0x26fa599c08d005d 0x9e44b749bf9656 0x23a41a0836b0c42 0x2cd62c385c69657)))) (q (q (q (w 0x7fa59bc07513ad 0xe242344b3984e6 0x2cf603a897c9677 0x14a2320c64108d1) (w 0xd8a59fc5170aaa 0x119a5a0c30514f2 0xb42255c4a70956 0x24b25a1c1b70372)) (q (w 0x29525a2c37906ee 0x11a25a3c7c30ac2 0xdd41bc8b4981d6 0xdac17a88869697) (w 0x17b43eb488786e2 0x176a5a6c50f0c52 0x20c4574b4f8bda 0xde45a4877c96a3))) (q (q (w 0x11a43dd4b4986ea 0x2d565a287be96a7 0x18425abc0d906e5 0xa9c2ed48e791ce) (w 0x2d6e1bd837916b3 0xa140d54b5d8bda 0x2d5a5b0c62116bf 0x4141b94b57820e)) (q (w 0xde45a685da820b 0x159c1e74b4d86f6 0x2d525b1c37506ee 0x15943e14b658926) (w 0xdd42b0852696cf 0x11145b14b6986f6 0x25aa5b5c50d16c7 0x6aa5b6c37906ee))))) (q (q (q (q (w 0x75416340af815e 0x2dc6222850c96df 0x11fa4bcc4e312f1 0x5825b9c37906ee) (w 0xddc43380df07a2 0xdc0b043d186ea 0xf443dd8b5708de 0x1d921e8c50d088a)) (q (w 0x219c06f815f0106 0x133c1e8849f0f76 0xdd41bc837708f6 0x2c0c3df8b730222) (w 0xf440b8837287a3 0x2d5e101854a87a3 0xdca5bac4e90c41 0xf425bbc01d0026))) (q (q (w 0x12e45364b798992 0xf445bc87bb16f7 0x2dec26487ba87a3 0x2dee21a81aa96f3) (w 0xb1a082c0d90209 0x13ac0574887910e 0x2df62768620815f 0x1eea5bfc6730395)) (q (w 0x17943be8b4b0bc6 0xf461e88b470e2e 0x5825c0c11110c1 0xc607f81910062) (w 0x2d525c1c32306b9 0x1d40ac4b85892e 0x2e262268512970f 0x21825c5c4a102c5)))) (q (q (q (w 0x2140af4861892e 0x2e3e181835e971b 0x143a5c8c5990a75 0x13b431284a116f2) (w 0x139c23d87be9727 0x2dcc3df4b95899e 0x2e660888131172f 0x2d743be810502c6)) (q (w 0x4165c987d70942 0x2e4e250862b0bd5 0x133c276886f0fad 0x2e762ee8a549737) (w 0xf443e981050f25 0x2e7e191882c820b 0x2e861e885e10fa5 0x1e4c5d08b5d0ef9))) (q (q (w 0x2e8e0ca861e9743 0x1e4c5aa89e909ca 0x1f5c31281050e2e 0x2e141e887d31742) (w 0x1f4c08287170f26 0x154c52a410587a2 0x1224030848c87a3 0x2e861dd848a96ab)) (q (w 0x2ab6267886f1559 0x126c0b38057091d 0x2d243dd4ba5826a 0x2e9438b85df0bc2) (w 0x5042484b49820a 0x2e9e2d6861a974b 0x1f3428784cb0032 0x41431284b50c4a)))))) (q (q (q (q (q (w 0x17843be44b589da 0x2eae3eb8b5d1753 0x2e762f585531739 0x12d63c984b51755) (w 0x2eae2508b450e2d 0x2eb61bc837708f5 0x2d243df8bab0969 0x17b45cf44b58f26)) (q (w 0x18ac3eb87a7173f 0xde451c4baf8c4a 0x1f5a5d8c7bb06ea 0x143c26784ed15e2) (w 0x1f1c5d58baf16f2 0x12d43c98b490f7e 0x2d2606f82be896b 0x5825d5c07d042d))) (q (q (w 0x2ebe1ba83791472 0x1d925d9c84106d1 0x20740654bb580fa 0x25414b823a903b) (w 0x1bdc05080c70196 0x159c1e9806700ea 0x1cf41bb876516c6 0x5cc5dbc3750f9a)) (q (w 0x44409a8b969773 0x2ebc08187ba972f 0x1c5c5cb8bb502c2 0x2e5c0af4bbb9772) (w 0x1eec1ba886701be 0x2eec24c87bf093e 0x12d43e98bb90e2e 0x2ee438b8bb5020a)))) (q (q (q (w 0x41625a87d3020a 0x2dba25ac12d02bd 0xc4c0c64b978626 0xc6c08881a6976b) (w 0x6b403a835f02ae 0x2edc1b9808f0dee 0xbe41878aad1456 0x2d143df818d0316)) (q (w 0x2d4a187c793020a 0xde418780df021a 0x1eec5a5877d06ea 0xc3e5bc879316ca) (w 0x1df2556c4ed0a21 0x2d2c25c80df176a 0xdd41bc8ac708d2 0x1e4c0828b650f76))) (q (q (w 0x259a187c30f0f4e 0x2dcc1e980df0222 0xdd41bc837708d2 0x127c3dd84990f7e) (w 0xc3e2b3830f0e2e 0x259e3e6801916ed 0x165a5a9c1351741 0x17945a3459784b6)) (q (w 0xdd41bb83d296cb 0x259c26e87be96ef 0x133c208843108f6 0xde41bb850f0a2a) (w 0x137427189669743 0x1434267847b0f7e 0x259e1bc837716c6 0x13b41488b830fad))))) (q (q (q (q (w 0x104404b850d0dee 0x62c0c682f912ce 0x2ec40828ac70972 0x2e824b3c793061e) (w 0x2d6c2f687d70c52 0x2ec43be81050316 0x1e9c3c9830f16ca 0x2d32082cb7912ce)) (q (w 0xa9c1bc8377172a 0x2e6c5b549678992 0x1e4c18789670f4e 0x4142648b650efa) (w 0xc3e26f84b6820b 0x259e21884330c41 0x1f5a5a6c4cb0a19 0x23925adc62516ba))) (q (q (w 0xc8c16948e5860a 0x46c5b5c2a716bb 0xa4422585ca96f3 0x2d6e5ad8ba8972b) (w 0x2e725cdc4c3096d 0x4143e9879316b6 0x1c5c5c2879296b7 0x4143e98b5b0942)) (q (w 0x1e4e18182bc820b 0x5825adc1c10a5d 0x20c1b94b858262 0xf142444b9d80fa) (w 0x2ea6080818c9743 0x1d945d8c1f505c1 0x4145dbc55f0f8e 0x178c5d787ba9773)))) (q (q (q (w 0x1d925d7c105026e 0x2edc5bb4b9d973a 0x2ebc0338105026e 0x2e725d7c5dd0fa6) (w 0x2db40b340f981f2 0x1eea5b6cbaf0f7e 0x58c06f846901f2 0x3e65b6837906ea)) (q (w 0x2db407c81291739 0x7d410a40f9820a 0x2e7618d835c96db 0x3e25d7c4450a21) (w 0x7d43b24bb78942 0x2ef606f815e9777 0x2ddc5dfc06708d2 0x1eec5dc837506f2))) (q (q (w 0x1f4c5cc80f9093e 0xf461e880f9976e 0x1f5c5dbc30314b1 0x17ac5c986250f4e) (w 0x12842f0877d07a2 0x2d9a1e8c0f90f86 0x2d9e1e887d301f2 0x2ddc0338b9902cd)) (q (w 0x2e645df4b6796ce 0x127c3dd856516ee 0xf443e9837506f2 0x3e65b380f90f86) (w 0x2c4a1e8c13702cd 0xa241ae4b1380ae 0x4bc0af4b678636 0x2ee6272861a9733))))))) (q (q (q (q (q (q (w 0x28fe1bd8377147d 0x7d43e3855f0a7d 0x4141bd837703c6 0x2f062af853a977f) (w 0x2f0e5df82e30209 0x153a5e2c55f147d 0x15a45e3c54b1332 0xd243eb8bc50f8e)) (q (w 0x1d945df8bc3069a 0xde423f8111020a 0x176a5e1c7bf06ee 0x17141b182b70bf2) (w 0xf4c2958527029e 0xde41bb8565159a 0x3e438b837b06ea 0x1f0c1bb837908fe))) (q (q (w 0x1f5a15bc7bf1786 0x133c0828609128e 0xb9c3434bc38b32 0x1f2c39c8a7506be) (w 0x1a1e08282c90012 0x86c345867f03d5 0xb2400480070d0e 0x176c485826b020a)) (q (w 0xddc29d853f1786 0x1c5c1bd837506f2 0x11fc23d855f01f2 0xadc3df837906ee) (w 0x4441708104800f 0x1c3e381051776 0x1efc1bc837708fe 0x17141b140078926)))) (q (q (q (w 0x17f45668b7702a2 0x11a4563837b0a4e 0x3e438b837906ea 0x262b280070f76) (w 0x1df400485e50f85 0x1c5c00387bb1696 0x444501400781f2 0xde41bb847f177e)) (q (w 0x124c3df4009820a 0x1c3d387650012 0x2d2c2f2877c800f 0x3e438b80070f76) (w 0x20d416a4007968e 0x4c00e86dc8013 0x249a15bc7e30032 0x284438467f868e))) (q (q (w 0x3fc36e4687877e 0x25c0c5468b81ea 0x9e42dc47cb8996 0x21ce14a887290e3) (w 0x242e20484a707cd 0x29d619383290cb1 0x14ec29f826b03d5 0x17fc20283ce8a7f)) (q (w 0x2c72563c58b0892 0x18a450b4acd8aba 0x394076863e942f 0x6400e86f8963b) (w 0x257a5a3c7250026 0x20d4169495f81ae 0xbc411d4bbb8236 0xa431f890a977f))))) (q (q (q (q (w 0xaf430182bf0c02 0x2f1609782da9787 0x58239dc73b057d 0xc1c3014bc9825a) (w 0xaac0168aea9797 0x118c15f82c5054e 0x4dc24c848a95d7 0x2f3e2b48766979b)) (q (w 0x18125bfcb7f0d11 0x11042db4bd1848e 0x2f4415e4285850a 0x27641b545b7860e) (w 0x11fa4ecc33b0c52 0x2f4608f82d500a2 0x2f4e0da81b90f25 0x58c4dd80f50da5))) (q (q (w 0x2f5622985da8da7 0x2e2a5e9cbd30e59 0x6dc16a4bd781be 0x44409787310372) (w 0x25b42974bd797ae 0x29362c38a4c92db 0x12e44534bd98e92 0x21de0a2887697b7)) (q (w 0x286a5eec14305c1 0xcdc4474bdf8b0e 0x2f8e1a482da97c3 0x2f9631184cf08f9) (w 0x11f25f3c1f90a95 0x1ec343486390c6 0x2fa620383ce8d0f 0x2f525f5c4cf1301)))) (q (q (q (w 0x29320ddc1bb0372 0x17843ab87490ac2 0x11542ed47498bca 0x152c21c88da949b) (w 0x4cc03e815e97ab 0x2fbe0978bb097db 0x2f4a5f8c5990b8d 0x178c5ec4bd38e92)) (q (w 0x177c3ab8bd98ace 0x44416f4bf38e82 0x2fde314861e97eb 0x1a741d3847b099e) (w 0xcb423286a70706 0x17bc39a85fb0eb6 0x6ec5e982bd0bda 0x6d40dc8b430636))) (q (q (w 0x1d3c39c8225043e 0x2fcc22987490e5a 0x17b44ec875a843f 0x6cc5e987350376) (w 0x2fcc10f87310ea2 0x1d2449a872c8367 0x87e07584668377 0x24d41608bd70e15)) (q (w 0x1d2439681b50372 0x8961d588e2836b 0x143a196c0df1275 0x10c428a469d89da) (w 0x1cd62f985da8d4f 0x17aa39cc13f0355 0x6d43a0474f892e 0x20c0b441b58bbe)))))) (q (q (q (q (q (w 0x5841d289608ea3 0x11bc2f18a608eb7 0x298617c88e38322 0x1d1449a84930e81) (w 0x1cb63a4872d0366 0x1d1439684990e15 0x2c4c369472d8366 0x1d1409b872d02ce)) (q (w 0x2f643a046d38366 0x1d5c369870b0376 0x2e0416a41b5836a 0x1d1439681b9036e) (w 0x6ce0da87310366 0x1b0a07cc0f90e2d 0xdec35d41b586f6 0x6e61bd86be836f))) (q (q (w 0x1b020ddc37b0a31 0x105c2cb437b86f6 0x14665a280f8882f 0x27d22cbcb4b01f1) (w 0x155c54646bb8aae 0x1a1e0a086868d7f 0x242a360c3131751 0x155452046c38af2)) (q (w 0x1c2e2b187c08da7 0x2c5238bc4bd159d 0x1584529472d802a 0x1d0611f8a948e63) (w 0x10b23a2c28f1569 0x12f453d442d89a6 0x1d5e2008a808e93 0x10b2485c4bd1541)))) (q (q (q (w 0x50c3c8442d888e 0x16b4274861a926b 0x27d60dc85da89d3 0xeac08e82cb0c7e) (w 0x11ec23e8815075a 0xe2c0d982c9020a 0x114c23284530712 0x2a060e282c09483)) (q (w 0x205a546c4531185 0x11141ea4a958236 0x2ad61d589729543 0x2b3e22d811508fd) (w 0x128c2874b158756 0x98c463853c9687 0xeac29d426384ca 0x5525a2c517118f))) (q (q (w 0x1fe454b4b4b8236 0x11fc0268540952f 0x18fc0da83ad0b36 0x175421683e70d72) (w 0x17542334b818366 0x1f40f982149753 0x4d409586e097a7 0x4541d888b497af)) (q (w 0x22d60d9881708f6 0x2f6634d86cb09b1 0x2b125f9c7d71016 0xabc16a4bf98baa) (w 0x23fc2324bfb823a 0xac45b48ff897a 0x6cc23384650c06 0x2ff613585aa916f))))) (q (q (q (q (w 0x6cc317864901dd 0x300620f83d497ff 0x58a601c3a71092 0x5a207bc12b01ee) (w 0x16bc3114c05893e 0x30262c389f0980f 0x22fe2c388bf1361 0x26162a885831309)) (q (w 0x64009801d003d 0x1a9c2874c0b8e0a 0x47408f8bfe8d4f 0xe2c50e4c0d8236) (w 0x17f42c5846708d6 0x13942484c0f8366 0x98413585ca9823 0x2cbe2e88b2e9827))) (q (q (w 0x271260ac3411319 0xc143014c1783ea 0xa0412b8bbe9833 0x69c0d2818b031a) (w 0xb44026812284af 0x18c245428185a6 0x15c2454bbf80be 0x162432c4c1b80a6)) (q (w 0x6cc2958529080e 0x17cc268860e983b 0x30864188610983f 0x6cc26884d30cb1) (w 0x208615488209847 0x3096227844d0025 0x266a613c557119d 0x6cc317499b8366)))) (q (q (q (w 0x2e0d9800a8c5f 0x2872319c1b30c65 0x6cc31f4a1d8366 0x18d60d986348c7f) (w 0x1a3231dc1b30c75 0x6cc347468d8366 0x1a260d986888d1f 0x1a1231cc1b30c71)) (q (w 0x6cc11446858366 0x1f260d987c88453 0x1962516c1b31459 0x6cc32546598366) (w 0x297e0d98a5e8c97 0x2b52512c1b31449 0x6cc53a4ad58366 0x2bae0d98aea94eb))) (q (q (w 0x2f0a39dc1b30e75 0x6cc58e4bc38366 0x6ce0d98b7e963b 0x1f525bfc0fd0db1) (w 0x15b43fa4c2981ea 0xe142934c2b8ad6 0x2143804c2d8cb2 0x2143794c2f8e42)) (q (w 0x3d407f87d49863 0x18ec34081ec9867 0x30de31d868c986b 0x152a61cc66f0395) (w 0x84261dc1f50ad2 0x19f40f54c3d810a 0x18fc1f341eb8d12 0x31061d383ce987f))))))))) (q (q (q (q (q (q (q (q (w 0x310e0f283291191 0x311610b80350425 0x96e12d82590321 0x311e09a8c1b02c1) (w 0x312634c86c5097d 0xaf415f8029104d 0x76e0ed852e9897 0x1964434826b1191)) (q (w 0xbfc25e84bb14ea 0x107c2e34c4d860e 0x14b2627c5a10c1e 0xe242b284690576) (w 0x79c2d4854098a3 0x1af458e81b7075a 0x11ea0f3c65907ce 0x6e2629c4d3074e))) (q (q (w 0x31561d583ad163a 0x1cea329c6330ca5 0xb1408c8025047e 0xaf262bc15302b2) (w 0xefc2a74c598386 0x3445ff4c5b83ee 0x317e1a2862298bb 0x1dca630c383187d)) (q (w 0x46c1694c638ad6 0xce43d04c65854e 0xe242ee87f898cf 0x12845a380eb08d2) (w 0x114c1fc83f507de 0x1f8a634c4970fde 0x17843c58c690bbe 0x31a463185ea98d3)))) (q (q (q (w 0x7d42a84c6986ca 0x31b6150877298d7 0x236a637c33b1019 0x14bc3fc4c7180ae) (w 0x31d631c86ac98e7 0x30ec0f188c90f41 0x161c3fc85690a96 0x31de18d85830b9a)) (q (w 0x31da63cc5e30ff1 0x31a440485670512 0xfd41508c0b0896 0x31de3b983ef07f2) (w 0x31dc63dc5e70f15 0x160c1068b5698fb 0x152c0318548841b 0x154263fc58316af))) (q (q (w 0x32062c181fb132a 0x59c229892d168d 0xefc02b80610fde 0xfe41fa83ef074a) (w 0x81c3b94c838fc6 0x320c643c551190b 0x32043d08c7f0b06 0x3226080815e9907)) (q (w 0xefc02b80610946 0x31fc6418c850aa2 0xf3a641c78b0b06 0xe2451084b9175e) (w 0x236c24185e5152e 0x154c1fc83f507de 0x26cc1e74c8b874a 0x2a5c1c48a210972))))) (q (q (q (q (w 0xfd41f783f90bca 0x154c40489b3874a 0x154410381fc9443 0xb2411a85831442) (w 0x28844d985489443 0x31f43f183650b06 0x1e2c2f28a970ac2 0xfd41f783f918ee)) (q (w 0x302a4d9cc691012 0xfbc14482a11812 0x1542510c3f907ea 0x322e2c1854b1916) (w 0x26cc6458a2103f9 0x2a5c3f182350592 0xd9463e8c830bca 0xfbc1fc8c770f16))) (q (q (w 0x319c634880907ea 0x28861df8ba49367 0x20045d2c31b1575 0xd0440689b318cf) (w 0x31a62cd8af49367 0x552636cc6d0e09 0xb743d04c7781d6 0x320e2c18b7c98fb)) (q (w 0x231a645c58d0cb1 0x41c6024c8d8bae 0x323e3148b7c820f 0x26ce4d986291905) (w 0x324635e80510c69 0xa84605828913cd 0x20341f783f907ea 0x19624d9c7731366)))) (q (q (q (w 0xeac1e74c93894e 0x26cc6318800992b 0x236c315874e992f 0x160c64b854918fe) (w 0x1d3e4d9880107ea 0x1dcc03a82a10e09 0x1d3c404856707aa 0x26cc2a488008e9f)) (q (w 0x112c6364c7f8b06 0x31fc3a7c3a50e9e 0xfbc1fa83f9168e 0x26cc643880098db) (w 0x2d1c3a78c6d0b06 0x1d3e1f783f507f2 0x24b2636c3a50a91 0x14ba63fc2d50bb2))) (q (q (w 0x2022643c581041a 0x1d3c5c98c978ace 0x112c63683ce8e9f 0x20042c18c870702) (w 0xfd41508c0b1366 0x302a636c3ef07f2 0xa243dec2a10f7a 0xfe43a78c6d152e)) (q (w 0x1f8a3a7c3f507de 0x1dca605c11112ee 0x37c3ca474f8e9e 0x321e07f815e98db) (w 0x1ef264cc11d08f9 0x15a454b82890aa6 0xfbc1fc874f0ee6 0xfe64d9880107ea)))))) (q (q (q (q (q (w 0x15223a7c13311b5 0x1ef62c18551190a 0x1f8a4d0c05f1341 0x326e22989b38bce) (w 0x3276030805d1199 0x16041c0838918e5 0x13242884c738382 0x32861d288ca993f)) (q (w 0xb4250ac5831429 0x3ec355492b9256 0xd7417c82c70212 0xa242c186230636) (w 0x80c0fb83f90f6a 0x4241bf4ca38ee6 0xb1c0d3854901b2 0x2e0c16b82f90222))) (q (q (w 0x328c40683510646 0x160c0f181f70406 0xa2411c82350eaa 0xfe43da82c90ee6) (w 0x46c51e892c9947 0x160c651854a994b 0x23240f1854a9947 0x188c4064ca78b06)) (q (w 0x160c18d83231953 0x328c653878a9957 0x328e1fc87b51956 0x1c941df8ca50fdd) (w 0x204c07d810106fe 0x1e2c16383a50eaa 0x160c10685510606 0x328c1ae82f9040e)))) (q (q (q (w 0x1ed465582890ee6 0x50c3d0420d87f2 0x8343d08bb1041a 0x320446d4ca38ee6) (w 0x1e840fa85511946 0x1dcc1fa8583041a 0x32065d88772841b 0x46c39281031719)) (q (w 0x114c3f18c810f42 0x8bc152847b0902 0x133c3b983f9046a 0x1fbc10683c3074a) (w 0x9143424c81877e 0x17cc0f68c1d0cf6 0x1342d085a30b9e 0x2e0c545861510da))) (q (q (w 0x15dc191892b1162 0x133c29882890f9a 0x15a43fc8553041a 0x22c63b983f90f6a) (w 0x83445884f91019 0x328e27c820c9163 0x1ed465188b31019 0x78c10684cf07f2)) (q (w 0x22c645885830a96 0x22c43d089b91429 0xf0c64088db0906 0x836106877307ea) (w 0x1ef21e1c58318d5 0x2b4432c420d841a 0x17cc201824915ae 0x172c54f85d30b9e))))) (q (q (q (q (w 0x156c2cd882d13d6 0x200414487cd0aee 0xfe43da8323041a 0xfe43da82891706) (w 0x20b42e788c68907 0x20042ad87bd8b36 0x25ea458c7ef041a 0x20042cd855b0756)) (q (w 0xa9c63e48b3841a 0xe7a4dcc1c1057a 0x12e40c881df011e 0xc64433891d01be) (w 0x14bc2f183810fc6 0xc0c1ae831b1372 0x16041f78239045e 0xfe43da82b50512))) (q (q (w 0x1454272862c98d7 0x12640ef80c30a1a 0x12e406f87250322 0xc6448e889901d6) (w 0x14bc2f183810fc6 0x8bc1ae831b1372 0x1ed414485810472 0x1fbc18182b507f2)) (q (w 0xfe43da85e918d6 0x26e656686988187 0x31ae1fc83030f69 0x32061918acb1019) (w 0xf12565c5831595 0x2a6c3d04ca38142 0x2b2c4068b83194f 0xa24635835d0636)))) (q (q (q (w 0x7aa635c3f90f6a 0x27ac08c89930b12 0x2f1439288b30b36 0xc7c19183250f42) (w 0xfe43da82890aee 0xc6c10688010aae 0x32be2768622995b 0x160c18d8cad101a)) (q (w 0x32c6181835c995b 0xfe43da8289195a 0x30c3fc8c6b0fde 0x31ae0e986aa8187) (w 0x2e74656c583195d 0xfe43da8289173b 0xfe45b387b49967 0x2d9c5c18c7c96cf))) (q (q (w 0x1ed41448cb3101a 0x17943fc4b6787f2 0x4e409f86aa98fb 0x308a659c2e11026) (w 0xc8c43688690b52 0x15dc2f68cb30f42 0x20041fc87b50f9a 0x11e416b4cb5841a)) (q (w 0x12ec26c4cb78d76 0xb3423f88b70762 0x1f342bb85db055e 0x7a40f283f90f6a) (w 0x71a166c20d1002 0x17ec61385290726 0x19cc36582cd0bf2 0x32dc0f286890d0a))))))) (q (q (q (q (q (q (w 0x20042ab85170aee 0x1ed417e8305041a 0x834400881107f2 0xb3418d8cae859b) (w 0x32cc3d0880d0b06 0xc1417e8749196a 0x1ed42f38c9b0fc6 0x20042ab878b07f2)) (q (w 0x273a166c2f9041a 0xa40e34c278222 0x32ce22c847a9937 0x31f43f782cd16cd) (w 0x32025b3c0c30f16 0x14a2640c5830636 0x14a265ac2450492 0x1cc42c3838d038e))) (q (q (w 0x32d42bb86890ce6 0xbf42c385c90b3e 0x145c1fc87b50512 0x32de10688010aae) (w 0x31ae43b8c6b0429 0xa246408cb706b9 0x31aa65cc3f90f6a 0x32e43d082e1027a)) (q (w 0x2d9c061878b18fa 0x1ec0d6870498d7 0x3ec08086ab0e4a 0xd8417c89c9058e) (w 0x2f743d08c8106ba 0x1e2c5b38c6b0416 0xfe43da82890186 0x82e09b82da8187)))) (q (q (q (w 0x6325b3c5831771 0x18944ba4bb98332 0x25d606188090b06 0x632635c31b1535) (w 0x12e465cc18f0072 0x4fc0ca890f0d56 0xc643c587e30272 0x17842ef82dd05c2)) (q (w 0x32ee3da8239045e 0x32f61068abb1001 0x32f265fc55518d1 0x1ed465d87a10646) (w 0x30c4048975101a 0xc0c5c14cbb87f2 0x330609782e0997b 0xa242f08cbd0f15))) (q (q (w 0x33043d083f90f6a 0x30c4048cbb0e4a 0x1ada061c975101a 0xc1432c49758c7e) (w 0x47c4ce4cbb85fa 0x30c3b94cbd876a 0x17bc25d85fe8187 0x57c24f8c0a9983)) (q (w 0xc6c6564c0b82d2 0x1e2c1818b9c995b 0x18942b78b9d8bca 0x8341fc87b50512) (w 0xc6c30e4cc38186 0x1ed41448b9c998b 0xd344c64b9d87f2 0x33162c18cc4931b))))) (q (q (q (q (w 0xa241ae83030599 0x1dcc1fc87b5198a 0x1fe46618b670fde 0x2c9c3f142cd973a) (w 0x133c10688010bbe 0x1fbc16688090c36 0xb362c18cc316ce 0x15b43fc8289197d)) (q (w 0xb3440680c30ee6 0x329a061c20d1002 0x20225cec31b0646 0xb3440680c30906) (w 0x120c5ee87a08907 0x329e18d8aec8907 0x30c40484831161 0x1e82458c2cd101a))) (q (q (w 0xc6c19188b315da 0x1ed406188091162 0x1fbc166880d07f2 0x8140ff40c38906) (w 0xb6410042cd80aa 0x124c4f48483977e 0x83411a84e51596 0x273463c48b18186)) (q (w 0x83440080c303c6 0x1fe2458c8b10fde 0x30c0f185e31346 0x203410688010abe) (w 0x1a3c37148b19162 0x18e03183c48dc7 0x22ce10382030a5d 0x2bb6106855f1001)))) (q (q (q (w 0x3ac16f812f0e49 0xc0c1ae88990636 0x1e2c1c088d30f42 0x16043fc8c7d1166) (w 0x22c43f181e30512 0x330e06183f90f6a 0x331e24c83ab0fdd 0x30c0f189a31985)) (q (w 0x1dcc106880115da 0x5a428086229347 0xd7406f831b198a 0x160c229830308d2) (w 0xb341fc87b50512 0x8344d1880d046a 0x22cc1c088b10fc6 0x16062c080c30ee6))) (q (q (w 0x1fbc1ae831b1595 0x31f43c585810606 0x20341fc87b50512 0x8022c0c7f91346) (w 0x1fbc2728bbf179a 0x1aec1d28cc70756 0x30c0f182350b02 0x268c406820d1002)) (q (w 0x1e2c65b8c7c8b03 0x2b2c18d835d0606 0x22c42f482890946 0x1ed42c089a3101a) (w 0x120c4ed48b387f2 0xeac3f784e51596 0xfd411a86bb00c6 0x83440080c303c6)))))) (q (q (q (q (q (w 0x18e45989a3101a 0xc0c1628c731131 0x1f8c2f2878b01d6 0x1ed42c087251162) (w 0x321403187f907f2 0x70415e40638186 0x120e2cf865887f3 0x78c10689cd1001)) (q (w 0x20242ee87f90186 0x125c3f7458180c6 0x18c40485eb0b02 0x2032103c0c3040e) (w 0x1774404458193ee 0x18942c048b180c6 0x200410388b10ff2 0x202406181e3041a))) (q (q (w 0x1802031c77300c6 0x46c4bd40c38bda 0x8361d582078b36 0x16061d5859b12f5) (w 0x1fbc458c38910cd 0x22ce39280eb092e 0x22ca4d1c0eb1161 0x17843c585eb0942)) (q (w 0x17743fc85df0fc6 0x31f24e6c62b1167 0x29644064aed9362 0x1a025dfc3030c4a) (w 0x1fe2639c53f0c76 0x17842ee878b177e 0x22ce4e687b51166 0x15b43b949cd98c6)))) (q (q (q (w 0xeac3694bbf8ff2 0x294e28b8a5298c7 0x154c1c489cd1002 0x27362ef87e31166) (w 0x161c642c3890a4d 0x27345df4cb78a2e 0xce454d48b39166 0x2efe0758898939b)) (q (w 0x58a661c10308dd 0x1741e24cc58206 0x24c62c1893080bb 0x54a664c0731449) (w 0x38461f4ccb8226 0x333e15482bc999b 0x334631f86b50729 0x334e07583891131))) (q (q (w 0x139c66ac4930a19 0x336635f863a99af 0x30fa66dc4c919ad 0x12ec5534cdd89a2) (w 0x11ea670c38919bf 0x338e1d5845909a2 0x339601480d1186d 0x2232673c2ab1459)) (q (w 0x38c0aa488d8272 0x2a7a675c11519d3 0x12f42ff4ced863e 0xc22678c58b19df) (w 0x18e4255869f01d6 0x1a7e3e685770cb2 0x17fa657c34d195d 0x18fa679c5ef094e))))) (q (q (q (q (w 0x180267ac1150232 0xf0a67bc5f105fe 0x260423d8801074a 0x33e63b985f308b2) (w 0x154c2ad8a151001 0x28563b988b31012 0x173c08c81eb0a79 0x33ee2cd898110c6)) (q (w 0x11ec2168bf90cb1 0xf0c61d83a50ff2 0xc7c67c8cfb1002 0x1dcc3e685770b06) (w 0x285650a82c90e4a 0x196267cc14305bd 0x239450a4cfb8482 0x21bc2f683250f42))) (q (q (w 0x2854656880c942b 0x32b62c18cae942b 0x20545dd880d0f42 0x236a50ac725142a) (w 0x7d41e182db00c2 0x18a44984caf87ea 0x2004578880d1263 0x1ed42388773195e)) (q (w 0x2fe43fc4cfd942a 0x19ec2a985690d36 0x2cbc40081ed0a9a 0x1f342bb85831302) (w 0x33fe2e881e30ee6 0x20344c289c31001 0x1441d2845919fe 0x120423e81e304ce)))) (q (q (q (w 0x33f43d0811b0012 0x8e43aa822f0636 0x20546374cff8e4a 0x33fc50a87b519fa) (w 0x28545dd87a0942b 0x1ed250ac72519fe 0x26c417c8b9d06d2 0x20040fa8c3b0ff2)) (q (w 0x1dcc03185831302 0xc6c565880d0bda 0x20325ceca150fde 0x2e7440a8c6f995a) (w 0x12ec2c68a74973b 0x15dc4538601097a 0x18c49785ed0f9a 0x26c463c4cfd8636))) (q (q (w 0x238a67fc5ed18f3 0x24bc67f4d018216 0xc6c0318cfd0fc6 0x183c2d08c810f6a) (w 0x1e8450a87ef0bda 0xc6c565880d173a 0x1e2a67fca150fde 0x340e392882315da)) (q (w 0x11a435580df1249 0x1c1425c85d50d0e 0xe2438585ff0e62 0x22cc40487730b0e) (w 0xc0c3c58a2b18fa 0x1cc2343cd0305f2 0x15a43fc89258712 0x173c16881e30a96)))))))) (q (q (q (q (q (q (q (w 0x20242c186870ba6 0x31ea343c7731166 0x271c08882d3054e 0x341663e878a98f7) (w 0x2492681cd030fc5 0x1e2c63e89258a2e 0x1a1c4008d030606 0x20242728c7b0fc6)) (q (w 0x2d9c31487b51166 0xa3c1ae4d038f42 0x3412684c3051a0f 0x11a40168393120e) (w 0x17c45688ad501d2 0x1f342bb85d30ba2 0x3424682cd030e4a 0x31ec3f186871002))) (q (q (w 0x2d9c27286290f6a 0x1fbc5198815101a 0x2e743d08725142a 0x22cc64b4a1599fe) (w 0x312420085ca973b 0x325e3e6857706b2 0x308c20084090b8d 0xc7c64b8363051e)) (q (w 0x1f342bb860d064a 0x325e50a84d109a6 0x196267fc3ad0c69 0x12463f4d0b8516) (w 0x200263fc11b0096 0xe941da83c38786 0x38c07489770c7e 0x1dcc39287cd0296)))) (q (q (q (w 0x20e425c8b429a1b 0x134447f83e71a1a 0x203431685ed09a6 0x1f342bb8353195a) (w 0x11744598a15099e 0x18c2686c7ef08a6 0x3434687c7b50626 0x324416b4d1180c6)) (q (w 0x17b419184d111fe 0x46c22987cd0aee 0x3a40718a150846 0x15dc5ec4c918e4a) (w 0x161c63e4d138f9a 0x2f4268aca1519e6 0x1b2c47f86330ba6 0x1f3464884d91a26))) (q (q (w 0x2854229892d0846 0x324639280e901c6 0x21ac18d858711b9 0xc4c16383690382) (w 0x8d406f8c910f6a 0x34543b980630472 0x5ba46ec7250236 0x28cc15780d505da)) (q (w 0x9c1f386630c7e 0x20e45a584bd18fe 0x24b421188dd10ce 0x15dc68887a10236) (w 0x34542298a150f9a 0x14b2176c7250fde 0xf9c2318677038e 0x17b426988e50bfe))))) (q (q (q (q (w 0x3a450a87cd0aee 0x345463785870e4a 0x1e2c2f287f90e92 0x198e3c580631a1e) (w 0x20c41378a790d19 0x12f42e385cd0be2 0x1af4485858b11fe 0x108c63f863b0c6a)) (q (w 0x1e8408d892d02ae 0x15dc07180e90cc6 0x34542298a150f9a 0x2032331c7250f16) (w 0x18d435e8cad09a6 0x1e8408a8119004e 0x20ac0a98159097a 0xbb433188671072))) (q (q (w 0x28543e685771a2a 0xbb63c587250fde 0xab4331c6850cf5 0x18a41b7482b83da) (w 0x2034485c34111bb 0x324650a806309a2 0x26ca687c4cf1955 0x3122176c78b05da)) (q (w 0x344645386010b16 0x20342f684d309a2 0x1f342bb8d0d195a 0xbb418187ef142a) (w 0x1e846878c649a1b 0x1c943f78a151a1a 0x16340e54d0d85da 0x26c4300802d1a1f)))) (q (q (q (w 0xda417c8d13858a 0x134c1f386770672 0x18c3e685770bda 0x31240758bbf142a) (w 0xbe430088a70b16 0x17b4269833906d2 0x24c66488931101a 0x285403187cd0aee)) (q (w 0x1ed417687250fde 0x10042e34c919a1a 0x29d268bc58b0bfe 0x13443068d17090e) (w 0x1f342bb85ed09a6 0x34663928c65142a 0x346440686290c41 0x32443d08c650636))) (q (q (w 0x133c2c18d0d0f6a 0xbb439287ef142a 0x32a464b88a69923 0xa2c62b831b01d6) (w 0x160c181836306be 0x285426787cd0aee 0x324417687250fde 0x315c49887b498af)) (q (w 0x285403187cd0aee 0x24c617687250fde 0x1ed418183f90421 0x78c03386210c52) (w 0xb540ab831b101a 0xa9c08d8c651a32 0xbb464889310f42 0x1c9403185830fde)))))) (q (q (q (q (q (w 0xbb650a84cf0ee6 0x2ec416f8c671019 0xfe63b98143195a 0x133c63d86870fc5) (w 0x1f8a343cc81142a 0x2aec4068c7b1a0a 0x342451986871002 0x1c941fc87a11902)) (q (w 0xfe61768a15099e 0x135c3658cf10d35 0xda418d86110b42 0x1f342bb8d150626) (w 0x1a1e2f68a1500c6 0x26ca498c423079d 0xfe43da84710d0e 0x18a45b3468785da))) (q (q (w 0xfe43da8687101a 0x107c49843f985da 0x20045428b308d0f 0xb1461d85d70396) (w 0x2efc1c587a1057e 0x124c3f1882301d6 0x129c3fc858b0a1e 0x229c4d886010972)) (q (w 0xd4c18188e50c5a 0x1c943e685770b06 0xbb450a84cf0ee6 0x17b430383f90f16) (w 0xc6c67c49319166 0xc1c17f869e9367 0x30ec3fc87491362 0x2aec2d185a11002)))) (q (q (q (w 0x1c942c189b30c22 0xfe43c58a150ee6 0x1a7e17689310bda 0x72a62bc143138d) (w 0x19bc2c385fd1476 0xca467e8639189e 0x7b251dc5ed0aee 0x1342d186638cc6)) (q (w 0x23243088abb05a6 0x3ac18382ff1476 0x1c942bb8823120e 0x114251dc2a70bda) (w 0x28ec3d04c678166 0x1e2c49887b50d3e 0x133c62b469f87f2 0xa4a498c7e3142a))) (q (q (w 0x18e42e5869118ce 0xfd41f783290c1a 0x31ec2228a150aee 0xc0c17f84c90a1a) (w 0x121c49887a118f2 0x17b434f87e30926 0x1e2c1768a15099e 0x20c4681469187f2)) (q (w 0x32b43d087950296 0xc6c3da830306be 0x20345b38acb0c52 0xbb41fc878b0d22) (w 0xc7c34642ed8e4a 0x159c17643f9864a 0x2002176c8b31012 0x269c416469193fa))))) (q (q (q (q (w 0x78c35d8c7c8d3f 0xb8435dc8b31012 0x1dcc5d888010756 0x1fba392c2ed025e) (w 0xbb439288099606 0x22ce22988fe8e4b 0x2e340af807d0161 0x40417683f5046a)) (q (w 0x233611a82ed119a 0x78c04181d30421 0x49c09682d70d56 0x18c3b988cd0222) (w 0x133c191860705da 0x1ed439287a110de 0xda417c8aec8e4b 0x23362f680630672))) (q (q (w 0x18c18d831306d1 0x27f646d85509263 0xfd411a858303fa 0x57c02b8b06846b) (w 0x285617685830202 0x152251dc10105d9 0x8d446d85510412 0x11c41fa8583142a)) (q (w 0x8261768a3b02be 0x47c08e838b0c7d 0x20041d589cf07a6 0x114c45983e70412) (w 0x57c24f80670fc6 0xbb43e6857702c6 0x26c2104ca3b0f42 0x1f342bb8c1d132e)))) (q (q (q (w 0xab413585e50ff2 0x44416982d70bae 0x10a42688a3b0412 0x17b449888150c22) (w 0x82639288cd0f42 0x59c4dd8c1b0d55 0x3dc273813105da 0xbb410487ef0932)) (q (w 0x8d62fa882c8413 0xc4059809f0321 0x1f8c0d7849f0206 0x183c2d083e70976) (w 0xfe4611868f0cd6 0xd8c1ae8325063e 0x1f342bb83ef045e 0xbb425c85ed0292))) (q (q (w 0x184418f8c228063 0xc414585bf0c1e 0x10243e6857711ca 0x4bc2f68601114e) (w 0xc643c5830305da 0x1ed4104822f0472 0x3122018c2ed1012 0x129c361804d163a)) (q (w 0x1e5416986110852 0xa9c19188d310de 0x229c20480310f42 0x1ed42f683030c02) (w 0x8243c587cd0aee 0x1dcc65786908063 0x11c409782db03c6 0xbb440482ed0672))))))) (q (q (q (q (q (q (w 0x314c5e88c3e87df 0x1f8c22984bb01ca 0xbb43e68577093e 0x20c3554691854e) (w 0x58c5908169024e 0x102401486910ee6 0x1e5430082bd01be 0xa9c2f682ed0c06)) (q (w 0xfbc3d082090f16 0x290426881e68d23 0x314c62688391186 0x1f8c22988b30bb6) (w 0xbb43e68577093e 0xbfc18382a70bda 0x2f22392c2090f16 0xf40ef86ab00f2))) (q (q (w 0x11bc0c6819102e2 0xbb411784c90206 0x18441358c228d57 0xda418d88151192) (w 0x1c9435587e31166 0x1a4417c830705fe 0x17b403187cd0aee 0xfbc3d082090f16)) (q (w 0xc617680311012 0xbb41d28cc70785 0xb6c0f185408413 0x2ec435d88008787) (w 0x82617087730412 0x236c40082d91309 0x44409989cf17ca 0x1d542c1822f0412)))) (q (q (q (w 0x11c440683f50472 0xbb424f87e308a6 0x179438587f88413 0xb6617680850e0a) (w 0x32ac4c281e305ad 0x331c40b8801099e 0x57c6058111074a 0x1e8451d877305b2)) (q (w 0x8bc24f87e30412 0x203417682390eaa 0xb640b442098f6a 0xbb41048a3b0ee6) (w 0x18c48587b50062 0x6ba104c031101a 0xc6c1ae835f0522 0xbb40a485830c46))) (q (q (w 0x3b431a866909da 0xa9c3ca8bd101ca 0x1ed41818c6f0f42 0x1e2c018880d0f9a) (w 0x1f8c16cc4530412 0x320a1f7c2ed093e 0x20341f786290682 0x1aac3f143ef8062)) (q (w 0x8e4117831905b2 0x18c48583ef0412 0x20ea031c031101a 0x1fbc17682098932) (w 0x2e74018880d00c6 0x18e2e7853c8063 0x1962117c083190d 0x47c31a4239863a))))) (q (q (q (q (w 0xbb618e868885b3 0x14f21f7c1e91979 0x195a1fac26704de 0x11aa140c2810016) (w 0x3b431a45778716 0x10a420f85ca8b07 0x42407d86da8d23 0x1aee0d689208d57)) (q (w 0x11fa382c04f18b9 0x1d5640b87258846 0x33d431f83b508fd 0xd7c0a587548ee7) (w 0x176c25d82eb0d7a 0x1a342f88a7d05fa 0x3a4229863b0c6a 0x109442f475581c6))) (q (q (w 0x1e8625d8ae28f17 0xe9c3dacce107cd 0x1dc43b2845308f6 0x1dc43b287b48f9b) (w 0x1d243e684791802 0x3a43b2814d19ea 0x18fc3da47cd9162 0x108c3a483ad0f6b)) (q (w 0x114c3e6881708fe 0x1dc43b280e301d2 0x12e45ef47cd9162 0xc4c16381c10076) (w 0x17c430047e38a36 0x1fe6144836c8fdf 0x1db2400c3230c21 0x5523e6c7cd0bca)))) (q (q (q (w 0x2026234847f0792 0xa442e6480d88a6 0xf9c1d6863e9077 0x234e2fe82c4919b) (w 0x12ec485c3a707cd 0xcaa498c78906ee 0x217c40a82e504de 0x18ec1594985914e)) (q (w 0x17b445983e68567 0x242a50ac4d109a6 0x12ec485c37719ea 0x11ec1c584050ee2) (w 0x3ac2338469102e 0x28ee3e684530ebe 0x33d401683030589 0x21643bb84d307ce))) (q (q (w 0x2034088811b0ec2 0x10143b887650ec6 0x12ac229846708d2 0x1f343af80eb1476) (w 0x1b6402d82e29597 0x1d9467a802102e2 0x2bb608d87610222 0x1ddc583c6291685)) (q (w 0x6ac57683e709a6 0x46c3b08339034e 0x12ac565880d0222 0x11c422e8a3b099e) (w 0x101425c87710eca 0x1d7c075846708d2 0x17a40a487cd08a6 0xf9c354832a8f9b)))))) (q (q (q (q (q (w 0xc5c01d46a984de 0x404189803a9477 0x2bb633b81b89597 0x30fa5b3c2fd0fdd) (w 0x153a5cec38b074e 0x6fc11d4bc983f6 0xb7c1708331066e 0x11141eb4bdf8062)) (q (w 0x176a600c51117cb 0x171a605c57f0afa 0x1cd260ec41d084a 0xe241c18b9d18aa) (w 0x19261fc0e508a6 0xb943094c678142 0x1ae40da4c6f8bea 0x176c63cc3a70756))) (q (q (w 0x31f620285fb18f7 0x1af2640c1b50bb5 0x1eba641c4bd0976 0xc43cd874b13b2) (w 0x324617f8cce990f 0x2ab264bc5d30bfd 0xac3824ca98c52 0x114c40b846508f6)) (q (w 0x11c1ea470581f2 0xe0c1d68b9c9957 0x32be0df82dc995b 0x352643cc870ff9) (w 0x47423f4cbd823a 0x315425685da998f 0x33c619d861e999f 0x195c211812108fd)))) (q (q (q (w 0x114c58e800b07ce 0x195e07280ed01f2 0x1826304859b1901 0xf5a518c11d1461) (w 0x262c1b54c818046 0xc419a4cfd8062 0x8ee018823a866b 0x23a2420c0311081)) (q (w 0xc448b48e98062 0x24560188914922f 0x24e24b7c03112dd 0xc44d249398062) (w 0xd160188344934b 0x282a4ffc03113fd 0xc44f94a0b8062 0x4e018801293e7))) (q (q (w 0x62511c0311445 0xc400e40198062 0x1dfe018877e803b 0x221a4c5c0311315) (w 0xc44df48878062 0x2cae0188b2a937f 0x21ca4ecc03113b1 0xc461248738062)) (q (w 0x95e0188256984b 0x317a5d9c0311765 0x34432940318062 0x2d3c5ec4c5f81f2) (w 0x11fc069842318f2 0x2d3e07c8c5f17fe 0x33f41b782791229 0x17c45324cfd8c52))))) (q (q (q (q (w 0x33f667e862094cb 0x4bc0af806713f5 0x57a4fdc7910e2a 0x25840af4c27984e) (w 0x340e144836892c3 0x1c62682c6291655 0x4bc4484d0d8026 0x346609f82da9a2b)) (q (w 0x29f460c88b30cb1 0x3476190868c9a37 0x181268fc9c50dcd 0x28da4cbca1b132e) (w 0x18e452e4a378bee 0x348653a8bd894bb 0xc8418e82290d9d 0x1f343874d2389b2))) (q (q (w 0x349648a836a8f9b 0xdbc1b5830b10e5 0x1ca4185c3410c52 0x1812693c70d0e2a) (w 0x87c38a4d298576 0x87c3944d2b8ef6 0xcec5fb4d2d8f1e 0x33f2697c0eb0ef2)) (q (w 0x1cac4c5c98b0c52 0x265e2c3899699fb 0x293a5e8c2a717a1 0x33cc527cbd9083e) (w 0x258c67e4d318b0e 0xc4419a496388a6 0xdaa188c36f06e2 0xa5414d8915066a)))) (q (q (q (w 0x34a450d43118622 0x286e1d2896a922b 0xc4467ec5e50e95 0x1ff2188c7cd0c52) (w 0x2a3418880df172e 0x322a188c8390f9a 0x181412f85f1080e 0x2e5e17c896f0c06)) (q (w 0x2caa694c28d0d19 0x114c69686290e1a 0x3432699c311099e 0x34de00e8d358032) (w 0x2e5e17c87a1172d 0xdac1b8829b0669 0x24b42118b971a73 0x1df4397862908ca))) (q (q (w 0x133c6998d2f01d6 0x114c1888d2d0f9a 0x133c4b143119072 0x1ae03583d492c7) (w 0x176c0da81e50a81 0x172c2e485f9078e 0x18841b685990512 0x1a341a082f90c76)) (q (w 0x16dc31d8c4b05fe 0x27643b082a717a2 0x258c3af80e50c52 0x1ddc23384650056) (w 0x2a3426784530e56 0x258e188814901f2 0x133c06f8cfd1315 0x2e5e2db8c4a9317)))))))))) (q (q (q (q (w 0x2f6443c82890d21 0x12b4314814901f2 0xbe448e86030706 0x21e639786291a72) (w 0x258623f811112c1 0x34b65ec8423083e 0xdaa682c4cf1a09 0x34ce17c8d2f8682)) (q (w 0xa9c5e885b71896 0x6fc4e286290dce 0x341400d8011002e 0x114c4c5887901ca) (w 0x258c0a480f9151a 0x16dc32c48798622 0x15a40f288049317 0x78c17f82130d12))) (q (q (w 0x2f4446486351896 0x215411e81d1054e 0x3e41b48bb30636 0x2ece3ae87fd0292) (w 0x2d44420850506d5 0x6340c484cb013e 0xa8414d887302e6 0x11fa5d9c75d1766)) (q (w 0x18d4682c41f1956 0x16343448bd9195a 0x181412f84ad0be2 0x2ecc17c896f0c06) (w 0xe0c2f2878f01ca 0x1ff43ae84650056 0x2a3422980df10f2 0xc444b1814901f2)))) (w 0x623 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14563614787),(4,423386197419933718),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,9408911456361258516642),(29,8412706192895818137748),(46,126457663250575),(49,554003234286264358),(53,468418346409402375),(87,113812205592726),(97,8523710524),(123,972895729159970963),(124,548888),(130,1491011),(131,117108257128581),(187,122060556427411),(217,32040223829836485148057604),(218,222108194734179),(219,218259904036963),(220,224307217989731),(221,213861857525859),(227,1315079681447600132),(228,1315106070263595045),(229,1315106069726666756),(236,12148121733),(237,8707908163811694452869),(239,108313439240333),(240,1026919682631049348),(243,778587062877608577486785420080947178257873043168740868117),(245,32038674285319895036256262),(246,1324114368627269638),(254,819750800968704134),(255,1035923583082487942),(256,1035927981531652230),(259,38387232159450402956697625),(260,17114521753),(261,968378385771577497),(262,4685941425714160394265),(271,414377900465627161),(274,463922444504588313),(276,1806001728584532012),(279,92919001432197),(282,69825901084731),(284,17614096554156082120668585983660638252),(285,102266259734690),(299,8191345249715840270484),(301,130306893258900),(305,3837386668333064380454),(308,30239925592079),(310,3318039),(320,1744450652739608897723787269685252),(322,16040902799),(345,163425616602537183589726994436),(347,981901280825409620),(358,1035925232752582793),(364,119989097627488584571437060),(374,119687567144360528807575596),(389,1148524019999645858),(391,140202498285722),(392,32070181281534685422910236761204105237),(406,990910679572062229),(407,14757962747159199006766),(410,1148524020670759074),(418,1148522920622260386),(441,80273342496835),(445,216060880781411),(446,887298196832829572),(447,896305396087570564),(458,11953940565911115702276),(463,116561924366468),(464,125358017388676),(465,125358554259588),(475,12027736550504854511622),(480,126458200178887),(481,57430728615626287719702598),(482,126457663250566),(486,3984965149813282996233),(488,972895729294188680),(499,15053020595190753755202),(501,923326993851793540),(503,468430991934283783),(504,932334193106534532),(506,468430992672546863),(507,986377388634980484),(508,14905541226988472623148),(509,119860593524899),(523,1941645),(531,38387453479846891496267846),(533,846776247359185044),(534,8523538511),(577,2251609940426824538008949281472556),(579,8187715629),(597,52232909922324),(602,84122572750983),(628,140754603008207),(634,1148536666665377990),(652,5839020087),(671,88859885128367218314625030),(673,131407277514886),(674,1049465720126496918),(699,50583239294981),(704,572014334193623062),(705,119989023840511190087385094),(714,15906668716),(715,5704802357),(725,13503584176538181550126),(730,139654017630382),(731,50581092057133),(732,139654017433774),(772,122106193754026809466961970),(791,1751936540138848260),(792,106115490046128),(793,1769950938648330244),(794,1787965337157812228),(795,59379802611732),(796,1751958533056086060),(797,1823994134176776196),(798,572023680042401840),(799,1842008532686258180),(800,3984965149813551693844),(803,3318029),(805,25389877416323669033009156),(806,3318037),(807,3350805),(808,3186967),(809,19949268380100378662846468),(810,3252503),(811,144295509982560145972425375716587975385094),(812,262470492037476332793191841836),(813,3350807),(814,3219739),(816,3318043),(817,32040297616812779986280454),(821,3318049),(822,3350817),(824,3219749),(825,3252517),(827,3350821),(828,3186983),(830,3252519),(831,17114300603),(833,3350823),(834,1769972931565568044),(835,57180980633668),(836,1783483730447679532),(837,954847243642388564),(838,1819512527466643500),(839,1842030525603495980),(840,57180980633648),(842,3285297),(844,14352044320389790793794),(845,14499618272979467206722),(846,140754602918104),(847,4685968447862754295870),(851,140752254075087),(852,18445188599786478742658568088633950262),(853,1026920230843105380),(855,3219781),(856,3252549),(857,3318085),(860,14942340130748496445506),(861,35738288857105),(862,14610298737421724516418),(863,544992186538844167),(864,990898033041555609),(865,15053034108739421585474),(868,3318109),(872,3318111),(873,69825901404230),(875,80273342496875),(876,92368775725188),(877,1026900988382969956),(878,954843394345042004),(879,864771401797632064),(880,1143994578694602878),(881,1652879341253935148),(882,963850593599782998),(883,819735405523927094),(884,1035908187637710950),(886,869299743658180662),(892,684627416702812184),(898,28413151353713248478363669),(901,6778527761),(907,6778691661),(908,810728206269186100),(914,427889798859579414),(918,1035946675980648595),(920,66527232278596),(922,572011034853392434),(924,999903583162974343),(925,2150098844208105591415719610859524),(927,1117012568181407864),(928,57181383041069),(930,4362444832),(932,57181383336013),(935,7896134314484615553175),(936,972870438513442949),(938,1182072900667034681543176866796776231947902982),(939,57181383303245),(941,65289336752464528128409680),(947,1044962120432017577),(953,1012666085185398941849200246788),(959,140202699489415),(965,69825297244231),(969,35737685082148),(970,32989040254996),(976,6107603004),(980,959359089875525766),(986,2150185507567564412950163683852292),(990,572014334193623102),(992,57181383172113),(994,1035926876180766772),(996,14647138180723541983236),(997,112710277824657),(998,6198790622437203173461),(999,1035926878865449012),(1000,1144039658134085701),(1002,1116972980930379896),(1004,1026919679208005684),(1009,7121258456353350680677),(1015,7248248891),(1020,1153027620231151665),(1024,572024230267854903),(1028,3210116319875443114004),(1030,391859898503315476),(1032,56631157776466),(1033,103366241099909),(1034,8523595838),(1035,51682885672982),(1036,59379802611780),(1037,69825297276990),(1038,62871780360216891752513671),(1039,8191322751511395893415),(1040,382838957635182617),(1041,382838957366747161),(1042,3837386676579804168214),(1043,30225580658762184805892100),(1044,7121298999746523095177),(1045,262474117966272348303336464390),(1046,69827176489022),(1047,17593863946257),(1048,67624126308374),(1049,122609238179892),(1050,51682885394454),(1051,34088551882774),(1052,50583374045204),(1053,486445939729899537),(1054,103366240919692),(1055,84122774044758),(1056,106115691282594),(1057,495453140528439366),(1058,12950091770787864870978),(1059,119308287156308),(1060,51682885673030),(1061,1148539965535879361),(1062,140202498261185),(1063,544996034964226096),(1064,140754602934465),(1065,54432134520902),(1066,106115690905654),(1067,140200014823574),(1068,17114259606),(1069,1049444274347475008),(1070,7084117225690567483415),(1071,8523726942),(1072,16711868566),(1073,572017632124526614),(1074,12282150975),(1075,47834460618772),(1076,8523726910),(1077,6863004042621361627236),(1078,572024229194113079),(1079,69825297129527),(1080,139654017433777),(1081,869296994543542434),(1082,30240126828564),(1083,118209782292615),(1085,855784545856962695),(1086,106115154387079),(1087,140200685781134),(1088,59848580340445931772117127),(1089,468429891147554852),(1090,84122639433780),(1091,9445602263833613918356),(1092,1026904286045216792),(1093,10067542163),(1094,14295687315),(1095,855784546259771542),(1096,12953510038),(1097,127554691555464),(1098,571992890495336480),(1099,118761685827734),(1100,382843355748802580),(1101,140754602885328),(1102,1121523314164293758),(1103,10939973686),(1104,571992890495254550),(1105,55531511750709),(1106,118757524668425),(1107,8523579452),(1108,571992890495352870),(1109,864775251094970432),(1110,69825162911797),(1111,118757524570245),(1112,55531176370196),(1113,67076048461901),(1114,1182079707477549035912689670677829907248103428),(1115,166075409194554278433489542603624016920582),(1116,67077457584181),(1117,91812912316438),(1118,32989040255012),(1119,57181383131172),(1120,12684574828),(1121,55531511914578),(1122,14899970267),(1123,495453140528414807),(1124,34088551882790),(1125,55531042111558),(1126,2150158273491163044394182490865668),(1127,3984965149814021595204),(1128,8523710556),(1129,490943490231140372),(1130,54431530385428),(1131,67076383842357),(1132,1026926273861558336),(1133,117661570228358),(1134,140200686108848),(1135,125356540272694),(1136,35737685065760),(1137,990910679573037204),(1138,8187813933),(1139,572024227046588465),(1140,140750441808034),(1141,140750441922747),(1142,83015275585544),(1143,454914145603985433),(1144,8188108892),(1145,8523653212),(1146,382841706145816601),(1147,414377898519330836),(1148,122058542899350),(1149,1026919676791791668),(1150,1026920776303419446),(1151,67075914219597),(1152,1026919679275008052),(1153,131404458352762),(1154,120958897053836),(1155,382836208453320729),(1156,7674714822309720457352),(1157,262470492369517728866528059396),(1158,67623992074260),(1159,414377899324776473),(1160,7084360464602545954841),(1161,486445941139210300),(1162,3984965149814021333013),(1163,103915996954786),(1164,864795044452089920),(1165,6174695484),(1166,50583239688252),(1167,17114562779),(1168,35738288914449),(1169,382835108740366361),(1170,66527366520917),(1171,12752224443),(1172,92368640614409),(1173,572008833883758630),(1174,391858252256043033),(1175,106115624206397),(1176,1010213477150239220242450014260),(1177,414379000178581529),(1178,968379483134885942),(1179,108308070047826),(1180,112163542253718),(1181,990910679572709445),(1182,105007051751446),(1183,30240126844950),(1184,45633423851542),(1185,391851654179504153),(1186,47833453846550),(1187,140203706269879),(1188,238708374114467845),(1189,117661570228391),(1190,120958896734355),(1191,35738154696721),(1192,936845491127328910),(1193,50581561843732),(1194,35737685082132),(1195,990895283725566085),(1196,140203706269883),(1197,120960977436820),(1198,752170961121763381),(1199,122055791108238),(1200,46246873304927579465711686),(1202,8412580039323250475072),(1203,1153061706366836926),(1204,864795044384964763),(1205,83018967040070),(1206,8560320682279045922876),(1207,106115557081250),(1208,140754200363161),(1209,391859901523484697),(1210,1472713363241877508),(1211,47834460635158),(1212,990910679707410631),(1213,4058752127208035762198),(1214,57179302404104),(1215,936845491261546632),(1216,69827176489054),(1217,990895283725566097),(1218,11732701239715171926070),(1219,118761685901510),(1220,120411020517574),(1221,17614137148686455198707750115234693166),(1222,17181958327),(1223,98965710839860),(1224,8412580035474758303764),(1225,495453140528439334),(1226,13356163207),(1227,815232903394664540),(1228,139654017376430),(1229,314470321470415540720478142508),(1230,3837386685926659637270),(1231,752161617890566242),(1232,118758464233607),(1233,454911396824915993),(1234,1153027619761291426),(1235,554003234286264390),(1236,8412525993378942713876),(1237,140751985631440),(1238,118209782243481),(1239,140752186966231),(1240,8188108860),(1241,14429904959),(1242,57181383196708),(1243,57181383335972),(1244,117571947131190957394460738),(1245,118757524684933),(1246,972894630654935133),(1247,140750441693329),(1248,15503646895),(1249,56631157776406),(1250,140200686051494),(1251,122060220833942),(1252,103366240837765),(1253,103366240018453),(1254,118210453495974),(1255,56630687973398),(1256,127558852092039),(1257,9150657045377645346982),(1258,56826191909834379527757892),(1259,57179168186376),(1260,140200686051490),(1261,1148536666665304214),(1262,140750440882237),(1263,100615381393543),(1264,495453140528324646),(1265,999903582626168977),(1266,12282355862),(1267,69825900970001),(1268,140202229817494),(1269,572016533284118576),(1270,140202632265839),(1271,122058073038998),(1272,66527701630993),(1273,1148518521837469846),(1274,15053092659383337893938),(1275,69825901404198),(1276,140200686051478),(1277,3894589105588620925069340369666072),(1278,8781690628261239111814),(1279,1153027619291496610),(1280,56630687997974),(1281,106115154362518),(1282,140754602934335),(1283,9445881505698315427862),(1284,17114259609),(1285,9445881505701738938530),(1286,69825901289510),(1287,1026920778719633462),(1288,1026937271394050132),(1289,824251101054427268),(1290,123315119551120691188899906),(1291,17114521793),(1292,131400163344446),(1293,109411541114962),(1294,262468981064678267941168398340),(1295,743151119899574340),(1296,127008492937351),(1297,869296994543485073),(1298,14647012062339038109700),(1299,7822234720708013883476),(1300,7181500464),(1301,14429888659),(1302,25994340335139282386731012),(1303,50583642480660),(1304,47832917008403),(1305,34088551653395),(1306,14429986999),(1307,4021845122763840856114),(1308,81919321194564),(1309,8412706189046990569620),(1310,45633893752854),(1311,69825968529475),(1312,38387896201707409774387255),(1313,981897982156210240),(1314,936845489248206981),(1315,1144034165945630846),(1316,792728651904909447),(1317,7181500496),(1318,549493036716564530),(1319,311993534808223594482810585154),(1320,572016533284118608),(1321,57181517684804),(1322,15301673027),(1323,876604),(1324,8523653180),(1325,1026937271796531260),(1326,32038895677780574549164076),(1327,38085074315869460290191404),(1328,990910679572709437),(1329,876636),(1330,53881573171255),(1331,6174507067),(1332,1117010915222388856),(1333,69827176046639),(1334,6174711875),(1335,109408386940936),(1336,140754602934455),(1337,58830852235300),(1338,2576128490155799620174094440783916),(1339,30239858483222),(1340,6174416941),(1341,468429892758446157),(1342,6174548027),(1343,486445941139406916),(1344,454892702778163205),(1345,468430992672219143),(1346,468430992672809039),(1347,486445941273698372),(1348,468429892825489444),(1349,69825297129531),(1350,55531511930965),(1351,67076987691053),(1352,69823350923296),(1353,4021845122763840700453),(1354,423386199433338905),(1355,1026940575633997924),(1356,999917878962077719),(1357,118210252169382),(1358,58830852235332),(1359,69826370846779),(1360,114905944997896),(1361,981902380337037398),(1362,12684615772),(1363,50583642480708),(1364,468429891281420293),(1365,108308875231240),(1366,140754602918096),(1367,17114521783),(1368,4501446951832817950743),(1369,106115020128404),(1370,463918596079673369),(1371,8560329690579020873862),(1372,1153061707776245966),(1373,8523669566),(1374,990904630581035153),(1375,792713258406576263),(1376,139654017458350),(1377,1842000837849948164),(1378,57181383442509),(1379,67077189247046),(1380,1787957642321502212),(1381,8412706195644597207193),(1382,6913015887),(1383,47833453633555),(1384,463906499438460975),(1385,463901001544548359),(1386,144296838723706290810476723457673614475268),(1387,468430992672694351),(1388,62871226962398830050476096),(1389,109408386940996),(1390,936845489248256133),(1391,9150566960191495512184),(1392,104465886994601),(1393,6174761020),(1394,1148538315999994054),(1395,1315111018065862660),(1396,1148554810150944999),(1397,1886474563802689492889026456379398),(1398,161085299392611),(1399,8191282194922742087814),(1400,8523669598),(1401,8154397711225463095432),(1402,60480119676976),(1403,57181383196732),(1404,140752388292701),(1405,972895729294188692),(1406,468429892288561160),(1407,1035946675980648585),(1408,14497276057),(1409,1761433),(1410,1044961020786016365),(1411,631424381627705325514420396184),(1412,468429891147669557),(1413,999917878961954969),(1414,125355600846953),(1415,131404995559591),(1416,990895283725607045),(1417,7969961814377993674887),(1418,56630687506451),(1419,6198795139783477764230),(1420,118757524570247),(1421,118757524643975),(1422,15089819494550180372486),(1423,756687760325156996),(1424,118757524668551),(1425,118761685459092),(1426,92369245610118),(1427,56631157776469),(1428,100616589467780),(1429,1153061707239137442),(1430,97314161918056),(1431,69825297277007),(1432,10810269458237556883522),(1433,5435873961217981460487413197504517),(1434,60480119677008),(1435,57179168251921),(1436,1035925232349929606),(1437,55531042127892),(1438,57179302469649),(1439,59380540940324),(1440,50581897322528),(1441,77380403040316905037136024),(1442,495453140528439383),(1443,981897982155882520),(1444,81917643235378),(1445,391843405828882440),(1446,122060287901901),(1447,9683563513899413373938365878032710563581367730180),(1448,118758598451333),(1449,8191327264457945718919),(1450,122060287959175),(1451,130857454854279),(1452,549493036112338997),(1453,1062977070777794597),(1454,571992890495352854),(1455,1076482369484349590),(1456,9445881505702812704918),(1457,14026743875),(1458,12147695683),(1459,7248289851),(1460,66527702065219),(1461,571992890495377430),(1462,8560329682331811217544),(1463,1031427680908943508),(1464,122060556402769),(1465,5839020054),(1466,1153061708312993982),(1467,6979870728),(1468,4685864843627626668057),(1469,999914030134444182),(1470,140754603065534),(1471,959359089606967428),(1472,172881056776399106286575917414674170265604),(1473,571992890830938160),(1474,972895727280881800),(1475,17593863929873),(1476,1153043564894740625),(1477,136899466543252),(1478,761192459732680849),(1479,35738289086496),(1480,1076417492459208774),(1481,136904768495769),(1482,60480119382033),(1483,247615815586167654298559856646),(1484,100615582810248),(1485,14899962010),(1486,17614096576441723279861470218716069894),(1487,69825901109303),(1488,8486502191785355886726),(1489,1153061707238826135),(1490,12818833511),(1491,1153061707843354831),(1492,54432000286740),(1493,8560081976655523029127),(1494,6308945987),(1495,140752388325457),(1496,127005875314838),(1498,990898033041555604),(1499,69825766891573),(1500,1004423676002009236),(1501,423386197889835033),(1502,84122706968597),(1503,382843355748802585),(1504,544996034964373574),(1505,20272877106370138091793196425368715270),(1506,104465886920857),(1507,1144041864204501158),(1508,1044962120432017543),(1509,67076383744045),(1510,999917328065290393),(1511,1040457421293019305),(1512,391858251249393671),(1513,8560113501852780404871),(1514,8560329699376254730374),(1515,9371914347487110922366),(1516,38085074455495893286748226),(1517,14832099388),(1518,14429905062),(1519,106115154411670),(1520,869295345141883030),(1521,100617059352726),(1522,114905944981512),(1523,1071984270166646959),(1524,490949539357368390),(1525,122604070322279),(1526,824251650810216583),(1527,127005875314841),(1528,131398888128592),(1529,9371513495230343659596),(1530,12752183319),(1531,140202632290494),(1532,57181383319629),(1533,47832447107091),(1534,13503584176538181550119),(1535,19949194593122984313012228),(1536,9445732885809825611784),(1537,468422195707240456),(1538,117108257226888),(1539,1148544913472209071),(1540,66527231868945),(1541,7181320242),(1542,26296571794562482562048004),(1543,269902968234730497190674989062),(1544,140202162569366),(1545,57179973738535),(1546,17181958337),(1547,1148544911525994665),(1548,67076383842349),(1549,999917878961578119),(1550,59380607868999),(1551,69826371084375),(1552,572017629976780822),(1553,2576128491667288936085707345477676),(1554,119860794368133),(1555,5645370294073677242450),(1556,9150274193225535225976),(1557,1121524411662123108),(1558,147019596890410258641206522568857549652012),(1559,8486263457566811160592),(1560,6715376035289136283664),(1561,1116976830227726456),(1562,30830043577577798159613956),(1563,262463237744553761983627837444),(1564,1747451633954234372),(1565,1071983720276615337),(1566,6494015113553259995281),(1567,172881056431560996360063363657586268348422),(1568,468422195371696196),(1569,572013781216305199),(1570,1044931881915957381),(1571,8191327264454321799303),(1572,32039965719555534293139522),(1573,247607957346947703477347958790),(1574,2576128491062752248309297376059445),(1575,572024230133956687),(1576,36573990994972750910038069),(1577,69824827506767),(1578,247617931981227830882779701269),(1579,122060220833975),(1580,454896551270432813),(1581,1044962121572753543),(1582,19949194593124084025966596),(1583,1992356458997481521156),(1584,2150158272886700103058918511525892),(1585,69825901404247),(1586,391847256133115929),(1587,7305658333200229924999),(1588,572014334193737776),(1589,118209782267967),(1590,81917643251765),(1591,69825297096763),(1592,117661570228361),(1593,2109625644049131934423140899274756),(1594,1463728156904374316),(1595,382835107062530056),(1596,262473515126851682402793218114),(1597,20272877118753166036968185995280793650),(1598,144296340810912168600721011455683478396978),(1599,391843405828792327),(1600,468418346275217413),(1601,14610298739071461736514),(1602,486445941139456085),(1603,1026889990984433718),(1604,99516071198856),(1605,269902968419197943425664499758),(1606,495453140528324659),(1607,140203706032318),(1608,3959857188),(1609,2150170654704944627616125928456236),(1610,468430991934488644),(1611,7248511027),(1612,423386199232012307),(1613,1315079681447600149),(1614,76774980796219570812993671),(1615,140752388268240),(1616,109408185655376),(1617,1035941177348726927),(1618,391851654649405465),(1619,100616454529047),(1620,140202498195649),(1621,468418346409451527),(1622,262470492369558261266127536146),(1623,12752183459),(1624,35738289086512),(1625,51683154124870),(1626,468429893160902701),(1627,57181517684821),(1628,120958896783493),(1629,262470492037476332793661726766),(1630,26297162090371741957390355),(1631,69825901404208),(1632,7248502869),(1633,990910679573102745),(1634,118761551241366),(1635,391858252256043027),(1636,14647012062339038109705),(1637,247715573369307155),(1638,17614096554156082120614521895129235460),(1639,136128733196740032453177493059399741489173),(1640,247613398103503846055725809668),(1641,454910295635566617),(1642,999920077985456336),(1643,120960709206224),(1644,1002768005627685544232784904196),(1645,14430150864),(1646,21103644603738431038246131261432184836),(1647,6107603012),(1648,6778740821),(1649,69825901322327),(1650,2150098843603384418180325745795078),(1651,212945636025596127444004290564),(1652,382819713698390024),(1653,391859898503290888),(1654,69826370871355),(1655,67077457748045),(1656,1153061707239137463),(1657,7248535643),(1658,15089828501747556081668),(1659,7248240693),(1660,14429962423),(1661,2150158270771006118243477641109550),(1662,12148039780),(1663,14647106646730057334788),(1664,990910679573037189),(1665,106115624304689),(1666,31435576583212616217313287),(1667,35738289143853),(1668,4362584109),(1669,2150158270771006118245676664365100),(1670,65894058146388948185825332),(1671,1315111021287088132),(1672,314473646127099949791817777212),(1673,10773448016138095468564),(1674,12953510041),(1675,67077592121421),(1676,104465886920839),(1677,20272877098946125408415613494952992814),(1678,122105418783589787358388268),(1679,77076142191322873260441654),(1680,2150170653798250262905154383044652),(1681,2555846082063747955132852186046508),(1682,9445602264933125701794),(1683,6678482546591223250968),(1684,14905446625006944878609),(1685,58035080853966462424596544),(1686,208277401829382445367249550940653688029250),(1687,140754602696892),(1688,38085074496034338387886146),(1689,140754602696765),(1690,8043708269822869651508),(1691,981897982156111924),(1692,9445881489759759835298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4400b81bf1a3d 0xc4441c48798036 0x114c2f28d2a8623 0x258e54683110f5e) (w 0x6d40f2859f0a81 0x17e45274bb398aa 0x1a245d985db095a 0x18d431d8c4b05fe)) (q (w 0x1e441538bd10b6e 0xac3d383831412 0x11942f2877b01ca 0xc443dc87af08a6) (w 0x1362188c963151a 0x20e24b1c3d907b6 0x21cc1b443118622 0x1b625d9c841149f))) (q (q (w 0xdba68fc013003a 0x21ca19ac33510e6 0x34ae1b8836b0662 0x280269dc34f0475) (w 0x3ac3894d3d8222 0x38c3b94d3f8ef2 0x350622987110f0e 0xd8431a811f14ed)) (q (w 0x1a326a1c3211462 0x230c38f4d459682 0x350c53e8d449a8f 0x3516541853e9a87) (w 0x18126a4c08f0085 0x35363bc8d4b8606 0x22cc30283571061 0x35462f2879a9a9f)))) (q (q (q (w 0x114c23284071a9d 0x354e2e982bc9a9f 0x2f6246bc8d70e21 0xe246a84d55820a) (w 0x356622984651aaf 0x108c23f8105181a 0xad4232802b1aaa 0x237a6aac83908a6)) (q (w 0x180c17c82c703aa 0x356e3e6883901be 0x11926aec4531a8d 0x357e229847f0792) (w 0x97c33fc67f0475 0xd5c16b8051116e 0x35740718d5f02ae 0x7346ad8c0d08fe))) (q (q (w 0xbe416381bd03aa 0xc4453e8cf30c06 0xac06f82b5020a 0x1f3441c845308ca) (w 0x300a6aacd55095a 0x35760af8d5b80ce 0x35862118c0d08fd 0x114c232802b056a)) (q (w 0xc8416b4d639072 0x2ffc32480510c72 0x1a3c0dc4bff81de 0x176c190851f0a6e) (w 0x2ffc0698a3117f6 0x33cc60c8c0d08fe 0x358c069cbd9095a 0x4141888a7d1ab2))))) (q (q (q (q (w 0x114c232802b056a 0x35545ffc1491072 0x1b343688d429aab 0xac60684d91a9e) (w 0x114c23283db07b2 0x114c1c1846487b3 0x1ff402887b49a87 0xb1c1ab81d505ae)) (q (w 0x1e846af82f902ae 0x24b408d842317b2 0x1e945ff872901c6 0xc446a18d550eee) (w 0x119401580df020a 0xf523dac83908a6 0x108c20f847f029a 0x11940158d6097ff))) (q (q (w 0x172a6a1c83908a6 0x14445b826b078e 0x55c1ab835b05ae 0x2f6425687a11abe) (w 0x14ec2b4879c9a9f 0x1e6c21184290a5e 0xaf40e0852517b2 0x180c3d085d30b9e)) (q (w 0x1de46a683030b0a 0x11941c081050ec2 0x355622983110f6a 0x16dc15e85251895) (w 0x2f441538d4b0606 0x114c232846701ca 0x24b408d8d4e9ab3 0x11943888d4301c6)))) (q (q (q (w 0xc4453e845308ce 0x34c2298d609a87 0x35546ac8d430292 0x119c232802b020a) (w 0xc443da8a7d08a6 0x35346a583d881a7 0x119c08280d3080e 0x114c18887b508ca)) (q (w 0x312c11f835c81a7 0x14dc0f643d9857a 0xbec180868c8f6b 0x351e2f28d469a87) (w 0x29b45ffcbff17b1 0xc26a6c83908a6 0xbe416381cd17e2 0x101c67e87fd0c0a))) (q (q (w 0x351c6a6838f07fe 0x37c26787cd0bca 0x34c22984651072 0x2a3450487fc9a8f) (w 0x351e6a380d30bca 0x353641c80df132d 0x216409f81390db5 0x1f340e98d4d0ffa)) (q (w 0x180c17c85e5058e 0x1f426a6c83901be 0x12b42f28d4d1412 0x114c23280d31a8e) (w 0x107c2148b349a8f 0x1194536838f17b2 0x15a4390438f88a6 0x10a40e0853b0a5e)))))) (q (q (q (q (q (w 0x2f642c282bd0846 0x174c2e78d4b0606 0x29b446b87110e3e 0x114c18884650702) (w 0x2ffc1c787cd1a8e 0x2ffe41c845314da 0x35044b1c6d512c5 0x258a6a0c3a5179e)) (q (w 0x1e146a0847f19ea 0x2ffc2038d4b0e22 0xac53680d3071e 0xc4441c845308ca) (w 0x23ea1c7c7cd1a8e 0x3ac22984650a36 0x20e41c784ad11ae 0x1e1a5ffcd470622))) (q (q (w 0x11e45e78d41939e 0x35363c28453074a 0x6d41b082670a81 0xf542ed828b0b7a) (w 0x46431d82b3116e 0x353423f814b029a 0x235c07180eb17fe 0x1f341c784ad19e6)) (q (w 0x29f453680d30592 0x20e422984650056 0x34121c7cd470622 0x1e8432b8bd90846) (w 0x101e6a58303080e 0xe3c6a38a090f1d 0xe3c0a4840701a6 0x114c41c846514da)))) (q (q (q (w 0x34e06982c90622 0xc462298cad08c9 0x47c1c7c3ad08fd 0x235e14281aa880f) (w 0x1c7a536c34f16c1 0x301a5b0c78501d6 0x47c4e74bff869e 0x300c1488076980f)) (q (w 0x16643104c038d22 0x351e5368a0a9a0b 0x35426a6c08502d1 0x1c7a6a7c1051a62) (w 0x353c4968d310bca 0x129c2298bd90846 0x34c606984bd020a 0x114c08084bd1a59))) (q (q (w 0x34c408280d3094e 0x129c25e8bd89a5b 0x221a6a7c0d31a63 0x40436083130c52) (w 0x221e17e835e8d83 0x1ebc6aac1c11369 0x23626accb6f058e 0x179451d4d5f8bca)) (q (w 0x24940fc876e9477 0x17943b6803b122e 0x40451d834505ba 0x25da01dc72b0f9a) (w 0xdcc6b0cbd90846 0x4e40f789171026 0x4fc65782dd0222 0x12f4253834d10b2))))) (q (q (q (q (w 0xee06984b90076 0xc5c48c834515c1 0x7cc36f4d638e6e 0x27cc1a280db05ba) (w 0x6440c682c704a6 0x245c21542539026 0x34b26b2c34b068a 0x358c129403b8076)) (q (w 0xeac37442538e6e 0x7d423f89171026 0xb74088812903de 0x34b60808d6505be) (w 0xb1c1c482f915ed 0x2fb469681bd19fa 0x2162696c4530202 0x108c6a74d638222))) (q (q (w 0x1df4388897392e6 0xc5419a4d4f8076 0xc363148d39061a 0x34c25e84a71ac1) (w 0x57c6ad8bd8866b 0x129c69cc3350222 0x356e06984bd0efa 0x18cc5ec86431805)) (q (w 0x11419a838b023a 0x3d407f84690e32 0xc343bd8d5b01be 0x1d7c3be84a708a6) (w 0x353c25e81490e5e 0x31219ac03b01a6 0x129c5ec4c03814e 0x29126adc0d31a9f)))) (q (q (q (w 0x28438c8081184a 0x69c0d5817102ea 0xa44088834d0de2 0x108c348847f0512) (w 0x114c186877b1ab6 0x1cbc3af877d099e 0x34c25e83350ef2 0x263c1eb403b8076)) (q (w 0xe945e787c4866b 0x21ee099887a931f 0x8ea6b0c11b1019 0x2c742344d6782e6) (w 0x136420286d51ad3 0x1e426b5c4a717b2 0xc3438a4b07960e 0x32bc1864d6d8e1a))) (q (q (w 0x21645834d6f8676 0x11c422e847f0222 0x12e426785e908a6 0x129c25e8bd90846) (w 0x30940664b0781a6 0x1be45a3809d0102 0x5d405080a70476 0xa24375817302e2)) (q (w 0x1a4414881ab034e 0x106c267870d069a 0x14941238c389ae3 0x174c01686010c5e) (w 0x4545df82bf058a 0x1c4a6b9c0eb0232 0x25dc0888d731ae2 0x2f642118b070606))))))) (q (q (q (q (q (q (w 0x12f43e6803b094e 0x2c1e01d859701a6 0x1ccc3b0830d0f21 0x1cac4ec87629ae3) (w 0x35de5048d709aeb 0x23641d58bcf0f61 0x35dc5834d79874a 0x35ee23186869aef)) (q (w 0x35ec2348cab15d5 0x2f64211841f08fe 0x3e425384531957 0x34c25e8b070292) (w 0x2c1e6bb803b0606 0xf5c1e7804b1ad5 0xc1c61c4d6b8d0e 0xe2c57588750c5e))) (q (q (w 0x107c6b584630712 0x129c164810517b2 0x108c23f811d097a 0x2f442538aeb97b2) (w 0x4144b984bd08a6 0x34c01d8b070592 0x2a4e54989128077 0x8ea3dac7b50bb5)) (q (w 0x1ff21a1c3490686 0x2ec440288430bca 0x108c214847f0222 0x14fe28b853e960f) (w 0x114c3c78b0717e5 0x34c25e8777094e 0x2012583c03b0f4a 0xb6c0f181f50a82)))) (q (q (q (w 0x10a423f88550222 0x34c2298d310846 0xec3bb87a50fae 0x356c6b987249a63) (w 0x34c25e87d708a6 0xec69887b90606 0x1ee41818cab160e 0x129c2298b071a62)) (q (w 0xec06984bd0fae 0x1ff43e88d548e4b 0x4041898b6f058e 0x1e3c5e88aea960f) (w 0x129c22987b9160e 0x1ca406984bd0eee 0xec3eb872512e6 0x129c0808d3895d7))) (q (q (w 0x1c944b98729097a 0x25ce01d80d30fae 0x1e5420f84631ad5 0x25cc3c7830317b2) (w 0x114c25e872515d6 0xec3eb80d3094e 0x34e0b98a4e8077 0x2172392c111102d)) (q (w 0x3b462f485d93f2 0x1c16382846692e7 0x4444fc4a4f88a6 0x2bae3b08763102e) (w 0x11a2583c4390c35 0x1cbc1864c5f995a 0xec40b4cab8ef6 0x35b4088885c9a63))))) (q (q (q (q (w 0x21763e68d311ae2 0x217454a8d270e21 0x1de2693c03b0f9a 0x34e639987910616) (w 0x259622985e512c9 0x34e440b811113f2 0x1c944f94d5595d6 0x18a419d836f0536)) (q (w 0x2bac69c877b0e5e 0x27e408082528e4b 0x355425c88170222 0x94e5758d390e4a) (w 0x13b41a08a6d1a49 0x1d7c40b86290222 0x33f2392c72b0ec6 0x114c232830b0712))) (q (q (w 0x12e436049f992ca 0x1f40b886de8d83 0x30340af82570042 0x114c6af846901be) (w 0x1cdc25c814901f2 0x95a575c4ed0222 0x2bac6984d2582e2 0x94c39289f90d82)) (q (w 0x1c94655803b1a4e 0x265c6a842538076 0x44441c80df10b2 0x1d52360c03b102e) (w 0x172c0da858d0516 0x10742128b350b8e 0x33d431d88b507ce 0x11ec027837701d2)))) (q (q (q (w 0x317c40b811508a6 0xddc40b8713022a 0x44442c845308f6 0x42437c4725902e) (w 0x12ec392475581f6 0x94c01d86c1097a 0x215c0fa87c484a7 0x1de440b811108f6)) (q (w 0x1f3401d845304a6 0x12c62f784b084a7 0x1432360cb9d08d1 0x317401184a317ca) (w 0x117425c84ed08c6 0x293c25e84bb0d82 0xb2408285e908e2 0x2a5440b811f023a))) (q (q (w 0xec229825308f6 0x114c0a4870484a7 0x57c2258c308e0b 0x27ca392cd2d07ae) (w 0x8c39287611476 0x3e406f846318ba 0x227c25c804f0292 0x40451d47258222)) (q (w 0x22d644f876113e6 0x245c2d785690a91 0x23f41d58b6f0f3a 0x22d444f83a51a5a) (w 0x114c39284690202 0x1bba392c4b90222 0x8436c80790896 0x320c31a8cad07ae)))))) (q (q (q (q (q (w 0x57c6ae817100ce 0x1cac08084ed04ae 0x12ec25c814901f2 0x2142f286fe80f3) (w 0x317401489b513ae 0x13c0a480f908c6 0x1b04088815f00ce 0x13c0a480f908a6)) (q (w 0x1c9408e84bb097a 0x1b0606f86c0916b 0x3e42298079116a 0x12f402781110292) (w 0x11ec392811d0976 0x1e6382881708a6 0x1d7c3bc8bb10f89 0x1f40b887188e4b))) (q (q (w 0x1cbc0af82570106 0x1940508334916b 0x8c38c807d03ee 0x320c43386350042) (w 0x1f140b883a7195a 0xe940a480f904ae 0x1cbc3af84bb0972 0x1c9408e86c109da)) (q (w 0x1c1425e84bb00f2 0x205c088847b009e 0x94c0a480f908a6 0xc0c6b940798076) (w 0x176c2918c7c84a7 0x11a423d85fb0976 0xcd643a82bf08ce 0xafc23482ab1959)))) (q (q (q (w 0x3162360c7a108a6 0x21cc1b647058602 0x69c536896f02e6 0x18a4088834109da) (w 0x2a543868715102e 0x1c963e6803b10ba 0xc0c3d085970621 0x94c4b986c08623)) (q (w 0x11ec02785970606 0x1e4392881708a6 0x163460e42538076 0x118c6418a930396) (w 0xa9c1818311057a 0x3b4317866f0c6a 0x165c229847b009e 0x1c9440b8253023a))) (q (q (w 0xa9c4aa803b00f2 0x94e03c872504a6 0x2f3c3d8874d13b1 0x18d464188c3190e) (w 0xe941d583a7075a 0x11ec0a480f908a6 0xec2298d711aea 0x94c03c80ed01ca)) (q (w 0x31542f785da8623 0x320c23288c3195a 0x18d423d83a70e4b 0x114c18882a717a2) (w 0x3940a480f90076 0xc46129807901da 0x114c2348d7908f5 0xec6b88d751ade))))) (q (q (q (q (w 0xa9c19a485d8622 0x1e401d845310ba 0xc44129814901f2 0xcd664184648623) (w 0x18d422983a7195a 0x1e8436080e501da 0x13c0a480f90606 0x217600c8d1e8d83)) (q (w 0xc4440b86c108f5 0xec229807904a6 0x94e198823a80f3 0xb7a188c3ab1009) (w 0x1e9440b811110aa 0x1e401d8729152a 0x1f42198c0790f72 0x112c1eb88678bca))) (q (q (w 0x2e340af870900ce 0x1e3c40b81110202 0x1e43bb83310076 0x161c62889128663) (w 0x20145e787fd0fa2 0x1ddc22983a50756 0x1f4622987a508f6 0x1f5c07686350e49)) (q (w 0xe9c08e8bd1054e 0x205c22987d108f6 0x1c9603c803b0662 0x119c47ec4bb1959) (w 0x47423d872508d2 0x205c3eb84530fa2 0xcc603c803b0662 0x1ddc0888bb10621)))) (q (q (q (w 0x114c23d8a950f4a 0xc4603c803b102e 0x1ca2392c59f0b95 0x1ff2188c0790622) (w 0x2e3438485e50e16 0xcc401d88170222 0x37c03c87770622 0x114c43384688fa3)) (q (w 0xd823e8c7d100f2 0xc42433c3210516 0x205c229847b0d82 0x1f443c7803b0662) (w 0x99c0f6403b80f2 0xc465fd8a3100f3 0x119425c85e51595 0x11fc4e78311195a))) (q (q (w 0x34543b0840709a2 0x285434184530f9a 0xf4a198c7650076 0x18fc03386c18716) (w 0x44423c80d102be 0x37c3b28a150662 0xec68a8761080e 0x31e2198c4530f9a)) (q (w 0xb2c25d85db0fc6 0x44416f87611482 0x184c40b847b0636 0x37c2f683311166) (w 0xb2e01d84530eca 0x18fc08e89cf0621 0x34543408761080e 0x1d9426886b907ce)))))))) (q (q (q (q (q (q (q (w 0x1d8408e88fc8663 0x205c23d81111122 0x119c202838b0662 0x1d7c62982cb08d2) (w 0x114c3b287cd0ec6 0x47465642cb8076 0xbe423189d48663 0x1c7c2c389b111e2)) (q (w 0xb723e8c0df0bca 0xddc46647e383ea 0x38c45984d309a2 0xec2f687d101d2) (w 0x23f667a8a14919b 0x3a4466847f16ca 0xec2f684530fa2 0x23c423189b48fa3))) (q (q (w 0x2dbc163871f0382 0x23362f6831301be 0x34a4b9c0d30319 0x21cc31849978dda) (w 0x7344cb831302e6 0xc4c163818d037a 0x114c23384b90596 0x6a402c81a693ab)) (q (w 0x1ccc4cb86ed00b3 0xef46388210932f 0x27ce2cc81f70aa2 0xc6c55d86110f3a) (w 0x265c0e6829b06d2 0x17b426784710dce 0x1f8c37449978626 0x18c436d828918d2)))) (q (q (q (w 0x265c2f2887d0672 0xb2c18980fb0212 0x265e3e889d50076 0x7344eac1731765) (w 0x27e61898bb5058e 0x1664ea884100b1 0x2aec30889f30e41 0x8f40e6829b14ea)) (q (w 0x27e407d86f900b2 0x358438683131026 0x133c1658471132e 0x17b445984d309a2) (w 0x119c25c846906ea 0x265e01d84530fa2 0x8ec36f813f13c9 0x6340e6817302e2))) (q (q (w 0x27ce39b82c71026 0x308c3d882b10ee5 0x97c4e08a370b22 0x27cc17c89190c02) (w 0x114c2f287af0726 0xac625c83750bda 0x1dce0f9813f05c1 0xac407d81090dbe)) (q (w 0x265c38a8d610f22 0x11a42338375142a 0x22cc16584530fa2 0x632158c03b0bda) (w 0xe3c31f47d193aa 0x114c07180e911fa 0xec388877d142a 0x15a43c3438f8562))))) (q (q (q (q (w 0x161c62287850756 0x44409c847f0e32 0x180414a81ef1406 0x1cbc2f682f912de) (w 0x35c38c499790fa 0x27540c781a70072 0x265c1b489730536 0x12e43bc887d0672)) (q (w 0x1c441c784671ac2 0x114c158872f0ef6 0xac601d84cf0596 0xda420a82a1013d) (w 0x275442087d10312 0x6f40e681d3071f 0x1ed24cbc313058e 0xb4c16a860b0652))) (q (q (w 0x1a9464189848f6b 0x34446680e90c6a 0x109440b804f06ee 0xec23d85ed0c1e) (w 0x2a5446649c188a6 0xb2c158803b1382 0x176c29981b4919b 0x31bc3f782eb146e)) (q (w 0x1aa2175c5ed0c1e 0x11ec307842506ea 0x1ae4175833108a6 0x11ec3078375084a) (w 0x205c25e84bb08d2 0x114c2f688151072 0xac446683318076 0x205c18d8bf48a67)))) (q (q (q (w 0x2a543c886a9902a 0xac401d85330e2a 0x1a9449889848a67 0x33d4459863508f6) (w 0x114c2f688170232 0x38c0748a950efa 0xac429983310e22 0x6d453242b18076)) (q (w 0xabc63d847e8a67 0xe2c1c4863f023a 0xb2c08089968d4b 0x23644fd48cd8562) (w 0x2ec43d881010bca 0x24c60a48791025e 0x26165b788d91ab1 0x19c6118c270a65))) (q (q (w 0x18b460085870b1a 0x134435c84cf0c0e 0x14ce0a480f909a6 0x349225ac07d0969) (w 0x357c2994997824e 0x180448c84b904be 0x114c4c282f9114e 0x24c42f688b30bd2)) (q (w 0xb2c46681010076 0x7d416645338562 0x2f141b4815f03de 0x1f42166c339025e) (w 0x31e446184b912ae 0x8431f82af0bb6 0x444093847f0e32 0x12d4397814901f2)))))) (q (q (q (q (q (w 0x114c1668779080e 0x119425c88b49233 0x1c6406786350716 0x101c48c815f0106) (w 0x3e422982cd0ef2 0x31ea166c4b50292 0xeb431f82af0b0e 0x1c6423f87790042)) (q (w 0x22d44cb8111025e 0xbe445386010972 0x285445986bd059a 0x52407c84530bda) (w 0x1cbc26984d1099e 0xac416584b50ef6 0x2102166c5330076 0x24661b583710536))) (q (q (w 0x11443e86a50ef1 0x11a407f80f50e32 0xb3406f8a151166 0x1344299877b0bda) (w 0x3e4165803b08a6 0x94a166c2b10292 0x112c37a4253866e 0x57c033808507ae)) (q (w 0x205c4b2811108c6 0xb2c15882cd0662 0x357c2344337919a 0x233419b80df08a6) (w 0x20a4107854c866f 0x217c18d859906d2 0x118c4eb420f902a 0xb3401d8331114e)))) (q (q (q (w 0x1f14378820f05f2 0x11ec0338085074a 0x114c40b811102be 0xb2c15882cd0ef6) (w 0xcc2107c3370076 0x83e166820f01be 0x1b6418880210c7d 0x4b409781270ec2)) (q (w 0x1db2158c6830eca 0xb1c0e085e5136e 0x279445087608597 0x273c1d681ed0562) (w 0xac612f868308fe 0xf54222862d0a21 0x44423c815f00ce 0x229c25c89170562))) (q (q (w 0x114c50a82cb05f2 0x1d941a986070bd2 0x1f3401d84cf0e56 0x2852158c7cd0202) (w 0x9ac02881ed0d06 0x11fc61082d70a72 0x8c1e942cb88a6 0x3182166c38b08d2)) (q (w 0xac410743318716 0x1d8443288148563 0x11a42248c80866f 0x19ec34d86330722) (w 0x109429c826b03da 0x47430a892b0be6 0x11ec027832310da 0xe4601d881708a6))))) (q (q (q (q (w 0xac440b8111066e 0xac601d820f0eca 0x76448b834315c1 0x3a431f43379026) (w 0xeb4404853381c6 0x11fc1bb8a150e26 0x1be2352c03b08a6 0x14cc404c70d066e)) (q (w 0xf2467588089053 0xeb44148469195a 0xddc50a84d10562 0x4e401d845308fe) (w 0x2b9a404c6a5027e 0x145c29585270052 0x2cea295c71f0e42 0xeb439087f50a66))) (q (q (w 0x1a942f28bb1139e 0xddc50a82b11012 0x1a9601d845308fe 0x14cc404c33108d1) (w 0x134c2688453142a 0x46408a81050076 0x14aa414c6a50e26 0x1c7c50a83890cee)) (q (w 0x23f2295c03b01f2 0x14ac0a680e916ee 0x4445d885e50076 0x14ae15888290d4a) (w 0x1c7c39086bf0a7d 0xb1c0b9886a8a7f 0x33f44f78917031a 0x14fc47e83930d7f)))) (q (q (q (w 0x12e41ba8a150d06 0x114c295883908d2 0x179423c803b099e 0x20a435281111762) (w 0xdd419843938562 0xc8c28c82ca8a57 0x26d438f42cb8076 0x46c01580290bca)) (q (w 0xc8c5188a150c7e 0xe4c28c82cb023e 0x114c404803b041e 0x28c428c84d309a2) (w 0xb2c08f803b0646 0xf3a1c9c393041e 0x1dcc3aa45198802 0x464198453f8e26))) (q (q (w 0x134429f880d022a 0x37c234837509a6 0xcc229fc03b08a6 0xc8c1658a31023e) (w 0x37c23483750a7e 0xac410784530726 0xe4e01d84d309a2 0xfe429fc5a30c21)) (q (w 0x1ae42318c191a36 0x1802352c5ed1166 0x2d3c17c851b11be 0x265c37380211026) (w 0x5242678733096a 0x1d3419b86e88eab 0xb7448185508ee7 0x1dce067877303ea))))))) (q (q (q (q (q (q (w 0x2fbc3a689970dd1 0x2fb43b980ef0042 0xe944e783ad0eaa 0x5242f684cf08fe) (w 0x4077475589a2 0x12e43aa80d10242 0xac422986a508ca 0x17b445984d309a2)) (q (w 0x3e450a865b0c9e 0xec10783930292 0x355c09786be81df 0x6c4cb464f8712) (w 0x11a425c864e8cb7 0x133c22980ef1072 0xf4a077c3930562 0x193e1d6847f008e))) (q (q (w 0x1a960fb85690429 0x3be1c9810101dd 0xcc41668c0d08d1 0xec1918a3108a6) (w 0xb2c23c811f041e 0x52407c80ef0597 0x83c26884d30726 0x320c45b40ef8076)) (q (w 0x205409083250caa 0x13c1bb8a8b0bda 0xec40b845308f6 0x314c40b80d10243) (w 0x3bc0a4803b08a6 0x12ec63d4393841e 0x1afe1bb84530bda 0x12d404185e50db5)))) (q (q (q (w 0x44432980cf02be 0xe2402783770292 0x11ec1c984690716 0xac4077881708a6) (w 0x3a467a43938202 0x22cc09084bb07ce 0x119423d83770bda 0x205c229846901a2)) (q (w 0x2ec439040d18076 0x314c06841218e26 0x1cd2068c03b08a6 0x32b467a82b30372) (w 0x34408a838b0712 0x2a2c15883ab0242 0x11ec02783770222 0x83c077881708a6))) (q (q (w 0xddc1c883930076 0x83c22980ef08f6 0x1d7c09788b481df 0x14cc50a41218ef2) (w 0x1df432781210e22 0x11a406f80ef099e 0x114c01d84650972 0x33c656897c8243)) (q (w 0x1bc403380830e32 0x37c5c6815f17da 0x1de409784d10efa 0x484077875f0076) (w 0x74435287ce819f 0x21ec18d83430c22 0x3fc07a871900fa 0x4bc39785ed116a))))) (q (q (q (q (w 0x266461d42b18972 0xac441c42b3979e 0x1de43af88fb019e 0x484077803b099e) (w 0x263c67a847e819f 0xe2c1c188fb07ce 0x33c388877d08a6 0x1de426884d30242)) (q (w 0x33e077803b0ebe 0x23ea068c20f01a2 0x33c23d80d1131e 0x3bc3af84530ef2) (w 0x134426982ca819f 0x3bc3be80cf0722 0x195a067c03b041e 0x193c23480eb097a))) (q (q (w 0xec26880cf08a6 0xaf2068c45308ca 0x16fc1ae40ef848e 0x121c1fc81218c22) (w 0x83e2f683030c02 0xc0c1628d0f0c01 0xd0c47c823a8563 0x25bc06981a68597)) (q (w 0x34e4b780d286ef 0xce450181a7037e 0xc6c43d439193de 0x3d43d886df1576) (w 0x2b044b08c3b1156 0x18b46bc8511088a 0x17b415883911322 0xec30385e908a6)))) (q (q (q (w 0x27bc23184b9019e 0x19dc1c4838b025e 0x134c268840507ce 0x133c06883750076) (w 0xe4e18d83c28723 0x79a1e1ca6b06b9 0xacc61741e78a3e 0x2e042258a830dfe)) (q (w 0x32b4033847f07aa 0x3945de8b1d171a 0x181c229883901be 0x5241ba80cf0076) (w 0xe0c1c5812f13de 0x133c1c183e70712 0x134c068839106ea 0x1afa1c8c03b09a2))) (q (q (w 0xe241ba8cad0556 0x265c04186e687f3 0x147e39984b502be 0x17242a082611845) (w 0x18240da82ff0bfa 0xcc415585db0586 0x3fc07a86e7008a 0x44424381cb0a3e)) (q (w 0xe2c1c483f908fe 0x17b445986b9099e 0x285433b84d109a6 0x114c067803b06ea) (w 0x34423184b90722 0xbfc0f385da836b 0x20e44688bcb0572 0x22cc0da81e7914e)))))) (q (q (q (q (q (w 0x134406784530bda 0xec068837509a6 0xce44f78376836b 0x44447e870d0e2a) (w 0xe241fc82b108fe 0x22cc26884cf0716 0x285433b84530bda 0x344a158c46306ea)) (q (w 0x168c2e442b98606 0x3440da82b08587 0x13440f3803b019e 0x22cc068837509a6) (w 0x114c067803b0bda 0xdde53582c28563 0xc1c17f85fd0d1a 0x1ae42f6880d1ae6))) (q (q (w 0x1c4c69f821f080a 0xad422981b50562 0xec26984d1019e 0x8ea0dac0d106ea) (w 0x5cc0b886d91622 0xb6c0d581a700b6 0x1d8c4f7833912de 0x1cac25c84630572)) (q (w 0x19dc0f38761025e 0x114c2f688b3142a 0x134c26884cf019e 0xec3e680d106ea) (w 0x18d464140d1836a 0x11a423280e501da 0xbac15c832a836b 0x1a6c35c86730d46)))) (q (q (q (w 0x22cc23184bb1906 0x10940da826f0bda 0x165c23d804f10be 0x3b461b41e788a6) (w 0x119c5e58c6f01ca 0x13c13781e7114e 0x165c40b847b10be 0xec22985ed102a)) (q (w 0x27d2068c0d1019e 0x1a8c19541e78d1e 0x784109421f8d0a 0x12ec1fc42b1988a) (w 0x314c2f688b3036a 0x72a15cc03b08a6 0xc6c68142eb848a 0x6e46288c588657))) (q (q (w 0xc9c34286c30bb6 0x19ec34182670c16 0xeac3da82d505a6 0x414153845308f2) (w 0xf9a0dcc4d30592 0x47431f83310a32 0x2f440dc847f059a 0x344164810508a6)) (q (w 0xec26984d1019e 0x2f4415c88488373 0xb2408280cf08a6 0xcc20dcc1b901a2) (w 0x119401d84d109a6 0x394164810517a2 0x34422981b908ce 0x30fc42442b9819e))))) (q (q (q (q (w 0x6e423284670572 0x4142298bd1054e 0x344067803b0592 0x7d429e87fe8077) (w 0x33e2be857b03c6 0x1ffc5e78c850fed 0x15f42bd8579118e 0x1fda068c03b0ee2)) (q (w 0xec1c481b98bca 0xae454e81b88573 0xb820dcc03b0f12 0x1e7c06780d11436) (w 0x114c2bf85db054e 0xec3b881b90afa 0x34614a896e8077 0x1f520dccd2b134a))) (q (q (w 0x57c25080831116 0xae65f6812f02c6 0x1d62166c12f02c5 0xe4639783758bc2) (w 0xfe609f81390fa9 0x734212c34305bd 0xfe44f78917058e 0x2a9228fc3370bc2)) (q (w 0x2640c581890972 0x1c6416e8343032a 0x3502304c13f0272 0x114c088860903ea) (w 0xf4a304c03b0722 0x350408c814d0662 0x134c26884530756 0x2ec43c380e30efa)))) (q (q (q (w 0x147c15c87110c12 0xec06f8391099e 0x15ac5ea854e8573 0x1e3c3128a708c13) (w 0x193e1c8851f0f1a 0x1f5411d80db05ed 0x245c1638813039a 0xb7c16e81ef03e6)) (q (w 0x153a17bc80f1aca 0x194e2b58609132a 0x193a32bc56b1a81 0x105c021464f8076) (w 0x133c32746778a5e 0x2ee215cc0df0572 0x132c4f282df122e 0xfe427584e10e7e))) (q (q (w 0xcde1c883370a3e 0xbda15cc2b90d51 0xbde06f803b0bc2 0x1e3c06f84ed0c9d) (w 0xec1c882b905ee 0xbde31581b88573 0x9bc1c8c24914b9 0xcde01d83368a3f)) (q (w 0x1f540f983f905c1 0xec19b80fb0212 0xa140d443378bc2 0x1a8e63882168c9f) (w 0xec3c685dd1351 0x1c1a15cc3370572 0x1a9614b83378e16 0x7c4354c9cf1005))))))))) (q (q (q (q (q (q (q (q (w 0x20c48b86a50422 0x4b43ea81d31026 0x1a960888759024e 0x2a3235fc0750e0d) (w 0x133c316850f0972 0x117435284a310de 0xd4c303845308e2 0x1cce01d87a30076)) (q (w 0x1cd6093812d0fa9 0xe3a3aaca39058d 0xe3e18988130856 0xec3ac84531472) (w 0x1ccc215c7b70712 0xcda399c03b0572 0x181219bc101171a 0x161c28787738972))) (q (q (w 0xd4c30382f90c5a 0x114c50f87548f6b 0xb4c2eb87b50712 0x128c08d886f099e) (w 0x11c422e83370e4e 0xec3d1803b0646 0xec21587330572 0x1134227873e8857)) (q (w 0x6a428681750e67 0x18141a780a70972 0x161c3ac82f9122e 0x7043aa47b589da) (w 0x1c2c38387b5136e 0x117435284a30eab 0xe24407847108a6 0x203c18587b70076)))) (q (q (q (w 0x1a9601d87590856 0x1d6418583370f6d 0x114c3aa43378076 0x117423884a30712) (w 0x203c18587b7066e 0x10ac352803b0eb2 0x10ae07d888a866f 0x1fea352ca011005)) (q (w 0x24723aac03b0bca 0x20c3ea47b58702 0xf3a3e6c4b502be 0xcdc3aa48298806) (w 0x1d5603d8a48866f 0x20e60f18a0d1005 0x2c62424c1270dcd 0x178419b486580fa))) (q (q (w 0x21ae17c89b0866f 0x1b6a33fc9170cfd 0x12d40b188ab824e 0x40448b82c6916b) (w 0x23360f18214916f 0x55247ec59b118d 0xa3c611490380ce 0x1d5614e87549257)) (q (w 0x322a498c1710351 0x49c38c49578b16 0x2d445c584b512c3 0x1e342298a390942) (w 0xcdc38888fb0076 0x228608d88a092cb 0xa6c439884111d5 0x22843bd862b11d7))))) (q (q (q (q (w 0x1cbc10a821903c6 0x85c13c8c9c930b 0x133c304854f0a96 0xd4c450886f03c6) (w 0x26a63bc878f08e2 0x9464ff825106e1 0x92c304800d03c1 0x1dec31582510406)) (q (w 0x261450087871352 0x1e3c08d872f08e2 0x164461142038ef2 0x2a340f28527097a) (w 0x2744304424b8f0e 0xb4c2eb82ad0496 0xc8c450886f03c6 0x46c32b810508e2))) (q (q (w 0xec3c682b90ef2 0x814474424b88a6 0x18ac6a089d10c12 0x1e3c101824b0ef6) (w 0x46c32b872f08e2 0x23ec15c877912ca 0xcdc01d878d0f0a 0x704466420388a6)) (q (w 0x8640e089b6840b 0x195c2c385c90512 0x1e3415c87790236 0x166419b84530076) (w 0x195c500878715d2 0xae43bc89650236 0x1e3410184530f0a 0x72125c03b066e)))) (q (q (q (w 0x2ab4128c4c30996 0x171c04084450e32 0x1e34312870b0de2 0x22862c3803b066e) (w 0x16644508c150ef5 0x350457489d109d2 0x195c10186250496 0xae43bc89650236)) (q (w 0x114c01d878d0f0a 0xcdc3c685dd066e 0x16e42a442038076 0x10842e4424b83e2) (w 0x6b441742b98b9a 0x130c1288d34866f 0xf9a32bc4cb09d3 0x20be25d84bd1ad2))) (q (q (w 0x20bc450c4d310dd 0x20be1c48453023e 0x244a1e1c3250785 0xc0c466c5870712) (w 0x22e24c2c20312cb 0x26de18189a9921a 0x270601d89850ff5 0x26c2161c28b0585)) (q (w 0x1b40aa49d18606 0x27965db820293ab 0x1b6a2a6c5990a99 0x4bc07a816700fa) (w 0x22d62508b51116a 0x1fd4329c1f50ca5 0x114c4f9c471139e 0x27e65d282de93eb)))))) (q (q (q (q (q (w 0x27d40888bb10fea 0x22aa4fac6250ffa 0x2e2c25a84a116a2 0xafc25ac0df16c2) (w 0xad44fa879b054e 0x27044c282030606 0x134c1988bbe9383 0xd4c303862c93eb)) (q (w 0x27fe2d688da93f7 0x1a945e78c3b00c2 0x188a506c4710222 0x1a9250ac1ab050a) (w 0x186416d46a59ac6 0x283435281f51876 0x28363488bd88d4b 0x27044fd86a5101d))) (q (q (w 0x14044cb46a58076 0x1d640b187cd0a0a 0x15a445d82148f9b 0xa9c01d8a011006) (w 0x1cd404181d70406 0xec15f80eb0e4e 0x44410182a70606 0x3ac3e68726932f)) (q (w 0x265c15f89fb81be 0xec1018303054e 0x136431a86cc932f 0x11fc40b8407074e) (w 0x11fc40b8ccf08a6 0x47c08e83d88d9b 0xa9c181832316d6 0x39407686cc902f)))) (q (q (q (w 0xc0c1538453057e 0x80c28d87d3102e 0x111c62046cd8076 0x80c58e846307ce) (w 0xc0c25e84bb057e 0x1e8a50dc203054e 0x2704352803b132e 0x265e0fa86088d4b)) (q (w 0x260244cc02d1131 0x12ec2f6830313ea 0x47c1ec49f5921e 0x34fc1538323143f) (w 0x41418182b501ca 0x28e61818794946f 0x1a9635285dd1381 0x180a424c12d1091))) (q (q (w 0xc0c669482f905e 0x26564ca837e9383 0x86410a82730401 0x21f461487cc8403) (w 0xec3db812f045e 0x28ee07a86de90fb 0x59c16689bb00fa 0x4bc31584a11483)) (q (w 0x6540c6487d90fa 0x75c108419592e6 0x25bc46681f10ff6 0x200c0ca82f906ce) (w 0x3fc5a885051402 0x1cd404181110eb2 0x47440449738076 0x260450084d309a2))))) (q (q (q (q (w 0x162404c5ed08a6 0x1fea02cc29b06ce 0x1645d585691676 0x1404404880303ee) (w 0x1f54022807d02ce 0x8bc4fd87cd01ea 0x1e8c314880f12e6 0x80c22987590f6e)) (q (w 0x21f40a480f90076 0x49c5a886de80b3 0x1f3631584a1025a 0x233425c82f90329) (w 0x1620cac4531186 0x58a3e6c6a50f9a 0x59c041807d1476 0x6d2404c62b0942))) (q (q (w 0x134408e811f0662 0x114c4c08a0109a6 0x6d62f6814901f2 0x1a9402c87cd1011) (w 0xcc62b48b6c80b3 0x200a3e6c2890b95 0xce401d85810fc6 0xec314880f0222)) (q (w 0xb5410289069013 0x81615387fb0ad2 0x35c0a3800d021d 0x654481820490fb) (w 0x1e8c500880310fa 0x1d6408882b51012 0x1174238872701d6 0xec3db803b0406)))) (q (q (q (w 0x26420cac0590d4a 0x81607584530a36 0x202610285dd0f5d 0x18ac35282030e2a) (w 0x12f425d865890fb 0x16443e819492e7 0xca418381e6832b 0x268c6328823064e)) (q (w 0xa9c2f684531402 0x2fac0d341e78406 0x223c0fa80d31006 0x17b43ac83391406) (w 0x46c0f340d38076 0x18a440780d30f46 0x148c23440d38076 0x72c016846883cf))) (q (q (w 0x1c9a291c6390cde 0x34e01d87b701a6 0x80c352862b1011 0x1a94069862b0e2a) (w 0x297a02cc059032a 0xb72069c2d504ce 0x20b4401419586ca 0xc6c1a482b30d4b)) (q (w 0x57c07a87d510f6 0x200a404c22f0c0e 0x1c1c1488bb113ce 0x2edc3fd8809010a) (w 0x80c01d85ed025e 0xc0c41788169013 0x20243d18b6b0bda 0x202601d82030fa6))))))) (q (q (q (q (q (q (w 0x1c9c4048a09101d 0x23e2404c03b0f6e 0x286c5cb4817868e 0x1fec366811d023e) (w 0x1f4c1538303130a 0x20243d1803b0406 0x2be2366c03b0f6e 0x6b44a7480989da)) (q (w 0x113c43dc707105f 0x143c35384e10e7e 0x52443ec4a30a2a 0x7d45f182b291f3) (w 0x243c25c88f8929f 0xc0c02c847108ba 0x80c01d87b70d9a 0x23ac3ac88e88d9b))) (q (q (w 0xec02c86cd0eb2 0x23ae09f89968d9b 0x22d64c288b50e3d 0x1c54250812f1481) (w 0x15ac2f548b5916a 0x1b342ee88b491f3 0x1e6c5cf8c2a916b 0x17ac2b689850ffa)) (q (w 0x261636680590942 0x1c4c5b589e5146d 0x1c4c51c82030e52 0x12d24c2c203130a) (w 0x12d610182b512ca 0x177425a880912a5 0xc0c36680590942 0x177438f44b58406)))) (q (q (q (w 0x80c36689651013 0x294a25ac985096a 0x15b442d87b111b2 0x1c5425085eb0ad6) (w 0x16401d88b5096a 0x27d43fa44b58d9a 0x44408a81191762 0x22c43e187fd13e6)) (q (w 0x263410180eb08a6 0x12d402c86cd0bba 0x1b3422985dd1322 0x45610184b501d6) (w 0x1e6a42dc9a30405 0xc0c36688230bba 0x81445ac85b0406 0x8161018115096a))) (q (q (w 0x319416a82670a45 0x208c17f8307120e 0x1e44153811b040a 0x3ac2298115116a) (w 0x23a208ac203096a 0x1d34068c91901a2 0x2e4c38680d0840b 0x16465b82050ad6)) (q (w 0x782102c6cd022a 0xc1c52f41e1988a 0x80c4d18204896b 0xbde3a582f6840b) (w 0x6d438f45238bba 0x80c2b68c2b0f36 0x17745c9871e836b 0x81429181b5116b))))) (q (q (q (q (w 0x1ff20dac6cd022a 0x6d445a856d182a 0x814366811500b2 0x208c4ee82d2836b) (w 0xbdc3cd82a70236 0x1b3408a80590bba 0x16610181b5040a 0x153208ac1e9186d)) (q (w 0x44416941b5874a 0xc040e54205854e 0x8ea17bc2bf0582 0x3472291c29d052e) (w 0x4b436f454d863a 0x128428946cd824e 0x261614889e6916b 0x69a4cbc35b0b99))) (q (q (w 0x10bc28849dd9082 0x175c29d49e5886e 0x27d62298b5893e7 0x1fea4fdc0ab0475) (w 0x17c2a74a1b8ac6 0x224c4398216946f 0x28ee2b3803a9127 0x2f9a520c55f0075)) (q (w 0xbac411427984f2 0xce465742eb920e 0x293e2ad87f49493 0x7d413c85b10d45) (w 0x9e63b382b31876 0x34ea0dac1e30369 0x4bc0b046a3868e 0x31c13b82a294a7)))) (q (q (q (w 0x7e45f14277819a 0xa8e1e3846883f3 0x251a241c59d0905 0x235e1a6812f11ae) (w 0x1242345c1030d15 0x4bc4244a5f89de 0x29c62b18bf89093 0x2872545c6291829)) (q (w 0x156c4f54a1d86f2 0x2a361578cbc93d7 0x120a4abc57912ad 0x79413144838af6) (w 0x16002831084c7 0x2d12188c327153d 0x116c5464a938ab2 0x196e07a865a951b))) (q (q (w 0x16254ac579181d 0x6b45c34a9d8ac6 0xd0c4f182ca953f 0x16ae37185aa93c7) (w 0x1442552c175034d 0x158c1014acb889a 0x1c8c54e4ae18f12 0x1dfc00e8d0c95cf)) (q (w 0x15ec308477f89be 0xa2c3474aeb8afe 0xd5c4864af9851e 0x2c461918760921b) (w 0x2c663fe85571009 0x1b8258ec55f0f0d 0x15945274b35827e 0x2d162b2874a949f)))))) (q (q (q (q (q (w 0xd160fa834505b9 0x312a5a7c2830565 0x25825b2c21b05f6 0x1acc2a64961825a) (w 0x2e0615582c096db 0x1c625c6c11908f9 0x11342864b978272 0x2eae0df82e0973b)) (q (w 0x2ece047810b0321 0x5d40c98c25018d 0x2ed605481aa8327 0x8a41974bb989d6) (w 0x2ef613a823a865f 0x1d9a5e5c75513c5 0x2d3c61d4bd586fe 0x64e0478192969f))) (q (q (w 0x714540838d1105 0x116453886bc9107 0xe82540c47d0f92 0x19740b74be38816) (w 0x319a257c47d095e 0xaa415f465d80f6 0x2a34257867a97cb 0xb9461a81ed08b6)) (q (w 0x1e54133806d00e6 0xa9c63282d51696 0x12be08d82c9020a 0x218a546c45b1869) (w 0x3f438c41b5836a 0x253607e894c90c7 0x2a325f3c44d056d 0x2eec004847d0652)))) (q (q (q (w 0x2a3608d82c9020a 0x10c41438d670351 0x14424044338866 0x2fe62ef871a97df) (w 0x171a600c3a507a5 0x741be4c0d8ace 0xe741cb83fb0032 0x2ddc0a68b72872f)) (q (w 0x303e356839496ef 0x46c0048bef1519 0x2fbe0bb801c951b 0x6bc035c44b00d5) (w 0x134422c847c982b 0x18bc32480f09833 0x116c64c4c2781f2 0x30ae21e850c9853))) (q (q (w 0x1bba529c03714a5 0x4a45d84c2f8522 0x30fe05080c69863 0xf9a620cd0512f5) (w 0x22ec2a74c4588b2 0xcfe19f8b7498a3 0x1a9a629cc3505a9 0x16cc19f4c55893e)) (q (w 0x25ec18d8d04867f 0x1dba62cc11b194a 0x133c2404c5d8aba 0x1a3262cc11b18b2) (w 0x4bc5014c5f864e 0x31a62e8881098c3 0x7ec16e4c719302 0x31e6137832e83f7))))) (q (q (q (q (w 0xd8c1af828f0a99 0x16741d8884298f7 0x1ce605087389087 0x1ab263ec6350cd1) (w 0x78c49e46ad8c5e 0x2a061d38a80927b 0x6f40df8c3d003d 0x30f600d8011002e)) (q (w 0xe5208ec11d05b1 0xb661ea83cf004e 0x101e20380491281 0x6424a0c45b198d) (w 0x2504319408b8116 0x31424a0c0770c86 0x2502628c3a508f2 0xfbc1e783d5004e))) (q (q (w 0x2cd24a0c0f90756 0x9c2964b358272 0x15943d74027804a 0x32162ad87209903) (w 0x1ad2643c55f1009 0x175c1fa4c8b99ea 0x32ae3e28c589933 0x27aa51eca3d139d)) (q (w 0x1cc5544cad847e 0x4641da84809553 0xeac58a8c72997b 0x25ec167854098e7) (w 0x4440f18a02998f 0x171a501c97b0a82 0x1cc1ea4ccf975e 0x2d92675c6330892)))) (q (q (q (w 0x1cc1e94b658552 0x2f6467586ca99eb 0x11642bd842909b2 0x24b4082897b0902) (w 0xeac164811b07de 0xa841b44ceb962a 0x15244a5854a99fb 0x2a0654084809297)) (q (w 0x184a588cb110eed 0xaf22fac5f5064e 0x19ec0e2868505f6 0x47c38281ed186a) (w 0xa9c4648a3105a6 0x1ffc5d88770838b 0x34163f6879f0286 0x34363f681430f3d))) (q (q (w 0xcec2af899f05b5 0x15fc2bc88b90f66 0x17943c4857d0af6 0x33c42b499f9016) (w 0x1fdc2ab879f0ee2 0x34143cf8d0d133e 0x2d542a140cf9016 0x18942f5861b0912)) (q (w 0x201c24b861b89ca 0x33e40587ed019e 0x1eca4cfc4930911 0x21a2682c7891172) (w 0x1e7c3f6857b1366 0x15ec5e040cf819e 0x39c31a49b38afa 0x34364ab86009783)))))))) (q (q (q (q (q (q (w 0x309a687c5851171 0x309e07c86351906 0x344e27084c10a19 0x14325cec4eb1739) (w 0x214a5bdc4eb16f6 0x1f72429cad7083e 0x1f9c0f185dd13ee 0x2ec43ef885905c2)) (q (w 0xe344da4ad7825e 0x34760f289929a37 0x2a1a595c4ed1655 0x34961c48d1f8ab2) (w 0x339a693cb550789 0xafc0238073054e 0x1e12673c15302b2 0xd42695c8fb0c82))) (q (q (w 0xe2454343518506 0x63401c809e9a5b 0x50c248409f831e 0x10bc00c83c49a63) (w 0x2e262718b889a6b 0x325269cc4c5123d 0xee42a44c958aba 0x161c6254d3b8b5a)) (q (w 0x8c0a94d418b1a 0xed44a1402382ae 0xbf461143b583d2 0x29f43444943860a) (w 0x15341ae4d519682 0x6dc558847c9aab 0x9bc4ab86890952 0x20544c085f50b42)))) (q (q (q (w 0x2ac62c685ed10be 0xab4532847505a5 0x14fc55d81b70d1a 0x129c53a86bd0d72) (w 0x10242f68ab109a6 0x91432c4ab18b1a 0x356653b83609aaf 0x55c1568049186d)) (q (w 0x356416982d70046 0xdfc2444c379466 0x1894502835c9ab7 0x357652c86e109ca) (w 0x255a56bcad70ed1 0x31026afc5f10bde 0x18944c64c4189da 0x358e4b7836a9ac3))) (q (q (w 0x1f9c3ee8c630fbd 0x1da423886531ac2 0x174c687852e8ca7 0xc0c16282bf0382) (w 0x2f4c0418bd49a1f 0x2f4e61881f5042a 0xa925eac5d51675 0x8b41098201010a)) (q (w 0x8c40df81bd002e 0xa962b18b948403 0x161c1528b2d1879 0x17743a542a58ac6) (w 0x4436c82a5165b 0x3572152c01b002e 0xc0c00b80110036 0xa241488c3c9863))))) (q (q (q (q (w 0x8042b6874a9abb 0x1cac6ae85311862 0x1b7c2f08719135a 0x26b600b80110036) (w 0x26b43a6856b0a95 0x6fc15285990e56 0x6c00b80110dbe 0x26b65e3874c854b)) (q (w 0x6c37388491755 0x1b7c5cf80170022 0x30c600d8011002e 0x2a4c2cc862516f9) (w 0x177c36e4d658636 0x1b6c6b28cb09ad3 0x1cac6ae82010ada 0xa943a386df0592))) (q (q (w 0x1b8429885e10e32 0x5c00d870d1862 0x1b9a100c7590022 0x30c437082011412) (w 0x1c3400d8011002e 0x6fc00b86088403 0xa94100874d0db2 0x4400d870d0eb2)) (q (w 0x6c36c4201802e 0x852152c0170022 0x7c0df81bd010a 0x4400d8567172a) (w 0x6c00886d9002e 0x6fc2a58599002e 0x2d362278b4c8c13 0x30c627c84990919)))) (q (q (q (w 0x14326aec5e70e5d 0x182436f4d658992 0x6c00b80110e9a 0x35ae2b486d88c13) (w 0x35b600b80110036 0x127c2a8842f1ac9 0x1b740df8815099e 0x4400d85530076)) (q (w 0xc0c6ae4d71802e 0x5c00d80110dba 0xb4413089569abb 0xc6c1ae89470dce) (w 0x18142e985ef0c46 0x1b8439e8a7d0c06 0x35ce00880170036 0x35d622c84a708f5))) (q (q (w 0x342a28cc4050a31 0x1cac2b486db0e82 0x154c00b80110036 0xb62685c7530e7a) (w 0x1fbc6bbc5870b8a 0xec6ae835d1a16 0x1cf428c86bd0d62 0x1d342a883a51aea)) (q (w 0x35e63a98553037e 0x6ac0888bd90901 0xc6c20d87530e7a 0x35cc6ba85191af2) (w 0x15441d284370876 0xec6ae874d037e 0xb8a21bc41b0aa6 0xc8c37382e39092)))))) (q (q (q (q (w 0x6fc21b8d710636 0x6c36f86090e9a 0x1d1c4fe80170022 0x2c0c00b874d037e) (w 0x211642284d6886f 0x11c4008883f13b5 0x82c37348498932 0x6c434831b0646)) (q (w 0x82e0df80170022 0x1cac2c385690e95 0x212437049fd8b8e 0x5c008801b0416) (w 0x10341fd420b8b32 0x1b7a424c5130a1e 0x150c00d80110416 0x82e3048437002e))) (q (q (w 0x342a2a1c55313f9 0x26c42e487ef0bde 0x111c6b686db0b0e 0x4400d85430892) (w 0x35742cc8553002e 0x10dc10587470076 0x6c36f86090aa6 0x82e3a680170022)) (q (w 0x351221bc77308dd 0x1ae435e8681023a 0x17bc4e7847b0852 0x2a1c300838d0ba2) (w 0x145c5498ac50b0e 0x35741d587530e7a 0x1d2a2a1c55f0076 0x1b742a186098bc6)))) (q (q (q (w 0x6c00b855f0076 0x4400d86df0022 0x804386820b002e 0xe0429284368403) (w 0x6c58186e48417 0x80421bc0170022 0x3b414042018e1a 0x2852140c2a701ca)) (q (w 0x3942c1452589f2 0x7a41d785408a87 0x39422b84668b07 0x122c21d83c48d03) (w 0x5c24c84e70356 0xf123b9c70d0a62 0x1dcc0cc848b12f2 0x5f600b853102fa))) (q (q (w 0x122c577843b0349 0x20fc372817d09ce 0x4400d80170e1a 0x6c38686e50932) (w 0x58a0bec0170022 0x20fc372817d0932 0x6c00b80110e1a 0x2cc1508c3c82fb)) (q (w 0x804386872b02fa 0x127c662870c82fb 0x5c34541998e1a 0x8045c9870c8d17) (w 0xee7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378864147),(3,14563614787),(4,423386197419933718),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,17593863946245),(19,486445941138726917),(24,9408911456361258516642),(29,66527433515093),(44,761166618121920597),(46,126457663250575),(49,554003234286264358),(53,57179302404103),(60,1324114369768120326),(69,120958896734221),(79,8117486230121823289488),(87,113812205592726),(97,8523710524),(103,7181353014),(104,140750441750690),(105,2555846072693576652372803670343702),(119,490925348289396781),(123,972895729159970963),(124,548888),(130,1491011),(131,117108257128581),(138,17614360195764928077432756408097587204),(142,14647106643980540108804),(144,4686022493804511608892),(187,122060556427411),(190,89617110581272),(201,698140965102223493),(202,1157531219388670118),(204,117108928331800),(217,32040223829836485148057604),(218,574473998380395573308752715798),(219,218259904036963),(220,1153027619761234082),(221,213861857525859),(226,17614340000019892293845105676510470190),(227,1315079681447600132),(228,1315106070263595045),(229,1315106069726666756),(236,12148121733),(237,8707908163811694452869),(239,108313439240333),(240,574473093641755076055350427813),(243,3726688205987186515988),(245,32038674285319895036256262),(246,1324114368627269638),(252,127005875363990),(253,127006345191559),(254,819750800968704134),(255,1035923583082487942),(256,12886237208),(257,6235476935654773530676),(258,83017289097269),(259,38387232159450402956697625),(260,17114521753),(261,65289853238753650522161189),(262,4685941425714160394265),(263,1819524075560116277),(271,32038895686787773938122796),(274,463922444504588313),(276,1806001728584532012),(279,92919001432197),(282,69825901084731),(284,17614096554156082120668585983660638252),(285,102266259734690),(293,76775349875223930734977191),(296,14832746643),(297,869299743725289634),(299,8191345249715840270484),(301,130306893258900),(305,468430989786751023),(308,30239925592079),(310,3318039),(315,62871226944396526168932488),(316,76775349875236576192553129),(320,1744497695670285838739836003065862),(322,16040902799),(337,382851053739630612),(338,1376419),(344,70126110063690805182537894),(345,9371986446864738533545),(347,981901280825409620),(348,59380607868976),(353,572016533283807279),(357,8191178623127905386646),(358,118759537975444),(364,97926828761958442332684358),(369,7010586998011172257846),(373,88255274563518880117104644),(374,119687567144360528807575596),(379,88255274473445787856699396),(389,1148524019999645858),(390,140200685936802),(391,140202498285722),(392,69826370822199),(405,106115489062961),(406,990910679572062229),(407,38085074311363111413989420),(408,8523427186985137373320),(410,119687567234442968259133506),(411,35735805804561),(415,1153061706232504495),(417,105015642783906),(418,9408879909722651959458),(424,9372022455321329352886),(441,80273342496835),(442,12148039800),(443,572024230133956655),(445,216060880781411),(446,887298196832829572),(447,896305396087570564),(455,869294245227544724),(456,32947139582506186584784942),(457,55313890766044538136477759),(458,11953940565911115702276),(459,1031444175731146949),(463,116561924366468),(464,125358017388676),(465,125358554259588),(474,463918594066161671),(475,12027736550504854511622),(480,126458200178887),(481,572024227247915055),(482,126457663250566),(486,3984965149813282996233),(488,972895729294188680),(492,2028404388097684947838993942331398),(499,15053020595190753755202),(501,923326993851793540),(503,468430991934283783),(504,932334193106534532),(506,468430992672546863),(507,986377388634980484),(508,1116993323036344440),(509,119860593524899),(515,391843405627465735),(523,1941645),(530,100616857993366),(531,38387453479846891496267846),(533,12147933331),(534,8523538511),(537,517521505343009488080813179022),(539,10939998294),(577,33551491928950896100589612),(579,8187715629),(597,52232909922324),(599,3763527634444456501268),(600,423388948615282714),(602,38085074315869460290248750),(628,995408781038223412),(634,1148536666665377990),(652,57180846399558),(655,274855635860936928313903366196),(657,837766848812695697),(658,1148544363246633110),(661,32039855016569794759639046),(665,15089819494548301324294),(671,69827176153135),(673,14647097636781151133702),(674,1049465720126496918),(678,14905446628856175190060),(699,50583239294981),(704,572014334193623062),(705,495453140528062471),(714,15906668716),(715,5704802357),(725,311994441502579288907440308268),(730,139654017630382),(731,50581092057133),(732,139654017433774),(762,69825297080375),(772,14295523428),(781,140204444418263),(791,1751936540138848260),(792,106115490046128),(793,1769950938648330244),(794,1787965337157812228),(795,59379802611732),(796,1751958533056086060),(797,1823994134176776196),(798,572023680042401840),(799,1842008532686258180),(800,3984965149813551693844),(803,3318029),(805,25389877416323669033009156),(806,3318037),(807,1076486769678467226),(808,3186967),(809,9187505485982911357012),(810,3252503),(811,121509860769844),(812,262470492037476332793191841836),(813,122060555886739),(814,7305671852795540676743),(816,3318043),(817,32040297616812779986280454),(821,3318049),(822,3350817),(824,3219749),(825,3252517),(827,70126147029229947958919301),(828,3186983),(830,3252519),(831,1148517422460141730),(832,50583239565331),(833,3350823),(834,1769972931565568044),(835,57180980633668),(836,1783483730447679532),(837,89620466540628),(838,1819512527466643500),(839,1842030525603495980),(840,57180980633648),(842,3285297),(844,14352044320389790793794),(845,14499618272979467206722),(846,140754602918104),(847,4685968447862754295870),(849,140200551743650),(850,9150620958301409443902),(851,140752254075087),(852,9150620954450769625110),(853,1026920230843105380),(854,1463706163987136516),(855,3219781),(856,3252549),(857,3318085),(860,14942340130748496445506),(861,35738288857105),(862,14610298737421724516418),(863,1116971880478351369),(864,468421095188398085),(865,15053034108739421585474),(868,3318109),(870,864775251229179968),(872,3318111),(873,69825901404230),(875,80273342496875),(876,92368775725188),(877,1026900988382969956),(878,954843394345042004),(879,864771401797632064),(880,1143994578694602878),(881,1652879341253935148),(882,963850593599782998),(883,819735405523927094),(884,1035908187637710950),(886,869299743658180662),(892,684627416702812184),(898,454899300049502253),(901,6778527761),(907,6778691661),(908,810728206269186100),(914,468430991464464431),(918,1035946675980648595),(920,66527232278596),(921,1117012568382251128),(922,1116976830361927800),(924,999903583162998919),(925,2150098844208105591415719610859524),(927,1117012568181407864),(928,57181383041069),(930,4362444832),(932,57181383336013),(935,7896134314484615553175),(936,972870438513442949),(938,95119098388615),(939,57181383303245),(941,65289336752464528128409680),(947,1044962120432017577),(953,136904768249880),(959,9408843893572164288564),(965,69825297244231),(969,35737685082148),(970,32989040254996),(976,6107603004),(980,959359089875525766),(986,108308070047804),(990,572014334193623102),(992,57181383172113),(994,1035926876180766772),(996,14647138180723541983236),(997,112710277824657),(998,97314161885264),(999,1035926878865449012),(1000,66498041368788355784130708),(1002,1116972980930379896),(1004,1026919679208005684),(1009,127006345191593),(1020,1153027620231151665),(1024,572024230267854903),(1028,136899399024664),(1030,391859898503315476),(1032,56631157776466),(1033,103366241099909),(1034,8523595838),(1035,140202632241302),(1036,59379802611780),(1037,69825297276990),(1038,62871780360216891752513671),(1039,8191322751511395893415),(1040,382838957635182617),(1041,382838957366747161),(1042,3837386676579804168214),(1043,30225580658762184805892100),(1044,490949539155984452),(1045,262474117966272348303336464390),(1046,69827176489022),(1047,35738154639377),(1048,67624126308374),(1049,122609238179892),(1050,51682885394454),(1051,34088551882774),(1052,9150620980291977543767),(1053,486445939729899537),(1054,103366240919692),(1055,84122774044758),(1056,106115691282594),(1057,468430992874070095),(1058,32040039506532928642973762),(1059,119308287156308),(1060,9445732884717831307427),(1061,1148539965535879361),(1062,140202498261185),(1063,544996034964226096),(1064,140754602934465),(1065,3837386685927398170694),(1066,106115690905654),(1067,140200014823574),(1068,17114259606),(1069,51081027056891601479180313),(1070,119860593524904),(1071,8523726942),(1072,16711868566),(1073,7859123705255805616180),(1074,118758598451335),(1075,35737819275296),(1076,8523726910),(1077,12684574821),(1078,572024229194113079),(1079,69825297129527),(1080,139654017433777),(1081,869296994543542434),(1082,30240126828564),(1083,118209782292615),(1084,140200685887542),(1085,9150233644881339187225),(1086,42540326447457316186207768835021832217),(1087,140200685781134),(1088,59848580340445931772117127),(1089,468429890140667909),(1090,84122639433780),(1091,35738289135648),(1092,1026904286045216792),(1093,10067542163),(1094,14295687315),(1095,855784546259771542),(1096,12953510038),(1097,8560158547195238596744),(1098,571992890495336480),(1099,118761685827734),(1100,3136216737647807332357),(1101,140754602885328),(1102,1121523314164293758),(1103,10939973686),(1104,572004986733994039),(1105,55531511750709),(1106,118757524668425),(1107,8523579452),(1108,571992890495352870),(1109,8412404431376664789092),(1110,69825162911797),(1111,118757524570245),(1112,55531176370196),(1113,67076048461901),(1114,1153058408704376985),(1115,815247201072857241),(1116,67077457584181),(1117,91812912316438),(1118,32989040255012),(1119,57181383131172),(1120,12684574828),(1121,55531511914578),(1122,14899970267),(1123,495453140528414807),(1124,34088551882790),(1125,55531042111558),(1126,57181383335996),(1127,3984965149814021595204),(1128,8523710556),(1129,490943490231140372),(1130,54431530385428),(1131,1148544363716337817),(1132,1026926273861558336),(1133,117661570228358),(1134,140200686108848),(1135,125356540272694),(1136,35737685065760),(1137,990910679573037204),(1138,8187813933),(1139,572024227046588465),(1140,140750441808034),(1141,9187518997881305768087),(1142,83015275585544),(1143,454914145603985433),(1144,8188108892),(1145,8523653212),(1146,382841706145816601),(1147,414377898519330836),(1148,1153058409308422313),(1149,1026919676791791668),(1150,572014334193713239),(1151,67075914219597),(1152,1026919679275008052),(1153,75318224404500),(1154,120958897053836),(1155,382836208453320729),(1156,7674714822309720457352),(1157,262470492369517728866528059396),(1158,4538191810746502094868),(1159,414377899324776473),(1160,7084360464602545954841),(1161,486445941139210300),(1162,3984965149814021333013),(1163,103915996954786),(1164,1153027620096778402),(1165,6174695484),(1166,50583239688252),(1167,17114562779),(1168,35738288914449),(1169,382835108740366361),(1170,66527366520917),(1171,12752224443),(1172,92368640614409),(1173,21103644603738430964414118423249166382),(1174,391858252256043033),(1175,106115624206397),(1176,122058542571662),(1177,414379000178581529),(1178,968379483134885942),(1179,108308070047826),(1180,112163542253718),(1181,990910679572709445),(1182,105014568083478),(1183,30240126844950),(1184,31435871731116694447521808),(1185,2576128491667288936085707815362606),(1186,47833453846550),(1187,140203706269879),(1188,238708374114467845),(1189,1071984270166900942),(1190,120960574783635),(1191,9371986446864738492566),(1192,936845491127328910),(1193,50581561843732),(1194,35737685082132),(1195,4021795574920528740398),(1196,140203706269883),(1197,120960977436820),(1198,752170961121763381),(1199,122055791108238),(1200,810732055700734004),(1201,224308828561485),(1202,468429892288520245),(1203,1153061706366836926),(1204,864795044384964763),(1205,83018967040070),(1206,8560320682279045922876),(1207,106115557081250),(1208,140754200363161),(1209,262471398990104467996261335084),(1210,1472713363241877508),(1211,47834460635158),(1212,990910679707410631),(1213,4058752127208035762198),(1214,57179302404104),(1215,936845491261546632),(1216,69827176489054),(1217,990895283725566097),(1218,69825901109265),(1219,118761685901510),(1220,120411020517574),(1221,17614137148686455198707750115234693166),(1222,17181958327),(1223,69217755492009345446109236),(1224,8412580035474758303764),(1225,495453140528439334),(1226,896316942033502340),(1227,3984965138267337367585),(1228,139654017376430),(1229,314470321470415540720478142508),(1230,3837386685926659637270),(1231,122060220833990),(1232,118758464233607),(1233,454911396824915993),(1234,1153027619761291426),(1235,554003234286264390),(1236,486424497910882324),(1237,140751985631440),(1238,9371990920226655199334),(1239,140752186966231),(1240,8188108860),(1241,66527634972742),(1242,57181383196708),(1243,59377990410260),(1244,117571947131190957394460738),(1245,118757524684933),(1246,972894630654935133),(1247,140750441693329),(1248,454910295971110937),(1249,56631157776406),(1250,140200686051494),(1251,122060220833942),(1252,103366240837765),(1253,103366240018453),(1254,118210453495974),(1255,56630687973398),(1256,67076987822133),(1257,9150657045377645346982),(1258,13745371906055),(1259,57179168186376),(1260,140200686051490),(1261,1148536666665304214),(1262,8191223658023996309654),(1263,100615381393543),(1264,495453140528324646),(1265,8191178622027722571921),(1266,140752254001351),(1267,69825900970001),(1268,140202229817494),(1269,572023680378134576),(1270,140202632265839),(1271,122058073038998),(1272,66527701630993),(1273,495453140528185395),(1274,4501446954583073415221),(1275,69825901404198),(1276,100615381311591),(1277,837764099563708551),(1279,9408915964910768808070),(1280,56630687997974),(1281,58337422800189975903789126),(1282,140754602934335),(1283,9445881505698315427862),(1284,17114259609),(1285,9445881505701738938530),(1286,311992930271486275727020015664),(1287,1026920778719633462),(1288,1026937271394050132),(1289,824251101054427268),(1291,17114521793),(1292,131400163344446),(1293,136354743648361),(1294,32039670540121858879045636),(1295,136127403461629531132149080333460577640466),(1296,127008492937351),(1297,869296994543485073),(1298,14647012062339038109700),(1299,7822234720708013883476),(1300,7181500464),(1301,14429888659),(1302,25994340335139282386731012),(1303,50583642480660),(1304,47832917008403),(1305,34088551653395),(1306,14429986999),(1307,1044962120431755399),(1308,35737819324436),(1309,8120885333),(1310,463918594536169494),(1311,69825968529475),(1312,66527366406229),(1313,981897982156210240),(1314,936845489248206981),(1315,1144034165945630846),(1316,12953510051),(1317,7181500496),(1318,549493036716564530),(1319,126459139006569),(1320,572016533284118608),(1321,7969880749584701096069),(1322,15301673027),(1323,876604),(1324,8523653180),(1325,1026937271796531260),(1326,32038895677780574549164076),(1327,1148538315932745878),(1328,990910679572709437),(1329,876636),(1330,53881573171255),(1331,6174507067),(1332,1117010915222388856),(1333,69827176046639),(1334,1153061707238989974),(1335,109408386940936),(1336,6778675277),(1337,58830852235300),(1338,2576128490155799620174094440783916),(1339,30239858483222),(1340,6174416941),(1341,468429892758446157),(1342,6174548027),(1343,486445941139406916),(1344,32040260885476760617140228),(1345,468430992672219143),(1346,468430992672809039),(1347,486445941273698372),(1348,468429892825489444),(1349,2089153),(1350,38387158331941710465277956),(1351,67076987691053),(1352,69823350923296),(1353,60480052568151),(1354,32946364882308234546937862),(1355,1026940575633997924),(1356,999917878962077719),(1357,118210252169382),(1358,761166617920594005),(1359,35735805788177),(1360,114905944997896),(1361,981902380337037398),(1362,122060489080982),(1363,50583642480708),(1364,468429891281559557),(1365,108308875231240),(1366,140754602918096),(1367,17114521783),(1368,314469717118231243191679991863),(1369,106115020128404),(1370,463918596079673369),(1371,8560329690579020873862),(1372,1153061707776245966),(1373,8523669566),(1374,990904630581035153),(1375,792713258406576263),(1376,139654017458350),(1377,1842000837849948164),(1378,57181383442509),(1379,67077189247046),(1380,1787957642321502212),(1381,1153043565163176081),(1382,6913015887),(1383,47833453633555),(1384,463906499438460975),(1385,463901001544548359),(1386,144296838723706290810476723457673614475268),(1387,1121512867729973332),(1388,62871226962398830050476096),(1389,109408386940996),(1390,936845489248256133),(1391,9150566960191495512184),(1392,6641589030403640565812),(1393,6174761020),(1394,1148538315999994054),(1395,6235684099588365131800),(1396,1148554810150944999),(1397,8523702334),(1398,161085299392611),(1399,8191282194922742087814),(1400,8523669598),(1401,8154397711225463095432),(1402,60480119676976),(1403,57181383196732),(1404,1842030526073356337),(1405,972895729294188692),(1406,468429892288561160),(1407,1035946675980648585),(1408,14497276057),(1409,1761433),(1410,1044961020786016365),(1411,1153061707239252167),(1412,468429891147669557),(1413,999917878961954969),(1414,125355600846953),(1415,131404995559591),(1416,1144014372185055295),(1417,7969961814377993674887),(1418,56630687506451),(1419,6198795139783477764230),(1420,9371981942711529709673),(1421,118757524643975),(1422,1035926878462746676),(1423,756687760325156996),(1424,118757524668551),(1425,118761685459092),(1426,92369245610118),(1427,56631157776469),(1428,100616589467780),(1429,140754602696866),(1430,16711442532),(1431,69825297277007),(1432,10810269458237556883522),(1433,5435873961217981460487413197504517),(1434,1144014920800567422),(1435,57179168251921),(1436,1035925232349929606),(1437,55531042127892),(1438,57179302469649),(1439,59380540940324),(1440,50581897322528),(1441,77380403040316905037136024),(1442,125355265302633),(1443,981897982155882520),(1444,81917643235378),(1445,391843405828882440),(1446,122060287877265),(1447,9371986446865275478185),(1448,118758598451333),(1449,8191327264457945718919),(1450,122060287959175),(1451,130857454854279),(1452,549493036112338997),(1453,1062977070777794597),(1454,571992890495352854),(1455,1076482369484349590),(1456,8412526029114077519893),(1457,14026743875),(1458,30225580753349873957486598),(1459,7248289851),(1460,66527702065219),(1461,571992890495377430),(1462,11990861065210066034732),(1463,1031427680908943508),(1464,122060556402769),(1465,5839020054),(1466,1153061708312993982),(1467,468422194498838549),(1468,4685864843627626668057),(1469,990910679170400406),(1470,140754603065534),(1471,959359089606967428),(1472,29139474219027),(1473,571992890830938160),(1474,972895727280881800),(1475,17593863929873),(1476,1153040266292748433),(1477,136899466543252),(1478,423386199231766535),(1479,35738289086496),(1480,1076417492459208774),(1481,136904768495769),(1482,60480119382033),(1483,6752319061932744146996),(1484,100615582810248),(1485,14899962010),(1486,120960776265873),(1487,69825901109303),(1488,8486502191785355886726),(1489,1153061707238826135),(1490,12818833511),(1491,1153061707843354831),(1492,54432000286740),(1493,12282257558),(1494,6308945987),(1495,140752388325457),(1496,127005875314838),(1497,990909028627521669),(1498,999912929481638033),(1499,69825766891573),(1500,113812205387921),(1501,423386197889835033),(1502,860289795288826018),(1503,382843355748802585),(1504,119988322805674200805818374),(1505,20272877106370138091793196425368715270),(1506,104465886920857),(1507,1144041864204501158),(1508,1044962120432017543),(1509,67102135258140304427065479),(1510,999917328065290393),(1511,1040457421293019305),(1512,391858251249393671),(1513,70126220757662197494333593),(1514,55531981676564),(1515,9371914347487110922366),(1516,38085074455495893286748226),(1517,14832099388),(1518,14429905062),(1519,106115154411670),(1520,869295345141883030),(1521,125358352932996),(1522,32989308690452),(1523,8043735294171023548500),(1524,490949539357368390),(1525,122604070322279),(1526,824251650810216583),(1527,999920077381402771),(1528,131398888128592),(1529,9371513495230343659596),(1530,12752183319),(1531,140202632290494),(1532,136899398893592),(1533,47832447107091),(1534,13503584176538181550119),(1535,140203236507823),(1536,109408386842632),(1537,792729751416569992),(1538,117108257226888),(1539,463918595878346759),(1540,66527231868945),(1541,7181320242),(1542,66527836340304),(1543,14315123807345938309124),(1544,140202162569366),(1545,57179973738535),(1546,10625792999303070023687),(1547,1148544911525994665),(1548,69825095983126),(1549,999917878961578119),(1550,59380607868999),(1551,69826371084375),(1552,572017629976780822),(1553,2576128491667288936085707345477676),(1554,119860794368133),(1555,262471398731606831842753298436),(1556,51682885427219),(1557,1076481271717822671),(1558,147019596890410258641206522568857549652012),(1559,92368640942129),(1560,140202162200726),(1561,1116976830227726456),(1562,30830043577577798159613956),(1563,2150098845719594947859730302967830),(1564,1747451633954234372),(1565,1071983720276615337),(1567,936828446482432135),(1568,633902376145346312359803142166),(1569,572013781216305199),(1570,123314344702294604793872450),(1571,8191327264454321799303),(1572,32039965719555534293139522),(1573,247607957346947703477347958790),(1574,2576128491062752248309297376059445),(1575,572024230133956687),(1576,70126220361300344066990130),(1577,2068969204282230954725107117899780),(1578,1153042465181786265),(1579,122060220833975),(1580,633902372972501819284898897945),(1581,1044962121572753543),(1582,15436415081),(1583,122106193731488467680346156),(1584,106115154362521),(1585,69825901404247),(1586,391847256133115929),(1587,7305658333200229924999),(1588,67626878091351),(1589,118209782267967),(1590,81917643251765),(1591,69825297096763),(1592,69825901346903),(1593,2109625644049759123721647493791748),(1594,1463728156904374316),(1595,382835107062530056),(1596,38085258972461381534007340),(1597,14905446628855973863456),(1598,1301576577401798660),(1599,391843405828792327),(1600,1026926276277772352),(1601,14610298739071461736514),(1602,1035911485299957784),(1603,1144040757646008425),(1604,99516071198856),(1605,11990775497364351410180),(1606,495453140528324659),(1607,140203706032318),(1608,3959857188),(1609,2150170654704944627616125928456236),(1610,56630687957060),(1611,7248511027),(1612,468430990323638319),(1613,1315079681447600149),(1614,76774980796219570812993671),(1615,140752388268240),(1616,109408185655376),(1617,1035941177348726927),(1618,391851654649405465),(1619,100616454529047),(1620,140202498195649),(1621,42540468449073062679424203170161000473),(1622,4686017989657678422053),(1623,12752183459),(1624,35738289086512),(1625,51683154124870),(1626,468429893160902701),(1627,57181517684821),(1628,120958896783493),(1629,262470492037476332793661726766),(1630,463922444504342535),(1631,69825901404208),(1632,7248502869),(1633,990910679573102745),(1634,118761551241366),(1635,33249297426088228964261943),(1636,14647012062339038109705),(1637,247715573369307155),(1638,17614096554156082120614521895129235460),(1639,9445732885810228592744),(1640,247613398103503846055725809668),(1641,454910295635566617),(1642,999920077985456336),(1643,120960709206224),(1644,1002768005627685544232784904196),(1645,14430150864),(1646,21103644603738431038246131261432184836),(1647,6107603012),(1648,6778740821),(1649,69825901322327),(1650,2150098843603384418180325745795078),(1651,25994340362177373765050388),(1652,382819713698390024),(1653,4649047937566741291033),(1654,69826370871355),(1655,67077457748045),(1656,1153061707239137463),(1657,7248535643),(1658,468412848717111301),(1659,7248240693),(1660,14429962423),(1661,2150158270771006118243477641109550),(1662,869299194304995473),(1663,14647106646730057334788),(1664,990910679573037189),(1665,106115624304689),(1666,864790092689801323),(1667,35738289143853),(1668,4362584109),(1670,36875558263496516393451566),(1671,8560320682272401825812),(1672,314473646127099949791817777212),(1673,120411020501200),(1674,12953510041),(1675,67077592121421),(1676,104465886920839),(1677,57181382934533),(1678,4058752127208975163439),(1679,59380540940356),(1680,2150170653798250262905154383044652),(1681,2555846082063747955132852186046508),(1682,59380540940373),(1683,8486502191785355886791),(1684,14905446625006944878609),(1685,68915413032346338462171156),(1686,486445941273698389),(1687,140754602696892),(1688,122060220711095),(1689,140754602696765),(1690,1035947775090065607),(1691,981897982156111924),(1692,17114554581),(1693,1148545463832207567),(1694,83020040822869),(1695,6715425574331791884309),(1696,32945663824961492727513094),(1697,14905446628856040955950),(1698,88859885128367218314625047),(1699,9445881505701604638870),(1700,7231862348606625349765),(1701,59379802447925),(1702,972870438513442961),(1703,38085074455497542554189890),(1704,14610298738520363483168),(1705,67623992074276),(1706,122105418783588137889562668),(1707,2150158270771006118243477641084965),(1708,2398355982998862823446),(1709,67103352950414751847989380),(1711,554002682785316910),(1712,17114800311),(1713,1153027620231037090),(1714,122060287942864),(1715,95669055668379),(1716,1121476580557750356),(1717,8597223195766454009988),(1719,140200686051497),(1722,51133398310982),(1723,97927013247413577669197873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116c30684b51785 0x273c4bd84810ba2 0xb541f781e50756 0xd4c3a9873d05a6) (w 0x5f40cc8111054e 0x7a22dc5530402 0xeac150806712fa 0x157c39582131126)) (q (w 0x6f400b80110036 0x12d61008237037e 0x116c25a87730eb1 0x32dc36d445b82fa) (w 0x6c3b985530ada 0x1d0c15280170022 0x1d0c520875908b6 0xf120bec17d08b6))) (q (q (w 0x329c4bd42a5885e 0xb8a22dc59b1576 0x6c0be86e70672 0x1c340df80170022) (w 0x290441f417d8402 0x4438685e70e86 0x1264080816285c7 0x1d0c52086e505c6)) (q (w 0x44386872f0bce 0x119a171c01b002e 0x5f417144b59236 0x5f60be872f06ea) (w 0x134c372883f0915 0x5c008801b099e 0x1b6c65b874285c7 0x4400d85dd0bbe)))) (q (q (q (w 0x1c345c98553002e 0x2b9442443758402 0x31022b6c49909ca 0x1b740cc81110682) (w 0x18a42b687471482 0x157c1d4870d0402 0x6c00883750faa 0x5c0be841b078a)) (q (w 0x134c42f41998a62 0x1264171885e86eb 0x1d742d383750dca 0x4400d83c50332) (w 0x106c298870d002e 0x33240ac417d82fa 0x2fc42a8419982a6 0xdd6193863885c7))) (q (q (w 0x99434286930525 0x161c17f85cd0b8e 0x1dce17c88228adb 0x1fbe1c1858b1031) (w 0x1ba240cc75310b5 0x125c2f5856b1a5a 0x161c2b188190dca 0x4431585df0e86)) (q (w 0x1d3240cc01b002e 0x1c340be8b930ad6 0x6c36d872b1032 0x11ba40cc0170022) (w 0x13944e348498992 0x122415289aa90b7 0x20662ee88189127 0x1b7a4fec40d0a1d))))) (q (q (q (q (w 0x4400d8819176e 0x26343734a15802e 0x18942ef874311ea 0x178438c8a150eba) (w 0x6c40c86df0402 0x206659680170022 0x116a4c6c4c10a1d 0x2cb63748a158756)) (q (w 0x2f725a2c5e51689 0x118c3024bc3837e 0x179446686da97e3 0x30f600b801b0022) (w 0x1d0a653c4471439 0x17543984c3d987a 0x20643ea83891676 0x332600b801b0022))) (q (q (w 0x175c64b84630e61 0x307457e47318b0e 0x19bc317869900da 0x233c4da84bb038e) (w 0xad43a9873d0712 0x38c07487490b0e 0x1b7c18286db1992 0x325e00b80110036)) (q (w 0x205453a8bd51969 0x313c34d86cb09ae 0x28d43738a8b0eba 0x37c31b85fb0976) (w 0x1d4c39e81bd058e 0x1d242c382f908e2 0x5c00d80110db6 0x1d0c61e85e5192e)))) (q (q (q (w 0x20642b387d48bf7 0x1d2600b801b0022 0x1c3410081011565 0x179c2fd41bd837a) (w 0x2e0a2fdc1bd0e92 0x239e2f6832311ce 0x2d1401d85e70db9 0x20643ea85fb0e8e)) (q (w 0x17ee00b801b0022 0x2ee40c8809707f5 0x37c36e8d390992 0x1e54411875d0636) (w 0x1b9c0a38b7918ca 0x6c00b830308e2 0x32bc0a3c1490022 0xc64181882f003e))) (q (q (w 0x80436f8237045a 0x6c00885fb0e32 0x7c0a3834d002e 0x8b418c8303105e) (w 0x1c6436f8201046e 0x5c00d80110bf6 0x11642688b8c828f 0x3ac07084bf0c76)) (q (w 0x1822559c6c901ce 0x51c3ae85ed1362 0x17ec38c86df0606 0x2d1600b801b0022) (w 0xec26785bb10bd 0x12e45a287431686 0x18b42f688a70c02 0xc0c0a481470eba)))))) (q (q (q (q (q (w 0x17ec38c86df0402 0x4440c87d508e2 0x26b20a3c0170036 0x8c40df85530ab6) (w 0x6c00888190faa 0xacc36c45bb802e 0x6c00886e70462 0x2ac43738b2d002e)) (q (w 0x26c430186010e96 0x17b43a9873d037e 0x6c00885bb0eba 0x29240a349ad802e) (w 0x11bc04281de9493 0x1a2c24f8c050322 0x4436e84c9045a 0x345a0efc0170036))) (q (q (w 0x39c5468c230c1a 0x1be463284af0652 0x2924373872b03be 0x1d742f687530e7a) (w 0xbfc18382f90076 0x17ec38c85bb135a 0x6c00b88190faa 0x99c4f041df8022)) (q (w 0x2aec5788d171846 0xc1c17f81df0b36 0x1d742f685bb135a 0x17ec38c87530e7a) (w 0x77e00b801b0022 0x156c1d58c5910f1 0x5c40c87d502fa 0x77c31480110036)))) (q (q (q (w 0x279446d45bb828e 0x171c2c386088d17 0x166440c87d50ace 0x18a4264868b0aa2) (w 0x51c2dd874d08e2 0x77c00d80170022 0x13b464f45bb837e 0x77c31485bb088a)) (q (w 0x13041fd4147828e 0x28ec3a141df898e 0x5c40c87d5028e 0x1b9a0a3c01b0022) (w 0x6c3ca83fb9786 0xc0c2ddc0170022 0x2a2c36f820101d6 0x1b942fd87190e86))) (q (q (w 0x5c00d8011028e 0x37c26488e28c13 0x8b418c84930b76 0x182436f8303046e) (w 0x17ec38c81470dca 0x8b600d8011002e 0x8de31484e51125 0x8dc1dc81df1099)) (q (w 0x1824272899f0926 0x6c00881470dca 0x31320efc22d002e 0x8de478822d989e) (w 0x10de0a384370e19 0x1d4c39e8587046d 0x443a485fb0e32 0x1d742f680170036))))) (q (q (q (q (w 0x17f4116423783be 0x17ec38c87530e7a 0x5c00d80110e92 0x8b60ef875d0bda) (w 0x45c16a804902a9 0x11ac22b802d104e 0x3ac11b822d08ce 0xa9c39e8823120e)) (q (w 0x1c643ae85ed090e 0x6c00881df0bf6 0x15b44d8422d802e 0x15441d283d500ea) (w 0x161c2e3859b0e9a 0x1d4c0df85e30db6 0x11142f6848706a6 0x8b436e8cdb1582))) (q (q (w 0x17ec38c875d086e 0x440a386e50e92 0x77c11880170036 0x8b44e686e6845b) (w 0x440a386e5037e 0xfea0dfc0170036 0x1b9436f830311ce 0x1c640ef875d028e)) (q (w 0x6c00881bf0bf6 0x50c4f14017802e 0x6fe24b8488828f 0x166c0f185510dd1) (w 0x1b9c61082d70b32 0xdfc24881110286 0x4c444b41df802e 0x2a5a118c499045b)))) (q (q (q (w 0xfee59d82379ad6 0x153c1fd8731046d 0xfac1f8837f07ee 0x8de2ec81e3002e) (w 0xe2c03980e9005d 0x19bc31d808d0392 0x79431c868d0c8a 0x8dc374892503d2)) (q (w 0x176415382ad11fe 0x20c451982d705a6 0x304408881430dce 0x5c1bf83730dae) (w 0xbc0ef86e0805f 0x1be436e81ad1a12 0x6fc3ea84990926 0xdfc244801706fe))) (q (q (w 0x1242017c4e7002e 0x8de0a1808d89ce 0xdfc37083230dce 0x180a1fdc02f002e) (w 0x16346af86590976 0x208c2f28718886f 0x1be42b388cd152e 0x6fc24c86e70faa)) (q (w 0x267c6ad86dd0286 0xd5c1fd84e51822 0xfc41bf83f7005e 0x1532017c01707d6) (w 0x1ba21fdcc7b060a 0x17943f186db196e 0x1b5c18d83fb0dce 0x18ec36c80eb0e32))))))) (q (q (q (q (q (q (w 0x38c074815700da 0x159c608811102a6 0x1be401781bf0faa 0x267c36e8d5b0932) (w 0xdcc00b837f09ca 0xa2c17e868887f7 0xfec1b0835f051e 0x3a40ab806d0c6a)) (q (w 0x126437c815301c6 0x267c6ad81110dba 0xdcc36b84e51822 0xfee017801706fe) (w 0x21822b6c58b0bfd 0x108c26b45bb8286 0x236088808c8bf7 0xc8c1b0828f186e))) (q (q (w 0x5c1bf83730dae 0xbe1fd86e1005e 0x34c21fdc4bd0fdd 0xdfc11b4609899e) (w 0xbe01786e7002e 0xfac0178499168d 0x8de00b83f707e2 0xbc5a3837f0459)) (q (w 0x5c1fb83f107d6 0xdfc118402f846e 0x1d4149422d802e 0x108c34983d5046f) (w 0x10241218d210d0a 0xca419385c7109e 0x1026253855b0b36 0x102422484471089)))) (q (q (q (w 0x3a431d4409894e 0xf2429d464581c6 0x1a2e2358ba902aa 0x37c075838f0e31) (w 0x1024578468b8d16 0x1b7408886d90d16 0x166c273899f0922 0x11c41bf83730dae)) (q (w 0xfdc1f8802f1486 0x8b437c801707d6 0x92e125854e845b 0x1c5c6278d570a59) (w 0x161c4668ce10712 0x92c2f685690db6 0xfc41bf83730dae 0x1b7436c8607002e))) (q (q (w 0x5c1bf84e7133e 0x16e2125c329064e 0x9fe2a7854904fe 0x9fc2a9824b0dcd) (w 0x5c1bf83f10c0e 0x10260fa86d88497 0x50c447468b8496 0x15442dc831b0db2)) (q (w 0xfc4303837f0d16 0x6fa125c24b002e 0x1a2e00b837f09ce 0x8b4373860910bd) (w 0xdfc34587d50ab6 0x92c374859b002e 0x92e053896e845b 0x8b440a84cf03bd))))) (q (q (q (q (w 0xbc50b8a4283bf 0x5c1fb83f107d6 0x6220efc1df0dc2 0x37c4de422d812a) (w 0xc1c0e18d528c13 0x78c4fb468b890e 0x1b862ee8a968dbf 0xaec489470d8b0e)) (q (w 0x1cc61c48b3b0a5a 0x114c2f087190ac6 0xfac0ef8aa30e1a 0x1b8400b83f707e2) (w 0x5c1fb83eb07e2 0x31145e846e19ad2 0x171c0f68449088e 0x1b5c37485510b32))) (q (q (w 0x179c38c837f06e6 0x1b742f186db0b0e 0x1b843ea85670076 0xfac1f881df1546) (w 0x1c360f1801707ee 0xeac58a8aa915a9 0x1a24347867d0e1a 0xa9c63282d504ce)) (q (w 0x1a2c1b986d70236 0x1b6c2c38cf70df2 0x1b742f387190bc6 0x77c55185670076) (w 0x5c1fb83eb07e2 0x32f2386c6e10faa 0xe14639848319e6 0x2a1c54985171552)))) (q (q (q (w 0x1cf62c38cf70756 0x15442a481f50ae9 0x1164679847a8e93 0x16e460b8a428ea7) (w 0xa4a3aec25f0516 0x196434985ef1172 0x153c2ba875d0d0a 0x112c22484470812)) (q (w 0x1d242cc85c70b92 0x1c34373873d0dd2 0x1b6c2c3868b19ee 0x1be42f385e30e32) (w 0x1b741bf83730dae 0x77c55185670076 0x5c1fb83eb07e2 0x330a1b9c6e10faa))) (q (q (w 0xec36e8373093e 0x2a8c37087d50ace 0xfdc1f583f103be 0x1b74264801706fa) (w 0x77c55185670076 0x5c1fb83eb07e2 0x21220efc6e10faa 0x13745aa4373893e)) (q (w 0xdfe2e8847e86fb 0xfde34885a110bd 0x10262ff85d11185 0x1b5e09481330dc9) (w 0x1b8603e80830dc9 0x1a72319c0e10c65 0x113c523469d8c4a 0x177c3f346e7889a)))))) (q (q (q (q (q (w 0x33421a80c48dd3 0x1c3606988368df3 0x122239ec5d31361 0x2f0221ec549087a) (w 0x28dc55b474981c2 0x131437c80128ebb 0x13140094819899a 0xee44c34849899a)) (q (w 0x9241218362909f 0x1b408b815690c3 0x35c06d818890f3 0x223e153879281b7) (w 0x31fc5a5800501e5 0x193433d80790002 0xc7416a854d0d0a 0x3ce08d82d30642))) (q (q (w 0x224e0c589690321 0xe52069c0d305a5 0x137424643ff87fe 0x225e1ce8d4889bb) (w 0xc621b9c10306e5 0x64420c82f30b26 0x132c04b87cb089e 0x10c42068d3685e7)) (q (w 0x23041b848c38966 0x17b42c38cbf0512 0x2306101875e86e3 0x34da47fc5ed1201) (w 0x1e0a4b4c44f089a 0x1e143af8ae11606 0x261e2ef87810bba 0x1c624d6c5a112e5)))) (q (q (q (w 0x2e2a4dec1350256 0x4ec6ad49e581ea 0x143a4fbc48d0282 0x23e43af4a3789ce) (w 0x1e1a523c6251487 0x17743c2862b06e2 0x2ac625c8bae9493 0x116a55bcbdb0a21)) (q (w 0x347a22dc54103c6 0x189c6974ae18b0e 0xa543af4b2d8f1a 0x1cbc596896f11d2) (w 0x2972313c78d0c4e 0xac2596c3270652 0x4ec1f842b18456 0x2d0e0ba81a887e3))) (q (q (w 0x290a5a2c1751a6d 0x1e3c524862b092e 0x2302313c78d0c4e 0x17743c087850ac6) (w 0x1e34460c7890bbe 0x2b92313c6270f06 0x1b431a4a439a4e 0xec3c04a4980e6)) (q (w 0x2d1e24c849f0f06 0x6a25a5c143034d 0x1e25c1c3690496 0x2e3616a82d30cf6) (w 0x1034281884f09d1 0xec264878089d3 0x159c2748baf8f06 0x193e327862289d3))))) (q (q (q (q (w 0x172c18d87f90ef5 0x1f3c55d82f9172a 0x1bc427a878f114e 0x130c69b89691a6a) (w 0x103425c84450a0e 0x13a627487870ace 0x13a23fcc3231659 0x13a62b38baf0a06)) (q (w 0x17b425c85dd1201 0x1de2596c4e90f1a 0x1bc419b811b069a 0x130c69b896912ce) (w 0x141c313877b081a 0x2cb43c789870e22 0x13d25d7c4e90f1a 0x291c1524bc1885e))) (q (q (w 0x2f0469b8b5515ca 0x2cb43c78baf0f06 0x1e3420688c30a06 0x177c3c644e989d2) (w 0xf9c1478ac29187 0x2b1456685cd005a 0x145c2c38b3f150e 0x1e243be8785148f)) (q (w 0x178c2ad84a5088a 0x2a1e3c085df0f1a 0x2eca34fc59b0d3d 0x34e43c04ac385f2) (w 0x2b4e5418ad295cb 0x13c627884f71a6d 0x7aa27bc13b0e31 0x13e43c74b2d80a2)))) (q (q (q (w 0x2f0e04d8418975f 0xf3c1eb804b076d 0x17fc28f885e97ab 0x17b440a88a705ca) (w 0x29160408a448a3f 0x2f6e28984e90a1d 0x30860748a1d08c9 0xb8261ec3bf091d)) (q (w 0x20c3af4c45827a 0x13c424649bd937a 0x31664de84cd092a 0x11bc1c08c01091d) (w 0x11742b38c59110a 0x26f44618067092a 0x13943148bda891f 0x26f608181609187))) (q (q (w 0x123c22e888502c9 0x218a0b2c131092a 0x50461e448f8216 0x30062638d3690c7) (w 0x14b227bc14109ed 0x2dc41e74c59848a 0x11bc2448381074a 0x177c3c685670992)) (q (w 0x129c4224b7189ce 0x1df457888f1159a 0x145c1fe84710f12 0x17b43c28c3d0f0e) (w 0x30f65b8848f0bc6 0x2dc461e8141091d 0x231626288c4987b 0x50424583bb1a6e)))))))) (q (q (q (q (q (q (q (w 0x30f45b8848f09e2 0x69c0548b44891f 0x148c3af44f18356 0x2dc605080c8968b) (w 0xa64511896f1209 0x123e249848e920b 0x123c3c784931185 0x123c69c878e987b)) (q (w 0x2ebe2478bae98e7 0x1c2c378844f19a9 0x30f43bd84b9175e 0x267a61ec5e30f0a) (w 0x31cc69b849312f2 0x2ebe25c8baf187a 0x300261eca490d79 0x10542864c018982))) (q (q (w 0xa0c2dc44158822 0xf4209839e8b73 0x1e142c38d2a807b 0xe242c38640873f) (w 0x18ce07386328827 0x214a320c13102cd 0x9345de4853883a 0x9443a4bbd85e2)) (q (w 0x5524a4c94901ce 0x1d4c6244c739252 0x123264bc8d118ff 0x24c20c4c9f8286) (w 0xefc5e440938732 0x32f608480429793 0x330e0ba84e10349 0x332607d810903bd)))) (q (q (q (w 0x1da266ac5670ee9 0x1e32685c76b0076 0x140430e4b47968e 0xec3c1461d8c46) (w 0x233a68fc7810f1a 0x12ec25848cf8712 0x48445c44b188aa 0x2172090c3030bda)) (q (w 0xe42260c4c1098e 0x20ac169439185ca 0x146423c804b05ae 0x11e6200840507ae) (w 0x11fc1d283c705c5 0xb8e29685290baa 0x1e6169807905a9 0x18bc32284571675))) (q (q (w 0x1b4039866f0cea 0x3086610846a9057 0x30443c788451301 0x1df43c481550222) (w 0xec23485d10952 0x159c2f4845d1a3e 0x11241d483a50e22 0x18d2254c3c70796)) (q (w 0x12a464180e301d2 0x1e2422483c71842 0xea41d787110efa 0x2aec26d84b08953) (w 0x2ee2174c2e505d2 0xbcc69b8143069a 0x14fc1a987790f1e 0x1a24184826715a2))))) (q (q (q (q (w 0x150429d85d705d2 0x1e2422585bd0de2 0x17a422e8d1f0076 0x129449287850ace) (w 0xbce660858d0bde 0x3544258c28b0e49 0x136c174830889b7 0x180c17983d502a2)) (q (w 0x2a9c2f7858d0702 0xec3c483df1982 0x1b5431a80df0ace 0x1df432286a10a66) (w 0xa4a174c0e901c6 0x54453c8c1309b6 0xf542e5854100ea 0xba41f384470b3a))) (q (q (w 0x14cc3f785670f12 0x1a5c07480e30c6a 0x188a174c77d0c8a 0x3092179c5cf1722) (w 0x11e446844db89ba 0x239c17e894312ae 0x134419185a311ca 0x1e242f6886d0852)) (q (w 0x11e63c187790efa 0x18ec46883871051 0x16a44cd868d0a32 0xd741218600870f) (w 0x14d416844dd860a 0xe1c23a82ad14ca 0x20545188a3d09a2 0xeac16481050af6)))) (q (q (q (w 0x11641c3447587de 0xc9c3068c291022 0x15ec1d583ef08ea 0x1ae21c3c2c9020a) (w 0x2fa223ac57b085a 0x100e28c88d10806 0x217c23d845908e9 0x217a23ac68d1846)) (q (w 0x6a229ac81504de 0x18a419f469782e6 0x1ae609b86d6867f 0x80a36bc4e718ad) (w 0x127c4de4203856a 0x1fbe4c38b468e4b 0x225a414c56515f9 0xee421e486d8216))) (q (q (w 0x225e2ae88fc887b 0xe4247ec3391695 0x5c6a343918af2 0x1ef62ae87bc930f) (w 0x1f224cdc5611199 0x3845c047c9975a 0x28f61908d58937b 0x10ca529c04114a5)) (q (w 0x298c6a84433886a 0x170e2e18d76886b 0xa02532cbad1501 0x96c449428181f2) (w 0x15e4682425b882e 0xcd631a8334882f 0x152a53cc6290a21 0x77a49ec621127a)))))) (q (q (q (q (q (w 0x5d40b88a818026 0x30c12388bc95fb 0x12fc4684b47860e 0x2d2e34c86c512ae) (w 0x180a5c0cc4911a1 0x14ca5c8c5ef094e 0x2fa60ac8157022e 0x1b431f85331995)) (q (w 0xb725f4cbe900e6 0x28ec3d64c1184a6 0xb4a62bc7b70f56 0x1a72173c2e705ca) (w 0x63a665c4c9093a 0x21044b78d05812a 0x13945aa4d2b867a 0x2ac655885cc9a8f))) (q (q (w 0x354627389fd1355 0x1a226abc4ab1089 0xa0c2da4d599492 0x5041dd81ab0886) (w 0x1134271850c8777 0x356e69a81be8b6b 0x15b23c5c4230f15 0x107c42f4d5d880a)) (q (w 0x2ef40d444218842 0x35a64af81710312 0x35ae133826f0a81 0xffe1ea83ff07a5) (w 0x2a924a3c599128d 0xe8c20c4aa589e6 0x2636270898c8747 0x59a6b6cbc10a25)))) (q (q (q (w 0x349c2444aff95fe 0x6b414888949a4f 0x2e6e0ba8b9a912b 0x30da628c56918a1) (w 0x86e113821b063a 0x193a113cb4f0fc5 0x11c203464f82ea 0x115422b852a808f)) (q (w 0x27a2203c46b08ce 0x30a61bc4990256 0x2f6a2c8c591196a 0x2d4c69b4d7189da) (w 0xf144c44d7386fa 0x12e44684d779a6e 0x35ee1e3847a9af3 0xf5a677c58f19dd))) (q (q (w 0xb4a6bec3850eae 0xe642374945928a 0x13444ab85c88733 0xc9418f842d18e2) (w 0x125c2738bda9aff 0x35da6c0c8c10f06 0x25a4227844d06fa 0x360e322868c9aef)) (q (w 0x26226c2cabb0f0d 0x143422289691942 0x23fc25c878509ce 0x17743c2870b0de2) (w 0x125c2f486270ef6 0x18943c7848f0f02 0x189e46087831b02 0x55a207c40f0a5d))))) (q (q (q (q (w 0xe4430148c19492 0x18c21c8c5ed11a2 0x26c417c81b9032a 0x17b439782270f0a) (w 0x325a0cac1f50f1e 0x4fc32e83a50806 0x1bc44468bb30e32 0x161c38584b905f2)) (q (w 0x1df43c488f31362 0x10b42b38a3b0f02 0x6e62f686270f1a 0x100c60f8ced0cb1) (w 0xacc4c7859904be 0x23940dc87851876 0x1e240fa81950ef6 0x10b42b385ed0efa))) (q (q (w 0x1d7c313878d0f1e 0x320c1228ac8844f 0x26c44da80e9189e 0x17b4209858711e6) (w 0xace1c4877d0f12 0x1e12318c143129d 0x123c3c0865d8566 0x18c4313878d0ace)) (q (w 0x1d7c3c782270f06 0xee42718bcc844f 0x23fe58187108c63 0x6e43bd494f844e) (w 0xb6c5a781950f0a 0x253c3c1875f03ea 0x89c388812f0f1e 0x15a40e88bd2832b)))) (q (q (q (w 0x7d442b81948373 0x21c01b81da844f 0x84c198829d049e 0x1841a281d10372) (w 0xde0fa8bcf0ad2 0x652043c3370ef5 0x1bc419b877b182e 0x44404180810e22)) (q (w 0x302437841b9844e 0x7d41088289053a 0x65411380370f0a 0x76e313878d0e5e) (w 0x76c02981b9172d 0x161c17141b9844e 0x51401741db8f06 0xbe08881db188a))) (q (q (w 0x73c0178c170ef5 0x1e140fa81b90382 0x65411380370fb2 0xd14313878d0e5e) (w 0xf32017c1950e5e 0x16241b185cd048a 0x10741db4037851e 0x14cc1e983d70d6e)) (q (w 0x111c34c4145829a 0x1d7a0caccc10b8e 0x2e54378402f805e 0x73e5818d1e8373) (w 0xc6c0d58bb91945 0x14920edc3a50d3e 0x6e2113c143069a 0x2bc4267849103b6))))))) (q (q (q (q (q (q (w 0x50c113878f0f9e 0x1e1c22e8b1d1a3e 0x6e6313878d005e 0x2a1c4b489850de1) (w 0x2fac3c084c90a22 0x189c31685ed0f0e 0xbc0dc83530c0e 0x1b435682d883b7)) (q (w 0x1e241ea8a4700e6 0x189c3c6855f0efa 0x1e2458a8d4f10a6 0x146425381db0efa) (w 0x1e045d787830756 0x189c3c6855f0372 0x3122171c02f0f0e 0x1c441b983810d0e))) (q (q (w 0x129c3be878905c6 0x2ebc3c183ab0a32 0x1e342af81b90f02 0xb8e01787870c4e) (w 0x1c643af813f1795 0xeac17986031586 0x1b5c1a6888d0f06 0x1e0439781ad0de2)) (q (w 0x157c0ed878f0372 0x189c3c6802f0f0e 0xf3c1c083728663 0x1e0c28683ab088a) (w 0xcc43888165093e 0x157c26781b90f02 0x1e34171802f0f0e 0x6e43c084c90c4e)))) (q (q (q (w 0x173c5668d5e82cb 0xd8c30186050516 0x196434789628663 0x112424143458516) (w 0x2b341a285cd0b92 0xd162e785ef0bf2 0x1e0a1e6c789065d 0xf346b587c50dae)) (q (w 0x5945a08a7d0592 0x157c0dc878103b6 0x189c3c6802f0f0e 0x267c3c143cd85c6) (w 0x10d220ec3a50f8a 0xd8414585c30d62 0xd142ff858b079a 0x29f43be87890662))) (q (q (w 0x1e1c2af81651682 0x107417186270f1a 0x6e43c081db099e 0x9942a04165805e) (w 0x35ac1b0826584c2 0x6e436b878085c7 0x17544a388c68373 0xbc3c3855f1022)) (q (w 0x76c3c786270f1a 0x13b40dc878302ca 0x1dea0b2c1db0f1e 0x280a0dcc16519e2) (w 0x123c3e787830f8a 0x1dec0178787163a 0x76e313878d02ca 0x1e3c27686290371))))) (q (q (q (q (w 0x6e60b2877b03b6 0x347c3f7813715fd 0x1e340178b1d0372 0xcec64741db8c4e) (w 0x1dec2cc87cf0f1e 0x2aea198c02f02ca 0x78c4ec878f18d6 0x5943bd872f0a82)) (q (w 0x1e1c0dc8b1d1a3e 0xcc4313878d005e 0x2bc425d8844868b 0x18a417c878f114e) (w 0x1df43c4836f06d2 0xa241d483fb0076 0x1dec1a284a90b96 0x6e43c081db02ca))) (q (q (w 0xbc58e83310f0e 0x1e3a017c6270f1a 0xbc18d833b10d2 0xbe19881650ef6) (w 0x18e20b2caab0831 0x159c3c641b98642 0xe9424841db8c4e 0x1e0451d87828663)) (q (w 0x189c3c6849f0932 0x1e1c58e8cea8677 0x1e3401787830ef2 0x2c7465543458c4e) (w 0xbc3bc86270f1a 0x1cc1eb43618f0e 0x107608b89d4879b 0x18a44258c550efd)))) (q (q (q (w 0x1e0c51d8ae4886b 0x1c92254c6270f1a 0x161c3c2839d12c2 0xa441eb89f100ce) (w 0x12a44b486f10ace 0xe0420584350ef6 0x1e0c51d878108de 0x13a422286270f1a)) (q (w 0x1e343c18a3b110a 0x13a4426439d8c4e 0x1e0c08d8336886b 0xbc3bc839d0e22) (w 0x25a21cec4350ef6 0x28ec1ce86f115ca 0xe76313878d0f06 0x1e0426484ed0a19))) (q (q (w 0x189c3c687831476 0x2e9c1b0439d873a 0x1c442828c0109fa 0x1e0c51d8781093e) (w 0x10d6313878d073a 0x3cc62880370f09 0x192c61482af159e 0x55c01188790ebe)) (q (w 0x28ec3be878902a6 0x1de408d86270f1a 0x11245ec4023805e 0xdfc2e68c1d08fa) (w 0x163414785d10bde 0x348c418403791ca 0x265c30040f38bde 0x1e12254c4490b16)))))) (q (q (q (q (q (w 0x13f625388f10bc6 0xe9c07984a917b2 0xdc1a28ceb0046 0x159c24f87110236) (w 0x1e3c1ce8a3b0f02 0x1e3401787790f06 0x3ce3c4877d0c4e 0xd6425484591419)) (q (w 0x3cc652837f08fe 0x8c3c4877d0236 0xbc3bc834519d6 0x1e0424f87110ace) (w 0x1e343c7839d1476 0x3432079c7830c4e 0xd5c1d385d108b2 0x120423e831d0642))) (q (q (w 0x33ac01180f31776 0x46c2b3877d068a 0x28ec3c0849f0e22 0x1e343c7839d0f06) (w 0x8e01787790c4e 0x10d40118ca90ef5 0x1a0c03c40238f1e 0x18842cc8d1707ce)) (q (w 0xc6c1d683a708b2 0x2eec240883508fa 0x46c503877d0f12 0x1b8a079c02f0ef2) (w 0x171c2e68bfd0482 0x304c15689570c02 0x1e2450282d705a6 0x46c50384450efa)))) (q (q (q (w 0xbc3bc83610a62 0x159c011850909fe 0x28ec3c0849f0e22 0x1e0c313878d073a) (w 0x1cc62943458f1e 0xf5453b85d9008e 0xe9c348847f159e 0x13f41a240478236)) (q (w 0x14c450380f3008e 0x111428484ff06c2 0x1c442b3811b0046 0x28ec3c0839d093e) (w 0x189c3c6877d0f06 0x8e3c7802f0ef2 0x1cbc29781d11415 0x11e3c7802309ca))) (q (q (w 0xe941878ba314bd 0xe0420583cf1a6e 0x16bc2e38585008e 0x15a449e8d3b0b32) (w 0x1e3c272875f09d2 0x1e342b3802f0ef2 0x11e22280230c4e 0x1734120882b038d)) (q (w 0x266c4da80e907ae 0x1e141cf88fb0b0e 0x2f6c2498781008e 0x1e3c27284450efa) (w 0x189c3c680230ace 0x1e3c19d8d70808f 0x3cc023871081e7 0x1bc448f8968808f))))) (q (q (q (q (w 0x18a43bd84e9066e 0x8c47f878f008e 0xd166bb8022808f 0x21a1b0cb030045) (w 0x1c44274878f109a 0x11c1a286f106c2 0x1dec6998602810f 0x2cdc19b815508c6)) (q (w 0x1e041b0871100ea 0x21c2848a070926 0x2c743c7802309ca 0x1de4313878d008e) (w 0x113455c4345805e 0x21c28483450de2 0x1e3c01184e5008e 0x21e1f98ab8808f))) (q (q (w 0x101c61083c905d1 0x189c3c6878900da 0x1a342588308868b 0xebc1e386450d42) (w 0xba2184c77d0f12 0xbc3bc882503d2 0x3082174c6270f1a 0x55417483af0612)) (q (w 0x132c69b841b068a 0x180c2ff82e70b1a 0x1e041fd85110972 0x1e1c02387890926) (w 0x2c7450380f30e22 0xbc3bc86270f1a 0x1e3c01184e5010e 0x11c3c7889b05d3)))) (q (q (q (w 0x18842b4881e8613 0x16b41dc893d0aa2 0x12e44808657068b 0xbc3bc8a070a22) (w 0x11c3c7802309ca 0x1fc45743098612 0x14342658d730e32 0x8c272833b186e)) (q (w 0x25645a2439d8f1e 0x34dc054843915ba 0x139439784cb0986 0x122427b878f0046) (w 0x11c01184e513d2 0xf2618485050f1e 0xe7c2e485691609 0x10401f8599050a))) (q (q (w 0x148c449895901be 0x29140638289053a 0x1394397808f0102 0x1e343af85670f1e) (w 0x8c66b87810c4e 0x33406f89028083 0x8ec0b880950316 0x1cbc05080a70e32)) (q (w 0x6ac4a886a2886b 0x13dc40b8523086a 0x1c441e4875f0082 0x1cbc1848629073a) (w 0x11c3c7802309ca 0x126419b87108613 0x1dec18486f10a1a 0x8c272804714f2))))))))) (q (q (q (q (q (q (q (q (w 0x38c3c0439d8f1e 0x1a2466d863502a6 0x28f43a2806f00d2 0x1e240d681570436) (w 0x8c01787790efa 0x11e18486f1008e 0x3fc11881310eb5 0x159c6b9844b0e32)) (q (w 0x1c4419d8c370996 0x1e3c01184e5008e 0xc2437886270f1a 0xd141744047873a) (w 0x132c2618d371186 0x139450388f10f0a 0x8c023877b0c52 0x12e401787790f1e))) (q (q (w 0x45c0a24047873a 0xe7c07989250e22 0x11c43be878511f6 0x189c3c6802f0ef2) (w 0x11c088885b0f02 0x1a32037c78f0046 0x52c322888710ce 0x35640ac4145822e)) (q (w 0x2cca10dc88710ce 0x18d432381c90716 0x1e24344868d0ce6 0x2ac431b41c98efa) (w 0xd7417c825d0b0a 0x69405f821085d3 0xb440b5851103c6 0xab42f882ef0972)))) (q (q (q (w 0xa2c1ad81c9096a 0x51410d814f05d2 0x1d7c14e809503a2 0x1dec11e86bb0de2) (w 0x28cc08b83410d46 0x146c07983fb0e22 0x1df43c4872f00de 0x1e04017877909ca)) (q (w 0x8c023811110b6 0x8c272861f0f1e 0x10438c406f8f1e 0x132c22780a102e2) (w 0x139427881ab034e 0x18a402381110046 0xe940b240f38f1e 0x2a45f784910b26))) (q (q (w 0x139402080c90e32 0x18a401180470222 0x1e3c07986a3012a 0x142424640418e5e) (w 0x4443c7802309ca 0x2a41284165808e 0x324020871902d7 0x2543aa8165148a)) (q (w 0x53c29180f30d46 0xe7c10d875f102e 0x28cc35d81450de2 0x13943be87890e5e) (w 0x1bc314877b1a12 0x216c3c0802f0ef2 0x1e3c01180470222 0x1041b087108083))))) (q (q (q (q (w 0x1bc44f68b948083 0x1394314877b01e6 0x1e3c01180410636 0x1394020831b0c3e) (w 0x1e342b3878f0046 0x15a432e40238c4e 0x16643af85490046 0x1c44011848f0f02)) (q (w 0x58a020c1db0462 0x1c44023c33b110a 0x11f4037c1110236 0x17d41fe8b4b08b2) (w 0x1df43c484cf1066 0x1de451d85a10b46 0x1e340208783005e 0x1e02079c0230c4e))) (q (q (w 0x1043c18a3b0bc6 0x24b20a2c6270f1a 0x17542e6852d078e 0x29742c88741048a) (w 0x127c388811b05ce 0x161c52c8a3b0f02 0xbc3bc80230f12 0xb9a0b2c6270f1a)) (q (w 0x17345478a5d00de 0x12e40b2850d088a 0x1e1452c858711e2 0x1de43c480f3028a) (w 0x8c2d185ed005e 0x1e3402087831476 0x189c3c685670c4e 0x3ce159802280df)))) (q (q (q (w 0x21140a2c4bb0721 0x1d7c2b4827f0836 0x8c438880f30f0a 0x1e2422e8a3b1a3e) (w 0x17b468b86070efa 0x76c42f88690652 0xbc3bc806f0046 0x2e02079c6270f1a)) (q (w 0x308c60f84d30b1a 0x5963c0848f0f06 0xc9c194885f01e6 0x1bc0ed88691a2e) (w 0xbc3bc877d0f12 0x592037c0230bda 0x345c079c77d0f12 0x21a419483270bda))) (q (q (w 0x8c3e78b1d10be 0x189c3c6802f0ef2 0x1de4194814482cb 0x54a0a2c023005e) (w 0x19141498155016a 0x7a4342868d0d26 0x1a442a0858d059e 0x514422878b189e)) (q (w 0x28ec68f82310e22 0xca442f816508ba 0x2c744348d17064e 0x1e2403787870f9e) (w 0x1e3401787790efa 0x1be01185ed0c4e 0x1de403783231b09 0x11e20b2c023005e)))))) (q (q (q (q (q (w 0x14c40ed88690082 0x1de4037832302ca 0x11a020c023005e 0x32944a287110222) (w 0x1041d287831476 0x189c3c6802f0ef2 0x1be19d8b84808f 0x29240a682e70d11)) (q (w 0x1bc38841659466 0x37c1ea806702ca 0x12ac5c8858d0b7a 0x1df43c488451982) (w 0xbc3bc85a10b46 0x1e042018471102a 0x1041d28023091e 0x16f46bc850c80df))) (q (q (w 0x1bc0234165888a 0x16344b9851e808f 0x16842d1877d0f12 0x1264388406f8046) (w 0x17340d8816517d2 0x1964336824113e2 0x1bc0618cc107ce 0x1e2422e8d1f09ce)) (q (w 0x1de42d085a30efa 0x189c3c68403005e 0x1be02083a50046 0x2d2c2478cb30f05) (w 0x1e24201806f0f02 0x168c02083a50efa 0x183419380230b42 0xbc3bc80470646)))) (q (q (q (w 0x189c3c685670046 0x8c079885e808f 0x1bc191814480df 0x345c43483270652) (w 0xbc3bc81db0bda 0x73a079c0470046 0xc9c194806f08ba 0x1de42f68d1710d2)) (q (w 0x76c0238023005e 0x8dc38841458c4e 0x16343428693028a 0x1084627869107aa) (w 0x1bc51d80f3108a 0xc8c193832910be 0x17b402388691a2e 0xbc3bc877d0f12))) (q (q (w 0xe94313878d0046 0x172011c1db0082 0x1794011402f8876 0x11e3a3896e8083) (w 0x3c4518832105d9 0x72c33a86730c9a 0xbe4045405d8052 0x56406f882f0172)) (q (w 0x1be14881ad00ea 0x22e4b789051805 0x1b6a05cc12d1155 0x3ce0d180a101ba) (w 0x2a40ce88c5152d 0x4fc36d4145812e 0x13ec54b4165911a 0x13ac54b419d9a72))))) (q (q (q (q (w 0x5140d481c989c2 0x604047809701e6 0x179c18c40f382fe 0x3cc42082f1012a) (w 0x110a079c0950e96 0x113440e40c18182 0x51636d801900a6 0x3cc05384c9129a)) (q (w 0x73e0ba8097011e 0x32a060c0570181 0x9d40608065085e 0x73c0d5827b0506) (w 0x63436d81750032 0x23c04b84c9129a 0x256a032c0a701e6 0x72403241cf898a))) (q (q (w 0x13240c64065812e 0x1d2c032823b02e6 0x1db2032c0f3012a 0x3ce07983690542) (w 0x14c02f84330195 0x3cc3d7405f8db6 0x5943fe879b16d6 0x6a40d1819d0222)) (q (w 0x4340118179012e 0x19407e86db0142 0x8140d240f3811e 0x8c0bc80970392) (w 0x3f436d80a1021a 0x1e6c18d808f00ca 0x2543a580f30686 0x3ce04b81c880cb)))) (q (q (q (w 0x5c4511805f152d 0x6a434b81ab02ea 0x2104079808f012e 0x249a02fc74b012a) (w 0x17c053823b12de 0x17e04a874b1082 0x1b6c0bb8187124d 0x29c0508a970476)) (q (w 0x25c04a874b0152 0x8ea0b2c0f3011e 0x6ac0ba8171028a 0x1d2c0b281a90d2e) (w 0x3cc0478097012a 0x30422680ca828b 0xd0c11d835104ea 0x110a060c74b0d46))) (q (q (w 0x32742f6844d1432 0xd0c18d80c10466 0x3063a586a30ffa 0x38c074852b0669) (w 0x114c43784d3101a 0x2e40a0871f0fd2 0x12940ba81a50222 0x1fdc02280c1152e)) (q (w 0x1f7404780970f86 0x17c3d780f300ca 0x1a8c3fe83430f36 0x17e3a58095028a) (w 0x28ec3fd85e116c1 0x1c7c3f4880d0fd2 0x69408880b90276 0x1f7402f86db02e2))))))) (q (q (q (q (q (q (w 0x17e079808f00ca 0x1b6c06e8183096d 0x2a40508197152e 0x3cc0a2805f0336) (w 0x2e6a02fc097011e 0x14fc32c40658342 0x2e640a86110852 0x1960548065152d)) (q (w 0xbc411d82590745 0x194128844f031e 0x5c402f874b01fa 0x62a032c0a70152) (w 0x17c054806504a2 0x7240d2406582e2 0x113c0e440c18996 0x3040c78bbd0192))) (q (q (w 0x17c3a58065034a 0x1134128406582e2 0x37619e896e8183 0x35a40c580c10191) (w 0x1940cd819f01ae 0x1960b8805f0e96 0x94405484eb0351 0x5c402f80d70316)) (q (w 0x5ac0d140c180ca 0x21bc16f879a81e7 0x69c26784ed0ffa 0x30603281710182) (w 0x62c259840d152d 0x68c06480d70862 0x25bc05382990352 0x17c3a580c10f5e)))) (q (q (q (w 0x29d2060c06502e2 0x63a09dc81b165e 0x19406080db01e6 0x1f4a032c05f02e2) (w 0x7f44e94007800e 0x36e26383988183 0x21a079c12703bd 0x3f40ef414589de)) (q (w 0x13845cd41658216 0x794131827082d7 0x5de19482690b52 0x299a0c1c9491449) (w 0x1324287418785fe 0xb541338114831b 0x300a08ac2a7106e 0x68a0cdc1ff1672))) (q (q (w 0x77a0cec1a7087e 0x3ac47b419f8272 0x1fcc51d87e68343 0x16141c08b5a8393) (w 0x2a8c51d82b683b7 0x1fac51d87de840b 0x4bc5f0896e8437 0x8de67b86588467)) (q (w 0xb1212cc5e70045 0x9a618380c3048e 0x2082138c0e71999 0x2b5c38d427585f6) (w 0xafc0708c4a8507 0xace1cd80128533 0x17aa15bc4df0c3d 0x23ac2dc84850c32))))) (q (q (q (q (w 0x1d9c2a58bb10872 0xba60fa856b05ba 0x1ecc3d68a9d0f5d 0x2ecc4a681de85db) (w 0xc262c3840885e3 0x158c1018d3f1161 0x128424b87970f32 0x17743cd879f093a)) (q (w 0x18ac47c420385d2 0x1e9219dc203066b 0x17843128023176e 0x17743cd856b0bd6) (w 0xba4101833b0f22 0xba61dc84f48407 0x1d8219dc44f0a29 0x22c43b5433d8406))) (q (q (w 0x1bba1a2c2031606 0x5a4509807f0e16 0x1c3c1a280df1716 0xcf42ef82830406) (w 0xd46182868e868b 0xd141018d150ec5 0x1db4101870f067a 0x1c3a19ec2030bba)) (q (w 0x80c19e83458942 0x50c26d850c867b 0x158c209436189ce 0x3ac2ee82030eda) (w 0x177c3b4433d867a 0x80e101833d0723 0x80c19ec5e10045 0x4a403f81de8407)))) (q (q (q (w 0xe6e0b181691642 0x1f6a1cec3391a31 0x424513439f8ca6 0xf26075880c8747) (w 0x158c204c5dd0ff9 0x1ddc3f9880b00b2 0x1022218cb03081b 0x1ee421887291382)) (q (w 0x1ddc2068497066a 0x10c624b8334881b 0x84a206c40d0679 0x29fa219c1f1052a) (w 0x103437444358b0e 0x4c4248398881b 0xe6618e88868027 0x71221cc96f1231))) (q (q (w 0x13e44fb41c584c2 0x177c2ee8a5a8877 0x25c45fc443f8606 0xa431d44798ad6) (w 0xafc382854d023e 0x232416a8bfb057a 0x47e15382c9020a 0x10fc206862508f1)) (q (w 0x121c11b443f867a 0x1c6c2b58b92846f 0x10fe2ef843f0f56 0x34223ccb930e39) (w 0x27d2247c0170c56 0x147445e44b18bda 0x3ca258c3030962 0x25c457340f3825a)))))) (q (q (q (q (q (w 0x12ce21f856b0c4a 0xc8c57584b100b1 0x80c21f84b3081a 0x296420640598046) (w 0x15ac38e89710c4a 0x16601180590606 0x17745a88b211155 0x12c640480df1716)) (q (w 0x1e5425884a11011 0x16401183030406 0x177417640598bc2 0x166247843f00b2) (w 0x2002140c04d0501 0x17b44ae854b0b32 0x80c2f080230ad6 0xbb434e840c85db))) (q (q (w 0xbb625c8059092e 0xa9c169828105a1 0x352c2c388088503 0xbb62f0802305da) (w 0x20c10a803f02d1 0x123444e812b03be 0x103457486170912 0x15ac62d849b0bd6)) (q (w 0x21c42a382b0807f 0x25742a542b19332 0x1774011827f0562 0xfc10186070ad6) (w 0x1784176849b087a 0x1c5201fc0590ad6 0xfe02c803f0862 0x10d4209845f0e61)))) (q (q (q (w 0xfa158c5630b0e 0x77a01fc0591606 0x2c0c3874059826a 0x1bba21ac03f05db) (w 0x5c31589bf13ae 0x37c0b480670712 0x17ac2a9876b1162 0xfc21a870f0c56)) (q (w 0x1db21a2c03f068a 0xd1401f84358bba 0xd1401f8390868b 0x10f601f870e868b) (w 0x80c20683230ec5 0x12844fe88b4887f 0x12c62d68b74891f 0x12c4276848f10b9))) (q (q (w 0x10fc18d8625056e 0xade21e8345007e 0x123221eccb51859 0xbe452c405980b2) (w 0xa2c0268ce4887f 0x232416982bd057e 0xb24082835d1a12 0x27442f88303054e)) (q (w 0x8c2ee87710eda 0xfc15b82030bc2 0xfe01f83450ec6 0x16602c812b0919) (w 0x161c489820b117d 0xade03281de8417 0x6a21a2c3890ed1 0x8b2246c0a7069e))))) (q (q (q (q (w 0x5c4246867f122e 0x25433f40fb81f6 0x2a02116c48d0312 0x94426180198032) (w 0x7400c448f8996 0xcec4d78b890033 0x12ce227850c803b 0x12de4d78c251355)) (q (w 0x1142262c75d0915 0x3457e818b011e 0x26d417c89ca898f 0x158c1c488cd0826) (w 0x245c01144db8046 0x13c62d0895689d3 0x198a27ac6631151 0xcd43b444f784c2))) (q (q (w 0xa540f08432866b 0x31ca0f0c22b03e2 0x138c1dc8a991712 0x3ac4d78d5110ba) (w 0x18ac24b803f067a 0x125c19a44318862 0xac219ac4310bbe 0x10c63d787ab11b2)) (q (w 0x10c418188f514b5 0xcd419e803f0406 0xba4247869c866b 0x177c24b8335081a) (w 0x78421c42e98bba 0x1d1c15a876b0ad6 0x1774174833d0c56 0x80c41187da866b)))) (q (q (q (w 0xcd43d68303007e 0xba62ef82e9067a 0x2e3219ac3290a7d 0xe9c62444318c66) (w 0x10e634c8c0e8867 0x46c2ef83c90fb9 0xfc174833d0406 0x114c39844fd8bba)) (q (w 0x78c5458bc689ff 0x78408d82a705aa 0x80c19e82b50a36 0x78627e803f05d2) (w 0x18942cc848f199d 0x10342768ae90b5a 0x7844d187ab16f2 0xcf4174803f0406))) (q (q (w 0x78627e85630b0e 0x78228ec93b166d 0x268c1c841e18bbe 0x13f4174833d007e) (w 0x332c20641e183c2 0xcf44e08b790ed2 0x13f4174803f0406 0x1da21c8c1e10ad6)) (q (w 0xba419e849d09fe 0x102c00c440d8ad6 0x263428a86a708de 0x37c07587690992) (w 0x642278c72893b 0x13244c685150d4e 0x22c43b444ff8236 0x18ac206849d09fe)))))))) (q (q (q (q (q (q (w 0xfc1748203067a 0x1d8c27e85630b0e 0xfe0f0856b0722 0x3be18380ef0c01) (w 0x7862448b071a4d 0xafa101c4e70fd1 0x120a174c91317e2 0xe462e485cd0802)) (q (w 0xdc2200c3811a1d 0x1cf417443718c56 0x20bc37942e98b0e 0x17ac2ee8570881b) (w 0xc740dc449d807e 0x1276250849c8373 0x26ec0ef89a105c1 0x2e7c3b0812f13ca))) (q (q (w 0x18ac31287630eee 0xfc3b784a1093a 0x2174265833a893b 0xcee24b8b89135e) (w 0x133c2738c710ed5 0x330c05e818a89fb 0x131c42e8b2902ea 0x2f65ce850d169a)) (q (w 0x33b4192892b1afd 0x125c3b58c710c22 0x244425c84bd017a 0x18ac3b187710eca) (w 0x13f462e859b0bda 0xfc3b786250eee 0x177c3b4870f0bc2 0x2f4250839a817b)))) (q (q (q (w 0x128458d8b24817b 0xb841a481fe89fb 0x27e20ffcb2905be 0x18943bb876f1652) (w 0x28543b544ff807e 0x66c48884b906c2 0x42c01c80330ed2 0x18ac27f800d0212)) (q (w 0x317431287770ede 0xe627e870f007e 0x1dac1448d7f1575 0xcc24b8509019a) (w 0x157404787650072 0x1d8c01f876f0b36 0x18943bb80bd0c56 0x1d8c4e084348073))) (q (q (w 0x22c01187690e1e 0x42408580ff0066 0x123c57e84c7031e 0x34395844d089e) (w 0xc4c011419b811e 0x46c4bb876886c3 0x279c3bb44358756 0x23a459586ef0512)) (q (w 0xfc3b7872b137e 0x137c04344fd8c56 0x29ac2e54087807e 0x161c2c582d889bf) (w 0x18ec33a82ea89ff 0xc4c19989268a3f 0x1db41c08ae08667 0xc4c41180228a47))))) (q (q (q (q (w 0x13ec5da431385f2 0x1cc073815489f7 0x159c3e6836e8a67 0x18a41a086210b32) (w 0x13f43ba877709da 0xcfc4b78d2e8a8f 0x151c2228511091e 0x1ddc314872b09da)) (q (w 0x7940f48d82867f 0x151e62488f283cb 0x15ae19f8abb0edd 0x345c26983291695) (w 0x307c42f88690622 0x79c49145718bda 0x79e07585d70baa 0x254406280570549))) (q (q (w 0x2dfa017c02f012a 0x12a425f42a58216 0x16262e884591236 0x11f41d38b9109b1) (w 0x55c1ab858908fe 0x1b4433e80051492 0xdc2a686890d92 0xfc3ba8cd51476)) (q (w 0x46c3b887650a62 0xc84191831d0ed6 0x1dbc62e8cea88ff 0x11fe191876b08fe) (w 0x16263b7803f0ee9 0x16462968b09038d 0x12563d484951645 0x8a2f0c1030e1d)))) (q (q (q (w 0x1d8c181810d821a 0x2c840958b168bcb 0x8a2f3c16302d2 0xc0c4a941018202) (w 0xfcc2778a428bd7 0x6a45de80c489df 0x2d340508afc818b 0x17d65dc81a70356)) (q (w 0x5ee0bd8bbd0345 0x5ec0c784eb04a1 0x1b6406b80d912be 0x1cac06480c70066) (w 0x3341268276818f 0x6040c2872b0116 0x284592808881af 0x31c029817a8113))) (q (q (w 0x2240c0872b0192 0x257c58f405381ae 0x217427080bf1986 0x1b62044c44d089e) (w 0x22406280a117de 0x113c226885d09c2 0x1cac0c2818100a6 0x2994268854680a7)) (q (w 0x35741d68cd1085a 0x17b42258b3707aa 0x151c1ff40898ace 0x1f241d684d10806) (w 0x199c33486af0c66 0x10b42b380890362 0x1d940aa80e701c2 0x1dd451d833f0ee2)))))) (q (q (q (q (w 0x6c2044c76309fa 0x22443b040bf8cce 0x3372062c1110236 0x31e2018481159e) (w 0xa6206bc5a309bd 0x121c17f82a914b2 0x5bc06a40d98bda 0x134423982ab01c2)) (q (w 0x1a343e486350cc2 0xf2c06b80d90d12 0x1b42f68487018e 0x31e2b3842d16e6) (w 0x5ee1d5855f040d 0xd8c45c823f1aa5 0x34aa0c2c30110c2 0x210414f8951032e))) (q (q (w 0x8fe2278be6840f 0x9466ae844907ad 0x8a13bc3170045 0x76401141cd839a) (w 0xa66163802283b3 0x8a14fc83d0045 0xad408742c79026 0x4260848022821f)) (q (w 0x8a0e9c1d30045 0x77401141d583aa 0xc5e15a831883bb 0x8a18cc2b51221) (w 0x28ac01143639392 0x137e5b7802288e7 0x8a07bc0f70045 0x19fc01145f98d56)))) (q (q (q (w 0x10ae21580228c2f 0x8a185c30b0045 0x22dc011438f871e 0x187e64480228c33) (w 0x8a313c2b51125 0xad420b41bd837a 0x18de65e8022882f 0x96a323ccc90045)) (q (w 0xe8c011425b856a 0x3ee07d8022856b 0x8a116c22d0045 0x1ae40af40238666) (w 0x1f9401f87de8667 0x192e24c84ee8747 0x8da326c0851211 0x161c6278cc106ee))) (q (q (w 0x1fb4329c7170bda 0x15940e487db0f7e 0x1fa41b084de8caf 0x137e3ed810109b6) (w 0x6ec31c859b0621 0x117c0e585db0cde 0x180c52c825f01da 0xbe44b78795117a)) (w 0x19765a385ed054e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1324114371378864147),(3,16644776003),(4,423386197419933718),(5,1805979735667294212),(9,8043753310768690528389),(11,163),(12,14631420108),(14,1153042465383178385),(15,657604719426961424),(17,12953542708),(19,486445941138726917),(23,1035937327514755217),(24,9408911456361258516642),(27,311992930271450233735123148822),(28,9482747950810514202757),(29,66527433515093),(30,14228693133),(31,2040039),(32,1876020),(35,963876435814367318),(41,6973625949272004501636),(44,999917878961709188),(46,17614299400537457159210365072445734933),(47,125354057506916),(49,554003234286264358),(50,1026901538876981348),(53,57179302404103),(55,990835902848901137),(60,10847144912743133528070),(67,140754603155675),(68,415974149697886340909348601864),(69,66498041373286456242569352),(70,14430027799),(73,71334740884036637108084869),(79,8117486230121823289488),(87,113812205592726),(92,2576168109073202752659176873738284),(94,9482747950810514227345),(95,215508574281744),(96,614090199168890237927967490182),(97,8523710524),(98,869287092897914903),(99,2576165633193013397828850715533316),(103,7181353014),(104,140750441750690),(105,311992928795593608199726792726),(107,572024229865324591),(108,4685770264736782557190),(109,972894631258914949),(110,106115691421858),(119,67073766473773),(121,10268893316),(123,972895727280873524),(124,548888),(125,9408839365779455615028),(128,10268876852),(130,1491011),(131,117108257128581),(132,10000310324),(134,14295408692),(135,7822104116319625445429),(138,17614360195764928077464281604348329988),(142,14647106643980540108804),(143,262473816915472123455556984870),(144,69823350947893),(157,2576128491365168193177187795787820),(162,1153061707776221399),(163,8191322743263783567505),(178,14295408774),(181,219),(187,4685941425712012869679),(189,4686017986907825692697),(190,10939588632),(193,119988322814696793961603095),(194,35737685041184),(195,6174498869),(198,140752388292821),(201,698140965102223493),(202,963150600009039414835897008194),(204,14647012062339507888148),(205,1121511217455833221),(206,113812205420694),(207,100615448477828),(208,414377898519330841),(217,32040223829836485148057604),(218,574473998380395573308752715798),(219,218259904036963),(220,14352044306644888641580),(221,213861857525859),(222,10939170840),(223,136904097587398),(226,144296673280162957671179105701973771821095),(227,1315079681447600132),(228,1144031967324389497),(229,1315106069726666756),(230,95119098552372),(231,120410818969748),(233,92919806599220),(234,125905424130100),(236,11610923060),(237,1044961014946766885),(238,125905155432500),(239,9798992004),(240,9445881510103007035607),(242,17614360242809067532637432951517421589),(243,454917993894682649),(245,32038674285319895036256262),(246,1324114368627269638),(252,127005875363990),(253,127006345191559),(254,819750800968704134),(255,1035928530884542596),(256,12886237208),(257,125359291662422),(258,8043744303019680432249),(259,8117504247270386974865),(260,17114521753),(261,7969952787933996818492),(262,4685941425714160394265),(263,1819524075560116277),(269,1035945576267456614),(271,32038895686787773938122796),(274,463922444504588313),(275,140203169341623),(276,1806001728584532012),(278,631416522355237991644503613492),(279,92919001432197),(280,14430027929),(281,7121294493398116614297),(282,69825901084731),(283,2474721398733844418904440523104302),(284,17614096554156082120668585983660638252),(285,102266259734690),(287,981901281026252884),(293,869298642804154511),(296,67077189246984),(297,869299743725289634),(299,8191345249715840270484),(300,1744948),(301,1067474070851977269),(305,468430989786751023),(306,468430990793383983),(308,69822545502228),(310,3318039),(312,2150158270771006118239077379776518),(314,382841706414252057),(315,12684992564),(316,76775349875236576192553129),(319,1144041864204763334),(320,25995041347460474903658517),(321,1121512867729408024),(322,16040902799),(332,103365100077108),(335,103363959160884),(337,382851053739630612),(338,117109263868038),(344,55531042013237),(345,1031444175261311109),(346,954845043612090420),(347,1026900438627156068),(348,59380607868976),(353,572016533283807279),(355,103365435498548),(357,8191178623127905386646),(358,118759537975444),(364,97926828761958442332684358),(369,3837386676580475330592),(371,33539064520726),(372,468429892288479285),(373,88255274563518880117104644),(374,14429782040),(376,990909028627521670),(377,77077212210552893074104390),(379,88255274473445787856699396),(388,6778749013),(389,1148524019194282036),(390,140200685936802),(391,140202498285722),(392,69826370822199),(393,869298637636034585),(395,864795044787617845),(396,7084306379625105629209),(405,106115489062961),(406,990910679572062229),(407,38085074311363111413989420),(408,122060220317767),(409,6752197463093671919702),(410,69827176095791),(411,35735805804561),(413,1153058408234287249),(414,2039860),(415,12953387134),(417,105015642783906),(418,116559507660869),(424,15089914069593136513070),(432,12953559092),(433,103363288014900),(440,1121502418611003493),(441,14295793817),(442,117572721907933608275197996),(443,572024230133956655),(445,216060880781411),(446,120411020517511),(447,67625804152854),(451,38387490418379831751663660),(455,869287647687901236),(456,2190757759855823119718147621781548),(457,55313890766044538136477759),(458,11953940565911115702276),(459,1031444175731146949),(460,35738087776288),(461,972878135094837393),(462,106115154362503),(463,9187505487084369928276),(464,125358017388676),(465,116556286443604),(474,463918594066161671),(475,12027736550504854511622),(477,628943061382923777836328272007),(480,126458200178887),(481,572024227247915055),(482,126457663250566),(484,391859900382388246),(486,468418346275250181),(488,972895729294188680),(492,2028404388097684947838993942331398),(499,15053020595190753755202),(501,923326993851793540),(503,468430991934283783),(504,7933032285888549273732),(506,468430992672546863),(507,69825968332848),(508,1116993323036344440),(509,696397),(511,97926828761958441661038596),(512,8560320612453413462036),(513,69825968316486),(515,3911124121526621863942),(516,139654687866980),(518,6715263396914773016601),(519,8560320689428623818916),(521,57181383335956),(522,122060287877261),(523,105561304424501),(526,30238247649287),(528,8523489359),(530,100616857993366),(531,38387453479846891496267846),(533,10067533876),(534,8523538511),(536,2068969204282341653205597420691462),(537,262471399174612451026816000066),(538,7822176148620935880729),(539,2211045115778912278024757247950894),(540,2150183033198864486649485104529412),(541,1148536666665009284),(542,147019596890410258641206522568857751076910),(543,12684615781),(557,55313042215817147497242694),(569,14429610036),(570,2576128489249031441465229621706796),(572,9187523501481603547160),(575,7895963104023442546713),(577,33551491928950896100589612),(579,8187715629),(582,1148539962515472529),(583,1810638),(586,968391029148557446),(590,16711483545),(596,549496334311759905),(597,52232909922324),(599,3763527634444456501268),(600,1153061707843231934),(601,999920078052499601),(602,50583239622676),(603,1153040266292240517),(608,121510330745000),(610,574474001885826456845374898344),(611,8117508758017712226437),(621,6778691636),(622,67074571878445),(623,64685353638157560780079156),(628,103915527094324),(631,1148544363515281623),(632,38387490440890681653674030),(634,21103644621062941758269227314788532230),(635,32040297616814429253722118),(637,1148531717184864401),(638,16711688360),(639,11953981109303415275590),(652,57180846399558),(654,66498890031592538605035537),(655,2028451430121150961235472767041540),(657,125357547389031),(658,1148544363246633110),(661,32039855016569794759639046),(665,29138736037893),(666,8523595823),(671,69827176153135),(673,14647097636781151133702),(674,1049465720126496918),(675,314468810239354050538023518274),(678,14905446628856175190060),(693,126456790581310),(694,8188035149),(696,314470019349704157948746940471),(699,50583239294981),(704,572014334193623062),(705,495453140528062471),(708,11275272294),(712,722989627777169343810514550788),(714,15906668716),(715,5704802357),(725,311994441502579288907440308268),(730,990910679707410577),(731,50581092057133),(732,139654017433791),(733,16711868599),(737,11953981098307762044977),(752,117109263867928),(754,959372285021691965),(755,7969961806131656556689),(757,50581897388052),(762,999917877283963025),(764,1026902637650149428),(765,1576312102422495303),(772,972894630654484501),(779,1148513574035144756),(780,783716505988833332),(781,140204444418263),(782,140203706228926),(783,84122706968628),(787,8117432178128591093813),(791,1751936540138848260),(792,1040449725315604633),(793,14499438108649850052614),(794,1787965337157812228),(795,7231862344207974834228),(796,1751958533056086060),(797,1823994134176776196),(798,572023680042401840),(799,1842008532686258180),(800,118761685459080),(802,14942245541958624911366),(803,10000318516),(805,1148544363515273369),(806,7674714822310257369228),(807,1148544363716632766),(808,3186967),(809,38387305950937995010392117),(810,3252503),(811,76774685706822148516659253),(812,262470492037476332793191841836),(813,122060555886739),(814,477901982886450672653958570037),(817,32040297616812779986280454),(821,3318049),(822,3350817),(824,3219749),(825,3252517),(827,70126147029229947958919301),(828,3186983),(830,3252519),(832,50583239565331),(833,3350823),(834,1769972931565568044),(835,57180980633668),(836,1783483730447679532),(837,6778429485),(838,1819512527466643500),(839,1842030525603495980),(840,57180980633648),(842,3285297),(843,122058542899342),(844,14352044320389790793794),(845,14499618272979467206722),(846,140204444451032),(847,572014334193483838),(849,140200551743650),(850,9150620958301409443902),(851,140752254075087),(852,9150620954450769625110),(856,3252549),(857,3318085),(861,35738288857105),(862,14610298737421724516418),(863,1116971880478351369),(864,468421095188398085),(865,15053034108739421585474),(868,3318109),(870,864775251229179968),(872,3318111),(873,69825901404230),(875,14430150839),(876,92368775725188),(878,954843394345042004),(879,91817744588901),(880,7895967656007152246870),(882,963850593599782998),(883,1144034166146474110),(886,869299743658180662),(892,932341889620869256),(901,6778527761),(902,2555846072693502838373811556286486),(907,6778691661),(918,1035946675980648595),(921,1117012568382251128),(922,1116976830361927800),(924,999903583162998919),(925,2150098844208105591415719610859524),(927,1117012568181407864),(930,4362444832),(932,14647012061239526465542),(935,7896134314484615553175),(936,972870438513442949),(937,59379735519302),(938,95119098388615),(939,57181383303245),(953,851227062508625945),(965,8523472967),(969,35737685082148),(970,32989040254996),(976,6107603004),(986,108308070047804),(990,69825901289534),(992,57181383172113),(997,112710277824657),(1000,66498041368788355784130708),(1002,1116972980930379896),(1009,127006345191593),(1020,38387305766268418042265644),(1024,572024230267854903),(1028,136899399024664),(1032,56631157776466),(1034,8523595838),(1035,140202632241302),(1036,66801010639396920578080901),(1040,382838957635182617),(1041,382838957366747161),(1043,30225580658762184805892100),(1044,544991085953859592),(1045,10810246937489835237385),(1046,69827176489022),(1047,35738154639377),(1051,34088551882774),(1052,9150620980291977543767),(1053,486445939729899537),(1055,84122774044758),(1056,106115691282594),(1057,468430992874070095),(1058,32040039506532928642973762),(1059,119308287156308),(1063,127008090284239),(1064,140754602934465),(1065,468430991934496847),(1066,106115690905654),(1067,140200014823574),(1068,17114259606),(1070,119860593524904),(1071,8523726942),(1073,127008090284167),(1074,118758598451335),(1075,35737819275296),(1076,8523726910),(1077,12684574821),(1078,8449568142649289932933),(1079,69825297129527),(1080,139654017433777),(1081,869296994543542434),(1082,30240126828564),(1083,118209782292615),(1084,30238717452295),(1085,9150233644881339187225),(1086,42540326447457316186207768835021832217),(1087,140200685781134),(1088,59848580340445931772117127),(1089,468429890140667909),(1090,84122639433780),(1092,1026904286045216792),(1093,10067542163),(1094,14295687315),(1095,35737819324452),(1098,571992890495148049),(1099,69825901379671),(1100,3136216737647807332357),(1103,10939973686),(1104,572004986733994039),(1105,55531511750709),(1106,118757524668425),(1107,8523579452),(1109,8412404431376664789092),(1110,69825162911797),(1111,118757524570245),(1113,67076048461901),(1116,67077457584181),(1117,91812912316438),(1118,32989040255012),(1120,14647012049694654382098),(1124,34088551882790),(1125,55531042111558),(1126,57181383335996),(1127,486445941139406933),(1128,8523710556),(1129,490943490231140372),(1130,54431530385428),(1131,1148544363716337817),(1132,1026926273861558336),(1133,117661570228358),(1134,140200686108848),(1135,125356540272694),(1136,35737685065760),(1137,990910679573037204),(1138,8187813933),(1139,69823350931511),(1140,140750441808034),(1142,83015275585544),(1143,454914145603985433),(1144,8188108892),(1145,8523653212),(1146,382841706145816601),(1150,999917327729746074),(1154,8117436684477937098892),(1155,382836208453320729),(1157,262470492369517728866528059396),(1158,4538191810746502094868),(1159,414377899324776473),(1161,486445941139210300),(1162,3984965149814021333013),(1164,1153027620096778402),(1165,6174695484),(1166,50583239688252),(1167,17114562779),(1168,35738288914449),(1170,66527366520917),(1171,12752224443),(1172,92368640614409),(1174,391858252256043033),(1175,106115624206397),(1176,122058542571662),(1177,414379000178581529),(1178,968379483134885942),(1179,108308070047826),(1180,112163542253718),(1183,30240126844950),(1184,31435871731116694447521808),(1185,2576128491667288936085707815362606),(1186,391851654649405462),(1188,247727118711201797),(1189,1071984270166900942),(1190,120960574783635),(1192,936845491127328910),(1193,50581561843732),(1194,35737685082132),(1195,4021795574920528740398),(1196,140203706269883),(1202,468429892288520245),(1203,1153061706366836926),(1205,83018967040070),(1206,8560320682279045922876),(1207,106115557081250),(1209,262471398990104467996261335084),(1210,1472713363241877508),(1212,990910679707410631),(1213,4058752127208035762198),(1214,57179302404104),(1215,936845491261546632),(1216,69827176489054),(1217,990895283725566097),(1219,1153061707238965398),(1220,120411020517574),(1221,17614137148686455198707750115234693166),(1222,140752186966229),(1224,8412580035474758303764),(1225,495453140528439334),(1226,896316942033502340),(1230,3837386685926659637270),(1231,122060220833990),(1234,1153027619761291426),(1235,554003234286264390),(1236,486424497910882324),(1237,140751985631440),(1238,2576140874392449195289967728115756),(1240,8188108860),(1241,66527634972742),(1242,57181383196708),(1243,59377990410260),(1244,117571947131190957394460738),(1245,118757524684933),(1246,29139474259987),(1248,454910295971110937),(1249,56631157776406),(1250,140200686051494),(1251,122060220833942),(1254,118210453495974),(1255,56630687973398),(1259,57179168186376),(1260,140200686051490),(1261,1148536666665304214),(1262,8191223658023996309654),(1263,100615381393543),(1264,495453140528324646),(1265,8191178622027722571921),(1267,69825900970001),(1269,572023680378134576),(1271,122058073038998),(1272,66527701630993),(1273,495453140528185395),(1275,999917878961782916),(1277,837764099563708551),(1279,9408915964910768808070),(1280,56630687997974),(1282,140754602934335),(1284,17114259609),(1287,1026920778719633462),(1288,1026937271394050132),(1291,17114521793),(1293,136354743648361),(1294,32039670540121858879045636),(1295,136127403461629531132149080333460577640466),(1296,127008492937351),(1298,14647012062339038109700),(1300,7181500464),(1302,25994340335139282386731012),(1303,50583642480660),(1304,47832917008403),(1305,34088551653395),(1306,14429986999),(1307,140752254075095),(1308,35737819324436),(1309,8120885333),(1311,69825968529475),(1312,66527366406229),(1314,936845490858893445),(1316,1787965337627672585),(1317,7181500496),(1318,549493036716564530),(1319,126459139006569),(1320,572016533284118608),(1321,972885833689538693),(1322,15301673027),(1323,876604),(1324,8523653180),(1326,32038895677780574549164076),(1328,990910679572709437),(1329,876636),(1330,3911164658871674519556),(1332,1117010915222388856),(1333,69827176046639),(1334,1153061707238989974),(1335,109408386940936),(1336,6778675277),(1337,58830852235300),(1338,2576128490155799620174094440783916),(1341,468429892758446157),(1342,6174548027),(1345,468430992672219143),(1346,468430992672809039),(1348,468429892825489444),(1349,2089153),(1350,38387158331941710465277956),(1352,69823350923296),(1353,60480052568151),(1354,32946364882308234546937862),(1357,118210252169382),(1359,35735805788177),(1360,114905944997896),(1362,140202430939286),(1363,50583642480708),(1364,468429891281559557),(1366,140754602918096),(1367,17114521783),(1369,8214690354359640390107274043138069),(1370,463918596079673369),(1371,1153043564357214268),(1372,1153061707776245966),(1373,8523669566),(1374,990904630581035153),(1375,792713258406576263),(1376,139654017458350),(1378,57181383442509),(1379,67077189247046),(1381,1153043565163176081),(1382,6913015887),(1384,463906499438460975),(1385,3837386691972967055367),(1386,144296838723706290810476723457673614475268),(1388,62871226962398830050476096),(1389,109408386940996),(1390,936845489248256133),(1391,9150566960191495512184),(1392,6913040452),(1393,6174761020),(1398,161085299392611),(1399,8191282194922742087814),(1400,8523669598),(1401,8154397711225463095432),(1402,60480119676976),(1403,57181383196732),(1404,1842030526073356337),(1405,972895729294188692),(1406,113263389139078),(1408,14497276057),(1409,1761433),(1412,468429891147669557),(1413,999917878961954969),(1414,125355600846953),(1415,131404995559591),(1416,1144014372185055295),(1417,7969961814377993674887),(1418,56630687506451),(1420,9371981942711529709673),(1424,118757524668551),(1425,118761685459092),(1426,92369245610118),(1427,56631157776469),(1428,100616589467780),(1430,32039153918684608174850087),(1432,10810269458237556883522),(1434,1144014920800567422),(1435,57179168251921),(1437,55531042127892),(1438,57179302469649),(1439,59380540940324),(1441,122060489080974),(1443,69822679785517),(1444,81917643235378),(1445,2576128490156020990115675969634350),(1446,122060287877265),(1447,9371986446865275478185),(1448,118758598451333),(1449,8191327264457945718919),(1450,122060287959175),(1451,130857454854279),(1452,549493036112338997),(1454,571992890495352854),(1455,1076482369484349590),(1457,14026743875),(1458,30225580753349873957486598),(1459,7248289851),(1460,66527702065219),(1462,11990861065210066034732),(1464,936845489248239751),(1465,5839020054),(1467,468422194498838549),(1469,990910679170400406),(1470,140754603065534),(1473,67102504287605068179652753),(1474,972895727280881800),(1475,17593863929873),(1477,136899466543252),(1479,35738289086496),(1480,6376087612),(1482,60480119382033),(1484,100615582810248),(1486,120960776265873),(1487,69825901109303),(1488,8486502191785355886726),(1490,12818833511),(1492,54432000286740),(1493,12282257558),(1494,6308945987),(1496,127005875314838),(1497,990909028627521669),(1499,69825766891573),(1500,113812205387921),(1503,382843355748802585),(1504,1148536666665394383),(1505,8707854109071898083461),(1506,104465886920857),(1507,1144041864204501158),(1508,1044962121572868231),(1512,391858251249393671),(1514,98531291680774055686422596),(1515,9371914347487110922366),(1516,38085074455495893286748226),(1518,14429905062),(1519,106115154411670),(1521,125358352932996),(1522,32989308690452),(1524,15089819494550314680345),(1526,824251650810216583),(1529,9371513495230343659596),(1530,12752183319),(1531,140202632290494),(1535,140203236507823),(1537,792729751416569992),(1538,117108257226888),(1539,463918595878346759),(1541,7181320242),(1542,66527836340304),(1544,869295344940531874),(1545,57179973738535),(1546,10625792999303070023687),(1548,69825095983126),(1549,999917878961578119),(1550,59380607868999),(1551,69826371084375),(1552,262471096758649569837196713990),(1553,2576128491667288936085707345477676),(1554,119860794368133),(1555,262471398731606831842753298436),(1556,51682885427219),(1557,1076481271717822671),(1559,92368640942129),(1560,140202162200726),(1561,1116976830227726456),(1562,30830043577577798159613956),(1563,140202162200723),(1564,1747451633954234372),(1565,1071983720276615337),(1566,262470492037476332790977019913),(1567,936828446482432135),(1568,633902376145346312359803142166),(1569,572013781216305199),(1570,118209782268051),(1571,8191327264454321799303),(1572,32039965719555534293139522),(1573,247607957346947703477347958790),(1574,2576128491062752248309297376059445),(1575,572024230133956687),(1579,1117010369560707136),(1580,3984965149812410785837),(1583,122106193731488467680346156),(1584,106115154362521),(1585,69825901404247),(1586,391847256133115929),(1587,7305658333200229924999),(1588,67626878091351),(1590,81917643251765),(1591,69825297096763),(1592,69825901346903),(1593,756683903913345044),(1594,1463728156904374316),(1595,382835107062530056),(1596,38085258972461381534007340),(1597,14905446628855973863456),(1598,1301576577401798660),(1599,2190762708593444324258790280577090),(1600,1026926276277772352),(1601,14610298739071461736514),(1602,1035911485299957784),(1603,1144040757646008425),(1605,11990775497364351410180),(1606,495453140528324659),(1608,3959857188),(1609,2150170654704944627616125928456236),(1610,56630687957060),(1612,468430990323638319),(1613,1315079681447600149),(1615,122060287959223),(1618,391851654649405465),(1619,32039670540123508146487300),(1622,4686017989657678422053),(1623,12752183459),(1624,35738289086512),(1627,57181517684821),(1628,120958896783493),(1629,262470492037476332793661726766),(1631,69825901404208),(1632,7248502869),(1633,14698070158),(1634,118761551241366),(1635,33249297426088228964261943),(1640,247613398103503846055725809668),(1641,454910295635566617),(1642,16644374633),(1644,1002768005627685544232784904196),(1645,14430150864),(1647,6107603012),(1648,6778740821),(1649,69825901322327),(1651,25994340362177373765050388),(1652,382819713698390024),(1653,4649047937566741291033),(1654,69826370871355),(1655,67076987985997),(1657,7248535643),(1658,468412848717111301),(1659,7248240693),(1660,14429962423),(1661,2150158270771006118243477641109550),(1662,869299194304995473),(1663,14647106646730057334788),(1664,990910679573037189),(1665,106115624304689),(1666,990895283725615249),(1667,35738289143853),(1668,4362584109),(1669,963886879765110888),(1672,314473646127099949791817777212),(1673,120411020501200),(1675,67077592121421),(1677,57181382934533),(1678,4058752127208975163439),(1680,2150170653798250262905154383044652),(1682,59380540940373),(1683,1035949974583173326),(1684,14905446625006944878609),(1686,486445941273698389),(1688,122060220711095),(1690,1035947775090065607),(1692,17114554581),(1693,1148545463832207567),(1694,83020040822869),(1696,32945663824961492727513094),(1697,14905446628856040955950),(1698,88859885128367218314625047),(1699,140202229817479),(1700,7231862348606625349765),(1701,59379802447925),(1702,972870438513442961),(1704,140751985631437),(1706,122105418783588137889562668),(1707,262472003489939295253937274900),(1709,75264118773203550992998604),(1710,8187912261),(1712,17114800311),(1713,1153027620231037090),(1714,122060287942864),(1715,95669055668379),(1717,468430990793498671),(1718,9445881505704557863119),(1719,140200686051497),(1722,51133398310982),(1725,423386199232225349),(1726,57181383270408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a642b3868715e1 0x12f42ed866f0376 0x117c23181cb0976 0x1e5445e860301da) (w 0x17b415387bf0fda 0x30320ddc799168e 0x31342fe84210b42 0x19863df87ed08bf)) (q (w 0x3fc5a885050fa1 0xdac1b4883f0536 0x1d1c08888370636 0x2c428088648cd3) (w 0x5cc0ce81a3034e 0xda467e8873052a 0x12ac05c40b19232 0x2c418d88150502))) (q (q (w 0x17b40a487bf0fda 0xc340e48669168e 0x1e643ed84df0e8e 0xbfc33088d10b16) (w 0xc340e4865d0376 0x1d1c3ed879909be 0x158432940b18fda 0x1f6c3df87ed0162)) (q (w 0x1d1c26f830d0392 0x2aec08b86628163 0x17b441b88c90a7e 0x2dc31e80788173) (w 0x5540d88069016a 0x117c235406982a6 0x19f40348a25005a 0xca431c86890cca)))) (q (q (q (w 0x1efc3f683530172 0xc1c17f82a701d6 0x2c438e89071046 0x261a034c7db0f32) (w 0xa6c386811109da 0x724314834106da 0x208c17c830700d2 0x1e643f68353054e)) (q (w 0x1a6058871d0fb6 0x23cc05ac0410fd1 0x20542148844816f 0x27c205cc5ed0c22) (w 0x1bf42fe87f90482 0x12f405c831b19fa 0x1fb43df80b70976 0x1d1c18581c90626))) (q (q (w 0x2c438e87990fb6 0x1043f489b100d2 0x1a418581c90bda 0xb12034c76b0e8e) (w 0x1daa058c0ed1132 0x15a413c40b79ade 0x1fac6ab8af0833b 0x1efc3f6876b033a)) (q (w 0x104c3f483fb00d2 0x181c3ed856701d6 0xc6c497873a8347 0x21a4144838b00da) (w 0xfdc1e780d707aa 0x68c210878b0b42 0x1efc3f685ed04d2 0x68e3ed80eb0ace))))) (q (q (q (q (w 0x1a40d180b70391 0x68e07f8d48816f 0x17b46608c4f046d 0x1f6c26d80b48377) (w 0xc6c1198368846f 0x29ac0dd85bf10d2 0x1efc3a387ed0512 0x60419942338bda)) (q (w 0xa840428a4506d2 0x111422586fd0c9a 0x166c55d85cb0636 0x1fa40ce87eb0466) (w 0x1c746b781c90cae 0xfec3b58237016e 0x1a603487db0ace 0x2de09f81390dc9))) (q (q (w 0x29640c0c5e30fd1 0xfc55d87ea833b 0x313c67985468467 0x33ea11bc5ed0b0e) (w 0x172467982e514d6 0x217c43480c3189e 0x2bda13cc5ed1a2e 0x1962172c71f1112)) (q (w 0x161c660897314f6 0x13a44c186168617 0x2840b883ea861b 0x13ec0d581a70e7e) (w 0x5c1a683f90c9e 0xcce17e83508627 0x8b6116848d09d1 0x271a1a8c58704f1)))) (q (q (q (w 0x1fd21f5c11109ce 0x1202209c80511e6 0x1834004c009036a 0x117e53a8868836b) (w 0x4a26fc2c91269 0x13244fb810b123e 0x13ee249884f0e6e 0x198c66d806d1541)) (q (w 0x20dc49f8329064e 0x178c3d78b470aca 0x44429887b30f22 0x1edc4cf83a5138e) (w 0x137c27d87b9007e 0x13ee2738259138e 0x12ec22b84471879 0x11ac23483d3079e))) (q (q (w 0x137c5d887628c7b 0x232c5388ca689bf 0x1ecc3d789911552 0x28742958cf48c9b) (w 0x115422b84470892 0xe2c28f80408a57 0x146c22b852b079e 0x18bc08980788a57)) (q (w 0xa9c175866f0cf2 0x14ac234838b0082 0x107429887b30f4e 0x146c01f87b70ace) (w 0x1edc2b3841d0c9a 0x10446c4469807e 0x320c610452b81d6 0x14ac1e784470892)))))) (q (q (q (q (q (w 0x159c3d987a70c6a 0x1edc23480e301d2 0x1eac3c883a5007e 0x1043d740e989f6) (w 0x3a403688290a57 0x13ec3d5846901d6 0xfc3db83a50f22 0x11a62728d6c81d3)) (q (w 0x135634d86cb09a9 0x19366a6870b0df9 0x26a2329c55d196d 0xc0c2c3864d01be) (w 0x1fc43f4876b0942 0x1faa326c7f1067a 0x11e42a9803f196e 0x1eb42ef87db0292))) (q (q (w 0x17743f887e90c9a 0x6e461c44798fe2 0x9ac13788c88373 0x11c314836a8c9b) (w 0x6ca023c7f30682 0x16dc30285f10b0e 0xa5446e45b78c06 0x1dac3f98341008e)) (q (w 0x195e0808168808f 0x269a32ec5d30c01 0x198630286030b7a 0x18141c2843306fd) (w 0x2ecc17c89131362 0x1bbc2c38a6519e6 0x1d943b88b0d066e 0x1174303833f0ec6)))) (q (q (q (w 0x1db43ba86d70ed6 0x216459480210222 0x2f8a219c5e30992 0x2dec2868a53072e) (w 0x1c3c423812f06e6 0x13b42648d390866 0x59a1cbc45d069a 0x139c09884951836)) (q (w 0x2d5415244338926 0x82a152c4e70926 0xa942f1876d14c2 0xa962b384930982) (w 0x125623785e30a45 0x2ee405483bb07e1 0xcfc2b586070636 0xeee22684e30e56))) (q (q (w 0x213c3b784c90929 0x122a1f8c493054a 0x148e63981111272 0xeec054803315e5) (w 0xc6c29185b5089a 0x37c27183e90ad6 0x1bbc2268d648067 0x1c3c0198763153e)) (q (w 0x138c249884f0866 0xce1f880df054a 0xa9622684eb1ac9 0xe044eb80671809) (w 0x5521ddc10306e6 0x24a40628b37065a 0xcc3b583bb0e1e 0xcb626482a50dde))))) (q (q (q (q (w 0x1c3c41785e50a39 0x22944eb43bb8ec6 0xeec08183730702 0xa9437784c9065a) (w 0x178c3b642a58ace 0xe0412c8b09065b 0x130408183bb88de 0x247c31643f18ec6)) (q (w 0x1bbc2278019131a 0x1c3c1dd80df153e 0x13042f4876307e2 0x9621ddc567054a) (w 0x3140aa8073018e 0x1dac1dd833f0ee2 0xfc62f080df0066 0x1dbc2f1857504fd))) (q (q (w 0xe041e78c95074a 0xcfc30383f108de 0x13042f484450776 0xcc3b58567054a) (w 0x252c2cc82788777 0x178c3b685750b0e 0x1d943b884950ede 0x159c15284c10bd2)) (q (w 0x1c3a1f8c33f0066 0x116423e8103018a 0x1d943b88547046e 0x159c19f842d08ba) (w 0xcb41f880330ed6 0x344c00c423787fa 0x8de1dd82a5046e 0x359428a84ed0c59)))) (q (q (q (w 0xeec15284c10bd2 0xc0c12c4237846e 0xcb21ddc763054b 0xcb63bb83bb14b2) (w 0x3294156805109ed 0xb4c16b803706ba 0x1d8408d8ceb08fe 0x1dac3b28771072e)) (q (w 0x17a4303849f0e1e 0x8dc2b387630066 0xde3b182a5065a 0x1dc4063808902ad) (w 0x314299833f06a6 0x1c3c019876b04b2 0xce01b8237093e 0x2af201bc64d0c21))) (q (q (w 0x177c3ba4089899a 0x18943bb40338066 0x59c5898b24818b 0x2e7c3b081370736) (w 0xaf412385c8818f 0x2ae211bc301051e 0x139424b850b1782 0x13bc2da885c854b)) (q (w 0x112c037432d8932 0x19644b98ae280df 0x122469a850c872f 0xe6e27284990c96) (w 0x349a1ddc0eb153d 0x1c3c24c839b07d2 0x14c401987690776 0x10045df439b89ca))))))) (q (q (q (q (q (q (w 0xcb21f4c30301d6 0xfa438784990966 0x17741cd86ef0ae6 0xcc3b484e50082) (w 0x1ddc19f87630a62 0x12743ba432d95e2 0xcc3b48a3b0737 0xcb4593876a87e3)) (q (w 0x102196c0330ed2 0xcc3b4876111ea 0x181c19f87630e1e 0xcc66a8d0b155e) (w 0xe5a200c03f0eea 0x28bc27844339042 0x6ec2198c6f0bfa 0xfec13485a30b42))) (q (q (w 0x562219c0eb10be 0x1dc4219447d9492 0x1c3c01987690eca 0x10de21b80c28867) (w 0x10043bb84330081 0xcb43b7803f19aa 0x1dd45818d0a8867 0x33542198033007e)) (q (w 0xcb6196876f007e 0x10ce3bb8b1110d1 0x100c13c85a30375 0x11fe22385c68377) (w 0x68224ac4991615 0x18f2259c0eb11a6 0x1ddc0dd84b303b6 0x1dc466a83fb0802)))) (q (q (q (w 0x1c3c075803f0eca 0x12540ddc0330ed2 0x15241d2832d099e 0x4440d541db8082) (w 0x7f413d827d127e 0x78c02081db0ec2 0xcb42678b570a96 0x11542fd81ba83b7)) (q (w 0x6dc3658b0316b2 0x2d1c19486890d0a 0x146c3b887610622 0x1042988471065a) (w 0x76c2cc88690bda 0x2a6a0ddc0330ed2 0xc6c0dd8d31161e 0x166419684cf10d2))) (q (q (w 0x2c0c20041bb83b6 0x14320ddc1bb0eee 0x126402c8989184a 0x16619684cf0802) (w 0xcc3b483bb05d9 0x179a0edc33f0ec6 0x16424c83bf164a 0x1040ed86ef0802)) (q (w 0x151424840598eee 0x50c0dd832d099e 0x2c44090804083b7 0x76c02c86070ec6) (w 0x163466080b883fb 0x11c43b2877114ba 0x17b429f83fb06a6 0x7f415680330ed2))))) (q (q (q (q (w 0x76c3b082ad086e 0x14fc19688690852 0x1da402c83fb0bda 0x7f63b887650066) (w 0x19ec1bd8a4d0d35 0xb44169804d03da 0x7b415381fc83db 0x17b4434853f0852)) (q (w 0x146c3b2877107f6 0xcc3b48531065a 0x7b60ed876100b2 0x1a1a0fec0eb0501) (w 0x21d454a88270716 0x9ee5a385430f2a 0x9ec38780eb0839 0x6dc5ac84571606))) (q (q (w 0x1dc413c8b470d12 0x1d8401987690eca 0x154c298851b0082 0xcb4305860d0376) (w 0x1640f683270652 0x1a1202cc1db0ec2 0x1b2c2e585c70486 0x6ee42284d70892)) (q (w 0x6ea0edc4990a19 0x157423887650ee2 0x3ac02041bb8b36 0x133c22281db0e1e) (w 0xcc3b4832d0956 0xd541b4876283b7 0xa24121839705f2 0xc6c0ed85cb0b8e)))) (q (q (q (w 0x6ec1ed84ad0c22 0x166c2ae87650ee2 0x1da402c876f065a 0x150c06a41bb8066) (w 0x197c167804102de 0x8a434481eb0c6a 0x171c12180490c22 0xe2c2eb85cf0baa)) (q (w 0x111c348854107aa 0xf7c2118687150a 0x1da43b287710376 0x166c2ae832d0066) (w 0xf120ddc0590ede 0x125c0f5c98906fa 0x8d611a876e83db 0xc7c3b08a350ec5))) (q (q (w 0x18a11ac235064e 0x18e2cd80d71826 0x107c22481db1089 0x11c43b2877100c6) (w 0x8d40dd876f0aba 0x1020ddc32d00b2 0xcfc3b186030606 0x255402041db8376)) (q (w 0x175c2e781db08c6 0x1dbc2af853b0d0e 0x6ec19f876300b2 0x108c21480330ed2) (w 0x18941524235865a 0x1660dd877700b2 0x135425384ad03b5 0x1643ba823507f6)))))) (q (q (q (q (q (w 0x1d943b884710376 0x16619680330ed2 0x1da402c8a3b0ed5 0x24b43b041bb8066) (w 0xeac1f8870f1ac2 0x1dbc3b4876b08a6 0x1640dd8775007e 0xcc21a41db8066)) (q (w 0x1c3a11ac03f0ede 0x6ec3ba8235093a 0xe6a02cc0590ed6 0x30bc4f342358376) (w 0x43c02042438dde 0xe40ff80bd002a 0x1dbc27e87630486 0x76c3bb8235007e))) (q (q (w 0x560dd87750066 0x2540c780530315 0x2ca442e89e302ea 0x14440cd844f089a) (w 0x1dbc3958243002a 0x1ddc27e8763007e 0x133c0dd877503b6 0x5602c8761065a)) (q (w 0xe601f83f303d9 0x8c41dc859b0edd 0x138c3038b0b0866 0x132c261885d0932) (w 0x7742974053802a 0xe5c55383030702 0x167c2c2858d12ae 0x1bbc6178b9513e2)))) (q (q (q (w 0x12e453e87650ee2 0xcc3b483fb002a 0x106c3b785730bce 0x2d4c61b86d9164a) (w 0x189466a877509c6 0x132c261885d08d2 0x14c3bb8499002a 0x110a02cc3f10ed6)) (q (w 0x18c42a880c104fa 0x1641dc8d3b0b5a 0x1ddc23486250a0e 0x138c24c805316a6) (w 0x130c42e83f10ed6 0x102029c0150996 0xd4c25c870f0632 0x16600a80330ed2))) (q (q (w 0x124205ec5a910d1 0x14c02c40c1827a 0x11541c18b3080a7 0x119c235802d0396) (w 0x10402cc0eb0342 0x92428d87650ee2 0x12e446885ed0c06 0xcc3b4833f002a)) (q (w 0x213c3b7410f8ec6 0x101c2a186891886 0x5425c87650ee2 0x62e20d80330ed2) (w 0x136464804d106d 0xc6c11881311271 0x10417f818b009a 0x2d4c5928afb0ec2))))) (q (q (q (q (w 0x138c087870f0932 0x180c3b588d10492 0xcfc3ba85ed1476 0x106c029876309fa) (w 0x1da426584c310ba 0x5600a84b90066 0x2d9c1618c4f0615 0x14e2c385ed11ca)) (q (w 0x79c0e380291675 0x43e293852d0baa 0x20ac2a483a51051 0x1dc4029410f821e) (w 0x158c01987690eca 0xa620c5c0150eda 0xac406f81c106c2 0x149c29685d51676))) (q (q (w 0x158c0198769068a 0x62c3b180150eda 0x62e00a876d0b0e 0x66e00a85870ed9) (w 0x2c2c2228adb0989 0x6520d0c4990a1a 0x1644087866f0b32 0x68438783fb11ca)) (q (w 0x15d43b2877109ca 0xcfc3b187770bd2 0x173c696876f0316 0x2cec01488cf0972) (w 0x66c29685270baa 0x158c0198769068a 0x1dd2087c0150eda 0x3120c5c10f067a)))) (q (q (q (w 0x1c3c377833b018e 0x1da424b89c10e16 0xfc3b7876d0066 0x1dd427e8763002a) (w 0x3162062c18b021e 0x15642c440c78492 0x43e00a876d161a 0x35120c5c5fd08d5)) (q (w 0x134c67783e70d06 0x35843bb85ed09a2 0x24b423d89cf0ec2 0x43c24e83ab0e1e) (w 0x145c22987650ee2 0x28ec3ba803f0ede 0x3143b580330ed2 0xa5400ac0150eda))) (q (q (w 0x3162758aca8067 0x238a087c9c30fe1 0xda0cac49f0206 0xfb422840378652) (w 0x104444419b87e6 0x6ee12c871a8343 0x520d0c1a10076 0x134c21341db8fc6)) (q (w 0x520eec4210b4e 0x79e12e81d183a2 0x22246428b4f0e1d 0x1c7c02981ba83db) (w 0x181c0f681210082 0x1c5418d872301f2 0xa2c59640538672 0x19620ddc53d0a76)))))))) (q (q (q (q (q (q (q (w 0x17242e3828b088e 0x7b639180f90906 0xbf453e846317c9 0xecc4f982bc83ff) (w 0x19cc07685430396 0x14c1a687288463 0x7d60fa801480a7 0x2c445e81b90e29)) (q (w 0x8f439182f9062a 0x90e1918120846b 0x45e08981170c5d 0x24fc63b804900f1) (w 0xbac3378679022e 0xca45a38c5e8093 0x152c4ff854e8493 0x1e5c51d879884bb))) (q (q (w 0x9f61818c6c84f7 0x52024c2a70091 0x301c0db4085810a 0x1e8435e8521184e) (w 0x2d6445e88b9114e 0x114c18185ed1166 0x1e5445080e501da 0x112c41d42818606)) (q (w 0xa9661d8014852b 0x520e9c1d30029 0x73400a42198432 0xaf603e8014839b) (w 0x7dc00a42c382ce 0x7560ea801483ef 0xe3a0bec17d0e99 0x540a481bd0202)))) (q (q (q (w 0xbb647987fa837b 0x1f64dd807d03bd 0xc6609581350fa9 0x52108c2110029) (w 0xd40ef41f183e2 0x116a01acb2102d2 0xea196c59b0756 0x34219dc80f190e)) (q (w 0x18ac0a4803f02fa 0x1cb403e40d1802a 0x126c01f81310c82 0xfc095872c80fb) (w 0x1f400a412b8936 0x77c3a8801480fb 0x4b6093812d02fb 0x52081ccc50206))) (q (q (w 0x7144644215842a 0xcfe01f87ea838b 0xd162ae85671005 0x32bc16e81ef09d1) (w 0xdf6323819086f7 0xd341bd82c703bd 0x216409f8139002a 0xdee1a681da858f)) (q (w 0x1bea1c7c40b0085 0xe6e37e87071476 0xece05088810029 0x8bc51d8bed0db9) (w 0x127c30f80150dc2 0x40444582cd0932 0x764212422f825e 0x222c11789df0faa))))) (q (q (q (q (w 0x8040978b8b0c3e 0x80608083530292 0x1c72117c8770029 0x1d5400a41a18342) (w 0x277c61f42cd8686 0x25414f86dd027e 0x62214fc1d904ee 0x62604783630326)) (q (w 0x1043ee836390d6 0x4fc09c82b50dba 0x17b414f834305be 0xd8c16f429f8e86) (w 0x7643f483430bda 0xd8e3a381090082 0x10ac3728055187d 0xb7c1708343012a))) (q (q (w 0x28ec3a38363016e 0x18b42874055853e 0x6424784a309c2 0xe6c02a844d089e) (w 0x6840d685e90392 0x9641a982c70402 0x7644ca8d3080ab 0x11cc5d582df0686)) (q (w 0x15602a814309ce 0x1134227848f098d 0x77c053810915ba 0xb7409c813f04e6) (w 0x4240c441a18692 0x4e409f84e903be 0x1c9a084c1a1002e 0x1541008189867a)))) (q (q (q (w 0xd0c36f82dc8343 0x4402081d90dfe 0x4e401f801f0e02 0x6b43838709027e) (w 0x15416381090342 0x7e0f980148023 0x1540d6833d0e0d 0x42602a82010312)) (q (w 0x1f520c4c097187d 0x1d641a181d90856 0xb3416f41a185be 0x42419e87590342) (w 0x2012008c0550022 0xf5202ac7fd15c2 0x2a0c0aa41099492 0xe0c35e84071492))) (q (q (w 0x11ac2558acd08ae 0x6862b38ba908ce 0xad20f9c66b0361 0x18940434201821a) (w 0x2de0a180b6810f 0x105a139c5551085 0x4e4445429f8afe 0x4e0858012856b)) (q (w 0x68a007c00f00c9 0xfc55c406580fe 0x68e2bd85aa80ff 0x2062163c5a91a39) (w 0x158c46642cd811e 0x6e00d80fa8693 0x193a07dc5a309e1 0x17b41e1436389e6)))))) (q (q (q (q (q (w 0x7761d881dc8707 0xe1a1d8c58b0b85 0x15946be43878abe 0x4ee1bc813a8787) (w 0x5214dc29b0029 0xa8400a429d853a 0xde62b480148543 0x5214bc2970029)) (q (w 0x20400a40838106 0x1ee03d80148103 0x520f7c1ef0029 0x84c00a41d783ae) (w 0x5610b80148427 0x153a10bc03b0ae1 0x62c66943c583ea 0x62e07583891a4a))) (q (q (w 0x25ba1edc1f505b5 0x227c16d836903de 0xf7e16481430672 0x30d2007c00f0dfd) (w 0xfb602883ab0a66 0x39c0aa80250581 0x100615083de87e3 0x24414e80810199)) (q (w 0x105e0fa88568123 0x107e403803f0ffd 0xfc39080d10f61 0x19bc00181ca8847) (w 0xc0413686390246 0xafc1608d4305f6 0xb440fe82d303d2 0x4c4292426d854e)))) (q (q (q (w 0xb460fa89c48263 0xb7a212c4e70fb5 0xf1412988db00c2 0x1c1c35f897c884f) (w 0x10ae2ce847e8853 0x1af435a844705b1 0x1cc0368a490c7e 0x10ce06187f285b3)) (q (w 0x46c4968537127d 0x139c4ee44358baa 0x41e041810688b7 0x324415f80290395) (w 0x19c434282ff0552 0x84e0eb82128553 0x1ec2231c3011a0d 0x13c0aa446789f6))) (q (q (w 0x4a40ef404f8096 0x9ac33141338266 0x5cc4fd81de84d7 0x11a60d381ab02e2) (w 0xe4e2cd83930d3d 0x3182235ccc710d1 0x7141ec447b83ea 0x1341ae8a3115a2)) (q (w 0x21d20e2c321054e 0x2f92015c02d0056 0x2b1c69043d985fe 0x7d41bc854e88ff) (w 0x12762248c48892b 0x2afa256c11d14c9 0xc9405e44b380f6 0x13946a38ba0817b))))) (q (q (q (q (w 0x13060e88210864b 0x77a262c2a106dd 0x862265c2bd0106 0xbda127c24f04aa) (w 0x2b3411886730bae 0x8c624186590d12 0x9563cb803b0f31 0x267217bcaf907cd)) (q (w 0xc6c09844cd83c6 0x540ea856e8263 0xa7435140158422 0x13560e6861883ab) (w 0x15340dc8cd90229 0xc0c0c2835f063a 0x1ed40324115911e 0x16d40ef84b903ae))) (q (q (w 0x12645a6801916a6 0xa440988cb080cb 0xc0c03283d10de6 0x132c325849909ca) (w 0xba43cd4065986e 0x159c18183d100ca 0x19661b84cb0932 0x28e4098c0df1709)) (q (w 0x30dc24c84cb00ca 0xf3c025807680cb 0x2d9c0ff85c507ae 0xa4415482310c86) (w 0x3e447081850516 0xc0c17487a10162 0x13b446b404b87f6 0x16745698c2680ef)))) (q (q (q (w 0x6e424382370b9e 0x2b442db80e504da 0x954153888f1472 0x19410d82e900ee) (w 0x159c18180b1053e 0xf42032c1491476 0x4c43ca41858932 0x7fe26584990263)) (q (w 0x19bc2a181cb10e9 0x7a401086390d12 0x24fc41b81df04ce 0xbfc6188111026a) (w 0x6143c881ff060e 0x1ec461b89250996 0x3e403287b318ae 0x8c2032c5e90292))) (q (q (w 0xafc2c685d707ea 0xc0c3d083d9136e 0x10ac1d78c2683ff 0x121c2c682f30c0a) (w 0x199c1d78c14846f 0xc0c11882a916ca 0x175c1d78d4085d3 0x8841fa8d6b03da)) (q (w 0x7fc072823705d2 0xfec18187a10b2e 0xaa433381ae83db 0x32c423182910516) (w 0x1c4c025805303da 0x19ba0d7c3030162 0x175c110c1cb1372 0xafc16284bd048e))))))) (q (q (q (q (q (q (w 0x6bc075890f136e 0xc0c3d080b10b2e 0xe240c582e4835f 0x62e18181af0a36) (w 0x111c14585a50b95 0x72c33786990c72 0x9d44db82c5048e 0x1c841a483fb01d6)) (q (w 0x6be18187a10b2e 0x2494136831b03d9 0xa9c47a8ad10096 0x139418180b10316) (w 0xa2c118404b9476 0x9d40ff8cb108c6 0x1c7449283fb01d6 0x2c43d081af0096))) (q (q (w 0x165c51d829f0606 0x882025c56700ca 0xb142e985d7090e 0x165c05887a1057e) (w 0x17f45d4418b87f6 0x14f20d7cacd0856 0x98413283c711aa 0x25cc24183910b8e)) (q (w 0x6bc02c84bb0bfa 0xfec1ec818b060e 0x1ec438a80eb124a 0x1942cb804b0f66) (w 0x311c0be404b8ace 0x16661b84990202 0x62032c4e50096 0x2dc40658097014a)))) (q (q (q (w 0x113c2268018814b 0x8ea052c0a502fb 0x2dc406580950146 0xfcc0a281eb0a12) (w 0x28e00b807b014a 0x32e11680810325 0x1634137859d0471 0xa4414a8b9506ba)) (q (w 0x50406581de828b 0x1c7a065c47309ca 0x62e39089250082 0x205c29281d50145) (w 0x191c117840d0282 0x276a0eac4e5002e 0xbc4a8830d0a06 0x1a8c1a78197053a))) (q (q (w 0x103411680cb0a4a 0x2abc0ea84e5002e 0x191c0a08524832f 0x29417a830e83ab) (w 0x2a0f5c07b0146 0x53c32f83d70716 0xbbc2e282d302da 0x1e842f88b67055a)) (q (w 0x2e51982c9020a 0x98c34483a90211 0x1c04084c2c9020a 0x7ac00582f7088e) (w 0xd7c1ae8a330512 0x12e40ea831b1a12 0x37c32384b5083a 0xb240828a570f42))))) (q (q (q (q (w 0x159c41783fb032e 0xe5c22385ca82db 0x4143d08a570906 0x17320f5c3fb0592) (w 0x16342e882f30546 0x54c1ac81eb11ca 0x7b6190831d0636 0xbcc2e4853905a9)) (q (w 0x7ac472858d0ba6 0x7ae190831d0636 0xbdc084c4470211 0x7b407181eb051e) (w 0x139438085250222 0xb240828a570f42 0xc6c2b3882f07f6 0x32c29240e3863a))) (q (q (w 0x5c18d80e30197 0x38e0c5819702da 0x2d9c00585bf0b05 0x2c08483968017) (w 0xfec164810514ae 0xa2c519835f1a12 0x1043fa400b86ba 0x65c1a480e30016)) (q (w 0x242005c5670316 0xdf40ef84c3184a 0x10449286fe81c7 0x136c3fa41098e02) (w 0x17f4232416d8082 0x172c2e485d5078e 0xcbc2cf83f505c6 0xbf4182835706aa)))) (q (q (q (w 0x5c0ea80ca832f 0x75604a80e28197 0xd1c0ea829d0145 0x5c23980cb0d46) (w 0x65c35d81090147 0xbe42b3860702da 0x662084ca3b019e 0x28a42a686890c8a)) (q (w 0xc841ab835510f2 0x11f20b6c2c9020a 0x21e434686890c8a 0x65e164810510ce) (w 0x2a542038cc10721 0xb24082841d035e 0x52c0f282d68333 0x66616481050332))) (q (q (w 0x6620f2c0a30e01 0x5b4519819706b6 0x1c0a0cbc30505fa 0x1aec0f281970146) (w 0xbf418282f902da 0x62c00585670212 0x2d2005c04b00ca 0x2c10d8a3b124a)) (q (w 0x2494295400b8096 0x2e025800b0f62 0x28c06582770d45 0x61409887968097) (w 0x19661b84990996 0x18042e4853905e5 0x7a418d83591a82 0x4540a5893f106e)))))) (q (q (q (q (q (w 0xa9c3ca80e101ce 0x19438d82270f2e 0x159c27287bb0fc2 0x32a032c3030fbe) (w 0x2d637d80650636 0x1c6c417804b0df5 0x1eac03280171606 0x139402c404b8016)) (q (w 0x1494088833680b3 0x1bea05ac31b016a 0x1c6c05a86bb0146 0x19402582f900b2) (w 0x309a025c00b0f56 0x25044298bd91852 0x16dc6ba8519028a 0x1e5445e81c50052))) (q (q (w 0x1e5c15383ef00b3 0x1f84303871b00ee 0x1f7c3ed83ab0f76 0x14341b1823e80cb) (w 0xd3417986030972 0x128c3cb86fb09da 0x1940a48ceb105e 0xeac2b386070bd2)) (q (w 0x19618187df0fb6 0xb7c16e81110999 0x1eac008835f0636 0x16345b640778756) (w 0x28e225829509fe 0x35d43008bd918d1 0x250422486610b7a 0x1f84663859d0146)))) (q (q (q (w 0x2d667583ab0f76 0x170400a81e313c1 0xa4437d8941010a 0x1c6c05a835d0512) (w 0x17a403b879719d6 0x1eac03287df0c0e 0x159c005804b0fb6 0x167c3a9843c802b)) (q (w 0x2a4c13985170b0e 0x1043ee40778756 0x19400a82fd00ee 0x1eec3ef804b0fb6) (w 0x159c00587ab0fc2 0x5626a86168017 0xda414d80330c2d 0x12e00b83610682))) (q (q (w 0x77a032c07113ad 0x2a2c00540718102 0x4140c181528017 0x326419740778592) (w 0xe4205ac3d9057e 0x25b2065c4bb0bfa 0x1a2084c91d0702 0xcc6b141159476)) (q (w 0xc1c0d9413186de 0x5163ca887507b2 0x153c12e806105c1 0x312a030c1f506f2) (w 0x8f411a804d809a 0x14bc01e86270322 0x37c07281c104b6 0x123c51c888f0606))))) (q (q (q (q (w 0x146c0828713054e 0x34ec104800b06f2 0x1c7a0b6c00b06f2 0x5b42b38b0312ca) (w 0x60e1bc83e882db 0x159c47a89650f35 0x5b6005816d0306 0x3a4024808d07e1)) (q (w 0x14c428d8b030e2a 0x2363c882a7020a 0x3a646c82b10f5d 0x236005816d011a) (w 0x189c11e81b90099 0x12e412d852f007a 0x2c45a4810901ca 0x223c1818a390382))) (q (q (w 0x414005851b06f2 0x315c1538a3b0fda 0x136046827b0bd2 0x134058c9650fd1) (w 0x17a40468c570ace 0x50c20b404d9476 0x426026808d8016 0x126409b84cb02cd)) (q (w 0x184005416d986e 0x42462b85670162 0x1362f48a3b009a 0x132a058c3890561) (w 0x4b40b14109824e 0x4b63148850824f 0x13408aca170229 0x25414e80cc809b)))) (q (q (q (w 0x62e0268040830b 0x7dc03d814118cd 0x2ffc30b4197877e 0x2a7c0cb86fe8333) (w 0x6620d9c0df0bf2 0x13a20ccc299039a 0x1c7c0d9819917fe 0x136c3d7419989b6)) (q (w 0x10458184e50332 0x666026800b002e 0x136a0d9c37b0015 0x6640c587e9009a) (w 0x31ea026c1151476 0x1aa08ac8790c76 0x2145cc418b875a 0x1c2c4db86fb01be))) (q (q (w 0x5b403087dd0b0e 0x2c02682d10f56 0x123c187820482db 0x2040c981a90152) (w 0x17d409f813903be 0x1bec2f484a3169a 0xd342768303105e 0x1340b6871b011a)) (q (w 0x2344ec87aa811b 0x198a046c04d002e 0x47c67b85d117a2 0xc0c2c3868b1362) (w 0x8f401e8626823f 0x1f8412d805d0a5e 0x1f7406f81c106a6 0x28e401485b70972))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c3f08303038a 0xde415387930f76 0xc0c0e2811f0fba 0x5243dd87e10a62) (w 0x2a2c3d5405d8fb6 0x2c581805d0273 0x176026808d0f2e 0x10640b882b303bd)) (q (w 0x6412d87cb012e 0x5ac1bc8d3b091e 0xa2c31c416d832e 0x312425f82b90d8a) (w 0xe1467b8d4b0bde 0x2c242c3868b1362 0x5ac11f816d0fba 0x28e441780df0df6))) (q (q (w 0x1eec3f083530606 0x1c6c00585670272 0x134046879700ba 0x1e4c08f81b88273) (w 0x2fdc3d5416d854e 0x120407784cf02da 0x30d45e880510ba2 0x39c070893f04ce)) (q (w 0x3194257811b0636 0x17438d81390fb6 0x14c40468797054e 0x1343dd87e10016) (w 0x29c14b828680bb 0x2362d781f1069e 0x11cc30b84e903a9 0x1c2c37d8197011a)))) (q (q (q (w 0x17400b80410fba 0x52053c04d0016 0x2c00b84ed17fe 0x12cc07140ef80ba) (w 0x185c274829d012a 0x1bec04684ed0036 0x3bc38d811b066e 0x1f6c02e800b002e)) (q (w 0x1340d98797014e 0x29c02587aa814f 0x1a22025c05d009a 0x165c3408635030e) (w 0x17626f8790809b 0x29e60e8c490bfd 0x20da038c07b00e1 0x26c40a580e70372))) (q (q (w 0x23941818a39111e 0x3be04188ae81c7 0xc944cf842f19b5 0x21b209cc04b0926) (w 0x52c41b416d83ae 0x31244c54199971e 0x636314818c8353 0x12c21d8d390025)) (q (w 0x4e4249884f002e 0x289449f41398096 0x4e627c81388367 0x132a0eac0ff03bd) (w 0x1e920f2c1a702e2 0x7a63dc87090802 0x7ae307890d0c29 0xf9a0f6c1f51399))))) (q (q (q (q (w 0x16842e341f18cda 0x254351846883ff 0xeca102c017011e 0x286c105407b80f6) (w 0x77a104c5e30ff6 0x109464f422182e2 0x125c2388b9f0f2e 0x142c5e0807e844f)) (q (w 0x89c3f3862509ca 0x12e42ef83a3092e 0x5f41dd86f280ff 0x14345cf87130072) (w 0x89e2dd849709ce 0x89c39088f50f39 0x1e92113c03f0b76 0x1a7439485bb1046))) (q (q (w 0x89e11384970606 0x59c0b4813503a9 0x125c113812b0996 0x21ea03fc4b900fe) (w 0x12e4303862d003a 0x1f94249872706a6 0x82200ec07f0606 0x744078d4702ca)) (q (w 0x1fc3f284930606 0xbc0608070803b 0x5c0a3829d030a 0x29404781de805f) (w 0x62060c0710df2 0x1ccc06080cd012e 0x23d43d140c180e2 0x1c1c0b58732819b)))) (q (q (q (w 0x12e42738511105e 0x1fc31683030e4e 0x332095c60706a6 0x20bc3838733005e) (w 0x13940b583030e4e 0x3340fa8bdc826b 0x203c00e8727026a 0x76581807f0256)) (q (w 0x188203fc2971805 0xebc13840cd850a 0xb41ca412b8752 0x23c040808a805b) (w 0x341209ac0171766 0x39c1604147862a 0x31220b4c395005a 0x27da0eac58703fe))) (q (q (w 0x2604401884f0026 0x5c24984a5094e 0x131c4bc84888027 0x7fe249850d0216) (w 0x4c0ea83fd13ee 0x11742f687d3100e 0x12e4249850d088a 0x178c3fd8a1b002e)) (q (w 0x1dcc65c401389ce 0x171c2fe882283ab 0x289445d42098b36 0x106c1dc8c830a9e) (w 0x26b42e34227854e 0x180419a82ff060e 0x5d4159852f0b0a 0x200c1bc822703aa)))))) (q (q (q (q (q (w 0x12e401081d70412 0x1f942f687d3100e 0x12420eac80f0026 0x51c577422d8772) (w 0x77c0b8814788b6 0x8b6116827f077e 0x29a4104880306f2 0x743db84b903aa)) (q (w 0x5c40780130fca 0x69c010822083ab 0x54c0cb8111144a 0x19b457881b11006) (w 0x320c1f38845040e 0x111422584470e0e 0x201c25c847103aa 0x12f425d80eb0fa6))) (q (q (w 0x1edc40780130fca 0x359a0d3c017003a 0x50c47e89ef0536 0x1edc0d387a307be) (w 0x103a0d3c017003a 0x66e0cd84510566 0x2040ba808b031d 0x75c0cd8733011e)) (q (w 0xcc1b44081802e 0x1804420823b05f2 0xacc5e185850b26 0x340b9817515fa) (w 0x14342428147002e 0x201c113827f0102 0x4c3f285ed0fa6 0x1edc1a28553101e)))) (q (q (q (w 0x340d384b9003a 0x8b2040c0170042 0x7b43d1808114d2 0x743db84b9068a) (w 0x5c39381a70aa6 0x77c43882128103 0x2f24622854b0772 0x1f92045c1f5078a)) (q (w 0x2043fd81478162 0x4e273880f0026 0x22a040c38b0799 0x2a2c009408b86f2) (w 0x135a009c01d0f6e 0x92c064418f8752 0x5c482820706d2 0x66e2d189ac8193))) (q (q (w 0x69e00b81f51821 0x6fc285842f1a4d 0x94a0dfc497007e 0x75600b89a50536) (w 0x4c31584e7037d 0x177407441bf8972 0x740df85df0f56 0x20c18c40138026)) (q (w 0x3a65918012803b 0x3fc61983190585 0x1f4009849901d2 0x28d43d140138026) (w 0x5c6b3809e80fb 0xbfc1838688813f 0x4c2f182ec81d3 0x203c272818c837f))))) (q (q (q (q (w 0x19d20c6c493037e 0x54c17581b10cd6 0x6fe15380eb07e2 0x82608985770a3d) (w 0x6fe075841d037e 0x6fc03a820902a9 0x1f4c07588f3083a 0x1f43f287270026)) (q (w 0x285c3db818d101e 0x5c11d418d8f6e 0x82600b8840837f 0x13a2109c01711d1) (w 0x5c4b74221802e 0x8b600b8256844f 0xd0a018c0170061 0x5c30b4231802e))) (q (q (w 0x8de00b82ca846b 0x27da11cc01713c5 0x5c5c1423b802e 0x37600b80dc8497) (w 0xc32103c017040d 0x5c2344253802e 0x97600b842684af 0x52098c0170261)) (q (w 0x243c3f24015802e 0x178c45187fa802f 0x1c9c0c68013002e 0x636104836a802f) (w 0x59c0b180f50995 0x5e581801681eb 0x59e12b829b06d1 0x636109829b0319)))) (q (q (q (w 0x5a109ca350f39 0x158c3fa4261892e 0x23cc3dc42658aba 0x228c3fe426d8f5e) (w 0x1e72137c26d115a 0x177c00b42718dae 0x26ac6a88d5a84eb 0xe401f84710406)) (q (w 0x1ff201cc8f30c56 0x4c213bc7e711de 0xe413b41d583aa 0x229c13b40398bba) (w 0xe42ee826d0606 0x1ca447988088073 0x5c13080130072 0x98400b861b04ea))) (q (q (w 0x9861a487f48073 0x3462ee80d104dd 0x344272862503c1 0x5c24d803f0026) (w 0xd142c040138072 0x4c3f8811b1006 0x63406e8130802f 0x3460b5873e8073)) (q (w 0x205418d843f06d9 0x1c1c35f89d683c3 0x31242688a8c84db 0x1fc41368405071a) (w 0x14c43e988070026 0x4c3f8842d002e 0x144422780d0802f 0xa8406281e1099e))))))) (q (q (q (q (q (q (w 0x3040508b4281a3 0x92a0f0c94d05e2 0x81c0f080c902fe 0xa8406885010a12) (w 0x178c3fd8a1b002e 0x203c25c84a308ba 0x1f92064c0130e4e 0x1fc408d85e30792)) (q (w 0x5c43e540d18026 0x3f6060873f01fa 0x5c1508b9d02d6 0x286c3fd84b908ba) (w 0x32406887fb028e 0x5e40787b70e4e 0x152c11585b104b9 0x3261bc81f5178e))) (q (q (w 0x32440183450659 0x34640780130fe2 0x7d40a3c33905b9 0x1fec631880302e3) (w 0x203c00b87a301a2 0x5e00987b70fe2 0x6fc1fc81731971 0x89c1b4829b046e)) (q (w 0x29643fd40d18672 0x1f9440785e302e7 0x21f20bfc0170606 0x18b425c817f08ba) (w 0x1c9c009830306a6 0x3243d14017802e 0x1e8c08d800882ff 0x203c3f883790192)))) (q (q (q (w 0x17b400b86028013 0x3192103c80f03c3 0x8de18384d314ea 0x1f4c06487a30012) (w 0x1edc40787f1100e 0x1c9c3fd80131006 0x17b400b88f1040e 0x17b400b856d101e)) (q (w 0x24cc3f24009901e 0x92e08d8c18840f 0x134440a8535043d 0x1fec125817e84bb) (w 0x1edc00b872711e6 0x1fc4004880f1006 0x112452840098026 0x1344621823712ae))) (q (q (w 0x3420bfc2ff09a6 0x132463884cf04be 0x17b410f882c846f 0x4c11b87f08497) (w 0x5fc3d1824b040e 0xd1445382ff060e 0x1fc440387d318e2 0x14c43db87270026)) (q (w 0x2640780170012 0x24407830303c1 0x5e54587b68013 0x164c20c417f8012) (w 0x1d140dc409d813a 0x6e615388070f26 0x1e4c0e188c10d11 0xe6440387d30372))))) (q (q (q (q (w 0xa9c0a980e101ce 0x1fc408d8b8f0642 0x10620dcc7a30026 0xa74313859508da) (w 0x1cfc04b85e301fa 0x254204bc17d0992 0xef41788317049a 0x16b405489590886)) (q (w 0x1c1c0be8d65012e 0x13b440181b9035a 0x241a98d390992 0x28e2054c17f0e4e) (w 0x2e4426c86cb0c66 0x43c07ec3b50606 0x5f428680970836 0x1f4c0dc81ad0e0e))) (q (q (w 0x1e8c1a984c90236 0x181c69c80130fe2 0x5fc39380a909da 0x30438340978012) (w 0x2384054c2890522 0x1cfa087c88d1a72 0x8e42d683f90126 0x30414e85950062)) (q (w 0x34e4383817d0bc6 0x1c9c0d684c9111a 0x24276809702fe 0x5fc04b8009021e) (w 0x24431340319006 0xc4c0be810b011e 0x10a427684c91a72 0x5fc1a987270756)))) (q (q (q (w 0x14c41a280130fe2 0xc600480970062 0x1434383891f0e65 0x12e418184a3105e) (w 0x1c9c487800909da 0x4c01887e502fe 0xc62f68d108013 0x3312048c29b037d)) (q (w 0x24e083849f0e6a 0x8241b2817903cd 0x25e0d581a501ba 0x59c10483650981) (w 0x16e02d80ab044e 0x82412783790d49 0x16c0d580970636 0x16e07f8c3302b6))) (q (q (w 0x86410883791071 0x26c14d809e812f 0xa8401983670322 0x57c39a81d7012e) (w 0x141432d84cb00b6 0xe400987f10a02 0x24545880f0bda 0x3bc39a405b8f6e)) (q (w 0x1fea04bc00901ea 0x24c3f2805b0162 0x200a02dc0970012 0x1a9c56f40938f7a) (w 0xd4c316898d0a2a 0xdcc264849f00b6 0x286c3e040978012 0x1ccc2f187070ff6)))))) (q (q (q (q (q (w 0x127c69c84ed0a1a 0x16c04b80090992 0x2a45028cb0812f 0x13b432d822d02ea) (w 0x1f4c0a48281101e 0x16c00987f1100e 0x2404b87e50f46 0x131c208838e8137)) (q (w 0x75c41b831b12ce 0x9f404d81110e6a 0x13b432d84cb0a22 0x1f4c0a48281101e) (w 0x16c00987f1100e 0x2404b87e50f46 0x27e1a487fa8137 0x1f9402d83030136))) (q (q (w 0x287c41b409b812e 0x3552055c303054e 0x6fc054863b047a 0x200c34b8931180e) (w 0x2df425885b30882 0x39407680ab0636 0x123c26189530612 0x13b4229809b0972)) (q (w 0x240a48281101e 0x1fc418188070fa6 0x1f943d1805b0026 0x2a4658409b812e) (w 0x44413e822d02ea 0x26c282865b106e 0x524140880f09da 0x1fc440387d30012)))) (q (q (q (w 0x1f943d1805b0026 0x25cc49b40a9812e 0x75c04c823d0086 0x2b405781df037e) (w 0xc74190831b0836 0x2f0c04e82568087 0x1a242a18a388133 0x189c3ea823d008a)) (q (w 0x1cfc04c803d0566 0x205c55281ab0086 0x13b432d84cb08a6 0x9f412d831d0642) (w 0x203c28480a90636 0x201c3e981490502 0x243d187e50fe2 0x4c04b809b0a0a))) (q (q (w 0x188a01ec05b06a6 0x13b450088030b5a 0x240a48281101e 0x4c3f888070fa6) (w 0x25c3f287a300b6 0x19dc0b582b28087 0x10c35481d706f2 0x9f401e81110e6a)) (q (w 0x132c22980a90636 0x13b404d85050cb6 0x1f4c0a48281101e 0x16c00987f1100e) (w 0x2404b87e50f46 0x266181809e807b 0x10c2638415071d 0x1cd441b81d70636))))) (q (q (q (q (w 0x132c13e81610222 0x203c276865b0a1a 0x1f4c00481490502 0x26401e87f1100e) (w 0x4c02d80970fca 0x7940b0409b8f46 0x2740888042813b 0x37c07280ab0636)) (q (w 0x26c25c848f12a6 0x13b404c851b007a 0x1f941818281101e 0x1fc440387d3012e) (w 0x4c02d87a30292 0x141407a403d8012 0x31c426780d103aa 0xb6c407880303de))) (q (q (w 0xce40978a8b07b6 0x4c3f88009007a 0x8541bc80928087 0xc6c118817303a2) (w 0x57c619801f05b6 0x4bc00987f10606 0xad202dc03d0012 0x3d402d84cb02ba)) (q (w 0x16e004803d025e 0x203a049c3a50929 0x10c3db8a0900b6 0x832004c009007a) (w 0x1574196403d8aba 0x16e23c871c8087 0x21fc27683410199 0x166c23540978222)))) (q (q (q (w 0x26e0be8aac8133 0xe7204ec0bb0d2d 0x7e44681df003e 0xa8409a80710599) (w 0x189a04fc88d003e 0x77a04ec1bf013a 0x167466340a9827e 0xeac5cf80fd18ca)) (q (w 0x18ac01c40ab8aba 0x2400987ad0073 0x2be3158130815b 0x189a05dc5df0011) (w 0x67c42c40c1830a 0x3462aa8964819b 0x33206ec0df024d 0x22066c859027e))) (q (q (w 0x39605d87ab0072 0x75418d8c650f39 0x108c3d8862b015e 0xe43c840af807e) (w 0x2b400480af156a 0x18ac0ea40e581ca 0x358402187b881db 0x2b405780e501da)) (q (w 0x3fc36640438012 0x1c5425080f5024e 0x10e02180090072 0x244e085dd0fd1) (w 0x1f6c23c871d0086 0x892056c0130176 0xfc3ef87bb0156 0x1e5c2ee839e8157)))))))) (q (q (q (q (q (q (w 0x2ec00480130156 0x1fd2009c0ad0086 0x2ae01f89c10bba 0x2be2ae8c8d057d) (w 0x1bca072c3030b36 0x20bc31280870136 0xc0c0728ab50f4a 0x21e48784b901d6)) (q (w 0x166c0758303015d 0x2be22383d48137 0x26c6b080d10811 0x4c05580870156) (w 0x4e05680430012 0x1e5c25080dd1471 0x2ec00482830e36 0x982043c0130086))) (q (q (w 0x26e181803f0bba 0x1c7c18482731905 0x3e451c85430bba 0x3d2055c453180e) (w 0x114c05584a112d6 0x34f407a40ab8756 0x2aa05dc7130942 0x2ae22982a71816)) (q (w 0x4a409984cb115d 0x194c38f84a101ea 0x26c05580bb0bba 0x10c0568013010e) (w 0x178c38f40098012 0x1a2433181b28027 0x32b2021c2c9020a 0xa40708ad5048e)))) (q (q (q (w 0x2415388bd057e 0x5a2043c2c9020a 0x161c2fe8b370342 0x2bc413c81b11a2e) (w 0xb2408280770bda 0x19ac34486b1010e 0x5dc2cd83110d1a 0x1d2400482a70abe)) (q (w 0x5dc16481050d12 0xc442af8583054e 0x1fa203bc0090b36 0x1eb43f587990192) (w 0x1b402783d4810f 0x22e04580c8809f 0x26e3d8809f0e01 0x2ae1ec8609030d))) (q (q (w 0x2b600181250a65 0x12bc08d88790861 0x11645ec40bb854e 0x24b424084470892) (w 0x24fc13383ed07aa 0x46c63280e102a2 0x3260048567095e 0x11fa068cc7d0361)) (q (w 0xdfc5668459090e 0x319421a892d1386 0xeac00485670236 0x3961d58c4081bb) (w 0x1ec203dc07b03bd 0x62400c405d80ba 0x36402140ed82fa 0x121c43c8949006e))))) (q (q (q (q (w 0xfac0a940ef8bda 0x3fe2678d6481fb 0x168c06b885f088a 0x69c46f410b8bda) (w 0xbe418a85e30186 0x3f406f84c911c6 0x3f624980ef04e2 0x8ec0b280db098d)) (q (w 0x1324273886319b6 0x3f406dc805109e 0x22c52a40fd8926 0x159c07e81050f8e) (w 0x132451b40fd8012 0x17a407e862d0926 0x1940d840fd8012 0x1a34021866b0056))) (q (q (w 0x2d1c2b383d9083a 0x10e00485ed006e 0x924028806b03e5 0x52c49f82d3186a) (w 0xdc02180e701c2 0x2415385670bda 0x14624980db0087 0x133c59e83a5133d)) (q (w 0x87c33588150362 0x2fa035c5670d1a 0x29641c082a9166e 0x42c03582ff0156) (w 0x242b385ed090e 0x1ae24980fd00a2 0x9c403581ed0f49 0x14623380fd00a2)))) (q (q (q (w 0x1c2427384b70475 0x229c25c8a3680d7 0xc0c0d6862d00d6 0x242f4805106a6) (w 0x2952028c0fd0926 0x242b380510bc6 0xbe468189f080a3 0xce452c85870dfa)) (q (w 0x243d68087013e 0x217a035c7990fe6 0x16fc347878b0d86 0xe0c45386b30762) (w 0x83c45c88e11522 0x21e2f684870606 0x1efc22e80ef00d6 0x10a055c0510fe6))) (q (q (w 0x1efc03580438486 0xc0c0ce406b8fe6 0x1443f980ab00d6 0x72c57685da80a3) (w 0x28b415589bd08ae 0x54c0ac806d00e6 0x17b424380eb0162 0x2ae0f6879680d7)) (q (w 0x3bc02e821300d6 0x165c3dd40bf80a2 0x3bc035808681b7 0x1ae02880db017e) (w 0xfa402e808b0f49 0x1ff403983790092 0x1f9c07580b102b2 0x14406d806b100a)))))) (q (q (q (w 0x1e2c4b9804c80d7 0x2cf404080d7009e 0x17b424385670896 0x13600480eb07b2) (w 0x168c1fb8d5710bd 0x6c433382a914d6 0x3ac1fd80b1009a 0x242f684870ace)) (q (w 0x36c02182130156 0x14406d804300ba 0x8fc55b404d80d6 0xc421286fb094a) (w 0xd6418f83f7072e 0x484254862d0706 0x1341a98303035a 0x159c2f485ed090e))) (q (w 0x1ac004805101b6 0x6c422381f0809b 0xac032808119be 0x1ee404587a50092) (w 0x2c43fe837907d2 0x13440287e707f6 0x14406d856700d6 0x498012))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1324114371378864147),(3,16644776003),(4,983093),(5,140203169316985),(7,125354191388688),(8,100609676443681),(9,117108189724696),(10,140199410737204),(11,140204376522816),(12,14631420108),(13,1148539960636350516),(14,9150553418602596343928),(15,117110941868164),(17,12953542708),(19,486445941138726917),(21,37936842579973),(22,11953940565911115702309),(23,8486502191235130122385),(24,38387305887878253908607036),(25,12953460911),(26,972868239490187410),(27,572024226576769071),(28,2040001),(29,66527433515093),(30,572013783363805209),(31,2040039),(32,1876020),(33,314468810276139436349789052953),(35,117660697215062),(36,76774722122918289067122713),(37,17114497145),(40,76774648335941994228916249),(41,860288144343244824),(42,1144040764491153476),(44,94294077235617487406527431607962034909553491557154822),(45,117655797940248),(46,968379479846551606),(47,125354057506916),(48,1148544913942167735),(49,572014334193565743),(52,963886881442832470),(55,120950641336337),(56,9799082121),(59,314468810313023917297953505305),(60,10847144912743133528070),(61,7305734894393962406020),(62,1117010918040862774),(63,96216999362696),(65,10268778629),(66,10268844169),(67,38387305860846759667212320),(68,959379433189441681),(69,1144041314314625207),(70,140203236122769),(72,106115355779246),(73,127008962437191),(75,1153061707776008215),(76,4685941425714160517175),(77,8486461641239183228944),(78,36890539488570624433522757761401757749),(79,117110941868177),(81,262474723499178890732633514001),(82,981881485521911943),(83,2474721398734360981786098636742722),(84,100615448576132),(86,84023517546420924298870789),(87,57179906818056),(88,6778691637),(90,20937491126553072411074072443735080980),(91,100615448461398),(92,38387305887879353286017086),(93,30830818430909684950237209),(94,69825901109295),(96,544756488512403618446007402549),(97,8523710524),(98,140752254001297),(99,468429891147636781),(100,2555846084179257404945317226618905),(101,2109625642538528062230916692836396),(102,17114259588),(103,7181353014),(104,19949637355511500586926084),(105,311992928795593608199726792726),(107,572024229865324591),(108,4685770264736782557190),(110,32040334640916312453718041),(113,36876148500754032159367193),(114,77380661150554969770483734),(116,1783483730649063470),(118,981897978196328583),(121,10268893316),(122,14496768150),(123,972895727280873524),(124,548888),(125,4685972954210288287802),(127,118761551691871),(128,10268876852),(129,14497259673),(130,1491011),(131,14295441541),(132,10268893321),(134,14295408692),(138,2150098845719521160876837925175300),(139,14351864157159685283844),(142,14647106643980540108804),(143,262474119663534943117299327022),(144,69823350947893),(149,2150190460838805019495259122638869),(150,17114579137),(156,17114521721),(157,314468809981099632956199591980),(162,32040223816329534690721796),(163,12953510054),(178,14295408774),(181,219),(182,1031441422388101253),(184,15503728823),(187,4685941425712012869679),(189,4686017986907825692697),(190,14631444625),(192,117662039179350),(193,8523427133102087381017),(194,114360820310152),(197,57180443254791),(198,17181450428),(199,12913184774591148113991),(201,698140965102223493),(202,120960574783641),(203,127008022601863),(204,2398355982999265419285),(205,314470321581109520909419888684),(208,2454434036463525772744501475090452),(209,38085258954455229361668140),(212,17614096569011967423942338921942630446),(215,3837386684827752177684),(218,574473998380472134501881274390),(219,218259904036963),(221,18279035134983241956561063680070262828),(222,12953264180),(226,262469584900340221157644345391),(227,1315079681447600132),(228,1144031967324389497),(229,1315106069726666756),(230,11611185204),(231,120410818969748),(233,11074052148),(236,11610923060),(237,15503704247),(238,69825901289551),(239,9798992004),(244,9371914332637864837136),(245,38387453479834795056046100),(247,12282355879),(250,15503646887),(251,15503515783),(252,127005875363990),(253,127006345191559),(254,3173222820734921252885),(255,8191345278856858271877),(256,81922609545268),(257,125359291662422),(258,1148539960837677197),(260,12953575596),(261,7969952787933996818492),(263,1819524075560116277),(264,96768164659336),(267,314473344043291067313958699063),(269,1035945576267456614),(271,32038895686787773938122796),(272,12685000756),(276,1806001728584532012),(279,14429905031),(280,12819292332),(281,1121513963482955838),(282,140199410892852),(284,999899734134145169),(285,122060287959172),(289,69823350890549),(296,67077189246984),(297,9408830365177337749556),(298,7896161326732369788982),(300,1744948),(302,314468809870405647268491739180),(305,468430989786751023),(306,15436906601),(308,69822545502228),(309,33551602663448636805144582),(313,56631627538511),(316,4685968450061979156546),(317,963886880704634934),(322,16040902799),(330,59380607754257),(331,11879702673),(332,103365100077108),(333,12953460909),(335,12885778485),(336,12953460881),(338,130857387729079),(340,14499618278475347378220),(347,1026900438627156068),(348,59380607868976),(350,10268778631),(355,4685941425715099918383),(360,140203236270263),(364,144297005566886927377303426181736335294473),(370,8412399911279933227032),(371,33539064520726),(376,990909028627521670),(377,77077212210552893074104390),(379,262470492037476332793661702193),(389,2150192940043761667114563650568236),(392,69826370822199),(405,106115489062961),(406,824228557777330263),(408,122060220317767),(409,1842030526073380910),(411,35735805804561),(413,9372063008604333727829),(414,2039860),(415,136903559790678),(424,4685968448962333286466),(432,12953559092),(440,1121502418611003493),(442,117572721907933608275197996),(443,572024230133956655),(444,15638257893),(447,67625804152854),(449,69823350931503),(451,38387859384786503334289452),(457,6752183940747769995334),(461,1117010369560313872),(463,9187505487084369928276),(464,125358017388676),(465,116556286443604),(475,12027736550504854511622),(480,126458200178887),(481,66527232106504),(492,3959857172),(499,15053020595190753755202),(503,468430991934283783),(506,468430992672546863),(509,696397),(511,97926828761958441661038596),(513,69825968316486),(515,3911124121526621863942),(521,1144040764490956892),(526,30238247649287),(527,8053940326),(528,8523489359),(534,8523538511),(537,1144031960344739900),(539,2576128488644642345655807771099182),(540,2150183033198864486649485104529412),(559,2576138398512259912545276376047660),(569,14429610036),(570,2576128489249031441465229621706796),(573,127006546518169),(579,8187715629),(582,1148539962515472529),(583,1810638),(586,127008962560183),(590,32039965719555534494482498),(596,549496334311759905),(597,52232909922324),(598,982956431453477415030522044420),(599,3763527634444456501268),(601,96766755176583),(610,140750441922705),(611,8117508758017712226437),(621,6778691636),(622,67074571878445),(634,21103644621062941758269227314788532230),(639,11953981109303415275590),(652,57180846399558),(658,1148544363246633110),(673,14647097636781151133702),(675,314468810239354050538023518274),(705,495453140528062471),(731,262471095836199761865907412996),(732,139654017433791),(757,50581897388052),(782,140203706228926),(783,84122706968628),(787,8117432178128591093813),(791,1751936540138848260),(795,7231862344207974834228),(796,1751958533056086060),(797,1823994134176776196),(802,14942245541958624911366),(803,10000318516),(808,3186967),(810,3252503),(811,118757524570164),(812,262470492037476332793191841836),(813,122060555886739),(814,7248248883),(822,3350817),(824,3219749),(830,3252519),(834,1769972931565568044),(835,57180980633668),(836,1783483730447679532),(837,6778429485),(838,1819512527466643500),(842,3285297),(847,572014334193483838),(857,3318085),(861,35738288857105),(862,14610298737421724516418),(863,1116971880478351369),(864,468421095188398085),(868,3318109),(872,3318111),(873,69825901404230),(875,14430150839),(883,1144034166146474110),(886,869299743658180662),(901,6778527761),(907,6778691661),(921,1117012568382251128),(924,999903583162998919),(935,7896134314484615553175),(939,57181383303245),(965,8523472967),(970,32989040254996),(1024,572024230267854903),(1032,56631157776466),(1034,8523595838),(1046,69827176489022),(1047,35738154639377),(1051,34088551882774),(1058,32040039506532928642973762),(1066,106115690905654),(1071,8523726942),(1076,8523726910),(1079,69825297129527),(1082,30240126828564),(1087,140200685781134),(1089,468429890140667909),(1090,84122639433780),(1094,14295687315),(1095,35737819324452),(1098,571992890495148049),(1099,69825901379671),(1107,8523579452),(1109,8412404431376664789092),(1116,67077457584181),(1118,32989040255012),(1128,8523710556),(1135,125356540272694),(1138,8187813933),(1139,69823350931511),(1142,83015275585544),(1144,8188108892),(1145,8523653212),(1157,262470492369517728866528059396),(1162,3984965149814021333013),(1165,6174695484),(1168,35738288914449),(1170,66527366520917),(1171,12752224443),(1184,31435871731116694447521808),(1185,2576128491667288936085707815362606),(1186,391851654649405462),(1190,120960574783635),(1193,50581561843732),(1195,4021795574920528740398),(1209,262471398990104467996261335084),(1210,1472713363241877508),(1213,4058752127208035762198),(1215,936845491261546632),(1225,495453140528439334),(1240,8188108860),(1241,66527634972742),(1242,57181383196708),(1243,59377990410260),(1249,56631157776406),(1255,56630687973398),(1259,57179168186376),(1269,572023680378134576),(1272,66527701630993),(1280,56630687997974),(1287,1026920778719633462),(1288,1026937271394050132),(1296,127008492937351),(1300,7181500464),(1302,25994340335139282386731012),(1306,14429986999),(1308,35737819324436),(1309,8120885333),(1311,69825968529475),(1312,66527366406229),(1316,1787965337627672585),(1317,7181500496),(1319,126459139006569),(1322,15301673027),(1323,876604),(1324,8523653180),(1326,32038895677780574549164076),(1329,876636),(1330,3911164658871674519556),(1332,1117010915222388856),(1334,1153061707238989974),(1335,109408386940936),(1337,58830852235300),(1338,2576128490155799620174094440783916),(1348,468429892825489444),(1349,2089153),(1359,35735805788177),(1369,8214690354359640390107274043138069),(1371,1153043564357214268),(1373,8523669566),(1376,139654017458350),(1378,57181383442509),(1379,67077189247046),(1382,6913015887),(1388,62871226962398830050476096),(1400,8523669598),(1402,60480119676976),(1408,14497276057),(1409,1761433),(1412,468429891147669557),(1418,56630687506451),(1420,9371981942711529709673),(1424,118757524668551),(1430,32039153918684608174850087),(1434,1144014920800567422),(1438,57179302469649),(1439,59380540940324),(1441,122060489080974),(1443,69822679785517),(1445,2576128490156020990115675969634350),(1452,549493036112338997),(1454,571992890495352854),(1455,1076482369484349590),(1457,14026743875),(1459,7248289851),(1460,66527702065219),(1465,5839020054),(1467,468422194498838549),(1470,140754603065534),(1475,17593863929873),(1480,6376087612),(1482,60480119382033),(1487,69825901109303),(1490,12818833511),(1494,6308945987),(1499,69825766891573),(1506,104465886920857),(1507,1144041864204501158),(1514,98531291680774055686422596),(1515,9371914347487110922366),(1519,106115154411670),(1524,15089819494550314680345),(1529,9371513495230343659596),(1530,12752183319),(1548,69825095983126),(1551,69826371084375),(1553,2576128491667288936085707345477676),(1557,1076481271717822671),(1572,32039965719555534293139522),(1575,572024230133956687),(1579,1117010369560707136),(1585,69825901404247),(1594,1463728156904374316),(1595,382835107062530056),(1596,38085258972461381534007340),(1599,2190762708593444324258790280577090),(1600,1026926276277772352),(1605,11990775497364351410180),(1609,2150170654704944627616125928456236),(1613,1315079681447600149),(1624,35738289086512),(1629,262470492037476332793661726766),(1631,69825901404208),(1632,7248502869),(1633,14698070158),(1634,118761551241366),(1640,247613398103503846055725809668),(1645,14430150864),(1648,6778740821),(1649,69825901322327),(1651,25994340362177373765050388),(1652,382819713698390024),(1653,4649047937566741291033),(1654,69826370871355),(1655,67076987985997),(1657,7248535643),(1659,7248240693),(1660,14429962423),(1663,14647106646730057334788),(1664,990910679573037189),(1665,106115624304689),(1675,67077592121421),(1677,57181382934533),(1682,59380540940373),(1684,14905446625006944878609),(1692,17114554581),(1694,83020040822869),(1701,59379802447925),(1707,262472003489939295253937274900),(1710,8187912261),(1717,468430990793498671),(1722,51133398310982),(1725,423386199232225349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2c43d681830fd1 0x1243f587db00d2 0xa4a024c00900a2 0x112c26b86cf0d2a) (w 0x292c51488b910be 0x88c1f2857b1016 0x15e42bf83e1043a 0x12600485670092)) (q (w 0x200434f85f3031d 0x14f2026c59b0646 0x20b2027c53b165a 0x175c2e782bf06ae) (w 0x159c0f5804d009e 0x24676868d0da2 0x1b4c1ff404d8b36 0x3840a8863b075e))) (q (q (w 0x1acc02680eb01ce 0x2467685670d1a 0x7bc16e404d8b36 0x18c1e58d6a80a3) (w 0x339c1818077043e 0x2aec2b383d902b2 0x19600485ed090e 0x4ac21082d907a9)) (q (w 0x17b468b8af1108a 0x159c2cd82790b0e 0x1ae07080eb0012 0xebc1e58a2d02ad) (w 0xbfc10f80631ad6 0x21c03b806b1722 0x19407580e701c2 0x121c5788abb0ace)))) (q (q (q (w 0x72a032c0090bda 0x19943388651015a 0xebc0d882c10cce 0xfd46b5844b0bae) (w 0x2aec03b821f00c6 0x9e42c385ed090e 0xf642b380650b36 0x2f402640818012)) (q (w 0x13603285ed090e 0x35ac22583af01a1 0x2e4417f821f00c6 0x20407380e100d6) (w 0x121c032804d00ee 0x28fc55d8af10bda 0x72a026c0090ace 0x336c33787e70162))) (q (q (w 0x7a43738875022e 0x1cc181830702d6 0x5640a98ce70e12 0x18e3eb87f3170e) (w 0x102c2f181ff0741 0x124c66d84c908de 0x18c06f80eb0fce 0x152031c7f309ce)) (q (w 0x132423783810bc6 0x37c07587e70926 0x18e026806280ab 0x336c245844514dd) (w 0x32a032c4e70926 0x6bc203897304c6 0x4440a780650fce 0x1e5420e830701a6))))) (q (q (q (q (w 0xf643eb8567054e 0x215467c40658012 0x1963dc80650f4a 0x1e94017816b02f9) (w 0x1940d68a390e12 0x18c298805509ce 0xbe024804d0fe6 0xb3c66d8c770fc1)) (q (w 0x184429e84450796 0x1fb44058a4b1366 0x15fc2bd857d019e 0x242b38049005e) (w 0x28e409687ac805f 0x12627680090272 0x1eb44db85870301 0x4e4024879905a2))) (q (q (w 0xbc004804b0012 0x38407381148093 0xae424e85cc809b 0x38c1ac85ef0bee) (w 0x223c19085b7009a 0x242b382a70332 0x2da026c30301ce 0x61411c8627011e)) (q (w 0x1343cc888d00e2 0x1eb403786fd02fa 0x1efc3f6845d1516 0x132406f84ed0272) (w 0x136004804b1a72 0x4e43f5802f0092 0x1bf2024c009005e 0x4440aa8075098a)))) (q (q (q (w 0xd045be828510fe 0x15600481390c52 0x32c414585bf009d 0xafc2c685d7016a) (w 0x1eb41818a39136e 0x1fb4303856700aa 0x241ec85310272 0xbc0268049005e)) (q (w 0x28466180ec805f 0x159c01d80308093 0x242a018c009085a 0x2cf4010815504a2) (w 0x97404d801f00ea 0x1e743d885ed04d2 0x12bc1ec8567100a 0x255c053401f8012))) (q (q (w 0x1d459e80d704a2 0x17b400485670896 0x13843768b428043 0x28425980a5012a) (w 0x1bcc15082f100e2 0x1363c884c9129a 0x122019c0330121 0x1c406282f1027e)) (q (w 0x1bd431684c9111a 0x8402681f5028e 0x9a412e803105f2 0x159c01d85e9085a) (w 0x1ee2010c00907b2 0x1e9a018c7a502e2 0x840828a550116 0x12bc2b3801f0062)))))) (q (q (q (q (q (w 0x5c43d5401f8012 0x11c400f821b04f6 0x2425785670076 0x1e7c0b8829e803f) (w 0x7e257801f0ffe 0x307c52485bd07ad 0x1a2401684bf07c6 0x83c1c186b30d92)) (q (w 0xa7c18185670076 0x161c2c6800906a6 0x178c3fe40218b16 0xaac01081c9005b) (w 0x17ac15f82c50b0e 0x11c400f8303136e 0x298a00fc00907b2 0x861ee83e5097e))) (q (q (w 0x26cc08d8b7301b9 0x87a018c0090756 0xf6455d82691ad6 0x1ee404f87088093) (w 0x11c402481c90f4a 0x159c1d58b3d1366 0x12600f80310012 0x2b3444b8bf31021)) (q (w 0x162c6ba85d70bb2 0xc0c4db85eb057e 0xbc00f80490756 0x10e02180ba803f) (w 0x10e435e8cff07a5 0x97408c80d88093 0x1362f684871832 0x159c01d82510091)))) (q (q (q (w 0x162c1bb40498012 0x292406c86bd0d12 0x17b4243856700da 0x151c024404f8012) (w 0x10c026804f04a2 0x10b42f685670076 0x10e07080e70012 0x21c2548ab3114d)) (q (w 0xec0218303041e 0x17b4004856716ee 0xbc4022862e8087 0x12e417c86c50e06) (w 0x298c52b80210896 0xec0218a4b0fc2 0x159c5bb80e101ce 0x32405d40218012))) (q (q (w 0x31241d380ae8087 0x1362b3803b0786 0x2ddc02181710f49 0x201400485671016) (w 0x13e00f802f0042 0x12fc0268a490d8d 0x26c41c28d4b0bde 0x159c01d8b090b0e)) (q (w 0xb4026c3030012 0x202c0e4804f0f72 0x2ddc07084710042 0x242b3802f003e) (w 0x100c16c80488043 0x17b42168c6319c6 0xeac4d985670076 0x2cd403d402d8012))))) (q (q (q (q (w 0x1c4062816d0782 0x132404f888d0c5a 0x72429885e90ffa 0x1c2401887a508e2) (w 0x159c1d58b3d005a 0x31fc48a402d8012 0x145c2c38273158a 0xeac4d985670076)) (q (w 0x322c1ff40498012 0x84024802c809f 0x7c07380e116ee 0x7e0048567005e) (w 0x248418082fb18f1 0x159c0d6882f172a 0x2a2c00f40218012 0x1562f1879a805b))) (q (q (w 0x1bfa031c5e30f5d 0x18c54f80658bc6 0xe9c14681a280d7 0x112c59e89f10b8e) (w 0x161c34589b70dea 0x241ec856700d6 0x5b4054823880d7 0x22340be8071030a)) (q (w 0x1b63fa84ed1a72 0x1e743d889b70b0e 0x1be00484af0096 0x1e444db858700a9) (w 0x6140b2862680e7 0x17c038817d03f6 0x13240078d39069a 0x1de05980090096)))) (q (q (q (w 0xbc203dc65d057d 0x1324276834d0e72 0x161c03d808185f2 0x1bc03985e300ee) (w 0xbc257802d00d6 0x2400f804b0c0e 0x1e4401086f280d7 0x33dc69489f080df)) (q (w 0x62c2c3868b0c76 0xa7c2b386f500c6 0x13403240638012 0x10c02580630042) (w 0x181c0048a8b053e 0x1e4402680548043 0x2a2c14f80430096 0x1b2021c6070012))) (q (q (w 0xa7c02587b1009a 0x2b6202aca8b0012 0x5f40388185013a 0x23469c834d111a) (w 0x12c06f84c909da 0x5f406040638012 0x3c69c805f00e2 0x1542f18063009a)) (q (w 0x8405980430992 0x3845bb8a8b053e 0x159c03580df01ce 0x24017801f0096) (w 0x312416c80ae8043 0x26c456386031aea 0xc0c276834d05e6 0xec03786f70dea))))))) (q (q (q (q (q (q (w 0x26cc0188b150c0e 0x242b383ab167a 0x1565668c488087 0xafc2c58d750bae) (w 0x159c01d89b70bd6 0xc0c00483ab1366 0x16745638c4880c7 0x25ec1bf8b911236)) (q (w 0x159c01d89c3139e 0x19600483ab1366 0x194027c14d009d 0xc0c026806301ce) (w 0x159c01d81050f22 0xeac4d98031162a 0x146402a40318012 0xafc4a985d71aea))) (q (q (w 0xeac4d985670076 0xc601880810012 0x167c56382ff0351 0x1942ec84590b3a) (w 0xec4e7897b06fe 0x241d589b30ace 0x39c024804e809b 0x159c01d804d0062)) (q (w 0x2eb2018c3ab0012 0xc40038b6301fe 0xbc2f4802d0086 0x84004801f0096) (w 0x124c680823a800f 0x1e200fc4e70992 0x51400180010246 0x1c7400f871b0162)))) (q (q (q (w 0x19f432a82f9054e 0x1c391879501d2 0x76a001c5ed006e 0x86004871300a6) (w 0xe00387210006 0x176c03c847707a5 0x6dc000802b004a 0x19f443a82a7028a)) (q (w 0xb4a016c79501d2 0x220c08e8a650c1a 0x1e5401b80e9005a 0x242f682a7042e) (w 0xc60b88712805f 0x159c07c8003005e 0x1c39087230012 0x10e54587288007))) (q (q (w 0x7f2001c0070006 0x72c38d866f06ea 0x1c8c45e80290026 0x2438e81390e52) (w 0x1964343813a8053 0x2d641fd845508c2 0x3a400f81b70e36 0x3e401482f905fe)) (q (w 0x121c00187230ace 0x17b43908021006e 0x2438e81390e52 0x7c38d4021800e) (w 0x8452c80b105f2 0x2438e81390e52 0x4c38d401f800e 0x1c004801f1476))))) (q (q (q (q (w 0xac61184ac8043 0xaec074852d1512 0x29642c388f305fe 0x1c8c07c80370042) (w 0x7c2f684870006 0xc400380090ace 0x1c02180070e42 0x139c5af8bc68007)) (q (w 0x50c0fa8379054a 0x296418d87130e3e 0x1ca418181210486 0x1c54390871d0272) (w 0x7e00480070006 0x1c7c2c5809308e9 0xe0c18f88e50e26 0x17b41218a590186))) (q (q (w 0x1c8439180f90242 0xc38a801f0606 0x47c0094021800e 0xc0c39180f9038a) (w 0x26dc2c380128053 0x172422382f68063 0x166430e40438b8e 0xe145b385ef0086)) (q (w 0xb942c389b10416 0xc406f85e30e3e 0x1ca4014871300a6 0x28ec38d83030042) (w 0x3e40018715003e 0x1c39180090ace 0x355c0d787948007 0x1a242f1871b0a86)))) (q (q (q (w 0xa9c0bb83110b06 0x17b42438af11a2e 0x3e413c85870e3e 0x1ca42cd85670e46) (w 0x1c004871d0272 0x2adc0be86ea803f 0x18b40b58b950606 0x7c3898a350e2a)) (q (w 0x159c2f48af1099e 0x1c7409c87290b36 0x7e00180070012 0x159c04c832d0e25) (w 0x2400380030756 0x25c0724021803e 0x159c29886290682 0xc0c02c40298012))) (q (q (w 0xa9c1f780290e2a 0xeac2b3872301f2 0x1ca400f80090006 0x392014c0070042) (w 0x159c38a862917ea 0x7c004800300a6 0x1c01087290e26 0xbcc4d880128063)) (q (w 0x14c018830309da 0xeac2b380290e26 0x240018a410e36 0x1c0108729003e) (w 0x1e09e8bde8007 0x100c0ee838708bd 0x242af8ce30756 0x1ff409c87e88027)))))) (q (q (q (q (q (w 0x8614b897e803f 0x352014c04b0fcd 0x1a43d6403188ae 0x82c06f89b68087) (w 0xa024c3030b0e 0x159c004404d9606 0xbe40ca8042809f 0x23c452c88b90972)) (q (w 0xc00485ed0b0e 0x127c02440538fd2 0x1fcc02587e90006 0x1eb2024c00900a6) (w 0x13c0298049008e 0x178c0214047809a 0x7d45e240498012 0x90c09087990636))) (q (q (w 0x7e2027c7eb0006 0x12545e385b10e9e 0x12a029c1f5054a 0x12402787f30bc6) (w 0xa023c0470012 0xc02384991602 0x12624f8102808f 0x11ec001404f8006)) (q (w 0xaec68d80f080ab 0x19ec3248005005e 0xbfc2d186850c72 0x9ec5a380c304f2) (w 0x2edc62b858700aa 0x13c3ee87e11422 0x11c40a480f90bd2 0x2402380031476)))) (q (q (q (w 0x28ec0248028805f 0xbc02ac0030012 0xde4029402f808e 0x3314001405380c2) (w 0x178c017405981e6 0xc029827a80c3 0xac66840538012 0x9441cd89d70316)) (q (w 0x3e42f48067010a 0x17b423880030292 0x159c51d804b0fce 0x6d441b402b8012) (w 0x37c015815f0222 0x142b3802d042e 0x2d1c01b82a90cf6 0x1f9c3f080530bda))) (q (q (w 0x146c1bc80610096 0x11c40a480f9005e 0x2402380031476 0x127c0838058800b) (w 0x11c23880050436 0x14c4002c0030012 0xb619d87e68057 0x28ec5a387e10025)) (q (w 0x17a4016800504f6 0x2c001814901f2 0x4e004802b009e 0x154009855f0659) (w 0x2e2002c009000a 0x3e430184bd0976 0xc0c00181490bda 0x2c3f987ed0646))))) (q (q (q (q (w 0x13c3ed80090056 0x13c0028043000a 0x1e2c1c940138012 0x52407c8845025e) (w 0x180c25d84bd0fda 0x17b43ed83030abe 0xc027800b0fe6 0x143f580130f32)) (q (w 0x1fac57880090056 0xac027800b0fe6 0x1402180050012 0xe0268009009e) (w 0x160e780890031 0x33aa004c00304b1 0xc020400b8ab6 0x13fc17e8c748027))) (q (q (w 0x28c1ae859f0b1a 0x112c1488b95052a 0x94c03880208033 0x13b408684c90036) (w 0x2504222801b8006 0x11741d580190dd6 0x1ca409c871d0e46 0xeb413540198ace)) (q (w 0x137416b857b055a 0xc8c4008b5d128a 0x8608d85ed02f6 0xae69c817d0035) (w 0x203c69c87330035 0x2cf401586f28037 0xc0ec402b8756 0xbe0018298805b)))) (q (q (q (w 0x71a01bc0030219 0xc19e40418006 0x1360018884808f 0x11ca027c0030441) (w 0xc1b040538006 0x16600180f680ab 0x2972030c0030469 0xc30f40638006)) (q (w 0x19e001863680cb 0x8a034c0030401 0xc08040238006 0x1b6001864680d7) (w 0x94a037c00309b5 0xc0de40738006 0x1e600181d280ef 0x732008c0030021))) (q (q (w 0xc32b407b8006 0x5600180148103 0x184a001c0031935 0x1b02042c5f3094e) (w 0x1a241d4863b1492 0x315a043c9730d1a 0xc2044c7b1007e 0x21c0b78113055e)) (q (w 0x160c32284ab0342 0xc6114865f0d1a 0x19b45f489f10361 0x29d41f384370482) (w 0xca419385a101f6 0x22e0898ce8810f 0xf4a047c0470fc9 0x1fc2048c38b0662)))))))) (q (q (q (q (q (q (q (w 0x11342474093867e 0x133c289850f0736 0xd4c437862d066e 0x46c0a484a30c0e) (w 0xa43f240958fe2 0x1fc402587f28053 0x20400e8162812f 0x1fc4393849900d6)) (q (w 0x61403f8060803b 0x1fe038817d040a 0x29a403081930919 0x1c40be807f030a) (w 0x1860b5805309ca 0x1fe03086bb0e0d 0x1fc18d88ed0a49 0x18435f8707035a))) (q (q (w 0x1eac03b871a80c3 0x338438b80b880ff 0x77c01682308133 0x8bc0a1805305be) (w 0x1541048368805b 0xa6c03d82108137 0x77c03c802e813b 0x1c0ef409f80da)) (q (w 0x1e117807b00f2 0x1b404d807b005d 0x12438f407b80aa 0x28ec3ee80130143) (w 0x12f4004871a8147 0x1eaa052c58f11a2 0x1dc39340a78012 0x127c28740a98f6e)))) (q (q (q (w 0xc1425c89730fb6 0x168c2d084cf05fa 0x21a440a843311a2 0x2c0c3f487ed0b0e) (w 0xd4c31680f90646 0x1e5a055c0130c0e 0x168417e830512e6 0x9e406180090b46)) (q (w 0x1e8c46f8a0f11a2 0x2b600980f9019e 0x168417e83051925 0x30c05288150b46) (w 0x161c2b088d104f2 0x2ac38f87230e4e 0x4c07c80ad0646 0x126409b80f48157))) (q (q (w 0xbf4182819a815b 0x1f6c21988d104f2 0x16c00485870ac2 0x33c07c86070fd2) (w 0x16e00980ab0592 0x12ec2d185a11975 0x234413c80c30e36 0x161c2b080a50dae)) (q (w 0x16c056871f0e4e 0x3e405582c9019e 0x19a02dc0470026 0x1c41c082b700f2) (w 0x3c5ea819700be 0x161c2de84130dfe 0x1b5426b8cf3010a 0x168447383330d6e))))) (q (q (q (q (w 0x21a435d857b0b46 0xc8c5cf8567102a 0x3e009805b0c0e 0xc14004830b0f2d) (w 0x30c62785a305fa 0x1e6c50788df04f2 0x4c2f68105019e 0x113c263400f801e)) (q (w 0x314288806d03be 0x12e4273819700a6 0x1c1c69288f31006 0x181c1a9862d112a) (w 0x243f287fb0b0e 0x16c00787a30026 0x562007c047005a 0x104012800306b6))) (q (q (w 0x1d5c544866f0b9a 0xbf418286590c72 0x30c25385a30b42 0x158440a886911a2) (w 0x1fb43df805b0fe2 0x3c3f485870646 0xc8c00782330026 0x1f6a001c00f0f32)) (q (w 0xbf4182830b0012 0x9e40618c4f0b46 0x17b43f687bf0ac2 0x4c00787e90b0e) (w 0xbf418281ba804b 0xb7418d835f197e 0x155428b899303c6 0x1fa401280930b36)))) (q (q (q (w 0x44164800f0fda 0x102001c0130006 0xd42007c6390cde 0x156c2cd87af0f66) (w 0xc43ee40258026 0xc44194858d0012 0x1fdc38f879b04f2 0x166c2ad885f1576)) (q (w 0xc082802500ee 0xbe468140318026 0xc42c38a5913d6 0xc55d831b004a) (w 0xd40174025820a 0x1c5424c806b00b2 0xc404380988063 0xbe40538cc119de))) (q (q (w 0x1e442c382790186 0xc3d787b31902 0xc600981050bda 0xedc045809112e9) (w 0x1bfc59e80750f16 0x1fd402281970282 0x4c00487dd0406 0x154029809e806b)) (q (w 0x1dc38f80350083 0x4143cd85670026 0xd60098031004a 0x11603780090fbd) (w 0x1142738a210081 0x960128031006a 0xc600980470ff5 0xc4004806f011d)))))) (q (q (q (q (q (w 0x28d43d74025804a 0xc600980250006 0x1c017806f00d1 0xbe4164822f00ba) (w 0x9e42cd85870186 0xc42c3856116d2 0x9416480cf0006 0xc602387b6800f)) (q (w 0xb24018804700f9 0x1e01280070006 0x1c00180090085 0x24c1b887e8804b) (w 0xc3d680250fe2 0x28c001c013000e 0x427a40078026 0x2a24293800f0bae))) (q (q (w 0x15ec2d18c231aba 0x21a440a82fd060a 0x161c2b088d10186 0xc8c5cf85ed0006) (w 0x401080068003 0x31400240018006 0xbe401b870b0de6 0x95446880c30972)) (q (w 0x43cd8a0f11be 0x18b40018471020a 0x4c30385e906a6 0x28ec00487dc8003) (w 0x1c6a002c0130006 0x1e0178009009a 0x20541aa8d7b0b99 0x14a454485d51286)))) (q (q (q (w 0x17b41bb89b514e6 0x862b080030b0e 0x1f840ac8027001d 0xbc003800901be) (w 0xc141bb80210382 0x2da406182f905fa 0x142c3856111a2 0x442f680031476)) (q (w 0x2403f40018002 0x31a003c0031476 0x28ec5a580631aba 0x161c2f68377189e) (w 0x1842007c5610006 0x15ec3d98a290656 0xb9c00740118bda 0x30c000811b1832))) (q (q (w 0x952007c0030b0e 0x1c008800f0012 0x161c2b080c305f2 0x40018471000a) (w 0x5c410d4007820a 0x9e42cd800918ae 0x2da406182f90022 0x11c400285870ac2)) (q (w 0x1c00080030bd2 0x1663180028003 0x43fd806f0fc9 0x22aa003c0130012) (w 0x20407a8b210106 0x4c38f84a100d6 0x20408480f4801f 0x1439040118942))))) (q (q (q (q (w 0x1c01f800f0022 0x11c404a87a2801f 0x3c00480010006 0xfc01e87f48023) (w 0x2bd2010c0130006 0x250c17b85a30ac6 0x4002841f05fa 0xc43784d109a6)) (q (w 0x143ef8cef14b2 0x162f6803f0042 0x143cd8c630f39 0xfc00781050006) (w 0x1600980090022 0x3e02a8ba506d1 0x3c0198365124d 0x30aa007c055031a))) (q (q (w 0x154425c85b91582 0x27402b85ff0946 0x1ec1b4822b03ee 0x17b423886070136) (w 0xc00087fb0b0e 0xca008c01300aa 0x3c40180110046 0x2a43db81490012)) (q (w 0x177c000c0050002 0x18c1228b3e801f 0x29642cd82c70622 0x1ecc04485870aaa) (w 0x4c00184710f5e 0xdc43ce40118072 0x3c00887910f36 0x4c0028001007e)))) (q (q (q (w 0xfc132832c8003 0x4c00180070002 0x1403787f4800b 0x11c4000839f007e) (w 0x4c00180070012 0x1ff4050804a8003 0xe00080130ff6 0x7c0018a4f19d5)) (q (w 0x4c29887fb0f36 0x4e439440038002 0x2f5a002c0010e3a 0x126404080f50106) (w 0x14024804b012e 0xa2002c01d0002 0x40018009124a 0x14c403087f0800f))) (q (q (w 0x4003880f000a 0xa40248018800b 0xc2ab80050076 0x12401440078002) (w 0xc2ab80050076 0x1e00080070e26 0xaa005c0010015 0x400587a50aae)) (q (w 0x155c01d8029000e 0xe00080050006 0x12407a8d3d0051 0x196a003c0010e4e) (w 0x540ef8a6d0a0a 0x19404182bd09da 0x1c0148a010222 0x1c9c40780050092))))))) (q (q (q (w 0xa2003c0010006 0xcdc3838a010036 0x1400387a30236 0x142001c0010006) (w 0xb43f940058696 0xa40258b190076 0x400185310012 0x13c01740078026)) (q (w 0x334407400b80da 0x3e0008003000e 0x3c00680790015 0xc003880f000a) (w 0x2401440038002 0x1ff403780058002 0x1ca003c0130002 0x24025400b811a))) (q (q (w 0x13240054009800e 0xc401880f006e 0x243fd870b0e0e 0x1fea000c0010026) (w 0x2400083a300de 0x602380130006 0x1422e804b002d 0x238001000e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h56 h58 h59 h62 h64 h78 h79 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4149,(R u1 Z3 1),(R u1 Z3 1)⟩,Z988,(R u37 Z1907 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z179,(R u85 Z1169 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u78 Z497 78),Z1511,(R u112 Z2467 112),Z3911⟩,⟨(R u78 Z714 78),Z1712,(R u101 (R u85 Z2736 85) 101),Z4039⟩⟩,⟨⟨Z35,(R u21 Z1050 21),(R u37 Z1961 37),(R Z3261 u125 125)⟩,⟨(R u79 Z331 79),Z1225,(R u112 Z2268 112),Z3603⟩,⟨(R Z533 u15 15),Z1558,Z2548,Z3933⟩,⟨(R u79 Z770 79),(R Z1761 u100 100),(R u56 Z2814 56),Z4060⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1078 21),(R u101 Z2000 101),Z3328⟩,⟨Z392,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 Z2356 112),Z3668⟩,⟨(R u79 Z556 79),(R u79 Z1589 79),(R (R Z2619 u59 59) u179 179),Z3995⟩,⟨Z883,(R Z1812 u100 100),(R u56 Z2869 56),Z4084⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),Z2126,Z3447⟩,⟨Z462,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u112 (R u79 Z2412 79) 112),Z3823⟩,⟨(R Z613 u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2658 56),(R Z4018 u20 20)⟩,⟨Z934,(R u37 Z1880 37),(R u122 (R u121 Z2976 121) 122),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4157,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1025,(R u37 Z1913 37),Z3225⟩,⟨(R Z191 u100 100),Z1182,(R (R Z2217 u105 105) u123 123),Z3521⟩,⟨(R u78 Z502 78),(R Z1521 u14 14),(R u112 Z2478 112),Z3917⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z1726 36),(R u56 Z2766 56),Z4044⟩⟩,⟨⟨(R u1 Z43 1),(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u112 Z3300 112)⟩,⟨(R u79 Z335 79),(R u57 Z1242 57),(R u37 Z2281 37),Z3612⟩,⟨Z541,Z1571,(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1771 36),Z2824,Z4066⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1085 21),(R u56 (R u36 Z2023 36) 56),Z3412⟩,⟨(R Z403 u80 80),Z1341,(R u112 (R u78 Z2368 78) 112),Z3747⟩,⟨Z565,(R u79 Z1596 79),(R (R Z2641 u113 113) u123 123),Z4001⟩,⟨(R Z905 u20 20),(R u36 Z1822 36),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4090⟩⟩,⟨⟨Z146,(R u21 Z1141 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3471⟩,⟨Z474,(R u21 Z1455 21),(R u112 Z2416 112),Z3868⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1653 u80 80) u92 92),Z2677,(R Z4023 u20 20)⟩,⟨Z956,(R u101 Z1889 101),Z3052,Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1036 u92 92),(R u101 Z1935 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z285,(R u56 Z1202 56),(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨Z512,Z1537,(R u112 (R Z2485 u80 80) 112),Z3923⟩,⟨(R (R u78 Z723 78) u80 80),Z1730,(R u62 Z2771 62),Z4050⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1065 85),(R u101 Z1986 101),Z3318⟩,⟨(R Z349 u69 69),(R u57 Z1254 57),(R Z2299 u173 173),Z3635⟩,⟨(R u79 Z545 79),Z1580,Z2594,Z3985⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),Z1782,Z2851,Z4072⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1107 85),(R (R Z2060 u100 100) u120 120),Z3422⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3755⟩,⟨Z576,Z1601,(R (R Z2646 u113 113) u123 123),Z4006⟩,⟨Z922,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2924 57),Z4094⟩⟩,⟨⟨(R u36 Z154 36),(R Z1154 u151 151),Z2170,Z3489⟩,⟨(R Z481 u14 14),(R u85 Z1475 85),(R u79 Z2421 79),Z3901⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1658 u80 80) u92 92),(R (R Z2696 u100 100) u120 120),(R Z4028 u20 20)⟩,⟨Z969,(R u101 Z1894 101),(R u62 (R u57 Z3112 57) 62),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1041 u92 92),Z1957,Z3246⟩,⟨(R u78 Z290 78),Z1216,(R u112 Z2256 112),Z3557⟩,⟨Z521,(R Z1548 u126 126),Z2511,Z3927⟩,⟨(R u79 Z766 79),Z1756,Z2806,Z4055⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1073 85),(R u101 Z1996 101),Z3323⟩,⟨(R Z379 u136 136),Z1294,Z2329,Z3661⟩,⟨(R u79 Z550 79),(R u79 Z1585 79),Z2613,Z3989⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R Z2856 u120 120),Z4078⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1111 85),(R u57 Z2076 57),Z3428⟩,⟨(R u65 Z437 65),Z1384,(R (R Z2406 u15 15) u48 48),Z3767⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1614,(R u36 Z2650 36),Z4012⟩,⟨Z926,(R u37 Z1873 37),(R u57 Z2928 57),Z4102⟩⟩,⟨⟨Z172,(R u85 Z1159 85),Z2188,Z3498⟩,⟨Z489,Z1500,(R u79 Z2427 79),Z3905⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z4034⟩,⟨Z980,(R u101 Z1901 101),(R u62 Z3167 62),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4151,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,(R u37 Z1908 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z181,(R u85 Z1170 85),Z2201,Z3506⟩,⟨(R u78 Z498 78),(R u62 Z1513 62),(R u112 Z2472 112),Z3912⟩,⟨(R u78 Z715 78),(R u36 Z1723 36),(R u101 (R u85 Z2742 85) 101),Z4040⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1052 21),(R u37 Z1969 37),(R (R Z3263 u123 123) u125 125)⟩,⟨Z332,(R Z1230 u120 120),(R Z2273 u100 100),Z3608⟩,⟨(R Z534 u15 15),Z1560,Z2551,Z3934⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1762 u100 100),(R u56 Z2815 56),Z4062⟩⟩,⟨⟨Z87,(R u21 Z1080 21),Z2009,Z3352⟩,⟨Z395,(R (R Z1313 u58 58) u154 154),(R u112 (R u78 Z2359 78) 112),Z3670⟩,⟨(R u79 Z557 79),(R u79 Z1591 79),Z2626,Z3996⟩,⟨Z901,(R Z1813 u100 100),(R u56 Z2872 56),Z4087⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1131 21),Z2135,Z3449⟩,⟨Z463,(R (R Z1393 u89 89) u123 123),(R u112 Z2413 112),Z3825⟩,⟨(R (R Z614 u80 80) u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 (R u36 Z2659 36) 56),(R Z4019 u20 20)⟩,⟨Z936,(R u37 Z1882 37),(R u122 (R u121 Z2980 121) 122),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1027,(R u101 Z1932 101),Z3227⟩,⟨Z247,(R u56 Z1191 56),(R Z2218 u105 105),Z3522⟩,⟨(R u78 Z503 78),Z1527,(R u112 Z2482 112),Z3920⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z1727 36),(R u62 (R u56 Z2767 56) 62),Z4045⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1060 85),(R u37 Z1974 37),(R u112 Z3309 112)⟩,⟨(R u79 Z343 79),(R u57 Z1245 57),(R u37 Z2287 37),Z3613⟩,⟨Z542,(R Z1574 u15 15),(R (R Z2565 u58 58) u178 178),(R Z3982 u20 20)⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1773 36),Z2832,Z4068⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1103 85),(R u56 (R u36 Z2030 36) 56),Z3417⟩,⟨(R Z404 u80 80),Z1353,(R u112 (R u78 Z2370 78) 112),Z3752⟩,⟨Z566,Z1597,(R (R Z2642 u113 113) u123 123),Z4002⟩,⟨(R Z906 u20 20),(R u36 Z1825 36),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3473⟩,⟨Z475,(R u21 Z1458 21),(R u112 (R u79 Z2417 79) 112),Z3895⟩,⟨Z618,(R (R Z1655 u80 80) u92 92),Z2682,(R Z4024 u20 20)⟩,⟨(R Z957 u20 20),(R u101 Z1890 101),(R (R Z3103 u92 92) u123 123),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1037 u92 92),(R u101 Z1938 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z286,(R Z1203 u20 20),(R u112 Z2250 112),Z3546⟩,⟨Z515,(R u78 Z1538 78),(R u112 (R Z2486 u80 80) 112),Z3924⟩,⟨(R u79 Z761 79),Z1732,Z2798,Z4051⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1066 85),(R u101 Z1987 101),Z3319⟩,⟨Z353,Z1256,(R u101 Z2304 101),Z3639⟩,⟨Z546,(R u79 Z1582 79),Z2606,Z3986⟩,⟨Z830,Z1784,Z2852,Z4073⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1108 85),(R u57 Z2067 57),Z3424⟩,⟨(R u1 Z414 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2399,Z3756⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1606,Z2647,Z4007⟩,⟨Z923,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2925 57),Z4097⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1156 85),Z2181,Z3491⟩,⟨(R Z484 u14 14),(R u85 Z1481 85),(R u79 Z2424 79),Z3902⟩,⟨(R u79 (R u78 Z647 78) 79),Z1659,(R (R Z2698 u100 100) u120 120),(R Z4029 u20 20)⟩,⟨Z970,(R u101 Z1895 101),(R u57 Z3117 57),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1046 21),Z1958,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u78 Z291 78),Z1219,Z2259,Z3559⟩,⟨Z522,Z1553,Z2541,Z3929⟩,⟨(R u79 Z767 79),Z1757,(R u56 Z2811 56),Z4057⟩⟩,⟨⟨(R u65 Z67 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z3325⟩,⟨Z382,Z1305,(R u62 Z2335 62),Z3663⟩,⟨(R u79 Z551 79),Z1586,(R (R Z2615 u59 59) u179 179),Z3990⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u56 Z2860 56),Z4081⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1112 85),(R u57 Z2080 57),Z3430⟩,⟨(R u65 Z443 65),(R (R Z1388 u89 89) u92 92),(R (R Z2407 u15 15) u48 48),Z3769⟩,⟨Z595,Z1620,(R u56 Z2652 56),Z4015⟩,⟨Z928,(R u37 Z1875 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩⟩,⟨⟨Z173,(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u78 Z491 78),Z1501,(R u79 Z2428 79),Z3907⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z4035⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),(R u62 Z3168 62),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4153,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u37 Z1910 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z184,(R u85 Z1171 85),Z2205,Z3517⟩,⟨Z499,(R u62 Z1515 62),(R u112 Z2473 112),Z3913⟩,⟨(R u78 Z716 78),(R u36 Z1724 36),Z2753,Z4042⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1053 21),(R u37 Z1970 37),(R u112 Z3296 112)⟩,⟨Z333,(R Z1232 u120 120),Z2276,Z3609⟩,⟨(R Z538 u15 15),Z1562,Z2560,Z3935⟩,⟨(R (R u79 Z772 79) u80 80),Z1765,(R u56 Z2816 56),Z4064⟩⟩,⟨⟨Z88,(R u21 Z1081 21),Z2011,Z3372⟩,⟨(R Z400 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3742⟩,⟨Z558,Z1592,Z2630,Z3997⟩,⟨Z903,(R Z1814 u100 100),(R u56 Z2875 56),Z4088⟩⟩,⟨⟨Z139,(R u21 Z1133 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3469⟩,⟨Z469,(R u21 Z1449 21),(R u112 Z2414 112),Z3854⟩,⟨(R Z615 u92 92),Z1641,(R u36 Z2661 36),(R Z4020 u20 20)⟩,⟨Z954,(R u37 Z1885 37),(R u122 (R u121 Z2981 121) 122),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4161,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1028,(R u101 Z1933 101),Z3231⟩,⟨(R (R Z271 u5 5) u14 14),(R u56 Z1192 56),(R (R Z2219 u105 105) u123 123),Z3524⟩,⟨(R u78 Z504 78),(R u78 Z1529 78),(R u112 (R Z2483 u80 80) 112),Z3921⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z1728 36),(R u62 (R u56 Z2768 56) 62),Z4047⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1061 85),(R Z1983 u167 167),(R (R Z3312 u120 120) u126 126)⟩,⟨(R u79 Z344 79),(R u57 Z1248 57),(R u37 Z2290 37),Z3632⟩,⟨(R u79 Z543 79),(R Z1577 u15 15),(R (R Z2567 u58 58) u178 178),Z3983⟩,⟨Z794,(R u36 Z1774 36),Z2849,Z4069⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1104 85),(R u112 Z2046 112),Z3418⟩,⟨(R Z405 u80 80),Z1355,(R u78 Z2373 78),Z3753⟩,⟨Z567,(R u79 Z1598 79),(R Z2643 u113 113),Z4004⟩,⟨Z920,(R u36 Z1831 36),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1143 21),Z2158,Z3475⟩,⟨Z479,(R u21 Z1461 21),(R u112 (R u79 Z2418 79) 112),Z3899⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1656 u80 80),Z2688,(R Z4026 u20 20)⟩,⟨(R Z959 u20 20),(R u101 Z1891 101),(R u62 (R u57 Z3106 57) 62),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1039 u92 92),(R u101 Z1940 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z287 78),Z1213,Z2253,Z3548⟩,⟨Z516,(R u78 Z1540 78),(R u112 (R Z2487 u80 80) 112),Z3925⟩,⟨(R u79 Z762 79),Z1737,(R (R Z2801 u120 120) u126 126),Z4052⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1068 85),(R u101 Z1988 101),Z3321⟩,⟨Z370,Z1288,(R u101 Z2311 101),Z3641⟩,⟨Z547,Z1583,Z2607,Z3987⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R Z2854 u120 120),Z4074⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),(R u57 Z2070 57),Z3425⟩,⟨(R Z429 u137 137),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2403 u48 48),Z3757⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1608,(R u56 Z2648 56),Z4008⟩,⟨Z924,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2926 57),Z4098⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1157 85),Z2183,Z3495⟩,⟨(R u78 Z486 78),(R u85 Z1487 85),Z2425,Z3903⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2699 u100 100) u120 120),(R Z4031 u20 20)⟩,⟨Z971,(R u101 Z1896 101),(R u57 Z3118 57),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1048 21),(R u37 Z1959 37),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u78 Z293 78),Z1220,(R u112 Z2261 112),Z3560⟩,⟨Z528,Z1554,Z2545,Z3930⟩,⟨(R u79 Z768 79),Z1758,(R u56 Z2812 56),Z4058⟩⟩,⟨⟨(R u65 Z68 65),Z1076,(R u101 Z1998 101),Z3326⟩,⟨Z383,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2346 62),Z3665⟩,⟨Z554,(R u79 Z1587 79),(R (R Z2616 u59 59) u179 179),Z3991⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R u56 Z2862 56),Z4082⟩⟩,⟨⟨(R u65 Z127 65),Z1128,Z2117,Z3443⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u112 Z2409 112),Z3773⟩,⟨Z606,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 (R u36 Z2653 36) 56),Z4016⟩,⟨Z929,(R u37 Z1876 37),(R u122 (R u121 Z2974 121) 122),Z4116⟩⟩,⟨⟨Z175,(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u78 Z492 78),(R u62 Z1504 62),(R u112 Z2462 112),Z3908⟩,⟨(R u78 Z704 78),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨Z983,Z1905,(R u62 Z3178 62),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4156,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1022,(R u37 Z1911 37),Z3211⟩,⟨(R Z189 u100 100),Z1180,Z2214,Z3519⟩,⟨Z500,(R u62 Z1518 62),(R u112 Z2475 112),Z3915⟩,⟨(R u78 Z717 78),(R u36 Z1725 36),(R u62 (R u56 Z2764 56) 62),Z4043⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1057 21),(R u37 Z1971 37),Z3297⟩,⟨(R u79 Z334 79),(R u57 Z1239 57),(R u37 Z2278 37),Z3610⟩,⟨(R u79 Z539 79),Z1566,(R (R Z2562 u58 58) u178 178),Z3937⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1770 36),Z2823,Z4065⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1083 21),(R u56 (R u36 Z2017 36) 56),Z3378⟩,⟨(R Z401 u80 80),(R (R Z1335 u89 89) u92 92),(R u112 Z2366 112),Z3745⟩,⟨Z562,(R u79 Z1595 79),Z2639,Z3998⟩,⟨(R Z904 u20 20),(R u36 Z1819 36),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4089⟩⟩,⟨⟨Z141,(R u21 Z1140 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3470⟩,⟨Z473,(R u21 Z1452 21),(R u112 (R u79 Z2415 79) 112),Z3866⟩,⟨(R (R Z616 u80 80) u92 92),Z1647,(R u56 (R u36 Z2664 36) 56),(R Z4021 u20 20)⟩,⟨Z955,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2982 121) 122),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4166,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R u101 Z1934 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z284 78),(R u56 Z1197 56),(R (R Z2220 u105 105) u123 123),Z3525⟩,⟨Z509,(R u78 Z1532 78),(R u112 (R Z2484 u80 80) 112),(R Z3922 u20 20)⟩,⟨(R (R u78 Z721 78) u80 80),Z1729,(R u62 Z2770 62),Z4049⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1064 85),(R u101 Z1985 101),Z3317⟩,⟨(R u79 Z346 79),(R u57 Z1251 57),(R u37 Z2291 37),Z3633⟩,⟨(R u79 Z544 79),(R Z1579 u15 15),(R Z2590 u113 113),Z3984⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u36 Z1775 36),Z2850,Z4071⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1106 85),(R u112 Z2052 112),Z3420⟩,⟨Z406,Z1358,Z2382,Z3754⟩,⟨Z570,(R u79 Z1599 79),(R (R Z2644 u113 113) u123 123),Z4005⟩,⟨Z921,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2923 57),Z4093⟩⟩,⟨⟨Z152,(R u21 Z1144 21),(R Z2165 u105 105),Z3488⟩,⟨(R Z480 u14 14),(R Z1470 u157 157),Z2420,(R Z3900 u20 20)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1657 u80 80) u92 92),(R (R Z2694 u100 100) u120 120),(R Z4027 u20 20)⟩,⟨Z967,(R u101 Z1892 101),(R u62 (R u57 Z3111 57) 62),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1040 u92 92),(R u101 Z1941 101),Z3245⟩,⟨(R u78 Z288 78),Z1214,(R u112 Z2255 112),Z3550⟩,⟨Z520,(R u78 Z1543 78),(R u57 Z2490 57),Z3926⟩,⟨(R u79 Z764 79),Z1755,(R (R Z2803 u120 120) u126 126),Z4054⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1069 85),(R u101 Z1995 101),Z3322⟩,⟨Z371,Z1293,(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨Z548,Z1584,Z2610,Z3988⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,(R Z2855 u120 120),Z4076⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),(R u57 Z2074 57),Z3427⟩,⟨(R u65 Z434 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2404 u15 15) u48 48),Z3765⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1609,Z2649,Z4011⟩,⟨Z925,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2927 57),Z4101⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1158 85),Z2185,Z3496⟩,⟨Z488,(R (R Z1496 u89 89) u125 125),(R u79 Z2426 79),Z3904⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1672 1) 37),Z2700,(R Z4033 u20 20)⟩,⟨Z972,(R u101 Z1898 101),(R u62 Z3166 62),Z4142⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1049 21),(R u37 Z1960 37),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z296 u69 69),Z1222,(R u112 Z2262 112),Z3598⟩,⟨Z532,Z1557,Z2547,Z3932⟩,⟨(R u79 Z769 79),(R Z1760 u100 100),(R u56 Z2813 56),Z4059⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1077 21),(R u101 Z1999 101),Z3327⟩,⟨Z386,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2351 u14 14) u48 48),Z3666⟩,⟨(R u79 Z555 79),Z1588,(R (R Z2618 u59 59) u179 179),Z3992⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u56 Z2863 56),Z4083⟩⟩,⟨⟨(R u65 Z128 65),Z1129,Z2124,Z3446⟩,⟨Z459,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u112 Z2411 112),Z3774⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2655 36),(R Z4017 u20 20)⟩,⟨Z932,(R u37 Z1879 37),(R u122 (R u121 Z2975 121) 122),Z4117⟩⟩,⟨⟨Z178,(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3503⟩,⟨(R u78 Z496 78),(R u62 Z1507 62),(R u112 Z2466 112),Z3910⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨Z985,(R u37 Z1906 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
