import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2678112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 1532079) (lf 6375989319) (lf 1007667)) (node (node (lf 92918464454789) (lf 11275165736) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 1540282755446259734) (lf 1720442135247568958)) (node (node (lf 5838659591) (lf 16107880534) (lf 5838659591) (lf 5838659591)) (lf 4362575917) (lf 53332690001999) (lf 3162411)) (node (lf 55528894308389) (lf 1026937276495052932) (lf 131407143297191) (lf 3490135))) (node (node (node (lf 872488965) (lf 13087522846) (lf 872488965) (lf 872488965)) (lf 12684992677) (lf 53331750395921) (lf 16712130791)) (node (node (lf 927837191354310790) (lf 136351522422836) (lf 927837191354310790) (lf 927837191354310790)) (lf 1387141674136010772) (lf 136354476007638) (lf 3187075)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 4362592287) (lf 122610245099679) (lf 3408183)) (node (lf 8412490009117514285188) (lf 5436399685) (lf 136905372803241) (lf 3457381))) (node (node (node (lf 13221666949) (lf 1597475) (lf 13221666949) (lf 13221666949)) (lf 11879702671) (lf 102157552558725185994768402) (lf 2056315)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 170428463464470) (lf 16846119067) (lf 3211535)) (node (lf 1302559) (lf 175926223011888) (lf 15101272225) (lf 3293509)) (node (lf 1384489) (lf 1794253) (lf 13429720636300764741676) (lf 3285391))) (node (node (node (lf 11208417415) (lf 1925283) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 121510599237829) (lf 14020088513050138345532)) (node (node (lf 3556941829) (lf 16912449603) (lf 3556941829) (lf 3556941829)) (lf 94905178124558541550665754) (lf 6241820749) (lf 3490079)) (node (lf 123708011454609) (lf 1613893) (lf 128108474179749) (lf 3342667)) (node (lf 8560118009301034123428) (lf 7315628109) (lf 132507192058031) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087408144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 14966989007) (lf 1666398938913718322)) (node (node (lf 9887797121270329483268) (lf 138549740404776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550840499) (lf 9076798002144061571270) (lf 16980517089)) (node (node (lf 5838659591) (lf 126458870415456) (lf 5838659591) (lf 5838659591)) (lf 8389107765) (lf 6510338079) (lf 3326251)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 9076843046387410583718) (lf 3318163))) (node (node (node (lf 2483200005) (lf 10604077086) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 132505178595473) (lf 3080313)) (node (node (lf 10035389073414974177288) (lf 116561118134336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 103915996995749) (lf 6241869907) (lf 3260675)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 516155) (lf 53332690051153) (lf 3522871)) (node (lf 2751782919) (lf 180325276237892) (lf 909419) (lf 3408231))) (node (node (node (lf 2617319431) (lf 14228414548) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 14698602707) (lf 1007707)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 106115288703145) (lf 68725987057755) (lf 3408153)) (node (lf 88521357582479) (lf 12953559201) (lf 6913040483) (lf 3342663)) (node (lf 26940786647049) (lf 1925327) (lf 132507057823949) (lf 3359091))) (node (node (node (lf 1122313) (lf 16644333688) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 990910679573217476) (lf 16980599005)) (node (node (lf 5704687637) (lf 125358553464916) (lf 5704687637) (lf 5704687637)) (lf 12819325083) (lf 139103322218715) (lf 3309861)) (node (lf 303139) (lf 6778691653) (lf 1044961022799544484) (lf 3227987)) (node (lf 8560118009301034107016) (lf 14027432077) (lf 16175194349) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 136349106503696) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 13893165199) (lf 2023603)) (node (node (lf 9961593105864873598982) (lf 116560312827956) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1482805) (lf 9076798002144061472918) (lf 16712081601)) (node (node (lf 117657878806662) (lf 136354475212896) (lf 117657878806662) (lf 117657878806662)) (lf 106115557138605) (lf 6376054863) (lf 3309873)) (node (lf 125905692598437) (lf 56630687883271) (lf 136904835916005) (lf 3473761))) (node (node (node (lf 9463472261) (lf 138549069316126) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1080987069898670284) (lf 3080313)) (node (node (lf 7674638256168252850316) (lf 126456722931776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163571348) (lf 6376087579) (lf 3416479)) (node (node (lf 119859250946194) (lf 16644923512) (lf 119859250946194) (lf 119859250946194)) (lf 106115691405471) (lf 1585320401457348688) (lf 3408193)) (node (lf 6912532487) (lf 180325276221448) (lf 1958123) (lf 3539303))) (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 51132995510293) (lf 16846119099)) (node (node (lf 1220629) (lf 876611) (lf 1220629) (lf 1220629)) (lf 105565532881064) (lf 8389369947) (lf 3522841)) (node (lf 122606218076303) (lf 565315) (lf 59930162520101) (lf 3457353)) (node (lf 1333091880732508168) (lf 1679437) (lf 139104127590573) (lf 3375481))) (node (node (node (lf 2751537157) (lf 105564391079976) (lf 2751537157) (lf 2751537157)) (lf 132503030833297) (lf 990910679573102740) (lf 16980353213)) (node (node (lf 116558232961156) (lf 16107864148) (lf 116558232961156) (lf 116558232961156)) (lf 35738222026805) (lf 139103322218701) (lf 3309863)) (node (lf 1351843) (lf 55531042021381) (lf 61029808365607) (lf 3424597)) (node (lf 385059) (lf 15906611405) (lf 16175177961) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 92369580261406) (lf 1335443) (lf 1335443)) (lf 7315234829) (lf 1712209) (lf 1859795)) (node (node (lf 113810124972175) (lf 126455917625396) (lf 113810124972175) (lf 113810124972175)) (lf 11363464594523139899412) (lf 136904298930391) (lf 138555109933248)) (node (node (lf 18790662164) (lf 15772450916) (lf 18790662164) (lf 18790662164)) (lf 1564735) (lf 123710025195735) (lf 3424565)) (node (lf 125906229502117) (lf 127007486173319) (lf 136904835915945) (lf 3195235))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 6107603027) (lf 16712016089)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 4228276263) (lf 14832853147) (lf 3547567)) (node (node (lf 6241624085) (lf 16913399932) (lf 6241624085) (lf 6241624085)) (lf 35738356260913) (lf 15101321425) (lf 3522881)) (node (lf 127004935774343) (lf 745539) (lf 68726792429645) (lf 3342701))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 12544200348022960848916) (lf 68726792364093)) (node (node (lf 3556941843) (lf 1966147) (lf 3556941843) (lf 3556941843)) (lf 4228358203) (lf 68725987057741) (lf 3440925)) (node (lf 8191210140077751713934) (lf 1614019) (lf 1603340847750594596) (lf 3195211)) (node (lf 101716705222823) (lf 5436448781) (lf 7449927759) (lf 3473785))) (node (node (node (lf 139273) (lf 117659019165736) (lf 139273) (lf 139273)) (lf 132504104607889) (lf 52232641372183) (lf 210014909087838)) (node (node (lf 5838659603) (lf 125358687682646) (lf 5838659603) (lf 5838659603)) (lf 8389107771) (lf 1135030266232471756) (lf 3424553)) (node (lf 1351717) (lf 125907840311429) (lf 1612345298024710182) (lf 3359063)) (node (lf 1417379) (lf 5436465223) (lf 16175145137) (lf 3506559))))) (node (node (node (node (node (lf 548869) (lf 98965710602256) (lf 548869) (lf 548869)) (lf 1925295) (lf 7449731143) (lf 811091)) (node (node (lf 79174032212100) (lf 15771959336) (lf 79174032212100) (lf 79174032212100)) (lf 3557187603) (lf 12617996332616565440534) (lf 16980582641)) (node (node (lf 712727) (lf 136353804124246) (lf 712727) (lf 712727)) (lf 68723839311917) (lf 6510338135) (lf 3195179)) (node (lf 55528088969221) (lf 1630279) (lf 9076870068535266394310) (lf 3539287))) (node (node (node (lf 1409359877) (lf 116558836432926) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 6510223377) (lf 16712130775)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 103916265447603) (lf 136354476007636) (lf 3195139)) (node (node (lf 6107389979) (lf 15772467302) (lf 6107389979) (lf 6107389979)) (lf 532543) (lf 122609976598687) (lf 3424567)) (node (lf 1368103) (lf 4765294601) (lf 1117020816129425576) (lf 3506533))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 14430150867) (lf 1024123)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 170427658059798) (lf 9224371956933029675162) (lf 3293455)) (node (lf 10551960982613777399830) (lf 106115691421857) (lf 15101206689) (lf 3211591)) (node (lf 26940786663461) (lf 1925325) (lf 13429788191944845393964) (lf 3309935))) (node (node (node (lf 13355901063) (lf 1966115) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 121510599237781) (lf 14020088513050138345532)) (node (node (lf 5704425477) (lf 16913031292) (lf 5704425477) (lf 5704425477)) (lf 12819341499) (lf 8389369941) (lf 3522847)) (node (lf 123158188531870) (lf 5704884293) (lf 130307497435301) (lf 3391821)) (node (lf 8560081976655523119240) (lf 7315496973) (lf 131407143362735) (lf 3375485)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 16040730831) (lf 2056439)) (node (node (lf 95117487743109) (lf 105565196386356) (lf 95117487743109) (lf 95117487743109)) (lf 12148170899) (lf 8191327264458147414166) (lf 16980517057)) (node (node (lf 118208171532435) (lf 15033262176) (lf 118208171532435) (lf 118208171532435)) (lf 8389107757) (lf 6376087639) (lf 3457327)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 9076870068535266164902) (lf 3375457))) (node (node (node (lf 4630683653) (lf 15771877406) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 132506252353741) (lf 3080313)) (node (node (lf 6493974569610265067656) (lf 117660629778496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103916265447589) (lf 8255152219) (lf 3293443)) (node (node (lf 120409073901723) (lf 1966187) (lf 120409073901723) (lf 120409073901723)) (lf 4228341791) (lf 1585320401457348688) (lf 3391803)) (node (lf 6912548903) (lf 1477224662940811272) (lf 876643) (lf 3424615))) (node (node (node (lf 4764803079) (lf 14362001443) (lf 4764803079) (lf 4764803079)) (lf 12819226767) (lf 14430134419) (lf 1007675)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 136902151184565) (lf 6510321755) (lf 3424537)) (node (lf 122606352326799) (lf 12953526449) (lf 106993846205060452603936802) (lf 3375433)) (node (lf 10920688686960707141640) (lf 1794243) (lf 132507057823917) (lf 3391859))) (node (node (node (lf 2751537159) (lf 16912449571) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 990910679573217428) (lf 16980598973)) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (lf 12550824091) (lf 139103053766869) (lf 3326245)) (node (lf 319523) (lf 5704818693) (lf 1062975421309026468) (lf 3277139)) (node (lf 385069) (lf 14832738501) (lf 16175194345) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 16040845519) (lf 2056419)) (node (node (lf 87420906365063) (lf 117659824472116) (lf 87420906365063) (lf 87420906365063)) (lf 33538661834789) (lf 9076798001593970114710) (lf 16711950529)) (node (node (lf 1543675913) (lf 138553498501216) (lf 1543675913) (lf 1543675913)) (lf 139101174472885) (lf 6376054815) (lf 3326257)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3490145))) (node (node (node (lf 10000343173) (lf 11274616867) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 1008921229322190992) (lf 3080313)) (node (node (lf 7674638256168252850312) (lf 12885778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 828761849185206420) (lf 14967087323) (lf 3449251)) (node (node (lf 6241345557) (lf 16912449643) (lf 6241345557) (lf 6241345557)) (lf 106115691307167) (lf 193520556818512) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 647245) (lf 1925347) (lf 3178861))) (node (node (node (lf 4764917767) (lf 15301640227) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 1531274456545771588) (lf 1135045110511911098)) (node (node (lf 172051) (lf 1925187) (lf 172051) (lf 172051)) (lf 136352328261812) (lf 53332555767885) (lf 3244315)) (node (lf 8191075032088930599054) (lf 581699) (lf 55531981545509) (lf 3490121)) (node (lf 1333091880732491784) (lf 5436448837) (lf 9298240007368015970476) (lf 3408249))) (node (node (node (lf 73733) (lf 11274838056) (lf 73733) (lf 73733)) (lf 106114751733905) (lf 1761367) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (lf 4362575931) (lf 139103053717709) (lf 3326247)) (node (lf 1368227) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3473749)) (node (lf 483375) (lf 14832738445) (lf 16175177937) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 98966650126366) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 6510223439) (lf 1859763)) (node (node (lf 96217938911367) (lf 12080472116) (lf 96217938911367) (lf 96217938911367)) (lf 1387141674136125476) (lf 136904298930389) (lf 138554573062336)) (node (node (lf 153933104447496) (lf 16107995236) (lf 153933104447496) (lf 153933104447496)) (lf 4362592315) (lf 123710025195679) (lf 3506485)) (node (lf 125906229436549) (lf 127008023044231) (lf 136905372803301) (lf 3309923))) (node (node (node (lf 11074117765) (lf 12885426211) (lf 11074117765) (lf 11074117765)) (lf 91277957943850287122137102) (lf 5704933395) (lf 16712016057)) (node (node (lf 5570207763) (lf 138551351017536) (lf 5570207763) (lf 5570207763)) (lf 3422871575) (lf 16846151899) (lf 3383707)) (node (node (lf 1279072875734843412) (lf 138555109113976) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 1441187619047702576) (lf 15101305049) (lf 3547567)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 68726792429613) (lf 3211631))) (node (node (node (lf 13355786375) (lf 876579) (lf 13355786375) (lf 13355786375)) (lf 11215841098488869093392) (lf 1531274456545656852) (lf 1711436586065690716)) (node (node (lf 172037) (lf 1966275) (lf 172037) (lf 172037)) (lf 4094124083) (lf 6510321741) (lf 3490077)) (node (lf 106113677910161) (lf 1630403) (lf 1603336999258325028) (lf 3244363)) (node (lf 97318121824393) (lf 6241755205) (lf 7449927727) (lf 3506553))) (node (node (node (lf 2751602697) (lf 123156577386536) (lf 2751602697) (lf 2751602697)) (lf 8855301943827497320616) (lf 1540282755446358086) (lf 210014909087806)) (node (node (lf 253975) (lf 126458199326806) (lf 253975) (lf 253975)) (lf 35738221977645) (lf 1826911) (lf 3457321)) (node (lf 29140078370853) (lf 125908377182341) (lf 1612349146650951718) (lf 3408215)) (node (lf 1532077) (lf 6376005711) (lf 8892402629997261095088) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 105562780467216) (lf 155655) (lf 155655)) (lf 1532067) (lf 7449862223) (lf 811059)) (node (node (lf 92368171745412) (lf 16107503656) (lf 92368171745412) (lf 92368171745412)) (lf 483379) (lf 119311441748167) (lf 16980582625)) (node (node (lf 5838659603) (lf 138552827412566) (lf 5838659603) (lf 5838659603)) (lf 8389140541) (lf 53332690001951) (lf 3244331)) (node (lf 55528894341157) (lf 5839118407) (lf 9076870068535266394278) (lf 3211615))) (node (node (node (lf 2483101701) (lf 117658348077086) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 12396644407632502292496) (lf 16577781975)) (node (node (lf 44533509398541) (lf 12885450816) (lf 44533509398541) (lf 44533509398541)) (lf 101716973740197) (lf 1794139) (lf 3227907)) (node (node (lf 10404369013426501148690) (lf 16108011622) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362592303) (lf 1008928926708908190) (lf 3473719)) (node (lf 3154452519) (lf 5436399625) (lf 1925227) (lf 3539301))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 14698586323) (lf 8389615707)) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (lf 170428463366166) (lf 1810525) (lf 3522833)) (node (lf 10551960982613777399822) (lf 12953575609) (lf 8302034753247350751392) (lf 3227975)) (node (lf 22542605918217) (lf 1695939) (lf 110016824868412175078228012) (lf 3342703))) (node (node (node (lf 13356032135) (lf 1966243) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 119311307415701) (lf 1711436585126035516)) (node (node (lf 5704687637) (lf 117661971955796) (lf 5704687637) (lf 5704687637)) (lf 12685107355) (lf 8389369933) (lf 3178789)) (node (lf 123158188531856) (lf 6778626117) (lf 1062977070778040516) (lf 3178833)) (node (lf 8560118005452542083208) (lf 100344827939109294114897932) (lf 1080995317913600174) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 14966972615) (lf 2023651)) (node (node (lf 112161729912964) (lf 12080144436) (lf 112161729912964) (lf 112161729912964)) (lf 12550824083) (lf 9076798002144061571222) (lf 16980385985)) (node (node (lf 118208171532423) (lf 15772418144) (lf 118208171532423) (lf 118208171532423)) (lf 106115557187765) (lf 52232909938719) (lf 3178801)) (node (lf 88255274414894044026257412) (lf 6912794631) (lf 9076870067985174806694) (lf 3408225))) (node (node (node (lf 4630814725) (lf 16107421726) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 132505178579089) (lf 3080313)) (node (node (lf 7674566190327676371080) (lf 123158187999296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973625493) (lf 6241869851) (lf 3326211)) (node (node (lf 102265185853586) (lf 1966315) (lf 102265185853586) (lf 102265185853586)) (lf 516143) (lf 1585320401457348688) (lf 3350935)) (node (lf 56627600613383) (lf 180324605132808) (lf 1007723) (lf 3457383))) (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 16040583343) (lf 1744981) (lf 16980599003)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 136901614280873) (lf 68725718605909) (lf 3473689)) (node (lf 105014032031895) (lf 7121298999747529801888) (lf 15504023779) (lf 3408201)) (node (lf 1333091880732508196) (lf 1925339) (lf 139104396091597) (lf 3506547))) (node (node (node (lf 73735) (lf 16912769148) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 972894631594852500) (lf 16980484317)) (node (node (lf 117110136283269) (lf 14227955796) (lf 117110136283269) (lf 117110136283269)) (lf 16845856923) (lf 123709890928845) (lf 3211559)) (node (lf 417827) (lf 6778560517) (lf 1062977070777794724) (lf 3375445)) (node (lf 483373) (lf 15906480325) (lf 16175194321) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 14966972559) (lf 2056403)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 29140480991253) (lf 123709622509781) (lf 16175079617)) (node (node (lf 153933104447496) (lf 126459138850916) (lf 153933104447496) (lf 153933104447496)) (lf 139100905971885) (lf 6375989279) (lf 3375413)) (node (lf 125906229469349) (lf 127008023109831) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 1728595) (lf 16712130793)) (node (node (lf 7674638256168252833928) (lf 15772155968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846776247694688404) (lf 14832853203) (lf 3457285)) (node (node (lf 4093812749) (lf 16913358972) (lf 4093812749) (lf 4093812749)) (lf 105565935583406) (lf 193520556802128) (lf 3473729)) (node (lf 96218610196615) (lf 630851) (lf 2056427) (lf 3195245))) (node (node (node (lf 4765048839) (lf 15302156388) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 1531274456545771540) (lf 2072701)) (node (node (lf 3556941843) (lf 1597547) (lf 3556941843) (lf 3556941843)) (lf 136352328261800) (lf 68725987057749) (lf 3277083)) (node (lf 8191210140627843104910) (lf 680003) (lf 59930162274341) (lf 3539273)) (node (lf 97318121824421) (lf 6241787981) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 2751537157) (lf 13087604776) (lf 2751537157) (lf 2751537157)) (lf 132504104607913) (lf 52232641470535) (lf 8255168575)) (node (node (lf 2080563219) (lf 138552693194836) (lf 2080563219) (lf 2080563219)) (lf 68723839311931) (lf 1135030266232520916) (lf 3375401)) (node (lf 1466531) (lf 125908377247941) (lf 1612349146651181126) (lf 3490133)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 16175177905) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 105563719991326) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686285) (lf 53331750412305) (lf 1728691)) (node (node (lf 113810124955783) (lf 15772057652) (lf 113810124955783) (lf 113810124955783)) (lf 1387141674136125460) (lf 123159866687700) (lf 136355549806784)) (node (node (lf 18790662152) (lf 136354743648356) (lf 18790662152) (lf 18790662152)) (lf 4362592315) (lf 123710025162959) (lf 3522869)) (node (lf 6641602578041397330052) (lf 963883583311200390) (lf 132506789388457) (lf 3375461))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 6107619411) (lf 16711884985)) (node (node (lf 1812127763) (lf 14227767363) (lf 1812127763) (lf 1812127763)) (lf 4228177943) (lf 14967070875) (lf 3178765)) (node (lf 1279072875734843404) (lf 175926223028284) (lf 15101305041) (lf 3178821)) (node (lf 783718705347707014) (lf 1695949) (lf 68726792233005) (lf 3244399))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 11215908654132681342992) (lf 121510330785989) (lf 1711436586065690684)) (node (node (lf 434197) (lf 16643981379) (lf 434197) (lf 434197)) (lf 8254890043) (lf 8389402717) (lf 3522845)) (node (lf 123705863954577) (lf 1728707) (lf 1603340847750348836) (lf 3260747)) (node (lf 101716705222821) (lf 7315497029) (lf 13503516619794991923246) (lf 3539321))) (node (node (node (lf 335881) (lf 125355600674856) (lf 335881) (lf 335881)) (lf 1466419) (lf 1540282755446358038) (lf 210014908956734)) (node (node (lf 5838725143) (lf 14362173526) (lf 5838725143) (lf 5838725143)) (lf 4362575925) (lf 53332690034775) (lf 3506473)) (node (lf 55528357437477) (lf 954875284410613892) (lf 128108608413863) (lf 3424599)) (node (lf 1925293) (lf 7449747535) (lf 1007715) (lf 9663963152))))) (node (node (node (node (node (lf 286739) (lf 9664225296) (lf 286739) (lf 286739)) (lf 1925307) (lf 14027448519) (lf 679987)) (node (node (lf 1155085) (lf 136350717116456) (lf 1155085) (lf 1155085)) (lf 417811) (lf 118211661586583) (lf 16980582593)) (node (node (lf 5838725143) (lf 125359358771296) (lf 5838725143) (lf 5838725143)) (lf 68723570810925) (lf 6510338127) (lf 3309867)) (node (lf 55528894275589) (lf 6912860231) (lf 8781695141208057757862) (lf 3244383))) (node (node (node (lf 4630585349) (lf 123155906297886) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 123709085573265) (lf 2039929)) (node (node (lf 44533509398537) (lf 13087801408) (lf 44533509398537) (lf 44533509398537)) (lf 101716973740181) (lf 6376104027) (lf 3252619)) (node (node (lf 102815008776339) (lf 136354877866086) (lf 102815008776339) (lf 102815008776339)) (lf 4362592287) (lf 1843297) (lf 3506487)) (node (lf 56628003282983) (lf 5436383241) (lf 893035) (lf 3359079))) (node (node (node (lf 1543577607) (lf 14227767331) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 14295916691) (lf 8389615675)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 1396149972701069334) (lf 53332555817045) (lf 3375385)) (node (lf 10551960982613777367054) (lf 12953559217) (lf 1859683) (lf 3293511)) (node (lf 26940786663433) (lf 1794255) (lf 139104396091621) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 16643981347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 121510330671253) (lf 16980599021)) (node (node (lf 3556941829) (lf 123159530176596) (lf 3556941829) (lf 3556941829)) (lf 16845873339) (lf 123709890978005) (lf 3227941)) (node (lf 1335331) (lf 5167947781) (lf 1062977070778040484) (lf 3293521)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 1076488969238724782) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 16107307024) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 16040714439) (lf 2023635)) (node (node (lf 9961593105863934074886) (lf 13087703092) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 837768498751226002) (lf 9076770979996205891734) (lf 16712081633)) (node (node (lf 86871553228934) (lf 16107962464) (lf 86871553228934) (lf 86871553228934)) (lf 139100906021045) (lf 6376087583) (lf 3211569)) (node (lf 99517413531813) (lf 56630687948871) (lf 132506789404901) (lf 3440993))) (node (node (node (lf 78582687194285503361908741) (lf 136350046027806) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449485359) (lf 132506252353681) (lf 3080313)) (node (node (lf 7674638247921714299016) (lf 125357211287616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846777897163571364) (lf 6376087635) (lf 3350935)) (node (node (lf 119857371898002) (lf 16643981419) (lf 119857371898002) (lf 119857371898002)) (lf 516127) (lf 193520556818524) (lf 3375425)) (node (lf 6912598055) (lf 180325276237832) (lf 1941739) (lf 3506535))) (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (lf 16040452239) (lf 51132995625029) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184553) (lf 6241869909) (lf 3490073)) (node (lf 122606218076311) (lf 1597507) (lf 1876069) (lf 3424585)) (node (lf 1333088032240467976) (lf 1053962173398220994) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 1140924421) (lf 98967321215016) (lf 1140924421) (lf 1140924421)) (lf 106114751766673) (lf 990909030104334484) (lf 16980484285)) (node (node (lf 98966046916740) (lf 15772319828) (lf 98966046916740) (lf 98966046916740)) (lf 1548349) (lf 139103322218709) (lf 3227943)) (node (lf 811043) (lf 55531042086981) (lf 1892455) (lf 3391829)) (node (lf 876589) (lf 13758931085) (lf 16175194289) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 96217938927759) (lf 125356405981236) (lf 96217938927759) (lf 96217938927759)) (lf 33538661720085) (lf 136903762043093) (lf 138555110064352)) (node (node (lf 153933104447496) (lf 15301697636) (lf 153933104447496) (lf 153933104447496)) (lf 1135012671898730668) (lf 105784551419033653416149022) (lf 3391797)) (node (lf 125905424130181) (lf 118211393151111) (lf 132506789404841) (lf 3539297))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 5839167571) (lf 16712130745)) (node (node (lf 1204243) (lf 16107700288) (lf 1204243) (lf 1204243)) (lf 846777897163456660) (lf 16846135515) (lf 3514795)) (node (node (lf 6241296397) (lf 16644964472) (lf 6241296397) (lf 6241296397)) (lf 1581121) (lf 15101321433) (lf 3506497)) (node (lf 127005338443943) (lf 647235) (lf 1941613) (lf 3309933))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 35737416605737) (lf 1531270608053633044) (lf 68727732019293)) (node (node (lf 5704425491) (lf 1925315) (lf 5704425491) (lf 5704425491)) (lf 1531963) (lf 6510321749) (lf 3391773)) (node (lf 8191210140627843072142) (lf 811075) (lf 1603340847750594628) (lf 3162443)) (node (lf 101716168335525) (lf 7315529805) (lf 1957999) (lf 3449251))) (node (node (node (lf 2751602697) (lf 116559507521576) (lf 2751602697) (lf 2751602697)) (lf 132503030800529) (lf 52232641470487) (lf 7449862207)) (node (node (lf 188435) (lf 123159664394326) (lf 188435) (lf 188435)) (lf 68723570860085) (lf 1135030266232520908) (lf 3408169)) (node (lf 1859747) (lf 117111747289221) (lf 1612349146651181094) (lf 3539285)) (node (lf 1433773) (lf 1695823) (lf 16175145169) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 10603749406) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 6510223437) (lf 1126035161941164210)) (node (node (lf 927837190414786694) (lf 16107601972) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387137825643986964) (lf 136354006221012) (lf 3162371)) (node (node (lf 18790645768) (lf 138553766936676) (lf 18790645768) (lf 18790645768)) (lf 4362592303) (lf 123710025162911) (lf 3359031)) (node (lf 8412526040113757855906) (lf 1035941177349128326) (lf 136904835899561) (lf 3391845))) (node (node (node (lf 11074183301) (lf 548899) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 5839151123) (lf 1121531562716496056)) (node (node (lf 5570224147) (lf 14228676692) (lf 5570224147) (lf 5570224147)) (lf 170428463464486) (lf 14698569883) (lf 3244301)) (node (lf 1279072875734794252) (lf 175926223028272) (lf 15101272273) (lf 3227973)) (node (lf 1035923583015338118) (lf 1679555) (lf 13429788191944845590572) (lf 3260783))) (node (node (node (lf 13355835527) (lf 1335403) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 117112149942421) (lf 1711436586065559612)) (node (node (lf 696341) (lf 16644595832) (lf 696341) (lf 696341)) (lf 4228341787) (lf 68725718556749) (lf 3359007)) (node (lf 123708011454623) (lf 1859779) (lf 125909316706469) (lf 3293515)) (node (lf 6789194545579406164104) (lf 5167947789) (lf 132507192058063) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 126455112319016) (lf 92918464454791) (lf 92918464454791)) (lf 434227) (lf 1540278906820018198) (lf 210014103650366)) (node (node (lf 188423) (lf 15772336214) (lf 188423) (lf 188423)) (lf 68723839311925) (lf 6510338139) (lf 3522857)) (node (lf 29139809902597) (lf 1026932878448541828) (lf 127008828350631) (lf 3473751)) (node (lf 1433763) (lf 5436465167) (lf 1007699) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ea49ec3210679 0x1f5c3c7493f8712 0x19f24a1c6cb1283 0x251e19789458c86) (w 0x114a4a4c43708f9 0x19f24a5c65b0bfe 0x1f9c3cf494d8bfe 0x1aec3bc8480929f)) (q (w 0x254e08e89518d8e 0xa724aac5050901 0x256613f895781ca 0x1d2c4adc7f10ef1) (w 0x257e3f8871e92bb 0x46416089618d8e 0x2596072896384fe 0x1f924b3c509128d))) (q (q (w 0x25ae3c689698fce 0x25be297896d8cb6 0x224b8c5b909b2 0xafa4b9c06b00e2) (w 0x62c0fa832d034a 0x1a8435386e50e0a 0x62e004869f0d4a 0x25d6308861b0b09)) (q (w 0x2ba4bbc1030231 0x2561e7808d012a 0x11f44bcc95b0d8d 0x19f430082c092f7) (w 0x1adc3fa872712fb 0x25fe3be87810d66 0xb024c0c60708f9 0x10dc22a498384fe)))) (q (q (q (w 0x1234312839e930b 0x1fc43f749878916 0x11f24c5c7e31313 0x183c248498d92fe) (w 0x37c08a448b8916 0x263e06e829c8923 0x264e303899185fa 0x19fa4aac0fd12a9)) (q (w 0x225a4cac6bb0fde 0x265e44f88a30b8e 0x266634386851159 0x266448986931175) (w 0x22ec0af88309333 0xccc104499b9226 0x15242ba43318662 0x1b5e3f386d6933b))) (q (q (w 0x18b43f787f10fa1 0x1acc3ea862e933f 0x1db24d1c78f1343 0x269e3bc89a58fe2) (w 0x26a638c87d70db1 0x1cc214cc299027e 0x1f843ac49ab8fce 0x26be3f8878a935b)) (q (w 0x26ce29989b18fde 0x18224dac9a708ad 0x19f23e4c6bb0f92 0x1cbc4dbc6bb0fde) (w 0x26ee3eb87189373 0x26f63d687c70efd 0x1dba4dfc6030ab5 0x270e3c689c18fce))))) (q (q (q (q (w 0x1e2a4d7c9af0ef1 0x1e543c94995932a 0x1c5a4e3c737138b 0x190c33c49c99356) (w 0x2736011829e9397 0x1b644e7c7d70ee1 0x123222cc13f08b2 0x17fc33c49d18a3e)) (q (w 0x1ac43c6853493a7 0x1f4c31749d58ede 0x1dbc4ecc6b113af 0x19ea4eec45713b7) (w 0x246410449df8c86 0x27860b8818f032a 0x190c4f1c3230cf9 0x279e3f8872e93cb))) (q (q (w 0xcfc4f4c9a10e65 0x1aec397833e93d7 0x12b429849ed8fde 0x257c39744ad8962) (w 0x27c619f82bf13df 0x14c24f9c18f0411 0x184415845318a06 0x27de134820893eb)) (q (w 0x276614f89d90e2d 0x8cc15f49f984fe 0xc8c19f4233846e 0xafa4fdc9e9046f) (w 0x9fc14f49fd8e3e 0x2806300867a93ff 0x1d7a36dc6b70db5 0x7d41dd87070f12)))) (q (q (q (w 0x3ac14582b09407 0x281e075801c940b 0x1c260fa86af0e11 0x282638b87e70fa5) (w 0x156a505c94d08f5 0x1f9c38b4a0d8c0a 0x21a446f801c941f 0x1dd43ca871a91bf)) (q (w 0x1e843e387729423 0x28562ad84571427 0x19fa4f3c9e70fdd 0x275422d49ed93da) (w 0x285e3ca877493ab 0x1f5250cc27503d1 0x28763998a1b8fae 0x1e9a50fc9c10fa5))) (q (q (w 0x192433e4a218fe2 0x2896300867c9447 0x7d2513c60708ad 0xfac1e747078e0e) (w 0x253423e4a298966 0x28b635887209457 0x208640b88210039 0x6f4517c201051d)) (q (w 0x28c60b982cf0596 0x1fa2519c9ef0679 0x197c14e8a359376 0x28de06e84dd0612) (w 0x28ee13f8a398c86 0x197a51ec7d70fd1 0x3b45034a3f946a 0x2906191833c940f)))))) (q (q (q (q (q (w 0xa7438b86b10e62 0x137432f4a4384fe 0x241434388aa948b 0x1a6a523c30905fa) (w 0x197a524c5d50bf6 0x292e35986430fd2 0x1972526c6430cbd 0x28a42354a4f8c86)) (q (w 0x12ec3294a2988da 0x2922528c2030402 0x3b4236837b06ee 0x110c1ad810b003a) (w 0x261c27d89e294a7 0xb1415f80f30c02 0x1cbc35d871f0fde 0xafa52ac323067e))) (q (q (w 0x1aec38f8a578646 0xcf252dc71514b3 0x1a444784a5d8e5e 0x197c26a8a5f9152) (w 0x298e514898694c3 0x28ce1918a33057d 0x1f92532c2fd04fe 0x299e19e89ab9356)) (q (w 0x1cca534c7e70ded 0x174a535c6f90fae 0x19a42354a6d87da 0x29643974a6f8c3e) (w 0x1f7c3804a71846e 0x29ce04481f50d7a 0xa6a53ac6510c3d 0x190c18484dd147e)))) (q (q (q (w 0x29e6281847a94ef 0xa7253dc6bb0ef2 0x30400e4a7d8c0e 0x11a4235848d0082) (w 0x29fe22184b70976 0x28c406480c514c5 0x194a518c44305a2 0x5cc531c1bd0402)) (q (w 0xeec4d687ba9503 0xc94542c5dd1507 0x1fd43c08a0a950f 0x1c8c39386b30d6e) (w 0x282e1918503057e 0x1fd4544c7d70ef9 0x181c4f1847b1517 0x282e2818a0b0c02))) (q (q (w 0x1d3a546c327067d 0x2a463c78a8f8fae 0x1c8a549c533075e 0xafc54ac7f50fae) (w 0x1f3c3524a978cfa 0x2a6e00487051533 0x15942b482230ba5 0x87c11181e8953b)) (q (w 0x119415b4a9f8ba6 0x6542b385690cde 0xc5618a82089543 0xc52551c7d70df1) (w 0x2a643ad4315861e 0x194a54cc3bb0012 0xa2c30f80cf05da 0x2a9e4b5865e954b))))) (q (q (q (q (w 0x27cc1594aa98a6a 0x2aae13f829a93e7 0x1562556c7e50cb9 0x29ec3b64aaf8bfa) (w 0x1dbc3f3874c9563 0x27f635d89fc9567 0x159a55ac2890411 0x193c30f4ab78b9e)) (q (w 0xac255dc28d1573 0x181415f4abd85de 0x2b0613f82be957f 0x19f2561c1810ab5) (w 0xba419a4ac59362 0x1ab20a9c15702a6 0xa2c06742e98d5e 0x1ab617782b6866b))) (q (q (w 0x15a410f85f514d9 0xb340ca856703d2 0x187c17382ae843f 0x7a413682090512) (w 0x114c30185568d5f 0x1e7e358876f0f3e 0x1c9c536c7950f01 0x2b2615282d0958f)) (q (w 0x14ba565c5030a5d 0x2b363bc86bb0f16 0x135421b8acf88f6 0x2b4e321865a95a3) (w 0x115256ac3231581 0xcf256bc4d701d2 0x22ba4e3c52f138e 0x270c2974ad986d2)))) (q (q (q (w 0x2b7621b847a95b7 0xcf256fca670cbd 0x2b8614e89c99392 0x2402553caa70a5d) (w 0x19724aac82d12aa 0x2b1c1614ae39356 0x40c13f848115cb 0x282c45b4ae78a06)) (q (w 0x2bae26e852e95d3 0x1ac45564aed8f16 0x2bbe3ca8752955b 0x1b42578c27d1465) (w 0x2bce08f86d18d72 0xeba57ac27f146d 0x3cc08e4af780fa 0x2bee1b4845a95f3))) (q (q (w 0x2bea57ec36908a5 0x273c3f44aff81be 0xd8432d845b1603 0x2c0e2b385690b6e) (w 0x1dd432f85ff08a9 0x1c6c35986b70fd2 0x1a9400447198e32 0x1dc422a47758d4e)) (q (w 0xa743f486070d66 0x1152582c7190cbe 0x1dba558c4371562 0xda422d81cf14d2) (w 0xa7c303845494d3 0x190c1848b04960f 0xeb2584c0e509aa 0x140c5674b0b86d2))))))) (q (q (q (q (q (q (w 0x2c3e177865e961b 0xb12588c0770239 0x112453a4b1381e6 0x2c5603e83ac94eb) (w 0x2c1258bc369112d 0x1f12582c0e505fe 0x16dc2fd4b198e12 0x14d432d84191637)) (q (w 0x1acc3c687e9163b 0x13543b787710d62 0x1e2c3f18b1c963f 0x1f843514b2189aa) (w 0x16a42ee80090f76 0x19ec0b680ff0a0e 0x2c8e15f82c513c6 0x2af2592c3dd0cb5))) (q (q (w 0x94c19f4abd81a2 0x2c863978b21164f 0x1a843d983690b81 0x13fc28383bb0eae) (w 0x14bc18185a707ba 0x1f943c9865f0cb6 0x1cc439b86b10d6e 0xd4426a8643067e)) (q (w 0x1f943c98b1c9653 0x1cc439b86b10d6e 0xc1419e4b1d89aa 0x2ca41298b1d1657) (w 0x149c32a83370d36 0x16042be83230c86 0x1acc3a783a8963b 0x116a594c5350f1e)))) (q (q (q (w 0x250437c4b2d81a2 0x1ae437f46f98a6a 0x1ca635c87288dff 0x1ac41298731067d) (w 0x181c229876f163e 0x2c8435d871f057e 0x16042be81a30646 0x149c32a83370d36)) (q (w 0x250632184d5163a 0x5cc0ea81db0d5d 0x14d454883aa83ab 0x1abe145801c83b7) (w 0x227a58ec1b70411 0x2cc64458b2f8d22 0x21c4599c6911109 0x1acc3c78534966b))) (q (q (w 0x2cde1d7874f8e9e 0x27fa59cc3691235 0x1ae438e4b3b81ca 0x1c763bb8b3b0d73) (w 0x7d259ec2730169 0x28ec5984a9b9536 0x2bc4074b319282 0x21420c842307de)) (q (w 0x159c021853506fa 0x1fa432d85b70aca 0x2cfe11e82470f1e 0x1f45a0c0df023d) (w 0x2d162db865a9687 0x1acc3658b431109 0x1134321835b167e 0x5cc0de869109aa))))) (q (q (q (q (w 0xfb41be4b3f80ca 0x87c2b38569006e 0x298c30f4b43832a 0xdf4225828b0782) (w 0x15942b38043003a 0x298e032817306b6 0x2014123823d015d 0xdc01e8b3f037a)) (q (w 0xeac1be84190846 0xe0c1ad836107da 0x704226806502e6 0x1f94358874d00fa) (w 0x190c26a85b70cb6 0x20740858158967f 0x130454e869112ce 0x91452886530782))) (q (q (w 0x5cc0de8201048e 0x112c145861f0caa 0x18842b4819b003a 0x2cfc4384b4782e6) (w 0x6f40fb85d30d22 0x1aec3f78b4707da 0x16dc5a1865b0fc6 0x1940b9835b0b5e)) (q (w 0x1954226857f0afa 0x2cc44a0864309aa 0xdf41e18a62967f 0x15942b38043032a) (w 0x18841ad8b31167e 0x1954226857f0afa 0x108c37c81ca94c7 0x72e03e880f04b2)))) (q (q (q (w 0xa720edc42303b5 0xbfc07286010e32 0x1c140fa46f9960a 0x196c58084548e0b) (w 0x11542ff865a8e33 0x2cfe2fe8556960b 0x18fc24281d5163d 0x15f431081b7059a)) (q (w 0x190c45a857f0b02 0x75458a887083ab 0x116c3b786b10e9a 0x13541c1869115b2) (w 0x2cd459c8b1483ab 0x2d1e3b786b10e9a 0x116a5a4c75b0775 0x2d1e26a8b471672))) (q (q (w 0x1aba5a5c30d0411 0x63c11382af0116 0x9cc0ad834d0662 0x20b44ea8423101e) (w 0x196c17785b7125a 0x1fbc3f4896714c2 0x1db43b886bb0d66 0xb2c5a38b3908b6)) (q (w 0x250459881d50d36 0x149c1c1835b0c86 0x1954226806502e6 0x75606f8a6309aa) (w 0xadc15881930d5d 0x185c17389f2844f 0x17fc32f42e78b6a 0x1dbc3f284530d5f)))))) (q (q (q (q (q (w 0x1f444249418d62 0x2986034811e93e7 0x2aea531c2cd044d 0x64400e82090896) (w 0x135c4ea4abb832e 0x1c5c3f386c89663 0x2b260eb8ac89673 0x221403e80df14d1)) (q (w 0x8840cf4a699236 0x1bfc0e7419f8556 0xa7a5a3cb150eaa 0x2d3638b876f144e) (w 0x39408f86c90d62 0x2ba5a7c07d113e 0x10c1f383ef010a 0x2d4e57783a896a3))) (q (q (w 0x73c20c86fd06d2 0x246c01a803b015e 0x203c5a885650342 0x22dc03e8a5504b2) (w 0x22141ad838302f2 0x6f40fb8247047a 0x187c2da864d079e 0x1940b9862106b6)) (q (w 0x18f41ca857f0afa 0x1a1c34181d71592 0x13145344a558346 0x10c2b2819f0ce6) (w 0x295430a844b003a 0x15f4032817306b6 0x5e434181d70afe 0x253c37b419f8346)))) (q (q (q (w 0xda40e7855d14ab 0x173c442891b00fa 0x199c30f8449079e 0x2b240cf85af0b6e) (w 0x68c310835b03ae 0x1a1c0bc83950afe 0xd842b2419f8d06 0x88611082b083af)) (q (w 0x1f448d8369168d 0x6f4517861e94d3 0x10c2b2819b0cce 0x28be0b98621001a) (w 0x6745a7822303ad 0x72a0ebc17914d2 0x91c11e8b5109ae 0x19340de8565079e))) (q (q (w 0x75c145861f0cce 0x24b45348a2f003a 0xe0c1ad88b7110a 0x15fc03281a302e6) (w 0x1a0c3438179072a 0x18840cf863f090a 0x2ae410441cb8afa 0x2d320ebc18f0516)) (q (w 0x227c0728ac1145a 0xc8c48d836903ae 0x5cc45b892d1576 0x75e0db81790346) (w 0x28b613f8a5b1675 0x18841ad81d70039 0x75e2bf806502e6 0x64c45b8a2d113d))))) (q (q (q (q (w 0x18fc24281cb03ae 0x5e43438683033e 0x67e2be81a30c42 0x22da0e5c0e5053d) (w 0xbf451941d78d06 0x68c53281d6945b 0x28be341889e83af 0xbbc15741d783ae)) (q (w 0x1ccc52b833d04fa 0x1b2c35d86b30e3e 0x187a52dc3230d8e 0x9ac104864f0512) (w 0x1a403c81e9101e 0x121452d80df023e 0x1a0c31f88b7125a 0x68c0b981d7059a))) (q (q (w 0x1a1c0db819f0afe 0x187a0ebc6210afa 0x1d42335c2af0cd6 0x29a636687518f8e) (w 0x278a55ccab308ad 0x1fbc52b8abb8c02 0x2d1e35d8ac98e3e 0xad25a6c5330f16)) (q (w 0x1dbc22d4b4f84fa 0x1ccc19f4b518d62 0x1f403c880096ab 0x17462e8856696af) (w 0x14ba5acc0fb0589 0x258408f4b5b89ae 0x28ca5aec0e51582 0x47c13e80d10d5a)))) (q (q (q (w 0x2d7444f8a5b0cd6 0x22dc442832300fa 0x68c31086870d06 0x15fc0cf81d70c7a) (w 0x1ab65128a568cd7 0x38c07f84c71531 0x47c08e852f01ae 0x2b2435d86c70f16)) (q (w 0x296e5a6841f0836 0xb145a6c9610239 0x13ec4c380f316bf 0x2214191807d14b6) (w 0x22dc46c892b10c6 0xd6c33586870d06 0x75c1ca80650346 0x18041438b228cd7))) (q (q (w 0x1aec38f87ef14ae 0xda41918b150e96 0x246c45b88d9110a 0x7c55b86870d06) (w 0x112c224801d079e 0x6f410182290cd6 0xe0c1ad819f03ae 0x1940d181730ade)) (q (w 0x67e1ca857f0afa 0x112c09480c31549 0x2c8c0ac801f003a 0x5cc1148247048a) (w 0x3cc52b82870c02 0x75e19181a3058a 0x115c335c9c10d91 0x296e0718073023e)))))))) (q (q (q (q (q (q (q (w 0x1dbc552c4d308a5 0x1cc43ad86b10776 0x8bc352833f0d4e 0xda452d8b230012) (w 0x75c0de8b43123e 0xa1c45180ff0cf6 0x141c41886010c0e 0x2b0416284fb09fe)) (q (w 0x1fbc5648b5914ae 0x5cc310856f0e3e 0x24d4499844d0346 0x75e19188e110d6) (w 0x1a7e350869f0011 0xda44448b43123d 0x37c08f845700fa 0x1134303827f1146))) (q (q (w 0x1f40e746a1926a 0x72c4518b431112 0xda448f856902f2 0x1d6e49a844d06c2) (w 0x34458a8a631111 0x1940b9838306b6 0x298e26b845a94b7 0x18f44c34a5b94b6)) (q (w 0x253444484fb03d2 0x1f40798179086a 0x25940e5845700d2 0x296c45180e516ba) (w 0x1c8c35987f50eb6 0x1940d1835b14ae 0x94c17786a10646 0x1d2c3b6833f067a)))) (q (q (q (w 0x1b1c37a87150e5e 0x1941ad81d70d76 0xc8c1ca857f0afa 0x1a8634888ba83af) (w 0x2d620ebc93903ae 0x39408f4723865e 0x7540cf81d68eb7 0x1ac43b78454833f)) (q (w 0x135c22a41d58d92 0x1dbe06f811883af 0x37c26b83831561 0x296e0cf8905130f) (w 0x1b3437dc7c70df5 0x25dc4bc847e9563 0x11fa591c4370206 0x140c5684ae595ca))) (q (q (w 0x19ac08c4ad18706 0x2c825aec4551687 0x1a6c1918a5712be 0x18fa590c8ab0a4e) (w 0x18841668b61893a 0x224c226857d0a4e 0x67c52d8ad11612 0x115458f890096c7)) (q (w 0x2c7e26a86010c0e 0x2c7e58f86431641 0x8f458f82cb16c1 0x149c3108b63037a) (w 0x15f403281a302e6 0x2c24449844d0b02 0x296e0cf8a5b15a2 0x1cc435887e51499))))) (q (q (q (q (w 0x3fc08e4ad19482 0x1a944b980091613 0x37c52d46a58d4e 0x25ce0ad834c8d4f) (w 0x1ccc52dc7d70d95 0x2c8619082c4963f 0x1a0c0cf89871201 0x181c161419f8d4e)) (q (w 0x116c1d385348d4f 0xd6c1ce4987823e 0x177418e8b1896c3 0x2c6633c867d0472) (w 0x47a5b1c0dd023d 0x5cc0de4b6580e6 0x23c25b4c06516cf 0x2db60cf8b6b8d06))) (q (q (w 0x28ca5b7c1390a5d 0x22ac449827f148e 0x11aa523c5030346 0x81c1e74b71898a) (w 0x3242758b73851e 0x11b4537846b07d6 0x13ac5b9861e94df 0x104234866909e6)) (q (w 0x123453780c1003a 0xd6c1ca84970886 0x15fc03281730c42 0x291e27d8687148e) (w 0x1cbc19e82fd113d 0x291c1918ac90d76 0x1a0c45b81a30d06 0xf3a523cb6d0d0e)))) (q (q (q (w 0x11b423583eb09d6 0xd6c1ce84970886 0x68c1c18ae894df 0x1a1c53783951202) (w 0x5cc0328a070d06 0x24b45b68a4706b6 0xdc00e4a478d06 0x7a430e828b08de)) (q (w 0x89c0c7821b0566 0x111c00e4a6f940e 0x281c159861f0326 0xf2427b8a6f156a) (w 0x125c1ce83bd078e 0xb34113863f05ce 0x15fc2be8621036e 0xd6c0b98065140e))) (q (q (w 0x1fd44f18b34844f 0x190c281877d0d66 0xe0c30f843514f2 0xb9e44188890ca6) (w 0x2064438834902ad 0x1acc3fa896713c6 0x190c28184810efa 0xe0c173828b0222)) (q (w 0x103420883c71112 0x21e4081835b073a 0x12042628acc8223 0x74021850308de) (w 0xac415b861d0516 0x80412281030222 0x18fc24b887916d2 0x15fc2be86210706)))))) (q (q (q (q (q (w 0xd6c0b98065140e 0x4465238527044e 0x21e2173c6a708fd 0x187a353c3831416) (w 0xc141e784b715e2 0x110c235846d07d6 0x15fc0d1835b072a 0xb2c43886a71106)) (q (w 0x188444481110c7a 0x5cc0328a070346 0x149c523822706b6 0xf1c52386528223) (w 0x1a9e032835b073a 0x29243bec37b0ad1 0x1a9c30f8447003a 0x188416582a30556))) (q (q (w 0x5cc2bf85810afa 0x8040fb8527148e 0xe7420383bd047a 0xa8e032820306b6) (w 0x1d2c35d877912a9 0x11bc1b08383162a 0xd2427b813102aa 0x1df42ea85fb0d36)) (q (w 0xacc30e828b003a 0xf1c1de8a070a4e 0xd6c1ce840d080e 0x25fc197882c8d4f) (w 0xe0c081850314f2 0xd2409881551202 0x66c2ea85fb0d36 0x187c21a8447003a)))) (q (q (q (w 0x103420383c7077a 0x1a9c154835b073a 0x91c122823d0546 0x4440fb82010406) (w 0x16042bf8a470a4e 0x18840b980650afa 0xf1c1008a470ca6 0x194101835b073a)) (q (w 0x18fc165831682ab 0x15f43108155092e 0x55610081f7148e 0x43c29a841914a5) (w 0x187c359828b0f1e 0xf3c08e84b70d96 0x1f426283eb01e6 0x11ac236848d0596))) (q (q (w 0x125c2218a290c7e 0x15f42938621072a 0x281c523857f0b02 0x4441ad817300ca) (w 0x446101823d03ee 0xad4151c0430039 0x11ac238861d088e 0xa8c2374581940e)) (q (w 0xac415b861d0516 0x19450385810c7a 0x13dc0aa835b02e6 0xf1c1de8527148e) (w 0x1941ad8111073a 0x55658f811c8223 0x1f408e42a38682 0x6f22eac6c70b03))))) (q (q (q (q (w 0x5cc29382270222 0x2b2a088ca4700ca 0x2b420dec6b70f26 0x1a9e182822789ba) (w 0x291c0cf811111ea 0x4460cf811114be 0x73a359c0e1023d 0x1c7c16146b78302)) (q (w 0x28ec44846bb8d76 0x444523819f11ea 0x1b2e3488938833f 0x1c7e13f8a371176) (w 0x28c430f8a7f1501 0x299438f4793859e 0x28b445d471f8346 0x187c49a8a31059e))) (q (q (w 0x1c7c30086410c86 0xe5424b84430c7e 0x1940d1862106b6 0x444523857f0afa) (w 0x2b9c482471f833e 0x68c523871f1476 0x180432f471f8706 0x1c5c3f2829d12ab)) (q (w 0x26bc29946b18d62 0x29a408e47178902 0x26be03e811e8fcb 0x140c43c4a0781ba) (w 0x132421e8b0c9453 0x2cbc505888a945b 0xe0c0d1871f1126 0x1e5a518c3950222)))) (q (q (q (w 0x28de29780d115e6 0x228a524c30515a1 0x1e4c4454a538d4e 0x18fc38f889d14a6) (w 0x5cc1ce8443092e 0x444523857f06b6 0x1942be819f1462 0x1e2c56541118c42)) (q (w 0xe763218660833f 0x9f4159457d8b6e 0x19863f8874a8aff 0x2a9a38fc9c90535) (w 0x1e4e32184dd0612 0x187a4e4c4430919 0x1e12176c2ed05d6 0x11fa3c2c3bb135a))) (q (q (w 0x2d2a4d6c2c7158e 0x80418b4a318622 0x27bc1624a4783ee 0xfb42b34a53867e) (w 0x1512532c56914bf 0x37c5914a69880e 0x29fe221846c94df 0x1e72540c3050681)) (q (w 0x2c0432f4ab58fe2 0x138c564c985158f 0x18fa565c30901d2 0x2d345ac4ae7892e) (w 0x47a574c32301f6 0x1f40e84af19562 0x11fc301857495e7 0x37c2718984961b))))))) (q (q (q (q (q (q (w 0x2d2e4bc8116966b 0x190c2718ac708a9 0x2d362718454958f 0x1fd25b6c66b022d) (w 0x15342c44b738fae 0x12225bac6210b22 0x125453f4b778a3a 0x112428c848896f3)) (q (w 0xda44df845696f7 0x2dfe079811696fb 0x2e062ab85fd0cb5 0x11525c1c0df158d) (w 0x28c25c2c949134e 0x45a5c3c313126a 0x2b6422b41d583aa 0x2e2e20785e49713))) (q (q (w 0x2e362ec85db1405 0x11fa5c7c6030af1 0x10dc1c48985134e 0x1e543d78578930b) (w 0x11fc4d687810c0a 0x26b658086628f03 0x155a5c8c7950f45 0x2dcc3d54a139426)) (q (w 0x1fbe4d287ee96e7 0x1e823d6c7c70f59 0x164431f47a18f8e 0x28f43ea49a58c42) (w 0x28f6314865f0fab 0x256c3e84b938c86 0xe243148481172b 0x2e662718b92972f)))) (q (q (q (w 0x2e6e3148b9508f9 0x27225cec99f1289 0xd842ad49c9892a 0xcc01a82b6973f) (w 0x18a450f8454806b 0x2e861c48900943f 0x11fc2ad8ab50ef1 0x1de62a4838906d2)) (q (w 0x162255ac0d11699 0x1f6c3144ba380b6 0x1d4e3a98795174b 0x15a25cacb950c51) (w 0x2c0432d4ba7806e 0x2eae30d82ae9753 0x225d6c61b0565 0x18942c442e985d2))) (q (q (w 0x18a25d7c54d0b1e 0x24c05947d58faa 0x2ece0cd82b29763 0x18a25dac5490aed) (w 0x8841594bb78fa2 0x2ae655c83ac8443 0x1ce25dcc259101d 0x15242bc47398e76)) (q (w 0x292a5dec3891777 0x2ad43b8830509c6 0x292e5c886ce8ee3 0x19863d386610759) (w 0x11aa3d3c7d70f55 0x3a45a647ab89de 0x2ad62a685828faf 0x2b2a5c2c4371709))))) (q (q (q (q (w 0x1cec3714acb8c86 0x2e4619389ea8dc7 0x247a5dfc3051251 0x5d41474bc186d2) (w 0x194e2da8652851f 0xe7a2f3c5b10bcd 0xd641be439f86b6 0xdfe1ac837e86fb)) (q (w 0x6fa1c0c3590701 0x16c42f241bf82e6 0x174e2d785d28bcb 0x6720d0c1710341) (w 0x188c573419d82e2 0x2e2e2d88b8a95cf 0x170a2e2c5a70b89 0x169c2e045c38b4e))) (q (q (w 0x16fe2d385be8b83 0x11020d9c16b0365 0xd441b9444186aa 0xe4e1a9839286e7) (w 0x17720c4c1690311 0x16ac2a545dd8b52 0x6360b4818c8a97 0x2e3254fc5af153d)) (q (w 0x5c04a4b8d8b52 0x62e0b4818a812b 0x22355c6ab0011 0x1aa400446a38d46) (w 0xbe35a802e8013 0x7d2354c70103e9 0x1c2c11d41f58e06 0xb8639582e08477)))) (q (q (q (w 0xeea35ac7570775 0x1d741dd47018eb2 0x1c2e3af83ba8e07 0xf921ddc7610775) (w 0x1da422043e58ec6 0x11063b584408e57 0x152a3abc7990a95 0x1f2c304454b8f36)) (q (w 0x18263e686088eb3 0xb8236fc7f10dbd 0x1f9c1f242e18fce 0x1d663f3875887cb) (w 0x8ea017c7c7005d 0x1e54367423b8f8e 0x1b863ca86e08d9f 0x1b1236ec73b0db9))) (q (q (w 0x1f7c35446c58e76 0x1ad63ef86b48d53 0x1a8a39dc7e10f69 0x1f840fa46a38fc2) (w 0x1c063f0870083eb 0x1b9a3abc7e10ead 0x1f3c37746e78f9e 0x1cfe3e7873e8ddf)) (q (w 0x1caa3a2c7cf0e89 0x1f043df472b8f9e 0x263e080088ebb 0x1b0a381c7c10e05) (w 0x1e243a046c38f12 0x1d1e3c487468e83 0x1aaa3afc7890ecd 0x1e2438546ab8f12)))))) (q (q (q (q (q (w 0x1bae39686ea8e17 0x1c4a379c72d0de5 0x235c00e47138e5a 0xf161e2801c8e5b) (w 0x721aec35d0039 0x210400e435986b2 0x1d8e46a801c8ec3 0x721a7c34f0039)) (q (w 0xd7c00e435b86b6 0xefe1df801c86bf 0x721e5c3cb0039 0x232c00e476790ea) (w 0x1dae45f801c8ed3 0x723c4c8a70039 0x236c00e479591c6 0x1e6e461801c8f33))) (q (q (w 0x723dac8cf0039 0x223c00e47bf918e 0x76404801c8f83 0xf3a00dc01b079d) (w 0x441e747c7908a 0x5e00b83ce8023 0x1cb21e7c8610f8d 0x59c3b0472d90c2)) (q (w 0x1d8e42f87628ec3 0xd7a1a7c843069d 0x5bc2a5435f82ee 0x1d5e0b787568a97) (w 0x1da23b3c8350ecd 0x21243b5476990aa 0x1e2641e87888ed7 0x1e623cac86d0f29)))) (q (q (q (w 0x21343cd479990ca 0x1ed642c87b48f37 0x1f023dfc8510f7d 0x1ffc00e47c19072) (w 0x87e2cf821e803b 0xd0204ac00b0129 0x283414d47c793d2 0xa0454d47cb8302)) (q (w 0x253c3e547cd8506 0x6c46f47cf941e 0x1f7e4988011002e 0x1f863fd87290581) (w 0x1f9e3158a090539 0x1fc60ca828b0565 0x1ffe3168a1d0679 0xf745014809864e))) (q (q (w 0x15642ad85a70422 0x10fc1c587749083 0xaca422c47d0902 0x25fc4a448498326) (w 0x20261828808909b 0x123a42fc4c50a5d 0xbbc1a0486181e6 0x8fc12580aa90eb)) (q (w 0x223e01f82ae8157 0x229e21d84391531 0x22fe26b80df13a9 0x47c461c66b08b5) (w 0x135c465c0df118f 0x1d3e3a783b0919f 0x180c15b81790ab5 0x253c22d845301a2))))) (q (q (q (q (w 0x289c14e48d59382 0x2a6a46bca0f1382 0x82246dc1a7035a 0x1dd2132c26f04ca) (w 0xc641a6426f81ee 0x282627f8a2291c7 0x47a506c1c70589 0x6ac5da4a1d81b6)) (q (w 0x3c602080f09447 0x289e08e82bd03a1 0x73254cc0f71531 0x33a5e1c16b02d2) (w 0x2f1e2258bc58216 0x289e37f86d1144d 0x17125e4c0df08ad 0xba22e2c70b0f6e))) (q (q (w 0x38c06b8bcb81fe 0x4625e6c11f023a 0xba25e7c0f701ae 0x2f345e8c07100d6) (w 0x26c42974bcd979e 0x131c27f8a09179f 0xa1407b82c097a7 0x6a40d2870905d2)) (q (w 0x74c0e8818302fa 0x2f5e14382c097ab 0x2f445ea4bd981ee 0x1bec3ec4bd197b2) (w 0x131c22946338c66 0x2f6e27f852e97ab 0x253422a4bdd898e 0x1e343c589c11312)))) (q (q (q (w 0x181c1604bdf8a5e 0x2f6e2658bda97c3 0x4725f1c3ef0119 0x3b43c44be581f6) (w 0x3dc069811897cf 0x2fae0d5857897d3 0x2fb607580ed069d 0x74a5f7cbd10775)) (q (w 0x3b42354bf180fa 0x148c29087de97e7 0x2fde06986aa97eb 0x4400b801b0f11) (w 0x2fee30082be97f3 0x2ff603e83690761 0x1d62195c32b0cf9 0x1564429444f889e))) (q (q (w 0x9ba5ffc16902de 0x3cc2c0426f81fe 0x2836506811c9803 0x2f2a601c0fb0581) (w 0x47c5f4811d01b6 0x1ca44c4897c9797 0x14d24bec7970f16 0x16b432d4c0589aa)) (q (w 0x30261428758980f 0xbe4605c6470cbd 0x303e4b48ad2981b 0x237a608c0690229) (w 0x19ea609c10b021a 0x114a60ac22d045e 0x19fa60bc35506a2 0x47a60cc22d045e))))))))) (q (q (q (q (q (q (q (q (w 0xb5415b4c1b81a2 0x47402881ce983b 0x307e37f86d100d6 0x9742e1873b0e1d) (w 0x170a39dc21107ae 0xf5c610c6b50f66 0x3082611c5a70422 0x30961088c218b4e)) (q (w 0x8b41158bfb1829 0x152402a839297f7 0x7b41068841039e 0x1c3c3a18bfb04ba) (w 0x309e20084ff0e02 0x974614c6a90e19 0x30b6015855c9857 0xafa3b2c6b50ec9))) (q (q (w 0x70c15f4c2f8652 0x1ca42ab855d0c0a 0x30c63e9894f0fba 0x30ba619c2110b85) (w 0x1aa40e18c2f850a 0xd441ab87b30ab6 0x169c61085c3107e 0x1f4c4a787dd0e52)) (q (w 0x4740e382c2986b 0x47a0e3c6d10e52 0x1c3412e4c378056 0xd441b6820d0d3e) (w 0x2c5261cc5570ab2 0xeec61382e906da 0x3fc61c85ab06ae 0x1f408f811d0172)))) (q (q (q (w 0x1f4c4a786ff0da2 0x13fc1fd87db15de 0x1f444c48bfb0e76 0x309e31887dd0e52) (w 0x2fec39d8bff083e 0x26243e9894f0e52 0x18c43ee83370fa2 0xd4458a4c398846)) (q (w 0x5e45a74c3b86a6 0x2d3e4a785590eb2 0x27142978c390a69 0x156261cc6310fb6) (w 0xba40bc83bb0b56 0x30c4177836d183a 0x2ffc6138323067a 0x308c06880b901fe))) (q (q (w 0x107c61d811f023a 0x1b4439c81c100fa 0x2bbc3e9894f0fba 0x13fc1fd86310fb6) (w 0x30c618d8706984f 0x14bc61c8423184d 0x18c43ed89c50a6a 0x30e62ee867a984f)) (q (w 0xeea61ec6050af1 0x16e412e8c3f8e26 0x196c60a820f0b4e 0x190c5c984ff0a0e) (w 0x8b411582c49883 0x30ac16d87589887 0xd5441f88d106ae 0x2e4c6208c15041e))))) (q (q (q (q (w 0x73a620c9690c86 0x8b415f4c458306 0x301e2d38c06988f 0x312632a83370d31) (w 0x312e0b58169039d 0x149c62484231881 0x14d43e987d11312 0x310631887db138a)) (q (w 0x1e7a624c20f0cc9 0x302a626c5b906de 0xf4c5c04c0b85ea 0x31046134b818b72) (w 0x313e0bc8c1c984f 0x1f6c4e28c270a5d 0x14c2bc4c278c62 0x8bc1158bb498a3))) (q (q (w 0x1c4071811e98a7 0x315e3d087d898ab 0x31662a4862f0ab2 0x115422d836f114d) (w 0x10142ba4c5b982e 0x1c461b4c5d8802 0x31460288c50986f 0x47462fc6d10fb9)) (q (w 0x1cec2ac4c618c5e 0x71c62181c90c0a 0x318e3688729023a 0x7c60f8873b17fd) (w 0x30b2632c5490aad 0x106c5a44c2d8306 0xf6c1f0855c98cf 0x2d24069877498d3)))) (q (q (q (w 0x236434588a498d7 0x4dc0544c6d91c2 0x3fc07b86a28153 0x60c12e811d0e1e) (w 0x4de0b4820d0392 0x16ac61b8a99038d 0x2ffc2ac855d0c0a 0x1b4460f8c69184a)) (q (w 0x1b0404880a8838f 0x47c07f80f70d46 0x7240c18137023a 0x142428381c702d2) (w 0x1b143688529094e 0x1ef41fe85dc8123 0x17f461b87750cf2 0x15642ae8c1f01ee))) (q (q (w 0x7c409b8c6318b2 0x1f4c4a786d10e76 0x1ca43e8898917f6 0x14cc21186310fba) (w 0x309c6368bfb0122 0x1f4c4a787dd0e52 0x1f6c4e287d11312 0xf8461240918c62)) (q (w 0xc743dd8c388153 0x17f42d58a030e02 0x253c634855918b2 0x18c43e889890fa6) (w 0x34416a857e826f 0x7240e1811f14ae 0x2a45ff813702f2 0x309c0e084a70a0e)))))) (q (q (q (q (q (w 0x253c3ee86d10e52 0x95419b86310fa6 0x1ee209bc09104ae 0x71e2d38c330e12) (w 0x7c62d685a90cf1 0xc74265841b1405 0x34460e82ef067a 0x5e40b481c9023e)) (q (w 0x1f7436887390382 0xf5412b8255066e 0x7c43ed89c50a66 0x72631887d11312) (w 0x71c054831d1411 0x31642fe8b188153 0x1f4c4a780a90ab2 0x18c43e8898903e2))) (q (q (w 0x17f40e385588153 0xff433f8679063a 0x26243e9894f0152 0x2a61ea86310fa2) (w 0x2a42bfc07d1895 0x309c09b85330392 0x1f6c4e287dd0dfe 0x24412b82550c62)) (q (w 0x4de325867c8153 0x30d42ab41c9863a 0xd441ab83b50772 0x95412b80a9076e) (w 0x18c43e9894f0122 0x2a61f085568123 0xba426584db0775 0x1b4408e80f701fe)))) (q (q (q (w 0x18c21dcc62f0fba 0x152462846c198be 0x1cee221846e8d8b 0x19e254cc2ef0679) (w 0x2ffe283853307fa 0x307e2dd820f0cb9 0x1972612c31d0679 0x106c1d74c35967e)) (q (w 0xffe1ff8532986f 0xec261cc04306b1 0x2abc60f4c4b8846 0x13740484aaf8b76) (w 0x30c419e4091984e 0x47c06d81390d56 0x160407b80ff00fa 0x18c43ee87390da2))) (q (q (w 0x214c48b825504ae 0x1c45e54c1f9192 0x307c34588ae984f 0x2c260358b08983f) (w 0x246c26e8c1f123d 0xa40e74c1f8122 0xc6c179833c9863 0x214c61382e898c7)) (q (w 0x309e07b8b091192 0x309c27f841f0775 0x309e1fd88c9122e 0x271429785350b02) (w 0x18c43ee87db0da2 0x6c00b876898d3 0x307c6344c6f8022 0x170432d40918122))))) (q (q (q (q (w 0x31261088c48983f 0x74a634c3610e75 0x2fc2638c18300e2 0xc9419f4c7382fa) (w 0x31de04889fa98eb 0x22a263cc6cf0231 0x3b43ca4be797ce 0x31f6360811898f7)) (q (w 0x2bbc3ed4c7f81a2 0x320e31883b11903 0x2e1e189886d170d 0x47c1d880d118d1) (w 0x1dd45a4807d0836 0x2c2445288b31152 0x2ec60ad8bb098d3 0x23d2642c5fd17fd))) (q (q (w 0xe4a643c8f10d16 0xd841d883ad0836 0x74406881ab0e76 0x1d0c643807d023e) (w 0x2fa46348c6d0d46 0x31c426e84cb09b6 0x1bfc5778b091786 0x18bc3ee87db0da2)) (q (w 0x31a663b84c50122 0x47c0e980d1189d 0x31a626b8c68989f 0xcfa61cc1711871) (w 0x18c43ee8739144e 0x1bfc6274c7780fa 0x18c2627c1c10da2 0x22409e4c878fba)))) (q (q (q (w 0xba41dd86bf0962 0x107c20d84230eea 0x14bc02880b902fa 0x31c40e981d10a6a) (w 0x1b744e2811d023e 0x1f743ed86d10dfe 0x2fe2258c07d0c62 0x1ef42ee4bf9916a)) (q (w 0x169c2d585569913 0x3236325867a9917 0x301c60681a50e0d 0x323e37f81d11786) (w 0xbbc16e84af169d 0x1f4c25883bb0e0a 0x14d420f852f07f6 0x74c0be80d1138a))) (q (q (w 0x47c05c877505d2 0x744368811d00a2 0x1f6c5778c3b00fa 0x1f7437f8bc318e2) (w 0x16b433d44b18c62 0x177458a85530962 0x289c0d581a50726 0x1eec3a187d11312)) (q (w 0x1aac64785c30d46 0x1f4c4b4852f07f6 0x47c05c869f0f66 0x744368811d00a2) (w 0x31c45e18aef1876 0x1f6c4e28535083e 0x1bfc03e81d302fa 0x31a404886310fba))))))) (q (q (q (q (q (q (w 0x11b41f584f68963 0x2f0e3d687d8969f 0x10a40584c698c5e 0xe5420b4c8f8132) (w 0x148c04c84290bbe 0x2444fd88ae9923 0xf5c4a540918962 0x309c297494b87a6)) (q (w 0x1b442c084dd0a6a 0x18c43ed89c50fba 0x1c2c3db85c0984f 0x177264ac2171927) (w 0x1a2c48d4c978f8a 0x12c40488c27123e 0x229c1dc84528123 0x106c20f83ad00a6))) (q (q (w 0x270462a8bfd06d2 0x4743ed8aef0fa6 0x18c43ee86d100fa 0xba45ed83ba8773) (w 0x13fc61144b18172 0x152458c85291882 0x30b42ad82570bfa 0x107c258818318e2)) (q (w 0xeb41d8805307f2 0xee4472847106c2 0x1f408e811f01a2 0x230442585270942) (w 0x1f7437f86d111fa 0x1f444c487d3129e 0x18c43ed89c515de 0xee604888f91156)))) (q (q (q (w 0x1c1a258c2f51849 0x1772611c25504ae 0x1f0c18e8c8d0d8a 0x280c05c80db0eea) (w 0x47408f8b490e16 0x1f74368807d083e 0x18c43e889891442 0x2304425825704aa)) (q (w 0x13fc29a83fb11fa 0x1f6c4e284c50a5e 0x22ac63b88ab0c62 0xee604888f90772) (w 0x31c45848be90ee9 0x13fc6208b811692 0x2ffc26e852f0a6a 0x23f4460884b0c86))) (q (q (w 0x253c3ee86ff0da2 0x1f444c487d312d2 0x23e431887db138a 0x1a2c4824be98122) (w 0x2441dc8be91202 0x14cc54883b08123 0x302c4d584b08773 0xcfc53581d09357)) (q (w 0x2fa61828aa69523 0xaf43828c450ee9 0x69418f8a90984b 0x310639c833c984f) (w 0x21d639c8875189d 0x1c1a0d6c1ad0af1 0xd0418e83250602 0x26e419e4c45867e))))) (q (q (q (q (w 0xc7432582f31373 0x306c39d4c4f9406 0xee43cb83610da2 0x1446354c778a66) (w 0x47408f8c7103a2 0x31143998a5b1546 0x280a622c07d0e16 0x10e42294c718392)) (q (w 0x296c399833c9933 0x280c5e582f31937 0x95c26d83bb193b 0x2374497886704aa) (w 0x311264fc07d1172 0x21d43aa83b107b6 0x24bc4338529193e 0xc8c03e891d11ba))) (q (q (w 0x311627f85071172 0x1b445a48bd90d49 0x1e5c1b683650e52 0x1a9603e85350e9e) (w 0x219c12a82571939 0x237449783bb00fa 0x257c5518bd0993b 0x327419f872f0e66)) (q (w 0x3114352841f0776 0x24bc433850709fe 0x22e4191891d11ba 0x31dc1b488f2988b) (w 0x9546274c778772 0x219c2658c4f84ae 0x2fba64ec8dd125e 0x1ccc504895f1546)))) (q (q (q (w 0x21d419f87fb0e5e 0x31dc1ea841b193a 0x23744978867098a 0x22e4191807d123a) (w 0x36c3554bef988a 0x47c4f1864b1846 0x21d44c48bd91612 0x1e5c3c587290da2)) (q (w 0xc8c6228bef0a5e 0x2374497886700fa 0x21d604888b91206 0x47a5a0c6d11681) (w 0x37c5ef4b1f963e 0x262455d82c097bf 0xcfc3978abb92be 0x1b343a883b097df))) (q (q (w 0x15642fe8662988b 0x253c108820d041e 0xeec3848c7792d2 0xd943c68329065a) (w 0x1f43a785350d4a 0x26245fd825c8e9f 0x1d343a5872918ee 0xdb41d64c9d8eaa)) (q (w 0x257c621825c993f 0x47436486c718ee 0x156c52a81ce98ef 0xe4c52ac5490356) (w 0x1dd40c1836d075a 0x327463b80f701fe 0x2d241dd87450e26 0x1f43a78423083e)))))) (q (q (q (q (q (w 0x1a9451387968e27 0x1c22352c07d0a6a 0x2f442dd8329065a 0x25a44af86fb0cb6) (w 0x190c36486c70d9a 0x1a9420f83bb1796 0x141c27f84dd0e26 0xcdc46e892f10ce)) (q (w 0x24403e891d10ea 0x8e41948c248d4b 0x19e44a280f70b76 0x2624584811d0cb6) (w 0x1e2c36886ff12d2 0x137429787970f1a 0x24bc43386430d4a 0x24403e891d11ba))) (q (q (w 0x1c4e0d581ce8d4b 0x1a0436187c30bb9 0x6ac0d28601011e 0x51c39182c1009e) (w 0x1b1c36f895f1312 0x13e19780fb023a 0x24ea047c369119d 0x24449b86a50d16)) (q (w 0x524057409190ea 0x137449d4149816a 0x4744b087228d03 0xfac1bf46a581f6) (w 0x3ac361c46b08da 0xf1c27b474f801a 0x21d65338a4c89ef 0x2f62513cbcf1289)))) (q (q (q (w 0x1dd45e68a6792c2 0x43a5e5cb490776 0x1d3c246848900c6 0x2f363118443092e) (w 0x11b45e7c3610759 0xd6c36680ed0ea2 0x3cc0868383023a 0x125c3a7848d0912)) (q (w 0x2a9a5e8c6230886 0x31de2848c258c86 0xdfa56ccad9119d 0x11b41f58c9d8022) (w 0xd444204ca188d6 0x6940e18bff0ab6 0x5b43008605050a 0xb041628a09067e))) (q (q (w 0x257c364894f0646 0x1e3c39986c71312 0x1234079811d14b6 0x70e2218623092e) (w 0x2f340e1885517a1 0xafc39487b08387 0x13741828ade9083 0x2b7e571833c90ab)) (q (w 0x2b8e28384ff0e15 0x309a42ac64310a9 0x13fc5a44c2784aa 0x299c08e4ca38a0e) (w 0x47a533c26f0eea 0x23d25b7c33d16de 0x70c652c6a70d06 0x2f445e641c38122))))) (q (q (q (q (w 0x70c41e88a9179b 0x51a0e1c07d0122 0x296c36f878f07fe 0x51e07d811d0d8e) (w 0x2d521ffc4d717bd 0x4740278a5b04b2 0x2f520a3c0fb028e 0x27f437a4bd18872)) (q (w 0x2f563a88b1493fb 0xa140e78a590de9 0x9bc3728705031a 0x232442989170d3e) (w 0x313a52cc0ff01ee 0x134c1d8841b0a52 0x1b344638751098e 0x29641b58c5501c6))) (q (q (w 0xc8c5af8a9104ae 0x214c48b8291184e 0x100c4ca4a599192 0x328c20d8a930a66) (w 0xdac1b18a671796 0x214c48b88cf17a6 0x29640d483231192 0x1f40e18ad9011e)) (q (w 0x11b42628a368387 0x28de221849708d2 0x123c3a883830759 0x296608f810d0d9a) (w 0x1ab64af89890d59 0x299e221849708d5 0x1cbc363878b16dd 0x2f2e27d83230d5a)))) (q (q (q (w 0x2c5408e838310c1 0x2f7e3fd867e90c3 0x1ef408e86d10bba 0xe4c247874501e6) (w 0x1e445b74c4f8706 0x1d543a887390da2 0xee420d8c4f162a 0x125c51b836116df)) (q (w 0x13ec04886230886 0xc8c0d281a9194a 0x2f2e0488bcb0356 0x32840688a5917cd) (w 0x13c40e85210a46 0xd841dc84230836 0x22d427d8623146e 0x22a422184970e9e))) (q (q (w 0x70c03e80911796 0x13ec19183fe809f 0x14842918bf894b3 0x13c52c8ad89797) (w 0x472027c07d0386 0x23c20e1c1d11562 0x246c4328bcd011e 0x13c52cc07d0122)) (q (w 0x2dbc0d586ac9563 0x1e6408f80450d8e 0x3274650837701a2 0x51c41685210a46) (w 0x309c51b83610646 0x1d3c49684fb0c46 0x2444788443092e 0x1f448d88b7011e)))))))) (q (q (q (q (q (q (q (w 0x14ba027cab1009e 0x108429a414789aa 0x23e03e808e9563 0xaba56cc4230771) (w 0x13a5b7c17502e2 0xe4a5e6c0910d22 0xe0c24947438e86 0x23c48d4be781e6)) (q (w 0x2f3452c408f91e2 0x1b44547886094b3 0x137429787970f1e 0x1f451b83611272) (w 0x13ec3118443092e 0x2f3452c808f0d0e 0x2502027c091009e 0xb02047c8d505de))) (q (q (w 0xd6a430c72f12be 0x142455d4a3781d6 0xc8c55d4a598642 0x160c1248b669577) (w 0x296c5aa4bcd8b12 0x2fbe1918bee96ab 0x309e19181ab1521 0xac24e1c9c308a9)) (q (w 0x2c4c245488f911e 0x313e25b86529627 0x19e2652c44b06b9 0x2c2653c52f1362) (w 0x1a9c4554ca9812e 0x2412656c04f1957 0x13c0488cad0d06 0x244348804f1202)))) (q (q (q (w 0x32b602789010123 0x312a3a4c7490725 0x10042994c4b80f2 0x1bac0c44caf8752) (w 0x32be20d8cae9963 0xcfa659c0df1699 0x16e42ab4cb598a6 0x305c45e4cb786ca)) (q (w 0x32ee1c184889973 0x1eda62ecc5d0a65 0x285c2294cbd8e82 0x30a412d4cbf8f46) (w 0xc7c0d782be9853 0x9bc0d882c29983 0x330e38387050d56 0x33161fe83f90ae9))) (q (q (w 0x9f455e4c5d98ba 0xd4c1a883a8957b 0x2cc01880b0998f 0x332e10a81889993) (w 0x2c82666c5270d31 0x38c22d4b2181f6 0x268c2974ccf86e2 0x334e17f865c99a3)) (q (w 0x139c060801106b5 0x18c234846d09da 0x13e41e084f499ab 0x13e64e287da89eb) (w 0x23266bc4230a65 0xc605880b30062 0x23266cc7590fe5 0x2cc10e803907e6))))) (q (q (q (q (w 0x23c4eb4039815a 0xb94098408f86d2 0x2e8e02c8ba2843b 0x336e3c5895b08f9) (w 0x11f266ec4dd1111 0x336c2974cdf8bfe 0x338626e8cd099b7 0x338e246840d073d)) (q (w 0x336a672ca291849 0x33a65538ce78bfe 0x682675c3830b05 0x24fa0d0c2b30442) (w 0x6642b34b8f971e 0x4442c24ced8b96 0x15342b34cef8b06 0x16442a6856499e3))) (q (q (w 0x33d6221848e99e7 0x33de07680eb0ecd 0x33ba562cac50a5d 0x33e631085910a9a) (w 0xba267dc2151841 0xeec42280f90202 0x26f42bc4cfd9692 0x33fe1b08468937b)) (q (w 0x34060ad82650699 0x2c364ad8a211619 0x115a5b9cb730cf5 0x15242ac4a139426) (w 0x341621e8cda9a07 0xd02683c4c909fa 0x34261818c499892 0x342e321899f0cf5)))) (q (q (q (w 0x343625384af08a9 0x343e0b5816d057d 0x2e54688c10308fd 0x18a2689c35506a6) (w 0x276c2294d1598ae 0x345e1a8835509c6 0x18b43e989c11791 0x34661a883551793)) (q (w 0x346e346864311c1 0x18b468ec95f0fa1 0x187a690c2c11a3f 0x9fc14e4d238a9a) (w 0x349e19182c09a4b 0x37414e8c790e35 0x3cc13f82fd18f3 0x188c25f84bd091a))) (q (q (w 0x34ae32187589a53 0x233a694c63d1a51 0x231445e8d2d80fa 0x1234697c499092e) (w 0x12f425f8351018e 0x39455c4d318c46 0xd4c24b88bd00fa 0x46255cc35106aa)) (q (w 0x2d0c22b4d338da2 0x2d0e06e835106aa 0x34d6234804108d5 0x12340798b43117a) (w 0x21cc698834f1572 0x12fc69488a5059e 0x2ae631184b9097a 0x124436687511875)))))) (q (q (q (q (q (w 0x22f4166887300fa 0x1c943d685788923 0x3cc5f984909687 0x12e425e84bf091a) (w 0x21cc698834f0c46 0x34bc55c888d059a 0x2ae444682cd10e6 0x2f54366449186a2)) (q (w 0x2f561a88d2e9573 0x135c461c8c30231 0x138c5684d2981be 0x2294698c3051a5f) (w 0x2314342869311c2 0x22f407983511a52 0x1234063834f1a6a 0x12fc25c8623097a))) (q (q (w 0x1b8c19781429a6f 0x1b8e4b385090ff6 0x201a5eacbd51a6d 0x4ec03c82ef1a02) (w 0x1ddc36886dd022e 0x53406f84d708b6 0x3cc063810f0256 0x4841a888d31086)) (q (w 0x79c1398806818f 0x233c08bc06900f2 0x124c1cf85990222 0x125c46288bd018e) (w 0x12fc1e383510932 0x21cc2488623097a 0x34a2063cd3717aa 0x2c9a095c35101e6)))) (q (q (q (w 0x1a43bb81e70e72 0x37c26b88cf08b6 0x124c1cf85990222 0x34dc24b88bd0256) (w 0x12f425f83c706a2 0x2f5443984910c46 0x31e06388a50646 0x31c46284991a6d)) (q (w 0x4ae26a8c16818f 0x230408183511a51 0xac41458c38829b 0x1fc41bf4491856e) (w 0x10c40574b27801a 0xf40f480970b42 0x2c9c1a78c39025a 0x1244172831504c2))) (q (q (w 0xf041e388d31086 0x11bc06e888d059a 0x1e40688873100e 0x47408c806900fa) (w 0x1b4408184b9097e 0xd4c1aa8d110f06 0x37408c412d8a4e 0xd5c13f8d2a8863)) (q (w 0xd4c1aa8d110ef6 0x47403e88728923 0x9f46954843859a 0x21cc5938c390566) (w 0x1dec1ab811d00fa 0x1e0c368884317da 0x40c1a983551a22 0x12444468bed08de))))) (q (q (q (q (w 0x53445e812d11c2 0x230425c84bf0782 0x5365f6846a825b 0xd4c1d644918936) (w 0x1dbc45e4b2786a2 0x40c25f84b90922 0xd5468887830da2 0x11aa248c8c506a6)) (q (w 0x34407288bd0936 0x2314248888d0232 0x34443c186d1025a 0x12e425f835506a6) (w 0x298a096c8c10206 0xc8c4bf449181be 0x2fac439476f8a06 0x23642ca85a1119a))) (q (q (w 0x298e3d6835706a6 0x4b25eac5d719f1 0x140c5ad40c7818e 0x1b4406f8976825b) (w 0x305e2718c169a6f 0x1f42508ca110539 0x4aa53dc62d14f6 0x34ac3e949db93b6)) (q (w 0x13745c94d2b8c5a 0x1f245db4d3985de 0xd5c1aa8d1b1a77 0x34fe68988c09a7b) (w 0x2fb42358d41892a 0x12e425f8d19117a 0x30c02080ee9a87 0x12e425f846b08d2)))) (q (q (q (w 0x223413f8d3c9a8b 0x34f606388dd1a86 0x1d64321833718d9 0xd5413f862d0fa6) (w 0x31c46e8d4386ae 0x137458782b49a8f 0x207a587c1291872 0x1f2413e8b0f12ce)) (q (w 0x190c4c4835706aa 0x1f445f6896908de 0x276c31688bd0fa6 0x12424edc4b9097e) (w 0x2c3e31687d31382 0x351c44689db18d9 0x237469e88c5066e 0xbf452049db818e))) (q (q (w 0x29026a3c7391a7b 0x23226a4c67305de 0x16dc2e38d4b8aae 0x35226a6c35706a2) (w 0x253c6a549e993d2 0x27a43e985b70b8e 0xd5c1a888d90c5a 0x352e47084b90982)) (q (w 0x18b43ee87391481 0x354662b85569a9f 0x18aa6a9c2ef1a9d 0x10646634d519aa2) (w 0x355e34488d89aab 0x22940638d4b11b9 0x1f2452e4d4b93b6 0x35040a68d449ab3))))))) (q (q (q (q (q (q (w 0x12e425f8d17117a 0x53606388dd1a96 0xd0418f80a514e5 0x4f46058d09067a) (w 0x271426e83050a6a 0x1f6c39c86dd12d2 0x231431687dd0fa6 0x276c4528d4b029a)) (q (w 0x234441f80c711ba 0x29609083b50006 0x4c2063c55b1191 0x29ea09ec2890516) (w 0x30220a6c35506a6 0x12fe1ab835505ba 0x1b7666384190a89 0xeb24edc51d14d1))) (q (q (w 0x2e4a534c62d1902 0x1f22539c8e1060a 0x315c2ad4a7b8c86 0x315e4648c098c5e) (w 0x2b0a6a2c625091d 0x115a6a5c35706a2 0x356e1a8835501d2 0x35761ab835317d5)) (q (w 0x357e0ca82c9056d 0x1f4593c753164d 0x358e2b1846e9ac3 0xc4c052813d0569) (w 0xd5c1a88c089acb 0x359e46481791813 0x21ca6b4c3951799 0x359c6af8d6b9ac2)))) (q (q (q (w 0x194a6afc3131aca 0x1534312861f05da 0x1f445108d5d119a 0xbb643980a50c5e) (w 0xd3c06680cb1a7e 0x3366af819b032a 0x315a604cc091191 0xd5c1a88179019a)) (q (w 0x315e5778c3a819b 0x165c0d18bbb1199 0x9d416481e903be 0xeb446c887300d2) (w 0x1f6c5108aef1876 0xd441a9862f0fa2 0x87415a4d659192 0x34aa6b3c61d0896))) (q (q (w 0xd5410e82b504fa 0x357c06688e106ae 0xb24176421d814a 0x359c10e80cb0566) (w 0x2946af80cd1aca 0x277445e40cd9a7e 0xd5406680d117da 0x350c44640cd86a2)) (q (w 0x256c68840cd819a 0xbb61828d4e843b 0x277647080cd114a 0xb540bc81951811) (w 0x22f2604c2b1056a 0xd441aa84951792 0xcf41778c089793 0x1ce419188a50c4e))))) (q (q (q (q (w 0x3026452862d0fba 0x32e06580c3019a 0x34ae3168d470fb9 0x22940658d43911a) (w 0x350469a40cb819a 0x351c2218d3e9a8f 0xb5269fc34f09de 0x351e15882b50326)) (q (w 0x277469f8d191179 0xd4458749dd8196 0x34fe5f68d46961f 0x4c417582e51a86) (w 0x22f44528627014a 0xd3c4ee88c5161e 0x25fa065c0cd0196 0xd4c0818a790a06))) (q (q (w 0x1e40ed40cd86aa 0x223a0edc35106a6 0x1ae43d242e58596 0x123a447c29f05d7) (w 0x12324eec48d081a 0x14ba6a1c623092e 0x351e19080fb12fa 0x4ea6afc68311b1)) (q (w 0xac26b2c29d1352 0x12644e84d678596 0x35b613f8c0293a3 0x35be0658d5f11b9) (w 0x9fc18480dd1ac9 0x35c61f5846c9acb 0x110c5338497169d 0x35c66b8846a9ae7)))) (q (q (q (w 0x45c12983411149 0x210c03e887303ce 0x45e08e806914c6 0x45a421cb4f08d5) (w 0x1b4439c877f0346 0xd5468887830206 0x2fb46b988c106a6 0x13740908d65111a)) (q (w 0x2b9208bc8c511c2 0x25a4081811712aa 0xd4c1aa8d110ef6 0x22345f68d731182) (w 0x238446284dd1aca 0x4f46b341178242 0x45c1778305114a 0x4846b2888d17da))) (q (q (w 0x29446288e109ba 0x2966b780cb11ba 0x45e3ac827f1119 0x229209ec8610679) (w 0x23841728955860a 0x359c4aa42e585de 0x2234172834f0186 0x197c13e827f05de)) (q (w 0xd5c1aa86430f92 0x285c3f5876d11c2 0x2384462812b09aa 0x29406588dd117a) (w 0x33644f240a59ade 0xd5c1aa84fb0c86 0x2bbc58a42e584fe 0xb2c08b49558f5e)))))) (q (q (q (q (w 0x1eb43fb89e5114a 0x190c1ab83550f52 0x1dec4e08b34822f 0x1a3c46c47a99a22) (w 0x32c46e80a50fef 0xd4c0818482814b 0xcbc6b640cb86aa 0xd5413f86088907)) (q (w 0x223a304c64306ae 0x1232447cd4b0302 0x2362531c48900c6 0x28846ae88cd0b2a) (w 0xd4c03e83ad0e96 0x168446c4b4f86a2 0x4ba5a7cb4f10e6 0x13c4624cd98a3e))) (q (q (w 0x223a027c4730932 0x13c446827f01ca 0xe5c245404f9192 0x125c531488f821a) (w 0x31a6a5c6230886 0x35960bc80c7832a 0x223413e82ef055e 0x190c30487c90cbe)) (q (w 0xd5c1a883550c7a 0x1fac3b987a109aa 0x28846ae8873142e 0x359e462812b0eda) (w 0x285c3044d6d8932 0xd441aa80e508ae 0x1db45108d5c8c13 0x1a3c46284d51972)))) (w 0x21cc6a588bd11b2 0x18fc304888d059a 0x357c4708d6d0c46 0x65ccd4b117a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(23,128450877253388956818538501),(24,62871669684270893737582734),(26,846777897163235461),(28,66800826099900788803485832),(39,75264044963707600025182249),(71,55617265986644105547710549),(72,8892357563755356930089),(74,4746623651983288989274405549965447),(82,10402971715),(84,13134536697925876686916),(85,7047444454062500708488),(99,881468018100270962431310192676),(101,188022797295683),(102,53332152967230),(120,116561454211218),(136,1121523314164293729),(139,13245883742943888261187),(149,1531292599292960835),(150,193520556761173),(155,210013029646395),(158,292768064666484758),(163,1585335794821480533),(164,62870636590030026458628232),(166,66526963753027),(169,67102467322050530428240014),(170,21542125576),(196,10773132750418941878276),(197,421967749281312230811522458248172875595780),(198,10773348927599370608644),(206,810742502202318980),(207,226505905635415),(208,68915560935102388437680260),(214,13208332681418425835527),(217,10847144907794660253702),(222,235851754471511),(223,126455515504774),(225,216195324652470280),(227,307042075775525141743355133986),(228,210013029670971),(229,1387155418031472676),(234,3394583760612337287176),(235,1531277205324840980),(237,53332488511505),(248,25636462686),(250,14499618255385133416482),(270,227054990278726),(271,623997044066210344282984095880),(272,828761849185280148),(275,68725986828348),(281,170427658133519),(283,21475369008),(285,128452426897000134244352014),(306,8633945523490613641361),(311,1787965338231693316),(327,102266662445202),(332,27807507699143586621849612),(337,292766964349321224),(368,126035017979635242799349786),(370,1004371440877183029),(371,12618969110135271899158),(372,15089733908562725355524),(373,2924853),(374,8389599297),(394,9335106447525834768546),(405,1720442134173540383),(408,8633945526239057166495),(410,7748447747163028619411),(423,80273342496835),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(441,11953940565911115702276),(446,116561924366468),(447,125358017388676),(448,125358554259588),(457,12027736550504854511622),(462,1711436585126035516),(463,126457663250566),(476,436900846270709768),(477,15053020595190753755202),(479,923326993851793540),(482,932334193106534532),(485,986377388634980484),(487,119860593524899),(498,126034501605920164077404172),(511,53332622876734),(536,18790916118),(544,14757800630218742456338),(551,126035018141782973071532082),(556,27808430166961558508437516),(577,20804182047),(581,999917878962077846),(584,186923486978116),(598,1585320401255923739),(600,175930249584699),(607,229252671184955),(634,138553499295956),(635,1135030266232430796),(636,3088737),(664,1585320401323090000),(677,1819510331262394434),(702,1711498158918041660),(703,19864559651),(704,18790817814),(735,1639378441399468076),(736,1639370194458083372),(737,1639378441399271468),(738,2515288693821595319438654726225964),(744,9335097462319832473764),(745,1135039063399170220),(746,27649187862),(750,1648378493358686254),(754,131957436039342),(755,131407076245678),(772,68725181538357),(793,2433145),(809,138555311210682),(816,197367035363336),(821,2793753),(832,1135043453593067613),(847,14351864145614343290884),(848,1135044011469275200),(849,14499438098204019703812),(850,2550390792),(851,8389402689),(852,14352044302795457003554),(853,14942159955973048942596),(854,1860038327513104422),(855,1711436584052219964),(856,15385147558008749203476),(857,153935184723973),(858,14352044320389790793794),(859,10920927384338228887560),(860,3547445),(861,227052506890262),(864,2302073),(865,8412688192243149996164),(866,1612345298225651719),(869,138555176788092),(871,3514649),(872,3547417),(875,3416349),(877,3514653),(878,99140219243152839676264515),(879,3383583),(880,3514655),(881,563003281815846934),(883,3252517),(885,3350821),(887,3252519),(889,3350823),(892,563000536660975669),(893,3481897),(895,3547433),(896,14499618272979467206722),(897,14794766178158820032578),(898,14610298719827390726178),(899,14905446625006743552034),(900,15089914065743839068194),(901,14942340130748496445506),(905,1333122117302255624),(907,3579091736498750930966),(908,37783433354950489835978772),(910,187472437223460),(911,2398355985748044693540),(913,20804059167),(916,3547447),(917,14647120165776485146642),(918,129202415255684),(924,3547457),(925,990910129817288852),(927,3252549),(928,3318085),(929,14462706768234515324934),(930,3252551),(931,3318087),(932,15053002578593220976646),(935,8412688192243150266515),(936,3481929),(937,2695289),(939,1769970735361318978),(940,1878068121400131634),(941,153937332576264),(942,3285359),(943,3318097),(944,80273342496803),(945,80273342496875),(946,12433582936723997425730),(947,756685010740740136),(948,1026900988382969956),(949,954843394345042004),(951,1544788004341030934),(952,671105069659865153),(954,14647012050793696116740),(956,31133566489239492906745878),(958,8560320698775009263749),(960,31133049957879183223078934),(962,12950091770787864870978),(964,864771401797632064),(969,68725987065909),(970,1134987379439861884),(972,131951194325124),(973,963850593599782998),(975,15385071001765033975876),(976,3481957),(979,3449191),(980,562997787882045510),(981,9335065929974743187604),(982,3481959),(986,1035908187637710950),(991,1008886589873487968),(992,810728206269186100),(995,66524816048176),(996,1860053722890649650),(997,107605761594952351419375657),(998,2150098842092411620113824656441348),(999,15385039458423552778281),(1002,3121273),(1003,1531292598487629877),(1007,1117012568181407864),(1008,210560637878294),(1010,22078996488),(1011,544968543817842708),(1015,3137877),(1016,8449437547607555735699),(1019,16711950403),(1023,66524816064572),(1028,68727597441055),(1040,711649014467035166),(1056,197366498344998),(1057,76170591758970140204089492),(1058,983027757818548724375484547076),(1060,6789217068525546537093),(1062,423386199433396246),(1066,68725986828350),(1071,193528878342238),(1072,176475777417238),(1082,563000535318773820),(1095,8191327264457945768071),(1107,2150145892881844370974053398265860),(1119,53332018856004),(1121,414377899525849108),(1123,414377899525832712),(1125,50583239688200),(1127,53332018757640),(1130,1032498819066746063026261762116),(1131,15384967400829514850324),(1133,17614360195764927671581866039235985412),(1135,1116972980930379896),(1137,7121289990348714803263),(1182,175926223011871),(1183,1540287703718486098),(1184,15385147558010427047996),(1185,2892057),(1186,210015110283326),(1187,210015110283295),(1188,1540282755446382614),(1189,114860497212360430753292365),(1190,210013029818430),(1191,3416421),(1192,1265563178176659478),(1193,423386198426435592),(1194,197367035363369),(1195,1387155418501259314),(1196,169330495422517),(1197,3383639),(1198,2810185),(1199,3383607),(1200,2547993),(1201,34088417411092),(1202,46733405364246),(1203,210015110307871),(1204,3416445),(1205,3121505),(1206,1589839396126687324),(1207,4612235516962065334364),(1208,4612235513113774637133),(1209,58337681405931764137058449),(1210,1071984270166614182),(1211,18791194644),(1212,2810137),(1213,1265563178176757782),(1214,194070111043606),(1215,188572552904726),(1216,1540282755446104086),(1217,170428463489046),(1218,3800443658184345960468),(1219,106398017173118718021640212),(1220,3383679),(1221,3137917),(1222,423386199232069654),(1223,169328817643570),(1224,169329153187890),(1225,169330361245749),(1226,194071185047614),(1227,1067452076055625780),(1228,136897519943744),(1229,9297884160865784561694),(1230,1612349146651205702),(1231,3137657),(1232,3448953),(1233,2891897),(1234,1121523316177961144),(1235,2810197),(1236,2531613),(1237,68725651284027),(1238,12581242475300793319484),(1239,18790817812),(1240,3137889),(1241,210562987049040),(1242,1544781406935744532),(1243,227057339187262),(1244,549490835948290108),(1245,3449141),(1246,1544791303614152742),(1247,1603336998251692068),(1248,3416405),(1249,1589821251701587988),(1250,3514721),(1251,3579091739246523301948),(1252,9076811516241478590614),(1253,210015110414430),(1254,11363433067675541118981),(1255,3449173),(1256,75264709082523058977366166),(1257,210014103650387),(1258,3579082728199984545812),(1259,3407993),(1260,544964695325704212),(1261,68010194893611054185111712),(1262,9076770979996205965462),(1263,210015110414398),(1264,6863004042621361627236),(1265,210014908956737),(1266,210015110283329),(1267,3137857),(1268,9335178530961012760641),(1269,66524816064560),(1270,495447640419844144),(1271,2629943),(1272,292768063995379750),(1273,16107503625),(1274,1112492474403037332),(1275,70729281728435107755532450),(1276,66524010545172),(1277,8120705072),(1278,163281637883942),(1279,169328347742228),(1280,210014103388211),(1281,2150158270771006118241827568320546),(1282,959370087072440467),(1283,18790916137),(1284,210013231210558),(1285,436896997308899366),(1286,11438242367683734872086),(1287,3416373),(1288,1535760461839351828),(1289,32644723813297375276466196),(1290,30528992889958886600376340),(1291,3514709),(1292,72846340790327503502999688),(1293,3449209),(1294,18790547461),(1295,544986138151632916),(1296,3383655),(1297,1612349146651205673),(1298,210013029646387),(1299,563003286044246078),(1300,963862685744357416),(1301,14094852755069543628822),(1302,563003285842878534),(1303,139104932495412),(1304,8633945525140149616802),(1305,35738154844198),(1306,3121461),(1307,64382642513860942950875268),(1308,68725986730034),(1309,8389402677),(1310,563017031751532604),(1311,1391681012522254396),(1312,21475369020),(1313,35738154868756),(1314,1711436586065600572),(1315,138551351550127),(1316,8389361729),(1317,2924825),(1318,208915598639164),(1319,208915598770236),(1320,138555311251631),(1321,292768063861080086),(1322,3800484180132679155720),(1323,170428664791078),(1324,1860039976780292118),(1325,3449113),(1326,226503757905980),(1327,8560320698774472663204),(1328,18791604244),(1329,9076798002144061571207),(1330,1044961022799618212),(1331,1121517267924459668),(1332,66525151657992),(1333,2629929),(1334,3514711),(1335,5839167558),(1336,35737483739174),(1337,1134973632725409857),(1338,9076816018191838306482),(1339,563003283292438564),(1340,1540284404713799750),(1341,1860055372158091314),(1342,1387154318989631508),(1343,972895731307806868),(1344,175930249584688),(1345,13540387581146570522690),(1346,274854729019115366590001463342),(1347,2251609940124593083105291987853375),(1348,3449175),(1349,3137879),(1350,175926222913567),(1351,3449161),(1352,2398355979150169522184),(1353,436900846270726152),(1354,3137847),(1355,549490835746865190),(1356,175934544551998),(1357,2150098843603384418178676142686212),(1358,623994323983129723818510745796),(1359,623994324093810174514053849224),(1360,5132024103121443112363274215530665),(1361,3449129),(1362,12544222866021097775172),(1363,4612235510914550038588),(1364,4612235510914415722556),(1365,169328817643556),(1366,1878069772278399036),(1367,114861087508175734845055012),(1368,1585320401323008017),(1369,2793801),(1370,9076870068535266418886),(1371,9335097462319832735908),(1372,154486081880105),(1373,227055459901462),(1374,828761841332543509),(1375,170430946590758),(1376,170428463489062),(1377,13134536697924198768681),(1378,549492487162134590),(1379,562996688168910868),(1380,37783433282890147018801172),(1381,68725315903541),(1382,188572754493532),(1383,3579091739247999860806),(1384,68725651284028),(1385,208915598770268),(1386,170428664815654),(1387,1531277205324841013),(1388,436900845464985608),(1389,187473242865756),(1390,1540282755446382662),(1391,4612235516959917588540),(1392,2398355985748044693524),(1393,14942340134597927993410),(1394,3210102802481169088534),(1395,1121523864994226360),(1396,35736678293512),(1397,193522435891294),(1398,226507784724574),(1399,3514697),(1400,19931496456),(1401,162730942472230),(1402,68727664812085),(1403,180325276237865),(1404,18791718920),(1405,1531279404817883156),(1406,1531279404817883218),(1407,186923755470933),(1408,3121493),(1409,4706086072895540145821421006397460),(1410,114860497212369227316109332),(1411,102770058275970783453151252),(1412,18790817799),(1413,1477236208819552264),(1414,15237506057473788264470),(1415,66526963736643),(1416,153934379532305),(1417,93699942347398218380722214),(1418,180324605132841),(1419,1026919676791791668),(1420,7748182558004821513694885544558626),(1421,8892402627796626964589),(1422,70730683680981960566825122),(1423,21542109192),(1424,170428664692767),(1425,47834460635156),(1426,14020088513049064480837),(1427,8120721416),(1428,436899746759098436),(1429,175930249584702),(1430,1531305793096949828),(1431,136902151143476),(1432,436895898468384788),(1433,136902151045160),(1434,186925366042709),(1435,436899746759098376),(1436,2531609),(1437,169330495365156),(1438,62871263824369476659413128),(1439,1603349094557589572),(1440,29058834440),(1441,1400676115538296870),(1442,1711498158918287452),(1443,227055459901478),(1444,14610298737421724516418),(1445,188567720722440),(1446,1531292598487629844),(1447,16712015939),(1448,1878051627853185044),(1449,235850613440580),(1450,154485746286640),(1451,11275468809),(1452,170428463366175),(1453,193520556818517),(1454,414377900465373204),(1455,34087410778120),(1456,117661570228358),(1457,18790916104),(1458,18790645765),(1459,95668787273862),(1460,109413085282471),(1461,139104932757588),(1462,187468209094664),(1463,103366442524835),(1464,972894631594459229),(1465,197370525368382),(1466,1121523316177813670),(1467,74357239914028594649227462),(1468,1013428127954141332),(1469,9076811514592278274246),(1470,13135613059885548470292),(1471,153941761490952),(1472,114861087508175737731031117),(1473,68725181661244),(1474,3468402264857574031380),(1475,869298644079460476),(1476,102767107247278954608328724),(1477,131957435981998),(1478,274853821881965740856030101538),(1479,108211478892378172974219302),(1480,66524815949855),(1481,68727597662268),(1482,2809977),(1483,544992186069606422),(1484,68727597604924),(1485,544987237797478422),(1486,68727597678654),(1487,1603389776018030628),(1488,131955757473863),(1489,9076843046387410083975),(1490,3506297),(1491,8560320698771720708229),(1492,1535796200598241372),(1493,1022420481855627428),(1494,1022418282630906004),(1495,8892371100950437871782),(1496,62871263855894124295159943),(1497,8449437547608159715461),(1498,1612349146651205670),(1499,3375225),(1500,1080943079768596521),(1501,1612345298226036774),(1502,1612345298226176038),(1503,1135033556780195901),(1504,1135032458745126981),(1505,3088743),(1506,64987511238525431334469779),(1507,7932901679850289528979),(1508,1013429227599372355),(1509,8228216242957416915008),(1510,74357498236005667501834374),(1511,180333127974920),(1512,1531277205727518788),(1513,53332421550142),(1514,1121523316177100897),(1515,170428463235091),(1516,20804255763),(1517,23623114843),(1518,193520556793941),(1519,237501894344766),(1520,170429872848918),(1521,108313439215748),(1522,18790735880),(1523,9076798001593969074199),(1524,4612235510914550038593),(1525,1612345298024710185),(1526,959366236432547907),(1527,51681408974870),(1528,162730942472228),(1529,8117540287063797440645),(1530,9150589481488032718968),(1531,14942159955973250269188),(1532,981897982156210240),(1533,210027525054511),(1534,1477236208819634217),(1535,1720568579890094159),(1536,18791718953),(1537,170428463464479),(1538,1585335794821406800),(1539,208915598762076),(1540,7084364973703489855555),(1541,1711436584052072507),(1542,208915598639163),(1543,229256563884124),(1544,153940821983252),(1545,9150553421901131186296),(1546,210014908588079),(1547,186925366026307),(1548,210013029539887),(1549,18791702536),(1550,74960485212607560323203220),(1551,940944446718709452741915803692),(1552,37480722203628425615786028),(1553,122105418783587037975224354),(1554,563003286044246076),(1555,463906498968625160),(1556,262460819560873139399983120400),(1557,262462633281657466569179283472),(1558,13134568224769045602309),(1559,20804231206),(1560,10920657160112907026437),(1561,1639378441399271473),(1562,114861087508179586625601596),(1563,1477234009393643528),(1564,108312969494662),(1565,22012256297),(1566,1612345296145506342),(1567,11252991316006586122306),(1568,238048629997628),(1569,170427591024662),(1570,154486752968712),(1571,1396143375564267558),(1572,114859759342597481028878381),(1573,180326417072145),(1574,15385147562958699274317),(1575,138555311235258),(1576,1612345298024325127),(1577,1612345298225864751),(1578,153937332477957),(1579,28790251561),(1580,544994935452770340),(1581,56494340006368608041272482465790869508),(1582,13209454080476299665487),(1583,3088665),(1584,8120352776),(1585,21475369019),(1586,1603340847884836932),(1587,119687567288490562035482690),(1588,2941049),(1589,2150158270771006118228631750754308),(1590,8322048064),(1591,8634103167071704154212),(1592,519969070832907477834538448757599385255970),(1593,1333121018260463657),(1594,175926222913583),(1595,563003285909766175),(1596,32988906012694),(1597,76170185763930494244798588),(1598,8120352788),(1599,10000211990),(1600,3088713),(1601,66525822746632),(1602,1720568578346590287),(1603,3539065),(1604,1783486482179801134),(1605,195720251220036),(1606,210014103388219),(1607,72845418376549429549342860),(1608,8892371093253319286929),(1609,269902968788186869195566759980),(1610,269902968788186869195566759997),(1611,1837529677708247086),(1612,1531274456948449348),(1613,154485746286652),(1614,8634103167071704154309),(1615,1477236207812411397),(1616,579424855201029313284707827860),(1617,14610298741271156064322),(1618,968389929234120836),(1619,549499634189058140),(1620,62870636662092569238446220),(1621,963875881762955350),(1622,1026920227353051177),(1623,1585447395251576900),(1624,15089670863666976956420),(1625,186925366026322),(1626,108210667235642776568184879),(1627,1603350193599430733),(1628,75264192560178191194185795),(1629,9076798002144061571143),(1630,2990405),(1631,1607835650211070020),(1632,1396172513696170031),(1633,421967749342159459622477478531063248732164),(1634,1612345298024800335),(1635,22012362819),(1636,7674638256168252850309),(1637,10773389459995748507652),(1638,138555109671009),(1639,1531279404817883141),(1640,66526963810396),(1641,14020088513050138124341),(1642,38884482953724090928020864300525830295),(1643,193520556818449),(1644,8302039255747398951058),(1645,3579091739247999860758),(1646,1134999471584419880),(1647,1540298698834763798),(1648,68727597703262),(1649,609136020532996765652402487430),(1650,64683730018394713165889576),(1651,4538335942979625869334),(1652,37782510954696409709248534),(1653,9076870068535266394183),(1654,8892375604550803300525),(1655,75264709141079201391853665),(1656,1062977070912282788),(1657,1121526065091354820),(1658,9076770979996407218326),(1659,7859128219301800099880),(1660,1121527164602982497),(1661,37480722203628425615786021),(1662,56826646987983072070380302455355490308),(1663,990910679573217349),(1664,4746561749540568281227065086435473),(1665,1603340847884836900),(1666,3579091739248268337174),(1667,563003285842878486),(1668,14020966716625669070893),(1669,68727597809726),(1670,1531276106215890964),(1671,20804255779),(1672,188022327492678),(1673,8120885315),(1674,2924665),(1675,68727597604931),(1676,8120868931),(1677,123708011143235),(1678,3088695),(1679,2547833),(1680,66524614639638),(1681,9224480049372071608498),(1682,169328817643540),(1683,170428664791062),(1684,53332018757654),(1685,8120705077),(1686,53332018757673),(1687,68725181521980),(1688,8389304385),(1689,29058318356),(1690,990910679573217413),(1691,29058850901),(1692,103912238424161),(1693,549505681570021426),(1694,21475369013),(1695,5030565002197725969659338605764675),(1696,1013429227465154627),(1697,9187478466036428849302),(1698,8523368657784919343254),(1699,436900847075991583),(1700,11807055755334630735937),(1701,1121518367436087431),(1702,1603420571739988035),(1703,8120705084),(1704,544994935318528068),(1705,12684566593),(1706,22013419587),(1707,16980385859),(1708,36875853429415544634179634),(1709,186922681524277),(1710,196819494133801),(1711,16980582467),(1712,8120721449),(1713,71637304411861567680061588),(1714,107601076428255732718665795),(1715,75263897389705533533626435),(1716,609136625549358437523493552262),(1717,11275280451),(1720,972894631594926228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678112,get4 s2678112 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678112 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc840a186e10e4d 0x51a190c0fb1642 0x231419186ad0f16 0x13ec190881f0a3e) (w 0x45c6ae43218356 0x13ec19088bd15ce 0x12646b388bc822f 0x2234166863f15ce)) (q (w 0x45c439862305ca 0x236208bccb90242 0x45e08b88a50d22 0xb96034827703c5) (w 0x29408b8d5f11c1 0x104c2f24117969e 0xc862c485830376 0x207a356c10d0925))) (q (q (w 0x3cc0a788e10dc6 0x4842478a630d06 0x23820a7c6190c46 0x207c37186e18d06) (w 0x201a371c0f3021a 0x19c034807f15b2 0x13ec25e852502a2 0x162c2ef86e30926)) (q (w 0x22f402788730372 0x4841a8814f092e 0x153430c839b0c46 0x19e3fb88d9118a) (w 0x1264245868f0641 0x188c1cd858900c2 0x4ac3f789e48243 0x1a0c34888e1114a)))) (q (q (q (w 0x122c22184fb117a 0x159a0a7c623091e 0x5e447081518b8e 0x1bfc4e081cf0256) (w 0x1f41d687550e9a 0x53c24b88bd009e 0x16240d1835106a6 0x48446288d90c46)) (q (w 0x162403081b910e6 0x45c466839b00ce 0x13e31180a5169e 0x1f41d6895d1a21) (w 0x45e3fb88c480cf 0x1a4447089e51149 0x29b43fc88d90d06 0xd541a9850314f2))) (q (q (w 0x45c02788c1029f 0xc8608182c2809f 0x1b8e005801301dd 0x282a3f7c0790239) (w 0xc8c066495d8356 0x45e0a78116819b 0x536027814d11b9 0x310c10782851851)) (q (w 0xc8c19f833d0582 0x1b4408e8d6100f2 0x234441f87390e52 0x2374643804f11ba) (w 0x15e4466414f809e 0x201c03f8bb09417 0x207c66384190846 0x1f6c4c48aef12ce))))) (q (q (q (q (w 0x31b413a862d0fa2 0x22946b0887311b2 0x2d3e3008d2095b3 0x2374052814f15b1) (w 0x2c3c46e414f809e 0x13040984b0f809e 0x17ac20b44c18c9e 0x118430684290aca)) (q (w 0x54c245849302ca 0x5c1008397013a 0x27a425c84f30262 0x110c07988d30b8e) (w 0x2c3c45e869d0982 0x149c34c80fb103e 0x23040a78ad9066e 0x4c02788dd029a))) (q (q (w 0x71c2ab409d814a 0xcf45fd8301097e 0x1ce4394894f1312 0x27ac3ee87d30fa2) (w 0x195404e88c90c5a 0xd4441f83230d32 0xcdc29383b506ae 0x29402788dd15b2)) (q (w 0x13cc26089e8813b 0x22f2098c5cd0026 0x1a6434e813107fe 0x12f429180170646) (w 0x2b6419b809d09f6 0x234c0a780fb103e 0x149c02788dd014a 0x34ea04ec14d1182)))) (q (q (q (w 0x4c61ab835504fe 0x33620a6c99f13c5 0x355c462414f897a 0x1ce45954165813a) (w 0xffe31687dd038f 0x12fe46e82ed11c1 0x12fa260c3051a49 0x5a25fc04f02ca)) (q (w 0xcbc5ce45cd89da 0x22f425c85cc8bd7 0x122c60b86dd072e 0x4340a789c115de) (w 0x18b446087d30fb6 0x57c00988d31a26 0x17363a98d54829f 0x12e625c84bd0a8a))) (q (q (w 0x201c25ec07918c1 0x3ec09784b902c2 0x2294009814f103e 0x23140b288e1097e) (w 0x13c46e80a5013a 0x23745e4849e814b 0x29446e812f9a82 0x13e027809d118a)) (q (w 0x11aa04ec627025d 0x1f7422186d11836 0x1e4689862d1182 0x20a052c15d100e) (w 0xb240f481e100b2 0x2024452827502c2 0x22f43be80a5103e 0x159c2e388e11a2e)))))) (q (q (q (q (q (w 0x2746b08873032a 0x536321814c825f 0x1a5434488a511c2 0x53e2e6854509f6) (w 0x34ca097c09d025e 0x18bc40f87dd01f6 0x22f423580d1014a 0x4bc30c814f1a32)) (q (w 0x315c3d7409d813a 0x167446688731aba 0x357204ec09d0b1e 0x296466887318d2) (w 0x1ba43af80790849 0x4be29383b5076e 0x8540978c3b0311 0x156c2ab8cc7075a))) (q (q (w 0x1f4c3ed894f15de 0xd4c04e88c90c52 0xa441ab83510006 0x4be07d84bc813b) (w 0x2962c7859d0149 0x53e262868914e5 0x2740a786951149 0x53e2a68568813b)) (q (w 0xcea04ec09d11b1 0x264445241658646 0x1ae4098827f1a36 0x274446862d0fba) (w 0x16546ae88cc813b 0x127e13f8d26876f 0x8942e944b98206 0x12fe1828b82897b)))) (q (q (q (w 0x27604e87f711b9 0x2f7a2e6c5990c7d 0x10415b469d8e52 0x159c55b837d0cde) (w 0xb340ca8ae70ad2 0x1b764d9867e8cdf 0xb443048ae71179 0x1a4408b88c1111a)) (q (w 0x182646c868311c2 0x357433d8bd51199 0x229419187b10ff6 0x1a0c47086430d22) (w 0x23140e086090122 0x71c46c8117013a 0x1a0c45288e10646 0xeda304c8d90d22))) (q (q (w 0xd4c03e86090cc2 0x1b821dbc8d906a2 0xbfc6ac412b8256 0x2234191864304fe) (w 0x1a0c16688a511c2 0xd5c1aa8ae70d22 0x21cc2d081171182 0x1d6a08bc8d9076e)) (q (w 0x22f409587770da2 0x236404e88c5022e 0x47c55e87c88c13 0x23841918643067a) (w 0xb343488683114a 0xd5c1aa8609111a 0x1ddc36887390eda 0x21cc08b88bd0256))))) (q (q (q (q (w 0x27446288d9076e 0xb346b281e88c13 0x1e842d0835706a2 0x9dc034812b0ee6) (w 0x2292330c079100e 0x78c16781a314ae 0x9fc59d817903d2 0x201c13b8661111a)) (q (w 0x1ae4304806900f2 0x22f409587770e52 0xedc43985a1022e 0x45e04e88c511b2) (w 0x4ae08b8d1911b9 0x237404e8ad91189 0xb2442443b7822e 0x2f141a78d6110e6))) (q (q (w 0x223413e83b717da 0x259c09887c9103e 0x1f4422189890c86 0x31b4689862d1182) (w 0x13c1ab8355114a 0x45c46e809d118a 0x34fa098c12b117a 0x22f419b827d1aa6)) (q (w 0x45c46e81310256 0xd5c1aa8a7a876f 0x2fb419b8c088c13 0x237409588bd0262) (w 0x18b446e4661822e 0x20fc61446e1822e 0x83c1798bfb11a2 0x4c4191833d067e)))) (q (q (q (w 0x35346a484c503b6 0x27446281311ac2 0x76e30b811711ba 0x253c0ed860911c1) (w 0x1b843ee87d30e72 0x26244af83b70cc2 0x76e08b88dd176e 0x296408b8bb711b9)) (q (w 0x33c5e280f3103e 0x2fb40ed834f0516 0x2744628131009e 0x13e09588bd0886) (w 0x5e41ab8351018d 0x253c08b88dd1ad6 0x195466640c78fa6 0x62437587b90b86))) (q (q (w 0x23242ab855b042a 0xed41ab83510006 0xcdc08b809d118a 0x1f4c4a782910262) (w 0x6e450540038382 0x201c13b81e30346 0x2945938c4b00d2 0xd5c1a883530006)) (q (w 0x274462811711ba 0x1f6c5778a21009e 0x45c46e8d6b018e 0x2edc08b88dd0c5a) (w 0x2302001c11711ba 0x23140988003019a 0x34ac0984003813a 0x45c46e8003111a))))))) (q (q (q (q (q (q (w 0xe7c244400391b2 0x276224848c809f 0x2eea052c2950eb1 0xf0429240c798d2) (w 0xd4c282847a819b 0x1314339411786aa 0x4c623285688257 0x32920edc9810585)) (q (w 0x1894245848d0736 0x65414482ae852b 0xede12f89f6876b 0x18260db826303cd) (w 0x198626b8adb15ad 0x2ef41c481c50759 0xf8425383ba838b 0xca41968a028dc3))) (q (q (w 0x1d4e021819c8dd7 0x1d6e26a8643194d 0xcd23d7c4d51281 0xb0219ac44701d6) (w 0x256c4af81031302 0x314153828e8fef 0x1f363e6829c900f 0x202632183091489)) (q (w 0x1d82183c3070cbd 0x140c515481f8516 0x29b43fd88498646 0x2532466c7270e52) (w 0x23465ca847d133e 0x1de24f4c513064e 0x1e2c0964779886e 0x27de281894912b6)))) (q (q (q (w 0x190c505c4dd17d1 0x29660e387fa948b 0x47a539cc9b0231 0xda42ad4a7b8d9e) (w 0x18ce319857e956f 0x2af60b78169156d 0x31f256cc0f318fd 0x2f6c6104adb81be)) (q (w 0x18ce3198832961f 0x2c9e3158bc30aed 0x18a43e989c115fd 0x317c08f4b8389c6) (w 0x3f44f44b958c5a 0x2e7e5cf846e93d3 0x47a4e9c9d308f9 0x5ac4f84bbd80ee))) (q (q (w 0x347c52b49f182da 0x295a5e1c16d02d6 0xaca5e2c16d02d6 0x34741614bc98c3a) (w 0x2f560b6816b0c5e 0x1bd44af816d14ad 0x5a40b5807d039e 0x2fa6081848097bf)) (q (w 0x218a5f6c10317a9 0x1a2c4314c098d06 0x30a61ee83a8982f 0x20ea61dc7030881) (w 0x1f743948bc5182e 0x2f1660488670c52 0x20ec1668bdf1065 0x2a5433d4bdf8596))))) (q (q (q (q (w 0x5ac3218a570646 0x30265e2886b02da 0xdc60bc3ed06f9 0x166c048883298af) (w 0x11cc31f869b0b42 0x149c5e28bdf0c46 0x16dc31c85fa8123 0x196c12988630832)) (q (w 0x211c26a89f10a6a 0x190c19b8091092e 0x21ac60485d70646 0x27143908969178a) (w 0x5ac0b68a570e4e 0x211e34788628123 0x2c0a048c091109e 0x1a4443149f181a2))) (q (q (w 0x246048883b17bf 0x30263ac877b1a21 0xc860b6816b0641 0x317e32185030cf1) (w 0x20ec08188cd0641 0x212c423884f17be 0x137429a40918122 0x1ff63fe84230643)) (q (w 0x211e0488bc310cd 0x28c41578035103d 0x7840f481b9036e 0x20ec164885d02ce) (w 0x1ff44274035908e 0x21ac1a6815f02b6 0x1ff6423883b178a 0x94402d80970105)))) (q (q (q (w 0x6dc2f086090b16 0xd40c987fd1462 0xb2443182750b2e 0x343c2bf83191066) (w 0x1ca437f89c5102a 0x2f543ee87db01f6 0x20ec42e81670c5e 0x2444338625108e)) (q (w 0x18264d18146806b 0x207e0488bed10cd 0xed201ac0351096 0x306a1dac2c9061a) (w 0x2e9c3b0484b80d2 0x7a402c87f1175a 0xedc431859d03c2 0xb2442e8167076a))) (q (q (w 0x1d860ca88471076 0x18bc3ee86d11095 0x7a43b0809110ce 0xed41db88630b3a) (w 0x21740b382c9032a 0x219c31988471076 0x12a461d41678122 0xbbc3218b930eb2)) (q (w 0x100c16482750ffa 0x15dc2bc83191066 0x2714687857f157a 0x1ca437f894f1442) (w 0x1f443ed85b9102a 0x316407d87dd0fa6 0x5b40b58bd50c5e 0x20fc0b78169000e)))))) (q (q (q (q (q (w 0x20ec5e2886b10b6 0x215c429881f108e 0x2444338863006a 0x103c5b0400782ce) (w 0x5b44ec40358b0a 0x374003883702d2 0xfe42ff8a788123 0x29dc427416797fe)) (q (w 0x5b4341868f10d6 0x218c003883702d2 0x5ae021837c82d3 0x5b622184950f55) (w 0x20dc0b4809110cd 0xd5c2a54007800e 0x5a61ab87568123 0x33ba0b7c4431a85))) (q (q (w 0x188c4e843578c42 0x15fe3108d228a97 0x3132319c5a70dc1 0x169c2e246e189be) (w 0x1d5e1068aae8b8b 0x19ba27bc3bd09ed 0x18342c5466f8b3e 0x111c3a745878b0e)) (q (w 0x1d3e1ea8b808b17 0xeea3b0c4df1295 0x2b0a263c4c709a6 0x36c5fb47f18a92) (w 0x235c3e947fd800e 0x314454d48158c5e 0xa6c11682d90172 0x2b0416181cd053e)))) (q (q (q (w 0x9fc39486ff0d72 0xa6a40fc0070356 0x1ae440f81cd041e 0x207e0d5827f0dfe) (w 0x314c11c89fd0399 0x1aaa419ca230356 0xb0c0158c510172 0x253c4af829f0ab6)) (q (w 0x9fc37b86f5141e 0x6ac0c085490006 0x273440f4837800e 0x207e001827f0d72) (w 0x207c3d283a30ab5 0x1c1c41b81cf103f 0x20cc2a481ab0af2 0x288c2d4818104fe))) (q (q (w 0x16a440f4833800e 0x6ac2bc81cf1446 0x61c14f481f8a92 0x20ee20c83ae906f) (w 0x76e4af895b03b5 0x46c41fc9791a21 0x211e081807d0712 0xbae14f82eb0ab5)) (q (w 0x212e08c89791291 0xafa427c1031309 0x15da16dc2d905b6 0x8bc1168853957e) (w 0x10c2b0837e90af 0x21761c4857490b7 0x31ba431c1030235 0x180c50f48679232))))) (q (q (q (q (w 0x233607c847c90d7 0x13e631484f90a69 0x28da46bc38908fd 0xa1c161494b81da) (w 0x2c942294979820a 0x26164b489c109be 0x13e24e6c20d0319 0x203a4e8c4dd0846)) (q (w 0x137440949d98846 0x144c1978a2a93fb 0x256c4c48a1f820e 0x7251bc6290fa2) (w 0x203400b80110036 0x2a6e257844094ef 0xcea557c3030cbd 0x2186191827f10c2))) (q (q (w 0x2af603080650915 0x2afe02b805b0915 0x2b0e324850b0cf1 0x143607e850d08f9) (w 0x280a5c0cb4f0cf5 0x2e9e003850b0a22 0x2d4e3168b530fb5 0x14ba5e1c61908dd)) (q (w 0x1f4a5e2c53307aa 0x1c58c479f8f3e 0x2e360038b8c9633 0x1a7a46dc00711b5) (w 0x1c004469f800e 0x1a8e00386a28013 0xba2453c007114d 0x1c3ba42e9800e)))) (q (q (q (w 0x1aae00386aa8eeb 0x1c22383c0070e0d 0x1c3824709800e 0x1aa600386a88e0b) (w 0x21120fac00703e9 0x1c62d4845800e 0x2f7e0038c7097ab 0x308a501c0071405)) (q (w 0x1c6154bed800e 0x306e0038c6a97ef 0x330a137c00704dd 0x1c67e4c23800e) (w 0x1bae00386ea9857 0x155a003c0070f99 0x23d23e6ca0306ca 0x17644924b6b96d6))) (q (q (w 0x14245128ae09877 0x1bc40d94c4d864e 0x13417446f18d56 0x4cc06c8143028a) (w 0x2f141fe83bb01ce 0x1b7c2d4852f0a66 0x13639b89c50e5e 0x1ccc50d862d11ba)) (q (w 0x1424504867f067a 0x1c1a06ccc4d064e 0x1dd43de40e78d56 0x29e4201838b0bba) (w 0x13145334133927e 0x356c29788c1117a 0x256c4e089c5022e 0x1cbc3988737009a)))))))) (q (q (q (q (q (q (q (w 0x313406880d9067a 0x1424193867f1412 0x3660728ae0809b 0x17ea08bc4231025) (w 0x31043fd41438bce 0x136193804d028b 0x1b7e06f81031095 0x6c00880170f7d)) (q (w 0xba41dd47bd921a 0x310618d8bec94f3 0xea2626c33d0682 0x15da629c41b070a) (w 0x1ca451082c30c0a 0x2c7262cc7dd0fa2 0xe7c2454b1d82e6 0xe1423d4c5b852a))) (q (q (w 0x3f4425447b8a22 0x6e41cd858898d3 0x13f45a44c6b8c4a 0x8bc2ee4c6d8a02) (w 0x31c64f7893c98df 0x29e24abc2fd12ad 0x3b42374c8786c6 0x32962ca892c9937)) (q (w 0x32e613f81030581 0x1f4c35c89c1160d 0x5ac2b34b078fba 0x16cc2d783c30aca) (w 0x330e13a892c82d7 0x331e2c280650b05 0x31f266cc5b30b62 0xe6c3564cef8206)))) (q (q (q (w 0x33f60818d208d5b 0x2b02433c18110cd 0x2e3433d4d0f8356 0x345e03c811e9a27) (w 0x7425acc1ab16b1 0x1f7437f8d198356 0x220c129807b0c5e 0xf341e4827914ee)) (q (w 0x24b434889310786 0x352c221804e80f7 0x85c419404f8c46 0x9fc687829b0652) (w 0x1bd4510895f141e 0x60437b894f0ab2 0x1a4449646f78a92 0x29de33b82c49067))) (q (q (w 0x1dd2687c6cf0861 0x330c03d4d1b80aa 0x1ec652892280f7 0xd5c349890c994b) (w 0x248c2d985b1194a 0xe0c2c34ca580f6 0x34ae08181da9a43 0x68c31288ff0a06)) (q (w 0x16cc2d885870b06 0x34ee3848c969a67 0x227269fc5f91259 0x25d4157856710ce) (w 0x7440e981a302f2 0x1bfc661888300fa 0x16c412986310fba 0xd2c1a385b30b5e))))) (q (q (q (q (w 0xf241e68ca51262 0x34fc03d89230786 0x159c3a9856480f7 0x2ee05d87588697) (w 0x16c41ab868f1219 0x94c4fd43cd8b66 0xf344988753916a 0x80c0fe807b04f6)) (q (w 0x219e0818bee879b 0x2fbe02080c306b5 0x1202433c50310cd 0x2c52652c5030ede) (w 0x330e24a88ef06d2 0xf3269fc3fb14f1 0x80c0fe827b0bf2 0x165c49641fd80f6))) (q (q (w 0x27ec49843cd83fa 0x16cc2d883cd06ae 0x243403d88b504a6 0x24644f08566879b) (w 0x16cc2d782070406 0x262451282be8bf3 0x27863ee87d10e52 0x2f8468849fb8c5a)) (q (w 0x1f7439481031a83 0x1d4a6a1c7d112b6 0x12645b0475380f6 0x160c0ec863f1a9b) (w 0x18842cc858519b2 0xf242d887531262 0x7661e681fd0b66 0x7f627784431a69)))) (q (q (q (w 0x15621e6c0290311 0x280a66cc213042e 0x1a3c4964d538472 0x355e3a989311aab) (w 0x312c40682771259 0xcfc3998a8f06d2 0x1ec45a832304a6 0x35640b589189ab3)) (q (w 0x35666ab88ef121a 0x356424b886711fd 0x22d41298d57121a 0x355e3a9893100f6) (w 0x219c6aacd551219 0x18fc3118d5991fe 0x356e03d88b504a6 0x257c50788371845))) (q (q (w 0xbc417d80f7035e 0x2594538872f0e62 0x234c2d2833f01b2 0x22d40ec892304a6) (w 0x2464072827f00f6 0x7741668567113a 0x3662d985af1ab6 0x314486885f14cd)) (q (w 0x187c2a584fb051e 0x20ac311844302de 0x40c07d89c511fe 0xcec430873701e6) (w 0x81c2da889d05fa 0x22d419182530b66 0x2b9c6ac41dd80f6 0x36447781dd059a)))))) (q (q (q (q (q (w 0x355c45a82530646 0x36603d87531262 0x77647f844302d5 0x328a147c4d50df1) (w 0x1f4548454b8eea 0x94c0d583230df3 0x220c0ec8923116a 0x36606c807b80f6)) (q (w 0x295a0ecc07d1a31 0x1f7439481ab187a 0x280a430c7d11442 0x2e3a538c2f50606) (w 0x133432d4b8f8712 0x16844964c3d8c8a 0x1ee06c807b1aaf 0x1ee03d87531261))) (q (q (w 0x18b206cc611055d 0x28845c747539a86 0x1c243e24b8f92b6 0x2be657c848a9ab3) (w 0x356e2d985af0acd 0x22726aec6c70231 0x1f8433f4d5f9012 0x40c191876f1302)) (q (w 0x1a0c4964d658a06 0x2b8606e8ae09acf 0x10641c481030e2d 0xd5c2fd85031246) (w 0x2b9c486869b11fe 0x16cc2d785b10936 0x35ae6b3883300f6 0x34241918bd31a25)))) (q (q (q (w 0x1ce44b486e11312 0x14d43cb878d0f16 0x248c4d585fb0832 0x149c1ab84d50d36) (w 0x234c2d985af0b62 0x190c41988b500f6 0x35ac4778d67126a 0xee24d5cd550c7e)) (q (w 0x17ec281807d0832 0x2b9c486869b11fe 0x1ec2d785b10936 0xd840b58d671066) (w 0x24642fc85651106 0x18fc2d985af1356 0x23bc1478d5482d7 0x22d46b389351ad6))) (q (q (w 0x18fc0b5889d1066 0x26042b98a9682d7 0x3594281876f194a 0x35544d5c1030646) (w 0x1884311892311fe 0x20cc45a864302d6 0x32b20b5cd67126a 0x22d416688831356)) (q (w 0x24d4321816b1066 0x16c41ab89231ace 0x2e3462f4a978b66 0x262425883410eae) (w 0x132439c894f12d2 0x2a9c3cb878d0f16 0x234c281853312e2 0x16cc1ab89230c86))))) (q (q (q (q (w 0x149c34d85fb0832 0xbfc2d785b100f6 0x24d42a78a97113a 0x35ae41988b51ace) (w 0x81c4038b7115a1 0x35ac47f84430c3e 0x227417f828f11de 0x18dc2da854f152e)) (q (w 0x22d449a816b0c7a 0x81e4198d670b66 0xa9430f89ab03b9 0x18dc41988b50b6a) (w 0x359c49a864302d6 0x16cc2d883571246 0x5ae10389191ab6 0xbfc191827f0e3d))) (q (q (w 0x356c0bc816b113a 0x20cc45a82071232 0x5ae6aa8d67126a 0x77638d86cf12ed) (w 0x81e0b58d571105 0x20cc45a838912b9 0x24342ca8923040e 0x18de0b5892d0d1e)) (q (w 0x187c191827d0e3d 0x60414788ef0886 0x16d4656889d05fe 0x81c41988b50b66) (w 0x24d4347890d0c6a 0x24b42cd89190d06 0x5ae31b88ff02d6 0x25fc103c9810fc1)))) (q (q (q (w 0xc8c08189e50c6b 0x1c7e5808afc8c6f 0x29ac0e947e18cb6 0x17c1cf48078682) (w 0x25761b484569067 0x2e5a54bc4dd09f1 0x1cc1374b718206 0x355e24588fe9aab)) (q (w 0x24c25f4c50317d1 0x2a5e20c816b152e 0x14aa5b8c50316e1 0x16946518b490992) (w 0xa1c05d4d5b91a6 0xdb413787750236 0x2a5c2fd40bb8762 0x2a5e2d785b100f6))) (q (q (w 0x23a6b3c0f70231 0x25a46af4d6b89aa 0x5ac49886290fa6 0x1a54486868b126a) (w 0x24326afc92d116a 0x1a2c49a8695152e 0x1d6254bc92d116a 0x354141811b017e)) (q (w 0x2fe1d8836d0eea 0x18a43e989691011 0x155a404c16b1262 0xe8c665c55b1996) (w 0x356c37380bb00e6 0x190c469838d070e 0x271457787dd0da2 0x253c2a48cb70fb6))))))) (q (q (q (q (q (q (w 0x5ac49886290fa6 0x2dc049872c8177 0x64c0ad87750166 0x17640ef880d1ab6) (w 0x6c4034807300f2 0x2eec1d785750346 0x288403d88d30176 0x7043ed89c515de)) (q (w 0x1f4c4a78549196e 0x227416489671056 0x24c431487d11312 0x34e449840bb82d6) (w 0x336450146e782d6 0x14a43e4865f050a 0x2e742ed8b490e56 0xc645ec8d0b1412))) (q (q (w 0x20340ad86e7069a 0x20ac05d841b0846 0xb246b5896716e2 0x152465b8809113a) (w 0x165c2ce89231232 0x190c03d88d30b4a 0x253c3ee87290bee 0x1f444c487d312d2)) (q (w 0x243434589350c52 0x2ee0b589310d2a 0xafa373c2810535 0x30bc5fb472d850a) (w 0x15ac1b08c4b1013 0x215c0e78179041a 0x15bc2d181ab1a32 0x5ac2d985af0b4a)))) (q (q (q (w 0x2a0a5ddc88300fa 0x180c21e85dd196e 0x40c5f4847d070a 0x140c62f8b9d0472) (w 0x248c2c78919195a 0x2ec4418d5f1776 0x1bfc39488d30b4a 0x256c3e9894f0fba)) (q (w 0x2bbc3e889891442 0x24d454b86290fb6 0x22d434a890d0d16 0x2ee0b58931125a) (w 0x22d628385d90cf1 0x14ba54bc0710d65 0xcdc6664bbb8992 0x30be0b580bb0caa))) (q (q (w 0xebc1c183891aad 0x31ac04f8152999b 0x40c07d88ff1056 0x4740798ccd1246) (w 0x14fc217880d00f2 0x17ec20c85390a86 0x16bc1e482030b62 0x27e19b807b0b66)) (q (w 0x1e408e86c5017d 0x1c140fa870f04b6 0x16942588341182a 0x1f74368873911a6) (w 0x2bbc3e889891442 0x19742dd85490fb6 0x18b43e9896905fe 0x2fe321816b1262))))) (q (q (q (q (w 0x47435986c50d55 0x1f24212828300f2 0x280c38384a90ebe 0x16942588341182a) (w 0x1f74368873911a6 0x15243e889891442 0x25a417f865d0b76 0x5ac498862d0fa6)) (q (w 0x2e4c05f8cc50c86 0x32dc3e88a2105fe 0x18b43e9894f0a92 0x39a05fc16b1262) (w 0x27ac5ec85db0eae 0x234c2d283231a16 0x1f4c4b4894f0e52 0x18b43ee87390962))) (q (q (w 0x1b4101c16b1262 0x7c101428380e6 0x1254221846d06fe 0x246408e86c50786) (w 0x47c06887d11442 0x24c431687dd0da2 0x1ba40c4420382d6 0x155c2ad86ab0b76)) (q (w 0x80c477836901c6 0x47408f80b90d8a 0x253c3ee86d111a6 0x18b43e88a210fa6) (w 0x24642a4816b1262 0x62408188fe8313 0x1b444868283023a 0x5ac498862d0fba)))) (q (q (q (w 0x133464c41899232 0x2fc0c4420386d2 0x165c2ce89231232 0x1f7436881c1013e) (w 0x243431687db15de 0x27e0b58931125a 0xc9401480b901cd 0x47408f830300aa)) (q (w 0x2bcc4f581d30962 0x2bdc40682590682 0x234c2d28419085e 0x1f7437f86d10e72) (w 0x24c431687db15de 0x1eca05fc07d02d6 0x170460a81898d52 0x19741a083e10422))) (q (q (w 0x25a432185a51726 0x12c43e889890fa6 0x24c431687dd0e72 0x15cc1d6428382d6) (w 0x236c19c802b1a16 0x30740bc81cf03a6 0xbbc17f8303113a 0x47c05c80d10506)) (q (w 0x234c2d284b1023a 0x1bfc3688739066e 0x18b43ed8aef0fba 0x1f40b589310176) (w 0x15bc2d1854f1106 0x220c05f85fb02d6 0x24b403d80bb121a 0xd02141c5af0b62)))))) (q (q (q (q (q (w 0x12a6355830517da 0x2bdc1d8805306da 0x2e403e88d30b4a 0x68c5f68af28a73) (w 0x18941c9858d0e8e 0x16cc2d285b108e6 0x74a29fc3831246 0x23fa2a1c17d04ae)) (q (w 0xfe429f8b1908f2 0x29fa23cc5a500a6 0x404254453f9986 0xdb4477853f11fe) (w 0x11e458a836106d2 0x47c05c80d10a72 0x234c2d284b1023a 0x262436887390c86))) (q (q (w 0x150c3ed8aef0fa2 0x17ec491858f1232 0x16c4496807b017e 0x1f7437f807d0b5e) (w 0x2fe0b589310c5a 0x2fa212c7650849 0x243404f88830506 0x156a04fc0bb185e)) (q (w 0x1f7205fc18306e2 0xa0e03e86311682 0x107c1d883db0a69 0x2b8c5f681d888f3) (w 0x35220ecc8d30b4a 0x318c0ec852f098a 0x1bfc39c85af0b6a 0x2bbc4e284790fba)))) (q (q (q (w 0x220c03e86310fb6 0x243405d816b1262 0x24b404f89350d12 0x1dd402886b683b3) (w 0x30846568c2d113a 0x13fc28385031946 0x2e403e88d30b4a 0x2fb463a44a99232)) (q (w 0x2c64324870b17be 0x12a40e485330836 0x248c2c789190a86 0x1ce446985a503b2) (w 0x26243e9894f0dfe 0x1b4408f811d0fa2 0x2bbc4e284790fba 0x220c03e86310fb6))) (q (q (w 0x243405d816b1262 0x24b404f89350d12 0x14c015854a83b3 0x106457b83b10a66) (w 0x2e423c81d90bf6 0x2bbc4e2811d023e 0x18c43ee87db0da2 0x16c4344890d00fa)) (q (w 0x1ec46985af0b4a 0x24d40b58931125a 0x156a0ecc883013e 0x2e43ba836d0052) (w 0x234c08e811f0d8a 0x234c13744a98a92 0x14e40698c7c8a73 0x12a4039806d0eea))))) (q (q (q (q (w 0x24c446985a51946 0x2a429a453982d6 0x278a054c41f06ca 0x12ae29789890956) (w 0x1b460d826f0231 0x12ac5a484a900e6 0x152462e80a90a72 0x1f7436888d30b4a)) (q (w 0x1f4451087d3129e 0x24c431887db138a 0x34f444e40a982d6 0x12a648c859d0bf2) (w 0x1cc03686a30e1d 0x83c1d784ab84b6 0xcf45ec838317f6 0xc8c69980a3067e))) (q (q (w 0x165c2fd84190866 0x2bbc25480a91246 0x1f6c39c87291312 0x16c431887dd0fa2) (w 0x234c2d783c90786 0x1a2448681c100f6 0x5ac498892d126a 0x1ee05d809f03b2)) (q (w 0x323204fc0e51029 0x1f41d840a3863a 0x1c140d487748153 0x5ae1f084f88177) (w 0xba20ecc3291919 0x306a1e1c0f90202 0x34dc3ee43c981c6 0x134c29a44338c62)))) (q (q (q (w 0x12c02482e68953 0x1bb229cc10305cf 0x1c1a29fc1b303ea 0x26122d1c325063a) (w 0x68c16245a5886e 0x16c62fe85768b5f 0x2ac22d9c1ab171d 0x8e42bb45b589b2)) (q (w 0xda44df45f98462 0x100420189ca8d67 0x1bb62dd865c8d8b 0x73a3a3c06b0235) (w 0x404035847f00aa 0x1d96323865c8ebf 0x742406c3230cf5 0x46a40ac1cf139a))) (q (q (w 0x10dc22b847f0746 0x220e2b982c49057 0x26ba44ec6590541 0x234e31787dd0da2) (w 0x144432185a50775 0x61415045a58a16 0xc0c37648db85f6 0x1d9617a87648ddb)) (q (w 0x23be1b5838514f1 0x24ca47fc0231861 0xcaa486c5a715a6 0xca409b432b8c96) (w 0x9fc0bd818a826f 0xb6433e417b8302 0x1c2c048418b8c96 0x2d22048c3850712))))))))) (q (q (q (q (q (q (q (q (w 0x1b9a48cc4df099a 0xe2c47742f785ee 0x1a2c45646e786c6 0x1f22491c68911df) (w 0x163c2b246758cea 0x4160828bd6925b 0xcf233ac2870cea 0x153449641398272)) (q (w 0x22644cb889f125b 0x1ec1044931912e 0x25603d80948413 0x87a198c07b0661) (w 0x1ec54e421f80f6 0x26fe03d8a30926b 0x4218ac07b0629 0x1ec132401180f6))) (q (q (w 0x5e03d801684cb 0x328200dc07b0035 0x1ec64e49cd80f6 0x28c603d8cd493c7) (w 0xeda54ec07b1a01 0x1ec58e43b780f6 0x2ac614287c880f7 0x1702579c3d30a69)) (q (w 0x191c5584b1d842e 0x2ac600887c08c8f 0x4400d80170f69 0x2f5e4e08afc9683) (w 0x2ac24d3c9a711ad 0x1d9a558c01b002e 0x53a616c0110036 0xbec3834c2f8b26)))) (q (q (q (w 0x39444a4c3185e2 0x1d6613e875898c7 0x156a646c38b08fd 0x4246464c998a92) (w 0x327617a87fe991b 0xec2617c195185d 0x61414d4ca18832 0x5c616418585f6)) (q (w 0x41411881b28537 0x3043e0497992f2 0x330e3688976985b 0x321a666c2350365) (w 0x38c1744c8786d6 0x8343e34cd581ae 0x6540a742138426 0x19ec637833a829f))) (q (q (w 0x1a5434488ba9a03 0x34de60a833a9a67 0x26b21eac3d50751 0x26b63eb84e30612) (w 0x166401ac0350b11 0x34f65c585849a73 0x10dc09684d71385 0x17460c885d0825b)) (q (w 0x1c7e271871f1499 0x29b422b8c8d19a9 0x1c8439389c10b4a 0x10dc25f45a5886e) (w 0x140c26a8cda897f 0x17842c249c3886e 0x355e34a89369a93 0x24444e1c1031385))))) (q (q (q (q (w 0x10cc25f88b91aae 0x357e33589769ab7 0x34426b5c43708ae 0x357c5a649bd937a) (w 0xb126afc43701be 0x257c19181051a36 0x10041b886c71692 0x29bc36f8d6b0232)) (q (w 0x40c27084cf01be 0x37c5ae43718006 0x10dc1b88103099f 0x140c3b7894886e3) (w 0xbbc06f8a728dbf 0x10dc4d38afc94df 0x22e43468910934f 0x140c06f8b849a37))) (q (q (w 0x24ec4fb8d1a970b 0x10cc6ad83710206 0x346e02c88de86e3 0x27043678a6d1055) (w 0xea2415c7210e4e 0xa2c0784a6d87ae 0xadc5d582af0ad6 0x1c6432f85b705de)) (q (w 0x285c3f58643089a 0x10dc06f84e3169a 0xdc4219891d032a 0x171c2ce856681e3) (w 0xb0413e82ae8e33 0x37c415832314de 0x29bc34688b894df 0x10cc49d891d032a)))) (q (q (q (w 0x29bc4fb891094df 0xdc407881030866 0xdc64e1890681e3 0x156a537cc170acd) (w 0x190c6044cbf997e 0x24941c485491272 0x1db2604c2b304fa 0xda41c48457043a)) (q (w 0x30240688925086e 0x87607884370d1e 0x247c48a83890f51 0xb0210ec437043a) (w 0xc8c08186370b4a 0x1c7a3d4c939116e 0xc8c09e471f886e 0x9f438f89990206))) (q (q (w 0x302615b82b305de 0xb1403481a303c9 0x22dc19181030236 0xeb26adc6d10e52) (w 0x1dda675c5d719d6 0x10dc1b484571ab6 0x302406880f10b32 0x874349868f0a4e)) (q (w 0x114432f421d81e2 0x1c8441585a512d2 0xacc177827d0582 0x1dc40818643056e) (w 0x247c45783230c6e 0xc21b8693043a 0x270c49c421d81e2 0xdc448f4451921e)))))) (q (q (q (q (q (w 0x18fc2d0845086e3 0x113410e849d08a3 0x1c7a10ec0f108e6 0xe2468845a585de) (w 0x1db44ad85a51252 0x188421b836908ae 0x184415980d101b2 0x213a2d2c0f1043a)) (q (w 0x34448f891509c6 0x184431082b30b4a 0x1dd210ec0f1043a 0x1e7448c895b191a) (w 0x18dc2ad8cbf0a22 0x10dc45b87a90c0a 0x169607180d706d2 0x169450a86050f51))) (q (q (w 0x3c400184370d26 0x8740bc893906d2 0x1696078868f1236 0x1bcc33d8ccd058d) (w 0x16ec2dc83bb0dd6 0x25242ae83850a16 0x26243d08c8d1a22 0x1dcc302872912b6)) (q (w 0x115c50a87770eda 0x40c3bc864301be 0xda40bc8003086e 0x24a40818778858f) (w 0x11443108179058e 0x127410e80f10382 0xdc422684730b4a 0x37c6b5421d8b4a)))) (q (q (q (w 0x17321b8c369058f 0x1a0c48d44518c42 0x3c410e83710b4b 0x87c62b8566843b) (w 0x6542cf854d029e 0xfb434785d2829f 0xadc2b48567044a 0x17360ca859f175a)) (q (w 0x15a42b38041182d 0x10dc56389288e3f 0x30440f2477181a2 0x1b443d685790346) (w 0x40c68887830efe 0x65421b87710712 0x151c5d582ef01a2 0x6542cf85cd0e3e))) (q (q (w 0xaca0a7c44d029e 0x173630686110e3e 0x18fc24e8685029d 0x8742cf81950b9a) (w 0x3c60788473089a 0x53e1c881b10f01 0xadc144818f0411 0x1bac689421d8562)) (q (w 0x1a427181d48ee3 0x1de60818b8483ab 0x2e9a3c0cb17058d 0x3c43c0479d8b76) (w 0x1ea64e188948f03 0x1e0c643872917b1 0x40c21b88d7029e 0x6dc2f28582829f))))) (q (q (q (q (w 0x213e3108d3916c2 0x321c66a882b12f1 0x24d41de884f008a 0x53c44c868f0a9a) (w 0xd8c5a483bb0dde 0x144428582c706c2 0x70423983230c6e 0x40c2cf88a30006)) (q (w 0x3c43c084331142 0x53c349888a829f 0x1ea407884331142 0x228434280f11146) (w 0x27da0a7c43301e2 0x3c40a788950206 0x35ac3738b2281e3 0xb1e5aa811c829f))) (q (q (w 0x40c4158bd9029d 0x37c42684a7029f 0x10dc26747818206 0x1a2449b44cf8206) (w 0x24ec427c9110f53 0x40c6af86df0866 0x3c416482cd1172 0x311408e46df8866)) (q (w 0x2136081884c922b 0x1e0248cc37d1269 0xb3c44583230006 0x10cc36f88a101e2) (w 0x2a2c56e40f1899e 0x133e288838513ca 0x34da36fcacb01e1 0x1b408d4781864a)))) (q (q (q (w 0x161a4fbc1011387 0x40c4b24a8b8bae 0x2b1e07889658646 0x2ed2565c60d0ad1) (w 0x3a40964add96e6 0x2d5611e81be962f 0x2dce26f84cd1405 0x115a5c2c59f0c7d)) (q (w 0x266449d45538aa6 0x1b7e56384330dbe 0x1b7a0c4c1890b81 0xcf236fc0f1162e) (w 0x5cc0f04b17963e 0x10dc3304b1f82e2 0xe441c78a788cc3 0xe460d880e6871f))) (q (q (w 0x1b7a53cc3831515 0x2a2e2818433109e 0x40c07880e51095 0x144c6344a8b9516) (w 0x195456389989813 0x140c36fca8b0dbe 0x304621183ae9517 0x3c436f8a8b0cc1)) (q (w 0x1b7e07e81188cc3 0x5ea545c3891645 0x2d2c4a4417b82fe 0xe0c0d18b7482ff) (w 0xd461a88c869293 0x2db2591c6b90541 0x2d2e21b8b8900fa 0xd8c37380910ce9))))))) (q (q (q (q (q (q (w 0x27044ad845708fe 0x1f408d86c90d8e 0x142c5a5854f1056 0x37c45284371096) (w 0x40c343866110e2 0x245c1b48a128123 0x24434388b288ff 0x5ee0bd829e8123)) (q (w 0x782030c0610b11 0x6542e883b700f6 0x24da14fc54d076a 0x10cc04883b58d16) (w 0x1ec2f18584876f 0x19343278bf90412 0x22e2330c83d0c16 0x24604883b70866))) (q (q (w 0x28cc19e89e71449 0x68c53c43b78646 0x20ae2c78cf08ceb 0x2132035c06b0239) (w 0xf45f1484b8646 0x7f624a81fc909b 0x1432453c355114d 0x125c027450d887a)) (q (w 0x24c632a8930809f 0x1b9a10ecb6f0439 0xd4c1c746e786a6 0xa7e2c9829e871f) (w 0x25e242bc1af10ad 0x184c3304005800a 0x207e0c0881e8cc3 0x30224bcc1f11631)))) (q (q (q (w 0xb2414f4a1381be 0x29e603e8862853f 0x248258cc41f1841 0xe0c373891716ea) (w 0x41468881a308ae 0x257c4ad895d058a 0x1b24363850b1382 0x40c53c884702fe)) (q (w 0x24421b807d0646 0x1b9e341888482ff 0x226c078417f82fe 0x16ac23f484792ca) (w 0x2b1a23fcac70b4e 0x25743b987a11916 0x12724b2c43706d2 0x167c23f4b4b8d0a))) (q (q (w 0x211c048447f886e 0x2d2c31f484782fe 0x2d2e16681950b9a 0x2b1a4b2c9650121) (w 0x11cc5a58965122e 0x211c048847f089a 0x212c048417f82fe 0x11fc285814e88ff)) (q (w 0x24419188dd125e 0x1aec363409182fe 0x24606f8090829f 0x40c4de860515c9) (w 0xb1e03b82c682ff 0x256c52d85390239 0x11fe397873312be 0xc8c2ed869d1981))))) (q (q (q (q (w 0x1a761f3837c8a73 0x2a1a048c4330121 0x7c44a6867917fe 0x17fc3cb87fb178a) (w 0x25ec08c435586aa 0x46235dc43f01f2 0x61c003484792a2 0x2f3a425c8db0542)) (q (w 0x1e5c42f48db8706 0x254601f847090bf 0x25965f685a313d5 0x6f631681bd0fb5) (w 0x354a0b3c1670a65 0xdd42b5497b8806 0x8fc10445cf8b9e 0x11f421e8354847f))) (q (q (w 0x1b1c368895b0a06 0x26f62628cd086ab 0x2a1e2a681970ef9 0x1c1a563ca6103c5) (w 0xdfa5a5c2f30602 0x34846a14b6d87ce 0x26245c0862d0bae 0x40c4af85af0206)) (q (w 0x1bc25c4cbb70b5f 0x19d44e94be3887e 0x305e5f481db1813 0x2dd2622c6851171) (w 0xcb45f14c579a7a 0x256c3fb81db08fa 0xd025f1c1030006 0x31a617d82a1041a)))) (q (q (q (w 0x321e363895f093d 0x305a65fc10312ee 0x140c081895b1312 0x22b4660cd5d182f) (w 0x32fc45c8c450b32 0x2f8a666ccef0206 0x164c02a891d106e 0x256c60b81db17d2)) (q (w 0x25dc36486c7141e 0x40c2b789110a06 0x1a1c346827f0382 0x225241bccef199a) (w 0x22842cc86851982 0x20de6778103106e 0x40c45c8c870231 0x1a0c65f88b6990f))) (q (q (w 0x5ea643ccef190e 0x140c194847d087e 0x9fc16181a90006 0x283c4af895b1972) (w 0x24bc08186c90d8e 0x221c34689110232 0x321c41b8cef0206 0x5ec3438c8682f7)) (q (w 0x33bc51788a082f7 0x6c1ac417b82f6 0xdec1ba83cf002e 0x21142018c88879f) (w 0x254a41bc48113a6 0x4ca422c06d0716 0x10f45618a09064a 0x4ce281841b1856)))))) (q (q (q (q (q (w 0x1aa561c0dd02f5 0x404422406b8202 0x11f411c894c990f 0x306a41bc83713a6) (w 0x40c424494d8836 0xc8c2cb8b889093 0x1eec2a181f49913 0x69444b85dd00fa)) (q (w 0x2e04288858f050a 0x2aec2d782c1058a 0x1f4439486ff1312 0x3224437862d0fba) (w 0x226c4458323113e 0x5ec2b780dd1142 0x1545f441f58206 0x40c4ad81db17c6))) (q (q (w 0x32343784be38a06 0x256c3fb8475058a 0x1f743e88d430e52 0x227a23ac0030206) (w 0x40c2c04c898d16 0x7d45618c88991b 0x11e4099853283eb 0x140c0f88aef138a)) (q (w 0x1dbc54a8a2a8267 0x127e2818323093e 0x20de4ad8989106d 0x14cc5e28bdb1299) (w 0x40c60b88450f16 0x226c44f859501b6 0x1a1444a8503111a 0x5ee561817b03ea)))) (q (q (q (w 0x2ac20fac7fd0b45 0x2b2422c4eb09e6 0xdfc056c03d006e 0x2a5621e847c929b) (w 0x10fc4664ac38a16 0x14cc5ed8c66919b 0x2ee44424c67978a 0x207e3d6881e997f)) (q (w 0x330608c8b391a49 0x31e613f810318f1 0x2e7a666cd0f0e4d 0x18ba5cfc4350c06) (w 0x63c1574c5998b2 0x1e44084cf18592 0x1fde3fb85d49a1f 0x3572689c22b17ed))) (q (q (w 0x1f941d74d2183b6 0xb0c3018b428fcb 0x1e46084ae595ca 0x5fc3038ae49687) (w 0x1f743688a0682ff 0xdb42ad4a078c5e 0x374692455b8306 0xc4c16482ae95cb)) (q (w 0x5fa69bc17102ea 0x34e60d5817f8206 0x34f60d5838902fd 0x11cc0d58ba102fd) (w 0x6ec1cc858c9aa7 0x30407745e38bc6 0x35761c489089ab7 0x257c4ad83831a81))))) (q (q (q (q (w 0x4740d186c70b0e 0x5ea6b5c10316be 0x8d45014d6d8522 0x35ce06d81189adf) (w 0x1b445b8810317c6 0x2dc631687dd0fa2 0x2f8e0fb82670061 0x18ac3ee86d11919)) (q (w 0x21ea5b8cb711aeb 0x18a43ee86d1191a 0x3444694d7796e2 0x35ee5a58c4c9af3) (w 0x35f620f84db0a69 0xc7e18f8255067d 0x1ff44b24d7b9af6 0x234c08e81010a86))) (q (q (w 0x1f7437f86d100fa 0x21ec48588c50c5a 0xc604c803092cb 0x41c4bf82071455) (w 0x99c1044107865e 0x99e06d8c1a840f 0x20e2515c5b70ac9 0x3444bb4b6f96de)) (q (w 0x41e28981069aff 0x2872289c0710785 0x256c0b34a1d80e2 0x25c5f141679312) (w 0xc0412b834097c7 0x2ede60b8bb69b03 0xeb26c1c69f0e79 0x24fc1c4843519fe)))) (q (q (q (w 0x3616345888499ff 0x9c1b94d8790e2 0x12026c4c3af0752 0x35f46368533074a) (w 0x31b601180d30eea 0x21264ad89891091 0x464240804b18d9 0x1572025c0cb023a)) (q (w 0x12a065c025004e 0x25f44bf86c70b52 0x140c1918c171aca 0x176c33d404b8206) (w 0xd043fe8c4098db 0x1b4439c811f0ffe 0x2212620c6310fba 0x1ff45a54d539aa6))) (q (q (w 0x1f7436884309b17 0x1cc64f44318c52 0x2c3415e857a993f 0x19dc240457b9442) (w 0x350c4ad8b0d1b1b 0xe2408186310fa2 0x24243448924961b 0x33c26c7cb71161a)) (q (w 0xc6419882c104fa 0x3646139897299e3 0x33c46c887ef1015 0x1b440818a37104e) (w 0xc4c16487dd0e52 0x22b46bb817b0c52 0x28de5b888511b1e 0x1ffa678c17b1b1d)))))))) (q (q (q (q (q (q (q (w 0x28dc4b2831d05e6 0x11d24b2cb71120e 0x25dc19f80db17f6 0x363c2b78323020a) (w 0x1b4439487390382 0x28dc3e889890fba 0x16ba082c62b12ca 0x25963e884758646)) (q (w 0x47251bc6890209 0x33ba080cc410202 0x32344384c4181a2 0x18c43ee86d10d1a) (w 0x1aaa677c105191b 0x4025b2c7fd16ca 0x40631887dd0da2 0x364e49582ef00fa))) (q (q (w 0x234c5a5875f0ff9 0x8ac48d8101173e 0x1bfc03e81cf03a6 0x256c3e9894f0fba) (w 0x5e4318892b0fa2 0x189c4428d93183a 0x28dc0828cf109de 0x40667783370006)) (q (w 0x1f7408080d11985 0x26dc3e841018c62 0x22dc34681048ebf 0x34dc41e4105946e) (w 0x25964b28630936f 0xaae0f182ab03cd 0x8d40d986f3192d 0xb145c0851100aa)))) (q (q (q (w 0x40c1918abb0ea6 0x4040e08d8f0ade 0x1f444c487dd0e52 0x19ca080c1050c62) (w 0x41630b861d1ac6 0x19cc0d9c5630569 0x22b414f817a8ac7 0x2dc442881011b1e)) (q (w 0x4046bb859312ca 0x40c630417b9b1e 0x307408282b0853f 0x1bce646817a820b) (w 0x1bca3a9c37b0ad5 0xb5408282ef1a9e 0xcdc67884ef0c4e 0x416080817b0de6))) (q (q (w 0x412379c19b0ea5 0x1a465041059882 0x57404b82ab0162 0x21343f7880504c2) (w 0xd84187831500f6 0x25d412181e28163 0x1e2403d82091746 0x1ee308828b0512)) (q (w 0x2bbc50f80b11039 0x1f6c368895b1312 0x40c31487dd0fa2 0x15342c985d10ac6) (w 0x31044db868d185e 0x2a1c4db866100f6 0x173c277868d0ba2 0x33c42c9854d032a))))) (q (q (q (q (w 0x363c080817b020a 0x1ec2c9896480f7 0x1ee6c78101020a 0x2c6341868b1171) (w 0x1c32080c687116d 0x2b3a082c25b0d52 0xf0c1dd843d0996 0x1ec49b417b81b6)) (q (w 0x256c3a88cfe8487 0x1b4442f86c70d9a 0x106c20f817b023e 0x128403e89531526) (w 0x237449788870a06 0xe2423986831222 0x2f7a0bdcd5300f6 0x1a0c49242ab8836))) (q (q (w 0x5ee03d817b124e 0x40c4d5876f19bd 0xc7450143158a06 0x158e69e89268787) (w 0x1ec0bd86850f51 0xd561aa811c82f7 0xc7c4bc864917bd 0xe142e7c7391312)) (q (w 0x2a4c3cb878b06ca 0xee628185330772 0x173e3cb85cf0f15 0x174618f8b4b0679) (w 0x14cc5ed82550555 0x27140e985431afa 0x1ccc39b89891546 0x168c2e842ab8e5e)))) (q (q (q (w 0x107c2e78bdb0e16 0x360428183b90836 0x26240c181328773 0x1cbc39b82ab12b6) (w 0x3e41dc807d0a06 0x5ec2b7807d06aa 0x221c48e892f11ba 0x244412180b100f6)) (q (w 0x4ce34180f980f6 0x40c1aa4183921e 0x60c0bd856f13e6 0x40407c41338266) (w 0x3e607c86830266 0x1ec3d441338d0a 0x285207cc0f90266 0x6041b482eb0c0e))) (q (q (w 0x5ee0768bb28267 0x60e22184950911 0xaae2d585a9164d 0x2ad21aac3691915) (w 0x267c4e543b98bbe 0x173e53e84548a87 0x1e4a2e8c0e50231 0x69405d46498a06)) (q (w 0x198634789388177 0x139c2a247539226 0xf8c044451b8a36 0x1ea61ee85c087c7) (w 0x12342478523073d 0xcb40d78adc90bf 0x16145b4858292cb 0xa7451a866292eb)))))) (q (q (q (q (q (w 0x198e18480e909c6 0x1f5e0748a110fad 0x22aa4bcc0fb18f9 0xeba4d5c8a900f6) (w 0x1b44577811d17ce 0x10c24dbc7dd0fb6 0x5dc30f49f381e6 0x2444494a1182ea)) (q (w 0x8ac0e94a159122 0x1ade0c0807d0d6e 0x122250fc36918c9 0x5c1cf4a358c32) (w 0xc245724a37880e 0x95c18188069547 0x2f646b982e8900f 0x1cbc399895f14b6))) (q (q (w 0x47c0238bd4956b 0x160a567cccf0232 0x2b76310854d0b22 0x2b961e784ed08d1) (w 0x1df2593c61d1ae1 0x229a5b4c19b175a 0x116c22a8047004e 0x310a5b8c119023e)) (q (w 0x2e7e4f5862d1a3a 0x474142804901cd 0x2e7c16082c51ae6 0x1f743948bd90da2) (w 0x267c5fd4b9f8c5a 0xd6c1ae8488933f 0x1fa468a8c349767 0x10cc4554bd59342)))) (q (q (q (w 0x15a260ec9ab17cf 0x264c46b4c358b22 0x2a7e01b8a9e9327 0x50e1de83e70285) (w 0x1b1c507895b1325 0x264e06e81190d92 0x3106048807b11cd 0x87250cc5a11431)) (q (w 0x21e2645c2c9137e 0x180c4ae4c8d995a 0x1ec50a41338266 0x1f46304a159126) (w 0x2c7e13a8b1e992f 0x5f468182110399 0x1f4c4a787dd0dfe 0x315e2c88c5682fb))) (q (q (w 0x2842650c5c71055 0x5401a4cc38886 0xf5201ac17702e6 0x1e1428b43d587b6) (w 0x337e1918b808f0b 0x33be0bb81710acd 0x293a5cbc2bd172d 0x33c631487d312d2)) (q (w 0x331666283870751 0x280a67fc5d90f09 0x10ec22a4d038802 0x34761b487689a2b) (w 0x13a69bc4fb1975 0x354e32983c70976 0x5de0bb817114c9 0x2b4a532cae30b45))))) (q (q (q (q (w 0x3940994d6389ba 0x18c460787d28267 0x27044b48b04981f 0x358a582c62d0fa6) (w 0x35de31887d312d2 0x4ce0c0871d0265 0x2dba38ec62118ad 0x7e610281f9062e)) (q (w 0x300a18bc5b715a5 0x1ae45514b6f865e 0x197a551c62b0fba 0xbfc09e4c57899a) (w 0x38c3554d8f84fe 0x37c3b54d9381ae 0x365e28f88209b2b 0x16242c182490bc9))) (q (q (w 0x366e24b846c9b33 0x3ba6cec49508d1 0x19ac4ae4d9f8522 0x28f26d0c43714f2) (w 0x298a6d1c7e70c02 0x14645314da58a3a 0x15242fc8cb49b4f 0x35c442d846c996b)) (q (w 0xc243eb485b856e 0x253c35984528faf 0xe144a946b39382 0x136429a4da98a02) (w 0xe541dc4dab883e 0x254602189509b5b 0x36be2cd85c90ac9 0x1c5a6d8c5210139)))) (q (q (q (w 0x47238bc5010836 0x36ce03681b1029e 0xf3a6cdc4431b35 0xa5424784b3081a) (w 0x122a206c6250886 0x1c4a209c40f0826 0x185c067471380fa 0x26de03e89b6819f)) (q (w 0x2dda030c0611799 0x11aa5bbc625072a 0x2d26dac44309ce 0xbaa0a5c0af0296) (w 0x8443e342eb8a92 0x3fc6304db7842e 0x1c243194db980da 0xdce1e983729b77))) (q (q (w 0x272175c18105d5 0x153461a4dbd8a32 0x36fe29083ce986b 0x370622380eb08d5) (w 0x1464061860b0985 0x36d62218db51b7a 0x26b630086071359 0x26b43eb85ff0cc5)) (q (w 0x370e18984bc935b 0xc8c570c27f15c1 0x147c62d4dc5860a 0x356c6da80ee9b8f) (w 0x139c24a846b1a6a 0xfd42b64db58892 0x13e21fac08d109a 0x1c1a3b0c4d50ec2))))))) (q (q (q (q (q (w 0x2282426c31f15c6 0x140c6124dc9972a 0x339e6738ca6984b 0x250e29989430b01) (w 0x228a3d1c9c50f45 0x42c5d94a2f945e 0x214a5d9c295021a 0x15e2429c7290f4e)) (q (w 0x2bfa4aac54912aa 0x10444194b019602 0x372e1c683ac9067 0x159c2b483ed153d) (w 0x1cc1d84a9f832e 0x373e14280ba9b9b 0x2c2407f81a9029d 0x2cbc450414f8c0e))) (q (q (w 0x1fec42987f48353 0x156c45348538cf6 0x18d631a8944965f 0x18d22eacc170ba9) (w 0x29e26e8c5030206 0x19ae06f8b350cd6 0x187a59acae51561 0x304062848d0976)) (q (w 0x1034064861e818b 0x314235846d096e 0x3162a686250886 0x24b2064c6251b59) (w 0x12de1e7840d8b92 0x148409480cf0985 0x110c2328461079e 0x228c2db8d76819f)))) (q (q (q (w 0x30b2232c9310aca 0x36f46d3846b1a6a 0x110c5bb8b3509ce 0x3406244bb8c4a) (w 0x33e08580ce8c3f 0xcbc2848b4f0cf9 0x1194067881b01f6 0x15bc2a78495112a)) (q (w 0x18c43e889890192 0x163c6358a870f82 0x1192616c54d113e 0x12ec0628895079e) (w 0x3242b7854f185a 0x163c6358a870f82 0x31641c854d113e 0x2bbc2848ceb1395))) (q (q (w 0x1f6c44a881b1312 0x1f424a80cf0fa2 0x2ac41b0861f0c56 0x6742e489970ad2) (w 0x18942a788390696 0x227c2c780c90a9a 0x3600680c510de 0x74c1958c191405)) (q (w 0x2bbc4e28caf08f2 0x1f6c28486ff1312 0x225440d87dd0fa2 0x1f424a80cf0c62) (w 0xf3c0bc84a50c3e 0x172c2b2882b06c2 0x226c446800d0416 0x163c064854d1072))))) (q (q (w 0x36062886f113e 0x674262803f08dd 0x228c2db85cb15a6 0x153c498892d0ad2) (w 0xfe2c7854d0ade 0x1d141068bfb0e09 0xe4c0e881cf03b2 0x160c1fc81a30bae)) (q (w 0x1f41d680a9175e 0xdec3e080450736 0x2624577803f06c2 0x1f6c39486ff12d2) (w 0x18c43ee87d30fa2 0x15bc22184731136 0x342c7854d0c4a 0x3644f80c510de)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,11438305440071300743187),(3,51177427936563469212387987540404125700),(4,1805979735667294212),(6,69823915659921623767523380),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(23,128450877253388956818538501),(24,515045625780947561594479698065),(26,1108013067185864867),(28,66800826099900788803485832),(37,1044962113653235777),(38,436884902009806879),(39,9187514498681872752846),(48,74357498236005667501834391),(51,391858252256149545),(53,153937466695687),(61,139102516093015),(71,55617265986644105547710549),(72,16979255381),(74,539804728798110070748749037703),(78,9076798003793396162710),(79,544982288719904821),(81,210014103412795),(82,126035018141776923609833493),(84,180325276221481),(85,7047444454062500708488),(86,7674732831760427630725),(88,139104395132992),(93,262463237744544753136515039236),(95,13134536697925339521029),(99,544992186539229222),(100,8892375605650516533455),(101,1603340847749865477),(102,1008928925903593630),(108,1112492474403037348),(115,262463237744553761983627837444),(120,761166616981053492),(124,1139536064345866327),(128,139104932986944),(130,32038674262801896899411984),(131,712735),(136,1121523314164293729),(139,1134986279256858705),(144,75264192600716641195188359),(149,1139548160517439581),(150,53332153114644),(151,8120426513),(152,70126147164367078200475797),(153,55531041890345),(155,25636356155),(156,1441203012411834389),(158,292768064666484758),(161,596758434119235746451376439470),(162,210560839303228),(163,1585335794821480533),(164,62870636590030026458628232),(165,67405289081771194986889352),(166,68727597678657),(167,5570371591),(168,9335137996365948010660),(169,67102467322050530428240014),(170,21542125576),(178,175926223011888),(179,15238595925285546942543),(180,216060880781411),(181,544995484805759053),(182,1139534415213011092),(183,1121518367436087446),(187,127558718431395),(189,8449568153646822473861),(190,13909308957866978517030),(191,56630687875110),(193,9076811516241478590662),(194,11363649248705133297709),(196,32947139744644019507281964),(197,210013029638203),(198,10773348927599370608644),(206,810742502202318980),(207,226505905635415),(208,68915560935102388437680260),(212,106114952658996),(214,13208332681418425835527),(217,71637304308265030409142420),(222,66526963794007),(223,126455515504774),(225,216195324652470280),(226,886464203846024866999950450725),(227,238052656554046),(228,210013029670971),(229,1387155418031472676),(234,5054970872884585742356),(235,1531277205324840980),(236,25636487227),(237,1860038328989302806),(238,20737351700),(248,25636462686),(250,32038969482774016138846214),(252,1135012671562997812),(254,1139534415213011077),(257,1531292599561445461),(259,8892168410377017901201),(260,102266259734690),(265,66524815925285),(270,6936804533563708219540),(271,76171514145718916993065096),(272,828761849185280148),(275,68725986828348),(281,170427658133519),(283,21475369008),(285,128452426897000134244352014),(287,860289795288826018),(289,1139547061274452055),(306,869296994543485073),(307,32039854985043497655115782),(311,218257487486980),(321,8120868905),(327,563003285440045109),(330,69823657410009289765077124),(332,27807507699143586621849612),(333,981897982156013608),(335,8120885256),(337,292766964349321224),(341,66527634972710),(355,2398355979150169391121),(365,170428396429350),(368,126035017979635242799349786),(370,72846340682231216505757705),(371,12618969110132050436103),(372,1842008532686258180),(373,31133566403653505653219348),(374,8389599297),(379,1387177408666705956),(387,14020088513049064284205),(394,56631359103041),(395,208923115102300),(399,175926222905385),(400,193522435891280),(408,869299742987010207),(410,959366236768223379),(421,71335183677961894102401192),(423,80273342496835),(424,32039855016569794759639046),(426,195720251220053),(427,9187550532977523703905),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(440,6778708053),(441,11953940565911451246596),(446,116561924366468),(447,125358017388676),(448,125358554259588),(455,262474421489161483201370275844),(456,2150190453584585906418744278794244),(462,1711436585126035516),(463,126457663250566),(474,139104865493112),(475,51681409073190),(476,74357830281905344760897734),(477,15053020595190753755202),(479,923326993851793540),(481,2150158270771006118245676999884844),(482,932334193106534532),(484,262470492295739762522475110406),(485,986377388634980484),(486,10773132750418941878293),(487,1031444175731146949),(490,180326148710470),(497,9887945740058032709636),(498,126034501605920164077404172),(506,8560320669084906791044),(511,68727597441086),(518,1085494519158907076),(521,1076479072627450006),(530,262472305868950137102397882384),(536,8120606742),(537,8120885333),(544,14757800630218742456338),(551,126035018141782973071532082),(552,1121523315305283753),(556,27808430166961558508437516),(570,15238055566999353483329),(572,1585447395251560456),(573,188022327492687),(575,176477454909447),(577,20804182047),(581,999917878962077846),(584,186923486978116),(591,436896996973256726),(596,1585320400853270605),(597,163422896224259110650398244873),(598,1585320401255923739),(600,175930249584699),(603,72846304058987637320040653),(604,170430141308981),(606,1135039063399170237),(607,68725315903553),(608,1387177409069359124),(611,123314344747336099095494722),(615,562997787882020929),(634,138553499295956),(635,138553499295951),(636,66526963794000),(646,188022595969055),(649,15089828501748629823497),(653,68010158000121807321170079),(664,1585320401323090000),(668,463922443028152367),(671,262474118076930293647676858374),(673,68727597809758),(677,262472608284849956897687650308),(681,102762421355449467036540948),(685,1603336999258103813),(689,1117019159478853673),(701,15237506057473788264511),(702,1711498158918041660),(703,9224493560170953719986),(704,18790817814),(707,1071984270166769830),(709,1026939476591943827),(721,1819512527936544812),(722,139104932888676),(727,15238055566999353483326),(728,1612356293946564646),(729,1860043277261791273),(730,1585335794821341201),(735,1639378441399468076),(736,1639370194458083372),(737,1639378441399271468),(738,307042076661112988414421516332),(742,74659729681894428019957924),(743,102770058275970783923052564),(744,153937332576278),(745,1135039063399170220),(746,8560329635047307288598),(750,1648378493358686254),(753,9076838540037728886919),(754,131957436039342),(755,131407076245678),(757,68727597678623),(764,1612345298024652847),(772,563016480385122389),(793,15053034108739421585474),(794,563001636306796566),(795,68725785681985),(803,1860055372158091323),(804,68725987008565),(809,138555311210682),(816,138555177050236),(817,4612235516961259692082),(821,68725315903529),(823,76473745600622576568541353),(826,1044962114592628775),(832,1135043453593067613),(846,116562259910788),(847,1751936540138848260),(848,1135044011469275200),(849,1769950938648330244),(850,2550390792),(851,8389402689),(852,1751958533056086060),(853,1823994134176776196),(854,74357461301979076927676551),(855,1711436584052219964),(856,15385147558008749203476),(857,15385039471619370156068),(858,14352044320389790793794),(859,1333121018596024361),(860,3547445),(861,51682885140499),(864,2302073),(865,8412688192243149996164),(866,210015110160455),(869,138555176788092),(871,3514649),(872,3547417),(875,3416349),(877,3514653),(878,495449291633590334),(879,153937466613780),(880,1878069770868924493),(881,12080816263),(883,139104932397096),(885,32039854985043497655459884),(886,14020088513049668362285),(887,3252519),(888,252559716987521837668862312452),(889,8707894651364685815941),(891,1337625720956297257),(892,292768063861104678),(893,3481897),(895,3547433),(896,14499618272979467206722),(897,14794766178158820032578),(898,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(901,14942340130748496445506),(905,162734633459748),(907,436896997912920086),(908,9335137994716478775460),(910,75264487748623469882228902),(911,8560320698774942154901),(913,20804059167),(916,3547447),(917,14647120165776485146642),(918,170428463538214),(924,3547457),(925,990910129817288852),(927,3252549),(928,3318085),(929,14462706768234515324934),(931,1261030437128667143),(932,15053002578593220976646),(935,14021128846212858519629),(936,3481929),(937,138555176222816),(939,14021128846212858257453),(940,1878099459092267090),(941,563010433071169621),(942,3285359),(943,207266129887294),(944,114860497212376374477234253),(945,80273342496875),(946,1711436585125814331),(947,756685010740740136),(948,1026900988382969956),(949,954843394345042004),(951,1544788004341030934),(952,63473111515175799924069459497432072236),(954,1787965337157812228),(956,53332488675413),(958,8560320698775009263749),(960,14094753691269427855407),(962,2150173131189928875084353894891550),(964,864771401797632064),(969,68725987065909),(970,1134987379439861884),(972,131951194325124),(973,963850593599782998),(974,20771398479259925756917312190813782062),(975,13909331475868269846596),(976,3481957),(977,2924897),(979,3449191),(980,1639370194458026028),(981,9335065929974743187604),(982,3481959),(983,15385147560759206117436),(986,1035908187637710950),(990,1008926177124515936),(991,1008886589873487968),(992,810728206269186100),(995,66524816048176),(996,1860053722890649650),(997,107605761594952351419375657),(998,484580037223544979833145699940831188074540),(999,15385039458423552778281),(1002,3121273),(1003,562996688168853554),(1007,1117012568181407864),(1008,37783433354955438108090450),(1010,43985162911752),(1011,544968543817842708),(1015,18790662161),(1016,13134545706772720951337),(1019,423386197889720342),(1022,222655533981702),(1023,66524816064572),(1027,4611978777144930369544),(1028,767554863252559501218871033872),(1030,210014909087809),(1034,732948758531360015135107252228),(1039,15681065584774447800361),(1040,711649014467035166),(1045,1085497268072390820),(1049,15436669071),(1051,124825354434387697194942468),(1053,180333933281288),(1055,154487222845510),(1056,197366498344998),(1057,76170591758970140204089492),(1058,9335047913926496256052),(1059,423386198426435604),(1060,227055661408321),(1061,51177428023221085793878941840464576518),(1062,53171270007003704406999214110458347561),(1063,139104864895072),(1065,549499634591449126),(1066,68725986828350),(1067,1612459097813557295),(1069,576945348160505232766885339284),(1070,1612349146651181143),(1071,609136020532996765649718132870),(1072,1697913689065660457),(1073,153937466523656),(1075,53332152950832),(1077,544989986912116756),(1082,563000535318773820),(1089,11437481281888174194710),(1095,8191327264457945768071),(1102,93091900287288364071419924),(1107,32039670540121858879045636),(1114,1720442134777831503),(1119,53332018856004),(1121,414377899525849108),(1123,414377899525832712),(1125,50583239688200),(1126,188022797295635),(1127,53332018757640),(1128,544987237797314582),(1129,8120508436),(1130,1032498819066746063026261762116),(1131,1540287703248683030),(1133,180333263233032),(1135,1116972980930379896),(1137,7121289990348714803263),(1143,1139543211909054528),(1151,1333088032240345093),(1158,208924121587804),(1162,43985028694024),(1164,623994323909329235074583462020),(1169,139104394936384),(1174,1085497268072390852),(1176,9334935305786890158132),(1178,76171182117838041390874820),(1182,175926223011871),(1183,1540287703718486098),(1184,15385147558010427047996),(1185,436900846270488598),(1186,210015110283326),(1187,210015110283295),(1188,1121523316176773159),(1189,7859209291242790887558),(1190,68916446482411162749247630),(1191,3416421),(1192,990910679572848773),(1193,423386198426435592),(1194,3800484181234002763814),(1195,1387155418836803634),(1196,169330495422517),(1197,3383639),(1198,1531279404348096532),(1199,3383607),(1200,2547993),(1201,34088417411092),(1202,549499634591768623),(1203,210015110307871),(1204,3416445),(1205,3121505),(1206,1589839396126687324),(1207,4612235516962065334364),(1208,4612235513113774637133),(1209,58337681405931764137058449),(1210,74357719601440902301991080),(1211,18791194644),(1212,8120426516),(1213,2251609936497299083896645445173292),(1214,194070111043606),(1215,188572552904726),(1216,1540282755446104086),(1217,170428463489046),(1218,15385147574503101579341),(1219,106398017173118718021640212),(1220,3383679),(1221,3137917),(1222,423386199232069654),(1223,169328817643570),(1224,169329153187890),(1225,463918594737479702),(1226,194071185047614),(1227,1067452076055625780),(1228,136897519943744),(1229,9297884160865784561694),(1230,1612349146651205702),(1231,170432422879279),(1232,3448953),(1233,2891897),(1234,1121523316177961144),(1235,3800484193329906098198),(1236,2531613),(1237,9335016377178527531072),(1238,68726725189685),(1239,18790817812),(1240,3137889),(1241,210562987049040),(1242,1544781406935744532),(1243,113950335296680393685205033),(1244,549490835948290108),(1245,3449141),(1246,121504155836510),(1247,869298644079460514),(1248,3416405),(1249,153933104447495),(1250,3514721),(1251,3579091739246523301948),(1252,9076811516241478590614),(1253,210015110414430),(1254,68916815471344631917691028),(1255,3449173),(1256,68727597703185),(1257,14094852763866106617878),(1258,3579082728199984545812),(1259,3407993),(1260,131951059804241),(1261,68010194893611054185111712),(1262,9076770979996205965462),(1263,210015110414398),(1264,207264250576934),(1265,1026940575633998021),(1266,210015110283329),(1267,3137857),(1268,66526292484127),(1269,66524816064560),(1270,495447640419844144),(1271,2629943),(1272,4706086072895540253909463344054357),(1273,10134429749),(1274,1112492474403037332),(1275,153937466523655),(1276,66524010545172),(1277,66526762221606),(1278,1134986277444886544),(1279,169328347742228),(1280,210014103388211),(1281,262470492037476332793191841836),(1282,959370087072440467),(1283,8120606761),(1284,210013231210558),(1285,563017030140936257),(1286,11438242367683734872086),(1287,3416373),(1288,137455463973027),(1289,5839167519),(1290,1139528365549494324),(1291,3514709),(1292,75264524470950088624341128),(1293,3449209),(1294,18790817797),(1295,1603340847884836949),(1296,3383655),(1297,1612349146651205673),(1298,210013029646387),(1299,563003286044246078),(1300,963862685744357416),(1301,1044961022799544429),(1302,563003285842878534),(1303,136901278269492),(1304,4564077015301645584507787325751447),(1305,35738154844198),(1306,9076820523440800456902),(1307,1035947775090065607),(1308,68725986730034),(1309,8389402677),(1310,563017031751532604),(1311,1391681012522254396),(1312,21475369020),(1313,35738154868756),(1314,68725987065921),(1315,138551351550127),(1316,8389361729),(1317,2924825),(1318,208915598639164),(1319,208915598770236),(1320,138555311251631),(1321,292768063861080086),(1322,3800484180132679155720),(1323,170428664791078),(1324,210564865859646),(1325,3449113),(1326,226503757905980),(1327,8560320698774472663204),(1328,18791604244),(1329,9076798002144061571207),(1330,262472608284849956900842233900),(1331,1121517267924459668),(1332,66525151657992),(1333,2629929),(1334,1477240606329192516),(1335,70126147164364328347664516),(1336,2535563670948496279326200072478766),(1337,292768064666255380),(1338,9076816018191838306482),(1339,1396176913755848726),(1340,153937466695700),(1341,28789866504),(1342,1387154318989631508),(1343,972895731307806868),(1344,175930249584688),(1345,13540387581146570522690),(1346,274854729019115366590001463342),(1348,3449175),(1349,56630687997972),(1350,175926222913567),(1351,3449161),(1352,2398355979150169522184),(1353,436900846270726152),(1354,1540282755714834454),(1355,153935184994309),(1356,175934544551998),(1357,14757823148216879308818),(1358,477902286077402023408285507729),(1359,623994323909329235072704127109),(1360,5132024103121443112363274215530665),(1361,8389599285),(1362,12544222866021097775172),(1363,4612235510914550038588),(1364,4612235510914415722556),(1365,169328817643556),(1366,1878069772278399036),(1367,14020088513049064382509),(1368,981897982156111924),(1369,2793801),(1370,15090882344062843797510),(1371,1603336999258464292),(1372,154486081880105),(1373,227055459901462),(1374,999917878961823879),(1375,999917878961578119),(1376,170428463489062),(1377,188022595969046),(1378,549492487162134590),(1379,84633367455000697752551444),(1380,37783433282890147018801172),(1381,1112516666678870180),(1382,188572754493532),(1383,841883855432596268745663037460),(1384,68725651284028),(1385,208915598770268),(1386,170428664815654),(1387,1531277205324841013),(1388,10134659193),(1389,8120868886),(1390,1121527164602982598),(1391,4612235516959917588540),(1392,35738289143861),(1393,14942340134597927993410),(1394,567044548113810799563835556045),(1395,1121523864994226360),(1396,35736678293512),(1397,193522435891294),(1398,226507784724574),(1399,3514697),(1400,19931496456),(1401,1585320401323008069),(1402,68727664812085),(1403,180325276237865),(1404,10331176599156310982664),(1405,1531279404817883156),(1406,1531279404817883218),(1407,186923755470933),(1408,209463743840341),(1409,4706086072895540145821421006397460),(1410,4612231013362102345748),(1411,13909259409475521249300),(1412,18790817799),(1413,1477236208819552264),(1414,8121016407),(1415,871547268379142867151990833196),(1416,153934379532305),(1417,93699942347398218380722214),(1418,180324605132841),(1419,292768064666238984),(1420,307042076550432525621565866028),(1421,8892402627796626964589),(1422,1639370194458083389),(1423,8892375584756775329955),(1424,170428664692767),(1425,1950091627557322772),(1426,14020088513049064480837),(1427,972894631259168916),(1428,436899746759098436),(1429,175930249584702),(1430,1531305793096949828),(1431,59152795997940253175832060721264664582),(1432,436895898468384788),(1433,136902151045160),(1434,4645228938148338070026940874915892),(1435,436899746759098376),(1436,2531609),(1437,169330495365156),(1438,62871263824369476659413128),(1439,1603349094557589572),(1440,1035947774888738918),(1441,180326417088529),(1442,1711498158918287452),(1443,227055459901478),(1444,14610298737421724516418),(1445,1819512527936528430),(1446,1531292598487629844),(1447,67628085788694),(1448,1878051627853185044),(1449,66525822763076),(1450,126455716831366),(1451,11275468809),(1452,1396172513494769695),(1453,193520556818517),(1454,414377900465373204),(1455,34087410778120),(1456,117661570228358),(1457,18790916104),(1458,1824111785142272006),(1459,95668787273862),(1460,70126147105802138955186309),(1461,136903425753172),(1462,125358352932996),(1463,20804157471),(1464,841883855432555732500256227348),(1465,2535563671855448907461402672087084),(1466,1121523316177813670),(1467,8523409190731657134287),(1468,1013428127954141332),(1469,9076811514592278274246),(1470,13135613059885548470292),(1471,153941761490952),(1472,1720441585491492886),(1473,68727597736021),(1474,9187586560124268249257),(1475,869298644079460476),(1476,1044962115263848510),(1477,131957435981998),(1478,33551491928950896100589612),(1479,1860043277261791270),(1480,66524815949855),(1481,68727597662268),(1482,8120336392),(1483,4464575988282216144935),(1484,68727597604924),(1485,544987237797478422),(1486,68727597678654),(1487,36573917050359472655269910),(1488,131955757473863),(1489,9076843046387410083975),(1490,3506297),(1491,262472003526792244406432153644),(1492,1535796200598241372),(1493,1022420481855627428),(1494,1022418282630906004),(1495,8892371100950437871782),(1496,62871263855894124295159943),(1497,609136322985817104540134269060),(1498,1612349146651205670),(1499,1044962115263930455),(1500,1080943079768596521),(1501,1585335794821480539),(1502,153934379515921),(1503,1135033556780195901),(1504,1135032458745126981),(1505,1022438075987951764),(1506,193520556818509),(1507,7932901679850289528979),(1508,950360688592978068),(1509,8228216242957416915008),(1510,74357498236005667501834374),(1511,180333127974920),(1512,1531277205727518788),(1513,53332421550142),(1514,4612231013362706186300),(1515,1878056576125411410),(1516,20804255763),(1517,23623114843),(1518,193520556793941),(1519,63472786966907651102848931733105393708),(1520,170429872848918),(1521,72845455396146612939251857),(1522,18790735880),(1523,963875881494421568),(1524,188022998622278),(1525,1612345298024710185),(1526,14905446628855839596585),(1527,7342691439533838475398),(1528,162730942472228),(1529,8117540287063797440645),(1530,9150589481488032718968),(1531,32038895664264827462058000),(1532,981897982156210240),(1533,210027525054511),(1534,1477236208819634217),(1535,1720568579890094159),(1536,18791718953),(1537,170428463464479),(1538,1585335794821406800),(1539,208915598762076),(1540,7748727289708029658852625431715862),(1541,1711436584052072507),(1542,208915598639163),(1543,68727597793372),(1544,1477234008789229576),(1545,9150553421901131186296),(1546,210014908588079),(1547,1860114204955779159),(1549,262470492037476332790708486148),(1550,1139528366354800704),(1551,940944446718709452741915803692),(1552,37480722203628425615786028),(1553,51509735027119074660946957828498800644),(1554,563003285909987388),(1555,463906498968625160),(1556,1477240606530576454),(1557,6936846556150277352341345514569732),(1559,1040457421158785193),(1560,14905446628856040955950),(1561,1639378441399271473),(1562,1121523316177797284),(1563,1477234009393643528),(1564,108312969494662),(1565,131956831281231),(1566,1711436585126027349),(1567,11252991316006586122306),(1568,1139533859148005463),(1569,170427591024662),(1570,1139534413668745280),(1571,1396143375564267558),(1572,114859759342597481028878381),(1573,180326417072145),(1574,14906410421716555104297),(1575,138555311235258),(1576,1612345298024325127),(1577,1477234009930588228),(1578,153937332477957),(1579,14020088513048997437500),(1580,544996034963882006),(1581,549710667369995814319500083332),(1582,13209454080476299665487),(1583,1720443784515035223),(1584,8120352776),(1585,1008905279020638229),(1586,1603340847884836932),(1587,14611406631727425896514),(1588,11807303351597028188180),(1590,1720442134777544751),(1591,1648378493358686257),(1592,170978420686879),(1593,1333121018260463657),(1594,175926222913583),(1595,563003285909766175),(1596,5838962741),(1597,76170185763930494244798588),(1598,8120352788),(1599,10000211990),(1600,3088713),(1601,66525822746632),(1602,1720568578346590287),(1603,6308945927),(1604,139101174399028),(1605,7121258459653295325332),(1606,8412679167448890220630),(1607,72845418376549429549342860),(1608,8892371093253319286929),(1609,269902968788186869195566759980),(1610,269902968788186869195566759997),(1611,8120508438),(1612,1603338098971279396),(1613,8117526774614708363397),(1614,563016478237376571),(1615,180326685523973),(1616,1139543212379906212),(1617,14610298741271156064322),(1618,436896997308899350),(1619,549499634189058140),(1620,62870636662092569238446220),(1621,963875881762955350),(1622,1026920227353051177),(1624,15089670863666976956420),(1625,186925366026322),(1626,13209309965288424874031),(1627,1603350193599430733),(1628,170430141284405),(1629,9076798002144061571143),(1630,2990405),(1631,1080956279209861169),(1632,32988905783316),(1633,1126035161202991267),(1634,13209345994085242626116),(1635,9076870068535266394247),(1636,7674638256168252850309),(1637,881501563282706316697627066372),(1638,20871290902),(1639,1531279404817883141),(1640,66526963810396),(1641,14020088513050138124341),(1642,1842018981268070406),(1643,193520556818449),(1644,1603336999258267693),(1645,3579091739247999860758),(1646,1134999471584419880),(1647,1720441585491517462),(1648,68727597703262),(1649,609136020532996765652402487430),(1650,64683730018394713165889576),(1651,4058720597063177527318),(1652,37782510954696409709248534),(1654,8892375604550803300525),(1655,129757943210147),(1656,68727597793340),(1657,1121526065091354820),(1658,9076770979996407218326),(1659,7859128219301800099880),(1660,1121527164602982497),(1661,37480722203628425615786021),(1662,66526292459570),(1663,18445188631978360631351094354817597470),(1664,7748786737422262034443442565136444),(1665,2150170653798176453410861072367660),(1666,3579091739248268337174),(1667,563003285842878486),(1668,14020966716625669070893),(1669,68727597809726),(1670,1531276106215890964),(1671,136349106503689),(1672,188022327492678),(1673,32038895664264827327799312),(1674,1531274456545263635),(1675,18790645777),(1676,1333122117772058632),(1677,9150337241971252297848),(1678,8412372896833289756741),(1679,2547833),(1680,423386196278951956),(1681,9224480049372071608498),(1682,169328817643540),(1683,170428664791062),(1684,53332018757654),(1685,227055460081702),(1686,53332018757673),(1687,68725181521980),(1688,8389304385),(1689,132506251657280),(1690,990910679573217413),(1691,9076770979996205047879),(1692,56630687875113),(1693,33551602663459632861003820),(1694,6912925737),(1695,2150170653798360943369593620054020),(1696,12618969110135272095766),(1697,207263780880446),(1698,8523368657784919343254),(1699,436900847075991583),(1700,74357830281905344559308966),(1701,1121518367436087431),(1702,9187491977934352736390),(1703,8120705084),(1704,544994935318528068),(1705,76171588022769405683998906),(1706,218257487486985),(1707,136354542919800),(1708,1652879341253935148),(1709,98966181159044),(1710,1035951066040688711),(1711,8389320789),(1712,8120721449),(1713,208915598770273),(1714,60479649800257),(1715,18790645779),(1716,609136625549358437523493552262),(1717,8781695141198728511496),(1718,139103723774005),(1719,2251609936497372893390938084573223),(1720,972894631594926228),(1721,18790662149),(1722,8120885289),(1724,10000212009),(1725,1819630178432196649),(1726,23623114829),(1727,18791702615),(1728,175926222889001),(1729,1463706163987136516),(1730,139101174300712),(1731,139099495727144),(1732,99143871148965503710101574),(1733,32038969482772916761436166),(1734,12618072893809425375254),(1735,562985691710398486),(1736,58337681405931763667296401),(1737,1824004582758588422),(1738,954843394345041941),(1739,68010305569533958764396574),(1740,74357793388417197140459718),(1741,1121514519011033236),(1742,8302025743299115630788),(1743,81923415244853),(1744,454911396824817684),(1745,4612231004563861577748),(1746,74357239914028594649227399),(1747,74357239927539943622721671),(1748,436896997912526856),(1749,193522435891277),(1751,9187564042126802657476),(1752,9076784491345179041942),(1753,56628204453895),(1754,1013430327111753908),(1755,66527768879149),(1756,991239),(1757,2211045118801780238390740591689772),(1758,9076811514592278274198),(1759,69219231389185426411004063),(1760,990910679572979859),(1761,8855504620655411175605),(1762,8389140533),(1763,4564077015905960722182135312597124),(1764,1116991667124207624),(1765,1477237307189821447),(1766,180325276221445),(1767,262463237486290336104581316612),(1768,68725987008574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2678112 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be201fc3051115 0x1b4457783ad0706 0xd8431887dd0fb6 0x118433940c580fa) (w 0x3cc17786410826 0xc8c5c087ff0cf6 0x9dc21485fb0bae 0x26245778c4b1006)) (q (w 0x225431887d10fb6 0x33e2ce83610d12 0x82e039806d0ee9 0xcae262841909f1) (w 0xcae195853d1129 0x12221c9c0df1591 0x118631184970886 0x28bc232c4c51491))) (q (q (w 0xcac45081a91116 0x12ee39f8d888657 0x3ec3168b4f0ebd 0x141c567453d865e) (w 0x148c558461f96b6 0x42c3e0473f8a42 0x1d7e07d8ada8e8b 0x33229ec5090a79)) (q (w 0x37c6e440cd877a 0x253c59f867c8f83 0x18a44d087d30fea 0x2a1e5ee8b489343) (w 0x6341b5802908ad 0x115e1b18aa4831b 0xea2064c58f0191 0x141c20d86790806)))) (q (q (q (w 0x141c20d852a8cf3 0x36dc109855c954b 0x18a43e9894f1116 0x38c45384528427) (w 0x2b3e1cd8d449593 0x33c56dc68b1115 0xeea067c89f132e 0x2f6403982e91afa)) (q (w 0x55c20c8319075e 0x226c446815b0166 0x2be45a1880295f3 0x1f743ed872915de) (w 0x13fc283881b0c62 0xe0c02284fb0a12 0x2be6031805b00be 0x14bc26e868b1145))) (q (q (w 0x222c44f827515f2 0x2cfe3ba8c6695f3 0x206c01580b90a12 0x2cc0ad88d30b02) (w 0x108c44f880304f2 0x2bbc1d783ad0832 0x18c43ee87db0da2 0x222c57c886f00fa)) (q (w 0xe0c022889b111a 0x2a4a015c05b00be 0x123c246838309f6 0x13ec5758a2e891f) (w 0x26244f24a93912a 0x1a3c5178a930f16 0x189c0d4888b113e 0x13dc0274a9389f6))))) (q (q (q (q (w 0x5bc060835a95f3 0xdfa060c4611a96 0x119469a4b43819a 0x110c41c8a930182) (w 0x189c0d4888b145e 0x222c5248a2e9527 0x11ac26286270352 0x2282549c4431526)) (q (w 0x26f627d8a93137a 0x225428e84ed1561 0x1d124dec4b3137a 0x49c5e34745821a) (w 0x110c4de846a824f 0x228c0678844937b 0xac1cf40cf8a9e 0x206c3a284130916))) (q (q (w 0x175c19b89cb0a12 0x9dc2ce85fb0d32 0x227c32a88951142 0x200c0678ad30b6e) (w 0xdec0628c4b10de 0xd8454988a1001a 0x3644a832b098a 0x142440d815b007d)) (q (w 0x2134297402b8a5e 0x824445886f05ae 0x904138827904ee 0xf4015894d016a) (w 0x312c1bf8803006e 0xd8441c889b111a 0x227c10b85b91726 0xae44b8b9315a6)))) (q (q (q (w 0x56c63282131841 0x26464880ad1132 0x14bc44f85091036 0x211427c8bdb083e) (w 0xdfc401802b1146 0x3444b8c4b154a 0x1ce444684c50656 0x1f4c4b4894f0fba)) (q (w 0x271457787d11312 0x26f444a86310fb6 0x11ac1b08a931142 0xa146b7400d8886) (w 0x1bac68582c1058a 0x11b2015c52f09fe 0x227a006c443001a 0x2e4c182888b0d2a))) (q (q (w 0x2a4c45087ab1146 0x11ac00684c50886 0x362218d710886 0x226c44680f30055) (w 0x1f6c4e287dd0e52 0x1dc444c403f8c52 0x13ec01f848d0c4a 0x27142978bff17b6)) (q (w 0x1f6c17c830b1312 0x190c3148b930fa2 0x13b427988951146 0x110c44d888d098a) (w 0xfe1e88a931142 0x2e342e085490c8d 0x189468584411132 0x1c0c37587b701ee)))))) (q (q (q (q (q (w 0x13fc571802b091a 0x2b4c297821709f6 0x1134239889b111a 0x25a43ee87290886) (w 0x1f6c4e287d10fa6 0x2e4c54988a10c52 0x2b654988a109ba 0x227c13b8a610295)) (q (w 0x234c62d886f019a 0x312c40180ef0026 0x1f743ed86d115de 0xd841f383ef0c52) (w 0x20e444a84691a6a 0x34454988a10886 0x31601f83bd001a 0x2682066c1611679))) (q (q (w 0x2e441938b9d1866 0x33e3db88971116 0x33c03c80cd1005 0x1b4039886f0d56) (w 0x13ec53d806900fa 0x2dc6e38c5b1036 0xf9c1f780ef0026 0x20e444683610082)) (q (w 0x11a41e883bd01a2 0xfc0068a931142 0x110c1de80c5166a 0x2a4c4508ba50782) (w 0x2a4c63e88a08027 0x3400980f301a2 0x1cc1378b488027 0x2ac41fb8d7d007f)))) (q (q (q (w 0x2b2020c89b111a 0x228c2838ad307ae 0x1314422852f09f2 0x1041e387d312d2) (w 0x1f74368811f01e6 0x2f6c00680d118fa 0x228431887db138a 0x130a056c0131526)) (q (w 0x104056846917de 0x20e4245848d0c16 0x27145ed80130886 0x1f74368811f0fb6) (w 0x34463e80f30c62 0x343718a931142 0x3d40398b3e8083 0x10427d873f1036))) (q (q (w 0x271463e811f008e 0x18c43ee87db0da2 0x2a4c450889b111a 0x106009800d01a2) (w 0x2b628c851d1561 0x2de06889791141 0x200c0ae803913b5 0x1044203806900f2)) (q (w 0x31fc079848b023e 0x206c31887dd0da2 0x2ac406888a1016e 0x2254056800d1526) (w 0x22546da80130082 0x3554651400d8082 0x31f46be811f0a66 0x1f74368889b111a))))) (q (q (q (q (w 0x228431887db138a 0x3424a8895092e 0x31f401f811e8027 0x1b4444d888d17b6) (w 0x18c43ed89c50fba 0x106c20f84971142 0x3424a88950026 0x353c107833e8027)) (q (w 0x1f7439c8323173e 0x328c633403f8c62 0x34c6be87750083 0x22346b9811d00da) (w 0x27143ee86d11136 0x225400986310fb6 0x3424b88a1092a 0x2de0948bc6815b))) (q (q (w 0x2234062c26f1945 0x2b408984791136 0x18c43ed8aef138a 0x228424a88950026) (w 0x1cea066c00d092e 0x13143ba8053179e 0x226c446852f18ce 0x3340068495112a)) (q (w 0x44c05c80d101b6 0x1f6c57789c5015a 0x125c45080130c62 0x9bc08e400d801a) (w 0x2b63ba801380da 0x31f2066c0db0082 0xdec39d40cf81ee 0x34d40608a6681df)))) (q (q (q (w 0x2b5a07ac443092e 0x1ae4074821394fa 0x3a63c689c10f2e 0xdf2120c24d0bc9) (w 0x59a01ec03d07de 0x86c11f41678a06 0x32f41b9421b85c6 0xb410a85550f52)) (q (w 0x1aa43d985be805b 0xb5e18288a8847f 0x6642b382250569 0x5c46508864844b) (w 0xcae21988e685c7 0xd62171c2e310d9 0x1e621f3c5690efa 0x29a21f3c3e70336))) (q (q (w 0x138c569441180fa 0xfc425e44138b6e 0x1f743688c008883 0x554546448d8c52) (w 0x21dc048887882ab 0x7445dc88b68987 0xf3c2b245bf80fa 0x23cc04889028c8f)) (q (w 0x2e2c10086528e07 0xda43cf86308e7f 0x8b41eb8a028e8b 0x302c1a0833d0cca) (w 0x1ca417346659a12 0xb9e3e8895b0fba 0x1ae50e806b0ee9 0x197468083e11505))))))) (q (q (q (q (q (q (w 0x197c25386431726 0x25a43ee87390c86 0x18ac3e889890fa6 0x1dc66858b9d080a) (w 0x32e1b680cb0761 0x1a7c6c9843b12b9 0x1b403986e50dd2 0x1e7e564845a8763)) (q (w 0x1ea6637899f1ab1 0x1aac569836714d9 0x176c5c6870707aa 0xcec108865c86cf) (w 0xdb41d4433b8606 0x16a438583fd0b82 0xdb41d98d3a86db 0x16a438487b90e0e))) (q (q (w 0xff40658d8886db 0xdb456983d50e16 0xcb438387410d56 0x42423b8367128a) (w 0x253c21980030b52 0x1f444c487d312d2 0x10fc31487db15de 0x2b4c1eb8c288197)) (q (w 0x2bbc3e9896907aa 0x272a084c6290fb6 0xdb64a283678472 0xf5627384ed0fbd) (w 0x21921f1c21907c5 0xa34093443f963e 0xa360768b68824f 0xee223bc2cf1431)))) (q (q (q (w 0x11246d343b98b1e 0x1d063128bb28893 0x34ea11fc5a7047d 0x153438e48038b52) (w 0x50e1f681428e3b 0x1aca38bc3850e2d 0x96416346b386d2 0x206e0818d20858f)) (q (w 0x199241cc0ff1b65 0x5944554665980e 0x161411e8974908b 0x25043e9423d8bf6) (w 0x26860088798929b 0x1534617819514dd 0x2b4c18385c0937b 0x276e26a8a3c860f))) (q (q (w 0x286632284a70cbd 0x29a647c809111d1 0x1354321833b183d 0x1fcc4b487fb0e72) (w 0x47407f8cd494db 0xeec1058a6f823e 0x12a253dc5071946 0x33546b344a9883e)) (q (w 0x29bc039806d05d2 0x22e45f388a894df 0x73662381cc94fb 0xee24c7c309131d) (w 0x15346d780170732 0x51440643b98c42 0x1a7411e4a838646 0x1534312819b032a))))) (q (q (q (q (w 0x8f62c7892d1056 0x46a228c2cd08a1 0x2ea038c07101c6 0xa1430082b90676) (w 0x1ec47540e3850e 0x82c382411b8122 0x1a7607d8c608573 0xc8c16080e30589)) (q (w 0xfec4e540e38006 0xb246c84a9387fa 0x222403d88769563 0xebc1b983ac9593) (w 0xc8c17e8ae086e7 0x10dc4da88d695c3 0xc8c08187f6936b 0xb0c40f87248fef))) (q (q (w 0x253c5be46f78dee 0xdec5bc481f9382 0x183c2c88bcc963f 0x1e5c0b3460f8c32) (w 0x14ca0b3c6c70da2 0x10cc49d4b358836 0x2c48c4b3d8cc2 0x15346cc8bcd077a)) (q (w 0x2cf43bc8912967f 0x1de659e891309ae 0x6ec2c3805f04a1 0x11c17345878b1e) (w 0x2cf6318893a85cf 0x13e63a28b1909f1 0x115421c843b06a1 0xfa40464b1988b6)))) (q (q (q (w 0xfa626b88f4811b 0x33a34ec07d0d39 0x35ec35580cf8ffa 0x1f743688a1d0e72) (w 0x1bc12d4b4f8c62 0x1aac3fe870d172a 0x8dc4cf8b4b0d52 0x3fc07b87390e52)) (q (w 0xfc3ee82f30602 0x3fc5a786311a9e 0x1be001803f807e 0x2cba386c5491aa1) (w 0x2c54301814f07f2 0x253c3a8895d17fa 0x1b2436684e11382 0x1f41b4811f118e))) (q (q (w 0x133426f8424829f 0x4740298cd4933f 0xfe41dd8425177a 0x1b84577820317fa) (w 0x10443e987db1382 0x14e03e83690c62 0x23f40a7c0df029d 0xe3465b83c8965f)) (q (w 0x33543a44b4f8a92 0x464289811e8e93 0x16ec66c8a4e8a27 0x2eea5b4c969129e) (w 0x2df628187db138a 0x28521b6c50306d9 0x1f825c5c8a1001a 0x156a3f0c5b909be)))))) (q (q (q (q (q (w 0x1d3c6414b918c06 0xe1461b436586ca 0x2ece2818636974b 0x2ee617a82850279) (w 0x350223fc10308fd 0xeea5dec95f12b6 0x2b4423f8ab509ca 0x14442858305067a)) (q (w 0x226c08183230c6e 0x6a44458a2f111a 0x9c41034bc78c4e 0x9c66c98706840f) (w 0x189c0d48d311115 0x2f1c449800d1122 0x142456241a9945e 0x1b0a5e3c327145f))) (q (q (w 0x2f1a5e7c4430182 0x1e342544be78c86 0x300653783ba97df 0x29b44b48aaf0b45) (w 0x29b63db86430fe6 0x2ca25f7c6e117dd 0x324a594c41b070e 0x285c3f5865b155e)) (q (w 0xe84522879f09fe 0x190c1c3838d083e 0x168c63687069833 0x27044c48b191b26) (w 0x1e343c582f50606 0x307e3218c051552 0x30661c3838d1832 0x1ee41dd85c11879)))) (q (q (q (w 0x30b66db8a4e9853 0x200a619cb2b1115 0x30de5528b930316 0x1cc1d886031995) (w 0x30ca1d8c11f12ba 0x228450a88a3066e 0x14d2619c00d0352 0x311e26e83050cca)) (q (w 0x31ae2408d73071d 0x136429583d70cb5 0x320e3848c2898db 0x6a4448807d0f81) (w 0x27043b047c190de 0x9bc0154caf92d2 0x334427f888d1692 0x333c0d488a11136))) (q (q (w 0x141c27f888d1926 0x224426a889b19a2 0x360a015c1a91142 0x36241738075119a) (w 0x256c1c28ba50a02 0x1d63ed8aef0fa2 0x1bac54281ab02f9 0x14c626e8530974b)) (q (w 0x12040658b6900e9 0x11ec1c2841b0c06 0x4dc63685b3150a 0x140c1b68c5f16fa) (w 0x271400686431126 0x1f6c4b4895b1312 0x226c31687d30fa2 0x21bc4508895111a))))) (q (q (q (q (w 0x1d63e0844d0352 0x228a065c1a91715 0x1d63e080cb00ea 0x32e0d486091141) (w 0x223444d87610dd5 0x25a456982171382 0x276c26a862d0fa6 0x13fc0d488a10c86)) (q (w 0xaa065c0cb0a0e 0x27144e087dd0e52 0x25a456982170fb6 0x28f4006862d0fa6) (w 0x32bc0d488a10c86 0x3431687d31122 0xae0d488a1112a 0x225c359821509f1))) (q (q (w 0x11ee0d488a1111a 0x2b6a27cc4a90b89 0x13e4108821702ca 0x153c4518739111a) (w 0x2824015889f08f6 0x271455287d11312 0x18b43e987dd0fb6 0x3444881a91142)) (q (w 0x31441a84165912a 0xa1c1a8447b8172 0x11ec16282c10362 0x167449885650a8e) (w 0x114c44b899706c2 0x1d444d8afd08aa 0x229a03ac8a31122 0xea41d6841f0046)))) (q (q (q (w 0x15cc5d788988047 0x8c44b81a30706 0x1441a88b190e8a 0x10ec15f82c10cf6) (w 0x226c03a86070bfe 0x27043ee87291122 0x2a945778a210fa6 0x262450487db138a)) (q (w 0x2254006862d0fa2 0x59401581a91142 0x32244514023913e 0x225406583231116) (w 0x135c00688910046 0x8e44a800d1122 0x14c2015cb97171d 0x228c31487db138a))) (q (q (w 0x22540118893142a 0x2a1420d81a91142 0x27146368c5f0056 0x2df419689691312) (w 0x2e743e987d10fb6 0x140c446889b0c52 0x228450a88a30c86 0x225401188930352)) (q (w 0x1ce41918c328047 0x2284445862d0fba 0x8a44ba402b8352 0x163c2a680759006) (w 0x225c2eb840505ea 0x342c19d89450ee2 0x223444d864300a6 0x1b4439c83230a4e)))))))) (q (q (q (q (q (q (q (w 0x26243e989690fba 0x1894445862d0fa2 0x224421988931132 0x6a4450886f0056) (w 0x1a2445140538046 0x632029c02300a6 0x1c14372826f017e 0x181430382850d52)) (q (w 0x295c162820d04aa 0x14c0d587131a32 0xc8c446889b00fa 0x27043ee86ff0e52) (w 0x224431687d3129e 0x2284445886f0056 0x1640df402b8352 0x12c46dc827080a7))) (q (q (w 0x190c19d86d11a2e 0x1ce43e989690646 0x41205fc62d0fba 0x176c05f82370962) (w 0x228c3218d0b0676 0x8c446889b0d12 0xc8c44c802b0382 0x1f7439c87d312d2)) (q (w 0x222c00688910c5a 0x220a05fc1a91142 0x342c3ee8d430e52 0x285408188a30c5a) (w 0x2fc0d488a11126 0x2fe44588990646 0x8da065c6890045 0x2a120b2c4050f52)))) (q (q (q (w 0x7cc60584df099a 0x25142028165031b 0x1ca44b489890676 0x1f743e987d10e72) (w 0x34448862d1a16 0x228c3218b891126 0x223444d83230196 0x15bc0d488a11116)) (q (w 0x3601580bf0b2e 0x2c64015c0ff1385 0x1f743e986d11382 0x3205fc0df0c5e) (w 0x34aa006c0230d2a 0x1f7439487d114ee 0x3444f40238206 0x2ac04680b2801b))) (q (q (w 0x26fc188821b0496 0x1ca437f81cc811b 0x26fc00640cb834a 0x6a6189800c82cb) (w 0x23920dfc3db1649 0x2c3449441cd965e 0x1a5449c421b80f6 0x92e03d85031226)) (q (w 0x21b40818c7f1915 0x1cc431427180f6 0x233402a86f101b6 0x70447084811a56) (w 0x92c4ad81030ade 0x1f4436882710452 0x15603d862f0fba 0x8e317802318b1))))) (q (q (q (q (w 0x31ea02ac0550435 0x1bfc389421b81d6 0x232125c62b0fba 0x204c03480ab0076) (w 0x21b43608b11023a 0x20c407d8343170e 0xac415982210662 0x22246bc888910da)) (q (w 0x244c28f89c88077 0xadc0cc808d995a 0x21b41998331137e 0x347c60140ab88e6) (w 0x20c408680aa8443 0x88618c8d790442 0xc641108cfd1209 0x20c405589048443))) (q (q (w 0xb0460180f30206 0x88410d8d1f0632 0x222401d861104fa 0xadc2c784408077) (w 0x66c14686f301de 0x20c44828929011a 0x300c07981030356 0x32ea046c2c1057e)) (q (w 0xd8400883ad0a3a 0x2c9c235846d09ce 0x32b4489807d092a 0x2ae30e861108e6) (w 0x2ac077cd751209 0x1e5431887db15de 0x308a055c21b0516 0xb0c106832901ee)))) (q (q (q (w 0x1f40d587131a32 0x8a425e858f1252 0xadc64d8b8707e2 0x66c1bd828d0de6) (w 0x1ca437f808d0156 0x1e5400f86310fba 0x9f430d861d0516 0x86c47089330c22)) (q (w 0x12842398cac811b 0x2ae29d86271226 0x11b2077c44301dd 0x5ec02180ef0156) (w 0x2ae10d808d0566 0xc343128c4f1a45 0xa7c48240ef8562 0x92c49480ef0443))) (q (q (w 0x1e540d0844700fa 0x23415981790156 0xf3a055c21b1112 0x20c409486251ad2) (w 0x40c07d8335120a 0x92c4948c6101e6 0x111c23785610abe 0xacc0bc817b0f2a)) (q (w 0x2ac10d8889011a 0x10c39d822081df 0x23415980ef0342 0x1f4055821b1112) (w 0x369400b40439112 0x147c0ab408d8892 0x3ec418899b0136 0x2e1c0688c7d01e6)))))) (q (q (q (q (q (w 0x92c0bc82af0566 0xcdc30886251252 0x10c293803b1112 0x20c406889788077) (w 0x298c046851f1ae2 0x110c02184950076 0x271423c80408077 0x23631887db15de)) (q (w 0x24cc46980db04de 0x2ae489807d11c2 0x34c06d87750119 0x244c03e80ab18fa) (w 0x222447089330076 0x222201dc043008a 0xec021c9051aea 0x15342c78cec8077))) (q (q (w 0x222434e88308157 0xa1419482e081df 0x9bc2c041298c96 0x234c3ee80db0da2) (w 0x23603e808d0c5e 0x5ee47089331226 0x1894419834502ad 0x147c24a89c90916)) (q (w 0x1e5410d8b1e8443 0x886110810b021a 0xe0c49481ab018d 0x12344e4848b0c4a) (w 0x125428f8221123e 0x2224077804302f6 0x325c44440438076 0x3ec046899a818f)))) (q (q (q (w 0x23844998337018e 0x24ea021c8890086 0x10e02180c78d96 0x3be5d58131056d) (w 0x23a2098c4dd07d1 0x4f20bdc07b0866 0x8863b785031302 0x251433d84051925)) (q (w 0x9c61438dce8497 0xa1e6e08d350f11 0xb86482877911e9 0x1152189c57317d1) (w 0x9cc0f4433589aa 0xd0e0d586f684e7 0xd164c78b3916c5 0x2d721edca0f131d))) (q (q (w 0xf6c36443e98c0e 0xfc65c6880287b7 0x9fc06e81dd131d 0x336c2ff8ac483bb) (w 0x9fc1a144418a06 0x6bc42b823a8687 0x6be19682330bb6 0x1ec119c09111e1)) (q (w 0xb0c11883908477 0x2f82118c27f1306 0x3fc69f43918e52 0x10ec21c802707a6) (w 0x2d6c08c8535023e 0x37c0ebc1d70922 0x27043ee86d109ae 0x18b43ed89c50fa6))))) (q (q (q (q (w 0x114e11d8938888f 0x2c1a236c0dd0019 0x1314607447b81ca 0xb8402a803a891b) (w 0x46c47d403b920a 0x46e62088f680ab 0x174a0bdc17b11f1 0x153461a856706ea)) (q (w 0x17944ba44a18b22 0xd2a27cc5d303ee 0x174c1be85670336 0x6ec5b083bd126a) (w 0x25d42c2858303ee 0x16444de434b8a9a 0x14ee559845a8a63 0x157e18f8c311899))) (q (q (w 0x334a1bcc3790021 0x7ec32945618c02 0x103c6a641fb8afe 0x171604888f68b67) (w 0x22a440e8a131155 0x194425a857e8bcb 0x18264ca852e896b 0x212a328cacd0901)) (q (w 0x233403546c193ee 0x122c30c80608d97 0x1bce1ca851d16ee 0x1c2237bc10d159d) (w 0x158414e473b8606 0x1d1627188ca8ac3 0x25a439b8797188d 0x250c69b87e48ec3)))) (q (q (q (w 0x123e03e848f01e6 0x323b8c4dd1175 0x3e447347a9995a 0x279c4a247c18122) (w 0x1f2e17f87ca8fcb 0x87a425c1b71a91 0x26f4617866f006e 0xad210fc5910a9a)) (q (w 0x2a5242bc28b01d6 0x17a42b3486f89fa 0x110c24b84689117 0xdd425e80ee911b) (w 0x6542a68567186a 0x25a439b8c489123 0x224e18186c90d9e 0x16f41ce896b1af9))) (q (q (w 0x224c08e820b1692 0xc0c0f784dd01a6 0x16f618d8bb883df 0x16642a68a9f0a61) (w 0x1a8e35187428a63 0x55a3a1c9891019 0x1714473489582b6 0x15bc2eb80748b8b)) (q (w 0x1f3666c87cc80eb 0x2b1244bc1071039 0x1a6a44cc509065e 0x297c61a489b8bd2) (w 0x235417787ae913f 0xc7c40147af89aa 0xaa433948a18962 0x193427584451a46))))))) (q (q (q (q (q (q (w 0x19361b488768553 0x228e2818c1715d9 0x1ca4038c07101c5 0x1e0c39787e30d8e) (w 0xc8c0818d11177a 0x32fc5294783886e 0xc1454147e38646 0x24c645588cb8c86)) (q (w 0x24d63a98a491159 0x22224a1c3230881 0x305c0cf496b860a 0x17a46778cac833f) (w 0x165401a858508e6 0xd7c3cc835b0222 0x114431087bf0ece 0x21ec03388f6806b))) (q (q (w 0x40c65288b680cf 0x19c1ab8595191a 0xd841bd82cb081e 0x110c2388bc916c2) (w 0x3b44a884350c32 0x11441c1803517e6 0x1dbc45b40359b82 0x32b4081850308fa)) (q (w 0x165448788850223 0x183c5e48bcd0596 0x3b44a884350c32 0xd4228862117e6) (w 0x1e642ca8bcc8c1f 0x188401a860f06be 0x243a01acdc108a2 0x40c4c6460f8b2a)))) (q (q (q (w 0x21c443c83231452 0x10d4221860f0222 0xb2c2c8859508a2 0x1f46d487608223) (w 0x46436486cf0da2 0x22140018cad1a0e 0x9c45af460f9272 0xc1409e807d01b6)) (q (w 0x9c665681030006 0x183e65681030c1d 0x7d600181f504e1 0x341c0fa871703dd) (w 0x24ac30781031272 0xc45b8885195a 0x7bc07c8c8c83df 0x1bdc5a1888c83df))) (q (q (w 0x2c0fac44308c2 0x1c5c5428ca684e3 0x246c26e8d0712e2 0xcb428186431256) (w 0x40c307c5030c6a 0x7bc3438043191a 0x165422880030ade 0x18740d041ef8b22)) (q (w 0x7bc48747618d86 0x7be01a8595008a 0x9c62c8803504e2 0x35ac3b3c5d71505) (w 0x1dbe3218323060a 0x22b403e87c10ea6 0xb2c228887b11ee 0x1f0613886210c7e))))) (q (q (q (q (w 0x114464681030ba9 0x21c45d988888bab 0x188431f82cb0baa 0x17562288c8d01f2) (w 0x1f022dfc6fb0b7d 0x2c0fa82710baa 0x199c44d41f5806a 0xa9c156857f0ace)) (q (w 0x188431f82cb08d6 0xf3c1dc46678a9a 0x117c0d943b98bbe 0xab461a41b38c3a) (w 0x6cc33947c188e2 0x894104869b061e 0x11141dc87c108be 0x6ec33386150c3a))) (q (q (w 0x7d42a68add16ea 0x1884138863f0596 0x1f020d9c035002a 0x19a0ddc9a5079e) (w 0x11140dd83610baa 0xe0c01a839b0732 0x44422884350366 0x2c228845f0342)) (q (w 0xe6422281bb0c3a 0x7ba033c0350366 0x44601a81b30736 0x21ec47b883f14f1) (w 0x11c406881110baa 0x10d422281bb00ce 0xe6c1cc838308a2 0x29e2033c0350366)))) (q (q (q (w 0x44643d88f71572 0x114408881ef0ba9 0xd40d9839b0706 0x11ac068846906c2) (w 0x199c2c2411180ce 0x19c088854d0b22 0x188401a81b300ca 0x11ac15684a0806b)) (q (w 0xf3c38e844503ee 0x15341f3839900ca 0x1f0434788651b82 0x1962c88685134a) (w 0xab415381fb0941 0x22da033c9a508d6 0x25449881030fc6 0x187422f822504f6))) (q (q (w 0x102c2eb81a300ce 0x2b745ba83c70bc6 0xb2c3a980651b32 0xdd40908ba30d0a) (w 0x16441f389a50f82 0x149c6e086210a9a 0xd4347886508a2 0x19e1918a5880cb)) (q (w 0x1d4c27d88b713ca 0x35aa04ac5270d0a 0x175c442890100fa 0xc8c32183051506) (w 0x2545e788b70223 0x19434788650c76 0x114416586850ea6 0x3400580350a4e)))))) (q (q (q (q (q (w 0x114431d8110812b 0x22dc29387530d1e 0x2543cc8bf30886 0xb2c342868f1b82) (w 0x2f2204ac00d006a 0x4465f980ed12a2 0x105c39284270b7d 0x16340d1805d058a)) (q (w 0x18dc33d84fb0bae 0xe64321832300ce 0x340202ec8b70206 0x1c2c1dd87c3156a) (w 0x19ec28585110b52 0xc19180670c6e 0x19e45b81030c86 0x240402e801707a2))) (q (q (w 0x176022856f110a 0x21c20d0c305116d 0xc1445541b392d6 0x110c0d0805c8377) (w 0x240202ec619088a 0x1142b781a100ce 0x2aec4a3881c80cf 0x1f408a86c71312)) (q (w 0x1bdc56784fb01e6 0x1744328067179e 0x1d4c349876101a2 0x114434786850a4e) (w 0x22141bf83d10c42 0x4443cc805d08d2 0x25434287530d26 0xd4293868f00ca)))) (q (q (q (w 0x3422886211b82 0x149c0d08752806b 0x22da02ec68f09de 0x149c3a984c515a2) (w 0x17602e868f09de 0x172032c0171341 0x323447b405d8d26 0xc2b7860e80cf)) (q (w 0x10c04ac90f0206 0x1a444d2868708a2 0x1a4448741118596 0x22120f7c05d0343) (w 0x4440f781f5995a 0x11441658691134a 0x2aec45b411180ba 0xe45ab81150d8e))) (q (q (w 0x1054291805702c6 0x3cc3cc84fb0812 0x277406880ed0182 0x19c4033806510b6) (w 0x1a6c07c84eb09e6 0x162c228811100ba 0x18fc2ca8865134a 0x110c03340398c42)) (q (w 0x114434d803901f2 0x269401a811100ba 0x1884006863f0b2a 0x35ec683870a8073) (w 0x1cdc3cb893908f2 0x1b3c368892b0ea2 0x47445b87170d9a 0x1f40018cad0206))))) (q (q (q (q (w 0x1b1a02bc885121e 0x1f445681151576 0x1b0c0688885195a 0x13ec291810f0016) (w 0xe544ee846101e6 0x13cc03380650886 0x162c02b80f909d6 0x1144088805d0c42)) (q (w 0x11741528d228017 0x19a43368cf30ace 0x1a6c2c8854d0c42 0x2e088805d0016) (w 0x191c10482a50969 0x17842f48cef1056 0x15e055854d0b2a 0x131402b8cf91269))) (q (q (w 0x6cc568405789ee 0x67c65688711112 0x16543418057126a 0x17426280390016) (w 0x3422880350222 0xd608189428017 0x243a01cc47303e9 0x11cc0068885195a)) (q (w 0x241c656887c80af 0x1960e688f880bb 0x23c448d892b029d 0x22140058591021f) (w 0x1de2088c00d08a2 0x21dc43c814f897e 0x24020b1c8710986 0x736005869b0466)))) (q (q (q (w 0x36820f7c00b11e1 0x2cfc48d87e10792 0x24ac3c183830716 0x188426786370a16) (w 0x190c22881630006 0x73434282e1001a 0x7bc21b800b0222 0x122a0b1c901116e)) (q (w 0xde461a406180c2 0x1cfc4ba41cd8336 0xa2c225857f14a2 0x36f40e6879918b6) (w 0x188422886f310ca 0x25d20f7c54d0242 0x15fc39f86530402 0x1e6448c828b0782))) (q (q (w 0x7d63108b3f0a9a 0x7342b383c109f1 0x7bc24381f50336 0x1a6c59f86f30242) (w 0x48622886210a9a 0x484228810f1109 0x58c00681110016 0x58c2288056821f)) (q (w 0x15e087800d0d0a 0x29ec1dd841b0db9 0x4465e9800314de 0x19fc19f82571099) (w 0x1b3c4c4873703b2 0x48619180030d8e 0x4842c080f70221 0xd8c69641118646))))))))) (q (q (q (q (q (q (q (q (w 0x175c49588f10222 0x243c005805719f2 0x1144442810f0d0a 0x243a02bc8b7001a) (w 0x1a4c4d284510072 0x25403340398596 0x2694349803905c2 0x114402b82cb0d0e)) (q (w 0xf2201cc00b001a 0x133c3f0838b0a16 0x368421b87830c6e 0x239c485887b115a) (w 0x19c32188a3120e 0x15e006800305c2 0x2282030ca3500c1 0x262419d880d080a))) (q (q (w 0x1d343a5873912d2 0x1841c18b150eaa 0xda4321856f09f6 0xfe460040618646) (w 0x2a3c1018b1517fa 0x1fd436889c10dc2 0x1844f287fb0fe6 0x242c43d88ad06d2)) (q (w 0xc310875311ce 0x1cdc621833e80c3 0x1b1c367826f12be 0xeec3a08a6f003e) (w 0x141c65188191406 0x28bc18182f509f6 0x2fbc5e98ad1158a 0x222419184d50c86)))) (q (q (q (w 0x20d4440887110ee 0x11cc02e8061195a 0x1a3c005800300ae 0x11442ca86910d06) (w 0x44200fc00d0072 0x207440c88231052 0x66c1be874107a2 0x17a4679882b02e2)) (q (w 0x1a4467c85090bae 0x202a02bc4fb08a2 0xdc0798149058e 0x2742f985f5007a) (w 0x66c0e68567186a 0x13ec064854d0e82 0x22b4191887b10a2 0x1654348868f00ae))) (q (q (w 0x1d0a030c4510c42 0x16f412b86c700ea 0x3ec28a8155023a 0x1f43218061104e) (w 0x15c3a9887b115a 0x165434886830d1e 0x15e2a684510c42 0x1ef420683610e89)) (q (w 0x1c40798db100c3 0x1b444b48be5104e 0x1fec3f987390e52 0x21ec456807d13ca) (w 0x1a3c3a988e71216 0x114431086910d06 0x52a033c0570192 0x49c1ac89fd1746))))) (q (q (q (q (w 0x3cc50640718a4a 0x27142978071052a 0x1fe412c87290da2 0xc8c33f89ed0ff6) (w 0x1c469688a880e3 0x222201ec03d06c2 0x29d401e88770eb6 0x66c15682a50412)) (q (w 0x17a4679882b02e2 0x175c2f785e10bda 0x32402b806719f2 0x1a4431f86830d1e) (w 0x153422886210b2a 0x175c498403d8156 0x165434888a319f2 0x3400f803d05c2))) (q (q (w 0x15e01c86830016 0x15c47b8d5f11cd 0x1a0c00f803d05c2 0x3400580390d1e) (w 0xb144a48d108017 0x1fec3fa87291512 0x7e0818323101a 0x203400f83910ff5)) (q (w 0x127200fc1030646 0x227a01cc00b0d1e 0x2a01ec5910a9a 0x7c2f240578c7a) (w 0x175c12081571262 0x16cc031840f00be 0x14c43218b3f0696 0x1a142a085370ea6)))) (q (q (q (w 0x188424e803900ae 0xe62c8800b001a 0x2b7a00fc643003d 0x243c11e85b7060a) (w 0x126400686430646 0x29d403040578016 0x3242f082090512 0x1d4c02b890f0156)) (q (w 0x239c428854d0c42 0x3410f887b00fa 0x243a02bc00b0932 0x126445680570d06) (w 0xec201cc00b0072 0x1264487405781be 0x39a02fc6830016 0xc7c5ec8b0918aa))) (q (q (w 0x1ce439486d10962 0x1e12030c3230006 0x294c39880fb0dc2 0x200c11a822f046e) (w 0x27944068405031a 0x1fb43fd82030dda 0xc8c32180030eee 0x242c239856f038e)) (q (w 0x2c24c89070646 0x239c456805f0ea6 0x17e01c800b0932 0x22b42e2814f11ed) (w 0x1a3c480406780be 0x2440a7407186e2 0x19c03888af11f2 0x239a01cc05f0072)))))) (q (q (q (q (q (w 0xe601c88f10d1e 0xb0407186050ab5 0x1ce4394894f12d2 0x203448387fb0fe6) (w 0x190c081890b003e 0x175c6b5401f8646 0x21ec191801f00fa 0x165424b88f7115a)) (q (w 0x2c01c849b121e 0xcf423f8ab4803f 0xbbc49a84e50776 0x1954081890b0006) (w 0x18dc28585110646 0x126c24b88f7115a 0x1d9a02fc00b0072 0x3b43df8cc7060a))) (q (q (w 0x212c02f8a05043a 0x16541668643115a 0x3400580390936 0xc1453940678c42) (w 0x17c158407181a2 0xc8c033861b00e2 0x22b4006801f059a 0x243c24b88f70206)) (q (w 0x7e00580390936 0x243c00f86830ea5 0x7e00580390936 0x7a01cc54d1541) (w 0x2244005405f8342 0x19e00686910596 0xf42b384bd056d 0xe6c0fa819b0e3e)))) (q (q (q (w 0x17a01ecb3f090a 0x127200fc01f0d26 0x149c0058621007a 0x16442a68691003e) (w 0xf600682cb0d0e 0xf402fc4971201 0x7c00581c1195a 0xf6599800d0d22)) (q (w 0x175c0c78bab06ad 0x1bac558867b0662 0x196c32f85bb05de 0x26243c687eb17ba) (w 0x1db44e08a17101e 0x2fbc211841b105a 0x24ac45f889915fe 0x7c001864309aa))) (q (q (w 0x166434888650596 0x1a4449c8369001a 0x14c4478891b0d0e 0x3416586910d0e) (w 0x1a44005803d00be 0x329c1968a84807b 0x341c38b89710882 0x15bc321892b09ba)) (q (w 0xf428181030006 0x24e448d8691003e 0x1a442cc868700ce 0x2c01e8473093a) (w 0x10a02fc01f0a4e 0x127400686871146 0x149c005803d08e6 0x2c31c805f003e))))) (q (q (q (q (w 0x6544458cf8807b 0x1664006801f0a9a 0x1b1c2ca8c168087 0x17e081801f0b02) (w 0x35ec6be886f0e15 0x1e5c02f88b71256 0x1b3c368895b0e6e 0x1f42c08da90d8e)) (q (w 0x40c00f803d0006 0x21c4424801e80bf 0x34c1054067807a 0x19c3638977023a) (w 0x220408180031692 0x13f42658d0480cf 0x19c26d803480e3 0x17c438871700e2))) (q (q (w 0x17e00f803d0206 0x240434189311209 0x17c6468cf90bae 0x17e01e801f001a) (w 0x19e46783630221 0x1f4465893311ea 0x1d600f8cf90bae 0x1a0c478892b00cd)) (q (w 0x1f4005849700ea 0x11cc6568cf90bae 0x19e00f800d00be 0x2fe4104828914e9) (w 0x22dc2ef85e1081a 0x233c1b08c350332 0x33e4033883d1152 0x188403e8cad0a9a)))) (q (q (q (w 0x11cc00f803d001a 0x19e005805f092e 0x22240d986431505 0x21c467c86830bae) (w 0x9bc3c68a8680eb 0x270420f841b00e6 0x2bfc45f88cf1a52 0xc03a805d0c9a)) (q (w 0x11cc01e8527001a 0x21dc00f84d71102 0x2c02f849700ce 0x14ba02ec067110a) (w 0x1e3410583551946 0x270407b841f0f42 0x230c46389d50ee6 0x37c1b4800315f6))) (q (q (w 0x22bc353891e80bf 0x17e26b805e80cf 0x1a9c454406780ce 0x32ac482407596d6) (w 0xe946528770812b 0x1b1c3c5811d0a66 0x40c60b8503033e 0x19c03a8497012a)) (q (w 0xf400580430d06 0x10e02e8599003e 0x1cbc36381390231 0x22dc025890080cf) (w 0x246c02f8b6a8097 0x125c293869b0caa 0x1742cc80430096 0x12e005801f007a))))))) (q (q (q (q (q (q (w 0x153401c866f0939 0x149c005869b0096 0x34166803d003e 0x2e021805d0b32) (w 0x22da00fc6831201 0x1a0c005868715c2 0xf627d816e8073 0x2a021cdc51159)) (q (w 0x75a025c64315ea 0xc3678a17138a 0x9ca02ec0391266 0x22244098599059e) (w 0xe4034807d00f2 0xd8461a8bc080bf 0x22ec0bc805f119e 0x17438d89571676))) (q (q (w 0x9fc02588f509ae 0x17600580dd0072 0xe402e83450ea5 0x2b0202fc00b04fe) (w 0x7cc16f80770de2 0x1afc369812507c6 0x3fc137813b027e 0xc2406e800301f6)) (q (w 0x1c6c36d871512be 0x198c08c827f131e 0x17fc21c843b004e 0x15bc27187d708b6) (w 0x1c6c50b86cf01ba 0x1d6005827f131e 0x239c3498dc51151 0x1743a9805f00ea)))) (q (q (q (w 0x278a02ec00b0072 0x28c427384ed079e 0x18840c189c901ea 0x110c5bb868f10ca) (w 0x147c241882c80bf 0x2404347800b00be 0x9fc4c7871512be 0x17e02e868f0016)) (q (w 0x17c48786910085 0x10e01c87530016 0x10c24d849711ed 0x2b8445d404380ba) (w 0x10c02589390d22 0x1a82021c0390016 0x2c3a98939093e 0xe602181030072))) (q (q (w 0xa4423689770085 0x2c13f83db0016 0xc8c6c7400b8072 0x10e166800c8073) (w 0x1e22025c293089d 0x2dea02ec10b021a 0x81c664405f8c46 0x20045ab8c1080eb)) (q (w 0x256165800c80ef 0x339a04ec3cf08d1 0x2dc2071c5030206 0x37c24884d715e6) (w 0x28ac56940e79102 0x4462198878821f 0xdb4636818b1405 0x220443988791452))))) (q (q (q (q (w 0x1f6c4e287d11312 0x25a432d8a3d042e 0x2ccc443862d0fa6 0x1bac4a241218c86) (w 0x5265148aea824f 0x72a0a7c0df10ed 0x1ae430286030aa6 0x3943e989c10fba)) (q (w 0x36c0098c1a82ab 0x2e546aa8c7c8027 0x332404240138026 0x1a2c44441638166) (w 0x20642848aeb0307 0xe5c203816302b6 0x28da0b1c2791066 0x55c0598521085a))) (q (q (w 0x18c29e881902b6 0x9e40b1839f00b6 0x2bbc1c1883300ee 0x18e31887db138a) (w 0x39e28380e710ed 0x28a42198aeb1591 0x18c43ed89c510f2 0x319c20d80128317)) (q (w 0x2f6c3ee86d10a66 0x18c43ed89c51afa 0x2cc105883a8027 0x328c40c815b17b2) (w 0xe7c02d80130a12 0x35f403181630632 0x1ca444088730316 0x9e441989c50fba)))) (q (q (q (w 0x18c43ed8aef00ee 0x221459988870706 0x276c64a8c0e8027 0x13fc32184d50212) (w 0x220443981830a0e 0x18e4428b33110e 0x1b420f85290f3d 0x18c1b48b0b0752)) (q (w 0x1f4c4e088810a0e 0x221c31887db15de 0x306c4ae40639666 0x1b420d841f114e) (w 0x327c5858bd10752 0x175c58d416386d2 0x1a2c44489cb181e 0x163c26b852b0832))) (q (q (w 0x9e4031816310fa 0x27044408873110a 0x27143e889890fa6 0x1f6c577801300ee) (w 0x2ccc44383830c62 0x1534252864680c7 0x21cc43e8c930b1e 0x1de44285b71102)) (q (w 0x28244e58239186d 0x21cc375416389fe 0x9bc16241839102 0x60c6858a85046a) (w 0x58c5a487dd0e52 0x22043e889890ade 0x85c03b8c9f10e6 0x2a940848c0f1726)))))) (q (q (q (q (q (w 0x2bbc0318877138a 0x221c1c186310fb6 0x4841ca80131666 0x15bc3e8898902c6) (w 0x1f6c4e28013154a 0x303c5c982170c62 0x2222009cb33110e 0xcdc00980639b0e)) (q (w 0x13746c288888027 0x30b42d140138026 0x48650c866480ef 0x261a0b1c4331591) (w 0x1ba0c1c4d701be 0x4e00988711102 0x195443881b31a5d 0x63632a81b28317))) (q (q (w 0x6662e383cf1259 0xbd43638b8d0e85 0xeec5688a6f0606 0x135452284ff0a0e) (w 0x21fc440887310ee 0x2ccc43886430016 0x13c27d8a0a833f 0x2c1e883bd033e)) (q (w 0x67e59988710c86 0x27144ce8b4f0c3d 0x1b444e0894f0f4e 0x1fcc3fa87f914da) (w 0xbd45c6867b0ff6 0x135432188750606 0x13fc2838ae30646 0x67c44441c7948a)))) (q (q (q (w 0x1cdc4e28148833f 0x1e5c2808aea8293 0x1c436888931406 0x8b4081831b1afe) (w 0x13740a4833d0682 0x21c44408873031a 0x31aa0a4c8791666 0x1e2c368895b119a)) (q (w 0x341c4408aeb0f2e 0x2c43f83d10206 0x22240cf8a2910f2 0x2224599818a833f) (w 0x24f419387e48397 0x13ec14d85211032 0x2ccc438816f13ba 0x1f920e6c4430c46))) (q (q (w 0x75e49e83270a12 0x43467b80390019 0x73407981d71032 0x21dc599818d10e2) (w 0xe60cf88890396 0x4fc29a83d90291 0x2ccc068818d09ba 0x1b443cb86c90dae)) (q (w 0x526068887912ee 0x125c599818b10ed 0xe644481490072 0x2204439806d183d) (w 0x1354438800b10fe 0x30641d5406d9666 0x107c3c78a8f00da 0x21cc5f783630952))))) (q (q (q (q (w 0x21c4005887f1102 0x22241d984d51666 0x21fc43981c680db 0x2ccc43888810016) (w 0x1b643b806d1112 0x2be425985230535 0x2c4448be71032 0x67c2938b3310e2)) (q (w 0xe40368a67098a 0x1b6145800c8073 0x52632284c9154d 0x2b420c5c9c108ad) (w 0x6cc672419f85fe 0x222401c8cdd1666 0x24cc03d88ec838f 0x1ec34588f08397))) (q (q (w 0x6ac01141cd8866 0x75e06e8c688047 0x320c7c18f0019 0xacc00641ef855e) (w 0x7d6158800c83e7 0x320fbc30d0019 0xad400641fb8622 0x87615b800c840f)) (q (w 0x32075c0eb0019 0xab400640ed81da 0x896164800c843f 0x320c9c1930019) (w 0xc3c00642338512 0x6560ca800c8483 0xb420cdc19b0019 0xa4416942718522)))) (q (q (q (w 0x676148819c84e7 0x3213dcbab0019 0x23540064289975a 0x23e047800c8517) (w 0x32149c94b0019 0xa4463140d981b2 0xa9e4fa800c854b 0x32156c5cd0019)) (q (w 0xa446ad428d851a 0xac66e1800c855f 0x1b8a159ca050019 0x8f400642918522) (w 0xa1e143800c847b 0x3201dc03b0019 0x215c00640ef81de 0x86e10d800c856b))) (q (q (w 0x32055c0ab0019 0xaa400642b78f5e 0x23cc00588ea801b 0xb1e07f87468553) (w 0x19ec4a284050f09 0x1a5448042c98c86 0x2a4c36283ae8597 0xb466868784859b)) (q (w 0x2402169c07916c5 0x24441142df8d22 0x24447d430d80f6 0x110c04e430f8552) (w 0xbd439d409d892a 0x256c52d86ca8623 0x2f7a1a0c72f0e66 0x26243cb8bdb178a)))))))) (q (q (q (q (q (q (w 0x360436386d102ce 0x34c35d4167863e 0xd040b3806a868b 0x59e1a288dd125e) (w 0xd0650789690ac1 0xc8c1a5c6951151 0xcdc16b833c86af 0xb5e31687dd0e72)) (q (w 0xdc627284a70f09 0x2eda1bcc4d119fd 0x239458688eb0b2e 0x2f14542439190ee) (w 0x274c0d581a50806 0x76c4e2886f0902 0x1f443ed895b1312 0x140c08188bd11da))) (q (q (w 0xe46316839111ca 0x256c0ed8c090901 0x35d447243959312 0x2e2433b8394872f) (w 0xe6631687d10206 0x23ac2cb83571711 0xe5c4738877161a 0xd5e47288f10722)) (q (w 0x288415f860517d5 0xb5e19182d68723 0x12bc39587870a2d 0xe5e4c487c90cfa) (w 0x27221cdc0910ef1 0x2c45c862513e6 0x147c07d881c8757 0x2c21888b88763)))) (q (q (q (w 0x2b6423543b18762 0x13b41d88287159e 0x12545bb851917f2 0xec600588b90886) (w 0xece27684e717f1 0x298c1d983ab050d 0x110c24a8b770762 0x15cc58942878c4a)) (q (w 0x18440f943ab8706 0x283c4e085ce8763 0xee613e81f28767 0xf260d5832310a5) (w 0xcf418f8d810785 0xf66324893a8787 0x2a121edc1031981 0x7c44e986c50ae6))) (q (q (w 0x256c4c48d2b17d2 0x1f4419684d90992 0xc3168dd1181e 0x8a1f1c1030a06) (w 0x15f42b640238206 0x28e449d43e792d2 0x1ac069851287f3 0x256c28189d280d7)) (q (w 0x36dc6dd44079312 0x22044b58a3d149e 0x25a4321865510e6 0xc74192862d0fa6) (w 0x1954288896b067a 0x58c31687dd0e72 0x1f4c4b480768813 0x18b43ee8739067a))))) (q (q (q (q (w 0xc146438b6500ef 0x1f7436888731102 0x18b43e8895b119a 0x1a54438440b82c6) (w 0x2714575887b0816 0x58e0b1862d0fb6 0x342408e822d0571 0x131460583ff1502)) (q (w 0x34c34a846b10e2 0x1b4439c88731102 0x18c43e989690fba 0x110c06887ab1112) (w 0x1b440798119092a 0x151215cc6310fba 0x2d5c20c881902ba 0x4641d683a901f6))) (q (q (w 0x11ac23480d106c2 0x2e4c34a81b28753 0xea426284ef1112 0x1254221848b0706) (w 0x1f6c57787dd0da2 0x222215cc2b90c62 0x147c40c8689128e 0x1f444c482b909f6)) (q (w 0x293215cc8850c62 0x10240b143a98366 0x21c415c8879110a 0xae634a888482c7) (w 0x40c23e416382c6 0x2eea204ca85087a 0xd9c504440b89fe 0x1edc64986a915c6)))) (q (q (q (w 0x19642e08aa50f66 0x1dd406d8b9486cf 0x1bac5ec8db90416 0x28f45528ca3042e) (w 0x2bac5ed8d7d15a6 0x190c439888109ba 0x1f6c4e287dd0e52 0x58e0b1887b0c5a)) (q (w 0x10363188c811895 0xcdc03187d502c5 0x18c037887080c7 0x1b9c44340639102) (w 0x1a2443d416380c6 0x22245688870881f 0x20d407a81b3098a 0x58c03188871666))) (q (q (w 0x25140c68144882b 0x13ec28f8819064e 0x22245998871082a 0x221c0b1803910f6) (w 0x1a3c443414580c6 0x22120b1c88500c6 0xc5443f418d8d1e 0x2ccc43888790016)) (q (w 0x21ec0a28063110e 0xe443d406382c6 0x10dc49f40398d1e 0x221c341803910f2) (w 0x21dc50d8a890c5a 0xea20a2c88500c6 0xcdc439888116e6 0x58e444806310ee)))))) (q (q (q (w 0x190c0b184e3155d 0x21dc18e83251112 0x25144e585d900c6 0x5143f487f51112) (w 0x5143c78b5a82c7 0x58c207806310ee 0xae44384145910a 0x85c1b34163828a)) (q (w 0x13546078c6d05b2 0xae6321894513b6 0x27140b18b5b10f5 0x2ccc44386290fb6) (w 0x18c43b814510e2 0x21dc0d98b98828b 0x21ea0b1c88900c6 0x27044e286890306))) (q (w 0x1f743e987db0da2 0x21dc00588870c5a 0x51443f888500c6 0x26244e282b88307) (w 0x1f4c3e887db12d2 0x153c43988810c5a 0x18c43b800b110e 0x573))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,11438305440071300743187),(3,51177427936563469212387987540404125700),(4,1805979735667294212),(5,2040039),(6,5132058767558347808823805551616052),(8,119860593524869),(9,896308692944429096),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,139104932773974),(17,66527366406185),(21,18790645767),(22,490938544308133925),(23,128450877253388956818538501),(24,515045625780947561594479698065),(26,53332488675393),(28,9298280541962410197032),(29,76170222711481077169332276),(30,1121514519010656351),(31,66527567560769),(32,14611406631727425749058),(33,136901614182452),(37,8458066891714446257373109501206565),(38,436884902009806879),(39,9187514498681872752846),(41,126455515504777),(42,1139537163924217958),(43,7221379702755242727682440572600360),(46,7932964730244871258176),(47,9187491979034535583942),(48,130870832136730329657737257),(49,14295564328),(50,1026938377012428841),(51,1855534178129920022),(53,15091224735283946209321),(54,12013690932),(55,8121040961),(56,53332421566486),(58,596749969941091719748711989381),(59,14905532228038306570300),(61,139102516093015),(70,544993835538202665),(71,55615199933282455848132660),(72,16979255381),(74,136902151184436),(78,69219305198682468769243342),(79,544982288719904821),(81,210014103412795),(82,126035018141776923609833493),(84,180325276221481),(85,1085494519158644788),(86,1788082988123308036),(88,139104395132992),(91,8080642276071874658451),(93,262463237744544753136515039236),(95,544993835202814030),(96,75263823593770421912248452),(98,32040113316021723254153220),(99,138551418126456),(100,1085494519158989007),(101,1950086129596571684),(102,871594416375427372147363979282),(103,1824024373967872006),(108,1112492474402897972),(113,60479649841239),(115,871612556682706493772672000040),(116,1589824000480477237),(117,117107988783156),(118,117107988668468),(119,574473397238435683150463270964),(120,761166616981053492),(122,9187478468785342161058),(124,1139536064345866327),(128,139104932986944),(130,32038674262801896899411984),(131,712735),(132,68727597539398),(135,114856513184088545465180252),(136,963862687354888232),(139,1134986279256858705),(141,1139533865389334624),(144,63144820480370397701593158669165928508),(147,7748189985644762060056957815373868),(148,229252201406490),(149,1139548160517439581),(150,53332153114644),(151,8120426513),(152,138552692973661),(153,55531041890345),(155,25636356155),(156,1441203012411834389),(158,292768064666484758),(161,72846340956972236466946222),(162,92365889716264),(163,1585335794821480533),(164,563003286044237884),(165,67405289081771194986889352),(166,68727597678657),(167,116559507161109),(168,9335137996365948010660),(169,67102467322050530428240014),(170,1697912591500353589),(177,1135012670488911912),(178,869298643609600052),(179,982999349021063523815769251881),(180,216060880781411),(181,544995484805759053),(182,1139534415213011092),(183,1121518367436087446),(187,127558718431395),(189,1139536064412590180),(190,13909308957866978517030),(191,56630687875110),(193,139099495972904),(194,11363649248705133297709),(196,32947139744644019507281964),(197,1878054376632369229),(198,136904298528808),(199,95119098552372),(201,92919806599220),(202,125905424130100),(204,76473450461726245939486926),(205,125905155432500),(206,774711505958502453),(207,68725651284021),(208,136904231624800),(212,139101174472756),(214,13208332681418425835527),(215,15681344921750932439087),(217,1135012670488420392),(221,963875881762865213),(222,66526963794007),(223,1711436586065436741),(225,216195324652470280),(226,886464203846024866999950450725),(227,1135044006570106920),(228,210013029670971),(229,558512881428783188),(230,139101173915735),(234,5054970872884585742356),(235,1441321209911746605),(236,25636487227),(237,1860038328989302806),(238,8389320757),(247,846777896962129972),(248,25636462686),(249,828760198978109492),(250,846777896961998900),(251,106115557187636),(252,1135012671562997812),(253,106115557072948),(254,1139534415213011077),(257,1531292599561445461),(259,846774597487591476),(260,102266259734690),(261,218257487446025),(265,102770058298488782059905044),(269,9298118361792853803060),(270,846777896022474804),(271,101715899752500),(272,3579060199205523390486),(274,106115288604724),(275,68725986828348),(280,51509735027119074660960467526392889348),(281,12550823988),(283,21475369008),(285,139104328032343),(286,596759038729724023150615363636),(287,4575283477618826264620),(288,139100906020916),(289,1139547061274452055),(293,519972228317351986096842500730718748393516),(306,869296994543485073),(307,32039854985043497655115782),(311,218257487486980),(312,105565532782645),(313,136352328261685),(317,1022420481855488052),(321,8120868905),(323,8523409190181766955072),(324,1022418281489924148),(325,1032498819066385770107799896116),(326,8560320691626237272116),(327,563003285440045109),(328,10000326709),(329,7859209280796557885492),(330,69823657410009289765077124),(332,27807507699143586621849612),(333,981897982156013608),(335,8120885256),(337,292766964349321224),(338,1008859098793811989),(339,1112492474402766900),(340,116556286443604),(341,66527634972710),(342,74659729681894428019818548),(343,83023128199221),(344,8855504620655411175476),(345,959370087072161844),(346,959370085729984564),(347,1032497607963850357529677168692),(348,69823915448204057199231016),(355,153934379515911),(356,63473172362402495258932434535149191198),(357,123709421002838),(358,1720555385951739912),(360,462801633230767016998571444031535125348372),(361,18790916113),(363,954831848600141889),(365,170428396429350),(367,136903560536150),(368,138552828133500),(369,127008962273404),(370,72846340682231216505757705),(371,207263780380679),(372,1842008532686258180),(373,31133566403653505653219348),(374,8389599297),(379,1387177408666705956),(387,940944446718709452741915803701),(390,1139497575264215070),(391,9335088446873300566118),(392,15089999660526313381934),(393,12618072902607330533415),(394,56631359103041),(395,208923115102300),(399,175926222905385),(400,193522435891280),(405,1008922872884494423),(408,869299742987010207),(410,12544348973407935283220),(413,114859759342613973703311405),(416,126035128867268016761905172),(417,463926290513469462),(418,6308945939),(421,1085491219482181696),(423,80273342496835),(424,32039855016569794759639046),(426,195720251220053),(427,117661972242516),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(434,114861087508186733451255816),(438,1720443783642538031),(440,2535563672762512274618839613325342),(441,99143871148965503038455812),(444,170159628649101210092318668321037805436958),(446,116561924366468),(447,125358017388676),(448,125358554259588),(455,262474421489161483201370275844),(456,124833028320445410897633318),(457,4612235508165301149756),(458,15238055566997541543958),(459,562166742868239913248967655128331230363666),(460,1044962115264045143),(461,8322211925),(462,1711436585126035516),(463,126457663250566),(469,767589927709886157148872302654),(472,1112490274037334068),(473,15384998935372755279892),(474,139104865493112),(475,51681409073190),(476,828752501322186803),(477,15053020595190753755202),(479,923326993851793540),(481,6490633543660572011995914073243689),(482,932334193106534532),(484,549499634591473705),(485,986377388634980484),(486,10773132750418941878293),(487,1031444175731146949),(490,9150598491986426708088),(492,9298275971834409836597),(493,47832782774292),(497,563016481123344471),(498,126034501605920164077404172),(499,1032512118911036379212284657724),(500,414377898384998420),(504,274849892430330135542183084076),(506,8560320669084906791044),(508,9298275971834409558066),(511,68727597441086),(515,1860047125753815062),(516,56826748429745278307335343205478055982),(517,193522435891291),(518,66526963597329),(519,1139543208150958120),(520,66525151658025),(521,208923115102293),(530,262472305868950137102397882384),(536,8120606742),(537,8120885333),(543,1044941228771451043),(544,436899747228794902),(547,544993835538358338),(548,9076811514592278274183),(553,131949717823575),(556,27808430166961558508437516),(562,14832083009),(570,15238055566999353483329),(571,9187564022331767816328),(573,1697907642758242340),(581,999917878962077846),(582,121504424468588),(583,74356907868128911886516265),(584,186923486978116),(596,193520556744781),(597,163422896224259110650398244873),(598,1585320401255923739),(600,175930249584699),(603,72846304058987637320040653),(604,170430141308981),(605,119997989111270446650196038),(606,1135039063399170237),(608,1387177409069359124),(609,1139528367697362984),(611,123314344747336099095494722),(634,138553499295956),(635,138553499295951),(646,188022595969055),(653,68010158000121807321170079),(668,463922443028152367),(669,1481734860644581396),(670,8120967199),(671,262474118076930293647676858374),(673,68727597809758),(677,262472608284849956897687650308),(685,1603336999258103813),(687,14906410421716555046953),(689,1117019159478853673),(701,15237506057473788264511),(704,18790817814),(707,596759038545247553771170816135),(721,1819512527936544812),(722,139104932888676),(727,15238055566999353483326),(728,1612356293946564646),(730,1585335794821341201),(734,68723839295510),(737,1639378441399271468),(744,153937332576278),(745,1135039063399170220),(750,1648378493358686254),(755,131407076245678),(757,68727597678623),(764,1612345298024652847),(772,495449291633688638),(793,15053034108739421585474),(794,563001636306796566),(803,71335183677961896652873934),(804,68725987008565),(806,954855486757838888),(808,3579091739247999762454),(816,138555177050236),(821,68725315903529),(826,1044962114592628775),(828,14094789720068594458692),(832,1135043453593067613),(846,8120508447),(847,1751936540138848260),(848,1135044011469275200),(849,252565762797351157964002607108),(850,2550390792),(851,8389402689),(852,1751958533056086060),(853,1823994134176776196),(854,74357461301979076927676551),(855,1711436584052219964),(856,15385147558008749203476),(857,1878056576125411364),(858,14352044320389790793794),(859,1333121018596024361),(860,3547445),(864,419274401176634167214013700959865403719700),(866,210015110160455),(871,3514649),(872,3547417),(878,495449291633590334),(879,153937466613780),(880,1878069770868924493),(883,139104932397096),(885,32039854985043497655459884),(886,14020088513049668362285),(887,3252519),(892,292768063861104678),(893,3481897),(895,3547433),(896,14499618272979467206722),(897,1139547059529613432),(898,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(901,14942340130748496445506),(902,544994935452770372),(905,162734633459748),(908,9335137994716478775460),(911,8560320698774942154901),(913,20804059167),(916,3547447),(918,170428463538214),(924,3547457),(928,69823657410009289765150852),(932,252565763055637102945328340998),(935,14021128846212858519629),(936,3481929),(937,138555176222816),(939,14021128846212858257453),(940,1878099459092267090),(942,3285359),(943,8120868895),(945,80273342496875),(946,1711436585125814331),(948,1026900988382969956),(949,954843394345042004),(951,8560329650440470274056),(954,1787965337157812228),(958,8560320698775009263749),(960,14094753691269427855407),(962,2150173131189928875084353894891550),(964,864771401797632064),(969,68725987065909),(970,1134987379439861884),(972,131951194325124),(973,963850593599782998),(974,20771398479259925756917312190813782062),(976,3481957),(977,2924897),(980,1026874047126208553),(982,3481959),(986,1035908187637710950),(990,1008926177124515936),(991,1008886589873487968),(995,66524816048176),(996,1860053722890649650),(997,881506399871442001552139001897),(998,484580037223544979833145699940831389499438),(999,15385039458423552778281),(1007,1117012568181407864),(1011,544968543817842708),(1015,18790662161),(1016,13134545706772720951337),(1019,51682885509161),(1022,222655533981702),(1023,66524816064572),(1025,4095636594410358423596),(1027,4611978777144930369544),(1028,767554863252559501218871033872),(1030,210014909087809),(1034,732948758531360015135107252228),(1037,51682885287956),(1039,1878056575655247892),(1040,711649014467035166),(1045,1085497268072390820),(1049,15436669071),(1051,124825354434387697194942468),(1052,6912622599),(1056,197366498344998),(1057,76170591758970140204089492),(1058,11806880083053258440752),(1059,423386198426435604),(1063,139104864895072),(1065,549499634591449126),(1066,68725986828350),(1070,1612349146651181143),(1071,609136020532996765649718132870),(1072,1697913689065660457),(1073,153937466523656),(1075,53332152950832),(1077,544989986912116756),(1089,11437481281888174194710),(1094,1121517267924459716),(1095,8191327264457945768071),(1098,67102504287595721525436558),(1099,105563720179776),(1100,67076719607839),(1102,93091900287288364071419924),(1105,1044962115532365911),(1107,32039670540121858879045636),(1114,1720442134777831503),(1119,53332018856004),(1123,414377899525832712),(1127,53332018757640),(1128,544987237797314582),(1129,8120508436),(1131,1540287703248683030),(1133,180333263233032),(1135,1116972980930379896),(1137,7121289990348714803263),(1143,1139543211909054528),(1151,1333088032240345093),(1158,208924121587804),(1162,43985028694024),(1169,139104394936384),(1174,1085497268072390852),(1182,175926223011871),(1184,15385147558010427047996),(1186,210015110283326),(1187,210015110283295),(1190,13909408032113662918716),(1191,3416421),(1193,423386198426435592),(1194,3800484181234002763814),(1196,169330495422517),(1197,3383639),(1198,1531279404348096532),(1199,3383607),(1200,2547993),(1201,34088417411092),(1202,549499634591768623),(1203,210015110307871),(1204,3416445),(1205,1134999469436674088),(1206,1589839396126687324),(1207,4612235516962065334364),(1208,4612235513113774637133),(1209,58337681405931764137058449),(1213,2251609936497299083896645445173292),(1214,194070111043606),(1215,188572552904726),(1217,170428463489046),(1218,15385147574503101579341),(1219,106398017173118718021640212),(1220,3383679),(1221,3137917),(1224,169329153187890),(1225,463918594737479702),(1228,136897519943744),(1230,1612349146651205702),(1231,2535563672762438451610998977085456),(1233,2891897),(1235,3800484193329906098198),(1236,2531613),(1237,9335016377178527531072),(1238,68726725189685),(1239,18790817812),(1240,3137889),(1241,210562987049040),(1242,3800421139085556629524),(1243,113950335296680393685205033),(1244,549490835948290108),(1245,3449141),(1248,3416405),(1250,3514721),(1251,3579091739246523301948),(1252,9076811516241478590614),(1253,210015110414430),(1254,68916815471344631917691028),(1255,3449173),(1256,68727597703185),(1258,3579082728199984545812),(1259,3407993),(1260,131951059804241),(1261,4612235524108890841148),(1262,9076770979996205965462),(1263,210015110414398),(1264,207264250576934),(1265,1026940575633998021),(1266,210015110283329),(1268,66526292484127),(1269,66524816064560),(1271,2629943),(1272,4706086072895540253909463344054357),(1276,66524010545172),(1277,66526762221606),(1279,169328347742228),(1280,210014103388211),(1281,262470492037476332793191841836),(1283,8120606761),(1284,210013231210558),(1287,3416373),(1288,137455463973027),(1291,3514709),(1292,1711436584253612092),(1294,18790817797),(1295,1603340847884836949),(1296,3383655),(1297,1612349146651205673),(1298,210013029646387),(1299,563003286044246078),(1302,563003285842878534),(1305,35738154844198),(1308,68725986730034),(1309,8389402677),(1310,563017031751532604),(1311,1391681012522254396),(1312,21475369020),(1313,35738154868756),(1315,138551351550127),(1317,2924825),(1318,208915598639164),(1319,208915598770236),(1321,292768063861080086),(1322,3800484180132679155720),(1323,170428664791078),(1325,3449113),(1326,226503757905980),(1328,18791604244),(1329,9076798002144061571207),(1330,262472608284849956900842233900),(1331,1121517267924459668),(1332,1139536064413335652),(1333,2629929),(1335,224868919058498),(1336,2535563670948496279326200072478766),(1338,9076816018191838306482),(1340,153937466695700),(1342,1117010369560707136),(1343,972895731307806868),(1345,67077591801916),(1346,274854729019115366590001463342),(1349,56630687997972),(1350,175926222913567),(1352,2398355979150169522184),(1353,210015110176847),(1355,153935184994309),(1356,175934544551998),(1357,14757823148216879308818),(1358,477902286077402023408285507729),(1361,8389599285),(1362,193520556802127),(1363,4612235510914550038588),(1364,4612235510914415722556),(1365,169328817643556),(1366,1878069772278399036),(1371,1603336999258464292),(1373,227055459901462),(1374,999917878961823879),(1375,999917878961578119),(1376,170428463489062),(1377,188022595969046),(1378,549492487162134590),(1379,84633367455000697752551444),(1381,1112516666678870180),(1384,68725651284028),(1385,208915598770268),(1386,170428664815654),(1387,1531277205324841013),(1391,4612235516959917588540),(1392,532533),(1393,14942340134597927993410),(1394,567044548113810799563835556045),(1395,1121523864994226360),(1396,35736678293512),(1397,193522435891294),(1398,226507784724574),(1399,3514697),(1400,19931496456),(1403,180325276237865),(1405,1531279404817883156),(1407,186923755470933),(1408,209463743840341),(1409,4706086072895540145821421006397460),(1410,4612231013362102345748),(1412,18790817799),(1413,1477236208819552264),(1414,8121016407),(1415,871547268379142867151990833196),(1419,292768064666238984),(1420,102762605791365006471888902),(1422,1639370194458083389),(1424,170428664692767),(1425,1950091627557322772),(1428,463924094107770948),(1429,175930249584702),(1430,1531305793096949828),(1432,436895898468384788),(1433,136902151045160),(1434,193520556818511),(1435,436899746759098376),(1438,206725099487356),(1440,1035947774888738918),(1442,1711498158918287452),(1443,227055459901478),(1444,14610298737421724516418),(1445,1819512527936528430),(1446,1531292598487629844),(1448,1878051627853185044),(1449,66525822763076),(1450,126455716831366),(1452,1396172513494769695),(1453,193520556818517),(1455,34087410778120),(1458,1824111785142272006),(1459,95668787273862),(1460,1878069770869030957),(1461,136903425753172),(1462,125358352932996),(1463,20804157471),(1467,8523409190731657134287),(1468,1013428127954141332),(1469,9076811514592278274246),(1471,153941761490952),(1472,1720441585491492886),(1473,68727597736021),(1474,9187586560124268249257),(1478,33551491928950896100589612),(1480,1603336998251470853),(1481,68727597662268),(1482,8120336392),(1484,68727597604924),(1485,544987237797478422),(1486,68727597678654),(1487,36573917050359472655269910),(1488,131955757473863),(1489,9076843046387410083975),(1490,513164254505402227689227135798521025118249),(1491,262472003526792244406432153644),(1492,1535796200598241372),(1496,62871263855894124295159943),(1497,68725987008577),(1498,1612349146651205670),(1502,1860034479557951510),(1503,1135033556780195901),(1505,1022438075987951764),(1506,193520556818509),(1507,549492487027695647),(1509,8228216242957416915008),(1512,1531277205727518788),(1513,53332421550142),(1514,4612231013362706186300),(1515,1878056576125411410),(1516,20804255763),(1517,23623114843),(1518,193520556793941),(1519,63472786966907651102848931733105393708),(1521,72845455396146612939251857),(1522,18790735880),(1524,188022998622278),(1525,1612345298024710185),(1526,14905446628855839596585),(1527,563005485268770893),(1528,162730942472228),(1530,9150589481488032718968),(1531,32038895664264827462058000),(1533,210027525054511),(1535,1720568579890094159),(1536,84628718488138369597014082),(1537,170428463464479),(1538,1585335794821406800),(1539,208915598762076),(1542,208915598639163),(1543,68727597793372),(1545,9150553421901131186296),(1546,210014908588079),(1547,1860114204955779159),(1550,1139528366354800704),(1552,37480722203628425615786028),(1554,563003285909987388),(1555,463906498968625160),(1556,67798335410197147198151780023988142124),(1557,6936846556150277352341345514569732),(1560,14905446628856040955950),(1564,108312969494662),(1565,131956831281231),(1566,1711436585126027349),(1567,11252991316006586122306),(1568,1139533859148005463),(1569,170427591024662),(1570,1139534413668745280),(1573,180326417072145),(1574,14906410421716555104297),(1575,138555311235258),(1577,1477234009930588228),(1578,153937332477957),(1579,14020088513048997437500),(1582,13209454080476299665487),(1583,1720443784515035223),(1584,8120352776),(1586,1603340847884836932),(1587,14611406631727425896514),(1590,114860939934234693262360653),(1591,1648378493358686257),(1592,170978420686879),(1593,1333121018260463657),(1594,175926222913583),(1595,563003285909766175),(1596,5838962741),(1598,8120352788),(1601,517249969057443635462329367471221132083244),(1602,1720568578346590287),(1603,6308945927),(1607,72845418376549429549342860),(1608,8892371093253319286929),(1609,269902968788186869195566759980),(1612,1603338098971279396),(1614,563016478237376571),(1616,1139543212379906212),(1617,14610298741271156064322),(1619,549499634189058140),(1620,62870636662092569238446220),(1624,15089670863666976956420),(1625,186925366026322),(1626,13209309965288424874031),(1627,1603350193599430733),(1628,170430141284405),(1633,1126035161202991267),(1634,13209345994085242626116),(1638,20871290902),(1639,1531279404817883141),(1640,66526963810396),(1642,1842018981268070406),(1643,193520556818449),(1647,1720441585491517462),(1648,68727597703262),(1649,609136020532996765652402487430),(1652,37782510954696409709248534),(1655,129757943210147),(1656,68727597793340),(1658,9076770979996407218326),(1661,37480722203628425615786021),(1665,2150170653798176453410861072367660),(1667,563003285842878486),(1669,68727597809726),(1671,136349106503689),(1672,188022327492678),(1673,32038895664264827327799312),(1674,1531274456545263635),(1675,18790645777),(1676,1333122117772058632),(1677,9150337241971252297848),(1678,8412372896833289756741),(1682,169328817643540),(1683,170428664791062),(1688,8389304385),(1689,132506251657280),(1690,990910679573217413),(1692,56630687875113),(1694,6912925737),(1697,207263780880446),(1699,436900847075991583),(1700,74357830281905344559308966),(1703,8120705084),(1705,76171588022769405683998906),(1707,136354542919800),(1710,1035951066040688711),(1711,8389320789),(1712,8120721449),(1713,208915598770273),(1714,60479649800257),(1718,139103723774005),(1721,18790662149),(1722,8120885289),(1725,1819630178432196649),(1726,23623114829),(1727,18791702615),(1728,175926222889001),(1731,139099495727144),(1733,32038969482772916761436166),(1734,12618072893809425375254),(1737,1824004582758588422),(1738,954843394345041941),(1739,68010305569533958764396574),(1741,1121514519011033236),(1742,8302025743299115630788),(1743,81923415244853),(1745,4612231004563861577748),(1749,193522435891277),(1752,9076784491345179041942),(1756,991239),(1759,69219231389185426411004063),(1762,8389140533),(1765,1477237307189821447),(1766,180325276221445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2678112 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222415c869510f5 0x51443f88850306 0x2c0a688868573 0x53415c8870829b) (w 0x51443f81831112 0x39444e847a828b 0xe7a0a6c7dd0d72 0x188c24c805f0892)) (q (w 0xe6341803880bf 0x19040c1ca990ce5 0x1f7439c83230cf6 0x221c31487d11312) (w 0x128c00984888573 0x182c293888700c6 0x19dc0c184fb0c2a 0x18a43ee87390572))) (q (q (w 0xe40a28d87110e 0x221420788850b8e 0x221c34a81628027 0x58e00988850072) (w 0x303c10b84a91925 0x13fc28384d513b6 0x190c31487db138a 0x62420280a28307)) (q (w 0x58c43d40a39926 0x221c00988890306 0x21cc44088850072 0x5142a7806310ee) (w 0x305411585b08027 0x39e03180e68073 0x18c43b80130221 0x6cc27183928223)))) (q (q (q (w 0x4444438b330c86 0x4c43c84c30736 0x17a009c06310ee 0xeba02fc00b078e) (w 0x1b1454987050416 0xd8c12586eb065a 0x2d3422d843b0872 0xbe44e0898915de)) (q (w 0x1f4c3e887db0616 0x2c14321862d147a 0x13142a788731102 0x21dc0c688870026) (w 0x18c43b80df00c6 0x21dc44080be8223 0x13a414d83f700c6 0x221c088888909e2))) (q (q (w 0x2fe00984c5031a 0x14656080511305 0x195403184f50025 0x22042234013817e) (w 0x221c05f887b10e6 0x2224373806310ee 0x39c5ad40138026 0xbfc09040bf938a)) (q (w 0x2cb410340e787f6 0xa414b8cb08223 0x1acc5e8845b0776 0x16e42dd87d31382) (w 0x303c5c98aa50c62 0x71c26a88871346 0x193443988811112 0x18c43b801310fa))))) (q (q (q (q (w 0x1b145498b528243 0x58e32c845a828b 0x53a0c1cd5f0735 0x854587414f80c6) (w 0x1e843c68a1f156e 0x27543b989c1083e 0x1954594814f15f6 0x63443d81c709ae)) (q (w 0x18c43b88730c9a 0x21f4005887f0a92 0x1b4405f40138026 0x221a05fc7dd0fb6) (w 0x21ea0a7c01313ae 0x21c46c386950242 0x22244b58b988243 0x221c03188770d12))) (q (q (w 0x18b2090c1210026 0x27040098887017e 0x21dc090887b029e 0x2d02009c88500c6) (w 0x1f7a031c7df0016 0xd5448b40bf8a32 0x22ac01f89028243 0x1a2411d414f91fa)) (q (w 0x15a0c6c6850e06 0x27043ee86d10006 0x1c0c31487d3129e 0x63453488e506d2) (w 0x53a02bc6850382 0x15c121868d0006 0x211a02bc6890d0a 0x40c4c9414f8206)))) (q (q (q (w 0x31145708056831b 0x30c43ff41b38d1a 0x23f40018bd90d56 0x1a3417e8c1c838f) (w 0x8ac02881c68477 0x38456a88450646 0x307413f823b0fce 0x1f7439487390d1a)) (q (w 0x14602b81b30c5e 0x35402a831b0461 0xc6b681031972 0x61c04886550396) (w 0x6143948d251556 0x9fc31787dd0d72 0x14417e868d183a 0x15c0d9817b183a))) (q (q (w 0x1a1448140518d1a 0x34f4187405781f2 0x15c38180650016 0x240202bc0510026) (w 0x4c02b8d750d12 0x344521405180a2 0x2a5c355855e80af 0x20403f88de80cb)) (q (w 0x109425d407f8026 0x191462b40919692 0x61613f899082f7 0x61e07b80ff0d3d) (w 0x1c4a0d9c3e91a4d 0x1020e3c07d15e2 0x4646be807304de 0x10636789c5023e)))))) (q (q (q (q (q (w 0x31d2115c94d0c59 0xeec03b8311182a 0x190c2da840b0e16 0x1f444c487dd0e72) (w 0x1de31687db138a 0x320a0f4c1e90025 0x186c0fa4231930a 0x90e0bc81ee8477)) (q (w 0x20820cac1950025 0x1b40f9424b92ce 0xa6e4e8801c852f 0xae61b4842313a9) (w 0x2ab2187c1a514a5 0xcf409e87310c02 0xc6e5c280128623 0x190c41784dd1131))) (q (q (w 0x18e5728062863b 0x1ef20f2c1e50025 0x200a1aac5230a42 0x28941b3c80d080a) (w 0x8b400343938c02 0x1ce435c833d03ae 0x31f43e387dd008e 0x37417e862d172a)) (q (w 0xe7e26e8aa8800f 0xeea1d4c4330f35 0x44c52a406b80d6 0x60413f834305d6) (w 0x1e22175c7690f52 0x1a543cc43438d2a 0xebc176883c875f 0x1e641ac868f11be)))) (q (q (q (w 0xf1c344886c878f 0xdf21e3c3590f32 0x1fc43d4417782ee 0x13fc0e486a886fb) (w 0x7262e18c210f66 0x31740e483d702d5 0x1e64345883d196a 0x1f7439c834f0ec6)) (q (w 0x27143e889891442 0x326410a85490fb6 0x1c3431687d3129e 0xd6443683610f6a) (w 0x5ae1e387bf0ed2 0x19ec5048c151509 0x1a2c41e832313d6 0xdfc320867907a2))) (q (q (w 0x5ac2b786251986 0xd841a787630f32 0x1f6c57787d11312 0x1efc3cd83810c5a) (w 0x5ae1ac886d078e 0x2bbc00982e50759 0xe0c3ed801d0822 0x1e642c48631081a)) (q (w 0x5cc61c836106be 0x7261e387bf06b2 0x1adc3e5821717ed 0x1f3c5f8855d05ee) (w 0x60437f86b9129e 0x1ea420687dd0fa6 0x7242cb80130c5e 0xd843b187990c4a))))) (q (q (q (q (w 0x1efc0b587690f36 0x28640a44181878e 0x1f1c12d870f0e02 0x1f7439c8cb5060a) (w 0x1f4451087d312d2 0xa417441498c52 0x31845ca83bb01ee 0x18a43ed89c50816)) (q (w 0x2d403483ad071a 0x5243c4824b02b6 0x8544c4834f0ec6 0x253c63285b91932) (w 0x28846628b6d0fa6 0xdfc1f785490fa2 0xd84625801d04ee 0x1ed431487db15de))) (q (q (w 0x4c1e387bf0ed2 0x1f4c4a7837d0f32 0x5ac0c087b50c52 0x1da41e387bf06c2) (w 0xbfc02b846a8053 0x1a440218c4f107a 0x8143cc85a115ce 0x188c2218a11092e)) (q (w 0x4a02bc65506b2 0x1efc1b0805705d6 0xe0400587b5078e 0xd643cd802910d2) (w 0x15c341886c80af 0xd6401488690f32 0x2ffc2058bde8053 0x8b42dc86430a06)))) (q (q (q (w 0x34f43da40578422 0x7e20a4c0290016 0x1ae441e87cb05aa 0x18b43e9894f0fba) (w 0x56c050416b8382 0x5ac13c80b5015e 0x52446f840d003a 0x2141de83ef0f2a)) (q (w 0x7041bf8b6d01f2 0xd640ff83610f32 0xe043b483c70f7e 0x35cc61540a18052) (w 0x2be07e85050a1a 0xe2442c8597182d 0x56c05a8069075a 0xd3c3b180af102e))) (q (q (w 0x256c3ee86d106b2 0x28400982750fa2 0xf446298b6d0f32 0xd84625801d07de) (w 0x1efc31487db15de 0x2be014837f078e 0xffc3e3805717a9 0x2714057883d060a)) (q (w 0x18a43e887db1312 0xd3c3b1807b0f2a 0xe043b4835906c2 0x15e01483c70f7e) (w 0x1a423b83151079 0xa41e387bf1872 0x1ed405080130f32 0xd6402b88690016))))))) (q (q (q (q (q (q (w 0x743c88cd6815f 0x50c1d682770ea2 0x7fc1b0837f0712 0x28400987990b42) (w 0x15c434800b0f6a 0x1efc28180af06b2 0x10fa014c029078e 0xc8c56f4057859e)) (q (w 0x5dc1ac40a18c86 0x16dc05040af8052 0x15c41e83050ace 0x166c0a8879506b2) (w 0x1e641af8c390052 0x2b9c348827080af 0x15c0098d3d0f36 0x2c3da87990b36))) (q (q (w 0x1a440fc40578052 0x188c6a98a108143 0x3e600582050886 0x10c0bf81ab0025) (w 0x3e43cd83890142 0x166c1af8c3902a2 0xd6400587b50f32 0x166c05780570052)) (q (w 0x1e6a02bc0290f32 0x7242db862507c6 0x30e43cc858f1056 0x237c1e387bf0052) (w 0x372c17440a180ae 0x81c06a80e10416 0x132417783bb1692 0x22d45698a4f09b2)))) (q (q (q (w 0x5d42db80d10c86 0x1f444c487d312d2 0x1ed431487db15de 0x1efc02b88df0142) (w 0xd8461c8359078e 0x1efa057c763069e 0xbbc5c983c709ba 0xd640ba8c39040e)) (q (w 0xc1a07cc05711be 0x1ee41dd84c90c8a 0x3e406a80e105d2 0x2a41c3838d083e) (w 0x33bc2ce80130822 0x34405087b5015e 0xd841a787630f32 0x1f6c57787d312d2))) (q (q (w 0x237c1e387bf0c52 0xd64014854f00ae 0x167413b8ac68143 0x30e43cc88d30026) (w 0x7402b88df02e6 0xd8401483591896 0x2bbc05083c70f7e 0x18a43ee87db0da2)) (q (w 0x7ca00ec05711be 0x1a2c41e806505aa 0x234c2c080d10172 0x1ce43688411071a) (w 0x1ed4009862f0fba 0x7443682e30e32 0xd3c1af87630f32 0xd640ba8c3906c2))))) (q (q (q (q (w 0x7602b88df0052 0x102014c76300dd 0x1f6c1a7876301ba 0x1e5202bc8df0c5a) (w 0x237a032c7990d16 0x1e243cc86830052 0x30c2032c79500ca 0xe6c0e540a18a72)) (q (w 0x356291888e815f 0x13a07cc51f06a9 0xef425b404f8016 0x50e2f0858681fb) (w 0x62203ac00f00e9 0x176c4b241498b4e 0x5ce1a9874882d7 0x324a0bac5a91509))) (q (q (w 0xc8c11041778b4e 0xe6117803882ff 0x267a0c0c2ff0681 0x190c3c0418989aa) (w 0x72e335839a8393 0x2920fcc2111925 0x15244d38a1f0cae 0x1d440e2801301e2)) (q (w 0x153c090877f0f5a 0x1dec4a78c99136a 0xda41cd843711ae 0x3c62d08012814b) (w 0x4a0e2c2690025 0x9b400941ff84d6 0x63e0c78012840b 0x4a108c25f0025)))) (q (q (q (w 0x167c009422184ea 0x92e2ce8012845b 0x4a12fc5930025 0x89400942698b2e) (w 0x9ae13b8012844b 0x4a131c2630025 0x204009426184c2 0x64e0c980128103)) (q (w 0x4a0dac1b50025 0x6e400941b7836e 0x6460c880128373 0x4a0cbc1970025) (w 0x78400940438086 0x77e0ef801283c3 0x4a0f3c1e70025 0x7045b3401383c6))) (q (q (w 0x6760e0819c83c7 0x212136c1c105a9 0x7c409340858382 0x7061078b9e824f) (w 0xc8c07d8a8d127a 0x1f40728b9483e3 0x5e42f8856a84e3 0x1bfc00e835f0e26)) (q (w 0x166c46f862f0fba 0x1e64125858f0f6a 0x9de6cf8b7884eb 0xd7c38981790ad1) (w 0x18bc3ee86ff003a 0x9240f142cf84ea 0xd7c31285890b06 0x1ed20f1c27506b6)))))) (q (q (q (q (q (w 0x15a20f1c1e3059e 0x43c0324249832a 0x43e4b4835f003a 0x15b2167c17908f5) (w 0x1f4c4b482cf062e 0x7412484d50c62 0x27e2167c06506be 0x43c262846f01a2)) (q (w 0x1f4c2b4817906ba 0x1dac00e82490c62 0x43e13a835f059e 0x9fc07283090fcd) (w 0x43c3df82770ed6 0x741af81e30492 0x2aaa087c27500ca 0x190c32e87ed0d72))) (q (q (w 0x1e64348878905fe 0x15942db824900ca 0x43c46f856902f2 0x78e13a801d06be) (w 0x1d8c32d80610fd9 0x2b9a13bc0650c86 0x9dc3b58d9b043e 0x1a443c4807d100e)) (q (w 0x5e40f1819d09ba 0x15a43de85b70446 0x43c46f868f0aca 0x1943cc801d06be) (w 0x9d41e283cb077e 0x15a4111819c821f 0x6f446f419d8aca 0x6f603287bf09ba)))) (q (q (q (w 0xcc41a6815b0535 0x88428482ef1042 0x1a646688b93044a 0x1efc03286550f32) (w 0x43c3d4818f11be 0x5c426e81bd0f36 0x9220dec0650f7e 0x9c446f41e38496)) (q (w 0x87c2cd819c843f 0x743cc81330ed2 0x16dc4d6413386be 0x7408781710ada) (w 0x1943cc81330496 0x15540b1809e8267 0x1f4c4e080e5029a 0x303c0258cf0813f))) (q (q (w 0x27c2ac85570c86 0x18b43e98155129e 0x12e099876900ca 0xa3c04fc6910f11) (w 0x1efa099c79900ca 0x1e64099814d8d1e 0x366a025c04b11be 0x12c3b5801d1b3e)) (q (w 0x73c3ab8d128267 0x4cc02b415583a6 0xc2426286b080af 0x746cf847101ba) (w 0x1efc31787d3092a 0x194025876b00ae 0x368a025c13311be 0x1a3c46f405785fe))))) (q (q (q (q (w 0x11c406e84c500ae 0x743cc80651b3e 0x522099c3af0f12 0xf8414081c90d82) (w 0x262414e82a1042a 0x1ce436886b90302 0x18b43ee87d30fa2 0x1d8c1a782ff00ae)) (q (w 0x15e025879b00ca 0x237c02b83af0f11 0x15e06e81330936 0x12c3cd864900c9) (w 0x1e6a02bc0570f7e 0x1dac072804b1516 0x4ce00587b500ae 0x15c3b5804b0751))) (q (q (w 0x12c09988de8097 0x1e6418a809e8097 0x1e640a6800b0f6a 0x2f74600405791be) (w 0xadc364878d013f 0x13745f783691652 0x2b9c3b487bf0ed6 0x3c402181e30d1e)) (q (w 0x1e640328763069e 0x1ed4025835f003a 0x237c02b879b0016 0x166c0b885688267) (w 0xd7c00e8799021e 0x43e02b879b11be 0x7403284651119 0x1ea43df86930f12)))) (q (q (q (w 0x15c3cd810f0266 0x122a0a6c04b11be 0x126407980fb1b2e 0x1dac1b489550706) (w 0x1e6c3d487bf029a 0x43c3b4804b00ae 0x237c00587b50356 0x6244a041638266)) (q (w 0x2d7c364833904b2 0x58c08e89150386 0x1dac1b48955070e 0x1a4c3c4807d029a) (w 0x1da43d481ab0f7e 0x1ed402b8133021e 0x1d8c1a788df0016 0x318402bc04b00ca))) (q (q (w 0x122c24a8d94821f 0x57c0ab856f1066 0x4ce18c851f0f12 0x1ed431289c91b29) (w 0x3cc02b8b950266 0x43c07d88210a3e 0x85c0bd410f8646 0x261438382c9187a)) (q (w 0xeac24a876b1b26 0x1d8c1a785790bb6 0x208428f852708e6 0x181451087d312d2) (w 0x180433d82850c0e 0x26243ee8729057e 0x15c032862f0fa2 0x17740f58c288267)))))))) (q (q (q (q (q (q (q (w 0x26140b987c51616 0x18944e4876b19aa 0x278420281330f6a 0xafc30086070cf6) (w 0x1ca44b4898915de 0x1f743e987d10fb6 0x208428f862f172a 0x2d7c07980ff01f6)) (q (w 0x11cc0328763069e 0x1da2099c10f00ae 0xe0c2c7876b1616 0x18942c685851392) (w 0xe5a0a6c35f0f32 0x15c40f183ad1a3a 0x5343da81ab0ae6 0x208433e851f080a))) (q (q (w 0x3dc15d898915de 0x1f6c2eb80f301f6 0x18b46858c610fa2 0xd7c00e87990c86) (w 0x149c23980650096 0x4cc0d1810f00ae 0x4ce3188056821f 0x1bb4082cc150209)) (q (w 0x1e2432182370962 0x1da403c80650ec6 0x12c087807d03c6 0x1ce43cc801d06be) (w 0x26243e989690fba 0x1e6434a81330fa2 0xa1411a8392821f 0x102099c2c1058a)))) (q (q (q (w 0x1ea4112821d01a2 0x2e4c2db82ef0ad6 0x1d8c1a781bd181e 0x11cc313835f003a) (w 0x18b43ed804b09ba 0x15c032810f0f7e 0x1e240148056821f 0x10cc02b4029821e)) (q (w 0x1efa087c0290f36 0x9a460b84750686 0x15c014879b0f32 0x40c6c68bbc829b) (w 0x288442e838912b6 0x1f440a687b50a92 0x15c014879b0c5e 0x31b42018408829b))) (q (q (w 0x140c1b68c5f17d2 0x1bb4099415f8c86 0x4ce3218323101a 0x18140b1ccb702e9) (w 0xb04288850b046a 0xd3c4688b81058a 0x1f4c4a787dd0e52 0x19431787d11312)) (q (w 0xa43cd80230206 0x58a0b9c14d00ae 0x11f41c28603087a 0x1941a786770902) (w 0xcb4014879b0206 0x16e42728c0e82c7 0x2e9c3ab8c7282f7 0xca40b1854302f6))))) (q (q (q (q (w 0x5340118173065a 0x1bfc4a7896912b6 0x18bc3ee87d30fa2 0x1e6c0328763069e) (w 0x5363b480570052 0x5c41ae848d08dd 0x24b42c785b70ad2 0x34f453c87b501a2)) (q (w 0x78c31787dd0da2 0x1e6c087876b029a 0xd7c02580570052 0x760328799003a) (w 0xe3a014c2250075 0x20405a404b978a 0x2c8a02bc08b03fe 0x1c5ca87dd004a))) (q (q (w 0x1e06e82fd0c5a 0x1b5409283a70959 0x2605e80470012 0x7b4296841d0111) (w 0xf7c45380091946 0x1c6c50b849115ae 0x1a7c3ba89590d7a 0xecc364811f008e)) (q (w 0x2605e80e501d2 0x2409f89a912b1 0x181c22c400981ca 0x9401380210532) (w 0x273c4dd82128043 0x84004813b0db2 0x3941d986c9023e 0x862848d468013)))) (q (q (q (w 0x9610282630411 0x15b2013c51d017d 0x3672023c5c906ea 0x9340ac40658886) (w 0x179c0618537049e 0x9ac6cf82af0bf6 0x1b7c68b882f1022 0xbfc150871b0d9e)) (q (w 0x34421583bd1172 0x22624d8d568103 0xdd403285631205 0x24ea05ec49b09da) (w 0x65c0ca86890102 0x191c2b68bc302f2 0xf041de85c90496 0x13b41ba80651206))) (q (q (w 0x24dc05e80890936 0x98465440818936 0xb0413288e28113 0x24da05ec27d0466) (w 0x126c04083c101fa 0x2fe21983568103 0x22c2061c4e515a5 0x17ac41340e9850e)) (q (w 0x4966718cf4821f 0x97c2a681970ef9 0x4fe1bd8a7e8277 0x43e27d80f9021d) (w 0x1ca44c48a011805 0x18ac19787dd0fa2 0x56611a853e829b 0x1ca44b489890265)))))) (q (q (q (q (q (w 0x4ce3ee87d30fa2 0x139426885bb1719 0x496221812482c7 0x110c42f805b19e9) (w 0x79202dc6230016 0x7a20b8c1e916aa 0x1a0c4894173840a 0x1cb20c4c4c10303)) (q (w 0x65e12b8bed0b46 0x67619285db13bd 0x26744e585f91a05 0x190c2a48b8d0cf6) (w 0x32646628cfa837b 0x7a20e1c549143e 0x6d402c8209031e 0x9a40db8d488393))) (q (q (w 0x79634688a883a7 0x7ae12581950ad9 0x7820f6cd3d1251 0x4400e41ff8392) (w 0x20aa008c01b002e 0x20a00bc1910b96 0x7a40f080370372 0x9a42a6819503c6)) (q (w 0xde0c781728037 0x159c1b0861b0221 0x5ce2db81118ada 0x27044b486af0669) (w 0xd841f3419189aa 0x6e6316822b0fa6 0x5ca102c43311ed 0x6dc0f3417385de)))) (q (q (q (w 0x8720dbc26904c6 0x15a438f83ed0562 0x153412f81950ace 0x143ba4213844a) (w 0x9ec38f40058dde 0x88e1198a74843f 0x61c08986e51029 0xf740a4411391fe)) (q (w 0x28f410b865a830f 0x95c18187c6842f 0x93603c84aa8457 0x4a127c4eb0021) (w 0x72009c1950496 0x3e00c800f002a 0x2d9200ac1851175 0x33e6dc8019819e))) (q (q (w 0x2032016c02d039d 0x1b720c2c5ad0b52 0x73e283841b0bb2 0x317212cc6170ce5) (w 0x1e5c3d887fb190a 0x98e117880284c3 0x99652080410e6d 0x34d415782910249)) (q (w 0x496221849714ce 0x1f7a138c25f0acd 0x36fa07ec0c901fa 0x2c09242758a46) (w 0x9de26281258c46 0x1314092813111cd 0x135445d42818d06 0xa043488287915a))))) (q (q (q (q (w 0x2c2140cae10d06 0xa1c454428f95c2 0x9dc26b88f08523 0x9de140890f0502) (w 0xa0649c84d511e1 0xa6649484d511d5 0x1a041478277126d 0x22d213bc2771222)) (q (w 0x1ab2147c41b1366 0x147404e429b8c4a 0xdac6e6409d8a32 0xa8628a8a02853b) (w 0x2b8445c869504ed 0x9dc34982af926e 0x22a427189988563 0xac42628527024a))) (q (q (w 0x49613b82af15c2 0x233a058c3370161 0xfe213bc36b00e6 0x24dc488827f0162) (w 0xabe51f8d248163 0xbf446e892f04c9 0x2992158c0dd1172 0x75c19e852f1afa)) (q (w 0x1b4450787370f2e 0x75e17e86c90d9e 0x2c648880b10561 0x328c4e2841f0a69) (w 0xcf44e3826f0e6e 0x14d209ec323027a 0x1cdc3cb852f01ce 0x1b2436786d112d2)))) (q (q (q (w 0x2436485d081cf 0x5da004c0e50766 0x116c32d843906c6 0xac64e0896908aa) (w 0x2f741e9850702ed 0x116c32d81470a6a 0x1b444e089690f2e 0xaba0a3c6430d92)) (q (w 0xc2406e81250c86 0xabe058868d1276 0xa761b5853b0539 0x822157c2af1171) (w 0x3c1984209801e 0x59600781648583 0xa52167c00f1539 0x3c1494295801e))) (q (q (w 0xb5600787408527 0x3d2060c00f0181 0x3c05e40f5801e 0x960078024817b) (w 0x7220ffc00f03fd 0x2b84157400f801e 0x22d44d88aa48393 0x176c0c58a02855f)) (q (w 0xbc40e785ff0f1a 0x2f4c297860905f6 0x14240268327178e 0x13417e8008809b) (w 0x69c01c81d08013 0x10ec1c6854a8073 0x1e5c22a8af70a5a 0x1b3436889c10ea2))))))) (q (q (q (q (q (q (w 0x231c08f83630d92 0x6b2026c29d00fa 0x288422a8b190c06 0x1b24363841b1382) (w 0x231c08f804d0742 0x28ec49c404d80fa 0x9920c5c1c90d0e 0x37449588d905fa)) (q (w 0x22da0c5c18b116e 0xf429741a7833e 0x1ac408c878d01e6 0x724342890e807b) (w 0x1a4c0d341ad8316 0x7240928753121e 0x3020c5c1ad0316 0x3060fe84ef013a))) (q (q (w 0x147404e84ed0021 0x1a0c51c88ba813b 0x1a44456869104fe 0x69e0e4818b0d1e) (w 0x14e0f0805303d1 0x2820d6c19f1251 0x5bc09e86ab09f6 0x47c07980f700e6)) (q (w 0x24cc19181d712c6 0xf2050c27f1072 0x37405082ff01ce 0xf600581ad0006) (w 0x1a0c01e819f0ea5 0x67c3418928807b 0x1cc58b40a18016 0xc4768323027a)))) (q (q (q (w 0x1e3450b898681cf 0x25641d9871b0d92 0x4f2073c27f01ce 0x39c07280e111da) (w 0x22070c00304fe 0xbfc00188f51266 0xf405080e10d06 0x17fc2ec880c8013)) (q (w 0x285c01584551632 0x1c5438d89890d9e 0x1a3c484890b0312 0x2447382a50016) (w 0x7240c5868f007a 0x452004c1a7024a 0x2043ef403d9a1e 0x1534138406380c6))) (q (q (w 0x240a050c5b70103 0x3742818009108e 0x24481868d1222 0x249c1c483d91172) (w 0x2442070c0091206 0x22e407080e59aae 0x240c6b683d881c3 0x22e407280e10012)) (q (w 0x38600489030206 0x24ec49b86890161 0x2463c89028163 0x2c607080b105fe) (w 0xc2070c1751395 0x7142e940318852 0x2402072c1e90ace 0x2449c87930a06))))) (q (q (q (q (w 0x45618483da81cf 0x24945d080dd029d 0x2400f85030016 0x243c073890f0162) (w 0x496004890081cf 0x1d4c09ec68d116d 0x45407385270162 0x2402073c12501ba)) (q (w 0x2c0048925031a 0x2412073c0e70162 0x107c59b4115803e 0xb7c455412589b2) (w 0x4520a7c0b10012 0x2600480b11b8a 0x53a0c4c507051d 0x1a0c35040098012))) (q (q (w 0x101c18981da829f 0x39a0c5c50312b6 0x22058c0b1029e 0x12e2058c0b103ba) (w 0x2408180b1199a 0x2c600180408013 0x374004862d0fb6 0x636487892b01cf)) (q (w 0x67e4958d610119 0x24a20d3ca070011 0x1c004405580aa 0x203434688b2800f) (w 0x6b62d685a91266 0x220e2c68d1155 0x79447a41c99546 0x7160e2890483af)))) (q (q (q (w 0x24e43468007116d 0x72446c892b031a 0x76e0738908831b 0x244a0eec6d105a5) (w 0x7960c6868b01ce 0x7a20fec06f1009 0x7740fe826b14c2 0x1ae436889ff02f2)) (q (w 0x9a400486310fba 0x76c0f2827301ba 0x376004818d0c4e 0x520edc9231225) (w 0x1f7435c818d0d12 0x37434a80090c62 0x1a2c4594015831a 0x262400a8933030a))) (q (q (w 0x240c686310fa2 0x22aa00ac1c9034e 0x317c48540dd8596 0x39c0ed41a78b52) (w 0xaf421840e7831a 0x16a42d5867b0aee 0x262451080e70b5a 0x2400a86290fa2)) (q (w 0x39e1058c66802b 0x72400a8d330319 0x26240c28006802b 0x5400486290fa2) (w 0x310448940078006 0x564d588ba8013 0x2f6c5718b350e15 0x3240cc418d9afa)))))) (q (q (q (q (q (w 0x726279824e8333 0x239a0e2c1c511ed 0x27740e441db83ae 0x79605788fc83bb) (w 0x75a0d6c1ad1215 0x46c0e2843300f6 0x7161378c7c8237 0x23da0feca9b0f91)) (q (w 0x16e4632424f81ba 0x15cc40641bf837e 0x137c26682c884e3 0x115427082d084e7) (w 0x1f444c482cc84ff 0xf0a147c7db15de 0x88a14ec18d1696 0xf3c1048223800e))) (q (q (w 0x2ac06481d303c6 0x78e00386250a9a 0x219c19181c102fd 0x238401f41c18206) (w 0xa5c00e42a59266 0x7840f480590436 0x6541258221051a 0x22ec49c8007044a)) (q (w 0x7214bc2a50437 0x12f407282b31746 0x20409d824907da 0x654312854d04be) (w 0x232072c007044a 0x244a124c93311c2 0xa5c15282491a66 0x119c10342499272)))) (q (q (q (w 0xdca12fc0070ce6 0x2d241c1873d0416 0x36c06984930d6a 0x1746628bdb1afa) (w 0x2bbc4e280b104ea 0x1f443ed881d1442 0x22c445686310a7a 0x11342a78d4f1166)) (q (w 0x78c34480030886 0xdec1b085470c1a 0x186c12f81a905de 0x7ac12581510c26) (w 0xa5e00381950b8e 0x1f444c48185007d 0x2c2166c0030c62 0x6a4112821d01a2))) (q (q (w 0x65449588b705a7 0xb8e00386310fb6 0xb8c09ec13d121d 0xa5e1668249052e) (w 0xb8e03d88c1007d 0xb8c4d582d30235 0x92422686290fb6 0x1c14b81e5032a)) (q (w 0x6640068ca083cb 0x3600385c70c4a 0x740e4846301a9 0x66600380eb01da) (w 0x26246b081850119 0x23214bc6310fa2 0x358414b868b1166 0xb4e0898580852f))))) (q (q (q (q (w 0x67c124829703c9 0x358401f419f83ca 0x67c0d68923052f 0x79431887d11312) (w 0x6b414b42e38492 0x4f431887d11312 0xb8c0cf81e50492 0x1c021831a827b)) (q (w 0x441f9888c833f 0x16c4ee82750296 0x20c40798db102de 0x2d7c20c811704a6) (w 0x1f424786f915d2 0x188c0cf81ab0886 0x1d4c0058929092e 0x22ec191813d1276))) (q (q (w 0x16c09e80c680b7 0x31e311819e80b7 0x28246be80ad1691 0x36c4c48a5b138a) (w 0x1cbc399873701a6 0x97c177833d04ca 0x249c309861b039e 0x92c0f181eb02a2)) (q (w 0x22e449b83230b8e 0x1c0018195125e 0x31e24b80c6815b 0x3b409f40ad815a) (w 0x4f4056805a822f 0x2b406383b4815b 0x31c427805b027a 0x5b2056c05b027a)))) (q (q (q (w 0x362c51940c18182 0x7d40bc827d038e 0x3fc6138255043a 0x1f419181ab16be) (w 0x964121413f800e 0x4fc0688199038e 0x29ac089413f800e 0x4fc17782651482)) (q (w 0x9b43528b5f105e 0x24bc2a781ab0646 0x171c45c807d11ba 0x4f402d800d124e) (w 0xa72006c007015a 0x98401c8bdb1afa 0x262437d87370f2e 0x1b3436786d11442))) (q (q (w 0x3449b413f8d8e 0x16c09e884f027a 0x3cc0ee8a66801b 0x4fc08f858101a2) (w 0x23644958925116e 0x1a0c221862300fa 0x243a09fc00b092e 0x34341813f0182)) (q (w 0xed4006c0ad00b6 0x34343813d00b6 0x328449b400d80b6 0x1c0ca8315124e) (w 0x24ec0068903109e 0x16e09e88b9027a 0x362c2d1864b1371 0xc7c08f8b650e0a))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c39c86d11b02 0x321c0b3834518ce 0x1f446e892f0a06 0x4f445c800d1206) (w 0x1a24488405b80b6 0x24dc09e893b00b6 0x4f449d83b5027a 0x2b618a892880b7)) (q (w 0x45410d87530016 0x7b2060c05b001a 0x16c08a80c10016 0x1e2c07340c1801a) (w 0x2fa4081895b12a6 0xd1400183891256 0x243c073c9250a06 0x3408a800b0d06))) (q (q (w 0x36060805b0d0a 0x3202dc5030fed 0x159a060c32310aa 0x4f617785b704f6) (w 0x59205bc06d016d 0x2af406c81df0422 0x4fe0038a63157e 0x1df20a5c95f0721)) (q (w 0x4120b3c0070336 0x27ac19d8077193a 0x1f7439c80030646 0x1f444c487d312d2) (w 0x2f8a03bc6430c5a 0xc84041841902b6 0x78402981e9036a 0x5b61128221051a)))) (q (q (q (w 0x36ac6dc82670081 0x1f6c4e2800317b6 0x22ca0b7c00d0c5a 0x1f444c4816f030a) (w 0x3ac0f9416f8c5a 0x6d400e806d80da 0x88414681e100a6 0x654125816f044a)) (q (w 0x22d434b816f800e 0x18b43e889890caa 0x6662b7800d0c86 0x242c001803f1159) (w 0x56c08581568337 0x1c8c041801d104e 0x68c0da8247048a 0xa340f0805303d2))) (q (q (w 0x43c0cd82250442 0x664487824b008e 0x18b43ee8729032a 0x43e003856f001a) (w 0x209403b816d1155 0x14f445a824b008e 0x43c47e88f71202 0x1f444c481950ade)) (q (w 0x190c31687db138a 0x5ba03bc007001a 0x1f444c481e317fe 0x190c31687db138a) (w 0x39445b410f801a 0x43c495892500de 0x43e03b800d0caa 0x43c48481e3121d))))) (q (q (q (q (w 0x16dc6b1410f80ee 0x43c47b88fb0102 0x1f4c4b4819500ee 0x1de003800d0c5a) (w 0x25a4001818b02bd 0x1f444c4895b0fa6 0x40c31687db138a 0xbbc4b9801a821f)) (q (w 0xb0452782250442 0x11d400b85b7115a 0x92c58689090102 0x69c087890f104e) (w 0x1f4c4b48195020e 0x3431687d11312 0x3441dc401b800e 0x1a40d188630586))) (q (q (w 0x92c11081e903c2 0x1c1128103032a 0x6e00d807682bf 0x24203bc2ed0019) (w 0x145428785730212 0x17ac0a68723025e 0x2bbc3ee87290006 0x2de2048c62d0fb6)) (q (w 0x3cc068848b11b6 0x125403c87ef172a 0x22c02e81528213 0x4464780990062) (w 0x10bc0ae8be30a36 0xc65e5849504d6 0x2f2c01881091009 0x92c0238091103a)))) (q (q (q (w 0x93c45b88b301d2 0x654226854f00ee 0x2bbc3ee86d10a4e 0x3400d862d0fb6) (w 0xa4c1d84031800e 0x1c24a89c90916 0x74003811680bb 0x147c09f805d0216)) (q (w 0x3944928091105a 0x110c34a84951256 0x153c01882250596 0x6540068655089a) (w 0xc6003801b0a4e 0x16a4142838b02b1 0x349c5de833b058a 0x190c5868323101a))) (q (q (w 0x1f7439487390206 0x1f444c487d312d2 0x82202ec00d0c5a 0x81a012c0250286) (w 0x7401282331afe 0xc6452782ef056a 0x4ec00b85af0b6e 0x3458688b10102)) (q (w 0x174003824b032a 0x1b4439487d102be 0x18b43e989690fba 0x1c05e81ee802f) (w 0x293c0508924804b 0x1c0ca800d161a 0x203c0b0802505de 0x17445b82250fde)))))) (q (q (q (q (q (w 0x1ca43688969002e 0x40c31687dd0fa6 0x1c00d81950062 0x6e07488aa802f) (w 0x282419e8dab14e1 0x262439b8797033a 0x62436386cf0da2 0x30448840258c86)) (q (w 0x22540414031802e 0x3c1238c1317ea 0x7a418e82010666 0x88402981e1051a) (w 0x3401888b9044a 0x92c02380171222 0xc600381e3032a 0x4a02ecc711641))) (q (q (w 0x1c0348d0f04d6 0x5c01889368027 0x16dc1b8839c8063 0x3ec4e4860d0ace) (w 0x149c001800d01e6 0x85410c802e80ef 0xba4009836101a2 0x6c4032846b0146)) (q (w 0x134427286330346 0x2b4418882c5098a 0x26244b48bd900ee 0x1cbc398873512be) (w 0xcf44dc85d90bb6 0x153c32183231506 0x1254221892f0006 0x6541258047004e)))) (q (q (q (w 0x3434a88b9060a 0x24dc0f189270062 0x4e00380171206 0x782013c00700d9) (w 0x88414681e91a36 0x65411280270496 0x2ef452e402f800e 0xe2408183050063)) (q (w 0x11e1918013001a 0x16dc08183050621 0xc8c02389270102 0x5c0098195001a) (w 0xbc49b4013800e 0x4e00b80131172 0xc7c258836713c9 0xf5c0bb40178c86))) (q (q (w 0x1d740b481fc805f 0x342c4a285dd0f76 0x694023c643051e 0x44c15e82bb0356) (w 0xc4698c610172 0x26243ee86ff00fa 0x196003862f0fa2 0xe4155820d1011)) (q (w 0x1f40d587131a32 0x28843ee86ff0e52 0x1b631787d11312 0x1134032c54f00c9) (w 0x26240234077801a 0x69415e82bb0fa2 0x234c63080b90226 0x1f7437f807d0006))))) (q (q (q (q (w 0x4a023c0070c5e 0x69c087407780ee 0x18b43e889890a4e 0x1dc6ba80128103) (w 0x65c6d58ae280ef 0x1bf44af8b47138a 0x2d7c08f81130dea 0xc0d58c27004a)) (q (w 0x96003832300fa 0x27146d58ca315d5 0x2874089826f0dfa 0x6ac03e8003023e) (w 0x1c4412e4083800e 0x14d40c6820d0846 0x1e5c01c871303a2 0x1b4451089890df6))) (q (q (w 0x1f400186c70d9a 0x20c08e40398356 0xe626e807d0072 0x24bc006854f0d4e) (w 0x72041c01300ee 0x1ab42498293016e 0x3f40b385211826 0x18942a684430b1e)) (q (w 0x3418e8937000e 0x1dc4818083124e 0x129c0fc8ade8107 0xedc548840509ca) (w 0xc1419183c915a2 0x22e32181ab0006 0x24bc0458d571171 0x4c006854f00fa)))) (q (q (q (w 0x24603b80831222 0x11ac224829316f5 0x18945bb83d500c6 0x244424a8091124e) (w 0x1dc48184430106 0x1a544884063800e 0x163c3b788b91146 0x1f40318d3d124e)) (q (w 0x24dc03b800d0026 0x16400e401380ee 0x18e0f481e1051a 0x18a035c06b1691) (w 0x654013824b0442 0xc2c0934063800e 0x2bac3c58aa71312 0x140c0c48a2d024a))) (q (q (w 0x1de26e83890c86 0x190c01285a90791 0x2424485808a804b 0x2c2a7807d0d4e) (w 0x20e0068013018e 0x17c04e846501e9 0x17e009800d0106 0x291c25e85f500a5)) (q (w 0x1834565856706ea 0x10c116819f01b2 0x2c0068655032a 0x22a041c0070026) (w 0x23f4006854f00fa 0x20c009800b11f6 0x7fa045c05f066e 0x7cc2b382330bea))))))) (q (q (q (q (q (q (w 0x82c58b80d10512 0x27145ec8dab1946 0xcf4397873712be 0x23f432183231372) (w 0x8b4146801d001a 0x6540098043004e 0x3bc1778901000e 0xc0ca8043045a)) (q (w 0x4c045849b11ee 0x23dc012800700be 0x17c47d808b0936 0x4c005800d0a9e) (w 0x10c03188aa804b 0x17e0038013018e 0x22b445980391161 0x342a7868f0d22))) (q (q (w 0x9402f80130016 0xd1c0fb81fe80bf 0x10c31f80d90117 0x22c0774091800e) (w 0x22ac146801d0122 0x31c021822d004e 0x2660038013032a 0x342a7892b0071)) (q (w 0x4c0058925121e 0x27434988b6813b 0x9404c805f0026 0x1b4437f82d2804b) (w 0x3574018405f8f2e 0x2c081832302fe 0x3bc24d82ef004a 0x8b419b8083032a)))) (q (q (q (w 0xc600380130086 0x16f4202825704c5 0x1f454182a30c6a 0x19540818d3d177e) (w 0x190c018800b004a 0xc60098323001a 0x22c4281818b15d9 0x2c006804300c6)) (q (w 0x4c01281030062 0x1a44458400d800e 0x4c005800d1a7a 0x20a006c0250062) (w 0x654013801d0122 0x4c1168043051a 0x2c0734083800e 0x3600680250026))) (q (q (w 0x18c041849b1159 0x18e00380130086 0x18c69e868f1211 0x22b2031c0130016) (w 0xa3424d801d0116 0x8b4041802701de 0x1c00981950086 0x9c69e8024804f)) (q (w 0x18c4928031001a 0x94009800b001a 0x1f403b400d8062 0x22a009c8b1114a) (w 0x4ac0884025800e 0x5443098a99000e 0x6e40b98ad2804f 0x6346bd4031800e))))) (q (q (q (q (w 0x1e341b18b5080c7 0x135c6bd80630e16 0xf9203bc32317a6 0x1e3409a8363083e) (w 0x1dc179870b047e 0x35ec6c08063063e 0xc8c5e984d71482 0x26240c2844680c7)) (q (w 0x1ba03bc62d0fa2 0x31ba041c00d11da 0xb740ec81ab17fe 0x8dc19e8bed032e) (w 0x22e3e18323030a 0x1de00180770105 0x13745c9813d181d 0x92c112868b11ea))) (q (q (w 0x20e003800d032a 0x14bc29a84ff005d 0x23b4046402f97fe 0x344548083001a) (w 0xc03b84d70107 0xc4868446811b 0x1a2c45984468123 0x1f4c4b4808d0122)) (q (w 0xc03b80830c5a 0x1dc00688f080ef 0x20c49584468107 0x44203bc00300ee) (w 0x1c4e08969168a 0x41421083f08107 0x8dc602880d17f6 0x1cc4390878d0fe6)))) (q (q (q (w 0x289c5e985070106 0xc8c17782f50606 0x1c321819515a2 0x87413d89f0811b) (w 0x1fec017865a8123 0xc0c03087970fda 0x242017c64315a2 0x1cdc0454061800e)) (q (w 0x1b1c367895f1312 0x2a94254809f15c6 0x2c7432f408b8a5e 0x1edc36489690cb6) (w 0x14bc6d58ae3013e 0x6ca048caa50c86 0x8dc5fd870504de 0x1c9c3fc830105e6))) (q (q (w 0x9dc02082650e6e 0x3447984d7125e 0x51c18581908133 0x217a04ec4d70d92) (w 0x1534034805916fe 0x7a40f082ad0c32 0x92c11082251606 0x26bc003800d032a)) (q (w 0x24ec18e8643013a 0x4b448184a30d16 0x135c49b85270a9e 0x23cc06f80991172) (w 0x16603b8003001a 0xb6a03bc00d16d5 0x83c0f08a030346 0xcfc19e825317f6)))))) (q (q (q (q (q (w 0x1b3c4af89890e6e 0x134c2638a6f0d8e 0x87c10e40998646 0x37c132809d85de) (w 0x65402186831266 0x1c03b800d0b36 0x29bc4b081968143 0x28e26984c70e16)) (q (w 0x231c3cb86ff0225 0x3fc1a880a30116 0x73c5af86f901ee 0x1f449489330356) (w 0x1a0c003832317a6 0x28403b800b0a9e 0x1dc34188ba80ef 0x1de02c80030d22))) (q (q (w 0xbc603898b0309 0xbbc030402f89aa 0x108c13588048117 0xbbc5238aa900a6) (w 0x654021864300c2 0x22a432a82910016 0x149c02c859b0d22 0x132029c007001a)) (q (w 0x1c0d5809100be 0x17e1638b18809b 0x14c459854f0071 0x1dc00586a71162) (w 0x27a01cc0590d22 0x296c4e280538952 0xcf203bc7330e6e 0xc8c0e78077013a)))) (q (q (q (w 0x340ca8043045a 0x1dc0314091800e 0x153c0488323039e 0x23c400589251256) (w 0x18e49c8101001a 0x24600680df11e1 0x1354495822d0119 0xe4031800d11e2)) (q (w 0x153c017800300b2 0x23c4001805900c6 0x222017c00d0072 0x20b420c89d907ea) (w 0x31dc55481710066 0x59401283490512 0x18458182ef03f6 0x65411680910c86))) (q (q (w 0xc03184d50016 0x22dc04a800d11e2 0x1c02c8039005e 0x2494495854f009a) (w 0xc03184d50016 0x16401c800d11e2 0xbe00381ee804b 0x7da019c00703e9)) (q (w 0x1c1034039800e 0x166003821c809b 0x3b2030c00701d5 0x1c1194063800e) (w 0x23600382408113 0x592048c0070351 0x1c1454095800e 0x27e00387a8813b))))) (q (q (q (q (w 0xa9a047c007011d 0x1c15940a1800e 0x2de003823c8147 0x2aa01dc0070075) (w 0x1c15b40ab800e 0x10e00380428173 0x89205ec0070329 0x1c11d40c1800e)) (q (w 0x3660038192818f 0xa2072c007031d 0x1c01b4029800e 0x3a600383cc806f) (w 0x84a007c007001d 0x1c08940eb800e 0x3b60d5814a800f 0xcec30382850461))) (q (q (w 0xc8c52b819d0d8a 0x1ce432181ab10c2 0x1f4c4b487dd0e52 0x3be31587d11312) (w 0x3f611182290411 0x2ac05b85e10411 0x3f450140ff801a 0x30f43b2801109be)) (q (w 0x16dc2e4840515a6 0x262405b833b13ca 0x1f442eb873912d2 0x18b468587dd0fa6) (w 0x1534001800d0646 0x189406486430156 0x2f412580268157 0x1f4c4e087dd0e72)))) (q (q (q (w 0xc8c2e388e70c5a 0x1c13f4027801a 0x27ec16284010c0e 0x9c0d5886114ae) (w 0xc2a7832303e2 0x1bfc39487391216 0x18b43e989c10fba 0x23bc006802511ce)) (q (w 0x22c32f4027804a 0x2f412580c109c6 0x522045c00d11ce 0x116c30383dd035e) (w 0x32cc6078217181a 0x1ca43ec80df09c6 0x1f4c4b489c10fba 0x190c31687d11442))) (q (q (w 0x153c23980271226 0x3401288e7121e 0x3401288e7040a 0x19cc1f58010804f) (w 0x3fc046864f0446 0x171c0648625125a 0x239c1cd891311ee 0x462a6800d004a)) (q (w 0x37c27182170561 0x22b4045807d051e 0x242c001854f0156 0x239c31687d312d2) (w 0x9c48480110c86 0x814012800d121e 0x46012800d11ce 0xc8c49e89ef16b1)))))))) (q (q (q (q (q (q (w 0x3469888e6804f 0x1a4445686831226 0x9448780111222 0x1a24152893a8023) (w 0x236008808b8d1e 0x16a40f882730061 0x1ce44e089691312 0x1f743e987d11a16)) (q (w 0xc00682d70c5a 0x23ca018c323004a 0x3401880ab9a62 0x2f4008868f08e6) (w 0x5a046c08d0496 0x26242d4833b01de 0x1f44685873912d2 0xb5c31687dd0fa6))) (q (q (w 0xc8c001800d0a9e 0x44046808b0c86 0x22c347800d0156 0xbd462640178022) (w 0x35c6c980070176 0x2e546308db918aa 0x1bfc36887390456 0x22e03e862d0fba)) (q (w 0xc2046c98505a1 0x16a404580bd0496 0xb841ab8d0b0866 0x342a783230d12) (w 0xc600b80110006 0x22e006868905c1 0x22c006868f0155 0x5e00880170062)))) (q (q (q (w 0x22ea018c00d0695 0xbbc041408b8d2a 0xb22041c6431726 0x20a055cd0b0b52) (w 0x1f4c12580bd09c6 0x1a24316808b0062 0x22e2018c011002e 0x5c01880838d2a)) (q (w 0x61a018c0110d1e 0x138c582845b042e 0xa0c0ed408b81be 0xc4012800d002e) (w 0x1c303808c8193 0x2e7416282bf0bb2 0x1f4c4e086ff1a16 0x6ac39182ab0c86))) (q (q (w 0x1e31687dd0e52 0x22e194832d0115 0xc2a78065000e 0x25a44e08473004a) (w 0x190c018862d0fa6 0x153c02340078192 0x1c064803108e6 0x3420980b6804b)) (q (w 0x37c271805e808f 0x1b44490807d051e 0x18b43e989c10fba 0x342c2eb804680bf) (w 0x22c31687d312d2 0x18b43e989691382 0x1c012805f0c86 0x1e2a780310192))))) (q (q (q (q (w 0x1a3c00380170105 0x2fc06e40078022 0x1a3c53e4025801a 0x10dc0ea4031801a) (w 0x23cc08181e901be 0x1a3c06082211206 0x1a3417080bd0496 0x34f44814047801a)) (q (w 0x9401880470d22 0xc60088017000e 0x17e458800b14f9 0x3415481cb1205) (w 0x2c0e588fa80cb 0xaa402f804700ca 0x1c012800d0062 0x1ba003c011002e))) (q (q (w 0x9600380179256 0x24dc3118499033d 0xc60038011004a 0x1b1c245838301d9) (w 0x37c5af811f01e6 0x9449b84990356 0x1f4574882d0a3e 0x23c400880310356)) (q (w 0x96191800d000e 0x2494005803f126d 0x1c4958003004a 0x1b1461d8574804b) (w 0x138c0158b1910d6 0x24ac075892501be 0x1f74368868d1272 0x262451087d31382)))) (q (q (q (w 0x34478862d0fa2 0x382015c693126e 0xc626f84cd0f0a 0x1a4c49b82830055) (w 0x23c40088025116e 0x23c2008c00d000e 0x44480800d0306 0x1d4c49d4007800e)) (q (w 0x180442085b0801b 0x4137401190a6 0x9343828b65023a 0x1b445ec8bfb1696) (w 0xbcc11b820f0e52 0x1562000c323067a 0x17f439380b101d2 0x2d2c2e18c1517f6))) (q (q (w 0x6346be86e90f6e 0x83c00087970f4a 0x96191833d046e 0x2d2c29780c51885) (w 0x6346be80db0272 0x1fe439489c50162 0x247449780250ff6 0xc8c19e82370d4e)) (q (w 0x35f4066402b800e 0x2f64023c9c50162 0x1ccc39b895f14b6 0xc8c015805f8e5e) (w 0x27c00182cd125e 0x34c023402b800e 0x1b4445980478162 0x22e431687db0fba)))))) (w 0x15c0030056 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,130880314726966081563926568),(1,67),(2,983018086707139712521842245636),(3,229),(4,1008874494372872279),(5,2040039),(6,138546787582048),(7,70124560555203011753861160),(8,60480052248614),(9,69520318740568767587680297),(10,7896071222853985009728),(11,16107118657),(12,1824111788833652742),(13,8301994205449890218048),(14,9798992004),(15,139104932773974),(16,53332488495135),(17,66527366406185),(18,7748672787700692318037809379680296),(19,463906499773931551),(20,9298122889581065871400),(21,136352327540822),(22,732893449584947455274216898568),(23,103366442500260),(24,4259612491717149476907359905060121540789911582),(25,103366442500244),(26,53332488675393),(27,8892375579808234537000),(28,12953559227),(29,9298122889585092427897),(30,10331293653157827231764),(31,66527567560769),(32,1932102520768315412),(33,16711622696),(35,1932198178884165698),(37,58488182004999253497139698105057427460),(38,103366039732372),(39,1121518367436087502),(40,139103523578070),(41,106395802780203537243160642),(42,1035945570361876582),(43,7674624745369370665000),(44,103366442385556),(45,53332152950825),(46,35738154745887),(47,1445713761012301886),(48,14295408787),(49,14295408773),(51,1855534178129920022),(53,693278461854838530937994100777),(54,544992184055963664),(56,53332421566486),(58,72845455315073572302602373),(59,11843287130214052249666),(61,139102516093015),(63,9150242665829321605160),(64,68727597703255),(65,1117025213839507520),(66,75325540171817),(68,1532083),(71,6788964835605768536149),(72,16980123837),(74,12953559214),(76,2587136918102930184324493302397858440651743272),(78,126037453499314669202612292),(79,125350835830825),(80,135802304004244),(81,117110606332051),(82,463926292795531286),(84,180325276221481),(85,63473172399540696437493842782122917918),(86,9298194909240140423233),(87,68177841971287),(92,126037305659649701846884420),(93,262463237744544753136515039236),(96,12953526312),(97,208915598770253),(99,124807187726484),(101,1950086129596571684),(103,222669896097858),(106,972895730904850567),(108,11074052136),(113,60479649841239),(114,11611185192),(115,131956831166551),(120,136905372803112),(122,1121518367771648213),(124,1004420928095117408),(131,712735),(138,136903559970902),(141,9335016339795132284992),(144,195728371441749),(148,229252201406490),(152,138552692973661),(153,13909408037612294774806),(155,25636356155),(162,1720443785253085252),(166,8121073695),(167,136905371910208),(170,4237626198995285220979918140378386581743075336),(177,309518561534693509046259433530),(181,67077122334767),(186,33551455035463848864268334),(189,68727597736013),(190,13909308957866978517030),(191,436896996973314070),(192,1121528813399801952),(196,67077122302031),(197,1860043277463117846),(208,136904231624800),(218,96218475716648),(219,8892371076208741384232),(221,963875881762865213),(222,520010942143569022035702651878717310582828),(223,114861087508187283341484109),(224,4464589500730365722689),(225,487343506729533698696953833369639345225794),(226,1787995576948916228),(228,139103053717710),(230,139101173915735),(231,56631359037502),(233,9076883578784056729640),(235,1013426472713093184),(236,25636487227),(243,8560118009300832550952),(257,1531292599561445461),(260,12483674284),(267,14020088513051010760749),(272,132504104607784),(275,68725986828348),(283,21475369008),(300,1139540462862303411),(308,132506789404712),(309,132503030603816),(311,218257487486980),(312,14093861968098250727463),(320,1135039061720571997),(323,9298167925025503092800),(327,207266331090952),(328,9298167936027263213632),(330,8523395679932774531204),(331,66527567552553),(332,9298194957618987671645),(333,8523395679382683246727),(335,8120885256),(336,2150170653798176430888464083681311),(340,116556286443604),(343,549495785898344527),(348,3726679202636423659537),(352,106115691282591),(355,153934379515911),(356,63473172362402495258932434535149191198),(358,991297),(359,58337681405932864185557137),(362,8523395679932774604932),(367,136903560536150),(368,138552828133500),(371,207263780380679),(374,8389599297),(390,1139497575264215070),(391,2398355979150572199958),(394,56631359103041),(398,1116979577396068449),(400,193522435891280),(405,1008922872884494423),(418,6308945939),(434,114861087508186733451255816),(444,170159628649101210092318668321037805436958),(458,15238055566997541543958),(460,1044962115264045143),(461,8322211925),(463,563017030140821564),(474,139104865493112),(475,51681409073190),(477,15053020595190753755202),(498,126034501605920164077404172),(520,66525151658025),(530,262472305868950137102397882384),(537,8120885333),(544,436899747228794902),(547,544993835538358338),(553,131949717823575),(570,15238055566999353483329),(584,186923486978116),(611,123314344747336099095494722),(635,138553499295951),(671,262474118076930293647676858374),(673,68727597809758),(685,1603336999258103813),(701,15237506057473788264511),(722,139104932888676),(727,15238055566999353483326),(734,68723839295510),(757,68727597678623),(808,3579091739247999762454),(816,138555177050236),(826,1044962114592628775),(846,8120508447),(849,252565762797351157964002607108),(851,8389402689),(853,1823994134176776196),(866,210015110160455),(872,3547417),(880,1878069770868924493),(885,32039854985043497655459884),(895,3547433),(898,1783483730447679532),(899,1819512527466643500),(900,1842030525603495980),(913,20804059167),(916,3547447),(924,3547457),(935,14021128846212858519629),(936,3481929),(937,138555176222816),(940,1878099459092267090),(943,8120868895),(954,1787965337157812228),(962,2150173131189928875084353894891550),(974,20771398479259925756917312190813782062),(976,3481957),(977,2924897),(998,484580037223544979833145699940831389499438),(1015,18790662161),(1022,222655533981702),(1025,4095636594410358423596),(1037,51682885287956),(1039,1878056575655247892),(1051,124825354434387697194942468),(1057,76170591758970140204089492),(1075,53332152950832),(1089,11437481281888174194710),(1099,105563720179776),(1100,67076719607839),(1119,53332018856004),(1186,210015110283326),(1187,210015110283295),(1191,3416421),(1197,3383639),(1198,1531279404348096532),(1199,3383607),(1204,3416445),(1206,1589839396126687324),(1207,4612235516962065334364),(1208,4612235513113774637133),(1213,2251609936497299083896645445173292),(1214,194070111043606),(1215,188572552904726),(1220,3383679),(1243,113950335296680393685205033),(1244,549490835948290108),(1248,3416405),(1253,210015110414430),(1254,68916815471344631917691028),(1263,210015110414398),(1265,1026940575633998021),(1266,210015110283329),(1268,66526292484127),(1281,262470492037476332793191841836),(1291,3514709),(1294,18790817797),(1296,3383655),(1297,1612349146651205673),(1299,563003286044246078),(1317,2924825),(1318,208915598639164),(1319,208915598770236),(1331,1121517267924459668),(1335,224868919058498),(1342,1117010369560707136),(1345,67077591801916),(1363,4612235510914550038588),(1371,1603336999258464292),(1373,227055459901462),(1377,188022595969046),(1378,549492487162134590),(1384,68725651284028),(1391,4612235516959917588540),(1395,1121523864994226360),(1397,193522435891294),(1399,3514697),(1407,186923755470933),(1408,209463743840341),(1412,18790817799),(1414,8121016407),(1429,175930249584702),(1432,436895898468384788),(1438,206725099487356),(1444,14610298737421724516418),(1458,1824111785142272006),(1460,1878069770869030957),(1461,136903425753172),(1463,20804157471),(1467,8523409190731657134287),(1472,1720441585491492886),(1473,68727597736021),(1478,33551491928950896100589612),(1480,1603336998251470853),(1481,68727597662268),(1482,8120336392),(1484,68727597604924),(1485,544987237797478422),(1486,68727597678654),(1490,513164254505402227689227135798521025118249),(1492,1535796200598241372),(1496,62871263855894124295159943),(1497,68725987008577),(1498,1612349146651205670),(1502,1860034479557951510),(1506,193520556818509),(1513,53332421550142),(1515,1878056576125411410),(1516,20804255763),(1517,23623114843),(1522,18790735880),(1525,1612345298024710185),(1527,563005485268770893),(1542,208915598639163),(1543,68727597793372),(1545,9150553421901131186296),(1554,563003285909987388),(1565,131956831281231),(1567,11252991316006586122306),(1608,8892371093253319286929),(1619,549499634189058140),(1625,186925366026322),(1627,1603350193599430733),(1639,1531279404817883141),(1647,1720441585491517462),(1648,68727597703262),(1652,37782510954696409709248534),(1658,9076770979996407218326),(1667,563003285842878486),(1669,68727597809726),(1672,188022327492678),(1674,1531274456545263635),(1688,8389304385),(1689,132506251657280),(1690,990910679573217413),(1692,56630687875113),(1694,6912925737),(1697,207263780880446),(1714,60479649800257),(1721,18790662149),(1722,8120885289),(1749,193522435891277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2678112 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f444c482970001 0x18b43ee87391216 0xc0158911115a 0x184031801c8003) (w 0x80c37082c88057 0x17fc5eb40619382 0x196562852f0f1a 0x14cc19f80a70239)) (q (w 0x2aec4be872f0d8e 0x1354513406f8646 0x23606c80588117 0x1f6c053c6d1008d) (w 0x2c6499862d0fba 0x7600e80630119 0x1f6c368892b008d 0x2c434586310fba))) (q (q (w 0x29a031c0010006 0x303c3ee87db0b4e 0x18c26e80030c5a 0x236345890e80c7) (w 0x35cc3ba8cb71691 0x143c3028be50092 0x2dbc3918bd90a2a 0x231407d832f128e)) (q (w 0x1f7436887291216 0x1f444c487d3129e 0x12600389070c5a 0x2ed43f782bd1a15) (w 0x944484880b0bae 0x6d404d81d3059e 0x22407282090582 0xcc02c80c70142)))) (q (q (q (w 0x28843ee86d10182 0x18b448782210fa2 0xda02cc007120e 0xd3405982c10bee) (w 0x1e4405815b0126 0x2e5411080c100d2 0xde487805901a2 0x17840ec81bd1211)) (q (w 0x134427285bb0bae 0xccc0da809b04a2 0xbbc04a865f149e 0x28843e98969006e) (w 0x88432187d11312 0x242c31688c5121e 0x7201bc007120e 0x1a40db401d8146))) (q (q (w 0x1bac0de828f1212 0x13942dd82c90652 0x25432f8a4f09a2 0x243c01b801d05de) (w 0x244c3218049104e 0x25a45108989011a 0x242c31687d30fa2 0x18c48388e7118a)) (q (w 0x12600380010182 0x25144e5832d1005 0x1c04f804880b3 0xbe4091812880c7) (w 0x6413787071692 0x176c65b855b0fde 0x288c0be854900da 0x253c3ee86d10356))))) (q (q (q (q (w 0xa3c3e88a210fa6 0x85a00cc07d0c56 0xcb402c817509a2 0x2e7409b854307a2) (w 0x242414d84fb01f2 0x1f4c4b480450032 0x231432187d11312 0x241c315828f1216)) (q (w 0x62036c00700fa 0x28842a48beb071a 0x1a8a00cc62b0fa2 0x1fbc50e8b0901ee) (w 0xfbc04280b480f3 0x324425289e306ee 0x202c212815b04f2 0x104420c874f00f2))) (q (q (w 0x242c46283610152 0x1c484890f120e 0x104405d802c810b 0x1e450e89b701ee) (w 0x1f7437f86d10fde 0x1d64026402d80fa 0xb40aa81790aa2 0x16427d8785095e)) (q (w 0x303410b85b905de 0x11bc262865b0cbe 0x644848625010a 0x190c147806d0056) (w 0x209c03e808d1226 0x242c46283370d3a 0x1b4400088e70886 0x25a44a787dd0dfe)))) (q (q (q (w 0x2bbc3e889890fa6 0x18c483862b0fb6 0x111a016c0070092 0x18b43e9894f0242) (w 0x126003802d0006 0x2ac19681c50e09 0x30341858ccf0872 0x37c5cc84e31966)) (q (w 0x231448389130dc2 0x1f4c4b489c11216 0x1d7c31687d11312 0x136003802d0092) (w 0xbc2ab85b704b1 0x257426281790c06 0x37c1b48aff103e 0x27044a7804d0122))) (q (q (w 0x304016862d0fa6 0x1c0008049120e 0x126003809e805f 0x1aac2aa80cb0e0d) (w 0xc2c667865b0c0e 0x30341638d1508b6 0x37c5cc84e31966 0x242c46289130c86)) (q (w 0x25a44e087dd0da2 0x124483862b0fa6 0x4024808d000e 0x11a016c02d005e) (w 0x1b4447b88fd1182 0xb431687db0fba 0x1ff407b803c805b 0xd34383815b16ca)))))) (q (q (q (q (q (w 0xc6419685bb0da2 0x251409b896f0f2e 0x190c49788dd15d6 0xbe00384dd123a) (w 0xf665b87a31b55 0x11e18582f90e11 0x197c3f680a70fd5 0x5ac01e83bb008e)) (q (w 0x141c14d89270a92 0x237401784fb09fe 0x137448e8643125e 0x36aa017c007008a) (w 0xba01ec5b912da 0xbe575878b1312 0x108c408807f1761 0x6f449340458832))) (q (q (w 0xbc27d84ff0536 0x137401e892f11ba 0x2624003891d0c86 0x1e2c18582f91442) (w 0x740228321073e 0x110c06086430146 0x1d46098156805f 0x13ec408815b012e)) (q (w 0x2a9c19984190846 0xbbc04a8039073e 0xc741108643005e 0xbe49d891109ba) (w 0xdbc2dc8ba90921 0x304c14a403989ba 0xb045c68057124e 0xbbc375834d13be)))) (q (q (q (w 0x196c32f84fb0b76 0x1fac5758bdb181a 0x106c0ad89890f1a 0x1db44e08a170832) (w 0xae457f88bf1022 0x37c01c84a306d2 0xc7426e802f11e6 0x24bc46e89370442)) (q (w 0x244449d891d0c86 0x244404f80070182 0x1c000802d1206 0x60168001076a) (w 0x23a448f83230115 0x1f32016c007115e 0x13244a782f50cb2 0x289c3f989b902d6))) (q (q (w 0xc8c2a481cf0c86 0xaa447a88ed13ca 0xb400186271152 0x29bc5258ab6805f) (w 0x73c04c84c702f2 0xa4414c89330a92 0xc5e9806509aa 0x2e43c6403d805a)) (q (w 0xc8c14388bb0a5e 0x2c0178369007a 0xb400080f10086 0x1b243c68052805b) (w 0x1dc19e82ef013a 0xda40a789330646 0x247c4948323039e 0x4c40058b6b029e))))) (q (q (q (q (w 0x197a017c0070006 0xf61dd87eb008e 0x62427f8a1702d6 0x22a40168aff17de) (w 0x1a9c45788b31162 0x2c001802f0c86 0x3c40218ae70262 0x70a016c0070002)) (q (w 0x1d443d0878d17b6 0x1dcc4e0841f1442 0x37c2488b310eda 0x1165808a4c805f) (w 0x22ac08a81bb044d 0x246a016c001005a 0xb434d4047800e 0xc142718044805b))) (q (q (w 0x10c0788ae711ce 0x1c00088f7120e 0xb44568753121e 0x1fe4012402d8002) (w 0x344495805f0082 0x20b2012c32314ce 0x724010801d01aa 0x125c34184c50ce2)) (q (w 0x1a0c32a80250086 0x22dc000801f0006 0x40168683008e 0x8600385a4803f) (w 0x24944788369005d 0x1a0c32a800b11b2 0x4016801f0042 0x40168683121e)))) (q (q (q (w 0x3d427b804e803f 0x15e415e81188043 0x28840868cf50706 0x1e2c068802b0da2) (w 0x2bac51388430f2e 0x20b401084fb0a42 0x110c24b84dd1132 0x152448789390c86)) (q (w 0x188c34889251236 0xf2010c0070016 0x124401c8bdb142e 0xabc05c878d02d6) (w 0x84478828106d2 0x24ac48d89250c86 0x2c49c88d9121e 0x7c00386910086))) (q (q (w 0x7c00086870002 0x416f801e8043 0x1c04f801f8042 0xedc2dc83788043) (w 0x2b7c56880270022 0x6ac1918643060a 0x242c46289070302 0x40058909121e)) (q (w 0x1c00f8021115a 0x4010890f0d22 0x2bc0e080148003 0x461cd800308e6) (w 0x2f1456183fd187d 0x25f44bf853304b6 0x5fc037820f045e 0x22e44338d650646))))))) (q (q (q (q (q (q (w 0x40c0018503125e 0x540408010802b 0x2b445d40158002 0x249418a88b6803f) (w 0x2c000801f0d06 0x1baa010c015003f 0x38c220830b0bb2 0x341c4b884dd184a)) (q (w 0x40c00186430a06 0x1c5d988af1166 0x2c0008bb31162 0x200ac021002a) (w 0xc8c03340219766 0x40c45c8abb006a 0x22ea008c5030022 0x2012c8b900f6))) (q (q (w 0x338445c40118022 0x4400085030042 0x5402d80008023 0x7e00f80108043) (w 0x400f80210025 0x46008800b002a 0x24a2009c0291275 0x12a00ac93b0046)) (q (w 0xd14038881b01b6 0x62c69c878b0206 0x1ec49789270356 0x560818503002a) (w 0x11cc009807b0769 0x253c5c888368027 0x2cf43e987d11736 0x40c281893b123e)))) (q (q (q (w 0x15bc34580070006 0x114c49b4015802a 0x8601d893a803f 0x440098015003d) (w 0xc2c4bd40138002 0x289c653865105b2 0x13740388ce912e2 0x24bc48e86430a06)) (q (w 0x5600181030102 0x4e00380130002 0x8e11c80031749 0x23cc23981cd05c1) (w 0x4c00080110736 0x4c00380148027 0x1a4407340138002 0x4400980010016))) (q (q (w 0x24440c0890e8023 0x2600880010012 0x337c5de88830265 0x1ca448381030646) (w 0x18b43e889890fba 0x1c0008011115a 0x9c416240138012 0x40c4af8989177a)) (q (w 0x3a00ac3230002 0x7401981e70112 0x94c17780d100d2 0x8dc19e8119023a) (w 0x22b419180010206 0x1cbc02180f10022 0x2c48480150d8e 0x243218011115a))))) (q (q (q (q (w 0x2c48480011a7a 0x243c00989110022 0x2c34000400f8022 0x56272879c8027) (w 0x23144838b93149e 0x18b43e989691216 0x9e00380010022 0x9c17780370039)) (q (w 0x16bc1ca81d9065a 0x4c48482690732 0x40c007890f0182 0x2431687d11312) (w 0x24440008107104e 0x24440008d750022 0x440d040098022 0xcac004c00f0012))) (q (q (w 0x2422007c0110002 0x3c488800b014a 0x2447389070206 0x600380010022) (w 0x401f8695115d 0x1c48d89171192 0x24347891c8013 0x26003891b0002)) (q (w 0x280a007c72f1655 0x34cc0004011837e 0x444014013859a 0x8d4302828516d2) (w 0x2dbc2d485150a1e 0xc0a685eb0e46 0x25a44a787dd0e52 0x190c004862b0fa6)))) (q (q (q (w 0x2ac19481bc8023 0x288400180010a4e 0x190c0df87d11312 0x15245b4894f12d2) (w 0x33a00ec62b0fa6 0x134460640278006 0x9c00e80298e0e 0x15240b58b691166)) (q (w 0x434a88a90036 0x1f4c4b487dd0da2 0xb3400886430c56 0x2200dc0130012) (w 0x4e009801b1706 0x2da40144017802e 0x25a42a4816b003a 0x6e321862b0fa6))) (q (q (w 0xac69a84e71399 0x147c14d82d516ee 0xa600384950886 0xa449280270035) (w 0x18ac3ee86d11256 0x24e4008882d0012 0x22dc48080010d1a 0xc200dc013002e)) (q (w 0x23c196801d028a 0x23c4030820306d2 0x236429380c10036 0x26243e989c11256) (w 0x44004862b0fa2 0x5c45b868d1272 0x249200dc0130002 0x236400480290032)))))) (q (q (q (q (q (w 0x22dc34689391256 0x1e144e540198002 0x18410186e10046 0x1f4147801911e2) (w 0x149c008882d0036 0x270449588d91202 0x18ac3e889890fa6 0x22dc34689390012)) (q (w 0x460098001002e 0x149c00886890019 0x8d415040138002 0x26e427284d10b76) (w 0x2b4456f805d1506 0x3ec00bc5bd060a 0xc0048643105e 0xc8c0098011125e))) (q (q (w 0x249c27283788033 0xa45688a831372 0x50469888f3060a 0x190c00085270032) (w 0x4c008892f0006 0x4400080830646 0x5a009c0010d1e 0x5e19780fb0c86)) (q (w 0x4008868f1205 0x5c33040138026 0x24ac46c80090d0a 0x4449b8693116e) (w 0x4c41680130002 0x134461d8784802f 0x2b4454189b909ca 0x190c00085270646)))) (q (q (q (w 0x23643428661060a 0x434988b71256 0x50400889370016 0x20c2008c013002e) (w 0x225c4f482ed061a 0x9a423a40138022 0xb146a1857300aa 0x11cc08183231702)) (q (w 0x1f444c487dd0e52 0x5e008862d05da 0xb0c5b4857b0a7d 0xca430386030cee) (w 0x350c6888481065a 0x256c3ee87290fa6 0x40c004862d0fa2 0x13941f240198022))) (q (q (w 0x2d45a480870b72 0x14217826b02ba 0x1cc1d183a5100a 0x643628b0d0fde) (w 0x2b0c14f806905ce 0x29f445980250206 0x1f4c2398001002e 0x256c3ee86d10e52)) (q (w 0x4431687d11312 0x30400980030012 0x46c01080248007 0x10cc239852703ae) (w 0x6e34a80008027 0x1cc002817b1691 0xb9c00c86c5161a 0x1ca40818ac3053e))))) (q (q (q (q (w 0x1f444c4895b0fba 0x229400480110c5a 0x434a80171166 0x400180170026) (w 0x1c02840038022 0x2b7c00a89b88027 0x4418285bd15a2 0x190c19188dd125e)) (q (w 0x40c0b580158012 0x5e00486430022 0x2ef4162867513bd 0x9a4007895f1312) (w 0xc8c0818017124e 0x149c028800c801f 0x3c00384730002 0x22e2003c0110006))) (q (q (w 0xe00180070036 0x42003c5b90185 0x1b44035400d9aea 0x1f41b2828f0fba) (w 0x18ac3e9894f12d2 0xa007c0110012 0x954187400d801a 0x4c49d8323002a)) (q (w 0x40c00184730002 0x40418011001a 0xe000868f001a 0x6400286c51691) (w 0x1c14f82e700e6 0x1f74394892b11b2 0x7c4c487d312d2 0x256c0818ac3161a)))) (q (q (w 0x24dc00486290fa2 0x2b0c00780110006 0x7c49588d90206 0x4431487d112b6) (w 0x1a14002c003126e 0x58c54140078002 0xc142de8adf15a2 0x14005892511b2)) (q (w 0x40c00180090c86 0x1c33083230022 0x2003c0050002 0xc00388b70d26) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h63 h64 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2678112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨⟨Z179,Z4028,Z179,Z179⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u12 Z521 12),(R Z4129 u56 56),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u14 Z1514 14),Z2387,Z3517⟩,⟨Z898,(R Z1762 u100 100),Z2639,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3968,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1107 85),Z2026,(R u121 Z3027 121)⟩,⟨⟨(R Z352 u69 69),Z4047,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2274 u76 76) u100 100),Z3318⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,(R u27 Z1559 27),Z2421,Z3574⟩,⟨Z932,(R u36 Z1819 36),Z2691,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1158 85),Z2086,Z3105⟩,⟨⟨(R u65 Z434 65),Z4083,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2322 101),Z3384⟩,⟨Z724,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u128 Z2480 128),Z3639⟩,⟨Z989,(R u101 Z1891 101),(R Z2776 u56 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,Z2154,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z473 12),Z4099,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1470,(R u14 Z2347 14),Z3465⟩,⟨Z823,Z1712,Z2583,Z3670⟩,⟨Z1037,(R u37 Z1913 37),Z2839,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z270 u5 5),Z4032,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1268 121),Z2217,(R u128 Z3304 128)⟩,⟨⟨(R u27 Z532 27),Z4134,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u14 Z1519 14),(R u63 Z2392 63),Z3525⟩,⟨Z904,(R u36 Z1773 36),Z2644,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3975,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,Z2047,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z375 u16 16),Z4068,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1319,(R u37 Z2281 37),Z3323⟩,⟨⟨Z657,Z4152,Z657,Z657⟩,(R u63 (R u27 Z1566 27) 63),Z2437,Z3579⟩,⟨(R u27 Z944 27),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),(R u121 Z2102 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1431,Z2332,Z3433⟩,⟨Z755,(R u128 Z1648 128),(R u57 Z2490 57),Z3651⟩,⟨Z1001,(R u101 Z1896 101),Z2791,Z3833⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,Z1219,(R Z2164 u122 122),(R u128 Z3187 128)⟩,⟨⟨(R u14 Z478 14),Z4116,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u85 Z1487 85),Z2358,Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1726 36),(R Z2591 u122 122),Z3701⟩,⟨Z1041,(R u101 Z1935 101),(R u128 Z2887 128),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨⟨(R Z326 u5 5),Z4039,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1288,Z2221,(R u128 Z3308 128)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4138,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1537,(R u63 Z2399 63),Z3550⟩,⟨Z922,Z1785,Z2675,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3979,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R Z2058 u100 100),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z403,Z4072,Z403,Z403⟩,(R Z1337 u122 122),(R u37 Z2291 37),Z3331⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4157,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1582,(R (R Z2459 u16 16) u64 64),Z3615⟩,⟨(R u27 Z956 27),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u101 (R u85 Z2742 85) 101),Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,Z2135,(R u121 Z3150 121)⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,(R (R Z1441 u76 76) u91 91),(R u14 Z2339 14),Z3439⟩,⟨Z765,(R u37 (R u1 Z1666 1) 37),Z2548,Z3656⟩,⟨(R (R Z1014 u28 28) u52 52),Z1905,Z2797,Z3858⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4019,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1224,(R Z2169 u122 122),(R u128 Z3200 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4120 u56 56),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1501,Z2369,Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),Z1732,Z2607,Z3710⟩,⟨(R u21 Z1049 21),(R u101 Z1939 101),(R u128 Z2896 128),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1086 21),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z335,Z4043,Z335,Z335⟩,(R Z1309 u28 28),Z2255,(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4143,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1553,Z2409,Z3566⟩,⟨Z927,Z1810,Z2682,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R u128 Z3095 128)⟩,⟨⟨(R u1 Z408 1),Z4076,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1352 27),(R u101 Z2311 101),Z3339⟩,⟨⟨(R u14 Z690 14),(R Z4163 u56 56),(R u14 Z690 14),(R u14 Z690 14)⟩,Z1608,(R u128 Z2469 128),Z3619⟩,⟨Z972,(R u37 Z1882 37),Z2770,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,(R Z2142 u58 58),Z3178⟩,⟨⟨(R u14 Z465 14),(R Z4095 u56 56),(R u14 Z465 14),(R u14 Z465 14)⟩,(R u21 Z1449 21),Z2343,Z3454⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨Z1020,(R u37 Z1909 37),(R u63 Z2823 63),Z3862⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4024,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1228,Z2188,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z516 12),Z4125,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u14 Z1510 14),(R Z2381 u78 78),Z3510⟩,⟨Z883,Z1757,(R (R Z2618 u52 52) u59 59),Z3716⟩,⟨(R u85 Z1061 85),(R u37 Z1959 37),(R u128 Z2903 128),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3901,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4029,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u57 Z1245 57),(R Z2196 u59 59),(R u128 Z3301 128)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4130,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1515,(R u63 Z2388 63),Z3519⟩,⟨Z899,Z1765,Z2641,Z3724⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3970,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u36 Z2029 36),(R u121 Z3028 121)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,Z1315,(R (R Z2275 u76 76) u100 100),Z3319⟩,⟨⟨(R u14 Z628 14),Z4149,(R u14 Z628 14),(R u14 Z628 14)⟩,(R u63 (R u27 Z1560 27) 63),Z2426,Z3575⟩,⟨Z936,(R u36 Z1822 36),(R Z2697 u100 100),Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),(R u121 Z2093 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2325,Z3388⟩,⟨(R Z747 u16 16),Z1635,(R u128 Z2481 128),Z3644⟩,⟨Z990,(R u101 Z1892 101),(R Z2777 u56 56),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4009 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,Z2156,(R Z3183 u58 58)⟩,⟨⟨(R u12 Z474 12),Z4100,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u85 Z1475 85),(R u14 Z2348 14),Z3467⟩,⟨(R (R Z826 u76 76) u78 78),(R u36 Z1723 36),Z2586,Z3672⟩,⟨Z1038,(R u37 Z1915 37),Z2851,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨⟨Z285,Z4035,Z285,Z285⟩,(R u121 Z1271 121),Z2218,(R u128 Z3305 128)⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,(R u14 Z1520 14),(R u63 Z2394 63),Z3540⟩,⟨Z906,(R u36 Z1774 36),Z2645,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1130 21),Z2051,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z400,Z4069,Z400,Z400⟩,Z1325,(R u37 Z2284 37),Z3325⟩,⟨⟨Z660,(R Z4154 u56 56),Z660,Z660⟩,(R u63 Z1569 63),(R (R Z2456 u44 44) u64 64),Z3591⟩,⟨(R u27 Z945 27),(R (R u36 Z1840 36) u44 44),(R u37 (R u21 Z2719 21) 37),Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3997,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1169 85),(R u121 Z2106 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1433,(R u14 Z2333 14),Z3434⟩,⟨Z759,(R u128 Z1650 128),Z2511,Z3652⟩,⟨(R Z1010 u28 28),(R u101 Z1898 101),Z2792,Z3835⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4013,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1220,(R Z2166 u122 122),(R u128 Z3188 128)⟩,⟨⟨Z495,Z4117,Z495,Z495⟩,(R u85 Z1490 85),Z2361,Z3496⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1727 36),(R Z2592 u122 122),Z3703⟩,⟨(R u21 Z1044 21),(R u101 Z1936 101),(R u128 Z2890 128),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z331,Z4040,Z331,Z331⟩,Z1293,Z2222,(R u128 Z3309 128)⟩,⟨⟨(R u12 Z567 12),Z4139,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1539,(R u63 Z2401 63),Z3551⟩,⟨Z923,Z1791,Z2677,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R Z2059 u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,(R Z1338 u122 122),(R u101 Z2304 101),Z3333⟩,⟨⟨(R u14 Z678 14),Z4158,(R u14 Z678 14),(R u14 Z678 14)⟩,Z1587,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3616⟩,⟨Z959,(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4001,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R (R Z2138 u44 44) u58 58),(R Z3155 u127 127)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4092,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R (R Z1443 u76 76) u91 91),Z2340,Z3445⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z2551,Z3658⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1906 37),Z2803,Z3859⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4020,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1225,Z2170,(R Z3209 u122 122)⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,(R u14 Z1503 14),Z2372,Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),Z1737,Z2613,Z3712⟩,⟨(R u21 Z1050 21),(R u101 Z1940 101),(R u128 Z2899 128),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),(R u36 Z2016 36),(R u121 Z2943 121)⟩,⟨⟨Z343,Z4044,Z343,Z343⟩,(R (R Z1310 u28 28) u58 58),Z2261,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4144 u56 56),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u27 Z1554 27),Z2412,Z3569⟩,⟨Z929,Z1811,Z2684,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1154,(R u57 Z2074 57),(R u128 Z3096 128)⟩,⟨⟨(R u1 Z415 1),Z4077,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u27 Z1355 27),(R u101 Z2316 101),Z3341⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z4165,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,(R (R Z1628 u28 28) u64 64),(R u128 Z2473 128),Z3620⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),Z2771,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4005,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1205 u56 56),(R (R Z2143 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4096 u56 56),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R u21 Z1452 21),(R u14 Z2344 14),Z3456⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨Z1021,(R u37 Z1910 37),(R u63 Z2824 63),Z3863⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4025,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1230,(R (R Z2191 u44 44) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4126,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,Z1511,Z2382,Z3512⟩,⟨Z894,Z1758,(R (R Z2619 u52 52) u59 59),Z3718⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),Z2908,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3903,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1069 85),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4030 u56 56),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 (R u27 Z1248 27) 57),Z2198,(R u128 Z3302 128)⟩,⟨⟨(R u27 Z528 27),Z4131,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u14 Z1516 14),Z2389,Z3521⟩,⟨Z901,(R u36 Z1770 36),Z2642,Z3752⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3971,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R Z2035 u56 56),(R u121 Z3039 121)⟩,⟨⟨Z369,Z4065,Z369,Z369⟩,Z1316,Z2276,Z3321⟩,⟨⟨(R Z644 u5 5),(R Z4150 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u63 Z1562 63),(R Z2432 u127 127),Z3577⟩,⟨(R u27 Z941 27),(R u36 Z1825 36),Z2700,Z3783⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R u85 Z1166 85),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z440 65),Z4085,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2329,Z3399⟩,⟨(R Z748 u16 16),(R u128 Z1639 128),Z2483,Z3645⟩,⟨Z992,(R u101 Z1894 101),Z2778,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4010 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,Z2158,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u12 Z475 12),Z4114,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1481 85),(R u14 Z2349 14),Z3488⟩,⟨(R (R Z829 u76 76) u78 78),(R u36 Z1724 36),(R Z2588 u122 122),Z3689⟩,⟨Z1039,Z1931,(R Z2856 u127 127),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4036,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u121 Z1280 121),Z2219,(R u128 Z3306 128)⟩,⟨⟨Z556,Z4136,Z556,Z556⟩,Z1527,Z2395,Z3545⟩,⟨Z908,(R u36 Z1775 36),Z2646,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3977 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1131 21),Z2053,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z401,Z4070,Z401,Z401⟩,Z1328,(R u37 Z2285 37),Z3327⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4155 u56 56),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R u63 (R u27 Z1571 27) 63),(R (R Z2457 u16 16) u44 44),Z3613⟩,⟨Z946,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u37 (R u21 Z2720 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1170 85),Z2117,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1435,Z2335,Z3436⟩,⟨Z762,Z1653,(R u121 Z2516 121),Z3653⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1901 101),Z2793,Z3840⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4014,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1221,(R Z2167 u122 122),(R u128 Z3198 128)⟩,⟨⟨Z505,Z4118,Z505,Z505⟩,(R u85 Z1493 85),Z2366,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1728 36),(R Z2593 u122 122),Z3707⟩,⟨(R u21 Z1046 21),(R u101 Z1937 101),(R u128 Z2893 128),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,Z1296,Z2250,(R u128 Z3310 128)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4141,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1544,(R u63 Z2402 63),Z3563⟩,⟨Z924,Z1808,Z2678,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2064,(R u128 Z3083 128)⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,(R Z1339 u122 122),(R u101 Z2307 101),Z3334⟩,⟨⟨(R u14 Z688 14),Z4159,(R u14 Z688 14),(R u14 Z688 14)⟩,(R (R Z1601 u91 91) u127 127),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3617⟩,⟨Z968,(R u37 Z1874 37),(R u101 (R u85 Z2746 85) 101),Z3811⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨⟨(R u12 Z462 12),Z4093,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1445 u76 76) u91 91),Z2341,Z3446⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),Z2560,Z3660⟩,⟨Z1016,(R u37 Z1907 37),Z2804,Z3860⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4021,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1226,Z2181,(R u63 Z3227 63)⟩,⟨⟨(R u12 Z513 12),Z4122,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1504,(R Z2378 u78 78),Z3508⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,(R (R Z2615 u52 52) u59 59),Z3713⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u128 Z2900 128),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3966,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1105 85),Z2020,(R u121 Z2944 121)⟩,⟨⟨Z344,Z4045,Z344,Z344⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2271 u76 76) u100 100),(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4145,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u63 Z1557 63),Z2413,Z3570⟩,⟨Z930,(R Z1813 u100 100),Z2686,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R u57 Z2076 57),(R u128 Z3097 128)⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1358 27),(R u101 Z2317 101),Z3372⟩,⟨(R (R u14 Z695 14) u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u128 Z2475 128),Z3632⟩,⟨(R Z983 u91 91),(R u101 Z1889 101),Z2773,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u56 56),Z2148,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4097,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R u21 Z1456 21),(R u14 Z2345 14),Z3458⟩,⟨Z812,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u52 52) u58 58),Z3666⟩,⟨Z1026,(R u37 Z1911 37),(R Z2829 u56 56),Z3864⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4026,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1235,(R (R Z2193 u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z519 12),Z4127,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u14 Z1512 14),Z2383,Z3514⟩,⟨Z896,(R Z1760 u100 100),Z2630,Z3719⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),(R u57 Z2923 57),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3904,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1073 85),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨⟨Z247,Z4031,Z247,Z247⟩,(R u57 (R u27 Z1251 27) 57),Z2211,(R u128 Z3303 128)⟩,⟨⟨(R u27 Z531 27),Z4133,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1518,(R u63 Z2390 63),Z3524⟩,⟨Z903,(R u36 Z1771 36),Z2643,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,Z2046,Z3052⟩,⟨⟨Z372,Z4066,Z372,Z372⟩,Z1317,(R u37 Z2278 37),Z3322⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,(R u63 Z1563 63),Z2435,Z3578⟩,⟨Z943,(R u36 Z1831 36),(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3995,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u27 Z1367 27) u59 59),Z2330,Z3432⟩,⟨(R Z749 u16 16),(R u128 Z1647 128),Z2488,Z3649⟩,⟨Z995,(R u101 Z1895 101),Z2790,Z3830⟩⟩,⟨⟨⟨Z139,Z4011,Z139,Z139⟩,Z1218,Z2161,(R u128 Z3186 128)⟩,⟨⟨(R u14 Z476 14),Z4115,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u85 Z1482 85),Z2356,Z3491⟩,⟨Z830,(R u36 Z1725 36),(R Z2589 u122 122),Z3694⟩,⟨Z1040,(R u101 Z1932 101),(R Z2858 u127 127),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3914 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨⟨(R Z323 u5 5),Z4037,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1282 u91 91),Z2220,(R u128 Z3307 128)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4137 u56 56),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1533,(R u63 Z2398 63),Z3546⟩,⟨Z920,Z1782,Z2674,Z3760⟩⟩,⟨⟨⟨Z61,Z3978,Z61,Z61⟩,(R u21 Z1133 21),Z2057,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z402,Z4071,Z402,Z402⟩,(R Z1336 u122 122),(R u37 Z2287 37),Z3328⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4156,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R u63 (R u27 Z1572 27) 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3614⟩,⟨(R u27 Z954 27),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u101 (R u85 Z2736 85) 101),Z3791⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3999,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1171 85),Z2122,(R u121 Z3138 121)⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,Z1438,(R u14 Z2336 14),Z3437⟩,⟨Z763,Z1659,Z2541,Z3654⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),Z2796,Z3854⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4017,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1222,(R Z2168 u122 122),(R u128 Z3199 128)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4119,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1500,Z2367,Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),Z1729,Z2594,Z3708⟩,⟨(R u21 Z1048 21),(R u101 Z1938 101),(R u128 Z2894 128),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3962,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),Z2009,(R u121 Z2941 121)⟩,⟨⟨Z334,Z4042,Z334,Z334⟩,Z1305,Z2252,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4142,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,(R Z1550 u78 78),Z2404,Z3564⟩,⟨Z925,Z1809,Z2680,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R u57 Z2067 57),(R u128 Z3085 128)⟩,⟨⟨Z406,(R Z4075 u56 56),Z406,Z406⟩,(R Z1340 u122 122),(R u101 Z2310 101),Z3337⟩,⟨⟨(R u14 Z689 14),(R Z4162 u56 56),(R u14 Z689 14),(R u14 Z689 14)⟩,Z1606,(R u128 Z2467 128),Z3618⟩,⟨Z969,(R u37 Z1878 37),Z2753,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4003,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1193,(R (R Z2141 u44 44) u58 58),Z3166⟩,⟨⟨(R u12 Z463 12),Z4094,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1447,(R u14 Z2342 14),Z3452⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨Z1017,(R u37 Z1908 37),Z2806,Z3861⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4023,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1227,Z2183,(R u63 Z3231 63)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4124,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,Z1507,(R Z2379 u78 78),Z3509⟩,⟨(R u85 (R u65 Z875 65) 85),Z1756,(R (R Z2616 u52 52) u59 59),Z3715⟩,⟨(R u85 Z1060 85),Z1958,(R u128 Z2902 128),Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,Z3967,Z35,Z35⟩,(R u85 Z1106 85),(R u36 Z2022 36),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z4046 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2273 u76 76) u100 100),Z3317⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4146,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R u27 Z1558 27),Z2415,Z3572⟩,⟨Z931,(R Z1814 u100 100),Z2688,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R u57 Z2080 57),(R Z3102 u122 122)⟩,⟨⟨(R u1 Z421 1),Z4082,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2320 101),Z3375⟩,⟨(R (R u14 Z697 14) u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u128 Z2478 128),Z3635⟩,⟨(R Z988 u91 91),(R u101 Z1890 101),(R Z2775 u56 56),Z3822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,Z2152,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4098,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,(R u21 Z1461 21),Z2346,Z3460⟩,⟨Z813,(R u101 (R u65 Z1704 65) 101),Z2577,Z3668⟩,⟨Z1036,(R u37 Z1912 37),Z2838,Z3866⟩⟩,⟨⟨⟨Z173,Z4027,Z173,Z173⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2194 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4128,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,Z1513,(R u63 Z2385 63),Z3515⟩,⟨Z897,(R Z1761 u100 100),Z2636,Z3721⟩,⟨(R u85 Z1065 85),(R u37 Z1962 37),(R u57 Z2924 57),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
