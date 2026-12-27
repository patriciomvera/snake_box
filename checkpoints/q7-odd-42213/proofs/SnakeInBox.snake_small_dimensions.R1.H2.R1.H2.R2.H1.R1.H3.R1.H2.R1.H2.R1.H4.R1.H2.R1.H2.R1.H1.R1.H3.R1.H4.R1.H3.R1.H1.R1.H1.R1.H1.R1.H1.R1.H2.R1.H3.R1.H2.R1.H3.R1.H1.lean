import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2749370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654083887216) (lf 57349) (lf 57349)) (lf 16040583343) (lf 414377900465750036) (lf 3326211)) (node (lf 13490266249) (lf 8389107757) (lf 141302345490653) (lf 3244397)) (node (lf 12349243528) (lf 1630279) (lf 876643) (lf 16912769148)) (node (lf 26940786647049) (lf 6241755149) (lf 2072825) (lf 16912449603))) (node (node (lf 2483101701) (lf 797232803100295312) (lf 122060220711062) (lf 3326245)) (node (lf 936845489248239752) (lf 516143) (lf 59380406698052) (lf 1179715)) (node (lf 516119) (lf 118210990497927) (lf 8855504637150434525356) (lf 138549740404776)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 8389615707) (lf 15034122324))) (node (node (lf 1543577607) (lf 32988906012692) (lf 1567320846287716428) (lf 3350935)) (node (lf 10537312403) (lf 1597507) (lf 130857454854310) (lf 1278006)) (node (lf 55528088969221) (lf 114912455614661) (lf 132507192058031) (lf 139650057355316)) (node (lf 1053944579064430754) (lf 62127843434569) (lf 2089087) (lf 138552827412566))) (node (node (lf 1122313) (lf 1531963) (lf 1826911) (lf 3178833)) (node (lf 5838659603) (lf 97926681079912863791333380) (lf 132506789388457) (lf 12080930868)) (node (lf 30239321546759) (lf 1679555) (lf 141303419314385) (lf 13423370312)) (node (lf 4228259887) (lf 132506252353681) (lf 141304358969569) (lf 139653278580836)))) (node (node (node (lf 1106053) (lf 7583703087) (lf 1761367) (lf 3227913)) (node (lf 112710479126669) (lf 139100906021021) (lf 123709958095056) (lf 3285391)) (node (lf 119857237680274) (lf 56630687899719) (lf 1941613) (lf 11274838056)) (node (lf 26391030824968) (lf 14832738501) (lf 2072805) (lf 116561655005256))) (node (node (lf 4630814725) (lf 3959857203) (lf 6241869851) (lf 3326247)) (node (lf 3422724115) (lf 69823216705591) (lf 1062977070777794724) (lf 14362476630)) (node (lf 4228079639) (lf 127008023044231) (lf 69826572574823) (lf 13087703092)) (node (lf 483375) (lf 4058707078566841466894) (lf 8255135803) (lf 15772319828))) (node (node (lf 4764917767) (lf 846777897163456660) (lf 121510733455517) (lf 3260741)) (node (lf 117108525670547) (lf 811075) (lf 130857387475110) (lf 14228357204)) (node (lf 88255274378863047984037892) (lf 1044949476249747652) (lf 140203773452463) (lf 14227767350)) (node (lf 7315267629) (lf 123709085573321) (lf 69826371108926) (lf 1835115))) (node (node (lf 1188989884648439812) (lf 4228341811) (lf 69825364418639) (lf 3277139)) (node (lf 5838921751) (lf 112713432342661) (lf 136905372803273) (lf 1335363)) (node (lf 56628540137479) (lf 1794255) (lf 9445818464107210014896) (lf 14362894422)) (node (lf 7449468967) (lf 6107603027) (lf 141304224686305) (lf 136354877866086)))) (node (node (node (lf 1204359) (lf 11216124826914795126824) (lf 47834259308566) (lf 3277077)) (node (lf 113809185431687) (lf 1135011022429913260) (lf 140752589652176) (lf 3187075)) (node (lf 846763051944411276) (lf 56630151012359) (lf 68727060930637) (lf 117659019165736)) (node (lf 128104984289447) (lf 14832738445) (lf 1876149) (lf 126457259802696))) (node (node (lf 13221568645) (lf 3959840787) (lf 14967087323) (lf 3309867)) (node (lf 10403094675) (lf 8523341879) (lf 61029808136231) (lf 1925264)) (node (lf 811043) (lf 1646665) (lf 69826438291535) (lf 15033860148)) (node (lf 1417379) (lf 14966972615) (lf 68727731888189) (lf 139652204838996))) (node (node (lf 11208302727) (lf 34088551858214) (lf 123709890928797) (lf 3227975)) (node (lf 12147925125) (lf 46734412161093) (lf 136905372803303) (lf 15436316774)) (node (lf 125906229469349) (lf 1044949476249731208) (lf 62129856946257) (lf 15435874358)) (node (lf 3984766962290204639244) (lf 132505178579145) (lf 140754603065566) (lf 16913268860))) (node (node (lf 13490004103) (lf 12685107355) (lf 123710025195735) (lf 3342685)) (node (lf 117657878806662) (lf 125908377247941) (lf 9150666052579048063176) (lf 14362632278)) (node (lf 127005338443943) (lf 1679437) (lf 9445818463007429755056) (lf 15302418532)) (node (lf 11879702695) (lf 102157552558725185994768402) (lf 1157563659344281824) (lf 16108052592)))) (node (node (node (lf 1597587) (lf 97318390276241) (lf 14899929286) (lf 3195173)) (node (lf 792713258540826760) (lf 8523341883) (lf 59930162520133) (lf 1335440)) (node (lf 990895282651824268) (lf 98531217821735768159698950) (lf 110016382146554406048989228) (lf 11275165736)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 16712016057) (lf 136352864600136))) (node (node (lf 13221666949) (lf 33538661834773) (lf 1810525) (lf 3326257)) (node (lf 46732801122323) (lf 516157) (lf 131407277777095) (lf 17046831230)) (node (lf 29140078370853) (lf 43985364631620) (lf 110621361578709332567638062) (lf 15772057652)) (node (lf 1532079) (lf 14966972559) (lf 68727664771132) (lf 14362173526))) (node (node (lf 11208417415) (lf 12416622761) (lf 121510330736797) (lf 3244363)) (node (lf 117108525670533) (lf 55530236715013) (lf 136904835915945) (lf 16644276344)) (node (lf 1368103) (lf 876623) (lf 62129789829168) (lf 16643981366)) (node (lf 15906349229) (lf 132505178579089) (lf 140203706269886) (lf 15772450916))) (node (node (lf 13490004101) (lf 8389107771) (lf 140202833862863) (lf 3309923)) (node (lf 10067542152) (lf 7822338331541218279556) (lf 9150666052578913616040) (lf 1335403)) (node (lf 1384489) (lf 6241755205) (lf 811091) (lf 1925187)) (node (lf 12819226791) (lf 51132995510293) (lf 3227907) (lf 17046683755))))) (node (node (node (node (node (lf 155653) (lf 138555109113976) (lf 155653) (lf 155653)) (lf 16040452239) (lf 50583239688212) (lf 3350935)) (node (lf 7379454313395251101828) (lf 68723570810925) (lf 141302345490641) (lf 3309933)) (node (lf 102814874558611) (lf 47834058006599) (lf 1007723) (lf 17046986878)) (node (lf 26391030841380) (lf 14027432133) (lf 2040037) (lf 16913031292))) (node (node (lf 4630585349) (lf 1080961229026328744) (lf 6376104027) (lf 3211559)) (node (lf 1204243) (lf 8523341871) (lf 59380406698020) (lf 1597584)) (node (lf 778263) (lf 127007083520135) (lf 9298240007368015970476) (lf 139649252048936)) (node (lf 8560118009301034107016) (lf 5302181903) (lf 8389615675) (lf 125358553464916))) (node (node (lf 2617319431) (lf 29140413874196) (lf 123709890978005) (lf 3178821)) (node (lf 12147925139) (lf 565315) (lf 1071984270166769830) (lf 1278019)) (node (lf 55528894341157) (lf 128106595147973) (lf 140203907735759) (lf 548918)) (node (lf 1417261) (lf 62127843418185) (lf 69827176546398) (lf 139652339056726))) (node (node (lf 40134925950983) (lf 4228358203) (lf 69825364451415) (lf 3211601)) (node (lf 47832446984211) (lf 97926681115943859833552900) (lf 136904835899593) (lf 442403)) (node (lf 56628540153895) (lf 1794253) (lf 141303419314353) (lf 14227767363)) (node (lf 7449485359) (lf 8855446076609906966728) (lf 141304358904033) (lf 15435915366)))) (node (node (node (lf 1204357) (lf 3288703017) (lf 52232641372183) (lf 3326217)) (node (lf 112710479093893) (lf 103915996946589) (lf 140752589668572) (lf 3309935)) (node (lf 119859250946194) (lf 47833655336967) (lf 68727060930661) (lf 13087604776)) (node (lf 97318121824421) (lf 15906480325) (lf 2072789) (lf 117661166649416))) (node (node (lf 9463472261) (lf 3557187603) (lf 6376087635) (lf 3162411)) (node (lf 5570207763) (lf 8523341883) (lf 1892455) (lf 1835152)) (node (lf 303139) (lf 7896134315035445444742) (lf 62129856897071) (lf 109963242962996)) (node (lf 876603) (lf 14027448519) (lf 114248139091603012690067514) (lf 131955623329876))) (node (node (lf 4765048839) (lf 34638307680295) (lf 139103053766813) (lf 3293509)) (node (lf 10537312389) (lf 1614019) (lf 132506789404901) (lf 14362574934)) (node (lf 88255274414894044026257412) (lf 936859236700815496) (lf 8855513644349823500462) (lf 14362001462)) (node (lf 4094009381) (lf 132506252353743) (lf 141304358887647) (lf 1925344))) (node (node (lf 9731907719) (lf 8254906427) (lf 6376054863) (lf 3178845)) (node (lf 47832446984199) (lf 125908377215173) (lf 136905372803241) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1925327) (lf 8892402629997261095088) (lf 1835075)) (node (lf 4228243471) (lf 5704933395) (lf 141303956250849) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 51682885550102) (lf 3293461)) (node (lf 113811198713999) (lf 1564735) (lf 6913040483) (lf 3219847)) (node (lf 990878240020267148) (lf 56630687883271) (lf 68727060930605) (lf 15033761832)) (node (lf 128104984289445) (lf 15906480269) (lf 1745077) (lf 13422649416))) (node (node (lf 10000375941) (lf 92484965266054652776169490) (lf 14832853147) (lf 3326251)) (node (lf 10403111059) (lf 8523341871) (lf 60480052543558) (lf 16107307120)) (node (lf 1351843) (lf 44535120453701) (lf 69826438291503) (lf 125356405981236)) (node (lf 1532077) (lf 16040714439) (lf 68726792364093) (lf 15034138710))) (node (node (lf 13355786375) (lf 34088551858198) (lf 139103322218701) (lf 3342663)) (node (lf 14295408773) (lf 55530505183301) (lf 132506789404873) (lf 1278059)) (node (lf 125905424130181) (lf 647245) (lf 62129856946225) (lf 876598)) (node (lf 12685025453) (lf 114912724066449) (lf 140754603065534) (lf 17047486590))) (node (node (lf 9731907717) (lf 12819325083) (lf 140202833862875) (lf 3318163)) (node (lf 12416376981) (lf 117111747289221) (lf 9150666052579048063144) (lf 1835171)) (node (lf 127004935774343) (lf 5436448837) (lf 1007715) (lf 15435874371)) (node (lf 12819243183) (lf 1744981) (lf 3162371) (lf 16644923512)))) (node (node (node (lf 873787397950718084) (lf 132503030833321) (lf 122060220711062) (lf 3227941)) (node (lf 936828446616682632) (lf 4228309039) (lf 59930162520101) (lf 11275468840)) (node (lf 221207) (lf 118211393167559) (lf 110016824881924623630434348) (lf 15771959336)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 141303956185273) (lf 138551887888456))) (node (node (lf 13221798021) (lf 29140480991253) (lf 68725718605909) (lf 3277107)) (node (lf 46732801122309) (lf 516145) (lf 128108608413863) (lf 1335452)) (node (lf 55528357437477) (lf 40136872591368) (lf 110621361574202983892762670) (lf 131953475846196)) (node (lf 1925295) (lf 16040714383) (lf 563017030879117372) (lf 15772336214))) (node (node (lf 13355901063) (lf 16711622837) (lf 139103053652125) (lf 3260747)) (node (lf 117110136348821) (lf 55531042086981) (lf 128108608430249) (lf 16912711804)) (node (lf 30239724216359) (lf 876635) (lf 62129789599792) (lf 16912449590)) (node (lf 15906218125) (lf 132506252353737) (lf 141304359002353) (lf 131956697071716))) (node (node (lf 11342585993) (lf 68723570860085) (lf 140202699612375) (lf 3342691)) (node (lf 12349259924) (lf 8412634141899923931268) (lf 1925227) (lf 1925283)) (node (lf 26940786663461) (lf 7315497029) (lf 811059) (lf 1925315)) (node (lf 11745419407) (lf 50583239802948) (lf 3252619) (lf 17047576702))))) (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (lf 1450033) (lf 121510330671253) (lf 3178761)) (node (lf 86321394720901) (lf 11658900734477227950124) (lf 141302345474257) (lf 3342701)) (node (lf 120407060603027) (lf 56630151028807) (lf 1941739) (lf 98967321215016)) (node (lf 22542538801160) (lf 14832771277) (lf 2040021) (lf 17046683715))) (node (node (lf 2483200005) (lf 1080961229026328720) (lf 6241869907) (lf 3227943)) (node (lf 1543675923) (lf 1040447) (lf 55531914428452) (lf 13422952520)) (node (lf 778255) (lf 127008023109831) (lf 9298226494919463764140) (lf 12080037940)) (node (lf 385069) (lf 7449862223) (lf 8523833435) (lf 126458065109076))) (node (node (lf 4764803079) (lf 32988905898004) (lf 139103322218715) (lf 3195205)) (node (lf 14295408787) (lf 581699) (lf 127558852591782) (lf 1597596)) (node (lf 55528894275589) (lf 114912455614601) (lf 140203907735727) (lf 1597494)) (node (lf 3288703013) (lf 1513254010252525640) (lf 69827176546366) (lf 15302656100))) (node (node (lf 40134925950981) (lf 4094124083) (lf 6376087639) (lf 3293521)) (node (lf 3691175943) (lf 117111747322053) (lf 136904835899561) (lf 1335350)) (node (lf 56627600613383) (lf 1925325) (lf 132506789224625) (lf 14228676692)) (node (lf 4228243495) (lf 8855378520966094717072) (lf 141304224751857) (lf 15772467302)))) (node (node (node (lf 1335429) (lf 7583703085) (lf 51682885648454) (lf 3178773)) (node (lf 918828891648401540) (lf 139100905971869) (lf 1153045214564942032) (lf 3342703)) (node (lf 86322065875085) (lf 56629748359175) (lf 62129722662989) (lf 109962437656616)) (node (lf 101716705222823) (lf 13758931085) (lf 2072757) (lf 15034024008))) (node (node (lf 10000343173) (lf 3959873587) (lf 8255168603) (lf 3195179)) (node (lf 3422740499) (lf 4228309039) (lf 61029808365639) (lf 15302000740)) (node (lf 319523) (lf 8486430125394151096454) (lf 69826572574799) (lf 116560312827956)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 2072701) (lf 136353669906516))) (node (node (lf 9597689991) (lf 34638307680279) (lf 123709890928845) (lf 3342661)) (node (lf 12147990677) (lf 1630403) (lf 128108608659657) (lf 1835164)) (node (lf 99517413531813) (lf 1044945627757707400) (lf 9372026984762365821102) (lf 1835062)) (node (lf 7315234853) (lf 123709085573265) (lf 141304358756543) (lf 16107962480))) (node (node (lf 92918464454791) (lf 4501284810151336230938) (lf 8523604055) (lf 3277149)) (node (lf 14429642899) (lf 117111478853765) (lf 132506789159081) (lf 13423108168)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 9445818464107209818288) (lf 1835203)) (node (lf 7449600047) (lf 6107619411) (lf 1157564759124410608) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 132503030849705) (lf 423386199232135190) (lf 3326229)) (node (lf 113261375774854) (lf 4228341815) (lf 106993846205060452603936802) (lf 3342715)) (node (lf 990895282651873428) (lf 98530627489893313900199942) (lf 68726792429645) (lf 125355600674856)) (node (lf 128105521225897) (lf 8707854109071898083468) (lf 2039929) (lf 15772221512))) (node (node (lf 13221601413) (lf 1482805) (lf 14967070875) (lf 3178801)) (node (lf 84672462880915) (lf 12819316910) (lf 60480052543526) (lf 16644178040)) (node (lf 1368227) (lf 40136939708425) (lf 110621361578709332567834702) (lf 126455917625396)) (node (lf 1925293) (lf 13893165199) (lf 68727664902236) (lf 125358687682646))) (node (node (lf 11208351879) (lf 30239925518358) (lf 123709890863261) (lf 3162443)) (node (lf 14295670933) (lf 55531042054213) (lf 132506789404841) (lf 1925276)) (node (lf 125906229436549) (lf 876621) (lf 62129722499121) (lf 1925174)) (node (lf 11879686285) (lf 132506252353741) (lf 140754602934462) (lf 126459138850916))) (node (node (lf 110510650499205) (lf 1548349) (lf 123710025162959) (lf 3162467)) (node (lf 12416360585) (lf 125908377182341) (lf 9150634525732254580904) (lf 15302156388)) (node (lf 783718705347707014) (lf 6241787981) (lf 1007699) (lf 15436636262)) (node (lf 11879702671) (lf 51132995625029) (lf 3187075) (lf 16912449643)))) (node (node (node (lf 1089541) (lf 132503030833297) (lf 14899929238) (lf 3260709)) (node (lf 936845489248256140) (lf 516151) (lf 55531981545509) (lf 12080775220)) (node (lf 516123) (lf 127007486189767) (lf 139104396091597) (lf 131952670539816)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 140754200363192) (lf 139651399532616))) (node (node (lf 7231862348606289805445) (lf 33538661720085) (lf 68725718556749) (lf 3309875)) (node (lf 1243022085866012676) (lf 499761) (lf 131407143297191) (lf 11275567144)) (node (lf 29139809902597) (lf 43985364631560) (lf 140203907735783) (lf 136351522422836)) (node (lf 1532067) (lf 8781650092566125265038) (lf 68726725247036) (lf 131955757547606))) (node (node (lf 13356032135) (lf 16711622825) (lf 9298167940976811278492) (lf 3293515)) (node (lf 1237015) (lf 55531042021381) (lf 136905372803301) (lf 17046929534)) (node (lf 25841275035655) (lf 12175328519692063703106) (lf 62129655382064) (lf 17046683702)) (node (lf 1433647) (lf 123709085524113) (lf 141304359002337) (lf 136354743648356))) (node (node (lf 13490069641) (lf 4094074925) (lf 140202699579599) (lf 3178861)) (node (lf 101165137297544) (lf 8412670170696942895236) (lf 893035) (lf 16107462768)) (node (lf 22542605918217) (lf 5167947789) (lf 679987) (lf 16107724912)) (node (lf 16040452263) (lf 50583239802900) (lf 3260675) (lf 136355548954736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654889193596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719401) (lf 120960574849172) (lf 3211529)) (node (lf 95118293082253) (lf 103916399665309) (lf 1153045214564942032) (lf 3211631)) (node (lf 120409073885339) (lf 43435608825863) (lf 1958123) (lf 11274731560)) (node (lf 26391030841352) (lf 15906513101) (lf 2039989) (lf 17047249022))) (node (node (lf 4630683653) (lf 3691421747) (lf 8255152219) (lf 3309863)) (node (lf 1812111379) (lf 4228341815) (lf 59380406452260) (lf 14228258900)) (node (lf 778303) (lf 118211393151111) (lf 1957999) (lf 12080144436)) (node (lf 483373) (lf 7449731087) (lf 8523833403) (lf 14227955796))) (node (node (lf 2617434119) (lf 12416622757) (lf 123709890977949) (lf 3227973)) (node (lf 99516339626131) (lf 680003) (lf 1071984270166769830) (lf 13423050824)) (node (lf 88253503491431971867082756) (lf 128106595147913) (lf 140203773452495) (lf 13422362678)) (node (lf 4094042157) (lf 1513271052884099148) (lf 69827176415294) (lf 15436873830))) (node (node (lf 1188972292462395396) (lf 8254890043) (lf 8523604059) (lf 3342673)) (node (lf 5838659591) (lf 125907840344261) (lf 128108474212521) (lf 548899)) (node (lf 56628540203047) (lf 1695939) (lf 9445818464107210014928) (lf 14362001475)) (node (lf 3154436111) (lf 5839167571) (lf 141304224751841) (lf 131956831289446)))) (node (node (node (lf 1597573) (lf 7583703081) (lf 51682885648406) (lf 3227925)) (node (lf 918828892453707908) (lf 139100905906333) (lf 140752589668560) (lf 3252619)) (node (lf 121506572181645) (lf 56630687948871) (lf 62129722662957) (lf 116559507521576)) (node (lf 97318121824393) (lf 15906611405) (lf 1876181) (lf 125357748158536))) (node (node (lf 11074084997) (lf 3691405331) (lf 4501428942933745877018) (lf 3244331)) (node (lf 10134659219) (lf 69823216672815) (lf 56631493189671) (lf 15436218470)) (node (lf 417827) (lf 8486466157489704943750) (lf 69826572574767) (lf 117659824472116)) (node (lf 1433773) (lf 16040730831) (lf 68727732019293) (lf 138552693194836))) (node (node (lf 10134560903) (lf 34638307581975) (lf 139103322218709) (lf 3211591)) (node (lf 14295474325) (lf 1613893) (lf 128108608659625) (lf 15302099044)) (node (lf 99517145063557) (lf 1044949476249747592) (lf 1974385) (lf 15301640246)) (node (lf 7315365933) (lf 123709085556937) (lf 140203773386943) (lf 16644833400))) (node (node (lf 11342520455) (lf 12819341499) (lf 8523604047) (lf 3293533)) (node (lf 14429642887) (lf 125907571875973) (lf 136904835670185) (lf 14228414548)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 15301640259)) (node (lf 4058562945784431820814) (lf 5839151123) (lf 1157564759124345056) (lf 16107044971)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 122609976533143) (lf 3178789)) (node (lf 114910844559501) (lf 516155) (lf 1876069) (lf 1278096)) (node (lf 990895282651873420) (lf 98531217785703672605851654) (lf 68726792429613) (lf 126455112319016)) (node (lf 128104984289417) (lf 1695823) (lf 17249018041) (lf 131954818023496))) (node (node (lf 11074183301) (lf 33538661834789) (lf 122060556427418) (lf 3244337)) (node (lf 1220629) (lf 4228358193) (lf 56631426072614) (lf 16912613500)) (node (lf 1351717) (lf 44535120453641) (lf 110620845065368920025317422) (lf 12080472116)) (node (lf 1433763) (lf 16040845519) (lf 68727664902204) (lf 126458199326806))) (node (node (lf 13355835527) (lf 34088551759894) (lf 139103322218653) (lf 3195211)) (node (lf 99516339626117) (lf 46734143692805) (lf 136904835915977) (lf 16107405424)) (node (lf 8412526040113556504708) (lf 745551) (lf 62129789829200) (lf 16107044918)) (node (lf 15906250925) (lf 123709085556881) (lf 1153061708313116862) (lf 15301697636))) (node (node (lf 11342520453) (lf 4094124085) (lf 140202833862871) (lf 3228003)) (node (lf 101165137297544) (lf 8412670172896167502018) (lf 9150666052579047833768) (lf 15436374118)) (node (lf 1035923583015338118) (lf 7315529805) (lf 1007667) (lf 876611)) (node (lf 16040468655) (lf 51132995624981) (lf 3195139) (lf 16913358972)))) (node (node (node (lf 1409359877) (lf 132503030800529) (lf 14430027926) (lf 3309861)) (node (lf 936845489248256136) (lf 8523341879) (lf 59930162274341) (lf 1179702)) (node (lf 778267) (lf 127008023060679) (lf 139104127590605) (lf 136350717116456)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 8523849851) (lf 117661971955796))) (node (node (lf 1105927) (lf 32988906012708) (lf 1567303803656110156) (lf 3309885)) (node (lf 1243039678052057092) (lf 4161241136) (lf 130857454854342) (lf 12080873524)) (node (lf 55528894308389) (lf 43985364615176) (lf 132507192058063) (lf 138550545711156)) (node (lf 1925307) (lf 1712209) (lf 1153060608667254972) (lf 136353804124246))) (node (node (lf 7305658333200028598407) (lf 136351858458792) (lf 9298154428528259072156) (lf 3342667)) (node (lf 3691175955) (lf 97926090784102505085681668) (lf 132506789388489) (lf 11275624488)) (node (lf 56628003282983) (lf 1695949) (lf 132507192107217) (lf 13422362691)) (node (lf 3288719399) (lf 132505178546321) (lf 141304358969585) (lf 138553766936676))) (node (node (lf 110512261177481) (lf 8389107765) (lf 123710025212113) (lf 3195245)) (node (lf 12349259912) (lf 8412670172895966150788) (lf 909419) (lf 16644333688)) (node (lf 26940786663433) (lf 7315628109) (lf 67076786634802) (lf 16644595832)) (node (lf 12819226767) (lf 46734747664404) (lf 3293443) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171a2d5c5030b55 0x202e15888098b3e 0xfea406c3e7081d 0x171a407c5b50aea) (w 0xe3404648118aea 0x204e23e8418811b 0x205625b857b04a9 0x6b4157815b04a1)) (q (w 0x17ec30b862f0292 0x1c2f985f90bea 0x206629485c4902f 0x44c08c82710215) (w 0x20762bb82529037 0x15f4207481f8b8e 0x208e11382529043 0xf9c1fe482581d2))) (q (q (w 0x20a62cf85b8904f 0xf9c415c0e90821 0x3a4236840e905b 0xc6c20d482f87ce) (w 0x160439f483188ea 0x20d634986569067 0x1c7a41bc3db090d 0x167241cc25904b6)) (q (w 0x15e4252483b89de 0x20fe18f841e907b 0x1034420c5750b85 0x1c1412e873c9087) (w 0xc8420d48399072 0x211e14f85c6908b 0x1b22424c4771089 0x942425c6bf01aa)))) (q (q (q (w 0x101a0f3c1eb03ce 0xf6c24841eb85ca 0x213e1138242909b 0x1eb2419c5871065) (w 0x1cb2428c5810b16 0x1972429c58d0b16 0x6b41ae86310ce6 0xe8c1d3884290ab)) (q (w 0xe9e190801a8747 0x18ce0d686030c65 0x1292421c321083d 0x96439748578af6) (w 0x33c39648598e22 0x1c1a425c84b019a 0xd3a42dc72504b2 0x6a42ec34d0706))) (q (q (w 0x16fa3bfc6ff0efe 0x218622d885f8a3a 0xb9422c80c9080d 0xe9e16683a68193) (w 0xffa431c5090b7d 0x11c4422486587ce 0x219e2d285c6908b 0x6b2434c57d07fd)) (q (w 0x115c24846318c62 0x21b6219848a90d7 0xdba437c1730341 0x12441d884310712) (w 0x41421b4431891e 0x21ce408840e90e3 0x21d607780ed0035 0x21de192831d0f15))))) (q (q (q (q (w 0x3e243cc45903d5 0x9fc11f487b80fa 0x21fe09f887d844e 0xafa440c25b0e49) (w 0xa7c1284883853a 0x221e13f8828910b 0x402444c13f047d 0x20d4343488b8196)) (q (w 0x223629b883586ba 0x18bc447c68f0bf1 0x223c32c4891800e 0x8fa447c35d000e) (w 0x1a3c32c4893844e 0x225e2b984a2912b 0x94244cc57b04a1 0xa3c0e0489b844e))) (q (q (w 0x7ec04a489d8512 0x228609f84a4913f 0x942300c6030c01 0x15e425046038afa) (w 0x60a452c3fb1147 0xf9c20648a7827e 0x22ae2cf85b49153 0x1d5a456c29f1135)) (q (w 0x159a457c74f0a16 0x14940ebc56f03ae 0x144c2db48b18ace 0x22d616a83fa9167) (w 0x17e62fd85f9000d 0x17ee3c7850b0f2d 0x1cca45bc0dd04ad 0x1a3245cc72b05aa)))) (q (q (q (w 0xb543a348bb8c66 0xdec2da48bd8e9e 0x23060b881c0917f 0x902448c8910359) (w 0x18bc0d648c38aee 0x23162b984a08c5f 0x70232cc65906b9 0x16e2463c28b050e)) (q (w 0x232e1fd88c98aea 0xad2466c2d50671 0x83c45348cf8366 0x234e042811891a3) (w 0x221446ac5770b8d 0x17d42f9800691af 0x17d62c187b48be7 0x22ea46cc29d04ad))) (q (q (w 0x171c0f685370532 0x89c12a48bb8b86 0x23762be841091b7 0x107246fc27f0b6d) (w 0x15dc2dc48e188c2 0xbd617a840691c7 0x26a472c0b701f5 0x1ec04f48e780e6)) (q (w 0x23ae14e889a91d3 0x171a476c2d51141 0x142c2da48ef854a 0x23ce152880891e3) (w 0xa4247ac08511cd 0x204080427184e2 0x104247cc25d11ef 0x1dc08048fb81ba)))))) (q (q (q (q (q (w 0x23a610f88e891fb 0x222247fc25d0b39 0x21fc3f04901844e 0x1d043ae8723100e) (w 0x161c12e85810b06 0x9740ba49038b3a 0x240c2e981f90b3a 0x26a481c05d026a)) (q (w 0x240a482c031006a 0x104225dc4bd0976 0x21d43e1890387ce 0x40407d807701ba) (w 0x1d741138241016e 0x1f843d888d10e46 0x9fc2c185850b2e 0xb34180813502b2))) (q (q (w 0x17ac40085e7100e 0x101a43ac4bb0fa6 0xeac2444907859e 0x21d42c387409213) (w 0x1d340ac88ea90eb 0x17842c387311217 0x23ba25dc4bb10ea 0x15ec251487588da)) (q (w 0xe1c2b448ef8486 0x15240e0490d8ade 0x244623a8418921f 0xffa489c4710831) (w 0x1cea48ac2d5107a 0x1a4c32249178a7a 0x246609b82488c8b 0x215248dc3b30a99)))) (q (q (q (w 0x12da48ec5310a66 0x11b4405491f8af2 0x248e2b984b29243 0x249622983cf0921) (w 0x249e3ca84e90fe1 0x24a61e58475091d 0x122a495c4550921 0x24be238892d888e)) (q (w 0x16da498c0791115 0xc0426449338a16 0x24de28584a6926b 0xb607f802d01f5) (w 0x167249cc439080d 0x92249dc5eb09a2 0x247c208493d819a 0x24fe1848412923f))) (q (q (w 0x5d24a0c0b71231 0x10424a1c1f900b2 0x14c26249458612 0x13de26484f6928f) (w 0x1a4a4c3870921 0x11c420d46018c02 0x253623b841a9297 0xd3a4a7c4930969)) (q (w 0x11dc20e49518646 0x2c00480f092a7 0x255e294855892ab 0x176248cc2751231) (w 0x83c35949598a4e 0x25761f080a092b7 0xc244afc493096d 0x258e2cf887492c3))))) (q (q (q (q (w 0x25961ed84d3069d 0x17124b3c4610915 0xc8c4b249698b3e 0xd7444a864692d7) (w 0x3a43ad489585c2 0x23601a808c92db 0x250a02ac055113d 0xb34197489f826a)) (q (w 0x152e283854a865f 0xcaa196c2cd0659 0xb2c17b432b859a 0xbfe16582fe85ef) (w 0xbea17cc2cb05f1 0xb2c17e42fb8596 0x5d609a817485fb 0x15320bbc13502ed))) (q (q (w 0x1414290454d8a0e 0x148e28285228a43 0x55a292c5050a49 0x141c48d41578266) (w 0x146e27e851a9237 0x5aa28cc4fd0a31 0x4b40b7416b825a 0x5b6096816c82df)) (q (w 0xfc2119c12f0465 0xb0c17143f1858e 0xb8616182e085c7 0xc6218ac2c50629) (w 0xb1418b4319858a 0x51e0958146862f 0xb7a29cc4ff0a71 0x13fc29d42df8586)))) (q (q (q (w 0x14d627f85348a77 0x125229bc4ff0a6d 0x4ac0a444958a02 0x52e095814a8293) (w 0x10c24a1c0e911b1 0x11a41d144318596 0x247627f891c8747 0x1a095c12b102d)) (q (w 0x17dc00345ff8bfe 0x1e2fe80068bef 0x6b22fec62b0359 0x18ec11941ad8c5a) (w 0x8ce31e82328c57 0xd72316c65506b9 0x196c1ae463b8cae 0x195632e835c8c7b))) (q (q (w 0xfc21aec65f06b9 0x19dc24a43f18cd2 0x196e33d84948caf 0x125232ec6790929) (w 0x1a542d544958cea 0x17f634885fc8b57 0x1252316c6910c59 0x1a4c30c44958d22)) (q (w 0x197e349867e8c33 0x6b22fbc6930bed 0x1a4c31d41ad8d26 0x182634786088c77) (w 0x186a307c68f0c1d 0x1a3c312461b8d1e 0x191e34786468c4b 0x195a328c68f0ca1))))))) (q (q (q (q (q (q (w 0x1a2430e46578d1e 0x192634486488c3b 0x18f2003c689000d 0x19cc309463d8d12) (w 0x192e339864a8c27 0x19ba332c6730cc9 0x19cc2ff46698ce6 0x195633986548bff)) (q (w 0x18a2310c6410c41 0x190430546298c82 0x185632086148c17 0x6a31cc6410c71) (w 0xd9c00d46418ef6 0xb2e165801a86cf 0x6a160c2c10035 0xd8400d42cd859a))) (q (q (w 0xdb61b6801a86c3 0x6a337c70b0035 0x1d8400d46738ee2 0x19de3b2801a8ceb) (w 0x6a33cc7830035 0x1df400d467b8f0e 0x1a263b4801a8cff 0x6a347c7450035)) (q (w 0x1db400d46918eea 0x1a56394801a8d27 0x6a351c6a30035 0x641b7401b8d8a) (w 0x1b16375836e8033 0xdba007c00f06dd 0x1bec3624015802a 0x190637d864086df)))) (q (q (q (w 0x196a160c6e90581 0x4c432e465b8262 0x125609884948cbb 0x19ba098c1310cad) (w 0x1bd433946578dbe 0x19ce37686748cdf 0x19e233ac6ef0ced 0x1c0c33d46778e02)) (q (w 0x19ee37e867e8cf3 0x1a3a33fc6f10d11 0x1bdc34846898dca 0x1a4637986928d1f) (w 0x1a8a349c6e10d29 0x1aec00d46958d32 0x1a6609f88ee8037 0x8fa351c13f094d))) (q (q (w 0x1bae09f86c590ae 0x1b6a385c07112d5 0x8a4448472984fe 0x90409e87458456) (w 0x643bf4761848a 0x1d963f9800f002a 0x1da614e80e904a5 0x1db623984790029)) (q (w 0x9023b8c2b11049 0x13b41a74775844e 0xc2439a477b87b6 0x80415a477d8e56) (w 0x19523c1c5d10baa 0x1cd23c3c46b08ca 0x1e7240bc73b0a52 0x1d7242bc7e105aa))))) (q (q (q (q (w 0x1da2477c2a5053a 0x9fc35f496b844e 0x25c61e5848692df 0x22224b9c29d0e8d) (w 0x2624bac9330aee 0x16d20ffc1f303fe 0x223a4bbc4a30ae6 0x1292447c3eb07d2)) (q (w 0x2dc2bc8249026e 0x9024bcc40307f6 0x594448497b90d2 0x58c4a7497d82be) (w 0x13f427f855892ff 0x260e11782529303 0x12da4c2c43910c5 0x207a4c3c49302c6))) (q (q (w 0x106420f846101ba 0x262e18d88129313 0x263624985290965 0x1d604280750141) (w 0x1fd24c7c50b0941 0x264627e85030b6e 0xbea4c9c59f1265 0x16d24cac38d006a)) (q (w 0x168c2dc49978a06 0x7840f185c49333 0xb1c16183fa9337 0x7840f185c8933b) (w 0x180e30183fc933f 0x2686316867d0a35 0x268e27e81c906ee 0x18d24d0c4fd1341)))) (q (q (q (w 0x9c25346358bfa 0x19863168660934b 0x146a4d3c31f0831 0x176c2e849a98392) (w 0x26b629e85d09357 0x12da4d7c5010945 0x77c12b49b18af6 0x78412849b383c2)) (q (w 0x265e27e8996936b 0x22924dbc4930afd 0x26624dcc51505b6 0x12425b499984f2) (w 0x78c0ef894e9377 0x26fe24984a2937b 0x26ea4e0c3a50965 0x17e431b49bb808e))) (q (q (w 0xb7e1b982de9387 0x15ba4e2c3771351 0x124c250456f8a7a 0x26960a089a4938f) (w 0x27261bc837f094d 0x13f44d486330d09 0x140c27f85c29397 0xa642d385c6939b)) (q (w 0x27461bf84a0939f 0x14f4269831f097d 0x275628b84a693a7 0x16da4d7c4fd135d) (w 0x15fa4ebc517038e 0x276e2d789d98936 0x275a4eec8c50b6d 0x15fa4ebc517112e)))))) (q (q (q (q (q (w 0x940c249df87ee 0x176429e85f093c3 0x118420d49e38baa 0x279e09b84a693cb) (w 0x27a61b983771149 0x12824f2c30113c9 0x17124f5c4fd0a02 0x6416649ed8b4e)) (q (w 0xdcc1bb880e93df 0x1954341851893e3 0x27d6346853693e7 0x18c24fbc2930ba5) (w 0x19fa4fcc2070416 0x1eec00c800f002a 0x27f64e7885493f7 0x12924ffc3e907f5))) (q (q (w 0xe8425b4a018926 0x280e0b1849312fe 0x281606e83010835 0x131a503c31f069d) (w 0x4ec4ea44c78a82 0x28260ae818693ab 0x1fea505c5270b91 0x232a506c5070ba2)) (q (w 0x27ba4bcc97904ea 0xd324f7c31b0642 0x207a507c85d05fe 0x7f40ba481f853e) (w 0xd22508c4c5097e 0xd22509c34f0062 0x8042a54a1585fe 0xd2a2a5c5d50ba2)))) (q (q (q (w 0xbfc1a54a17809e 0x286e2cf85c29433 0x46250ec5431161 0xad42ec4a1f8112) (w 0x270618289c09443 0xb4e16985150941 0x94a511c99d0ec5 0xe2c17d4a25853a)) (q (w 0x289e02583148717 0x94231ac6350421 0x952514c29b02ce 0xe642594a2b82d2) (w 0xc0419c4a2d873a 0x28c63438538945f 0xb1416183390ebd 0xc440b484b69467))) (q (q (w 0x28d628485bc8623 0x51a51bc47b0831 0x134c25f4a39839a 0x12ec2604a3b8a7a) (w 0xcb251ec5c1097e 0xcaa51fc4b90766 0x290602d83b1082e 0x286a521c3c9091d)) (q (w 0x43c0474a458a52 0x27c0ea80330722 0xec419740338136 0x43e2858558811f) (w 0x75603c80d10201 0x27721c8c2d512f1 0xb5419d49798a16 0x2926029832c948f))))) (q (q (q (q (w 0x25e2028c051128d 0x142c2de494784fe 0x1cc080497984fe 0x1672526c0cb1497) (w 0xec41964a4f8bbe 0x1722528c41f083a 0x20243904a538a52 0x295e074880c94ab)) (q (w 0x296607d804f0201 0x296e2f9864305c1 0x297606080cb0cad 0xea252fc52d0b85) (w 0xe8e29683030746 0x100a1d4c2d50949 0xf6c2474a6185aa 0x108c21583fc94c7))) (q (q (w 0x4b4097825094cb 0x4be13f8974825b 0x1052445c0771115 0xb14415441588da) (w 0xbb4203482b858e 0xf745194a6781b2 0x1a842448a33877e 0x1232534c433086a)) (q (w 0x29a43b54a6b87c2 0x29b606e841c94d3 0xa743b482530ece 0x20ae415876694df) (w 0x29c62a3831d097d 0x29ce12c81510491 0x29bc2cf84770f09 0x162c11387810afe)))) (q (q (q (w 0xb2416385930e4e 0x29d61df848894df 0x206a484c4751211 0x4240078a778116) (w 0xcea53cc7790582 0x2cc07c8a7b80c2 0xb144c4890914f2 0x29e253ec75f0586)) (q (w 0x254c20c80b31212 0x29f43c24a7f88ee 0xffa53ec29d14fe 0xb1c53e8a7f816e) (w 0x29be53787630586 0x29f623a83c90911 0xb0408480cb14f1 0x1f43504a7994fa))) (q (q (w 0x29e405880b301f2 0xb1420a4a6f94de 0x104220ac0e9058e 0x29ea53cc2c7058a) (w 0x20aa53dc2c3058a 0x1d0c534876b14de 0x29be0c584c094d3 0xb0600c800f0581)) (q (w 0x1dac53484510d85 0x1d8c21c899c9503 0x3f24ceca691502 0x284c50a4a698102) (w 0x46401580f8942b 0xf342474a818196 0x10741d8841e9507 0x2a1e10f80a0950b)))))))) (q (q (q (q (q (q (q (w 0x1752544c3251025 0x25ac3b34a8b84e6 0x202c3c24a8d88ee 0x24ca546c461151a) (w 0xa7c2e24a8f84fe 0x106402d841c9523 0x2a5621a810a9527 0x106a54bc06101f1)) (q (w 0xa7c40c4327864e 0x2a6e14f82529533 0x167c54c4a9d844e 0x2a7e05b82409533) (w 0xb0c1638a7f01f1 0x177420a87849543 0xb144b3840c882b 0x1dac3618457058e))) (q (q (w 0x10563b58743082a 0x122a084c4350211 0x25242df4aa388ae 0x107c0298aa09293) (w 0x1d9c2c5876301de 0x1c9a20ac99d082a 0x106c5468109019a 0x44077832101f2)) (q (w 0x10543c0882b00e2 0x4263a1899d0ed6 0x3740778a790ecd 0x1c9c4b787749057) (w 0x2dc3b180d5019e 0x20ac53d80f91542 0x10543c081090ebe 0x21b2084c743133a)))) (q (q (q (w 0xf3c2444415886a 0xf3c173834a886b 0xbae17584068e87 0x1d7e07680c30169) (w 0x20ae41888450029 0xb063bc80150581 0xc9a422c1f30ad9 0x21b623a832781de)) (q (w 0x3bc19087431055 0x76c291474380e2 0x267606e80f89057 0x29fa53cc471086d) (w 0x29ee3b182c3058e 0x1d9c23884750581 0x28cc2448461081a 0xb0616382c50d42))) (q (q (w 0x1a82519c29f057d 0x1b0c08982c10112 0x29ec0848a230872 0x44c1c682c08d43) (w 0x114408480cf080e 0x11cc21b41098d42 0x42608486c28583 0xd2a350c081069d)) (q (w 0xa0445946c380f2 0x288e107855a9167 0x28253dc27f0b79 0x18d253fc3d90112) (w 0x13d231ac7770dce 0x4243b546e782f2 0x1dde19684188213 0x2a3620881230819))))) (q (q (q (q (w 0x2672550c3db06a1 0x1c407f4aa5816e 0x2aa606e80fa954f 0x264a555c293057d) (w 0x2041a84aad84fe 0x2ac613785be955f 0xbf2559c4610911 0x20407f42fd8b06)) (q (w 0x2ade23b85d0956b 0x19961e386650c4d 0x178c1af83cb1439 0x2ae64108254943b) (w 0x5400780190ce9 0x34433a4abb8f52 0x2240894abd8186 0x2944484abf88aa))) (q (q (w 0x9445148255052a 0x7de0fb854c9583 0xbfe01c840505fd 0x10161bf842306b9) (w 0x12cc25b81e902d5 0x2e405d8600896f 0x29e62228a789587 0x2b161e483cf0029)) (q (w 0x902563c82104a5 0xa0c2dc47458e8a 0x8fc0e685bc9593 0x6e41484acb8506) (w 0x12c2084acd835e 0x103a567c0eb04aa 0x1062568c5d908c2 0xf8404f4ad388c2)))) (q (q (q (w 0x2106420840e95ab 0x4b256bc53d0ba5 0xdec19c412d853a 0x2b6e31e83f095b3) (w 0x1b8a56ec5190b6d 0x5c4263412d825a 0x13041d9832a898f 0x2b7e18088fa8dc7)) (q (w 0x218a570c53d1479 0xa942e4486384ea 0x1482572c46915c7 0x241a290c39303b6) (w 0x20407c4907816e 0xeb61d6849095cf 0x122a570c4d115c1 0x9d44c24ae988ee))) (q (q (w 0x2bae076883e930b 0x15c628e83d50ae1 0x123a4a4c4531291 0xf542484aed87c2) (w 0x2652578c45315df 0x265608c84070b1e 0xf7403a4af384ea 0x1976164865c95eb)) (q (w 0x196a098c2c90261 0xb2424a465b8592 0x12561c9882a8593 0x271217fc38905fd) (w 0x35455e482b8aaa 0x101627e8404938b 0x268a263c4d5098d 0x10f44dc49a38aaa)))))) (q (q (q (q (q (w 0x29460088a509373 0x275a50ec36b1439 0x11a41d149d7838a 0x27a61ba89e88747) (w 0xe8a4f8c43d13e1 0xe450743a38782 0x4fc4274abd869a 0x228624988a095ef)) (q (w 0x1bac45a89850d45 0x16fc290811895f3 0x2944dd88908a43 0x90c11f81e104c6) (w 0x89c44d82550306 0x8fa448c12d02c6 0x89c4488183038e 0x7c121489182c6))) (q (q (w 0x224608482271122 0x22d257dc1450485 0x4b452d4afd87ce 0x2bfe2ee85d094b7) (w 0x270a535c5e314d5 0x18d609682110c6a 0x78444cc8990969 0xc2425941e183c6)) (q (w 0x2bb2580c4931387 0x10c0b54b0388ee 0x3bc0768678960b 0x38c1178254960f) (w 0x10f445f83fa9613 0x2c360f4853a9617 0x4b42f9860d0179 0x2c460e2814a961f)))) (q (q (q (w 0x3ea525c0d11495 0x130a589c0ed0186 0xac44394b158a92 0x24ca439c0e908da) (w 0x141c4874897912e 0xeb4245490f8992 0x38c0758b0e875b 0xf5422a848c962f)) (q (w 0x77c0f4855a9633 0x297e2ba8a5e9637 0x2c761e484790919 0x106a58fc2810b71) (w 0x2152027c04f00a6 0x1294251837b0a1e 0xc7c4894b21825a 0x169423185c29647))) (q (q (w 0x2c9e40e85c4964b 0xff2594c653062d 0x2152595c4890872 0x2cb6096846308d2) (w 0x2cbe1eb83cd001d 0x247245dc12d1175 0x4b43b0491d825a 0x25f6096897c8ec3)) (q (w 0x1a2f9c12d0be5 0x4b42fb4007825a 0x223e096888e8bef 0x17e2300c12d0c01) (w 0x4b42ff45f9825a 0x18c609686308bff 0x18ba319c12d0c65 0x4b42fe462f825a))))) (q (q (q (q (w 0x6b609681ac8bfb 0x21524fec12d13f9 0x4b44fc4855825a 0x272e09689ca93f3) (w 0x1d12560c12d1581 0x4b45614745825a 0x2b0e03d869e825b 0x2cc629685310fcd)) (q (w 0x2cce06080cb0efd 0x2cd62ff862702d9 0x5aa59bc5ff0c61 0x2944dd85ff0c4e) (w 0x1ed409f87109673 0x66603d81989677 0x187a59ec5f30c09 0x5aa59fc1490bfe))) (q (q (w 0x1a420b5c62f0c4a 0x1f2c00c800f002a 0x14741e885669683 0x2d16300835c9687) (w 0x2d1e12a857b0969 0x2d260b382af1135 0x66a5a5c13f0485 0x462017c1a1005e)) (q (w 0x23020ecc1db03b2 0x13c07c48c1826a 0x19ac21f4b4d81de 0x9459f443f8c5a) (w 0x155a5a7c23f0482 0x2d4629685c30736 0x2d4e23483030819 0xc24185812d0cb5)))) (q (q (q (w 0x2d5e0a1823e96ab 0x2d660b983290989 0x14da5adc0a5161d 0xb445a24b5d83c6) (w 0xbb4069840696bf 0x2d8625487d885db 0x3dc5b1c0b7109d 0x94c44d80dd02fa)) (q (w 0x13025b2c061044e 0x64c5374b678996 0x17425f4a6f8a0e 0xc5a5b4c5070982) (w 0x1b525b5c6590ca2 0x162c3fb4b6d819a 0x3fc057810096df 0x2dce0b1889a96e3))) (q (q (w 0x24725bac59f1031 0x2dde2e2880908ce 0xddc5bcc6610789 0x21042ad8b2508d2) (w 0x1de427d852912ae 0x2c9654987769083 0x16725bdc51310a9 0x31432044e389c6)) (q (w 0x58c158825696fb 0x61a5bfc0dd0eaa 0x18045944b8182c6 0x2e0e09f87389653) (w 0x13025c2c9750e71 0x141c0c38b8782b2 0x30c06886409713 0x134c26d82229717))))))) (q (q (q (q (q (q (w 0xafa5c6c1bb036a 0x2e4613f8b8f854a 0x2e4e1f385930f51 0x141c2608b6902e9) (w 0xb545b04b698376 0xb325b0c505059e 0x2e5607c80cb0182 0x2d125b7c27f16dd)) (q (w 0x2941ba84230736 0xfec20684110672 0x13ec1f382d507fe 0x2a44ed4b978ef2) (w 0x2be413f87f69733 0x33407c4b9b8dd6 0x4fc39c8b9d8daa 0x5640ba818300b2))) (q (q (w 0x81428380610992 0x88c5b484cb0fb2 0x2e7e38d81bb036a 0x2e7c0c381590991) (w 0x2e7e38d82050a0e 0x29041178a9b1419 0xffc5ce8b0f16b6 0x19403085630ef2)) (q (w 0x1c6c16a833b00c6 0x1f645cf83010eaa 0x6ec0da82230996 0x1ce45b48b8d0f2a) (w 0x221458187fa941b 0x15e4252817d0f96 0x2832520c2d50afa 0x2e5c3dd8a411736)))) (q (q (q (w 0xc0419d806300ca 0x158c11082d5173e 0x1f643aa8b8d0f2a 0x6d41118b690996) (w 0x8fa506c71b0376 0x2906113813f16de 0x174a555caab0ba5 0x6fc2838b97856a)) (q (w 0x6d41118b690ac6 0x11442464b9b8376 0xa7c40484610f96 0x1fdc36a8b9b0ff6) (w 0x1ea452087390b1a 0x132c3ec8755141a 0x88c5b485630aca 0x28360dd81b50e36))) (q (q (w 0xafc13a8b8b0491 0x81428385d90526 0x28340c5818d02e6 0x235c09182568317) (w 0x5640c587fb053e 0x226a0c5c5070982 0x1fea520c507170e 0x141c149829f0bb2)) (q (w 0x62c520873896d3 0x29d4466418b96d2 0x1b5422b858b0f52 0x922520c27f0fee) (w 0x29045b6c73916da 0x141c53784c90602 0x1e540ca81910f96 0x9d426787d9171a))))) (q (q (q (q (w 0x814506818b057e 0x1d520c5c75516d2 0x1184206857d0ed2 0xca43dd818b0602) (w 0x188c0e581ac9483 0x15cc2d2816d1642 0x211c023852d0a5e 0x207c51989cf0b92)) (q (w 0x1de427d829f11ae 0x11840bc84ab040a 0x1fc426787d90316 0x1f2a537ca0d09aa) (w 0x29bc3fd8b6988ee 0x2da40c54b9b8316 0x1fec14f88d696d3 0x5640c5846116d2))) (q (q (w 0x1d545cd85070982 0x29061b58a410656 0x130c4878a6f0ff5 0x6fc37d8507036a) (w 0x64425f46fb8eaa 0x64650685070df6 0x1ea407e80d316f9 0x118455c88a901ba)) (q (w 0x6340c787bb0602 0x62c18f832302b2 0x28340c88a410eaa 0x6445208b8d0982) (w 0x28a442a418b8a0e 0x16941bb81cf145a 0x156c4f685770ae6 0x13ec294881912ae)))) (q (q (q (w 0x62c3f282050ef2 0x102c420418f853e 0x17242b989c30966 0x87c3f885291032) (w 0x62c3f282050d62 0x1bee2c487f68323 0x89c3aa484184fe 0xcba487c137047e)) (q (w 0xd3c07c895780b6 0x21404b807b05f2 0x10e436a8119011a 0xa4443288cb016e) (w 0x162416787a90fee 0x210448784a90b1e 0xd940df81b50812 0x62c11a850506d6))) (q (q (w 0x87c23b85ec86d7 0x23404b84890922 0x2dc36a87cb0232 0xa44465897b0872) (w 0x162416787a90fee 0x6d448784a90b1e 0x210411a8505037e 0x2362ca836b0f76)) (q (w 0x206204bc23d0805 0x1fec3f885fd0546 0x11042ee85e90cd6 0x10e41bf85bf0f96) (w 0xffc201857507d2 0x13ec25284a1047a 0x62c3f284930a0a 0x1fdc13b827d04ea)))))) (q (q (q (q (q (w 0xdae5b787a904fe 0x8941ee807f06a1 0x6d422b85bf0bd2 0x1e543e585050376) (w 0x1ea41b582cf05aa 0x9fc5b786d50fee 0x1fe04687d904ea 0x89628384770bb1)) (q (w 0x1f2c11282a50ff5 0x81403f82bf0526 0x15d4090840e80ff 0x11843fb827f1266) (w 0x178c2ec85dd0fe2 0xa4c15287fb0ba6 0x6443fd436b8a0e 0x1fdc22b85bf0bba))) (q (q (w 0xafc13a827f0daa 0x646102850506d6 0x1f6403f87bb0f96 0x384300407f811a) (w 0x102c12b408d86ba 0xad40748ad086d7 0x6fc0dd85070eaa 0x2e4c3fb89630ff6)) (q (w 0x1eec39c840f8b1a 0x73c251407f80fe 0x8943e548418396 0x6fc0dd87fb056a) (w 0x1fc410f86b0921f 0xa7415f890f031e 0x1fe03f8755040a 0x2ada487c07b0d61)))) (q (q (q (w 0x17845cb49c38a0e 0x6fc0dd85070f96 0x18ca506c07f0fe6 0x1fda520c27704fa) (w 0x9fc5194a6f8b02 0x161c3fb8739156f 0x1fcc3aa82050b02 0x1fe50687fb00fe)) (q (w 0x1ce2506c07d069d 0x164c5c14ab98b0e 0x2d8425487a90fb2 0x62419d8137059e) (w 0x257c3ec4ad18a0a 0x141409b817d0952 0x60c0b1875496c3 0x2da60c587e5040a))) (q (q (w 0xe43ec858f05f1 0x2da40be8b6112be 0xd94568806101f2 0x1e540c587e5040a) (w 0x2b4623088f286cb 0x2dfc1b283010836 0x1eea1b2c18b0fca 0x1fdc2cf836510ea)) (q (w 0x14141f085670bd2 0x88411187cb0a0e 0x1fc38d81bb036a 0x58c4d8888486cb) (w 0xc54300865296c3 0x8bc20583a116d3 0x95c2e280410042 0x2e044428b610306))))) (q (q (q (q (w 0x167c0b1829f1016 0x1fdc1b283310eaa 0x8841f085670bd2 0x6d411185070a0a) (w 0x1fc38d87cb0376 0x1de4102818b0fca 0x2dbe140885486cb 0x159a5bec2d51141)) (q (w 0x141428383e10bc6 0x88c1b287fb0f96 0x6ec0da807f0442 0xd9659e806880ff) (w 0x247e18980eb123d 0x16d259ec61b0c5d 0xb7c5c1c5a10876 0xf1433186450c76))) (q (q (w 0x15740148373145a 0x1de427d84a30942 0x62c3f28493040a 0xcc427387d90a16) (w 0x1dd43aa42df8fee 0x1ce413f8101016e 0x65416f84f10b22 0x1fc411187f7032e)) (q (w 0x6d42f085630bba 0x1f2c03f818b0376 0x141c13f8aaa832f 0x164439c86fb040a) (w 0x141c4fb42df832e 0x58c4d882508c8b 0x203455283fc8df7 0x114436a49b187ce)))) (q (q (q (w 0x10e423089b10f52 0x1eec03e884d15da 0x88411184f51386 0x16540c581bb036a) (w 0x9d413f8b6c8443 0x64c3228205057e 0x65c03f8221032a 0x1ce20c9c2df0f96)) (q (w 0x1fc110858d0322 0x1f2c0cb89c30f76 0x64c3fb82df0fb2 0x64e18488a88323) (w 0x13bc2c287950f52 0x1ea2110c18b0fca 0x1eec18485851152 0x884111854f124e))) (q (q (w 0x6443f985d108c2 0x1f2c0cb89c30f76 0x1f940dd8507036a 0x235a0c8c07f0316) (w 0x123c38d846102c6 0x1ac42b18565043e 0x28cc0c787cb0fe2 0x62c3f2807f040a)) (q (w 0x1d540c887fb053e 0x107c52480f880ff 0x63e4be81828317 0xa7c5b0836b11ad) (w 0xad4112419182c6 0x1a320cbc1bf0376 0x4fc4df41b58c66 0x6fe2cf85b68377))))))))) (q (q (q (q (q (q (q (q (w 0x9fc4ba825d0e35 0x161c2c187390fb2 0x1fc2b487f114de 0x8862ce85050a0e) (w 0x9fc2f089930ff5 0x17ac3f885870e72 0x8842c087f70f96 0x8842c187d88443)) (q (w 0xb54450871a8443 0x8843f8892709d6 0xb5425042258fca 0x13bc3ca85850f52) (w 0x142c26c87e50926 0x13943ec85810fee 0x1c6c11084eb0fe2 0x161c112873885bf))) (q (q (w 0x1f642c287a909a2 0x88611087f109ba 0x2152112c27f1571 0x2e121b5c50f0a1a) (w 0x1f643fb8587044a 0xb7c11085830b02 0x89616789388443 0xffa16fc0570659)) (q (w 0x28e425044dd85aa 0x8b412844e5894a 0x159621d89fe8a1b 0x29459b464585aa) (w 0x17f433e46d5804a 0x1ea62ff89f88f2b 0x1292330c661078d 0x257a3f9c14105ba)))) (q (q (q (w 0x27b20b2c1650626 0xf7424448a98532 0x24e62c68738924f 0x26c631781610bf1) (w 0xafa4e1c20f0ab9 0x108c2da49f7841e 0x9f449c4a398b42 0x29be0e388549273)) (q (w 0x2a9624982d5131d 0xa04555c20d057d 0x2db610488549573 0x188a5c2c04b0c01) (w 0xdd42ae4b8d835a 0x16d41ba85569727 0x142c2ab4b978a22 0x2e365c6816c9737))) (q (q (w 0xa643184b9d8a5e 0x248c40c4b9f8546 0x2e862c687f69247 0xf9c5854ba392c6) (w 0x1eec470880a974b 0x23865d087551746 0x1a3431788b30a6d 0x2dfc0b086010bf2)) (q (w 0x8b42cf877909f6 0x95c0f48253045e 0x190400e829f01ba 0x23f229bc0ef01da) (w 0x190429b871b04b2 0x238407780ed1716 0xa7c2e2880b074a 0x1eec5d0859f0eaa))))) (q (q (q (q (w 0xf8435845379746 0x1ac62f4856d0c83 0x1dd405b890f01f1 0x89c14f825301ba) (w 0x14dc3b887388ef3 0x1ac43f848e18eaa 0x26345ce85c88d63 0x10743ec830108c2)) (q (w 0x24e413b85891312 0x37427d81790ef2 0x89c14f8253008e 0x13ee29b8739115a) (w 0x132418f858909f1 0x83c5b287e51712 0x13ec38d825f16e6 0x22b40ac85070a9e))) (q (q (w 0x1ce43aa8221053e 0x23843dd86b10a6e 0x1fc28285070fee 0xc4203407f8f96) (w 0x122432085ec89f7 0x16b42e08ad10916 0x1ce413f88290872 0x1fc11087cb0a6e)) (q (w 0x8861d0835c80ff 0x1d5217ac0d905e9 0x103e207873912d6 0x1fec20781970f75) (w 0x12d203fc7cb00fe 0x58458741978ae6 0x3a44108768881f 0x141e07585f88a0b)))) (q (q (q (w 0x14de15f817b1135 0x100a320c169123d 0x22440c246b185ae 0x20f238dc13f0926) (w 0x2ec2fc473985aa 0x11402581868eab 0xe6c2ad4779862e 0x1245ad47bb874a)) (q (w 0x4241f3880d081a 0x5060a081888f97 0xafa3ecc5dd0ba9 0x8ce119826904ca) (w 0x9a616d89d107f5 0x140c0d5862b0afd 0x18ae2c687de8357 0x253c4af83a10a71))) (q (q (w 0x1a344d489bf02f6 0x15fa3f2c9bd0d0a 0xe8450d47f1884e 0x18f433684408fef) (w 0x20f61ab84408ff7 0x10ec448c5a10b71 0x23f628b85b691c3 0x25fc58484ff1689)) (q (w 0x77c0b7490f82c6 0x61248fc1850312 0x19ac22049398096 0x26a62c4874e9313) (w 0x19f44e8c5a315b9 0x2b7621d862d10aa 0x5ba5b2c5a30b6d 0x2c440a58187034a)))))) (q (q (q (q (q (w 0x2b744c441a5923e 0x9e44e84b7f8c5a 0x188c30f81a493a3 0x61a5c4c5f70bfe) (w 0x296a588c1851622 0x17225c5c023066a 0xd6c2204b9d8962 0x27341d088549743)) (q (w 0x9125d1c2c51436 0x8825d3c27d0286 0x2e7c2e385c9084e 0x7b45d142218bfe) (w 0x21d25d1ca1b1012 0xa0447e4875884e 0x2ea608487fa91fb 0x2b965d483a115c9))) (q (q (w 0x194405689b7062d 0xe841ae86590c02 0x2b940248a1b0b3e 0xff41bc810910ea) (w 0xb5416e880d081a 0x1f9243ac3e707fe 0x17fc3008233041e 0x8ce249857f015a)) (q (w 0x247a142c285057d 0x18a4305849d00d2 0xc5c05686530afe 0x12408482331652) (w 0xa12119c379081a 0x8b44fc81830276 0x124c0b1857f049a 0x38c2ff8b290c7e)))) (q (q (q (w 0x103402481090466 0xf9c1ab84270876 0x8ce16a82dd101a 0xd22126c17b129d) (w 0x2622142c4d307b6 0xde408480e10be6 0x20341f3840d0092 0xff41ff823305ba)) (q (w 0x1cea1abc3e710ea 0xc3c046463f9446 0xa14400408d8092 0x125c16788570fda) (w 0x1d5c2f1884c850b 0xe8451182850e8e 0x4240468b6b0732 0x12418083790872))) (q (q (w 0x103452b82d505ba 0xa16119880d07ce 0x1f323f2c53d097d 0xe641d08b9b1476) (w 0x1f4c0468b6b0f8e 0x8cc1ab82850f1a 0xff41bc810910ea 0x203420680490602)) (q (w 0xf9c1ff82d505ba 0x6ac4878b28811b 0x14042bf80ad000e 0x234281835906b6) (w 0xde408482dd05aa 0x103402483fd07fe 0x692046c80d07ce 0x18b432c86170c4a))))) (q (q (q (q (w 0x185c31481a48357 0x130a119c2c90cb6 0x38452d42859416 0x15fc21381aa86af) (w 0x6ae5c480ad0466 0x1cca119c9a90eb5 0x8ca1acc73f0b12 0xde41ab435b94ae)) (q (w 0x9e45bf43578092 0x2d9243ac43b10aa 0x27440d6498984f2 0xc3c48f86230cbe) (w 0x77c105820f10ea 0x8c0148189030a 0xc240d5465f86f2 0x197c1ab8303066a))) (q (q (w 0x6ae024837907ce 0xd5e16b83031689 0x4241ad8a570355 0xf9c20683fd07fe) (w 0x26020d5c08d101a 0x16443eb435b841e 0x6ac4d4c7370cbf 0x1804110408d811a)) (q (w 0xc3c0af88548357 0x88600f89e082bf 0x26de00f80250311 0x83c10581b516b9) (w 0xe840f487cb136e 0x64414f85c911ae 0x273c4e683e7081a 0x247c1528b9c8323)))) (q (q (q (w 0x81c105862f0c4a 0x7c01289b7030a 0x273c0c88b5b0092 0x1240468109139a) (w 0x61640683e7081a 0xc0c0c8c661067d 0x178c42687470cc3 0x1d4c3ae874d0eae)) (q (w 0x16343ad843d0876 0x1f2c00f89b7041e 0x10341fc84390212 0x14042bf49d187ce) (w 0x9f412249e18a06 0xadc46a4a0b8272 0xa412182450312 0x7a43174a3b8046))) (q (q (w 0x172411e827d0306 0x17fc4fc82a5057e 0x42405d80b90bf2 0xde451d81aa95cb) (w 0x28ca0d5c3ff1416 0x17fc31789f904fa 0x71c1224a3b8bf2 0x267c3174b7f8272)) (q (w 0x16941ae499f96fe 0x2dfe2e485c70742 0x6242bd88411715 0x18bc09c8243048a) (w 0x273c4cf8b7f0566 0xadc3198b7e8567 0xe843fd42b7840e 0x267e2e385c90b4a))))))) (q (q (q (q (q (q (w 0xcd4184816f030d 0x18bc325862505c2 0xadc4cf82a3173e 0xd5c1548866856f) (w 0x4fc09c8a5b0256 0x12411380e3109e 0xffc1bc880d081a 0xada095c3e707fa)) (q (w 0x8ac1218241027e 0x4ac4e78a0b0356 0x203420680490212 0xffc1bc89cd0b5a) (w 0x6aa5c5c3e707fa 0x4241fe8b8b0006 0x20341f3840d0092 0x273c5724003939a))) (q (q (w 0x2d542d2857e95cb 0xf9c16a82d106ae 0x56c51d4b8b8172 0x12408489cf115a) (w 0x273440683e7081a 0x28ee0c280b90176 0x6144e68ae50005 0x20341f3840d0092)) (q (w 0x9c16a8b888007 0xf6c26f83489713 0x213c09e812a8693 0xffc1bc82b28257) (w 0x12430085f907fa 0x42440683e7081a 0x1a8c4c286ea8567 0x14bc2e444df87f6)))) (q (q (q (w 0xcd4184891e930b 0x1244e782b6973b 0xffc1bc880d081a 0x9044e683e707fa) (w 0x10ec13d8ba2856f 0xacc1158241056e 0x42409e813f0272 0xff41ff8379081a)) (q (w 0x6aa159c9cd07ce 0x273415982430456 0x203420680490212 0x1fd20d5c3e707fa) (w 0x2b94159c4ff1436 0xf9c20681ab0092 0x28ec09541ab901a 0x61400182b30356))) (q (q (w 0x98c2e340038212 0x132c3f2412b8b4e 0x27e415082be830b 0x15fc11482370c5e) (w 0xc241ab865d084e 0x4fc2fc85ff14b6 0xde408483e7027a 0xd940c441ab8092)) (q (w 0x188c4fc8b9d046f 0x12408485f70bfe 0x8c15e81888567 0x90c12282290566) (w 0xff41ff8a0b0356 0x6ae40683e7081a 0x18b4324830305c1 0xde4220866b0cda))))) (q (q (q (q (w 0xc2432a865c856f 0xc3c16446498606 0x192417088950c86 0xde415b85b10afe) (w 0x203407081aa856f 0x264413f87f48357 0x1a643eb85890593 0x23604681ab09fa)) (q (w 0x17fc4fc8365030d 0xa5c13641ab8212 0x2d5432e84af0356 0xf9c21384290afe) (w 0x2ec08480b90bfe 0x190e11e823b027e 0x6ae084897d0355 0x15fc13b84270b55))) (q (q (w 0xd545d04649847e 0x10f421d86588cd7 0x1f1422b86ce8cdb 0x27e40e881aa92fb) (w 0x4242ff82290472 0xa5c150862e83a3 0x1d5c1a4874e9477 0xcd45c44ae58e8e)) (q (w 0x60419f4b898612 0x28ec22082bf06ea 0x19c409c823d0c86 0x2e861fc8109025a) (w 0x60c15f82a102dd 0x2e8e114823913f2 0x4b41f38ba10c92 0x19ac5aa83090212)))) (q (q (q (w 0x1926084812d0ce2 0x2e8629c819704d9 0x81c4fc811b1652 0x110415f835302f6) (w 0x8ec11e86431476 0x2ec2ff85f90272 0x19c4335868d014a 0x190e0248109025a)) (q (w 0x8da41ec3531079 0x8a413642378212 0x82c4fc8a3b04ee 0x17e42138429046e) (w 0x63a214c1090bfe 0x8fc13e827713f2 0x11041c0837f03a2 0x2ca433585ff0852))) (q (q (w 0x27da0c7c109107a 0x4e411e86431476 0x17e43358649031e 0x188c09686710bfe) (w 0x29402480bb0bee 0x2d944fc43818212 0x264451d8519057e 0x2e8c11f44298b5a)) (q (w 0xc3c51184290272 0x26441ae83990742 0x16b413f88e1087a 0x1a142ff85f90702) (w 0x2ec2fb8623025a 0xc3e08480a50092 0x18bc19b8b1b11a1 0x9f413b818f0a36)))))) (q (q (q (q (q (w 0x1bac4e4891f04fe 0x4fc4f586a31142 0x19c42fc83f9061e 0x17dc311812d0d0a) (w 0x42405280490176 0x16a44fc82be831f 0x27842bf83571476 0x2e7409c823b047a)) (q (w 0x17e41f38b5505a2 0x2ec2fb86230bfe 0x83c08d8ba0861f 0x6ac15f81a902f6) (w 0x4e411d823d1476 0x6a608480a50bf2 0x8fc0d5c2770565 0xdf459481a903a2))) (q (q (w 0x296c1a9835506f6 0x1a3405280bb061e 0x6a60248109025a 0x8fc11489f9046d) (w 0x4fc45a89af0356 0xf9c0c783fb0352 0x29402480bb0bfe 0x46c136418f8212)) (q (w 0xc0c741a98242 0x20341f3840d011a 0x83c1ba8664831f 0x944db833f123e) (w 0x2e241fd87cb003e 0x4241f383030612 0x1cac43d869c8357 0x1f2c01383fb13a2)))) (q (q (q (w 0x37405b80030356 0x1034024808d014a 0xe0c7880d07ce 0xc241ae862902dd) (w 0xde452d408d8606 0x16aa0b7c3fd07fe 0x213a0c7c42704ce 0x15fa0d5c0bb027a)) (q (w 0x16d20e8c25104d6 0x295c00142378aee 0x1f5c23587fa8007 0x17742ed87cc84cf) (w 0x99e2c4826684d7 0x1ffc159ca6b0d6d 0x118408482670fa2 0xff41bc8a650872))) (q (q (w 0x1f82133c3e707fe 0x99c187c8070b12 0x157c44e85be84cf 0x25f457f848d0a8a) (w 0x1f1437a87db0d9e 0xd5a1aac07f04d6 0x10441bec2d10616 0x2e41f384650246)) (q (w 0x11842c483548703 0xfec21c82b286ab 0x178c531879b0702 0x1f443fa846107ce) (w 0x4241aa82b38ffe 0x99e187800304ce 0x268434186691079 0x299450589c90a36))))) (q (q (q (q (w 0x4fc1f383fd0d32 0xd5622b884c861f 0x39c20880451271 0x11941ae812d0853) (w 0xb6c2afc3e708d6 0xf9c13584df0c87 0xacc09f89af0212 0x9ae0848003061e)) (q (w 0x17a426f835510ad 0x200436e87d3092e 0xf9c133826b100e 0x9ae2c4878e84cf) (w 0x99e133846d0005 0x1fea159c127057d 0xffc532830f86f2 0x83c3dd835b07fa))) (q (q (w 0xdcc1bd855c89bf 0x2ec3dd8381112a 0xdfc5c9464988ca 0x119432483fb0ff6) (w 0x83c08487bb07ce 0x4241f3835b09be 0x1042133c2670006 0x8ac30044df81ce)) (q (w 0x1a6412182dd080a 0x11ac09f83fd07fe 0x190a202c10907ce 0x10a40848405135e) (w 0x1102321c3e7027e 0x190c1fd89c90846 0x10a4202812d0ce2 0x4241f38267027e)))) (q (q (q (w 0x38c20842678006 0xd743dd85188c87 0x1804103867d0c93 0x4f450587610be6) (w 0x1996120822b048a 0x215403189f91411 0x17f2335c8950caa 0x14640c3867d040e)) (q (w 0x10445118041008e 0x19ac1cf839b074a 0x8a42db86650cd7 0x9044c8813d0aee) (w 0x16b413f8a0b048a 0x6040be81ee8ccb 0x299421e86648cfb 0xf9c08483fd07fe))) (q (q (w 0x13f41bd855e8ccb 0x8e42bb83f90b76 0x157a2ddc1090476 0x2644341c43d0212) (w 0x8ec11c85bb07f6 0x8e633283e70b5a 0x2b2c2de837b0c91 0x9fc4cc89f911c2)) (q (w 0x16ee34283e713c2 0x16ea324c53d16cd 0x2ec084812d0bfe 0x19941fc82390172) (w 0x16f41bd866a8b77 0x19ae1f3899911c2 0xe0605d83811129 0x10a409c823d0cd5)))))))) (q (q (q (q (q (q (q (w 0x8e44f083f90b76 0x99c33280bb07ce 0xd722ddc1090006 0x19ae084812d08d6) (w 0x10f4103820f15b9 0x424235868d8566 0x4e411e83e713c2 0x27842dd83fb0d06)) (q (w 0x99c00186650472 0x157c202423987ce 0x4fc4dc89af0852 0xc08483e70472) (w 0x11ac336423984ce 0x251419a81a484cf 0x180405683358822 0xd2439d40ad85c2))) (q (q (w 0x10161ad87ee8693 0x157e39885e90e75 0x444a830b09bd 0xb84325861e89bf) (w 0x104023833d1622 0x41cf839b0822 0x2c44023841085c3 0x225430f830b00c6)) (q (w 0xb8600082e10caa 0x1cfc2ddc5910fbd 0x11ac1708b448c97 0x1624315466588ca) (w 0x189c19a462b8c96 0xb8444a80a50c3e 0x11ac01386650f0e 0x18ac1ac433588ca)))) (q (q (q (w 0x1d342f4875686b3 0xd6611c83588c57 0x58c117835716d5 0x11ac4a187690822) (w 0x1fba1abc3e701d2 0x1f5c3fc835b0c92 0x5840b183570fc6 0xde4532894302b2)) (q (w 0x11b41f383fd07fe 0x192e2c487c486af 0x702341c0e31305 0x1fc21841c180fe) (w 0x1eee03f889c8863 0x22c23e5c07f118d 0x1fc007484d80fe 0x5603f8014801f))) (q (q (w 0x1db200cc07f0031 0x1fc4f7476d80fe 0x1d0e03f874290af 0x2cba44ac07f1589) (w 0x1fc460489d80fe 0x2286116857e80ff 0x52a0e8c22d03a1 0x52a458c6110c3a)) (q (w 0x10458848c1839a 0x1bda463c411008e 0x1bd438186fd0c92 0xe7c4634939826a) (w 0x1834308862d0c3a 0x1400080bd1352 0x168c45046118212 0x22862f18a628c3b))))) (q (q (q (q (w 0x2d6a463c00f0d25 0x1f124bec10901ce 0x1a40d249d18b22 0x194c30c86290c16) (w 0x2f20d2c3170c9e 0xc5e00284291162 0x182e1678ae513a1 0x1df439883490e65)) (q (w 0x69425589c30c16 0x25f42088301062e 0xb441bd85bd0502 0x8e4001833506e6) (w 0xfec01382cf0212 0x696001846b07ce 0xace346820b0565 0x15fc0c184af0cb9))) (q (q (w 0xa042d889f90296 0x195430d82b304f2 0x2a4208839f0cda 0x8e41f38b0f16b6) (w 0x10f400184230212 0x83c2358874862f 0x26dc19ac2070416 0x10f430883170693)) (q (w 0xc1f381a50846 0x8e44d481090472 0x250c341840e834b 0xf9c1fd8027053a) (w 0x103e0d281090472 0xc5c2d8c1611285 0x10f41a4840f034a 0x26a40848003081e)))) (q (q (q (w 0xadc20841a58472 0x189c0708647015a 0x199432c835d0c3e 0x424170846b0f0e) (w 0x2b423582b2815b 0x29941ff81090472 0x6941fe843d0006 0xcd40c440ad87ce)) (q (w 0x10f41ff80290046 0x42400181a507fa 0x8e44d480ad07ce 0xace14d8630815b) (w 0x4240d283570159 0x1042056c3590006 0x16f20d2c1870082 0x60a15bc9771232))) (q (q (w 0x2154170c15f137a 0x2d6c208839f16d6 0x168c24f85170852 0xc47085b90b7a) (w 0x22d44dc81090472 0x2b41f383fb05ba 0x15fc0548b0e862f 0x28e424f84990852)) (q (w 0x157219ac109085a 0x247a19bc187066e 0x7c01287f30926 0x18c21a4c0bd0002) (w 0x145c2bf823105c2 0x8c624984a30b5e 0x18244fc8069030d 0x2dac0af86590caa)))))) (q (q (q (q (q (w 0x294208839f00d3 0x6920afc109000a 0x17f44fc839f02ba 0x2c3c30686130c5a) (w 0x57c0aec109017a 0xc5c16e8281066a 0x209c45a83fb1332 0x26e411c800307ce)) (q (w 0x424034415f815a 0x8c409d849f1312 0x1954070841116d6 0x11ac00284230212) (w 0x57c4dc800307ce 0x1a605682d505ba 0x127c3bc898913f1 0x39c0b284290822))) (q (q (w 0x196432a86510bf2 0xb7416a806908d6 0x2b44dc810907ce 0x1a6001815f0846) (w 0x124c11889db0941 0xafc0f2808c81c3 0x49c136408d8306 0x16bc2d9808d13f2)) (q (w 0xe7c5b58655094e 0xcdc29a408d8846 0x15620bec17d0cfa 0x5f40c38661161a) (w 0x21544fc82a1024a 0x4ec4ed89dd04f2 0x1a2c0708b6b011a 0x29c208839f0caa)))) (q (q (q (w 0x108c00280a50152 0x183c3128348811b 0x1a41ff808d04ce 0x26e4084823907ce) (w 0x11b4001815f015a 0x2152046c7530006 0xb544ea80a7854e 0x56c0b1839f16d6)) (q (w 0x38c58486830822 0x26e408483e7000a 0xc21180ad011a 0x4962bd876881c3) (w 0x2b40468069094a 0x276c116815c82fb 0x8e428b817d004a 0x38400184231372))) (q (q (w 0xf9c03483ff02be 0x572046c0ad011a 0x27744d282790502 0x38403483ff011a) (w 0xc1f3815f0846 0x1a605689b90472 0x1e4c3e483db1655 0x265c3f782d507f2)) (q (w 0xf9c034835b13d6 0x1a6056800308c2 0x59413487f3121d 0x4241f384931406) (w 0x1a43ad408d815a 0x3c00c868881c3 0x57e2c680e082bb 0x123c1df83db0c7d))))) (q (q (q (q (w 0x1cac2ee8aff0a4e 0x3840af87310e82 0x22d400184610472 0xc23680ad07ce) (w 0x5962ee848a81c3 0x124c51189170e69 0x1fec293826913d2 0x1cfc3a0846b15fe)) (q (w 0x8e41f3815f0e62 0x1a405684610212 0x11b400180e10846 0x16c45b540e18006) (w 0x22d40708109011a 0x2b41f383fb05b6 0x19da046c003073e 0x494134415f8032))) (q (q (w 0x2b408483e70ff6 0xc21180e100d2 0x6400a868e815b 0x2342084125801e) (w 0xc1f380e908ca 0x11ac056408d81c2 0x1cda001c003011a 0xc3fa82390b1a)) (q (w 0x142c15b400380d2 0x2361138ace80d3 0x2b61cf839b0671 0x3f2070c08d0259) (w 0x5f6040877b15be 0x640d2c015118d 0x8e6020833c8463 0x99e00780190cad)))) (q (q (q (w 0x18ca070c3e701c1 0x26ec25b42b7845a 0xc5e042803c85c3 0x1d6a19ac49f0291) (w 0x207219bc72514f6 0xd265d285bd0572 0xd221abc5910e9d 0x2c5c1f383fb06f6)) (q (w 0x22f40be87568693 0x1d341ab849700d2 0x209c05b80030e0e 0x2f2034c3e707f6) (w 0xd7414e86150d06 0x17f414d825682fb 0x2f4587860d0096 0x12bc319865a86b3))) (q (q (w 0x2c242bf829b0932 0x10441ac80a90d06 0x10b451c8b1f162e 0x1a4054c46b02fa) (w 0x9c11a81091332 0x1a641383e707f6 0x250c3418b850821 0x5f61ae829d01d2)) (q (w 0x1d6c1acc46b08ca 0xfec013810900d2 0xd22034c82707ce 0xd261f383fb004e) (w 0x8d408483570b76 0x1a41f383fb05b6 0x2a442d4069904e 0x9c11a81090006))))))) (q (q (q (q (q (q (w 0x1a441383e707f6 0xd241ab435b9332 0x8d4084835b05b6 0xd5e1f383fb104e) (w 0x1a41ab82590e41 0x540af40698006 0x133c3a8415f801e 0xe7c1d284a90966)) (q (w 0x4dc24f83810e9e 0x23842bb8573047e 0xcdc13f85090b72 0x42400187070e4a) (w 0x1a41fd82cf07fa 0x127c5a7435787ce 0x29ec13f8acb047e 0xff405c808d044e))) (q (q (w 0xd5c05483e707f6 0xfec01381090006 0x2a64cc83e707fa 0xdec19b8a7b0691) (w 0xfec1fe81090152 0xafa054c3e700d2 0xcde11f8b4f038a 0x18c21a4c4af02d9)) (q (w 0x1cfa1abc27704fa 0x1a4054875b12d6 0x2a61f08a8680d3 0x1b021adc58d00d1) (w 0x11843a685dd1546 0xb6c1ac437b80d2 0x4244b583e70e66 0xd6c1fe83fb004e)))) (q (q (q (w 0x1a42c4837b07ce 0xdee4b5875c80d3 0x1a6034835b0e82 0x15621adc07b0201) (w 0x7a415f83818b66 0x1aaa207c8551366 0x96436680cd06b6 0x279a24cc0030e26)) (q (w 0x29cc124874f115e 0x1d3a257ca73117a 0x2c5429d84cf1736 0xa2c3e5807f03ba) (w 0x1d5c53a84af050e 0xc0406688f70dca 0x9cc15a42878ea2 0x14f43e585d7022a))) (q (q (w 0x1d4414385e3098e 0x37420889450602 0x23dc3a386e507ce 0xa1e0018707019a) (w 0xa1c07bcac301ed 0x1c1c42d86c1019a 0x2ae420742878006 0x8b434d8a6b0e3a)) (q (w 0x118414e89430ed2 0x10f423584230872 0x2152207c00301d2 0x2dac3cb81671572) (w 0xe0433044af8096 0x21944d9801f057e 0xc2416b8b0d02da 0x189421e84230006))))) (q (q (q (q (w 0x240c02580690cda 0x1a9453584ae8703 0x1da41ac822d0702 0x23dc14e89031286) (w 0x3a421183e7019a 0x1a2c143840f04b2 0x10e4235843d0f0e 0x1a4084849908c2)) (q (w 0xe0449386c6881f 0xa744a183590d2e 0x1a2c14380e9081e 0x11841f3843d0f0e) (w 0x11ac08480690872 0x16343ad42878932 0x16343904359850e 0x1e6a24cc003081f))) (q (q (w 0x7c47b833f0b1a 0x10440258b0f016e 0xa744a1868307fe 0xf9c3fd837506f2) (w 0x126412c80e90212 0x108c235828706b2 0xe044a1428780d2 0x19540be868b053a)) (q (w 0x108c1f38411073e 0x5f60748069087a 0xd7455c8b1b056d 0x11ac14e89430ed2) (w 0x12242f183bf0e76 0x118421e87310916 0x1c9c03484230872 0xa1c39842b7850e)))) (q (q (q (w 0x118415b873f02ca 0x1c9414380690872 0xa0c0534287850e 0x3844128775055a) (w 0x32c34840a786ba 0x127c26f42b78182 0xe064b5874c86b3 0x185c0a44499850e)) (q (w 0x2cc1608018895f 0xd3c078885d0792 0x1d440408ae709b6 0xc0418583130e8e) (w 0x19ac01f80e70822 0x39e1f38409016e 0xa42db83590c01 0x90412285770456))) (q (q (w 0x11ac1ae80e707fe 0x10e41f3843d04fe 0xa1c24c81090846 0x39e001870700d2) (w 0x118407381650eb5 0x39e03484990872 0xc2e34d89270e19 0x424211846b014d)) (q (w 0x39c03480a7887a 0xd242bf4313850e 0x3842fb85ab0c46 0xde41ff80bb0172) (w 0x95420882ad054e 0x11ac07488250ff6 0x1a421180030626 0x42411383e7011a)))))) (q (q (q (q (q (w 0x1d74046c28701ce 0x23dc0be879c81c3 0xc3918259019a 0x23436e878501c2) (w 0x39c053874081cf 0x1a6046806901c2 0x234034858d100d 0x1a44b5874080d3)) (q (w 0x1742034c08d01c2 0x30407d408d8766 0x12740c7857e814f 0x90c1208afb0c02) (w 0x5400d40e187fe 0x3e2073c00f0032 0xefc19f417d80f6 0x2dc07b8706831f))) (q (q (w 0x3de06e800310b6 0x1f2c2a484cf097d 0x1b041848a730ea2 0xc045348747117a) (w 0xa1e00187070dca 0xffc14380cd0d81 0xc1f3885b01ee 0xf9c20680e901ba)) (q (w 0x3a439240f7901a 0x22e207bc80d01ee 0x1a407b42878b12 0x16dc24f816e81ef) (w 0x15dc115802906fa 0xf9c120824507fe 0x9f45ab416f91c2 0x2034074874c854f)))) (q (q (q (w 0x19b41fd42ad80d2 0xc4e1f3830306fa 0xd26386887b0d35 0xd241accae70e8d) (w 0xc4c07480b701ba 0x5bc05c80bb0bf2 0x424001827f11c2 0x1524264416f8092)) (q (w 0xa243dd828f00fe 0xdd41e3854f0a42 0x22d43728067067e 0x1d442c4874f117a) (w 0x177422b83090606 0xf9c3ad86c10e8e 0x199c05b83010006 0x2ec2fb8607025a))) (q (q (w 0x1c1c57380b90212 0x2dc0b780dd0006 0xf9c20680e90092 0x3dc1568069101a) (w 0x99e00a826680ff 0x11cc0aec01502b9 0x177458e848b124a 0xff421c875b0e8e)) (q (w 0x162445e428987ce 0xffc14483310eb6 0x2034206816f07ce 0xf9c03f82ad00d2) (w 0x9f459f428981ee 0x213c12080e10052 0xffc144822701c6 0x1240b7807f07fa))))) (q (q (w 0x3dc084880d081a 0x1fe034800307ce 0x1fc3ae806914ad 0x1fe0f2816c80d3) (w 0x103a070c2d716bd 0x3de034800312c6 0xcfa144c46d00d1 0x2aa4406428f86ea)) (w 0x3de07b82590512 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(22,12349259909),(23,8560118009301034123397),(25,8154397711225463095432),(39,122060220211335),(40,127558852092039),(42,13825794191),(52,69276346802261),(58,7674750854955835465861),(63,10847144917140509089798),(70,1153061707239252167),(71,1035950524204638342),(75,3394583752918373408805),(83,101165607075987),(84,8892344046362626719880),(86,52232104517700),(100,959379434061930643),(112,2150158272886700121074969509773318),(115,119860593524892),(123,815232903528767573),(132,67),(135,563012083211083824),(146,1035947774888738918),(149,69825297096763),(150,15089819494550180372486),(151,563012082606710825),(152,218259904036963),(160,454889953395015685),(163,10773132750418941878276),(164,10773348923201055662084),(165,10773348927599370608644),(171,1026919682631049348),(174,119860593524790),(175,1135026966690889852),(178,1148557008301703388),(181,262460819745340580137078677510),(182,10847144907794660253702),(183,37782842964560689725087767),(186,95668787273862),(187,126455515504774),(190,92918800089233),(194,1148550411634647238),(197,8486470661089399062676),(199,114903864606728),(200,2271892346101024563818734297825288),(201,463922444504834121),(203,67627347927078),(204,6789194545579406164113),(210,8043708269822869651508),(212,549472143847866391),(213,382836208453361669),(214,1769972931565568044),(218,1652879341253935148),(221,486445391383273513),(223,69827377856572),(224,102266259734690),(232,441397847418920998),(234,110513268105349),(235,9445818464106941382829),(236,1067474069576982676),(240,463901001477644326),(243,30239925592079),(245,990909029768831124),(251,1144046262788145329),(255,860283745827127432),(272,22542538678277),(274,117107921231941),(280,981897982156111924),(281,8322318390),(283,68726725247027),(284,360328107061862407),(294,4058747622506346389541),(307,981897982156013608),(308,454917444139106381),(309,139101643505736),(312,1135011022027194523),(322,70126220825214540153864254),(323,9334953320184258535476),(324,58280492326997),(327,418877101442629640),(339,55528894382125),(345,14905446627756328017964),(347,123155839623302),(352,1148541614803345562),(356,16912310325),(357,887298196832829572),(358,896305396087570564),(361,563005485335814217),(367,1035941177416278159),(368,88859848212345678522023959),(369,11953940565911115702276),(373,1031445275242733716),(374,120960574890117),(378,1031445275242373253),(379,1026937276964864197),(380,954875284611965060),(381,1026932878649892996),(382,1121512868871184516),(383,125359158239381),(389,8302034753244128411688),(391,37480611536681379444596802),(392,463924642990972935),(394,12027664488512367419398),(395,59243416400319521383055493),(396,12027736550504854511622),(403,122060220784775),(405,963883583378350214),(406,1035941177416278150),(407,1035945575865442438),(410,88255606532848564664836100),(411,2028404387190916764624879892971526),(420,756687210703028264),(426,9445872508951267451037),(427,1819512527668027438),(428,761190810330398774),(429,101166412365969),(430,15053020595190753755202),(432,923326993851793540),(434,2656628394085790564356),(435,932334193106534532),(437,2292182188181463838263381710028846),(438,986377388634980484),(439,119860593524899),(445,139646433157173),(448,15033098293),(453,1067478469435760772),(456,55617265986633109827395657),(465,572019280922140745),(467,7933005284632488460420),(468,454917444139032612),(470,140752589652175),(504,14757800630218742456338),(514,16107003945),(522,140752589643931),(532,391858250309730311),(536,1153045213625245893),(538,1013431976714674377),(543,32039965719555534293139522),(586,138554573168781),(599,14315123785353289572356),(605,1121523314164293758),(622,454910297112125460),(625,1153058409174081720),(626,88255311515560969450618884),(635,614090803816425121863823589542),(637,990909025943101573),(642,6308945975),(643,119989097627488584571437060),(646,34088820334630),(652,13429734148748914294828),(653,13429788193594314162220),(657,1135039063399170220),(658,1135037413527748780),(667,2287666511357753499685),(668,13503584177088541343790),(669,13503584176538181550126),(677,9445881515601102094542),(678,1144046262788145326),(687,1157564204535644212),(690,68725584339012),(695,77380661380308928101482672),(696,77380587593332632860598448),(761,1751936540138848260),(762,136903559774294),(763,1769950938648330244),(764,1787965337157812228),(765,8855464086055177527368),(766,1751958533056086060),(767,1823994134176776196),(768,1842008532686258180),(769,3394583749619435749396),(775,3252501),(777,3318037),(781,3252517),(782,563003834994483255),(784,3350821),(789,141304223629366),(791,1783483730447679532),(792,1819512527466643500),(793,1842030525603495980),(794,2271773491464582780508344156209156),(796,3350833),(797,14499618272979467206722),(798,14794766178158820032578),(800,56630687752199),(801,391858252256043027),(802,563005484866117705),(803,3252549),(804,1148550411634647206),(805,16980377700),(808,3252551),(810,14942340130748496445506),(811,756685010740740136),(812,14610298737421724516418),(813,224307217989731),(815,12147581028),(820,3318109),(822,119688268305299409180672066),(823,1026900988382969956),(825,900800198816596040),(826,954843394345042004),(827,1134987379439861884),(828,1143994578694602878),(829,1080944183911415920),(831,963850593599782998),(833,47832917008403),(836,80273342496822),(840,123155101302916),(841,810728206269186100),(842,80274013601924),(844,486444288650321940),(848,1044949476249747625),(849,486444289657053225),(856,414377899861377029),(865,936859236700815493),(866,454900949786730532),(874,2150098843603384418180325745795078),(881,70126220897290830721892486),(883,9150634525732254580777),(885,454900949786730537),(893,463909248687333417),(901,1085494518890438791),(909,32040334703960659788636198),(916,138548934582325),(924,454910297179234340),(929,1031448024156020871),(930,2150098844208105591415719610859524),(938,119989023840511190087385094),(943,118209647952019),(944,2150098844208105591415721020260358),(946,1117012568181407864),(948,5838921778),(950,1148541615004549255),(952,69824827285557),(954,32989040254996),(955,8486502191234996043910),(959,1116972980930379896),(961,140754602934458),(970,1643872141999194156),(980,262463237744567271133242507268),(989,1139514621251829917),(997,851279847053607069),(1004,1148557008301703358),(1010,1148550411701772486),(1016,441403896880578610),(1017,454917444138770437),(1019,572025878461669447),(1021,37480611536681379444654146),(1028,69827377741886),(1029,69827377741879),(1030,51682885672982),(1031,563009333223923780),(1032,69825297276990),(1033,140202162643142),(1034,463909248217432086),(1035,8855473082259450224692),(1036,572024230469492798),(1037,8117549263472565567628),(1039,69825297047574),(1040,51682885394454),(1041,34088551882774),(1043,50583374045204),(1044,69827377725500),(1045,1639378441399312433),(1046,47834460635191),(1047,69824827531319),(1048,1013428127551529110),(1049,16711122996),(1050,13540387581146570522690),(1051,9445818456959444811977),(1052,101712879058984),(1053,1153058407294894249),(1054,191323345494095),(1055,127008023060630),(1056,55531914371117),(1057,118210990096519),(1058,77380144857966262831538351),(1059,69827176415287),(1060,9408852905719019782279),(1061,9999908916),(1062,633901471333153050184327495884),(1063,30240126828564),(1064,16979525716),(1065,16979230772),(1066,262470492037476332793191841836),(1067,65894390187793823386845316),(1068,963872030854643752),(1069,101708449873960),(1070,1044947826982305928),(1071,9445872508950931939516),(1072,9445872508949925167261),(1073,1153060607592603709),(1075,69825297342526),(1076,46733808001044),(1077,1153060607928959133),(1078,123709488226439),(1079,70126220762169645747732615),(1080,999920078253432979),(1081,8523538487),(1083,1040445326731427912),(1084,959379434061930644),(1085,110510986133649),(1086,68723168157732),(1087,563005482449936425),(1088,136901613240372),(1089,4026982448),(1090,69822679760934),(1091,69827377725493),(1092,454896551270432809),(1093,101166412439685),(1094,2271904730338006202848682145497134),(1095,262468981064678267941168398340),(1096,68725651497020),(1097,32989040255012),(1098,1013429776953188487),(1099,4612194984565687156772),(1100,495452588020785190),(1101,34088551882790),(1102,1013429776952729733),(1103,105014636109975),(1104,1148550411231936713),(1105,59380406575172),(1106,486444291267928132),(1107,454892702644117542),(1108,8523726907),(1109,69827377856604),(1110,69822679785510),(1111,1080989263283986486),(1113,68727664943149),(1114,454914145604223049),(1115,83017289097254),(1116,8412616116498780954676),(1117,314473646348532946167048814636),(1119,563017029805252677),(1120,10773389486384832880644),(1121,67623992074260),(1122,67627213692996),(1123,65894058146388948185825332),(1124,68725651431484),(1125,563000536661000252),(1126,454910296977907782),(1127,12819218605),(1128,508962286787174438),(1129,8117414155483744444549),(1130,69825297104947),(1131,572008833883758630),(1132,3691298838),(1133,30240126844950),(1134,47833453846550),(1135,68727664902197),(1136,68725584339004),(1137,68725651243059),(1138,12349259797),(1139,936828446616682629),(1140,1085481870748164238),(1141,3691421734),(1142,3726683702386955296809),(1143,2080831),(1144,563017031214735452),(1145,8523849822),(1146,936835043887792261),(1147,110513268007060),(1148,136902687924372),(1149,83018967040070),(1150,68727664844845),(1151,140754200363177),(1152,454896551404675113),(1154,936857034120347781),(1155,120960573808661),(1156,1013430876867518663),(1157,15033753653),(1158,9445818464106941358256),(1160,123709488226502),(1161,123709756727494),(1162,454910296507842580),(1165,1144046262788087982),(1166,314470321470415540720478142508),(1168,69827377684535),(1169,4685981961960171290686),(1171,1013431976714641553),(1172,1153054010859249871),(1173,1153045213625295005),(1174,1153045214564933789),(1175,1153045214363574429),(1176,110513267908741),(1177,563017031214735420),(1178,130857387212871),(1179,563012082606833700),(1180,734156016010969188),(1181,1121528813870391480),(1182,846777897163456669),(1183,463922444504735766),(1184,846777897162416149),(1185,5838921766),(1186,463918595878494230),(1187,563012082606833717),(1188,1153060607928934588),(1189,1013430327111630998),(1190,1148541614467629206),(1191,60480052568102),(1192,8560329696077853819015),(1193,140202833797270),(1194,14362534021),(1195,1035945575865442455),(1196,140202632265839),(1197,131951059410985),(1198,8892344050210917417096),(1199,56631627399206),(1200,463926292795432998),(1201,8523849815),(1202,8892371098750475092104),(1203,140752589652063),(1204,69827377872958),(1205,5838921781),(1206,138546787311639),(1207,98966516506685),(1208,9445818456959444811983),(1209,13422362687),(1210,4612194980714644938793),(1212,563012082607030325),(1213,382843355748802580),(1215,495452590638030889),(1216,7584178224),(1217,34088551628819),(1218,572019281391763503),(1219,463926291654434857),(1220,8389492795),(1221,140202162643145),(1222,572019281996062790),(1223,563012082607079492),(1224,16912310332),(1225,572025879736918076),(1226,8117526769116613157012),(1228,8389361723),(1229,69827176046639),(1230,9933226007),(1231,2576173060833507544699557974130750),(1232,307042983687519092713074475052),(1233,37480722203630075017445425),(1235,127008492937417),(1237,1148557009375576286),(1238,1153061708514517214),(1239,7181475876),(1240,17613609726801645310645872814238875652),(1242,247725470584791078),(1243,26391030702085),(1244,68726255427661),(1245,56631425687559),(1247,59380540940324),(1248,463924644064911433),(1249,62129655382057),(1250,99515802632276),(1251,59380540940356),(1252,55531578957860),(1253,307042983687456031321362907180),(1254,8523702366),(1255,8523595835),(1257,1148550411634532553),(1258,563005483322286121),(1259,68726255132717),(1260,4501496501875354517541),(1261,37782953708079925550268453),(1262,563009333827764284),(1263,4501446957881608257557),(1265,77078319276465475716628670),(1266,118207567093831),(1268,55531042119757),(1269,7181475908),(1270,69826370846779),(1272,68725181653069),(1273,2271899778577775274351287710793772),(1274,15053047628335000698926),(1275,62126568210473),(1276,1819512527466668073),(1277,981902380337037398),(1278,2576128491365168170659189658861612),(1279,50583642480708),(1280,56631627382820),(1281,463926292258414633),(1282,122060219670551),(1283,8560329699926614810760),(1285,29140078370836),(1286,1044949476249747601),(1287,70126110207819738898301060),(1288,1044962120431894662),(1289,1044949476249747589),(1290,70126110207823587592184006),(1291,7674750867053080666247),(1292,564564738657337360201624387716),(1293,69827377872990),(1294,77078319244940828349309135),(1295,8117490733720443977873),(1296,1148548761762873518),(1297,62129789599785),(1298,3691397142),(1299,12027664488512367419431),(1300,56628540227631),(1301,463901001544548359),(1302,56631426162767),(1303,109406776270916),(1304,14462814868921438027822),(1305,69823015346224),(1306,130300517253180),(1307,140202431144134),(1308,68726725271643),(1309,217710416355372),(1310,1148554810150944999),(1311,1076488417469587590),(1312,1842030525804879918),(1313,1153045214564835529),(1314,572025879736934494),(1315,454910296508121096),(1316,1035941177416278153),(1317,101167217647749),(1318,101165607035013),(1319,1148554810352271544),(1320,1035946125218201747),(1321,572019281996005438),(1322,9297915687712309362728),(1324,12349243527),(1326,756691059061342248),(1327,572019281391935567),(1328,454914145604149268),(1329,1153054010859307209),(1331,990909029500035205),(1333,9408924968812025708689),(1334,14899929111),(1335,2150158270771006118243477641109550),(1336,1148545463832142025),(1338,123709958094929),(1339,66498963782544987180384389),(1340,1139534415481462938),(1341,68726725247029),(1342,1013430876867518665),(1343,8892253978219175354504),(1344,990895282651840645),(1345,1153045214564835473),(1346,14430101654),(1348,140203236450511),(1349,1153061707239088283),(1350,5839142982),(1351,563017031214735413),(1352,69827176546359),(1353,14899929223),(1354,122608030015634),(1355,10067542025),(1356,572025879736934455),(1357,69822679760918),(1358,69822679785494),(1359,81917643235378),(1360,8892375602350102446216),(1362,4612194981816908292169),(1363,110513267851399),(1365,62126568210477),(1366,572025879736918069),(1367,1044949476249731241),(1368,9445872506202152755387),(1369,123709823778911),(1370,110513268007062),(1371,572025875844210736),(1372,68727060545581),(1373,981901280825409620),(1374,70126110207819738898407560),(1375,8301958157414907936913),(1376,17614360195764021198591594200123359236),(1379,423386197889835030),(1380,563017029805056045),(1381,563000534513369133),(1382,138551150149807),(1384,14966317181),(1385,14430027871),(1386,8892344050210917433480),(1387,1153061708514517182),(1388,490936345016475718),(1389,2150158273189152981948456065581074),(1392,140204444623079),(1393,8523726942),(1395,110512261218452),(1396,1153061707440685271),(1397,127008023060627),(1398,1153054010859307153),(1399,1153054010859290829),(1400,1153060609002840269),(1401,8117526769114532708413),(1402,8301940153461960220805),(1403,454893802491289620),(1404,5192923286723219292046818753814569),(1405,454892702778163205),(1406,454914145738465353),(1407,1148557009174143198),(1408,495452590638293065),(1409,9445881516150522306705),(1410,10846928735012546469897),(1411,1144032512986611838),(1412,47832447107091),(1413,563017029335531597),(1415,2435204416456364179460),(1417,118209849499795),(1420,9445818456959444689053),(1421,62127776063527),(1424,18777495625973433720823837405930176548),(1425,1040455223679312073),(1426,1035949974515990728),(1427,572017629976780822),(1430,2576128491667288936085707345477676),(1432,1080990362929848399),(1433,1116979029250982008),(1434,252559716987521837668862312452),(1435,262463237744553761983627837444),(1436,17115798285296357108853676720672382980),(1437,8412679160296561352741),(1438,1319612968828518444),(1440,123159933731020),(1441,77380587593335931865243849),(1443,495452587550883862),(1444,572013781216305199),(1445,454892702778335252),(1446,122060220301447),(1447,2028404386586195586886435954900998),(1448,572024230469533775),(1449,572004986935435337),(1452,1044962121572753543),(1453,2435204417556077133828),(1454,13503521126143398363185),(1456,572013782222954537),(1457,81917307691044),(1458,68726724984891),(1460,212949263467218831024366600196),(1462,2292174755704676234238832587186220),(1463,2535563670948496279326199804018734),(1464,12349235336),(1465,463904850171043881),(1466,572025879736934462),(1467,2576175541549621358745259415650348),(1468,32039854998555396720361538),(1469,20771479616327491572077834781940203566),(1470,3800484189480675614761),(1471,1010197459362776192571587182654),(1472,463901001410486280),(1473,68726725238869),(1475,130857454854183),(1477,1416241614287347687134003805873288013120970758),(1478,262474118076930293647676858374),(1479,8523317296),(1480,69827377406000),(1482,7342533810797765787782),(1483,563017031214809165),(1484,309517956776590750106926620691),(1487,1819524075560099884),(1491,55528894341140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749370,get4 s2749370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258c156c2a5133d 0xffc1bc840d058a 0x1a405b882707ce 0x21cc392828901ee) (w 0x2d7415f40f780d2 0x266c15f42c58b8a 0x73401483348627 0xcd613f85b7048a)) (q (w 0x19b21bec52f0ab1 0xfec05c80bb0bf2 0x186c19a440f87fe 0x103c2cf83f90cda) (w 0x10340248a1b0742 0x2cda19ac3e70212 0x4ac207c0b90176 0xcd441483fd1592))) (q (q (w 0x103450d804903da 0x167c4048109101a 0x3dc034800307ce 0x19c147412b8512) (w 0x1d1c152828f96fe 0x17dc300860715ce 0x2dc05c80bb0092 0x203406e83ff081a)) (q (w 0x3dc034800307ce 0xab219ac1090512 0xf9c20683790586 0x4ac235c28900d2) (w 0x55c0cd412b866a 0xb0c3fd402f805e 0x4a4217415786f2 0x2e2c0708b7f0aee)))) (q (q (q (w 0x2e41fd82d116a6 0xff42068049025a 0x2dc1ac812987ce 0x1a4406882701ba) (w 0x3dc09581090512 0xa94303828e8257 0x2e405d812d0bee 0x1a40b7846b07fe)) (q (w 0x1034024870901ee 0xc095880d07ce 0x2dc1a4428f8512 0xab219ac0dd07fe) (w 0x1a40b7833506f2 0xf9c206870901ee 0xc1478289101a 0x4a41a4416f8256))) (q (q (w 0x1a40b783fd016e 0xf9c06e870901ee 0xa24001812b101a 0x4ae1ba83388253) (w 0x4a407b877100d1 0x3de4f5865e80d3 0x4a603482d50cbd 0x4a43c980cd11ed)) (q (w 0xc38c86d301ee 0x1cdc12c80690e6e 0xe03480030e32 0x140c2bf82270ea5) (w 0x1a4001850107ce 0x1a637184c48007 0xf207bc91b0981 0x1cea01ec4a9092a))))) (q (q (q (q (w 0x13ac52741298a16 0xa262a084c082df 0x1d92147c4470ec9 0x2312156c3cd07ae) (w 0xcd6285893305aa 0xd262f483e10921 0x24f21acc2cf1195 0x17ac2ce4375851a)) (q (w 0x23c2235c4eb085f 0x1bc33b4499918a 0x1f2c124449d80ee 0x14445bd44b7819a) (w 0x137e2f3883a898f 0x62290c5171659 0x2c8229ac44708aa 0x2dc434945418ae6))) (q (q (w 0xe742ac45ab9262 0x8043dd45b18aba 0x16ee2a38afe8403 0x1d92147c455051d) (w 0x26b2304c47308f2 0x14d40d2460b88c2 0x114c11841a5888e 0xa8c1894611888a)) (q (w 0x29ec1fc82408627 0xdf6104837c8c2b 0xd341a883ab065d 0x18662a3832a865f) (w 0x1dd2312c3cf0ec9 0xa44bd462984fe 0x5de0f881768c5b 0x21520f8c1a3033e)))) (q (q (q (w 0x146231fc43d0876 0x974235465d8f2a 0x197e12e883a88d7 0x2152330c5830f1d) (w 0x84c0e046658286 0x2cf40a442138432 0xffc18783fc8ccf 0x11142298764861f)) (q (w 0x19f619584c88cd7 0x294a159c2950565 0x16243ee468b854a 0x1a3e033833e8d1b) (w 0x1232352c3c30ff5 0x2dca369c3b10756 0xf7434f46e3853e 0x38616180e08dcb))) (q (q (w 0xb0e12288630d31 0x171c297852d0a81 0x13122a0c9cf0b92 0x3dc262405980b2) (w 0x1a66083843681ef 0x88a3bcc3091059 0x1dee050809b03ea 0x23423bec5ff06ad)) (q (w 0x2241ca478782b6 0x147c173845b07a6 0x116e09c823e87a7 0x61a3cac0cb11a5) (w 0x83c5c7481d80c6 0x209e2f18b02904b 0xd522b8c5e90ae1 0x1ec05443558bd2)))))) (q (q (q (q (q (w 0x20b612e8ab48153 0x272a431c2c7111d 0x42458748658392 0xd96084836490eb) (w 0x131a447c10916b5 0x13f41b544c789fa 0x7860b381e086d7 0x2be2458c9cd1175)) (q (w 0x179c47f48bb85aa 0xf3c1e4800e917b 0x6d60da853a91a7 0xd2a29dcb3301f5) (w 0x290a17fc10105fe 0x1cc07c48f788f2 0x243e0cb88189207 0x11cc3b68019118d))) (q (q (w 0xbe248bc479118f 0x1df21a0c3410706 0x14f426049198176 0x2d3a48fc1350e06) (w 0x2a72492c1a704ee 0x2043cb493d81ba 0x25f62c2867492ef 0x1d12161c13f0585)) (q (w 0x265e5d38245028a 0x1f4a4cfc037080d 0x4624d2c5e90bb6 0x7024d4c08501b2) (w 0x115c36441f383e6 0xe0c17d49b3889e 0x26f611482408707 0x4242f9860d017d)))) (q (q (q (w 0xabc0ad889a817f 0x31406986908c1b 0x27361f284889397 0x9124e8c3d502b9) (w 0x27d2483c6eb120e 0x21cc3a449e18c66 0x279e001858b0f62 0x25244d983ad1575)) (q (w 0x7e415a49b384ea 0x233e0d788ce93d7 0x26b24f7cae10ded 0x11e42dd49f588e6) (w 0x1da42be89448b77 0x58c38d4a0981d2 0x293e23c848e8e37 0x9c4fc84290bfd))) (q (q (w 0x9142be82290456 0x4fc4d788890dd6 0x4fc4d7871a8457 0x93612689be8853) (w 0x2d1a10bc2170381 0x840a54a5782c6 0x296e01280be8297 0x4cc09a81990d29)) (q (w 0x66600b800d0026 0x17e2071c0e30a0d 0x2c043f145078086 0x7a45184a6589fe) (w 0x299458089610c76 0xce401182e29463 0xa540d64a65867a 0x2fc1f7864294d3))))) (q (q (q (q (w 0x24fa321c3090c82 0x24fe15f8121024e 0x18bc2ff80e31455 0x2492539c2950566) (w 0x81451949258452 0x130402e832a950f 0xa8c15f4aa3897e 0x2ad605280be9553)) (q (w 0x8fa2a0c8670a81 0x188c0a281ad04ee 0x5b6153816d166a 0x226c341825301d6) (w 0x11dc20c4ac3844e 0x140c15285c4958b 0x13fc25a450389fe 0x14fc25f45018a02))) (q (q (w 0x2b26490872e8a7f 0x2fa4d8c15b1361 0x2b3e08485f90cda 0x2b763e885eb0ffd) (w 0x28b41cd85790819 0x2b962ee854a95bf 0x122a57cca930659 0x25404c4b03888a)) (q (w 0x1cb4001872e961b 0x1efc0018850961f 0x162c001867490a3 0x2c5618d84189623) (w 0x2c5258bc2d5138d 0x11d45214b1588ea 0x27ec0018aba9487 0x2a0e23a8a829577)))) (q (q (q (w 0x12fa58ec4711605 0x1fba58fc547064a 0x11dc3ec49819302 0x61402e86488fb3) (w 0x116e141845a9643 0x2ca6465899916dd 0x2022595c2cd0831 0x19e42448b2f88c2)) (q (w 0x10e4348882707c2 0x14f42e28678966f 0x240432b4b3f8a4e 0x1a4c13f825d0d12) (w 0x160c33b85870cde 0x19e25a2c5811276 0x2d1e149829f0fb2 0x2d4e3a580030e91))) (q (q (w 0x1e8a5aac5810f5d 0x9fc15f4b578b06 0xc2c587a096b7 0x23b42bc84dc96bb) (w 0xc7c09a84c496bf 0x162c5874b678de2 0x2dae223836e961f 0x218c32781d10359)) (q (w 0x7240c141d1862a 0x6b218ac13b137e 0x26ec3438255045a 0x74600181d10a72) (w 0x1bd25b7c1350991 0x1c045bdc12f0b06 0x1c025bfc6fd0b02 0x22243374b858b02))))))) (q (q (q (q (q (q (w 0x5c0b785830cae 0x220a0b7c013001a 0x8140cc4b8984fe 0x1bf45bd86df1712) (w 0x89c380827f02de 0x16042c386930d12 0x5be009800d002e 0x2dfa0cccb7b0df9)) (q (w 0x1a4c12e865713de 0x34009816f04b6 0x58c47549ef802e 0x1a4c34489ef16f7) (w 0x5bc12e825b0cae 0x5be009800d002e 0x11ac4f7c6e30cad 0x161c3498a990cf6))) (q (q (w 0x2dfe00b800d0026 0x2dfc37b8b4501ed 0x6dc09a86f30d12 0x3400b816f0e06) (w 0x5c3444b458026 0x27ba5bfc013001a 0x5c54c867b09d6 0x195a4f7c013001a)) (q (w 0x1bdc26884d90332 0x4c006801713de 0x6642c386e08333 0x2dfc0b78703168a) (w 0xc377416f970a 0x5be0b786fe8333 0x22d413480ad0ff5 0x15d42c586ef05aa)))) (q (q (q (w 0x172459f842d0ae6 0x16243378689053e 0x1ba40db87031236 0x149c26286730df2) (w 0x5c00687010982 0x21aa216c1350026 0xefc37986bb0bba 0x1ec0ce82050ab6)) (q (w 0x5c34a81350266 0x123a37fc013001a 0xefc37984770bba 0x19fc37f86571446) (w 0x4c00b800d1622 0x149c216853d0dfa 0x10b609a87010982 0x5c37fc29d0d11))) (q (q (w 0x2daa435c013001a 0x5c00d89ef88aa 0x1bd259fc013001a 0xd0446685230952) (w 0x2cfc24483bf07ae 0x16b409981b108ee 0x6dc48d83250602 0x13043778695098a)) (q (w 0x4c0068017026a 0x21ac4b4891f0de6 0x6c609a84c10a4e 0x89c1a0c5930dc1) (w 0x107406e868904a6 0x4c006801708ee 0x6c44b486790de6 0x4d4260852710d6))))) (q (q (q (q (w 0x5c009800d0ce6 0x1a20d8c6f7085a 0x1bdc0d881350026 0x2c444b1870080d3) (w 0x6c6009800d002e 0x3433a827f0681 0x2a32216c013002e 0xc0458887011192)) (q (w 0x3400980170992 0x1032291c1350dee 0x4aa377c3ed0846 0x275c5b6412b86f2) (w 0x133c26a866f0dfa 0x3400b89f90dbe 0x1be437486550026 0x142c2aa8a64951b))) (q (q (w 0x195c11583408aab 0x155433d893909aa 0x19d415f8a8d16ca 0x19643238003085a) (w 0xc0437786e90256 0x1c0409a86f70992 0x3400b80131622 0x484209422b8df2)) (q (w 0xc04291822b024e 0x10b437b81350992 0x5c0098b110e02 0x6c41cb8003001a) (w 0x3400b80690ce6 0x4d4378867d0026 0x10fa090c0130dee 0x20a42db846706fe)))) (q (q (q (w 0x167c4b48809074a 0x49e37c86e9085a 0x49c0d8c58b0e01 0x4c00b800d0cea) (w 0x1bcc23b8a20824f 0x6f40db81270cf2 0x1bfc0098017001a 0x49e009800d002e)) (q (w 0x17b2115c5890de9 0x27bc24584890ac2 0x202423086f30d76 0x148e2e085950b5a) (w 0x12241df88cd0455 0x118400d830108ae 0x8ae009800d002e 0x1a4c33788ed02d9))) (q (q (w 0x11c06f858d0b12 0x235c40f857303d2 0x8ac2e385c911aa 0x1a2429187010de6) (w 0xc9409386f90dd2 0x1a409086f716de 0x5c009800d0ce6 0x11dc57f416d90d6)) (q (w 0x1b82291c6f30457 0x195c1078b5b0b22 0x1bf446686f5099e 0x122c24485e3077e) (w 0x1c04379847713de 0x4c00680170a46 0x6c5b783250602 0x19e4009800d002e)))))) (q (q (q (q (q (w 0x484093886b02da 0x4c00686730dee 0x1222090c069002e 0xa7c344412787ae) (w 0x4c006801712d2 0x142c26786f482db 0x148e51185570dbe 0x5b433c8ac50de5)) (q (w 0x149c009800d002e 0x15562308ae282db 0x3742b0c29f164d 0x5c2aa841b0d12) (w 0x28fc3818013001a 0x4c090852700d2 0x191e23b86f28aab 0x123c245838506dd))) (q (q (w 0x191c37985dd163a 0x5b438085550a8e 0x1a40908013147e 0x1684546416d8dee) (w 0x142c499855916ca 0xf0c1e0858f0cde 0x5c29e86fd0a46 0x148e2938013001a)) (q (w 0x10b429189630e05 0x2c4400187010cea 0x1a4090816d0de2 0x4c00680170ce6) (w 0x83c08740698dee 0x19bc37e8657021f 0x5c26684d309b6 0x1b7a090c013001a)))) (q (q (q (w 0xb3c10783bf155e 0x142c4ee85590aae 0x16dc1bf852082db 0x20a450d82990546) (w 0x19ec48f89690b3e 0x10b42c7866f02da 0x4845b380030cea 0x1ba4009800d002e)) (q (w 0x48603486f70df2 0xad40b6c7d90de5 0x2c4433f81bd036e 0x14860098017001a) (w 0x106c06e8b270d11 0x1484381854d076e 0x2d9c18f84d310d6 0x4843808b110cfe))) (q (q (w 0x3400b81b70a4e 0x48603486f70026 0x16f2290c31f16dd 0x2714291c4070872) (w 0x10b4097850b0dc2 0x19bc37e86570cea 0x134c26d83430006 0x1c0426084c9099a)) (q (w 0x48429086f11622 0x5c09a86f700d2 0x19ea034c013001a 0x4fc49986df09da) (w 0x9142bb858f0cde 0x2dc06a86930482 0x486009800d002e 0x13b432b813f0681))))) (q (q (q (q (w 0x124c49984a50cf6 0xbac203866f059e 0x3400b85b90872 0x8942de42eb8026) (w 0x13b437e850b128e 0x163c33788890dbe 0xbac2bb85930d26 0xc33a842d0242)) (q (w 0x5c588870100d2 0x1a4a090c013001a 0x16e42bb85931112 0x101c04084390cae) (w 0xfcc2168409065e 0x1a4255858f0cde 0x5c0098b110e02 0x87c34a4225801a))) (q (q (w 0x222436f8081033a 0x10b409a85930d26 0x271c285867b07e6 0x1c040348225059e) (w 0x4cc2c7866f1622 0x896009800d002e 0x3400b82270d11 0x8941a082eb8026)) (q (w 0x902090c1990242 0x2714349819985d6 0x48405b8003085a 0x3400b8b110e02) (w 0x67436f41218026 0xefc19e806102fe 0x4d409982050ad6 0x1424285867b127e)))) (q (q (q (w 0x149c001842d0612 0x2c443808b0112c2 0x89600680170026 0x189c09d80e305c1) (w 0xe9432a88550cb2 0x15d42d08945081a 0x16dc5b284a305b2 0xb4c0f48225138e)) (q (w 0x1ba42498b0112c2 0xc21683090df2 0x5c0098b110e02 0x163c37a40e3801a) (w 0xc33a80e30277 0x38e00680170026 0x19d2112c4890de5 0x3400b80030276))) (q (q (w 0x10e411242e18026 0xefc001842d0b72 0x5c0098b110e02 0x28c2112c461001a) (w 0xbae255859f0b42 0x1bbc28b89fd1461 0xbac2dc85b7044a 0x12ac37c86e915be)) (q (w 0xb4c001842d0612 0x2c044b081e90926 0x5c0098b110e02 0x8c3214225801a) (w 0x164c34989970672 0x153c112833d0086 0x12ac2ca849709e2 0x1be433a830901c6)))))))) (q (q (q (q (q (q (q (w 0x7a43748003085a 0x19cc1708b0112c2 0x2c4438080690242 0x5bc009800d002e) (w 0x10441f785f685d7 0xbac5828b390c46 0x10c2c98693132e 0x89419e83390046)) (q (w 0x13c40f481790a9e 0x124c580896109ea 0x10b407182e1092e 0x19cc18480030cea) (w 0x1ba458887010242 0x4c00680170df2 0x5bc03484ab0b2a 0xb3c24f852281c7))) (q (q (w 0x1c188863c8243 0x276c21280ab07e2 0x1e24986f90dd2 0x89651683050671) (w 0x26642dc85a110aa 0x4840a289c7000e 0x224c3ba8143016e 0x1be4374842d05a6)) (q (w 0x1a241138a290926 0x5c009800d0cea 0x5c00686750362 0x220a003c0690026) (w 0x13b40ce82e1840a 0x1b7c4a380810cf6 0x4cc449871b0242 0x10b433a86f9026a)))) (q (q (q (w 0x1a240098017001a 0x2dc0098017001a 0x1bb40d8842d0332 0x3433a8069000e) (w 0x19d409d8013002e 0xd04009800d002e 0x4c00680170cea 0x4c006801a800f)) (q (w 0x4ce37080cd002e 0x5c080807d0d29 0x1a5209ac013001a 0x89432a82b3166e) (w 0xe44169867b0a2e 0x2a9458b864505aa 0x1be437481350ce6 0x5c03487010926))) (q (q (w 0x22da09ac013001a 0x257c180841f10d6 0x4d412c865702c6 0x4cc2c685910cde) (w 0x3400b867f0d12 0x1b8407180070026 0x195a099c16f00d2 0x34344806916f6)) (q (w 0x10d209ac0170026 0x6dc15a413b88aa 0x17a43794199837a 0xe7c42a41b190c2) (w 0x294c2b985a50966 0x1ba414f88190a52 0x5b433c41bd8df2 0x1aec0d886fd037a))))) (q (q (q (q (w 0x9fc13b827d0e02 0x28a41b8877504ea 0x4c0068689044e 0x5a4475416d802e) (w 0x1be437483570bfe 0x1ec0448b0c8363 0xd7c0db82050d2a 0x5bc09986bb026a)) (q (w 0x220c00b8013001a 0x5b405c80bb0362 0x66400382271452 0x38c33f81330d12) (w 0x3400b816f00d2 0x18dc10840078026 0x3ec573825e826b 0x1b7c06e817c82db))) (q (q (w 0x1dd405b8b7304a6 0x89c034829d0d2a 0x4c006816f0d12 0x94a034c133002e) (w 0xdbc238816f94da 0x4c0068689168e 0x374411417d802e 0x11d4484841b0333)) (q (w 0x89c5a3845702fa 0x5c009800d0d12 0x6c605c875482fb 0x1c0435d817d0de5) (w 0x4cc003806904fe 0x3400b80e30cfe 0xfac1fe40078026 0x4e1d5832c801b)))) (q (q (q (w 0x203a00bc2a913d9 0x12ca034c2d10a22 0x101a071c4b5144e 0xf5c248413388a2) (w 0x11c4221848a82fb 0x6f61e08862836f 0x2caa175c6d30655 0x207c3444305800e)) (q (w 0xc1420f846101ba 0x2caa182c007059a 0x1c182867908ee 0xd841b3836d1682) (w 0x10f40344305800e 0x12fc0fe854c80d3 0xc4fd41fd898a 0xdb41b08367060a))) (q (q (w 0x6a188c97d000e 0xc33a8407019e 0xd841b3830513f6 0xb2e00382cb06da) (w 0x2d0416584510035 0xc144fd80030cea 0x1c1b6836106ce 0xb2e2388a928037)) (q (w 0x18c21a0c5dd1605 0x22d21a1cb9f130a 0x5221b3c5b50aea 0x8a411f82410176) (w 0x294129414984ee 0x64007831086df 0x124423983cf112a 0xc462f0848b075a)))))) (q (q (q (q (q (w 0xfc626b831d1429 0xfea208c8e31111 0x1b4437442d8e72 0x10d6192853e80db) (w 0x267a24fc16311b5 0x83c0c1403b8076 0x13c61078b5a8947 0x26fa27ac5771265)) (q (w 0xedc20c45118a16 0x16450843b7897e 0x1164224800e80b3 0x148e19289108a43) (w 0xec2268443001d 0x14fe238841c8077 0x2bba2aac2030a99 0x2cc08845a1889a))) (q (q (w 0x10cc08540af815e 0x44c13881188867 0x9c61b982e28227 0x121a171c3c10d49) (w 0x4ca1b9c3cb0bd6 0x11442444133819e 0x18de2c0868c8c4f 0xafa31ec0730d6d)) (q (w 0x178c2b746438e52 0x215c18d800e8adf 0x19be40588808c8f 0x19ce1eb83cd0461) (w 0x19d61b1845514ed 0x165c1d684150461 0x454015808b0202 0x16d2015c0cb0232)))) (q (q (q (w 0x25bc01584158872 0x20cc2cf850b04ea 0x142c2db85830e66 0x20cc2cf85830e66) (w 0x19ee01b81008057 0x1674293810f1071 0xac3a085e1147a 0x19f6576869c8057)) (q (w 0x1a7457684610cdd 0x17ac49d8ae10e82 0x32c07c466f9066 0x19bc015873a8cff) (w 0x160c39985951066 0x1cac03c885c8057 0x11e40478231162e 0x149c2e8847308ee))) (q (q (w 0x124c004850b096a 0x250c39744b58e6a 0xcb2337c73502c6 0x178423b8ac514c6) (w 0x1a5610180948d1b 0x1cec50e868d0cdd 0x20e44408163096a 0x17842c2859d0e5a)) (q (w 0x242c187330b2a 0x12d62d6802b0e6a 0x21342b3838f0921 0x1a361f0869c8cdf) (w 0x25fc29385ad0cde 0x1cd42ca88391102 0x17ac2c187330056 0x20e4440897f102e))))) (q (q (q (q (w 0x1cd42c187330b2a 0x19be25a87410056 0x16742f5810f0e75 0x26fa352c5830e66) (w 0x1c1403b819f026e 0x142c4a781590d4a 0x16742f5873b102e 0x1ccc25a87410cde)) (q (w 0x20cc01587350b06 0x123c1d584188057 0x12d6015859b08ea 0x3e424783b90065) (w 0x1a741b48073113a 0xac2cd84b512aa 0x32c33a81a48067 0xcc35f81a58016))) (q (q (w 0x32c4b785bc8067 0x12d6039869c8773 0x142c1dc80330202 0x160c41984390e66) (w 0x28fc20c872e8067 0x161439685d115fa 0xac00485830e66 0x19f21dcc5eb0e56)) (q (w 0x11842e3466f8bd6 0x20cc2cf82a50cde 0x1cb457e872e8cdf 0x1d041dc858508ee) (w 0x1ccc019873b0cde 0xce39584390b06 0x1e400485ab0d7d 0x290c4aa43b98066)))) (q (q (q (w 0x1afc06581a501f2 0xcc03c83b90b36 0x166c49840338056 0x2914230848b0d7e) (w 0x1cec39a83110e82 0x20cc01584e909ae 0x22c1f241a58066 0xeb413a87950232)) (q (w 0x4042cd89930922 0xac2c18733096a 0x153c0d280331066 0x19d4463408b8196) (w 0x1d042f0848b075a 0xcc00580cb0116 0xee62cf88f08117 0x1caa045c08b0d7d))) (q (q (w 0x1cec26887350326 0x1614396802b0116 0x8c2015c1a508c2 0x11d4238819395de) (w 0x17ac019802b0e5e 0x17ac33e808b0e76 0x1242015c08b0e76 0x1d042f0869d0ce6)) (q (w 0x22e28583668067 0x8c401984550d7d 0xce3a0847308f2 0x202a0d2c4510d7d) (w 0x1c94019836788c2 0x12d624580339066 0x1cb42c1808b0e65 0x123c34e83dd0e56))))))) (q (q (q (q (q (q (w 0xcc39d84b50872 0x122a25ac5810e7e 0x69625a8033034a 0x69225ac0ed0d25) (w 0x12d20d2c0330cfa 0x134620e84b581de 0x1cfc26889630e5d 0x6942f087410bce)) (q (w 0xae398802b0066 0x64a019c29f14a5 0x64e58e89290c22 0x122c24884710ce5) (w 0x2a0c22a8230834b 0x152a0d2c1a5088e 0x11dc20c831b063e 0x142c4e3431b8bc2))) (q (q (w 0xc7c4c6873489a3 0x8b44d844e98602 0x19be01485fe8b57 0x1672017c1af005d) (w 0x2be451b44d789ae 0xeee1dd86948cfb 0x1cf217dc58f05f5 0x2c8419546958056)) (q (w 0x2c8c118432b830a 0x111c35f46a58792 0x1a7235dc3850462 0x1aee39886bb079a) (w 0x204a369c6730d39 0x15f458546e18756 0xa7c5488253123a 0xf7434e46e98b3e)))) (q (q (q (w 0x1bbe29489228ddb 0x1bd613a89a912dd 0x74c04a80730131 0x26a406c8113159a) (w 0x4ca37cc009010a 0xf8c35d86f905f6 0x214c1b1836907ca 0xbee35f872d0a9e)) (q (w 0x64a1f1c9bb1455 0x157e39881938abe 0x1c9237cc0710695 0x2c3c20d80dd0ac2) (w 0x1ccc58784e908c2 0x20fa274cae30b12 0x13a440b881f01ba 0x2b4c2a78725161e))) (q (q (w 0x153c2748817063e 0x17740d244e9961e 0x1cc40d2c6bf0d3a 0x11dc57246fd961e) (w 0x13a437e87408dff 0x13a40c9873a89d3 0x171a0c9cb0f0e62 0x11f44d544e9918a)) (q (w 0x132c21a45438a86 0x153c2af8b0e886b 0xcfc02283188997 0x1aec245455f8672) (w 0x2ac56d46fd891e 0xca420f40ab8856 0xc409986be8857 0x1c0620e8031896a))))) (q (q (q (q (w 0x1cfa27dc0d309f5 0x1c04230858b11e6 0x1d0401889528e03 0x1cca018c7310e02) (w 0xbd405485b70252 0x97c22880850dea 0x165406987310202 0x94c2bb869d0d7e)) (q (w 0x3740188725053a 0x1cfa054c695096a 0x3e2054c0a90b16 0x2a401886bf019e) (w 0x2a60e584a68063 0x4a623884750461 0x19d20e5c27303e5 0xbe217ac00b0196))) (q (q (w 0x137217cc035071a 0xe3616a850b1146 0x7ca34ac25d0e41 0x29220e9c26f03a6) (w 0x7ce542841f068e 0xd1e459857708b5 0x6a22dc9630e45 0x1c42063c0c701ae)) (q (w 0x1bd638780d78006 0x1c063d680030f7d 0x202c1be8a3910a9 0x1c6e16a88a48e07) (w 0x154c1d284231119 0xafc2e385c503c6 0x237c1bf85ad1322 0x78e13f88290b3e)))) (q (q (q (w 0x154e221844d04cd 0xd4239ec27f13b9 0x22121a8c2e507a2 0xdfc41a47558aee) (w 0x167c41485b7058a 0xe942cf85b90846 0x29aa162c9691012 0x1fc12a480f88ee)) (q (w 0xdac274407f84a6 0x16942c488b90e66 0x17242e3852f0a5a 0x1c9c23089cf054a) (w 0x16da274c0310e5a 0x72614082bf0392 0xe7428c82d90671 0xb6627f86550746))) (q (q (w 0x4ac455837715b1 0xe7411c85f88257 0xfb41f7885505b2 0x1a1450d8413081a) (w 0x18c4319862f165a 0xb66238848e8473 0xd021bbc58110a1 0x2c33a434188e6)) (q (w 0xe8e19283b68017 0x27821dbc3cf0d49 0xd7c1f843ed89fe 0x103616a842c87e3) (w 0x15020c5ca850315 0x7d404a4413935e 0x15ba0fac0a10136 0x764089442d87b6)))))) (q (q (q (q (q (w 0x178c4fa41d9892a 0x1506439875a892b 0x224a2b7c00f0035 0x16de14181bf039a) (w 0x60a33ac0030f45 0x3bc34846a5936a 0x98c129469181da 0x11dc0b2426584ca)) (q (w 0x1cce23b8a9282cb 0x15dc12581c91361 0x492125c22f045a 0x162c3d2483587ae) (w 0x97a426c0031073 0x43406680990426 0x14c02b8b4d01fe 0x1e52009c41b0026))) (q (q (w 0x208c1b68735051a 0x1d4400980dd01de 0x41c2f383dd054a 0x29e4082892f0912) (w 0x5943f686f708e2 0x4e00187b708ae 0xe52029c3cd1069 0xfec3ea82cf0a3e)) (q (w 0x169459887fb116a 0x1dcc2e385c91022 0xa941b885ad0fc6 0xf142ae41058f22) (w 0x21541b58663041a 0x16942978b310c76 0x1dcc4e785c70b92 0x1fb415287e70fc6)))) (q (q (q (w 0x4141e987d50662 0x11d409283710112 0x4c029848908c2 0x115c1a481650fda) (w 0x1222009c0030f6e 0x20e2029c3cd08ea 0x1fda009c6af0026 0x92c12b4105873e)) (q (w 0x436084829f04a6 0x4961ce839b1435 0x84e390858b0e1d 0x92e11380dd1449) (w 0xd260af892d0db5 0x122c24783850dc2 0x123a1b6c4770bc2 0xc3e0439b8dc2))) (q (q (w 0x16141e9c7af078b 0x147c0f980fe8a3f 0x1b6a370c59909b2 0x3b407783051116) (w 0x1ebc1e286e10b32 0x92c41943c58b0a 0x29c36d45998eb6 0x10ac34a802d060a)) (q (w 0x1a2c56e40a78b32 0x118405387eb11fe 0xf141b6841d100e 0x29e28f85990e42) (w 0x1eba1b6c5850f5d 0x1b6a1e2c585105e 0x57c248851f88aa 0x1ada2ccc47908e6))))) (q (q (q (q (w 0x57c2cc869587ae 0xd222ccc47908e6 0x123c24583af070a 0x1d6a1a4c5990ba2) (w 0xec44ab4599878a 0x124407f82ff082e 0x138c1ee807d091e 0x1f7a17fc6b709ae)) (q (w 0x1f041f3858309ba 0xbfc3cd85850f5e 0x1d6c57b87de85ff 0x2dc061873f0b06) (w 0x19da1d8c0a701f6 0x7cc20f8329005a 0x20320f9c3b10b3a 0x239417f43b192da))) (q (q (w 0x2a743ad41f383e6 0x201c0f980dd1066 0x37412941f38692 0xac411380ff05ff) (w 0xd2440388330eb6 0x16643e041f383e6 0x138e1a484d7900e 0xb6423a851f02bd)) (q (w 0xb6624884e3091e 0x11c428fc69502bd 0xb6427183ad0916 0x11fc113816e8b33) (w 0xac427182d90b32 0x7cc12d875b0e7e 0x1ada0b7c349100e 0x1e5435b41f3879a)))) (q (q (q (w 0x28cc33b82750e52 0x147a16cc0ef01da 0x2b7410782d90a7e 0x178440381f3090a) (w 0x7ce3ad80a702de 0x201c23683b10f81 0x7cc3e0816f0bc2 0xf143e041f39066)) (q (w 0x5bc2f084d68693 0x4440d9810a8763 0x111c03980850ef6 0x19dc16c80cb0d6e) (w 0x1ca41d880ef01da 0x20cc3ad8a3304ea 0x178440385eb02f2 0x29c0b78add041e))) (q (q (w 0xbf41ca410b83e6 0x20fc0ec80830112 0xcc32187eb0182 0x10740af84610902) (w 0x17ac0bc8677150a 0x7cc1f980a7041e 0x1784403829f046a 0x42c29f816f15ba)) (q (w 0x20e03586b68067 0xce041863d0065 0x5bc085859701fd 0x1e433f40338066) (w 0x201c019834882bf 0xce3ad816f0bc2 0xb406180830ced 0xac12d80ff01f6))))))))) (q (q (q (q (q (q (q (q (w 0xae1b6810b0066 0x191a016c4311541 0xac3e840338276 0x34406186768107) (w 0x5be5148a728217 0x19da0f9c4390f29 0x283212dc07300d6 0x3b433b42d9863e)) (q (w 0x2c540fa42fd81de 0x1f4435b83dd010a 0x1f0417e807901de 0x1b6c2c987af0006) (w 0xdb606686da8693 0x1f040808b130939 0x9642c987af0006 0x34417e80fe872b))) (q (q (w 0xe54061849d04b2 0x164c3d780030f82 0xec60778aa6872b 0x3e21e2cb610fd5) (w 0x4435b825b06da 0x1ebc00187c101de 0x20fc3f540118b26 0xf121b6c8d702c6)) (q (w 0x118420d8301063e 0xc3e0834906da 0x164c3d783950e42 0x10743e04349853e) (w 0xdb62c987af0006 0x384051825b0d6d 0x18419e833b073a 0x1fac07c89350fea)))) (q (q (q (w 0x11c0ac81630a4e 0x207c46b85c90b4a 0x42c1b684610b8e 0x1ebc1ca87210022) (w 0xd243cd829f0b26 0x21d41874011900e 0x15f4117816108ce 0x94c12b801d074a)) (q (w 0x37417e8561103e 0x1e043fa829f0022 0x201c00187c1046a 0x164c3d783950e42) (w 0x3b44a940118eb6 0x9d40f983fc8217 0xafc36d88750d6e 0x17fc4fc829d003a))) (q (q (w 0x5842be822f045a 0x1fd414e825704a6 0x1d6c00e87210f02 0xe5411a80dd05fa) (w 0x164c3d780030f82 0x1f0400887d112a6 0x462c987af0006 0x100c26e837f10c5)) (q (w 0x15e445a41f385aa 0x149212dc2d3087a 0x6fa0edc1db0726 0x1bf2169c5171082) (w 0xbf62f185a1122e 0xd2616583270461 0xdb6118832d1225 0x269a1c9c5e3106d))))) (q (q (q (q (w 0x10e4455439588ee 0x2dc402d801a873b 0x94a1e2c0ff1262 0xbcc203443191ba) (w 0x85e10e821685e7 0xf5c1e682cb06d9 0x1f45ca421d8ce6 0x1cba1b6c41b0642)) (q (w 0x14645c1447f90e6 0x1cfa240c68506ba 0x12763978b0f12c6 0x1cc2236c46d1011) (w 0x132c39f42fd85fa 0x135e23b874115a2 0x1272271c0cb1205 0xa6c2fe449d8062))) (q (q (w 0x8c01481888a33 0x1cbc23b86fc8047 0x178c17e872d0006 0x23a434e42fd8e62) (w 0x4a435d841b076a 0x1cc422a84470462 0x1ba41f641298d7e 0x207c12b846703d2)) (q (w 0x25a42dc82790502 0x8c41cb812901ba 0x1c9c21c8455088e 0x1c9414f854f0e62) (w 0x132c39f86bf0b3e 0xbf43a080310e5a 0x2b4434684888253 0x1d04265873f0e62)))) (q (q (q (w 0x1c9423f812905fa 0x1cc2094c2fd0e82 0x2d8439a447f8d1a 0x132e3928301064a) (w 0x37425a801d0219 0x111c11884cb0836 0x122439f86bf08aa 0x135c34e8aed0bd2)) (q (w 0x1d04392873708fe 0x1cb4001872f05fa 0x4a424e87050e62 0x95a086c2fd0e82) (w 0x58c5b08129940a 0x1bb417d42fd853e 0x1cbc001810d0e76 0xbee39886d30e62))) (q (q (w 0xc39686270d7d 0xbee17d87310e5e 0x1c9417d84610a09 0x141c19e42fb8e5e) (w 0x244c3498301003a 0x8b4339862f1526 0x2ae434e8b1b045e 0x42c14e825704a6)) (q (w 0x1c9c39b83b70e56 0xbec39884770e4a 0xefc086873b0e82 0x1cc41ee821c876f) (w 0x8761db869d05f6 0x204a1dbc3690a95 0x8c434988f5076a 0x1afc22a84470692)))))) (q (q (q (q (q (w 0x1cc423b810b0912 0x1a7410e874105f6 0x8740d2873e843b 0x6963a0873105f6) (w 0xbec0d280dd12a5 0x10620d2c7310e82 0x694587873b09d2 0x87639f810d0326)) (q (w 0x8c62a883f91155 0x69439283670831 0x1c9410e8ac9043a 0x11b4397421d834a) (w 0x3744c142fb834a 0x18400f80f9017a 0xcea1a4c0b70e4a 0xc041a4833d0462))) (q (q (w 0x43439d81a5043a 0x15441ce84888463 0x187431f4349877e 0x22ac2ae83f5038e) (w 0x71e296852f037e 0x1874129804110c5 0xb5c0e384c7045a 0x4c41a4833d0672)) (q (w 0x14bc3988231071a 0x183c40484610e4a 0x43439d852d0cb2 0x69409587270e6e) (w 0x1cac233821d0602 0xbec018831f0e5a 0x694255821d1012 0x4ae0d28725053e)))) (q (q (q (w 0x1c94095829f12d1 0x184453a412b834a 0x694274821d064a 0x2c3c0c9810d0e76) (w 0x4c6398812b0e7e 0x1cb409882870671 0x64c587872b0062 0x874180812b0e7e)) (q (w 0x12cc2b98a908063 0xc040188735102e 0x1c9408681a5043a 0x4361da82de8063) (w 0x4ae15281231011 0x8b40f48b0b10a9 0x4ac12982570afa 0x11bc2cf81c912d2))) (q (q (w 0x4ae152880908ce 0x12ca098c15b0d49 0xde445f4193873e 0x11cc23c89fa834b) (w 0x58c3aa85c4838f 0x161c018421d853e 0xb2c43680148463 0x8b4154826c850f)) (q (w 0x1ec12f42a98b4e 0x19d216bc0f901f6 0x14dc44942df8b16 0xd260ba84f685f7) (w 0x10aa1bcc44d05e5 0x8bc2d5439d81de 0xfe623d83b687eb 0x14cc0b381e103dd))))) (q (q (q (q (w 0xe9a0b3c2af03ce 0x6a0f3c47b10e2 0x7be575831f0df2 0x57c07c80710035) (w 0x11fe23d841c88db 0x6a0f5c44d03d5 0x7560ea8b130762 0x1ec224ec38f0a49)) (q (w 0x12d63e184b38006 0x132e36580030d91 0x1e9226bc471106d 0x1eda274c7b70006) (w 0x2d743d944f7909a 0xb7e16f87b48a0b 0x1d72283c57711bd 0x29c2f08031155a))) (q (q (w 0x5e42ce85810b0e 0x9742c1874f09b2 0x1d6a28fc7570e9a 0x115c2df45258b16) (w 0x165e1eb892a8aa3 0x1c1c2c3812f0061 0x1d5c3a785810eb6 0x18ca28fc5830a3e)) (q (w 0x141c12045998502 0x16ae09786ce8a0f 0x241a307c5810055 0x10e42084611827e) (w 0x4bc3e0461d8c22 0x190e28588968c7b 0x442339c5810fa1 0xb5437546758866)))) (q (q (q (w 0x19fe2c287a08cef 0x1a3622a8447001d 0x572016c3db0059 0x1b04248844708aa) (w 0x16142c183db07e2 0x5763a6851f0bd6 0x9fc0ae86770e8d 0x1c1c2c080310056)) (q (w 0x1d3c3a4846b0b0e 0x147c2c1874d0b0a 0x22c4181823882bb 0xc0e26c88fe8473) (w 0x21521f8c0030f85 0x160c3f0451f93e2 0x19dc43f815c8cef 0x19dc2c088068cef))) (q (q (w 0x16045c480a68cef 0x1a4e3e9815d0cee 0x68c5b880370609 0x97403d835b00da) (w 0x1c8c1f886b909b2 0x8c434982050cee 0x1b42c287b080db 0xfc6285849880db)) (q (w 0xbce007852105e5 0x2b0a24cc5850f55 0x264c24c467783be 0x9fc2c285830f46) (w 0x12642f587a08933 0x136412e859d0b0a 0x3ac01285fe8933 0x8fc12082a70566))))))) (q (q (q (q (q (q (w 0x42444d82551612 0x17843d040eb844e 0x161424c806d0606 0x16145aa43038462) (w 0x97449d43038606 0x248440044998f7a 0x97447f893b0bc2 0x126624c84d902ba)) (q (w 0x1ecc570892100d9 0x12660ae84990f9a 0xc0e3d980030605 0x1b2349c5e111fd) (w 0x136447f85e11326 0xc424c830304fe 0x17d44b1806c8933 0xc0c26c84990d26))) (q (q (w 0x160404143038b0e 0x2462181c3030933 0x2a7411f824301ca 0x1082121c2270212) (w 0x67a210ca9d01ba 0x3b400d80770cf6 0x172c20c841d0976 0x9742ce806d147a)) (q (w 0xba25dc4d916b2 0xbe48d81f7097a 0xbc26081591159 0x13642c1803103fa) (w 0x1072017c15d0b82 0x1b34230888b0d22 0x1604041859f0b8e 0x57425d829f04ba)))) (q (q (q (w 0xe8c25d802f0bd6 0x13642c3825d0b3a 0x3bc00d402f8606 0x94c1fa825683fb) (w 0xa740ae43038212 0xfd613f82308747 0xe8c2c382fb0061 0xfd40ae802f0e26)) (q (w 0x2d2c0b0840e87eb 0x9dc13e88a70f0e 0x103e1078109044e 0x2aea1fac3f50931) (w 0x3c00a8019060a 0xbea182c453089e 0x1604041844f84fe 0x122a25dc15d0746))) (q (q (w 0x1b4414843906ce 0x12ec38e85eb15c2 0x1604041815d04fe 0x1072036c02f07ea) (w 0x1b411841fd83fa 0x82402386d480db 0x226c129823f0482 0x89c08482bf1572)) (q (w 0x1c5454785a304fe 0x161c01885830e32 0x161c01884f102ba 0xe8c2c0808300da) (w 0x164c018402f805e 0x7f4076841c80db 0x2774090864282bb 0xa7c22741fd8a16))))) (q (q (q (q (w 0x14602889508747 0x1c3a1fac1df057d 0xb32227c70d05aa 0x284a166c68d0a6a) (w 0x80c04e44bb91a6 0x15ba0fbc1f70a9a 0x14d42238203802a 0x6410144bd88aa)) (q (w 0x5f44978a830407 0x16602c841a89b3 0x14d614f857d04a5 0xe3449b82751281) (w 0x17422a6c2d5066a 0x8da2b7c54708fa 0x161e12983030a26 0x3da2e5c52d098d))) (q (q (w 0x12ac0ac8b8d03ba 0x17d61e7820281ef 0x122c1d684730405 0x23dc25e417d82fa) (w 0x1e22188c5e10622 0x1a4c27780030b0a 0x10640468b24875b 0xeb43c58477011b)) (q (w 0x1a4c27785e1005e 0x190e522879c875b 0x1b5c3688a450db9 0xac23083ad005e) (w 0xf1424186a08cf7 0x13bc4bb825d0cbe 0x1e4232fc67b0f2e 0x11841d6802f0c86)))) (q (q (q (w 0x2041e286a08c87 0x13bc12e883b0906 0x197c33d802b0c86 0x185630a89dc8907) (w 0x120e23585810905 0x1e2c20c83011319 0x1e5c001802f0f22 0xeb43ce848308d6)) (q (w 0x190e2c286610f12 0x2041a682cf0941 0x124c285898d0602 0x197c2c1874e8cbf) (w 0x190c54c802b09de 0x160c55e465f8056 0x20427783c511f2 0x22f432f86d104ba))) (q (q (w 0x190c277802f0b0a 0x7c401b8b2a8cbf 0x23e4277802f0762 0xde12e808116e2) (w 0x97426f89630055 0x120c32180370f7a 0xae003865f08d6 0x1ae201cc039065d)) (q (w 0x19e402d86a107ba 0x2045b8882d09de 0x2401c405b84ba 0x20447c803700b6) (w 0xeb401780070056 0xae32184ef0906 0xde28584f50c29 0x146201cc1630945)))))) (q (q (q (q (q (w 0x165c133405b852a 0x99a0f8ca83125e 0x124424583cf08e2 0x11cc1db432f9486) (w 0x33c43c43ad805e 0x124423c85528907 0x11cc24544a3891e 0x128c1e5855304ce)) (q (w 0x2c8c25d43cb8b42 0x84e00182128947 0x1c52216c4d30859 0x13d628584df8b1e) (w 0x1074230858b14a9 0xc4113825301ba 0x106228cc5930562 0x1af22c9c4751212))) (q (q (w 0x1c8a2c9c59308a2 0x106423084771016 0x162c3908593065a 0xac45978b248c87) (w 0x190c2c987330e46 0x164e2c2871e8563 0x2dc06686290061 0x9fc06d80308cbf)) (q (w 0x2bc413340db8d7a 0x11d41b9467b9252 0x151442285d286e7 0x33606680308d27) (w 0x19f61b4847b0cf9 0xf2a1bcc0d306f1 0x156a1e5c7230bc6 0xc234ac52f1336)))) (q (q (q (w 0x534018428b8516 0x35606a8030829b 0xc2124c2490061 0x34401840c38186) (w 0x16362c6803081a3 0xc22c8c5910061 0x9640184247848e 0x53e0a7803084b3)) (q (w 0xc20a8c1510061 0x8d412f415582aa 0xa4611a829084bf 0xc2146c28d0061) (w 0x1d7c018469d8f96 0x1a9611a8acc8d43 0xc235dcb130061 0xe4401846bf9496))) (q (q (w 0x12de25b80308723 0x5b21bac3750061 0x8d4089416d846a 0x31e06380308227) (w 0xc20ecc23503b1 0x75401840118022 0x8d611a82d683ab 0x2bea018c54d0061)) (q (w 0x1e9216bc2dd10d2 0x199216ec7ad005e 0x15cc408841304d2 0x1724297852d0b8e) (w 0x104e2ff82b284d3 0x91605d862d0489 0x80a2a6c0cb062d 0x29ba316c44908b2))))) (q (q (q (q (w 0x156451c82631336 0x286c4b481bf16a2 0x17d2131c59f172e 0xb6c1f845f58792) (w 0x142c5c1863f10aa 0x17d459183b685b7 0xede23b848f14c6 0xa3c49786250921)) (q (w 0x9e42cc43f19486 0xc7c36181ee8b33 0x26c440e85fe83df 0x144c59e88c08c4b) (w 0x11dc24445138a16 0x1b4e00383608ccb 0x1b561908a17083d 0x1b5417680c50da5))) (q (q (w 0x7ae1e782e503d6 0xc84418894b0029 0x7ac143801a879f 0x2cc21b428785da) (w 0xa1c00c8471083a 0x1dd200cc1eb162a 0x167c5bb41eb8e52 0x114458a80e6850f)) (q (w 0x6600c8443089a 0xbb622284530c8d 0x174221bc5810f59 0x11dc1cd46d388f6) (w 0x19d633a81188737 0x46e08d811d04a5 0x4760b080e504a9 0x19ae494866b0921)))) (q (q (q (w 0x3e20a0c0650281 0xd8236ac07101de 0x1ef21b0c0cb0182 0x179e2f385eb0c7a) (w 0x1f021adc35b0d51 0x9d413f86cb0aa2 0x6ec28489010aa3 0x1edc38885e70e96)) (q (w 0x141a0ddc7b5005e 0x9fc285835b016e 0xd6e23587bd04ba 0x6ec1ad83770f81) (w 0x1efc11887bf0f6a 0xd6e21c89668377 0x1ecc3df85830375 0x16e02d84ae8377))) (q (q (w 0x74e2e981d30ad1 0x7b60f481ed1135 0x16f42d1850b0ccd 0x4021bbc5b91596) (w 0x97c080446b819a 0x1ca422887d0895f 0x97c07f456984fe 0x11761c2845c8b47)) (q (w 0x84a2deca350951 0x168c2c645d392c6 0x190c390804f01de 0xac600c85950562) (w 0x34c27d84af00d9 0xac4291815d0aa6 0x146439142b18b2a 0xac638382b108ee)))))))) (q (q (q (q (q (q (q (w 0x1af4313847908b5 0xf3415887110426 0x174c388445b8d36 0x141a1e5c3cb0562) (w 0x2dc06d80d509ea 0x1b44a384de81b7 0x154c06d8407059e 0x84c1e5845b0e3a)) (q (w 0x164c38982b10e22 0x84e2f0872281b7 0x1c1a158c5f5090d 0x12c0b543cb9532) (w 0x116e13b89bc82d7 0x12be2f48b1d0cf5 0xc39087110e26 0x1c7406d870f11e6))) (q (q (w 0x14c13344df8d16 0x49c23b89270cfa 0x18fc44844f58d36 0x11dc27a44fb90aa) (w 0x137c39187130956 0x36c001870e89bf 0x1c3c26f80d689eb 0xa8c4c244df81b6)) (q (w 0x14662c487208a0f 0x197c4118155062d 0xce4167829d0d7a 0x28dc23f830101ba) (w 0x5742448073113a 0x1bd4405872308ee 0x55606d870d0e26 0x55439183bf0cc9)))) (q (q (q (w 0x1bd438987071016 0x224a0aac69b01b6 0x55428c4553838a 0x146606d86f482ab) (w 0x2c8c2fa80511421 0x1464389831f099a 0x14626f871702aa 0xcb20aac31f15a5)) (q (w 0x65a196c9130596 0x65e29486951636 0x27cc32e83a51151 0x119c237835c899b) (w 0x15cc32780e289bf 0x164e4f685c5035a 0x107406e88230b21 0x1442308707053a))) (q (q (w 0x14606d870f01ae 0x35e01783690659 0x1c2438c812b0e0d 0x115c39080db0e1e) (w 0x1062095c6bd00a2 0x195c34d88f5021a 0x121423a83270216 0x115422382670736)) (q (w 0x1c44095872300a2 0xef2086c6bd09ea 0x151c264834903f6 0x12140868325163e) (w 0x1c8c1cd85e10bc6 0x1c4423a812b064e 0x1154223826709ea 0x208a086c0510d7a))))) (q (q (q (q (w 0x1c4a023c89b008e 0x111c133410d821a 0x4ae389805108aa 0x3b432b82ef0d85) (w 0x4ac32383c91062 0x1d0c35e8455088e 0x43438984f50e22 0x2442028c6df00a2)) (q (w 0x115422382670c8e 0x11c4185410d8dbe 0x3b432b800b04ce 0x29740868a7d0662) (w 0xa9416982868017 0x273c38e85e90e42 0x11c41338371131a 0xc041a2848908c2))) (q (q (w 0x124c1978a7d0e12 0x107c38b80510e2a 0x195c575810b0e46 0x2974005815f01f2) (w 0x23cc390400b821a 0x20fc279412b8bd2 0x1c8c2cd84610256 0xec44248a0f0836)) (q (w 0x2419080ef00e2 0x36c086832f0016 0x38a005c71300a2 0x1c632786870a72) (w 0x10e422b83b90e41 0xb6a071c0510e2a 0x22cc4c4837d16a2 0x1572086c50b0b3e)))) (q (q (q (w 0x143c106871b05c6 0x13740d8858c8257 0x141c52f80450c5e 0x2b4454833f0672) (w 0x1c84227852d0782 0x14438a870d021a 0x1c6438480db0e1e 0x27fc21185c283f7)) (q (w 0x156c104836b0b4a 0x1c5a104c8a90aae 0x8242938529097e 0x1c3c38483390602) (w 0x826028871501b6 0x141c42a82a510cd 0x38c2448461139e 0x8241df83c30e26))) (q (q (w 0x113c384871903f6 0x36c2a7859509f2 0x14438a800b0e1a 0x211c42d837481c7) (w 0x169421181370286 0x143c095871b094e 0x1c64086872101c6 0x36c387844f0e12)) (q (w 0x14438a800b0e1a 0x1f6410085be81c7 0x43622b85dd0456 0x1c4a095c0bb05ad) (w 0x14242858721021a 0x1c8c02887150dbe 0x28bc02c410d81c6 0x13e423b8489077e)))))) (q (q (q (q (q (w 0x38c391854f0b2a 0x1c6c21c8b170e2e 0x36c387844f021a 0x14438a800b0e1a) (w 0x38e2c6872080b3 0x84a02cc0590e25 0x1c8434d81f10796 0x1c7c01787170b02)) (q (w 0x2a202cc71300b2 0x25c20640a9839e 0x4362578720812f 0x1c7402887150a2a) (w 0x13720a1c71300b2 0x157c2bc8653025a 0xcfc58b84a1008a 0x1c240a189e90672))) (q (q (w 0x113c38684090e1e 0x14438a80db0016 0x26e4071414386a6 0x14438a80db0e1e) (w 0xfa44d040e38286 0x50e4bd83ff04fe 0xfa41fb88c91341 0x15fc21389a0839f)) (q (w 0x8ec0e783fb13b6 0x50e0e68143047a 0x139401083c7067d 0xd7431d86210cc6) (w 0x50c2c687210aca 0x124c4e38a01044a 0x1c3438787090e32 0x14438a80db089e)))) (q (q (q (w 0x73e071800b00b2 0x840f8c319148d 0x188432784e50002 0xea41f4835d0c76) (w 0xe6452340018af2 0x216c08041fb867e 0x10402180cd04aa 0x840a386170be6)) (q (w 0x73400081fb00c2 0x15e41f583a90942 0x1c3c38487190afa 0x36c227870d0812) (w 0x73c07180510e2a 0x2e6405e40018016 0x1284272861f0c26 0x1c84012844f07f6))) (q (q (w 0x14438a84dd0b1a 0x2c38680db0e1e 0xa6c1b780bc839b 0x9242fe861310b6) (w 0x51c13a86170c3e 0x126c47e89dd1312 0x1c640e6857b0ae6 0x16343908025089e)) (q (w 0x426e80b7026e 0x36c38780510e2a 0x16fa05ec00b0e1a 0x157a0a3c5e9051a) (w 0x18ec3288663078e 0x25320e6c5650cda 0x14f42eb84c9113e 0x41439184770bc6))))) (q (q (q (q (w 0x203c39142018602 0x80419c81250d36 0x14240a38721039a 0xfec21c80bd094e) (w 0x1c3c38487190002 0x36c227870d0812 0x16438e80510e2a 0x73c38b80e30e26)) (q (w 0x8ec4ef40018016 0x25ec465849b0b5e 0x1c3c13f89dd0d8a 0x14438a80db089e) (w 0x1c7408680010016 0x1af428c871300b2 0x17741a082b08003 0x1114182400b88ee))) (q (q (w 0x166229885e80a3 0x18c205ec4710ec9 0x1b2a06dc1090c4a 0xb3c16a879f0266) (w 0x4362c5879e81c7 0x1a3a092c7b903e6 0xa5430382bf1056 0x2e4342862f0bee)) (q (w 0x162c3cf812d0362 0x8940a28125047a 0xf8c07189c71402 0x16b408484931452) (w 0x163411382a702f2 0x291a092c7b905be 0xfd20a3c0430096 0x4240a38b350536)))) (q (q (q (w 0xc640338a46839f 0x194c3388607107a 0x73c09685f7012e 0x4ac05c88eb028e) (w 0x4b607185ad0212 0x29a20e7c0471669 0x1fc41186230536 0x161138005014a)) (q (w 0x1fe0bc812d0219 0x43622b80cf1329 0x19a43de83430969 0x11042f485dd015a) (w 0x14241bf85510ff6 0x100c2bc83e90942 0x9dc086879f09ba 0x1fc12086cb04ea))) (q (q (w 0xcc42d6810901c6 0xb7c2c68227054e 0x251203fc1250f72 0x4240b7824f07de) (w 0x2b434180be815b 0x1da403f40ad8c82 0x163203fc58d044e 0x219406d40e392d6)) (q (w 0x2e420782771392 0x25c09586a30262 0x2cec5af82a71202 0xb543dc8001044e) (w 0x16b4071879f0b1a 0x1fe2c5807f05be 0x1fa04bc29d1045 0x9dc4d8410d8b12))))))) (q (q (q (w 0x4241138336824b 0xda41b183e4825b 0x5be294890e8263 0xda019c0330835) (w 0x11443a41f384fe 0x11619f8339003e 0x1312100c29f03c5 0x1aa2104c4c10c32)) (q (w 0x6ea106c6a70006 0x1fc3a542138b2a 0x1b2a11dc5890f16 0x211dc23b06aa) (w 0x54400041a38346 0x3b4077877e82a3 0x1be03780008493 0x93e01780ed14a1))) (q (q (w 0x2133c58f0e9d 0x2015c02b12ea 0x2bac00d419f833e 0xb4e2c787c48563) (w 0x276a0efc1df1669 0x19dc44d42d787ee 0xc160ac894285b7 0x2a44185c3a507d9)) (q (w 0x2ad218cc57711aa 0x208c023832d804a 0x21c0578674865f 0x462043c1b30516) (w 0x17a402c40af818e 0x31e2c58b5280b3 0xa2e23d847d0405 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1376296),(1,712789),(2,262474117966281354402810994707),(3,163),(5,9408979012007419896009),(6,50583239294995),(7,119860593524869),(8,16912449588),(9,1139537164662710374),(10,119860593524871),(11,69826370822199),(12,123709488275657),(13,9798992004),(17,37936372719621),(21,616562146253667680506291388469),(22,77380144830938617283666056),(23,2040039),(24,55615199897253658359308340),(25,557140121105158536192842768534),(27,4612194980716322717749),(28,508963386433019940),(29,1013427027972497541),(30,5111761501465224958596606862622853),(34,2951807851953211482130),(35,34088551882759),(39,122060220211335),(40,139103322218702),(41,1013430876867518609),(42,13825794191),(44,1139543211977056444),(45,262473513798528459466831339524),(52,563012081533165641),(54,1744948),(55,9195020328),(56,7951016559375078141905445860212782),(58,7674750854955835465861),(63,9335079445721493610551),(65,16913473660),(67,6383280597668063223860),(69,4612194980716792684617),(70,9445881510103007027400),(71,1035950524204638342),(75,3691421718),(83,1135044010395533352),(84,55529901105197),(85,2150170652589545835751205056823317),(86,144296839149701270809555315855828476665860),(87,8117414155483207483444),(94,74961702855361106359713912),(95,378313914779222020),(97,10000425012),(99,16980295734),(100,959379434061930643),(102,10537312308),(104,10000310324),(106,14295408692),(107,1121520016971981000),(109,17613751703668870946134825588492484612),(112,262470492295739760873408970758),(113,16979255351),(115,119860593524892),(117,32040260853936719080628262),(123,42207857218949952971067790488995422214),(130,69827377619015),(132,67),(133,140202833797267),(134,1139534415144755255),(135,563012083211083817),(137,76170443977819527712964661),(141,3691397147),(142,30239925542919),(144,64380760693730304969900069),(146,17613609734229285804612571495567343620),(147,1013431976714674321),(148,8191322681683749560358),(149,55531041890309),(150,247606748421137097696426999814),(151,563012082606710825),(152,1080984321119551632),(153,123709353918621),(154,14610325736477352624168),(157,1013431975708008605),(160,454903697760395269),(161,152464613160789033019430487050509244342309),(163,454910296507867143),(164,88255274563521079140515880),(165,10773348927599370608649),(166,95119098552372),(167,92919806599220),(168,125905154768936),(170,127008023060575),(171,4575269962973801201733),(174,14899929220),(175,110511455912069),(178,1148557008301686999),(179,572013781216280623),(181,262464748901864310168371920935),(182,1117003218574016565),(183,572019281995743270),(186,95668787273862),(187,126455716831366),(190,1153061707440685201),(194,1148550411634647238),(197,1035946125218201748),(199,114903864606728),(200,2271892346101024563818734297825288),(201,495452590437032015),(203,572019281995890735),(204,83017289097269),(207,8560118003803140194344),(209,8560118009300698333224),(210,68727664648261),(212,549472143847866391),(213,382836208453361669),(214,1769972931565568044),(216,14647097636781151133702),(218,311994441502579288907440308268),(219,1153045214363574485),(221,14362280022),(222,2292174754193703449684779915591684),(223,69827377856572),(224,102266259734690),(227,9408852910117939150934),(228,68727664525357),(229,860284847150874779),(230,1393949039022884506990164118723598941021569090),(231,16948995738812707946740435164724346884),(232,6328005190341826777913994694036177930126347031006283447975940),(233,633902378027517763355500060834),(234,118210990374964),(235,9445818464106941382829),(236,76171182140351087094431797),(237,138554371768461),(239,252559717098202302111119622148),(240,56628540219439),(241,4686036000755170132021),(243,5172559208745083154613084496306308),(245,1134992871695753236),(246,61026586763311),(247,1040449725382860996),(248,6612318101087008943881802223779846),(249,563012082606972981),(250,7674773355910401163398),(251,76775645059159007155069068),(253,3726625152293264719880),(254,7858979576872180686908),(255,860283745827127432),(256,4686036000755170074677),(257,14631420108),(260,77077581330131986209357958),(262,14363033744),(265,16711860310),(267,1085469776657268881),(270,572017632728244265),(272,22542538678277),(274,463924642991120452),(277,1148557009174143191),(280,2039860),(281,8322318390),(282,1116975180893265973),(283,68726725247027),(284,778601282009859692592784109332532559220653321422138359852),(285,1139543211977130070),(289,314468809648900597147781857298),(290,46733271146501),(291,12416491572),(292,1117010915222388856),(293,10133889077),(294,4058770141607484596265),(295,136903627702419),(300,12416524340),(301,563005484463398985),(303,136351858360373),(305,38388006967750141965844546),(306,33539064520726),(307,14295007286),(308,172882219891462711664189336323312667017269),(309,139101643505736),(312,11953940565911451246596),(322,70126220825214540153864254),(323,314474552710721136029979852844),(324,1085495069048692902),(325,140202699579596),(326,139100905775156),(327,9150598491985956544632),(328,1135011022429847605),(339,55528894382125),(340,571990141984759834),(342,9150598490336890331256),(344,1040449724912550020),(345,1819512527802261548),(347,123155839623302),(352,1148541614803345562),(353,77380587498685011130130452),(354,314474553042897657137050665020),(356,16912310325),(357,123709756727431),(358,68010231742054406217244806),(361,15034130532),(363,309517956776590751757066608661),(364,8560329699926614810769),(365,17614340000019892293831591029203410984),(366,116556286443604),(367,139103523487844),(368,11878760503),(369,307043285808307049324398321730),(373,77379554481079015668506758),(374,76472860120872193237770402),(377,8043739796118229385349),(378,123708816728197),(379,1026937276964864197),(380,116561655931021),(381,279256165937225769),(382,8191322712472826601513),(383,83017289097266),(385,32038821863774984626946052),(386,11207893047),(389,33854018585813373099032620),(391,307041169597790880169370075156),(392,1148554809278275741),(393,69827176136751),(394,463926289976598566),(395,59243416400319521383055493),(396,2576143349062458126700080636739628),(397,9408961005855583166665),(403,122060220784775),(405,77077913371533560258347208),(406,378322711207911430),(407,3099332257800228478997),(410,4612194980716322824252),(411,2028404387190916764624879892971526),(416,140204712927451),(419,563012079385419817),(424,8892375595753301155976),(426,1139543211977023645),(427,1819512527668027438),(428,887277852243435580),(429,140752588628061),(430,15053020595190753755202),(432,923326994590113926),(434,324269069379354628),(435,122604070346807),(438,67103315993876210384027793),(441,9187564039927376830671),(443,170159960956072910758540519196124294455300),(444,123709353992325),(445,139646433157173),(448,15033098293),(449,1026935627428962436),(453,1067478469435760772),(454,4612194980716322824212),(456,55615199843205515028537396),(457,9408924968812025708745),(458,1148544913673740489),(461,1153061707440644303),(462,15503908999),(465,572025875844210729),(467,7933005284632488460420),(468,454917444139032612),(470,9445881520549575532763),(472,118210990375047),(475,1153061707440644297),(477,16040190086),(482,905332938857750664),(487,8302003219252859027591),(489,138552828133500),(497,463924641380319239),(504,77380403053824954267312248),(508,9445881515601102069975),(514,16107003945),(518,454914145604149284),(520,4612140932571314167849),(521,262463237929061735117369688068),(522,121504424476780),(528,8191322751507100000309),(532,463926290647785513),(533,127008022642823),(534,9408924972110761762992),(535,1121528813937500344),(536,391851654649405462),(537,121508518387858),(538,1085494519158989007),(539,139102448975956),(543,32039965719555534293139522),(557,3959857172),(558,9298167940976811319452),(565,101165606961204),(566,905309846831792274),(575,140202431144086),(576,67793163363561775000773786327532978220),(577,117111747322013),(586,1148550411634614491),(588,2039932),(590,1135037413527888044),(591,463901001746030614),(593,70126220946838673094656133),(601,139652204838999),(602,139652339761278),(603,6789185535631103860788),(605,8560302679977648242821),(606,123709890871453),(611,309519165997544756919495245870),(613,14363033756),(614,172882053798822848574626307808197697978412),(616,563012082741321796),(619,77380144799410672321093833),(620,9445746396616157536401),(622,454910297112125460),(623,15053115179580162408514),(625,86321730297989),(626,88255311515560969450618884),(628,126458200227942),(632,563012079989465129),(635,139103657705574),(637,20771337580030681127386425495774412844),(640,7181492262),(641,1040491),(642,16980377814),(646,34088820334630),(648,563012082741321764),(649,2535581007852476854415173825634308),(653,13429788193594314162220),(655,20771337592412197324946041076980236332),(656,995412629462950021),(657,127008694264015),(658,14295203894),(666,69824558850070),(667,2287666511357753499685),(669,9150413809213103980664),(671,123709756727446),(672,138546988941399),(673,1148557009375387855),(677,9445881515601102094542),(678,7231862353554427674757),(681,270246217769164845),(682,1144046262788145295),(688,69826370789398),(692,1135028616426922037),(695,1153061707843297487),(696,9335137996365679403184),(707,2535581006945265998886185518415876),(710,2072628),(712,1876020),(713,21103725760616362507641567295012454444),(715,1153045213423575185),(716,1842040974185308206),(720,1153054010859233485),(725,8412417927880485806121),(728,62129655373872),(731,572025875844210733),(733,1148557008704381135),(734,70126147029229946415054908),(741,2576175538829833561149505236582446),(761,1751936540138848260),(762,123709689569481),(764,1787965337157812228),(765,8855464086055177527368),(767,1823994134176776196),(768,1842008532686258180),(769,3394583749619435749396),(772,9408956494009484279928),(773,1153061708514517087),(774,571987392802971689),(775,16711950460),(776,8117526714682196795433),(778,37782916814587378608283698),(781,3252517),(782,7858875980883054469161),(788,68723168157716),(789,141304223629366),(790,121510330744989),(791,1783483730447679532),(792,1819512527466643500),(793,1842030525603495980),(794,2271773491464582780508344156209156),(795,16979525732),(796,3350833),(799,2535563671855448907461402672087084),(800,56630687752199),(802,563005484866117705),(803,8043748802220925706402),(804,1148550411634647206),(805,16980377700),(810,14942340130748496445506),(812,14610298737421724516418),(813,224307217989731),(814,277331515939669825596911108140),(816,136902620250184),(821,633901773822875877823273894008),(822,119688268305299409180672066),(823,14942173484365392265222),(825,16711942268),(828,1143994578694602878),(830,1148544363515273416),(831,16711942228),(833,47832917008403),(836,80273342496822),(837,69826572509278),(838,1013431426018943109),(840,123159731953796),(841,9445881516151260446895),(844,999920078253678749),(846,851275997957562420),(848,118207835955252),(850,138551150108725),(856,414377899861377029),(861,118209849221172),(863,101164801630260),(873,1153061708313092311),(874,118210990080135),(881,572013781216305193),(882,123709085524022),(883,9150634525732254580777),(887,572019281995808830),(893,463909248687333417),(895,77078356133924276428005582),(896,136353804877944),(897,172884213875450591050445076779104014360620),(901,1085494518890438791),(916,138548934582325),(921,140202833797255),(924,454910297179234340),(926,563009333827764277),(929,1031448024156020871),(930,2150098844208105591415719610859524),(944,2150098844208105591415721020260358),(946,1117012568181407864),(948,5838921778),(950,1148541615004549255),(952,69824827285557),(954,32989040254996),(955,8486502191234996043910),(956,463918596079820855),(958,262463237855265752722788368388),(959,1116972980930379896),(961,140754602934458),(970,990895282651799685),(980,262463237744567271133242507268),(989,1139514621251829917),(1004,1148557008301646014),(1010,1148550411701772486),(1016,441403896880578610),(1017,454917444138770437),(1021,37480611536681379444654146),(1028,69827377741886),(1029,69827377741879),(1033,140202162643142),(1034,463909248217432086),(1036,572024230469492798),(1037,8117549263472565567628),(1038,328789163828887559),(1039,69825297047574),(1040,51682885394454),(1041,34088551882774),(1042,69826572156969),(1043,1148550411231879313),(1044,69827377725500),(1048,1013428127551529110),(1054,191323345494095),(1057,118210990096519),(1059,69827176415287),(1061,9999908916),(1063,30240126828564),(1068,963872030854643752),(1070,1044947826982305928),(1072,9445872508949925167261),(1078,123709488226439),(1081,8523538487),(1082,234198726703366148),(1083,1040445326731427912),(1084,959379434061930644),(1085,110510986133649),(1086,68723168157732),(1090,69822679760934),(1091,69827377725493),(1095,234199826416320516),(1097,32989040255012),(1100,495452588020785190),(1101,34088551882790),(1104,1148550411231936713),(1108,8523726907),(1109,69827377856604),(1110,69822679785510),(1111,1080989263283986486),(1114,454914145604223049),(1117,633901768398830479986183807017),(1121,67623992074260),(1125,563000536661000252),(1127,1564845),(1128,508962286787174438),(1131,572008833883758630),(1132,3691298838),(1133,30240126844950),(1135,68727664902197),(1136,68725584339004),(1139,936828446616682629),(1141,3691421734),(1143,2080831),(1146,936835043887792261),(1149,83018967040070),(1150,68727664844845),(1152,454896551404675113),(1153,82473305383045),(1154,936857034120347781),(1157,15033753653),(1158,9445818464106941358256),(1162,454910296507842580),(1166,314470321470415540720478142508),(1170,30225580726324976785965062),(1171,1013431976714641553),(1172,1153054010859249871),(1176,110513267908741),(1177,563017031214735420),(1182,83021651173429),(1185,5838921766),(1188,1153060607928934588),(1189,1013430327111630998),(1193,140202833797270),(1194,14362534021),(1196,140202632265839),(1197,131951059410985),(1198,8892344050210917417096),(1199,56631627399206),(1200,463926292795432998),(1201,8523849815),(1202,8892371098750475092104),(1204,69827377872958),(1205,5838921781),(1208,9445818456959444811983),(1209,13422362687),(1212,563012082607030325),(1215,495452590638030889),(1216,16107003952),(1219,463926291654434857),(1220,8389492795),(1221,140202162643145),(1223,563012082607079492),(1226,8117526769116613157012),(1228,8389361723),(1230,9933226007),(1233,37480722203630075017445425),(1234,141304224686206),(1235,127008492937417),(1238,1153061708514517214),(1240,2150098843603716459575852614696964),(1241,77380587521267341367869501),(1243,26391030702085),(1244,68726255427661),(1247,59380540940324),(1248,463924644064911433),(1249,62129655382057),(1251,59380540940356),(1252,55531578957860),(1253,123159597719686),(1254,594279229125681128751108784272),(1255,8523595835),(1256,8892344073304957108278),(1257,1148550411634532553),(1258,563005483322286121),(1259,68726255132717),(1260,4501496501875354517541),(1262,563009333827764284),(1265,77078319276465475716628670),(1266,118207567093831),(1267,17047724119),(1268,55531042119757),(1269,12819316903),(1271,1013431426018992285),(1272,68725181653069),(1273,2271899778577775274351287710793772),(1275,62126568210473),(1276,1819512527466668073),(1280,56631627382820),(1281,463926292258414633),(1283,8560329699926614810760),(1284,56630687899703),(1285,29140078370836),(1286,1044949476249747601),(1292,564564738657337360201624387716),(1294,77078319244940828349309135),(1295,8117490733720443977873),(1300,56628540227631),(1305,69823015346224),(1307,140202431144134),(1309,217710416355372),(1312,1842030525804879918),(1315,454910296508121096),(1318,101165607035013),(1319,1153061707440586959),(1321,572019281996005438),(1323,495452587550908438),(1324,12349243527),(1325,378322711073669126),(1328,454914145604149268),(1331,990909029500035205),(1334,14899929111),(1336,1148545463832142025),(1341,68726725247029),(1342,1013430876867518665),(1343,8892253978219175354504),(1344,990895282651840645),(1345,1153045214095073425),(1346,14430101654),(1347,97315302375479),(1348,140203236450511),(1349,1153061707239088283),(1352,69827176546359),(1354,122608030015634),(1355,10067542025),(1356,572025879736934455),(1357,69822679760918),(1358,69822679785494),(1359,81917643235378),(1361,8781695141207252517064),(1362,4612194981816908292169),(1364,69823015288879),(1365,62126568210477),(1366,572025879736918069),(1368,9445872506202152755387),(1369,123709823778911),(1371,572025875844210736),(1372,68727060545581),(1373,981902380739707084),(1374,70126110207819738898407560),(1375,8301958157414907936913),(1376,17614360195764021198591594200123359236),(1378,140202833797318),(1379,423386197889835030),(1383,309517049787010546424902369284),(1386,8892344050210917433480),(1387,1153061708514517182),(1396,1153061707440685271),(1397,127008023060627),(1398,1153054010859307153),(1399,1153054010859290829),(1401,8117526769114532708413),(1402,8301940153461960220805),(1403,454893802491289620),(1405,454892702778163205),(1407,1148557009174143198),(1411,1144032512986611838),(1413,563017029335531597),(1419,486445391383535689),(1420,9445818456959444689053),(1421,62127776063527),(1422,1153060607929049303),(1423,1148545463832207567),(1424,1148550411634647175),(1425,1040455223679312073),(1428,20771337597365468786936038550950920238),(1430,2576128491667288936085707345477676),(1433,1116979029250982008),(1434,252559716987521837668862312452),(1440,123159933731020),(1441,77380587593335931865243849),(1444,572013781216305199),(1446,122060220301447),(1447,2028404386586195586886435954900998),(1449,14363033654),(1451,136903425556564),(1453,68723637919792),(1456,572013782222954537),(1457,81917307691044),(1460,212949263467218831024366600196),(1464,12349235336),(1465,463904850171043881),(1466,572025879736934462),(1468,32039854998555396720361538),(1469,56628540252201),(1470,3800484189480675614761),(1472,463901001410486280),(1473,68726725238869),(1475,130857454854183),(1478,262474118076930293647676858374),(1480,69827377406000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29a1a1c4ed0001 0x11dc0e340a78b02 0xd162f083ac838f 0xb3206cc0d905e5) (w 0x115409342cd93de 0xd2623e89a685e7 0x6d21a9c0730a99 0x13f432e41b589fe)) (q (w 0xdae01789e286d3 0x27ca055c2c70155 0x2ec57d42c789fa 0xdd629785ca86df) (w 0x5221bec4fd0a25 0x167c1894149834e 0x74e2ed81d2834f 0x2189c1090825))) (q (q (w 0xe662ce825d84ba 0x21d6c4eb0001 0x86c00042198432 0x5360a680008437) (w 0x21dcc4ef0001 0x133c00043bd89c2 0xf1e27380008787 0x21e5c4d50001)) (q (w 0x87c00043ed89b6 0x85610a8000843f 0x20cac1950001 0x1ec000418d831a) (w 0x206040800080f7 0x203bc0770001 0x5c4000414f829e 0x5ce0b9800082e3)))) (q (q (q (w 0x20a9c1530001 0x66c000425984b2 0x6860d080008337 0x5d2000c19d0001) (w 0x5e4111417582f2 0x5e60bc825e833b 0x94406f822d0f51 0xd32111c29d04ae)) (q (w 0x8940a1425f8102 0xd3613f861c8287 0x10ba0bac1f902e9 0xc620fcc25d075a) (w 0x94c12b822d03d2 0x167c14f8a9111fa 0x1024086850483d3 0x21410f895c8633))) (q (q (w 0xfd61ed8a0687df 0xfde10d82150381 0xbbe0a982ef0079 0xfee0408343069d) (w 0x27205ec4750179 0x78a026c0a1009a 0x9f4555440f854a 0x108e2908a668827)) (q (w 0x108c51b844903cd 0x262c5a041e79316 0x1eca213c6f303ce 0x21e403684270702) (w 0x92c0b64381819e 0x10be3a684278b2a 0x27aa05ac1030169 0x112423d836b0d32))))) (q (q (q (q (w 0x1d32220c58b0cfa 0xc0406e87c7102a 0x2d044098a851512 0x1aaa220c1590882) (w 0xeac1da869111ea 0xeae3d98813150a 0x13043e2834d0795 0x19f429e864900da)) (q (w 0x1f4422083ab1682 0xeae3d087b30b16 0x162c220c34d0fa1 0x11162c787c500da) (w 0xf2c05a83f70ad5 0x62c29e839d0036 0x1a441c58383088a 0x116406c858f080e))) (q (q (w 0x1bcc1d5835f06c6 0x2d63d087b3019e 0x36607e8843056d 0x101a0c5c1631285) (w 0x16fa178c45905e2 0x177c1cc4363870a 0x2dc46180d48707 0x130a06ac1fd1266)) (q (w 0x4021c5c32302e6 0x111600d83ab80ee 0x7f2224c3ad0705 0x1aaa227c775016e) (w 0x27943774453843e 0xadc366445994a6 0x121606f877c856f 0x126e17e846111ad)))) (q (q (q (w 0x12862f283ad0731 0x5de0d18177033d 0x1e8210dc21b0345 0x33c36644a78006) (w 0x14144b187d0895f 0x1b425344bf8812 0x28a416d8336894f 0xbec02382bf0d06)) (q (w 0x9fc3a6829b044e 0x1f443e4876b094e 0x213a16dc4090a0a 0x1f12014c029004e) (w 0x48413844cf8b22 0x180419e833b0c9a 0x8243e386410612 0x1dc3c6801b0146))) (q (q (w 0x4030806f0102 0x9fc25f87d30ed6 0x4dc00187a1095e 0x96443e8629004a) (w 0x102428287d10e9a 0x3ac15380ac8243 0xf2c3c687c50f8e 0x940908343077a)) (q (w 0x9fc113887d0c52 0x1f443a687c904b2 0x2b600184090a0a 0xf2c3c68a090f8d) (w 0x1b2075c74d0686 0x3ac0cd813710fa 0x1f4400187a1015a 0xc143a684090a0a)))))) (q (q (q (q (q (w 0x1102056c4530e9a 0xb4c3d084090a0a 0x129c00187a1015a 0x134c19d878c815b) (w 0x56426484c10602 0x7e1108027003e 0x82c4fc82b30a19 0x9e414089b0804f)) (q (w 0xc16987a081d7 0x271c33789be8243 0x15642d881b50c82 0xae415e86310d06) (w 0x66e28589890502 0x48400180d50f41 0x14143e880ad0f9a 0x1f243b5819b0812))) (q (q (w 0x1f3409082db097e 0x102428287d1015a 0x14cc4b440ad8e9a 0x74c1b141218546) (w 0x11ec5a0851d0ace 0x15bc37989ad0a7a 0x74e2c687d08337 0xa4c3e38b730e99)) (q (w 0x141423d85d5135a 0x1d3448087c48413 0x1b34430858904ea 0x150c0e982091682) (w 0x66a0e9c7d10a0a 0x1a643c1419b8796 0x1e32104c47b0896 0x1a041e8851b162e)))) (q (q (q (w 0x1eec3ba86930362 0x147443087a104ea 0x8245a083710b16 0x1d3411383e3054e) (w 0x153c379876b0d9a 0x66c3e384930a86 0x1f143e8850503a6 0x22ea0cdc7d10b12)) (q (w 0xa22104c13f0e72 0x2262138c3cb02e2 0x11d44b8428982c6 0xaf619284188547) (w 0x3c3c183871561 0x1f640ae8b1d090e 0x3e23b856f00a2 0x1c00582ed1589))) (q (q (w 0x11dc39987768017 0xbb62d0820285b7 0xbb2182c9290405 0x6a0dbc929036e) (w 0x1be037836380ee 0xcfa1c3c0ad0f65 0xffc01083e905c6 0x2ec014884f0806)) (q (w 0x268c19f42e38212 0x2c5c16a81fb0b52 0x19c0a481a9057e 0x181430b862f06ae) (w 0x37c2f985f90bfe 0xa740b488230826 0xb8c514810911d6 0x37c5a74149844e))))) (q (q (q (q (w 0x208c209827f03e6 0x23ac14e814902d2 0x1e843e3878d0f9a 0x1d3411381090f92) (w 0xef62c68010867f 0x16340088031099d 0x1e843c687cd04b2 0x10943f8433f867e)) (q (w 0x1f442ed819a87a3 0xa740b4812c8337 0x9fc24b812d91d6 0x2c5a212c6290172) (w 0xb544dc84930286 0x1d3443e84250f8a 0x50e3b5854f0336 0xacc0ee8211057d))) (q (q (w 0xd7432a84b70c72 0x89428b81370b66 0x2c5c1d483910d9a 0xb544dc86450926) (w 0x443a685910f8a 0x153c0a182590b1a 0x1f1c37987c90ed6 0x50e19f87a10f1a)) (q (w 0x8462ee839b0dfd 0x50c5a982b38eb6 0x1ffc3fa8148867f 0x1ee40a4435d8422) (w 0xc19f835d0f7a 0x4c36841498286 0x50c0a4833f8fd6 0x54c1ac83528293)))) (q (q (q (w 0xc9c029801b0872 0x9fc34f82f30406 0xd66085867d08ee 0xd763ab80370e9d) (w 0xd6613f86c106b2 0x2dc1cdc24b01f1 0x1bc1ac8629084b 0x2e409643598216)) (q (w 0xdc5a986290883 0x9fc1ac87bd09d2 0x5260a481430006 0x5a41cb8acf06ed) (w 0x236c411820303ca 0x3e400d80dd05ea 0x1dd405b80b9169a 0x89c03782451126))) (q (q (w 0x115c1d7848c83cb 0x11dc2ee86ff0456 0x177422b817c8457 0x1e2c108879a86b3) (w 0x7943a343778006 0x1e5c3c9810b0cfa 0x1b1c001878b08ee 0x5241bb827f0f22)) (q (w 0x84400841498286 0x7942c683d283cb 0x11120f2c1490286 0x84612c80cd169a) (w 0x1a5c09380530405 0x117c1af82da824f 0x84433e85ad024e 0x7940a484770216))))))) (q (q (q (q (q (q (w 0x24410141278286 0x246026809f0112 0x27e1eb83cd0405 0x16443da40918122) (w 0x13a400187bd154a 0x49e0a481e5024e 0x11dc08582110d8d 0x50c00181490f16)) (q (w 0x10943ba4127824e 0x526085806f0e92 0x9fc3d7822b0d91 0x84436441e58292) (w 0x794108c4770216 0x1e220f2c143024e 0x1e7c3d287491412 0x232093c12703ca))) (q (q (w 0x49c0f2c4770bc6 0x8ec1e9422b8286 0x50c00181270456 0x7140d8813486bf) (w 0x21f413f82bf008e 0x89c3ba8a29053a 0xc3b3827f0a9e 0xd7c11584e916a6)) (q (w 0x2a2c15a41c5824e 0x111c36982c10a8a 0x63a15ac4770bc6 0x12dc27286930042) (w 0x132c33681370c36 0xe4450082250a12 0xf4c16a8493162e 0x9642c8823b0f6a)))) (q (q (q (w 0x1d9c3dc86f10bc6 0x8ac274878b0006 0x49c0a18003038a 0x1e7c5048748824f) (w 0x49c3c487a50456 0x3940b48814824f 0xe9c20f4143861a 0x1c07980c10196)) (q (w 0x1b3421782b70762 0x32c17740f3824e 0xd743a183c70d12 0x1d6c13f80810d82) (w 0x11dc450810b0016 0x1adc06e836c831f 0x18a4394829d1046 0x2c23b80070eea))) (q (q (w 0x71405b8426838b 0x63e09380f3031e 0x2c0a4827f0f5d 0x3ce0c7812701e6) (w 0x3cc0c7c0030f65 0x2d4c2208774838b 0x8ae2c483d2844b 0xc3da822504fe)) (q (w 0x132c1ac820c844b 0x13a411281f307a6 0xfea112c0030f7a 0xd0c1ed8081005a) (w 0x71409382250bc6 0x25ac3a4402d81e6 0xb6079802d0f3e 0xb4093825903a9))))) (q (q (q (q (w 0x5360a6821a81e7 0x2e0c2d8851f0ab9 0x96423584ca838b 0x49c079821b8102) (w 0xb3c2de402d805a 0x96423540f39196 0x1740bb41278102 0xf040f8405d833e)) (q (w 0x194c3028b1b00ce 0x37c30085f3166a 0x23ac14e81471046 0xca41dd40678256) (w 0x15602a84c1098a 0x9fc0a3c5890fa1 0x208c02380df169e 0x1f34113829d0826))) (q (q (w 0x19c3e24177892e 0x1d343c687cd02ee 0x1024084802d0956 0x24142544067870e) (w 0x156434f83bf0a12 0x429382050ab6 0x5de0a983c30982 0x262007c5dd001d)) (q (w 0x80c098818d05f2 0xbd42448101007a 0x5dc36084bd0196 0x54c02a810b00de) (w 0xf0c58f847702ba 0x37404b802d001e 0x11c5a7403d92a6 0xf601e806680ab)))) (q (q (q (w 0xf43ab824b12a5 0x7cc3a7403d80ce 0x7cc36d41318eb6 0x32c1cd41538d9e) (w 0x3c037813102a6 0x4c623b810b02ba 0x27740a9c2d71195 0x18a443e827f02ef)) (q (w 0x89c00782d50ffe 0x4c43cb87570fb6 0xf6033802d007a 0x44c0e1805b00a9) (w 0x10e40ec84a905f2 0x91454f80f30172 0x21f413f8629026e 0x125c1e1858907a6))) (q (q (w 0xc3dc8109005a 0xf45a984cb044e 0x1fc0f983d280ab 0x1e2c3de80550f6a) (w 0x19c001803d16a6 0x15603780fe807b 0x28dc1a4885d0405 0x16e18f83ed0102)) (q (w 0x19e0c7802d007a 0x2cc17382c11575 0x76407c801b0952 0x2dc09b84bd05de) (w 0x204314823f0996 0xf4c13f8b53044e 0x19c1ca8a710b12 0x4c6016803d07da)))))) (q (q (q (q (q (w 0xb41f684c50646 0x5cc098418f807a 0x1242098c02d031e 0x16ec02883410bea) (w 0x1ed40f983d30bba 0xf41ca87bd0262 0xf60338003005a 0xb401e890b0c91)) (q (w 0x80c229890c80cf 0x1f442a185db0da6 0x4c601683cb0a7a 0x1e343e282d502ed) (w 0x9fc113887d0c52 0xf403381310e9a 0xe1c016803d13a6 0x4c61ea820280cf))) (q (q (w 0x5ce2f184771359 0x614079843905d5 0x1852079c5e31642 0x3cc3da82d502a6) (w 0x9fc43e8629026e 0xc3c5810d07a6 0x1aa2079c22702e6 0x1d2c079842d043e)) (q (w 0xf2c03381730006 0x163401ec02d007a 0x3ce01e83bc80cf 0xc20a9c03d0b21) (w 0x1e340a987c504b2 0x16c3e680f3007a 0xf2c3f2405b805a 0x8540b881a081e7)))) (q (q (q (w 0x40c35041718796 0x12dc0e0814f0036 0x291c030814d02e2 0x1b3407983010652) (w 0x54c3e283cb04b2 0xb401e805b0f1a 0xb402d89d3000e 0x3ce00187bc80b7)) (q (w 0xeaa02dc05b070d 0x11dc12c815d01a2 0xc2081c05b007a 0x86c3c5414d90b2) (w 0x54c3da803d029a 0x40c03383d30f7a 0x45c26540678006 0x2b5c0ed827304de))) (q (q (w 0x75c2b383f7093a 0x287410183d5121a 0x178c0b9858d0b22 0x19c29e83cb092a) (w 0x16c01e802d000e 0x1e7a02dc7a1007b 0xb4007806792d6 0x40e01e805b0e92)) (q (w 0x16c01e827f0291 0x40c3d7874900ce 0x84402d4067807a 0x1632081c03d00ce) (w 0x263c3d1414980ce 0x2c6c25b833302a2 0x8b40258b8d03ba 0x2ae421886c90af6))))) (q (q (q (q (w 0x3a414e87691286 0x12ac12c87a7000e 0x40c3cf8067005a 0x1e243a481490f5e) (w 0x19c10d803d0f56 0x182c410404b8206 0x178c074829d04a6 0x1d24081879f00b6)) (q (w 0xf601e802d0096 0x12e3a68b7b0f8d 0x19e159805b807a 0x80c25e89270cf9) (w 0x71417984c7072e 0x238414b82a10d3e 0x83c13f834709e2 0x1d4c08484770d82))) (q (q (w 0x19e01e806700b6 0x19c081ca6d093d 0x19e01e805b08ee 0x19c23b81030ead) (w 0x13c2033c05b007a 0x4c3f58103853a 0x16c3f387510da2 0x2d4c02dc067007a)) (q (w 0x2b04314822a80cf 0x1ed402080210272 0x127c2148b810072 0x83c033822702c6) (w 0x13a43de87670f72 0x10601e800300b6 0x12f453d8397098d 0xa5c10689270872)))) (q (q (q (w 0x1d1202dc4f10542 0xc1c19e40678362 0x49209cc3c100c6 0x4ac46882a70172) (w 0x89c0848af71202 0x49432587d0824b 0xf4081803d080a 0xbea092c7cd0e9a)) (q (w 0xa740ad8823090a 0x476113811d11d6 0x5e43608a4d0d3d 0x53601e85950293) (w 0xf40a682c90239 0x3c0ae801d0212 0x53609284770082 0xd920a8c01d0239))) (q (q (w 0xb0c0c480430172 0x4fc09588d10412 0x83c00185890f6a 0x16ec01e80510bba) (w 0x71c04481f48087 0x1e2c1ee805b00fa 0x19c1cb803f0272 0x28ec10681c5098e)) (q (w 0x2d6c47082a1052e 0x1d9c12283470996 0xf4c13f820f0f72 0xc09280410086) (w 0x534079814d007a 0x2562021c3bd0083 0x58c12b8a570526 0x841be81c480b7)))))))) (q (q (q (q (q (q (q (w 0xa2401c8b810a56 0x27dc13c8ab9041e 0x1f14293810e8073 0x17c401e85910ba2) (w 0x10c2d680410b2a 0x1d3414e803880cf 0x43e3e387c90ed6 0x1e342c8808b0f89)) (q (w 0x10e41c4838503de 0x27dc0668275143e 0x1d3414e86ab0d9a 0x10c033810f0516) (w 0x672021c03d0082 0x28404380678126 0x1cc27188f5010a 0x19f4101869f079a))) (q (q (w 0x3345a6801b05ea 0x7d2049c10b08ee 0x21457a808700ce 0x1e434f83dd11ea) (w 0x2d3400d809308da 0x1b040858477019a 0x19e020803d0086 0x10cc2a382730bb1)) (q (w 0x11dc05781110d1a 0x1762004c0850012 0x2434e854903fe 0x42c23b8073010a) (w 0x1c34f800981a2 0x11dc033815d0082 0x138a033c6c10086 0xe418186af01ba)))) (q (q (q (w 0x42414e84051572 0x3345a6801b003a 0x1a3201cc10b08ee 0x374540841b064a) (w 0x2ae44fb830304ea 0x256c4c0801d053a 0xf403380390012 0x6c003858d0022)) (q (w 0x11dc02080cd169a 0xc0a01cc0430216 0x1ce14e84051572 0x374481407981ba) (w 0x34400e80730d2e 0x4401c847702ba 0x10c020803d0b1a 0x11fc019403980ce))) (q (q (w 0x29b402d403388ee 0x16e01c87cc8087 0x57451b82e90405 0x19e18f834903de) (w 0x11dc20e80dd11b1 0x21e3f3807382c6 0x57400380090d65 0x16c3ab808708ee)) (q (w 0x1b5c01e80410072 0xc3a580098072 0x16e4db86b08073 0x21e11783eb0afd) (w 0x60a049c29d13ed 0x56c30d81870296 0x2e0c2d881c50cb2 0x223c0758602815f))))) (q (q (q (q (w 0x16c2c380e501be 0x223c12b405b841e 0x56c0a0838d103a 0x1a603481c5015e) (w 0x9e403485b300b5 0x1d9c04982b90502 0x16e10780030f72 0x2e0c4e185b116f1)) (q (w 0x16443da850b1372 0x1042c683d300b6 0x83c01c87b90ece 0x3cc01e80090006) (w 0xe63d080098012 0x572020c0090e91 0x11dc3b187a702a2 0x10401e80090072))) (q (q (w 0x242c687ae80b7 0x1e4271406980b6 0x212c5a6801b003a 0x11dc08586a70d92) (w 0x104034805b0072 0xe601e80090f56 0xe43cf80e30e91 0x10600487af0012)) (q (w 0x11940da84c70ab1 0x8b40ad8163073e 0x250c55c8431158e 0x83c14e80e90ed2) (w 0xe43cf80410e92 0x170401e87630f56 0xe60cd80098012 0x176c01e81d30011)))) (q (q (q (w 0xe601c80090022 0x257c18a87f303a1 0x58c4bf8a030926 0x8c4db84028083) (w 0x8bc05282548047 0x1a614e874c80b7 0x1e62f184770ba9 0x1a403c829d16a5)) (q (w 0xa22034c0090526 0xdac3e3409392b2 0xf401c85ad0126 0x180a049c74d00d2) (w 0x39406f888f1362 0x287c21c80230606 0x80c3e486cd019a 0x24c23e847b0d56))) (q (q (w 0x9d401c827f04f2 0x42401e8069057e 0x2c840ba40938e9a 0x176c3e840a58c92) (w 0x4a437d40af83a6 0x37c18140e382c6 0x1e340ee814101b6 0x1a44139836d0382)) (q (w 0x1f2413a8795022a 0x21d4530878c81b7 0x37406f80e506da 0x36c21c80230606) (w 0x38c3e380a50f8a 0x1c35588cf019a 0x9e413f87c90126 0xafc00480af0d9a)))))) (q (q (q (q (q (w 0x8e3a68069007a 0x4441c781cb0ad9 0x3341ec8089143e 0x173c35588cf0406) (w 0x8c2e6847d08f6 0x9d4057827f0d9a 0x1a40048007057e 0xc3d9803d0126)) (q (w 0xafc14080ae8047 0x8c0348009007a 0x1e415a83048047 0x242f186c11632) (w 0x2d4c011807988ee 0x178c1db81e48127 0x8c052c00902e6 0x36e11d8008815f))) (q (q (w 0x149c29e828909d1 0x1742071c03d0012 0x2bc07180090bc6 0x24e03480230126) (w 0x115410680cd143d 0x1b2c5ad8093038e 0x2bc13a80db07a6 0xc0348023057e)) (q (w 0x8dc58583688047 0x24e24b823280d3 0xf401182bb16e5 0x2bc3f1811c815f) (w 0x2be01e81090356 0x2be05785890021 0xf40d581090239 0x1f5c12687e281b7)))) (q (q (q (w 0x8c06d84fd09fe 0x1d3405783bd007a 0x15f41168068815f 0xe84116863f0aee) (w 0xa7414486fb04a2 0x7840b187c90212 0x191432a40698416 0x1a44dc8a030082)) (q (w 0x1f1c0b181e1004e 0x153c2e080af0f92 0x1d3408480230012 0x6040fd4041807a) (w 0xb5420686451652 0x14da034c9b9040e 0x2be43e827f053a 0x36e3a6803d0072))) (q (q (w 0x60401381fb0ca9 0x942013c2d502f6 0x5fc031805b0626 0x15ec00f81cd03f6) (w 0xb5401384a5122a 0x1dac00184ab0a9e 0x10ec4dc820b0f92 0x134c1ef82d8803f)) (q (w 0x7c02dc78d004f 0x1d3401186ab0a7a 0x1ecc06d85910f8a 0x2402080390006) (w 0x1a402d401f807a 0x36c2c887c5003e 0x1dac3e487b30d56 0x8c01e80030072))))) (q (q (q (q (w 0x1e400fc0090082 0x209c02186ae8047 0x8c23b803d0012 0x242f189ad003e) (w 0x71a011c01f08ee 0xc365848f0b2e 0x2410683e10bc6 0x1e8400fc023003e)) (q (w 0x2bb201cc0a50047 0x1a9c00480230bc6 0x165c364403d803e 0xf423c84731576) (w 0x2401185e30d4e 0x162c004c039003e 0x21f41968822803f 0x8e14e81430c52))) (q (q (w 0x241f987c70fa2 0xcbc43e4039803e 0xe43cd89730c52 0x1d3400f800907e6) (w 0x35201cc00900da 0x99c3ad803d84fe 0x262c2a540418eae 0xd2c20b816c8087)) (q (w 0x1dd405b840708ba 0xb9403680810b2a 0x10c24187290906 0xfe4101806d0082) (w 0xe44c5858b0be2 0x1d6a01cc0090b2a 0x2d43664041812e 0x1024004804387e6)))) (q (q (q (w 0x354133405b8072 0xa4c2ec40698eae 0x37413f80691046 0x2420c83b312a6) (w 0x2bfc4a980dd0082 0x1a616d84190766 0x1a403cc06d0011 0x6401c40698072)) (q (w 0x113a034c0690012 0x1d343e887c504fe 0x7c004858f0f9a 0x22bc39e874e814b) (w 0x44c36b40b58eb6 0xefc1f2855b0432 0x12e400082050912 0xa4c0ac85d90a4e))) (q (q (w 0xd405a882311b6 0x80c2218407059e 0xde4069858f0076 0x42c2c5815d00de) (w 0x1a42918419134e 0x24052895301ba 0x86404c403580f2 0xe9c06486468077)) (q (w 0x1c4c5842303ce 0x2402d84190d9a 0x3745c388da80b7 0xf2c29e874d083a) (w 0x24036803500b6 0x16c2f181b680b7 0x10201ac009006a 0x16e20e80dd003e))))))) (q (q (q (q (q (q (w 0x1f4401a80af0e99 0x1a603c80090b16 0x1e62c7834d0e9d 0x25c01a805b0012) (w 0x1b4034895301ba 0x7c3e840358012 0x6a00fc03508ee 0xbc43e2405b81a6)) (q (w 0xe74366844f1396 0x80c13f87cd0072 0x7c3a6847d08f6 0x7e004803508ee) (w 0xd423b83310085 0x1b400f80090812 0x162c3e8401f8012 0x1844169403984fe))) (q (q (w 0x1b401c86cd0c5a 0x11dc00f847d0012 0x2041a8401f806a 0xe0436640438686) (w 0x11dc004801f0f1a 0x32c33c401f806a 0x7b42e440358182 0x2df43f04069855e)) (q (w 0x1df204bc79d0fda 0x183414f82fb008e 0x4c3e340998a06 0x17ac26b80d68027) (w 0xdcc2f584910262 0x2d62c287a1014b 0x1ec4064c5e115d1 0x1eac3d087491532)))) (q (q (q (w 0x20c05a858505ba 0x80a05ac4390b02 0x24f422c40d395de 0xbc02540d7853e) (w 0x68c09b83a881b7 0x124c3c6824f00de 0xbc3e385830f8a 0x24c434840e384ba)) (q (w 0x814071808101b2 0xeb41c187d3156e 0x1f3206cc74d04ba 0x160c3e280d9006e) (w 0x1604041827f01b6 0xa945ba4037816a 0x1d5c14e82fa816b 0xbea06dc27f016a))) (q (q (w 0xbc06d8751054a 0x29621c80a504fe 0x3243f68b7b0eb9 0x20c0178439014a) (w 0x6a01bc0370b02 0x20449883b116e2 0x3bc065801a814b 0x93c03780ff0202)) (q (w 0xde01b825d014a 0xbc36886e30d81 0x10e436680c90dba 0x1b7405a86d681b7) (w 0x7e42c080830da2 0xdc36680c901b6 0x1ad201bc439005e 0x2f205ac48907c2))))) (q (q (q (q (w 0x17a4335848b07aa 0x2540d781128193 0x29fc026809d01ea 0x8145c8409d8112) (w 0x13404e853a81b7 0x1ad4401808901b6 0x201417a83d50492 0x32423a8477017a)) (q (w 0x10e43e7809d816a 0x209440240b5806e 0x2d43fe87cf08ee 0x67402640db806e) (w 0x2a5459981b30372 0x9d408b81190162 0xab405a843901b6 0x1f3c05e808908e2))) (q (q (w 0x1a2c3f4404d806e 0x6540c680570986 0x3fc050809b03ea 0x2240fb804d00f6) (w 0x11c423a8461055a 0x2d43fe8477100a 0x1f3c05e82f50492 0x13601b86b5006e)) (q (w 0x1ad40bc8a4d02b9 0x138a02bc037009a 0x1ad43ac815d127a 0xea04dc037009a) (w 0x2143528291012a 0xb2c083815d0f2a 0x122402982ad0582 0xee085806f02ca)))) (q (q (q (w 0x15c04d88050d6a 0xdc3e78439009a 0x167201bc0370db2 0x1dc124404d8772) (w 0xfa416882c680af 0x26e1fe84030b6a 0x85a050c0070f75 0x1c1b040b1800e)) (q (w 0x36e00383a6816b 0x128a003c0070065 0x3040374033863e 0x17e2071c0ff01f6) (w 0x1d62074c0e501be 0x3ae3f487fd01ae 0xc9c00a82f30d69 0x3e2079c6d91666))) (q (q (w 0x1bc14e80f305fe 0x201433e810b08ee 0x1f3c3ac822701d6 0x324314880280df) (w 0x2dc599886d051e 0xfbc12486d901f2 0x1b643ac86b500f6 0x1be3e7806f00f7)) (q (w 0x3263f48b7b0eb1 0x24435a406f80de 0xf3c4a5885d032a 0x5b40608b3301b6) (w 0x1bc052808102be 0x1ad2048c6d90f9e 0x92417a80bd124e 0xfc42f684570122)))))) (q (q (q (q (q (w 0x24636c87cf00de 0x89c04882ff000d 0x1f3c0378759053a 0x3243e7807b0db2) (w 0x9242158b32800f 0x7f43ee406f8196 0x33c401827f0b1e 0x1ff436c87ad0b16)) (q (w 0x24611a86b480f7 0x1bc04880dd0a69 0x1d640038037116a 0x201431b87990db2) (w 0x1f3c003807b001e 0xbd401d89cc801f 0x11dc58f815d051e 0x1f741e18887100a))) (q (q (w 0x1f3c36c8007006e 0xdc007880312f2 0x40c3ac403b8ffa 0x1ff401d800f1006) (w 0x274291828e801f 0x1c36c87cf001e 0x1f3c59185f4801f 0xc7c1f68081069e)) (q (w 0xec201dc007001e 0x1d9417a877f02f2 0x2bac2f6845714fa 0x2c8c36c83f10076) (w 0xee00780070f9e 0x17d401d847700cd 0x3c00387cf1646 0x1c2c25d877e8077)))) (q (q (q (w 0xec26987cf1646 0x1c0078aeb063e 0x3e2268202800f 0x1f14041808b0cfd) (w 0x160c01b85810f9a 0x25e43f0403b800e 0x2002033c27f1052 0x20c2c18067110e)) (q (w 0x178404640678b02 0xdc01d806708ee 0x29ea01dc007005e 0xec2c0879b0bf6) (w 0xee00380370b06 0xbc3f683a3067d 0xac41487e080cf 0x20a4400406f84fe))) (q (q (w 0x17bc053827f00de 0x160402685830662 0x17412f404d84ba 0x13444df82cf026e) (w 0x1f1c3e2850b0102 0x13418d84990f9a 0xbc2c1825d0772 0x1be2c18006809b)) (q (w 0xbc02680670f8d 0x1f82033c02f0ea2 0x1ee371816311a2 0x1d3c3a6812f0c1d) (w 0x134033807b0117 0xdc003803b00de 0x134371875680f7 0xec033807b1002))))) (q (q (q (q (w 0x19ca033c037000e 0x1f5409787eb0016 0x22c5bd802f0fce 0x9fc208400b809a) (w 0x1f6c02685810ffe 0xec03780670016 0x1b32005c007006e 0x161404187a101b2)) (q (w 0x20a01dc1f90942 0x25a026c581110e 0x161402687b10b06 0x1f12026c02f0076) (w 0x19e017858303ca 0x19c48081e50e99 0x11242c0808304fe 0x1fb2026c02f009a))) (q (q (w 0x20c01783a316f6 0x1d3a033c03b0b02 0xec03385830822 0xee2c0808304fe) (w 0x177c22483b70095 0xbc005804d0076 0x16a003c037000e 0x25ac3df400b818a)) (q (w 0x239a01bc0070eb2 0xe1a01dc1f5076a 0xee41cc404b800e 0xae0158660809b) (w 0x16e01b860f0095 0x6ea033c585006d 0x160c3ea406f800e 0x1de4368407b805e)))) (q (q (q (w 0x1b1a045c6c9005e 0x1b742f0808b009a 0xbc36886d71532 0x1c36580670d82) (w 0x136025805b006e 0x16c36b85830b55 0x3c2026c037009a 0x2dc05f8a590146)) (q (w 0x14440b481450c52 0x38c2c187a312c2 0x1e943c4874904ba 0x13401b802f000e) (w 0x22e037805b00ce 0x1e442c183350fa9 0x38a046c27f005e 0xc241f3825d11f6))) (q (q (w 0x16c037808b011a 0xdc0158037009a 0xae02d827f0096 0x1d4408080b70c51) (w 0xbe017825d0102 0x2041e286e5069d 0xbc54c83b904ba 0xbc188837a805f)) (q (w 0x13401b806f0056 0x16a015c05b0096 0xbe00381bb12c6 0xac097807b006d) (w 0x1c0dd818b00b6 0x293c25e406f8056 0x1ab203dc17d013e 0x17841a2807b0b06))))))))) (q (q (q (q (q (q (q (q (w 0xbc037812f0eba 0xac025804d006e 0x258c3de402b80b6 0xbe02d802b000e) (w 0x17841a2807b0d65 0x12c015802f1002 0x1d82015c037009a 0x296c449402f834e)) (q (w 0x2d5a025c2270482 0x10dc041827f1202 0xe1c033874903f2 0xc003802b006e) (w 0x1faa003c0070376 0x47c136402b89ee 0x9ec11489cf0556 0x48c03440378b3e))) (q (q (w 0x9dc08d82a8809b 0x104c023804d171a 0x89c442829f1536 0x171c2d2826880b7) (w 0x1d72033c2a5139e 0x1eda037c74b003e 0x80a03dc7ed003e 0x7c3e0408388e2)) (q (w 0x145c0df408b900e 0xefc19c408d8506 0x1ecc00f87d28123 0x1ee400f87f8812f) (w 0x27e063875a813b 0x28e54e8123108d 0x29613e85531465 0x29e2cf8b2d0471)))) (q (q (q (w 0x29a05fc59f0145 0x20a40d3829906fe 0x1b42053c2c5037e 0x226a009c7eb0026) (w 0x276411f40c5839e 0x3262fa8a06818f 0x3663f0801f0f69 0x38e3de801f1001)) (q (w 0x10840ac84610509 0x1e22075c29f115a 0x12d2078c78b0006 0x15cc0c940f38012) (w 0x140c54885930b92 0x643d840f5853e 0x40600f879d0fa6 0x1c080858b01e5))) (q (q (w 0x1e2c00f879c81e7 0x1b7400f86ca8207 0x43e00487b0820f 0xe4c50e8443001d) (w 0xba007c3430b1e 0x164101402f84fe 0x2c7422b80a10546 0x8ec3e040a18bd2)) (q (w 0x87c56a4111870e 0x45608482008227 0x2c74291805101a5 0x23bc023833680a3) (w 0xf5455941178172 0xb3429382030b92 0x37436d84c10a7e 0xca44568a9d02b2))))) (q (q (q (q (w 0x22c3ad829f01d6 0x46600384350b12 0x3dc2608527002d 0x294456804702b2) (w 0x38c3ab8017853e 0x1c00f81190fde 0x21dc1e4834e8233 0xe2c2aa805e8237)) (q (w 0x5b4060801b0646 0x2a740ac80dd02be 0x2040038595115a 0x1254021820280bf) (w 0x1d2c10087c30012 0x1c19880810236 0x47e3db83cb0212 0x1f0c29e8a1d1545))) (q (q (w 0xf2c084874b0402 0x1ef408f85ad0f6e 0x4961c387bd0222 0x4a61e5808107e9) (w 0x7c08488ef03c5 0x2bcc025412f800e 0x1b6c07280df08a2 0x2c2c5875b0082)) (q (w 0x1b02005c3f3073a 0x1063ad82710142 0x1642b88275150d 0x291c05a8a968097) (w 0x1e6c3ef87af0db6 0xca429f82030096 0x3ac06e8301064a 0x4bc0058041153a)))) (q (q (q (w 0xafa005c1290796 0x23bc475804703be 0x18a44498005028a 0xa9c00f810904fe) (w 0x142002c007044e 0x1bc002808b134a 0x1c005809d01b2 0x106084840e8017)) (q (w 0x12e04083ed0191 0x37c095804d1669 0x2a74023858b0f56 0x1ffc3ab829f115a) (w 0x1c07181090082 0x2e092800b0fb6 0x1ec3a880bf0025 0x2e0058013800e))) (q (q (w 0x2cd430084df00d1 0xce409589e901be 0x162c3c687a105aa 0x11c3e88301063e) (w 0x8044568a9d01d6 0xf2c3e48109053e 0x1c3e3874d012e 0x49400587cd0f8a)) (q (w 0x10344e487fa8017 0x46c02f404d8212 0x1e2c365808107da 0x2ab43e0874b00fe) (w 0x1ed41c3854f0b82 0x1662c587c080a3 0x1f0c00487b5007a 0x2c3db800700a2)))))) (q (q (q (q (q (w 0x12e591804a80a3 0x4dc17b83170d3d 0x13403b82f50196 0x1184237846702ba) (w 0x162c3a4874700ce 0x4243ad874f0d82 0x12c00580410a06 0x16a026c0510026)) (q (w 0x136005804d0a06 0x2c6c1b881bd09b9 0x14fc0628203016e 0x37406f8053046a) (w 0x23ac02388230d72 0xb8c083845711de 0x14045858b0f62 0x40c04e81090b2a))) (q (q (w 0x7c03d806f0096 0x2c02680d9000e 0x1d32002c00700a2 0x25c3e4800b00b6) (w 0x26b2002c007000a 0x1f0c19585e308f2 0x44408f874b0402 0x1408487b70f7a)) (q (w 0xf0c09781188017 0x18a2025c00b000a 0x163c3d8827f022e 0x12c0378119044e) (w 0x2c00f80130786 0x1424b8109000e 0x1d2c3dc805a8017 0x163c004404b8016)))) (q (q (q (w 0x14003804b0f86 0x5c02080928097 0xf0c003801f0a06 0x12c005854f000a) (w 0x37c49240138026 0x104c023882301ee 0x27408488ef11d6 0x1c2a7806f003e)) (q (w 0x12c009807b0786 0x1424b80070016 0x25c05f81468017 0x1c00580050e9a) (w 0x254089869e800b 0x1c2c4b2831d04e2 0x234053400b8102 0x9fc005874f0e8e))) (q (q (w 0x162c05682c90212 0x1d5c2c5875b000a 0x2e002840916a6 0x162c009c1150a81) (w 0xf4a00bc00b000a 0x13608a804b93ce 0x5c2e080050812 0x1043ad400b8016)) (q (w 0x142c580130b16 0x1024556804a8027 0x4c3d180050b82 0x2e00280030016) (w 0x12542f18a1d05d9 0x1c08783cb0eba 0x43c2c5896b0eae 0x1405680030016))))) (q (q (q (q (w 0xf43a74013800e 0x7aa00bc409013e 0x5a020c0b7019e 0x2c087801312d6) (w 0x163c00280070006 0x2402687b08017 0x1c001800b16a6 0x1d42005c0050812)) (q (w 0x2e002800b12d6 0x4e11f832d0481 0x1f02025c4ab0015 0xfcc01187b3021a) (w 0x12c4b5807b0206 0xb84000404d800e 0x941a18ac102b2 0x18a444980e3026e))) (q (q (w 0x204084827f007a 0xa9c24983e30f72 0x1342c780d9044e 0x1c025896b00f6) (w 0x9407987c0804b 0x25ac026833107e6 0xb3c0488490804b 0x178c360813308a2)) (q (w 0x9fc06a875d0eae 0xe1c3a382670612 0x9404f80250016 0x1db4047834e8017) (w 0x10c1c3800f07b6 0x1d7400b87570686 0x163c2c580250096 0x1d2a005c00b0102)))) (q (q (q (w 0x10fa005c00b004a 0x13f41bf846908c6 0x4240df88291012 0x2a007c29f04fe) (w 0x1dc404f401792c6 0x2aa00bc00b002e 0x25a428a80c7074a 0x1ed40df87751012)) (q (w 0xfcc113829f0b1e 0x1d2c13f859f0f72 0x5c02c80170016 0x2d4c001800e8017) (w 0x12c005802d0966 0xc6404f400f800e 0x2c00783d301e2 0x2c01684b2802f))) (q (q (w 0x1bba012c0070096 0xd543d58a530816 0x141414f8a9d0996 0xf4c0158003013e) (w 0x5c005804b001e 0x6a454e400f804a 0x25a421e853109f6 0x89c08485b70b72)) (q (w 0xa7c13f859f1692 0xb43e187b70f72 0x2c3cf80070096 0x7243194017801e) (w 0x42415284df006e 0x5c3a540258b3e 0x6c41874017801e 0x15d42d289c10c5e))))))) (q (q (q (q (q (q (w 0x294c45480f50ae6 0x4443de85291032 0x29400b87b90212 0x11c3db822702ce) (w 0x12c01687c3053e 0x2c007879f000e 0x22a005c017013e 0xfcc080858b0046)) (q (w 0x7c204806f0fda 0x3e003804b0016 0xdfc15280251011 0x48413f88df1052) (w 0x102428180050b3e 0x15a44ca40178016 0x642c580410db6 0x11c00982750072))) (q (q (w 0xfcc113829f153a 0x3c00b85250016 0xfec06080da801f 0x1ffc1ed816d02be) (w 0x2c00385950db6 0x1b241aa87aa8047 0x17fc1b787da804b 0x1dd400d83570e86)) (q (w 0x5b40af80b70182 0x1c084859506aa 0x2d0c073402b844e 0x1b5c2f48343163a) (w 0x2c744d9402b8056 0x4e00987ab0bd2 0x1e82011c0230fa1 0x114c0004025804a)))) (q (q (q (w 0xaa000c7cd0686 0x90c09b80011062 0x35c2938023004a 0x3c198808101ea) (w 0x89c0b380a50a06 0xa7c0238409000a 0x37c456815901ba 0x2a42011c00b153a)) (q (w 0xffc19d85750962 0x8f42ff80290042 0x18d2010c10906ae 0x28c12282bf0b4e) (w 0x90c06b8021004b 0x29428187af0f36 0x141138167115a 0x37c14f80470812))) (q (q (w 0x4a014c00b153a 0x4e11387a101ae 0xa7c02380a50049 0x9aa012ca9d01be) (w 0xd5c01085ff0256 0x11c4568109004a 0x2a7406f8243053e 0x1411381670a06)) (q (w 0x1a2a010c00b0812 0xa400980210246 0x1454e800f0046 0x2c14f80470812) (w 0x124415189d08027 0x1d343ab862b163a 0x12241df81968043 0x104c454846102d6))))) (q (q (q (q (w 0x14a434586ef02de 0xa9436084570042 0x1d342048503000a 0x4e009875b0016) (w 0x17fa010c92901a5 0x1d0c1ab80d906de 0x5b405b80350eea 0x7c3fc81090b2a)) (q (w 0x1c204806f044e 0x269458e80208047 0x18bc05b845a8043 0xb8c35c80e9046a) (w 0x37c01181030826 0xa74129804701ba 0x28a43fc81090b2a 0x840718005044e))) (q (q (w 0x3c3d8810708ae 0x22c04b806f003e 0x1c00584090026 0x4d200bc0170027) (w 0x2d6c0f989d701d2 0x42414e812d04a6 0x2e41138a2904fe 0x1ec403786290176)) (q (w 0x3c0028013002e 0x1c005801f0812 0x1fe408e806e800b 0x20f41e881568017) (w 0xfac006865b07fe 0x6ac0d8809915ee 0x290431787a10ce2 0x58417d82770072)))) (q (q (q (w 0x1834371829f017e 0x1f2411380a5115a 0x1024084874d012e 0x2aa2006c007000a) (w 0x4243b08005040e 0x522007c0051416 0x1c0028595153a 0x3b400d801d0016)) (q (w 0x5e407d8a5901ba 0x102400281090b2a 0x1ae2005c007003e 0x47434f401390f6) (w 0x62409e80050212 0x1adc4a485e912b6 0x1ac0278471002a 0x16540bc80ff00c2))) (q (q (w 0x3c13a80ef10da 0xfc0848503005e 0x1c0028a0b0036 0x2c05b80c10196) (w 0x1ac35c400d801a 0x142ca817901fe 0x32c00d80ef003e 0x1c006800b0182)) (q (w 0x4f45b180fa8017 0x1408486c1023a 0x340cc86c0801b 0x140c2ca8179054a) (w 0x41c0058007000a 0x2e00580070812 0x3638580330561 0x89c005876900b1)))))) (q (q (q (q (q (w 0x12007c00b013e 0x1403c800f015e 0x162416f400f801e 0x9dc31781b115ee) (w 0xa7c1e9816105f6 0x1e7c05f80a5115a 0x12d430681090f72 0x2c0078b530012)) (q (w 0x2d4c3b88007000a 0x1c0058009096a 0x1ac00d4005801e 0x2e23082fc800f) (w 0x3e14f81630935 0x8c200ac00500d9 0x142c84017800a 0x86002858c803b))) (q (q (w 0x1ae2011c0b10ad5 0x7e00f85ed1506 0x752012c00504b1 0x2c4044029800a) (w 0x1afc00d400b853e 0xae00280cd14b2 0xb614f816302dd 0x30a017c0030425)) (q (w 0x140684033800a 0xde0028246806b 0x212a01cc0050519 0x1435d403d800a) (w 0x460028010807f 0xc2020c0050199 0x140224031800a 0x116002814e8087)))) (q (q (q (w 0x11aa023c005024d 0xf843354005800a 0x4a025c5e9002e 0x1a009c0ed0066) (w 0x1e02080f909c6 0x17e40d282210801 0x12431f862f050e 0x724043857d045a)) (q (w 0x14c4256888504ae 0xa7c10e8b610a66 0x2428084b50b3e 0x8841ff404982c6) (w 0x119c26f80e10c02 0xc342be822f1616 0x1bec4048251020a 0x1332026c59f02c6))) (q (q (w 0x12042cc81bf11c2 0x9e4140830a809f 0x146162880912d2 0x1e5450f808302b9) (w 0x2472029c0530082 0x167c14f85610392 0x26c1f5804280b3 0x10f458581a513e2)) (q (w 0x20240e48531009e 0x992021c59f12d2 0x1722027c9cf0246 0x16e14f85610246) (w 0x119c24583750829 0x167c4b4880b08c2 0xbc380405f853e 0x19e08787ac805f))))) (q (q (q (q (w 0x1f0a034c0970f9d 0x3ea035c7bf0012 0x94020800500ae 0x2b403440578db2) (w 0x12f422b801e80d3 0x14c01c85ec803f 0x1b7435c801f09b2 0x1b600a87a080a7)) (q (w 0x2af203cc0210021 0x3f4019803501b6 0xce00e83430102 0x95c02281590001) (w 0x20401980dd0d22 0x162000c0250f9a 0x48c54d81e9045a 0x16640586451372))) (q (q (w 0xfcc000878d00f2 0x600e829f0f8a 0x3e013800f0f8d 0x134013c12303d1) (w 0x1e3403c829f1016 0x42400086ab001e 0x1d343e487cd0f8a 0xa2000c06d003a)) (q (w 0xc403c400f804a 0x943e2800f0f1a 0x55440f400f803a 0xa6020887b01ba) (w 0x2a428589b90e05 0xa43c682d500f2 0x13c02d86cd0a5a 0x1f1c4fb87c50d56)))) (q (q (q (w 0x3c00e829f005a 0x1b408485030e9a 0x6a000c7b30002 0x2b4000400f808a) (w 0x7401087de8003 0x174076800e8043 0xd0c04080330642 0x9400c83db07f6)) (q (w 0x5402187a2801f 0x3c3c789690a66 0x1f5c3b784ab0016 0x1ed43ed8021053e) (w 0xd8a00cc01d0002 0x104002803f14b2 0xa600e80250d9e 0x2672006c4d30019))) (q (q (w 0x1b3c03082570082 0x144103815b030e 0x1dbc14f80190052 0x743da80210fae) (w 0x1d3c439801d0e9e 0x2c741824019803a 0x17a401c88610bd2 0x2d3401f83628043)) (q (w 0x1b2401e8029800a 0x104014402d804a 0x4a40074029804a 0xb402c86c6801f) (w 0x202423080290032 0x424007802d853e 0xa4360400f8002 0xa6152880908c2)))))))) (q (q (q (q (q (w 0x3e03c8015001e 0x132c02380590f15 0x3c5a9879f0032 0x3e03c80150212) (w 0xa436b80470059 0x54084800f0f7a 0x9c405400f80f2 0x6403c800b004f)) (q (w 0xa1c15e87508017 0x22ac4cc82030a2a 0xbcc2448439088e 0x1b04230869f07c2) (w 0x167c47e82a51012 0x2c3ab80010032 0x2e00780790212 0x1e40848049004d))) (q (q (w 0x2c3cf8019001e 0x540058b53002a 0x5c02586b48017 0x442c087fd0002) (w 0x4600b8056801f 0x1d401d85631419 0x21ec03e8249010a 0x10400b83f10daa)) (q (w 0xd9c244402787c2 0xa1a014c00107c2 0xb62cf85b50a2a 0x149c28482610045) (w 0x1b9c4bf85b5005a 0x275405e82bd0fd2 0xa421c8455051e 0xf84013879905aa)))) (q (q (q (w 0xa7c2cf80190d6a 0x5c00a87ad0db2 0x3c084801d0002 0x5c3fe400f8022) (w 0x10407d400f801e 0x3c00b87588023 0x21cc005c00b0376 0x2c204801516a6)) (q (w 0x20241ad88288017 0x9e402f400f8002 0xa7c084800b001e 0x153c2d685ed0002) (w 0x603c85c10016 0x9e4140863f0e91 0x6fc00a852f0a5a 0x1d4c45788ab04c6))) (q (q (w 0x1e4084800b0a9e 0x600b8001003a 0x15412480350755 0x4ec50c400b807e) (w 0x4038400f803a 0x4403b8b068033 0x240358107000a 0x160008025002a)) (q (w 0x94002800b0f7d 0x2e0d68018800b 0x14001801500cd 0x2a002c0170002) (w 0x19a005c29b052a 0x4600a8001002e 0x2da200cc00100d1 0x2c12b80df01ca))))) (q (q (q (q (w 0x58c4c387f3062a 0x343f684931406 0x1f843c287f90a9e 0x7400880050002) (w 0x1b543ca801a8017 0x9d40208013003e 0x23bc4fb86b9020e 0x1ac081800b1002)) (q (w 0x4402800300de 0x2e00a8011000a 0x4416a81fb0321 0x140bf8222801b) (w 0xafc05483028027 0x19407c801301ba 0x23bc006806100c6 0xc03787850ff2))) (q (q (w 0x4400287e105aa 0x96c3228001003a 0x1f840208021100e 0x7400080110a9e) (w 0x2c02980010dba 0x4402800300d6 0xe00c80150022 0xe543f480730009)) (q (w 0x1d6400a80090f32 0x5400180090032 0x160c580048017 0x1224007831d0979) (w 0x2cc40d400d802a 0x11cc0448455157e 0x3e44aa800d0c12 0x1fa410683dd00fa)))) (q (q (w 0x243ac806b000a 0x132c00080150082 0x540048799002a 0x600c80030016) (w 0xbdc124803706a5 0x42c01582f3000e 0x5400e800908ee 0x5400483310d6a)) (w 0x1b6400180190002 0x600a80030012 0x4400a8009005d 0xb80010006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2749370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4164,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R (R Z2142 u58 58) u170 170),Z3327⟩,⟨(R u76 Z187 76),(R u32 Z1515 32),Z2464,Z3813⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1765,(R u37 (R u21 Z2719 21) 37),Z4014⟩,⟨Z1001,(R u37 Z1914 37),(R u122 (R u121 Z2973 121) 122),Z4099⟩⟩,⟨⟨(R u1 Z38 1),(R Z1229 u96 96),(R (R Z2222 u105 105) u123 123),Z3496⟩,⟨(R Z405 u80 80),(R u32 (R u15 Z1561 15) 32),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3904 u8 8)⟩,⟨(R u16 (R u15 Z730 15) 16),Z1800,Z2802,Z4032⟩,⟨Z1040,(R u37 Z1970 37),(R u57 Z3111 57),(R Z4115 u48 48)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2353 u14 14) u48 48),Z3613⟩,⟨(R u76 Z486 76),Z1659,(R (R Z2642 u113 113) u123 123),(R (R Z3945 u14 14) u91 91)⟩,⟨Z899,Z1845,Z2839,Z4049⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2017,Z3211,Z4131⟩⟩,⟨⟨Z141,Z1447,Z2382,Z3689⟩,⟨(R u15 Z525 15),Z1735,Z2686,Z3984⟩,⟨Z944,(R u101 Z1890 101),Z2902,Z4080⟩,⟨(R u21 Z1131 21),Z2057,Z3296,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1191 32),Z2170,Z3353⟩,⟨Z288,Z1536,(R (R Z2483 u80 80) u108 108),Z3823⟩,⟨(R (R Z666 u69 69) u79 79),Z1773,Z2753,Z4020⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u122 (R u121 Z2977 121) 122),Z4103⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1242 57),(R u37 Z2285 37),Z3506⟩,⟨(R u1 Z414 1),Z1566,(R Z2590 u113 113),(R Z3908 u8 8)⟩,⟨(R u15 Z736 15),Z1811,Z2811,Z4037⟩,⟨(R u21 Z1050 21),(R Z1983 u167 167),(R u57 Z3124 57),Z4119⟩⟩,⟨⟨(R u1 Z103 1),(R Z1335 u89 89),Z2362,Z3637⟩,⟨Z492,(R u37 (R u1 Z1678 1) 37),(R (R Z2646 u113 113) u123 123),(R Z3950 u14 14)⟩,⟨Z906,(R Z1865 u108 108),Z2850,(R Z4054 u91 91)⟩,⟨(R u21 Z1080 21),Z2042,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4135 u48 48)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u21 Z1458 21),Z2399,Z3703⟩,⟨(R u15 Z531 15),Z1751,Z2690,Z3991⟩,⟨Z956,(R u101 Z1895 101),Z2907,Z4084⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),Z3304,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1205 u8 8),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3417⟩,⟨Z333,(R Z1548 u96 96),(R (R Z2487 u80 80) u108 108),Z3866⟩,⟨(R Z718 u80 80),Z1784,Z2767,Z4024⟩,⟨Z1022,(R u101 Z1940 101),(R u122 (R u121 Z2981 121) 122),Z4107⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1254 57),(R u101 Z2304 101),Z3524⟩,⟨(R u65 Z437 65),(R u15 Z1572 15),Z2613,(R Z3913 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1818,Z2823,(R Z4041 u48 48)⟩,⟨(R u85 Z1061 85),(R u101 Z1995 101),Z3168,Z4123⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2368,Z3645⟩,⟨(R u76 Z499 76),Z1723,Z2678,(R Z3954 u14 14)⟩,⟨Z924,(R Z1870 u108 108),Z2862,(R Z4058 u91 91)⟩,⟨(R Z1102 u150 150),Z2049,(R (R Z3258 u123 123) u125 125),(R Z4139 u48 48)⟩⟩,⟨⟨(R u76 Z176 76),(R u85 Z1481 85),Z2409,Z3749⟩,⟨(R (R Z564 u79 79) u91 91),Z1755,Z2694,Z3998⟩,⟨Z969,Z1905,Z2911,Z4088⟩,⟨(R u85 Z1156 85),Z2086,(R Z3316 u96 96),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1220,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3489⟩,⟨(R Z400 u80 80),(R u32 Z1557 32),Z2547,(R Z3899 u8 8)⟩,⟨(R Z723 u80 80),Z1791,Z2776,Z4028⟩,⟨Z1036,(R u37 Z1959 37),(R u122 Z3093 122),Z4111⟩⟩,⟨⟨(R u65 Z70 65),Z1294,Z2329,Z3551⟩,⟨Z469,(R u32 (R u16 Z1609 16) 32),Z2626,(R Z3917 u8 8)⟩,⟨Z894,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2830,Z4045⟩,⟨(R u85 Z1066 85),(R u101 Z1999 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4127⟩⟩,⟨⟨(R u65 Z128 65),(R u76 Z1434 76),Z2373,Z3665⟩,⟨Z503,Z1728,Z2682,(R Z3958 u14 14)⟩,⟨Z936,(R u37 Z1880 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4062 u91 91)⟩,⟨(R u85 Z1111 85),Z2053,(R (R Z3263 u123 123) u125 125),Z4143⟩⟩,⟨⟨(R u76 Z182 76),(R u32 Z1504 32),Z2416,Z3773⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1760,Z2699,Z4007⟩,⟨Z989,(R u37 Z1910 37),(R u57 Z2926 57),Z4092⟩,⟨(R u85 Z1166 85),Z2135,Z3321,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4165,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328⟩,⟨Z190,Z1518,Z2469,Z3816⟩,⟨Z650,Z1770,(R u37 (R u21 Z2720 21) 37),Z4016⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u122 (R u121 Z2974 121) 122),Z4100⟩⟩,⟨⟨(R u1 Z39 1),(R Z1230 u96 96),(R u37 Z2278 37),Z3500⟩,⟨Z406,(R u32 Z1562 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3905 u8 8)⟩,⟨(R u16 (R u15 Z731 15) 16),Z1801,Z2803,Z4033⟩,⟨Z1041,(R u37 Z1971 37),(R u57 Z3112 57),Z4116⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2356,Z3632⟩,⟨(R u76 Z488 76),(R u37 (R u1 Z1666 1) 37),(R Z2643 u113 113),(R Z3947 u14 14)⟩,⟨Z901,Z1847,Z2840,(R Z4051 u91 91)⟩,⟨Z1076,Z2023,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4132⟩⟩,⟨⟨Z151,(R u21 Z1449 21),Z2394,Z3690⟩,⟨Z528,Z1737,Z2687,(R Z3985 u91 91)⟩,⟨Z945,(R u101 Z1891 101),Z2903,Z4081⟩,⟨(R u21 Z1133 21),Z2058,Z3298,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1193 32),Z2188,Z3359⟩,⟨Z291,Z1543,(R (R Z2484 u80 80) u108 108),Z3824⟩,⟨(R (R Z670 u69 69) u79 79),Z1774,Z2764,Z4021⟩,⟨Z1016,(R u101 Z1937 101),(R u122 (R u121 Z2978 121) 122),Z4104⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1245 57),(R u37 Z2287 37),Z3517⟩,⟨(R u1 Z415 1),(R u15 Z1569 15),Z2594,(R (R Z3909 u8 8) u48 48)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,Z2813,Z4038⟩,⟨(R u21 Z1057 21),(R u101 Z1985 101),Z3129,Z4120⟩⟩,⟨⟨(R u1 Z104 1),Z1352,Z2365,Z3639⟩,⟨(R u76 Z496 76),(R u101 (R u65 Z1692 65) 101),Z2674,(R Z3951 u14 14)⟩,⟨Z908,(R Z1866 u108 108),Z2855,(R Z4055 u91 91)⟩,⟨(R u21 Z1081 21),Z2045,Z3245,(R Z4136 u48 48)⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1462 21),(R u15 Z2400 15),Z3742⟩,⟨Z532,Z1752,Z2691,Z3992⟩,⟨Z957,(R u101 Z1896 101),Z2908,(R Z4085 u48 48)⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),Z3307,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3418⟩,⟨Z336,Z1553,(R u57 Z2490 57),Z3868⟩,⟨(R Z719 u80 80),Z1785,Z2768,(R Z4025 u48 48)⟩,⟨Z1028,(R u101 Z1941 101),(R u122 (R u121 Z2982 121) 122),Z4108⟩⟩,⟨⟨(R u65 Z66 65),Z1256,(R u101 Z2311 101),Z3525⟩,⟨(R u65 Z443 65),(R u15 Z1573 15),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3914 u8 8)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1819,Z2824,Z4042⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),Z3178,(R Z4124 u48 48)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3651⟩,⟨(R u76 Z500 76),Z1724,Z2679,(R Z3955 u14 14)⟩,⟨Z925,(R u37 Z1873 37),Z2863,(R Z4059 u91 91)⟩,⟨(R u85 Z1104 85),Z2050,(R (R Z3259 u123 123) u125 125),(R Z4140 u48 48)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1487 85),Z2411,Z3756⟩,⟨(R u76 Z594 76),Z1756,Z2695,(R Z4000 u48 48)⟩,⟨Z972,(R u37 Z1906 37),(R u57 Z2923 57),Z4089⟩,⟨(R u85 Z1157 85),Z2117,Z3317,Z4157⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1221,(R (R Z2218 u105 105) u108 108),Z3491⟩,⟨(R Z401 u80 80),(R u32 Z1558 32),Z2548,(R Z3900 u8 8)⟩,⟨(R u16 (R u15 Z725 15) 16),Z1796,Z2777,Z4029⟩,⟨Z1037,(R u37 Z1960 37),Z3096,Z4112⟩⟩,⟨⟨(R u65 Z71 65),Z1296,Z2335,Z3559⟩,⟨Z479,(R u32 (R u16 Z1614 16) 32),Z2630,(R Z3942 u14 14)⟩,⟨Z896,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2832,Z4046⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),(R (R Z3183 u58 58) u190 190),Z4128⟩⟩,⟨⟨(R u65 Z129 65),(R u76 Z1436 76),Z2375,Z3666⟩,⟨Z504,Z1729,Z2683,(R Z3959 u14 14)⟩,⟨Z941,(R u37 Z1885 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4063 u91 91)⟩,⟨(R u85 Z1112 85),Z2054,Z3292,Z4144⟩⟩,⟨⟨(R u76 Z184 76),Z1507,Z2420,Z3774⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1761,Z2700,Z4008⟩,⟨Z990,(R u37 Z1911 37),(R u57 Z2927 57),Z4094⟩,⟨(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4166,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2161,Z3351⟩,⟨Z284,(R Z1525 u14 14),Z2475,Z3817⟩,⟨Z651,Z1771,(R u101 (R u85 Z2736 85) 101),Z4017⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R u122 (R u121 Z2975 121) 122),Z4101⟩⟩,⟨⟨(R u1 Z43 1),(R Z1232 u96 96),(R u37 Z2281 37),Z3501⟩,⟨(R u1 Z408 1),(R u32 (R u15 Z1563 15) 32),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3906 u8 8)⟩,⟨(R u16 (R u15 Z733 15) 16),Z1808,Z2804,(R Z4034 u91 91)⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u57 Z3117 57),Z4117⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2358,Z3633⟩,⟨(R u76 Z489 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),(R Z3948 u14 14)⟩,⟨Z903,Z1851,Z2841,(R Z4052 u91 91)⟩,⟨(R u21 Z1077 21),(R (R Z2033 u8 8) u48 48),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4133 u48 48)⟩⟩,⟨⟨Z157,(R u21 Z1452 21),(R u15 Z2395 15),Z3694⟩,⟨(R u15 Z529 15),Z1749,Z2688,(R Z3986 u91 91)⟩,⟨Z946,(R u101 Z1892 101),Z2904,Z4082⟩,⟨(R u21 Z1140 21),Z2060,Z3301,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1197 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412⟩,⟨(R Z296 u69 69),Z1545,(R Z2485 u80 80),Z3825⟩,⟨Z702,Z1775,Z2765,Z4022⟩,⟨Z1020,(R u101 Z1938 101),(R u122 (R u121 Z2979 121) 122),(R Z4105 u48 48)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1248 57),(R u37 Z2290 37),Z3519⟩,⟨(R u1 Z420 1),(R u15 Z1570 15),Z2606,(R Z3910 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,Z2814,Z4039⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z3158,Z4121⟩⟩,⟨⟨(R u65 Z115 65),Z1353,Z2366,Z3641⟩,⟨(R u76 Z497 76),(R u101 (R u65 Z1698 65) 101),Z2676,(R (R Z3952 u14 14) u48 48)⟩,⟨Z920,(R Z1868 u108 108),Z2856,(R (R Z4056 u48 48) u91 91)⟩,⟨(R u21 Z1083 21),Z2046,Z3247,(R Z4137 u48 48)⟩⟩,⟨⟨Z173,(R Z1470 u157 157),(R u15 Z2401 15),Z3746⟩,⟨(R u76 Z542 76),Z1753,Z2692,Z3994⟩,⟨Z959,(R u101 Z1898 101),Z2909,(R Z4086 u48 48)⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R Z3312 u96 96),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1215,(R (R Z2196 u59 59) u171 171),Z3420⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1554 32),Z2511,Z3872⟩,⟨(R Z720 u80 80),Z1787,Z2770,Z4026⟩,⟨Z1033,Z1957,Z3052,Z4109⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R u101 Z2317 101),Z3545⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3915 u8 8)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1822,Z2827,Z4043⟩,⟨(R u85 Z1064 85),(R u101 Z1997 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4125⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2370,Z3661⟩,⟨(R u76 Z501 76),Z1726,Z2680,(R Z3956 u14 14)⟩,⟨Z929,(R u37 Z1876 37),Z2875,(R Z4060 u91 91)⟩,⟨(R u85 Z1105 85),Z2051,(R (R Z3260 u123 123) u125 125),Z4141⟩⟩,⟨⟨Z180,Z1500,Z2413,Z3765⟩,⟨(R u76 Z605 76),Z1758,Z2697,Z4002⟩,⟨(R Z983 u91 91),(R u37 Z1907 37),(R u57 Z2924 57),Z4090⟩,⟨(R u85 Z1158 85),Z2122,Z3318,Z4158⟩⟩⟩,⟨⟨⟨Z35,Z1224,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3493⟩,⟨(R Z403 u80 80),(R u32 (R u15 Z1559 15) 32),Z2551,(R Z3901 u8 8)⟩,⟨(R u16 (R u15 Z727 15) 16),Z1797,Z2793,Z4030⟩,⟨Z1038,(R u37 Z1961 37),(R (R Z3103 u108 108) u123 123),Z4113⟩⟩,⟨⟨Z87,Z1305,Z2346,Z3560⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 (R u16 Z1620 16) 32),Z2639,(R Z3943 u14 14)⟩,⟨Z897,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2837,Z4047⟩,⟨(R u85 Z1069 85),Z2009,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4129⟩⟩,⟨⟨(R u65 Z130 65),(R u76 Z1440 76),Z2379,Z3668⟩,⟨Z512,Z1732,Z2684,(R Z3960 u14 14)⟩,⟨Z942,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4064 u91 91)⟩,⟨Z1129,Z2055,Z3293,Z4145⟩⟩,⟨⟨(R u76 Z185 76),(R u32 Z1511 32),Z2425,Z3810⟩,⟨(R (R u76 Z615 76) u108 108),Z1762,(R u37 (R u21 Z2710 21) 37),Z4010⟩,⟨Z992,(R u37 Z1912 37),(R u57 Z2928 57),Z4096⟩,⟨(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4167,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1187 32),(R (R Z2165 u105 105) u108 108),Z3352⟩,⟨Z287,Z1532,(R Z2482 u108 108),Z3820⟩,⟨Z654,Z1772,(R u101 (R u85 Z2742 85) 101),(R Z4018 u91 91)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u122 (R u121 Z2976 121) 122),Z4102⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1239 57),(R u37 Z2284 37),Z3505⟩,⟨(R u1 Z411 1),(R u15 Z1565 15),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3907 u8 8)⟩,⟨(R u16 (R u15 Z734 15) 16),Z1809,Z2806,Z4036⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R u57 Z3118 57),Z4118⟩⟩,⟨⟨(R u1 Z102 1),(R u122 Z1329 122),Z2359,Z3635⟩,⟨Z491,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),(R Z3949 u14 14)⟩,⟨Z904,Z1854,Z2849,(R Z4053 u91 91)⟩,⟨(R u21 Z1078 21),(R (R Z2035 u8 8) u48 48),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4134 u48 48)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),(R u21 Z1456 21),(R u15 Z2398 15),Z3696⟩,⟨(R u15 Z530 15),Z1750,Z2689,Z3989⟩,⟨Z954,(R u101 Z1894 101),Z2906,Z4083⟩,⟨(R u21 Z1141 21),(R u57 Z2067 57),Z3302,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1200 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3415⟩,⟨(R Z298 u69 69),Z1546,(R (R Z2486 u80 80) u108 108),Z3854⟩,⟨Z715,Z1782,Z2766,Z4023⟩,⟨Z1021,(R u101 Z1939 101),(R u122 (R u121 Z2980 121) 122),Z4106⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1251 57),(R Z2299 u173 173),Z3521⟩,⟨(R u65 Z434 65),Z1571,Z2610,(R Z3911 u8 8)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1817,Z2815,Z4040⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z3166,Z4122⟩⟩,⟨⟨(R u65 Z116 65),Z1358,Z2367,Z3644⟩,⟨(R u76 Z498 76),Z1712,Z2677,(R Z3953 u14 14)⟩,⟨Z923,(R Z1869 u108 108),Z2859,(R Z4057 u91 91)⟩,⟨(R u21 Z1085 21),Z2048,Z3257,(R Z4138 u48 48)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1475 85),(R u15 Z2402 15),Z3747⟩,⟨(R u76 Z547 76),Z1754,Z2693,Z3996⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),Z2910,Z4087⟩,⟨(R Z1154 u151 151),(R u57 Z2080 57),(R Z3314 u96 96),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,Z2214,Z3488⟩,⟨Z395,(R u32 (R u15 Z1556 15) 32),Z2541,(R (R Z3896 u8 8) u14 14)⟩,⟨(R Z721 u80 80),Z1788,Z2771,Z4027⟩,⟨Z1034,Z1958,(R u122 Z3091 122),Z4110⟩⟩,⟨⟨(R u65 Z69 65),Z1293,(R (R Z2325 u105 105) u125 125),Z3547⟩,⟨Z459,(R u32 Z1608 32),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3916 u8 8)⟩,⟨Z883,Z1825,Z2829,Z4044⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4126⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2371,Z3663⟩,⟨Z502,Z1727,Z2681,(R Z3957 u14 14)⟩,⟨Z934,(R u37 Z1879 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4061 u91 91)⟩,⟨(R u85 Z1106 85),Z2052,(R Z3261 u125 125),Z4142⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1501 32),Z2414,Z3769⟩,⟨(R (R u76 Z612 76) u80 80),Z1759,Z2698,Z4004⟩,⟨(R Z988 u91 91),(R u37 Z1908 37),(R u57 Z2925 57),Z4091⟩,⟨(R u85 Z1159 85),Z2124,Z3319,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1227,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3495⟩,⟨(R Z404 u80 80),(R u32 Z1560 32),Z2560,(R (R Z3902 u8 8) u91 91)⟩,⟨(R u16 (R u15 Z728 15) 16),Z1799,Z2796,Z4031⟩,⟨Z1039,(R u37 Z1969 37),(R u57 Z3106 57),Z4114⟩⟩,⟨⟨Z88,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2351 u14 14) u48 48),Z3603⟩,⟨(R (R Z481 u12 12) u14 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2641 u113 113) u123 123),(R Z3944 u14 14)⟩,⟨Z898,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2838,Z4048⟩,⟨(R u85 Z1073 85),Z2011,(R Z3208 u125 125),Z4130⟩⟩,⟨⟨Z139,(R (R Z1442 u91 91) u96 96),Z2380,Z3670⟩,⟨(R u15 Z524 15),Z1734,Z2685,Z3982⟩,⟨Z943,(R u101 Z1889 101),Z2888,Z4079⟩,⟨(R u21 Z1130 21),Z2056,Z3295,Z4146⟩⟩,⟨⟨Z186,(R u32 Z1513 32),Z2463,Z3811⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1763,(R u37 (R u21 Z2716 21) 37),Z4012⟩,⟨Z995,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4098⟩,⟨(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3325,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
