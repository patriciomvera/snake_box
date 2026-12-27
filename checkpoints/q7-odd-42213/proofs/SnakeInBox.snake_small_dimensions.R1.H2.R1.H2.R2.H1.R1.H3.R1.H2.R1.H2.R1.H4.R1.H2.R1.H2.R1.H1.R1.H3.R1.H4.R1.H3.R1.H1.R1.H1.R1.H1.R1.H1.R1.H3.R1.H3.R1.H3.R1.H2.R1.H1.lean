import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2683743 : Store4 := (node (node (node (node (node (lf 57349) (lf 876591) (lf 121510330736797) (lf 3440961)) (node (lf 86321394720901) (lf 1396149973036711974) (lf 130857454854310) (lf 3449251)) (node (lf 118207768879251) (lf 117111747289221) (lf 9445818464107209818288) (lf 11275165736)) (node (lf 6509830173) (lf 6510223437) (lf 3211535) (lf 17047683198))) (node (node (lf 2483134469) (lf 12684992653) (lf 123710025162959) (lf 3244363)) (node (lf 13892706439) (lf 136901614182553) (lf 1941739) (lf 3539327)) (node (lf 18143619768329) (lf 5436383241) (lf 17249018041) (lf 1736771)) (node (lf 319523) (lf 132506252353681) (lf 3195163) (lf 319523))) (node (node (lf 4764917767) (lf 1450033) (lf 193520556818512) (lf 3375457)) (node (lf 10134659219) (lf 8523341883) (lf 1957999) (lf 123155503644696)) (node (lf 1270064576834265106) (lf 5436448781) (lf 1720444884831944766) (lf 16107864176)) (node (lf 8412526037914533249156) (lf 122060287959238) (lf 3424553) (lf 8412526037914533249156))) (node (node (lf 2751537157) (lf 132503030833321) (lf 1603340847750594596) (lf 3506535)) (node (lf 117108525703317) (lf 175926021586976) (lf 8855513644349823500462) (lf 16644276252)) (node (lf 10403111055) (lf 7449862223) (lf 3187075) (lf 15772450916)) (node (lf 127005875298439) (lf 1008925627905638552) (lf 3506485) (lf 127005875298439)))) (node (node (node (lf 1106053) (lf 1925293) (lf 53332690034775) (lf 3547567)) (node (lf 112710479126669) (lf 105015777091751) (lf 132506789404901) (lf 3391869)) (node (lf 100615582834823) (lf 6912925767) (lf 1007699) (lf 14228553780)) (node (lf 6509830161) (lf 53331750395921) (lf 3227925) (lf 6509830161))) (node (node (lf 78582687194285503361908741) (lf 3288719399) (lf 15101321423) (lf 3359055)) (node (lf 82208726765350394861289480) (lf 4228341787) (lf 62129722662989) (lf 100065222246416)) (node (lf 1261021641035644936) (lf 180325276221448) (lf 1007707) (lf 15435874371)) (node (lf 1351717) (lf 5839151123) (lf 3391773) (lf 1351717))) (node (node (lf 13355786375) (lf 3288703017) (lf 193520556703776) (lf 3490145)) (node (lf 29138736029715) (lf 69823216705591) (lf 69826572574799) (lf 16644243480)) (node (lf 12550627475) (lf 14027432133) (lf 140754603065534) (lf 126458199326806)) (node (lf 30239321546759) (lf 122060220711062) (lf 3162411) (lf 30239321546759))) (node (node (lf 79790579942186610048679940) (lf 3959857203) (lf 1892455) (lf 3211631)) (node (lf 1237015) (lf 175926021586976) (lf 62129856946225) (lf 1736739)) (node (lf 14966513807) (lf 14966989007) (lf 3260675) (lf 15435915366)) (node (lf 1384489) (lf 6376087635) (lf 3424567) (lf 1384489)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 69825498701903) (lf 3375433)) (node (lf 918828892453707908) (lf 104465954168998) (lf 132506789388457) (lf 3506557)) (node (lf 14429642899) (lf 127008023109831) (lf 679987) (lf 14228570166)) (node (lf 10805780625) (lf 62128917192721) (lf 3277079) (lf 10805780625))) (node (node (lf 13221568645) (lf 7449468967) (lf 17114587355) (lf 3424599)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 7315693645) (lf 125353990062096)) (node (lf 7969714099905612644488) (lf 1695949) (lf 25502367852) (lf 2031811)) (node (lf 55528894308389) (lf 52232641372183) (lf 3227941) (lf 55528894308389))) (node (node (lf 13356032135) (lf 3288670225) (lf 9445746397716005191840) (lf 3391845)) (node (lf 29138736029701) (lf 140200551866551) (lf 110621361578709332567638062) (lf 10469531676)) (node (lf 1286173) (lf 13758931085) (lf 141304358969585) (lf 125359358771296)) (node (lf 56628540137479) (lf 136904298930391) (lf 3309867) (lf 56628540137479))) (node (node (lf 84122371432581) (lf 92484965266054652776169490) (lf 1612349146651181094) (lf 3408241)) (node (lf 47830433718279) (lf 680003) (lf 1657386792661942320) (lf 16107462768)) (node (lf 999903581619568782) (lf 16040714439) (lf 3416479) (lf 16107044971)) (node (lf 1333091880732508168) (lf 14967070875) (lf 3359035) (lf 1333091880732508168)))) (node (node (node (lf 1089541) (lf 12685025453) (lf 12913288357382577635406) (lf 3490121)) (node (lf 113809185431687) (lf 101717107875993) (lf 893035) (lf 3408255)) (node (lf 14429905047) (lf 963883583311200390) (lf 2039989) (lf 12214689846)) (node (lf 123705863938201) (lf 132505178595473) (lf 3424537) (lf 123705863938201))) (node (node (lf 1543577607) (lf 12819226791) (lf 17114587343) (lf 3391835)) (node (lf 1204243) (lf 103916332548252) (lf 132507057823917) (lf 92369177608216)) (node (lf 7969822190145161560200) (lf 1053962173398220994) (lf 2089087) (lf 15302557796)) (node (lf 88255274378863047984037892) (lf 1540282755446259734) (lf 3309863) (lf 88255274378863047984037892))) (node (node (lf 22541666164743) (lf 97318524493969) (lf 6913040483) (lf 3359079)) (node (lf 86321931657363) (lf 17114325175) (lf 140203907735759) (lf 125354795368476)) (node (lf 1279039888305586188) (lf 6376005711) (lf 141304291852528) (lf 16644833376)) (node (lf 100617059377319) (lf 123709622493337) (lf 3375413) (lf 100617059377319))) (node (node (lf 756688309476966532) (lf 1387137825643986964) (lf 131407277777095) (lf 3359091)) (node (lf 10256632912558071889926) (lf 6778626117) (lf 141303419314353) (lf 14228455464)) (node (lf 18143888220177) (lf 1712209) (lf 3547567) (lf 17046683755)) (node (lf 8560118009301034123428) (lf 121510733455517) (lf 3277119) (lf 8560118009301034123428))))) (node (node (node (node (lf 155653) (lf 10994736881380318609442) (lf 1008927827197264028) (lf 3473729)) (node (lf 95117487743109) (lf 1396149973036711958) (lf 1071984270166769830) (lf 3187075)) (node (lf 10268893319) (lf 1630279) (lf 9445818464106941382832) (lf 131952670539816)) (node (lf 2214797329) (lf 7583965261) (lf 3457297) (lf 2214797329))) (node (node (lf 2483200005) (lf 15906349229) (lf 140202833862871) (lf 3293515)) (node (lf 13892968591) (lf 1116994424628740264) (lf 1958123) (lf 83572547584016)) (node (lf 18143619751945) (lf 180325276237892) (lf 16711884985) (lf 1736899)) (node (lf 417827) (lf 1080987069898670284) (lf 3244315) (lf 417827))) (node (node (lf 4765048839) (lf 3288719401) (lf 193520556818464) (lf 3408225)) (node (lf 84672462880915) (lf 4228309039) (lf 69826572574823) (lf 126454038577176)) (node (lf 10537361555) (lf 7315497029) (lf 1720444884026638398) (lf 2031828)) (node (lf 1368103) (lf 999917878962077846) (lf 3457321) (lf 1368103))) (node (node (lf 1677860873) (lf 132503030833297) (lf 1603336999258325028) (lf 3539303)) (node (lf 117108257235077) (lf 21475344432) (lf 9372026984762365821102) (lf 139648446742556)) (node (lf 12819062935) (lf 7449731087) (lf 3195139) (lf 131956697071716)) (node (lf 6715398561535624495238) (lf 1117012018962530456) (lf 3522869) (lf 6715398561535624495238)))) (node (node (node (lf 1204357) (lf 1925295) (lf 69825498701915) (lf 3178821)) (node (lf 112711552868493) (lf 105015777091735) (lf 136905372803303) (lf 3416479)) (node (lf 118207768879239) (lf 5839052807) (lf 1007667) (lf 123157382692916)) (node (lf 10805813401) (lf 7584096337) (lf 3293461) (lf 10805813401))) (node (node (lf 9463472261) (lf 4228259887) (lf 17114603743) (lf 3178833)) (node (lf 82209907429036952849072136) (lf 8254873627) (lf 62129722662957) (lf 14228258832)) (node (lf 1261025489527685128) (lf 647245) (lf 1007675) (lf 16107044931)) (node (lf 29140078370853) (lf 119311307415701) (lf 3490077) (lf 29140078370853))) (node (node (lf 13355835527) (lf 62125695672361) (lf 141302345474257) (lf 3514795)) (node (lf 29139004465171) (lf 69823216672815) (lf 69826572574767) (lf 139648178307096)) (node (lf 14698111123) (lf 14832771277) (lf 140754602934462) (lf 131955757547606)) (node (lf 56628540153895) (lf 123709622509781) (lf 3195179) (lf 56628540153895))) (node (node (lf 84122371432583) (lf 3557187603) (lf 61029808365607) (lf 3285391)) (node (lf 30238247673875) (lf 21475229728) (lf 1657386792662171728) (lf 1736867)) (node (lf 855771900466610318) (lf 16040730831) (lf 3293443) (lf 131956831289446)) (node (lf 26940786663461) (lf 6376087579) (lf 3473719) (lf 26940786663461)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 69825364451415) (lf 3408201)) (node (lf 1171471) (lf 104465954168982) (lf 136905372803241) (lf 3539325)) (node (lf 118209782145171) (lf 127007486173319) (lf 1666398938913718322) (lf 117659958689846)) (node (lf 15100813465) (lf 101553901350691461298487312) (lf 3326231) (lf 15100813465))) (node (node (lf 13221601413) (lf 4228243471) (lf 140202699579599) (lf 3473751)) (node (lf 7674638256168252850316) (lf 12819325083) (lf 7315693613) (lf 131951059927056)) (node (lf 7969822190145161576596) (lf 1679555) (lf 25502367852) (lf 17046683715)) (node (lf 55528088969221) (lf 1540282755446358086) (lf 3309861) (lf 55528088969221))) (node (node (lf 7305658333200028598407) (lf 7583703081) (lf 9445746397716005126304) (lf 3424613)) (node (lf 29139004465157) (lf 17114325179) (lf 110621361574202983892762670) (lf 14228357148)) (node (lf 10477894764999764770828) (lf 15906480269) (lf 141304358969569) (lf 126458870415456)) (node (lf 88858040197222780681601030) (lf 123709622509721) (lf 3326251) (lf 88858040197222780681601030))) (node (node (lf 92918464454789) (lf 1482805) (lf 1612345298024710182) (lf 3457393)) (node (lf 47832447000599) (lf 811075) (lf 1657386792527724592) (lf 2031651)) (node (lf 999903581619536014) (lf 13893165199) (lf 3449251) (lf 16108052592)) (node (lf 1333091880732491784) (lf 122060556427418) (lf 3391803) (lf 1333091880732491784)))) (node (node (node (lf 872488965) (lf 15906250925) (lf 123710025195735) (lf 3539273)) (node (lf 11745239183) (lf 136901614297257) (lf 909419) (lf 3441023)) (node (lf 1253401) (lf 1035941177349128326) (lf 1876181) (lf 131953610063926)) (node (lf 123705863938193) (lf 132506252353741) (lf 3473689) (lf 123705863938193))) (node (node (lf 2617319431) (lf 12819226767) (lf 9371954918371161194702) (lf 3211615)) (node (lf 1543675923) (lf 103915929829532) (lf 132507057627309) (lf 100065759117336)) (node (lf 1269787) (lf 1679437) (lf 69826438225983) (lf 15436775526)) (node (lf 95119098552453) (lf 12617996332616565440534) (lf 3326247) (lf 95119098552453))) (node (node (lf 1677795335) (lf 132503030849705) (lf 1876069) (lf 3408231)) (node (lf 117108257235091) (lf 17114325167) (lf 140203907735727) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 7449747535) (lf 141304291852512) (lf 139653010145376)) (node (lf 127005338443943) (lf 136903762026649) (lf 3391797) (lf 127005338443943))) (node (node (lf 1155085) (lf 169328347742228) (lf 128108608413863) (lf 3391859)) (node (lf 10256777027746147745798) (lf 6778560517) (lf 9445818464107210014928) (lf 117659019165736)) (node (lf 2214830105) (lf 6510223439) (lf 3383707) (lf 17047576702)) (node (lf 8560081976655523119240) (lf 123709890928845) (lf 3350935) (lf 8560081976655523119240))))) (node (node (node (node (lf 155655) (lf 1433773) (lf 995415378645057692) (lf 3506497)) (node (lf 112709673787525) (lf 1396146124410372118) (lf 127558852591782) (lf 3219847)) (node (lf 12282175639) (lf 5839118407) (lf 9445818463007429755056) (lf 16644374568)) (node (lf 53328528744465) (lf 5436448785) (lf 3490067) (lf 53328528744465))) (node (node (lf 4630683653) (lf 15906218125) (lf 15101321431) (lf 3342667)) (node (lf 44532435656713) (lf 1116994424494424216) (lf 1941613) (lf 85771570872336)) (node (lf 10330320810210796666888) (lf 180324605132808) (lf 1153058409375531192) (lf 15033983072)) (node (lf 1351843) (lf 1080978823360118928) (lf 3277083) (lf 1351843))) (node (node (lf 10134560903) (lf 3288719377) (lf 1585320401457250336) (lf 3440993)) (node (lf 1220629) (lf 8523341879) (lf 62129856897103) (lf 10201423896)) (node (lf 12550643867) (lf 7315496973) (lf 141304358887615) (lf 17047388286)) (node (lf 30239724216359) (lf 122060287959190) (lf 3506473) (lf 30239724216359))) (node (node (lf 2751602697) (lf 132503030800529) (lf 1603340847750348836) (lf 3178861)) (node (lf 117108525670533) (lf 21475344416) (lf 9372022478413690945710) (lf 11275624488)) (node (lf 14966546575) (lf 100949364644900102929432590) (lf 3227907) (lf 16644866148)) (node (lf 8486285992611741450374) (lf 1117015867454570648) (lf 3359031) (lf 8486285992611741450374)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 53332690001999) (lf 3227973)) (node (lf 112710479093893) (lf 101717107859607) (lf 132506789404841) (lf 3441021)) (node (lf 118209782161559) (lf 56630687948871) (lf 811091) (lf 16644472884)) (node (lf 10805813393) (lf 6510223377) (lf 3326229) (lf 10805813393))) (node (node (lf 10000343173) (lf 7449485359) (lf 140202699612375) (lf 3359063)) (node (lf 82209907429036952849055752) (lf 11585104751532957909018) (lf 7584194637) (lf 117657408552976)) (node (lf 1261025489527668744) (lf 745549) (lf 8523833435) (lf 16107724912)) (node (lf 55528357437477) (lf 990910679573102740) (lf 3522845) (lf 55528357437477))) (node (node (lf 11208417415) (lf 3288702993) (lf 9445746397716005191888) (lf 3539297)) (node (lf 15944596496389) (lf 11732696719070832541742) (lf 69826438291535) (lf 92369446043676)) (node (lf 14698373275) (lf 15906513101) (lf 1153061708313116862) (lf 16644751446)) (node (lf 56627600613383) (lf 136903762043093) (lf 3244331) (lf 56627600613383))) (node (node (lf 92918464454791) (lf 3959873587) (lf 61029808136231) (lf 3342703)) (node (lf 47830433718291) (lf 565315) (lf 1657386792662171696) (lf 15033720928)) (node (lf 999887088542466190) (lf 14027448463) (lf 3326211) (lf 16644882534)) (node (lf 1333091880732508196) (lf 8255135771) (lf 3506487) (lf 1333091880732508196)))) (node (node (node (lf 1597587) (lf 7315234853) (lf 69825364418639) (lf 3424585)) (node (lf 1216014783430647814) (lf 101167352037526) (lf 1117020816129425576) (lf 3359103)) (node (lf 12282159239) (lf 127008023044231) (lf 2040037) (lf 123157516910646)) (node (lf 15100813457) (lf 132506252353743) (lf 3375385) (lf 15100813457))) (node (node (lf 7231862348606289805445) (lf 7449600047) (lf 14967038159) (lf 3490135)) (node (lf 7674638256168252850312) (lf 104466222637210) (lf 7315497005) (lf 16644177936)) (node (lf 7969822186296669536392) (lf 1794255) (lf 3113082) (lf 14363033686)) (node (lf 55528894341157) (lf 1540282755446358038) (lf 3211559) (lf 55528894341157))) (node (node (lf 1122313) (lf 7583703057) (lf 9445746397715736690848) (lf 3457381)) (node (lf 10182728842672787832836) (lf 12819292335) (lf 140203907735783) (lf 117658213859356)) (node (lf 1279039888305635348) (lf 8707854109071898083468) (lf 141304358904033) (lf 15033262176)) (node (lf 88859811084653856798556166) (lf 136903762043033) (lf 3211569) (lf 88859811084653856798556166))) (node (node (lf 92919001325701) (lf 169328347856932) (lf 1612349146650951718) (lf 3482023)) (node (lf 47832446984211) (lf 1630403) (lf 141303419363537) (lf 2031779)) (node (lf 999903581216882830) (lf 16040714383) (lf 3457285) (lf 2031723)) (node (lf 101716705222823) (lf 123709890978005) (lf 3522875) (lf 101716705222823)))) (node (node (node (lf 1409359877) (lf 12684992677) (lf 140202833862875) (lf 3162443)) (node (lf 13892722831) (lf 136901614297241) (lf 876643) (lf 3473791)) (node (lf 18143619768341) (lf 1035945575395639430) (lf 1745077) (lf 16644489270)) (node (lf 123705863905425) (lf 123709085556881) (lf 3490073) (lf 123705863905425))) (node (node (lf 4764803079) (lf 16040583343) (lf 1843297) (lf 3293535)) (node (lf 1812127763) (lf 1564735) (lf 1080994218402152620) (lf 14228324376)) (node (lf 1270046982634954770) (lf 5436448837) (lf 1720444884832075870) (lf 1736811)) (node (lf 125905692598437) (lf 122610110881991) (lf 3375401) (lf 125905692598437))) (node (node (lf 22541666164741) (lf 132503030849681) (lf 55531981545509) (lf 3424615)) (node (lf 117108525670547) (lf 1144019321196298414) (lf 140203773452495) (lf 10469859356)) (node (lf 8117414157133615939732) (lf 6375989319) (lf 141303889133792) (lf 126459138850916)) (node (lf 100616656707719) (lf 136904298930329) (lf 3424565) (lf 100616656707719))) (node (node (lf 42333143965709) (lf 1499191) (lf 131407143297191) (lf 3424627)) (node (lf 10256777044238822162438) (lf 11953940561512599404548) (lf 9445818464107210014896) (lf 123156577386536)) (node (lf 53328528777241) (lf 7583965263) (lf 3211529) (lf 16644964464)) (node (lf 8560118009301034123400) (lf 123709890928797) (lf 3375425) (lf 8560118009301034123400))))) (node (node (node (node (lf 9518817198302440767492) (lf 1532077) (lf 1826911) (lf 3522881)) (node (lf 95118293082253) (lf 11437260579116744491030) (lf 130857387475110) (lf 3375485)) (node (lf 14429659287) (lf 6912860231) (lf 1007715) (lf 139649252048936)) (node (lf 6509830169) (lf 62128917192781) (lf 3178773) (lf 6509830169))) (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 140202833862863) (lf 3391821)) (node (lf 44533509398537) (lf 4228341811) (lf 7584194661) (lf 92368640737296)) (node (lf 1261025489527685140) (lf 180325276237832) (lf 1040507) (lf 15302418532)) (node (lf 1368227) (lf 6107619411) (lf 3293467) (lf 1368227))) (node (node (lf 11208302727) (lf 7583703087) (lf 1585320401457250336) (lf 3473761)) (node (lf 15944596496403) (lf 8523341871) (lf 62129856897071) (lf 131951596797976)) (node (lf 14698127515) (lf 12249124497688531337228) (lf 140754603065566) (lf 123159664394326)) (node (lf 56628003282983) (lf 118761685827734) (lf 3522857) (lf 56628003282983))) (node (node (lf 2751668233) (lf 3691421747) (lf 1062977070777794724) (lf 3309933)) (node (lf 7822230220957683957892) (lf 175926021586976) (lf 1974385) (lf 12215148598)) (node (lf 12819030159) (lf 14027448519) (lf 3252619) (lf 139653278580836)) (node (lf 8486322024707295297670) (lf 1117015867454554264) (lf 3408183) (lf 8486322024707295297670)))) (node (node (node (lf 1204359) (lf 1417261) (lf 69825498701911) (lf 3342661)) (node (lf 112711552966797) (lf 855785096552431766) (lf 136904835915945) (lf 3473789)) (node (lf 12282159251) (lf 56630687883271) (lf 811059) (lf 139650057355316)) (node (lf 15100813469) (lf 7583965201) (lf 3211543) (lf 15100813469))) (node (node (lf 11074084997) (lf 4228243495) (lf 14967070935) (lf 3408215)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 7584194605) (lf 123154966773776)) (node (lf 6789122479188201341064) (lf 12175328519692063703106) (lf 8523833403) (lf 2031683)) (node (lf 29139809902597) (lf 1761367) (lf 3178789) (lf 29139809902597))) (node (node (lf 13355901063) (lf 7583703085) (lf 8302034753247350751392) (lf 3375461)) (node (lf 29139004497941) (lf 12819325111) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 981886983818403986) (lf 15906480325) (lf 140203706269886) (lf 139652339056726)) (node (lf 56628540203047) (lf 119311441764505) (lf 3260715) (lf 56628540203047))) (node (node (lf 92919001325703) (lf 3691405331) (lf 1612349146651181126) (lf 3375473)) (node (lf 30238247673863) (lf 581699) (lf 13577312605488510795824) (lf 15302156388)) (node (lf 999903581619568790) (lf 14966972615) (lf 3350935) (lf 139653412798566)) (node (lf 1333088032240467976) (lf 12765696389844703002650) (lf 3522871) (lf 1333088032240467976)))) (node (node (node (lf 873787397950718084) (lf 7315234829) (lf 12913288357932669026382) (lf 3457353)) (node (lf 9731956871) (lf 104465886920854) (lf 1117024664621449384) (lf 3383707)) (node (lf 14429642887) (lf 1035945575865442498) (lf 2040021) (lf 126456051843126)) (node (lf 88521223381137) (lf 123709085573265) (lf 3408153) (lf 88521223381137))) (node (node (lf 1105927) (lf 11879702695) (lf 17114587351) (lf 3539287)) (node (lf 7674638256168252833928) (lf 103916332548268) (lf 110016382146554406048989228) (lf 85772107743256)) (node (lf 7969822190145161576584) (lf 1925327) (lf 3113068) (lf 15034122336)) (node (lf 55528894275589) (lf 1540278906820018198) (lf 3227943) (lf 55528894275589))) (node (node (lf 13745036271623) (lf 91882494582086001678942224) (lf 9445746396616225063072) (lf 3539301)) (node (lf 10182836931262867980292) (lf 140200551833775) (lf 132507192058063) (lf 123155772080156)) (node (lf 1279039888305635340) (lf 1695823) (lf 141303956250849) (lf 131956428636256)) (node (lf 88859811120685952352403462) (lf 136904298930389) (lf 3227955) (lf 88859811120685952352403462))) (node (node (lf 92919001391241) (lf 169328347856916) (lf 13208364209366475784230) (lf 3539313)) (node (lf 47832446984199) (lf 1613893) (lf 141303419363505) (lf 13087604776)) (node (lf 1318945) (lf 8781650092566125265038) (lf 3514795) (lf 2031851)) (node (lf 128105521160359) (lf 123709890977949) (lf 3211583) (lf 128105521160359)))) (node (node (node (lf 4630585349) (lf 11611185293) (lf 15101321435) (lf 3195211)) (node (lf 11745222791) (lf 136901614280857) (lf 1007723) (lf 3506559)) (node (lf 13745439023113) (lf 4765294601) (lf 17249018073) (lf 139650191573046)) (node (lf 303139) (lf 132505178579089) (lf 3522841) (lf 303139))) (node (node (lf 2617434119) (lf 16040452239) (lf 53332689952801) (lf 3318163)) (node (lf 82814444134824463330082835) (lf 4228341815) (lf 1067481769849749676) (lf 117657945423896)) (node (lf 1270064574820999186) (lf 7315529805) (lf 1720444884832075838) (lf 1925332)) (node (lf 6641602578041397330052) (lf 119311441649815) (lf 3408169) (lf 6641602578041397330052))) (node (node (lf 1677795333) (lf 97318390276241) (lf 1603340847750594628) (lf 3457383)) (node (lf 86321931657349) (lf 4228259873) (lf 140203773452463) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 5302181903) (lf 3162371) (lf 15301697636)) (node (lf 127005875314855) (lf 1117015867454570708) (lf 3473717) (lf 127005875314855))) (node (node (lf 9887797121270329483268) (lf 34638307581975) (lf 130857454854342) (lf 3252619)) (node (lf 10268893331) (lf 125908377247941) (lf 8892402629997261095088) (lf 125355600674856)) (node (lf 2214830097) (lf 62128917192783) (lf 3293453) (lf 139654083887216)) (node (lf 8560118009301034107016) (lf 123709890863261) (lf 3408193) (lf 8560118009301034107016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19123c1c3090765 0x1e1e2cc87858d02 0x15023c4c5270a81 0x1a2c328478b8a12) (w 0xee23c6c6710ca3 0x1e3e2ca857b0c5a 0x10cc1e047918256 0x1e4e34b862c8867)) (q (w 0xc2419283b90c22 0x1e5e34b85e48f2b 0x1a2c34447998b2a 0x14c43cec6430f37) (w 0x1e8607981268f3f 0x16523d1c4c30a7d 0xa0a3d2c3b50f26 0x1a6c2f685410a16))) (q (q (w 0x18c431a85730aee 0x1ad412887048f4f 0xed23d4c06b00de 0x99c14147ab8a22) (w 0x1ebe08383c48f5b 0x5a3d8c6970d29 0x2043d9c0ff0206 0x1ede3cd86708f6b)) (q (w 0x9da3dcc4eb0a62 0x1ef628887bb819e 0x16a23dfc45908dd 0x1f0e32187c18d16) (w 0x16a43e2c68b0bfd 0x1f1e342861e8b53 0x1a543e4c6970c81 0x144a3e6c4470f97)))) (q (q (q (w 0x177233cc57b0cf2 0x19d431947cf8d02 0x1e5c2ec47d18cbe 0x1f5628684628fa7) (w 0x18b23ebc2d90525 0x1f661d987c98f92 0x18143edc64b0c91 0x176a3efc4470fbb)) (q (w 0xaac0a047e18f8a 0x10941e242ab87da 0x1f8e284853c87db 0xb142a047e58766) (w 0x1fa634b85fc8fcf 0x1a1a2d0c6850b41 0x163c07c47eb8d2e 0x163e3cb85fc81f3))) (q (q (w 0x5b23f6c18b02d5 0x1a5c33747ef8316 0x16aa3f9c6590fe3 0x1e3427945ab8aee) (w 0x174431f86228f1b 0x1f923fac203065e 0x174a1afc35f06c6 0xeca1b1c2030ade)) (q (w 0x143c23145d38f16 0x1fde21b87ae8fcb 0x176a2c9c56f0b25 0x1cc400b47f98d16) (w 0x192c2f047318dea 0xb46168820c8ff7 0x4c23f4c7e90d29 0x1a5c32c47fd8332))))) (q (q (q (q (w 0x80a400c64f0fff 0x10ac22a45d18ba2 0x1fc434a48038326 0xdc427247f189e2) (w 0x201e3c583b4900b 0x1b9e0d382950dcd 0xa12404c58f05c9 0x1a32405c57b0bca)) (q (w 0x203613b87cf8f9e 0x1a32407c0cf0a6a 0x1f3c29a48118d02 0x14d240ac27b1027) (w 0x1a1a40bc5270d1a 0xb1429a82810f2e 0xa7c38448198a4e 0x36400b481b8d7a))) (q (q (w 0x2024140481d81be 0x1f14344481f858a 0x16fa410c2e50f8b 0x7b4411c5db0d16) (w 0x20960d8825304ea 0x209e355825505d5 0x1a4a1f8c3f10875 0x60440f443b8af2)) (q (w 0xcbc3e386689053 0x18d42e9482b899e 0x17b42b985770d36 0xb1420782810bd2) (w 0x20b634086308ba7 0x1f9c417c3b30d36 0x103c2e9850b0a22 0x20c634086148ba7)))) (q (q (q (w 0x20ce19386458c8a 0x10ec2994835888e 0x1a042f4443b8bde 0x185419345e98d36) (w 0x19fc2b246158ae6 0x170241bc0070b9a 0x1e7c22048398d02 0x15c434485348f3f)) (q (w 0x20f63ce85349077 0x99c13a483f8892 0x210e28384609083 0xa02422c40f0765) (w 0x6c4231484784ce 0x5b415982dc9093 0x15bc2b642dd82e6 0x15be28b86bc8adb))) (q (q (w 0x18d2425c7930d0d 0x21362f686358c96 0x211a427c1b103d9 0x1e742244851858a) (w 0x215621b854690a7 0x215e22187dd05c9 0x14d23ecc7d90885 0x1f8417248599042)) (q (w 0x112242ec27710b7 0x21860c3885f8716 0x13f41b384bb0671 0x110a431c2f50a06) (w 0xa242a44865907a 0x140c10d84fa8513 0x14941de85468437 0x219e28b8734877b)))))) (q (q (q (q (q (w 0x86c25f486990aa 0xdbc18c421b89f6 0xbd4436c54710d7 0x78a437c3af00a2) (w 0x21ba438c23703ea 0x21a623e886908fa 0xbac437c7c50a65 0x99c0c3881e90e7)) (q (w 0x171412981f090eb 0xe2c19386190aee 0x2134142487780ce 0x3cc13383b910f3) (w 0x1c6a43ec40f10f7 0x12bc299487f8ba6 0x171432586189103 0x7c4441c3270c33))) (q (q (w 0x221e2748532910b 0xf122cfc5790b3d 0x129c4394889885e 0x19c30a488b84a6) (w 0x9041bc82eb0c02 0x13ee18184fd09f6 0x184c30ac067064d 0x1a24281857106f2)) (q (w 0x129443985330482 0xc0c445874109f6 0x1c44133881e89f7 0x61c27d86f903be) (w 0x149c23e847b0386 0xe461c8844689f7 0x1ce2441c88303dd 0x1464384851509f6)))) (q (q (q (w 0x15bc28b87450a2e 0x159400344fb90d2 0xd3425f45658ace 0x5ba25fc4fd0a06) (w 0x19c1924567828a 0x222e1b1866c90d3 0x22361bc84a509fd 0x17021a1c3430a61)) (q (w 0x15e42e347858f0a 0x17be2bc85ee8b8f 0x223e033838b064d 0x80a2f1c5790bc5) (w 0x19142244837906e 0x17362e682028c8b 0xcba448c50708bd 0x1f1429b46218c42))) (q (q (w 0x19ce33a86729127 0x101c2a748958c8e 0x22660a383f2912f 0x1a2c2cb489b8862) (w 0x1944309489d8bb6 0x213e129884e913f 0x181c27985790ced 0x185e33a86168af3)) (q (w 0x59405748a18b36 0x4b43c384489147 0x15842af8006914b 0x158633a85c28abf) (w 0x5f422148a78b36 0x21e643c83b69153 0x153a455c0f304ce 0x225c22148ad85b2))))) (q (q (q (q (w 0xbac30285770c92 0x225e218854e8aef 0x1662457c0ef0255 0x22c630085998d02) (w 0xc0c43b48b3824e 0x21c60d3887090ef 0x222a45ac2f50631 0x150411a84cf0582)) (q (w 0x227413c488b8a7a 0x17c09648b7825a 0x220e0d888829173 0x22ee1db85110509) (w 0x22ea45ec511076d 0x4aa45dc5e50c5a 0x22c409548bf80ce 0xb1442c48b185d6))) (q (q (w 0x145439c48c18a4e 0x1d0429984a71187 0x1d142bd85510d0e 0x3cc43e85091176) (w 0x70c43b487d9156 0x1c440ef86f90ade 0x146438484fb10fa 0x22ae18181c30ade)) (q (w 0x4b2462c5210525 0xaf446248c781a2 0x15443a287891193 0x90444648cb8e82) (w 0x1a1c17584470a66 0x232a446c5fd0c82 0x18b434a83b901d2 0x149c207888d0af6)))) (q (q (q (w 0x1d042a88745030e 0xc0c43e87111156 0x15bc23e847b0386 0x15ee27d85190e12) (w 0x14541bc88830e71 0x7ba316c30309fe 0x3a4464487d8362 0x165c2ff812b05ca)) (q (w 0x129429986890ae2 0x15443a2852700ce 0x170443e88c29107 0x90417586010ae6) (w 0x21d438888830c5a 0x1d042a88745030e 0x11ec0e1806710ee 0x1464384856f08fa))) (q (q (w 0x202442344fb89f6 0x10dc2a782bd0ae7 0x21d439a8745030e 0x13ec37c81df0e22) (w 0x11f40e187090af6 0x57227dc5190ade 0x21c059457b8286 0x18b628585348b83)) (q (w 0x176c344887584ee 0x176e32185718ae2 0x1a262ce87fb04ed 0x1f2422347fb824e) (w 0x228409548778772 0x223613180b29107 0x374450c1430185 0x2326169854e9157))))))) (q (q (q (q (q (q (w 0x21d227dc51709f5 0x2c243ac6910bc2 0x1a5c2de48cb80e2 0x21fe43f874a919b) (w 0xb7403b87b50161 0x70c2e9871085bb 0xb7435647b58606 0xb760c081890daa)) (q (w 0x95435680770169 0xb7616e82e90482 0x17f416e8177103d 0xb1442885e50d2e) (w 0x69c3da871304ce 0xc641b9836706de 0x21fc29c805105ea 0x20a216ec1c30606))) (q (q (w 0x62c09945e584ce 0x70c2e946ad903a 0x145c39a87450606 0x1ab42f286d28ba7) (w 0x69c0e18745020e 0x148428b805105ea 0x1c4427d85d30a3e 0x60442c45d38a2e)) (q (w 0x1ab440ec6d30bcb 0x148428f8517057a 0x149c3a246ad85ea 0x145c08288c50d5a) (w 0x207e42d82748d5b 0x174a414c4a70a61 0x13ec02881a70d5a 0x1ab613388188ba7)))) (q (q (q (w 0x112242cc18110c9 0x216e325838d0c92 0x21fe12882eb0c0a 0x18ea462c7c90881) (w 0x106620c832f0f8e 0xada3e3c0811195 0x50c0b642b18562 0xdcc3e380170f66)) (q (w 0x1ece17a836f06ce 0x1924325860505d5 0x94417546498892 0xa1c42683b69197) (w 0xbd41b98318850f 0x1ecc355484d80a2 0x5dc0c081890da6 0x1aac12a8576919f))) (q (q (w 0x17f441345778322 0x22ec0a786970f66 0x5cc0b880e901fe 0x233c2b982bd0aee) (w 0x145c3a08319066a 0xbd418181a70386 0x11f442688c900a2 0x15de2e9855109f6)) (q (w 0x1c443d9c1050fad 0x15dc29084fb0a2e 0x1a3a290c8670ba6 0x142c2e185330cea) (w 0x15de2538825109e 0x14417a886b0a41 0x170e1ea87f68a43 0x148627d85d30a42))))) (q (q (q (q (w 0x14842e9c5170e11 0x81c15d45218a32 0xb743a242b98572 0x1440d381e30e12) (w 0xdbc1b385470436 0xf5418c83370662 0x146428b85250a2a 0xbd40d381e30542)) (q (w 0x13ec23e847b00a2 0x143442242bb8a42 0x1a04327863108c2 0xb7634a869b0d2e) (w 0xaf4318c1050525 0x6c429382dd0a82 0x1d0437c840f094e 0x1c2439a87390e8a))) (q (q (w 0xdbc1b385470436 0xf5418c83370662 0x145c29285150a32 0xbd418181df053a) (w 0x13ec23e847b00a2 0x149c3f3421b8a42 0x1ed218cc40f05bb 0x15dc3a043378a2e)) (q (w 0x206c28a84bf0e72 0xcdc39a83d50a4a 0x1d1428b811b0386 0x8e42a485170df2) (w 0x814105823703b6 0x13ec290821b0576 0x1dfa0edc47b08fa 0x99c1028825097e)))) (q (q (q (w 0x1c7c0f187070ece 0xa8443885150e1e 0xf742928519053a 0x69c0e1875b0ef6) (w 0x82e1de886c840b 0xa840f1421b85ea 0x152411c821b053a 0x78e02881a7040a)) (q (w 0x151a102c7d304ed 0x1c2a10dc47d0856 0x1b0438a874710f6 0x70c2a384070436) (w 0x11f40ed85190606 0x8de40685328437 0xa2423e88550435 0x14417a820b08fa))) (q (q (w 0x1d12105c47d08f6 0x78c105821b8a2e 0x78e23d847d03b6 0x1774340868d0a6d) (w 0xa2617b83ac8417 0xbaa15dc8b305d5 0x145c39b433782f6 0x78c10d8553077b)) (q (w 0xa7431841e383b6 0x11f6287846088f7 0xd36281834d09f9 0x11ba25fc06703e1) (w 0xc9a27dc3b70a1a 0x26c05a44fd871e 0x15de261853c8a43 0x194a2eec7f10a79)))))) (q (q (q (q (q (w 0x152a318c5331022 0x1fac32c46958856 0x116425384710a66 0x13c02882948e0f) (w 0x1c3e44f83248e17 0x7923a3c50d08e5 0x11c09b47678472 0xa4c38587668ef7)) (q (w 0x1d9e08683c7052a 0x1c1e29384c30e0d 0x194a3dac50708dd 0x101c22a46538d02) (w 0x177629385dc8fa7 0x115232fc6750cbd 0x109422a47eb872a 0x1d9c08686e68fe3))) (q (q (w 0x106c1fb84508dcf 0x196646686588ecf 0x20462608303090d 0x70c40dc0e90529) (w 0x195633a8654904b 0x209e2ab848b0a49 0xf12422c747076d 0x130c39d484d8796)) (q (w 0xc243a5484f8e82 0x2461a9809090ab 0x11d21a9c56d000d 0x26c0b9456d8612) (w 0xb4616b82d090d7 0xa3a16bc7e90a85 0x153a436c1c3057a 0x94435948718982)))) (q (q (q (w 0x1824303487b84a6 0xe3e1c784f28c0f 0x11ca459c3a1016d 0x14d245dc30908b2) (w 0x1a0432e48cd8a4e 0x233e293853e8cbb 0x142c14182bd0a95 0x834169854a91a3)) (q (w 0x139625184e491a7 0xc5a270c4a309c1 0xbd418d431785ea 0x79e0d381e68637) (w 0xc720f2c1a703c9 0x128c27142f585ea 0x128625084bc863b 0x7020dfc1a5037d))) (q (q (w 0x128c40241a5834a 0x128e24c84b68383 0x75a0e9c1a103a5 0x6840ea41d78342) (w 0x68e0d182708343 0x13420eac2ed05f9 0x126c26942718936 0x12de24d84ce85fb)) (q (w 0x1f1a0cfc19f0371 0x82443141b9832e 0xd7e20a835e8413 0x1a25ec27d0dcd) (w 0x158c00344cf8ad6 0x1e2b4800689a3 0x2fa014c5750051 0x172410140bf8b0a))))) (q (q (q (q (w 0x138e2e5820289a7 0x68a101c5cf0405 0x17c415641a38bae 0x15a62f982ac8ac7) (w 0xcba156c5f50559 0x187c197456b8c3a 0x1616311832e8aeb 0xd1a197c625065d)) (q (w 0x18a41b243478c4e 0xfbe31c83ee86cb 0x144a2e4c67b0a25 0x1a5c2b145138cfa) (w 0xd9634b83648ac7 0xd1a2b4c68b0ad1 0x1a2c1f743478d16 0x172634585c887df))) (q (q (w 0xa22c1c6750b05 0x1a0428940298cea 0x1676325859c8a27 0x16b205fc64b017d) (w 0x182415645ad8c12 0x134e34184d2855b 0x13422b5c6830ad5 0x1a1427144d18d0a)) (q (w 0x15d6342857489c7 0x16c22c4c67f0b11 0x19fc2db45b18cfe 0x172e33f860c8b6f) (w 0x1a0d1c67f0345 0x19ac10140078cd6 0x15fe31f857e8407 0x169a2c5c63f0b15)))) (q (q (q (w 0x18fc31e45a78c7e 0x133e31f84ce8b9f 0x16ea2c2c63f0b09 0x17ec2c645bb8bf6) (w 0xcce19980168b1b 0x5a2ebc6f7002d 0x1c8c00b45f18e4e 0x17d639680168be7)) (q (w 0xce200bc725002d 0x3419c4015802a 0x460088338801b 0x17c219cc6e50bad) (w 0x1bac2f945d78dde 0x17ce37885f48be3 0x9d200bc6ed002d 0x20da2fac1b10fca))) (q (q (w 0x6bc2fdc26b04d2 0x17d2304c27b04ee 0x1cc22fac7f90ca2 0x1ddc0068011002a) (w 0x18762b885fe8c1b 0x194c23ec47d04e9 0x14cc349868d0bc6 0x121230fc1b1094e)) (q (w 0x17bc141462383be 0x129c1c746258d42 0xc2c2b2438f84aa 0x189e1da83b90752) (w 0xbe403e8385068d 0xe54226407d8962 0x1e6c29b4347884e 0xe3c25383858ce2)))))))) (q (q (q (q (q (q (q (w 0x177c32a84608c53 0x6c430f82750a0e 0x187e30f850b094e 0xca231cc38b0651) (w 0x1804175463d8c8a 0x20da31fc12d0b32 0x1592322c1c7039a 0xe1c197464b81d6)) (q (w 0x164407e437f86fe 0x9fc0f8466b800e 0x101c2a346758256 0x94c175467b8982) (w 0x19fe08880c28cfb 0x167c33a46818286 0x1641a946758b8e 0x1f2c221468380ba))) (q (q (w 0x9b407582828d0b 0x7240e2836306a6 0x7cc0f881b3035a 0x1a2e137828283e3) (w 0x1a0c0f8469781d6 0x10dc2a541f18d2e 0x19d603386748d07 0x1b9607580c7024d)) (q (w 0x11ca373c60705d5 0x10bc30646ed8396 0x31c26746ef886a 0x1164261846e8de3) (w 0x1c8e0e482848def 0x1c9604b8087015d 0x13aa1c3c3870891 0x3bc325472786c2)))) (q (q (q (w 0x126424f85328c97 0x1f1e29388288e5b 0x14a420c47e58e72 0x14ac29a48058a6a) (w 0x44408b8730906f 0x8ac116853e8223 0x1196012846490c7 0x152a2b5c56b0c55)) (q (w 0x94096462b85b2 0x164e2c9832e91ab 0x173224ec49d08c1 0x7ba0d1c2a70346) (w 0x224429842a78366 0x235e258833d1123 0x235246cc04108e5 0xfc46c48d580ba))) (q (q (w 0x1a0e16c868291b3 0x14f2232c1b308c9 0x127246dc49f0936 0x12cc299449d8932) (w 0x237e16082e491bb 0x22ba470c37b064d 0x442eb48af80b2 0x14da2ebc00d002a)) (q (w 0x13542ae48e38426 0x49a472c54b0a9e 0x46414b48e78b3a 0xc0c20383c291d3) (w 0x14be297853e91d7 0x23b604e83990165 0x199e2c286670945 0x174225bc66d096d))))) (q (q (q (q (w 0x1502477c2430492 0x35a478c5fd0f62 0x4ac09688d50176 0x9cc0a880670c7a) (w 0x23bc2c5864d0b3e 0x1124321879b106e 0xb9206bc6f30eea 0x80c2fc863d859a)) (q (w 0x190c303879b106e 0x1dd437984490c9a 0xb32479c2490486 0x23cc32448f58bf2) (w 0xc9422e851291e7 0x68c0d9866b0082 0x4b40e180bb03de 0x20c414b82e50256))) (q (q (w 0xb64303859f0b8e 0x14d4349868d0232 0xe0420c83e90a52 0x9cc121824900ce) (w 0x1d3439787750de6 0x23cc1ac87810e3a 0x17fc3cd88048083 0xd6402082eb0702)) (q (w 0x1d94397877511e6 0x1934303863c8083 0x20dc12182030bf2 0x1dd422186430f36) (w 0xbac02082490de6 0x104221864d0c0e 0x20dc3e288de8083 0x14741f383c48347)))) (q (q (q (w 0x10f408d84070232 0x149c432871d0e9a 0x3340aa40418082 0x14a42d384cf0282) (w 0x1b9441b853511de 0x167c2d6879b115e 0x1b840a0c64d0c86 0x1dd4379844901ae)) (q (w 0xa9c2b240d78e5e 0xafc075827f0b9a 0x171c17288af0256 0x14d434986070b3e) (w 0xd641c084190a52 0x90c124806701ae 0x10439787750de6 0x235c40242a78eca))) (q (q (w 0xbac2ff86510f36 0x1dd4153864906b2 0xfba153c7650e5e 0x4f40d988d50faa) (w 0x161407585290aca 0x169c033837b0256 0x23bc0a085cd11ae 0x1bcc121824901ae)) (q (w 0x22bc328872f0eea 0x1e6c41b864d0b3e 0xba206bc4430c86 0x193430380d70cea) (w 0x1043b282a70886 0x174232802881af 0x159419e83410366 0x1f6c34b88af0892)))))) (q (q (q (q (q (w 0x1a442f7859f0ca6 0x14c4349868d0d1e 0x9242e687f50962 0x12c419740298486) (w 0x1e6c41c853103e2 0x17f42ff86010f2e 0x1044205802905d2 0xa60d182c50a4e)) (q (w 0x149c01486850fcd 0x1dd4379804101ae 0x152a014c7650e5e 0x20cc224404185a2) (w 0x4f647882e481af 0x50614b81c303dd 0x68e2cc860105c9 0x7c62cd86170651))) (q (q (w 0xa2153c3030785 0x6340584029830e 0xcd404e83990806 0xf9e41088cc8683) (w 0xa21f7c52710c9 0x13542a340298a32 0x198a20cc5510807 0x21bc172445d8bde)) (q (w 0x1044205858488cb 0x104420586208a27 0x17e621b87448b5b 0x49231ec7dd0885) (w 0x4643eb41258b3a 0x1a16453812a8ceb 0x117a34bc315078d 0x442f946e58ca2)))) (q (q (q (w 0xa0a3eac773002a 0x14c23f3c5fd0f2e 0x224c17545318a52 0x8f42704805895e) (w 0x14f2410c54b0a8e 0x2240af48338a4e 0x97404d80b29127 0x136c16d8548914f)) (q (w 0x22be04b80ae89b7 0x117a46ac05b0255 0x11ba46bc2f90962 0x73c14048df84e2) (w 0x74414248f38586 0x1734267864b11ef 0x19a413848f98ba2 0x2d401580b284e3))) (q (q (w 0x19a61a4860c8057 0xf0247dc24d05d5 0x78c24048fd885a 0xc6a0f1c53908fe) (w 0x111a23cc47906e2 0x60422148ff871a 0x240e074828e9203 0xc6a482c79b1051)) (q (w 0x41c1f640498092 0x11c09a490787a6 0x1f241da4909852a 0x4341e247c98886) (w 0x149c41d86989217 0x1492487c789121b 0xdbc18d49118aa2 0x4da489c3c7078a))))) (q (q (q (q (w 0x245603581910206 0xc1e262830708dd 0x112248bc4c30a85 0x1f2244ac4f1112a) (w 0x14da48cc8650a12 0x1fcc23a485390a6 0x1d1e3a387829237 0x247623f81db0901)) (q (w 0x4ba48fc7930769 0xee2490c0df00e2 0x70c14749238612 0x3b40788352924b) (w 0x189e310832f0c4e 0x1324182835f06c9 0x11ba1afc7b10f26 0x249e1dc83658fa2))) (q (q (w 0x13ea3e8c7d108e5 0x118227dc7930ffe 0xe9c3e4492988b2 0x1e7429b47c98812) (w 0xbaa495c4ad10be 0x3cc1db48e391c6 0x24be1338276925b 0x1c82473c8e70bc1)) (q (w 0x5f422449318a2e 0x1ebe1ea87ae9267 0x49a49ac0cf024d 0xb143d34937830e) (w 0x221c29f4939881e 0x1a6434382e3110f 0x99c2e486790bfe 0xb1429382f305e2)))) (q (q (q (w 0x19e60ca844e8b93 0x1cba49dc3a108a5 0x28c0b949319262 0x24f61e787f68147) (w 0x136449fc4270a99 0x250e2aa88029283 0x251617982ed1091 0x1532051c4290145)) (q (w 0x10e42a649478856 0xe5c22a494989b2 0x25362f186569297 0xdbe1e2836f078d) (w 0x4ba1f6c3d107d9 0xb924a7c19100ee 0x130423749518fce 0x2556162853e92a7))) (q (q (w 0xf124abc19508a9 0xf224acc3c1009e 0x1341e34117822e 0x25760c7845092b7) (w 0x99c4afc2c50505 0x258e031812a92c3 0x4c24b2c4230899 0x5ec0934967818a)) (q (w 0xda41b5854c92d3 0xffc0c7844e86d7 0x25b6079896092d7 0x18024abc42b12ad) (w 0x94c278496f9062 0x1f363e6854292e3 0x25ce1cf8089016d 0xb9224ac1e90929))))))) (q (q (q (q (q (q (w 0xc6c1e049758302 0x25e615e829692ef 0x1b9a484c1091211 0xb6414b497b84a6) (w 0x25fe0ef829492fb 0x17c24c0c1930265 0x1cfc008800d002a 0xffc044815a9307)) (q (w 0xb2416587f4930b 0x11cc11881d28593 0xacc0a742cb88de 0xabe157820c8567) (w 0x1dce3b9800d0fa9 0x5b22fdc5fb04ed 0x1c8c0cf42b38566 0x173426785b101ee))) (q (q (w 0x85429b47d58ba2 0x8fc1ba84e0930f 0x1fe44c38274847f 0x103c40343758f36) (w 0x77c14844e1858a 0x68e0d18126930f 0x2d24c4c2bd08f5 0xed24c5c3a1033a)) (q (w 0x17a429f47e38fc6 0xe2c278498d858a 0x149c207853c931f 0x264e2aa854a9323) (w 0x4b24cac38d0891 0xdc445a499782f2 0x13540f149998902 0x267615e86949337)))) (q (q (q (w 0xa224cfc3dd0a49 0x10ac2284289818a 0x268e1b484569343 0x1ba24cdc48b1335) (w 0x1a4c29a46e98a2e 0x1bca4d3c527134b 0xe843f846e98dd2 0x77c14c82948de7)) (q (w 0xd1e2aa83468fe3 0x244a4c2c19b1309 0xcc41a049a9801e 0x201612788048683) (w 0xd7e1be841506bd 0x1bc2424c4591091 0x9d2066c6e9019a 0x118a378c2670bc6))) (q (q (w 0x7bc3788657063e 0xc7e22c81cb08e6 0x24ea4d5c1b704f1 0x3b41db493b8aaa) (w 0x214a4d6c3090752 0x11ba4d7c38b094e 0x26ce22c89b18612 0x39a2ebc7610bad)) (q (w 0x105a073c00f0012 0xeda3b0c5750c76 0x12a422f49b58612 0xa124dbc50d05f2) (w 0xbf24dcc0f504de 0x268c22849bb8462 0xe6c1ff84529347 0x8a411884f0937b))))) (q (q (q (q (w 0x23ee0c188fa937f 0x99c3f3c7e705c5 0x88415749c1858a 0x1fbc0ad815d0476) (w 0xfc07d415d82de 0x14f207dc2830502 0x222a110c52d0826 0x1ba4304423b8dd2)) (q (w 0x14b63748644855f 0x1a2afc6e90abd 0x1ba426840078dd2 0xd4e374835289a3) (w 0x133a2b2c6e90ac9 0x1ba42e844cf8dd2 0xd8e37483628ba3 0x134a2e6c6e90b99))) (q (q (w 0x1ba427144d38dd2 0x80e374820289c7 0x1fd2304c6e90cd5 0x1ba447746458dd2) (w 0x192e374864a8cd7 0x189a3f7c6e911f1 0x1ba416446278dd2 0x17ee37485fa8593)) (q (w 0x1d32374c6e90fa9 0x1afa3eac6c9079e 0x1afe3ea83cd07b6 0x1f5639a83d50d79) (w 0x1fd606c80df0e61 0x222e26785b90341 0x1f52477c4cf0ba1 0x139427f47d58d7e)))) (q (q (q (w 0x67c26785b291f3 0x17342db81d29387 0x27161a9832e83a7 0xb9417582bf0cd5) (w 0x7f401781f8938f 0x7f606786d2805f 0x88e112822302bd 0x270a387c70f08bd)) (q (w 0x270e13a82770046 0x23d207cc4d101f1 0x102431042038406 0xa6c14948f5881a) (w 0xb46168854e9393 0x272e13380f30505 0x7ca4e6c4890901 0xc5408b49cf8362))) (q (q (w 0xc560868294822f 0x30609b80c10271 0x1e8a4e8c1cb108d 0xa9c23a49d38a4e) (w 0x27562578644854f 0x24b24ebc0e30271 0x4ba4ecc2850a22 0x3d41da49db81be)) (q (w 0x136026877a93bb 0x114a3bdc2bd0a91 0x1e2c3c149df87fa 0x1cfa3c5c7930f62) (w 0x1f84171473f8a2e 0x278e3cd88cc93c3 0x9ac29649e58bfe 0x25644bb49e784d2)))))) (q (q (q (q (q (w 0xaf4074829693d3 0x1d1e184874693d7 0x211618780f71089 0x253a4f6c18705d1) (w 0x1a524a7c0d901fe 0x180c175469585b2 0xf0a4f7c1f30ac2 0x12409843c3820e)) (q (w 0xaf44744049878e 0x240e15e890293e3 0x1d1a4adc05112b5 0x19b23a3c7930ffe) (w 0x131c32249f386c6 0x1cfe39f877693eb 0x270a3bbc8091395 0x274413b82830176))) (q (q (w 0x220441481d104ce 0x178c2f7852710a2 0x274c34c879b0d42 0x133c2dc4809858a) (w 0xe2c22049f78596 0x149c482865a93f3 0x117c44f8322920b 0x227e288878288bf)) (q (w 0x191231ec63d05d5 0x1892254c4ab0952 0x3cc16e87a70f56 0x20bc2bb44ab858a) (w 0x143432e89b08c4b 0x130c2bb86250d36 0x6c413a46258612 0x12e025831a8cbb)))) (q (q (q (w 0x9d23d3c0c90fdd 0x133429e482f84d2 0x104c1d9453d8822 0x23ba4fdc309074e) (w 0x19924fec0230176 0x14b4239466589a6 0x2806267866a93ff 0x6b60d6824903e5)) (q (w 0x22aa1c9c56b0725 0xe04224456b821e 0x14be160852e9157 0x280e2e681c90ac9) (w 0xb8a502c25309e5 0x3c41a94a0784a6 0x14ac2994a0981da 0x283602788b49417))) (q (q (w 0xb8a507c5270aed 0x61c1724a11849e 0x285612385d09427 0x3cc01e803b13b1) (w 0x276608c884c807b 0x285e16382c10ba1 0x11c23dac7b50f45 0x130c2bb8a198a0e)) (q (w 0x276e03a89da8aef 0x173250dc0f70ac9 0x7ac4234a1d857e 0x74442241eb85c6) (w 0x3ec0038590908b 0xb642aa854c81f7 0x75a2c8c4d50856 0x75e0f781f30452))))) (q (q (q (q (w 0xd4a50fc4eb0ee1 0x9ea510c32f0616 0x6d413d4a238362 0x15dc4368916944b) (w 0x7401181f28aef 0x75e2da81d690db 0x7ca513c1ab04f5 0x24c407c4a298426)) (q (w 0x28ae265854281f3 0x11fa029c09700a5 0x3e2244c48909aa 0x8cc04a40f98176) (w 0x2fe07a80be812b 0x2732119c0f5076d 0x3d434549cd89aa 0x83639f820c8d17))) (q (q (w 0x32469c73f11a5 0x1cfc008400d8e7e 0x5639f80148023 0x572020c73f0081) (w 0x1cfc168415d8e7e 0x1cfe16185d085a3 0x234a164c2c90ec1 0x105a516c54b05b6)) (q (w 0xce2195c32b065a 0x832196c00d002a 0xacc0b9433985b6 0xb2a050c1030142) (w 0x142c13a42b391b2 0x1a92517c53511b3 0x1f5a518c18b0322 0x26c0574a3381d2)))) (q (q (q (w 0x15e02b812a946b 0x8322d7c5af033d 0x151a167c2d5059e 0x6241c84a3786e2) (w 0x28e60a1815c8723 0x211a51dc1b504e9 0x26ee17e89bb0586 0x682196c0110659)) (q (w 0x26e434581a1845e 0x28e607f8a38947b 0x28e251fc4cb0a7d 0x85413a40138026) (w 0x29061ca84529473 0x290e16785670419 0x2602431c86305c5 0x43c3984981820a))) (q (q (w 0xb3c1494a45822a 0x123c4cc8484948f 0x266438584849333 0x61c4324a49891e) (w 0x293611f81709497 0x1ad2527c4070c55 0x40c3984a5180c6 0xfdc3064a5381fe)) (q (w 0xe5c1ce860c94ab 0x26560c4899494af 0x115a3e8c7d11259 0x10a43064a598742) (w 0x2976218860c94b7 0x1492392c06d0e49 0x29862498a5f8aae 0x137e24784df03c5))))))))) (q (q (q (q (q (q (q (q (w 0x19da531c56511e9 0x1540944a658c0e 0x1c9612f872494cf 0x275201ec03d0255) (w 0xffc00a49d5895a 0x7c40954a6987ee 0x29861ee8a6083e3 0x183252ac3ff14a9)) (q (w 0x2972535c41d084e 0xb1c4314a5d8872 0x29b607f85f290c7 0x1bda537c05b0251) (w 0xc3449346f78612 0x4544cc4a71882a 0x29260ef8a4894e7 0x9da53ac1830d69))) (q (q (w 0xb3c4e447ab8f56 0x128e33284a29393 0x19961c588c50f05 0xc243c1850706c9) (w 0xb4c2b343658c4a 0x23161ca860c8acf 0x60c03182550c7d 0x29e616c871c94ef)) (q (w 0x29ca53dc39b08ad 0xa845304a7383be 0x29f632d88ba94c3 0x2572524c29b1491) (w 0x51c0ad495d8856 0x2a0616c847a94ff 0x23d2482c9050ded 0xc344e24a838b6e)))) (q (q (q (w 0x15e417149c5861e 0x174412384f2950b 0xafc16188ee950f 0x1cfe15f873e91df) (w 0x25fa544c2cf052d 0x17bc4b04a8b8536 0x2a3e1ee8454951b 0x7ca1b2c4c306c9)) (q (w 0x289c15747858f0a 0x27e04f820c9523 0x1482549c89d04f5 0x5ec36b452184ba) (w 0x9ac13489fe952b 0xb4e169833893ff 0xce614e8105026d 0x191202cc0590255))) (q (q (w 0x5ec31f4a9784d2 0x186431c4a9980ce 0x27d200ec01d10da 0x1f7c1754619898a) (w 0x1f7e0d582748c73 0x99c16289e104ed 0x27d6035873093c3 0x2fa485c3cf1215)) (q (w 0x3c05040bf84de 0x28624c89d4801f 0x2712137c4990951 0x126c30c44a985de) (w 0x5760c5815c8c33 0xc7a002c0051479 0x236c11d431f8362 0x2fe1d480be8477))))) (q (q (q (q (w 0x3a392c18d0e49 0x364009400f866a 0x60c031812c8027 0x267e150899e91b7) (w 0xc7e3ff8561063d 0x296a4e2c0811489 0x21ac52149d5883e 0x1174239486b859e)) (q (w 0x202e4058594947b 0x5ba17ec9f305f9 0x61c35b49f3828e 0x143c43c4a5b8302) (w 0x4c23e8c0f30fa2 0x28643d14a9b80e2 0x1e4c2cc803c953b 0xf62fe86010f2e))) (q (q (w 0x2a7e127824706c5 0x2582550c19901cd 0x6c445b4aa381d2 0x1e9409348b780ce) (w 0x3b447382788f4b 0x3b43d2427984d6 0x1e3c09347a58752 0x239e50b82e48f1f)) (q (w 0x113a552c5170e81 0x1e1c0934aa7872e 0x291c0d382948f0f 0x204072815e834f) (w 0x2aa604e8172948f 0xda405a4aab8852 0x1c421b4c09d02e6 0x27ac1724aad8a2e)))) (q (q (q (w 0x285a4f5c17b12d2 0x2abe17282eb049e 0x1ec41dc88110fc5 0x3742bd47e38f26) (w 0x20461cb89828af7 0x260e13d821105d5 0x11f24ddc66d1375 0xbe4510447d8362)) (q (w 0xeca194c329064e 0x1e42177c2ef05e2 0x75a178c05b0616 0x3c402c41d789a2) (w 0xbc607882f080b3 0x1ba2270c0f309c1 0x22c2374c1b10356 0x17a44034a2184a6))) (q (q (w 0x103c16289611272 0x201e0c189628bd3 0xbac17282c10cd5 0x24c413386e89273) (w 0x258e0338a208dd3 0x193444783b1088d 0x94c4b186e70c36 0x13b2373c38b030e)) (q (w 0xb0416f853b04de 0x161c06a426f858e 0x277229dc9310abe 0xea41da45878752) (w 0x7207cc53b01f2 0x94c31c401d804a 0x95435340258716 0x25c058463984a6)))))) (q (q (q (q (q (w 0x1c8e07b87228163 0xa262fa828904f5 0x133a25bc363096d 0x208c13d45f581a6) (w 0x1972447c1f31047 0x34c4d5496384ce 0x17ce06d85f293bb 0x24ba510c021033d)) (q (w 0x2ace0938ab1913a 0x16543fc87930f55 0x5ca3d5c1270b2e 0x26c1b4816b07e2) (w 0x22ec32c887c82d7 0xfc6549812c86d3 0x220c1934a93819e 0xa142868a3c9107))) (q (q (w 0x1f44288887990f2 0x25364a6827a8fa3 0x118a51ec41d0805 0x22ea0d9c1b305f6) (w 0x1e4c3ff83b9104a 0x3cc55944638612 0x2ad620e854a904b 0x1f4255bc0cf11b5)) (q (w 0x72c18487d181e6 0x81610289ca9573 0x2aee0bd81b11525 0x90e163824305d1) (w 0x14ea174c25d0419 0x14241b24abd8b0e 0x8d410143658c4a 0xb94127873e8c4b)))) (q (q (q (w 0x1ac0974abf85d6 0x2b0e02e88c69583 0xc36262830d0f7d 0x182a562c37b088d) (w 0x9740b5455f8abe 0x9761c0832e82d7 0x14ea2f9c0e30be5 0x161455f460b8046)) (q (w 0x286e07a8a1a958f 0x2b2624d89b30ed1 0x287e24c849b143d 0x22ec2ba823104e1) (w 0x752138cac91366 0x2b261938323003e 0x2b2e56485cb11e9 0x15f426883a90465))) (q (q (w 0xc8c193801f00d2 0x7e4988309108a 0x24d2034c387158d 0x3241a9423381e6) (w 0x21c4237432381a2 0x15f606789ea870f 0xbdc422c30910d1 0x24d608a829690d3)) (q (w 0x17342678a1b11ed 0x133a47bc2bf0e7e 0xc3c1dc49eb81a2 0x26b44fb4ac781e2) (w 0xc3c27d49f78612 0x9fc23a4acd81e2 0x22e2567c7ff09f6 0x16d42dc84d1019a))))) (q (q (q (q (w 0x33445c84ce95a3 0x7860f08934819b 0x1e8245cc0bb0a75 0x24943a347a182f6) (w 0xd9620783648e8f 0x19043c987ff13ed 0x20d4223805b00be 0x19640f949258612)) (q (w 0x111a32cc2530dee 0x9441c680650f0a 0x62435247858312 0x1f8432e46a58302) (w 0x29b249ac18105d6 0x17cc09c813300e2 0x9d22f9c191122a 0xa0c07b888b036e))) (q (q (w 0x17bc2f188470d16 0x82410649f784ce 0x1dc41c58a1e8413 0x29b628b873c943f) (w 0x151c1e0895908f1 0xf4421185530a4a 0x29b6536877488f3 0xf1415e84070a85)) (q (w 0x200424e4543851e 0x127624d81b10f7e 0x221a0e2c1c51405 0x17642f187b10d26) (w 0x149c133827713c2 0x178c37482748f7f 0x2a9a400c2670bde 0x94c49a48878852)))) (q (q (q (w 0x1fe1a2807e926b 0x1a421a2c6871199 0x60439b88cd10b6 0x1e2c1a2485b8e6e) (w 0x103c08287f10e76 0x1bc4d485f0868b 0x10d418d4a0380ea 0x216c3694aa7878e)) (q (w 0xce40c8818b0d56 0x1cdc1a287351406 0x1d0453081050fe2 0x70c28a87390e0e) (w 0x11ec14a8745057a 0x4143f8873b0fae 0x124c48843398536 0x26cc0da8618868b))) (q (q (w 0x18cc328865f1252 0x142429483b70c5e 0xc2425385331416 0x1c1e343864f11ae) (w 0x135c1df870b1169 0x1c2e2408485052a 0xc6a3f8ca6509dd 0xe4096485b92b2)) (q (w 0x21f411481f29223 0x252a501c1b100ce 0xfe444d494b8842 0x74418787d09137) (w 0x61c12489ee861f 0x1f9e39f87e68fa3 0x14624480511399 0x1bca07ccabd01f1))))))) (q (q (q (q (q (q (w 0x178c4d346f3832a 0x2a043a28a23139b 0x25fc37c85190e12 0x27be14e85150e72) (w 0x27ba511c61f0e81 0x187c38449ef818a 0x145439c8abd8a32 0x122c56ac74115a7)) (q (w 0x27ba56bc48f0df2 0x261c37c49ef820a 0x14940f1861f0a8a 0x1c2428a8ad70e72) (w 0x1d144cd87410a32 0xf545244987853a 0x2b4c37c4987930e 0x266c3a0898715a7))) (q (q (w 0x2a2c56949878e8a 0xf744134ad3820a 0xaf40c5881c95b3 0x27bc082847b0266) (w 0x2b6439b89870a4e 0x11ee14e8ad30e82 0x171c097805510f9 0x17943c286a11462)) (q (w 0x70c15e81b11322 0x1c2c14987390982 0x2b5c4f78515123a 0x46c3ea840f0a4e) (w 0x1cdc23d897f0df2 0xa74569874115b2 0x4144c385190e12 0x1e161c6883488f7)))) (q (q (q (w 0x207620787b30e89 0x1a6c32e882d113d 0x1d143c587890bb2 0x262428c87091502) (w 0x207234dc47b0e76 0x1a6c461481d853a 0x64405b469b903a 0x1aac03b81ff043e)) (q (w 0x1ce210fc379071a 0x15423181ff037a 0xc2422388350c82 0x87c40e847b0e76) (w 0xa7434d86f90926 0x1b4c4a786aa837b 0x272210fc1810312 0x276c2f844638dd6))) (q (q (w 0x5dc0c0821f0da6 0x87c13081bc843f 0x41414a81dd08c6 0x6f634d86f9053a) (w 0x7944848aa10099 0x298414982950472 0x1cda026c29d07ba 0x11ec082804d037a)) (q (w 0xa7425e404d8a32 0x1343ea873508f6 0x1343ea83390236 0x14a4050404d8236) (w 0x13456a41bd8a56 0x263a10fc3390df2 0x2a043a242399236 0x11ec39d87d506ca))))) (q (q (q (q (w 0x1cdc02687410236 0x26ca026c21f07ba 0x1e4c3ff83bb0cf6 0x1164383421f8612) (w 0xce628c8708853b 0x6b432e81b313cd 0x11642de85d90c9e 0x118e2a986948777)) (q (w 0x235c4da83e904e1 0xd6432887930ffe 0x4ac44185970b2a 0xc2422c84690f22) (w 0x1c244cd8a2284e3 0xebc52486f90a32 0x1ffc16543e98e76 0x1164441829d00b6))) (q (q (w 0x16dc50483390612 0x103420488f5065e 0x117c49282fb05f2 0x61c253838b157a) (w 0x1cf439085510e82 0x116402686bd04fa 0x293c492429d8612 0xd143a0838b030e)) (q (w 0x9f439086f90536 0xebc1f087370d7a 0x116437382cb809a 0x1cdc1f4829d0d7a) (w 0xd1602684630e72 0x1c8414b80e904e1 0x61c29c804d0d7a 0xda40e182d9068a)))) (q (q (q (w 0x146438482cb00ce 0x1cdc1f48459053a 0x1ce402686bd08c6 0x1af42938a4a853b) (w 0xa743a2840f009a 0xd160c188ca8597 0x11f21f0c9e30b7d 0x1a4c34685e30ca6)) (q (w 0xe8428284a50a66 0x7cc12082510d56 0x1d0429381b107c2 0x1d0424585570c3e) (w 0x1d1428c87090c3e 0x13435e8067053a 0xf8639c82cb0e6e 0xd4c26689fb065d))) (q (q (w 0x6cc4d689b305f2 0x19443c987ff1092 0x6ce22c85bf0b7a 0x195c4f385e30cb9) (w 0x1164387892905f6 0x19c1b481b10612 0x26cc3ff83ba87d3 0xfa425285010982)) (q (w 0x90412886ab0742 0x155c0d981ad03e6 0xda40e686590e82 0x19c39e87210362) (w 0x1ce41f0873b0672 0xa743a2804d0d7a 0x1d020d9c2cb0e6e 0x196a165c73b120a)))))) (q (q (q (q (q (w 0x984167433993c6 0x22ec0e18291005e 0xa6c37582cb0672 0x9bc095402f8e76) (w 0xcbc1a9805b0f46 0x26b44da8509136e 0x193c33786350d3a 0x198432f84130b2a)) (q (w 0x1bdc4938a7109f6 0xbc2498741109e 0x1af439e87210032 0xc2422c80e9009a) (w 0x4542f840198e76 0xa743a287390032 0xebc52481b30df2 0x22ea00cc1b30df2))) (q (q (w 0xbe14a81c30672 0x64545873b0536 0x1be414e87450e72 0x43c01740198366) (w 0xa743a287390536 0xbe00c81b30df2 0x1cea137c10f1515 0x1be400c826f005e)) (q (w 0xd2447c40198366 0x99c102402f8662 0x1e4c3de89b48367 0x25a42cb85950ff2) (w 0x8c4454205819e 0x1baa137c03f0176 0x17c214ec6f50a2e 0xe744b542cb8a2e)))) (q (q (q (w 0x434553890a8673 0xd9c18d410d879e 0x274c48184fa8637 0x19121ddc7b10986) (w 0xc7c2ef43cf8e4e 0x163c4f6431f8bb2 0xff41d643e18506 0x11ee211884c87d3)) (q (w 0x114223ec34b08a1 0x60c17544bd87ea 0x464435450184aa 0x16f613389508b1f) (w 0x193e44081b511b1 0x26c2329c55312b9 0x77c24b46598986 0xfa223fc48708fe))) (q (q (w 0xb2c39843e987b2 0x10a40c9800e8597 0x125e2aa8402801f 0x17421dbc509076d) (w 0x1342330ca171456 0x1e6c51744d18192 0x193432185e30cf7 0x1e6c316865c8d37)) (q (w 0x624465462d8ff2 0x19ee3fc867a8d3b 0x161a375c5070a69 0x9e237bc0051506) (w 0x2a4a383c0c90362 0xdb4057470982f6 0x1a6c42f436d816e 0x7b612981ec8e1f))))) (q (q (q (q (w 0x1c9e0e5830910f1 0x21da3d1c24d0e7d 0x4aa40ec40d06f6 0x202e02d81d11016) (w 0x143432f822d08ed 0xb0c14385eb07c2 0xa1e07981cf11e6 0x1a3c13a850b1051)) (q (w 0x24a432b86550bc6 0xfc09543e1894e 0x1a1443e447780b6 0xfe4006450d80ce) (w 0xfec53d46858802 0x3c402b8256909b 0x174427184cf0baa 0x15e17582e50456))) (q (q (w 0x56a427c22b0405 0x62c00948798286 0x56c158815e8027 0x220619e81d48563) (w 0x113244fc17f05d5 0x1972465c3950aae 0xfa218fc267063e 0xa2c1e243e981c2)) (q (w 0x236620783ee8517 0x281247cc90d05b9 0x13044a34385870a 0x24160ce8a589207) (w 0x1ee433885070dc9 0x25fa372c4a709d6 0xc6c22a47b98232 0x20f641e84408637)))) (q (q (q (w 0x13ca484c38b09d5 0x1e1c224424b8496 0x216e42d88fc8f0f 0x23f602f805b0ac9) (w 0x14624480511169 0x1c32244ca4d0a9d 0xd9c21945d38ba6 0x24360ef870a8e1b)) (q (w 0x1ed248dc9e30c85 0x1ed626187ff0f62 0x2c2046c08d06a9 0x6342c7406b80d6) (w 0x10441bd84408b1f 0x1ff607087fc924b 0x188244cc3f91131 0xfe453f49298c96))) (q (q (w 0x253e04b80b2928f 0x113a1e7c247079d 0x1e6c448495d8336 0x8f418e48918ca2) (w 0xc7606884d0847b 0xd52268c1190789 0x80a4b5c301010a 0xcb24c3c247049e)) (q (w 0x227a4c4c3f507f6 0xcfc32249b184a2 0xbac17285370456 0x265a19fc8e3106e) (w 0x40c5604997819e 0x24ee0cd893a8207 0x68614181a10509 0x18324dbc507070d)))))))) (q (q (q (q (q (q (q (w 0x5c24e4c3f507f6 0x85c03f49d3828a 0x85e21289d880ff 0x2aaa212c42f0f5d) (w 0xf643fe442f832a 0x17262e488088f5f 0x21aa25bc49b096d 0xd3c01747fd831a)) (q (w 0xd3e182881c805f 0x12213cc0c904f1 0x3bc405404986de 0x202e0c4887e9013) (w 0x28f219fc72d067d 0x1cb4197481d8aaa 0x125e215849690d7 0x14d243fc00d0595))) (q (q (w 0x12ec1aa49d98a52 0x87401a408f811e 0xd2c1a482b102be 0xff41eb865282bf) (w 0xd262118958843b 0x272c1da835d0591 0x3cc3cb8793125a 0xe5c210844e8593)) (q (w 0x8bc11a847486bb 0xc9c4408324845f 0x10c40c589f2846b 0x108620f84bc876b) (w 0x1152092c1250bc1 0xd2c22a44758e1a 0x3a41f644bd88a2 0x24b608381369103)))) (q (q (q (w 0x255624084c112a9 0xfca2afc55f0469 0x7aa4edc14707ee 0x23da0f5c5ef0c0e) (w 0x51c24448f791e6 0x27b626a891c8913 0xd4a4f7c4310a95 0x64408149f3835e)) (q (w 0x27ee53184428207 0x110c204837f0891 0x227e12a889e86ff 0x235a511c4a71121) (w 0x1e3625383830f1a 0x2542470c30511c1 0x3cc01e4a2b84da 0x1e4c45e8282807b))) (q (q (w 0xc041d648bd8f2e 0xba613182e8945f 0x193251ec181135d 0x19224bdc44912f6) (w 0x142441d46498302 0xb144ba483b8c86 0x292e50b83e69493 0x29361bd83051069)) (q (w 0x293e20483a70fb1 0x223244ac4c71129 0x13044c7488d810e 0x37e06f8a9a94b3) (w 0x134a47fc18911fd 0x12bc12544d38586 0x24611280908497 0x2572112c0ef14dd))))) (q (q (q (q (w 0xcd4410495d87fa 0x12e1b9804a94c3 0xa8a1b9c4271481 0x109e098813300ee) (w 0x35434582c31439 0x67c2d985b10b16 0x145c3b2458b8046 0x91c33345b38e72)) (q (w 0x7ac420468b8c8a 0xfec51741eb8bc6 0x42e085869687f7 0x1a5e3dd889d132d) (w 0x276a2d6c64b0b59 0x1141474997883e 0x21bc1714045808e 0x1fc63f882ea808f))) (q (q (w 0x110a437c04d0d79 0xa341e3469b8d36 0x276e2858532878f 0xac2004c0091169) (w 0x151429248b5831e 0xdc4539823d077e 0xa44311848112fe 0x8f60ef829b091e)) (q (w 0xa46523857b0595 0x2ab21b8c187135d 0xc44219423d847a 0x10ce1ce8456877f) (w 0x21ba2a2c61f0ba5 0x14642e9457b8a2e 0x144428482368c47 0x25fe4ed8276846f)))) (q (q (q (w 0x187c4edc5170df1 0x290628b8738943b 0x188c11e8515143a 0x6c43fc8288847b) (w 0x8f611e8aa48513 0x16445588c713f5 0x19c31685970c86 0x17fa4fdc1b104f2)) (q (w 0xd3c3104a1d8c5a 0x47e064811f11fa 0x1922523c35306fd 0x1cd2531c2530716) (w 0x209c1e88a6f8032 0x145428b8a6e904f 0x135c08c800894e3 0x122c1468481090a))) (q (q (w 0x145c28a8827047a 0x2628b8711047a 0x135c50681130be1 0x145c2428481009e) (w 0xa3411e848b0012 0x145c28a8aad104e 0x29c2004c3bd047a 0x1c441de800907da)) (q (w 0x243429240098a2e 0x8f42458aad0536 0x1644f5827a809f 0x181c2cf85e31272) (w 0x61c0d886a10e0e 0x1d1439a86f91322 0x21bc39c873d0e42 0x2ab428c85d30a2a)))))) (q (q (q (q (q (w 0x13044cd8517009e 0x8f42458009123a 0x110c45585128227 0x180c1f6c1871272) (w 0x12162e285610fb6 0x1be403381b103de 0x21bc39c87210e8a 0x1454292870b0386)) (q (w 0x2ab428c85d30012 0x266c28b804f0916 0xf1a027ca6d047a 0x76e556800903b6) (w 0x21bc3a282d71425 0xf1414b8407057a 0x13c29181db0232 0x13044cd8517155a))) (q (q (w 0x8f42458009123a 0xfb4101404f8226 0x19344178a031426 0x167c3fc85610c0a) (w 0x1f442cb859b0b3a 0x11dc0eb411380ce 0x20ba0edc06710fa 0xc4424141ef8ff2)) (q (w 0x24c40ed42d789ae 0xc460d885970b7e 0x2514089848503b5 0x32406883110ca2) (w 0x19c0c381b107e2 0x11a401485d31482 0x276c0048a6d0a2a 0x2ab2004caad0af6)))) (q (q (q (w 0x2ab414d87b914e2 0x145c00c40098012 0x260048aad0a2a 0x6650987e90f11) (w 0x13c2a880090435 0x99c49a4009847a 0x13e39f89508053 0x99c11980cf0d11)) (q (w 0x185c37b832883b7 0x166c17c87970f26 0x1f2409581f10b2a 0x7c60798931069e) (w 0x16e409387990341 0x99c4988585023e 0x47e02d80f3069e 0x360068685145d))) (q (q (w 0x8441b1837f00ad 0x17f413a872d05d6 0x1fe43cd859d0fb6 0x61c2f385ed0f2e) (w 0x14d202bc0d10192 0x16543cd8793076e 0xec021812b0b2e 0xafc02b82851116)) (q (w 0x3cc49887770586 0x3440648267030e 0xee234800903d2 0x3cc01d8ab1126d) (w 0xafc515403b8012 0xee01d86228087 0x15e39c84a71211 0xb7c12389f70b15))))) (q (q (q (q (w 0x8ce2f78931049e 0x8f607b830b0771 0xb7e09f852b0ac5 0x16ec2c6800501a9) (w 0x19cc4dd84ee8623 0x60434782330622 0x17bc25688530a6e 0x178c13b82750046)) (q (w 0x604188423384ce 0x8cc2c2832f157e 0x181c498840d0812 0x9dc13a80230bde) (w 0x20f2119c2670bc6 0x8a44fb43118a52 0x1ec44aa422985c6 0x233440c86870386))) (q (q (w 0xa842b743298a4e 0xede133832886ff 0x3e21e3c48f0012 0x8cc3c98277047a) (w 0xbec33b866f0bc6 0x1304372805701f3 0x1cdc0f18a3d0716 0x14944cf87390faa)) (q (w 0x99c0f484690a2a 0x266c552873d0012 0x15bc28b83c70436 0x133a02bc48f06fe) (w 0x1cfc07b82338046 0x26e413a82771476 0x17bc2f18847050a 0x15a1bfc2671262)))) (q (q (q (w 0x3e427543ed8a3e 0x99c1c58a3d0dca 0x1cf40f48469094e 0x154c39b891d0982) (w 0x145c28a873900ae 0xf1c10d899b154a 0x1cd202bc009091e 0x86c1f680570fee)) (q (w 0x188c2b78517078e 0x3e6194821a80af 0xbf2194c99b0435 0x86a17ec2c50586) (w 0x2a3a1e3c009058a 0x24fa1f6c3dd08fa 0x29941c7447d89ba 0x187c2eb4483913e))) (q (q (w 0x64c1f68773065a 0x11f428c85d30856 0x154c55a899b0a2a 0x15143a8447d857a) (w 0x266c28a85190eae 0xf1c23e84858dfa 0x12121e3c0570ade 0x7ac4d3447d80ae)) (q (w 0xf1c28c85d3090b 0x86c00480570dfa 0x1544b3447d88fa 0x67443d82e089af) (w 0x17fc4d084ef82ee 0x266c3b189630ff2 0x144e1ee80090aa6 0x12dc41583eb0ac5))))))) (q (q (q (q (q (q (w 0xd9c24343eb86c2 0xfd43a0436789ba 0x2a3c1f683670ee6 0x13bc42381c30856) (w 0x17643fc87970bfe 0x154c289876312c6 0xf1c242821b1336 0x14542b7847d0012)) (q (w 0x122c4cd80f886cf 0x2413383670e06 0x4ca07cc62300ae 0x1a4c0bb85ef1546) (w 0x149c253882908ca 0x26921b3c7bf018a 0x174c1b386ff03d6 0x3e41ee85150a32))) (q (q (w 0xf1c23e85270012 0x1bfa1b3c0570ade 0x121e3e383f58a2a 0x214413a8a3f04dd) (w 0x17bc2f187b112c2 0x121424386930d0e 0xa7c2e982670f7e 0x24c4234852706ce)) (q (w 0x15bc1e380f90012 0x262437c426f80ae 0x1bec211894b08a2 0x18e4123817713ee) (w 0x20a402384650d26 0x27f2023c4a71262 0x9d413b8247007e 0xb8c50888470506)))) (q (q (q (w 0x24c430385ef0bc6 0x1a4c29b429f84ce 0x129c023852b053e 0x145423487010dfe) (w 0xf742a985190ba6 0x2ec0e240478012 0x24c429588470506 0x9dc0d7853504ce)) (q (w 0x1fe43cd87df04ea 0x17f42ff875f0f2e 0x99c0238a070c3e 0x86c28a85190ba6) (w 0xf1c00480f904de 0x11e2b7847d00ae 0x86a05dc51d0ba5 0x64403540f993da))) (q (q (w 0x9be27b80b680d7 0x16ca14fc2c50909 0x6c440f43678a2a 0xb1407c43c784ce) (w 0x3e624580470012 0x174c3a0861f0df1 0xd9c02b85190a2e 0x121e421853288fb)) (q (w 0x8a2277c73f0505 0x1ab424286a10c0e 0x11a419489310632 0x219c1b380470012) (w 0x8a623e862301f2 0xccc0b280d90cfd 0x2241e2806b0166 0x41c19680df073e))))) (q (q (q (q (w 0x1b3416b83d5084a 0x12140e186b90d4e 0x122c114829d0d5a 0xb940c4817712ea) (w 0x174c02382e30482 0x15c23e80f90a32 0x266c23e40478012 0xcec11883ea8167)) (q (w 0xcb43c4853f1476 0xb5c21287b10ff2 0x1c0435c85fd0bfe 0x1ab424280470386) (w 0x99c059821b0a4e 0x24c423485190ba6 0x139c114800900ae 0x11e23e80f90916))) (q (q (w 0x14642e9848507e9 0x11f407c800900ae 0x11e23e8329008e 0x15e04d82db02e1) (w 0xfdc008c01110fd 0x42059c3ff14d2 0x66c2194011802a 0x1d9c4a58010802b)) (q (w 0x1e7a00ac19b002a 0x28206fc4090a52 0x22744d540f98992 0x596068805f118e) (w 0x5c607781c90a19 0x726293898d12c1 0x1c2d282ab101d 0x55407580ef0036)))) (q (q (q (w 0x16ac096812702b2 0x24c43dd85e10b3a 0x188c067800904ce 0x25a2003c04702fa) (w 0x33c39b87351102 0x1c3dd85e10b3a 0x11c004862304ce 0x1f4447740078a2e)) (q (w 0x6c41e381710192 0x5944988067116e 0x121a00dc267030e 0x178c32a81718d26) (w 0x682114c2750bbe 0x19dc2f7859f11aa 0x192c2a784c109d6 0x8a40da85cd0b6e))) (q (q (w 0x27b43a0838b094e 0xb14161821b0bf2 0x24c423482bd057e 0x6c133818702ca) (w 0x2402386230e7a 0x282c29883ce8463 0x129c4958a85088e 0x17fc3cd81870716)) (q (w 0x18143ed86030ce6 0x17e420c42d79426 0x1d0429a85270436 0x6d439e893105ae) (w 0x241338187103e 0x11c50985ff0f36 0x123c11842d78c46 0x1ce400d86f905ae)))))) (q (q (q (q (q (w 0x188c02380090e7a 0x1b4a118c5150a2e 0x122c1db42d78a2e 0x2a3216dc6230012) (w 0x1f942328693023a 0x1ce43a084a70f7e 0x2429382db058a 0xe3a16dc623008e)) (q (w 0x1ce43a086ab0ce6 0xaf40bb82e50c06 0x2cc2a58451002a 0x154c21183bf1336) (w 0xb5c1e882db0436 0x8c428a83bd0a2e 0x1e28b8735000e 0x8c629987cf125d))) (q (q (w 0x19cc3278a0b150d 0x179c2f587f90f36 0x181c55f42d7894e 0x59408f81f085b7) (w 0x47e07987c904ce 0x1c023803b0e01 0x217c511864283e3 0x7c408f431985f2)) (q (w 0x1c311800908d2 0x187c02383190716 0x11dc445411f8c46 0x3242f7859f050a) (w 0x80439682310d26 0x99c4988469093e 0x1c311800901e6 0xc8444841f1808e)))) (q (q (q (w 0x16d40d085e705ae 0x49c02d831d099e 0x59425389310256 0x14a4164420184ce) (w 0x20a417c8509050b 0x1fe43cd88910c9e 0x129c49885970b2a 0x49c06482008593)) (q (w 0x7c430f80f30592 0x11a40b2811f0c3e 0x24023800704ce 0x47e1b384a70c46) (w 0x25b40e484e90875 0x7c629380f31382 0x24bc11882850bb1 0xd2100c931046e))) (q (q (w 0x50c00b830100e6 0x314158815b0e4a 0xcec20080890402 0x226c0f184dd0022) (w 0x6a40da86af0436 0x8a40c181f10dae 0x188c133827302f6 0x1c08f81770012)) (q (w 0x1d541b384a7008e 0x1c01d8046802f 0x5e00b87368077 0x70c275837f0ced) (w 0x1c94229899906f2 0x154c46984c10166 0x10ac0f184df09ba 0x7c436986ab0436))))) (q (q (q (q (w 0x11c004817b0306 0x188c14e8007075e 0xd9c253811f02ee 0xec28b873d002e) (w 0x87410d401793b6 0x7c437e86cd0df2 0x24311818702f6 0x123c08f8007008e)) (q (w 0x188c1b3861f002e 0x1bc432b8170802f 0x14ca01dc4a70362 0x278c2f3411f9472) (w 0x11c004862312da 0x2a944cd80070436 0x28dc4f44007802e 0x14da004c4230782))) (q (q (w 0x6642024017894e 0xcd4198844d08aa 0x5c616285bc808f 0x78e13382c510b9) (w 0x134a0f6c1cb03d9 0x41449041f1857e 0x10745304201831a 0x10e4554421d800e)) (q (w 0x17c06881288463 0xb264ec833e850b 0x2b1218cc4371459 0x15c42cb4321881a) (w 0xcd4216885a8653 0xd9e194812c865b 0x2a5c13b438f830e 0xb94175822b1306)))) (q (q (q (w 0xefe2948864876f 0xe26258838910a5 0x14dc47184b10b15 0x17bc3cd85710cf6) (w 0x112432686430c0e 0xf3e2a88948878f 0x17940c0850b10b9 0xf6407183fa87d7)) (q (w 0xfee16c89ee87eb 0xa921ffc39d1021 0x9cc15142a584e6 0x6fe13981be8547) (w 0xae20d2c2730349 0x9cc15b42b984e6 0x39e13980e6856f 0x57a158c2730561))) (q (q (w 0x9cc213415f84e6 0x9ce13988b48833 0x1cea212c39f016d 0x10040084427800e) (w 0x187433e43f987f2 0x25c0a18332885b 0x8c40b9816f0c1a 0xa7416c8a450912)) (q (w 0xf0e21b83c28667 0x24ea1f0c1b507c1 0x1e921fbc41d07ee 0x142442c40c7818e) (w 0x1fe43cd897e883b 0x142c10587ba8867 0x10ee0c789bc8417 0x28a2228c42308e9)))))))))) (q (q (q (q (q (q (w 0x10144d144538356 0x1d32198c331066a 0x7c42d7440590ce 0x76e0be81da83e3) (w 0x9ea23ac7bd0765 0x1f043fc81530042 0x54e20d89e88043 0x57a13dc5551281)) (q (w 0xc9a0afc08900e2 0x854276441b92de 0x210210ac24f04ea 0xdf427542758422) (w 0x54e1e8815288fb 0x1c12242c9bf1431 0xcd40a9448793b6 0xd641644153800e))) (q (q (w 0x29405382ea8593 0x29e491874c814b 0x22b219ac0f30f1d 0x4c398435994b2) (w 0x2b0c26789388913 0x1cc03687308917 0x1ec454e448f890e 0xab2258c4c30ffe)) (q (w 0x108c14542ad84d2 0xfc2145c3d108f2 0x2aa223cc0d100ba 0x7fc24344c98322) (w 0x117622e86ec83ff 0x121a269c79b13b1 0x72c442406f80de 0x1c08089a889bf)))) (q (q (q (w 0x208c4e7410187aa 0x9241b144e98362 0x90c17282eb0582 0xd8e01188b88487) (w 0x13ae52d8a950d81 0x13de35181870d5d 0x14360c181890d81 0x1144ea80890161)) (q (w 0x25c44682cf0ffa 0x1b22022c3a10dea 0x2592058c6e102f6 0x154c10e45138aaa) (w 0x13de28684f6843b 0xdca286c1971241 0x43c45043738aaa 0x36072800c8a33))) (q (q (w 0x208228ec195110d 0x1264251451f800e 0x148e00388e48947 0x199a23fc00708fd) (w 0x63414844998932 0x14fe2068a4c8523 0x3e217ec49b05f9 0x34c01040f98996)) (q (w 0x132e29388628043 0x1a2a2a2c1af0dd1 0x99c3f3454f8426 0xa8615084868ac7) (w 0x124c243458b8a4a 0x97e12f84868927 0x121a130c261090d 0x124424341bb8376))))) (q (q (q (q (w 0x123624684868923 0x121a14dc29b090d 0x96c243426584ca 0x96612c848684b7) (w 0x121a0fac1f5090d 0x1d4243407780ee 0x1ce039848680eb 0x121a036c06d090d)) (q (w 0x7dc24342998532 0x7660ec848683ef 0x121a0efc1df090d 0x7e424341dd83ba) (w 0x7ee0fd848683f3 0x6fa0f2c1e903c9 0x7a40d241bf83d2 0x1e60f48078834b))) (q (q (w 0xa8a152c1e90549 0xf7452f41e983d2 0x22151c2a10926 0x239a243c3cb0aaa) (w 0x214a2c6c18311f6 0x1cfc25ac381096a 0xd3c1a984cf065e 0x169606880c91012)) (q (w 0x22ca2d7c5ef11a1 0x20413285b38336 0x77c24681fa8b6b 0xc5614c831483f7) (w 0x2da159cad10565 0x16ee041825f00e6 0x2aca212c2650849 0x1b2437080b1019e)))) (q (q (q (w 0x13fe24884fe8b8b 0x96e130825b0419 0xc6a2e9c6bf0e85 0xf04074817102ee) (w 0xb742038959078a 0xf442ab80070c46 0x1ad452884fc85bb 0x79604b81e48637)) (q (w 0x7cc0e680270abd 0x20b441c89ad097e 0x20c442280670612 0xc6c4b78500804f) (w 0x1e84159431b8d6a 0x1ffc2cc89ad024e 0xc242fe86010f26 0xf06262847c8567))) (q (q (w 0xb2a016c02d00f1 0x30606081370212 0x4260ef881b0fc5 0xc520cfc023033d) (w 0x11b41c3431583be 0x286c2b143c588d6 0x14a425686210b0a 0x1512235c5350a6e)) (q (w 0xbfc1d6446d857e 0x11b40f6447d8802 0x158414089b911e6 0x99c2ec85df0f2e) (w 0xaf429141ed8396 0x1a4c37586ec8503 0x11b62ec85e30ffe 0x124c25fc5510b15)))))) (q (q (q (q (w 0x101c0e182a689fb 0x1ffc3d885770a86 0x11744e842a78986 0x245c47587b488bb) (w 0x275c06045438f62 0x51404f82ca8a8b 0x27e0b781730286 0xe4a29ac9b70a69)) (q (w 0xa643d94393867a 0x20bc4f9832e8abf 0xa522bbc0a1095a 0xef43ac429583be) (w 0x162e03688ae877b 0x1ff4165825f010e 0x223a2ebc18d0ad6 0x14b202ec05d035e))) (q (q (w 0x17f43d884b10a5e 0x130c1298a1705c6 0x7cc090848a8963 0x1fe42b0859d0bfe) (w 0x6ac51385df0bc2 0x94c02e84cf0962 0x12cc0da846080bb 0x1412090c4b30c62)) (q (w 0x7ce24884b904c2 0x25da023c395008d 0x7921a4c4230692 0x10a400841e58136) (w 0x1d416544618842 0x2a7c197407580de 0x12c601181f08923 0x1dc14c82010181)))) (q (q (w 0x22404c80108183 0x4204cc94f016a 0x264100c39d072e 0xe5e0e1856c8133) (w 0x155413d89ef0021 0x11e023834884f7 0x264a1a4c09d0021 0x9b42b4439d8846)) (q (w 0x1684271813f0a56 0x2b3a09fc2570baa 0x1a0a136c2bd1206 0x8c400844b38aba) (w 0x1dac191076a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,2040039),(4,9445881510103208362199),(6,8043753310768690602117),(7,1013423726082072711),(8,14631420108),(9,999920074092650643),(10,77379554481080116186423441),(11,25502294117),(12,572010485298741273),(13,32040260898969966440947737),(14,4169401036213244305413),(15,59489890207579233004888679977465348112),(16,15384823265848149098501),(18,508960090515382304),(19,1042376646607885932362908114969),(20,34155881083295567496683549),(21,7674638256168252850309),(22,684629066171596841),(23,628946386297930151885222052014),(29,508962286921490473),(30,11843201538727830822919),(32,9445881505702342918306),(33,32439284269078),(34,41210956487175507130942580042698465415),(35,42540468476322859581095817205232861337),(36,69521204589642911155667092),(37,15436669071),(38,136903426236569),(39,122105418738546643319390230),(40,9408924972111030304974),(41,7305658333200229924999),(43,9408839372927153684625),(44,10330568516987066195975),(46,1416251145350903029436419959190547034301153286),(52,58492522465415955934092620724577951776),(53,936832844864520327),(54,79723788034088),(55,84121834545192),(57,79723788017704),(58,84122438541352),(59,84122371432488),(60,684622468900487209),(62,1878056575118319633),(63,1207024624592855044),(70,71334740861516989099909253),(71,72845898136035275568423069),(72,130302598029444),(74,1216014784571498502),(76,557138910629564697202163515527),(79,549702807765550169408197017732),(80,34156176199688194714189870),(81,8301967182757513920662),(82,175927296401417),(83,12618689956779578343446),(88,136349912072225),(89,123709890871453),(93,1744948),(95,15827698258648691277843),(96,65288746488183215440928808),(99,3468379716619109343251),(102,1002816059063645395572853194758),(107,436893149017931784),(111,486442092177580112),(115,954848892909838389),(124,38387564236884622717763642),(125,51509329287318229683920247373133037572),(128,136903627317395),(129,828746454008995975),(132,1022608294705032899583736995880),(133,1040450275608043655),(134,8486470664936548933766),(136,136353871487108),(137,46691283537456363934797072937441853465),(139,127008492937351),(143,14020912671778255814701),(144,549494686453506093),(146,11400231966485950660616),(158,572024229194088480),(159,38091635408962453667655534406695942917857820688400),(160,89467521238471766490513416),(169,136904298946775),(174,549711874340239876355876110484),(175,4239531210942131875874112527179829),(178,3726481021159518445573),(181,42207877481547381159018757182532493448),(184,571987392802848790),(207,10773348923201055662101),(208,767611684168060962188527058950),(209,279240770760917012),(210,1026911433608568873),(211,101167352086678),(214,1333121018059104264),(217,3210012722242485690388),(220,7674552683927042113669),(221,95118829854760),(222,4538408008819061309486),(223,774709854475821097),(224,1144045712428294318),(226,2150098843603716459575852614696964),(228,572017629507002390),(233,262460819745340580137078677510),(234,1459221259950268420),(235,49183504813245866964854251157456994308),(236,100617059360808),(237,3579060193707361017881),(238,100616522227752),(239,127005875298344),(240,127006345191559),(241,571987392802848788),(242,1035919733248090153),(243,1035927981531652230),(244,1116994424627699753),(245,1950092727203307561),(246,765081100343942785382335553577),(247,229252134248484),(248,262473513798528459466831339524),(249,9445818459157528158248),(250,101716705206312),(251,128105521143848),(252,8560118009300832780328),(253,72846303851798961427906600),(254,954848886466486293),(255,8560118009300698333224),(256,123709689569425),(257,38085074311363111413989420),(258,3800421121490753363990),(260,42540184515161372426549391290252247202),(261,554002131351478297),(262,102266259734690),(266,111232539107862523746336813),(267,123709488275639),(269,17047691390),(270,1148554810285105371),(271,1022615853110482847218524635158),(272,1720444884026613847),(273,8744747577974843482260),(274,1261038133911388167),(276,486444288650395684),(279,1612345296145604655),(280,9408771827179080302737),(281,14942159957622517809158),(282,12102523333613012975620),(283,59379198369812),(284,34156213151733582917926950),(285,945824577910313307724025806892),(286,1540282755446136839),(287,131957436235919),(289,15090877874001274019872),(293,1657386790648389673),(300,97318524297256),(301,1085469776657268776),(302,123314344747334449559617602),(303,97318390079528),(304,132503030833192),(306,132503030603816),(310,8377269068685576498975337391579191),(311,636374026791797746632246788232),(312,20937612818534210665086773302172762120),(313,68010194695420780783697973),(314,1387138925357047853),(316,3209972179399069605907),(317,1148550411231789246),(320,1148544913606688831),(322,1261037034399776773),(323,255044967753962742426009722905),(324,126038634235112147944644649),(325,9408960997608574673079),(328,8117526762517462917254),(330,1040432681274490920),(332,101717107744808),(333,136901614297128),(334,163),(335,69822679785513),(336,136901614051368),(337,1121528813467148328),(338,1116994422614433833),(339,8377170021391663199715618162876519),(341,155039394127890),(342,15975429841075831218202),(343,6247244621162274576897001472032774),(344,66497266479428222669914165),(345,436939674924822280552287897471365385715718),(347,103916332482613),(348,12684853301),(349,216190375977730068),(356,14020966700132256464928),(357,9798992004),(359,105015642783906),(360,9408911456361258516642),(361,140200551743650),(363,122112982164856432774217781),(365,15976699884211450339360),(366,115461603337237013225005111),(367,1022623705040700127307058348050),(372,1085469776657268881),(375,188022797295683),(376,423386195876323335),(378,126458200121478),(382,33551454981412405790564396),(387,1612350795918622799),(390,13208377720165559361615),(391,463918594066161671),(392,53332622925904),(394,1040449723704746024),(395,126458200178887),(396,1153061706769203362),(397,1116971880008957977),(398,14499438108649850052614),(399,463926290647785513),(400,1585320400987480096),(401,15089733919008555704326),(404,18858024980),(405,1576329145255452749),(406,1148544363515281623),(407,15053020595190753755202),(408,77379554463063518116839580),(409,42374172997506639345862977524197367940),(410,28412966809694823700963348),(411,175925081907225),(412,8302034751047588880529),(415,114859759184965447629422624),(416,72846045768535756489457800),(417,208915397189701),(418,175924612112401),(419,9408924968811891458255),(420,119860458823823),(422,9445818464106941358256),(423,436896997912608790),(425,1842008532686258180),(428,111230584243923206118580272),(430,68010194893611054184792209),(431,1860056472676393039),(433,1365185175439756402694),(434,572019281996030039),(435,238708374114566152),(436,31133566489221897969254408),(437,1153061706366836926),(438,7637744768020833730696),(439,118761685901462),(440,62129185759257),(441,9408924968811891384480),(442,229251731570733),(447,130870131137938629398536230),(450,62129655382057),(451,108208269694890480801431622),(452,454916893846011921),(455,436878302590959624),(456,1585329197751713809),(457,2271892347914856037619194072154128),(459,1612380483202375767),(462,1148550411231879358),(474,77076548127784934516637841),(475,53175367076025051668119190957466058772),(477,8377090783557078043452415968731206),(478,1835104),(479,53332622925856),(480,1657386792527913039),(481,1148536666665304217),(482,108208269694890481338343463),(483,144295842228694529811262188081562637271064),(487,1148554810352066750),(496,508963389520125997),(499,8523333664),(500,1013427027301343385),(501,436883252272406548),(502,77380439947316950245572761),(503,69825498693664),(504,1955517018993661739016),(506,1013427027905290373),(507,9408924968811823866001),(508,121510330744989),(509,140754602909879),(511,1013429777154580625),(513,1153061708514517214),(514,1753174),(524,5030572426814613989120105539313717),(525,176476985540616),(526,53332622860317),(528,9445746396066469290144),(530,72845344517507293060857896),(531,16711843942),(534,508935897702727700),(535,1013423728363749521),(537,229255422582804),(541,9445818456959444689053),(552,77380661308242536896782496),(553,10920963413135516311560),(558,31133455732201210788618281),(559,3984951637365066612804),(560,77379554494590914934702240),(561,140204444491959),(562,67077457559584),(565,517247975215417769531435591107373577895940),(566,1391668914404384809),(570,846844077627690171988894261273),(571,1261029338288168967),(572,1955539539191291650053),(573,1148541614467752086),(574,8449581680390233628820),(575,8855509139100794405047),(577,62129185202193),(578,911232072313303401007386591279),(579,9408924971561006063829),(580,74961592161353975825744004),(581,435607955214782188189993338397725831610374),(582,132506789404712),(583,1116972981668618280),(584,279806488733480985624857493553),(585,136905372803112),(586,1117020816129425449),(587,140203907670241),(588,277331515718263861816842534956),(590,3948067158065498464297),(592,131957302001836),(593,33853944789819433645621292),(596,262474421489161483201370275844),(597,572008835561480217),(600,262473513798528459466831339541),(601,9408956502255888687287),(602,53331481698336),(603,33854018585804027250196524),(606,9445746397715736666272),(607,77078208564476385286103080),(612,8191286718313780134033),(613,210028196782127),(615,1823994134176776196),(616,122060287959223),(617,3416155),(619,7969714099905611603977),(621,140754603090095),(623,31132791649410708484202504),(624,115465033918153988346667033),(626,1144045712428351662),(628,3726481020060610756616),(629,123155772538913),(631,122112945239815046994165782),(635,123155504037921),(637,15237506057473788264470),(638,9408961006404734492712),(639,72846562344935913623519272),(640,175929443950609),(646,6789108968389319204997),(649,77077913344507014826090704),(652,100615851245715),(654,1013430876934627473),(655,9445881520549575508174),(656,8892267488468502978696),(657,1148544913606688958),(663,210015244632123),(664,25502253147),(666,114861161880686511157731398),(669,1033125766064871882756),(670,14093884496543895789647),(671,436896997912608776),(673,1022603762376758858507896021054),(674,65289853400928323191906440),(679,2211045120312826832450082897870897),(687,140200014716968),(689,122105418738548292855365654),(690,1787965337157812228),(691,9408839379524223475862),(693,117110270566547),(694,1612349146651090982),(695,16711352344),(696,27984830484),(697,279253417023815712),(698,14499618272979467206722),(699,3434468586316445828822235464749584988288204806),(700,1445717610041311280),(701,16711606296),(702,96724396570101606156312601),(703,3318029),(705,3481873),(706,14942340130748496445506),(707,1540282755446136851),(708,3252501),(709,6493974569610130808872),(710,14906410433264178372625),(711,67103315912816914985099409),(712,1148550411634614455),(713,10293760624173689438274),(716,3449113),(718,3514649),(719,3547417),(722,79328026359721739101806328865488637831394251654742037),(723,3318043),(724,2629917),(725,3514653),(726,21103644608692608973194863281422131204),(727,130875665854789306477371414),(728,3252517),(729,72846082459334432886194312),(730,72846082373759442292351016),(731,3252519),(733,7674624745369370665000),(734,279253417023766550),(736,62870636653085369849487502),(737,140204444410009),(738,9150287705668382531606),(739,3547433),(740,572019281995685941),(741,3252549),(742,1783483730447679532),(743,3318111),(744,1819512527466643500),(745,136354005172248),(747,4503222349781740105710178051063848),(749,23689863188),(750,4685981961959567392816),(753,3547445),(754,67076719362077),(756,4685909891718528278550),(759,3547447),(761,72543519129685478977183856),(762,122406174444905658178486278),(765,6247244621162274576897000062631940),(771,3547457),(772,25994340335139282386731012),(773,1365185175439622160390),(774,136354073264332),(778,1477224662940590105),(779,3481929),(780,279808000370424893023302664236),(783,62129185398825),(784,14610298737421724516418),(785,2039860),(786,38085258972461381534007340),(787,56826646987983072070380302455355416580),(788,7584129041),(789,140754602934455),(790,229254952820777),(794,3514711),(798,53332622573600),(799,216190375977713672),(802,262470492037476332793191841836),(804,53331683049501),(805,14647012062339038109700),(808,3416421),(809,9408960997608910422173),(812,13208440776058034995287),(814,1387164214124494889),(815,3481959),(816,1000371008844342418965220769836),(818,4169428084752600719442),(820,1117012568382750917),(821,1819512527466668073),(825,3481969),(826,140202162454711),(828,8302034753247350751377),(829,27984830500),(830,175929444081696),(832,118208037290131),(842,140754602959031),(843,1955580067739177459720),(845,436900844458508320),(846,175928370339857),(850,85771571437601),(863,119311306506264),(882,508967237811044420),(883,508960090045620249),(887,136354408882380),(888,238047958835236),(889,9445818456959042117777),(900,238710573406298120),(902,1148536666665394383),(903,508960087763877920),(913,11437373169107428777991),(915,3800421122591674408982),(918,3113067),(920,136349240836228),(927,1819512527802261548),(931,1022595903215381862279684014167),(944,311992929976338370547801489474),(955,3210012722242485747737),(957,140754603065407),(961,1540287703718486098),(962,3579091727149680435208),(963,3579028655863706599444),(964,210015244501054),(965,15237582618667923464254),(966,508962289807368240),(968,28412966809682178847457288),(969,3383639),(970,3800452665382459850760),(971,3383607),(973,3416445),(974,3121505),(975,549498534677430352),(977,14905446627756126642193),(979,28317776302989068642130713966038496449290116964356),(980,1116976829422428209),(981,28412966733120985182158868),(982,1396149973036736534),(983,8301994186211859808392),(984,3383679),(987,3121521),(989,1387137825643929625),(990,1387154318519672857),(993,2892061),(994,3121473),(996,436899197472735254),(997,3137889),(998,38387453493361538668937248),(1001,9445746394416664543327),(1002,136903760986136),(1003,140200082071702),(1004,3579091736498885148704),(1005,3514721),(1006,2892097),(1007,1387137825644060713),(1008,2629941),(1013,77380144799411771631329440),(1014,7010469897823791005838),(1015,3456759802610970293228846808983953707041439748),(1016,4169459615996366422048),(1017,3023207),(1018,1116979029519540358),(1020,3416373),(1021,1955580069388444942356),(1022,67102135271651103778979985),(1023,3383655),(1024,71946615422695656987404639681611186180),(1025,9445881507353825247385),(1026,7583670304),(1027,153933305790481),(1028,3800277004653611393031),(1029,6509895697),(1030,209460522270740),(1033,2531450),(1034,67073766359060),(1035,3440767),(1036,69822679760934),(1038,1148550411634614491),(1039,279252317310844960),(1042,3209981195944173182996),(1047,169328750534692),(1048,3449161),(1049,210015244632158),(1050,3579091732649788833800),(1051,3113019),(1053,2891859),(1054,67076719624272),(1055,67076719509536),(1056,169328482099236),(1058,12101528030948404568089),(1060,13134545706772720951337),(1061,3121495),(1062,77380144799408472895103136),(1063,38085074311363111414013996),(1065,59380138115104),(1066,1080981565830127687),(1067,53332622688288),(1068,67076719624221),(1070,279252317310812180),(1071,193521630584864),(1072,193521630584857),(1074,67076719624224),(1076,12101951378110745485337),(1077,15054254581488653271106),(1078,1333091880732368901),(1079,136903426236440),(1080,140202632265839),(1081,67077457444896),(1082,28723027988),(1083,29319919505397767626555414),(1084,8117288054694178087052),(1089,2951794321361308139528),(1092,120411020517526),(1094,72845455256526777952116878),(1097,66498484090639526938181777),(1098,34155954870285605894742048),(1099,140203706245310),(1100,122060489269405),(1101,140202431127709),(1102,2531609),(1103,175929443983377),(1104,86321730322579),(1105,67404108418090684514402440),(1106,3579028655863706583048),(1107,8892267488468502978700),(1108,1585320401456832537),(1109,193520556679200),(1110,140203706269879),(1112,216190375977730056),(1117,1612345298226176038),(1118,15237402456538739040278),(1119,1261030437799796758),(1120,8523276320),(1121,16711843940),(1122,9150670551779823460556),(1123,10330415389651463372805),(1124,140203706269883),(1125,75264524615086170844102863),(1126,3113087),(1127,210015244632126),(1129,9445881505701738938530),(1131,195719848542285),(1132,69825498636320),(1133,153933305774097),(1134,208915397386285),(1135,7424248318089935559899494610419758),(1136,1477234009930588168),(1137,208928684482592),(1140,118210252169382),(1142,8892262985418631422092),(1143,262463237929061735117369688068),(1144,1445725307562344510),(1145,1396172513025081391),(1146,119687567288493311217205314),(1147,421967749342211455522458759613479662010372),(1148,8523595831),(1150,1787965337627672585),(1151,193520556818449),(1152,193520556818461),(1154,77380144799410672119259281),(1155,15101255833),(1157,999917329071923353),(1159,8523595838),(1160,10330320810210863775751),(1161,1035946675980648582),(1162,972878684850626695),(1164,436900846740176918),(1165,2891903),(1167,1860038328989663254),(1170,193522570109007),(1171,33249260510085932839911446),(1172,2150158270771006118240176891420676),(1173,62128917159968),(1174,7969961814928219381896),(1175,169328482099220),(1176,67),(1177,1585320400517308441),(1180,14906410433264178503712),(1182,140202162692249),(1185,9408924968811622957209),(1187,8080633258976881049740),(1190,196266382622740),(1192,279253416822439958),(1193,1612420065151172678),(1195,9445881507353825247377),(1197,118761685573767),(1198,68010268680586249578455185),(1199,1396185707164614678),(1200,1396185707164639254),(1204,1261023840260243476),(1205,71334740884036637108084869),(1206,11437553330685045284889),(1208,1657386792661942313),(1209,72845344589573134576918664),(1212,100616455241791),(1213,508960089575858208),(1214,140200014823574),(1216,8302007711856162185364),(1217,11807303344999421444116),(1218,8301958157414907936913),(1219,38085332759437676372213809),(1221,72846082459332233862955144),(1223,1657386792662081584),(1226,23623114769),(1227,15101288605),(1230,140754602958911),(1233,9445746396616225054880),(1239,62129185759264),(1240,175924612145169),(1241,1612349146651205719),(1242,1540287703248683030),(1247,1657386790648406055),(1248,571987392802979862),(1249,6247229765881803170348101124898822),(1250,9150409305613543809165),(1251,14906410421715883860000),(1252,1117016417478811854),(1253,11437373172956055117849),(1254,2531455),(1255,10920927384338698674184),(1257,8191210155471317213326),(1258,136354543165644),(1260,3113051),(1262,11363649242107862032389),(1263,77379554490085665703985309),(1264,571987392802979860),(1265,3416191),(1266,2629759),(1267,2150190453584401461496005454520324),(1271,140754602909886),(1272,118209782267967),(1274,9150274191577006022788),(1276,193521630584926),(1277,2150185511194673868144236424331289),(1279,487301963791058876397327453678848872620036),(1280,262463237744567271133242507268),(1282,1657386792527724585),(1283,175929444253737),(1284,15089828501747556081668),(1285,25502253115),(1287,1720444884228038750),(1289,175928370511897),(1290,14905478176593219559468),(1291,1819524075560099884),(1293,14647106643980540108804),(1294,176478394687529),(1295,202326246514785),(1296,10773348923201055662093),(1298,1387164214124453908),(1299,1387137825308483604),(1304,88520953921552),(1305,140200082071575),(1306,6494042131851214160008),(1310,62129185759261),(1313,549700692219197857197966205078),(1314,136351724003460),(1315,58488323989294119036182413722093928452),(1316,1441221706256932893),(1317,1819524075559944224),(1319,436899197473046560),(1320,136349105725449),(1321,136349710737540),(1322,1117016417478754461),(1323,1117016417277452433),(1326,140204377366732),(1329,62128916865053),(1331,1261083213888143380),(1332,1013431426018943123),(1333,1148554259522642124),(1334,107),(1335,1121521665903853751),(1336,16711860407),(1338,136349105791001),(1339,62124084854801),(1340,140204377104438),(1342,1873554076613664806),(1344,140204444147865),(1348,824253300950188182),(1352,762603103169222970812420751366),(1356,216195324048515092),(1361,1396198906136027189),(1362,16712073328),(1366,16711598134),(1367,14906410433264648798240),(1369,2029380556482165260308),(1371,1261037034668236817),(1372,463918594066292761),(1373,3726481016211514793992),(1375,14906410425567597223968),(1379,12618036868861837647879),(1380,12102523333613684621382),(1381,54500498010216865679595968775403913282),(1382,15237506057473787895815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2683743,get4 s2683743 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2683743 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d200bc01703e1 0xa5a25cc79b0ffe 0x77c24044e383be 0x14b61cd80108903) (w 0x100e2aa84230805 0x3fe09c80ff00e9 0x634043825f016d 0xd6633983588a6b)) (q (w 0xaba0cbc1971125 0x1f7a000c00110da 0x4141da456184ce 0x1b403982ca876b) (w 0x56c0a182ca8ad3 0x1004044806d00e6 0x1912036c26512e6 0x100c24345a186ea))) (q (q (w 0x65e07081968807 0x2d2071c0e30595 0xd260c689730692 0x42243c07704ca) (w 0x9944b983490732 0x25c43128a068bbf 0x10fc121832e8be3 0x27a121c40b0702)) (q (w 0xa74040808705a6 0x17e60c5892c887f 0x187630385e31305 0x1542efc18d0bbd) (w 0x189646d812d0d6a 0x10441bd84cd0f99 0x3f42cc89108823 0xb940d1826b0c02)))) (q (q (q (w 0x121c35a40fd90ba 0x3f2243c379071a 0x3f653684110b26 0x1336303859f0af9) (w 0x9a447e84910c7d 0x17fa135c62104d6 0x227431240218042 0x62c0244491925e)) (q (w 0x1b2435f80e1020e 0x3444944049875e 0xb140f181710822 0x13941a6457d830e) (w 0xa4c0ec81f703ea 0x10d400c82bd052e 0x12429c84070dde 0x11dc23941f58232))) (q (q (w 0x1ffc2cc856508b2 0x17f430086210932 0x119410780d10192 0xb3c07e8a130822) (w 0x15f40c38527057a 0x70410440fd853a 0xa5c14981d903ee 0x5140a3829d04b6)) (q (w 0xc0c02580fd02ea 0x1c7408c81f50792 0xebc3b680490afa 0x14e4273872f0eea) (w 0x3434082ca8097 0x41c085836f1112 0xebc36486bf01c2 0x6406885ac801b))))) (q (q (q (q (w 0x61c16281e302e2 0xde44bc87cc8033 0x12ec1a685050982 0x3f608c84070dde) (w 0x23a415e841b1425 0x15403986b5071a 0xc0c16581bb03f6 0x98407e83c9022e)) (q (w 0x77c2b581191512 0x340c380190e3a 0x1cbc3ba804b091a 0x146c3b24019853a) (w 0x93c01187a68097 0x23cc420892f057e 0x17bc2f18a1305d6 0x149207ec2670c0e))) (q (q (w 0xb7a085c7110536 0x1e5c32587ef0b46 0x17f40758023039e 0x16f440f857310ba) (w 0x12a08bc26705ca 0x6e33a871d0036 0x2122006c00d0091 0x18aa024c1b1129a)) (q (w 0xc7c46141198aa2 0x46621b811882eb 0x147a0a9c1530a59 0x154c211844d0e1a) (w 0x1e5c55185428383 0xf440e041d9858a 0x113446581528383 0xf442a984230382)))) (q (q (q (w 0x70628b873a82a7 0x12a0f1c2170e39 0xb2a0fac77d0c3e 0x66c1b680990102) (w 0x22400840998ad2 0x66c52b8099016e 0x10ec00840998ad2 0x7de0c783730aaa)) (q (w 0xe6c008881d0659 0x1d0a0fdc513068e 0x96451a4209927a 0x1ad4528878484b3) (w 0x1864242864484b7 0x12bc3ff8673060e 0x191c28385290a56 0x24ac41f88530c82))) (q (q (w 0x204c497429390be 0x29441c688a4852f 0x23b430642df8d6a 0x133c39f82e4863f) (w 0x4b411280eb00be 0xe2c0c387870c3a 0x2184326859f0c0e 0x1c3c0f88a12844b)) (q (w 0x8940688371100a 0x1dd4430864d0c0e 0x1d643be81870e5e 0x246c43042258d92) (w 0x1e02196c7590efa 0x89438e832d0966 0x84c39f42258d92 0x165c10580cd066e)))))) (q (q (q (q (q (w 0xa5c07780eb0bfe 0x1dd42e283eb0ae2 0x1b8406781870e5e 0x16ac43a40ef8d92) (w 0xebc30480bd02aa 0x4b401c805f0e5e 0x33c0c3832912d2 0x1d6436486e101de)) (q (w 0x2f60c388c08073 0x15c42cb889b0c49 0x110c164844881df 0x167c3cd86050c9a) (w 0x23b2109c5970b3a 0x1cc0088111087e 0x226c0c6834900da 0x1ad4203837904ca))) (q (q (w 0x1ce4ca84430892 0x148c3b64111830e 0xaf416187ef086e 0x1e6c1ba8a13106e) (w 0x193432186070bde 0x31406880c90222 0x1dd405e878101de 0x99c3ac81870e5e)) (q (w 0xe0400c40bd8e86 0x149c432883f0816 0x1d640c385390ab6 0xde429a858e8033) (w 0x1542218449080e 0xb7c2b8812d0c86 0xa7439781870426 0x20dc471884e81df)))) (q (q (q (w 0x181c3cd8a1305d6 0x1dd4039864d0c86 0x3bc0628781030e 0x2f438e87590032) (w 0x1b2411280390e86 0xdec30382428033 0x233441f88650d26 0x6c3c040398a4e)) (q (w 0x61c39787750072 0x643ac86c9054a 0x49449740198e86 0xa74106401b819e) (w 0x2f614e88d280e7 0xb42077c29d02b9 0xa741674111853a 0x57614e8a42824b))) (q (q (w 0x1ff20c6c29d1511 0xa74169420d853a 0x10614e8040844b 0xc62121c29d05d1) (w 0xa7404f42c9853a 0xa7614e85d6813f 0x82c03f80030555 0x169c2d88a21102a)) (q (w 0xaa42e885cd0afe 0x227c19b82e5048e 0x16ac2ff815502b2 0x116c43a8571100a) (w 0x33c058877d0eea 0x78a001c6e10d92 0x129c3a1820b052e 0x1b8406780030eca))))) (q (q (q (q (w 0xe3be86c90032 0x108c19c89970021 0x66c00a835d0ab2 0x1a4c30385010d6a) (w 0x146c3b284a70a6e 0xc3a183cb07fa 0xe36480190efa 0x2c400c88c103c5)) (q (w 0x1fe2018780802b 0xc3a18019002a 0x258408e88c082ab 0x178c10b871d125e) (w 0x1e0446686930bde 0x641e583fd03f6 0x5540f1c7430d92 0x29e41ce40038006))) (q (q (w 0x1e0423d80e90036 0x1d0c21680150efa 0x6437080b1019e 0x56364800300ce) (w 0x1df430f804b0e85 0xe00a81e30006 0x174a00ac0db00e9 0x66001811b075e)) (q (w 0x6e0ec85fd1491 0x55600182990e3a 0x1c7415386410891 0x41c00c81550036) (w 0x1db41c581810006 0x1e0410480028033 0x1b843be87590032 0xe2c370818112f6)))) (q (q (q (w 0x230200cc7590efa 0x8243c0401b8302 0x6e37080030036 0xa6414a41558eb2) (w 0x55418a871c83b3 0x6600c81558006 0x146c38e80290ec9 0x1f6c22284071216)) (q (w 0x94c17586050e86 0x1df4001838b0032 0x663ac86e10302 0xa014c93d0f01) (w 0x6600c81e3920e 0x7e40ff806f03cd 0x32c06980fa80df 0x17bc2f1892f04ce))) (q (q (w 0x233440c869303a2 0x1fc07dc267058a 0xc08d872f075e 0x11a03fc0190dc2) (w 0x3ec3c084230aaa 0x46c39783af00fe 0x1d641e980190dc2 0x66001876d0036)) (q (w 0x101c4ad89f1121d 0x242c1d7811b0d7e 0x6438e8003021a 0x663a180030052) (w 0x6e3c0893d0005 0xe200cc1550031 0x1b840c087750e5e 0x1d0c00d87590032))))))) (q (q (q (q (q (q (w 0x36403a401983c6 0x249200dc1370266 0x32014c53d0f96 0x1d0c00c80030236) (w 0x40c28687308007 0x57c1a58488801b 0x10fc29a836d0746 0x1cea00cc7f504be)) (q (w 0x1cf439080070526 0x1d0401cc1870716 0xebc3ea8003079a 0xf441e687370006) (w 0x145c00140478006 0xe206cc6bd00ff 0xc55280030a2e 0x19ec25882e48073))) (q (q (w 0x193432186070ae2 0x15ba07dc8050892 0x14da01cc0030072 0x1a4c4798307037a) (w 0x178c28385e70cb6 0x99c49782970ae2 0x101c2688710821b 0x172434387b1141e)) (q (w 0x1c39d8745119a 0x1d0403f8003008e 0x63c228415580fe 0x1c4408681fd0166) (w 0x152c14589310e76 0x1cdc0a984230aa6 0x5543a086bd000e 0xe4023800300fe)))) (q (q (q (w 0x11e02687108073 0xc01c85c302a9 0x54e2e4873a8073 0x55603381b107e1) (w 0xb1c1c0840b0c89 0x20fc43281210582 0x116429383e70052 0x29b421387210e72)) (q (w 0x145428b8745030e 0x155c16e810a8053 0x1ec4249873707a2 0x145c3a288cd0d0e) (w 0xa085c56f0052 0x1bcc35540298052 0xd1439b83d10aae 0x1d1446686930c0e))) (q (q (w 0xe4085802900fe 0x23ba014c0d90006 0x99c559885d01d6 0x45c26985fe80ff) (w 0x324267873f1426 0x1ce40b2807f019e 0x61c13388090e7a 0x1fc10782c880ff)) (q (w 0x1cec08c89310e22 0x145c2a880070a2a 0x1fe00180390052 0x154400383d10011) (w 0xa403f85170e6e 0xc2b780030072 0x244c07381348013 0x1d428b81070bf2))))) (q (q (q (q (w 0x4041ea80070542 0x1d1414f87108053 0x145c02685170052 0x109c026c93d0053) (w 0xc0c15e845c80ff 0x116421b83c30a96 0x145402685510e72 0x1fc1ea802909fa)) (q (w 0xe4004804d008e 0x50c4c240038006 0x2604c860d01ba 0x130c3ff83970775) (w 0x7940b940298612 0x9ac3dd4039851a 0x2aba026c17b019e 0x16140bd804d0fc2))) (q (q (w 0x1fe4ea8678809b 0x1b844ef88990401 0x1dd4397804d01b3 0x1a1c1af87430ab2) (w 0x1f6c4308759032a 0x181c28086b50d22 0x1d343be88cd0d26 0x362026c7810006)) (q (w 0x1c742ac81df099a 0x6543a185ef12da 0x1a443ed88610eb2 0x1a4c30385010d6a) (w 0x1e04001874d119a 0x12b41c18a050efa 0x1a3c339877d009a 0x1d92026c781119a)))) (q (q (q (w 0x198428d80d1144a 0xcec16086270b0a 0x13420389d50f12 0x1e4c2f187750e5e) (w 0x1a1c1af87430f62 0x1a443ed88610eb2 0x1d343be88cd0d26 0x11fa026c7810006)) (q (w 0xecc26083030a36 0x13420983a70442 0x1a1c3d887930e86 0x1a4c2f7896d0e3a) (w 0xc3a68781119a 0xa9410a81d2809b 0x14bc566856d0a1e 0x1db426186590052))) (q (q (w 0x178c3be8775009a 0x132c34786730ffe 0x1c7430386870f62 0x233434985ef12da) (w 0xc3a687810d92 0x1ad40c2825a8053 0xcbc19187aa809b 0x12a06cc2f1069e)) (q (w 0x1b243a1877d06e2 0x39e194812681bb 0x220c197805b0646 0xc240c38a4f069e) (w 0x23f4191838e81d7 0x293c20688f5065e 0x1682080c309030e 0x165c1be879b0a62)))))) (q (q (q (q (q (w 0x23f4185812b1106 0x6d439f85cd099e 0x1cbc02584a70452 0x32406880430eea) (w 0x16f416182670ff6 0x1c74001874d01e6 0xc7401e8abe820f 0x41a01ec63b0b9e)) (q (w 0x3cc3fd803d0656 0xc3a6871d04ce 0x68201ec72f0eea 0x17f4458879700ce) (w 0x17342dc8abf049e 0xf41788565099e 0x16f406880c90586 0x1dd439780430ff6))) (q (q (w 0x1d3438e80f304ce 0xeac1aa41078006 0x2412f82730942 0x22428d87650076) (w 0x8041fe877d0c1a 0xadc10c85c08013 0x23241bb83130522 0x257400484dd013a)) (q (w 0x41c0c186b50402 0x10ac3b685390efa 0x226c3ac83fd031e 0x37401485c50e3a) (w 0x1d3438e86c901e6 0xb6c31b403b8006 0x34406480a7099e 0x1dd439787fb007a)))) (q (q (q (w 0x1d3418780f304ce 0x26d201ec71d0006 0x41e1d389d91096 0x105c31d831d0219) (w 0x41e18780f3020e 0xa144208375002d 0x167c2f1879b1396 0x29c31b862f0bde)) (q (w 0x113c0048357020e 0xf40c186b50402 0x99c3ba872f1572 0x63c1fe877d01e6) (w 0x1d64001874d0e3a 0x3cc29c85c51136 0x1c74364803b0856 0x1d6401480030e9a))) (q (q (w 0x9a44c3400981ba 0xee3fd81a30576 0x1fc452882410131 0xc141be83611106) (w 0x26435a403d8efa 0x29e3be824104aa 0x141c294878d0ec1 0x129c01e80a710e6)) (q (w 0x226c28d87650c3e 0xec06786e10ad6 0x1df43a687750e5e 0x9f43ac80030a72) (w 0x29144b5860c807b 0x1284088820d09ba 0x1d9430f809904be 0x226c35a82010a36))))) (q (q (q (q (w 0x2c40c183fd0ad6 0x10ac004877d0d92 0x26606e87590052 0xbac284891f0bf9) (w 0x187c25380a710e6 0x15ac44d851b0eca 0xec01e80cf0dc2 0x1df43a687750132)) (q (w 0xc36480290a72 0x2413e80dd0eb2 0x187c271403b8eda 0x3a416c851b0eca) (w 0x24014877d0076 0x16ec158403b8eda 0xccc10080e50102 0x65421583fd1136))) (q (q (w 0x10cc32d8386807b 0x129c01e86e1019e 0x146c3b284590c3e 0x1d3436483090636) (w 0x1df401d84690006 0xa4215800905b2 0xbaa004c0dd0eb2 0x243a140298af2)) (q (w 0x6ac3ff89fe8013 0xfc42ca850f035e 0x19c0bc8ab70d2e 0x22ac47a403b819e) (w 0x4b432188fd1152 0x81407683290ae2 0x1d343ba872f019e 0xf636481870006)))) (q (q (q (w 0x16f204cc18711b1 0x99c24880f30b4a 0x2643c0889b0012 0x1d340c38309149e) (w 0x1d0c39787750006 0x1db401e86e10d92 0x3760c380e6814f 0x39630684d91159)) (q (w 0x2942073c89b08fa 0x39a085c0550bbe 0x1e440628765080e 0x139c39780dd04e2) (w 0x42c3a68309030e 0xf943a187811136 0x1d6401e86e10006 0x392073c6c90012))) (q (q (w 0x1cbc20381010676 0xc004874d0eea 0x1b8436487431136 0x123c2ef40e5807a) (w 0x3b4072804d0223 0x1c742b580e701e2 0x2643c0889b014e 0x2401e86e10e86)) (q (w 0x1db418486c90eb2 0xcfa01ec0030e9a 0x24cc26684090d26 0x190c0ef88a90642) (w 0x76c2b8871d0bfe 0x1b240c3872f019e 0x1b22026c0030e9a 0x29e001874d0132)))))))) (q (q (q (q (q (q (q (w 0x1c7407982130255 0x61c001874d0e5e 0x135424684810d92 0x1e0444d810b0012) (w 0x1b243a18009014e 0x1d6401e804d0dc2 0x61c10988be807b 0x1d0c4fd804a809b)) (q (w 0xf43a68775030e 0x1cbc36480030eb2 0x1fe43c98474807b 0x33c09685970b2a) (w 0xc3a686e10162 0x278c2cb40a78d92 0x7cc4d9876481cb 0x9ec2a6839b0982))) (q (q (w 0x155402082d90eda 0x1ffc0728781092e 0x101c01e80090b2a 0x1b8406788250e3a) (w 0x1b2400180b10e9a 0x21d42d5815881cf 0xe8413280b700f6 0x4b435a8055032a)) (q (w 0xf400480e7156e 0x1b2405886e1019e 0xff444d81f681cf 0x3cc0b887430f02) (w 0xc004874d0e3a 0x28a085c03d0d92 0x83c52540a385aa 0x226430680a302ba)))) (q (q (q (w 0x1d0c267832f0676 0x32407480f11412 0x1cbc096812b118e 0xf40c786c90eea) (w 0x105420984070216 0x28e07280030e9a 0x155416c843b04f5 0x1484522815c822f)) (q (w 0x29442da83a10a6a 0x45c3c080a300aa 0x101c00486c90216 0x46601e80e7031e) (w 0x1e6c064811f027d 0x179c0d9822d0ff2 0x25b416289c10392 0x47e293826701e6))) (q (q (w 0x1d0c2b588990221 0xca409441118012 0x29a41f1844e8243 0x16ec247809d053a) (w 0x49e10685350b82 0x104c08f81110e39 0xc273874d0eea 0x1ad40738151080e)) (q (w 0x2436481190306 0x4d64ef83e28253 0xe840c7855512ae 0x4fc0948780827f) (w 0xc08c81830d6a 0x101c01e80090d92 0x4d422a40e781ce 0x33c072812c8233))))) (q (q (q (q (w 0x39c03386e10162 0x271410641298d92 0x25ac03c41358562 0xd2404e80970c1a) (w 0x4d413185c10446 0x3143a183fd1132 0x1ad41d0818f080e 0x19c09480a30306)) (q (w 0x39c14f871d007a 0x183209ac6c90012 0x56c0188147011a 0x295401680790446) (w 0x1704043809d0b66 0x834022802d84c6 0x1c7409a812101d2 0x60c35a83a1053e))) (q (q (w 0x24094818f0146 0x1b240338407007a 0x1c72018c0e7054a 0x2c406788250d2a) (w 0x1b24001874d0dc2 0xc403cc7810aaa 0x42a046c03d0012 0x28e08b813f14ea)) (q (w 0xc0188781011a 0x101c01e80090d92 0x1e04107823a8063 0x77c2c88305031a) (w 0x1e0c285876d014e 0x1e4c3d887bd0f76 0x3a42cb85950ff2 0x20943d5812d0e3a)))) (q (q (q (w 0x1d3437080b1019e 0x1b24001800909ce 0x252046c031007a 0x20cc05480ad06b6) (w 0x17f430187b10b06 0xb1c2e8858d049a 0x256293813d0582 0x1ad4088806d13a9)) (q (w 0x83c158807b012a 0x133c2c083fd0ba2 0x344064831d0e86 0xb1c1608367018a) (w 0x1dd439782f1027a 0xf4046818f0012 0xc4255871d0a4e 0x256001874d0d92))) (q (q (w 0x43c522848f0b69 0x2a60c78126814f 0x25cc247856b0e85 0x99405380a913aa) (w 0x2540c186b50742 0x243a684ab0e3a 0x63c01886c90006 0x28a04ac03d011a)) (q (w 0x2543c080a38856 0xf400486c90006 0xb04500408d811a 0xbc409e8a99035e) (w 0x2c40678709018e 0x1b243ba872f0dc2 0xc3a6808d0062 0x6ac33d40958a4e)))))) (q (q (q (q (q (w 0x133c49c8a170bfe 0x4f41b380d10192 0xb2054c52705e2 0x69c016c3a1031e) (w 0x1d0a022c18f008a 0x484062815b07fa 0x2044538073028a 0x3a408a8a45005a)) (q (w 0x60c35a83a1008a 0x1c7404a818f0152 0x1d343ba872f0956 0xf436480030012) (w 0xb604682a50062 0x11601e800900f2 0x2436480030145 0x1140168781007a))) (q (q (w 0x1d9426084fe805b 0x14cc46e8833094a 0x285c30e86930d42 0x33c063813d099e) (w 0x1dd439786e10162 0xe8402f805b0062 0x245288265007a 0x1d34364802d00ce)) (q (w 0x832022c5270006 0x177c29a80a7083e 0x1d34255871d008a 0x19c02a80310006) (w 0x1b240168a510742 0x1e4018c009007a 0x462022c03d0012 0x1140cd897314d6)))) (q (q (q (w 0x99401887810aaa 0x15452880670742 0x1b24001803d005a 0x29422340098012) (w 0x17843fc87db0bfe 0xc62b582ca805b 0xf6466879d13f1 0x11609780e107bd)) (q (w 0x199202dc075025d 0x17e1c584411076 0x2b240d7867b0c25 0xec447a85cb1436) (w 0x236529809e80f3 0x23e204ac3f9032d 0xc3a68781081e 0x28e14c8108813f))) (q (q (w 0x6042238641004a 0x112052c38b081e 0x28c40608077020a 0x28c32083910d6a) (w 0x1db421e840f0532 0x116370874d06ca 0x28e29388f1140d 0x28c16080f90f3d)) (q (w 0xe2c29385dd0622 0x1db4052804504a6 0x24397877d06ca 0x27c38e8781081e) (w 0x38a022c0030e9a 0x29604b80a381b6 0x64403b80b5025e 0x111c12086b506f2))))) (q (q (q (q (w 0x17f432082e711fe 0x29e3c0840f0f16 0x2b608282990e8d 0x64403b80a3025d) (w 0x2b432088ff0d6a 0x29c15e828f03ba 0x1d0c08281d90eda 0x1d343c0840f0302)) (q (w 0x27c38e82990006 0x15ac02d40a78012 0x38414c81050316 0x27c38e874300b7) (w 0x29e05386e10012 0x2b647f87dd0d39 0x1e04207818107dd 0x27d2058c0030e9a))) (q (q (w 0xd041fc40c180e2 0x98c4b9831e818f 0x2407089470562 0x39e16a816a81c7) (w 0x31e21e80c701c5 0x1cc04b81450fd9 0x2040438731024a 0x15ac06080e7018e)) (q (w 0x1ad451881050e86 0x1e042078009015a 0xc3a6809f0e3a 0x1b840538045087a) (w 0x34c0f840458162 0x15c433d807d05ca 0x190c29586450c0e 0x20fc12682450c9a)))) (q (q (q (w 0x1dd43978649132a 0x1034204871d0302 0x1f61c680030e9a 0xdb401a83010745) (w 0x97c2dd80830376 0xe2c51e80fa806b 0x214212409f8302 0x89c2528852814f)) (q (w 0x16ec04181bb06f2 0x26c0a680728163 0x13240b9816f0c1a 0x1f0c0ab40e38322) (w 0x2bc1bc807b0892 0xae09d81610056 0xac02b82b500e5 0x29c058822501c6))) (q (q (w 0xae13280770322 0x4ec0ab85a905c9 0x5cc0b6807b057a 0x109202bc0970b16) (w 0x52c039860d0116 0x5cc0b7809b0292 0x1ee03b81910992 0x194447a88d71385)) (q (w 0x17fc06985650ff2 0xfac107850701ee 0x8942f2895105ca 0xb2c05c807b057a) (w 0x9940158a5300ae 0x64415c809f0efa 0x1cbc203807d0d6a 0x54402280090eea))))))) (q (q (q (q (q (q (w 0x1d3438e82670302 0xdfc4e1402b8006 0x3dc13f82110bc6 0x18f434d864d01ea) (w 0xac480891910ae 0x99c0c087750e5e 0xae001874d0e3a 0x1c9c2de82810ed9)) (q (w 0x10f4001874d008a 0x271a02bc2670302 0x23d42c28a1b0042 0x3040a5860d0676) (w 0x25c09d80a3025e 0x1cbc264817302de 0x102420381810eea 0x644001874d081a))) (q (q (w 0x712010c0e90012 0x15cc107852b035e 0xaf411285e5103e 0x1ad402b80f50042) (w 0x1dd439784071016 0x1d0c1338181008a 0x7a4001874d0e3a 0x6bc40040218056)) (q (w 0x14ac32680f50586 0x240448c88570d36 0x1c74015802110b2 0x604001874d0eea) (w 0x94c1ac86028043 0x22b2015c1810cfa 0x38c042839f04de 0xb6408281910082)))) (q (q (q (w 0x13d444b404180e2 0x20c0a780b707f6 0x1c4020820704c6 0x4140c8816f0016) (w 0x694113400b85b2 0xe404584bb00a2 0x25f403982430c1a 0xb2c0a4814b0fae)) (q (w 0x5bc04d80970016 0x1ad40c8823102e6 0xac3be82b91016 0x157c08282d902a2) (w 0xc00480450042 0x8ac12482028017 0x216442b863d0a56 0x9f42af800b080e))) (q (q (w 0x14e400487750042 0x1f62005c181008a 0x1a2010c181083a 0x3a427d85fd0c82) (w 0x1db411f830902e6 0x1c740c587750e5e 0x2400586e10efa 0x1d342068409080e)) (q (w 0x153429184c10006 0x10f42ae8407008a 0x217401f83628057 0xaf42b9881f0b7a) (w 0x2c004811b0056 0x1ca015c71d04ce 0x294c01a808104b2 0x1dc0c589d302e6))))) (q (q (q (q (w 0x148c11f403581c2 0x1d0c2ae854d006a 0x10f4022800b0dc2 0x59c00c40358012) (w 0x21c12f858b015e 0x1dc01a8019844a 0x101c01581890d6a 0x1b840c58045087a)) (q (w 0x2afa015c0090016 0x8f449788410466 0x181c2f187930b0e 0x1cbc223864d0c82) (w 0xe2c001874d0eea 0xae015871d0efa 0xac0c480350d69 0x1ad403b818b0032))) (q (q (w 0x2c370802b0312 0x66004843d008a 0x56c15882191145 0x62c0708401012a) (w 0x297421c87430112 0x62435a80770032 0x1b8402280090056 0x114004855f0016)) (q (w 0xb0c000846a8033 0x178c0f5879b06ea 0x94c33b86710b8e 0x1e42b1400184ce) (w 0x281412584ad0b0a 0xe2c204840d0002 0x133a000c61f04a6 0x24bc39f8587003a)))) (q (q (q (w 0x7ac3c987230ac2 0x19dc33785ef0bc6 0x210200ec26704a6 0x1fe4141892f06c6) (w 0x17f42ff823d0f2e 0x99c0f58a070c6e 0x744c784c10ef6 0x46c3ba872f0002)) (q (w 0x94c00580450012 0x6438e843d0aba 0x6001874d0efa 0x181c1ba86730be1) (w 0x190c323850b0a56 0x101c4fc883d0c9a 0x413e82d90a96 0x1df41c580190aba))) (q (q (w 0x10f402285390eea 0xb943d182ea8003 0xea44da80048033 0x21040118a1b01aa) (w 0x1e5c3c987f9125e 0x16dc00c85fd0bfe 0x102447a85850b12 0x1dc2ef4005881a)) (q (w 0x161c11e860a803b 0x178c3c9892f1082 0x14223864d0c82 0x121c1e3801d0d6a) (w 0x46c3ba872f1136 0x2c37080450012 0x1d0c001874d0002 0x21041b1804e800b)))))) (q (q (q (q (q (w 0x1fe43918561125e 0x271c2fe85ff0f2e 0xaf4046402b84ce 0x2740f581b9111a) (w 0x22ac306864d0732 0x202c35a85850676 0x1cbc2038409081a 0x14015889b0316)) (q (w 0x1c7402286e10002 0x1d34004811b0016 0x3201ac7750006 0xfe4074808910f2) (w 0x62c1ab834f0c1a 0xd8c2b8403981c2 0x246434d864301ee 0x1ad401c85851156))) (q (q (w 0xac01a80ad077e 0x46c3ba872f1136 0x1b8400281e90012 0xc022874d0016) (w 0x1d0a002c7430e3a 0x114004801d1136 0x1ad4000800b0dc2 0xfe2015c0050312)) (q (w 0x159c009824311da 0x36070843f001a 0x240388081018d 0x40c486b502ee) (w 0x56a009c00b0dc2 0x50c52e80890802 0x4c5298731001a 0x11400480e10206)))) (q (q (q (w 0x5dc000800b0dc2 0x7a400281890d6a 0x16c002c7430056 0x36004800b0dc2) (w 0x5cc2c180930155 0x2b434e84070c06 0xae032838d04a2 0xed40608089018d)) (q (w 0x4142b5802b0d6a 0x14004818b05b2 0x11400586e10002 0xc2006c743001a) (w 0xe7c044806b0026 0x1402282d9076a 0x1ad4000800b0dc2 0x4e004800d0312))) (q (q (w 0xf7c09885190181 0xe7c03587f50026 0xb6408283b50112 0x340bb81890d6a) (w 0x2c3708001000a 0xc022843d0012 0x1cfc50d85bc8003 0x17fc3fc837513ba)) (q (w 0xe2447a85850032 0x16206840904ce 0x2e48a80a30271 0x3617587c508d5) (w 0x2d2009ca1b0b99 0x4140c88131014a 0x23e410087d28033 0x1084460817f0d6a))))) (q (q (q (q (w 0x1d641ec86e10326 0x1d0c2ac80090002 0x32015c71d0f02 0xaf442e880501a6) (w 0xd5c1b5817f04aa 0x200c52b860d0d6a 0x1dd43978421097a 0x10ac0c9877d04ce)) (q (w 0xc3a6874307b2 0x3600480010eb2 0x13cc2678a0b1429 0x178c33880bf0d26) (w 0x24bc21980370bc2 0x1b92018c0c50146 0x106417b816310e2 0xfcc09d8031075a))) (q (q (w 0x64c22783790402 0x6dc0da83d90856 0xc613384a70452 0x32c15f88f705f9) (w 0x90449782e309da 0x181c2f785e30ce6 0x274349868f016a 0x2724225853706ae)) (q (w 0x6d40db80770062 0x129c24182290d6a 0x99c3ba872f0eca 0x1d0c00481930efa) (w 0xc370800d0e9a 0x43ac802b0e3a 0x19a2006c7430a36 0x156421084571346)))) (q (q (q (w 0xfa41fe83d90332 0x240008759001a 0x1ad431487648057 0x10ac2278a570a36) (w 0xf640cc877d1136 0x24000875907fa 0x363a1800d0056 0x1dc4c580a50831)) (q (w 0xae0c983d904ca 0x250c42684211189 0xc60c983d90aaa 0x5a404e89c9089d) (w 0x99403b898b0056 0x23040bf86b50742 0x1c740c980310f02 0x43ac83d9001a))) (q (q (w 0x2314227402b8012 0xfd401989d5128e 0xfa41fe819907b2 0x228403a403381c2) (w 0x1d640198a530f5e 0x1b8400480e10002 0x3ba006c00d0056 0x343a1402b828e)) (q (w 0x260400a8544801b 0x1d0c1ec82990326 0x240008759001a 0x5618484de801b) (w 0xce3a181f50019 0x43ac81930011 0x28c3d489e0806b 0xd409b8133018a))))))))) (q (q (q (q (q (q (q (w 0xf6438e800d03d2 0xde00480010eb2 0x179c01cc62d0095 0x3401b80e912be) (w 0x1d6201bc71d04ce 0x1e0400480010062 0x183201bc033006e 0x1d0a015c9d50056)) (q (w 0xf643a14037806e 0xfe00087590012 0x1b843c089e51361 0x29f2020c6b5001a) (w 0x6fc23387650512 0x22c1a881c309f2 0x1ac02980190122 0x1d3406d80a30182))) (q (q (w 0x241400680370006 0xcc1d0807f07ea 0x6600087590012 0xbc06181490485) (w 0xd4424a80c1114e 0x641d6851b0262 0xc28e807f062e 0x1041d0803f001a)) (q (w 0x1d643b680350066 0x233a00cc0090002 0xaf43d883770982 0x10bc04e868705ea) (w 0x2724466800f0852 0xc3a181050032 0xcc02083a10f02 0x240008759006e)))) (q (q (q (w 0x17fc01c8742801f 0x6600686b51362 0x28c09880550281 0x1a642a082bd03c2) (w 0x1d940d8862d0b7e 0x149c227851b080e 0xcc3a183a1020a 0xfc0068781006e)) (q (w 0x1b840078019033a 0xbe00480010eb2 0x4ec26582ad096d 0x181c3d888cf041e) (w 0x1a1c15e812502da 0x10a4217809d0d26 0xbc4e488cd06ae 0x640ce8743020a))) (q (q (w 0x1e0400784690a4e 0xdc00087590012 0x3e370803309ce 0x664e782890b7d) (w 0x1d6400780310011 0x3e3a180330002 0x27540158395089d 0x643b2810505fe)) (q (w 0xf641fe83e901c2 0x3412880650332 0x43ac8033001e 0x363a18009006e) (w 0x4142b580c10f5d 0x1d64004800f006e 0x3435a87430002 0x2621581168003))))) (q (q (q (q (w 0x1b7c36d83650dc5 0x1d2c01e874e801b 0x660798204801f 0xfbc3b7805f0efd) (w 0x40038003001e 0x1d2c1c5883e8057 0x1d3c007840f0a4e 0x3c207802a801f)) (q (w 0x153c44a400f8006 0x103429581bd095a 0xac527883f10a6 0x1dfc184838b147a) (w 0x34007876f0ef2 0x340c08001000e 0xc20283bd1262 0x7a006c001000e))) (q (q (w 0x3e3c987ff1062 0x101200cc0190e35 0x127c04f401f8006 0xae531838b107e) (w 0x1dc15083db0015 0xae0c0802a8017 0x17cc3b180050d65 0x6043b882a10a2a)) (q (w 0x160ed86c707b6 0xb0c15f80d30025 0x11b42b9892f0ac2 0x1d0400281cb0e4e) (w 0x1dc442a81810042 0xc133802b0ed6 0x4003801f1262 0x19cc30c84f0800b)))) (q (q (q (w 0x14ac25784ad0a9e 0x112441f88530c8e 0x10242068181147a 0x1c6c38b838b00be) (w 0x24c400f80050e32 0x217a002c001000e 0x1c36180cf0bb6 0x19cc4df84708027)) (q (w 0x103405086190ffe 0x12bc25686410c8e 0x112402f85070a56 0x24c441f8a4f10a6) (w 0x6041c580130612 0x190c45581008027 0x842b880ed01e2 0x21543b8872b040a))) (q (q (w 0x4003876b0006 0x4c363817d019e 0x14540801f0002 0x3ea002c001001a) (w 0x4e1c586dd135e 0x61c00386db1572 0xa6c51980ea8057 0x1b7436886e71256)) (q (w 0x1b3c00386db0716 0x400186d50056 0x15da015c6df030e 0x3d407b840d0586) (w 0x940f680290ae6 0x4c12981cb0e4e 0xe2c36e86d1149e 0x99c00386db0612)))))) (q (q (q (q (q (w 0x3a426b892e8027 0x94c39381ed002a 0x1a9436983db0016 0x1b6c133801302ee) (w 0x1adc1c586dd000e 0x2c54086ce8017 0x1b5436f802b0d6e 0x340008003000a)) (q (w 0x6bc23c4005877a 0x87410089568017 0x434389400d8aa6 0x400380030e92) (w 0x1c5a009c931019e 0xacc5574025904a 0x1eec072850f019a 0x5ec06789cd00ba))) (q (q (w 0xa610280f101da 0xf5c014800d0e3d 0x29dc38c87110d52 0x24c40bd80cf104a) (w 0x1c00980250002 0x5ec06780050002 0x1dac00c874a801b 0x40038003001a)) (q (w 0x4e00381c0801b 0x29c200cc51514dd 0x3400080258006 0xa62e48710801b) (w 0xcc41f683ff0749 0x154c10e842b1006 0x1af43a2819307ba 0x400985170052)))) (q (q (q (w 0x2002c00d000a 0x1600680050af6 0x14006caa50001 0x6cc13685d8800b) (w 0x145c0004013925e 0x1600286d30053 0xae0c580ff0035 0x131c29d8a270bf5)) (q (w 0x3d40f6823900c2 0x94c0e580f7002a 0x561c583091262 0xbe39687b7143d) (w 0x3440648ac7148d 0x3f441286370c9a 0x1fcc1e04031830e 0x48c1934033861a))) (q (q (w 0x13ec2ec8611125e 0x3cc083837d098a 0x75201ac3090b92 0xc9430783e10706) (w 0x48c1918017064e 0x1eb4142892f1082 0x167c2f1879b0c2e 0x18dc31786330bde)) (q (w 0xc24079830f0772 0x21dc191825c802f 0x3cc19a8809069e 0x12d42e6403784ce) (w 0x34406485650202 0x209440482870086 0xe60c3826701e6 0x191201ec38101ad))))) (q (q (q (q (w 0x1e6c1ba88f3106e 0x2b2430d86130bde 0x103420488f50b96 0x1a3201fc2670612) (w 0x12b429b8687001e 0x3e1c58931007e 0xb34127819f105d 0xbac55f83b7045e)) (q (w 0x181c2f187ff05ca 0xc24564861b0c22 0x172c2ba85f70b0a 0x102449588f50b62) (w 0xfe1c5840f081a 0x5613380150e4d 0x10630984b90c21 0x10456584ad0709))) (q (q (w 0x187c184838b080e 0x1b2c49882d900be 0x1b1400a86bb06ca 0xc202800502a2) (w 0x1cb427d86868083 0x60c08f40438936 0x3cc25581710826 0x6600c8710808b)) (q (w 0x1cdc00c80390061 0x1cec184873d0e42 0xa439a8001000e 0x14543ae40318006) (w 0xa421380008097 0xfc0c4800e809f 0x21bc388805f1262 0xef40148001005e)))) (q (q (q (w 0x13c0018031080a 0xb5c1f084ee801f 0x18842c282671436 0x29bc17d82f90e22) (w 0xe2c019845f01be 0xa400080030612 0xbc22c84a708b6 0xef4498804f001e)) (q (w 0x11a007c003080a 0x140a88041002a 0x13c000802f0052 0xef40078003080a) (w 0x314015400f8062 0x36007800c802b 0x17f2007c035002d 0x3c3bb8abf04da))) (q (q (w 0x4c06880c9099e 0x54c18787450aa6 0xc24390873d087a 0xc00c80070e76) (w 0x7c00680290002 0x8dc10f85d8801f 0x1ce42538015125e 0x3a43a285530a2a)) (q (w 0x664150801b0b92 0x21bc35e871107ba 0x1400080070e76 0x3c00f800d0052) (w 0x1c840138816801f 0x94c014801f0e76 0x4003800f0c3e 0x2ae423187108027))))))) (q (q (q (q (q (q (w 0x4c00f84270e8a 0x4007800d0052 0x5602386bc8027 0x4014804f0b92) (w 0x1c02540178026 0x3c30f80198002 0xaf40f586928037 0x2cc1ab836b08d6)) (q (w 0x210432988030046 0x154c0f68561125e 0x1af43a2801507ba 0x6c49882530e7a) (w 0x4c0018405002e 0x14014800d001e 0x1601487410002 0x1932006c5570d29))) (q (q (w 0x22ac203883f0b5e 0x1f2419780370702 0x3e0798309069e 0x1a8427080290e6d) (w 0x25b42f685ef0c6a 0x101c2a54013803e 0x61c3e48036802f 0x1de43ad83090072)) (q (w 0x6e07989310ede 0x167444d8a670bbd 0x20942f084eb09ee 0x8e079811b125e) (w 0x4419d801701b1 0x1da436d889b079e 0x7c0008005000e 0xc8c021800e804f)))) (q (q (q (w 0xaf401383091012 0x24c40c387c90b7a 0x33c00f80f304ce 0x22ec0e78256801f) (w 0x197c17088071386 0x17ac2fe85950bb2 0x3cc39f89cb117a 0x9e13388090612)) (q (w 0x15403185df0d5d 0x8942a584070f22 0x1754013820f1136 0x139c404831d099e) (w 0x32406880f304ce 0xc2406786d70eaa 0x13641cc85028057 0x226c132806d0022))) (q (q (w 0x1b5c015817709ee 0x314067800f0ea6 0x124c08d801b0046 0x1c00f8931000a) (w 0x5c01b400f8002 0x27bc008833b0952 0x34406482bd079e 0x61c06e85bd0f92)) (q (w 0x1cec39e87370e8a 0x3cc4988005001e 0x4003801f0026 0x3c5568000801f) (w 0x176413a82e0801f 0x9c4ce88bd0bfa 0x32418e84cf0baa 0x139c4048ab301a2))))) (q (q (q (q (w 0xc2439e80f304ce 0x140c26c80108027 0x10ec1d0826507ee 0x4c0c186ab0856) (w 0x81402286d30e8a 0x139c014873b0e7a 0x1c49880050926 0x7c079800f0002)) (q (w 0xc5388001155a 0x3cc0b8400f8002 0x4c04c87148027 0x7c002800f0aae) (w 0x11438a40138002 0x4c0c3817b0eaa 0x14007855709ce 0x1c7a009c001003e))) (q (q (w 0x154400380130036 0x14000800f0aae 0x3e0008025003e 0x108423087eb0021) (w 0x2ab2009c3d7109a 0x7c000804f1572 0x63c0094017801e 0x24e419e85848037)) (q (w 0x167430b8605108a 0x19c441812b0b36 0x8e20a84130612 0x122a012c0130ea1) (w 0x39407680f113ca 0x8e03380a90046 0x20c442283930c29 0x104c20a88cd0d1a)))) (q (q (q (w 0xb0425140278612 0xd0c265878908a6 0x171c3cd869f0a66 0x18dc31786350c0e) (w 0x149c18487950772 0x2334288880c8057 0x132c157402f8f06 0x178c219869f08a6)) (q (w 0x18bc31a86070b8e 0x3c408e802f0c6e 0x26400f402f80ce 0x9c017802a8063) (w 0x29bc22d80230306 0xc39d873d0e42 0x142738001000e 0x7c0188029002e))) (q (q (w 0x19aa011c00f00ce 0xbac26785bf03de 0x2c50e805903ae 0x640d882790226) (w 0x400387290ed2 0x19c00b827d003e 0x21aa00cc187001e 0x8d4309803d0f36)) (q (w 0x2c29f8a090c1e 0x61c0338a4f009a 0x7c00c8309001e 0x6b44f3865c804f) (w 0x237a015c5c70bc6 0xac30d866311c2 0x73406883530cda 0x12740aa8279038e)))))) (q (q (q (q (q (w 0x9c0d8845906d2 0x19c011800509ce 0x64184800f030e 0x101c1e24027803e) (w 0x1ffc177846f08e6 0x211416c86110f26 0x9c17682f30e66 0x3c00f80190612)) (q (w 0x1ac200cc023002e 0x240ca86d90076 0x14543af8751004a 0xc24011821b0aa2) (w 0x7c0078017009e 0x260008019000a 0x14011800d0435 0x2439b8001002e))) (q (q (w 0x155c00d40098032 0x1522006c75b0dc6 0x2c015866312a6 0xda4184849d08b2) (w 0x186c434400b80ce 0x344158802b011e 0x12740338369018a 0x1294114401b8612)) (q (w 0xbec124835513ce 0x6c02484e905ee 0x1b5c1cf808907f2 0x5dc0c180130d5e) (w 0xfec1e780110016 0x12741b481b105b2 0x116c537800d0aa2 0x2455d80170006)))) (q (q (q (w 0x19c00c804f0612 0x1400f800f0046 0xa439040098002 0x182c42040098012) (w 0x1764005c26704ee 0x17a43c580f501ee 0xc242078021058a 0x540018009080a)) (q (w 0x2402780290e8a 0x17d439f400d8002 0x11b416185611522 0x3e0e581810ae6) (w 0x1b0c39d83db097d 0xa0a008c493000e 0x18dc26085ef0ef6 0x142a883b9124e))) (q (q (w 0xc20283090002 0x198a009c45904ce 0x1bc4d981a90de2 0x2f42a382610982) (w 0x124c0018405000e 0x4150855109b6 0xb441a4017800a 0x1aac0058189071a)) (q (w 0x4c00e80f501ee 0x101c21880210da6 0x21bc2028309002e 0x4428a8739002a) (w 0x3401480030d7a 0x3600080050012 0x24c4007846d0015 0x3dc07a873d0612))))) (q (q (w 0x13c133800d0e4e 0x10140008029002a 0x52001c0030012 0xa8c003873b02ea) (w 0x1400080090d7a 0x600183bd0052 0x431140038176 0x400187428003)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2683743 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1052 21),Z2373,Z3616⟩,⟨Z284,(R (R Z1363 u28 28) u59 59),(R (R Z2642 u113 113) u123 123),Z3861⟩,⟨Z542,Z1756,Z2909,Z4028⟩,⟨(R u32 Z793 32),(R u36 Z2022 36),Z3384,(R Z4166 u60 60)⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1110 85),Z2413,Z3665⟩,⟨(R u79 Z344 79),Z1440,(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨Z570,(R u36 Z1831 36),(R u122 Z3091 122),(R Z4081 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2057,Z3443,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1182,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3758⟩,⟨(R u65 Z434 65),(R u32 Z1557 32),Z2806,Z3931⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1909 37),(R (R Z3234 u59 59) u64 64),(R Z4120 u42 42)⟩,⟨Z933,(R (R Z2217 u105 105) u123 123),Z3510,Z933⟩⟩,⟨⟨(R u36 Z157 36),Z1221,(R (R Z2563 u52 52) u58 58),Z3791⟩,⟨Z498,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2855,(R Z3958 u60 60)⟩,⟨(R u79 Z761 79),(R u37 Z1972 37),Z3318,Z4143⟩,⟨Z982,(R Z2271 u100 100),Z3569,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1064 85),Z2383,Z3620⟩,⟨Z288,Z1372,Z2674,Z3874⟩,⟨Z546,(R u36 Z1773 36),(R u57 Z2924 57),(R Z4039 u42 42)⟩,⟨(R u32 Z797 32),Z2026,Z3415,(R u32 Z797 32)⟩⟩,⟨⟨Z61,(R u21 Z1130 21),(R u79 Z2417 79),Z3680⟩,⟨Z374,(R u21 Z1461 21),Z2765,Z3902⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u62 (R u57 Z3111 57) 62),Z4089⟩,⟨Z883,(R u57 Z2080 57),Z3452,Z883⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1193 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3762⟩,⟨Z462,Z1566,Z2814,(R Z3937 u60 60)⟩,⟨(R u79 Z656 79),(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125),Z4126⟩,⟨Z944,(R (R Z2222 u105 105) u123 123),Z3517,Z944⟩⟩,⟨⟨Z162,(R u57 Z1242 57),Z2594,Z3820⟩,⟨Z512,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2863,(R Z3995 u42 42)⟩,⟨(R u79 Z768 79),(R u101 Z1986 101),Z3323,Z4148⟩,⟨Z989,(R u37 Z2287 37),Z3575,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),Z2390,Z3652⟩,⟨(R Z298 u69 69),(R (R Z1389 u89 89) u123 123),Z2686,Z3878⟩,⟨(R u79 Z551 79),Z1808,(R u57 Z2928 57),(R Z4054 u42 42)⟩,⟨(R u79 Z808 79),Z2031,Z3427,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),(R u79 Z2424 79),Z3719⟩,⟨Z401,(R u85 Z1481 85),(R u62 Z2770 62),Z3910⟩,⟨Z613,(R u101 Z1889 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R Z4098 u60 60)⟩,⟨Z898,Z2188,Z3491,Z898⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1199 32),Z2484,Z3776⟩,⟨Z473,Z1592,Z2830,Z3947⟩,⟨Z671,(R u101 Z1938 101),Z3295,Z4133⟩,⟨Z956,Z2255,Z3524,Z956⟩⟩,⟨⟨Z178,Z1256,(R (R Z2616 u52 52) u59 59),Z3827⟩,⟨Z521,(R u37 (R u1 Z1677 1) 37),(R (R Z2884 u52 52) u64 64),Z4010⟩,⟨(R u79 Z774 79),(R u101 Z1996 101),Z3331,Z4154⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z2317 101),Z3589,(R (R Z1014 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1104 85),(R Z2408 u15 15),Z3658⟩,⟨Z333,Z1428,(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨(R u79 Z557 79),(R Z1813 u100 100),(R u122 (R u121 Z2976 121) 122),Z4059⟩,⟨Z816,Z2047,Z3434,Z816⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),(R u79 Z2428 79),Z3735⟩,⟨Z406,(R (R Z1549 u96 96) u126 126),Z2792,Z3922⟩,⟨Z617,(R u101 (R Z1904 u69 69) 101),Z3211,(R Z4116 u42 42)⟩,⟨Z906,(R (R Z2195 u44 44) u59 59),Z3505,Z906⟩⟩,⟨⟨Z149,Z1214,(R u57 Z2490 57),Z3784⟩,⟨Z486,(R u79 Z1598 79),Z2840,Z3953⟩,⟨(R (R Z697 u30 30) u46 46),(R u37 Z1960 37),(R (R Z3312 u96 96) u126 126),(R Z4138 u60 60)⟩,⟨Z967,Z2262,Z3563,Z967⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1312 u28 28) u58 58),Z2626,Z3833⟩,⟨(R Z533 u15 15),(R u36 Z1724 36),Z2903,(R Z4023 u42 42)⟩,⟨Z788,Z2011,Z3339,Z4160⟩,⟨Z1037,Z2362,Z3610,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 (R Z1059 u5 5) 21),(R Z2379 u126 126),Z3617⟩,⟨Z285,(R (R Z1364 u28 28) u59 59),(R Z2643 u113 113),Z3866⟩,⟨(R u79 Z543 79),Z1765,Z2910,Z4030⟩,⟨(R u32 Z794 32),(R u36 Z2023 36),Z3395,(R u32 Z794 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),Z2414,Z3668⟩,⟨(R u79 Z346 79),(R Z1442 u96 96),(R u101 (R u85 Z2742 85) 101),Z3895⟩,⟨Z576,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u122 Z3094 122),(R Z4082 u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2058 u100 100),Z3445,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1187 32),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3759⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1558 32),Z2811,Z3933⟩,⟨(R u79 Z645 79),(R u37 Z1911 37),(R (R Z3236 u59 59) u64 64),(R (R Z4121 u42 42) u60 60)⟩,⟨Z936,(R Z2218 u105 105),Z3512,Z936⟩⟩,⟨⟨(R u36 Z159 36),Z1224,(R (R Z2565 u52 52) u58 58),Z3792⟩,⟨Z500,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2856,Z3960⟩,⟨(R u79 Z762 79),(R u37 Z1974 37),Z3319,Z4144⟩,⟨Z983,(R Z2273 u100 100),Z3570,Z983⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),Z2385,Z3632⟩,⟨Z289,Z1373,Z2678,Z3875⟩,⟨Z547,(R u36 Z1774 36),(R u57 Z2925 57),Z4041⟩,⟨(R u79 Z804 79),(R u36 Z2028 36),Z3418,(R u79 Z804 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1131 21),(R u79 Z2418 79),Z3689⟩,⟨Z378,(R u21 Z1467 21),Z2766,(R Z3907 u42 42)⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1873 37),(R u62 (R u57 Z3112 57) 62),Z4095⟩,⟨Z894,Z2158,Z3456,Z894⟩⟩,⟨⟨(R u65 Z127 65),Z1195,Z2475,Z3763⟩,⟨Z465,Z1571,Z2815,Z3939⟩,⟨(R u79 Z657 79),(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125),Z4129⟩,⟨Z945,Z2250,Z3519,Z945⟩⟩,⟨⟨Z172,(R u57 Z1245 57),Z2607,Z3823⟩,⟨Z515,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z2880 u52 52) u64 64),(R Z3996 u42 42)⟩,⟨(R u79 Z771 79),(R u101 Z1987 101),Z3325,Z4150⟩,⟨Z990,(R u37 Z2291 37),Z3577,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),Z2394,Z3653⟩,⟨Z300,(R (R Z1390 u89 89) u123 123),Z2691,Z3879⟩,⟨Z554,Z1810,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4055⟩,⟨(R u79 Z810 79),Z2035,Z3430,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1143 21),Z2425,Z3721⟩,⟨Z403,(R u85 Z1487 85),(R u62 Z2771 62),Z3914⟩,⟨Z614,(R u101 Z1890 101),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4101⟩,⟨Z899,(R (R Z2191 u44 44) u59 59),Z3495,Z899⟩⟩,⟨⟨Z139,(R u32 Z1200 32),Z2485,Z3778⟩,⟨Z476,(R u79 Z1595 79),Z2832,(R Z3950 u42 42)⟩,⟨(R Z692 u30 30),(R u101 Z1941 101),Z3296,Z4134⟩,⟨Z957,Z2256,Z3525,Z957⟩⟩,⟨⟨Z179,Z1288,(R (R Z2618 u52 52) u59 59),Z3829⟩,⟨Z522,(R u37 (R u1 Z1678 1) 37),(R (R Z2885 u52 52) u64 64),(R Z4011 u60 60)⟩,⟨(R u79 Z775 79),(R u101 Z1997 101),Z3333,Z4155⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2325 u105 105) u125 125),Z3591,(R (R Z1015 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1106 85),Z2409,Z3660⟩,⟨(R u79 Z334 79),Z1429,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨Z565,(R Z1814 u100 100),(R u122 (R u121 Z2980 121) 122),Z4061⟩,⟨Z818,Z2051,Z3436,Z818⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1169 85),Z2429,Z3752⟩,⟨(R u1 Z408 1),(R (R Z1552 u96 96) u126 126),Z2795,Z3924⟩,⟨Z618,Z1905,Z3231,(R Z4117 u42 42)⟩,⟨Z921,(R Z2196 u59 59),Z3506,Z921⟩⟩,⟨⟨(R u36 Z150 36),Z1215,Z2541,Z3786⟩,⟨Z489,(R u79 Z1599 79),Z2841,Z3954⟩,⟨Z719,(R u37 Z1961 37),(R (R Z3313 u96 96) u126 126),Z4140⟩,⟨Z969,Z2265,Z3564,Z969⟩⟩,⟨⟨Z247,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2630,Z3835⟩,⟨(R Z534 u15 15),(R u36 Z1728 36),Z2906,Z4024⟩,⟨(R u32 Z789 32),(R u36 Z2016 36),Z3341,Z4161⟩,⟨Z1038,Z2366,Z3613,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1060 85),(R Z2380 u126 126),Z3618⟩,⟨Z286,(R (R Z1365 u28 28) u59 59),(R (R Z2644 u113 113) u123 123),Z3868⟩,⟨(R u79 Z544 79),(R u36 Z1770 36),Z2911,(R Z4031 u60 60)⟩,⟨Z795,(R u36 Z2024 36),Z3408,Z795⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R u79 Z2415 79),Z3670⟩,⟨Z371,(R Z1446 u96 96),Z2753,Z3896⟩,⟨(R Z586 u28 28),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3103 u123 123),Z4086⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2060 u100 100),Z3446,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1190 32),(R (R Z2459 u46 46) u64 64),Z3760⟩,⟨Z459,(R u32 Z1560 32),Z2812,Z3934⟩,⟨(R u79 Z647 79),(R u37 Z1915 37),Z3246,(R Z4123 u42 42)⟩,⟨Z941,(R (R Z2219 u105 105) u123 123),Z3514,Z941⟩⟩,⟨⟨(R u36 Z160 36),Z1227,(R (R Z2567 u52 52) u58 58),Z3810⟩,⟨Z503,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2858,Z3982⟩,⟨(R u79 Z765 79),Z1983,Z3321,(R Z4145 u60 60)⟩,⟨Z985,(R Z2274 u100 100),Z3572,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),Z2387,Z3635⟩,⟨Z291,Z1375,Z2680,Z3876⟩,⟨Z548,Z1782,(R u57 Z2926 57),(R Z4047 u60 60)⟩,⟨(R u79 Z805 79),(R u36 Z2029 36),Z3420,(R u79 Z805 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1133 21),Z2420,Z3716⟩,⟨Z379,(R Z1470 u30 30),(R u62 Z2767 62),Z3908⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1875 37),(R u57 Z3117 57),Z4096⟩,⟨Z896,(R Z2165 u105 105),Z3458,Z896⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1196 32),Z2482,Z3764⟩,⟨Z470,(R Z1579 u15 15),Z2823,Z3943⟩,⟨(R u79 Z660 79),(R u101 Z1934 101),(R Z3261 u125 125),(R Z4130 u60 60)⟩,⟨Z946,Z2252,Z3521,Z946⟩⟩,⟨⟨Z173,(R u57 Z1248 57),Z2613,Z3825⟩,⟨Z516,(R u37 (R u1 Z1666 1) 37),(R (R Z2881 u52 52) u64 64),Z4000⟩,⟨(R u79 Z772 79),(R u101 Z1988 101),Z3327,(R Z4151 u60 60)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z2296 37),Z3578,(R (R Z1011 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1083 21),Z2399,Z3654⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1391 u89 89) u123 123),(R Z2697 u100 100),Z3880⟩,⟨(R u79 Z555 79),Z1811,(R u122 (R u121 Z2974 121) 122),Z4056⟩,⟨(R u79 Z812 79),Z2045,Z3432,(R u79 Z812 79)⟩⟩,⟨⟨Z87,(R u21 Z1144 21),(R u79 Z2426 79),Z3722⟩,⟨Z404,(R (R Z1496 u89 89) u125 125),(R u62 Z2773 62),(R Z3915 u60 60)⟩,⟨Z615,(R u101 Z1895 101),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),(R Z4114 u42 42)⟩,⟨Z901,(R (R Z2193 u44 44) u59 59),Z3500,Z901⟩⟩,⟨⟨Z141,(R u32 Z1202 32),Z2486,Z3780⟩,⟨(R Z481 u42 42),(R u79 Z1596 79),Z2837,Z3951⟩,⟨(R (R Z694 u30 30) u46 46),Z1957,Z3298,Z4135⟩,⟨Z959,Z2259,Z3546,Z959⟩⟩,⟨⟨Z181,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2619 u52 52) u59 59),Z3830⟩,⟨Z528,(R u101 (R u65 Z1698 65) 101),Z2893,(R Z4012 u60 60)⟩,⟨(R u79 Z776 79),(R u101 Z2000 101),Z3334,(R Z4156 u60 60)⟩,⟨Z1020,Z2356,Z3596,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1107 85),Z2411,Z3661⟩,⟨(R u79 Z335 79),Z1430,(R u37 (R u21 Z2719 21) 37),Z3884⟩,⟨Z566,(R Z1815 u100 100),(R u122 (R u121 Z2982 121) 122),(R Z4062 u60 60)⟩,⟨Z821,Z2052,Z3437,Z821⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1170 85),Z2435,Z3755⟩,⟨(R u1 Z417 1),Z1553,(R Z2801 u126 126),(R Z3929 u42 42)⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1906 37),(R (R Z3232 u59 59) u64 64),(R Z4118 u42 42)⟩,⟨Z922,Z2201,Z3508,Z922⟩⟩,⟨⟨Z155,Z1218,Z2551,Z3787⟩,⟨Z492,(R Z1601 u96 96),Z2849,Z3955⟩,⟨Z720,(R u37 Z1969 37),(R (R Z3316 u96 96) u126 126),Z4141⟩,⟨Z970,Z2268,Z3566,Z970⟩⟩,⟨⟨Z262,Z1341,Z2639,Z3837⟩,⟨(R Z538 u15 15),(R Z1737 u42 42),Z2907,Z4025⟩,⟨Z790,(R u36 Z2017 36),Z3352,(R Z4162 u60 60)⟩,⟨Z1040,Z2368,Z3614,Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1062 85),Z2382,Z3619⟩,⟨Z287,(R Z1367 u59 59),(R (R Z2646 u113 113) u123 123),Z3873⟩,⟨(R u79 Z545 79),(R u36 Z1771 36),(R u57 Z2923 57),Z4033⟩,⟨(R u32 Z796 32),Z2025,Z3412,(R u32 Z796 32)⟩⟩,⟨⟨(R u1 Z45 1),Z1128,Z2416,Z3672⟩,⟨Z372,(R u21 Z1458 21),(R u62 Z2764 62),Z3900⟩,⟨(R (R Z588 u28 28) u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u62 (R u57 Z3106 57) 62),Z4088⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2076 57),Z3447,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1191 32),(R (R Z2460 u44 44) u64 64),Z3761⟩,⟨Z460,(R u32 Z1562 32),Z2813,Z3936⟩,⟨(R u79 Z648 79),(R Z1931 u46 46),(R (R Z3258 u123 123) u125 125),Z4124⟩,⟨Z943,(R (R Z2220 u105 105) u123 123),Z3515,Z943⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1239 57),(R Z2590 u113 113),Z3816⟩,⟨Z510,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2859,Z3986⟩,⟨(R u79 Z767 79),(R u101 Z1985 101),Z3322,Z4147⟩,⟨Z988,(R Z2275 u100 100),Z3574,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,Z2388,Z3641⟩,⟨Z293,(R Z1388 u89 89),Z2682,Z3877⟩,⟨(R u79 Z550 79),Z1785,(R u57 Z2927 57),Z4049⟩,⟨(R u79 Z807 79),(R u36 Z2030 36),Z3424,(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1140 21),(R u79 Z2421 79),Z3718⟩,⟨Z400,(R u85 Z1475 85),(R u62 Z2768 62),Z3909⟩,⟨Z612,(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57),(R Z4097 u60 60)⟩,⟨Z897,Z2170,Z3488,Z897⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1197 32),Z2483,Z3775⟩,⟨Z471,(R u79 Z1591 79),Z2829,Z3945⟩,⟨(R Z669 u69 69),(R u101 Z1937 101),(R (R Z3263 u123 123) u125 125),Z4132⟩,⟨Z954,Z2253,Z3522,Z954⟩⟩,⟨⟨Z175,(R u57 Z1251 57),(R (R Z2615 u52 52) u59 59),Z3826⟩,⟨Z520,(R u37 (R u1 Z1672 1) 37),(R Z2883 u64 64),Z4002⟩,⟨(R u79 Z773 79),(R u101 Z1995 101),Z3328,Z4153⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2299 u46 46),Z3579,(R (R Z1013 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1086 21),(R Z2406 u15 15),Z3656⟩,⟨(R u79 Z331 79),(R (R Z1393 u89 89) u123 123),(R Z2699 u100 100),Z3881⟩,⟨(R u79 Z556 79),(R Z1812 u100 100),(R u122 (R u121 Z2975 121) 122),Z4058⟩,⟨Z814,Z2046,Z3433,Z814⟩⟩,⟨⟨Z88,(R u85 Z1156 85),(R u79 Z2427 79),Z3724⟩,⟨Z405,(R (R Z1548 u96 96) u126 126),Z2776,Z3918⟩,⟨Z616,(R u101 Z1896 101),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),(R Z4115 u42 42)⟩,⟨Z903,(R (R Z2194 u44 44) u59 59),Z3501,Z903⟩⟩,⟨⟨Z146,Z1205,Z2487,Z3783⟩,⟨(R Z484 u42 42),Z1597,Z2838,Z3952⟩,⟨(R (R Z695 u30 30) u46 46),Z1958,Z3307,Z4137⟩,⟨Z962,Z2261,Z3557,Z962⟩⟩,⟨⟨Z184,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2620 u59 59),Z3832⟩,⟨Z532,Z1712,Z2894,Z4021⟩,⟨Z777,Z2009,Z3337,(R Z4157 u60 60)⟩,⟨Z1024,Z2359,Z3608,Z1024⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1108 85),(R u79 Z2412 79),Z3663⟩,⟨(R u79 Z343 79),Z1436,(R u37 (R u21 Z2720 21) 37),Z3885⟩,⟨Z567,(R u36 Z1822 36),(R u122 Z3090 122),Z4064⟩,⟨(R u21 (R u1 Z836 1) 21),Z2053,Z3439,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),Z2444,Z3756⟩,⟨Z429,(R u32 Z1554 32),(R Z2804 u126 126),Z3930⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 Z1908 37),(R (R Z3233 u59 59) u64 64),(R Z4119 u42 42)⟩,⟨Z930,Z2205,Z3509,Z930⟩⟩,⟨⟨(R u36 Z156 36),Z1220,(R (R Z2562 u52 52) u58 58),Z3789⟩,⟨Z496,(R u32 Z1614 32),Z2850,Z3957⟩,⟨Z723,(R u37 Z1971 37),Z3317,Z4142⟩,⟨Z971,(R Z2270 u100 100),Z3568,Z971⟩⟩,⟨⟨(R Z270 u5 5),Z1358,(R (R Z2641 u113 113) u123 123),Z3854⟩,⟨(R u79 Z539 79),Z1755,Z2908,Z4026⟩,⟨(R u32 Z791 32),Z2019,Z3378,Z4164⟩,⟨Z1041,Z2370,Z3615,Z1041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
