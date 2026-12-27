import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2443023 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315497029) (lf 1277980) (lf 57349)) (node (lf 14429642899) (lf 6241869853) (lf 14429642899) (lf 14429642899)) (node (lf 12483674284) (lf 130857454854310) (lf 12483674284) (lf 12483674284)) (node (lf 11732696719070832541742) (lf 69827176546398) (lf 11732696719070832541742) (lf 11732696719070832541742))) (node (node (lf 1105927) (lf 13893165199) (lf 139653412798566) (lf 1105927)) (node (lf 53330676293661) (lf 69825364451415) (lf 53330676293661) (lf 53330676293661)) (node (lf 62126769446959) (lf 15906472108) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738289045536) (lf 3227907) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 92918464454791) (lf 123709085556937) (lf 92918464454791) (lf 92918464454791)) (node (lf 56628003282983) (lf 17114587351) (lf 56628003282983) (lf 56628003282983)) (node (lf 409636) (lf 1144045712428351662) (lf 409636) (lf 409636)) (node (lf 1630279) (lf 3227943) (lf 1630279) (lf 1630279))) (node (node (lf 10134659219) (lf 122060287959238) (lf 10134659219) (lf 10134659219)) (node (lf 26940786663461) (lf 843875) (lf 26940786663461) (lf 26940786663461)) (node (lf 12886417590) (lf 1007667) (lf 12886417590) (lf 12886417590)) (node (lf 43985364631620) (lf 3162443) (lf 43985364631620) (lf 43985364631620)))) (node (node (node (lf 9798992004) (lf 15906513101) (lf 1638472) (lf 9798992004)) (node (lf 14429905047) (lf 15101305051) (lf 14429905047) (lf 14429905047)) (node (lf 7315234853) (lf 132506789404841) (lf 7315234853) (lf 7315234853)) (node (lf 140200686117047) (lf 140754603065534) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 4764917767) (lf 62127843434569) (lf 4764917767) (lf 4764917767)) (node (lf 12953329821) (lf 140202833862875) (lf 12953329821) (lf 12953329821)) (node (lf 62126769446953) (lf 62129856897071) (lf 62126769446953) (lf 62126769446953)) (node (lf 9445602264933595545760) (lf 3326211) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 110512261177481) (lf 132506252353737) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628540137479) (lf 53332689952801) (lf 56628540137479) (lf 56628540137479)) (node (lf 1499191) (lf 62129789829168) (lf 1499191) (lf 1499191)) (node (lf 47833655336967) (lf 3244331) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 1946329107) (lf 122060220711062) (lf 1946329107) (lf 1946329107)) (node (lf 26391030841352) (lf 7248560164) (lf 26391030841352) (lf 26391030841352)) (node (lf 106115557073053) (lf 67076786634802) (lf 106115557073053) (lf 106115557073053)) (node (lf 8560262142083443769540) (lf 3342667) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 2483200005) (lf 7449747535) (lf 1966192) (lf 2483200005)) (node (lf 51129505521685) (lf 15101304989) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228259887) (lf 1941613) (lf 4228259887) (lf 4228259887)) (node (lf 17114325179) (lf 141304358904033) (lf 17114325179) (lf 17114325179))) (node (node (lf 13355835527) (lf 53331750395921) (lf 13355835527) (lf 13355835527)) (node (lf 1351717) (lf 15101321431) (lf 1351717) (lf 1351717)) (node (lf 132504104607917) (lf 13503584177088541343790) (lf 132504104607917) (lf 132504104607917)) (node (lf 1613893) (lf 3227925) (lf 1613893) (lf 1613893))) (node (node (lf 26940249612297) (lf 120960776175764) (lf 26940249612297) (lf 26940249612297)) (node (lf 100617059377319) (lf 53332622835744) (lf 100617059377319) (lf 100617059377319)) (node (lf 34088551858198) (lf 141303419347177) (lf 34088551858198) (lf 34088551858198)) (node (lf 127007486189767) (lf 3244337) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 10537312389) (lf 15101272265) (lf 10537312389) (lf 10537312389)) (node (lf 8560118009301034123428) (lf 56631493189671) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 69823350956091) (lf 8523833403) (lf 69823350956091) (lf 69823350956091)) (node (lf 181425459019852) (lf 3318163) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 10000343173) (lf 7449862223) (lf 139650191573046) (lf 10000343173)) (node (lf 999903581619568790) (lf 69825498701915) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 7449600047) (lf 7584194605) (lf 7449600047) (lf 7449600047)) (node (lf 1581121) (lf 141303352131776) (lf 1581121) (lf 1581121))) (node (node (lf 40133315338247) (lf 123709085573321) (lf 40133315338247) (lf 40133315338247)) (node (lf 368677) (lf 14967070935) (lf 368677) (lf 368677)) (node (lf 483379) (lf 140203907735727) (lf 483379) (lf 483379)) (node (lf 1459208065542299652) (lf 3293463) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 7674638256168252833928) (lf 51682885648454) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127005875298439) (lf 8302034753247350751392) (lf 127005875298439) (lf 127005875298439)) (node (lf 104465954168982) (lf 9445818464106941382832) (lf 104465954168982) (lf 104465954168982)) (node (lf 127008023109831) (lf 3350935) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 47832446984199) (lf 6376087579) (lf 47832446984199) (lf 47832446984199)) (node (lf 385069) (lf 56631426072614) (lf 385069) (lf 385069)) (node (lf 69823216705591) (lf 999516) (lf 69823216705591) (lf 69823216705591)) (node (lf 5436448837) (lf 3252619) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 155653) (lf 7315628109) (lf 1376296) (lf 155653)) (node (lf 118209782145171) (lf 6510321741) (lf 118209782145171) (lf 118209782145171)) (node (lf 1417261) (lf 1071984270166769830) (lf 1417261) (lf 1417261)) (node (lf 106115691405495) (lf 69827176546366) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1543577607) (lf 16040714383) (lf 1543577607) (lf 1543577607)) (node (lf 53330676293649) (lf 69825364418639) (lf 53330676293649) (lf 53330676293649)) (node (lf 62125695688721) (lf 1957999) (lf 62125695688721) (lf 62125695688721)) (node (lf 4362469408) (lf 3252619) (lf 4362469408) (lf 4362469408))) (node (node (lf 110512261111943) (lf 132505178579145) (lf 110512261111943) (lf 110512261111943)) (node (lf 56628540153895) (lf 17114587343) (lf 56628540153895) (lf 56628540153895)) (node (lf 409620) (lf 1974385) (lf 409620) (lf 409620)) (node (lf 47834058006599) (lf 3309863) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 10403111059) (lf 122060287959190) (lf 10403111059) (lf 10403111059)) (node (lf 26940786663433) (lf 7315677221) (lf 26940786663433) (lf 26940786663433)) (node (lf 12886417576) (lf 811091) (lf 12886417576) (lf 12886417576)) (node (lf 40136872591368) (lf 3195211) (lf 40136872591368) (lf 40136872591368)))) (node (node (node (lf 1409359877) (lf 8707854109071898083468) (lf 1753174) (lf 1409359877)) (node (lf 118209782145159) (lf 123709890977949) (lf 118209782145159) (lf 118209782145159)) (node (lf 15906250925) (lf 128108608430249) (lf 15906250925) (lf 15906250925)) (node (lf 140200686117039) (lf 140754602934462) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 4765048839) (lf 53331750395977) (lf 4765048839) (lf 4765048839)) (node (lf 15100813469) (lf 15101321435) (lf 15100813469) (lf 15100813469)) (node (lf 62126769446929) (lf 69826438291535) (lf 62126769446929) (lf 62126769446929)) (node (lf 9445602264933595480224) (lf 3350935) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 112710479126669) (lf 6107619411) (lf 112710479126669) (lf 112710479126669)) (node (lf 10846928735012546469894) (lf 53332555735073) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 34638307680295) (lf 62129789599792) (lf 34638307680295) (lf 34638307680295)) (node (lf 56630687948871) (lf 3260715) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1946329093) (lf 15101272279) (lf 1946329093) (lf 1946329093)) (node (lf 26391030824968) (lf 6577225764) (lf 26391030824968) (lf 26391030824968)) (node (lf 103916332482716) (lf 1040507) (lf 103916332482716) (lf 103916332482716)) (node (lf 7969930299079227113608) (lf 3162451) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 4630683653) (lf 6375989319) (lf 2080894) (lf 4630683653)) (node (lf 8117288054694580748428) (lf 14832738461) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7449485359) (lf 925805) (lf 7449485359) (lf 7449485359)) (node (lf 140200551833775) (lf 141304358904001) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 11208417415) (lf 62128917192777) (lf 11208417415) (lf 11208417415)) (node (lf 3020234789) (lf 15101321423) (lf 3020234789) (lf 3020234789)) (node (lf 132504104607913) (lf 140203907735783) (lf 132504104607913) (lf 132504104607913)) (node (lf 5167980613) (lf 3277077) (lf 5167980613) (lf 5167980613))) (node (node (lf 7674566190327676371080) (lf 1761367) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 127005338443943) (lf 53332488618016) (lf 127005338443943) (lf 127005338443943)) (node (lf 30239925518358) (lf 9445818464107210014928) (lf 30239925518358) (lf 30239925518358)) (node (lf 127008023060679) (lf 3326257) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 85771907383428) (lf 123159866687688) (lf 85771907383428) (lf 85771907383428)) (node (lf 8560118005452542083208) (lf 61029808136231) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356211759) (lf 8255283293) (lf 35738356211759) (lf 35738356211759)) (node (lf 1695949) (lf 3211631) (lf 1695949) (lf 1695949)))) (node (node (node (lf 11074084997) (lf 7449731087) (lf 123158187999296) (lf 11074084997)) (node (lf 999903581619536014) (lf 53332690001999) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 11879702695) (lf 893005) (lf 11879702695) (lf 11879702695)) (node (lf 35738356162593) (lf 3162371) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 40134925950983) (lf 114912858284177) (lf 40134925950983) (lf 40134925950983)) (node (lf 303109) (lf 17114587355) (lf 303109) (lf 303109)) (node (lf 417811) (lf 140203773452495) (lf 417811) (lf 417811)) (node (lf 13758963909) (lf 3244321) (lf 13758963909) (lf 13758963909))) (node (node (lf 1204243) (lf 51682885648406) (lf 1204243) (lf 1204243)) (node (lf 1035923583082487942) (lf 9445746397716005191840) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101167352037526) (lf 9445818463007429755056) (lf 101167352037526) (lf 101167352037526)) (node (lf 1035941177416278150) (lf 3227973) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 1252030384766599174) (lf 122060556427418) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 163831125229612) (lf 60480052314150) (lf 163831125229612) (lf 163831125229612)) (node (lf 69823216672815) (lf 884828) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241787981) (lf 3187075) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 155655) (lf 14027432133) (lf 1490998) (lf 155655)) (node (lf 12282159239) (lf 6510321693) (lf 12282159239) (lf 12282159239)) (node (lf 3288703013) (lf 127558852591782) (lf 3288703013) (lf 3288703013)) (node (lf 106115691372719) (lf 69827176415294) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 4764803079) (lf 1712209) (lf 4764803079) (lf 4764803079)) (node (lf 1297071879269613584) (lf 12913288357932669026382) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 35737416605737) (lf 69826572574823) (lf 35737416605737) (lf 35737416605737)) (node (lf 7121298999747529801888) (lf 3293443) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 92918464454789) (lf 132506252353741) (lf 92918464454789) (lf 92918464454789)) (node (lf 56627600613383) (lf 1843297) (lf 56627600613383) (lf 56627600613383)) (node (lf 3355738132) (lf 62129856946225) (lf 3355738132) (lf 3355738132)) (node (lf 56630151028807) (lf 3162411) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 84672462880915) (lf 118761685827734) (lf 84672462880915) (lf 84672462880915)) (node (lf 26391030841380) (lf 7315431461) (lf 26391030841380) (lf 26391030841380)) (node (lf 549473243359494170) (lf 811059) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 43985364631560) (lf 3244363) (lf 43985364631560) (lf 43985364631560)))) (node (node (node (lf 2483101701) (lf 5436465223) (lf 1835104) (lf 2483101701)) (node (lf 10537361555) (lf 14832853149) (lf 10537361555) (lf 10537361555)) (node (lf 15906349229) (lf 132506789159081) (lf 15906349229) (lf 15906349229)) (node (lf 17114341567) (lf 1153061708313116862) (lf 17114341567) (lf 17114341567))) (node (node (lf 10134560903) (lf 62127843418185) (lf 10134560903) (lf 10134560903)) (node (lf 15101075617) (lf 123710025162959) (lf 15101075617) (lf 15101075617)) (node (lf 91882494582086001678942224) (lf 69826438291503) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9445602264933327044768) (lf 3211529) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 9731956871) (lf 5839151123) (lf 9731956871) (lf 9731956871)) (node (lf 10847144907794660253702) (lf 53332622934096) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 34638307581975) (lf 62129655382064) (lf 34638307581975) (lf 34638307581975)) (node (lf 56630687883271) (lf 3309867) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1243008891726479364) (lf 14564384969) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101716168319113) (lf 1892455) (lf 101716168319113) (lf 101716168319113)) (node (lf 1564735) (lf 1007707) (lf 1564735) (lf 1564735)) (node (lf 8560262142083443769480) (lf 3178845) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 4630814725) (lf 7449731143) (lf 126456051843126) (lf 4630814725)) (node (lf 10805797015) (lf 1826911) (lf 10805797015) (lf 10805797015)) (node (lf 4228243495) (lf 7584194637) (lf 4228243495) (lf 4228243495)) (node (lf 17114325175) (lf 141304358772929) (lf 17114325175) (lf 17114325175))) (node (node (lf 13355901063) (lf 53331750363153) (lf 13355901063) (lf 13355901063)) (node (lf 335909) (lf 17114603743) (lf 335909) (lf 335909)) (node (lf 132503030800529) (lf 132507192058031) (lf 132503030800529) (lf 132503030800529)) (node (lf 42336097181701) (lf 3293461) (lf 42336097181701) (lf 42336097181701))) (node (node (lf 7674638256168252850316) (lf 52232641470535) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100616656707719) (lf 141302345490649) (lf 100616656707719) (lf 100616656707719)) (node (lf 855785096552431766) (lf 9445818464107210014896) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 118210990497927) (lf 3211583) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 1237015) (lf 6376104027) (lf 1237015) (lf 1237015)) (node (lf 8560118009301034123400) (lf 60480052543558) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823350956087) (lf 8188166236) (lf 69823350956087) (lf 69823350956087)) (node (lf 1794255) (lf 3285391) (lf 1794255) (lf 1794255)))) (node (node (node (lf 10000375941) (lf 4058707078566841466894) (lf 126456722931776) (lf 10000375941)) (node (lf 1318945) (lf 69825498701911) (lf 1318945) (lf 1318945)) (node (lf 16040583343) (lf 892973) (lf 16040583343) (lf 16040583343)) (node (lf 4362584112) (lf 3187075) (lf 4362584112) (lf 4362584112))) (node (node (lf 40134925950981) (lf 132506252353743) (lf 40134925950981) (lf 40134925950981)) (node (lf 95119098552453) (lf 140202699579599) (lf 95119098552453) (lf 95119098552453)) (node (lf 3959873587) (lf 140203773452463) (lf 3959873587) (lf 3959873587)) (node (lf 13490495621) (lf 3293473) (lf 13490495621) (lf 13490495621))) (node (node (lf 1543675923) (lf 47834259308566) (lf 1543675923) (lf 1543675923)) (node (lf 1035927981531652230) (lf 9445746397715736690848) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 104465886920854) (lf 1007715) (lf 104465886920854) (lf 104465886920854)) (node (lf 1035945575865442438) (lf 3293509) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 1252047976952643590) (lf 1810525) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1433773) (lf 131407143297191) (lf 1433773) (lf 1433773)) (node (lf 11732417495893935570990) (lf 2089087) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 7315529805) (lf 3219847) (lf 7315529805) (lf 7315529805))))) (node (node (node (node (lf 141838207991812) (lf 14832771277) (lf 1572928) (lf 141838207991812)) (node (lf 14429642887) (lf 12839366271999406604316) (lf 14429642887) (lf 14429642887)) (node (lf 7315267629) (lf 132506789404873) (lf 7315267629) (lf 7315267629)) (node (lf 12953575607) (lf 140754603065566) (lf 12953575607) (lf 12953575607))) (node (node (lf 2617434119) (lf 53331750412361) (lf 2617434119) (lf 2617434119)) (node (lf 10805813393) (lf 123710025195735) (lf 10805813393) (lf 10805813393)) (node (lf 62126769446957) (lf 62129856897103) (lf 62126769446957) (lf 62126769446957)) (node (lf 9445602264933595545776) (lf 3318163) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 110512261111941) (lf 132505178579089) (lf 110512261111941) (lf 110512261111941)) (node (lf 56628540203047) (lf 53332690051105) (lf 56628540203047) (lf 56628540203047)) (node (lf 294932) (lf 62129789829200) (lf 294932) (lf 294932)) (node (lf 56630687899719) (lf 3195179) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1220629) (lf 999917878962077846) (lf 1220629) (lf 1220629)) (node (lf 22542538801160) (lf 7248560196) (lf 22542538801160) (lf 22542538801160)) (node (lf 106115557187741) (lf 679987) (lf 106115557187741) (lf 106115557187741)) (node (lf 43985364615176) (lf 3293515) (lf 43985364615176) (lf 43985364615176)))) (node (node (node (lf 4630585349) (lf 6376005711) (lf 1884262) (lf 4630585349)) (node (lf 14698127515) (lf 15101305037) (lf 14698127515) (lf 14698127515)) (node (lf 3288719399) (lf 131957033582760) (lf 3288719399) (lf 3288719399)) (node (lf 140200551866551) (lf 140203706269886) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 13355786375) (lf 62128917192781) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454621) (lf 140202833862871) (lf 123708011454621) (lf 123708011454621)) (node (lf 132504104607919) (lf 13503521126143398363182) (lf 132504104607919) (lf 132504104607919)) (node (lf 9445602263833815416992) (lf 3178773) (lf 9445602263833815416992) (lf 9445602263833815416992))) (node (node (lf 13892722831) (lf 1522266157846519826) (lf 13892722831) (lf 13892722831)) (node (lf 10847144912193109417990) (lf 53332622934048) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 34088551858214) (lf 141303419363537) (lf 34088551858214) (lf 34088551858214)) (node (lf 118211393167559) (lf 3326251) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 10537312403) (lf 123709622509769) (lf 10537312403) (lf 10537312403)) (node (lf 6789194545579406164104) (lf 61029808365607) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356244535) (lf 1007675) (lf 35738356244535) (lf 35738356244535)) (node (lf 8560262142083443753096) (lf 3211615) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 9463472261) (lf 5302181903) (lf 131953610063926) (lf 9463472261)) (node (lf 12819062935) (lf 53332690034775) (lf 12819062935) (lf 12819062935)) (node (lf 7449468967) (lf 7584194637) (lf 7449468967) (lf 7449468967)) (node (lf 17114325167) (lf 141303419248833) (lf 17114325167) (lf 17114325167))) (node (node (lf 1122313) (lf 62127843385361) (lf 1122313) (lf 1122313)) (node (lf 3020201989) (lf 140202699612375) (lf 3020201989) (lf 3020201989)) (node (lf 450611) (lf 140203907735759) (lf 450611) (lf 450611)) (node (lf 4899512325) (lf 3211543) (lf 4899512325) (lf 4899512325))) (node (node (lf 7674638256168252850312) (lf 52232641470487) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 127005875314855) (lf 9445746397716005191888) (lf 127005875314855) (lf 127005875314855)) (node (lf 104465954168998) (lf 9445818464107209818288) (lf 104465954168998) (lf 104465954168998)) (node (lf 127007083520135) (lf 3277119) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 47832446984211) (lf 6241869907) (lf 47832446984211) (lf 47832446984211)) (node (lf 8560118009301034107016) (lf 60480052543526) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 69823350956079) (lf 999532) (lf 69823350956079) (lf 69823350956079)) (node (lf 14631420108) (lf 3342703) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 11074183301) (lf 16040714439) (lf 131956831289446) (lf 11074183301)) (node (lf 35736342732817) (lf 69825498701903) (lf 35736342732817) (lf 35736342732817)) (node (lf 16040452239) (lf 16108069036) (lf 16040452239) (lf 16040452239)) (node (lf 4362584096) (lf 3195139) (lf 4362584096) (lf 4362584096))) (node (node (lf 9740061023700435124228) (lf 132505178595473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 14967038159) (lf 1368103) (lf 1368103)) (node (lf 3691405331) (lf 1080995317645164718) (lf 3691405331) (lf 3691405331)) (node (lf 13758931077) (lf 3211559) (lf 13758931077) (lf 13758931077))) (node (node (lf 5570207763) (lf 51682885550102) (lf 5570207763) (lf 5570207763)) (node (lf 1384489) (lf 9445746396616225063072) (lf 1384489) (lf 1384489)) (node (lf 106115288719529) (lf 1007699) (lf 106115288719529) (lf 106115288719529)) (node (lf 1646665) (lf 3342661) (lf 1646665) (lf 1646665))) (node (node (lf 12282159251) (lf 6510321755) (lf 12282159251) (lf 12282159251)) (node (lf 1532079) (lf 130857454854342) (lf 1532079) (lf 1532079)) (node (lf 11732696719620923932718) (lf 69826438225983) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 6241755205) (lf 1179664) (lf 6241755205) (lf 6241755205))))))
set_option maxRecDepth 65536 in
private def p2443023 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe12211c1c704b1 0xd7c1c2442586d6 0xaf615e8260884f 0xe0a214c1c704bd) (w 0x4dc0a8442b864a 0x10be17082f4885b 0x562218c3fd07c5 0x57c2034433832a)) (q (w 0x99221ac4050806 0xd7c1c0443783a6 0x754133443984b2 0x1ee1db807a84cf) (w 0x51221dc1bb04a1 0xe9c1dc4145826e 0xf341f883e6874f 0x10e21dcc0fb03e2))) (q (q (w 0x2210bc2170436 0xeac1e7421b83aa 0x63404d43cf81f6 0x10f61b282ea8873) (w 0x40221fc1d504c9 0xf3407d418f831e 0x2b415a8438879b 0x110614283788873)) (q (w 0x10ea221c31306f5 0x10c41f944458526 0x111e197843183e2 0x1c1e483f90741) (w 0x112e09b81408893 0x962226c35d05d1 0x4dc0a7444f853a 0xbae05a82ea88a3)))) (q (q (q (w 0x3921d4c3ab0751 0xdac1bc43ab816a 0x6a60c181a888a7 0xc841ac810b06a5) (w 0xc641bb435386a6 0x115e1a2837688ab 0xe861d183a1000d 0xd541ac82090641)) (q (w 0xe8e1e783f68643 0x3ea224c44901f5 0xd7417343c98792 0xf961f281f088b3) (w 0x116e15d808f04f5 0xe6e1ce839b000d 0xe3a1cec07504bd 0x5c41d1445d8576))) (q (q (w 0xe041c28119065e 0x117e09b81528747 0x192230c36106f1 0xe3a032c06f011a) (w 0xd840a144638322 0x119e1af825888cb 0xd52234c1b104a1 0xbd2104c3590412)) (q (w 0x11b612e846b86c6 0x982237c3250701 0x5a40804471854e 0xad41c5416782ce) (w 0x11d617082f688e7 0x11de195832d0771 0x59a23cc36305f1 0x6be0d681af030a))))) (q (q (q (q (w 0x4bc08081670351 0xbd20d4c1af0262 0xdac1c041af86ba 0x11f615882dc88f7) (w 0x11fe11e82ad05b9 0x942240c31306ed 0x704182448384fa 0x121623c825c860b)) (q (w 0x98a243c18902ad 0xea4003448984d6 0x122e06c815a8753 0x63a246c1c705f5) (w 0xc8c1c7418f8326 0x71c17082f88327 0x92418381ec891f 0x3f407f816a860f))) (q (q (w 0x5ae1b5838281ff 0xe2a0ebc1d7060d 0x6441c5430782da 0xa8c10b44918202) (w 0xe961d28006842f 0x3ea003c39f000d 0xf1c07d439f878a 0x3ee1e580fa878b)) (q (w 0x7c21e3c3e103e1 0xf9c0f843cb87c6 0x7c61f481f087c3 0xe7a127c3eb049d) (w 0xfec1e3439f87f6 0x93e1fd824e878f 0xf12003c3fd000d 0xff41e543c587fa)))) (q (q (q (w 0xec61fc83b08797 0xf6a1e0c3f90781 0xfd407d43db87f2 0xed61f883b481f7) (w 0xf721dec3f10779 0xfc41d243dd87e2 0xf861f883e0874b 0x5021e9c3d907a5)) (q (w 0x11221ecc0b5087a 0x50a1f1c13b0272 0x63c0ac43e7826e 0xfae11e82d687d3) (w 0xd841f8c0b50281 0x8cc0f343f58902 0x304062844887f3 0xfee09f81508183))) (q (q (w 0xaf21fec36702a1 0x6340d542bd839e 0x124e11782d2887b 0xb9a133c08704cd) (w 0xdac24044958626 0x10fe043843e892f 0xe3a24cc36f06f1 0x44c1c1449b831a)) (q (w 0xe4c21e449d8222 0x127e0e98260887b 0x4c0dc83a907bd 0xf7e13682628753) (w 0xb8c1b444a18112 0x10f6054843c8947 0x11d2014c02905f1 0xbd223ac113021e)))))) (q (q (q (q (q (w 0x9c01444a58432 0xd6619983588053 0x93e13b805f049d 0xe1213bc08902b9) (w 0xa2253c17106e2 0x8441c044a985c2 0xdda255c29f05a2 0x5c40cf44ad863a)) (q (w 0xdce1b984a2895f 0x12b222cc45906ed 0xdea251c31d089a 0xccc1cc44b1820e) (w 0x10da259c38b071e 0xb04250443784da 0x6341c9838a8943 0x12de1b88382896b))) (q (q (w 0x60225cc3f7065d 0x129c1dc418187ae 0x127e136849e87af 0xf82253c1970715) (w 0x10ca25dc29f0532 0xc4c1a644338112 0x12fe10f838e897b 0xb3a118c23105a5)) (q (w 0x7e417344c1850a 0xb9e1b6837483f3 0x130e0e782bf04c1 0x7aa08ec11d067d) (w 0x7fc0dc44c5805a 0xcde19b8352898f 0x12920d0c4750341 0x53a0e2c2e1038a)))) (q (q (q (w 0x54a1a9c173018e 0x83417a44a58192 0xfcc19844c98422 0x15c00b80548663) (w 0x1561af8378802f 0xb721f9c07502a9 0x1162265c2b30472 0x8cc16844598626)) (q (w 0x11e623c8422899b 0x5b403a8155017e 0x133e0e384250852 0x125210bc2170439) (w 0x12c40d1421d85c2 0x115e22b8382892b 0x942268c13706d1 0xe1a269c071037a))) (q (q (w 0xad41c644d58666 0x136619182f489af 0x136e130803504c5 0x4761c3811d0715) (w 0x67226ec2b305b1 0x5d40a844df82ea 0x8dc1a544e1826e 0x12c02c44e38256)) (q (w 0x19c1f34059848e 0x7460e881ec848f 0x7ba0f6c1db04c1 0x6540ae44e58492) (w 0x13a617c80bf09cf 0xe440f9823d066d 0x5bc02e844883e7 0xcde0a7835302a6))))) (q (q (q (q (w 0x1126101827503e1 0x13ae0bc817b0771 0x8b41ba81ff03c1 0x64077422d862e) (w 0xf8c0a1401f803e 0xf8e1b5844081df 0xcfa276c10906f5 0x50208fc11f0446)) (q (w 0xac12e433f89da 0xba2276c07902a6 0x8040f044ef8626 0xc8c14a838c89e3) (w 0xdac14e846e89e7 0xdac14e838089eb 0x13e6160848889ef 0x13ee1c983330641))) (q (q (w 0xb7a234c06708d1 0x128a27ec24904e2 0xb8417544a3820a 0x13fe05a844a85d7) (w 0x6e61f283db0371 0xb8417ac1c705e9 0x92413882d687b7 0xf2c1f782a48a03)) (q (w 0xfbe0e3825c854b 0x140e03b813f02a5 0xe3a282c28506f5 0x634239433d867a) (w 0x141e0e9847088e7 0x142615082a30771 0x142e16881fb059d 0x332286c2270771)))) (q (q (q (w 0x32a287c3a50786 0xd2a065c3c90782 0x70c0f0434b8466 0x2842604227844e) (w 0x31c0bd84508983 0xf1c1f682868a23 0x43408581aa850f 0x1ee003807a821b)) (q (w 0x5020c0c0fb0301 0xa5c1f241ab8172 0x44c19743c78536 0x94400c81ea87db) (w 0x30c2284513837a 0x10ae1b5842a8a2b 0xdd228bc0bf02ad 0x7041ce451986d6))) (q (q (w 0x9341b4439d82ba 0x147603b825a8a37 0x30228fc07502b1 0x7b2060c1390276) (w 0x71c23c452189b6 0x73403c848488f3 0xfce0b683f2839b 0xf0a242c36b06ed)) (q (w 0xd8c17a43c3874a 0x6c424145238846 0xc601881da8363 0x120e17080b509dd) (w 0x133a277c18d0711 0x4e40a044cf853a 0xa7c19583808a4b 0x149e0b6838e853f))))))) (q (q (q (q (q (q (w 0x14a6158826b05b1 0xa8412c452b8522 0x192296c1c70496 0x5c425b406580fe) (w 0x14c61b783768a5f 0x224299c2b10911 0x14de1b5846e8a6b 0xd1a29cc3c5077d)) (q (w 0x14ee18b837503f6 0xf3229cc5390199 0x8c229ec17702e2 0x5bc1dc42318506) (w 0x150603c83a08a7f 0xe6c2a1c3af00d9 0x32606481cc8737 0x73608a811905ed))) (q (q (w 0x67422880e10281 0xbde10a847a81c3 0x5fa2a2c02b01cd 0x4ac1a6417f87aa) (w 0x152605a81468a8f 0x4022a5c0b9028d 0x60e0ac8183030a 0x616005801101d5)) (q (w 0x8561068215068d 0x3aa2a6c0b3028d 0x88c1c740eb820e 0x6541c542238136) (w 0x9601285448a9f 0x974013802301cd 0x1dc12e4025804a 0x154619983888a8b)))) (q (q (q (w 0xfea2a9c1890715 0x2440cf43fb80ee 0x155e09e83688aab 0x155a2acc05d00f5) (w 0x2b4206455786de 0x15760b983cc8ab7 0x157e08b811502d5 0x7922b0c13709d9)) (q (w 0x48c05245638072 0x8e01181e48247 0x48e1dd81230791 0x5022b2c1970201) (w 0x65c19e436186c2 0xcf610f8386832f 0xfec066c1150199 0x4240a045678a06))) (q (q (w 0xe0c1f6819c8ad3 0x6a61cb81a887db 0x7822b5c49d0339 0xa540c941fb83f6) (w 0xcd619a83008327 0x6ba2b6c1fd03c1 0x37400f41af864a 0x129e2538490803f)) (q (w 0x59c0b483390641 0xc860bb856a82d3 0xb7a06ec11b01b9 0x5bc2ae411b848a) (w 0xce611a81e485bf 0x33a0c8c1910ac9 0x2cc0a040cf8786 0x141e13785068787))))) (q (q (q (q (w 0x14aa239c39508e5 0x2bc0d4452b8156 0x6a60028566815f 0x2620b4c39302d1) (w 0x2842004099811e 0x49c09083ce8abb 0x49e11c84dc8243 0x55a182c305089d)) (q (w 0x2ec07744dd831e 0xc0a077c54b028e 0xe040b68323073a 0xa74182835f084e) (w 0x4e609c81428607 0x1e40a9802b04bd 0xc1611b85628057 0xe761cd80110281))) (q (q (w 0x96a213c24d0a39 0x14761cd8559049a 0x51a026c04d00a5 0x12e2029c3d908d2) (w 0x4ec1d44469879e 0xd8c12c43a9828e 0x12e615484d486c7 0x148a122c24506ad)) (q (w 0x11b21abc2950646 0x18403944f389e6 0x9c412082d680e7 0x148e0bc83cc85af) (w 0xf622a5c4270735 0xea605a83f10752 0xe061c08119065d 0xf9a2acc0110735)))) (q (q (q (w 0x1dc2a0439d873a 0xf2c08b83308a83 0xf12198c3db091e 0x9342a243cb82de) (w 0x3c01f83ad000e 0x71c06481e103ca 0x3e11d81d0800f 0x73201fc1370739)) (q (w 0xbc0f441d186ca 0x2140ae402f83de 0x8ee05684fc810b 0x12921b2c3fd07dd) (w 0xb7c1e483a50a82 0x53417d439d82de 0x36404243ad88da 0x36602e839a810b))) (q (q (w 0xdc61b881790709 0x1e428780bb0281 0x4dc22883fb02a2 0x13f6135826087fb) (w 0xe841f282810735 0xaac14482d88a1f 0x132410783628a83 0x9bc0e7826086c7)) (q (w 0xa3422d41cf855a 0xcec0ec82fe88b7 0xbfe2a5851c83b3 0xc8c1c6829508f1) (w 0x9d412c433b85f6 0x7fc0fd44798496 0x7fe101828683f7 0xc4c22c81b106f5)))))) (q (q (q (q (q (w 0x132629883cc8363 0x4b228ec2130771 0x76c27e43d187a2 0x10ac1f9846c8a8b) (w 0x5e425b43f3864a 0xb9e13f82e688db 0xb6a103c20705b5 0xa9c2a242db8512)) (q (w 0x22427341f583ea 0x5d422b84de896f 0xb04134445786d6 0xd1c191849a89bf) (w 0x115405c83608937 0x1196232848089cf 0xa5c166454580ce 0xab426d454b8466))) (q (q (w 0x159615384da8ac7 0x9722b3c39109a9 0x7340d0456b86be 0x11841f841a185c2) (w 0x8ac14182d288c3 0x4a6094819c8adf 0xa36149828d03ed 0x68a08dc28f0235)) (q (w 0x9fc1674571820e 0x15d60b6842c8ae7 0x135a2bbc175033d 0xb0425a44d78646) (w 0x15e60448268896b 0xe12014c0290949 0x20c0ad43818702 0x46e1cb811a8107)))) (q (q (q (w 0xd8a0adc1070909 0x61c0ab4363841a 0x122e045848a82af 0xb561c782d50711) (w 0xd1410c8275088d 0x6741c283830226 0x114c1b583770406 0x6ec12181ee8227)) (q (w 0x4440fe83b88487 0x12640d1819f06f6 0x80c2184345892a 0xdac229837707da) (w 0x8641b5837904ea 0x12b21c2c16b084a 0x9fc28643ed86be 0xb3e28582cf05a2))) (q (q (w 0x3360a880cd02a5 0x10c61ae84d9071d 0x115e0ba84570709 0xe9428c81b50ad9) (w 0xcb423b83cd03f6 0x6740838376836b 0x155c177814e820f 0xa840da8257027a)) (q (w 0x71c21283fb06ca 0x92c0da413d8192 0x5e41bf84270846 0x4f60e380c9027a) (w 0xf8410881b703c1 0x14640fe84f0829f 0x8c1d041b583f6 0x9341dc814f0422))))) (q (q (q (q (w 0x11ec12f82590496 0x8e1e683c90a12 0x53e212811908f5 0x88a12bc28f05ad) (w 0xe4425c42238586 0x63e0c7838a84bf 0xa8624281090895 0xb5e1b6827506f1)) (q (w 0x11f21b2c2af09b5 0xbda103c2b1040e 0x24422942f78426 0x844107847a86ff) (w 0x45408c82fa8423 0xb6e15582da85f7 0x9ea1e4c29109a5 0xe72047c08f0516))) (q (q (w 0xe4c1ac428b86a6 0xe7618e848486b3 0x14020a7c29d029d 0x85412c447d8722) (w 0x6fe0df8250842b 0x121211dc3970475 0xe3a0ffc45303fe 0xd2a134c26905fa)) (q (w 0xd1416942fd8646 0xb340fe8374868b 0xe4c2a941fd8506 0xdd625d847a8697) (w 0x159a24ac173073d 0x88401844a5856a 0x15942b181f68063 0x12b600981b88443)))) (q (q (q (w 0x6fa0d7c1af08dd 0x1bc004446f851e 0x2a420044b980e2 0x23e155808e89b3) (w 0xa8421281fd09d5 0x2041ef42ab86d6 0x134c261828c89e3 0x9b413384f10012)) (q (w 0x10ee147843a84cf 0x7ba261c13b0a35 0x144c00c81d3061e 0x9bc120828f08de) (w 0xa3c11d430f837a 0x9c41cb84ca88df 0x8ea265c1f7015a 0x8ee20884cb0512))) (q (q (w 0x10ea265c27d08c1 0x11bc11d443b84e2 0x5f211dc4090822 0x4240a3417d87aa) (w 0xf140be4109890a 0x26615d809882fb 0x14e26580b500a5 0x274169828509b1)) (q (w 0xe8c0e180228577 0x7dc14681be8047 0x43e08783fc837f 0xb7c03c80110749) (w 0x140c0a081430356 0x1e609b845102a6 0x592070c13701c1 0x864234844704f2)))))))) (q (q (q (q (q (q (q (w 0x70e0ba80e082cb 0x7da13cc44d06ed 0x15a41bb42df8482 0x98419e85208747) (w 0x2440a1433d855e 0xe9609b857708a6 0xf921eac16f0929 0x1ac27683a10636)) (q (w 0xdec1af836d00d2 0x1a609b837907ce 0x1a41bc820d08cd 0x83619984ee80d7) (w 0x129a125c24b09a1 0xd9c1d143798582 0xddc082836087fb 0x150a082c5710346))) (q (q (w 0x1a2127c24f00be 0x1ac1664069850a 0x1a614280690536 0xb7a035c4590821) (w 0x9b415e42398472 0xb7e157847c857b 0x9bc28984710471 0x2742bb841c8473)) (q (w 0x140416c8421072e 0xa9c137824905be 0xb7e29a8507082a 0x11641bd80bb098d) (w 0xf341ee83130282 0x54c2738531022a 0xb7c20f8313085a 0x77c1318075026e)))) (q (q (q (w 0x141c20a82a704de 0x91c21d41158a6a 0x7da123c535082a 0x91c08ac1cf022a) (w 0x7ac0168008848f 0x10dc0e9823900c2 0x9040dd843b048e 0x992016c26f022a)) (q (w 0x7a08ac1d5098a 0x2b407e810b02c2 0xc3c1058529063e 0x14d40308009003a) (w 0x45421d802d05da 0x7e13782410376 0x1860d783e70831 0x82a00fc01f0a65))) (q (q (w 0x6400e81ef06a2 0xac412b848900e6 0x9bc12081bb003e 0x66120852b0876) (w 0x122404a827b03ed 0x10ba00ec019039e 0x106200fc45d0646 0x7c20883e7092e)) (q (w 0x7dc124827b012e 0x122400e81c105b2 0x14d413781cf09fa 0xa540338019005a) (w 0x7c030841080e7 0xb6413d8249012e 0x13f40e0801d03ee 0x1cc15881cf0912))))) (q (q (q (q (w 0x64016853504de 0x6f4004401d80ce 0x741108251003f 0x9ea00ec26f0032) (w 0x7dc153826300c6 0x9bc00c81cf003a 0xa3c0e781f68033 0x5aa00cc0190512)) (q (w 0xadc1c3401d89d6 0x2cc0ad80e4805b 0x18e05980ea80c3 0x1ce1c9812f034d) (w 0x114204ac09d05a5 0x149204bc1170232 0x11ac12c40e5816a 0x3ae14d83270396))) (q (q (w 0x5aa04bc0970705 0x9c21640fd865a 0x5cc1e5410b88a2 0x174066842d077e) (w 0xfba002c137000a 0x336145814d049a 0x142204bc17b012d 0x14dc29d852f02ee)) (q (w 0xdac22a83250856 0xcac1518216822b 0x152409641178422 0xf4c143809f0aaa) (w 0x6741018449058e 0x114c13a819f090a 0x5ac19681070656 0x61c203816d084a)))) (q (q (q (w 0x44c203410786d6 0x41e0c3816d020e 0x41c0b583250225 0x41e0c3840702da) (w 0x41e08381950825 0x4b60bd82a10a45 0x100a097c2370a8d 0x3cc20140f781ee)) (q (w 0x5361c9820c81e7 0x9e2087c10f08a1 0x864234415b816a 0x36600880d882f7) (w 0x6be216810b8216 0x10320e7c2710791 0x28c20641d38aba 0x75616b85728147))) (q (q (w 0xffa0f5c30d0805 0x1c40df40a38146 0x1ce0c5807280e3 0xc820c5c01903e9) (w 0x72c08b41bf86d6 0x2f605e8402822f 0x100a099c1330805 0xc2c20141cb8612)) (q (w 0x57e0af840283eb 0x100a09ac1350805 0x11420140498092 0x1060208402808b) (w 0x100a021c0430805 0x34c20140d181a2 0x35e06b840281a7 0x100a023c0470805)))))) (q (q (q (q (q (w 0x35420140ed81da 0x3c6078840281ab 0x36a07ac0f50805 0x37c0b140db81be) (w 0x18e031848481bf 0xe020b1c13301e9 0x3440b3420b8976 0x2240c38155034a)) (q (w 0xe4419e420d82be 0x6b2108c26b0032 0x9210bc13302be 0x960a083a906ce) (w 0xb4c10782d70689 0x3b40418008841f 0x57c0b1401b8036 0x35c0af84868107))) (q (q (w 0x354045815481db 0x3560a6841a8117 0x6c20aac5450361 0x3ca0b1c3e700ce) (w 0x1b206ec0f701ba 0xd4c08740f78986 0x5cc09b80e1033a 0x54009814481c3)) (q (w 0x14c41e2817e802b 0x96a087c31309ce 0x3320b9c25d0426 0x5dc07e40cd8296) (w 0x11ec0e6851c81fb 0xb8423b8383085e 0x2e4174414b86d6 0xcc06d4177863a)))) (q (q (q (w 0x4cc09884dd0306 0x57c0c481a700e6 0x6240af808a8067 0x72c069833480e7) (w 0x36e15683ea81a7 0x4c6157836503d9 0xd64104823d03ed 0xccc12f81cb0266)) (q (w 0xb6c23f81f682ff 0x9ac0568183840e 0x60e1358182815b 0xb7416d82b303ed) (w 0xb042a7411b8236 0x48609081f0839b 0x266111809903ed 0x5bc16781c50771))) (q (q (w 0x67c082856f03aa 0x14fa0b7c13706a6 0x67418c8119064e 0x466095812f09c6) (w 0xd8c15284270a1d 0x11e40fd8119000e 0x123208cc0110886 0x13c0fb412b817e)) (q (w 0x340058144825f 0x602006c01507f2 0x51609c814303a2 0x135203fc07f02b9) (w 0xc020e2c391055e 0x7460e5833301ae 0xe4c01681d903ed 0xccc0e582090666))))) (q (q (q (q (w 0xeba016c1330726 0x4403681af07aa 0xc120f6c00503b3 0xbfc1f341c98392) (w 0x1b41f341f180d2 0x6a61d883c10352 0x14c41af85610a71 0xc4c273848100f2)) (q (w 0x576134815c840f 0x732104c399060d 0xa0c24941cd8732 0x4a618381288427) (w 0x17609f805d02a5 0x9209fc1370785 0x1d42ba4025816a 0x112a0a9c38b04c6))) (q (q (w 0xbf41c641af835e 0xf9a0cdc16d0336 0x11400441af835e 0x66c0d742218082) (w 0x1014160816f0142 0x10241cc8411081e 0x4720cdc407081a 0x66c15e83990582)) (q (w 0x234004411d839a 0x12c02080450126 0x10609a80590526 0x21c04080170011) (w 0x7dc04c823f009e 0x116c09a816d0082 0x2840e980a3035e 0xf9c0b78067013a)))) (q (q (q (w 0x4742028409081e 0x1304142820e802f 0x101c00b840c8083 0x9ac0aa8416802f) (w 0x114293842c808b 0x13f410f84f900ea 0x114083838e808b 0x9ac09884fd043e)) (q (w 0xb841b44045823a 0x94c21883e7049e 0x13e142800d026e 0xd402780950135) (w 0x103c0e0803103b6 0x43a01ac4090466 0x1d422f842d018e 0x63401a804f89be))) (q (q (w 0x1014208840d081e 0xd6022819906fa 0x103c027818d097d 0xdf401a84050822) (w 0x101201ac0450332 0xd4135839502a6 0x76c2bc4035808a 0x13e01a804500e6)) (q (w 0x62402784bf0af1 0x56201ac035008a 0x6240af80458112 0x10041428442809f) (w 0x64133840d0822 0x2840204035806a 0x40c00281d90083 0x112c1f381970922))))))) (q (q (q (q (q (q (w 0xbb42068405080e 0x126a002c0350732 0x127c20482330626 0x10340028411006a) (w 0x9ac0b18410800b 0x734002c405000a 0x1429a8005009e 0x6441a7838e800b)) (q (w 0x7bc06e80bd06f2 0x58410d81bd008e 0xf7c26d82610102 0x1400b81eb04da) (w 0xf9a00bc005096a 0x101c225804103da 0xb41768405006b 0xccc23181010206))) (q (q (w 0x103400b800501a6 0xb61a58406802f 0x14c417184e9081d 0x44408281810a4a) (w 0x5241be81a3033e 0x704002802d013a 0x6542bc80310136 0x5c25080170112)) (q (w 0xb406b84b6805b 0x7141084017802e 0x101a002c005002e 0xe6400284110252) (w 0x1427f8404802f 0x14241840e805b 0x13c044815c809f 0x104401680170312)))) (q (q (q (w 0x1406f8432802f 0xb400b834b005a 0x101c0208400802f 0x5c1358052805b) (w 0x15a002c2c1000a 0x5e0538059025e 0x16400b823f03ed 0x3140734017826a)) (q (w 0x29c00b404f8076 0x15e08f838c802f 0x2b202cc0a90419 0x57c0574073872e) (w 0x3c4245801a8103 0xc601885788037 0x26a043c08f03ed 0x1012018c0890062))) (q (q (w 0xa3c0fb40898a6a 0x23e196817c811b 0x71c192812b07e5 0x2a40b381a48127) (w 0x924138811a812b 0x35c1814099872e 0x73c03280088137 0x29e04f85768143)) (q (w 0x2b620985770809 0x10e415a818d00ad 0xeb4215405780ea 0x10c00440af864a) (w 0xa6c1984043808e 0xbc0ee4047852e 0x125c209402f83d2 0x12ea062c411017b))))) (q (q (q (q (w 0x55c20340c7836a 0x34e20280d7086a 0x21612880850971 0x21400482050099) (w 0x13cc21440098096 0x340d4404b838e 0x103c20380ed080a 0xa14266856f078e)) (q (w 0x102c208823305a6 0x13620680c5000a 0x1340cc8209033d 0x103420884cd052a) (w 0x48c1a6404d818a 0xf1c24c833f062e 0x2940e481f1058e 0x3403481a90776))) (q (q (w 0x1012006c233026e 0x1034208800d01da 0x103c06280050816 0x7da006c407009a) (w 0xb0c14680710012 0x41c03282210966 0x28c22d8163080a 0x274006819903a6)) (q (w 0x142088273009a 0x2620781df018a 0x22006c27f0a95 0x314002827300a6) (w 0x128c264400983be 0xf8425e84750626 0x38c00380ca809b 0x12c402882f9004e)))) (q (q (q (w 0xd341ae856b0652 0x84c1168499068e 0x7940268283062e 0x3400480eb038e) (w 0x1044206840b0466 0x5aa003c0c5000a 0x260be842502f6 0x11dc1dc82fb02d5)) (q (w 0x45c29681b50212 0x104a006c139038e 0x1405e402788e6 0x1042026c4110816) (w 0x1c0138051892e 0x104c22b8088804f 0x101c003840b000a 0x3841034071804e))) (q (q (w 0x8a409040858822 0xb52044c3470692 0x14c41b680890646 0xc4c24081b10366) (w 0x41c232806700d6 0x1442098085080a 0x1c013840700e2 0x10d404940278822)) (q (w 0x71c0578115080a 0x14602680270822 0xe540c680570095 0x112a02bc2ed000e) (w 0x15c20383e70232 0x71c00382c50192 0x104c02680270822 0x147c025405780a2)))))) (q (q (q (q (q (w 0xad4218848080e3 0x1c02b8405020e 0x1340138411038e 0x1042003c0510826) (w 0x20a003c00707ea 0x72c099815f0036 0xa6400e401b81ae 0x15bc2558381065e)) (q (w 0x1494004402786d6 0x12742af80e88013 0x1cc003404d86d6 0x4cc0b4843c80a3) (w 0xbdc0d9820a80af 0x8d41b5833903ce 0x6c1f3840480e7 0x1c207840b080e))) (q (q (w 0x1422b84128107 0x2260838276810b 0x103c042840501ae 0x20e2058083010b) (w 0xe4036853900b9 0x9c05280730016 0xf3c1da83bd07ee 0xa0c0b24027879a)) (q (w 0x5e423683710932 0x20c1a183e3004e 0x104c1b58097026e 0x101c00d8405000a) (w 0x9e003840f0816 0x10341cb855b0305 0x102c20380270073 0xa842094027800e)))) (q (q (q (w 0x1c00d8405000a 0x102c2078407004e 0x6c042840a8037 0xe6c00a82268037) (w 0x109c1b8802b08d2 0x4dc14e806909ee 0x782013c36b012e 0xdcc172847b04aa)) (q (w 0xd541ad8323044a 0x114c22584850622 0x6c003840f0396 0x9c2068397026e) (w 0x1c099834307ce 0x103c06984070036 0x43415d80d4804f 0xd5427d817f044a))) (q (q (w 0xccc1c98359031a 0x103c20381330396 0xa840134073800e 0x103c06980730826) (w 0xdac2848022804f 0x5c4101839d0047 0x44c2298485037e 0x6c01380070686)) (q (w 0xd4252840c8037 0x9c0cc840f000e 0x112c05c801b0826 0x6c20981d1080a) (w 0xdd200dc007081e 0x79c22f82f30456 0x54005807d03c6 0x31c23d40038006))))) (q (q (q (q (w 0x17c1b482ef05e2 0x2e09b836b00ba 0x2c03680010005 0x144407d83cd0766) (w 0x42c0a8400187c6 0xe09b81790a4a 0xc1e283b70001 0x104c28883e307ce)) (q (w 0xe00d840b000a 0xc005c0510819 0x1002001c4070816 0x1420983e300b2) (w 0x101400384070266 0x7dc1a08244802b 0x62c13e831101b6 0x3fc229848504d6))) (q (q (w 0x10340408397034e 0x104c00d82ed002a 0x22c0038133000a 0x101c2028187086a) (w 0x112a001c40b0006 0x13841d283e70216 0xb1c257401582ea 0xa7c13f83d70772)) (q (w 0x14d4206402786d6 0x80c00a8405004e 0xdac00ac45306ee 0x104c00d800301fa) (w 0x5da001c40b000a 0xc00d805185c2 0x45c09e801c8007 0x7629681c7036a)))) (q (q (q (w 0x10342ad8397042d 0x101421a8187099e 0x6c0018007003a 0x135c1ed401d880e) (w 0x1dc01f8069081a 0xc064818d0096 0x16600383930036 0x101421a818700e1)) (q (w 0x74209839300b2 0x101c00d8003000e 0x108a02cc39d003b 0xd7c28782f50432) (w 0xe8c05b81fb06ba 0xf9c2258077067e 0x1760e381370192 0x174202843507d1))) (q (q (w 0xe4c0c6804b00ea 0x7408180590826 0xc00d8007080e 0xe8404f83d0803b) (w 0xfec0cf819d007e 0x112c0088337019a 0x4dc064835307ce 0x14f42aa81fe8097)) (q (w 0x3f400683e1004e 0x45c0da852d08a6 0x8041bd4059838e 0x17e115828303c2) (w 0x12a40a085590285 0x108c2148367049a 0x71c020805f008e 0x6c001801d00b2))))))))) (q (q (q (q (q (q (w 0xe22023c0070686 0x10341c883db0646 0x41c02c8413008e 0x1c1a1804b080a) (w 0x11e00e801b0006 0x12e1b583fd089d 0xb2416580550845 0x116c00b803703ca)) (q (w 0xb4051804b0826 0x6640e38007058a 0xc00d8047020a 0xdfc0ff4037803a) (w 0x3608b852d001a 0x4dc02e856b0745 0xfb4211404b838e 0x12c202818f052a))) (q (q (w 0x103400684130722 0x11c0818105006e 0x1c00d8003003a 0xebc026839e8007) (w 0x4c1cd806d0076 0x5040a383d90276 0xeaa006c0b50a4a 0x6e1b5849d0abe)) (q (w 0x104c00183e30019 0x1012005c00b000a 0xe140e1816d008a 0xd0c005840701be) (w 0x142098003000e 0xe9c00083e68017 0x2c28a8179025a 0x102c00284130006)))) (q (q (q (w 0x11ec04784248003 0x104c0548031052a 0x10140c382ed000a 0x100400080e5080e) (w 0x2c00181df07c6 0xe420580050826 0x6203840b000e 0x2c00080fd0029)) (q (w 0x102c002841306d6 0x101405f80888003 0x104c000813f00c2 0x6001840b000a) (w 0x22005c4ff0005 0xc00580b50036 0x1a004c0070686 0xf4067400b829a))) (q (q (w 0x4fc030813b0076 0x241d180f900c6 0x101c005841306d6 0x8a004c40f0006) (w 0x114c0df81710406 0x14a005c385090a 0x94c0ef82c504e6 0x1542006c0010006)) (q (w 0xe4427f8405020e 0x103c003800d081a 0x145c030400d8006 0x70c005816d080a) (w 0x37c0068413070a 0x1c1a180090332 0x52a004c0030002 0x14b40da80b50a4a))))) (q (q (q (q (w 0x71c19d400b838e 0x154c1ab8388801b 0x63400680c3080a 0xc00080070726) (w 0x14400540078012 0xfc40db80c08017 0xfba006c2eb091e 0xd9c09d818500f6)) (q (w 0x4fc1e18125009e 0x101c00680b30a9a 0x240058413000e 0xd1a000c0030002) (w 0x7da001c31503f2 0x1e15f82b9088a 0x3d2004c049002d 0x19404a804301a2))) (q (q (w 0x2e099815f030e 0x1e136800704cd 0x3614d836305a1 0x9c421d8127010d) (w 0x7da00ac0ab0522 0x5e01782a90376 0x11f40f982890119 0x80c012401b83d6)) (q (w 0x102200ec15b08c2 0x104a00cc0010032 0x1034205800507c6 0x16200840b0032) (w 0x9b4003843f0971 0x4204840b000a 0x13940eb801e800b 0x1e13881eb0086)))) (q (q (q (w 0x6606b810700fd 0x124007824303ed 0x29c04e83ff0a82 0x9241be81eb015a) (w 0x1c00c840504e2 0x262007c0010812 0x1bc00a40198ab6 0x64203800f0802)) (q (w 0x4204840d000e 0x109c015803e800f 0x110404d8405026e 0x7ac1b58007053a) (w 0x1e00280010812 0x53409b81ab0069 0x129420681d1080a 0x1e17680070826))) (q (q (w 0x52c09c8091095d 0x19c077400f8502 0x100405080150042 0x114c1bb831b001e) (w 0x102411d8407037e 0xdac17081770002 0x101c1d2803e801f 0x101409b80290032)) (q (w 0xd0c1b584c3001e 0x4204840d05c2 0x6c0f98016801f 0x924138800f0826) (w 0x7ac0028253081a 0x1c20780010812 0x560138452801f 0x100400a800b080d)))))) (q (q (q (q (w 0xe741f1814f03fa 0x420481eb06d6 0x1414e8007081e 0x92c155400b801e) (w 0xdac08b82e1080a 0x1c207829d0016 0x3da005c005001e 0x14941b783b10022)) (q (w 0x8c40a2818107ca 0x340cf81d50342 0x116c00483ff0146 0xb840bb82c50812) (w 0xb4003840f0002 0x2c20984070082 0x1412004c005001e 0x894200835b0622))) (q (q (w 0x6b401982bb02d2 0x241c9813302be 0x1c0f58149020e 0x104c0008409001e) (w 0x10c07940098016 0x1e4058805b017e 0x101c0b0844b007e 0x1a4000840903d6)) (q (w 0x3c00484050192 0x15c003840f000a 0x2420280690802 0x7ac007800b0826) (w 0x1e00280010812 0x9c400381550821 0x2620680010812 0x12cc25682950429)))) (q (q (q (w 0xdec22c835f0506 0x104c076846506ee 0x7d416281070136 0xc4c17380010812) (w 0x2400280070822 0x158406c81728017 0x4c1af82830372 0x112c240837b00d6)) (q (w 0xb9c282800107ce 0x3620284110626 0x1400480070016 0xc0c982cc8017) (w 0x2ec0dc8283045e 0xc4c10e82e905ce 0x3ac083800105c2 0x2c20784f50826))) (w 0x1400384110012 0x140038009001a 0x14000801c8007 0x6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2443023 : (runProg 5 (evenMask 217) (s2443023,get4 s2443023 0) p2443023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h28 h30 h33 h44 h52 h53 h58 h59 h62 h64 h76 h79 h106 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u26 := (R (R (R Z3923 u12 12) u76 76) u90 90)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R (R Z3932 u12 12) u76 76) u114 114)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2443023 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1911 37),(R (R Z3918 u12 12) u76 76),(R u1 Z3 1)⟩,⟨(R u79 Z551 79),(R u62 Z2339 62),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2642 u113 113) u123 123),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1579 u15 15),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩,⟨⟨Z88,(R u101 Z1997 101),Z4153,Z88⟩,⟨Z793,Z2394,Z793,Z793⟩,⟨Z1191,(R (R (R Z2804 u114 114) u117 117) u126 126),Z1191,Z1191⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3321,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z173,Z2048,Z173,Z173⟩,⟨Z943,(R u79 Z2427 79),Z943,Z943⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2858 u117 117),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1765,Z3501,Z1765,Z1765⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2217 u105 105) u123 123),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z990,(R u57 (R u50 Z2490 50) 57),Z990,Z990⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R u57 Z2925 57),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z3661,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1934 101),(R (R Z3928 u12 12) u76 76),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z557 79),(R u106 Z2356 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u21 Z1083 21),Z2680,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1586,(R (R Z3259 u123 123) u125 125),Z1586,Z1586⟩⟩,⟨⟨(R u1 Z103 1),Z2017,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z806 79),Z2411,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1200,Z2813,Z1200,Z1200⟩,⟨Z1655,Z3327,Z1655,Z1655⟩⟩,⟨⟨Z186,Z2054,Z186,Z186⟩,⟨Z956,Z2444,Z956,Z956⟩,⟨Z1341,(R (R (R Z2881 u52 52) u64 64) u184 184),Z1341,Z1341⟩,⟨Z1774,Z3521,Z1774,Z1774⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z2222 u105 105) u123 123),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1540,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1540,Z1540⟩,⟨Z1865,Z3670,Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 Z1961 37),(R (R Z3936 u12 12) u76 76),(R u1 Z43 1)⟩,⟨Z684,(R u106 Z2368 106),Z684,Z684⟩,⟨(R u21 Z1131 21),Z2753,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u79 Z1595 79),Z3298,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u65 Z127 65),Z2026,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z883,(R u79 Z2415 79),Z883,Z883⟩,⟨Z1223,(R Z2830 u53 53),Z1223,Z1223⟩,⟨Z1712,Z3415,Z1712,Z1712⟩⟩,⟨⟨Z370,(R u106 (R Z2165 u105 105) 106),Z370,Z370⟩,⟨Z967,(R (R (R Z2460 u44 44) u64 64) u176 176),Z967,Z967⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2896,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1797,Z3547,Z1797,Z1797⟩⟩,⟨⟨(R u106 Z503 106),(R u106 Z2260 106),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1037,Z2610,Z1037,Z1037⟩,⟨Z1557,(R u57 Z3118 57),Z1557,Z1557⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3756,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1972 37),Z4064,(R u65 Z63 65)⟩,⟨(R u79 Z773 79),Z2385,(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u21 Z1144 21),(R u62 Z2768 62),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1606,(R (R Z3316 u124 124) u126 126),Z1606,Z1606⟩⟩,⟨⟨Z148,Z2042,Z148,Z148⟩,⟨(R u50 (R u26 Z901 26) 50),(R u79 Z2421 79),(R u50 (R u26 Z901 26) 50),(R u50 (R u26 Z901 26) 50)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2841,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z1734 u33 33) u42 42),Z3428,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩⟩,⟨⟨Z405,(R (R (R Z2191 u44 44) u59 59) u171 171),Z405,Z405⟩,⟨Z982,Z2483,Z982,Z982⟩,⟨(R (R Z1390 u89 89) u123 123),Z2910,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1808,Z3613,Z1808,Z1808⟩⟩,⟨⟨Z532,(R u37 Z2291 37),Z532,Z532⟩,⟨(R u21 Z1044 21),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1566,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z1566,Z1566⟩,⟨(R u37 Z1906 37),Z3854,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u37 Z1913 37),(R (R Z3922 u12 12) u76 76),(R u1 Z5 1)⟩,⟨Z554,(R u62 Z2343 62),Z554,Z554⟩,⟨Z1076,(R Z2643 u113 113),Z1076,Z1076⟩,⟨Z1580,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1580,Z1580⟩⟩,⟨⟨(R u1 Z90 1),(R u101 Z2000 101),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z797,Z2399,Z797,Z797⟩,⟨Z1192,Z2806,Z1192,Z1192⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3322,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z177,Z2049,Z177,Z177⟩,⟨Z945,(R u79 Z2428 79),Z945,Z945⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2859,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1770,Z3505,Z1770,Z1770⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2219 u105 105) u123 123),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z995,(R u50 Z2548 50),Z995,Z995⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R u57 Z2926 57),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z3663,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1957,(R (R Z3930 u12 12) u76 76),(R u1 Z37 1)⟩,⟨Z558,Z2359,Z558,Z558⟩,⟨(R u85 Z1106 85),Z2683,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1588,(R (R Z3260 u123 123) u125 125),Z1588,Z1588⟩⟩,⟨⟨(R u1 Z104 1),Z2022,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z807 79),(R u79 Z2412 79),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1202,Z2823,Z1202,Z1202⟩,⟨Z1656,Z3328,Z1656,Z1656⟩⟩,⟨⟨Z288,(R u57 Z2076 57),Z288,Z288⟩,⟨(R Z957 u17 17),Z2450,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1352,(R (R (R Z2884 u52 52) u64 64) u184 184),Z1352,Z1352⟩,⟨Z1782,Z3522,Z1782,Z1782⟩⟩,⟨⟨(R u26 Z476 26),(R u106 Z2250 106),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1551 u90 90) u126 126),(R u62 (R u57 Z3106 57) 62),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z1866,Z3697,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1969 37),(R (R Z3939 u12 12) u76 76),(R u1 Z44 1)⟩,⟨Z719,(R u106 Z2373 106),Z719,Z719⟩,⟨(R u21 Z1133 21),(R u62 (R u50 Z2764 50) 62),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1597,Z3299,Z1597,Z1597⟩⟩,⟨⟨(R u65 Z128 65),Z2028,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z894 26),(R u79 Z2417 79),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1226,Z2837,Z1226,Z1226⟩,⟨(R u50 Z1724 50),Z3417,(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩,⟨⟨Z401,Z2170,Z401,Z401⟩,⟨Z969,(R (R (R Z2461 u44 44) u64 64) u176 176),Z969,Z969⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2906,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1799,Z3551,Z1799,Z1799⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z2274 u76 76) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1039,Z2613,Z1039,Z1039⟩,⟨Z1558,(R u62 Z3166 62),Z1558,Z1558⟩,⟨(R u101 Z1889 101),Z3820,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1974 37),Z4070,(R u65 Z64 65)⟩,⟨(R u79 Z775 79),Z2387,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u85 Z1156 85),(R u62 (R u50 Z2770 50) 62),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1614,Z3317,Z1614,Z1614⟩⟩,⟨⟨Z151,Z2044,Z151,Z151⟩,⟨(R u50 (R u26 Z903 26) 50),(R u79 Z2424 79),(R u50 (R u26 Z903 26) 50),(R u50 (R u26 Z903 26) 50)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2849,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u106 Z1749 106),Z3471,(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨Z406,(R (R (R Z2193 u44 44) u59 59) u171 171),Z406,Z406⟩,⟨(R Z985 u81 81),Z2484,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2911,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R Z1814 u97 97),Z3635,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z2325 u105 105) u125 125),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1571,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z1571,Z1571⟩,⟨(R u37 Z1907 37),Z3866,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z1932 101),(R (R Z3924 u12 12) u76 76),(R u1 Z9 1)⟩,⟨(R u79 Z555 79),(R u62 Z2345 62),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u21 Z1077 21),(R (R Z2644 u113 113) u123 123),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1584,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1584,Z1584⟩⟩,⟨⟨(R u1 Z92 1),Z2011,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z798 u12 12) u15 15),(R Z2406 u15 15),(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,⟨Z1193,Z2811,Z1193,Z1193⟩,⟨Z1653,Z3325,Z1653,Z1653⟩⟩,⟨⟨Z179,Z2051,Z179,Z179⟩,⟨Z946,Z2435,Z946,Z946⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2863,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z1771,Z3517,Z1771,Z1771⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z2220 u105 105) u123 123),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u50 Z2560 50),(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u57 Z2927 57),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z3665,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1959 37),(R (R Z3931 u12 12) u76 76),(R u1 Z38 1)⟩,⟨(R u79 Z645 79),(R u106 Z2362 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u85 Z1111 85),Z2692,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u79 Z1589 79),(R Z3261 u125 125),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨(R u65 Z116 65),Z2023,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z813 79),Z2413,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1205,Z2824,Z1205,Z1205⟩,⟨Z1657,Z3352,Z1657,Z1657⟩⟩,⟨⟨(R u79 Z331 79),(R u57 Z2080 57),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z959 u17 17),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1358,(R (R (R Z2885 u52 52) u64 64) u184 184),Z1358,Z1358⟩,⟨Z1785,Z3524,Z1785,Z1785⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R u106 Z2251 106),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1029,Z2594,Z1029,Z1029⟩,⟨Z1553,(R u62 (R u57 Z3111 57) 62),Z1553,Z1553⟩,⟨Z1869,Z3742,Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1970 37),Z4058,(R u1 Z45 1)⟩,⟨(R u79 Z751 79),Z2382,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u21 Z1140 21),(R u50 Z2765 50),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u79 Z1598 79),Z3300,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R u65 Z129 65),Z2029,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u50 (R u26 Z898 26) 50),(R u79 Z2418 79),(R u50 (R u26 Z898 26) 50),(R u50 (R u26 Z898 26) 50)⟩,⟨Z1227,Z2839,Z1227,Z1227⟩,⟨Z1725,Z3418,Z1725,Z1725⟩⟩,⟨⟨Z403,Z2181,Z403,Z403⟩,⟨Z970,Z2467,Z970,Z970⟩,⟨(R Z1388 u89 89),Z2907,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z1800,Z3608,Z1800,Z1800⟩⟩,⟨⟨Z512,(R u37 Z2278 37),Z512,Z512⟩,⟨Z1040,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1040,Z1040⟩,⟨Z1560,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1560,Z1560⟩,⟨(R u101 Z1895 101),Z3823,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1983 u167 167),Z4072,(R u65 Z66 65)⟩,⟨Z777,Z2388,Z777,Z777⟩,⟨(R u85 Z1170 85),(R u62 (R u50 Z2771 50) 62),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3318,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z157,Z2045,Z157,Z157⟩,⟨Z921,Z2425,Z921,Z921⟩,⟨(R u57 Z1248 57),Z2850,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z1753 106),Z3473,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z988 u81 81),Z2486,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u57 Z2923 57),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R Z1817 u97 97),Z3639,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z2329,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u85 Z1060 85),Z2639,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1574 u15 15),Z3211,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u37 Z1908 37),Z3868,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1933 101),(R (R Z3925 u12 12) u76 76),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z556 79),(R Z2351 u42 42),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u21 Z1080 21),Z2679,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u79 Z1585 79),(R (R Z3258 u123 123) u125 125),(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨(R u1 Z102 1),Z2016,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u79 Z805 79),Z2409,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1197,Z2812,Z1197,Z1197⟩,⟨Z1654,Z3326,Z1654,Z1654⟩⟩,⟨⟨Z183,Z2053,Z183,Z183⟩,⟨Z954,Z2439,Z954,Z954⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1773,Z3519,Z1773,Z1773⟩⟩,⟨⟨Z459,(R Z2221 u123 123),Z459,Z459⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1529,(R u57 Z2928 57),Z1529,Z1529⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z3668,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1960 37),(R (R Z3933 u12 12) u76 76),(R u1 Z39 1)⟩,⟨(R u79 Z648 79),(R u106 Z2366 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u21 Z1130 21),(R (R Z2695 u114 114) u124 124),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1592,(R (R Z3263 u123 123) u125 125),Z1592,Z1592⟩⟩,⟨⟨(R u65 Z118 65),Z2025,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z819,Z2414,Z819,Z819⟩,⟨Z1217,(R Z2829 u53 53),Z1217,Z1217⟩,⟨Z1658,Z3412,Z1658,Z1658⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z2086 u33 33) u42 42),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z962 u17 17),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2893,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1796,Z3525,Z1796,Z1796⟩⟩,⟨⟨(R u106 Z492 106),Z2254,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1036,Z2607,Z1036,Z1036⟩,⟨Z1554,(R u62 (R u57 Z3112 57) 62),Z1554,Z1554⟩,⟨Z1870,Z3752,Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 Z1971 37),Z4061,(R u65 Z62 65)⟩,⟨(R u79 Z762 79),Z2383,(R u79 Z762 79),(R u79 Z762 79)⟩,⟨(R u21 Z1142 21),(R u62 Z2767 62),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u79 Z1599 79),Z3310,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨Z141,Z2030,Z141,Z141⟩,⟨(R u26 Z900 26),Z2420,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2840,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u50 Z1728 50),Z3424,(R u50 Z1728 50),(R u50 Z1728 50)⟩⟩,⟨⟨Z404,Z2183,Z404,Z404⟩,⟨Z971,Z2482,Z971,Z971⟩,⟨(R (R Z1389 u89 89) u123 123),Z2909,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z1801,Z3610,Z1801,Z1801⟩⟩,⟨⟨Z528,(R u37 Z2281 37),Z528,Z528⟩,⟨Z1041,(R (R (R Z2616 u52 52) u59 59) u179 179),Z1041,Z1041⟩,⟨Z1562,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z1562,Z1562⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3825,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1996 101),Z4150,(R u65 Z69 65)⟩,⟨Z791,Z2390,Z791,Z791⟩,⟨(R u85 Z1171 85),(R (R (R Z2801 u114 114) u117 117) u126 126),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3319,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R Z162 u12 12),Z2047,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z936,(R u79 Z2426 79),Z936,Z936⟩,⟨(R u57 Z1251 57),(R Z2855 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u106 Z1756 106),Z3500,(R u106 Z1756 106),(R u106 Z1756 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z989,Z2487,Z989,Z989⟩,⟨Z1425,(R u57 Z2924 57),Z1425,Z1425⟩,⟨Z1818,Z3641,Z1818,Z1818⟩⟩,⟨⟨(R u79 Z550 79),(R u62 Z2332 62),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u85 Z1066 85),(R (R Z2641 u113 113) u123 123),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1577 u15 15),Z3231,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u37 Z1910 37),(R (R Z3895 u12 12) u76 76),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2443023 ok2443023)
