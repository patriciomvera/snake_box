import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2754766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1867876) (lf 57349) (lf 57349)) (lf 4228259887) (lf 14698569875) (lf 2056419)) (node (lf 13892706439) (lf 9002857885867424759956) (lf 68725987057749) (lf 69826438225983)) (node (lf 1269907) (lf 4362592315) (lf 8302034753247350751392) (lf 3326245)) (node (lf 1026919682631049348) (lf 1679437) (lf 1117020816129425576) (lf 3244383))) (node (node (node (lf 2508919334607006007301) (lf 138552827412566) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 16443416757)) (node (lf 1812127763) (lf 105565532881064) (lf 15101305045) (lf 141304358969569)) (node (lf 990895282853150860) (lf 35738356260913) (lf 486445941139456068) (lf 3309873)) (node (lf 126455515504774) (lf 14832738445) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 11208302727) (lf 139654889193596) (lf 11208302727) (lf 11208302727)) (lf 11879702673) (lf 9076798002144061571222) (lf 2056315)) (node (lf 5704425477) (lf 16845856923) (lf 69825364418639) (lf 3162371)) (node (lf 1297089473536073744) (lf 9445602263833815416992) (lf 57731273252903) (lf 3195205)) (node (lf 101716705222821) (lf 14966972615) (lf 140203773452463) (lf 105564391079976))) (node (node (lf 92918464454789) (lf 12550840499) (lf 6376087635) (lf 68727731888189)) (node (lf 712727) (lf 139101174472891) (lf 140202699579599) (lf 3326221)) (node (lf 55528894341157) (lf 1468229558850871302) (lf 9076870067985174806694) (lf 3178833)) (node (lf 7315267629) (lf 123709085556881) (lf 1007715) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 2080894) (lf 1204357) (lf 1204357)) (lf 3154436111) (lf 51132995624981) (lf 1859763)) (node (lf 2951623176328392572936) (lf 4228276263) (lf 12839492374438441861204) (lf 69826371108926)) (node (lf 14698111123) (lf 69823350956079) (lf 9445746396616225063072) (lf 3309863)) (node (lf 2751782919) (lf 6241755205) (lf 59930162339885) (lf 3309923))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (lf 35737416622097) (lf 52232641372183) (lf 17114783975)) (node (lf 10403094675) (lf 4228358203) (lf 139103053717709) (lf 141304358772929)) (node (lf 12819062935) (lf 35738289143856) (lf 130307766132933) (lf 3244349)) (node (lf 57727112241189) (lf 6376005711) (lf 69826438291535) (lf 3187075))) (node (node (lf 11208417415) (lf 12953460909) (lf 123709622509781) (lf 8523833435)) (node (lf 12147925139) (lf 68723839311931) (lf 123710025195735) (lf 3252619)) (node (lf 12953329809) (lf 1459212463857246212) (lf 495453140528414790) (lf 3342661)) (node (lf 8560118009301034107016) (lf 14966972559) (lf 16040960177) (lf 123156577386536))) (node (node (lf 11611021453) (lf 1482805) (lf 14832853203) (lf 68727664771132)) (node (lf 14429642887) (lf 106115557138605) (lf 1843297) (lf 3178773)) (node (lf 10773348923201055662084) (lf 127007486173319) (lf 66527500754985) (lf 3293521)) (node (lf 11879686309) (lf 1728595) (lf 811059) (lf 1572928)))) (node (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (lf 4058562945784431820814) (lf 50583239802900) (lf 16712114405)) (node (lf 7674566190327676371080) (lf 4161159206) (lf 123709890978005) (lf 9445881521099197104318)) (node (lf 14832328845) (lf 12953575611) (lf 15436906723) (lf 3244331)) (node (lf 6912598055) (lf 3984911095072614285324) (lf 16980484325) (lf 3195245))) (node (node (node (lf 1543577607) (lf 136354743648356) (lf 1543577607) (lf 1543577607)) (lf 35737416572945) (lf 51682885550102) (lf 136905775325369)) (node (lf 12013756563) (lf 4228341787) (lf 9298167940976811344076) (lf 17249050849)) (node (lf 999903581619568782) (lf 106115691389105) (lf 9003074085041039229092) (lf 3162431)) (node (lf 57727649128485) (lf 7449862223) (lf 1648386740299874350) (lf 98965710602256))) (node (node (lf 1122313) (lf 11879653521) (lf 123159866687700) (lf 16980599003)) (node (lf 14295408773) (lf 68723839311917) (lf 140202833862871) (lf 3350935)) (node (lf 15100813457) (lf 125907840311429) (lf 128108608413863) (lf 3293511)) (node (lf 163831125229612) (lf 53331750412305) (lf 17248919729) (lf 138549740404776))) (node (node (lf 13758734477) (lf 32988905898004) (lf 14698569883) (lf 9445872513900345131228)) (node (lf 2214780937) (lf 139101174472877) (lf 53332555735073) (lf 3244315)) (node (lf 99517145063557) (lf 647245) (lf 136904835916005) (lf 3277139)) (node (lf 11611185293) (lf 6107619411) (lf 2056437) (lf 125357211287616)))) (node (node (node (node (lf 4630618117) (lf 123159664394326) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 9003002018649834406084) (lf 16980549845)) (node (lf 7674638256168252833928) (lf 106115288703145) (lf 14832853205) (lf 17249067261)) (node (lf 990879889287708812) (lf 17114341567) (lf 55531981545509) (lf 3178801)) (node (lf 127005338443943) (lf 14832738501) (lf 16980484269) (lf 3342701))) (node (node (node (lf 2617368583) (lf 138553901154406) (lf 2617368583) (lf 2617368583)) (lf 106114751783081) (lf 135804250415255) (lf 9445854497302812229816)) (node (lf 3556941843) (lf 12685107355) (lf 53332690001999) (lf 17249018049)) (node (lf 4362346513) (lf 9445602264933595545776) (lf 9003074085041038983332) (lf 3309887)) (node (lf 468400752277372936) (lf 14027448519) (lf 17114718415) (lf 117657408552976))) (node (node (lf 2751537157) (lf 3959857203) (lf 6376104027) (lf 16846119099)) (node (lf 188435) (lf 11658900734477227950124) (lf 17114603743) (lf 3178765)) (node (lf 55528357437477) (lf 1630279) (lf 9076870068535266394278) (lf 3244363)) (node (lf 12483674284) (lf 15101206735) (lf 1071986469257216176) (lf 116560312827956))) (node (node (lf 9731956871) (lf 103916265447589) (lf 53332555817045) (lf 9335178535360133824700)) (node (lf 2147663880) (lf 16980091061) (lf 53332488618016) (lf 3178789)) (node (lf 125906229502117) (lf 1695949) (lf 16712016101) (lf 3293533)) (node (lf 15906218125) (lf 14698586323) (lf 2056439) (lf 139650862661696))))) (node (node (node (node (node (lf 155653) (lf 1884262) (lf 155653) (lf 155653)) (lf 3288719375) (lf 981902380739747986) (lf 2056403)) (node (lf 13892968591) (lf 9002839869819446395028) (lf 68725987057741) (lf 69827176546398)) (node (lf 1532059) (lf 69823350956091) (lf 9445746397716005191840) (lf 3162407)) (node (lf 1368103) (lf 5436448837) (lf 1941613) (lf 3293535))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 9003002018649834291348) (lf 17114800375)) (node (lf 5570224147) (lf 136352328261812) (lf 139103322218701) (lf 141304358969537)) (node (lf 12819112091) (lf 35738356260897) (lf 486445941139456036) (lf 3326257)) (node (lf 1384489) (lf 15906480269) (lf 139104127393965) (lf 3309935))) (node (node (lf 13355786375) (lf 106114751766697) (lf 9076770979996205891734) (lf 8523849851)) (node (lf 5704687637) (lf 9224227824150620029082) (lf 12913153249393756520526) (lf 3187075)) (node (lf 1319057) (lf 1613893) (lf 61029808365607) (lf 3227973)) (node (lf 101716168319113) (lf 16040714439) (lf 1144045712428351662) (lf 1376296))) (node (node (lf 1207006484530069517) (lf 12148170899) (lf 8255168603) (lf 68726792364093)) (node (lf 5838659603) (lf 12685107381) (lf 14967038159) (lf 3211535)) (node (lf 55528357404677) (lf 1468229559387742214) (lf 1908841) (lf 3211601)) (node (lf 4094009381) (lf 14027432081) (lf 1007699) (lf 136351522422836)))) (node (node (node (node (lf 9798992004) (lf 117661971955796) (lf 9798992004) (lf 9798992004)) (lf 7449468967) (lf 46734814781461) (lf 1728691)) (node (lf 2951695233922430500872) (lf 4228276247) (lf 12839492374438441861196) (lf 9445881521099734106334)) (node (lf 14698373275) (lf 8523341883) (lf 6913040483) (lf 3326247)) (node (lf 6912548903) (lf 7315497029) (lf 1639378441399468076) (lf 3342691))) (node (node (node (lf 13221666949) (lf 138553498501216) (lf 13221666949) (lf 13221666949)) (lf 35737416605737) (lf 51682885648454) (lf 17114783959)) (node (lf 12013707411) (lf 4094124083) (lf 14832804045) (lf 17249050873)) (node (lf 855771900466610318) (lf 35738289143840) (lf 130307766132901) (lf 3277117)) (node (lf 26940786663433) (lf 7449747535) (lf 69826438291503) (lf 3219847))) (node (node (lf 13355901063) (lf 11879686289) (lf 136903762043093) (lf 8523833403)) (node (lf 14295408787) (lf 68723570860085) (lf 140202833862875) (lf 3260675)) (node (lf 15100813457) (lf 1459221259950268420) (lf 495453140528414758) (lf 3211591)) (node (lf 385069) (lf 16040714383) (lf 16040730801) (lf 125355600674856))) (node (node (lf 13758505101) (lf 32988906012708) (lf 16846135515) (lf 563017030879117372)) (node (lf 117657878806662) (lf 12953559221) (lf 53332690051153) (lf 3195157)) (node (lf 10773348927599370608644) (lf 127008023044231) (lf 66527500738601) (lf 3342673)) (node (lf 12685025453) (lf 5839167571) (lf 679987) (lf 116561118134336)))) (node (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 46734747664404) (lf 16712114389)) (node (lf 7674638247921714299016) (lf 4161159190) (lf 139103322218715) (lf 9445881518900173848766)) (node (lf 12684894357) (lf 140200686117051) (lf 1876069) (lf 3260715)) (node (lf 6912532487) (lf 14027432133) (lf 15906676941) (lf 3244397))) (node (node (node (lf 2617319431) (lf 138553766936676) (lf 2617319431) (lf 2617319431)) (lf 11215908654132681343016) (lf 119311441748167) (lf 141303956054201)) (node (lf 14161240211) (lf 8254906427) (lf 1826911) (lf 17249050817)) (node (lf 999903581619536014) (lf 106115557171377) (lf 8707908163813707907236) (lf 3211583)) (node (lf 216195324652584968) (lf 6375989263) (lf 17114718439) (lf 105562780467216))) (node (node (lf 1140924423) (lf 12953460881) (lf 136354006221012) (lf 16980598971)) (node (lf 14295670933) (lf 68723570810925) (lf 15101321431) (lf 3178761)) (node (lf 15101075617) (lf 125908377182341) (lf 127008828350631) (lf 3342663)) (node (lf 1433773) (lf 53331750395921) (lf 15906513073) (lf 139649252048936))) (node (node (lf 918828891648401540) (lf 103916265447603) (lf 16846119067) (lf 9445872513900345131196)) (node (lf 2214764553) (lf 16980123837) (lf 53332622934096) (lf 3326235)) (node (lf 125906229469349) (lf 745549) (lf 16712016103) (lf 3342675)) (node (lf 15906218149) (lf 5839151123) (lf 2007267) (lf 126456722931776)))) (node (node (node (node (lf 2483200005) (lf 125358687682646) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 8117540287063797563540) (lf 16980549813)) (node (lf 1543675923) (lf 136902151184565) (lf 16980353243) (lf 141304359002337)) (node (lf 990895282853200020) (lf 17114325179) (lf 59930430971973) (lf 3211569)) (node (lf 127004935774343) (lf 15906480325) (lf 15906480301) (lf 3162479))) (node (node (node (lf 2617434119) (lf 139653412798566) (lf 2617434119) (lf 2617434119)) (lf 11879702697) (lf 118211661586583) (lf 9187586568371679461560)) (node (lf 5704425491) (lf 16845873339) (lf 69825498701911) (lf 141303956119745)) (node (lf 6509830161) (lf 9445602264933595545760) (lf 1892455) (lf 3326271)) (node (lf 468400752277356552) (lf 14966989007) (lf 17114718383) (lf 123154966773776))) (node (node (lf 2751602697) (lf 3557187603) (lf 6241869907) (lf 1144052860663316666)) (node (lf 5838659603) (lf 11658900736126696718380) (lf 140202699612375) (lf 3195149)) (node (lf 29139809902597) (lf 56630687948871) (lf 8781695141208057757862) (lf 3260747)) (node (lf 1417261) (lf 123709085573265) (lf 1153052362329948336) (lf 117659824472116))) (node (node (lf 11745239183) (lf 101716973625493) (lf 68725987057755) (lf 9445872510601273245884)) (node (lf 2147647496) (lf 16980091053) (lf 123710025113761) (lf 3227941)) (node (lf 125906229436549) (lf 1794253) (lf 15638241449) (lf 3342685)) (node (lf 8707709976289488437388) (lf 14295916691) (lf 2023651) (lf 1736788))))) (node (node (node (node (node (lf 141838207991812) (lf 2031736) (lf 141838207991812) (lf 141838207991812)) (lf 7449485359) (lf 1744981) (lf 2056371)) (node (lf 44533509398537) (lf 9002857884217955877012) (lf 68725718556749) (lf 69827176546366)) (node (lf 1794203) (lf 4362592303) (lf 9445746397716005126304) (lf 3211559)) (node (lf 3154452519) (lf 6241787981) (lf 68726792429645) (lf 3318163))) (node (node (node (lf 11074117765) (lf 125359358771296) (lf 11074117765) (lf 11074117765)) (lf 35737416622121) (lf 1761367) (lf 16712130791)) (node (lf 3025491222364862709779) (lf 136351858458792) (lf 15101305037) (lf 17249067233)) (node (lf 10805764239) (lf 35738356162593) (lf 468429893160960036) (lf 3178813)) (node (lf 26940786663461) (lf 1695823) (lf 1135037413527748780) (lf 3342703))) (node (node (lf 11208351879) (lf 11879686313) (lf 9076798002144061472918) (lf 8389615707)) (node (lf 46732801122309) (lf 1548349) (lf 12913288357932669026382) (lf 3195139)) (node (lf 1581217) (lf 55531042086981) (lf 56631493189671) (lf 3260741)) (node (lf 8560118009301034123428) (lf 13893165199) (lf 17248936173) (lf 116559507521576))) (node (node (lf 1207006484530044932) (lf 12550824083) (lf 6376087579) (lf 68727664902236)) (node (lf 5838659591) (lf 139100906021045) (lf 17114587351) (lf 3244303)) (node (lf 55528894275589) (lf 127008023109831) (lf 66527500755045) (lf 3244369)) (node (lf 7315234853) (lf 15101206673) (lf 1007667) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 123159530176596) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 51132995510293) (lf 9224480056518695862450)) (node (lf 114909770817673) (lf 3422871575) (lf 12839492372788973043788) (lf 9445881521099734106302)) (node (lf 10403094669) (lf 8523341871) (lf 194620404039779) (lf 3162411)) (node (lf 56627600613383) (lf 7315628109) (lf 1639370194458083372) (lf 3228009))) (node (node (node (lf 13221798021) (lf 139653010145376) (lf 13221798021) (lf 13221798021)) (lf 26941055115281) (lf 51682885648406) (lf 16577781975)) (node (lf 10403111059) (lf 8254890043) (lf 16980353237) (lf 141304224751841)) (node (lf 999887088542466190) (lf 35738289045536) (lf 130307497435301) (lf 3309885)) (node (lf 57727649128487) (lf 6375989319) (lf 1648386740300070958) (lf 3309947))) (node (node (lf 13356032135) (lf 106114751733905) (lf 136904298930391) (lf 13946306041455445753914)) (node (lf 117110136283283) (lf 35738221977645) (lf 15101321435) (lf 3293443)) (node (lf 15101075617) (lf 125908377247941) (lf 468430992672604198) (lf 3227975)) (node (lf 483373) (lf 8781650092566125265038) (lf 15906709713) (lf 126455112319016))) (node (node (lf 11610988677) (lf 32988906012692) (lf 14832853147) (lf 68726725247036)) (node (lf 2214780949) (lf 139101174472885) (lf 53332690051105) (lf 3227925)) (node (lf 99517413531813) (lf 117661570228358) (lf 1621361843598311464) (lf 3162451)) (node (lf 15906250925) (lf 6107603027) (lf 67076786634802) (lf 117660629778496)))) (node (node (node (node (lf 1409392645) (lf 138552693194836) (lf 1409392645) (lf 1409392645)) (lf 12819243183) (lf 50583239688212) (lf 16712114357)) (node (lf 7674638256168252850316) (lf 3355754518) (lf 15101305051) (lf 9408965512754617893054)) (node (lf 14832607381) (lf 12953575599) (lf 59930162520133) (lf 3309867)) (node (lf 10847144907794660253702) (lf 14832771277) (lf 15906676909) (lf 3260781))) (node (node (node (lf 4764803079) (lf 139653278580836) (lf 4764803079) (lf 4764803079)) (lf 11215841098488869093392) (lf 122610110881991) (lf 9445854497302812360920)) (node (lf 7748434236364146507923) (lf 4501284810151336230938) (lf 53332690034775) (lf 141304224555201)) (node (lf 999903581216882830) (lf 141300197728441) (lf 9003056068993060733092) (lf 3244351)) (node (lf 468400752277372964) (lf 7449731087) (lf 16040911055) (lf 1179664))) (node (node (lf 2751537159) (lf 1466419) (lf 136354476007638) (lf 17114816731)) (node (lf 117110136283269) (lf 11658630518499585720364) (lf 140202833862863) (lf 3227913)) (node (lf 1351717) (lf 116561924366468) (lf 131407143297191) (lf 3162443)) (node (lf 1532077) (lf 1513254010252525584) (lf 1153052362330144976) (lf 105565196386356))) (node (node (lf 1215997189231337478) (lf 101716973740197) (lf 9224371956933029675162) (lf 9445872513900345000124)) (node (lf 2147663892) (lf 12685058221) (lf 53332622934048) (lf 3293473)) (node (lf 125905424130181) (lf 745551) (lf 15638257833) (lf 3178845)) (node (lf 12684992653) (lf 12470404365078758055954) (lf 2007251) (lf 136352327729216)))) (node (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 9003002018649834406036) (lf 16443547861)) (node (lf 3422724115) (lf 136901614280873) (lf 123709890928845) (lf 141304359002305)) (node (lf 990895282853200012) (lf 17114325167) (lf 57731139018789) (lf 3244337)) (node (lf 127005338427527) (lf 13758931085) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 4764917767) (lf 138555109113976) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 9076798002144061571270) (lf 9445854497302006923448)) (node (lf 46732801122323) (lf 12819325083) (lf 69825498701903) (lf 17248821441)) (node (lf 6510092321) (lf 9445602264933595480224) (lf 57731273482279) (lf 3350935)) (node (lf 101716705222823) (lf 16040730831) (lf 16040714415) (lf 139647641436176))) (node (node (lf 9740061023700435124228) (lf 483379) (lf 8255152219) (lf 2072701)) (node (lf 188423) (lf 106115557187765) (lf 14967070935) (lf 3244301)) (node (lf 55528894308389) (lf 56630687883271) (lf 9076843046387410583718) (lf 3293515)) (node (lf 3288703013) (lf 14027448465) (lf 1153052362061512880) (lf 123157382692916))) (node (node (lf 13892722831) (lf 6936804533563976614036) (lf 68725718605909) (lf 2089087)) (node (lf 155037179535378) (lf 9298023808194401697964) (lf 123709890961569) (lf 3260709)) (node (lf 810742502202318980) (lf 1794255) (lf 136904835899561) (lf 3162463)) (node (lf 1433647) (lf 14698602707) (lf 2023635) (lf 1753174))))) (node (node (node (node (node (lf 1106053) (lf 2064508) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 51132995625029) (lf 1859795)) (node (lf 1771031555610981269512) (lf 9002857885867424645268) (lf 12839366271999406669900) (lf 69827176415294)) (node (lf 14698373275) (lf 8523358271) (lf 9445746397715736690848) (lf 3227943)) (node (lf 56628003282983) (lf 7315529805) (lf 68726792429613) (lf 3342687))) (node (node (node (lf 13221601413) (lf 126458870415456) (lf 13221601413) (lf 13221601413)) (lf 26941189333009) (lf 52232641470535) (lf 16712130775)) (node (lf 10134659219) (lf 136352328261800) (lf 16980386013) (lf 17249067201)) (node (lf 12819112087) (lf 35738221944865) (lf 486445941139210276) (lf 3195197)) (node (lf 22542605918217) (lf 5436465223) (lf 1957999) (lf 3252619))) (node (node (lf 13355835527) (lf 106114751766673) (lf 9076798001593970114710) (lf 8389615675)) (node (lf 10182981059645083369476) (lf 35738222026805) (lf 12913288357382577635406) (lf 3227907)) (node (lf 1843361) (lf 55531042021381) (lf 61029808136231) (lf 3293509)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 16040960209) (lf 117659019165736))) (node (node (lf 9731940485) (lf 102266662445202) (lf 14967087323) (lf 68727664902204)) (node (lf 14429642899) (lf 16980091067) (lf 17114587343) (lf 3326223)) (node (lf 10773132750418941878276) (lf 118211393151111) (lf 57731273498665) (lf 3260753)) (node (lf 7315365933) (lf 1008921229322190992) (lf 811091) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 50583239802948) (lf 16980582645)) (node (lf 6493974569610265067656) (lf 4228177943) (lf 12839492374438441812044) (lf 9445881521099733975230)) (node (lf 12684845197) (lf 11732696719620923932718) (lf 15504023779) (lf 3195179)) (node (lf 3154436103) (lf 6241755149) (lf 1639378441399271468) (lf 3178861))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 47834259308566) (lf 2039929)) (node (lf 12013723795) (lf 4228341811) (lf 16980353229) (lf 141304224751809)) (node (lf 999903581619568790) (lf 35738154827808) (lf 9003074085041039229124) (lf 3326269)) (node (lf 26940786647049) (lf 7449731143) (lf 1648378493358686254) (lf 3342715))) (node (node (lf 7305658333200028598407) (lf 12953460905) (lf 136904298930389) (lf 17114833147)) (node (lf 12147925125) (lf 68723839311925) (lf 123710025162959) (lf 3326211)) (node (lf 12953329809) (lf 117111747289221) (lf 495453140528185382) (lf 3260743)) (node (lf 483375) (lf 1712209) (lf 17248919761) (lf 136350717116456))) (node (node (lf 13758472325) (lf 29140413874196) (lf 16846151899) (lf 139104127525053)) (node (lf 1543675913) (lf 12953559213) (lf 53332689952801) (lf 3277077)) (node (lf 125905692598437) (lf 126457663250566) (lf 15638257893) (lf 3227987)) (node (lf 12684992677) (lf 5704933395) (lf 2023669) (lf 123158187999296)))) (node (node (node (node (lf 2483134469) (lf 139652204838996) (lf 2483134469) (lf 2483134469)) (lf 16040468655) (lf 121510330671253) (lf 16980549861)) (node (lf 7674638256168252850312) (lf 4161060886) (lf 139103053766869) (lf 141304359002361)) (node (lf 846764701211852940) (lf 140200686117039) (lf 59930162520101) (lf 3326251)) (node (lf 96218610196615) (lf 15906513101) (lf 16980484301) (lf 3309933))) (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (lf 11215908654132681342992) (lf 119311441649815) (lf 9445854497302812360888)) (node (lf 1220629) (lf 12819341499) (lf 69825498701915) (lf 17249018081)) (node (lf 1318945) (lf 7121298999747529801888) (lf 9003074083391570215076) (lf 3277119)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 16040911023) (lf 116557896908816))) (node (node (lf 1140924421) (lf 434227) (lf 136354476007636) (lf 17114816699)) (node (lf 1237015) (lf 11658900736126696767532) (lf 15101321423) (lf 3326217)) (node (lf 29140078370853) (lf 125358017388676) (lf 9076870068535266394310) (lf 3195211)) (node (lf 1532079) (lf 1513262256791076880) (lf 1153052362330144944) (lf 1474612))) (node (node (lf 1216014783430647814) (lf 103915996995749) (lf 1810525) (lf 9445872513899808129212)) (node (lf 1476558856) (lf 139100905971885) (lf 53332622835744) (lf 3326241)) (node (lf 99517413499013) (lf 181425459019852) (lf 136904835915945) (lf 3277149)) (node (lf 15906349229) (lf 14430150867) (lf 2007219) (lf 138551351017536)))) (node (node (node (node (lf 4630814725) (lf 136353804124246) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 9002984002601856041108) (lf 16443547829)) (node (lf 5570207763) (lf 136902151184553) (lf 139103322218709) (lf 17249067257)) (node (lf 990895282450497676) (lf 1581121) (lf 59930162274341) (lf 3260721)) (node (lf 95668787273862) (lf 15906611405) (lf 139104127590573) (lf 3244399))) (node (node (node (lf 4765048839) (lf 139654620758136) (lf 4765048839) (lf 4765048839)) (lf 12953460911) (lf 8191327264458147414166) (lf 9445854496202495295672)) (node (lf 3556941829) (lf 12550824091) (lf 69825364451415) (lf 9482770506747171569856)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 61029942616135) (lf 3178821)) (node (lf 101716168335497) (lf 14027448463) (lf 140203773452495) (lf 98967321215016))) (node (node (lf 92918464454791) (lf 417811) (lf 6241869851) (lf 68727732019293)) (node (lf 5838659591) (lf 12953559227) (lf 17114587355) (lf 3260685)) (node (lf 55528088969221) (lf 1468220762757849094) (lf 9076870068535266164902) (lf 3342667)) (node (lf 4094042157) (lf 15101206733) (lf 1153051262549885104) (lf 125356405981236))) (node (node (lf 11745222791) (lf 9002857885867424759972) (lf 53332555767885) (lf 69827243532351)) (node (lf 155037179789339) (lf 1564735) (lf 9445746397716005191888) (lf 3309861)) (node (lf 1026915284316102788) (lf 14631420108) (lf 16712016041) (lf 3211615)) (node (lf 3288719399) (lf 14430134419) (lf 2023603) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3d2421c4ad0cf1 0x17dc14348458186 0x5dc17a827d84fa 0x5c413e4847819e) (w 0x190c3434849819e 0x21361f5842c9097 0x213e33285e3081d 0xc4e189831703b1)) (q (w 0x19da18bc5e30d0d 0x9b233bc67b0be2 0x214612b867b8186 0x214e2a685e90529) (w 0x21561ce8399023d 0x215e02a80590009 0x14ce29985f30a71 0x74418681850521))) (q (q (w 0x1b2437c871102d2 0x1436086c70d86 0x17fc30485588a73 0x216e07080f490b3) (w 0x21762fe86030d15 0x10742c8802b06ad 0x186432886710832 0x1794149485f87f2)) (q (w 0x10b2431c68710c3 0x32c00548658bd6 0x106420e802b10cf 0x108c2fa841a90d3) (w 0x108e301841c8837 0xa4a435c6190ce2 0x193c338486d84ae 0xfac208486f8c32)))) (q (q (q (w 0x21ce315844090e3 0x70e14281c30501 0x10fe21f85fd0889 0x11163f285910fbd) (w 0x21d630a861b1079 0x21de35786ad0fdd 0x76243cc5f90ce1 0x152243dc311062a)) (q (w 0x1a7433a487d8a16 0x5343fa487f8c9e 0xfac21548819052 0x221631188089107) (w 0x18f2443c5bb0441 0x21ba31ec63f0bde 0x1fdc3fc87f10b22 0x1eac3ab463f8fd6))) (q (q (w 0x1ddc3d087949113 0x222e32786748f2b 0x2236176861b10fd 0x762447c6130c69) (w 0x183c31c4891863a 0x22562f186829127 0x1a1a44bc64f0ce5 0x1a6c4454899860e)) (q (w 0x226e2b288249117 0xa4244ec24303b1 0xd02104c20d0412 0x95c137420d849e) (w 0x22862c88676913f 0x228e2fb86050ce5 0x229630786191025 0x1f62453c24f0bad))))) (q (q (q (q (w 0x1d72454c61b0c32 0x7441bb87150f0a 0x22b62dd81d89157 0xa02457c6150fad) (w 0x33400548b184c6 0x22d62dd85d69167 0x186c45bc2ed0ce9 0x74436887169173)) (q (w 0x22ee1fb841c8e2f 0x19d245ec5e90a49 0x76245fc2f90c36 0xbfc19648c18ca6) (w 0x12b430c841c9187 0x231e255837e918b 0x7a40ec48c98932 0x23362cb86769197))) (q (q (w 0x193c45f48cf895e 0x18da469c4ad11a3 0x160c33b48d5853a 0x23661f5841291af) (w 0x11d246dc6490d0d 0x128c27f48dd8ca2 0x238624d837e91bf 0x742471c5eb0825)) (q (w 0x129c45f47158e2a 0x239e127833e91cb 0x23a62cc82450bbd 0x99a475c3650ff9) (w 0xa7c14d819f03ae 0x21a6464886891db 0x9c2477c4e51011 0x35445948f182ba)))) (q (q (q (w 0x23ce34f88229167 0x176247ac25704d9 0x190c47948f78b4a 0x1ae43f648f38cd2) (w 0x23ee321866891f3 0xa4247ec3070659 0x1ae43f548ff860e 0x240e16788fa9203)) (q (w 0x19a2482c6590c19 0x17ac13649078bca 0x242e17f82909213 0x18d2486c4bb0855) (w 0x22243ce490f8d56 0x244e2d7891186ee 0xdb448ac3f710d1 0x1a7c31a4917809a))) (q (q (w 0x246e2f288989233 0x247e25d891d91fe 0x1772490c64f0d15 0x1e9c36349238426) (w 0x249e0028711124b 0x24a617282f703b1 0xddc00289250eb1 0x2d4160865a924b)) (q (w 0x9aa495c2630c1a 0x1e9c3ac492d84ae 0x41424d8474925f 0x24ce12b82909263) (w 0xb9e17382fb03b1 0x1492470c4af11c1 0x1b44367493582ba 0x1b4605b84148d9f)))))) (q (q (q (q (q (w 0x148249bc5830cc9 0x196a49cc40f0bce 0x18ec476860d08e6 0x4cc05684370876) (w 0x14ba056c04d0262 0x22c221dc40f0686 0x212400588b18192 0x24f632086869277)) (q (w 0x24ca49fc15d0369 0x168c0ec4941860e 0x19d4328865306fe 0x168e47082e70cee) (w 0x19944a1c5830bad 0xa424a3c643128b 0x51405649498bca 0x252e1678668815b))) (q (q (w 0x1a2a453c583114d 0x4f427a494d89ca 0xa7414f87d5129f 0x254625984810c6e) (w 0x12cc1ac88830fb5 0x18944a8861509ca 0x13410c819f0aa2 0x254617f89329107)) (q (w 0x120420885eb0521 0x60c44180c305fe 0x254e2c9852e9107 0x11424aac0c30821) (w 0x1a342f88635086a 0x154427486251106 0xdfa441c4050aaa 0x17742eb83b90b36)))) (q (q (q (w 0x7644acc1bd12af 0x86431b819f12b7 0x1a4c2f886550cae 0x13431288830d16) (w 0x1752441c5550aa2 0x1a2a4aec5dd03da 0x18dc31e85f1086a 0x10d42f8863492bf)) (q (w 0x18d24b0c6930d1a 0x16924b1c6130896 0x18da4b2c5d512ba 0x17c432a81d912b2) (w 0xdb24acc04d033e 0x25a634589678782 0x13410c831b12b2 0x6f40cf4959884a))) (q (q (w 0x1a4a4b6c21312d7 0x1344ac896792ce 0x15542a88625084a 0x257c309880a92b3) (w 0x1394405496f8c6e 0x25c62f886130d16 0x67c32a865712b5 0x258421a82190d16)) (q (w 0x195c0ec495b809a 0x2574345821312e7 0xdb41dc83c10bba 0x25bc4b8863512b6) (w 0x134312888312b2 0x1772441c5550aa2 0xdb41dc892312d6 0x248e2a88555009a))))) (q (q (q (q (w 0x12ec4acc0e10861 0x25ae1dc85dc92b7 0x25043f5496f86da 0x60c14e829f0fb2) (w 0x183412a88fe92e3 0xe5c1bf813508e6 0x86410985dd0bae 0x18940c1819f0436)) (q (w 0x154c2aa8551009a 0x864056497592e2 0x1fac0cf81d70436 0x10dc40b897112ea) (w 0xd944b18433086a 0x13431286351246 0x2b632e85530aa2 0x51419e82c504d5))) (q (q (w 0x67c10c821304ae 0x25c415087c502ba 0x18443ec8817101e 0x13405686150c26) (w 0xbbc43d40ad9106 0x5141a0833f1247 0x21ec16f833a92e3 0x5144b8824303b2)) (q (w 0x18dc30987fa92eb 0x2b605685510c4a 0x1f54111813d11f9 0x190c33288a71286) (w 0x15542a886150fce 0xf3c27c48a78902 0x25de32186649287 0xa740de89470fcd)))) (q (q (q (w 0x154431288a70c6e 0x14c2453c4810aaa 0x185446a4979926e 0x12042aa894691ab) (w 0x178c20849478aa2 0x25f6167885092f7 0x229c4a3897f8ff2 0x189431b81bd053e)) (q (w 0x12044a549478aa2 0x51419d49818c86 0x95c28f826e9307 0x261624080c3082a) (w 0x25d63f8829f12e9 0x261e36486c70009 0x26040cc898512e9 0x25d632184810cca))) (q (q (w 0x7cc1a0808d0391 0xe5c2d283e703ee 0x13a42ee85d70772 0x155414f824f0cba) (w 0x25fc4a386110aa2 0x229c4a3861112ea 0x20d43088978811b 0x10421f3c15502ba)) (q (w 0x251e06188a78bd6 0x9ba4bac6110a5d 0x25ec061894707ce 0x12042a985510fa6) (w 0x2b40618883011a 0x251e24088a687cf 0x1340cf82131289 0x120432185550aa2))))))) (q (q (q (q (q (q (w 0x2b4441808d07ce 0x229e453826e87cf 0x251610c82130679 0x2c32d84730169) (w 0x9d413d817b0c1a 0x11cc09a497983ae 0x24476860d0cb6 0x8644bc82a102fa)) (q (w 0x67c0e981d70436 0x11ce30886370cba 0x175c2ee83970b49 0x67c0e9821311db) (w 0x160c239853092f3 0x4ba239c6430cca 0x1344bc497b8206 0x2b4046865d0aaa))) (q (q (w 0x3e24bcc5511106 0x13a4228498180b6 0x10cc2394985880a 0x20244c28435086e) (w 0xf9c457863512f2 0x220c0568481011a 0x154c2a8804d0c4a 0x2b61c98354811b)) (q (w 0x1e921f3c3fd1209 0x1eac36244738e2e 0x12f42d780050f3a 0xa5c44c868501ba) (w 0x25e61c586649107 0x88c49b89430bb1 0x190c240813d065a 0x250e2aa8551060e)))) (q (q (q (w 0xa0442482630015 0x26260cc81d8930b 0x1a124c5c6b90fa9 0x40c08e498d85fe) (w 0x2646061889e931f 0x1fa2493c92703a1 0x250e04689430d72 0x19924c9c39b06a9)) (q (w 0x1a7c40449958c82 0x26662f2826c932f 0x252e4a582cf0186 0x1f9a4cdc69f0ff1) (w 0x250c4cb499d8d3e 0x1ae44cd4997811a 0x234240894b1286 0x266e38881d09287))) (q (q (w 0x19924cfc5e90521 0x19924d0c4110bc6 0x178429049a38bca 0x1d663ac8376934b) (w 0x76216ec2dd03b1 0x26144d3c2f505c6 0x26a60cc8985853a 0x103c4d5c5e30cd1)) (q (w 0x1a7c3558840935b 0x26c60828474935f 0x14c24d9c65509be 0x238c13749b58b22) (w 0x26e6061826e936f 0x168e30786ab0b45 0x168a4ddc6ab0bb9 0x99a2d1c3650332))))) (q (q (q (q (w 0x4f427b40b18162 0x26f612a828484cf 0x4d24dfc59f0a61 0x18da058c29b0162) (w 0x10cc48749c18d56 0x183c31289c08867 0x86c0eb80b09387 0x2c6026819f0432)) (q (w 0xa8413988e10ce9 0xdfc328860d0162 0x10dc31985d70b2e 0xd942aa8625086a) (w 0x1340cf82130c1e 0x15442a985a31386 0x10d62f286868163 0x11e4492443791fe))) (q (q (w 0x1894058890e8b47 0x183c219860f0aa2 0x24aa058c5510c4a 0x2c1ff81090152) (w 0x8644418135001a 0x179433e81fd0436 0xa5c06b88ff04be 0x103a054c3070306)) (q (w 0x1b04002410988fe 0xa7449d41358d86 0x265c05888068437 0x10ce070842e8163) (w 0x1b0e1f586c186b2 0x216a441c0b11042 0x24ee061892b827a 0x12044cbc0c310e1)))) (q (q (q (w 0x1f6c4a588f89387 0x26724e2c6150902 0x270c4c5899d923e 0x27160c18615138a) (w 0x1a524e3c3eb0865 0x208a4e4c65509be 0x272e34f87ed11fe 0x272a4e6c4b309e9)) (q (w 0x1b0c0c186b9128e 0x251e0588883011a 0x18ea4c2c985033d 0x3e24e5c4e908a2) (w 0x215c00289cf81ba 0x74438886c90d8e 0x120447982d10592 0x272c14d87ed027a))) (q (q (w 0x26140fe81990f8e 0x251c05b80bb0182 0x271436189430fb6 0x10142a8804d0c4a) (w 0x1b0e441808d0162 0x193c34646c78d56 0x1c4622886348d93 0x1894361860f0d8e)) (q (w 0x13a420280b10aa2 0x1b0e1f5842e8163 0x1b1e17981451289 0x83c2d7830308e5) (w 0x67a42bc6830d0e 0x250440b4883809a 0x250e12b829491e7 0x183c31a844b12dd)))))) (q (q (q (q (q (w 0x189431b896d0ff6 0x2c42aa8551009a 0x26a24a3c6ab0c1e 0x25be02688b30c2a) (w 0x261621785eb0529 0x189432d869f0d25 0xf041be89470aaa 0x14d24d4c04d06da)) (q (w 0x2c47b89c586a6 0x26a430683fb1397 0x1544312827304f2 0x251c30a85530aaa) (w 0x84c10c81d703a6 0x1341b683b906f2 0x26a613189ca84e7 0xee41bc88b30506))) (q (q (w 0x23da4e5c61506da 0x274600588f782f6 0xee41bc860d07f6 0x272c13b861506da) (w 0x251c0e9821304e6 0x1342a885550aa6 0x1a7c32d42778c4a 0x1894139863704ee)) (q (w 0x75c4a386150aa2 0x9ce026836d06fa 0x9de1b2844b1229 0x9ce30a804d04e6) (w 0x9de026861504ed 0x15542a8863312d5 0x2742319c04d06da 0x1854140827d04c6)))) (q (q (q (w 0x245613a89a88cb7 0xfec20f852d0bb1 0xa1447b800b02fe 0x154432d8633122a) (w 0x22cc30a85530aaa 0x84c0e9894712de 0xdb41dc837904e6 0x25bc0cf804d04ee)) (q (w 0x269c10d4273809a 0x2a210dc6150332 0x202c0c1891d0966 0x14ec34f8817123e) (w 0x2342a981830c4a 0x86c0cf8947102a 0x9cc058804d0c2a 0x9cc40a808d1202))) (q (q (w 0x3ea054c9470162 0x23cc3f5421b817e 0x1f6404686b90d3e 0x251c0588183102a) (w 0x13443440b18152 0x9ce1fb844b0c26 0x9ca13bc4b30881 0x46a139c0b106ca)) (q (w 0x250447c45538202 0xd640c1827312b6 0x18ce026836c84e7 0x9b232dc0690129) (w 0x112c48b4869920e 0x2612319c6130c66 0x1a7c41188f381c2 0x60c1ac863306ca))))) (q (q (q (q (w 0x252139c2730162 0x12ec3e948238496 0x26743ed48f78f8e 0xd94054818304e6) (w 0x1f6c139898a8fb7 0xc6c34a40a98152 0x20840c188f284e7 0xd641b280a9011a)) (q (w 0x258c1b6408d928e 0x2c404686328153 0x2c612a8282811b 0x19a2319c1050235) (w 0xfdc22047db8902 0xb0415f860c9043 0xb06118832e857f 0x22261bb88890efd))) (q (q (w 0x195c13948f9898e 0xb7617482dc84e7 0x259a480c5830cd9 0x1340cf821912c2) (w 0x19544ab8972920f 0x245426c868a922b 0x15444b689070332 0x245e02685550c4a)) (q (w 0x12cc48b89591031 0x25b41ac89150d16 0x2344838199009a 0x245e31285510aaa) (w 0x245c27289150d15 0x18944b689070332 0x241e2aa8551009a 0x18dc4af85f112d1)))) (q (q (q (w 0x15440268625120e 0x9c22a8c8090aaa 0x20b22aac15d0186 0x241e2a8808d0d6e) (w 0x241a48ac3f7083d 0x148a2a8c5510d3e 0x245e13789078bd2 0x24762ee83970bad)) (q (w 0x251e309844b0c75 0x15224afc36508a1 0x9fa4b0c42f0bce 0x17e42ff86730a56) (w 0x14ae30a863d0c72 0xc4a4b3c5790c6d 0xbb4339833b0b3e 0x7a413f49698c9e))) (q (q (w 0x25ae0f686730c0a 0x25a4b6c23f067d 0x113c31c496f80f6 0x1adc31b498b8c26) (w 0x26a63128573133b 0x10f24e5c4cf0879 0x1ed24e8c3fd0992 0xbbc0ec49d380b6)) (q (w 0x136434742df85be 0x275e124834093ab 0x1d8c3a0c7ab0e81 0x9840bf827e93b3) (w 0x16ac45541d583aa 0x1adc31e49db8b52 0x275e17489d693bb 0x21ea4efc5830ce5)))))))) (q (q (q (q (q (q (q (w 0x278619d83410492 0x141a4f1c4d30a0d 0x14224f2c3d9099e 0x184431d49e7894a) (w 0x27ae312857113d3 0xb0a4f6c6050501 0x112441042c38206 0x27be081811a9043)) (q (w 0x19ca4f8c5691005 0x85446549f38b22 0x27d6021855c9197 0xa0414382611195) (w 0x180434642878682 0x25b6189896c93ef 0x27e62f9860904fd 0xa0a4fdc5b30d15))) (q (q (w 0x124fec5f30c12 0x18b42ae46cf8d9e 0x17724ffc50f0ade 0x142c2a54a0187b2) (w 0x281626888729407 0x1532503c6a5107d 0x25cc3464a098a16 0x104022808e9417)) (q (w 0x53443d833e808b 0x283e24f841c941b 0x284617882e103b1 0x1a12509c50f0aad) (w 0x16ec4b94a158c86 0x1a3a50bc6930d1e 0x1794320829305fe 0xddc49787429433)))) (q (q (q (w 0x224450b492f8696 0x286e31485b304e6 0x1a3a50ec6010a6d 0x287e4b981d90636) (w 0xa1e17682870675 0x1a4634885f90d25 0x9601281f102fd 0x251a349c62712c5)) (q (w 0x185c4df49478c4e 0x26fe30e89c492c7 0x25a24b5c2f712d5 0x1b3400249698c2e) (w 0x1b1636280048d9b 0x742002c6cb0009 0x1c3c0e846cb8e1a 0x74638981d08e1b))) (q (q (w 0xdda387c75506ed 0x1d6c1bb47138eae 0x1d5e3ae83768eab 0xfd21bbc75f06ed) (w 0x1dc41fa475b8ede 0x1d7e3b983f48ebb 0x14321fac76d07e9 0x1e24286476d8f16)) (q (w 0x1dbe3d7864c8a1b 0x1cc2326c7ad0c99 0x1ea438147318f52 0x1dc63d4877c8e07) (w 0x1b2a3b9c7a90f35 0x1ea438746cb8f52 0xfd63d483f48e1f 0x1baa36dc7ab0db5))))) (q (q (q (q (w 0x1eac39346eb8f56 0x1df63d587908e4f 0x1c32362c7ab0d89 0x1eac389470d8f56) (w 0x1b563d386d48e27 0x1bea376c7a70dd9 0x1e9c38346fb8f4e 0x1d0e3d387428e0f)) (q (w 0x1e323a6c7a70e99 0x1e9c3ad47898f4e 0x1bf63d086fc8eb7 0x1b7a3a2c7a10e89) (w 0x1e8438f46df8f42 0x1d3e3d0874e8e3f 0x123b3c7a10ecd 0x1e840e840058f42))) (q (q (w 0x1d563d0875483a3 0x1d1a37ac7850de9 0x1e143a847478f0a 0x1da63c287688ea3) (w 0x1e0a3bcc7850ef1 0x1e1436647838f0a 0x1d5e3c287568d9b 0x1b9a39dc73d0e75)) (q (w 0x1cf438046e78e7a 0x1bce39e86f28e03 0x1b5a385c73d0e15 0x1cf439746d78e7a) (w 0x1b8639e86e08e5f 0x1c8a37bc73d0ded 0x186c4b547238e7a 0xdee1bd885e8e7b)))) (q (q (q (w 0x245a3c2c69d12d1 0x574293478b82ba 0x57445e826a8f1b 0x1e6e2b588008f23) (w 0x56c12d8259124d 0x19d23d0c27104da 0x16cc2eb47a783ee 0x10823d5c5750f53)) (q (w 0xa413f47ad8686 0x7560ea82610f5f 0xcec39e821503b2 0x482143c2870682) (w 0x1784332473d804a 0xfb4492485f8a46 0x241c14948bd87de 0x238e471826c922f))) (q (q (w 0x19dc33a81ed1181 0x184c225863883db 0x63449349698c4e 0x193c3474187830e) (w 0xbb430d828692d7 0xa40f9817e850f 0x19d4302827f0502 0x75414049c58cee)) (q (w 0x8f40ec41d584c2 0x3644c34247848e 0x288e0c5854a9443 0xc2c0da81590e29) (w 0x236a512c30d051e 0xa3c07b48db896e 0x3240054a278372 0x28605080fc9453)))))) (q (q (q (q (q (w 0x28ae07b81ab052d 0xb0a516c18b1405 0x91c3298a2f84c2 0xa3c0dc4a31867a) (w 0x3644924a3381f2 0x28de3208674946b 0x249a51cc25d124d 0x5640af81890176)) (q (w 0x289e0dd81b9144e 0x194426e83fd1261 0xffc07380b49263 0x2d6064810104c6) (w 0x2892022c10d0089 0x16402a80d90d9a 0xa4a512ca3301ea 0x28f62088a3b81da))) (q (q (w 0x13bc34383170bca 0xe2c20a44ef89e2 0x62445e840e947f 0x6ec0dc815f0a3e) (w 0x2ec06e86ce9483 0x290e07d80f90182 0x291606c80bb01e9 0x291e02c80550d9d)) (q (w 0xa4a524ca451486 0x1c5c367825d01b2 0x57c0ac8189030a 0xa4a525c1bb0372) (w 0x293e06c8a4d84be 0x291e5278a471495 0x13d2525c479081d 0x25aa528c479096e)))) (q (q (q (w 0x25aa529c62b09ca 0x11dc46b4a558c56 0x296626d837e94af 0x19d252dc5eb0525) (w 0x7443954a5d8ca6 0x2952530c2d914bf 0x298e34e84e50632 0x31c06e80050ddd)) (q (w 0x148c0af834894cb 0x50c3d94a678a42 0xa14016835694d3 0x19dc21086050736) (w 0x186c25680d30cea 0x79c5304a6b87ee 0x12cc06b886294db 0x1072431c43d0886))) (q (q (w 0x186c2568a6f81a6 0x29ce1cf867494e3 0xdfa53ac0d50839 0x110253bc4e309ba) (w 0x3c40db4a7981ae 0x29f60c4829494f7 0xa4c06081891471 0x28ae5278a2b052e)) (q (w 0x8253fc3190679 0x57c02c80c1068e 0x288606e8a209503 0x31c07b4a83852a) (w 0x57c541828b04be 0x13e2145c6ed036e 0x1c9416a46ed8902 0x2a1e1568a858d96))))) (q (q (q (q (w 0x62406080bb130d 0x191c14a84111336 0x2a12544c5e50bc6 0x28ac54486690552) (w 0x266c14582909513 0x191c29181af034a 0x1cda545c5e50bc2 0xaa4546c30f03a2)) (q (w 0x19b45438664951f 0xe740138356950f 0x34c09084211523 0x191447c4a938c42) (w 0x1a1254ac8fb0cd2 0x1d5c47c87150552 0x149c02c8348952f 0x9742f64a998376))) (q (q (w 0x2a7632386689537 0x2a54fc62b0d29 0x1c32550c0e701d2 0x8dc515871b0616) (w 0x8143424aa383c2 0x8143444aa58402 0x1a7444b4aa78402 0x6dc01d81349553)) (q (w 0x30405d851f01f2 0xf54208840f00b6 0x1e5c387876907da 0xe1c1d4858f0f1e) (w 0x28f2555c4f909ea 0x176a51ec5e50bc6 0x1daa556c6850b4e 0xdda557c3d51492)))) (q (q (q (w 0x2ace5288ab19492 0x17b41478519036d 0x1c5416d825d056a 0x1b3423284630e56) (w 0x9a406e88f9000a 0xc4c52a4465863e 0x2ad63598aa90b32 0x2ec2058ab308c9)) (q (w 0x8b411380fb01f2 0xd1c1a28aaf00b6 0xa9c13e440b8752 0x3e401d81b688cb) (w 0x51453f4ab380aa 0x180c53c4ab78d4e 0x2a943398a2b0bf2 0x28f440481db0b32))) (q (q (w 0x28c417f831910f6 0x13cc3da84b30d66 0xbb430d813b026e 0x163c3be871a9457) (w 0x7841c38ab9846e 0x28c417f84ee9577 0x4ec09b87b50d66 0x298c40444ef85da)) (q (w 0x115c3f48a2b09de 0x201c09e840509d2 0x1c3c3c7858e89df 0x28c60f083871457) (w 0x13d427c840b1271 0x2aa452888088817 0x13d41d485831462 0x186c176840b09f2))))))) (q (q (q (q (q (q (w 0x2aae0f08aaa8817 0x102c3f48231155d 0x13e427a83a9068a 0x13bc4038aab1272) (w 0x13be02c81b68817 0x1d1c11b834903fe 0x163c3cc87970e46 0x2aae0f0851f0716)) (q (w 0x2af62cc887b0679 0x218c005836706fd 0x17e430184af02ee 0x1a4339867703f6) (w 0xc6443d88170b32 0xcf43db845705fe 0x2d449886b314d6 0x88c27482ed0c36))) (q (q (w 0x2a4a431c13b026e 0x1fac1fb84ad05f2 0x218e09e813710c6 0x2a9255fc1e11455) (w 0x252610081ff1292 0x1a0a53fc6a714fd 0x17842858ac18b5e 0x2b1636587189587)) (q (w 0x742934ac7846e 0x102c43188069593 0xf54387876090c7 0x17a40d282909597) (w 0x2b1a566c5210a4e 0x149c56681dd0616 0x252455d8acb0706 0x7842c74acf863e)))) (q (q (q (w 0xd2436787488b1f 0x2492569c01d15a3 0x28ac569852702be 0x2b5625b809b01ba) (w 0x2b5e09a86e9018d 0xa5256cc6991241 0x3ea56dc0f90356 0x1642938add803a)) (q (w 0x36406e86c502be 0x163c53385e915b6 0xf543b187410efa 0x1b143bf84c695bf) (w 0x12dc1d48ace95c3 0x3ec56a80f8959f 0x2b3c02d822d07a6 0x5544de422d8752))) (q (q (w 0x8b455a8808937b 0x13d425984f905da 0xe0c566422d8c36 0x1fa45658a31060e) (w 0x1fa255ac4b70752 0x1a6452a4acf8462 0x1a3c17f8acc95ab 0x193c3158383070e)) (q (w 0x2b8e4048adf0d32 0x169c2d98a2d0fe5 0x1fe434c862b1242 0x2b3c55a8ae295cb) (w 0xea4259840b045a 0x8b643184f909ea 0x1532205c5af0d09 0x8b440348638bd2))))) (q (q (q (q (w 0x8dc3918376845b 0x199455281df0b0a 0x190c47d84b7097a 0x8040ff82968e47) (w 0x8da544ca89156b 0x1b140db871b03fe 0x37420a83470a3e 0x2a2407880ed01b2)) (q (w 0x8045434a8983c2 0x19b433281df147a 0x4ec09e82691512 0x2a2615585ec947b) (w 0x3b406e8021130d 0x18c28a851701e2 0xaac36d85ed0526 0x2b1c527871b0e3a))) (q (q (w 0x860f08a8f046e 0x374002815f036d 0x293c14b872b01e2 0x73c10081ff05aa) (w 0x2a5432284610042 0x18e0f0858511f2 0x2a2c0d282010521 0x199442f81df0bca)) (q (w 0x293c1fa46db8cda 0x191c3348021151e 0x78411b8ac70e32 0x261c39440218b0a) (w 0x6dc334815f05aa 0xa4407880dd0bca 0x8040ff8a4f052e 0xdd40108a8b839e)))) (q (q (q (w 0x1c8c36d81e100c6 0x9a409e813b147a 0x13e41d48ab080c7 0x190c3328585096e) (w 0xc8435f8aac8db7 0x19f432e8223063e 0x142c2f64aad8c86 0x22ac54b825d0b5e)) (q (w 0x1d543ae87570f46 0x16c07d80f90136 0x161436d8aad0e46 0x199455281df0b06) (w 0x13a432188fb096e 0x1b6e27c83a9079e 0x1da4332858507a9 0x8dc56387210c8e))) (q (q (w 0x2a5e0ef866c8e47 0x1d9c1ea4aad8b0e 0x2b8e54a82d50e56 0x2b9e2c283451271) (w 0x2ba638a876907a9 0x1c8a575c2c91539 0x1c8e27c83a9155a 0x2b8e1d4826915c5)) (q (w 0x13e2576c14914fd 0x26943324ae395c6 0x2b8a577c5850706 0x2bbc5568723039e) (w 0x2ba20e7c06309f2 0x2bac27c8aef0752 0x27664ec83d48e47 0x2ab40e782250e45)))))) (q (q (q (q (q (w 0x145c2f641cf80c6 0x2b8e55b88168e47 0xb14574cab71011 0x2a52578c6470cd2) (w 0x2bc4365872505aa 0x8c41138acf04d2 0xea436d8aef039e 0x2ab4111806309f2)) (q (w 0xaa45634063845a 0x73e47d884b154e 0x1192113c4e50ff1 0xdd401046db82aa) (w 0x2a1c390876907aa 0x2a2a010caad046e 0x4ec09e8021155a 0x4ec0e78a3d15de))) (q (q (w 0x18c27a84f3027a 0x86134822d155a 0x280a031c03d0a99 0x2b6a0e7c20503fe) (w 0x1c6c12e86c501ba 0x20e2116c237158e 0x1fda51ec6910b66 0x30407d4a8b95ca)) (q (w 0x142c2914aa780b2 0x10541a288bc955b 0xec42a44acf8822 0x163c5664ae5875a) (w 0x1e642c78a6695e3 0x2bce0af86cf0e92 0x2bcc2918aab0a49 0xa5c14880dd0bd2)))) (q (q (q (w 0x2aae10081ff149e 0x1b3c569879915e1 0x293c0d7815f01f6 0x2b7602c8adc95e3) (w 0x3ec07c809b0d9d 0x18a579c1af02be 0x29ac42040638076 0xbac19e8ae30632)) (q (w 0x774187891694d7 0x1c7411b81cd03c2 0x1faa48bcab50e6a 0x29ac3fb87f911a6) (w 0x2aec2914a6b826e 0x2b6c55a81af0bd2 0x163c2914ae381f2 0x2bde1c1834895eb))) (q (q (w 0x210257cc3870b1d 0x16cc2ee4afb89ca 0x2bfe285852095fb 0x13ba564c15f1591) (w 0x1e3c3cc813515e6 0xdd41b983d489df 0xe241c685269603 0x2c1605d848c9607)) (q (w 0x1d643aa89870eee 0x116c04f83f4960f 0x78455c409f8812 0x2ae606c86c48813) (w 0x3e438d8b0981ba 0x7740d7815f046e 0x2b7451a8ada9617 0x2afc29185270bd2))))) (q (q (q (q (w 0x19251acab31606 0x1b6403b8089071e 0x36436281350dc6 0x57c58580f901ba) (w 0x12f451a81dd035e 0xe3e27684eb08b2 0x17a42068aa30a41 0x3dc14b82950516)) (q (w 0x8dc38e81a5035e 0x8dc38d8b0903ba 0xd2236cc1dd02be 0x1b8e2d7879d0e82) (w 0x12343bb87450691 0x103437183751547 0xa540d580f71592 0x3c414781b68dc7))) (q (q (w 0x178434386830dc6 0x2ab429185270bd2 0x4ec36c8b030812 0xeac2d746d99292) (w 0x2b744c386830f3e 0x149c55980d90bc2 0x2c2c5718aad0a46 0x1482371c9491576)) (q (w 0x2b0c533ca67081a 0x13bc3a487a515f2 0x2aee1c281a515e6 0x6dc51a828f11b5) (w 0x3ec06e80d91576 0x1b8c02d83d101f2 0x25241c786d909ee 0x21ea1c7c02104d2)))) (q (q (q (w 0x2af433b46d98b32 0xa1430286748dc7 0x2af630d82ed1577 0x102a561c38d157d) (w 0x22ac38983030f3a 0x2c0c2918aad0bc2 0x2dc15380b095c7 0x6bc0d280fb11fe)) (q (w 0x12f45618ae302aa 0xc7c01081a308b2 0xe3c1158225027a 0x1c5c3cc40b18c36) (w 0x31a585c58f15f3 0x17843414b0d88f2 0x2c3445583ab14ce 0x74438b86ef0e92))) (q (q (w 0xb1419583031616 0x3ec05b809b08ca 0x5540d7815f01f2 0x89418f81a304d2) (w 0x4f427b83850456 0x2b0c18188da961f 0x178442b4b119616 0x215e5888523155a)) (q (w 0xc0c2f08b0b0a45 0x215c1d586890d06 0x2c427b8b0f070a 0x8ac112813d0042) (w 0x192c34340b1871e 0x2c4403438f8606 0x1b8403280888163 0x2afc20487990766))))))))) (q (q (q (q (q (q (q (q (w 0x1b8622c838d0b1e 0x215e34c86b30ff1 0x261c04486dd00c9 0x3ec04d80dd045a) (w 0x6bc0af81dd01f2 0x116427588f90766 0x1dc42634abf89da 0xdc423f80c70dd2)) (q (w 0x2afc587c09b08b2 0x13b40d780f901f6 0x148255fc26902be 0x2bc4148840d0bd2) (w 0x69406e84ef0b1e 0x6bc07c80fb0136 0x3ec5878abf0402 0x9a40d7815f01f2))) (q (q (w 0x116447c4abf89da 0x102400a808895e3 0x103456946e18dc2 0x149c0f086e095a7) (w 0x26c57883b315a6 0x1b8658180f901f6 0x2c3e11b8ab90e35 0x261c39a830f0521)) (q (w 0x2b6c58781cd01b2 0x6ac20485230bd2 0x13ac370805900b6 0x2afc58184ed1566) (w 0x17a42778af48dc3 0x8040ff8291149e 0x2afc5598b030dc2 0xa2c15a46e189da)))) (q (q (q (w 0x11e422f845d04ba 0x1c74393871305b6 0x9a456382370e36 0x6940d781dd0276) (w 0x3742d18aaa8517 0xa2c1008ab5149e 0xa52145c15f0276 0x8dc12e871b1612)) (q (w 0xd8c1db45a3958e 0x80c102828b06c7 0x293c3678753039e 0x168c55a80dd0402) (w 0x13c409d81dd034a 0xe34566428b82be 0x168c100828b0712 0x4ec0ee81a502be))) (q (q (w 0x2b2420683488517 0x245c0d5874301ee 0x11e41a443b7852a 0x261c36787590e92) (w 0x29ac34c88068e3b 0x1c7400c8a811012 0x88c1db80d901ba 0x17a42938b030276)) (q (w 0x1a9c42040198a46 0x621dbc8570fee 0xedc53584791586 0x6ac07b40198446) (w 0x16b41b1471d852a 0x1b943cf875300ea 0x36406e89870d9e 0xd1c20685e90e3a))))) (q (q (q (q (w 0x10242938523155a 0x29ec55a40759606 0x29ac00c807503fe 0x88c09d84f10516) (w 0x2c41db80210dc2 0x1d61c685208033 0x2c341bb847f15ad 0x37436780050dde)) (q (w 0xa2e07c80fb01b2 0x1a42204c61b1575 0x20e457d85ad8b66 0x89c54546e19082) (w 0x1a442d38a2c8e3b 0x210457d83190dc2 0x3ec05b871d157a 0xedc23b8155035e))) (q (q (w 0x215e2068aa28e3b 0x17a412f8ad30a49 0x2c0c5598adb01ea 0xad439782da922f) (w 0x7842c78b0b0f32 0x28d4564845f08ba 0x7fc07d8b030516 0x245c0db828d051e)) (q (w 0x149c2068ad08517 0x2acc4c387930b1e 0x3ec48b80d91606 0x163c3ca848c851b) (w 0xdd41468aa71592 0x2c0c13480fb0516 0xc3c0e6822c8517 0x148c2f482910402)))) (q (q (q (w 0x1427787370b1e 0xa2c02c805b0356 0x2acc581891701b2 0x8405880190e3a) (w 0x8b628580628033 0x1d8c3758b0d0e25 0xfdc210428b87aa 0xb6e5818af0851b)) (q (w 0x1df41a4858f0a4d 0xf5405d87630e82 0x2c0c16d84f70516 0xa2e07c805901ea) (w 0x1e5c27787791609 0xdd442b85270b1e 0x3d402c81ab0516 0xa2e5818ab301f2))) (q (q (w 0x266a16dc2c50655 0x9f4162832b0602 0x36406e80b7130e 0x6bc0af80f901f6) (w 0x117e115822502aa 0x6ac568840d01f5 0x17a438a83010522 0x1e642c785270a46)) (q (w 0x8ac11286cf0d9a 0x2b7c27b44ef9606 0x1de4246837508b2 0x2b74293858f0f2e) (w 0xa2c06c84ef154e 0xa9c22f8ab31606 0x2c401081a304d2 0x64118813d063e)))))) (q (q (q (q (q (w 0x27c05180f68033 0x199c28b85ed07ea 0x1c6456382af0552 0x4ec27682371096) (w 0x190c552847b0902 0xf44560409f83ba 0x19411b808909d6 0x1bbc3b986df0e3e)) (q (w 0x31c01b822d0dd2 0x3e407d809b15ae 0x7740d7815f013e 0x190c55284830902) (w 0x13dc1d58682806f 0x77c333409f897a 0xc2c42540b18b0e 0x2a9409d84ed158e))) (q (q (w 0xa3c205428b8c86 0x16c0db80f90316 0x1c4c38c879d046e 0xdc145809f0e1e) (w 0x2a9423d848304d2 0x299201bc6430162 0x8de07c80fb0136 0xcaa145c1af02be)) (q (w 0x22ac331840b8606 0x4f404f828b15c6 0x120c2408269006e 0x190c0588aa508f6) (w 0x1d4c1b18376806f 0x73c52780dd0d9e 0x8041028203156a 0x4ec27884ed0b46)))) (q (q (q (w 0x6940ee847b0906 0x197c39140b182be 0xa2e4d286668407 0x120413480b1046d) (w 0x80a058c15f035e 0xb24195828b055e 0x120424183490d96 0x1ba437783f50e8a)) (q (w 0x3e407d809b018e 0x57c058813d044a 0x11ec13481dd035e 0x26c56b40b18902) (w 0x6be016800a818f 0x6ac2f483010521 0x1b3407d85250e2a 0x8ac11280c715a2))) (q (q (w 0x198c19541ab81b2 0x2b740db8527051e 0x2acc48b81ab00b2 0x12042418269027a) (w 0x2c601080190162 0x88c3f482eb15d1 0x8400c80370162 0x16640bf40199002)) (q (w 0xde02a89ce8043 0x1042058c01b036d 0x2a5a051c0bb0146 0x16cc34a41ab83c2) (w 0x57c02c81ba8407 0x116458084f6846f 0xe1426384f68517 0x1de4145848d06e2))))) (q (q (q (q (w 0x1cac39687710ece 0xa52157c2d90e4a 0x97c06c8349834e 0x1c5439f86cd1532) (w 0x198c16882370d96 0xa2c42b43638906 0xa3c3a080f50ec6 0x6d42938b031532)) (q (w 0xabc11b815903ce 0xc14183805b06c6 0xaa413480371466 0x19d2145c32f065a) (w 0x186c157c64f0d32 0xa3c20680f486c7 0x5640f381b50a4e 0xdc002872b05b2))) (q (q (w 0x8dc1458481148a 0x9a4197832d0552 0xec06340058032 0x31e0dc80f901f6) (w 0xfdc3da814f1525 0x16c145c7fb05d6 0x8dc06387e908bf 0x2a277c47704d2)) (q (w 0x27a278c0b500f2 0x20243598759146e 0x13ba28bc80710fe 0x1fe2277c0050032) (w 0x163e3fb83b711a2 0x3ec0dd80b70db5 0x1a245338a248b47 0x13dc33c83ab0b06)))) (q (q (q (w 0x27c25e86410bc2 0xbe42c787590e7e 0x1fdc30d8987026a 0x145a2c7c03708ee) (w 0x2a9c5228037130e 0x186c403451785d6 0x2a9c522858f0a2e 0x13bc240847f08f2)) (q (w 0x1623b8019000a 0x1082277c13d0fd1 0x13ba28bc3f701a6 0x1409d84770516) (w 0x197e39e84648b1f 0x1ed435982530dc5 0x13bc36dc2eb100e 0x4dc09d858f0902))) (q (q (w 0x1ed2002c477000a 0x8dc063805b0286 0x13c4099458f84d2 0x2dc06780f501ae) (w 0x12cc17f865f0f6a 0xb14063805b0b1e 0xcbc196823709ea 0x640d182690fd2)) (q (w 0x68c2d144f1800a 0x8dc22f80c68b1f 0x554293445f84d2 0x13c400c845e8b47) (w 0x13c653c80f888bf 0x197e2c782c51529 0x1b8e1c183871271 0x1b8c1d4805b155d))))))) (q (q (q (q (q (q (w 0x21a374c4f909ea 0x61403283d500ee 0x261c36e86e50eca 0x6e405181590076) (w 0x1ba455380f90376 0x13e427a86e30752 0x117c043c0050032 0x4ec14587e88147)) (q (w 0x1a1a145c0a3027a 0xaa4149445f897a 0x79c39482d50dbb 0xfbc3328669130e) (w 0x3c420885eb0bc6 0x4f4134805501e6 0xaa451346e5846e 0x290447d864308be))) (q (q (w 0x61453f8a871012 0x9a43da82eb04a6 0x6ec0ac81b915ce 0x4f409b86e58dca) (w 0x4ec09b86db0276 0x64051828b09de 0xc1438640a3800a 0xcbc1968aeb05a2)) (q (w 0xf543b180190fd2 0x13e427a83a915de 0x197a145c05b000a 0x13e457784f50752) (w 0xa2e00280190516 0x197e57b838313b1 0x6d4293820714d9 0xc2453046db8552)))) (q (q (q (w 0x1dc43b38b01098e 0x56416c87250e56 0x197c15483a90db6 0xcb4162858f00b6) (w 0xea411b8269065e 0x643f484f909ea 0x131a145c28b000a 0xb6647d86690c8a)) (q (w 0xb5436282a9149d 0x1c9c11b885f0b0e 0xaa455c82968b1f 0x163c0ac81a705aa) (w 0x15418f823704d2 0x1d843b882d90e4e 0xea402d83d50ec6 0xb6627c8aef09ea))) (q (q (w 0xb64063c269018d 0x295437042d9846e 0x17b417f850b1012 0x3d41db809d0526) (w 0x2ae425b846108c6 0x1d8c25986c50e26 0x2b822c7c3a907aa 0xa4407780d9144a)) (q (w 0x149c2f481a7052a 0x163c1b983870a42 0xea402d865f00aa 0x1a12293c31f046e) (w 0x8dc063458f8c96 0x13e427a82d90a4e 0x31e00280190516 0x225a145c5b91241))))) (q (q (q (q (w 0x186c17b82d98b32 0x197e12a82808a4f 0x762043c087018d 0x13bc04340c78482) (w 0x4b408880948db7 0x1e41bf84e307ba 0xf7404a411181d2 0x19c1bf86e180fa)) (q (w 0x94c088c1110016 0x1ed405a84ab0932 0x1fea374c13b026e 0x4ec09e81370dca) (w 0x126c05a81108dcb 0x1ed44038253095e 0x4ec09b86e90dca 0x16d41b283cc8223))) (q (q (w 0xf36271807d07ba 0x28c04381110db5 0x164008019000a 0x661c18387109d) (w 0x51450b82490679 0x1632043c6a70632 0x16ba051c7570f2e 0x16640fd41118f4a)) (q (w 0xb4449346db80d2 0x163cd80048dcb 0x1ff2374c6450cd1 0xb242054005800a) (w 0x89411587148817 0x1bbe184832c8dd7 0xdfa38ec6990a4d 0xc34542472389ce)))) (q (q (q (w 0x181c2ab47278616 0x16c0dc473d888e 0x1d862c286648e8b 0xcaa002c0051009) (w 0x22aa3b1c2c90602 0xcb4112822b0ec2 0xc1c32184bd096e 0x180434a476195d6)) (q (w 0x1c3c3ba848c8ecb 0x1dc61f6840e8ecf 0xa4a3b9c6530cf1 0xc4c50b477d9236) (w 0xc4c50547958d4e 0x215e3538249047e 0xcf242fc3870cc9 0x1532468c2530292))) (q (q (w 0x142c2b38a2d075e 0x1d4c1af49178316 0x2c043718aca9237 0x24a371ca490ed6) (w 0x762049c099024a 0x194c2ae8557043a 0x19dc33a85990c02 0x107c1cc8356824b)) (q (w 0x24066876b883a 0xf740a180908013 0x12641bf493980fa 0x194c33949399272) (w 0xe640138938934b 0x2c06a841d083e 0x110421e804b0012 0x189c30a83f70896)))))) (q (q (q (q (q (w 0xc1c3b0884a8013 0x255c2ab49398902 0x92c34586010caa 0x1a7c2b98a1b0b66) (w 0x1b8e2b386e2939f 0x1b8c4ecc3a909e9 0x20244e7880309f2 0x274c02d84811272)) (q (w 0x248410f8a1e939f 0xdfa505c52714aa 0x1b8c27c4a1b9262 0x11fc50d83cd1006) (w 0x12dc5588a258702 0x289e4e9805b097a 0xe9433b85971435 0x11dc23f8ab105f2))) (q (q (w 0x289c51ac8db09ea 0x1aac5058809060e 0x243fd89cf100e 0x274c02880050c4e) (w 0xc1c42540099002 0xfdc2258a70939f 0x1fea513c9cf100e 0x201c3558a27146a)) (q (w 0x13944048307139e 0x1fa400280090966 0x289e2db855e8013 0x76449485990ce5) (w 0xfdc22584f0946b 0xe641bf44f18c4e 0x156251bc41d083e 0x1a7c2d9868b0c02)))) (q (q (q (w 0x18042ab4a418ae6 0x29042d9808d0d16 0x280a520c69f0ae6 0xc7450b4a458b4e) (w 0x299617a89a71493 0x299e25e84b70ead 0x291c01b8af3036d 0x12f425b8758948f)) (q (w 0x12f4523837694d7 0x13c43fd4a47896e 0x1a42278c009000a 0x62c2b382ff148a) (w 0xcb411886e2948b 0x120427a84f90752 0x200c5228a0b100e 0x1b8e313869f1482))) (q (q (w 0x291a3b0c4810ec1 0x12f43b08807144a 0xc1c19682310f6a 0x2ac221bc307086e) (w 0x120432186650b0a 0x23ac39e476191b6 0xe04558473d8b6a 0x236c3b088071436)) (q (w 0x99c1d586888ec3 0x200c39e8761097a 0x35c21b85630ace 0x20241838627052e) (w 0x23ac2af42678dc6 0x233c50d44378b6a 0x201a39ec6ab05f2 0x15cc21b873d1272))))) (q (q (q (q (w 0x99c0c1818b1006 0x99e31386e31012 0xa4221bc3ed1495 0x181c22346e384ba) (w 0x1413388008ec3 0x2600484f10fd2 0x1072133c4e5102d 0x1a4a278c3f70896)) (q (w 0x34c51b49398d3e 0xfdc30a84dd09c6 0x243fd80050896 0x201c271873c9437) (w 0x289624084f48e7b 0x1cf600284b30e7a 0x28de35582f9119d 0x26004873d1435))) (q (q (w 0x13e239ec697112d 0x5141434a1b87a6 0x92411f81d8948b 0x291c0a28340948f) (w 0x149e29383129497 0xbac0d181d51495 0x1854004829b0d72 0xd642234009800a)) (q (w 0x181c2ae4a4b81ae 0x1ae42774a6d888e 0x2782538c009000a 0xa6c09b8a7985d6) (w 0x140048a7109de 0x26183877c800b 0x15742ab821d033d 0x15763d7828089df)))) (q (q (q (w 0x22fa3beca730e79 0xb144ef47af88ee 0xffe1ff800a93bf 0x2592538c6430d05) (w 0x12a44374a738b72 0x143fe4a7b8b2e 0x90403d8094800b 0x16ec18e868c812b)) (q (w 0x2a1e03c808e9503 0xa1248cc6231231 0x8413f4417882e 0x17e42ff86730aba) (w 0x2a2e168832e8043 0xcb254ac51b081d 0x17b20e7c305039e 0x8ec0ec4a9788c2))) (q (q (w 0xe6c1ab4a99848a 0x2aae57284f69547 0x16341a587470f2d 0x10440f3801d155f) (w 0x2ace28d87709563 0x2ae62c28345109d 0xa424ecc9d909f1 0xa5255dc3050322)) (q (w 0x1b345108abd8326 0xd7a55fc7151336 0x1522560c5490326 0x2aae55583ab074e) (w 0x10f2117c22f065d 0x30420a4ac989b6 0x15442ac4acb868e 0x1546311867d0aae)))))))) (q (q (q (q (q (q (q (w 0xdba566c2cf0ccd 0x1ab44494ad18786 0x2b4e309841e9127 0x106a56dc6b10ce1) (w 0x16443384add893e 0x16cc42b4adf8c2e 0x1044fa4ae18c52 0x2b8e355863893eb)) (q (w 0x2aa2572c5830a41 0x16ec50883390b92 0x166433b4ae98d92 0x2bc634e86c895df) (w 0x18e2579c07b0255 0x2b8a57ac60f0d5e 0xcea571c6270c1e 0x2c064eb8af78626))) (q (q (w 0xd2a581c9fd0a69 0x262582c1350e7e 0x5e42984b0980d2 0x189431b4b0d8b2a) (w 0x18942b98636961f 0x155c04685589623 0x2c4e2878530811b 0x25d258ac69f12cd)) (q (w 0x259a58bc5710a1e 0x149c57449678d56 0x188c3088b148a4f 0xbcc256887e95d3) (w 0x15c4287808c962b 0x21e44b34b198c4a 0xb7a43cc6110b22 0xc6419d8691042e)))) (q (q (q (w 0x25aa58dc971028a 0x1a8c3474b1d8c46 0x22ee22488ba963f 0x28a2590c49f0ced) (w 0x12d427a4a29819e 0x6ac1974b2388f6 0x64451c4b2585a2 0x28e614b8293149e)) (q (w 0x2c9e22c84610821 0x1832594c2990419 0x140a595c6110a1e 0xac20e46bb8d76) (w 0x2cbe3098b2d8832 0x6ba598c18b0529 0x2cce13e828104c6 0x108259ac13d01e9))) (q (q (w 0x1adc27f4b339666 0x2ce62dd8690966f 0x80a59dc3e50a09 0x18a44fd42038c52) (w 0x2cf61568a9a93f7 0x1a4259fc2570bd9 0x27ca5a0c5b909aa 0x18b422149f38c2e)) (q (w 0x2d1617986769687 0x2d1e0b9829904f9 0x1a425a4c52d0841 0x210a5a5c5b909ce) (w 0xbc433948438c32 0x2d362cf86170c9e 0x2a025a7c619141d 0xc1c1944b518c9e))))) (q (q (q (q (w 0x193c18e89d496a7 0x23925aac6ad0c46 0x112c2204b578d5a 0x30c42d4b598c4e) (w 0x2d7609b812096b7 0x2c725afc29b0501 0x189431a4b1d8d2e 0x2d8e183832a96c3)) (q (w 0xcb25b2c4e116b1 0x15cc31a4b678462 0x3a45024b698c4a 0x10f40258440940b) (w 0x189c1fb844b0097 0x183c313890e96d7 0x2db60748446921f 0x189c22686b70c69))) (q (q (w 0x2dc61ef850896df 0x140a520c6251481 0x16cc2a84b73828e 0x14c25bac5f30aa3) (w 0x2d5a5bbc67304f2 0x165c1ab4b798bf2 0x18545af4b7b8b22 0x2df6070829296bf)) (q (w 0x3e248fc18b123d 0xd9c2234b7f81c2 0x2e062e4833c86cf 0x4ca554c6911552) (w 0x180c0254b838102 0x66c4ff4b858bf2 0xbac5a349ff86d6 0x2ca61768b28968f)))) (q (q (q (w 0x2e1e30f81730505 0x10725c4c05b01f5 0x16444d24b8b87f6 0x2e3610a85da934b) (w 0x22da46ec4c911b9 0x186458a48b78d6a 0x132c32a8474962b 0xeec1de8690971f)) (q (w 0x106430186709723 0x2e4e30c8393072e 0x12a5cac3070525 0x125423a4b9787fa) (w 0x2e6e2bb863a9733 0x2625cec4811295 0x18da04cc3e300d6 0x22821f1c6150536))) (q (q (w 0xbe44f94b9f85f2 0x1a645a84ba18c9e 0x282a5d1c62b16a3 0x16f42eb4a0b8d32) (w 0x2e9e0d18580974b 0x10f25d4c5b90bb9 0x12042074bab86de 0x259e3088966975b)) (q (w 0x14ca5d7c3fd0881 0x1a643384bb18b2a 0x2ece30b864f0b22 0x27025dac20b0b61) (w 0x2dd431b49c18c1e 0x127c30c841896eb 0x127c34d886e976f 0x2eee34c896a9773)))))) (q (q (q (q (q (w 0x14c25dec5731381 0x11dc33c4bbf8b8a 0xa2e26a828a9783 0xcaa5e1c5950a61) (w 0xf645394bc5859e 0xa52539c6a506f2 0xc6c5174bc790ca 0x28be0ec8973134e)) (q (w 0xffa5e4c24b0482 0x18b421f844106d6 0x227611c889c87ff 0xb9c2db823b0bad) (w 0x18a42ab4bcb8cee 0x156c316836c979b 0x18a42af4bcf8ab2 0xc344554bd18b66))) (q (q (w 0x113c4474bd38616 0x2f56016817c911f 0x1804298897503de 0x1aac2c888a10ce2) (w 0x2f660a68a7e97af 0x2f6e17986b30ced 0x1dce0ec82e70ee5 0x2f7605e80c50d9d)) (q (w 0x23725efc4811359 0xa4a46ec49307fa 0x2f86070886590ca 0x19c40fb82b703b1) (w 0xff456441f78cea 0x168429b4ac98c56 0x9ac0f2866c8b43 0xfc2174be385a6)))) (q (q (q (w 0xd825f2c0e5052a 0x12ec4264be7874e 0x2fae2c1852297d3 0x10b25f6cbc1081d) (w 0x165c44b4895912a 0x2fc60bd835497df 0x1b225f9c0e11099 0x1a425fac5b30c52)) (q (w 0x18da5fbc5a70966 0x2fee2bf8bf98d3e 0x1a545fec603088d 0x30062bf863a97ff) (w 0x300e32184bb0d05 0x21c2602c0e117d1 0x18a43474c078902 0x289e0cc8a269813))) (q (q (w 0x2f3e2ad83b9179d 0x2c044eb896d05b9 0x2c06240841092db 0x19d246bc2c511ad) (w 0x12b433a4c0b894e 0x180c2104c0d858a 0x30462dd8a10981f 0x1232609c3bb0a11)) (q (w 0x178c486448d870a 0x13da60ac09f074e 0x15cc5ba4c17879e 0x4f41974b758d3e) (w 0x15462b985509833 0x170a60dc48110d1 0x170e2eb85df077a 0x177a60ec02d06a9))))) (q (q (q (q (w 0x27ca60fc59707be 0x11245074c2185e6 0x233a507c3f70c32 0x19043474c2385e6) (w 0x106c30e8a90984b 0x1cf2548c41d0242 0x184c278473d8c1e 0x2d661fb8b5889e3)) (q (w 0x2fd25a6c69d1699 0x18a45ba4bf58d32 0x308e3598c2296eb 0x282228bc6210a2d) (w 0x15941164a098aca 0x2bb61298aec845b 0x2d92046c6250119 0xe545c94b6587ee))) (q (q (w 0x2c7e3118b1e9727 0x2caa4d2c6171349 0x1aac43c4b2b8c4a 0x22de30d88b690f3) (w 0x2e8253ac62114e9 0x15d45134ba18d32 0xdee24b837a944f 0x1df255cc4851571)) (q (w 0xedc31f477d8c9e 0x862f780208c7f 0x25b24e2c61b1389 0x18845994c278d4e) (w 0x2f5e3088bd69667 0x28b251ac61b1469 0x1a9c2934a2d8ace 0x2f2e2ba8bca8a4f)))) (q (q (q (w 0x156e2ad85fb0abd 0x2b9a2afc6970ef9 0x15e45eb477d890a 0x66242801895cf) (w 0x149a505c62b1415 0x15ac41745278c36 0x57444f4bd78ad2 0x11e423f83769853)) (q (w 0x24d628589349857 0x2d225cfc4a7173d 0x19d433b84090c06 0x2d2606982f9095a) (w 0x180c210802d1545 0xbe445f84090cee 0x30b630c84ad01a6 0x249a617c9f10f85))) (q (q (w 0x804154809b00c6 0xa540da826f04d6 0x26e0c582571266 0x26c0da81df04d5) (w 0x9ba04dc18b04ae 0x6dc12b809b001e 0x142c0c585670137 0x1e7c2d84c3182ba)) (q (w 0x30d60b2826e9867 0x2cea61bc69b1241 0x92c2ef4b3b8d4a 0x940a381209873) (w 0x194424d88be804b 0x30f62bf89c09877 0x30fe4f986010a61 0x19da620c7690f2d))))))) (q (q (q (q (q (q (w 0xe6460e4c438736 0x21e42978531188b 0x36c21748798b22 0x114c2814c4787e6) (w 0xaa415582909893 0x267e4cf854a9897 0x3da626c2050402 0x1a746044c4f81c2)) (q (w 0xbdc33b4c098c9e 0x36c21642f78b32 0x314e2b587d298a3 0x1c4e389877f0989) (w 0x1dfe071825f0529 0x31562428979081d 0x103c334801d0dc9 0x7740b546e58822))) (q (q (w 0x316637c816a98af 0x1a5262dc0e1178d 0x304c2814c5d8b82 0x317e34b89209827) (w 0x318631584d1088d 0x318e1ef84a50a09 0x27525dbc449176d 0x30c3c54c658632)) (q (w 0x1d76230875c98cf 0x8ba634c2d10cd1 0x12fc3414c6b8272 0x21843424c6d8c92) (w 0x31c63a9836098df 0x31ce25f84c11155 0x108263ac2590cf5 0x13d263bc5f30c0e)))) (q (q (q (w 0x6521c2c4f7070a 0x1b4a63cc6cd0e12 0x1bfa63dc05d026a 0x317a37fc1690d9a) (w 0x11344494c5f8c46 0x188c312883a9127 0xcbc18086ea98fb 0x17a42a54c7f8656)) (q (w 0x24ca641c2951903 0x310a642c191061a 0x5741374c438732 0x2bc66088af0990f) (w 0x121a608c9890ab5 0x1bfa644c70f0eea 0x322e135826d0036 0x22ac50a820b1265))) (q (q (w 0xb2c242847d17a6 0x5841354c8d85a6 0x12e425a875882c3 0x324610285ae991f) (w 0x2325bec25716f9 0x12ec4254c938ae6 0x325e021836c992b 0x156264cc2ff16f9)) (q (w 0x1342ab4c9b8ade 0x1d341b04c9d8ab2 0xdac5b64c9f8eb2 0x17bc2ff855c96db) (w 0x328e0c582909943 0x328a652c18b0371 0x30c07b4ca384ae 0x2dac1fb8baa994f))))) (q (q (q (q (w 0x188c3464ca98c4e 0x62c62d46a38d46 0x32b60c5893e9957 0x23d2657c681052d) (w 0x18a43464cb18596 0x32d61ac855a9967 0x31c265bc4bb18b5 0x1c5c0884c718d9e)) (q (w 0x32ee01583549973 0x32f62988bd50a5d 0x2265fc3f30bd9 0xcb2660c4bb01c2) (w 0x10d41484cc3827a 0x296e52d8432998b 0xfdc5db4cc781c2 0x18641fb8b2c976f))) (q (q (w 0x10a414b4cc9893e 0x148a666ca091997 0xca2667c1e303ce 0xb3438b4cd1859e) (w 0x1aac31e4cd3858e 0x32b62b38cac99ab 0x335e12c825b030d 0x33660c5886311fd)) (q (w 0x336e322847d0cc9 0x218e0c588630521 0x32ae0c58ccd1955 0x33362f785ff04fd) (w 0x331266ec18b052d 0x62c1838cd91996 0x337e0aa826a9997 0x1a22670c6430ccd)))) (q (q (q (w 0x5741354ce3860e 0x339e167892c99cb 0x1042674c3eb081d 0x11c1b74ceb87d2) (w 0x2fc05c8abe99db 0x33c6510899a99df 0x2492014c02902f9 0x12044aa4cf38172)) (q (w 0x33de12c826a99eb 0x33e625e85a90d05 0x140626984490a01 0x140267dc22d0d99) (w 0x11f43b845018942 0x57c1a3852499fb 0x6341ae8a0882bf 0x33fe1628b62831b))) (q (q (w 0x163a680ca2101e9 0x82c38b4d038606 0x266c0c489869a0b 0x191422c86649a0f) (w 0x36c06f86ce9a13 0x191c16586669a17 0x343e09e8bc49a1b 0x38401a80331309)) (q (w 0x3fe15880fe9a23 0xac60ca870d0e09 0x344e18483030e29 0x2d1268ac3eb18a9) (w 0xa5a68bc6b5094e 0x7741354d198306 0x152a68ecc8b1a37 0x12d44554d1f8bc2)))))) (q (q (q (q (q (w 0x286e2418a1a9a43 0x152a691c0e5130d 0x9aa692c207041e 0x95c1948933034a) (w 0x574285809a834b 0x2d9e09f8b668137 0x349e01a803f0371 0x7c0dd4d2986c2)) (q (w 0x34b634d896a9a57 0x342c367835d085d 0x34c622c87709a5f 0x34ce3a483770696) (w 0x34d635882f91815 0x1d61a28075081d 0x29c269bc45d0bd9 0x13042158d39875e))) (q (q (w 0x233c26b837e9a77 0x1d543bb848a9a7b 0x2c9c3bd848a9a7f 0xe24217842b1a16) (w 0x35061f584110826 0x10ba5f3cbe70855 0x349e68586cf1a4e 0x199a374c47d0dd1)) (q (w 0x1dfc4924d438b0e 0xd1c6888c9f0316 0x104c6278b270712 0xfac21983ad0822) (w 0x30ca6a2c0e1109a 0x28b44c38305060e 0x31c2619c18d1956 0x351e05d80c1075a)))) (q (q (q (w 0x15414b83250371 0x30cc6a380370312 0xeb46a280c10176 0x38442683eb0866) (w 0x35261828a389867 0xdfa619cc330f85 0x1c3a6a5c495094a 0x122c6a08775075a)) (q (w 0x10442098389164e 0x342c615448b87d6 0x104427684b901ea 0xfc0db4d4187d6) (w 0x353606f8055085e 0x9746a7c733061d 0xa54362820f0d02 0x62c0c68cab145a))) (q (q (w 0x2ec06080e1109a 0x31cc6a7418d9a8a 0x56410080750e1a 0xa5c2f4825d0372) (w 0x6245f280551a9a 0x10cc6a2818d1a8e 0x636070884d07d6 0x3fc0524cab9866)) (q (w 0x1bcc3678a4f04be 0xe241a38d1106ee 0x10442098c4f164e 0x21341f58433075a) (w 0xb0c0ec40a581c2 0x64438a81db12e6 0x1a4410b85a71406 0x97418c86a9067a))))) (q (q (q (q (w 0x17b43e9815304aa 0x12d423184bf0f92 0xd7403a83770d9a 0x10cc1d6850b1a5e) (w 0x38442684b307d6 0x1ad42538c4880eb 0xc6460440ff82a6 0x3fc3e488f7042f)) (q (w 0x21a47bc4b3084a 0x333c6a14c098c52 0x1f4a5e9c4bf17a6 0x17a414b8bd31812) (w 0x31c45f2803f0bca 0x12cc1f58433075a 0x1d43e688f70fa2 0x213405280c10176))) (q (q (w 0x1df4317840501c2 0x1d43e688f70fa2 0x29406080bb05d6 0x32ac3e080e1109a) (w 0x1d6202862f1866 0x1f4633c86410d05 0x20b447bc6b1173d 0x191c3334b9f906a)) (q (w 0x30ce2a185ec9813 0x3dc1d68059125d 0x2c9c1c480e1085e 0x1d41f584110826) (w 0x315c6a64cab97e6 0x1c063808d270d9e 0x31c2693c5450bd9 0xc1c66582970312)))) (q (q (q (w 0x116426287e91a8b 0x1e1c5f9842f075a 0x30405d80e10e02 0xfac13480751956) (w 0x353e18386849a8f 0x2ec3808c2b1a8d 0x9a403a8cab0182 0xfac070842f075a)) (q (w 0xdcc6994d4797e6 0xeb46a24d33898a 0x1fa469983eb085e 0x1e1c5f9842f075a) (w 0x30405d80e10e02 0xfac13480751956 0x78c0ef81ba9a67 0x34a26a2c64705aa))) (q (q (w 0x1bf41ae8d4d18ae 0x1d4c392872b026a 0xe0c1a546fd8e02 0x34cc3f4813d09f2) (w 0x30405d87010e92 0x103c13480751956 0x20ca395c3eb1a8e 0x3532699c82501fe)) (q (w 0x32024decbe5137a 0x62c14b82950d02 0x34cc30f89bd18e2 0xddc2428c8185d6) (w 0x12cc21284050c5e 0x10bc1d68459098a 0xfac13487010f0e 0x34ce06080bb016e)))))))))) (q (q (w 0xe2c26289771901 0x1014317834b06e6 0x10bc1d684b3084a 0x9a438087870e92) (w 0x2dc69983eb081e 0x6e23c3c0c10176 0x2aa262bc1b718ae 0x51418c861b0d3a)) (w 0x2aa617588351066 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(4,69825297129494),(12,68725181653069),(16,633901773785923822537653264552),(18,68917073743762315646640276),(20,810742502202318997),(27,2751725575),(34,53198897996225465208152199),(37,9076798002144061571207),(49,468430992672219143),(58,54710091988563472859979861),(67,1148553159809441980),(70,9187550532977523703905),(73,7674638251220450508936),(74,936844940499099788),(76,923334691372802184),(77,3837386693622100205606),(79,572024229395554336),(80,155037179535383),(81,4021840617514677665836),(82,55531176370196),(84,633900564823228747904940826758),(86,116562259910788),(88,3837107435808439205893),(90,14429888659),(99,102266461061265),(127,76473708689117831549845697),(132,436895898602676292),(136,1837529677708247086),(146,5192923330552646993319381700231356),(154,213856219611140),(175,3837377684775725506565),(176,454896551270432813),(195,31131979875570177766735876),(198,36573843421021260946604073),(210,292768064666509353),(213,68725651152941),(215,108312969494662),(225,73751411787513494880026761),(231,3837386693622905561120),(232,220455974060076),(234,73752887558569537844977832),(246,77380587606836832189685934),(251,77380587633871626241040558),(257,1148555359436914878),(260,3355828239),(262,9445602263833815359648),(267,1148557008704356545),(269,29139205685253),(275,1004420927289540672),(278,544992186538844167),(279,292766964148076561),(283,468429889805295621),(291,106115355779217),(307,1004420928631717972),(313,1148553160883421371),(315,9076770979996205498463),(318,846777897163456660),(323,633901773084789919550507647136),(325,9445881522749001441487),(326,9003002018100078477460),(343,1148557009576755388),(344,30829748429675369062522886),(351,9076897086833086128283),(352,292766963879641105),(353,1126004373065261234),(364,9445881522748866920621),(365,103908211408928),(366,106115557138606),(367,12953559214),(371,16980091054),(379,1153060607593193645),(393,140200686117036),(395,69825297276990),(420,225202523840102409),(433,1148557007965880501),(435,74357129229057803783684231),(443,224306412503116),(445,1153060607526371541),(450,53332622811168),(455,69825297129531),(475,141295700901952),(486,127008023109777),(497,9445854497302006735029),(499,74357940935341591244529842),(506,14351972260597132320786),(511,8523395679932774531204),(516,77380587498732848476881044),(517,572025876515348512),(523,604181540181999570305777287332),(525,990910679573102740),(529,9261364524272049627284),(537,5839142982),(538,69825297104947),(539,53332421550148),(541,604186074354943536038968729682),(543,999917878962077846),(546,1067452076055625780),(559,572024229395554366),(562,74960485212607560323203220),(569,201764276387884),(581,37480242610805455710224388),(582,12839492372788973043793),(631,74357498236005667501834374),(632,1121517267924459668),(640,1013428127954239648),(646,222108194734179),(651,990910129817288885),(659,9408979023550479794357),(661,633901773859715317825550090421),(665,1062977070777794724),(668,2576113625202888476894500503994372),(680,140204444541154),(681,990895282853150867),(682,454910295635566633),(685,1071984270166769830),(686,9002857885867424759941),(687,9408979025203169960124),(711,69826370846779),(720,73752924623204367514050724),(721,743153319124181060),(726,1153061707843354814),(737,77380624464302782478155950),(793,990912327162527892),(798,1153058409375531192),(799,66498004196050638557839424),(806,14905536733288342437946),(813,7674638263316085088398),(815,9002857885867424514099),(827,1153060608667254972),(829,46733271146546),(840,1153061708313116862),(841,1153058409375523029),(849,9408965514403885097150),(861,75263934305763913476087968),(864,13355376722),(865,47834460635158),(866,216055242866692),(867,1153060605781205159),(868,9445881522749001547966),(869,213858904293420),(870,222652312633348),(871,224851335888900),(872,81919790981188),(874,3252489),(875,3350793),(876,139104127295679),(877,9334899274795613192337),(878,33539064479766),(879,3285261),(880,932341890627543180),(881,4161232934),(882,20771662115917615945649282286008549382),(883,3350799),(884,68725584339004),(885,1819489987478298665),(886,563003285440167968),(887,571992890025566240),(889,3350811),(890,3318049),(891,3350817),(893,3252517),(894,431495323248151562295766764237383681589252),(895,30224768984008543076139012),(896,8295763049648060155649919121768452),(897,3186983),(899,3252519),(901,3350823),(902,216057927548972),(903,213861052039244),(904,633900564823282801547037819092),(905,4649011904371877331020),(906,222105241501740),(907,224854020571180),(910,140204712566957),(911,3285297),(913,140202699604172),(915,4685761259737088163884),(917,475423685177574589033184141353),(919,3350845),(920,3187007),(925,3350847),(926,1148557009912430780),(928,3219781),(929,3252549),(930,468400752277372945),(931,3318085),(934,3252551),(935,3285319),(936,3318087),(938,220458121805900),(939,222657145061452),(940,217709342736460),(941,14647120165776485146642),(942,14757823148216879308818),(943,15052948535398095282194),(944,9076820523440733208726),(945,68723839295520),(946,9408947493957323702462),(947,4575211414528975290444),(948,3318097),(949,73752887684684622807072900),(950,224307217989731),(951,15053110685878018850874),(952,50583642480708),(953,9335151509363248971948),(956,3318109),(958,563007134804648013),(959,5838782483),(961,3318111),(962,77078356084364336810074272),(963,2152268296198538947068402229940559770795819029),(964,3252585),(965,3984965149811403989012),(966,3984965149812410720297),(968,3837377668281373466665),(970,1148553159809441964),(973,125352446599209),(976,18135842856281025699545094),(979,77380587633871627382128813),(980,9445881513402213130416),(981,9445881513402145570985),(982,9003002017000365129797),(983,1153060609606459485),(1000,626471413061253009550160543838),(1005,563017030140862524),(1040,9076811516241478590614),(1041,7674624745369370738828),(1057,1139548160517644476),(1058,46732801212438),(1059,101167217877125),(1060,846777897163497605),(1061,69827377741886),(1062,51682885672982),(1063,563009333223923780),(1064,5704745013),(1065,468430990793293846),(1066,923346238124015764),(1067,1148553160883183793),(1068,1071984270166614182),(1069,5838733332),(1070,1153061708313116883),(1071,563017029805285453),(1072,8254898198),(1073,468430990793490473),(1074,51682885484566),(1075,117107988676740),(1076,563000534983155732),(1077,77380587570808037050065044),(1078,4161183766),(1079,9445881522748330311893),(1080,50583374045204),(1081,9408839395470833500310),(1082,134702322122872),(1083,1157564209166024768),(1084,626472924513729498758143180984),(1085,12953575596),(1086,495453140528439366),(1087,9408979022452780179644),(1088,1116981226327769152),(1089,109413085282471),(1090,16712130686),(1091,9408695258289840373902),(1092,192970331111500),(1093,9408979022453115945148),(1094,1148557007965921461),(1095,9445854497302006997205),(1096,140200551858348),(1097,9335174032859279843512),(1098,572017632124526614),(1099,9445881522748867313852),(1100,69827176415297),(1101,8412724170455587283040),(1102,106115355779241),(1103,3557064724),(1104,1153060608197492924),(1105,1153060608666992819),(1106,139104663568468),(1107,414377898519330836),(1108,139104663273524),(1109,3320765255823988736044),(1110,140203773083820),(1111,16712114228),(1112,1098981675520925843),(1113,117110136283270),(1114,9445881513402212679855),(1115,9335178524913699397813),(1116,9445872513898734166197),(1117,9003024538847128756372),(1118,3136320334185749331972),(1119,1153060609606779061),(1120,139105066664108),(1121,105007722922016),(1122,1139529467276443796),(1123,121510666346702),(1124,14832804046),(1125,105015844151461),(1126,1153060607593390268),(1127,140754468577468),(1128,1153027620231151761),(1129,1153061709319676085),(1130,9445854497302006636713),(1131,1153060607592603709),(1132,47834460618772),(1133,69825498669118),(1134,1139534415481462938),(1135,77380587521269540660576461),(1136,16980353230),(1137,382843355748802580),(1138,1153060609606820021),(1139,9445602264933326987424),(1140,9445872504002324045993),(1141,127007486173270),(1142,77380550686333686760472748),(1143,14967038078),(1144,454896551270359060),(1145,5839044646),(1146,4026966036),(1147,139103590686901),(1148,4649007398023202455628),(1149,69827377725500),(1150,69823350833184),(1151,69823350849574),(1152,130300517253180),(1153,572025878327337013),(1154,74357940935341590908985522),(1155,486445941139071012),(1156,45633759518740),(1157,12818202662),(1158,572010484829143110),(1159,1139547610493419735),(1160,201766424133708),(1161,4095636601008770613294),(1162,9002984003701568995476),(1163,56631627472937),(1164,1148554810553598168),(1165,1837515932202229766),(1166,1153052362061488304),(1167,4685936918815998222377),(1168,9445881522749001547998),(1169,12953575613),(1170,3320765255821304053764),(1171,2140029502323630850052),(1172,139100905971886),(1173,53332152950804),(1174,4026966052),(1175,3689754181594427990020),(1176,16980336855),(1177,4161183782),(1178,3837386693623106936873),(1179,130300517498972),(1180,1148554809748152533),(1181,436896998315532341),(1182,137997232881726),(1183,3837377660034230853670),(1184,69823350874150),(1185,3557081110),(1186,9445602263833211363488),(1187,1121523864994226360),(1188,8523227183),(1189,563000536660975669),(1190,9445881521099734106327),(1191,53332622934081),(1192,12818227238),(1193,9003056068993060806852),(1194,50583239802933),(1195,77380034150470326601253037),(1196,6308945990),(1197,69825498636358),(1198,1153052362061512877),(1199,8523404687681584226503),(1200,4058752127208035762198),(1201,9335097462319832473764),(1202,77380550686333686760734924),(1203,1139547611433050296),(1204,1153058408234655928),(1205,9445881522749001416894),(1206,9445881489759491498144),(1207,7674638264415596716168),(1208,140750441873584),(1209,140204578291884),(1210,9187541525778134745284),(1211,69827377856604),(1212,563017029805252677),(1213,999903583431557270),(1214,68725181521973),(1215,9371810749850529210421),(1216,22542136033297),(1217,1153027620231151800),(1218,47833453740054),(1219,218254266122244),(1220,1040433780048076967),(1221,9445854497301537136824),(1222,105011884277870),(1223,990895284665188492),(1224,5704687652),(1225,130306356584580),(1226,137997098778716),(1227,50583374045237),(1228,67623992074260),(1229,217707194990636),(1230,9187586568371679535288),(1231,495453140528119846),(1232,563009333223923732),(1233,68726725247027),(1234,1153060608197230779),(1235,12685058222),(1236,1121530463137833144),(1237,68725651431484),(1238,563000536661000252),(1239,141303955308668),(1240,1126021967399051474),(1241,140202498285778),(1242,9335151507164830122148),(1243,382843355278901268),(1244,46732801359908),(1245,9335174028461703037104),(1246,4949373463455132928656475072831495),(1247,8560320698775009263749),(1248,1139547611433074872),(1249,563003285574426677),(1250,633901773084911518939671339176),(1251,5839167558),(1252,1148553160883396798),(1253,74357239914028594649227462),(1254,122602056810528),(1255,69827377741889),(1256,9076811514592278274246),(1257,9664012297),(1258,9445881521099733999806),(1259,9445602261634590810272),(1260,53332488609824),(1261,38387490413869084560539692),(1262,1121523865665339576),(1263,9445872513900344090685),(1264,1153027620096901280),(1265,9445746394417134698656),(1266,9445746394417134690464),(1267,9445746394416664912032),(1268,9187586561774408368312),(1269,1121523316177961144),(1270,9261364506677715837076),(1271,990895284665188500),(1272,126451958226985),(1273,1153060609606852796),(1274,9076843046387410083975),(1275,9445881518900173889726),(1276,1022420481855627428),(1277,1153061709118496990),(1278,1022418282630906004),(1279,1040457422433755271),(1280,9445804950009054617776),(1281,495453140528439334),(1282,9408852906269715611783),(1283,1157561458776588408),(1284,544992186539229222),(1285,1148557008100319413),(1286,9445746381770670342316),(1287,1139534415213011092),(1288,139101174472878),(1289,9076870068535266418886),(1290,69827377872958),(1291,9445881518899099844780),(1292,9445881518899099295766),(1293,563003284902903825),(1294,9261364533069014925476),(1295,9445881518899099713708),(1296,26642407428),(1297,495453140528414761),(1298,563003286044188704),(1299,1108012515215138985),(1300,12147925126),(1301,4575283472122610548780),(1302,60480052568105),(1303,140199880671404),(1304,4575283472122811891761),(1305,3837206520499141869576),(1306,9445872513896452366510),(1307,139104932700341),(1308,3800308526551796858884),(1309,34088216174613),(1310,77380661429843023692267622),(1311,490942942623146004),(1312,1148554809681100897),(1313,224855832395784),(1314,77380587534764394476380328),(1315,12953534641),(1316,9445881518899099721900),(1317,9076798001593969074199),(1318,4160929811),(1319,507923),(1320,572010485097603104),(1321,1153061709319692478),(1322,9445881522747390746814),(1323,1153060605445120093),(1324,1148540514956067020),(1325,47833453936662),(1326,9445872510600199241915),(1327,174276485693484),(1328,4575067281746565644332),(1329,140204712845505),(1330,9445881518899099836597),(1331,1824027674583752780),(1332,105563921317904),(1333,1783495277937418316),(1334,609136625549340423124380074134),(1335,9003002018649834406069),(1336,69827377872990),(1337,9408974512256620175567),(1338,8117540287063797440645),(1339,14967038156),(1340,1153027619828441248),(1341,1153061709319676109),(1342,27490542338055),(1343,1148524020469465248),(1344,1153061709118619823),(1345,218256413868036),(1346,2361457992901419450412),(1347,6493974569610130817159),(1348,549493036112388155),(1349,562985690770808864),(1350,4648867771589467684908),(1351,4648867771589669011500),(1352,66498890031626629103747220),(1353,68916889244808477129744544),(1354,4021863141561068068946),(1355,549493036985049138),(1356,12483698857),(1357,67076786634811),(1358,68725651243067),(1359,9408965508355497582782),(1360,14429642884),(1361,130307430326404),(1362,69827176046639),(1363,46731995906053),(1364,68916962941696832340721764),(1365,3837386691975785865248),(1366,486445941273698340),(1367,4021840609817492029444),(1368,269901155104287026273338302525),(1369,4021863141561068118101),(1370,3288719382),(1371,140200686092464),(1372,68726255427661),(1373,56629211316271),(1374,56628204453895),(1375,31131979902594524645572612),(1376,807170154911494033511581073447),(1377,4575283473772683313201),(1378,167679415926828),(1379,2361444477154332344336),(1380,1148538315999994054),(1381,55531511914501),(1382,563017030878896181),(1383,30528771529027799841030148),(1384,131407076188294),(1385,9187451443338951557268),(1386,1148557008100319422),(1387,3099287203109908037636),(1388,1148557009711120606),(1389,9335178535360133865692),(1390,9335065929974743072916),(1391,1153060609606852828),(1392,140203236270257),(1393,1139547609419669688),(1394,1067410293070250052),(1395,9335174023513095176360),(1396,140204444524728),(1397,68725651284027),(1398,140200686092433),(1399,1153060607593250989),(1400,9408979023550479843517),(1401,7010550965915685666961),(1402,9335174032858675683512),(1403,77380661164111953577476256),(1404,200664764760108),(1405,1135029716073300092),(1406,9445881511203122577584),(1407,486445941273698372),(1408,563003285440184340),(1409,604184865318294815096062640276),(1410,3689691126247949647876),(1411,307037240588845604124800106500),(1412,7674638263316085088392),(1413,37480722140567033904218156),(1414,9003056068993060610221),(1415,9445854496202495418552),(1416,1153058410180960440),(1417,9003074085041173471396),(1418,140204712829121),(1419,1121526065091354820),(1420,1121527164602982497),(1421,1153061707239137464),(1422,1148557009912316094),(1423,9408965514402811355326),(1424,9445872506202488479932),(1425,563003285842878496),(1426,563000535318634528),(1427,52232909922324),(1428,9445872482560035332256),(1429,9224493560170953719986),(1430,9003002018649834406021),(1431,9187469459386929922181),(1432,56628204609558),(1433,544758000333941088814342766726),(1434,53330676203540),(1435,9187491980684071469264),(1436,1153061707239112879),(1437,9408852909568585629841),(1438,53881573187643),(1439,67076786634805),(1440,1153061707440578750),(1441,8523368657784919343254),(1442,1153060608667254977),(1443,1031430429688012948),(1444,9445872510600803426485),(1445,140754602811582),(1446,1148557008569901229),(1447,9335065929974743187604),(1448,140204713099439),(1449,69823350931504),(1450,1148557009912340655),(1451,1139548161390158005),(1452,1121518367436087446),(1453,47834460495904),(1454,990895282047778849),(1455,9187347846801680384148),(1456,9445854496202495418584),(1457,69823350931488),(1458,9408960992110882447510),(1459,436884902143926289),(1460,1153058410180960472),(1461,1121518367436087431),(1462,9076838537839242788999),(1463,1121530463204942039),(1464,9445746396616225038496),(1465,1153045214564942040),(1466,140204444541112),(1467,42540427933790804631133878226473394357),(1468,1139547611500126389),(1469,139104127328388),(1470,5838979125),(1471,5838733320),(1472,77380071066462727657980064),(1473,8191286718314249896071),(1474,1130525566757953671),(1475,8449437547608159887508),(1476,22542136016913),(1477,9003002018649833898131),(1478,9445804952206936891567),(1479,9408852908469007302810),(1480,1153061706366836926),(1481,9445872495206566863053),(1482,69823350849558),(1483,9076798003793396162695),(1484,9224385468831423414426),(1485,75264709168100248393285801),(1486,563003285440045109),(1487,9372085499664435806304),(1488,140204712960181),(1489,140204712845487),(1490,9445795942808591663279),(1491,1117020816129425449),(1492,9445881511201579065520),(1493,609136020754362200886062203014),(1494,563003285440184388),(1495,9076798003793396162710),(1496,1044961020786090148),(1497,140204712960220),(1498,1648386740299874343),(1499,1139534415213011140),(1500,1148557009039925461),(1501,1148557009710989502),(1502,1139547611433066680),(1503,77682486997835764396212388),(1504,9335178535360133562461),(1505,9003056068993060544676),(1506,562985691710398496),(1507,51682885287958),(1508,140199880695953),(1509,9445872506202891190441),(1510,9408911461862038323398),(1511,71939646596776409890603142),(1512,1148545463832068262),(1513,172884214057982372452576508377031131103295),(1514,887308094182588581),(1515,1035953266741813289),(1516,1148541612991152304),(1517,139104060408001),(1518,1842018980395655174),(1519,563003285440069692),(1520,6308945982),(1521,563000534513369133),(1522,47834259144711),(1523,98531217857769513719308294),(1524,572010484829167638),(1525,1067410293070250020),(1526,626473226745202394264494555204),(1527,9445881522748867059900),(1528,8449563661043385147557),(1529,6308946005),(1530,140204712976574),(1531,1153061705090981983),(1532,9408961009155393257656),(1533,9408961009155392864425),(1534,9261373532570748764310),(1535,631423777755100336306609701014),(1536,9187586568370605457577),(1537,572025879535558743),(1538,69825498636373),(1539,563003285574426644),(1540,68726724984891),(1541,9445872513900345041084),(1542,9445872513900344942653),(1543,9261364524271848161428),(1544,71939646596761015184359593),(1545,9445746396616225054880),(1546,4685909891720273322016),(1547,114905475432480),(1548,53330676514864),(1549,4612122914324513988628),(1550,116561924366501),(1551,9445872504003465158832),(1552,1153060609606852801),(1553,16980222145),(1554,9445881518899099844731),(1555,1148524020201070752),(1556,55528894308372),(1557,1837521980522930254),(1558,1153060608130326709),(1559,126455112474729),(1560,56631627259945),(1561,4501505510174120886311),(1562,454892702778163205),(1563,9408979023553500029150),(1564,9445795942808658747537),(1565,140754468692149),(1566,1139547611432681641),(1567,633901773675279411084690686116),(1568,2990417),(1569,1153060606586691772),(1570,121510263562405),(1571,5839044627),(1572,633900261816965561004399952032),(1573,4094124070),(1574,468430989384081446),(1575,5838635016),(1576,51682885648403),(1577,9371702663459204046949),(1578,563017029335531597),(1579,722988418703555085364703068164),(1580,14315123789751604518916),(1581,6308945958),(1582,77078245480481981489201327),(1583,1148557009912447198),(1584,9408852905719624155286),(1585,1153045214564819104),(1586,9445881521099733999809),(1587,3984965149813551570985),(1588,563017029805154349),(1589,35738154803217),(1590,69826371084375),(1591,69826370846742),(1592,3763487110841554223108),(1593,38386900045993434027507756),(1594,46733271195701),(1595,1022438075987951764),(1596,30829305680793252013326340),(1597,1475820599486753849348),(1598,136905774579814),(1599,1819489987612450848),(1601,495453140527923222),(1602,69825901010991),(1603,454892702778335252),(1604,3542193746401240399948),(1605,247606143699950350403966746630),(1606,38388006877664403509452853),(1607,1783478785128718412),(1608,1648378493358686257),(1609,1121527164602957921),(1610,572025878663061566),(1611,117661570228361),(1612,12818505781),(1613,9076870067985376362662),(1614,9076870068535266394247),(1615,3763541157889266212870),(1616,1112492474403037317),(1617,56629010014249),(1618,468430989316923400),(1619,46732801130504),(1620,75264118773202451481403598),(1621,448185073570311961972239048724),(1622,463926290513526825),(1623,572018181947047958),(1624,68723436593172),(1625,9445881521099197178046),(1626,1071984270166507591),(1627,69825498636326),(1628,4095636594410358423596),(1629,116561924366485),(1630,604186074354943536044875022504),(1631,549493036447842323),(1632,69825498636353),(1633,53330676531248),(1634,69825297104934),(1635,5839044670),(1636,9335065929974877429893),(1637,4685941425714160476201),(1638,1112492474403037348),(1639,468429893160902701),(1640,562985691710398512),(1641,1842007985816510510),(1642,1139547610493419704),(1643,31131795439656287464644612),(1644,4685941425713019625513),(1645,68726725238869),(1646,56629009915926),(1647,90713736257586),(1648,69827377856572),(1649,69826371108929),(1650,454896551270432809),(1651,68723839246372),(1652,50583374045252),(1653,116004651442196),(1654,126457663250575),(1655,31131979916107522685370389),(1656,261234070107906052),(1657,27203708975707365268570116),(1658,563003285440184373),(1659,32989308690468),(1660,572024229798355023),(1661,122408203811973330150506500),(1662,68725584339012),(1663,103912372183072),(1664,218255205761028),(1665,69826370871355),(1666,1842033274382549031),(1667,17531121683047830522052612),(1668,68726725271643),(1669,224855966539780),(1670,68726724976693),(1671,563003284097843253),(1672,5838544903),(1673,1819524072808636460),(1674,563017029469773901),(1675,139104060448961),(1676,11207688214),(1677,270245118056210477),(1678,247606143699950353152745816070),(1679,554003234286264358),(1680,240189082819664412155060797484),(1681,1787976882365546500),(1682,468430992672546863),(1683,4501469469831491633191),(1684,98531291680769657035685929),(1685,3837233542096905895941),(1686,9408979023552627589310),(1687,15089900570890291265540),(1688,52232909922372),(1690,1139548161054613685),(1691,441403896880578610),(1692,572025878461669447),(1693,572025877991931983),(1694,9445872500155040350396),(1695,4575224926977527496780),(1696,3579096240098713436164),(1697,563017030409093165),(1698,6409550956942055363217149642743816),(1700,31132238143499656709062660),(1701,15101305038),(1703,69827176546369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754766,get4 s2754766 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754766 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9742a5820f061d 0x62c14b82950bd2 0x26f43628c710e66 0x10bc1758aa90c3e) (w 0x3cc6a249bd863e 0x26f427c86650cda 0xd2c37e83830716 0x1c043a4842f016e)) (q (w 0x30ac207831f04d2 0x1c0439587870976 0x2ec070842f075a 0x2fcc2598cab0182) (w 0x1d603a826907d6 0x3dc1d68013125d 0x4c07d40f3885e 0x10446a084ed0dfb))) (q (q (w 0x3ca395c3eb0826 0x3ca3a4cb2701c2 0x104c1c4884d164e 0x384079c3eb0822) (w 0x26f62a382968f0f 0x1d43e14aa998de 0xd2c276840e80eb 0x1d0c4c3803501f2)) (q (w 0xc3a3a1c3eb191e 0x1ccc39682d50396 0x2f94640c6c50d9a 0x19b42f2864710c2) (w 0x198c1384cab9a2a 0xb5a331cc6702ba 0x198c3eb4a5f94be 0x1ad4179833c8cc7)))) (q (q (q (w 0xfac331841098cf 0x122e03a8bf30916 0x104420983890e91 0x122e5f9848b07d6) (w 0x21e04382ef142d 0x1014331c1471891 0x190c68a83768e93 0x1f5a699c4bf0982)) (q (w 0x122e24580c300ea 0x122c0608059189d 0x4261a281088917 0x15407c813d0319) (w 0x323c1bb89871a16 0x2ec06084b50972 0xfac0848bf30e56 0x63609e84f88213))) (q (q (w 0xbcc34e82a50675 0x1ec2647c319028a 0x13e4162813b15da 0x1f5464787e50cda) (w 0x103c1c1838b031a 0x42438083771856 0x1f9c39580c10176 0x12d425d84b907d6)) (q (w 0x122c03a862f17e6 0x10442768b5a80eb 0x122c5f980750186 0x4263e1807587d6) (w 0x1b22245c2d11a85 0x1c0631485c1063a 0x2482576c6a51891 0x323e31485b309b2))))) (q (q (q (q (w 0x30226a0c20f1405 0x4c6954c098592 0x22fe34c88be9a57 0x19dc20485830b45) (w 0x2c26a1c6b10b47 0x6c0dd40b1801e 0x1a6c47241bb801e 0x2e7c17c8d4291cb)) (q (w 0xb341384b9f905a 0x55c29c4d4382ae 0x13a29cc15d04ae 0x143c5e6404f80f2) (w 0x14326a2c56f0b66 0x129c3ff450d8eae 0x353625387ee9a8f 0x2c1267bc2cb19ed))) (q (q (w 0x354620884130712 0x1dbe22e82ad0edd 0x316062815b113d 0xace14882b30bd9) (w 0x1f926a9c9a30521 0x35563f387df1766 0x27ca610cc210fbd 0x1acc3f74d5785da)) (q (w 0x16cc6594d598d62 0x19b41c5858c9ab7 0x143c2d98c9a9abb 0x62c2a74c9b8c52) (w 0x1a64358882c8a9f 0x3586300852e9abf 0x29326b1c56f0a5d 0x746384a4d81c6)))) (q (q (q (w 0x62c64d88389acb 0x62c1b04d678306 0x17a448586909ad3 0x62c2a7854d0b4e) (w 0x242e2878d628a9f 0x1f82159c25d0565 0x85e3ea87e7042e 0x29e254dc6471535)) (q (w 0xc1438a4a798d7a 0x31fc19682d11ac7 0x333c16a4d6b8dd6 0x35be175833a9adb) (w 0x1f826b8c5e50ccd 0x68c03a4d738b66 0xd14697837680eb 0x2b2c208840f0176))) (q (q (w 0x5145344d7587d6 0x59c515852294d3 0xc3c6b681cb0cd2 0x1cbc2f285e904ba) (w 0x2f9414b86fb0e76 0x327c01f875906ee 0x103c6ba8433068a 0x12d4070872b0182)) (q (w 0x9a403a83eb0972 0xa64354896c82cf 0x25b6415873b828e 0x28e438a82891a81) (w 0x1c946b6866b0b0e 0x17b409a86cd04ba 0xa26070850b06ba 0x4dc17f86a711cd)))))) (q (q (q (q (q (w 0x344401f80f9052e 0xa644b6828918e2 0x10cc56580e104d2 0x1fa41f584110176) (w 0x53414c8a7891cf 0x118c473882d0ff2 0x10cc1a283ad0e26 0x4241f58167081e)) (q (w 0x9746b6866882cf 0x1cbc5f285e50bd2 0x1b0c1bb8d75193e 0x38406187e50efa) (w 0x12d425c83eb0e56 0xa246b9472f82ce 0xc6435484630d22 0xeb43f287dd0e26))) (q (q (w 0x10cc06180bb068a 0xfac5658411081e 0xa2639781670966 0x1f9a397c9550fa9) (w 0x1cbc14488e792aa 0x2f920b3c3eb02ce 0xba4189428984ae 0x2bda4b6c33f0682)) (q (w 0x25b411c824305ba 0x15ec30f8b0285bb 0x51416e496d82e6 0xb7608482990d4e) (w 0x301c1a180b712d9 0xb744208835175a 0x42414c816707d6 0x2dc5a3882485bb)))) (q (q (q (w 0x20d239dc1090e76 0x1cec4b6c0b7168e 0x104416e810902ce 0x16ec16f42dd87d6) (w 0x1a9c1278691156e 0x424259873b8632 0xb7616e83eb11ce 0x28ae2bd816f1785)) (q (w 0x2bde2bd816f1761 0x1fdc3a1838b1955 0xfac219840f01c2 0xa14162866a8e87) (w 0x17ec30485831432 0x15ec35285350a66 0x1d0c3f7861f02e6 0x2ec070840f0686))) (q (q (w 0x1fdc25980b70182 0x1d43e082690ff2 0xb743f883eb0e5e 0x59e1f5841102ce) (w 0x2f9430d82ed0cbd 0x10bc6ba8d65042e 0x2dc1f580e1081e 0x35d410b42dd8176)) (q (w 0x30c08482dd0532 0xfac25c84b50822 0x2c6a16ec4b302ce 0x3fc3ee465f8d3a) (w 0xa6432f466b880a 0x18bc212866b0cbf 0x21c406181090966 0xcda16ec16705ba))))) (q (q (q (q (w 0x514397c87b113a 0x9f4140816d04c2 0x1d0e3958299016e 0x1d0c416840501fd) (w 0xb74473861b05da 0x12cc31783eb084a 0x308216ec10902ce 0x42425980c30cbe)) (q (w 0xfac208869d0c9e 0x10420b3c16705ba 0xb740b388e712da 0x59e3f483eb0212) (w 0x2ce216eca81143d 0x1a76494865f863a 0x181413088ad0d29 0x261c0728ab48e87))) (q (q (w 0x22b61828a4d065a 0x25b65758b250e29 0x160c2f28cdf0a65 0x22b44b64a198cd2) (w 0x25b6167866c915b 0x3454336832310c1 0x1b3c01a842e90c3 0x4f405d8d0b01f2)) (q (w 0x12d425c837707d6 0x2c0e1f5840f003a 0xfac207838b10c1 0x2c6e2f2826a90c3) (w 0x103c58183830319 0x59c0c6c87107d6 0x1b946a48c709607 0x10bc6348aeb1a22)))) (q (q (q (w 0x1c5c3b646e587d6 0x17b418285150a8a 0x27604e8a4d0efe 0x21843c087831159) (w 0xdc400e80e1098a 0x13161f5840f06e6 0xfac430c3ad0865 0xfc51c8c70915b)) (q (w 0x1b9407c8323052e 0x31a4070842f013a 0x1c4c2318d090dd2 0x103c00e8b03115a) (w 0x59c575887107d6 0x21c45818167098a 0x774194409d900e 0x652231c26b1916))) (q (q (w 0xb3438a44c58a8a 0x30c3ee46e5858e 0x147c58d8668915b 0x21f45da8a089473) (w 0x193c47287fe9607 0x20240b3818d013a 0x15ec2c8853291cb 0x2d1e18e86909673)) (q (w 0x12cc31784250e91 0x1d2645684a70d36 0x1d225d6c0c30fbd 0x239420888e7031a) (w 0x27604e83eb02ce 0x59e314831d18b9 0x30407c8d11160d 0x120422c80e1031b))))))) (q (q (q (q (q (q (w 0x27425c847f09da 0x1a6434e83628e93 0x1d263a4872a8d3b 0x1c4a472c14715d9) (w 0x121422c83eb10c2 0x10944724861813a 0x20ac23b84b30c5e 0x218604e840510c2)) (q (w 0x193c04e8477117d 0xcaa3a4c74910c2 0x101447248618592 0x1c4a45fc62f084a) (w 0x27422c8481090a 0x1caa389c9c7075a 0x1164276847f031a 0x6364e383ad01c2))) (q (q (w 0x1c4c0c681470fb9 0x6343ee8aed013a 0x18bc21284050e26 0x1d2404e84770966) (w 0x239603d808e8e93 0x22fa029c05301f1 0x1caa45fc4770966 0x1e1a473c7490186)) (q (w 0x239c45680a5814a 0x7623a4c74904d2 0x46c03487878206 0x1d22473c2e70242) (w 0x5a23a4c09d117e 0x13142f648bf8df2 0x30c5cf87e6898b 0x63405280b7081a)))) (q (q (q (w 0x1c4c420809d08ee 0x181469a409d8e92 0x27604e8bf2831b 0x1c8a389c3c30d15) (w 0x16ec2ed474989be 0xe5417289291532 0x193c2cb86710ce6 0x13643314aed8c36)) (q (w 0x18bc20286a5084a 0x230e11188c28cc7 0x5825cfc01f1aa1 0xb3437f4161859a) (w 0x81c0ca46ff803e 0x2ed6602809c9763 0x161c28a8a8905a9 0x103c4bb88fb0696))) (q (q (w 0x4040054a898c86 0xbac424811b1787 0x261c0178a8908ee 0x1c3c3ac872d0e7e) (w 0x130425f83eb0eae 0x30405d80b71a2a 0x2740848643028a 0x2f4c5c387f08e1f)) (q (w 0xfc12a85e9052e 0x2ec06086cf17ca 0x34cc38780e10866 0x130408483eb016e) (w 0x1c3e04e86431a2a 0x292396c1030e5d 0x1cb408d470f8e1e 0x1c3e38787d68e5f))))) (q (q (q (q (w 0x1c3c3eb82990fd1 0x934039470f8212 0x1cbc08b83370742 0x5b40b8872d10f6) (w 0xbac0a283a184fa 0x634140472d816e 0x1fbc3fb861b05f2 0x2ca20c6c0b70e5a)) (q (w 0x634052472d8d6a 0x6360848bb50e1e 0x19ae3ea866b0fc9 0x2ed43178425031a) (w 0x25a0c6c70f0966 0x5b40e0807307b6 0x19fc18684c480e7 0x1ca0e0c293052a))) (q (q (w 0x70412a82850386 0x1c141c0837f0102 0xbc36786c506ee 0xbfc09940738016) (w 0x76412a80830526 0x1b4075828506fe 0x1cc003817100de 0x46c08181050202)) (q (w 0xbe46a681470242 0x2dc05d80c10c36 0x271c05287ef0fee 0xfac212829901c2) (w 0x130425f84b300ea 0x1c3c0c6866b013a 0x42431784250966 0x2832037cbf3176a)))) (q (q (q (w 0x1ce17882e1113a 0x2060ca870b0221 0xa5c2a3820b007e 0x13041f5842f18de) (w 0x20e03a809d060e 0xebc2a3820b0101 0x1d41838689198a 0x21341f5842b007a)) (q (w 0x3043674081813a 0x77419740eb8176 0x4461c48d3e8213 0x16ba041c0e10105) (w 0x20c040418d841e 0x171c2ad406f80de 0x20e0f2826a8103 0x70e3428c910651))) (q (q (w 0x1ac4262c3d90a09 0x1c1655283288cd7 0x3582387c24f12e1 0x2b7c2bd85910c2e) (w 0x5a60f181688e5f 0x1d442f6854506c1 0xa5414987090cfe 0x271c26084290382)) (q (w 0xa2412b809d00ea 0x1be5f9806f07d6 0x300203aca470679 0x79c542409d88a2) (w 0x10a603681168383 0x302a3f2c47710e1 0x76c4554a898d5a 0x258e0b789629653)))))) (q (q (q (q (q (w 0xe825c3c13901f1 0x16dc2ac43a185d6 0x2f4e24a837e976b 0x141c2818c6307b2) (w 0x301e03788049803 0x136422986a51801 0x194469e4c0b828e 0x21d469a86b11892)) (q (w 0x21d60a3883d05f2 0x141262ec4d70cd5 0x16f42ed4c69872e 0x24a4337823b1917) (w 0x21d625388748cdf 0x2b7a655c4df06fd 0x15ec2984d098d62 0x167c0ec4d338b22))) (q (q (w 0x27762bf89dc9a6b 0x20245fdc62317f5 0x1adc2bf88d49a7b 0x15fc4ce4d3f980e) (w 0x350660287fe933b 0x10942028d3f0139 0x1ed204ecc070c2a 0x12cc08a850507ca)) (q (w 0x3d44e781370272 0x283208ac0e1016e 0x4543f4824f05d2 0x188c35b88071012) (w 0x18542ff8283199a 0x202208acc07013a 0x188c08a8d419a82 0x31c204ecc07013a)))) (q (q (q (w 0x97c2f64115807e 0xd6c25f83771a5e 0x3841f58433109a 0x14941a283470c86) (w 0x201c40488030a16 0x1894311809d02aa 0x2764008c071a7e 0x1ffc0708be91a79)) (q (w 0x27604e8c070c2a 0xd16228857f19a9 0x33566038b791879 0xd125cdc6251735) (w 0x301c212840519aa 0xbe44f6409d813a 0x27b630a80b716ae 0x185414185ff1339))) (q (q (w 0xac4c94b5782e6 0x2672015c5350a62 0x18545ab802b0bf6 0x264e20281730afa) (w 0x17ec2ff802b0505 0x18ec4c98450933b 0x2742be8173133a 0x301c30a8425080a)) (q (w 0x6060038180813b 0x2c7a04ec09d0fad 0x1f524c9c4b30632 0xa746034b1f85e6) (w 0x4dc42d409d813a 0x188c350863496af 0x27604e87d699ab 0x1cf250fca49143d))))) (q (q (q (q (w 0x2d441734a498b32 0x19be1ec866e9a5f 0x1b6619c86d90ce5 0x1fa412785f905da) (w 0x30f614e8615187a 0x34f60ec89891769 0xdfa697c6231a5d 0x21ea69fc4930946)) (q (w 0x3526339833b0b3e 0x2b326a6c2571729 0x30c47182710a3e 0x20c404e8643059e) (w 0x3596352806f107e 0x20f2382c3090e09 0x156a6b2c06f1aca 0x1adc6b24d6d8b4e))) (q (q (w 0x39407184629acb 0x95c16783071a9a 0x27428981a3140e 0x3594037883d00de) (w 0xeb408a44638d6e 0xfac217884d052a 0x359623187fe940f 0x35966b28b9d0139)) (q (w 0x20ac09e8b5b0139 0x1fd2231c4631aca 0x2d6e03788290d7a 0x2d6c35b86b90fdd) (w 0x11f44554b5b88c6 0x15f44f44d65890a 0x146628c841293d3 0xa546b9c207151d)))) (q (q (q (w 0x33d441e4d7596fa 0x2d6c037809d07d6 0x2be657c858c99eb 0x1fdc24089970139) (w 0x33d435c8b5b08c6 0x25ee18d897a88c7 0xdfa4cbcbe709e5 0x304c2668b5b87be)) (q (w 0x51c22985090a06 0x109404e894b08ee 0x118c0378829080a 0x2e7403787f5107a) (w 0x1bc41e809d0fea 0xdfc6a58b7097cf 0x53460084cd09ae 0x114e202842508a6))) (q (q (w 0x20a25b8c2c510a1 0x1bc04e84531386 0x2f9c037883d08c6 0xc34639884c88a7) (w 0x21445be82cb05a6 0xfac0708411090a 0x35324e1c09d0186 0x270c4bf4be781c2)) (q (w 0x25f404e497f813a 0x21441698d749387 0x2744e1825701c2 0x2df24bfc97f0cfa) (w 0x38442888450646 0x2744bf87f71387 0x3006082811892ff 0x25fc231829f0e1d)))))))) (q (q (q (q (q (q (q (w 0xbfc4c1445388a6 0x3844288293058a 0x4dc19d446384ae 0xa4c42d82c505fe) (w 0x25fe12b80e110a2 0x24961ae835b1249 0x249a639c5f30aa1 0xd646b64cf58326)) (q (w 0x35de34c883e9adb 0x104a6bcc6b30fe9 0x35461378d51003e 0xc6bdc47f125d) (w 0x35466a884130822 0x26e2000c0011af5 0x1bfe061826d0dfe 0x358a6bdc59903b1))) (q (q (w 0xb9c4454d638602 0x18046994d7d894e 0x7b26bfc6171a12 0x2e7c1384d818472) (w 0x78c52f48e391c6 0x114c3558c0694bf 0x289c1738124973f 0x360e5f3809c944f)) (q (w 0x25aa6c2c2e70ce9 0x12cc40486231932 0x114c04e8d8317e6 0x832229cb9f180e) (w 0x1cac5f94c07828a 0x1a3a6c1c0c30e57 0x188c42684b31932 0x2dc433a4d878c9e)))) (q (q (q (w 0x25561f5895508ee 0x1ffc0a680730419 0x30c5cf897e80e7 0x1fa204ec7e9013a) (w 0xd5204ec09d053e 0x56c29c420d800e 0x85610a81ec8a73 0x148a4bfc2f31511)) (q (w 0x21fa544c50b02ba 0xf1c4b54b9f85e6 0x824b5c64f0d1a 0x13f44e24d8993e6) (w 0x259c143c2ed050e 0x2e2609d8b889b17 0x4ec4c04d8d8186 0x109420287109303))) (q (q (w 0x363e0ae89908e23 0xa544c881a701ed 0x364606180e104ae 0xa6c57a4d938f86) (w 0x2ed257ac7dd08a2 0xa1c31c4d95928a 0x19742228d16850f 0xa6c6c586389b2f)) (q (w 0x10942028af50fae 0x30146c986af0c1e 0xbc45ea4af5813a 0x2f564f989750a62) (w 0x362614d82ed1b11 0x17e4357860f12a9 0xbb4010495595ea 0x863eb86af0536))))) (q (q (q (q (w 0x2d7c05b8b571a91 0x183c3ee829b05da 0x355c6cb4b578d5e 0x1abc010851316ae) (w 0x2bd404e85ff0bf2 0x2a3a010c955180a 0x21444c8818502ae 0x38412b82950526)) (q (w 0x361a57ac02112ab 0x2bd43e98b5781c2 0x2d7e01086af013a 0x1abc3f3829b1489) (w 0x193c4c9884c948b 0x2d7c010809d148a 0x25ac1bf499381c2 0x14aa522c3130936))) (q (q (w 0x3526357829b08a2 0x157c43f8b4d1489 0x1abc3078d490fce 0x1094202899305e6) (w 0x21fe5af84e90042 0x1f4c4aa8d890fcd 0x27443f85f90c46 0xa1a43fc0210d5e)) (q (w 0x183c41687e70536 0x183c4bf42878d5e 0x1abc63287dc92ab 0xa6c293497f8c9e) (w 0x259a143c28712fe 0x1e124c9c7e70536 0x22342958d4909fa 0x264c4bf829b05da)))) (q (q (q (w 0x2742128405050e 0x2bd443f80210d5e 0x13f60708942850f 0xa1e0108885050d) (w 0x1f24327862318c9 0x21fc14387d30d5e 0x1e2a010c09d0042 0x1fa204ec27111ae)) (q (w 0x1f9457340218042 0x14ae2748710850f 0x14aa388c5990625 0x1aac01085630c1e) (w 0x1e166c787c28a57 0x1f5a3f2c5670f85 0xa7c1f187c31b22 0x183c29588770c6e))) (q (q (w 0x2642295c0210ac6 0x1fa243bc4fd0352 0x183c43c452b8a56 0x21fe6028c7c90f3) (w 0x17e443f8955104d 0x1f0a43fc52b0c4a 0x30143e94885853e 0x1abc387488d8c46)) (q (w 0x235e3578c3c8e1f 0x159c442870f1119 0x1c3e010852b10fe 0x1c3c35780730fc9) (w 0x8443f8567110a 0x1f846c887cc80e7 0x20bc43c829b053e 0x18942fd8563080a)))))) (q (q (q (q (q (w 0x1f7c2228bd48e1f 0x158c307865d10ee 0xa6c35785fb0bf2 0x14f459f4445853e) (w 0x21345be82950cfe 0x1f4c3df80e104ae 0xfac14d829f088a 0x3082222c70f0c46)) (q (w 0x17e46c486af0bf2 0x14f643b81a30d5e 0x1cc357844508c5 0x1efa33fc0210a56) (w 0x1abc2fc87cb1aae 0x21e446b87de8d5f 0x842b184050d5e 0x111429e867f0bf6))) (q (q (w 0x1fa4295802100e6 0x1ce072842c8043 0x16cc5fa87110bad 0x2f743a9444595c2) (w 0x14ae1f58411132e 0x14f63e4856b1049 0x20d233fc6171369 0x17042ac46af98a6)) (q (w 0x284452388b48b83 0x2f5c2c889f305c2 0x2022387c64f0ac6 0x1f32388c563088a) (w 0x10ea387c83b0e1e 0x22844f984770c02 0x1e2a21dc6170b22 0x20123a9c41114ae)))) (q (q (q (w 0x185c41847e58042 0x13f60c584fc90ef 0x1ffa387c7110e1d 0x12ec387471181fe) (w 0x68c21284050e22 0x2fcc259806f0ad2 0x1c4643d80748e1f 0x2c1243fcd810679)) (q (w 0x214237ec8d90dfa 0x23620b4c99102d2 0x1476037889f0a3a 0x23a4442c3d906fd) (w 0x312419e849310f6 0x1ffc1278c1f029a 0x158c21284050f86 0x12ec259870f00de))) (q (q (w 0xa94231488d97e6 0x843f2870f0f7e 0x12cc39d880888c7 0x118c010888d17e6) (w 0xa6460344638fca 0x1f9438784630f86 0x8635982f30042 0x1472231c9a5148d)) (q (w 0x843f4451d8186 0x7644c485c08043 0x126c33a45c18c52 0x2342db81d88e1f) (w 0x1cee2cc86010ca6 0x1f96010831f0541 0x2c3a446c31b03b1 0x20123f2c8050fca))))) (q (q (q (q (w 0x9044b748b58ae6 0x1f9645a87e48483 0x1b343758d130659 0x37c06d8413068e) (w 0x4f407a82cd058e 0x20fc1f580c30aaa 0x1a643f188311052 0x843f286ab0d62)) (q (w 0x41e08384748fcb 0x175a23ac5f50be2 0x183c40248d78426 0x159c3a947e58fca) (w 0x25562b38a8891d3 0x200a4b7c5671559 0xfac061880111d2 0x30c3a948e98d56))) (q (q (w 0x23a63f288e88ea7 0x1f5a4bfc3071945 0x155440048e991d2 0x235a474c8e9058a) (w 0xb14478421d843a 0x23a647487d691af 0x1d4e2b383eb0ea5 0x61c36686eb127d)) (q (w 0xb3416380df01b6 0xd1c09e855501ea 0x159c285815d0a4a 0x1ac441480c30042) (w 0x61c46b8752830f 0x1f8c41887e5106e 0x23a43f180c311d2 0x61e3eb80c3050e)))) (q (q (q (w 0x7a665e81e90a61 0x2012143c1831ad9 0x22420c3c7c3030e 0x310c60e43478636) (w 0x27cc30089750a62 0x15e42c886ab0c1e 0x15562b78b128a4b 0x13fa3a9c1470a11)) (q (w 0x1b3437244ff89ae 0x1f963298d348fc7 0x354420880010825 0x167425786708003) (w 0x167629c826a895f 0x19da02ac05501f1 0x129c17386750fca 0x22460ab826a8fcb))) (q (q (w 0x2ce05984710805 0x224a201c60f0abd 0x112466444718c4e 0x1986330876e8abf) (w 0x24d2145c69b0515 0x187c5a4469b8ace 0x224e3588c1e8edf 0x34ca280c1470a01)) (q (w 0x185c25748d78c2e 0x23a62728a0a895f 0x329249ac1e11615 0x112c65449898ad2) (w 0x265e3168a6c9327 0x11124dac69915d9 0x15cc39d44458d4e 0x1f9630b87e48e77))))))) (q (q (q (q (q (q (w 0xe822ffc5ff0e85 0x17bc4ce43a18532 0x21e62bc88788e87 0x24fa4cec1911899) (w 0xc64043493f8ace 0x282e185858e810f 0x3202337c6b10cdd 0x15d45134a458552)) (q (w 0x2ccc0038aa2944f 0x19e430584210a5a 0x186c25682810c0a 0x14b617c80d304fa) (w 0x18f42948b2f06ad 0x113c2fe84190736 0x262c2fc849f0ce2 0x30b2294c6ad0c1e))) (q (q (w 0x5141d0476f8ede 0x21e35380868743 0x2f824c5c6251779 0x27ec52bc2ff0966) (w 0x17ec43c4a6d97ea 0x24ac010487992ce 0x193c3d788709257 0x21c60c388090d2e)) (q (w 0xc74544c31b1469 0x16445bb4aad8c9e 0x28dc62e837e95c3 0x351c0a386ad1876) (w 0x21c40708be90ffe 0x24ec4164871830e 0x28de34b893b8fce 0x24ac3ee8b571059)))) (q (q (q (w 0x114a495c021146e 0x2d546be4a378ac6 0x24ae495860f1012 0x19d433b86531af5) (w 0x14ca576c2e715cf 0x2f9c3eb4af586aa 0x24ae49580211617 0x23542fc87af0821)) (q (w 0x24ac1f5865d135e 0x26be4388021146e 0x1ffc3568b7911a9 0x8451b80e117d2) (w 0x21c6438892b135e 0x2012495c98b0fc1 0x197c576487190e2 0xd0c6b08678935f))) (q (q (w 0x197443a4a3788ee 0x1a4243ac405084a 0x2a245fa4b0f868e 0x2c4e34c864f0e02) (w 0x2e1a599c15b04dd 0x2d445174b4980b6 0x35040c3871d0c46 0x186c17281d4969b)) (q (w 0x225c0f9827c83ab 0xc7430d892903b2 0xdfc65081d512d6 0x233c61d817f054e) (w 0xbe423286990e3a 0x2dc0c38021063e 0x2e845a68d4110e2 0x2d1a0eacd41030e))))) (q (q (q (q (w 0x23842dc8a2f0e92 0xbe40128408863b 0x51c2824025894e 0x61c47b81d48813) (w 0x96358802488cb 0x61c0ea8871016e 0x1c8c16e418788ca 0x1cf4201849b0b32)) (q (w 0x183c5408d2f15da 0xa5a0eac6230c9e 0x3040708433022a 0x2da208aca4d07d6) (w 0x30c3eb42dd8d56 0x10941a2446590e2 0x61c232829d080a 0xa744f68870868b))) (q (q (w 0xd160c3834508ca 0x1c7434c89b50639 0x301417c883f06c6 0x11941a28829030e) (w 0x61c1a28874830f 0x1e6c3e1418788ca 0x1f2c2b287cc863b 0x28dc208434597ae)) (q (w 0x1bc2b183eb11b2 0x15a44134363830e 0xc7403744658f92 0xc8c4cc4723830e) (w 0x13dc34186890186 0x12ec48683a7075e 0x11e464f47cb87d6 0x10b401e852b08fe)))) (q (q (q (w 0x12ec48687cb07d6 0xa1c344452b87d6 0x21c625d890d198a 0x21d62c8861717d9) (w 0x1a0c2f280c30001 0x24343e5853f18da 0x603783eb0976 0x1f2e24984cd0a05)) (q (w 0x2022438c30710e1 0x1bc2b181e90f52 0x143c2c88617030e 0x1ea640486990e46) (w 0x87456f85f91769 0x10ec207892908ee 0x185c287852f0686 0x1a64404421d8b22))) (q (q (w 0x158c1f587a9043a 0x30bc391818700de 0x823d4c18700de 0x61c037856310e2) (w 0x30bc3d487ff07d6 0x21d23d4c18700de 0x32f2438c34305f2 0x30bc287855503de)) (q (w 0x7be2c886170ac6 0x10ec0f7821d185d 0xfac39187a90d62 0x7be0c3806f0ac6) (w 0x170208ac4c10229 0x2f3426f8a9912ae 0x2fd42d989fb0636 0x8449d864f0d32)))))) (q (q (q (q (q (w 0x7bc0c3806f0ac6 0x7642cc87aa843b 0x2fd45a8831b1532 0x7bc010893b0d32) (w 0x202210ec21d0bf6 0x87610e86b1191e 0x10ee41a85651075 0x13063ef85650fc1)) (q (w 0x209a2e0c5651005 0x14740c347239136 0x1bc10e84c11002 0x454052421d830e) (w 0x87408ac30717c2 0x209a28ec53b0042 0x147426085650a56 0x61c010821d00de))) (q (q (w 0x20bc00088248a57 0x1bc28e84c10a56 0x60c38021043a 0x61c037851d0b81) (w 0x312425984348a57 0x1bfc47181370646 0x11dc06f80db0dfa 0x236420880f30712)) (q (w 0x1014212852b175a 0x7bc0d1862f07d6 0x874037851d0982 0x435881870042) (w 0x16442538bca8003 0x55459c40f38d62 0x104c162834304e2 0x185c0f783eb06c6)))) (q (q (q (w 0x14fc215421d8b22 0x4061821c86c7 0x344463840018fae 0x38421980f90972) (w 0x2ec060813d17e6 0x84416821d87d6 0x2260c0a50a76 0x1eba260c4c11626)) (q (w 0x2c1228ec6990c9e 0xd410e83830aca 0x38421980f909f2 0x7403780bb027a) (w 0x8761f58411081e 0x130421d87230a3a 0x40c3802100de 0x10ec29d81148877))) (q (q (w 0x301439140218042 0x61c037843b0042 0x2ce430088708043 0xfac010817311ae) (w 0x762010c00103de 0x45630d892914ba 0x304221dc5c11001 0x158c0eb85b70d82)) (q (w 0xfac25382f7022a 0x61c03781ef0d62 0x1bc21d80010042 0x19bc1bf4187830e) (w 0x124c251860113e6 0x61c0b98d7f11ae 0x7bc00080210d62 0x18042f986748003))))) (q (q (q (q (w 0x2760ae809c8043 0x125c0c3c4a906fd 0x12a60108d9483df 0x85e25984bb042d) (w 0x7b2260c4ad1689 0x21ba0f6c33d047a 0x147630c864f0f4e 0xbcc576823f0679)) (q (w 0x14fe11286ee8a57 0x17ce03380d10241 0x85619d82150681 0x9b2337c73b0ce9) (w 0x32d4663425984b2 0x34640708c6f0b4e 0xfcc63c46c181c2 0x78c15482b08dfb))) (q (q (w 0x313c47a82071a22 0x95c44f8b7d052a 0xa1c44a46ff81c2 0x1bfa143c95b178e) (w 0x38412b889f0692 0xd2629d8c4f0fae 0x1bf22a9c0cb0aa5 0x2f845e3842d061a)) (q (w 0x42413846fd81c2 0x3841434109859a 0x1e1c09842878976 0x4c61de83bb0442) (w 0x14246098b9306fd 0x15cc14345098f96 0x1cee01f84308e47 0x36123c3c0e5052a)))) (q (q (q (w 0x156a3d3c619095a 0x174c2e381c7192e 0x171e2ba85050cd6 0x16d41bf8a991125) (w 0x180432986510ab2 0xdb22e9c5750bf2 0x20433585c70302 0xdfa040c5750a0a)) (q (w 0xd341bf41818ca2 0x1ea609e832a8b8f 0x8523d5c4550839 0x51c33547af82a6) (w 0x21be22a88c48f97 0x26c202ac0df00a9 0x21c6256865107f2 0x2f2c25981d30101))) (q (q (w 0x10c4079814715da 0xa1c01f87ef1ab2 0x10940d1857518f2 0x18640c180e10a76) (w 0x20600087eb095a 0x19d44678c5d0301 0x18643f78d59028e 0xebc69440f3895a)) (q (w 0xa1c21888950ac6 0xb140ef80f30976 0x1b34135874b0e2a 0x1f040c485390d8a) (w 0xc3418587eb0102 0x45be8d4d052a 0x2e412b80e10a76 0x2061a487d7017e))))))))) (q (q (q (q (q (q (q (q (w 0x1ad430c82f310fd 0x2032079c4a701fe 0x4dc25980f310de 0xfa407c895b0862) (w 0x31e41448033007e 0xa5400084250346 0xc3417f825701c2 0x1ad43d740f396fa)) (q (w 0x8f447340ff85e6 0xbcc4c1426b866e 0x3cc1528b7d05fe 0x2e405f80b70a76) (w 0x1ebe04086b30692 0x3845e3873b0df9 0x19d40cc85d28dfb 0x127c35982f315da))) (q (q (w 0x1f642ba82870fba 0x9aa2e9c0011152 0x9ae0a482f3095a 0x26045f087b105fe) (w 0xc7c07080b7042e 0x283210bc0010fb2 0x85417882e1148e 0x1f7435a849f029a)) (q (w 0x174c15287bf042e 0x2043d787d91152 0x2061a4853b0002 0xee41ab80070151) (w 0x165c2c889bb18ee 0x2b92054c23b176a 0x66405442158686 0x15cc3128bcb144e)))) (q (q (q (w 0x1aac2568aed0b6e 0xee40c040a98c1e 0x8fc33a81250bba 0x2a41508c2305e6) (w 0x18942568aed0b6e 0x183c2b986ab1316 0xbcc33784c0824b 0x606355860f095a)) (q (w 0xd2404080b70249 0x85e6a687ea824b 0x85c17981530951 0x85e40684a715da) (w 0x85a254c70f06fd 0x4943558573050e 0x204312860f0002 0x113c16e412581c2))) (q (q (w 0x2a415042178c1e 0x85c3ee80a98302 0xd2429d892b016e 0x409287d90102) (w 0xcac18186ea8103 0x1c043d34125865e 0x1b9463f41818c9e 0x165c265837e8ba7)) (q (w 0x18a45dc89fb0516 0x604416466f8c9e 0x1c3c33788088e1f 0x29b2337c0811abe) (w 0x357c33788170c9e 0x31e2337c0810002 0xe9c583470f9a22 0xa241f4886e874f))))) (q (q (q (q (w 0x174a144c4e9084a 0x1ef413587f9027a 0x31e40d18981054a 0xbfc10382890d9a) (w 0x38412b8b7d052a 0x2fc04080b70a76 0x9ae33783490172 0x9ae1358c9917e9)) (q (w 0x205c327869914d9 0x9ae040800104d6 0x20441680a91315 0xd2405b826b042e) (w 0x16fc2738c5e8153 0x2a434b8180842f 0x100c25440a984d6 0x183c380821705ce))) (q (q (w 0x2a440b86970c9e 0x2a613580810002 0x7dc26f84e7030d 0x1a645fa89fb1502) (w 0x1f640c3c6290c9e 0x2043f380011152 0xfc421640818152 0x14aa135c4bf042f)) (q (w 0xfcc6284289862a 0xc340c289328693 0x24603c80908807 0xef61c983bd06fd) (w 0x3392072c0e514f9 0x20942c1815d120e 0x1eb2254cadf0ce2 0x186404e8791016e)))) (q (q (q (w 0x194c2cc87108ba7 0x1552337c6750cee 0x95c67246978c2e 0x1c461628ce48e03) (w 0x2cc239dc07b110d 0x197c3d3479184ae 0x193c53d87490f4f 0x12b40a2866e8f5f)) (q (w 0x1ec6179866f8c32 0x1f6612782990671 0x9fa437c0e11301 0x14da43ac29902da) (w 0x181443a4417882e 0xa643ec86d910f6 0x1f9a36cc2ed049e 0xc6c5a547d98ede))) (q (q (w 0x2bc218dca3506fe 0xc4a43ac2f10626 0x21fe31188751492 0x32aa443c9810f69) (w 0x18640fb8b1d1696 0x188c5a88a7b0c9e 0x2a8c20c4897895a 0x226e30c8671165e)) (q (w 0x95c4aa89df19c9 0x17f4318889a9153 0x19442e346318bf2 0x12a2397cadf0e5e) (w 0x12a630c85d30c06 0x160c21083430f19 0x19d433b889b8c06 0x2dc25482c5118b)))))) (q (q (q (q (q (w 0x1422254c619013a 0x2fac56d4509893e 0x174c67286030bd2 0x174e0ae849f0c32) (w 0xb14590889b0ce9 0x186404e80b70ba6 0xf1c2ed45d3893e 0x108244dc3d90cd6)) (q (w 0x322a014c5370052 0xb861708a11148e 0x2022210c4cb13f5 0x197a46bc49f1766) (w 0x1eb42d148d989ce 0x22e430182ed0c32 0x1eb65088ae68b47 0x1eaa471c3191695))) (q (q (w 0x2dc5768b510bfa 0x193c33a82c504da 0x1dbc3ee82570c32 0x2e940ec47ab884a) (w 0x180432989631532 0xa22473c57b0b22 0x186424f87ad029a 0x16ec64c86908513)) (q (w 0x132c5c782b903b2 0x14743eb837f07f2 0x127c30c8a7b1116 0x1476383879e8573) (w 0x135e24f84d70f95 0x1f5a383c8e70e5d 0x2b72397c7c312aa 0x85624f886b042a)))) (q (q (q (w 0x165c2e684ff06fd 0x2c821bdc37b093e 0x142410a837b0226 0x127c31886350a16) (w 0x85630c844f0a52 0xb7410a85d30f99 0xdfa10ac619089e 0xbdc08a437b895e)) (q (w 0x26e0c5809a822b 0xbde5a588d91119 0x193c30c88a90f85 0x142617f8bf689ff) (w 0x339227fc4ff1001 0x60430c87cd181a 0x1d244fd41818c9e 0x193c12b8181105e))) (q (q (w 0x1efa0c0c4ff14f6 0x197c54444ff8ede 0x1f5c3a485a70d22 0x29ec32784ff145a) (w 0x197c24b831a89ff 0x193c3f087490d3a 0x186427f818714f6 0x125c26f869c830f)) (q (w 0x1f7c5568b4b06fe 0x6060c08a7b030e 0x61e2b2809b0f85 0x1f3467282c50cdd) (w 0x9a404082570fe6 0x13043fc431b830e 0xc6e18d8800892f 0x2dc16284ad1189))))) (q (q (q (q (w 0x1f4c3578c2919ca 0x32e227fc2570c32 0x1a2448683af0416 0xc1c4a0838f062e) (w 0x61c0b084ff0976 0x58618d818104ae 0x1f2429e84ad0951 0x1f5a0b0c80102c2)) (q (w 0x5860b081818ede 0x16c20c3c76f0fa9 0xc6e3ce8a2d122e 0x5842c884c10f81) (w 0x16443d78496871f 0xd24185859c892f 0x2284162825701ca 0x12ec56f86410d0e))) (q (q (w 0xbb43eb4497892e 0x125c0c388a10953 0xbb465e4187895a 0x2b7c450860105e2) (w 0xe3a24bc4ad0b22 0x176a0c3c161030e 0x13dc19783cf0446 0x12ec34185a7027a)) (q (w 0x19042c88bb31012 0xe3e45082c515be 0xe3a27fcc170bb5 0x1ffc0b08187095a) (w 0x61e17c8b1e82c3 0x10b21c7c18b1905 0x342a29ec3f101c2 0x16410d459d80b2)))) (q (q (q (w 0x173660a84f680b3 0x178c18b818d0d05 0x10b401e8c9e831b 0x1acc0b0403d8856) (w 0x2022215c7e909d2 0x432e87670b9a 0x1a6427a853d070a 0x2022318c4e902c2)) (q (w 0x58431886990976 0x10ae215813d09d2 0x348a318c2571a35 0x12b431f466f81c6) (w 0x144c25d80010cba 0x1abe30085608c7f 0x19f432e83b70f5d 0x2fc05c86ce8f3f))) (q (q (w 0x1ebe34c89ae8f5b 0x13d421683f10919 0x109c693448d89ee 0x12d432685b112c2) (w 0x1e743ba848d0972 0x31e436281350d9a 0x2e418283011a22 0x2df407c8295017e)) (q (w 0x432e80e1166a 0x95c33e842b0346 0x109e3cf813d0f3e 0x1236007834915ad) (w 0x12cc32786990f4d 0x2cd407c8d11091a 0x43cf842701c2 0x1b62213c79f027a))))))) (q (q (q (q (q (q (w 0xfc41d3448d8d66 0x10b427b84f5070a 0xedc19e43a78862 0x40c5be889d05fe) (w 0xe840a2811b0fce 0x12ec3fc84ad05e6 0x2dc688800f074e 0x197407080f501f2)) (q (w 0x1ec2081c4270856 0x197408dc7f9076e 0x31c405f86fe874f 0x193601f83af0a8e) (w 0x197432688950235 0x10c41a4842b0346 0xedc3ec411b81c2 0x14740ca464d8cba))) (q (q (w 0x22541d78547031a 0x10ac0d1811b0c9a 0x384218803f085a 0x1f9c06983a08a3b) (w 0x1d4438443a18ff2 0x2f1c103851c8c9b 0x1476070842717c2 0x2df417f86b303d9)) (q (w 0x1ef41d082f3095a 0x4ec28e84bb0ff2 0x10ac30c8103026e 0x33044044103884e) (w 0x40e213810303db 0x46e070811b178d 0x1d9c2ee85a718d9 0x13dc27a8385079e)))) (q (q (q (w 0x1acc1d384bb0b9a 0x10ac000865d049e 0xe9e58a81030ac6 0x2dc05f80b901e5) (w 0x18fc3cf811a81e7 0x1f543f985650fe2 0x46e0818081074e 0xd243c38d1d065d)) (q (w 0x11dc15782c504ae 0x14ba157c56509ea 0x1e9a1cbc3970726 0x68c30c82af0966) (w 0x193c081811b0856 0x12b46aa42af8d32 0x159432e867d055e 0x7b408d42af8206))) (q (q (w 0x1c3c07c42af855e 0x2fc05c8305052a 0x38412b86ff10da 0x46c04082af0fc2) (w 0x234a08dc42b0346 0x12343f442af8d32 0xabc0f6842b0c32 0x1504218411b8236)) (q (w 0x10ec08141ed978e 0x1fa435984c0874f 0xe821d3c3a70b22 0x20413482af050e) (w 0x40c2b1842b074e 0x1f72081c11b027a 0x209c3e488250136 0x1f0c2e988008137))))) (q (q (q (q (w 0x40c04d87d70d62 0x40c3ff409b868a 0xabe358876e8237 0x357a04dc09b0236) (w 0x1f242328d591996 0x586081882702c2 0xd163f987910fa9 0x5340148c5d0b8d)) (q (w 0x3843e1834505e2 0x180c32886011642 0x127c30c859115b6 0xa60b086b10136) (w 0x2c8401482ed0fd1 0x58404d85910d62 0x226c5ad85048053 0x2d4c44c82230966))) (q (q (w 0xb14183832b026e 0x194432086b11642 0x127c30c859115b6 0xa40b0809b11ae) (w 0x26e1fc89b28053 0x40c6ac87b10fdd 0x1fa40818d590512 0x20b425687aa82c3)) (q (w 0xa26081862f1abe 0x3841838aa9198d 0x2022144c289068b 0x135c13486b10572) (w 0x1f5a15cc1610512 0x58414482b9055e 0x34220b0c161068a 0xa26358849f0e0e)))) (q (q (q (w 0x331c4b086810861 0x18645cf42b981c2 0x40c0b08827093e 0x18bc07986fe868b) (w 0x2dc42d40f38346 0x1f8439685a3026e 0x1ad41a2883b01e6 0x40c413849f0052)) (q (w 0x1eba079c161105e 0x209c24f861909b2 0x58441d810302c2 0x58407987f317ce) (w 0x3cc15787e081e7 0xa240818161104e 0x40c0b088270052 0xd16266837e81e7))) (q (q (w 0x209c144843b01e5 0x204081802902c2 0x3ce18386c08053 0xa608d82af0051) (w 0x14da081c1d70229 0x35e208dc17b06a6 0x1cbc40041618d56 0xa440242899006)) (q (w 0x1f0c45487d6855f 0x35da1d0c8031002 0x20a43e78837123e 0x12ec49e43a78d56) (w 0x1ffc40483a1060e 0xa242c184c08743 0xa2601481610fd2 0x18641d08897055d)))))) (q (q (q (q (q (w 0xa2401483a70512 0xe8656282348513 0x1f0c35685670429 0xa440288031002) (w 0x1aac3b787d70512 0x2dfa10ac029100a 0x1dbc0404289827a 0x85610a82af0d56)) (q (w 0xabe325830b0d0d 0x24621d3c46d0961 0x3352213cc730ae6 0x112421e442b889a) (w 0x4fc160446587ee 0x11b62da8a128583 0x1042246c5f50879 0x341a258c2c51212))) (q (q (w 0x2fc54184c1830a 0x280a26bc2570172 0x220c2ab451d8322 0x124c5b945a38ab2) (w 0x174e025836e8b9b 0x18bc0a389311891 0x3ea249c8710926 0xbc4577463f8062)) (q (w 0x124e266849285e3 0x3fa340c3c30bb5 0x274c3e140ff894e 0x1b663158c368d83) (w 0x1232383c4c90b99 0x126404d448d8bde 0x16fc1b28bcc8137 0x3e400780f48e13)))) (q (q (q (w 0x64c1ae88f28e1f 0x58e0b1852286bb 0x266a397c22b1515 0x34b23b3cb2515d6) (w 0x2b3a3b7c62b09a2 0x2b2c07a80fb0062 0x143c2b885568eeb 0x13464d479f8c4a)) (q (w 0xb4c44847a79a8a 0x5ec4fe89be8f57 0x1ef60f181b48f5f 0x22f23dfc47b06ed) (w 0x105420880310026 0x15323e0c0f501f6 0x8b407c8033006a 0x188406988ba806b))) (q (q (w 0x1f2e55a832c845b 0x3e412e8033124d 0x1f2c14982970e1e 0x15c429a47cd949e) (w 0x1f4e1678ce48f9f 0x1f5600080291019 0x2da23e3c0050f8d 0x95c3e947d98d6e)) (q (w 0xd7c3a6899a8fa7 0x1d2c159870c8fbb 0x6d2159c35f117a 0x5660ac896f03c2) (w 0x1e7414a825d0e19 0x1bc15985b100c6 0x1a5e2c886968567 0x130a3efc38d1911))))) (q (q (q (q (w 0x134436c47e19112 0x1f9e1838c6e8db3 0x1fe6327869913e5 0x2ffa435c3ad1155) (w 0x4cc31583c50796 0x21c61f784108797 0xb1443440bd817a 0x22261dc836e9107)) (q (w 0x152a445c9ab0821 0x1344410454b9582 0x22360a689e29043 0x140a448c3950a05) (w 0x128411648978922 0xfc425f8072845b 0x30c05c84870d9a 0x10f2039c779017e))) (q (q (w 0x1b3225fc627089a 0x2b4a44dc0bb0182 0x132402548a98896 0x22ee05c86c48993) (w 0xf6e1ed83e106fd 0x11b21f0c4811081 0x1adc44748c586ca 0x235e2bc895291a7)) (q (w 0x171a454c3f71151 0xffc22184670782 0x10f2221c62d07ee 0xf1e3168557078e) (w 0x272a263c4c709e5 0xdfa46cc62d06ca 0xcba248c49d0922 0xcf2479c1e703c2)))) (q (q (q (w 0x2f3c2ee49078d7a 0x243616584c09213 0x247e11a83011589 0x1c6c06f80530469) (w 0x80438a870d0d9a 0xf5238dc32f0656 0x24ae27c84f50752 0x1f3a49dc3d9166d)) (q (w 0x10723e7c6110a1e 0x33631083fb019a 0x2bf21fdc60f10ed 0x6427c48778d4a) (w 0xe541bf493d8902 0xdfa1ddc4670776 0x2a841ff446787ba 0x254e1ec8b5a87ff))) (q (q (w 0x27946318bd30a05 0x255e22684d3028e 0x258631189f70119 0xafa4b1c2df0679) (w 0x97426040b38166 0x25ae2728086857f 0xb7c17785b711d9 0x278411f82de85df)) (q (w 0x25be4b8814511db 0x118a4b5c62b12d5 0x1832231c23f1422 0x29c055844108de) (w 0x110c057860c8157 0x2ac20e841f08d6 0x143c316861d07ee 0x2be31688c48157)))))))) (q (q (q (q (q (q (q (w 0x107e2e385931215 0x110e5648b9706dd 0x11ae6a287a706d9 0x17ac1f784c10529) (w 0x11be35389fa87df 0x1bb2393c3070e4d 0x5407d46ed827a 0x10f200ac0570112)) (q (w 0x226313844b07ee 0x2af23a3c7470695 0x12f43ba406380c6 0x118e3598462918b) (w 0x2732497c01d125d 0x18ac56c498188ee 0x19dc23a8d7a9307 0x233c1bf849b15da))) (q (q (w 0x13844c1447585ce 0x15bc057449b8b72 0x26663158794815f 0x2d8a4d7c36b1685) (w 0x34443349b3827a 0x2d64053800a90cf 0x2dac43349b596d6 0xd361a68a7690cf)) (q (w 0xfdc4d7c0e9135d 0x26c624c89b09377 0x30024dfca210eb1 0x77c19649cb8932) (w 0x4f418387cd1366 0x91c16f898e939b 0xd4c146423d847a 0x1a9c2d642478c3a)))) (q (q (q (w 0x1f360ef87cc8b5b 0x24824c7c69914f5 0x193c34781f7043e 0x2cbc4da84f083ef) (w 0x7da4dac3f70896 0xd524efc6190d32 0x22ea013c027073a 0x4444f48bb817e)) (q (w 0x3da10dc21b017e 0x1e3c2c546c18d82 0xdcc244458b8d96 0x10044824489891e) (w 0x123e13d802a8803 0x1682482c61f1619 0x14ba2d0c61f02f2 0x207a4f6c61d0b8e))) (q (q (w 0x22aa4fbc8130002 0xcac3368201070e 0x280e5928aeb065e 0x70633482a90381) (w 0x19361b0864d1761 0x16444858c450d2d 0x70c1c68910941b 0x116432188fb0cce)) (q (w 0x212c1d886430cd2 0x54459d41c3942a 0x2846076832a9223 0xa52410c62b1041) (w 0x11ca509c2931762 0xa5a239cc911292 0x7843334a2781c2 0x29c251ac2d10652))))) (q (q (q (q (w 0xb7251bc84b041e 0x1a9c47142dd8c1e 0x46e30f811a91c7 0xb6206ac0d50f5d) (w 0x15bc23642d98d32 0x13261fe84c888db 0x26c23d7c61111ad 0x1acc3d848d787f2)) (q (w 0xf2e27383ca8f63 0x19321e3c365078d 0x1acc17044e7807e 0x5662b3815885c3) (w 0x2b820a7c14f0479 0x187c20b423d8c2e 0x14ae359852a882f 0x4c2326c3050f95))) (q (q (w 0x159401a4131877e 0x103450c896c806b 0x10421dfc2cf0686 0x1022208c40f125e) (w 0x1dc2204c495099a 0x11f43748cdb1562 0x168a3b8c3eb06e6 0x1f2e2ec85590426)) (q (w 0x108635286550841 0x3382497c5e518a9 0x29c24d8c2c50b06 0x24bc492436386c6) (w 0x150406080bb052a 0x1bc3b886c3014a 0x1dc2052c0e107d6 0x1bc23e8cdb1566)))) (q (q (q (w 0x104454a89768ee3 0x25cc1098558925f 0x2572109c6290c02 0x158c2d9842112a6) (w 0x6840e349538d4a 0xf7c1aa80070046 0x165457b816f0bbe 0x254c617843b048a)) (q (w 0x254e352856303a6 0x254c26c86a5161d 0xd1a50cc06f080a 0x2926037840512a6) (w 0x7640858495171d 0x28642dc837f0b76 0x254c5248a170bfa 0x1a9403784d9080a))) (q (q (w 0x42c25286628217 0x129628685ec8217 0x312435e80f30fd1 0x11dc2b18405084a) (w 0x12cc317892f028e 0x190c68a853b007a 0x44038d3b0ee2 0x42c037880907d6)) (q (w 0x17040528802807b 0x1bc01e8001100e 0x33840f2892c807b 0x93c18e40a585a6) (w 0xc7635c83e28217 0xf8e32284590cd1 0x143640d8001101d 0x1fb2291c1dd0a45)))))) (q (q (q (q (q (w 0x19163fa87eb007a 0x27ca155c2ab0db9 0x185c3598591143a 0xdfc1b4846c8cc7) (w 0x11b6312850f0f5e 0x2e2a36ec6b11641 0x2b43e547f58196 0x143c316817b02e6)) (q (w 0x187c2b7890b0aaa 0x24be2bc8b6e815b 0x2e6a4a9c541140d 0x15042194a07853a) (w 0x216c44d8d6a9433 0x53453c4a1d80aa 0x1f0c6c887d70536 0x292601e88050fd2))) (q (q (w 0x200c52ec2ff19b9 0x13643e189fb13aa 0x29745a549d58d4a 0x19542a8837f1006) (w 0x51c63189d50c02 0x202431186a509b2 0xf440287c301c2 0x134c44889e293ab)) (q (w 0x401488109123 0x304c1a2850293c7 0x20dc356844f094e 0x2074000881113c6) (w 0x13ec2e68884868b 0x113c3568b93068a 0x440889e3106e 0x129c3568753103a)))) (q (q (q (w 0x20444f18837089e 0x24ea1a2c81d0002 0x19ac1bf44fb899e 0x24c425383df0b9b) (w 0x1ac42538505068a 0xd161a2814709a6 0x29c23a9c3ad1a71 0x225a1d5c3ab0752)) (q (w 0xe542834897899a 0x174c24645078a06 0x24ee2bf8b6e8ba7 0x214a513c18b144d) (w 0x29762b488538316 0x2252536c1051731 0xae425d88958a8e 0x150427342b981c2))) (q (q (w 0x38c3bf8a4d0d86 0x16cc4b040e380de 0x137c34744e78d3e 0x11c11045418caa) (w 0x11e2b7819d0ab6 0x8d20cec6a715f9 0x86c3f1496180ae 0x1c2c3d28c90949b)) (q (w 0x312c681845f032a 0x11ca0caca61055a 0x190c50a82c908be 0x77c0ca81df060e) (w 0x25244e680dd149a 0x26cc1838a4f11fa 0x12b428b4195827a 0x1c2e2b28afe88e7))))) (q (q (q (q (w 0x3ea277c57309dd 0x16922cec0f50b3a 0x33820fcc1f90746 0x28da1d1c587199e) (w 0xc642d645878976 0x273668287a49367 0x353a4abc6b712ad 0xd3c20d4a378c86)) (q (w 0xfac50c8296949b 0x31a50cc30701c2 0x51c4f340c78496 0x25961e189648497) (w 0x24ba4f3c5f10d15 0x17d42e9492f8c22 0x29e644d87148ba7 0x139a53dc48119d1))) (q (q (w 0x30e252bca4114ae 0x163466d4a7d8b2a 0x2902541c79906ee 0x23cc6704a418966) (w 0x190c0e089769513 0x2a2e30e85548383 0x3382411c0691045 0x19e254ac8fb0fbe)) (q (w 0x280c27c45f78bee 0x277c24d81ee9407 0x120c42f84f293bf 0x1d6359807490bf) (w 0x278254cc7171505 0x292c2a64aa385e6 0x17ac1f485e7052a 0x2aa618286ca8a9b)))) (q (q (q (w 0x126c5d184e508e9 0x238c23544758d32 0x7b415c8bc688d7 0xae62c985d883db) (w 0x316a556c9bd198d 0x33b2558c0e1195e 0x1ae46b743c5878a 0x271645089c49567)) (q (w 0x1312170c2e10ce5 0x15842c044c589aa 0xf6433585dd0782 0x251403a837f043e) (w 0x165c2fc8651047e 0x228401081150206 0xbb424f8b21116e 0x2fd440e40218e5a))) (q (q (w 0x40e1d6854880eb 0x2afa08ac38912f1 0x15bc482421f81b2 0xc2c15a42ed8a1e) (w 0x237a1c4c64b04ba 0x53c47243c18d62 0x1264319414f85be 0x43c57982de89ab)) (q (w 0x4f416d410f8286 0x127624e8a4c85b7 0x25c215fc25f057d 0x1d441af458191da) (w 0x275c43d8ab286bf 0x18ce3eb829b0d72 0x1a6a335c05b158d 0x30c60d469b8686))))))) (q (q (q (q (q (q (w 0x1b245c0873c8ea3 0x188c35c887f10ea 0x100c625866a8d93 0x32b438081b703c2) (w 0x62c0ae856712aa 0x1cf66c7882e8cd7 0xa7c12788830681 0x201c24080c30d72)) (q (w 0x1e1430987fb0c1e 0x184c30887fb1002 0xc542ca85c290eb 0x1fea198c33110f6) (w 0x32dc3fe86931b1a 0x1f0c35c88d10f6a 0x32dc3fe45c38af2 0x62c3a887fb0d26))) (q (q (w 0x278419885c28ea3 0x20042bc8751058a 0xc7c401818b0cd6 0x19f43e186330d72) (w 0xb7c4a885c28663 0x1fea2e1cb190b6e 0x32dc3fe8d8f0d26 0xccc17747518d72)) (q (w 0x170c3a8880085df 0xcce31788b50f86 0x1a4c2e1cc950ff9 0x221a3a8c9910ff6) (w 0xbfc147833d04a6 0x144c0ae82ef0ea2 0x18bc45a865d0d72 0x7a62e481e8851f)))) (q (q (q (w 0xb7c0f4898d0679 0x2c6428785a70b6e 0x22d4199828f1002 0x18bc32183311622) (w 0x18cc43a86b904d2 0x19541bf428f8f86 0xc4c3518b910663 0x175c2ee891d0b2a)) (q (w 0x15e431186b910ae 0x25cc30482c28627 0xcf41248a4703d2 0xb7c18c85bb04d2) (w 0x20042bc83130b76 0x7a640488750d72 0x95c18c87110679 0x21a129c6b904a6))) (q (q (w 0x202443787fd11de 0xc4c12987b48627 0xa3c0f488090c46 0x170a0f4c6330f86) (w 0x18dc40482ff0c4e 0x93c2bf8bfb067e 0x21d435c81e9053e 0xbcc1a041e98c66)) (q (w 0x94e35c829f049e 0x1fec10a8579092d 0x8563e186b91b22 0x1a4c3fd8b710a49) (w 0xa3e10a87fd0d72 0xa3c189cc871001 0x1ae434987fb0186 0x8543fe87c304ae))))) (q (q (q (q (w 0x21d40f4880704a6 0x19ac40042158c66 0xa3e2b985791006 0x202412987c3042a) (w 0xc7c0f488070d92 0x2d944c941e98c66 0xa5440488ef01ae 0x1f0c12b818b051e)) (q (w 0x1a4c5b4857f1006 0xc7c3fd87fd0c26 0x277210ac6b90c66 0xa7c2c04253853e) (w 0x11343fd87fd1492 0xa3e35c831f089e 0x184c3ec8b311005 0x95c0708a490ff6))) (q (q (w 0x1ffc14782530f86 0xcce18f863303d2 0x1ff4061892f0625 0x94c3e18333042a) (w 0x1ffc3198257051e 0x6da0f4c14503d2 0x37429c889f01de 0x24cc3c8830b01b2)) (q (w 0x133453641b78316 0x6444ce8210842b 0x94e18682090b56 0x842147c21b1441) (w 0x8242d581911292 0x32c41874209861a 0x1d5c4928739017e 0x178c1f8835b10be)))) (q (q (q (w 0x2df421683490862 0x95c07082950322 0xc4e1658a9c8423 0xcce0a984a10a05) (w 0xa4c155820714bd 0xe2c557433f852a 0xd6e35786948683 0x105400f851f155d)) (q (w 0x33d21f8c89f1342 0x95c4368295040e 0x13364ec8774892f 0x4be09783c90255) (w 0x169212dc25b197d 0x30c453439f873e 0xbce17988d08793 0x9c2281c61d0519))) (q (q (w 0xb7c4f7451f83ca 0x8fe0a2823f148e 0xe1c1ea8c410b19 0xf260ae83c887ab) (w 0x206229cc9e31039 0x2fc67945818faa 0x170e1638c748b4b 0x49629f86e50249)) (q (w 0x1c1a200c40106fd 0xdfa319c6ad089a 0x11a4595435186a2 0xb4438b44698cb2) (w 0x1a8e00287d68cd7 0x15442d986011965 0x201c04087fc8d5b 0x1abe4648b2c8103)))))) (q (q (q (w 0x2fc235ccb9d0d45 0x25d429880b310aa 0x16dc2e281d9134e 0x143c30a8625120a) (w 0x18942b9831c8167 0x45e1d381168d93 0x23d21d3c615140d 0x12d410b4707859e)) (q (w 0xfdc2258418842f 0x48c08f44198c26 0x1c625580710242 0x265a08fc4e507fd) (w 0x12d61b580e90336 0xa82213c4271011 0x15cc3ec863d0c2a 0xafc14b463d8d6e))) (q (q (w 0xb3c0d242bf8526 0x1d4630a87d88e23 0x2223bac2d31219 0x2022044c36509c6) (w 0xc1c38847d59482 0x2022437c5511012 0x139e17f830709ce 0x155a213c287084d)) (q (w 0x106c30383f9077a 0x10cc40c43bd883a 0xdb41e18c9310eb 0x29d41f4860707ee) (w 0xdb606683590016 0x189453a860709dd 0x334005836d074e 0x19b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1026920227353051177),(4,69825297129494),(10,360305563516649477),(12,68725181653069),(16,633901773822803813630689583264),(18,9335079445719279796372),(19,14228693133),(20,139102516093015),(21,73753035317191154599231637),(26,4464575992131244785671),(27,2751725575),(30,123703179010133),(34,53198897996225465208152199),(35,71939609694261269792940167),(37,9076798002144061571207),(39,7305658333200229924999),(41,17593662578695),(42,47831507533831),(44,29139809861637),(49,468430992672440327),(55,66527433515093),(56,7859236318339858276500),(57,1002769818758124531896023425045),(58,9408979005958091751510),(64,127007955779708),(65,490925348289396781),(67,140204243140801),(68,1121523315238412495),(70,9187550532977523703905),(72,7674566190327542120583),(73,7674638251220450508936),(74,936844940499099788),(76,923334691372802184),(77,17114554581),(78,633901772789241148365995319316),(79,572024229395554336),(80,155037179535383),(81,4021840617514677665836),(82,69827377405997),(84,1139537711398051893),(85,571997517233665424539738333316),(86,71939794170730649237487797),(87,127008962699471),(88,468396903785209861),(89,42706500276387196682346988601444049044),(90,14429888659),(94,50583239565331),(98,46732801286149),(99,12483698833),(102,616563963295334377436055249030),(106,8560320691626237665413),(113,4464503925739771723795),(114,47832111587335),(117,224855832305670),(121,1044962115666501697),(127,1139544861244399800),(129,4058752127208774164559),(131,9224371956933029675195),(132,292763115857379348),(133,1026926829791813737),(135,7121299000295003660429),(136,4575224926977527496773),(138,68727664648261),(139,5111721884058794669231065699352716),(141,8707894651364685815941),(143,1148544913069760644),(146,14905541204447678767136),(151,932349587209011350),(152,63174011882691587900489888),(154,213856219611140),(167,66498041373285356730941576),(172,463926289976598566),(175,3837377684775725506565),(176,141304223694912),(177,3984965149814423920645),(179,1148555359436914863),(180,10773348945741916471300),(192,140754468642868),(195,139100905013300),(198,13503588675189469765710),(202,572013234279161896),(206,9408884439712974512304),(210,292768064666509353),(213,68725651152941),(215,108312969494662),(219,572014334193344553),(221,468400752277233669),(224,38388006873149258003284014),(225,4686036000755103023164),(231,3837386693622905561120),(232,220455974060076),(234,140754603188473),(244,2040001),(246,4685936918816468164630),(247,139103053717710),(251,77380661434359821083853020),(252,138554371768461),(257,1148555359436914878),(260,69825900986415),(262,116561924366471),(264,311998672632244966467196944437),(265,77078282337941882249027756),(266,137454054760658),(267,53332421566486),(269,3557031941),(270,4464548965584940474433),(271,31131979902594524645613572),(275,1004420927289540672),(278,123709488275637),(279,292766964148076561),(283,468429889805295621),(286,633901773896622323921227030709),(287,120959232516244),(288,936844940499099784),(291,8449599695888791535749),(293,1153045214162190541),(297,572014334193319983),(300,32989308690452),(301,549493036447866899),(307,1004420928631717972),(309,69825095983126),(313,1148553160883421371),(315,9076770979996205498463),(318,846777897163456660),(323,1044962115666583639),(324,53332152950792),(325,1148557009711014095),(326,9003002018100078477460),(327,218256615145495),(341,4094124054),(343,8523595835),(344,30829748429675369062522886),(345,94295447471456457111362058396106658583130149969248260),(348,8781695140107338227888),(351,279247368904425476),(352,436884902009708561),(353,1126004373065261234),(364,1148557009576493229),(365,103910358917182),(366,139104932913368),(367,12953559214),(368,633901773896676370963838394561),(371,16980091054),(374,127008962420909),(375,633901471001080129458791751865),(376,1153060607593291949),(377,1153060605781328017),(379,140754602811564),(393,68725651234869),(395,69825297276990),(397,14462814863972964352041),(398,1121531562716307637),(408,140204578554060),(409,9445746397715736731841),(415,4575080794194580906006),(416,490947339595644932),(418,139103657795686),(419,17114325164),(420,6308945939),(422,1031446924644491461),(424,1031444175261311109),(429,631423777755140872551546732710),(430,6912925703),(431,1824005133320118278),(433,38388006931717495716503634),(435,74357129229057803783684231),(443,224306412503116),(445,9445872513899338350798),(450,53332622811168),(452,69823015378970),(455,495453140527947798),(459,9003056068993060839629),(463,1135037413527888044),(464,2140043014223769698320),(465,4686036001857030864941),(467,1121523315305259177),(469,69827377635407),(475,141295700901952),(477,14967087313),(478,40878710352803455911414989684697776276),(479,574473393843658247406673633301),(480,9335065933273479381197),(482,15436669071),(483,70126220951342823417462991),(484,454914145603985449),(485,9408807865323961450646),(486,127008023109777),(490,4021840612566875078672),(493,123709689569425),(496,9372080965826292457557),(497,68725852823612),(499,74357940935341591244529842),(503,25692736087560076143017988),(504,37782326446714477592543252),(506,14351972260597132320786),(509,139104663568484),(511,1040453574210543748),(512,609140252142259762632718696595),(513,69822545518633),(516,140752589643984),(517,572025876515348512),(520,30226540096645993136242764),(523,4787215711312250152694669966196900),(524,1121517267924459716),(525,990910679573102740),(527,73752998423698609201070285),(528,140203236532443),(529,9261364524272049627284),(531,9187523510828995977303),(532,6936754982421592703109),(533,9408961008055076266199),(537,5839142982),(538,69825297104947),(539,53332421550148),(541,126459139006569),(543,999917878962077846),(545,631423777459952433327488295118),(546,1148557008771539137),(553,761165517469425729),(559,572024229395554366),(561,139103590424753),(562,9076811516241478590662),(563,119860794851473),(564,75264155698218545339392178),(565,1148544913942167745),(566,9187519006129992007815),(567,1148555359436914881),(568,1139547610023649464),(569,1139528917520515253),(570,17114833111),(580,1567320846489067604),(581,563017030409134125),(582,1103503968993730758),(583,604184865318429938478315118741),(584,123709890928846),(585,1153060607929049209),(587,31131979916104222539661316),(589,140204712845519),(590,8302007727800557142149),(594,302088200883787143912926838834),(596,139101174472756),(599,1153060609606852813),(600,851230912812589076),(602,8560329703775375007879),(607,9187491980683735875782),(608,2140020493476518051844),(610,9445881507354093674656),(611,866596112242166784197556568142),(612,9076811514592278274183),(614,3726679202636423757844),(618,986405429000274068),(619,14646976032443782733845),(627,9187523510821009760319),(632,1121517267924459668),(637,9187491979584291397839),(638,56630687735849),(639,77380034168461628520775712),(640,123709488275664),(641,8449599695888791928980),(643,9445746397715736666272),(644,1153061699789250623),(646,1139536064413335652),(651,990910129817288885),(652,3726688205987186515988),(654,495453140528439343),(655,490925348289355796),(657,3984965149814423953453),(658,1139547610292060348),(659,9408979023550479794357),(660,1139547610023633080),(661,9335151500565344141472),(662,139102516609205),(665,1062977070777794724),(668,1139537163924217958),(670,6308978775),(671,571992889958408224),(672,1153061708849963198),(677,98531513050719486512644174),(678,74357129228999522687541286),(679,77380661294670157846200361),(680,140204444541154),(681,990909028627644563),(682,1099008066954502308),(685,1071984270166769830),(686,9002857885867424759941),(687,1139534415213011077),(704,1139533865389334624),(707,572025878663061551),(709,4575283477618826264620),(711,69826370846779),(718,1842020079102066708),(720,8449626711987857039533),(721,74357719601440902301991080),(722,3320765255823652986886),(726,1148544913472233662),(736,126451958227045),(737,46733606740021),(739,1031444175731146949),(742,76472860125378542785101984),(745,74357977846845786507894990),(761,8117526762517664243845),(763,9335178530961013309619),(767,9408839381174900383916),(792,32988906004525),(793,1139547610023682263),(798,9187519003930834501800),(799,17593729712135),(802,9150598488138068787264),(806,35737282281494),(813,7674638263316085088398),(815,140754602934447),(816,1837537925454864445),(817,9335083933376794034340),(821,15089999637986056552494),(823,218258896773124),(827,1153060608667254972),(829,46733271146546),(831,1139538264443338916),(832,9445795929614452318384),(840,1153061708313116862),(841,1153058409375523029),(843,139103724937380),(845,887265758219247657),(846,1148557008100360373),(849,1026874047126208553),(854,1153061709051388094),(855,9002984002601856123013),(860,68913383840948738905874473),(861,75263934305763913476087968),(864,92368640589844),(865,47834460635158),(866,216055242866692),(867,1153060605781205159),(868,136904701386933),(869,213858904293420),(870,222652312633348),(871,224851335888900),(872,81919790981188),(874,3252489),(875,3350793),(876,1148557009174143191),(877,9334899274795613192337),(878,1139540463198052540),(879,3285261),(880,932341890627543180),(881,4161232934),(882,1819489987679658030),(883,3350799),(884,68725584339004),(885,1819489987478298665),(886,563003285440168001),(887,571992890025566240),(889,3350811),(890,3318049),(891,3350817),(893,3252517),(894,4685932413567103205380),(895,459414994304696340),(896,55529364168745),(897,3186983),(898,572024227247915055),(899,68723839246356),(900,9408884439714182652111),(901,544994935452770372),(902,216057927548972),(903,2147663877),(904,562985691710398505),(905,77380661420849020725223623),(906,222105241501740),(907,224854020571180),(909,1764730585858829741031511661101060),(910,140204712566957),(911,3285297),(913,1121523309331882071),(915,571991791386394668),(917,53332153114644),(918,9335065917328211648672),(919,562985690569449504),(920,3187007),(925,9408695258289840373905),(926,8486529150702231920681),(928,3219781),(929,74659729681894428019957924),(930,468400752277372945),(931,1824012829767278596),(932,17114587340),(934,3252551),(935,3285319),(936,1121523315909525685),(937,69827377619015),(938,220458121805900),(939,222657145061452),(940,217709342736460),(941,14647120165776485146642),(942,14757823148216879308818),(943,15052948535398095282194),(944,9076820523440733208726),(945,68723839295520),(946,9408947493957323702462),(947,14610384306913283522592),(948,3318097),(949,73752887684684622807072900),(950,224307217989731),(951,1148557008301646014),(952,563016479982411861),(953,9335151509363248971948),(954,37781182604447477131264004),(956,3318109),(958,563007134804648013),(959,5838782483),(961,3318111),(962,92365755424821),(963,51682885386247),(964,3252585),(965,3984965149811403989012),(966,3984965149812410720297),(968,56628405936150),(970,1148553159809441964),(973,125352446599209),(975,1121527164602982598),(976,18135842856281025699545094),(979,140203236565127),(980,53330676531260),(981,562979093835259945),(982,224853684822022),(983,1121522216464916676),(984,16980287681),(990,3837197513300155637798),(991,15053106167432971141196),(992,3394583758416938008596),(995,8412679167448890220630),(997,609138439122582330599483769000),(998,2398355986297531924502),(999,1121523316177797284),(1000,626471413061253009550160543838),(1001,563005483121025065),(1002,1121523309264773215),(1004,1121530463137833176),(1005,563017030140862524),(1006,25994783133577488414113798),(1007,4021822604766240997454),(1008,3542202753600629358668),(1009,19647295310230786880356356),(1010,1153060608197533870),(1011,69826370871318),(1018,1098999269854716051),(1020,140204712960188),(1040,1148541614467752086),(1041,936843840987472014),(1057,1139548160517644476),(1058,46732801212438),(1059,101167217877125),(1060,846777897163497605),(1061,69827377741886),(1062,51682885672982),(1063,563009333223923780),(1064,5704745013),(1065,468430990793318422),(1066,923346238124015764),(1067,1148553160883183793),(1068,1071984270166614182),(1069,5838733332),(1070,1153061708313116883),(1071,563017030140936269),(1072,562985691710447648),(1073,468430990793490473),(1074,51682885484566),(1075,1121518367436087445),(1076,563000534983155732),(1077,28715308972093318854197292),(1078,4161183766),(1079,75264155684654959563284521),(1080,50583239294995),(1081,9408839395470833500310),(1082,1008923970718285894),(1083,9408884439714115485872),(1084,1139547610292060344),(1085,12953575596),(1086,495453140528439366),(1088,1116981226327769152),(1090,123709689569484),(1092,126457864577158),(1093,563000536660934676),(1094,9445746394417134698689),(1095,9445854497302006997205),(1096,9445746394417134674080),(1097,1139538264174731440),(1098,38387195225429858958237718),(1099,9445746396066469290144),(1100,69827176415297),(1101,222656809050118),(1102,106115355779241),(1103,3557064724),(1104,1153060608197492924),(1105,1153060608666992819),(1106,139104663568468),(1108,1121514519011033236),(1109,3320765255823988736044),(1110,1008905279020638229),(1111,16712114228),(1112,1098981675520925843),(1113,117110136283270),(1116,9445872513898734166197),(1117,216057591799814),(1118,3136320334185749331972),(1119,14315123785353289572356),(1120,139105066664108),(1121,105015239254048),(1122,314467298934528102058531487764),(1123,121510666346702),(1124,14832804046),(1125,105015844151461),(1126,1153060607593390268),(1127,140754468577468),(1128,1153027620231151761),(1129,1121531562716569813),(1130,9445854497302006636713),(1131,137453853434069),(1132,8523409190731657134287),(1133,69825498669118),(1134,1139534415481462938),(1136,16980353230),(1137,17114456257),(1139,9445872514449094074537),(1140,140204712845493),(1141,127007486173270),(1144,454896551270359060),(1145,59927746158624),(1146,4026966036),(1147,139103590686901),(1148,4649007398023202455628),(1149,69827377725500),(1150,69823350833184),(1151,69823350849574),(1152,130300517253180),(1153,572025878327337013),(1154,1044961022799421613),(1155,8301904132363603280032),(1156,633897239760711477156027613318),(1157,1099008066954502340),(1159,1139547610493419735),(1160,1148541614937571473),(1161,4095636601008770613294),(1162,9002984003701568995476),(1163,56631627472937),(1164,1148554810553598168),(1165,1837515932202229766),(1166,1153052362061488304),(1167,19647369079192684954189840),(1168,9445881522749001547998),(1169,12953575613),(1170,31133160660864922755940356),(1171,2140029502323630850052),(1172,139100905971886),(1173,12396648917279309037584),(1174,4026966052),(1175,136904567431383),(1176,16980336855),(1177,4161183782),(1178,4575283464424686755886),(1179,130300517498972),(1180,1148554809748152533),(1181,1121530462735098025),(1182,563003285440143392),(1183,3800484171886811750438),(1184,69823350874150),(1185,3557081110),(1186,9445602263833211363488),(1187,1121523864994226360),(1188,8523227183),(1189,563000536660975669),(1190,9445881521099734106327),(1191,53332622934081),(1193,2129868435642554380353053873291268),(1195,16711950551),(1196,6308945990),(1197,69825498636358),(1198,1153052362061512877),(1199,8523404687681584226503),(1200,91880170278820815613009925),(1201,9445602264932790157472),(1202,633901471001066607665733009607),(1203,1139547611433050296),(1204,1153058408234655928),(1205,17114521793),(1206,563009333223759925),(1207,17181450424),(1208,140750441873584),(1209,140204578291884),(1211,69827377856604),(1213,1148539963320828054),(1214,68725181521973),(1215,572013781887393833),(1216,122610378350624),(1217,1148557009174118615),(1218,47833453740054),(1219,218254266122244),(1220,544992182982221832),(1221,139104932913336),(1223,140204712829133),(1224,5704687652),(1226,137997098778716),(1228,1148539965200146604),(1229,217707194990636),(1230,57181517258799),(1231,495453140528119846),(1232,563009333223923732),(1233,68726725247027),(1234,1153060608197230779),(1235,12685058222),(1236,1121530463137833144),(1237,68725651431484),(1238,563000536661000252),(1239,1040450275608510599),(1240,130304812507261),(1241,140203236507841),(1242,1121518367771648213),(1243,382843355278901268),(1244,46732801359908),(1245,1040450275608535175),(1246,499956188252192790),(1247,405366852517289988),(1248,1139547611433074872),(1249,47834460594229),(1250,77380587498732848678346920),(1251,5839167558),(1252,1148553160883396798),(1253,986405427121127564),(1254,1652882090032988199),(1255,69827377741889),(1256,9076811514592278274246),(1257,9664012297),(1258,1013402283591524437),(1261,38387490413869084560539692),(1262,1121520016770400425),(1263,9408979023552426205397),(1266,9445746394417134690464),(1267,9445881518900643741918),(1268,9187586560124268249257),(1269,1121523316177961144),(1270,71335183677961896652873934),(1272,126451958226985),(1273,1153060609606852796),(1274,9076843046387410083975),(1275,1139547059529613432),(1276,1022420481855627428),(1277,1153061709118496990),(1278,1022418282630906004),(1279,1040457422433755271),(1280,9445804950009054617776),(1281,309514329667076999896604573728),(1282,9408852906269715611783),(1284,544992186539229222),(1285,8523726907),(1286,9335151506615074267348),(1287,1139534415213011092),(1288,292768064666263573),(1289,10847144909993683369990),(1290,69827377872958),(1291,9445881518899099844780),(1292,4685945929313788010561),(1293,563003284902903825),(1294,37782141979267693518594080),(1295,1153061708849987756),(1296,26642407428),(1297,495453140528414761),(1298,563003286044188704),(1299,56630687809577),(1300,12147925126),(1301,1099004218327802025),(1302,60480052568105),(1303,140199880671404),(1304,4575283472122811891761),(1305,3837206520499141869576),(1306,563017027993190445),(1307,69827377872961),(1308,37782953708079374922121269),(1309,34088216174613),(1310,77380661429843023692267622),(1311,490942942623146004),(1313,224855832395784),(1314,311980235037594164794558038020),(1315,12953534641),(1317,9076798001593969074199),(1319,507923),(1320,572010485097603104),(1321,1153061709319692478),(1322,9445881522747390746814),(1323,9408961001457938341975),(1324,1148540514956067020),(1325,47833453936662),(1326,544992184458616854),(1327,4575080794195117850661),(1328,4575067281746565644332),(1329,140204712845505),(1330,9445881518899099836597),(1331,1824027674583752780),(1332,10805051408),(1333,1783495277937418316),(1335,9003002018649834406069),(1336,69827377872990),(1337,9408974512256620175567),(1339,14967038156),(1340,3136207726600731664390),(1341,563003285574426692),(1342,9445777926760881823889),(1343,1148524020469465248),(1344,1153061709118619823),(1345,123315045737117300424278060),(1346,2361457992901419450412),(1347,6493974569610130817159),(1348,4686035980413802225696),(1349,1062976521022120100),(1350,4648867771589467684908),(1351,4648867771589669011500),(1352,66498890031626629103747220),(1353,68916889244808477129744544),(1354,38388006891177951573426236),(1355,549493036985049138),(1356,309515236103133249541041930284),(1357,68726054076475),(1359,9408965508355497582782),(1360,14429642884),(1361,1153060605781278880),(1362,69827176046639),(1363,46731995906053),(1364,1751935993403359276),(1365,3837386691975785865248),(1366,499956189325934614),(1367,4021840609817492029444),(1368,69826438160422),(1371,140200686092464),(1372,68726255427661),(1373,56629211316271),(1375,31131979902594524645572612),(1377,4575283473772683313201),(1381,55531511914501),(1382,563017030878896181),(1383,30528771529027799841030148),(1384,131407076188294),(1385,9187451443338951557268),(1386,1148557008100319422),(1387,3099287203109908037636),(1391,1153060609606852828),(1393,1139547609419669688),(1396,140204444524728),(1397,68725651284027),(1398,1153060609204125870),(1402,71335183677954199131553924),(1404,4021840609816753848364),(1405,1135029716073300092),(1408,563003285440184340),(1409,906210194384796718875747663942),(1410,3689691126247949647876),(1412,7674638263316085088392),(1413,98964570038337),(1417,140204712976565),(1419,1121526065091354820),(1420,1121527164602982497),(1421,67623992074276),(1425,563003285842878496),(1426,563000535318634528),(1427,52232909922324),(1428,6382978816356022435886),(1433,238718270792957957),(1434,53330676203540),(1438,53881573187643),(1439,67076786634805),(1440,1153061707440578750),(1444,35736879546385),(1445,140754602811582),(1447,9335065929974743187604),(1449,69823350931504),(1452,1121518367436087446),(1453,123709689569486),(1454,990895282047778849),(1456,9445854496202495418584),(1457,69823350931488),(1459,436884902143926289),(1460,1153058410180960472),(1462,9076838537839242788999),(1463,1121530463204942039),(1464,12684271669),(1465,1153045214564942040),(1466,140204444541112),(1469,139104127328388),(1470,5838979125),(1471,5838733320),(1473,8191286718314249896071),(1474,1130525566757953671),(1476,53329065574417),(1478,9445804952206936891567),(1482,69823350849558),(1486,563003285440045109),(1488,140204712960181),(1489,140204712845487),(1491,1117020816129425449),(1492,9445881511201579065520),(1493,609136020754362200886062203014),(1495,9076798003793396162710),(1497,140204712960220),(1498,9076843046387410395302),(1499,1139534415213011140),(1501,1148557009710989502),(1503,77682486997835764396212388),(1504,9335178535360133562461),(1505,10402971780),(1506,562985691710398496),(1508,140199880695953),(1512,1148545463832068262),(1515,1035953266741813289),(1516,1148541612991152304),(1517,139104060408001),(1519,563003285440069692),(1521,563000534513369133),(1522,47834259144711),(1523,69824827367477),(1527,9445881522748867059900),(1529,6308946005),(1530,140204712976574),(1532,9408961009155393257656),(1534,9261373532570748764310),(1535,631423777755100336306609701014),(1537,572025879535558743),(1538,69825498636373),(1540,68726725025851),(1541,1148554259522568404),(1543,9261364524271848161428),(1548,53330676514864),(1550,116561924366501),(1553,16980222145),(1554,9445881518899099844731),(1555,1148524020201070752),(1556,55528894308372),(1557,1837521980522930254),(1560,56631627259945),(1561,4501505510174120886311),(1562,454892702778163205),(1567,633901773675279411084690686116),(1571,5839044627),(1573,4094124070),(1575,5838635016),(1578,563017029335531597),(1579,722988418703555085364703068164),(1580,14315123789751604518916),(1581,6308945958),(1582,1139534415548506272),(1584,9408852905719624155286),(1585,1153045214564819104),(1587,9335065917328815685792),(1588,77379997225459182223335584),(1589,35738154803217),(1591,69826370846742),(1596,30829305680793252013326340),(1597,1475820599486753849348),(1598,136905774579814),(1601,495453140527923222),(1602,69825901010991),(1606,38388006877664403509452853),(1608,1648378493358686257),(1610,572025878663061566),(1612,12818505781),(1613,140203236565158),(1614,9076870068535266394247),(1617,56629010014249),(1619,46732801130504),(1624,68723436593172),(1628,4095636594410358423596),(1629,116561924366485),(1632,69825498636353),(1633,53330676531248),(1635,5839044670),(1637,4685941425714160476201),(1638,1112492474403037348),(1640,562985691710398512),(1641,1842007985816510510),(1643,31131795439656287464644612),(1644,4685941425713019625513),(1645,68726725238869),(1646,56629009915926),(1647,90713736257586),(1649,69826371108929),(1650,454896551270432809),(1651,68723839246372),(1653,116004651442196),(1655,31131979916107522685370389),(1656,261234070107906052),(1659,68723436593188),(1660,572024229798355023),(1661,122408203811973330150506500),(1662,68725584339012),(1663,103912372183072),(1664,218255205761028),(1670,68726724976693),(1671,563003284097843253),(1672,5838544903),(1673,1819524072808636460),(1674,563017029469773901),(1675,139104060448961),(1676,11207688214),(1679,554003234286264358),(1680,240189082819664412155060797484),(1682,468430992672546863),(1685,468412297619251205),(1688,52232909922372),(1691,441403896880578610),(1693,572025877991931983),(1694,74357498236005666696560809),(1695,139103322218702),(1697,292763115857453076),(1699,16980353120),(1701,15101305038),(1702,69823350874134),(1703,69827176546369),(1705,563009333223735334),(1709,1153061709118496958),(1710,110016861721360227189096492),(1713,222105711403052),(1714,37782363340203724858834988),(1715,9408974510600371904551),(1716,12027628455864977121286),(1720,68726724984883),(1721,4648867771589668995111),(1722,311987186397950437611635310614),(1729,53332153114677),(1735,55531041890345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754766 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c1ce89f50121 0x1dac20d83bd0c0e 0x1eec00380d30286 0x20643f780e11692) (w 0xa6c06683a70f92 0x18542b986250c76 0xe9c21387c6800f 0x26ec2b980070123)) (q (w 0x9ec5df4007819a 0x185431d8b61083a 0x11b21abc50f0c4a 0x1f3a1b6c5b50b8e) (w 0xdb21dec41b04f6 0x1c3cf835707f2 0xef2003c0cd0ae6 0x1f1a1b6c9eb0b8e))) (q (q (w 0xfe41b688750866 0xd64066836b06d2 0xda61d383e9000e 0xdac2b980910ffd) (w 0x1562048c0cd000e 0x244287857106ae 0x334003804d06d2 0x353c3f640078c4a)) (q (w 0x1f64003404d8c86 0x2062003c7d70c2a 0x9d423440918f8e 0x17142aa89ed03b2) (w 0x143c2b986150b6e 0xe7c3e540cd85da 0x155c2d183b903a6 0xb456942758b6a)))) (q (q (q (w 0x182430382850ed6 0xdfc47d82c504ea 0x15cc1d38477100e 0x2da434f88090c4a) (w 0x16d406642758c2a 0x18ec13a87ff1632 0x1854312857316d2 0x34c24c84ab0ea2)) (q (w 0x1e3eb8007095a 0x3360bd83510f9d 0x1f5c04882870ffd 0x9d61d887e08123) (w 0x1ffc002c0050f85 0xc7431e8091084a 0x20241d386250ae6 0x1f5c30a8b690d3e))) (q (q (w 0x15540bd83fe8123 0x18545b48b190b8a 0x2d243dd43518966 0x9c01180d70126) (w 0x1f3c5d785cf0ba2 0xffc0bd80cd0a62 0x1f2425980af0a1e 0xc7431e83510fde)) (q (w 0x2da41d386250ae6 0x273c3f740938c2a 0xc7416e863d100e 0x20241d386250ae6) (w 0x24c30a8b690d3e 0x1fdc5ae8a24819b 0xe640138ce30fd6 0x5ec13d827906aa))))) (q (q (q (q (w 0x169c2e28b170aaa 0xb7404980cd1632 0x18942b9831d0c76 0x18545b4869f1012) (w 0x2c642d3804c8127 0x1a7c404831d050e 0x15cc312861516d2 0x1f5c0488093100e)) (q (w 0x2ca026c2dd000e 0x271c1ac879f091e 0x24c0268819101a 0x2da431d80910a1e) (w 0x1c2b9831d0c7a 0x1f5c30a8625074e 0x154451b8808800f 0x11343ff404d8b4e))) (q (q (w 0x249a049c0070123 0x14fc5278037154e 0x156a059c3070816 0xd6418385a71a32) (w 0x33632189c71a9e 0x9e60498451000d 0x26a414e80cd13a9 0x3843eb86150ae6)) (q (w 0x9ee0c18bd0819b 0x3363fe80cd0fd1 0x201c18ec0010ff9 0x24c13c80cd06a3) (w 0xc1c35688088127 0x24c3fd40cd85fe 0x24c22787fe8127 0x269c3eb4093800e)))) (q (q (q (w 0x1f5c364809284f3 0xa1c52b88088127 0x24c3fd844b0ffa 0x1f5a143c0070ae6) (w 0x2302002c093000a 0x2c64176823d0b6e 0x1aac14e80050a1e 0x1f5c00085731316)) (q (w 0x2c6211ec2870126 0x253a026c50f009a 0x201c2408c050faa 0xd5e0498287047a) (w 0x8f4403804d0009 0x2a002c3570126 0x12cc42488b1096a 0x202447d84f5058a))) (q (q (w 0x1144002829d16ea 0x1f5c30a813d0ae6 0x8f4403848109d2 0x24c1438007080a) (w 0x1ff2002c1e90fd2 0x3ac68040078896 0x1fea026c037154e 0x1d840464093800e)) (q (w 0xdfc4af85b509c6 0x35c1628931119e 0x1fa409e884504da 0x18942b981e90d56) (w 0x24c061800704ae 0x1ffc00282690152 0x9a432e8081089a 0x1002003c2dd000a)))))) (q (q (q (q (q (w 0x1fa2046cd3d04ca 0x22435740a983d2 0x2261fb844b0c26 0x1dac06589af0015) (w 0x2241fb844b0c26 0x1e0038806847b 0x21b20bac175177d 0x2e743f442659442)) (q (w 0x1fd2143c007000a 0x27fc00580ab118e 0x15c44f583c70542 0xfdc044823d0a1e) (w 0x9a43f586130896 0x14c2055c287000a 0x18440ba423d99be 0x5d4066832a82eb))) (q (q (w 0x143c00282cf027a 0x232066cb190ae2 0x143c0578a2b0b26 0x2c2b886110c4a) (w 0x95c066823d13fe 0x1c00280ab059e 0x2362b8850f0c22 0xa844a3886f0f89)) (q (w 0x9a42878571011a 0x2ac1438007000a 0x3366878004811b 0x1f14066857709cd) (w 0x336002880f0fa6 0x9b405b80890ed5 0x334309844b07ee 0xa1c05582cf011a)))) (q (q (q (w 0x7a4002800704ae 0x23646a58b72800f 0x1f6435b85f509a6 0x1ff400387ff089a) (w 0x4f41678b62800f 0x23605c80f48113 0x199a055c723000d 0x266a041c2d30106)) (q (w 0x95c3d588f509ae 0x223c4e187fa819b 0x1ffc3f485730d6e 0x1431280ab03d2) (w 0x1ab2055c809000e 0x2ac002869f1932 0x223c3fd4005800e 0x1fa2003c6a10c46))) (q (q (w 0x7a400380ab9386 0x1a8431188d50fae 0x1f5c4be80a8800f 0x5d6350862311aa) (w 0x8f63078b6f0ff9 0x8f440381750ff5 0x1a84311888f000e 0x123438985d2800f)) (q (w 0x1a0bac4d10be2 0xa743eb40078afe 0xa1e269881a847b 0x27743fe829d1615) (w 0x1adc2bf844f0d26 0x7a43f480071012 0x270c26987fc85bb 0x1fa44ee829d0fae))))) (q (q (q (q (w 0xd5e16e87fb03d2 0xfac2298363100d 0xd5c22687fd0002 0x20243f482dd0ff6) (w 0x1425981e91006 0x286422942dd800e 0x1440181e90fd2 0x113c3fd844d0ffa)) (q (w 0x1f5a1abc0071012 0x2ae14e829f0156 0xd8e3fd835713ba 0x174c1bc83d912c9) (w 0x15fc49d890f091a 0xd8c3fe86270d6e 0x144c1ab82dd000a 0xd8e1ab89dc85bb))) (q (q (w 0xd8c055892f0ff9 0x2ae3fd82dd1002 0x184c49d8b7d0ff9 0xc1c14e87d70156) (w 0x1c404829f0fd2 0x2aa2003c35713ba 0x189c4e840ab8602 0xff426e8106853b)) (q (w 0xa7e47487d6820f 0x10aa16ec2eb0fad 0x188c002844d02ea 0xd8e14d8c2686af) (w 0xb0a14dc29b0fad 0xb0e17582610622 0x24da188c4ab0831 0xda634585db0c82)))) (q (q (q (w 0xb1417588510fad 0x4be080812e85d7 0x3454332851b0821 0x254c14a436d87d6) (w 0x1b0c00e836d0bca 0x1bc53d872b01c6 0x15743eb40e38902 0xde65238ab686db)) (q (w 0x29e21d3c5f1181d 0x26e21dec1910326 0x30c2f485e70a32 0x23c0218888878f) (w 0x10e1e280690cb6 0xdfa034ca891a25 0x19c146834f1396 0x1f5a047c1431192))) (q (q (w 0x34c3eb422d845a 0xa361ef83c081a7 0xd3e2dd8b8d0d19 0x21a21e0c4e5143d) (w 0x136c22143f9859e 0x98c3eb440186fa 0x104623d84f484c7 0x107a20dc69f1695)) (q (w 0x1acc178441f8c3a 0x109e43d8c6685e3 0xcbc56681dd1635 0xb9a215c2cd11e6) (w 0xdfc467806b012a 0xf943588c5d0812 0x1f5a04ac4a70296 0x5dc3eb414b85ea))))))) (q (q (q (q (q (q (w 0x5b60b687d682ef 0x1f5a13fc27f0fad 0x211c3eb42838506 0xa0614087d685eb) (w 0x1f5a174c2e90fad 0x9f43eb4285850a 0x33e06787d684fb 0x1f5a064c0c90fad)) (q (w 0x18843eb44098c36 0x114e30f87d68887 0x1f5a14cc2990fad 0x9843eb417182e2) (w 0xb8e17187d684c3 0x1f5a172c2e50fad 0x5e43eb417382e6 0x5ee0bd87d682f3))) (q (q (w 0xa82152c2690549 0x9a415142a184d2 0x5f6134817c8547 0x1f5a17ec26905f9) (w 0x24a43eb42f985f2 0x11b64fc87d688d3 0x1f5a246c9fd0fad 0x1c743eb40b5816a)) (q (w 0x12d628b87d6891f 0x1f5a26eca930fad 0x149c3eb44e394ca 0x13be61387d689cf) (w 0x1f5a28bc8b90fad 0x2f243eb45199742 0x149e47b87d68a37 0x1f5a2a8c8b30fad)))) (q (q (q (w 0x9a4456455b999a 0x15c62ff87d68abb 0x1f5a2b9c69d0fad 0x1cb43eb4577945e) (w 0x173e3a187d68b47 0x1f5a296c52d0fad 0x2c4c3eb4025804a 0x105e20b87d68ba3)) (q (w 0x1f5a08dc11b0fad 0x16843eb40d581aa 0x17d648287d68b43 0x1f5a056c0ad0fad) (w 0x28a43eb447388e6 0x18564e287d68bff 0x1f5a040c2690101 0xbb43eb40218042))) (q (q (w 0xbb653787d684d3 0x1f5a1b1c3630fad 0x444db42c38586 0x14408461b8026) (w 0x68c152461f9026 0x1a1413a884a8c43 0x288407b42758c86 0xde64bd83788c4b)) (q (w 0x33c231ecb270fc1 0x196e12b82950806 0x164c2ef83930a65 0x1a8605f8b328d3b) (w 0x55c499830b0cb5 0x440e415b82b6 0x984306461f8c3e 0xb8c142460d8cae))))) (q (q (q (q (w 0x123429a465b84c2 0x29c025800a891b 0x18ac1fb855f169e 0x12e224882109a2) (w 0x2442053c2c90cd5 0x318a24ac4cb092a 0x2ac464144cb828e 0x784291466b8316)) (q (w 0x195426d868a83c3 0x99c04345238c56 0x32ec1424087902e 0x27cc33183990c0a) (w 0x114c25486b31142 0x157c5bd8bb684cf 0x4403455f8dba 0x105408a83f08cc7))) (q (q (w 0xfc2345c6430902 0x521f8c9a1147e 0x5611a807707a6 0x336a03bc38d0b19) (w 0x2a8a1b9c373155e 0x95414146ad8d66 0x1b0e05588be8d5f 0xfe416783bf17bd)) (q (w 0x83c49943bf8902 0x57403b43f98416 0x1de0e68cf71a1a 0x1b262ca81790a65) (w 0x316c4ad88950df9 0x1b7605f84bb01c2 0x19ae07085690cd5 0x14ca2fdc5fb0ec9)))) (q (q (q (w 0x1543d646fd9202 0x335c137459d8b3a 0x2ab46a74713834e 0x1c7632180e1060e) (w 0xdfa034c0690655 0x17bc2e9441f883e 0x1c8e3528b408ba7 0xa1229ec53d1225)) (q (w 0xa120bbc14b02ee 0x19c370472d82f2 0x29c11746e18a36 0x104625b8410845f) (w 0x9623a1c3f90d09 0x19ec17c4259858e 0x1a0c3e885e5058a 0x1d461d48a828d07))) (q (q (w 0x113414e84c906dd 0x1d2c2a5429d8c4e 0x163c342870d0bc2 0x2a940ff8d1e86df) (w 0x141be829c8993 0xdf62d58a14853b 0xaac14b818f1509 0xec436418f81ba)) (q (w 0xe6408b403b9266 0xbe42924117804e 0x10541c187c08557 0x163e36882848707) (w 0xb3c4b68a3917bd 0x2dc14246d18902 0xf0417382d88e97 0x38a16cc62b1746)))))) (q (q (q (q (q (w 0x198c070884d0972 0x1d8625188cc81c7 0x1d960a6849f18b9 0x1dae3b281e913ed) (w 0xee423b8ceb097d 0x133c0a6888d0d76 0xb8225fc0c3089a 0xf642c882e191ce)) (q (w 0x1aee35a892f054a 0x1aec23888810d59 0xfec18f84e90ed6 0x203c25f883087f7) (w 0x1d9435a83fb0a1a 0x1fec003878487f7 0x1e3b283fb100a 0x1b1c152889d0261))) (q (q (w 0x14142cf81d7062a 0x129c68b87e501fe 0xa9207fc6170d6a 0xf64356859105c2) (w 0x2802098c6170d6a 0x158c21d810b0b6a 0x44422e8b3e8217 0x5945678521080e)) (q (w 0x3742c18801078e 0x13a419f8d1701fe 0xc74267862f074a 0x53444f825704da) (w 0x1d943fd80c3000e 0x4c207fc65d063e 0x1ad4085862f029a 0x109a003c00701fe)))) (q (q (q (w 0x3fe0038d3f05e2 0x3fc356824f0549 0x7a418f84e91102 0x308c249837e81ff) (w 0x1e07f80070d6a 0x3fe2518c690ced 0x168c30a829b0041 0x1c25486b5029a)) (q (w 0x168a010c7fb093e 0x111a085c007029a 0xee41bf41119542 0x134c07f8505088e) (w 0x9405b86c101ae 0x133c2cb837e804b 0x54c01283db0a0a 0x180c2fc84a90cee))) (q (q (w 0x164435a85170ca2 0x1ad408584a70cee 0x8418e80070952 0x8604a87b6800f) (w 0x1d0a012c62b0781 0x3440474095861a 0x3fe23b8368811f 0x4d2085c4811341)) (q (w 0x284a098c0d901ba 0x4c44a18ca70066 0x4d60b486f90e06 0x85208bc1170241) (w 0x95c09a416587fa 0x15e43558c3e826b 0x1aac0c041698b22 0x29c55286ee83af))))) (q (q (q (q (w 0x10443ab837700d2 0x1a6321813f1436 0x9f20e4c1c90f85 0x315454c421585ba) (w 0x93e12787c2854b 0xa0a0b9c1730f85 0x6c0d9426384c6 0xcfe53d866285c3)) (q (w 0x90428d8b090aed 0x17c430282808483 0xf064f487c286d3 0x20921edc57f0f85) (w 0x180423743fb8e02 0x26ca1fec4e10e12 0x60c4c2440789ca 0x3842ab855906b2))) (q (q (w 0x9ee1ac827a8823 0x17ec17f8cc7052e 0x18a42d980e10822 0x1a34461891c8823) (w 0x11762a88284884f 0x11c6327862b1299 0x3ec06c80dd18f5 0x8ac38b449381ea)) (q (w 0x334c195832f0606 0x9240fd43038a7e 0x128e1d88cb8893f 0x179421a84bf9a9e) (w 0x11f42428274886b 0x138609e87ba899f 0x4562c281150e15 0x1a8a28bc6b10ec1)))) (q (q (q (w 0x1964083457f9862 0x161629c861e820f 0x1312270c13909c1 0x110c17644c58d4a) (w 0x1006315840085db 0x28322cfcd150cc5 0xbec36d45a38c2e 0x11e2db804685f7)) (q (w 0x1472246c4530919 0x1dc4331451d8b56 0x43e491810e8b6b 0x13220bac62b02e9) (w 0x110c22e4205840a 0x13262b28b0288bb 0x53a2fdc6430e09 0xcd417741498292))) (q (q (w 0xbbe060861a829f 0x1f0a01ac50b0069 0x9143e142438486 0x5b60b687c2848b) (w 0x1f0a11cc2390f85 0x15f43e1424d849a 0x15ee2bd87c28afb 0x1f0a2bac5750f85)) (q (w 0x9443e142998532 0x8ee11d87c284a3 0x1f0a0dec1bd0f85 0x17c3e1406180c2) (w 0x5c60b887c280bf 0x1f0a0cbc1970f85 0x66c3e141998332 0x5be0b787c28337)))))))) (q (q (q (q (q (q (q (w 0x1f0a0dfc1bf0f85 0x7143e1423d847a 0x71e0e387c2838b 0x5fa0cfc1a3033d) (w 0x68c0be417f8346 0xa9e0d182a682fb 0x2320d1c1a30541 0x93c4b8408d81b2)) (q (w 0xcb43e6832a8543 0x186e2c189a28c2b 0x14d622981730a69 0x67a30fc2c51259) (w 0x134c19942198432 0x1ab63118bf88d1b 0x261c37580770ecd 0x1e643d080b90d9a))) (q (q (w 0xb3c2ce805500b2 0x4f43b18a1c80b3 0xe8655283a08b3b 0xa5c12e820b0869) (w 0xf8c50142938526 0x1d9a1f1c4f90752 0x10d601a81cf130e 0x14f235ac3e309e9)) (q (w 0x300c4ad885f075e 0x14f632184bb0b0e 0xc1c6a7848b0525 0x4413742938c86) (w 0x71a07bc0bf01ee 0xa12245c24502de 0x67c2ba45878886 0x16cc30085570ac2)))) (q (q (q (w 0x33c0bb455793f6 0x10a20bbc6050be2 0x49c1a381290296 0x21c43664129819e) (w 0xa6419c44299136 0x13dc25e8c2a8d77 0x8ec0ec46c189f2 0x58445046c7848a)) (q (w 0x1bbe240896c8db7 0x141c4f2829d06fd 0x13ea283c44d0d6e 0x134c40544fb889a) (w 0x85606982148e03 0x38421985451285 0xf43fd44338bce 0x179e01487fa8a8b))) (q (q (w 0x2452381c2ff0405 0x68c1ed470586a6 0x1d0e4878ae30e17 0x20ac162815502d1) (w 0x95c383826d04de 0x7444f41698c22 0xeb42164761803e 0x358c371442d885e)) (q (w 0x2702371c22b0dd6 0x17c543476587b6 0x1ab61ed86ac8ed7 0x21aa1bec30906f9) (w 0x1a1443e8a711a4a 0x1dc6321850b13b6 0x20b43f78407104d 0xee61dc8680880f))))) (q (q (q (q (w 0x1b12340c3190d75 0x1e7409b870f006e 0xbfc42b85b1067a 0x169c1d7820f04be) (w 0x29741c78295052e 0xa7c2c0420f8316 0xe541a7425f9056 0x165c5f7867108d2)) (q (w 0x209a1a7c4090c9e 0x29544fd82ff1946 0xe56327858109b6 0x233c25782c507f5) (w 0x193c12f839506fe 0x97e41585810936 0x2eca173c5bb05cd 0x11c21cac49b11c2))) (q (q (w 0x5b40e443fb8b66 0x12be0cb804103b2 0x2ed22d8cafb1365 0x19ca338c5750332) (w 0x267a339c4090952 0x224c60e47858316 0x1804363852f0cfe 0x16444508adf0576)) (q (w 0x5f215dc57b0c2e 0x5cc299402d805a 0x28145d5417d8af6 0x279a30bc62b09a2) (w 0x164c0be45ef8bde 0x2734264479f8b8e 0x84a264ca0910fa 0x84e2d9887712ba)))) (q (q (q (w 0x185a1ccc3990a09 0x112423286910786 0x318a1e1c4d107ee 0x2174630461782a6) (w 0xa5c1ac85a701ae 0x13440c5854f0f0a 0x1ede0a989628f43 0x2212257c4af0389)) (q (w 0x15d4127819d123a 0x31823ddc5b30842 0x18a42ab85610092 0x27ec30085b310ba) (w 0x166c2ed404989a2 0x27941bf455787be 0x1a322b0c891112e 0x11242b0468d8892))) (q (q (w 0x66402389088ac3 0x11e28785750b6e 0x6660b785951515 0x11e12780470f6d) (w 0x86c42282cd043d 0x2aec428813d0b86 0xd1a3dbc2571006 0x2b4421e40438086)) (q (w 0x1a3c3488603170a 0x120435a443d8c56 0xd3c1bf4603859e 0x18ac24d84010d6b) (w 0x1edc3fe87c38d32 0x1ede037862f08ae 0x2aec084c109043d 0x30c2e188450436)))))) (q (q (q (q (q (w 0x180e12b86031072 0x2ec06084350681 0x23e43e08cfd19b6 0x13e427a83a91006) (w 0x1204037893d164a 0xd1c2e28a9e8f8b 0x5f43648601004a 0x5f62bd84e50a6a)) (q (w 0x105416280b7022d 0x12041a1802717be 0x201c09e87c4822f 0xdea29ac7b70cfa) (w 0x10ec32786990936 0x201c33187fd0802 0xdee21d8563077e 0x182c303802b0509))) (q (q (w 0x1c5c32680d70882 0xea41f18a83058a 0x24f459284f90966 0x1204575845309ea) (w 0x4dc08b817c850b 0x18ac3e18807050a 0xdec0b985c10ac6 0x45e21d862f08ae)) (q (w 0x7fc14883d51345 0x1c5c182832d0452 0x2c9427c83a91506 0x120457584f5127a) (w 0x45c18e8807027a 0x34da08bc5350b82 0x45c3fd41ff88b6 0x33ec24b41178fd2)))) (q (q (q (w 0xcac1808d630d86 0x8a667382cf0856 0xa5a08bc1170ffd 0x34fa142c0ed077a) (w 0x19da0fbc1f70516 0x1a9424d85991a7e 0x76415e88dc863b 0x145c18e85bb06fe)) (q (w 0xc763b786d90936 0xb1408b837b900e 0x45c01e87fd10a2 0xa7c40343bd92fa) (w 0x1f41bf429f877a 0x2ea21dfc823077b 0x5cc34e837f07b2 0x5921eac6a50af6))) (q (q (w 0x3fc26241658caa 0x5941bf83d90b72 0x134435281470996 0x9412280ff8c56) (w 0xa7c08b86a502cb 0xa7e08b862f1816 0x7da1f1c5ff04f9 0x7de31584d10d4a)) (q (w 0xb9e36c82e70639 0x1a9417381651029 0x18bc605829f022e 0x10f208bc7e9022e) (w 0x18bc22b831909ca 0x30920b2c1170d4e 0xa7e16286690632 0x2f62173c59515e9))))) (q (q (q (q (w 0x1a0218ec851058a 0x45c12786a905d2 0x13441278999063a 0x21a0b2c11702ca) (w 0x59408b862b0cfa 0x30c39587fe810f 0x5963fd80870ffa 0x59418ec5450ff9)) (q (w 0x1445bf4165810e 0x5cc27781c9026e 0x1ff403785630876 0x59414c8087049e) (w 0xfc2043c7fb022e 0x3d208bc25717c6 0x126c69f4165851e 0x358c1af84c8851f))) (q (q (w 0xd7e3d48c6b0602 0x1ea41af81e1123d 0x18242c741e1865e 0x114c29985310686) (w 0x2c021f8c58306bf 0x1bf2200c4811356 0x38a21ec9ad0686 0x1fc11040e38b6a)) (q (w 0x2c2dd823b032e 0x5b40b88577068e 0xd40e781e0832f 0x78609e850b1556) (w 0xb24053891b0991 0xfc2053c1e105a2 0xfa459f43f1858a 0x374367866110e6)))) (q (q (q (w 0x2cd404684cd01ae 0x236061867d027a 0x266a006c00d023d 0x168c5d9444182ca) (w 0x11c634c8470892f 0x11c44158afb0119 0x21440068135078e 0x25f42d9853b0cfa)) (q (w 0x36043862f08ae 0x19f43fb83b707f5 0x3600687e8811b 0x343ff8b9d06a1) (w 0x1fbc6c187ec826b 0x2d6a006c00d026a 0x27ec30082130e12 0x4d621086a509a2))) (q (q (w 0x4d41e3c03d0ff9 0x360438575001a 0x1a9c29183fd06fd 0x12cc23743fb8b66) (w 0x120433284f30c82 0x11141e78583100e 0x15d43ff819d0bae 0x21c12786a70b66)) (q (w 0x1aa43dd419d801a 0x21c006819d07fb 0xd3c291837e801b 0xa0a0cec49b0d32) (w 0x19c401581d904c2 0x143c134817308a6 0x98413f42838aea 0x358c042832c888b))))))) (q (q (q (q (q (q (w 0xf441bb87571486 0x59a042c3d3027a 0x59e31486710c02 0x8ec66189730e05) (w 0x160c2ec8223048a 0x12cc1d488f919b6 0x1bb427a893d079e 0x15d42d9867d027a)) (q (w 0xd941bf423b8902 0x166c094843f175e 0x1b40bb81fb0406 0x47c13c816d048a) (w 0x115c27281670aee 0x21c314800d0c5e 0x342e8880680db 0x38c11d411f810e))) (q (q (w 0x38e3f4811f010e 0x20645f984b30821 0x21c036857501c6 0x15d448e83fa80db) (w 0x38e12786a70b66 0x120433682c50d01 0x139c2eb88070b06 0x1a9c2d985750ffe)) (q (w 0x18a40368299049e 0x13a036c00d010e 0xdac0cd805f01d2 0x1a9414586b4809f) (w 0xf540de8282823f 0x4a621086291936 0x191421381370239 0xaf415b86a50c5e)))) (q (q (q (w 0x1b1c1cf8d5b03f2 0x24744ae82130baa 0x4a4539837f07be 0x10843528135023e) (w 0x21c31485b30aea 0x1b41fe806d001a 0x1a3a006c7fb010e 0xbfc06b835917fa)) (q (w 0x18ac65187910a9e 0x21e0d3889e80db 0xb2c08ec6470fb5 0x4a630681d8823f) (w 0x52e229814b0e59 0x315a0cdc26107cd 0x2c409880ef0df2 0x4e402d8a328163))) (q (q (w 0x1d603a880680b7 0x344f88bf5100d 0x7e61cb82b8837b 0x1102109c96b0fe5) (w 0x34061813d1a86 0x296211dc3050602 0x1a6456a849b069e 0x1ef453042838c56)) (q (w 0xa0c3518c191ace 0x3417f81bd0476 0x6f621283050602 0x2f7c3d5838b15f1) (w 0xb3c12b86d10dde 0xa0e0558c588477 0xa2e2408d5d17bd 0x24f427a875109f1))))) (q (q (q (q (w 0x1c5c3c7828b0646 0x120418283010156 0x5640af82b28157 0x28b448b850b1412) (w 0xb44055415f8316 0x10943518c190a26 0xc0418281bd0476 0xb4460c41bd801a)) (q (w 0x87a159c56b0156 0xc0412b879102ae 0x62c0da8011060a 0xa0a15bc9890ad2) (w 0xc14180870d0636 0x56428c881a8507 0x6d400882b70506 0x201c2b489890316))) (q (q (w 0xbfc33e866300ea 0x1a8a0acc1bd001a 0x8ec05582838a26 0x2ae0378301060a) (w 0x6d42bb81830e75 0x19b43dc81e50a36 0x2ac0ed82d10582 0x12040de82ff00de)) (q (w 0xc0418281590476 0x340ac82b3001a 0x25ac52987f68157 0x198c3fe867d076e) (w 0x6f6055815985fe 0xace24080c3022d 0x2f7c33681bb0681 0xb5215bc4811116)))) (q (q (q (w 0x5ae0b586fb0e52 0xadc1548d73036a 0x34ac0dd8414856f 0xacc14182b68377) (w 0x1ce215bc4810376 0x6d40c4830f0852 0x12040dd866d03ca 0x131a0f2c1cb039a)) (q (w 0xaf61a583710032 0x42c0c480bb1489 0x7940f181e7036a 0xacc15b84810376) (w 0x19b400e83408177 0x626240840117be 0x10520b5c56b02d5 0x6d6240810b0682))) (q (q (w 0xa5420783411345 0x6cc0da80ef07de 0xacc2408d7302d6 0x2ec2b581890552) (w 0x7c00981b282d7 0x105400782e08027 0x5ac54281850026 0xacc24081890552)) (q (w 0xc3a007c0bb0ad6 0xe2c1a5873f0e62 0x120433e8bdf0cda 0xaf2009c00d0ad6) (w 0x1ccc39c87410f06 0x79c66d884f061e 0x1094240867d0026 0x72c0e6800d0ad6)))))) (q (q (q (q (q (w 0x100400e8bde8027 0x42c00e884e82d7 0x3c009816b03ce 0x3433e84250176) (w 0x3e0de84810156 0x12cc10183790fe5 0x24f400c813709e6 0x39414a8b0501ae)) (q (w 0x1dfc33289a30c82 0x6246b98341058a 0x15a424082ff0cfa 0xcfc00e806f0ad6) (w 0x392009c00d0e56 0x10bc2cf83610bca 0x1d3c337834b085a 0x1ccc39b87350e82))) (q (q (w 0x4c0e681cb061e 0xcfc2b4856b003a 0x1ff403783eb0e56 0x19f405581bd001e) (w 0x288c413400f801a 0x178434a82030b4e 0x121457c40198c82 0x1ffa055c6690cce)) (q (w 0x132c1bf400f801e 0x134434786550177 0x39639186a50c56 0x1fa2013c027093d) (w 0xf7c5d385df0492 0x3943fe410b8b36 0x4dc02640e585fe 0x163428287990f26)))) (q (q (q (w 0xe04334866708ee 0x5e413f404d87be 0x1fcc3f882a700da 0x16840bc802682d7) (w 0x1884013c59b174e 0x5ac12485df0672 0x34317804d058a 0x190430286010be2)) (q (w 0x166c1ef86910b66 0x1c8c347865506fe 0x1ff4268862b142e 0x42a026c6a5007a) (w 0x285c006862f0a26 0x19541bf86910b66 0x1ff4268862b0d1e 0x13439186a5007a))) (q (q (w 0x3c01e80e4809b 0x39609a89f0801f 0x42e3fe8563001a 0x1a9431584d1142d) (w 0x3c66187fe82d7 0x6ce0078cc2830b 0x169c1ac80d717fd 0x62c3c28863052e)) (q (w 0x2b5451e81b58c56 0x19f41db84e5037b 0x2f426041cb801a 0x7362408933023e) (w 0x1a8c1bf80270be9 0x1a3c2dc86010caa 0x1a9c4cc829f0d22 0x18ac006862f0fe6))))) (q (q (q (q (w 0x9c2d687e8804f 0x101c24081bb039a 0x34037867d036a 0x6d600781850396) (w 0x31465181cd080d 0x9264b587ee83cb 0x8620dac4e50369 0x20aa10ccc9b0f4e)) (q (w 0xa5a12fc25f0d32 0xa7e4c4818b01e2 0x130415f80f10371 0x8644128a4f046e) (w 0xcb40da829f104e 0x34194825f0592 0x1fca078c1b3001e 0x34651883914c6))) (q (q (w 0x24842d8808c8367 0xedc31581b30b66 0xc643fb408d8cfa 0x6ce00686a3072a) (w 0x6ca11bc2190d45 0x236272806f011a 0x2c020d9c3190fe5 0x26240c580ef0a9a)) (q (w 0x3bc11b81b281df 0x3c046862b00de 0xc6411340ef801a 0x7940dd82bf01de) (w 0x3c33e808d0902 0x924078800d036a 0x3be03787fd01e2 0xca41688cc304bd)))) (q (q (q (w 0x3c6077800f001a 0x1bc3fe808d0395 0x6ce12b87aa811b 0x6d633481e70cc9) (w 0x9e3fe8203004d 0xd1c24087fd09ca 0x179432082910316 0x23424081b3036a)) (q (w 0x3c407781db001e 0x1ff4124800d00de 0x1a3a077c06f01e2 0x18ac35287230662) (w 0xb141bd40f189a2 0x6ce077800f0652 0x13443528c6301e1 0x1241dc837e81e3))) (q (q (w 0x5fc0e9855703e6 0xa9c1b6827f1196 0x27ec2f786050cae 0x1a942d984210432) (w 0x3344078880309a2 0x1a9431787a10366 0xb141968137063e 0x3c00680ef0652)) (q (w 0x12403787fc8093 0x6f40ed804c8093 0x1bc3fe84d102d6 0x1fa2026c6a5001a) (w 0x12402683190092 0x201a024c00f01de 0x136006879b092e 0x3be4d18c5515f1))))))))) (q (q (q (q (q (q (q (q (w 0x3c600689f10091 0x24cc0c18c9b0f35 0x3c40068049001e 0x1fa42c983fa82d7) (w 0x109435185b3015a 0xa420bfc00d0ac6 0x114c0c1890b0c36 0x12041a1879b1936)) (q (w 0x5fc3fe8663067e 0x1ffc0c280f102d6 0x3e0068049001e 0x3c024803d0215) (w 0x2b544c08bb2801f 0xc9c49e892a8093 0x1b2c3b4878f0516 0x3c62408aeb0e2a))) (q (q (w 0x42e07885130d71 0xbfc19280490c05 0x126006800f1946 0x12602483951071) (w 0x1fe40ce85bb08d1 0x36459a416b8c56 0x1b8a0c2c6cd1136 0xdc55381851ace)) (q (w 0x3c024816b027a 0x13940364049801a 0x20ca036c00d0e7a 0x1b434c88391862) (w 0x124351806d801a 0x1462024c06f001a 0x206a0d9c7f916e2 0x207440381b30afe)))) (q (q (q (w 0x1bc006825f0092 0x1240ac808c8093 0x2a32024c00d04be 0x47c0e682010476) (w 0x47e24081ab018a 0x1bc11882250215 0x3c085c4810356 0x9740774159801a)) (q (w 0x472077c5e50bd6 0x3bc1488a8d151e 0x12040d5818b133a 0x5643fe82130506) (w 0x34007867d023e 0x139400c411d80de 0xbfc18083210156 0x663f7822b0c56))) (q (q (w 0xebc12e8d6501dd 0x643c288630522 0x1fbc115899d0316 0x6455c815e8033) (w 0x209c40c896b133a 0x19f40378049023a 0x5aa00cc00d001e 0x20e440e87f90c3e)) (q (w 0x89407840498cc6 0x2ae24081ab0462 0x6c45eb80490426 0x3400785690ad6) (w 0x741a08d5281df 0x1ff4395833f0026 0x6ac05580ef0027 0x2f5c3ff80490902))))) (q (q (q (q (w 0x15a42b581ad0362 0x66007800d0032 0x80c1bf85f103f1 0x2bc5fa8afb1392) (w 0x19f42b7850f0432 0x18a40078223001a 0x13fa00ec0190b66 0xdfc0d28597064e)) (q (w 0x260c29182ff0966 0x1a6424d8bf5033a 0x3be2d986290446 0x3bc4198d8f0d45) (w 0x1bc00c800f003a 0x363c2e8401d801a 0x1d440382190a1a 0x1bc00c853b003a))) (q (q (w 0x2bec348401d801a 0x2343fe82ff17ea 0x16cc33e801d076e 0x3412f806f0032) (w 0xdfc1e782b8803b 0x1d625984db09e6 0x1d42c18995004d 0x15bc0578219015a)) (q (w 0x642d9853b0446 0x47c08587fd0902 0x34007801d0cfa 0x19f408f86a300de) (w 0x74037800f001a 0x9e312899a803b 0x6200ec01d0ffd 0x2a3a026c01d009a)))) (q (q (q (w 0x4a03ac9330402 0x2ac0c4807502fe 0x19f402684810356 0x740d6856b0032) (w 0x4e3ff800d001e 0x7dc5d9806d0811 0x664038013051e 0x642d986d9100d)) (q (w 0x12441740198026 0x15a42b581b1026a 0x3400980190ac6 0x4c01e87fd001e) (w 0x3c11180fe801b 0x4c1e38013001a 0xc0416780cc801b 0x89402c400f860a))) (q (q (w 0xb3c09e8c190e5e 0x3600687fa8027 0x95c55d81091669 0x3a41b34019827a) (w 0x12631589de803b 0x17c0308bc30231 0x94404c84ab00d6 0x23d41638018809b)) (q (w 0x200a00cc13d0436 0x1c1c10d80b90452 0x25ca02cc13d100e 0x1f411086951046) (w 0xbfc0c185b907ba 0x134436894306fe 0x4dc27080ed04a2 0x2e405f809b0452)))))) (q (q (q (q (q (w 0x209c4158707016e 0x18ac006804900b2 0x1ae024800c80b3 0x201a036c35302f9) (w 0x15ec0e3406b80d6 0x48c2b8407582e6 0x137442a81fb0b0e 0xe741cd86c7058a)) (q (w 0x12d430681e1032e 0x12ac288843b1002 0x109433e837f0f3e 0x34c22183f70c56) (w 0x1f605a800d0136 0x20040e78035014d 0x74005806d0876 0x19f405a807d074a))) (q (q (w 0x341fb862b084a 0x1640358803027a 0x1d7461940358ffe 0x2f14076886c80b3) (w 0xbfc0c1835a80db 0x111c06b886d1286 0xfdc31585bf06ca 0xe941bf407d801a)) (q (w 0x25ac01a87e8811b 0xbfc1d38202806b 0x343c2558393016e 0x166c3f485d90e0e) (w 0x1ac03e809b06fe 0x1b1c00680e30aea 0x16cc315827303b2 0x250a03ec03502ce)))) (q (q (q (w 0x60c4cd80a79442 0x1b40e283050602 0x339c47a81550036 0x1f44158407059e) (w 0xa8c36381d903b6 0x15d4071816704e6 0x18bc01a853b0b66 0x34024862b0cfa)) (q (w 0x1c24038837e8093 0x161c0bb86090406 0x2d404d82790016 0x34c31583f716da) (w 0x59c13981d902da 0x12401a85b30aea 0x91a01ac00d0c56 0x49c1e1404981a2))) (q (q (w 0x1b42ba813480db 0xd435288210ac2 0x1c1201ac00d0c56 0x3c388406d8c3a) (w 0x25ac01a87e9001f 0x1684094406b80d6 0x1ec2e3837f0a1e 0x111c09983cb078a)) (q (w 0x1c622183f70c56 0x50c22186e1011d 0x8c402d8b6680f7 0x111c021807080b7) (w 0x1ec0058b6d01d2 0xfdc315851b0286 0x80a021c09b016a 0xb1417f89f106d2))))) (q (q (q (q (w 0x1ed41608b6700b6 0xa9c3f480d30086 0x1094351800d0c5e 0x153a021c03500d6) (w 0x27c4401820f1496 0x1a9c3ca82e904d2 0x19f421286a30086 0xd400683f70c56)) (q (w 0xcca021c7ff00d6 0x16e00787e90d52 0x10c01a856301c9 0x2364429880280d7) (w 0x110c2a8841d0922 0x281401a880700b6 0x208406b844907ee 0x12c315846506b2))) (q (q (w 0xd6035800d0086 0xd2021c5c70a05 0x297c47a403589ca 0x1a41d0404b913e) (w 0xef404b405b8816 0xbca035c1430132 0x36436740718d66 0xe0a03dc8090d82)) (q (w 0x202425e807b09d6 0x1d6203dc8450186 0x13dc0b2849307a2 0xbbc018807b070a) (w 0x2944061884501f6 0xc601a87fb1012 0x94404c846700d5 0xc341fc868880d7)))) (q (q (q (w 0x13b424082af0096 0xbec43d807080f7 0x78c0aa868b100e 0x1ed412688511322) (w 0x4ec06188090fd2 0x1fec0188035027a 0x13b41818c2a8063 0x55c16b4071897a)) (q (w 0x129203ec26d04de 0x27c651803b117a 0x12c03d864b0616 0x11e424080c504ae) (w 0x104a03dc40308fe 0xc5c3728c290e8e 0xc1c03881a50186 0x1c623f8403018a))) (q (q (w 0x200203dcc2900f5 0x2f6c2c185910f1a 0x1c43f4807b081a 0x202423b8481100e) (w 0xec3f14071806a 0x1ee2018307034a 0x227c025877502b5 0x2f403d840311ea)) (q (w 0x1c418580c3018a 0x2002025c0351012 0x30a40aa88070d2e 0x30c401889f022e) (w 0xc4038804b1946 0x1eac6728af88097 0x233c04688aa80e3 0x1aa046c2c5059a))))))) (q (q (q (q (q (q (w 0x1944046406b8286 0x19ec12c82c50cea 0x1aac57681fd0186 0x11fc40282570c1e) (w 0x17da046c47708f2 0x24c31a408f8c0a 0x229421286ab07b6 0x2364028627011a)) (q (w 0x18da04bc3db121d 0x1c1a055c6110afa 0x11dc3fd84f1016e 0xdfa05ec8050902) (w 0x2f440340e38702 0x14401408d811a 0x24fa077c80501cb 0x3c655380fb0e26))) (q (q (w 0x3c411289350f15 0x4f413882cd058e 0x1fea078c56702ba 0x3fe23b80b709e2) (w 0x180433f802d0a5d 0x1a6c20c402d95be 0x272085c8150213 0x3fc23b810b0d56)) (q (w 0x2342b380bd100a 0xd3420c409d81de 0x11dc40a8833136a 0x112c43c880e81ff) (w 0x201407f87430346 0x27418f808d017a 0x3fe2bc890e813b 0x183c2bc85910059)))) (q (q (q (w 0x74c400802d8d56 0x11dc30786ab15da 0x30c078410b900e 0x3bc04e847f0216) (w 0x23604680bd100a 0x283c2b081130abd 0xa3204ec825101e 0x113427d837f0e02)) (q (w 0x1094084880d053a 0x2bb40e9802d013a 0x209a016c6ab0c1e 0x2dbc406409d868a) (w 0x1aac01683db0d26 0x11dc002809d0c1e 0xd34412402d811a 0x2744978286813b))) (q (q (w 0x13c405b88f1084a 0x27616789b50832 0x2f61bf83df0495 0x113427d86b7053a) (w 0x27604e80ef901a 0x12cc5b789cf1059 0xf6c4da86131272 0xb4403809d01de)) (q (w 0x2f2016c08d08ee 0x1ffc22684fb0c66 0x23604684770d56 0xb4046897d100d) (w 0x1ac40898560805b 0x1732046ca0f0abe 0x1ac426981470996 0xb60168804813b))))) (q (q (q (q (w 0x51c26286a50175 0xb601680a88177 0xbc40a2887b0a55 0x3be1f08816817b) (w 0x522078c3150679 0x5142f9806700c2 0x154c087811880cf 0x4060a280cb0202)) (q (w 0x2012084c62d16d9 0x18844b7402d805a 0x2a087c6bd0217 0x12640338aa10202) (w 0xb4c4cd406786fe 0x1af434641018596 0x23435882ba8227 0x21ec19d408d894e))) (q (q (w 0x4664b881450486 0x95c52785c3157d 0x2a841a68b58823b 0x1b6225806d1152) (w 0x219c1a6831114ed 0x2a4402406d80da 0x48e0d18946823f 0x2024093c903100d)) (q (w 0x4d622580970253 0x2e744038cff0a49 0x4d409e88090ff6 0x55e49781688293) (w 0x55a0acc94b100d 0x4d40a4880d0aba 0xc7c0914149925e 0x259a091c1490af2)))) (q (q (q (w 0x1fec5ce88070346 0x48c0a4831f0c4e 0x203425885248293 0x20342ae8159125e) (w 0x48e49781230292 0x1fec06188c509e9 0x48c09a813d1002 0x2e7440341359012)) (q (w 0x24404b41498ff6 0x1d0a048c129026a 0x47c402844b063e 0x202408f802d024e) (w 0x20041e487fa812f 0xb440280910246 0x25a2016c11f012e 0x1a7c18f89390e16))) (q (q (w 0xb434f82d88123 0x2440a488050c1e 0x246402811f005a 0xf6c3ff869f06ad) (w 0x5d40d18638812f 0x24404b87ff089a 0x47c18f8627000a 0xb6402802d0d3e)) (q (w 0x24607082571ae9 0x2afa04bc5f10845 0x4ec029412384b6 0x128404d80ba824f) (w 0x19640fa82fc8177 0x4a646b89cb09aa 0x1b3209ac91314e1 0x31ac689405780ae)))))) (q (q (q (q (q (w 0x232411f41498656 0x14ca0abca7f11c6 0x5bc2ca81a1041a 0xb9a0acc57b0916) (w 0x85c492415d8d3a 0x95c070895b01ee 0x1ff20afc4bb0692 0x12ec0f64167805a)) (q (w 0x59c5f3811e82d3 0xbfc3a48bba82d7 0x31f40b7c98f16fa 0xb441c85851076) (w 0xb60b38805000a 0x2024311816f100d 0x205a0b7c167100a 0x5ac0b7881503aa))) (q (q (w 0x2ca450b416f900a 0x24944ac84b30972 0x26c0bac37f0702 0x2c8c17f83050836) (w 0x200c09e8bc50ec6 0x1c1c05f80b90ffe 0x201400288090c46 0x5d20bbc11f02ce)) (q (w 0xbfc182841b0a82 0x1d8c59180bf0172 0x4f459a8623178a 0x5dc408880d102e) (w 0x5ac070811f02de 0x5be402800502ce 0x113c48c8be71011 0x20141ed81670c26)))) (q (q (q (w 0x5be0b787fb023e 0x5bc0b389c3023d 0x1a7c0b58808823f 0x1fca08fc805023e) (w 0x14a43ff416f89fa 0x5d633188070ff6 0x5de1bf85c70f5d 0xb457487d3105d)) (q (w 0x5ac40280051076 0x5ba016c31f0346 0x20140f48167000a 0xb408f416b823e) (w 0x13f40b3402d82d6 0x1ffa016c02d023e 0x1bfa08fc57911a6 0xac405341678dba))) (q (q (w 0xec15840a79336 0xc1c4a088fd1292 0x2844136416b827a 0x3f451086f082df) (w 0xc2c15a84b710da 0x24b400d864b055e 0x6e12b826d0172 0x14e441c40cd819a)) (q (w 0x5fe01487fc81fb 0x9920c4c02d006a 0xc4c5f1899b151a 0x36403d419784ae) (w 0x32c4013407b9a9a 0x3666b8826c804f 0x1e5a0cec1090015 0x343403b838d00e6))))) (q (q (q (q (w 0x276498809c80ef 0xd440e41a1894e 0x1ec401841a39076 0x764083841e834b) (w 0x143c0cc86711192 0xdd40c64199815e 0x6620c6c75b0eba 0x44c3f441998c5a)) (q (w 0x6ae35e896e8227 0x6b668687df0625 0x2ea023c047029d 0x39c09740bb89b2) (w 0x18426a800b06fe 0x7140e3833500be 0xb2c00d4061828a 0x4be12b8cee81cf))) (q (q (w 0x2e5401d87e302dd 0x2fc12b8253060e 0x2aec10f414f8172 0x147c06c416f84ae) (w 0x78c44f40d985a6 0x18c45a941b191ea 0x18fc07a41b3859a 0x6f601a88088377)) (q (w 0x201c3ff8d470139 0x1fa40d28806813b 0xb1c00d41a5805a 0x202404e81a502d6) (w 0x6e3fe802d006a 0x1094040c08101f9 0x1fa200dc02d0036 0x27630c84ad017a)))) (q (q (q (w 0x6c406187fb0366 0x6c01680351012 0x2f609c80208037 0xb4040801b100d) (w 0x26440d4815a8037 0x1ffc04e87fb0096 0x202400d87e9000e 0x1ea025c02d006a)) (q (w 0x202402582570d42 0x201c00d802d006a 0x250c0438c4e8037 0x6c040404b81c2) (w 0x274018401b805a 0x179a03dc02d0ffa 0x1ee016807b0cc6 0xb42b481b71011))) (q (q (w 0x20600d807b0312 0x214439282a900f9 0x1a8440b81310186 0x95c6518791036e) (w 0x204016800d0ad2 0x5ba03dc01b00f6 0x35340d9832b058e 0x4f410d8809060e)) (q (w 0x2a03ec02d006a 0x171c123834d003a 0x1f403d401d87ee 0x1b940a4407b8036) (w 0x2060bf802c80fb 0x1ff4043c6630ff5 0x1ee03d8081013b 0x2aec16682c7025d)))))))) (q (q (q (q (q (q (q (w 0xc04097408184ae 0xcbc195892d03ba 0x2aec09e80190102 0x1c3ff401984ae) (w 0x2a5c44c40078fd2 0xf5c1c883770c92 0x250412b85a90a86 0x1a242f081028103)) (q (w 0x40e1838d4f06de 0x162c04081390435 0x30d400b84890206 0x1b343b487790ec2) (w 0xec12c86e519a6 0x227c47a8253149e 0x95c18381b3029e 0x6c03d8007084a))) (q (q (w 0x130c3a687808103 0x19242a483ad0a96 0xc2434286890bc2 0x130c18b41318b56) (w 0x16a43c1841307da 0x4740818715003e 0x4c418381b31322 0x20400fc5c30186)) (q (w 0x6c03d8007084a 0x6ec06d80568103 0x14a02bc0f501f6 0x2fc05c86cd01be) (w 0x8405e807d00ae 0x160400387fd0052 0xa405e4021805a 0x8141848131065a)))) (q (q (q (w 0xb42c080070042 0x8401e801e8043 0x1c01680810b02 0x200200fc01b00f6) (w 0x159403d87ff011a 0x7e00d802d003e 0x7c3fe80290139 0x179c3fe401f805a)) (q (w 0x1c4bf801e8043 0x8200dc01b00f6 0x202200fc02d037a 0x7c2028053801a) (w 0x6e403802d0036 0x23242f985530015 0x4ec3da804f079a 0xb140a2803102ca))) (q (q (w 0x1fa404a88f50202 0x1ff4401802d0c86 0x28840198942803f 0x40465880a7004e) (w 0x7c00d404f91ea 0x1341e68066803f 0xbc06e81270f6a 0x1fa401880a7028a)) (q (w 0x39c05287fd1006 0x6c0168643012a 0x59c00f80bf016e 0x1ff200fc01b0112) (w 0xec053402f837a 0xbc016403b951a 0x13b40cb4057803e 0x31e4688878701f2))))) (q (q (q (q (w 0x2fc05c8943040e 0x95c37f8b7d01c2 0x7e00d801f00ae 0x1c6a033c00d102d) (w 0x1bfc10d83010172 0x4f42158d0f059e 0x7e00d8057003e 0x30d4031805d004d)) (q (w 0x4ec2bd88010a16 0x266c097856302ca 0x95c10486cb0da6 0x4aa02bc0a501ce) (w 0x3a43b58079021a 0x18e06580d10016 0x13403581bf00c1 0xcf419b806309aa))) (q (q (w 0x24ca026c24f028a 0x28544258a4f00b2 0x4ec3da804d05fe 0xb140aa805702ca) (w 0x74420288f5113e 0x1fa4018812f1336 0x95c10486430ffa 0xbc01680e7014a)) (q (w 0xc600d801f005a 0x6c0188089005d 0x217c0af4031805a 0x216a026c6430976) (w 0x12e427684830b4a 0x3dc10b8211032e 0x250c0c8819304ae 0x1efa026c04d01c2)))) (q (q (q (w 0x13401840578906 0x7c00c801b003e 0x7e04a804e8033 0x7a018c0d90c86) (w 0x6c06c86430436 0x29c200fc02d005e 0xeac04583b3076a 0x8cc0c68117191a)) (q (w 0x1bd438c85ed0282 0x4400b87a50eda 0x266c36581d10006 0xc461a87170e2a) (w 0x95c47a889f012a 0xbc65880d90c86 0x6400d801f005a 0x4608987fa8007))) (q (q (w 0x6400bc7ff0ffa 0x1ffa001c0030186 0x93c483401f8022 0xbfc3ff87e90063) (w 0x12140b28275026e 0x45c4cd82c508fa 0x36412b820910a2 0xbc3fe801f1962)) (q (w 0x30c00b401f805a 0x6400d8003003e 0xc402381aa8007 0x200c3f485750d7a) (w 0xcc07c81370ffe 0xc3417f89430562 0x2df407080a50616 0x22c0a040178cba)))))) (q (q (q (q (q (w 0x1c7c37b80650466 0x121c3bb877b0dbe 0x199c0d6838d0752 0x10c404180910076) (w 0xfc07c845b0bc6 0xcc01c819717ca 0x5c4a1820718f2 0x2e412b8b7d01c2)) (q (w 0x6c37f80c3017e 0x48a00bc0030032 0x3214052830b01ee 0x95c5be80e10866) (w 0x24447a401f8c86 0xdc40d6403181b2 0x1ccc3bd830f090e 0xc406188bb0f5a))) (q (q (w 0x64c0c8819703fe 0x38421980f71286 0x5c00f825716fa 0xe00c801b0006) (w 0x19c00bc0bb1011 0x1ffc00fc02d007a 0xc6001801917ce 0x4a424e88eb06fd)) (q (w 0xffc3168465028e 0x200c3fd84d30892 0x6c32e80b70ffa 0x30c0188003063e) (w 0x10741ec85d28067 0x112428084a107ee 0x2dc3fe87fb09a6 0xc406180330a76)))) (q (q (q (w 0xc38380190ffe 0x44c3fe40038036 0x3e00d8003001e 0x56a00cc4d70201) (w 0x2644013c027034e 0x30c06c80c50806 0x6c001800f0ff6 0x3340738018801f)) (q (w 0x100c013889e8033 0x6412b86a1014a 0x663ff8403014a 0x3e001801b001e) (w 0x17ac1358d3b1529 0x1cc092807101da 0x2b342fd8077071a 0x9e32182cf11f6))) (q (q (w 0x12c013810f0fd1 0xb401e84e90c5e 0x6400d8003001e 0xbc007c0030036) (w 0x3c00f8019805a 0x1fa4353810a803f 0x18bc40487ff0026 0x7c001801b005a)) (q (w 0x210a001c00f0032 0x66a007c00305f2 0x98c00540138006 0x7140e480410aa2) (w 0x114c2bd824f01aa 0x66001829902e6 0x128416e823f0679 0x1804007401b8006))))) (q (q (q (q (w 0x5cc2c8857b0cfe 0x14b200fc003100e 0xd340ce4027854e 0x9a016c3f706a6) (w 0x602018c0030c5e 0x7c00180310d66 0x25c0074031900e 0x8f41e0400f895a)) (q (w 0x9c40340338006 0x3fa00fc003003e 0x7e403801f0896 0x16f42ed83bb0221) (w 0x46c20b817903b2 0x7bc2fc86010772 0x1b6c4d286731146 0xfdc2c8816108c6))) (q (q (w 0x9e00184a9063e 0x9a016c0b50059 0x7e00f88070062 0x164400180d3001d) (w 0x20f400f84e908aa 0x149c414400f8062 0xc018883d001e 0x7e66087fe801f)) (q (w 0x9e00182e51349 0x201c007800303ad 0xc11e80aa801f 0x2c03f81d88063) (w 0x21ec0bd82c30266 0x111c0a585870bf2 0x12cc1ac80d704aa 0x212c43182970522)))) (q (q (q (w 0xb74069800f07ee 0xc0c580b5028a 0x2c21c8b828073 0x745488043069a) (w 0x70423b84b50092 0xfdc00782ff061a 0xc06984d5016a 0x1af4069801a803b)) (q (w 0x21841d0401b8006 0x330c09e8a3500d2 0xa6410a403b860e 0x6401d87e88087) (w 0x664321880319f2 0x3c3fe802f0ffe 0x117c02d8cc28077 0x190c183813d146a))) (q (q (w 0x10e0018042808f 0x12607081690a79 0x114c03a865b0d8d 0x1dfc0c1800302e6) (w 0x2dc0288d1115ae 0x4f459a80f90e1e 0xc01d80e1080a 0x1aba00cc0190fd2)) (q (w 0x60c6278295016e 0x93c0e481c500a2 0x3840b984530af6 0x1ffa01dc0030532) (w 0x8b43fe40198032 0x13630485f48097 0x12e001804b0031 0x296c14b85471005))))))) (q (q (q (w 0x190c1838d4f01e6 0x1fa400b804f81c2 0x12c007857b0076 0x1f7200bc8050032) (w 0x336429f840b0ea6 0x1cbc4f8802f1006 0x12fc4e74019806e 0xbc321853f0816)) (q (w 0x3c00c853b0e5e 0x1ffc1f285008033 0x4f409c87fd0f6a 0x35a200cc0170032) (w 0xfcc3bf8c47085a 0x266c070874d130e 0x1d8c38780550e5e 0x3c070803b8c9a))) (w 0x97 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,53),(2,2040039),(3,16979329088),(4,69825297129494),(6,17114497145),(7,15369674876),(8,123709487218752),(9,9076897086833690337467),(10,3390080791251400998552736499807782449195302917),(11,136354811519016),(12,9150616501980714680385),(13,1013427027100287136),(14,567041525614668192321607565375),(15,123153825849409),(16,139102583201876),(18,140754602877100),(19,140754468774075),(20,139102516093015),(21,73753035317191154599231637),(22,8523427204580276478004),(23,8456708182),(24,1153058410315161640),(25,1121531562515169320),(26,17114521721),(27,2751725575),(28,4645204177835546150307916801359913),(29,4612077867331848765462),(30,123703179010133),(33,117110941712424),(34,53198897996225465208152199),(35,572025878662881320),(36,69827377766487),(37,8449568100312722776096),(38,1044961019645239348),(39,1044904940927639617),(41,14228111481),(43,1837537373954220110),(47,79723788034088),(51,116556689252436),(53,119856499327016),(54,136904567349461),(55,66527433515093),(58,8449401510561984184360),(66,29319771922438528115769361),(67,14228095063),(71,1139540462862303411),(73,136903760986196),(76,923334691372802184),(77,17114554581),(79,572024229395554336),(80,155037179535383),(81,4021840617514677665836),(84,2039872),(86,71939794170730649237487668),(87,127008962699471),(88,31435760893004823614644245),(89,38388006841624609092345888),(90,14429610036),(93,17114603733),(99,12483698833),(100,10000425012),(103,10000310324),(105,14295408692),(113,14631419981),(114,2039910),(117,224855832305670),(119,9372081013107238641757),(120,9445602263833278537888),(121,1044962115666501697),(126,1035945570361876582),(131,120960977658043),(132,1040453574143393927),(138,4612235524109293625421),(140,1153027620096901160),(143,1121531562515144800),(154,314474552673908725871066841134),(165,1031422182813761588),(171,9408798850427991097492),(172,569521636896786181219805102120),(174,633895426261215994889096167556),(177,3984965149814423920645),(182,95118829191208),(184,90718635196456),(185,125905154768936),(186,1121497470607294551),(187,9187509997281469964494),(188,125905692565556),(190,9408870920117192917032),(194,14942299595602198052868),(195,139100905013300),(199,2361462498150314246151),(202,572013234279161896),(207,95668719894569),(208,16980386007),(209,1035897191648772182),(213,15101075640),(215,108312969494662),(218,68727664771117),(222,14429438073),(225,4686036000755103023164),(226,8560118009300832780328),(228,8560118009300698333224),(231,3837386693622905561120),(247,139103053717710),(270,4464548965584940474433),(278,123709488275508),(279,123617277034373528068292625),(284,106114751782952),(286,136901613223976),(288,9408776314285026508852),(290,11879686184),(295,12953460776),(304,12550823988),(307,9335083942172886859828),(308,127008962355252),(309,69825095983126),(314,38388006891177951707627582),(315,9076770979996205498463),(317,1148545463831027751),(318,846777896022474804),(319,9002857885867223318580),(320,9002857885867223187508),(322,31132976080824297559695381),(324,53332152950792),(329,4686036000757518966806),(332,106115287646248),(333,136902151184436),(336,140750441873448),(338,2535603288052326241976796079046700),(339,136352328261673),(341,1139547610292060212),(343,8523595835),(351,279247368904425476),(365,103910358917182),(366,12953559092),(367,12953559214),(369,12685107252),(373,12953559125),(374,990910679573217332),(378,101166680678452),(379,140754602811564),(380,16980090932),(395,69825297276990),(398,123709421158521),(424,14362312789),(430,6912925703),(431,584377824689692690899568074804),(433,1148554807130456116),(438,9002857885867223064628),(441,37782621621646203585658884),(443,224306412503116),(446,572025879065534511),(449,3394583760066339667988),(452,69823015378970),(455,495453140527947798),(460,77379554490082916723892384),(465,4686036001857030864941),(479,8043717277021654745233),(493,16712015912),(497,846777896022360116),(504,574473395282612384192801513524),(506,14351972260597132320786),(520,1148545463832264791),(538,20771641863224014104114126605875560452),(539,53332421550148),(541,126459139006569),(542,70126146885093315647807548),(545,16443416628),(546,9002857887516893413428),(553,16443547700),(558,7859159749997756465204),(559,572024229395554366),(561,139103590424753),(563,119860794851473),(565,1148544913942167745),(566,1022420481855488052),(569,1139528917520515124),(570,17114833111),(582,70126147029240944149037108),(583,140204712501300),(586,140202833830033),(593,4095636603756207259692),(596,139101174472756),(599,574460400068223070638363279400),(602,990910129817288756),(613,140752589668557),(615,38388006891179600975142974),(622,68916889244808477129572404),(625,9445881518899099836468),(643,1121520017173307552),(644,1153061699789250623),(653,140199611998260),(654,572014334193737775),(659,139103590686772),(670,572025878998687831),(682,1099008066954502308),(685,1112492474402897972),(697,1148557008100360244),(698,15638257704),(699,140199410892852),(701,15638241320),(707,7859159749997756579892),(718,4612122915425703436329),(743,74659729681894428019818548),(762,1044961022799355956),(778,35738288914454),(779,1153045214564819137),(798,29017724939481407440912404),(802,9150598488138068787264),(813,1098981124422664244),(815,140754602934447),(817,8322211925),(821,572023680042459177),(824,1108012517094187048),(825,9445872513899807907892),(831,1139538264443338916),(833,626471413061252976013914914901),(846,9445777926760680521892),(849,1026874047126208553),(854,1148554810553204776),(861,77378373754336014173110312),(866,216055242866692),(867,12483698728),(868,1044961020786090036),(871,224851335888900),(874,3252489),(875,3350793),(881,1819489986874253350),(883,3350799),(884,68725584339004),(885,1819489987478298665),(886,563003285440168001),(889,3350811),(903,2147663877),(910,572025879065714753),(915,571991791386394668),(930,468400752277372945),(933,9002857882567747993621),(937,69827377619015),(938,220458121805900),(942,14757823148216879308818),(943,15052948535398095282194),(945,68723839295520),(946,1139547611432681512),(947,14610384306913283522592),(952,2576175536109455283082613892792364),(953,9335151509363248971948),(958,563007134804648013),(964,3252585),(984,16980287681),(992,3394583758416938008596),(1005,563017030140862524),(1008,3542202753600629358668),(1011,69826370871318),(1061,69827377741886),(1068,1071984270166614182),(1074,51682885484566),(1085,12953575596),(1101,222656809050118),(1104,1153060608197492924),(1109,3320765255823988736044),(1111,16712114228),(1124,14832804046),(1128,1153027620231151761),(1133,69825498669118),(1148,4649007398023202455628),(1149,69827377725500),(1150,69823350833184),(1151,69823350849574),(1157,1099008066954502340),(1161,4095636601008770613294),(1175,136904567431383),(1182,563003285440143392),(1186,9445602263833211363488),(1188,8523227183),(1191,53332622934081),(1195,16711950551),(1200,91880170278820815613009925),(1211,69827377856604),(1219,218254266122244),(1223,140204712829133),(1240,130304812507261),(1246,499956188252192790),(1247,405366852517289988),(1255,69827377741889),(1257,9664012297),(1261,38387490413869084560539692),(1272,126451958226985),(1275,1139547059529613432),(1285,8523726907),(1290,69827377872958),(1293,563003284902903825),(1296,26642407428),(1298,563003286044188704),(1299,56630687809577),(1304,4575283472122811891761),(1306,563017027993190445),(1309,34088216174613),(1313,224855832395784),(1315,12953534641),(1319,507923),(1320,572010485097603104),(1325,47833453936662),(1328,4575067281746565644332),(1331,1824027674583752780),(1332,10805051408),(1333,1783495277937418316),(1342,9445777926760881823889),(1344,1153061709118619823),(1357,68726054076475),(1360,14429642884),(1363,46731995906053),(1365,3837386691975785865248),(1372,68726255427661),(1377,4575283473772683313201),(1381,55531511914501),(1408,563003285440184340),(1426,563000535318634528),(1438,53881573187643),(1476,53329065574417),(1482,69823350849558),(1504,9335178535360133562461),(1538,69825498636373),(1540,68726725025851),(1557,1837521980522930254),(1573,4094124070),(1578,563017029335531597),(1581,6308945958),(1591,69826370846742),(1608,1648378493358686257),(1610,572025878663061566),(1614,9076870068535266394247),(1628,4095636594410358423596),(1629,116561924366485),(1632,69825498636353),(1633,53330676531248),(1635,5839044670),(1637,4685941425714160476201),(1644,4685941425713019625513),(1645,68726725238869),(1646,56629009915926),(1680,240189082819664412155060797484),(1688,52232909922372),(1703,69827176546369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754766 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x19ac027856f1005 0x3c3ff80bb1012 0x5c00c804b027a 0x51400e80388033) (w 0x28a00ec00305ba 0x744014039870e 0x12d200ec7e913e2 0xc3fe88c9005a)) (q (w 0x1ff4017801d015e 0x6a00ec019002e 0x9a43ff887b029a 0x3c3f488030a7a) (w 0x6400b80030cd6 0x142462d402d803a 0x200c0c58cdd071e 0x1fa423586a713e2))) (q (q (w 0xb407084251012 0x201400e80170032 0xc069814a802f 0x1ff403680168033) (w 0x15e40268018803b 0x5da00cc003002e 0x15dc17b8a810c02 0x5c34f809b0032)) (q (w 0x128417640198006 0x7c08f85fd0006 0x740078c95002e 0x113c00f400f860e) (w 0x3e00e8017001e 0x3c40486230031 0x2a400b400f802e 0x2f041af400f801e)))) (q (q (q (w 0xb6c00bc00308a6 0x662c8867f0c02 0x10f400ec3f112ed 0x743ed401f8006) (w 0x17d4304814a803b 0x3c3fd402d8006 0x13e45218c2a8097 0x177403a83cf00a2)) (q (w 0x312c04f85a70306 0x1afc53082ad1416 0x88c4a481df008e 0xc1c47e832b0032) (w 0x4f418f800d09d2 0x3c025857b02e6 0x180400b40198006 0x5cc2c8867f05f2))) (q (q (w 0x10da00bc0030af6 0x1f0447c80c106e6 0x289449e8b250752 0x5c42080ef0dda) (w 0x34289804b0032 0x205a00cc13d001e 0x3ba026c00d1982 0x134000821d180a)) (q (w 0x27c6484001801a 0x1b8c1568a0b0316 0xc1c47e832b0dd6 0x14a026c7a3027a) (w 0x614026804f801e 0x4f40258037154e 0x600780010032 0x261c39089611485))))) (q (q (q (q (w 0x27c5358a671856 0x11fc53082ad055e 0x6600181df0902 0x21444d87210469) (w 0x13d427c84bd0706 0x25240ef80dd0032 0x294430a832b149e 0x6609e830711fa)) (q (w 0x10400182dd07c5 0xa6412781c50392 0x10600181730af6 0x13d427c84b70071) (w 0x17d443d4039813e 0xb740a2833708da 0x5cc3fb8299049e 0x5e00b80030af6))) (q (q (w 0x136000804b0902 0x5c00186430039 0x12c0b9857b009a 0x201a00bc0030002) (w 0x26fc07a401d8902 0x4aa026caa7013e 0x169c17f8221008a 0x13427686830d0e)) (q (w 0x1fc3d98a69018e 0x2a8400587731712 0xdb405a8179016e 0x1fb4153827f0502) (w 0x228432086530d66 0x16440c38679011e 0x11dc23c847f003a 0x40258c0508a6)))) (q (q (q (w 0x28ea00ec003002e 0xe2c62a84150bd6 0xe446d845f0146 0x1f6c0da89770e4e) (w 0x12c28988070c86 0x1fa201cc003003a 0x38c1bb40018002 0xe0c2ed80eb0b7a)) (q (w 0x13e401b809f079e 0x4dc078403794a2 0xdc00186b30952 0x19cc0ec86410ca2) (w 0x118c3598179004e 0xe42c8800104ce 0x3c0258017003a 0x902000c04f0006))) (q (q (w 0x2ca00bc0030286 0x7609e88fb05a2 0x1112000c0011009 0x1232013c00305c6) (w 0x72400580cf0046 0x2d401386c7095e 0x9e001817308a6 0xc00782ab100d)) (q (w 0x120400e40378002 0xcc0138450803b 0x13a40b9823d0b9e 0x9e001800f0af2) (w 0x274c0f5874b01f5 0x17d453e85df0c12 0xf3c01281790b2a 0x167434f86ed0ffa)))))) (q (q (q (q (q (w 0x4f42bc84531012 0xc0258027003a 0x600080370152 0xa0200ec00305e9) (w 0xc14d40278006 0xde001827c8067 0xb5201cc00301a5 0xc45740458006)) (q (w 0x13e0018442809b 0x982029c00308a5 0xc0bc40558006 0x16e00184a880b3) (w 0x11b2030c00305f1 0xc05a40638006 0x1a6001848e80cb 0x2982036c00309b9))) (q (q (w 0xc27140718006 0x1d600182dc80e7 0x146a03bc0030d45 0xc293407b8006) (w 0x1fe001855a80fb 0x15da040c0030ae5 0xc2e740838006 0x226001822c810b)) (q (w 0x2b2045c0030e4d 0xc239408d8006 0x2460018268811f 0xd8a04ac0030191) (w 0xc06740978006 0x28e001865a813b 0x63a052c0030d91 0xc11e40a78006)))) (q (q (q (w 0x2b600181728157 0x1172059c0030531 0xc0b840b58006 0x2f6001816c8173) (w 0x5f205fc0030d75 0xc2c340c38006 0xe00180b0818b 0x28d42f5825d0549)) (q (w 0xc1c47f837d0ea6 0x15a4321818b19b2 0x274c11181b88163 0x54c03a88d1067a) (w 0xcc0d540c78d7a 0x4c0fe81d88067 0xb2416884a28193 0x32e0e1884b142a))) (q (q (w 0xdfc24280c91155 0xec44bb8cdb1812 0x28d44e785830b26 0xc1c50a85a7011a) (w 0x244287800f00a6 0x32631680af0c86 0x156464e8945033d 0x33e00087fe819b)) (q (w 0x34632484590d0d 0x33c03ec07d100d 0x164c009837e81a7 0x18b4338855503b2) (w 0x3562878091015e 0x3c3fd84cf003d 0x34c00fc3070002 0x35e21280ad0af6))))) (q (q (q (q (w 0x57434e802302b1 0x94061865f048a 0x13442bd80ad001e 0x35c0de883f0d4a) (w 0x8e067892f0a76 0x2b402980d5106d 0xac05181d88187 0x143c048862d0ce2)) (q (w 0x8c061801f0346 0x14c056857b01a6 0x33c4978425001e 0x8e04e800a803f) (w 0x1fec06480b11005 0x7c03e800f0a26 0x33c4978805019e 0x14da03ec1bd0057))) (q (q (w 0x165400e835500c6 0x9403984cb00b2 0x18ac352800f00a6 0xac03e883f09a2) (w 0x33c497801f054e 0x3c18e401f863e 0xae62a863c804b 0x23fc14b85eb01da)) (q (w 0x7c01280ce80b3 0x2ac042803080c7 0x15ec056800f0d6e 0xc60678063100a) (w 0x200c1838a270ff9 0x18c0188805000a 0x197c041401f803e 0x29465d802c8063)))) (q (q (q (w 0x136400784cb0062 0x20142bc86b71012 0x7e0678063003e 0x1fa2016c0b30355) (w 0xaa020c01f0082 0xa442d480030bd6 0x190c50a884b052e 0x31a001c18b0ad2)) (q (w 0x12c3f4800305fe 0x4289818b0ad2 0x104212801f019e 0x26c4066400181a6) (w 0x15bc287800f011a 0xe6448540038c5a 0x4c2e485cb06fe 0x16dc16f81d9067a))) (q (q (w 0x134c0a6887b0006 0x143c04880af0c5a 0x43f486bd1006 0x34c00f80cf00a6) (w 0x6212802f0082 0x33c000892f1009 0x3c05486448003 0xc01988048007)) (q (w 0x33c00f8001004a 0x11f43f081348003 0x9dc18b4003890a 0x2845ca400f87d2) (w 0x97416483890de6 0x201a009c8ab06ee 0x19c4094007800e 0x4b4082806a803f))))))) (q (q (q (q (q (q (w 0x50c074807900be 0x1dc0238806804b 0x4400402b8002 0x2b0c51884f88067) (w 0x6542a180330a42 0x6bc05a4041827a 0x158c21d88590212 0x60c25985a70082)) (q (w 0x312c1578a0b08be 0x236c0ef80710c96 0x1dc47e832b1292 0xd0c18383f7027a) (w 0x194030808f0002 0xae402802b0cba 0x1b9c36780150ea9 0xfd43af875d0e32))) (q (q (w 0x56000813d00ee 0x5459e850b0329 0x1c432582af013e 0x252446d80dd03be) (w 0x330c30a832b149e 0xae01587fa802b 0x206c18380470029 0x403b813d0056)) (q (w 0x6200ac7ff0fd2 0x543ff800100ee 0x1a144ed856c802b 0x1bb41e98a6b0f12) (w 0x190c47d82d10592 0x664a7830711b6 0x22c53580a7130d 0x190c47d8ab9036a)))) (q (q (q (w 0x22c527402b9596 0x190c47d81b50056 0x5600a87e88057 0x1d40a2887b066d) (w 0x1540ec82390083 0x10c03a80bd004e 0x9e02780b30072 0x10e00580b9006d)) (q (w 0x16c05986b30231 0x5401387fa808f 0x12e3ff800100ee 0xac0da808b1095) (w 0xae32184810fb6 0x3a40078b01100d 0xdc03f800b016e 0xcdc05e801d05fe))) (q (q (w 0x514032824f0082 0x101422b80b300ea 0x2e00a804b008e 0x1ffa007c0950045) (w 0x403b400b8016 0x1ca454d8044803b 0x11846988a210a2a 0x22c4258275057e)) (q (w 0x23ec5658665036a 0x1ffa011cab90c86 0x9a005c00b003a 0x54005881900ee) (w 0x1acc403401d8002 0x74405802b0542 0x206403b80b31036 0x400a831f0016))))) (q (q (q (q (w 0x3e00780428017 0x2c05489cf100d 0x14743be88aa802b 0x1ed4012800e803b) (w 0xb24168801d0032 0x120403288fb058a 0x1405488071006 0xcc25980ab0c5e)) (q (w 0x5425b84bd0126 0x13405586270c76 0x1ffc3fe800b07b6 0x1ff43138764801f) (w 0x1dc00580ab001e 0x1d12005c7ff0002 0x243f4400f8462 0x2600580e10976))) (q (q (w 0x2600487b1100d 0x2600480490015 0x2a00ac1f10189 0x2c0248009010e) (w 0x296c4de82928013 0x2e07083070fce 0xcb2004c0090ffd 0x13a44a4820b00b2)) (q (w 0x273c1d883070012 0x332a00cc6431a9e 0x684403401d8ad2 0xa1421a40258012) (w 0x34428580c11536 0x4c065863d07da 0x2427480191572 0x28d450a884b0762)))) (q (q (q (w 0xc1c0198a4f0c86 0x9e04487fa8027 0x32e2009c0090026 0x9d41ba86e90592) (w 0x285455c8019146a 0xc1c019800909d2 0x4c2b280270c86 0x4e0198009004a)) (q (w 0x4c00484e9000d 0x9d41858770800f 0x190c08a800909d2 0x4200cc50b0746) (w 0x1fa2008c0090026 0x9e0048025805a 0xcf41bf8107148d 0x53426982eb0c2e))) (q (q (w 0xc1d287e90d7a 0x9d400c82ff061a 0x13a4011847708fa 0x9c019877d0012) (w 0xe00980070022 0x24001856b0049 0xe3fe80130066 0x1b443d860b0029)) (q (w 0xe403a801b0242 0x1e000814d0942 0x141a001c0031009 0x255c0014011828e) (w 0x3ca001c7fd0012 0x331c2a380fd0aea 0x3841838c6f052e 0x2c0014013884a)))))) (q (q (q (q (q (w 0x1fa400180130066 0x2a009c0b30017 0x2e00980090356 0x2012009c71d0005) (w 0x58c362400b8016 0x16bc65c879d0b12 0x82c2f4825d1226 0x9ac14b83ad007e)) (q (w 0x331c3f38865172a 0x38400e8307149e 0x2c00180330ad6 0x2400387e88017) (w 0x2401e800b0ff6 0x5d2003c8050006 0x200a005c0ab09d2 0x1c00580050026))) (q (q (w 0x1c05480090006 0x1451388028013 0xc1c0018009000e 0xc05480068007) (w 0x1e23a883e8007 0x202004c003005d 0xbdc0f7837f09be 0x2e4c7869900d2)) (q (w 0x4e0048029100d 0x4c00f8663005d 0x1c41e40138006 0x1e0018013103e) (w 0x10944fb800b107d 0x4c41e80070006 0x2e0048804800f 0x11ec02b822f1155)))) (q (q (q (w 0x13d45928d208027 0x73c5558a1b0026 0x4fc2b2850b0ec6 0x1b5402b87668027) (w 0x1c3c009805d0dae 0x4f455581cf01f2 0x15941ae80e10a16 0x202405d87fe8027)) (q (w 0x1bc00f80030026 0x2c01980070aca 0x2022003c8050006 0x9ec218400b8006) (w 0x15d420884b318b6 0x2c003880301c2 0x2a003c8050012 0x1c055804d0d5a))) (q (q (w 0xc6405f40078fd2 0x1c12786a700ea 0x5140ab40078016 0xea004c0750072) (w 0x1c03b80e1027a 0x3c00340138002 0x4c00487e8801f 0x2c01a8021100e)) (q (w 0x26423340098ffe 0x560a1807b002e 0x4003828900ed 0x14404d8014802f) (w 0x62c00787b5002e 0x1ffc05488010ace 0x2c004880501ca 0x2a004c001000e))))) (q (q (q (w 0x263fd80090176 0x1bc0174015880a 0xc41f88350ad6 0x5e00080070012) (w 0x5400b800d1009 0x1c03b87fe801b 0x42000c4250002 0x34005800109a2)) (q (w 0xd4400987fe8003 0x63f480090002 0x136401884cb077d 0x1ed40a883e5092a) (w 0x435b8809001e 0x3401985670316 0x1440180070006 0x25a000c7e9001a))) (w 0x4005800d028a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4106 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨(R u79 Z344 79),Z1337,Z2341,Z3231⟩,⟨(R u79 (R u78 Z645 78) 79),(R u27 Z1554 27),Z2483,Z3496⟩,⟨(R Z934 u81 81),Z1905,(R Z2697 u100 100),Z3753⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4131,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1180,Z2168,(R u121 Z2982 121)⟩,⟨(R u1 Z417 1),(R (R Z1441 u76 76) u91 91),(R u78 Z2368 78),Z3296⟩,⟨(R u78 Z723 78),Z1608,(R (R Z2562 u58 58) u178 178),Z3550⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1940 101),Z2798,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1218 120),Z2219,Z3105⟩,⟨(R u12 Z474 12),(R u85 Z1493 85),Z2399,Z3317⟩,⟨(R (R Z801 u14 14) u15 15),Z1658,Z2604,Z3633⟩,⟨Z1026,(R u101 Z1995 101),Z2850,Z4019⟩⟩,⟨⟨Z179,(R u121 Z1268 121),(R u37 Z2287 37),Z3168⟩,⟨(R u27 (R u12 Z522 12) 27),Z1530,Z2425,Z3380⟩,⟨Z901,(R (R Z1788 u33 33) u36 36),Z2646,Z3689⟩,⟨(R u21 Z1080 21),Z2052,(R u57 Z2923 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4113 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1141 21),Z2124,(R u121 Z2943 121)⟩,⟨(R Z375 u136 136),(R u27 Z1352 27),(R Z2352 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z657 79),Z1562,Z2487,Z3505⟩,⟨(R u27 Z944 27),(R u37 Z1910 37),Z2772,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1190,Z2188,(R u121 Z3036 121)⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2372,Z3300⟩,⟨(R u79 Z762 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2579,Z3601⟩,⟨Z993,(R u37 Z1960 37),Z2823,Z3866⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1223 120),Z2250,(R u57 Z3117 57)⟩,⟨(R u78 Z491 78),Z1504,Z2409,Z3322⟩,⟨(R u79 Z811 79),(R (R Z1734 u33 33) u36 36),(R (R Z2615 u59 59) u179 179),Z3641⟩,⟨Z1041,(R u101 Z1999 101),(R u120 Z2889 120),Z4025⟩⟩,⟨⟨(R u78 Z287 78),Z1288,(R u101 Z2307 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),Z1537,Z2435,Z3412⟩,⟨(R Z906 u17 17),Z1810,Z2656,Z3694⟩,⟨(R u85 Z1103 85),Z2064,(R u57 Z2927 57),(R (R Z4067 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1154 u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2974 121)⟩,⟨Z401,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2356,Z3261⟩,⟨(R u78 Z706 78),(R u79 Z1582 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3521⟩,⟨(R u27 Z954 27),(R Z1931 u166 166),(R u120 Z2790 120),Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4145,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1199,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3088⟩,⟨(R u65 Z449 65),(R u21 Z1461 21),Z2376,(R u120 Z3304 120)⟩,⟨(R u79 Z774 79),Z1637,Z2589,Z3606⟩,⟨Z1002,(R u37 Z1972 37),(R (R Z2830 u53 53) u56 56),Z3901⟩⟩,⟨⟨Z141,(R u120 Z1227 120),(R (R Z2271 u76 76) u100 100),(R u121 Z3137 121)⟩,⟨(R u78 Z503 78),Z1515,Z2414,Z3328⟩,⟨(R u78 Z818 78),Z1757,Z2630,Z3649⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2020,(R u120 Z2900 120),Z4032⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3205⟩,⟨(R u12 Z570 12),Z1541,Z2450,Z3445⟩,⟨Z923,(R u37 Z1873 37),Z2675,Z3703⟩,⟨(R u85 Z1108 85),(R u57 Z2076 57),(R u121 Z2931 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1166 85),Z2164,(R u121 Z2978 121)⟩,⟨Z405,Z1431,(R u78 Z2362 78),(R u120 Z3292 120)⟩,⟨(R u78 Z719 78),(R u79 Z1589 79),Z2551,Z3545⟩,⟨Z969,(R u101 Z1936 101),(R u120 Z2794 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4152,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1213,Z2206,Z3101⟩,⟨(R u12 Z462 12),(R u85 Z1481 85),Z2387,(R u120 Z3308 120)⟩,⟨(R u12 Z794 12),Z1654,Z2593,Z3611⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),(R u120 Z2840 120),Z3908⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1242 57),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z1525 u14 14),(R u79 Z2418 79),Z3372⟩,⟨Z896,Z1765,Z2642,Z3665⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2045 120),(R u120 Z2908 120),Z4039⟩⟩,⟨⟨(R u79 Z331 79),Z1325,Z2330,Z3209⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u78 Z1545 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩,⟨Z927,(R u101 Z1889 101),(R u120 Z2684 120),Z3747⟩,⟨(R u85 Z1112 85),(R u121 Z2096 121),(R u121 Z2935 121),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4107 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1132 21),(R Z2112 u97 97),(R u121 Z2940 121)⟩,⟨(R u79 Z346 79),Z1338,Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1557,Z2484,Z3498⟩,⟨Z936,(R u37 Z1906 37),Z2753,Z3755⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,Z2169,(R u121 Z3026 121)⟩,⟨(R u1 Z421 1),(R (R Z1443 u76 76) u91 91),Z2369,Z3297⟩,⟨(R u79 Z753 79),Z1609,(R (R Z2563 u58 58) u178 178),Z3551⟩,⟨Z989,(R u101 Z1941 101),Z2799,Z3824⟩⟩,⟨⟨(R u65 Z118 65),Z1219,Z2220,(R u57 Z3106 57)⟩,⟨(R u12 Z475 12),Z1496,(R Z2404 u15 15),Z3318⟩,⟨(R u79 (R u78 Z805 78) 79),Z1712,Z2607,Z3635⟩,⟨Z1029,(R u101 Z1996 101),(R Z2858 u117 117),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u121 Z1271 121),(R u37 Z2290 37),Z3178⟩,⟨(R u27 Z528 27),(R u78 Z1532 78),(R u79 Z2426 79),Z3384⟩,⟨Z902,(R (R Z1789 u33 33) u36 36),Z2647,Z3690⟩,⟨(R u21 Z1081 21),(R u120 Z2053 120),(R u57 Z2924 57),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4114,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1142 21),Z2126,(R u121 Z2944 121)⟩,⟨(R Z376 u136 136),(R u27 Z1353 27),(R Z2353 u14 14),Z3258⟩,⟨(R u79 Z660 79),(R u27 Z1566 27),(R u57 Z2490 57),Z3506⟩,⟨(R u27 Z945 27),(R u37 Z1911 37),(R (R Z2775 u53 53) u56 56),Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨(R u65 Z440 65),(R u21 Z1452 21),(R u78 Z2373 78),(R u120 Z3301 120)⟩,⟨(R u79 Z771 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2580,Z3602⟩,⟨Z995,(R u37 Z1961 37),Z2824,Z3868⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1224 120),Z2252,(R u57 Z3118 57)⟩,⟨(R u78 Z492 78),Z1507,Z2411,Z3323⟩,⟨(R u79 Z812 79),(R (R Z1735 u33 33) u36 36),(R (R Z2616 u59 59) u179 179),Z3644⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),(R u120 Z2895 120),Z4026⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z562 u76 76) u91 91),(R u78 Z1538 78),Z2437,Z3413⟩,⟨(R Z908 u17 17),Z1811,Z2662,Z3696⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R u57 Z2928 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨Z402,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2358,Z3262⟩,⟨(R u78 Z709 78),Z1583,Z2541,Z3522⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),(R u120 Z2791 120),Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1204 u56 56),Z2198,Z3097⟩,⟨(R u65 Z450 65),(R u21 Z1462 21),Z2382,(R u120 Z3305 120)⟩,⟨(R u79 Z775 79),Z1643,Z2590,Z3608⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1973 37),(R u120 Z2837 120),Z3903⟩⟩,⟨⟨(R u12 Z146 12),(R u120 Z1228 120),(R (R Z2273 u76 76) u100 100),(R u121 Z3138 121)⟩,⟨(R u78 Z504 78),Z1518,(R u79 Z2415 79),Z3351⟩,⟨(R u78 Z819 78),Z1758,Z2636,Z3651⟩,⟨(R u85 Z1060 85),Z2026,(R u120 Z2901 120),Z4033⟩⟩,⟨⟨(R Z296 u69 69),Z1315,(R u101 Z2322 101),Z3206⟩,⟨(R u12 Z576 12),(R u78 Z1542 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩,⟨Z924,(R u37 Z1875 37),(R u120 Z2678 120),Z3706⟩,⟨(R u85 Z1109 85),(R u57 Z2080 57),(R u121 Z2932 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4125,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),Z2165,(R u121 Z2979 121)⟩,⟨(R u1 Z408 1),Z1433,(R u78 Z2365 78),Z3293⟩,⟨(R u78 Z720 78),(R u79 Z1595 79),Z2553,Z3546⟩,⟨Z972,(R u101 Z1937 101),(R u120 Z2795 120),Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1215 120),Z2211,Z3102⟩,⟨(R u12 Z463 12),(R u85 Z1482 85),Z2388,Z3309⟩,⟨(R u12 Z795 12),Z1655,Z2594,Z3612⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),(R u120 Z2841 120),Z3909⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1245 57),(R u37 Z2281 37),(R Z3155 u117 117)⟩,⟨(R u12 Z516 12),(R Z1526 u14 14),Z2420,Z3373⟩,⟨Z897,Z1782,Z2643,Z3666⟩,⟨Z1076,Z2046,(R u120 Z2909 120),Z4040⟩⟩,⟨⟨(R u79 Z334 79),Z1328,Z2332,Z3210⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2470,Z3491⟩,⟨Z929,(R u101 Z1891 101),(R u120 Z2686 120),Z3749⟩,⟨Z1128,(R u121 Z2100 121),(R u121 Z2936 121),(R (R Z4103 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4111 u36 36) u100 100),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1133 21),Z2117,(R u121 Z2941 121)⟩,⟨Z372,Z1339,Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u27 Z1558 27),Z2485,Z3500⟩,⟨(R u27 Z941 27),(R u37 Z1907 37),Z2770,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4133,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1187,Z2170,(R u121 Z3027 121)⟩,⟨(R Z429 u137 137),(R (R Z1444 u76 76) u91 91),(R u78 Z2370 78),(R u120 Z3298 120)⟩,⟨(R u79 Z755 79),Z1614,(R (R Z2565 u58 58) u178 178),Z3598⟩,⟨Z990,Z1958,(R Z2804 u117 117),Z3825⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1221 120),Z2221,(R u57 Z3111 57)⟩,⟨Z479,Z1500,(R Z2406 u15 15),Z3319⟩,⟨(R u79 (R u78 Z806 78) 79),Z1729,Z2610,Z3637⟩,⟨Z1037,(R u101 Z1997 101),(R u120 Z2887 120),Z4023⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u121 Z1280 121),(R u37 Z2291 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z532 27),Z1533,(R u79 Z2427 79),Z3385⟩,⟨Z903,Z1808,Z2649,Z3691⟩,⟨(R u21 Z1083 21),(R u120 Z2057 120),(R u57 Z2925 57),Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u21 Z1143 21),Z2135,(R u121 Z2945 121)⟩,⟨Z397,(R u27 Z1355 27),(R Z2354 u14 14),Z3259⟩,⟨(R u78 Z702 78),(R u27 Z1571 27),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3517⟩,⟨Z946,(R u37 Z1913 37),(R (R Z2776 u53 53) u56 56),Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R u78 Z2374 78),Z3302⟩,⟨(R u79 Z772 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2586,Z3603⟩,⟨Z996,(R u37 Z1969 37),(R (R Z2828 u53 53) u56 56),Z3871⟩⟩,⟨⟨(R u65 Z130 65),Z1225,Z2255,(R Z3129 u53 53)⟩,⟨Z495,Z1511,(R u79 Z2412 79),Z3325⟩,⟨(R u79 Z813 79),Z1755,(R (R Z2618 u59 59) u179 179),Z3645⟩,⟨(R u21 Z1046 21),Z2009,(R u120 Z2897 120),Z4027⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z566 12),Z1539,Z2439,Z3415⟩,⟨Z920,(R (R Z1813 u97 97) u100 100),(R (R Z2672 u36 36) u56 56),Z3697⟩,⟨(R u85 Z1106 85),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2976 121)⟩,⟨Z403,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3263⟩,⟨(R u78 Z716 78),(R u79 Z1587 79),Z2547,Z3524⟩,⟨(R Z959 u17 17),(R u101 Z1933 101),(R u120 Z2792 120),Z3814⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1205 u56 56),Z2201,Z3099⟩,⟨Z455,(R Z1470 u157 157),Z2383,Z3306⟩,⟨(R u79 Z776 79),Z1645,Z2591,Z3609⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),(R u120 Z2838 120),(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨(R u12 Z149 12),Z1235,(R (R Z2274 u76 76) u100 100),(R u121 Z3143 121)⟩,⟨Z505,(R Z1521 u14 14),Z2416,Z3353⟩,⟨Z883,(R (R Z1760 u97 97) u100 100),Z2639,Z3661⟩,⟨(R u85 Z1062 85),(R (R Z2034 u36 36) u56 56),(R u120 Z2906 120),Z4035⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1316,Z2325,Z3207⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u78 Z1543 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3473⟩,⟨Z925,(R u37 Z1879 37),(R u120 Z2680 120),Z3742⟩,⟨(R u85 Z1110 85),(R Z2086 u33 33),(R u121 Z2933 121),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),Z2166,(R u121 Z2980 121)⟩,⟨(R u1 Z414 1),Z1435,Z2366,Z3294⟩,⟨(R u78 Z721 78),(R u79 Z1599 79),Z2557,Z3547⟩,⟨Z981,(R u101 Z1938 101),Z2796,Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,Z2217,Z3103⟩,⟨Z469,(R u85 Z1487 85),Z2390,(R u120 Z3310 120)⟩,⟨(R u12 Z796 12),Z1656,Z2598,Z3613⟩,⟨Z1020,(R u101 Z1987 101),(R u120 Z2842 120),Z3917⟩⟩,⟨⟨(R Z164 u36 36),(R u57 (R u27 Z1248 27) 57),(R u37 Z2284 37),Z3158⟩,⟨(R u27 (R u12 Z520 12) 27),Z1527,(R u79 Z2421 79),Z3375⟩,⟨Z898,Z1785,Z2644,Z3668⟩,⟨(R u21 Z1077 21),(R u120 Z2047 120),(R u120 Z2910 120),Z4041⟩⟩,⟨⟨(R u79 Z335 79),Z1335,Z2335,Z3211⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1548,Z2474,Z3493⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),Z2688,Z3750⟩,⟨Z1129,(R u121 Z2102 121),(R u121 Z2937 121),(R (R Z4104 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4112 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),Z2122,(R u121 Z2942 121)⟩,⟨(R Z374 u136 136),Z1340,(R Z2351 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z654 78),(R u27 Z1560 27),Z2486,Z3501⟩,⟨Z943,(R u37 Z1908 37),Z2771,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1188,Z2181,(R u121 Z3028 121)⟩,⟨(R u65 Z434 65),(R (R Z1445 u76 76) u91 91),(R u78 Z2371 78),(R u120 Z3299 120)⟩,⟨(R u79 Z756 79),Z1620,(R (R Z2567 u58 58) u178 178),Z3599⟩,⟨Z992,(R u37 Z1959 37),Z2806,Z3854⟩⟩,⟨⟨(R u65 Z127 65),Z1222,Z2222,(R u57 Z3112 57)⟩,⟨(R Z484 u14 14),Z1501,(R Z2408 u15 15),Z3321⟩,⟨(R u79 (R u78 Z807 78) 79),Z1732,Z2613,Z3639⟩,⟨Z1038,(R u101 Z1998 101),(R u120 Z2888 120),Z4024⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1282 u81 81) u91 91),(R u101 Z2304 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R u78 Z1536 78),(R u79 Z2428 79),Z3390⟩,⟨(R Z904 u17 17),Z1809,Z2651,Z3692⟩,⟨(R u21 Z1085 21),(R Z2059 u100 100),(R u57 Z2926 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨Z400,(R u27 Z1358 27),(R Z2355 u14 14),Z3260⟩,⟨(R u78 Z705 78),(R Z1577 u15 15),(R u121 Z2516 121),Z3519⟩,⟨(R u27 Z953 27),(R u37 Z1914 37),(R (R Z2777 u53 53) u56 56),Z3810⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,Z1196,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3052⟩,⟨(R u65 Z446 65),(R u21 Z1458 21),(R u78 Z2375 78),Z3303⟩,⟨(R u79 Z773 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2588,Z3604⟩,⟨Z1001,(R u37 Z1970 37),(R (R Z2829 u53 53) u56 56),Z3872⟩⟩,⟨⟨Z139,(R u120 Z1226 120),Z2261,(R u121 Z3132 121)⟩,⟨(R u78 Z502 78),Z1513,Z2413,Z3327⟩,⟨(R u78 Z817 78),Z1756,(R (R Z2619 u59 59) u179 179),Z3647⟩,⟨(R u21 Z1050 21),Z2011,(R u120 Z2899 120),Z4031⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3204⟩,⟨(R u12 Z567 12),(R u78 Z1540 78),Z2444,Z3417⟩,⟨Z922,(R (R Z1814 u97 97) u100 100),(R u120 Z2674 120),Z3701⟩,⟨(R u85 Z1107 85),(R u57 Z2074 57),(R u121 Z2930 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4123,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1159 85),Z2161,(R u121 Z2977 121)⟩,⟨Z404,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2361,Z3291⟩,⟨(R u78 Z718 78),Z1588,Z2548,Z3525⟩,⟨Z968,(R u101 Z1934 101),(R u120 Z2793 120),Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4151,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1206 u56 56),Z2205,Z3100⟩,⟨Z459,(R u85 Z1475 85),Z2385,(R u120 Z3307 120)⟩,⟨Z777,Z1653,Z2592,Z3610⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),(R u120 Z2839 120),Z3907⟩⟩,⟨⟨(R u12 Z152 12),(R u57 (R u27 Z1239 27) 57),(R (R Z2275 u76 76) u100 100),(R u121 Z3144 121)⟩,⟨Z512,(R Z1524 u14 14),(R u79 Z2417 79),Z3359⟩,⟨Z894,(R (R Z1761 u97 97) u100 100),Z2641,Z3663⟩,⟨(R u85 Z1066 85),(R (R Z2036 u36 36) u56 56),(R u120 Z2907 120),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1319,Z2329,Z3208⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3475⟩,⟨Z926,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2682,Z3746⟩,⟨(R u85 Z1111 85),(R u121 Z2093 121),(R u121 Z2934 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2167,(R u121 Z2981 121)⟩,⟨(R u1 Z415 1),Z1438,Z2367,(R u120 Z3295 120)⟩,⟨(R u78 Z722 78),Z1606,Z2560,Z3548⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1939 101),Z2797,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4166,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1217 120),Z2218,Z3104⟩,⟨(R u12 Z473 12),(R u85 Z1490 85),Z2394,Z3313⟩,⟨Z797,Z1657,Z2600,Z3632⟩,⟨Z1023,(R u101 Z1988 101),Z2849,Z4017⟩⟩,⟨⟨Z173,(R u57 (R u27 Z1251 27) 57),(R u37 Z2285 37),Z3166⟩,⟨(R u12 Z521 12),(R u78 Z1529 78),(R u79 Z2424 79),Z3376⟩,⟨Z899,(R (R Z1787 u33 33) u36 36),Z2645,Z3670⟩,⟨(R u21 Z1078 21),(R u120 Z2051 120),(R u120 Z2911 120),Z4042⟩⟩,⟨⟨(R u79 Z343 79),Z1336,Z2340,Z3227⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1553,Z2482,Z3495⟩,⟨(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2691 120),Z3752⟩,⟨(R u21 Z1130 21),(R u121 Z2106 121),(R u121 Z2938 121),(R (R Z4105 u36 36) u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
