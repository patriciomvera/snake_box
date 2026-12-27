import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771861020) (lf 57349) (lf 57349)) (lf 8412490009117514285188) (lf 98530627489893313900199942) (lf 893035)) (node (node (lf 9731907717) (lf 1491011) (lf 9731907717) (lf 9731907717)) (lf 15906218125) (lf 14027448463) (lf 16980549861)) (node (node (lf 14295408773) (lf 136353804124246) (lf 14295408773) (lf 14295408773)) (lf 12819292339) (lf 9076798002144061571222) (lf 3252619)) (node (lf 846763051944411276) (lf 140200551866551) (lf 140202699579599) (lf 3293515))) (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 128107668906183) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 14027448521) (lf 8523833403)) (node (node (lf 14429642887) (lf 2064491) (lf 14429642887) (lf 14429642887)) (lf 4228358203) (lf 15101272277) (lf 3227927)) (node (lf 53328528777233) (lf 35738154827808) (lf 1153045214564909216) (lf 3260781))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 368675) (lf 1695949) (lf 15638077617)) (node (node (lf 7674638247921714299016) (lf 15301640259) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460911) (lf 5704933395) (lf 69827243532351)) (node (lf 14563844233) (lf 35738221977645) (lf 1126021967331868826) (lf 3211559)) (node (lf 15100813469) (lf 1613893) (lf 9003074085041039229092) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 139649252048936) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 7315628109) (lf 2007267)) (node (node (lf 29139004465171) (lf 15772221512) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 1098997070630109380) (lf 17249067257)) (node (lf 14698373275) (lf 139100905971869) (lf 69825364451415) (lf 3277117)) (node (lf 55528357437477) (lf 125907571875973) (lf 8121032777) (lf 16912613392)))) (node (node (node (node (lf 155655) (lf 11274616867) (lf 155655) (lf 155655)) (lf 3154452519) (lf 7896134315035445444742) (lf 1941739)) (node (node (lf 13490069641) (lf 14362787926) (lf 13490069641) (lf 13490069641)) (lf 4228259887) (lf 16040845519) (lf 16443547829)) (node (node (lf 117110136348821) (lf 15033262176) (lf 117110136348821) (lf 117110136348821)) (lf 12953510069) (lf 123709622509781) (lf 3326211)) (node (lf 14966841505) (lf 17114325175) (lf 9371954918371161194702) (lf 3260753))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (lf 468400752277372964) (lf 7969930299079227113608) (lf 8523735087)) (node (node (lf 11745239183) (lf 15772155968) (lf 11745239183) (lf 11745239183)) (lf 1450033) (lf 123709085556937) (lf 16980598971)) (node (node (lf 118209782145171) (lf 16913465464) (lf 118209782145171) (lf 118209782145171)) (lf 4228341811) (lf 15101272265) (lf 3244315)) (node (lf 1297089471455658000) (lf 12953559217) (lf 1859683) (lf 3211631))) (node (node (node (lf 1543577607) (lf 105564391079976) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 1695939) (lf 1153052362329948336)) (node (node (lf 1204243) (lf 1925315) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 14698586323) (lf 69827176415294)) (node (lf 972865490509791368) (lf 11658630518499585720364) (lf 53332555767885) (lf 3195179)) (node (lf 15101075617) (lf 46734143692805) (lf 9003074085041038983332) (lf 12214992912))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 13758931085) (lf 2023651)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 33538661834789) (lf 1098995421161226388) (lf 141304224751841)) (node (lf 33537319477269) (lf 1564735) (lf 123710025195735) (lf 3211583)) (node (lf 55528894341157) (lf 7822338331541218279556) (lf 66527500738601) (lf 92369446043676)))) (node (node (node (node (lf 548883) (lf 1490979) (lf 548883) (lf 548883)) (lf 96218610196615) (lf 44535120453701) (lf 1941613)) (node (node (lf 86321394720901) (lf 1925302) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 53331750412361) (lf 16712130743)) (node (node (lf 152837887811590) (lf 139653010145376) (lf 152837887811590) (lf 152837887811590)) (lf 2039991) (lf 123709622509769) (lf 3293449)) (node (lf 855771900466610318) (lf 35738356260913) (lf 53332689952801) (lf 3277149))) (node (node (node (lf 4630683653) (lf 15302156388) (lf 4630683653) (lf 4630683653)) (lf 97318121824421) (lf 8560262142083443753096) (lf 17114718383)) (node (node (lf 13892968591) (lf 13422362691) (lf 13892968591) (lf 13892968591)) (lf 35737416605737) (lf 14027432081) (lf 1153060609606975724)) (node (lf 118209782145159) (lf 12685107355) (lf 1794139) (lf 3211553)) (node (lf 15100813469) (lf 565315) (lf 55531981545509) (lf 3309935))) (node (node (node (lf 4764917767) (lf 116559507521576) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 1925339) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 2064579) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460881) (lf 1744981) (lf 9445881521099733975230)) (node (lf 1270064576834273307) (lf 139101174472891) (lf 12839366271999406604316) (lf 3326251)) (node (lf 417827) (lf 97926090784102505085681668) (lf 60480119652422) (lf 109960827043856))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 6376005711) (lf 2056371)) (node (node (lf 10182981046450943836164) (lf 15772319828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 32988906012708) (lf 51682885648454) (lf 17249018081)) (node (lf 2213753419977885646860) (lf 12953575611) (lf 140202833862871) (lf 3260741)) (node (lf 88255274414894044026257412) (lf 47834058006599) (lf 15638241481) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 783718705347707014) (lf 468414498119122952) (lf 15906676909)) (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 16040468655) (lf 53331750363153) (lf 2039929)) (node (node (lf 1237127) (lf 16913301604) (lf 1237127) (lf 1237127)) (lf 1581225) (lf 14564384969) (lf 3227925)) (node (lf 999903581619536014) (lf 35738289143856) (lf 53332622835744) (lf 3318163))) (node (node (node (lf 13221568645) (lf 16643981347) (lf 13221568645) (lf 13221568645)) (lf 11879653541) (lf 647235) (lf 16040960209)) (node (node (lf 2951695242168969052168) (lf 14362001475) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11215908654132681342992) (lf 8265082710607389065360) (lf 1139548161054703804)) (node (lf 1237129) (lf 1548349) (lf 6376087635) (lf 3178789)) (node (lf 15100813457) (lf 1614019) (lf 486444291670442020) (lf 3219847))) (node (node (node (lf 11208302727) (lf 11275165736) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 6241787981) (lf 679987)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 50583239802948) (lf 141304359002361)) (node (lf 14698127515) (lf 106115557073053) (lf 69825498701915) (lf 3227955)) (node (lf 1466531) (lf 125907840344261) (lf 1908841) (lf 125353990062096))) (node (node (node (lf 92918464454791) (lf 136351522422836) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 7449862223) (lf 9224480056518695862450)) (node (node (lf 117108525670547) (lf 123159664394326) (lf 117108525670547) (lf 117108525670547)) (lf 12685058213) (lf 122610110881991) (lf 3187075)) (node (lf 6936696433977169445004) (lf 12953575599) (lf 17114603743) (lf 3162443)) (node (lf 125905424130181) (lf 47833655336967) (lf 16712016041) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (lf 8412526037914533249156) (lf 118211393167559) (lf 909419)) (node (node (lf 110510650499205) (lf 1597622) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 14966972615) (lf 16980549845)) (node (node (lf 14295670933) (lf 16913186902) (lf 14295670933) (lf 14295670933)) (lf 12819292327) (lf 9076770979996205891734) (lf 3260675)) (node (lf 846764701413179532) (lf 17114325179) (lf 14967038159) (lf 3342667))) (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 128106595147913) (lf 139104127590573)) (node (node (lf 1216014783430647814) (lf 123158187999296) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040583343) (lf 15101206735) (lf 13946306040904549089338)) (node (node (lf 14429905047) (lf 2064619) (lf 14429905047) (lf 14429905047)) (lf 4094124083) (lf 136903762026697) (lf 3277079)) (node (lf 53330676293661) (lf 12953575613) (lf 1153045214564843680) (lf 3309933))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 1679555) (lf 1153052362330144976)) (node (node (lf 7674638256168252850316) (lf 15302418532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702673) (lf 6107619411) (lf 69826438225983)) (node (lf 1777813) (lf 35738221977629) (lf 53332555817045) (lf 3227943)) (node (lf 106113677893777) (lf 46734412161093) (lf 8707908163813707907236) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 12215287860) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 14027432133) (lf 2007251)) (node (node (lf 46731190509587) (lf 136352864600136) (lf 46731190509587) (lf 46731190509587)) (lf 12282388627) (lf 972894631594852500) (lf 17249067233)) (node (lf 981886983818403986) (lf 139100905906333) (lf 69825364418639) (lf 3309885)) (node (lf 29139809902597) (lf 125908377247941) (lf 8121032745) (lf 139647641436176)))) (node (node (node (node (lf 286727) (lf 11275624488) (lf 286727) (lf 286727)) (lf 2751782919) (lf 927851487757353094) (lf 1958123)) (node (node (lf 110512261177481) (lf 15033876576) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 14966972559) (lf 16443416757)) (node (node (lf 7822230220957683957892) (lf 15772418144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1499317) (lf 119311441764553) (lf 3350935)) (node (lf 10403111055) (lf 17114325167) (lf 1843297) (lf 3293521))) (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 8560226109437932765320) (lf 69826438094895)) (node (node (lf 13892722831) (lf 136352327729216) (lf 13892722831) (lf 13892722831)) (lf 35737416622121) (lf 14027432137) (lf 17114816731)) (node (node (lf 12282159239) (lf 139654620758136) (lf 12282159239) (lf 12282159239)) (lf 8254906427) (lf 16711950553) (lf 3277083)) (node (lf 1319069) (lf 17248559265) (lf 827491) (lf 3244399))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 2617319431) (lf 2617319431)) (lf 483363) (lf 1794255) (lf 1153052362061512880)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 14295916691) (lf 69826371108926)) (node (lf 1269787) (lf 11658630518499585654812) (lf 53332555767837) (lf 3244331)) (node (lf 1335331) (lf 55530236715013) (lf 7449944135) (lf 105562780467216))) (node (node (node (lf 40134925950983) (lf 109963242962996) (lf 40134925950983) (lf 40134925950983)) (lf 4094009381) (lf 1062963875027648652) (lf 2023635)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834773) (lf 1098997070629994644) (lf 17249050849)) (node (lf 51129505521685) (lf 69823350956091) (lf 140202833862875) (lf 3350935)) (node (lf 55528894275589) (lf 8412634141899923931268) (lf 57731139051561) (lf 98966515908636)))) (node (node (node (node (lf 9518817198302440767492) (lf 1491107) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 57729259987013) (lf 1639370194860736556)) (node (node (lf 112709673787525) (lf 16644489336) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 53331750412305) (lf 17114783959)) (node (node (lf 1237139) (lf 15301697636) (lf 1237139) (lf 1237139)) (lf 1581237) (lf 136904298930391) (lf 3326217)) (node (lf 999887088542466190) (lf 35738356260897) (lf 53332555735073) (lf 3293533))) (node (node (node (lf 4630814725) (lf 1925155) (lf 4630814725) (lf 4630814725)) (lf 11879653543) (lf 647245) (lf 16040714415)) (node (node (lf 927837190414786694) (lf 13423370312) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941055115281) (lf 15101206729) (lf 9445872513900345131196)) (node (lf 10134659209) (lf 12819325083) (lf 6376104027) (lf 3244321)) (node (lf 1319057) (lf 581699) (lf 486445941139456068) (lf 3342703))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 10134659219) (lf 17046683715) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 51132995625029) (lf 9445881521099197104318)) (node (lf 1270064576834265106) (lf 139100906021045) (lf 12839352759550854397980) (lf 3260721)) (node (lf 811043) (lf 97926681079912863791333380) (lf 60480119652390) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 125356405981236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686309) (lf 7449747535) (lf 1859795)) (node (node (lf 10537312403) (lf 136353669906516) (lf 10537312403) (lf 10537312403)) (lf 32988906012692) (lf 51682885648406) (lf 17248821441)) (node (lf 3394471143134332141580) (lf 140200686117051) (lf 15101321431) (lf 3293509)) (node (lf 99517413531813) (lf 5302198343) (lf 15638241449) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 819750800901554310) (lf 468418346611163144) (lf 16980484301)) (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 12396576851988690042896) (lf 9445854497302812360920)) (node (node (lf 1499287) (lf 139653278580836) (lf 1499287) (lf 1499287)) (lf 2040001) (lf 16711885015) (lf 3326229)) (node (lf 999903581216882830) (lf 35738289143840) (lf 53332488618016) (lf 3178861))) (node (node (node (lf 11074117765) (lf 16644333688) (lf 11074117765) (lf 11074117765)) (lf 15637749925) (lf 745551) (lf 17248919785)) (node (node (lf 114910844559503) (lf 14362894422) (lf 114910844559503) (lf 114910844559503)) (lf 97318524493969) (lf 1728595) (lf 1153060609204256956)) (node (lf 1777815) (lf 35738222026805) (lf 4501428942933745877018) (lf 3227941)) (node (lf 15101075617) (lf 1630403) (lf 486445941139210276) (lf 3309947))) (node (node (node (lf 13355786375) (lf 15771959336) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 7315529805) (lf 67076786634802)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 11289668610479358230546) (lf 50583239802900) (lf 17249067261)) (node (lf 120409073885339) (lf 139101174472877) (lf 53332690001999) (lf 3309875)) (node (lf 1859747) (lf 112713432342661) (lf 8121032805) (lf 9664552976))) (node (node (node (lf 110510650499207) (lf 16912908340) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 14027448519) (lf 16980582645)) (node (node (lf 10537312389) (lf 125358687682646) (lf 10537312389) (lf 10537312389)) (lf 12148056213) (lf 122609976533143) (lf 3195139)) (node (lf 720662262378037388) (lf 140200686117039) (lf 140202699612375) (lf 3195211)) (node (lf 125906229436549) (lf 4899528711) (lf 15638012073) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 16912711708) (lf 286725) (lf 286725)) (lf 1368103) (lf 118210990497927) (lf 876643)) (node (node (lf 13490004101) (lf 13423263816) (lf 13490004101) (lf 13490004101)) (lf 1433647) (lf 16040714439) (lf 16980549813)) (node (node (lf 99516339626117) (lf 139652339056726) (lf 99516339626117) (lf 99516339626117)) (lf 105015642742935) (lf 9076798002144061472918) (lf 3293443)) (node (lf 14966595739) (lf 12819292335) (lf 17114587351) (lf 3178833))) (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 119311039013061) (lf 1957999)) (node (node (lf 9731956871) (lf 125357211287616) (lf 9731956871) (lf 9731956871)) (lf 16040452239) (lf 123709085573265) (lf 17114833147)) (node (node (lf 12282159251) (lf 17046683755) (lf 12282159251) (lf 12282159251)) (lf 4094124059) (lf 14564368585) (lf 3293463)) (node (lf 53330676293649) (lf 12953575601) (lf 9445746397715736690848) (lf 3342701))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385059) (lf 1794253) (lf 1153052362330144944)) (node (node (lf 7674638256168252850312) (lf 1925187) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 5839151123) (lf 69827176546398)) (node (lf 1777825) (lf 35738221912093) (lf 53332555816989) (lf 3309863)) (node (lf 123705863938193) (lf 55530505183301) (lf 9003056068993060733092) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 15906513101) (lf 2007219)) (node (node (lf 46732801122323) (lf 16913072200) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 1098997070630109332) (lf 17249067201)) (node (lf 1286173) (lf 7084401006900703232156) (lf 12913288357932669026382) (lf 3326269)) (node (lf 55528894308389) (lf 117111747289221) (lf 7047028777) (lf 10469269532)))) (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (lf 10846892702916925472774) (lf 963883583311200390) (lf 1925347)) (node (node (lf 13490266249) (lf 15302312036) (lf 13490266249) (lf 13490266249)) (lf 4228243495) (lf 16040714383) (lf 17114800375)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 1581239) (lf 136903762043093) (lf 3178761)) (node (lf 12819062927) (lf 9371810785588751548590) (lf 53332690051153) (lf 3342673))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (lf 468400752277372936) (lf 8560262138234951729288) (lf 13503584176538449985582)) (node (node (lf 11745222791) (lf 16913006656) (lf 11745222791) (lf 11745222791)) (lf 26941189333009) (lf 114912724066449) (lf 17114816699)) (node (node (lf 14429642887) (lf 17047715966) (lf 14429642887) (lf 14429642887)) (lf 4501284810151336230938) (lf 16711885001) (lf 3326235)) (node (lf 10805813393) (lf 9445602264933595480224) (lf 1053967672365564066) (lf 3260783))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 876603) (lf 1925327) (lf 1153051262549885104)) (node (node (lf 3422724115) (lf 16644595832) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 14698602707) (lf 9445881521099734106334)) (node (lf 1270046982634954770) (lf 11658617006051033448476) (lf 53332555702301) (lf 3260715)) (node (lf 303139) (lf 55531042086981) (lf 7449894983) (lf 9664225296))) (node (node (node (lf 22541129293829) (lf 116560312827956) (lf 22541129293829) (lf 22541129293829)) (lf 3020201997) (lf 1695823) (lf 2056419)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 1761367) (lf 17249050817)) (node (lf 51131384602653) (lf 69823350956079) (lf 15101321435) (lf 3178821)) (node (lf 88253503491431971867082756) (lf 8412670172895966150788) (lf 66527500509225) (lf 12215091228)))) (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (lf 100617059360903) (lf 40136939708425) (lf 16980484325)) (node (node (lf 95118293082253) (lf 2064566) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 53331750395977) (lf 17114783927)) (node (node (lf 12282159251) (lf 15772450916) (lf 12282159251) (lf 12282159251)) (lf 1482921) (lf 15101272279) (lf 3211535)) (node (lf 999903581619568790) (lf 35738356162593) (lf 53332622934096) (lf 3342685))) (node (node (node (lf 9463472261) (lf 1335403) (lf 9463472261) (lf 9463472261)) (lf 97318121824393) (lf 630851) (lf 1144045712696787118)) (node (node (lf 44533509398537) (lf 14227767363) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605713) (lf 14027399313) (lf 1153060609606975676)) (node (lf 1237141) (lf 16845856923) (lf 6241869907) (lf 3277089)) (node (lf 1581217) (lf 680003) (lf 486445941139456036) (lf 3252619))) (node (node (node (lf 9597689991) (lf 123156577386536) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 1679437) (lf 811091)) (node (node (lf 10403094675) (lf 17047249022) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 51132995624981) (lf 9445881518900173848766)) (node (lf 10537361555) (lf 139100906021021) (lf 1826911) (lf 3309873)) (node (lf 1351843) (lf 97926681115943859833552900) (lf 57181181886502) (lf 117657408552976))) (node (node (node (lf 9740205138888510980100) (lf 12080472116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12685025453) (lf 6375989319) (lf 1859763)) (node (node (lf 14295408787) (lf 16913170516) (lf 14295408787) (lf 14295408787)) (lf 29140413874196) (lf 47834259308566) (lf 9482770506747171569856)) (node (lf 86322065875085) (lf 12953575607) (lf 140202833862863) (lf 3342661)) (node (lf 125905692598437) (lf 43435608825863) (lf 128108474212521) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 468418346611146760) (lf 16980484269)) (node (node (lf 112710479093893) (lf 109964048269376) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 12396644407632502292496) (lf 2056315)) (node (node (lf 1761431) (lf 16643981419) (lf 1761431) (lf 1761431)) (lf 2039977) (lf 123709622493385) (lf 3162391)) (node (lf 1318945) (lf 292768064666468384) (lf 1153045214564909264) (lf 3195245))) (node (node (node (lf 13221601413) (lf 2064419) (lf 13221601413) (lf 13221601413)) (lf 15637815465) (lf 745539) (lf 17248886993)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702697) (lf 5839167571) (lf 2089087)) (node (lf 1319061) (lf 35738222026781) (lf 14967070875) (lf 3309861)) (node (lf 10805813393) (lf 1728707) (lf 130307497435301) (lf 3342715))) (node (node (node (lf 11208351879) (lf 136350717116456) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 6241755205) (lf 2023669)) (node (node (lf 7748434236364146507923) (lf 125357748158536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 46734747664404) (lf 141304359002337)) (node (lf 12550627475) (lf 139101174472861) (lf 69825498701911) (lf 3178813)) (node (lf 1351717) (lf 125908377215173) (lf 7047258185) (lf 15771762704))) (node (node (node (lf 11342520455) (lf 139650057355316) (lf 11342520455) (lf 11342520455)) (lf 12684992653) (lf 14966989007) (lf 16712114405)) (node (node (lf 12147990677) (lf 14362173526) (lf 12147990677) (lf 12147990677)) (lf 103915996881045) (lf 9076798002144061571270) (lf 3219847)) (node (lf 846764701413228692) (lf 17114341567) (lf 14967070935) (lf 3244363)) (node (lf 6641602578041397330052) (lf 5839118407) (lf 1117020815994978472) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 139648446742556) (lf 548869) (lf 548869)) (lf 25841275035655) (lf 118211393151111) (lf 1007723)) (node (node (lf 11342585993) (lf 14228570196) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 13893165199) (lf 16443547861)) (node (node (lf 117108525670533) (lf 125359358771296) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 9076798001593970114710) (lf 3318163)) (node (lf 14966595727) (lf 140200551833775) (lf 17114587343) (lf 3211601))) (node (node (node (lf 1089541) (lf 14362001443) (lf 1089541) (lf 1089541)) (lf 216195324652584968) (lf 8560262142083443769540) (lf 8523735119)) (node (node (lf 96216999387271) (lf 12885778496) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 14027448465) (lf 16980599003)) (node (node (lf 14429642899) (lf 17047576702) (lf 14429642899) (lf 14429642899)) (lf 8254890043) (lf 16711885013) (lf 3326231)) (node (lf 1297071879269613584) (lf 17248559295) (lf 1153045214162190496) (lf 3162479))) (node (node (node (lf 1105927) (lf 12215189544) (lf 1105927) (lf 1105927)) (lf 483375) (lf 1925325) (lf 1071986469257216176)) (node (node (lf 7674638256168252833928) (lf 1597547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 14430150867) (lf 69827176546366)) (node (lf 1777801) (lf 33538661785629) (lf 51133398294557) (lf 3162411)) (node (lf 15100813457) (lf 55531042054213) (lf 9003074083391570215076) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 12080144436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702989) (lf 15906480325) (lf 2056439)) (node (node (lf 29139004465157) (lf 139651399532616) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 9002984002601856041108) (lf 17249050873)) (node (lf 33537319477275) (lf 9298023808194401697964) (lf 12913288357382577635406) (lf 3162431)) (node (lf 55528088969221) (lf 125908377182341) (lf 66527500738633) (lf 10940022812)))) (node (node (node (node (lf 286739) (lf 12080930868) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 1646665) (lf 2056427)) (node (node (lf 7379454313395251101828) (lf 1491051) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 1712209) (lf 16712130775)) (node (node (lf 152833659912198) (lf 16913268832) (lf 152833659912198) (lf 152833659912198)) (lf 1499305) (lf 14564384981) (lf 3211529)) (node (lf 14966841499) (lf 1581121) (lf 53332690051105) (lf 3178845))) (node (node (node (lf 2483200005) (lf 15301640227) (lf 2483200005) (lf 2483200005)) (lf 468400752277356552) (lf 8560262142083443769480) (lf 17114718415)) (node (node (lf 13892706439) (lf 139650862661696) (lf 13892706439) (lf 13892706439)) (lf 35737416622097) (lf 15101206733) (lf 141304224653501)) (node (lf 14429905047) (lf 12819341499) (lf 9150593986187843240136) (lf 3178785)) (node (lf 12953329821) (lf 1597507) (lf 1876069) (lf 3285391))) (node (node (node (lf 2617434119) (lf 109962437656616) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 1794243) (lf 1007715)) (node (node (lf 3422740499) (lf 2064451) (lf 3422740499) (lf 3422740499)) (lf 11879653521) (lf 14430134419) (lf 9445881521099734106302)) (node (lf 1270064574820999186) (lf 106115557187741) (lf 51132995575837) (lf 3309867)) (node (lf 319523) (lf 55531042021381) (lf 7449665575) (lf 13087408144))) (node (node (node (lf 40134925950981) (lf 117659824472116) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 5436465223) (lf 2056403)) (node (node (lf 10182836931262867980292) (lf 14227955796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661720085) (lf 52232641372183) (lf 141304224555201)) (node (lf 51131384569877) (lf 1432179870104240174) (lf 123710025162959) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 16712016101) (lf 105563585773596)))) (node (node (node (node (lf 1335429) (lf 12886237248) (lf 1335429) (lf 1335429)) (lf 819750800968704162) (lf 468418346611163204) (lf 15906676941)) (node (node (lf 112710479126669) (lf 17047142526) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 53331750395921) (lf 16577650871)) (node (node (lf 14429642899) (lf 136354743648356) (lf 14429642899) (lf 14429642899)) (lf 2039989) (lf 136903762043081) (lf 3178773)) (node (lf 999903581619568782) (lf 35738221944865) (lf 53332622934048) (lf 3211615))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 745549) (lf 17248936173)) (node (node (lf 2951623176328392572936) (lf 14228676692) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416572945) (lf 15101206673) (lf 1153060609606910140)) (node (lf 1319063) (lf 9224227824150620029082) (lf 8255152219) (lf 3326241)) (node (lf 1843361) (lf 811075) (lf 468429893160960036) (lf 3187075))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 5436448837) (lf 811059)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 51132995510293) (lf 9408965512754617893054)) (node (lf 12550643867) (lf 139101174472885) (lf 53332690034775) (lf 3326257)) (node (lf 1368227) (lf 117111747322053) (lf 60480119423014) (lf 123154966773776))) (node (node (node (lf 9731907719) (lf 15772057652) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 7449731143) (lf 1728691)) (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (lf 32988905898004) (lf 51682885550102) (lf 3162371)) (node (lf 103914386186381) (lf 140200686117047) (lf 15101321423) (lf 3293511)) (node (lf 125906229469349) (lf 5839069255) (lf 16712016073) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 128106595147973) (lf 15906480301)) (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 123709085573321) (lf 8523833435)) (node (node (lf 12282159239) (lf 16644923512) (lf 12282159239) (lf 12282159239)) (lf 1116998272919437480) (lf 136904298930389) (lf 3211543)) (node (lf 35736342732817) (lf 35738289045536) (lf 1013431976446263456) (lf 3244397))) (node (node (node (lf 11074183301) (lf 2064547) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 17248886961)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 6107603027) (lf 69827243663423)) (node (lf 1220745) (lf 33539064504349) (lf 14698569883) (lf 3326245)) (node (lf 12953329821) (lf 1859779) (lf 9003074085041039229124) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 16912810024) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 7315497029) (lf 2056437)) (node (node (lf 1220629) (lf 13422649416) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 50583239688212) (lf 141304359002305)) (node (lf 14698111123) (lf 139100905971885) (lf 69825498701903) (lf 3244349)) (node (lf 29140078370853) (lf 117111478853765) (lf 7047258153) (lf 136349106503696))) (node (node (node (lf 13490004103) (lf 12886392896) (lf 13490004103) (lf 13490004103)) (lf 15906349229) (lf 16040730831) (lf 16712114389)) (node (node (lf 14295474325) (lf 15772336214) (lf 14295474325) (lf 14295474325)) (lf 9002857884217955877012) (lf 8191327264458147414166) (lf 3227907)) (node (lf 846764701413228684) (lf 12819325111) (lf 17114587355) (lf 3260747)) (node (lf 8412526040113757855906) (lf 5839052807) (lf 1925227) (lf 10469859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c2351c6070d45 0x156c278492f87ee 0x12f4279493187fa 0x3ec07e81fc9267) (w 0x9dc13c8178926b 0xdcc1bd825e926f 0xdee32886c886e7 0x1ade35d865f0d6d)) (q (w 0xc1a35dc3f709ed 0x97c1c386cf053e 0x24e635b835506c6 0x170e2e186610b91) (w 0xfaa2e4c2a50165 0x138427286150082 0x132434186a70d62 0x15dc2b684529277))) (q (q (w 0x24fe32c84f2927b 0x138e275866309c5 0x1ac4275c66f09c9 0x1a9435849418d06) (w 0x12f426d49438d06 0x251e3498500928b 0x4640124949823a 0x19ac282494b8226)) (q (w 0x15bc20184ff89fe 0x22ac18e8848929b 0x21ec30a8872929f 0x23d430a88ec92a3) (w 0x255633386b092a7 0x255e1b8837904bd 0x235a4acc5ab0ba1 0x23ca4adc5270a5a)))) (q (q (q (w 0x256e4ad88e30a4a 0x14ae296852b11b5 0x14ac486852911c5 0x21ac292886c8a57) (w 0x1a9436f86b492bb 0x258608184e492bf 0x250a4b1c31b129d 0x22bc45289658c2a)) (q (w 0x215a4b3c89f115a 0x2144430885f12ca 0x25a63dc877a92cb 0x4051843f0e2a) (w 0xc6442e40a3800e 0x1e8238ac94f12c6 0x12cc2ce47a18f5e 0x21442908854929f))) (q (q (w 0x25ae35286b492c7 0x25b61ab868512bd 0x25be46d852511d5 0x25bc294852111ad) (w 0x236c28c88f892df 0x145429488d892e3 0x1014033497192e2 0x25d632a85b692e7)) (q (w 0x227a4bbc6150b7d 0x16fa4bcc89d0a4a 0xc3c43f497b8bea 0x211a4bfc84912fb) (w 0x25fc4c0c30d0632 0x260e2b9850092ff 0x13824c2c6510d89 0x1a94359498787ae))))) (q (q (q (q (w 0x161420285049313 0x1a2c4b045058d26 0x7dc48a825e92c3 0x13fa0f9c1d503e6) (w 0x149444341f7880a 0x1b744b5498b910a 0x263638f810e92d7 0x1fda4c7c1ab0321)) (q (w 0x1fa24c8c7eb0206 0x138a4c9c7ef0632 0x6ac0c9499587ae 0x266625985a6932f) (w 0x1ada4cdc58509fd 0x1c1c392499d8c2a 0x19ec34188f28e0f 0x1a14341886c8e4b))) (q (q (w 0x1d3c3cc8780933f 0x924d0c24f087e 0x1c2c3a849a3880a 0x198c2814751849e) (w 0x269e26384e4934b 0x1ad24d4c6570b6d 0x25224d5c3610d0a 0x6ac0a449498b0a)) (q (w 0x1c863da8720935b 0x264407e80ff10d9 0x26be34184e49323 0x26c6422830f10c5) (w 0x26c418a830b108d 0x1fa418787ec9363 0x10b4231842e9367 0x1c9e3858726936b)))) (q (q (q (w 0x233401249b7821e 0xc3c44748cd9076 0x186c35b49b990b2 0x146429689009377) (w 0x238c28d88d8937b 0x101428149bd937a 0x27061c0825e937f 0x140a4d1c3bb1345)) (q (w 0x184435b49c38cee 0x271e25e84dc938b 0x13fa4e4c56903ed 0x1a7c36449cb8ae6) (w 0x273e3538540939b 0x93a4e8c65909b9 0x15e42d2474f8e9e 0x121431a49d3836e))) (q (q (w 0x275e33286b093ab 0xdec27949399272 0x20a445d894a93b3 0xd0c179494b823a) (w 0x27760f282f693b7 0x218a4efc0890291 0x221a4f0c311062e 0x14f42c449e38622)) (q (w 0x6640c8848313cb 0x27a61ee85c493cf 0x10c24f5c0df05ed 0x196417949ed8956) (w 0x27c62ae84f093df 0x8a24f9c6e70d35 0xf0420b49f583ba 0x27e6370869a93ef)))))) (q (q (q (q (q (w 0x16624fdc3430741 0x1a9436649fd834a 0x28063da86fe93ff 0x97a501c0130e96) (w 0x1df21a9c35306be 0x280621f80131402 0x2632502c45d0b29 0x1bf600986fb0dfa)) (q (w 0x1362503c7b50ef9 0x12f44f84a09878e 0x28360ac85409417 0x283e35c83390739) (w 0x97a508c6210b81 0x16da1aac35506c6 0xccc1c64a1383ca 0x1c2250ac1990326))) (q (q (w 0xb7c06e47098e16 0x136432a85b28e17 0x286613b825e942f 0x19e250dc1e50451) (w 0x3ac26d4a1d8d4e 0x18443214a1f8a96 0x7942f585b69443 0x22941e3889c9447)) (q (w 0x289e1c486ce944b 0x1402356c6ad04bd 0x17ac1154a298afa 0x1c0437f80129457) (w 0x1c0632c84da8dff 0x137a516c67d0b7d 0xf1c3fa4a2f878e 0x1c0417a4a318ffa)))) (q (q (q (w 0x28ce0ab81948e03 0x28d643583c710e5 0x28de44683c71109 0x5fa51cc2dd10ed) (w 0x280c1274a3b82ae 0x28f624c859a9407 0x93a51fc65305e5 0x1df421f474b8e96)) (q (w 0x290630a85c08efb 0x60a521c9d105e9 0x188c2e04a458122 0x29261e084dc948f) (w 0x1362525c6530d91 0x1bdc0094a4d8a92 0x152c26d46f78df2 0x293e2a585968df3))) (q (q (w 0x1554528c3890dad 0x1ab630786ac94a7 0xcda52ac15908a5 0x1a943674a5785c2) (w 0x296e25e84f494b3 0x28aa52ec54b0fd9 0x15742cb4a2b83ca 0x29860aa817c94bf)) (q (w 0x27f2531c2cd0185 0xaa432349fd8932 0x214c2ae886094cb 0x29a60aa80dc94cf) (w 0x132c1718a6b81f2 0x29be1e3841694db 0x5f2538c081017d 0x5540c84a7382b2))))) (q (q (q (q (w 0x29de263850094eb 0x1e5a53cc2b70741 0x159e2b3843f12d2 0xd9a4b4c09114e1) (w 0xa740594a718662 0x29f60d980c494f7 0x295253fc1dd05ed 0x24f40cc8195090e)) (q (w 0x15cc2cf493d8776 0x2a0623d859e94ab 0x16d2541c0850861 0x2a1e17a8a858cae) (w 0x2a2627a86550ba1 0x10a2545c0a90189 0x140a546c5110966 0x2a3e34b8129099e))) (q (q (w 0x97a548c3e309c1 0x171a1a7c34f06b2 0x9e40c143598782 0x189c31489a09527) (w 0x2a5e32a85d4952b 0x175a54cc4b30861 0x12a42d34a9b8c4a 0x2a7e2f7888c953b)) (q (w 0x1692550c4a30b49 0x15bc2d24aa38ae6 0x4042724aa58946 0xa9e05482a6954f) (w 0x16da554c157066d 0x55c0be4aab8782 0x2abe30a86b2955b 0x13d2558c6b31245)))) (q (q (q (w 0xf0420e4ab387ee 0x2ade23285a6956b 0x13fa384c7090025 0x1c420e4ab98ad2) (w 0x2af605481989577 0x174a4e0c3871381 0x15c44a34abf8b56 0x2b0630a85c6928f)) (q (w 0x1752561c03b0305 0x2b1e1fb8ac58b56 0x2f2564c69d0d71 0x97a565c05900ba) (w 0x112566c35b06a2 0x18c43564acf8782 0x1dba568c6d50da2 0xf4c503c43f140e))) (q (q (w 0x2b5633685c695a7 0xe0c3684ad78d62 0x1b52356c6ad04be 0x802369c6d30cce) (w 0x172236ac03b04f2 0x17453d45c9891a 0x1b560ea86d494f7 0x18d210bc1d7042d)) (q (w 0xeec20646358c16 0x102e1dd840a881b 0x10222d6c3bf0b59 0xee41f644098776) (w 0xfa61dc83e887db 0x25321f5c3b907d5 0x75c10d494d8a22 0x8660eb82188437))))))) (q (q (q (q (q (q (w 0x7f2100c1d50401 0x75410141fd83aa 0x7fe0ea81fe8407 0x184a4eac60b13a9) (w 0x73c10646138c02 0xb6e0e882da841b 0xf5249ac1d51269 0xec41e943d58762)) (q (w 0x10061d9840087a7 0x18b20f6c1cd03d9 0xec41e8462d8c06 0x7be0e681ee87a3) (w 0x14120f8c1cd03e1 0x1a045084505825a 0x27a634389e89423 0x25a2523c681148d))) (q (q (w 0x17745634969837a 0x2b5e3408ad6958f 0x24ea49ec1b11279 0x180c54a493b889e) (w 0x24e63528938952b 0x4a382c7050025 0x1c0c00946fb8df6 0x1c0e3a3824e8027)) (q (w 0x93a3a3c749049d 0x1d6416d424f8e9a 0xb6e3ad82da8e93 0x10fa3a6c779087d) (w 0x1dfc21f47598ef6 0x1de63c0843e8eb7 0x1a8a21fc783087d 0x1eec351477b8f7a)))) (q (q (q (w 0x1d9e3db87668d47 0x1e9a38ec7b70e39 0x1edc381477f8f6e 0x1d363db874c8e07) (w 0x1bea3c0c7b90f39 0x1ee43a346fb8f72 0x1d663dc87588e8f 0x1cea38cc7b50e31)) (q (w 0x1ed43a1473b8f6a 0x1dbe3da876e8e87 0x1eb23a4c7b50e91 0x1ebc3b847838f5e) (w 0x1d4e3d787528ee3 0x4a3c4c7af0f11 0x1ebc12740138f5e 0x1d6e3d7875a849f))) (q (q (w 0x1dca388c7990e21 0x1e643bb47738f32 0x1e2e3cc878a8eef 0x1c123c9c7990f25) (w 0x1e643bc47058f32 0x1cfe3b5873e8ef3 0x1c4a396c76b0e59 0x1dac38d47138ed6)) (q (w 0x1d963b587648e37 0x1d5a39bc76b0e6d 0x232401247578ed6 0x112622480248ed7) (w 0x921dec3bd0049 0x206401243b98772 0x1e7646380248f33 0x921d7c3af0049))))) (q (q (q (q (w 0xefc01243bb8776 0x110e2218024877f 0x92227c44f0049 0x230c01247a7909a) (w 0x1ebe45980248f5b 0x923dac8b70049 0x234401247b79136 0x1eee46a80248f73)) (q (w 0x923dec8bb0049 0x22fc01248199106 0x21a64348024909b 0x923e7c7cf0049) (w 0x8c22940258fe6 0x1fce40e84528047 0x114a00cc01908a5 0x20dc3f9401f803e))) (q (q (w 0x1dae41b876a88a7 0x1e622d6c1db0b59 0x20d43ce41cb8396 0xebe40d83ae8f33) (w 0x1e9a1dfc1db077d 0x20c43d6479d9016 0x1eb641087ae8f4f 0x1eda3d7c8250f69)) (q (w 0x20fc3dc47b5902e 0x1ee642187ba8f6f 0x20623ddc8290f79 0x20b442647bd9026) (w 0x206640788688fe7 0x923e1c7c30f9d 0x111449d40258fce 0x207634a89388f9f)))) (q (q (q (w 0x16ea426c1e5150d 0x26a4178486983ca 0x201244dc1e51107 0x17a446e48b38686) (w 0xb5c50148b78bda 0xbcc0f188bb85b2 0xf7421848bf85ee 0x8c46648c38be2)) (q (w 0x231e48f8019003e 0x17c425983e10861 0x47c08a83b89193 0x1aa4163836491a3) (w 0x185435b86b10c9a 0x190a46ac5f30d02 0x1ad249cc617095e 0x3ac26e493b84fe))) (q (q (w 0x3d4080879c950f 0x2b6e2fd842e95b3 0x117c4d04add8966 0x16d42db860104d2) (w 0x2b861fb886a95bf 0x2b8e48d83c711cd 0x2b9647685e711ad 0x2b9e2ba84a30b39)) (q (w 0xe82574c3c109d1 0xa8405e4aeb8672 0x12fc5004aed852e 0x7742db4a018982) (w 0x2bc64e882f295df 0x280e104820b1405 0x8a2579c6a50da1 0x97a57ac1dd040a)))))) (q (q (q (q (q (w 0x2732164c2c9057e 0x19bc28149cd8ab2 0x73c0e6822895ef 0x15f42668a0c95f3) (w 0x49c06e4afb8d4e 0x55416f8afd899e 0x150c21f40f781ee 0x2bfe06f84dc85bf)) (q (w 0x165a580c54309b1 0x2c162a18b038ab2 0x1a4c583c58515e5 0x2c2e3498af29613) (w 0xdd61ba837d112d 0x30a586c6a90d69 0x93c3b04b0f8156 0xdf4585424f869a))) (q (q (w 0x2c0a3b0c6df0b0a 0x11a40504b038a8a 0x160c2be88c68143 0x7c01187b49623) (w 0x7c3dc4b138032 0x31a58ac9270032 0x2f258bc0910106 0x20ba58cc0a5012a)) (q (w 0x2c6e0e681d30b6a 0x13920fbc12d03ed 0xf41f54b1d81be 0x60c2748469163f) (w 0x1392590c68b0212 0x4b44df4b238a16 0x2c962c184fe937f 0x2c9e093812d1199)))) (q (q (q (w 0x1b1a58bc4b5162d 0x1362594c2890516 0x1b2a595c3b50762 0x140a596c2890516) (w 0x184a597c697025e 0x116c598c74d0f36 0x2cc2599c60104d2 0x2cd61348b318c02)) (q (w 0x1e1624d874d0f09 0x1dd259bc2690c25 0xec401883d10e12 0x131c28585008eeb) (w 0xa9e1c282a69673 0x2bca59dc6db13fd 0x2cfe36d8b3d8712 0x22725a0c6050b69))) (q (q (w 0x1b6c5854b438932 0xca43a4874a968b 0x73c0e6822a968f 0x2d2e02885d49693) (w 0x2d361458287157d 0x28025a7c5ab0b69 0x2cac26d84df079a 0x11e623c85d096a3)) (q (w 0x13c5a54b5388ea 0x1a4c2c286d09697 0x21fc5aac6a50712 0xf425abc8ad115e) (w 0x16144964b5988ae 0x2d762d585b296b7 0x10de21d84370935 0x2d7e44a86ed10fd))))) (q (q (q (q (w 0x2d8622e84610b75 0x2d8e46786ed1131 0x1a5c5b2c12f060d 0x2c8e2638b2296cf) (w 0x2da617f86710d69 0x180459b87510f49 0x181c30186c496d7 0xdac35086c896db)) (q (w 0x1b6c37688ae96df 0x22b4372892c96e3 0x11842d946e596e2 0x2da63428b6896e3) (w 0x10aa5b9c5ab1695 0xce41cd4b75896a 0x1a4c36d8b0696ef 0x2de630886b0960f))) (q (q (w 0x16645bdc4730d89 0x18045a04b7d8abe 0x2dfe02183b89683 0x64011801f0f4d) (w 0x2e0e22b84d89703 0x2e1635286db0d69 0x8141164b878d0a 0xda43644b89860e)) (q (w 0x2dfe0ea8b7e9717 0x16ea589c8a91625 0x116c50b4b8d83ba 0xb443e44b8f88ae) (w 0x180430285b285a3 0x2e4e35086c69723 0x27fa5cac15302e5 0x18744c44b978c5e)))) (q (q (q (w 0x2e6e342835f1733 0x2e7605584a70185 0xc1a0a7c14f0659 0x2e7e086832d840a) (w 0xa0a5d0c0230775 0x141a141c0950c3a 0x1d3a182c6d7060a 0xe7a5d1c2ab0562)) (q (w 0x1b6c5cd4ba586da 0x6400f87ba974f 0x166a5d4c8ff0046 0x4c42814bab892a) (w 0x1b425d6c697080a 0x1a9436d8b9b1382 0x2ec619e839a975f 0x26825d9c4bb09b1))) (q (q (w 0x1e142cc4bb596de 0x2ee635486b8976f 0x2c9e5938b1109fd 0xdea5ddc5ab0b6d) (w 0x12ac4634bbd86d2 0x1aa43594bbf8942 0x27fc15186ac9783 0x1aca5cdcb9b1616)) (q (w 0x97c1a98bc38c3a 0x2f1e00f8b7e978b 0x2b425e4c01907d5 0x15643bc4bcb8716) (w 0x15643be4bcd8abe 0x12442cc4bcf8abe 0x2c0625f8b0097a3 0x2da25d5c5491755)))))))) (q (q (q (q (q (q (q (w 0x8c58a4bd386c2 0x161447b4b15924e 0x131c28684e497ab 0x15f42c18b1297af) (w 0x152424b859a97b3 0xb2c160825e97b7 0x183c36689268597 0x10145d04bdd8c16)) (q (w 0x28742294ba18806 0x28761df83bb03b2 0x2f7e25a8083085d 0x2f8603d84b5085d) (w 0x10a22d6c60d0b59 0x4c427f4be380ae 0x25c0c14be5880a 0x2fa630d894297cf))) (q (q (w 0x2fae16180a90185 0x2fb6318838b0d9d 0xbfa5f7c0a50179 0x27e25f8c6d50cee) (w 0x11d42cc49f98d1a 0xe7a5f9c491082e 0xfcc23c4bf5969a 0x2cae59588b488f3)) (q (w 0xfaa5fbc5850dad 0xfcc20b4bf988ce 0x2ff65a9859897f7 0x17425ffc0530801) (w 0x2ff4600c47308de 0x29404887b497fb 0x18b2601c0c5018e 0x105c4584c058f52)))) (q (q (q (w 0x30a603c3b30762 0xe8201ac0c5006a 0x15ec27e4c09856a 0x30360d18a4e9817) (w 0x303e2bb849f0b49 0x6540c982a10165 0x304e34a8a589823 0x1ac260ac5550d91)) (q (w 0x18543584c178dd6 0x5543ce4c198d02 0x307602d840a9837 0x260e28a811d1305) (w 0x16ca60fc6170c99 0x308e2d58c218c22 0x1ada612c1230a01 0xa7c10c4c278c3a))) (q (q (w 0x1b7c52c4c2980ca 0x30b603b879c9857 0x102a617c07f0779 0x140c618c5010906) (w 0x30d62f0884e9867 0xf4a61bc6ed1091 0x1fa261cc6f70eda 0x2a5c4974c3b86ba)) (q (w 0x3cc07d879c952f 0x30fe25e892e987b 0x1ae2620c4c70a05 0x9bc5984c438c2a) (w 0x311e26384e0988b 0x862624c3c70b6d 0x4c46204c4b852a 0x313e25985a4989b))))) (q (q (q (q (w 0x14e426d4c518a22 0x19fc55345398a66 0x315608e850098a7 0x168262bc6f10b39) (w 0x15746064c59836e 0x317631886d298b7 0x1b4c62fc2a50331 0x12cc288859c98c3)) (q (w 0x41c1ef84e298c7 0x23041ee88b098cb 0x31a625b85a298cf 0x2144644c6b8dd6) (w 0x31b6259859e9193 0x662637c0890f99 0x17a42db40b18162 0xed41d989f098e3))) (q (q (w 0x131c287894898e7 0x2a062b78a8098eb 0x31de1da83b309e9 0xeba63cc4a30031) (w 0x128c63dc0230032 0x31fe07589da98fb 0x32062d284810331 0x1062557c681155d)) (q (w 0x320e1d883b30bda 0xedc1d881e518e1 0x321613d81fc98e3 0x22e2643c35d0d6d) (w 0x43408e8c8989ea 0x1fc2645c3b50766 0x31f2646c0eb02aa 0x16f42744c7d895e)))) (q (q (q (w 0x323e1ee84e68b7b 0x324631785870da5 0x1aca649c6830d71 0x1a7432d4c9586b6) (w 0x32663528bec992f 0x326e28084830a05 0x3276347850d0a01 0x27e264fc1b313bd)) (q (w 0xadc1cf49f98bee 0x328e1ed89ec9943 0x1b4263ec8c518f9 0x22e219ac3350666) (w 0x15542b98ca589e2 0x1402653c3b50766 0x13fa654c4fd00c6 0x1a6a655c12d080e))) (q (q (w 0x1b9c33d868f0a36 0x131c2868ca8995b 0x1a3c4f94caf8d1e 0x18428149f38cf6) (w 0x32ce25785a69963 0x1f3416780a514f9 0x1f603e848f0932 0x261a53ec687191d)) (q (w 0x131c2858c8f8d06 0x1a0c07f84e4996b 0x32e6263850f196f 0xec41da8aff0291) (w 0xeae1d5814895ff 0x32ee333866f1951 0x212a55bcab70d6d 0xf642144cbd9906)))))) (q (q (q (q (q (w 0xd5c4ce4cbf8952 0x7c63e4cc18dde 0x169c35384af0946 0x231437586150d62) (w 0x40c1ee84e298fb 0x25344e4801e9987 0x33162b8859c9393 0x31ea663c4cb09c9)) (q (w 0x18545e04c7b803e 0x31ee4628c7a9783 0x2722664c2970c91 0x1fc0908405197e) (w 0x32fe2658a7c9393 0x273a665c5770b3d 0x1a40a44ccd8ad2 0xec41d98418999f))) (q (q (w 0x334e30a88ce99a3 0x33562b4856f18f5 0x1ac266bc08d085d 0x118c23284e10cde) (w 0x13346544cd98d06 0x40407a83ae99b7 0x12c404b80c699bb 0x33861b0899c99bf)) (q (w 0x338e3528361155d 0x1d7a672c4a10c95 0x1b6c64c475f8e32 0x2e6e36d8b9a9933) (w 0xe6a673c21d0bf9 0x1fc2244ce98346 0x330e2928cc299d7 0x269e081850f134d)))) (q (q (q (w 0x10b2623c3dd188d 0x2e8463d8a8f19d6 0x33ae44088c51036 0x33ac514c4cd1451) (w 0x33ae44081230d2e 0x33aa676c369060d 0xda45c44ceb93da 0x2e2615b81a5073e)) (q (w 0x22645c489831179 0xb8c26785e3061a 0x1fc42587cd075e 0x33ac034808d0112) (w 0x1a5c18888cb0246 0x13342804b899102 0x33be34b8a2899d7 0x12ac63d4cf19102))) (q (q (w 0x10c4216847b19e2 0x2e244408123010a 0x22040918cee9713 0x11ec23e84fe99df) (w 0x22040918cef18f6 0x1f344b487f099df 0x219c6418071150e 0xebc0fc81fb1096)) (q (w 0x101c24385c5116a 0x198c33984c7099e 0xec41da850109fe 0x1a5c18888cb0246) (w 0x33c65c488b11102 0x198c3398cd30b7d 0x48c67884830a06 0x1f32241c8810d2e))))) (q (q (q (q (w 0x293c24c87f1037a 0x6741d883b3082e 0x33c6187884a99a7 0x2bfa679c8810bda) (w 0x1a1c2704cd399a6 0x334c67bc8b519eb 0x14042aa8cd5117a 0x33bc2418c7b099a)) (q (w 0x232c5c488b119e6 0x220434b81230622 0x33562638cf48907 0x198c677c6730b7d) (w 0x334c2aa85010c2e 0x33cc2418cd5116a 0x1a5c18888cb0246 0x120e5c488b11102))) (q (q (w 0x1fc40388a871361 0x2bfc0e381c10f9a 0xed424188bd19a2 0x33cc66a88b50762) (w 0x220418888cb0246 0x32f2241cb891162 0x22c42418069061e 0x220418888cb1712)) (q (w 0x171464285be8907 0x137257fc6630ce6 0x3741d883b5191a 0xb8c65f88b515fe) (w 0x22c4042807f075e 0x1a409f81391906 0xc2c433830f1096 0x37644083111196)))) (q (q (q (w 0x4340a481ab0fe1 0x137427a80df01d6 0x4e61d883b50766 0xc2c43380dd19ee) (w 0x2e2624188b91102 0x2e2457f810109c5 0x219c06e8139116a 0x22e4440830b061e)) (q (w 0xc2c44040dd8906 0x120e07a8cbe8273 0x3725c4c5f11161 0x48c6444c858be2) (w 0x32261da83b3021a 0x320c2c6806919a5 0x134459588b1180e 0xbdc11085d4991b))) (q (q (w 0x37c07f87f10686 0x1c43e681b30292 0x32144588c8300d2 0x3742ec83b70766) (w 0xc3c425830d1132 0xc44465830b10ce 0x6941d04c859102 0x1a46418b88997b)) (q (w 0x137406f81ab0292 0x321445a8a870fe2 0x212c06e83b1076a 0x232c1858867061e) (w 0x220464488810622 0x2a1e30c85c281bb 0x232a5c4c68112ed 0x1bac4ce4c838622))))))) (q (q (q (q (q (q (w 0x164c46788bd190b 0x32fe1cc839f0672 0xb54669c697060d 0x1afc278865b1172) (w 0xed41d983690d86 0x219a35fc881076e 0x1c443a24cd58616 0x88c05a820d00e6)) (q (w 0x2262003c00d000e 0x220465f8073861a 0x81414786bf000e 0x2cac2ea85d1180e) (w 0x103c1db83b319a2 0x1ac2003c4d10bc2 0x1a0435286150db6 0x234c35fc8cf016b))) (q (q (w 0xa3c3164007800e 0x1e0c2ea85d10e23 0xecc27a810f0e46 0x4400683b50872) (w 0x22e44f885e1076e 0x22d4290850f117a 0x1e1da83b3000e 0x1a9421cc69514a1)) (q (w 0x233c46985550c4a 0xecc4f884f10ba2 0xede44083b7076a 0x22e41db85e319e1) (w 0x22c42948519117a 0x322c06e8881000e 0x16ca06ec8811906 0x31c442543b796f2)))) (q (q (q (w 0xc4418788671196 0x23043c1c8810616 0x31c467840dd81ba 0x2cae34184e094a3) (w 0x29da645c1c10b45 0x1a5459f4a778d2e 0x27c42aa88d3167f 0x22041da83b309e2)) (q (w 0x148428788bd1172 0xf7452888c0997f 0x6dc2cf848f180e 0x329c65f80dd1102) (w 0x4e609c8867119e 0x119c63d857b1949 0x1b3c35885550912 0x3741da83b315e6))) (q (q (w 0x1b6c35288810d2a 0x22041c488cf0d06 0x31c403e884a94a3 0x166446088b119ba) (w 0x68c1f183d709ca 0x15542c187f118f6 0x131c2808cb90afa 0x234c4f888b90d2e)) (q (w 0x22041da83b314a2 0x4e445e868301ba 0x220466a88cf197e 0x2204641888100e6) (w 0x17a42f68c6680e7 0xc4418788cb1096 0x322406e888100e6 0x189452c40739102))))) (q (q (q (q (w 0x15d45cb407d8d2a 0x22e40878c7681bb 0x440068c7d0a2a 0x137407587f10382) (w 0xc2c43383b50762 0x1a0403988b51102 0xe62006c7831182 0x1c7400640118656)) (q (w 0x10d446785510f1e 0x137407584d9087a 0x219c1da83b1117a 0x1cc45a88810616) (w 0x1e0c35f88c0801b 0x69463781488273 0x37c1868899033a 0x212c64683b109ba))) (q (q (w 0x27c445c8123061e 0xc44465813911a6 0x3444083b50766 0x333a21ac073116a) (w 0xe84177822f0356 0x212c1868899086a 0xec426e80df061e 0x1cc45a8a1f0fe2)) (q (w 0x22e4091830b10ce 0xecc09c88d313e2 0x10d6440800d076a 0x22c221ec27903f9) (w 0x10d4003c519000e 0x234c4f888b90246 0x232c3c188c10272 0x341da83b30622)))) (q (q (q (w 0x48c00344359102 0x4e446989f11172 0x232c3c188c10766 0xed4440800d0622) (w 0x1c4ef8c8c800f 0x10d415b87cd037a 0x234c4f888b90246 0x287c06f87f10272)) (q (w 0xed41d9800d09ba 0x232c18688990762 0x219c187884b0622 0x1cc45a88810616) (w 0xc3c465884b0bc6 0xe6a003c8810622 0xe24183400d8656 0x20c21440738d2a))) (q (q (w 0x6401187ae8107 0x1eba09cc8f1003e 0x282a195c0f301f6 0x16c20643b387fa) (w 0x10d62138431090a 0x9dc2bac04303f9 0x1ac433685c1145a 0x1afe3738615133a)) (q (w 0x8323c1c3610fdd 0x1f362e885d5051e 0x1fc61ae86ed0d6d 0x22e612f83551771) (w 0x233e07280ed0e11 0x7a516c4cd1999 0x304a528c49f0952 0xcbc12f4b979382)))))) (q (q (q (q (q (w 0x1ad4358827f1773 0x22ee45d82f2980f 0x302a609c687188d 0x26b2605c693099a) (w 0xcc37e49ad8232 0x135c17982f705b2 0x311e3bc86a28dfb 0x1752633c3111021)) (q (w 0x31be0e981cf07ee 0x1c3263bc519103d 0x11dc03a862d0efe 0x1dfe2e985d5056e) (w 0x31ee0e981cd1891 0x1c3a503ca0716b1 0x117c03a86130f02 0x20bc58d85b718f6))) (q (q (w 0x74c0e6800b000a 0x31bc3bf470f8482 0x20423bfcaf90456 0x1a45a447818616) (w 0x7c01181ca9637 0x178c3bf41cb8032 0x7340058005039e 0x1f02122c24503a6)) (q (w 0x123c25a8599034a 0x31be19c86b88eff 0x266263ec62f19c9 0x179c63d4c838a52) (w 0x1f941a182f098f7 0x7440e481c1102a 0x32263c0880d039a 0x320c4178c7b103d)))) (q (q (q (w 0x32263758c891832 0x20f2646c3391389 0x74432d869d1912 0x912644c4bd03a6) (w 0x1dea122c9330aba 0x2c2ae8557136e 0x310a3bdc24b001e 0xf423483ed0d02)) (q (w 0x1c3a1f6c4d10306 0x17c45a48af9056e 0x1dfc1f7842b0bb2 0x14bc122877b09e2) (w 0x12f426884ed0292 0x1f02122c8391056 0x17b415b881f0112 0x914034822b044e))) (q (q (w 0xc3440a811b07da 0x196c34e883d039e 0x734178833903a6 0x20344158a1f0fca) (w 0x20e464484bd0f02 0x89e404881103a2 0x89c122c30f1021 0x7340e882f4844f)) (q (w 0x37c387c781101a 0x287c3f281ab044e 0x203425e8c891056 0x89e63388390f02) (w 0x1ad23bdc33913d5 0x19bc274477f8672 0x1dfe341877e936f 0x2a2a4f5c6311599))))) (q (q (q (q (w 0x2340a44af98576 0x18442dc882e9887 0x13a435b899d0782 0x74c0e6877f0cde) (w 0x89c41186830672 0x3c22dcc0df107a 0x3c002834b0ebe 0xbd2120c24b0482)) (q (w 0x7340e882f10b72 0x169a125c781101a 0x1bac41e45b988fa 0x297c420475f8496) (w 0x90436f816f02d2 0x906113883d102a 0x744261869f0cb5 0x43c4ec46df83a6))) (q (q (w 0x2c2cc877f8726 0x154a52fc55d001e 0x1dfc2cb4c8988b2 0x157436f8a5f1912) (w 0x1c743ca86db1082 0xd0c07887170e36 0x20ac38782f10482 0x140e8824b0ebe)) (q (w 0x20f40e6800f0016 0x163c0880d044e 0x2df4237865113e1 0x3e1708aa88017) (w 0x10b2113c48f0b31 0x20cc0e5424187de 0x209c09188108397 0x11fc31a424b800a)))) (q (q (q (w 0x52223fc6450c9a 0x20e42f181b51636 0x202438780df18ce 0x178c11546df8632) (w 0x524034830f1012 0x73438780df039e 0x1f940d58c671072 0x7340e882f10686)) (q (w 0x20544088781101a 0x9d416946df8dbe 0x1b7e12586de8e37 0x1ada38ec04307d1) (w 0x1854178875f8672 0x208c40f8c7b105e 0x74436f850f0a32 0x20e40028827039a))) (q (q (w 0x1b7e3c0880d18ce 0x16960e384b70b49 0x26ea36fc6df1079 0x1894510477f86ba) (w 0x135464b86b88f2b 0x72a0e9c1d303a2 0x31c57d80ab012e 0x1f042cd848f018a)) (q (w 0x8a403882a9072e 0xc3c0a388091692 0x3ac3f2882b028a 0xce40e981cf1022) (w 0x1a040e881cd05e2 0x1c3c63d882f0c2a 0x1e0440686ed102a 0x319c41c86df0a2a))))))))) (q (q (q (q (q (q (q (q (w 0x14413850f1046 0x17b418788088397 0x319c41c88110396 0x144138c77107a) (w 0x319c2f18838800b 0x1f020e5c2451012 0xd0c15b87e5037a 0x92c1d58149102a)) (q (w 0xbc40e78229000a 0xbd406f8b4900d2 0x74412288090dbe 0x72c0e68781101a) (w 0x72e33f8bd6800b 0x304a0e6c4c71939 0x149424141cf8a16 0x74e34589a683a3))) (q (q (w 0x2b9a122c6ed0efd 0x176c562424b8dc6 0x120e2ed8abe8757 0x2f0226ac5db16e5) (w 0x1a5c626468b8d02 0x1c3e29488c88dbf 0x2d3a3bfc6db19c5 0x14644e447818bb6)) (q (w 0x1f9637289668f83 0x1afa404c695175d 0x1a145e2467d8cfa 0xc1634b83048d7f) (w 0x2e3a406c1ad1805 0x17bc33e481188b2 0x20563498b9a8cfb 0x280446782df09b1)))) (q (q (q (w 0x106424a849100d6 0xb7e00280ed082e 0x207e2a18549087d 0x13642ca84951401) (w 0x141c4678555103e 0xb7c1f783f307f6 0x284a411c00501da 0x19bc2de48278b56)) (q (w 0xd8435a86b716d2 0x8c5e345bd8212 0x109432586331057 0x8041f5823b0472) (w 0x13a412f804308ce 0x1a9c0ea827b09ca 0x1adc307866f0d52 0x4241b089ab16d2))) (q (q (w 0x178c61a40438d06 0x8062ed88268213 0x8e644d8c8d10d1 0x1eac316423b8bce) (w 0x1eae0f582f4884b 0x27fa417c0051871 0x1b8c63448338dba 0x20f623386b69073)) (q (w 0x282426e88cf103d 0x1a5459e4841800a 0x259e1fb85d09193 0x12ec57449a78b56) (w 0x2e024e4c4f1082e 0x1a5433c4a13922a 0xd7c35b4a218d4a 0xc2c44a435f8c3a))))) (q (q (q (q (w 0x42a554c87b14bf 0x1592085c01b002a 0x141a573c7590f2e 0x58a58dc693099a) (w 0x2cf60cc819b0356 0x1437b871701dd 0x2e0613181f09693 0x16dc2d9826f0c25)) (q (w 0x8c3e14b8f8caa 0x2e6e3ee801f0032 0x27fa2dcc5b90b41 0x12bc2d14baf8db2) (w 0x2f162848b2a9783 0x5f4150827d1771 0xa860ca899702f6 0x2ee6030806509fd))) (q (q (w 0x2f1e02b805b09fd 0x1b12041c3df0105 0x26825ebc69f0ac2 0x300e00285610ac6) (w 0x13a2609c6dd1191 0x165a61ac6610ce6 0x2a5261cc59908b2 0x1445f4a95800a)) (q (w 0x280e0028a02917f 0x1bda56fc00515bd 0x1400946f7800a 0x1bee00286fa8027) (w 0x1c22500c0051401 0x1437f4709800a 0x1c1600287048dff 0x1d423a7c0050e9d)))) (q (q (q (w 0x143a54751800a 0x1c0e00287028e97 0x2d423a3c0050e8d 0x145da4b51800a) (w 0x268600289a0976b 0x2e8a5a3c005168d 0x141274ba3800a 0x1dd60028774849f)) (q (w 0x1bf25b5c00516d5 0x1445d46fd800a 0x1600288ce9177 0x233e293850f1201) (w 0x313607980fb1199 0x2232633c10d09e5 0xc3c44a4c698bb6 0x31ee3ad879098ef))) (q (q (w 0x17c44f44c979912 0x32761fd85d493d3 0x32963c282b51341 0x329e47d81e510a5) (w 0x32fe47284990fc1 0x9e4323848d0181 0x117c3094ccd8c3a 0x7942d588270b6a)) (q (w 0x9ec139864699a3 0x1c3637b870c99ab 0x8363a587430419 0x1b2a3a1c68d175d) (w 0x14dc6234baf8ac6 0x1fca5a8c65b16a2 0x242c0118019003e 0x3376384843e988f)))))) (q (q (q (q (q (w 0x338e24883f1082d 0x133c34b81290a01 0x6040c281828253 0x6160f282f48303) (w 0x275a4f5c9eb1855 0x14542d349d78ce2 0x9fc0c14c2b8392 0x14fc0b142818502)) (q (w 0x2f1c0a440db81b6 0x2f1c4b9453f8242 0x29da4b9c1211772 0x1bec4c64a778246) (w 0x94412c83648df7 0x2ee60f482f0931b 0x2d224efc51913bd 0x155c3be4bc78196))) (q (q (w 0x1a4c5ee4ce58ab6 0x33725eec019162a 0x14942714cf18786 0x33d61ef810119e7) (w 0x288e17a86571445 0x182430786810d65 0x16fc38e85c099ef 0x1c763068609088e)) (q (w 0x182467cc6b71245 0x33f62e1891499f7 0x18241ee86870b7d 0x7741ac4cff8c1a) (w 0x1834304822f083a 0x3406186889086b3 0x19e2681c6811245 0x183430784c70d2e)))) (q (q (q (w 0x341e64989229a0b 0x1824307867b0d61 0x17042ba85be9a13 0x183430482570aeb) (w 0x343607288f09a17 0x2cf2687c4c50cb5 0x344600d806300be 0x6c030805d1679)) (q (w 0x344e375892280c3 0x285268ac4b70c86 0x33f250ac06300be 0x33f630483c1078e) (w 0x294a68bc30b10ed 0x58a529c60b0c1e 0x66e0cc819b035a 0x35602080d50775))) (q (q (w 0x52407d80f30775 0xce46494d19837a 0x183c34186b09a37 0x7cc2e04d1d8c12) (w 0x182412e825b122a 0x131c5e241f38c1a 0x1a0c2638aa6978b 0x348618788909a3f)) (q (w 0x341a555caab09d1 0x341e304860f0672 0x1ae2691c6951121 0x23145984d258d02) (w 0x245434481f29a4f 0x34a601781ec83e7 0x34ae13582710b69 0x178448a8cff11c1))))) (q (q (q (q (w 0xd043a84d2d8bb6 0xdec4974d2f8676 0x342668489229a63 0x280a699c089085d) (w 0x224269ac2d705b2 0x1a5c4c14d378622 0x2f841dc4d39898e 0x2a3e2138bdf151e)) (q (w 0x242a5efc0890855 0xb4c304860b1a2a 0x3404690825b04ae 0xeac2628a0297c3) (w 0x345646285ff13e2 0x294033812b1121 0x18a43a5412b80f6 0x32450186ff157e))) (q (q (w 0xfbc09583ff0ed6 0x16dc0f081e71a2a 0x33fc1ef89150b56 0x95c16988c50bfe) (w 0x178c2ae8b6f04b6 0x34dc48f8d2110b6 0xf0468088a917c2 0xfb41b088768257)) (q (w 0x37c40f81ad000a 0x271c26c83ff1002 0x12f450583b318b6 0x183c1e0812b11e2) (w 0x190c37a88c50bfe 0x96c12b82d3096a 0x1af42c5860b0c12 0x22a45f08d371a42)))) (q (q (q (w 0x12d45ef412b9a02 0x348412d825705a6 0x4ae47f812b1a02 0x2941bd83690335) (w 0x103403189f10036 0x16242ae812b07de 0x1144226825d11fe 0x1af412d825705a6)) (q (w 0x2f842c58d011a42 0x27ec51c8cd28037 0xe7c400812b86d2 0x22a4154819d035a) (w 0xe7a0cdc12f1a02 0x22a415481a30256 0x10143b5412b9a02 0x146407980fb151e))) (q (q (w 0x66c095880113be 0x2f8441b8891025e 0x95c69082d3096a 0x6e00d825b1a02) (w 0x209a095c5191a65 0x245447883b3878e 0xb7443b8d0b1a0e 0xda466983ed8cca)) (q (w 0xaa408e83a1073e 0x216c2f1801b11c2 0x22a469b891f1a42 0x79448a4a399a02) (w 0x21dc68582f1151f 0x334c16a866505ba 0x2f7e42d83690726 0x1c721f6c3ed10b5))))))) (q (q (q (q (q (q (w 0x23c41d989150d02 0xc2c43b8d071246 0x47451c8bdf0732 0x178c00d88e10552) (w 0x34dc48f8d2110b6 0x28e64488d011152 0x21dc5efc1e3045d 0x231437d830b00de)) (q (w 0x19542628b4b1122 0x15741fb892f09ee 0x6c4708a3911fe 0x34dc48f85e317c2) (w 0x6e690885b0552 0x199443b8d0b151d 0x28e642d83070616 0xb541f682f110ed))) (q (q (w 0x46c51c83070616 0x348442d85e30712 0xfb600d89270d2a 0x224251cc3f7152d) (w 0x1c3403a43ed87da 0x2a3e36d89228e1b 0xfb447084b50c86 0x6c49386090c16)) (q (w 0x95c6808d2105a6 0x1b8468443ed84b6 0x6c49383ed123e 0xfb61c488908037) (w 0x182c3078d230d9d 0x3cc3b543ed87da 0x6c31f83ec952f 0x1cee39d874a87db)))) (q (q (q (w 0x248a5f0c11d09fd 0x183c28c85fd155e 0xe6419c801b0c7e 0x34044548d370552) (w 0x140c2118d1899ff 0x33dc33185fd175a 0x68c40089230d66 0x4bc67f8aa31216)) (q (w 0x1a5c30488370c1e 0x190431f82d31122 0x67400d825b04ae 0xaa41cc8339073e) (w 0x190668088a91a6e 0x182430783391561 0x140c60e81488d67 0x143c41188f09547))) (q (q (w 0x171c4708aa30782 0x79406f891513be 0x1acc17882f303ba 0xb7443b89831216) (w 0xc1c16a86650cee 0x19041b4812f0336 0x95c42d82d30c7e 0x18242ff844d04b6)) (q (w 0x6c2ec88c50c1a 0x8f444886971a02 0xce467c419b8036 0xaa430483690732) (w 0x6c31f8d011152 0x1bea11ec11b060e 0x1ac4491464181ca 0x183c31f823d0cba))))) (q (q (q (q (w 0x8f6448801b0c12 0x1bfc36180cb0d75 0x1064110806b0bae 0x171c47083c107ee) (w 0xdb448a874b0be2 0x78c0f281df06d6 0xbc4179839903ba 0x224416e88770d66)) (q (w 0x18242ff885b0c7e 0x176415488c50c1a 0x249c68088a90036 0xb540cd88ff07da) (w 0x6e690823d0cca 0x66e02c82350431 0x86410b80650dbd 0x8f60328cb0846b))) (q (q (w 0x86c20585850609 0x96c305860f047a 0x131c349801b089a 0x294c448421b8a1e) (w 0x8dc11885c085bb 0xb7434a82170463 0x28e456389150d0e 0x814306860904b6)) (q (w 0x8c216ec5e10036 0x8c600d860d0c12 0x238410d82dd11fd 0x17418181988437) (w 0xb4c10c82170372 0x8c408685551216 0x1a1c55984f113e2 0x2b1c2ea89150caa)))) (q (q (q (w 0x81412d825707ee 0x340410d89270036 0x13f216ec8e10bc2 0x1a5c109840b0ae6) (w 0x142411a84c7089a 0x23fc448825b0036 0x1a1c118421385ba 0x1b0c3418a0e860b)) (q (w 0x69432185990dea 0xb3c3ee84b90932 0x8dc1828915157e 0x1134223860b0c1e) (w 0x6c10282a90c12 0x22a4109890b0d32 0x249c47085e11a02 0x143c11a42138436))) (q (q (w 0x96c16e88ff0426 0x80468b42138036 0x10a41e083dd122a 0xb4c25a82170336) (w 0x84c10c806504ae 0x216c680801b04b6 0x2b7210dc2130a4a 0x81428e83ab07de)) (q (w 0x6c109825b0336 0x8d610d8305122a 0xa4c31687510f65 0xe841cf83211a56) (w 0xaa42ff87dd034a 0xeac55f84770b56 0x340445482351216 0xc1448a82371a5a)))))) (q (q (q (q (q (w 0x8d600d82050436 0x8d216ec5250425 0x2cc211ac21b059e 0x1664137853308c2) (w 0x123c2db85b30b36 0x694216842f0782 0x96c0cd88c505ba 0xfbc31385ab0426)) (q (w 0x2afc16787dd0756 0x8dc6968d011152 0xc1448a801b040a 0x2b7211ac21b046a) (w 0xfbc11a890b0a3a 0x86c18289150756 0x6c0cd82050426 0x194205419b84b6))) (q (q (w 0x86e68182308427 0x171a11ac2330035 0x540ee83e91a06 0x8dc42d82190452) (w 0x1834304844704b6 0x178400d82050552 0x1c7211bc19b11c2 0x66e0cd82371a06)) (q (w 0x1a2442d89f50b81 0xaa4306860903e6 0x7ce2d7801b040a 0x248c34082311a15) (w 0x66e0cd85f103e6 0x66c2f1821b10b5 0x286c690885a8337 0x176c00d82050552)))) (q (q (q (w 0x85a0cdc19b122a 0x66c43b82350616 0x85a0cdc01b04b6 0x6c12d82350622) (w 0xbc200dc19b123e 0x19544b3419b83ca 0xce41cc41f3925e 0x86e0ee85c6842f)) (q (w 0x1b12118c03f03f9 0x167a11ac55f0c4e 0x13c211bc5730a12 0xb761fb84c30ac2) (w 0x8ba182c7051745 0x1b121f6c1e10562 0x29aa25cc47308e2 0x1ace26582e3024a))) (q (q (w 0x1b7e0f383cf0b6d 0x1c7610583ff0755 0x125420e845d0b35 0x259e3418b229047) (w 0xb543418d0511fd 0x196c478892f1122 0x165c29b8b050a6a 0x283e1b58b9293eb)) (q (w 0x271a529c51114a9 0x183c5134a558782 0x289e49386950c16 0x1cac35082d7029d) (w 0x23142ff875b1342 0x29ae1e28416829f 0x183430486810b8d 0xdb41b5874e8c1b))))) (q (q (q (q (w 0x2c8e18588909563 0x245226ac4d514b5 0x2004306834313ba 0x37c07d803f0082) (w 0x17f434083589727 0x34dc42d82b700e2 0x12dc3ee830f11c2 0x1914324848f0966)) (q (w 0x6c304860b0dd6 0x242c49188911152 0x8bc0ef8ab0983b 0x32c615b80710732) (w 0x26b267bc477087d 0x340460e4cf980ee 0x33fe10285d6983b 0x191256ec08d15b9))) (q (q (w 0x6c304860b1a26 0x242e60e85d91216 0x12d42cc81a50fb9 0x1c3260ec90b091e) (w 0xbdc11782d90062 0x6941c9839505e2 0x2cc2681c90b118a 0x341c1a088f1160a)) (q (w 0x2daa682c90b118a 0x2ff468283a10562 0x103c5b7836d1a06 0x1e0422f871d0b56) (w 0x17c448a820103ca 0x6c2ae8c1d0c8e 0x247c48586090c16 0xd046934d039a6e)))) (q (q (q (w 0x292c4e6893105e2 0x1e0422f8d0306f6 0x17c448a81e50402 0x18243058c1d0c8e) (w 0x157469b891f0036 0x2b3c44d4c1d9216 0x1a0c685891503fe 0x524063852f0c7a)) (q (w 0x1dac5c980810122 0x20043ee8155014a 0x95c0d181a50726 0x242c2c58d370036) (w 0x26820ffc85b10ee 0x341c1a088f1160a 0x2b3e48588c50bfe 0x2684681c4c3125d))) (q (q (w 0x124456783a10562 0x6540ff85991872 0x17fc1b4836d0332 0x11342c58589118a) (w 0x15745b784ed08a2 0x216c60e88e11216 0x7fe4938b2310ee 0x2b3e485855d1a61)) (q (w 0x23c4682c3c71135 0xe4c60c8d1d122a 0x7fc324848f0b32 0x183c60e88e1159e) (w 0x157400d86090c16 0x2c8c43b890b124e 0x7fe491811b10b6 0x1f74567c2b713f5)))))))) (q (q (q (q (q (q (q (w 0x6740d581b31002 0x30740ff831e983b 0x2c8c43b8d3710b6 0x193c2e941ff871e) (w 0x7fe69081fe9a13 0x22a2689c0710835 0x342a0ffc1ff1a02 0x2a3c5134d0b8d02)) (q (w 0x327a0ffc1ff0d7a 0xb9c18f4a278a4a 0x7fe0ff8890951f 0x345614682930ba5) (w 0xbc411482d50659 0x191468586f49a2f 0x34dc00d86090c16 0x2a8a37ac90b0b16))) (q (q (w 0x39433b88f10a1e 0x11341028a0319a6 0x1a5c09188c50bfe 0x143c6864d1d81be) (w 0x1a403581490dfe 0x26ba686c0df118a 0x207c47884c70a1e 0x165c2cc84911246)) (q (w 0x3474686822d072a 0x23fc09188c501be 0x1d4460e836903fe 0x21dc4858b6f0e96) (w 0x23842ff836d0616 0x195c1058c9c9a3b 0x238468e82f3117e 0x77c48a86f50be2)))) (q (q (q (w 0x23142ff81e303ca 0xdb442d830b10ee 0x248a37ac8a9124e 0x1e2c21f849b13ea) (w 0x2df42cc8c390ea2 0xe5415b82b11746 0xbc468b86530cae 0x249c5b7836d0dea)) (q (w 0x1a5c09188c50bfe 0x242c1b481ff11fe 0x216c454830b10ee 0x1a5c305860f17ee) (w 0xc3c1b481ff11fe 0x183424a8ab48deb 0x27344918627176a 0x242c46285ff0d96))) (q (q (w 0x182c3078bf693eb 0x24544fa88e0956b 0x7740f2822513be 0x292c17982f101be) (w 0x48c55a8225924e 0x6740ff88ff0d2e 0xac41cd81a50fba 0x1bd448583990556)) (q (w 0x22a442d830b10ee 0x27d41c4822493eb 0x1f741cc82b10556 0x242c1cd819d034a) (w 0x21dc0ff88ff0246 0x216c37a88a90616 0x87c1784225861e 0xc3411288908deb))))) (q (q (q (q (w 0x68452742259122 0x6944ef87dc93eb 0x21da4efc90b033a 0x198c35c48779646) (w 0x224255ac6090c1e 0x288a591c519175a 0x2454511c1e5078e 0x2c8c47083e90c1a)) (q (w 0x3cc49a876b156a 0x111c12b80df1726 0x349a49ac85b11e2 0x7942d5878117fa) (w 0x150c35c8681122a 0x183c4ef85971872 0xce40ff88ff0c12 0x341c47889230682))) (q (q (w 0x247c43b890b044a 0x183c6924ab59a6e 0x2452304c3390c12 0x23c449186090766) (w 0x216c43b82251a0e 0x23fc49a8ab48c13 0x2004491833903fe 0x21dc1128d070686)) (q (w 0x47430488e110b6 0x89645481ff11fe 0x133c171c2e314d1 0xc3469082248c13) (w 0xf1c4ba42259122 0x3ec64f49239412 0x14640fb876b0166 0x7fc47f844d04b6)))) (q (q (q (w 0x2bc249ac2250aaa 0xf0434083591a1a 0x77c02289150e96 0xe5468b81dd03ca) (w 0xd6607d8a44808b 0x113412d876b0166 0x30740cc819502aa 0x25d6112855506d2)) (q (w 0x344466986770a0d 0x1554228825d00c2 0x8940ff88ff0d2e 0xe8415889a080c3) (w 0x23142ff858f0a92 0x166a462c90b044a 0x31c24788c5008a 0x3ec048833906ce))) (q (q (w 0x2cc4ba80270102 0x24d447080610ed6 0x30740ca819902aa 0x15642af836b06da) (w 0x95c1b486d7124e 0x97412d860b0c1e 0x155400d85ff089a 0xb9c48588a9044a)) (q (w 0x1160ff88ff0d2e 0x34644ef8ca10fb9 0x13fc3b5808501f6 0x20dc28c812917ca) (w 0x8942aa81ff11fe 0x96e07d8a968167 0x18243b581ab1489 0x17fe0ff88ff04b6)))))) (q (q (q (q (q (w 0x33ea305c1a51941 0xfbc20b8cfd0c7a 0x314247830300ce 0x54052806103fa) (w 0x6c12b85ff00ee 0x6ac05988e105ce 0x21dc022860b0fba 0x186485885b1152)) (q (w 0x136c1e180e5029d 0x15642af84bb09b2 0x18f42058bdd0a0e 0x1dac0488081018e) (w 0x1134223825b0c12 0x8942aa801b08a2 0x7fc47f86971216 0x6e0d588e102ca))) (q (q (w 0x540fe83e90c19 0x341448a8d0b0036 0xe642c782b10556 0x18419c83670736) (w 0x2cc470860b0fba 0x111c12e8257008a 0x22a4268885b044a 0x6e43b82e71216)) (q (w 0x11663f8659143d 0x114400801b063d 0x34dc454887705ce 0x50c0c1401b9216) (w 0x6e680801a80c3 0x143c2aa8a771121 0x23c411281ff11fe 0x310a00dc30f0036)))) (q (q (q (w 0x1a042e040b38a32 0x195417785b6829f 0x2242112ca09145e 0x7fc47f811d0036) (w 0x6c2f1885a8037 0x6e1878d37123e 0x22420ffc0ed0dfd 0xd14558401b8036)) (q (w 0x1445e342578742 0x1c25e893309e2 0x9762bc8c1284b7 0x2bca1b3c033045d) (w 0xffc27a44478dba 0x8b40248a5a889b 0xe62228c20b07fe 0x17fe16d83290646))) (q (q (w 0x18361e68b7109b1 0x2afc1d584770c59 0x1ecc59b8781043e 0x2f4a307cb4d0f4a) (w 0x14dc32d476b8dd6 0x8a40f08a948fbb 0xffc26a4801957e 0x1d6c3c8855089ab)) (q (w 0x121c052840c906f 0x1542206c42b018a 0xf3426c485b8876 0x1c2440f843f10ef) (w 0x1e0e1ab87829123 0x228c43f825d115d 0xca619482da9153 0xc2644a83091159))))) (q (q (q (q (w 0xb6a462c0530455 0x1b120f8c1f10486 0x225a470c6b90d3a 0x1dfe44687ed0efe) (w 0x1b1a478c4570b35 0x201a47fc6a10b9e 0x267460c83610d4a 0x8ac5c0822c9217)) (q (w 0x247e3bf8894922b 0x10560158415105d 0x286a493c1570321 0x95c1cf49358b9e) (w 0x21f24bacba304af 0x218c43d887104ba 0x2a5e1a182f693bf 0x9c43094ab583ca))) (q (q (w 0xff44d04b2385ee 0x2dc638282da969b 0xbda5c0cc6b0f8d 0x33da5c9c34103d2) (w 0x2ac436486cb0a6e 0xc2c43f4bc78e0a 0x2f763758c8297a7 0xc2c51b81b7112a)) (q (w 0xc2c4454be58b5e 0x2f725f2cbe517ef 0x28d443d8c13836e 0x13742d78be510e2) (w 0x183c2ff4be5897a 0x196c06787050e12 0x17fe02880070b56 0x183e442825d11cd)))) (q (q (q (w 0x18b43c0821f157d 0xc2c44b4c1d966a 0x328618587ec993b 0x6dc6414cf79356) (w 0x33f6185888499f7 0x2f5c680c5cd0cb5 0xff45694d078a6e 0x1c41780cf1a0e)) (q (w 0x342e278805108ba 0x343630a85f10c99 0x1b74688c6a51831 0x13c41fb8d0a9a3b) (w 0x2192685c4bd1266 0x341c5a64d2197a6 0x2dbc158874b0e92 0x8bc11582871a42))) (q (q (w 0x342c001802b0066 0x12f4278845d000e 0x25ac1b08ca0969b 0xff45698547193a) (w 0x2aa44ef868508ba 0xfdc4ef8bf7000e 0x247e185891e92d7 0x21ec43e8d1d10e5)) (q (w 0x247e2a3891e9a0f 0x1c3be8721021d 0x341e68388709a17 0x1d14691c707021d) (w 0x247c1fe8d0a9a4b 0x25ac0018d0700a2 0x12f4278845d1266 0xfc466e491f969a))))))) (q (q (q (q (q (q (w 0x14a464f496b8792 0x136c48f84dc969b 0x218a48fcbe5097a 0x342e1898d07861a) (w 0x3444490491f923e 0x2db44928d278dc6 0x2f9448f89091226 0x2f1e3848bc6923f)) (q (w 0x11dc2cc8395175d 0x2dbc15589a108de 0xff410489a0975f 0x2ebc696c22d17cb) (w 0x13c45e98b6f07da 0x2eba699c543097a 0x32f403a4baf8562 0x207c5f287131a56))) (q (q (w 0x1c2d583fd1002 0x2dbc5d780758a86 0x12f4278805117a6 0x1c69985431266) (w 0x11741f68d2c8e27 0x2ebc03a8b6f09e2 0x1c389886516de 0x12f4278805108ba)) (q (w 0xf1c1e785431266 0x1de43d88c1c80eb 0x1b6c67b47138556 0x200664e86a5193a) (w 0xc9c0084baf9552 0x1de42ff80118d46 0x152c5d74327800e 0x24c438945ff80ea)))) (q (q (q (w 0x2ebc4988326975f 0xf3c03a85ff10ca 0x12f4278845d000e 0x43a03ac5431266) (w 0x207c56987270006 0xc9e2a1845d000e 0xc9a1b3c02b06cd 0x2ebe02885ff9262)) (q (w 0x14403a8c3f0bfd 0x342c49984bd09e2 0x21d4185888e80eb 0x137448f80750bff) (w 0x2e3203ac4bd09b6 0x247e35b8b690c22 0x3a42a3854f19b9 0x247e375891e96d3))) (q (q (w 0x1fb4074c0e90df5 0x2e36065800706c2 0x37c185888b123e 0x12f4278805109ae) (w 0x8ba48fc0751266 0x223260ec029005e 0xc2c4458b8d190a 0x24cc25e84f100a2)) (q (w 0x247e52f891f00ea 0x30745c6cd231745 0x32f637d80510196 0x222c3f686dd1355) (w 0x327418589ab8d4a 0x32c00380e914be 0x24cc25e84f100a2 0x181c302865a99bb))))) (q (q (q (q (w 0x297e4008a5e8c0b 0x1bea48fc2e7123d 0x1c67bc4f100a2 0x13640188d238196) (w 0x24cc25e891f1a5b 0x33da48fc2e700ea 0x33de0038933097a 0xbda156c2ad0e95)) (q (w 0x292a699c1df0682 0xbd417b822f0722 0x190269bc02b0066 0x34ee003864181da) (w 0x34cc22e8d37178d 0x1c65e4bc789ba 0x21945b780cb00a2 0x13c448f807510ea))) (q (q (w 0xbda65ec933097a 0x1bea69bc1df04ca 0x34fe0288d3d800e 0x20da6a0cc851149) (w 0x1b24365869f08ee 0x1dcc1fb83d29a87 0x31fc6a1cd431562 0x77c19c8d411a8b)) (q (w 0xb6417a82f303ca 0x2db4278800719ee 0x12f426d84dd08ba 0x31fc0f28d429a83) (w 0x34cc5e382d905ea 0x1440038d411146 0x11745b6893309e2 0x350625e84db09ba)))) (q (q (q (w 0x228c45283391909 0x78c1e78bc705ee 0x136c26e8d410006 0x12f42788051000e) (w 0x32f469d8b6d1266 0x24cc25e84f100a2 0x12cc2f88426997b 0x341c65e44278a52)) (q (w 0x2c8c4264d07923e 0xc344464b2383ca 0x350e19c8d41990a 0xb6417a82f303ca) (w 0x350c17b4d4799ee 0x13746a381e3079e 0x14a451b4d43897a 0x351e0e48149061a))) (q (q (w 0x1a41178b370f01 0x16bc3d283cd1a8e 0x2cde37781e50472 0xd746a3c30d0fd9) (w 0x2cdc0758d419a82 0x13c402880df000a 0x350c499810d097a 0xf1c11d4b37800e)) (q (w 0x341c59b8cbc8477 0xbd416c8cf6966f 0x12f426e81e5079e 0x350e186888a9a0f) (w 0x21ea59bccbd166e 0x22b248fcb37123e 0x137422e84f11a8a 0xb645b684bd09b6)))))) (q (q (q (q (q (w 0x78c0f281df19ee 0x2f1c4564cbd800e 0x2db465e82f505b2 0x24cc2788051000e) (w 0x225265ec4bd09b6 0x32f665e8d45861a 0x1d745f285470695 0x2f961438d370e06)) (q (w 0xbdc115822f05ae 0x13c40f1802b05ea 0x12f426d84dd08ba 0x1c3208cbc9a6f) (w 0x24cc25e84f100a2 0x35260528066997b 0x247e59b8cbd123d 0x3a6065800701d1))) (q (q (w 0x43c38f89310eb1 0xc426c8b010a92 0x2db400380e904b6 0x32c25e84f100a2) (w 0x3a648f80751266 0x24c6498892f15a5 0xc8635083210d91 0x137400381e31261)) (q (w 0x136c68385490a86 0x33da498cb6d097a 0xbd416c8bc71a6e 0x2db400384db1262) (w 0x24cc25e84f100a2 0x13c402880070c82 0x247c0748933097a 0x225c6888a3681d3)))) (q (q (q (w 0x241c12e891a8c83 0x78c37d491f911a 0x2cde0288931800e 0x34fc0158b8d045d) (w 0x14459b82f505ae 0x2e3618688ac966f 0xfdc4174bc7912a 0x117400381e303ca)) (q (w 0x21346958612997b 0x1c243d283f7105e 0x14426d84dd08ba 0xbdc49984bd09e2) (w 0x8ba67bc2f50cae 0x33dc015822b17ca 0x32f417a82f705ae 0x137422e8007166e))) (q (q (w 0x12f4278805109b6 0x1a045604b379266 0x16a41e0891f1583 0x2f9625e85370cb6) (w 0x24641fb842711c9 0xf045f28cbd921e 0x2f960f281dd07de 0x1d343b883f107a5)) (q (w 0x11742a8878f0f22 0x7940038c7f17ca 0x33de186889697cb 0x22a448f868112be) (w 0x7945f28339178e 0xc16c82f505e6 0x13c426d84dd166e 0x349c48948a9897a))))) (q (q (q (q (w 0x18044848925109a 0x180607480751152 0x7044838bdd11b9 0x320a454c9070ffa) (w 0x1a541834b378382 0x33de67b88ae97cb 0x170a156c2b30559 0x2292159c6150be2)) (q (w 0x8aa683c88d061a 0x1d2c15682870e1a 0x3482156c0070dfe 0x10cc42d470d9a16) (w 0x2de05b82b890b7 0x1c50182ad0451 0x14469d8600855b 0x280e49984bd09e2))) (q (q (w 0x348a693c0cb1a79 0x1f1a691c933097a 0x3374438886b169a 0xfdc6918c1d056e) (w 0x180408680df01d2 0x280c49984bd09e2 0x1804501870c8c03 0x280e110841c8c03)) (q (w 0x136c26e845d105d 0x244c05a8920969b 0x2ebc2784cdd924a 0x30fc66e8933097a) (w 0x20bc20a8bde975f 0x33760288d3a882b 0x34de25e8d2389e2 0x2ebc6a5c4dd1266)))) (q (q (q (w 0x15fc2294baf897a 0x20bc22b85949a9b 0x136c26c80cb01da 0x13c40288007175e) (w 0x180461f8933097a 0x2d443d482f81d2 0x297c5d7c87d10e6 0x20bc300854b01d2)) (q (w 0xc40d1825a81d3 0x297e25e84d90b2e 0x1d425e8d2d1265 0x2c8a074c0e9105e) (w 0xf3c16c87090f4a 0x137417a8549105f 0x33740f2800709b6 0x1804278893300a2))) (q (q (w 0x1b7a66ec0e9097a 0x152c12d8d2d8b56 0x337403a80e90c02 0x13641e78d3e84b7) (w 0x12f427880e904b6 0x337403a89330196 0x3a605a891e80eb 0x1f84472848f1a25)) (w 0x1b8c41c8c830b46 0x13bc074890f036e 0x25b8aaa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,67),(5,4685909891720273322016),(6,553978492321488928),(7,9224227824150620070045),(8,14905536732736371826736),(9,1805979735667294212),(12,1053962173398220933),(13,235),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(26,7674638256168252850309),(33,9445872501803636400285),(34,436895897461628957),(48,977384483971113100),(57,1148518522240155798),(58,4464580491881843695657),(62,9445881522745243000943),(65,65289853509024612403519621),(80,887303695062114436),(81,32039854985043496312889349),(88,8191286718315256610966),(89,7933005268139679858836),(90,17114833125),(91,50512286591066231371096169223242743816),(106,7342691439533838475398),(109,116010960257179),(110,9445881522749001441487),(116,1148557001656926304),(123,118209647976595),(132,109962438058089),(133,954862087519248519),(148,999917878961954963),(149,8560257638483816398993),(156,981901280825409620),(167,9335115478367811158180),(192,1004406081533935756),(194,454892702778335252),(205,454896551270432809),(229,136903627808916),(230,1121518367436087446),(231,125908511531209),(232,125908377215123),(233,14430150837),(246,10773132750418941878276),(247,10773348923201055662084),(248,1000343807017002160010809196548),(249,495453139924344905),(251,999917878962102407),(254,810742502202318980),(255,119989023840511190087385094),(256,544991084812869673),(257,1026919682362613892),(262,32038674249289998237229062),(265,113263121064103),(267,103908211408944),(268,95668787273862),(269,9003074083391570214949),(274,257522056942888122233301475381),(275,114905475432480),(280,810742502202318997),(282,69827176439887),(283,1013428127954239648),(284,77380586976267455361884201),(285,633901769136772302177871241257),(286,9076770979996205637767),(288,8560262138234817019975),(290,139101979811997),(293,140202833805519),(295,32038784983802034472189980),(299,122106193731489566722097181),(301,5172326441256836965128720978616343),(302,140204712927415),(320,1067448230181314708),(321,76471494859125663271723153),(336,579423039746012322716259106964),(339,8781474434586324025489),(342,17614380493029811794676851634935480324),(345,1139536613296603300),(356,8633945523490613641361),(357,1053948428160475298),(360,106115087343632),(365,1819486138784964626),(366,69825095983177),(367,144297005506027315841188187230833469628437),(369,7748456756011550802067),(386,2150098845719447346883892655210500),(388,16912916544),(400,69825297096763),(403,17614299425298978765985464621193158662),(404,1819488887564034066),(405,954849442665644116),(406,9076653868811560337447),(410,9445881518899099820187),(423,8633945525139679756445),(425,9335106447525834768546),(426,9335106447525364908189),(428,846764701413154949),(431,140754468380845),(435,468412297619251205),(441,9408893426020367302818),(442,12953575550),(445,69825297276990),(469,66527232049190),(471,80273342496835),(473,3837377677628094717993),(475,633901773896676298388889419844),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(488,11953868503918762827780),(489,11953940561512800755716),(490,11953940565911115702276),(500,954875284611965060),(501,1026932878649892996),(502,3837377666631099293704),(512,12027664488512367419398),(516,963883583378350214),(517,113263121064070),(518,4706048929255560774994062174462088),(522,1159774875899487248001748396998665070232879110),(530,1783494729120989230),(531,1031448023216472260),(538,72241877984119475637133508),(539,1513259508011958288),(540,1148555359906676919),(542,810740302977540228),(543,15053020595190753755202),(545,923326993851793540),(547,9408979023552627589310),(548,932334193106534532),(550,47834258915335),(551,986377388634980484),(552,3837314627231633711111),(553,119860593524899),(572,468428243692281929),(575,9445877009802585309358),(577,66527836282918),(604,69827176308815),(618,544991086088200199),(625,118761551593620),(629,1130537661385842836),(639,999917878962077846),(642,1148536666665328775),(661,119305065463880),(668,52232909922324),(671,8191327264454791561351),(691,311992929939422362203222278210),(698,604186074354943536044875022504),(722,1153045214564909201),(726,1868003),(732,1153045214162182304),(734,77380587606841781669765277),(737,1062977070777794724),(740,131401304367238),(767,876596),(770,7181320242),(772,7932924196748646318227),(773,436884902143926289),(774,3837377684775725842509),(775,1139534414205665352),(777,200118431744044),(790,1648386740299874350),(794,139654017433774),(800,77380587408657553702953029),(830,1139547610291798184),(837,1153060608197230779),(849,1819523526945357882),(854,633902378211967181993612247202),(857,117110270566547),(859,140754468831420),(861,51682885574678),(863,633901773896631307477961785506),(873,1153061708313116862),(874,125355601207437),(879,3837377684775725506565),(882,17248010304),(890,2213848007116476194855),(891,1751936540138848260),(892,436895898602283028),(893,297250220998180868),(894,230282539526695494737429979142),(895,1787965337157812228),(896,414377898519330836),(897,1751958533056086060),(898,1823994134176776196),(899,3318039),(900,1842008532686258180),(901,7748447747163028619411),(902,524340),(903,125909182521477),(904,1648386740299874343),(905,1405111661787399556973073258808907858209808425),(906,8053588008),(908,3252501),(909,7084401001952498221200),(910,544991086087839751),(912,3252503),(914,139104663568468),(915,3350807),(918,3350811),(923,3350817),(925,1319612968828518444),(927,3350821),(929,1148557009912447198),(931,1769972931565568044),(932,1787960941393371154),(933,1783483730447679532),(934,14352044320389790793794),(935,1819512527466643500),(936,1842030525603495980),(937,3285297),(939,3350833),(940,14499618272979467206722),(941,14794766178158820032578),(943,140754468831293),(944,140204712845505),(946,3350845),(947,3187007),(949,9335065910730000933012),(951,3252549),(952,3285317),(953,3318085),(954,25390246441303524251942918),(955,3318087),(956,14942340130748496445506),(957,103913848479780),(958,14610298737421724516418),(959,9334872255943473397788),(960,66527702065188),(961,1139514621720789020),(962,262470492148165809933201719312),(964,3285329),(965,3318097),(969,3318109),(970,1153049061915222125),(972,80273342496875),(974,756685010740740136),(976,3285357),(979,1026900988382969956),(981,454892702778163205),(982,900800198816596040),(983,954843394345042004),(986,864771401797632064),(987,138548264091780),(988,1143994578694602878),(989,963850593599782998),(990,100065357119620),(992,8634107674520226177159),(993,657604719426961424),(998,10847153943583230590982),(999,9445872496856035664072),(1006,441403896880578610),(1010,864760404399259712),(1016,139104060186781),(1017,1008886589873487968),(1024,139100368650268),(1028,77078356106898277798420642),(1030,515041091276020755919761637440),(1032,468429892288651341),(1034,77078356106898279945904290),(1036,810728206269186100),(1038,5192928284428129180241710082662550),(1039,123314344747336099095494722),(1041,3837359658831538552840),(1043,468429891147571241),(1045,8634058124478226407589),(1047,141574247866750189416428208381956114776070),(1049,9408979023553500029150),(1051,262472305979671133941301526556),(1054,1153060606586691772),(1056,144296507045528899218114112860379381407750),(1062,3984965149811403989012),(1069,1567305453124837404),(1076,3984965149812410720297),(1083,454914145604223053),(1089,3837377668281373466660),(1096,144296507045541279525348927843585333706756),(1101,3837377668281373466665),(1108,9335079376994098020380),(1113,1134992872366907445),(1115,1026930674324283433),(1116,626471413061316052251382661277),(1117,2150098844208105591415719610859524),(1119,2150098844208105591415721020260358),(1121,8449581680390435315848),(1122,3837242545447534395399),(1123,1117012568181407864),(1124,1153061709319749815),(1126,1116972980930379896),(1127,119311306784854),(1128,887309742778802308),(1130,633901773121750966090316718236),(1136,76473561164686140237529182),(1144,436899746557763616),(1151,571996189500071975),(1157,9445872502351244279836),(1162,722988418703555085364703068164),(1167,1139536058506838112),(1169,3837377681477190885412),(1171,7010605009111415439502),(1175,51682885648457),(1176,1955539539740443426822),(1177,51682885672982),(1178,33551528871975889769201705),(1179,6383316631413488566420),(1180,9445804950009323200717),(1181,9445872513900345139373),(1182,70730462401132714161053846),(1183,51682885394454),(1184,9445872506201884500116),(1185,1153061709319864533),(1186,50583374045204),(1187,9408852906269715611798),(1188,140202229817554),(1189,10134519894),(1190,1013428127551529110),(1191,1153045214564909257),(1192,130304208306228),(1193,130306355789908),(1194,1153060609405649132),(1195,1053948428495978658),(1196,60480119676998),(1197,119305065365576),(1198,977380080823631924),(1199,1148557009576534204),(1200,118761551708341),(1201,977373484559269928),(1202,9445489639752632795176),(1203,1139528917520556180),(1204,936835043887792261),(1205,144294679154210597108698960016868626284550),(1206,140204712665269),(1207,119303454752840),(1208,119303454769224),(1209,8191327264457542975623),(1210,1000293939048362536085582250013),(1211,9335151507164830122180),(1212,977386677893398592),(1213,73753182891143743537709225),(1214,12886286400),(1215,524328),(1216,1581096),(1217,135255031472338),(1218,69826371108947),(1219,9002984002601856114889),(1220,9445881522748867313852),(1221,119309226115144),(1222,864795044384989340),(1223,855770251199168654),(1224,81919253839900),(1225,85766202261532),(1226,972894631259349140),(1227,999885439275024526),(1228,1153045214162133152),(1229,1148536666665304214),(1230,140754468774076),(1231,139104663273524),(1232,262470492037476332793191841836),(1233,7933005284632488460420),(1234,9076901584935490994326),(1235,495453140394106953),(1236,468429891147554852),(1237,9408978988365301678108),(1238,972863841108033671),(1239,1139529467276443796),(1240,426024),(1241,10469310492),(1242,8560262140434176327816),(1243,1130537661184376980),(1244,876584),(1245,140754468577468),(1246,119305065381960),(1247,9076770979996205916295),(1248,9408893424920318804130),(1249,9076770979995400429718),(1250,140754468438125),(1251,47834460618772),(1252,4949435350481835827335046489514054),(1253,1013428677844189334),(1254,69825498669118),(1255,1139532766213980314),(1256,46733808001044),(1257,1153061707440652496),(1258,139654017376430),(1259,140754468831411),(1260,572008835561537558),(1261,292763116192899092),(1262,454896551270359060),(1263,98964503003188),(1264,2039860),(1265,16711843924),(1266,9371954918370892693659),(1267,628941247698974383220416757902),(1268,1031448573777617060),(1269,631425893670486598187381924002),(1270,8560262140434176311432),(1271,45633759518740),(1272,572010484829143110),(1273,1139547610493419735),(1274,436900846605934609),(1275,887266306565939270),(1276,1148554810553467081),(1277,292763116058705949),(1278,436900845800923153),(1279,9445881522749001547998),(1280,262468981064678267941168398340),(1281,31435023117832311015792677),(1282,436900846270783557),(1283,17614096569012874192139069882590838788),(1284,454914145604223049),(1285,572010484829167686),(1286,1126021967331868829),(1287,69826370871355),(1288,9335097462319832735908),(1289,1026940575633997924),(1290,628940642682630724100044357767),(1291,3984965149814021595204),(1292,8633927509091902857378),(1293,3837377660034230853670),(1294,42041825443638678169279933591151755396),(1295,436895898602479645),(1296,77078356151936474907336882),(1297,3726625148993387438100),(1298,8412616123095850721344),(1299,959377231616049297),(1300,1108005919353659542),(1301,3726571094801937383432),(1302,1139534415481462938),(1303,454914145604149268),(1304,8412616103304641421340),(1305,8191210155471317213334),(1306,8412616116498780954676),(1307,1026930678417760325),(1308,468426044132106278),(1309,846779545021554828),(1310,436899746289025041),(1311,67623992074260),(1312,9335151507164830122148),(1313,382843355278901268),(1314,6936696433976766767237),(1315,9335097462319832473764),(1316,108307600261140),(1317,69825297104947),(1318,436895898602676292),(1319,436900846605959197),(1320,8634089656273023344775),(1321,1013428127618637984),(1322,108307734503444),(1323,9224227824150620070042),(1324,9445881522749001547966),(1325,47834460635158),(1326,819740900598718549),(1327,240188780772717486579781107733),(1328,846764701413179539),(1329,7674624745369370738828),(1330,1071986469257216049),(1331,9371909852130196578344),(1332,7748434238013413949587),(1333,3837377674879584247878),(1334,959367336481177747),(1335,3837377677628564643910),(1336,9298023808193998979227),(1337,986391683225854100),(1338,7010483410271739207822),(1339,999917878962200759),(1340,292766963879641105),(1341,113260906021007),(1342,8449581680390569533588),(1343,90713736257556),(1344,8302007728900203405472),(1345,8560262142083443753093),(1346,486445941139071012),(1347,1044961020786090148),(1348,495453139454443542),(1349,7674638264415596716168),(1350,8302003217603390636168),(1351,1116998272919339061),(1352,9003042551046480740557),(1353,6936754985170774499476),(1354,38387490355314592152240172),(1355,292763115253374996),(1356,8560302678878136598664),(1357,131398619414566),(1358,9445746394416463552672),(1359,136904835514468),(1360,9445746397715736682656),(1361,4990007617582793573218541529907348),(1362,9445746394417134690464),(1363,1098997070630109317),(1364,2064436),(1365,604179122219459154038571679780),(1366,846779545021554836),(1367,1153060609606852796),(1368,14905541226988472623148),(1369,47834259333142),(1370,3726535066004918345748),(1371,77380587521266241387331744),(1372,8302021240249378193558),(1373,3837283095438514528273),(1374,8191210148874247389329),(1375,60480119676966),(1376,1139536614974324900),(1377,6936718953624775065733),(1378,57181383213094),(1379,55531176271910),(1380,1139544861982556283),(1381,6494006103054195196039),(1382,9335106449725394895010),(1383,2398315442904628437009),(1384,77380661402821425928437922),(1385,2150183033198643116711202311913476),(1386,9261364533069014925476),(1387,9445872506202756776100),(1388,959359089606967336),(1389,7969930299079226892424),(1390,1013428676904665257),(1391,17282012711237326575327518455906025508),(1392,900818887359651892),(1393,9371972920119111884869),(1394,8412670170691841892436),(1395,311992929976338370547801489474),(1396,1098995421160833093),(1397,103908211294240),(1398,7047444454062500708488),(1399,743151119899574340),(1400,382843355748802580),(1401,9445881522749001416894),(1402,752191854459879465),(1403,9261373529272213880982),(1404,7674633757517434462344),(1405,139102919516317),(1406,968371786755506323),(1407,70126147096801536703266948),(1408,53332421550148),(1409,572010485097168925),(1410,572010485097603104),(1411,140204712845502),(1412,1153061709319692478),(1413,9445881522747390746814),(1414,1153060609203863739),(1415,7674777876553801015436),(1416,1117015317564457080),(1417,981897982156210240),(1418,1144034165945630846),(1419,7416383839137124458629),(1420,53199119357155448965890183),(1421,9408839397120100843670),(1422,1098997070630109205),(1423,1026932878649893005),(1424,564565040962561218607280554141),(1425,110016086962603933848379412),(1426,972895730905170070),(1427,74961370777932934717407352),(1428,69827176046639),(1429,1139529467276443844),(1430,69825296998447),(1431,972895731106496695),(1432,4021795574921199894572),(1433,4021795576570601553969),(1434,4021795574921199894577),(1435,140752589496477),(1436,9076798001594171465878),(1437,1148557009711120606),(1438,67103426624814250410000526),(1439,140204712902839),(1440,58830852235300),(1441,7379562373944026071057),(1442,1148557008100319422),(1443,32038858743756181790359570),(1444,19949194611137382822494212),(1445,57181181501447),(1446,2028451434957481487536541967368196),(1447,59380608049188),(1448,94294077202159563629329497809289752055072775804600324),(1449,57181182091343),(1450,1153061709319692471),(1451,1153039714992767040),(1452,11953868506667541897220),(1453,138553432137854),(1454,59380608049220),(1455,17248469056),(1456,468429892825489444),(1457,17247526976),(1458,9076766462650871070886),(1459,968378385771675814),(1460,2150165700526935801809428260470790),(1461,4021732513529488326700),(1462,8523702366),(1463,69825297129531),(1464,19949416080169151068422148),(1465,57181382828039),(1466,8560194582591139094664),(1467,103908211408928),(1468,1153060609606975597),(1469,572024229194244175),(1470,572024229395554336),(1471,108312969494662),(1472,76472860125356548658987024),(1473,414377900465856589),(1474,140204713083068),(1475,140204712624309),(1476,1139538264443338948),(1477,105011884277854),(1478,16912932928),(1479,13429698115552707969092),(1480,58830852235332),(1481,454899300049461268),(1482,5719867316400044381368080398434316),(1483,633902378470239620021729198242),(1484,9445881522748866920621),(1485,981897982155816976),(1486,932341890627543180),(1487,9076653868811559428119),(1488,579421832775745762476176982148),(1489,14905446628855839596585),(1490,571992890025566240),(1491,140204712566957),(1492,981902380337037398),(1493,436895898267099168),(1494,7969961829224622252167),(1495,98964503035956),(1496,292768064599228445),(1497,116004651442244),(1498,21103644601263457654040081686669410348),(1499,17614238570641620622633775926773809168),(1500,454896551270432813),(1501,57181383196708),(1502,105011884048467),(1503,1117012568382709880),(1504,1153045214564819104),(1505,9445872513900344737965),(1506,1139534415213011140),(1507,2064448),(1508,70730573144651400432124101),(1509,77380661402821424921804962),(1510,122408425186410819356295234),(1511,119688342092277903713206338),(1512,436900846203641888),(1513,12886384704),(1514,1004420928631717972),(1515,69826371084375),(1516,1004420928095387712),(1517,436895898266763281),(1518,139103322054816),(1519,3837161484502867968005),(1520,122060287959238),(1521,65289669010057028514799751),(1522,9408695262138332397718),(1523,7564011834922329342097),(1524,1153061709319676109),(1525,936844940499099788),(1526,1153061709118619823),(1527,6493974569610130817159),(1528,604183655728356383366185123981),(1529,3837359659931050475552),(1530,3837377666632240193568),(1531,15033868384),(1532,1067478469435760772),(1533,468418347013840964),(1534,468428243826499616),(1535,12027664488512367419431),(1536,57181181976655),(1537,2576128491667288936085707345477676),(1538,1765480330611507246),(1539,633901773896676369863185645730),(1540,292766964148076561),(1541,1148538315999994054),(1542,436900846606229533),(1543,9445746394416597770400),(1544,67102983767830900373586054),(1545,16980385993),(1546,122604070322238),(1547,1139548161054703841),(1548,140754468946149),(1549,6198813159129051332648),(1550,468400752277233669),(1551,9445777926760882086064),(1552,1067410293070250052),(1553,130299108040772),(1554,9076798002144061571255),(1555,140754468438189),(1556,131404995559591),(1557,1153045214095081665),(1558,6198763614035793444904),(1559,7785431311700773118084),(1560,609131789255712102807176921222),(1561,74356907868128918799302790),(1562,124808865546388),(1563,1157564203729944616),(1564,53332622811168),(1565,9334921799940239065116),(1566,756691059061342248),(1567,51682885673033),(1568,9076770979996407218326),(1569,7969898756287098962068),(1570,4021795574921199894565),(1571,1008926177124515936),(1572,3837377684775725768740),(1573,97318054715526),(1574,1116979029250982008),(1575,9445746397715736633504),(1576,9445746397715669524640),(1577,1121515068766961797),(1578,1108007568621101266),(1579,1121520017173315792),(1580,140752589668568),(1581,4685909891720541642781),(1582,1153061707239112879),(1583,8818543570815791923350),(1584,77380661294717441678770326),(1585,1153045214564901065),(1586,972894630990553221),(1587,83019436843090),(1588,125356540371049),(1589,1139534415682338961),(1590,1013431976446206112),(1591,1139548161054703677),(1592,544991084745760809),(1593,69825498636355),(1594,17114521813),(1595,2064553),(1596,8634089656273023369349),(1597,12876304794493026664514),(1598,9445881511201511907504),(1599,382841706011574301),(1600,633893310382795283698187239574),(1601,140752589496480),(1602,139103590686908),(1603,1153060608667033757),(1604,12839352759550854438940),(1605,1153045214564843677),(1606,140754467790909),(1607,9335025395928628043977),(1608,140754602811582),(1609,1139548160517644476),(1610,77380587633871627314798765),(1611,2150165702038314504837535380291612),(1612,140204713099439),(1613,9076770979996205965462),(1614,17047134334),(1615,972888030498160785),(1616,12147982364),(1617,8560262140434175819909),(1618,144294679032498808326202026140991415001134),(1619,8412679160296561352741),(1620,9076798002144061571207),(1621,999917878962151559),(1622,139104932921559),(1623,1121518367436087431),(1624,67128589915632638437114098208506978321),(1625,1153045214162165920),(1626,1139528917520589001),(1627,1139529467276443805),(1628,139102651064477),(1629,1130525566757953671),(1630,76169632429135335978098759),(1631,1135017066924613713),(1632,1139536614907191477),(1633,125908377215157),(1634,9445881507353825304784),(1635,1098997070629601427),(1636,9445804952206936891567),(1637,1013428677374501024),(1638,5132024096773881398442093855252616),(1639,972865490509791241),(1640,13429698115550694441001),(1641,7932955736241568268438),(1642,1071984268623061157),(1643,8560262142083443769513),(1644,9445872495206566863053),(1645,9076798003793396162695),(1647,7563957791726800871560),(1648,1153060608197173405),(1649,3837359664329499680836),(1650,119687567288493311217205314),(1651,1117020815994978345),(1652,436884902144081949),(1653,9076798003793396162710),(1654,9076622340864584368191),(1655,9003074085041039106244),(1656,17614096571487847391846150224063021060),(1657,117111478845588),(1658,14295834757),(1659,17046683712),(1660,972863841108107399),(1661,17181712585),(1662,13423255624),(1663,91816603746374),(1664,549500182938050610),(1665,51683154124873),(1666,31435797935129352399659049),(1667,15301640256),(1668,67627347935270),(1669,1581108),(1670,9445872502353056833712),(1671,549493036447842323),(1672,140754603188453),(1673,3837283095438648746001),(1674,57181181829167),(1675,40877614981342249843050358738004549668),(1676,534850247008262334054359171206),(1677,1139548160517644349),(1678,140204712960225),(1679,1139529467410686085),(1680,12885426228),(1681,28412966877263662927765525),(1682,162179508748294),(1683,12645793054724),(1684,10773132750418941878293),(1685,468429893160902701),(1686,468429892288323589),(1687,15089914069593136472110),(1688,572008835561627710),(1689,292763115857453076),(1690,262463237560108839246212947972),(1691,3468379745757778075669),(1692,123709488275639),(1693,382835106928304134),(1694,12645591728132),(1696,1139534413735690268),(1697,15033966688),(1698,2064577),(1699,12953288732),(1700,7305658333200229924999),(1701,3468379745759724601397),(1702,1148540514352070819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2392300c2d71745 0x3a465e483987ee 0xf0412d84f507de 0x2232074c4bd09ba) (w 0x86212dc0b5167e 0x19c43188be500ba 0x32f634a86d10da6 0x2941938d130fc1)) (q (w 0x333a66ec921008e 0x103c20d8ccf8a5e 0x1edc01380fb07a6 0x6540cc815519ba) (w 0x1df41c481ab0ede 0x96c4908895100a 0x13b4268810d09de 0x162c22e8555000e))) (q (q (w 0xbd2013c58d0ab6 0x40f184150c02 0x10561fb8ad30006 0x13d412d89210ef2) (w 0x3a42ad8a1f004e 0x14e42aa80070d32 0x12f426e84db08ba 0xce453f8ad6804f)) (q (w 0x185464286eb01d3 0x1854074899c94ff 0xbd4336821a81d3 0x43c19c82d90d72) (w 0x1a041e080070dfa 0x12420d83d28437 0x1174277821b0002 0x86c20a84f48437)))) (q (q (q (w 0x33943bc87210ede 0x29fc488855b0b1a 0x2494496891b0c2a 0x14e422e83c1004e) (w 0x1c25e84db09ba 0x86e2aa825a804f 0x10561e183f912d5 0x1b5a277c8c91109)) (q (w 0x313a390c199091a 0x32f40cc496b8a52 0x704627c11b0712 0x3ac40285550dc6) (w 0x1edc0408cbe997b 0x52403480550836 0x134420784150a5e 0x156487892109da))) (q (q (w 0x2ac05280190f6d 0x115c2cd81a50fc2 0x135c02a8ad308aa 0x6c487892101be) (w 0xb7e1fc82de80ab 0xaa415b8b170fc1 0x13d40278049045a 0x1edc16f88e507fe)) (q (w 0x136440f8005008e 0x6640ac815500aa 0x46c1c481ab032a 0x32f4487855b0aae) (w 0x86c4908895100a 0x155400384bd0d32 0x9c07280ed01d6 0x1a9c58a405580ea))))) (q (q (q (q (w 0x2f042d18c170946 0x175a58bc6eb0382 0x12411682ab0c5a 0x13d437f87b1009e) (w 0xf0c20a8ce50ef2 0x155c2ad8925097a 0x13d422886fa99bb 0x10ac20683ef0552)) (q (w 0x6943f18089096a 0x2b4c2f884570b36 0xf0426b8cdd11ce 0x246c4928007097a) (w 0x103627685570ab6 0x16fc2d48b4b0899 0x1ee447385f107c2 0x140aa804705be))) (q (q (w 0x103426c881f0542 0x24442ad811b0356 0x201c3408615162e 0x210c49688971236) (w 0x3b40728055124a 0x12f401380df01d6 0x6c03a8555000e 0x156c3c9885a804f)) (q (w 0x184c59883430f46 0x14e469982f716c2 0x79425e84db109a 0xb7e464888a80ab) (w 0x13bc16f81b712d5 0x113602688c4881b 0x8e42aa83c70819 0x1c7437f440d8db6)))) (q (q (q (w 0x8e4228c3cd19ca 0x10340f28b410db6 0x103607280ed000e 0x1142277c0490455) (w 0x2cc2228c90f1682 0x21a444d8b610682 0x156c2ab845109b2 0x103444a8cbd121e)) (q (w 0x39407681e5097a 0x1146003807500aa 0x1bac11c8b3715c5 0x13c27742398b5e) (w 0x2244226c44d09ea 0x8e4488855b0aae 0x394228892d100e 0x2d0402a80eb01da))) (q (q (w 0x1c25e802703ca 0x18041cc402780ea 0x1e442a8834318fe 0x8e63bc875b1562) (w 0x24244898a7f1241 0x34cc1e0845d0472 0x127211cc4db09ba 0x113420d82ef1962)) (q (w 0x143c3841500d6 0x10fc3bc875915a6 0x114607280ed097a 0x1a9c251801903f9) (w 0x2b5c60c85a306c6 0x23743fa8615190a 0x6dc00d86eb12d6 0x311c1c280b089df)))))) (q (q (q (q (q (w 0xa8435c815906aa 0x6c0d5811b105a 0x17c42df866d0aa3 0x1fec46d86810c2a) (w 0x13be277888b120e 0x18061e084550786 0x1f6c33382b71a2d 0x6dc6358c1906d2)) (q (w 0x1bac17682eb0236 0x1814489888f0d8e 0x1f6e30386031212 0xb9c003860108a1) (w 0x2e6a300c0eb01be 0x1f642518c190d4e 0x1bac0db8c6b0b46 0x168c63c83e890b7))) (q (q (w 0x1a9c1d0819d12d6 0x22a46428c190672 0x216c15b8abb09de 0x1d42aa84d10dd6) (w 0x107242dc01b05ce 0x2a4a448c40f199e 0xf842e081fd06c6 0x224427788db0be2)) (q (w 0x18540d585510cda 0x241c3fd811b0d02 0x134434c885b1116 0xb9c03a855509da) (w 0x136441b845508b2 0x37c2aa87db0c02 0x15842b1823901d6 0x1c01380750aba)))) (q (q (q (w 0x29a43db44ef897a 0x24f457f807f0602 0x14a4213870f0292 0x11541e188e50be2) (w 0x37c17383c108a2 0x3ac40289191242 0xc0600d890f036e 0x31b2213c3f7082d)) (q (w 0x116421388e50a52 0x6dc18084d9106e 0x248444a890f0236 0x12f411c80eb09de) (w 0x15842ae8555000e 0x8e601380750ac6 0xc0621f8b6110ed 0x113407680e50e12))) (q (q (w 0x8e40f280551682 0x12f401385610ac6 0x341a013c075000e 0x96c48d405581d2) (w 0x6d4627423981d2 0x8e449688ad112a 0x155425e84dd0782 0x6fc62742398dca)) (q (w 0x6fe4568895100a 0x8e40758cf70436 0x228a10dc5550dca 0x15411cc6eb0dda) (w 0x15626e83c1178e 0x128c3538d411625 0x341c2d18c19095e 0x18543f84451836e))))) (q (q (q (q (w 0x114448388a30ff6 0x1545e380eb0472 0x155425e821b0aba 0xbd45b0882e80ab) (w 0x86e0f284db09ba 0x1b9467b840d037d 0x113410d80eb0aaa 0x1d4013805503ca)) (q (w 0xc020dfc4bd000e 0x140df85610ac6 0x7945a0844d0436 0x1c25e802700aa) (w 0xb7c488402780ea 0x6fe01d843c80ab 0xbca10dc06b0835 0xd1c17b42df98de))) (q (q (w 0xb64384430183be 0x11d408784f4881b 0x14009843f0e46 0x3940768007097a) (w 0xfe403584188027 0x1c240678ab2887b 0x23fc27a445187a6 0x1e5c38f810f0aca)) (q (w 0x116611580070eb2 0x163c051839b016d 0x91c19184590b1a 0xb6c194822f0486) (w 0xc019802b005a 0x10fc3aa876d08a2 0x14e400387790e9a 0x12f426d84dd08ba)))) (q (q (q (w 0x7c2016c65716a6 0x11c410d40a38e7a 0x1dcc3bc83d308ea 0x24000844d0146) (w 0x137429c845d005a 0xb600384bd09b6 0x1d2051c11f0fe5 0x17fa016c027005a)) (q (w 0x3272016c02d004e 0x1bac48840b79a22 0x247c05b81f18db6 0x286205bc9df1552) (w 0x2b5c4c686a903aa 0x254434086b70d62 0x223210dc01b10e6 0xbe456b42db8616))) (q (q (w 0x2fdc1e08c850c2a 0xe3c1e0821b05b6 0x1bac438421b82ca 0xadc0cf825685b7) (w 0x117410d883684af 0x1bac5fb421b800e 0x9c10d82db05f3 0x2dc55480750ac6)) (q (w 0x14e40168605004e 0x12f426d84dd00ea 0xf4c3b9873c805b 0x124027841b122a) (w 0x423a847109ea 0x245402784f48437 0x2b4c39e83f900d6 0x86e000821b0ef2))))))) (q (q (q (q (q (q (w 0x218c191c30d10c9 0x222c660887e88a3 0x1166228830b111a 0xb422c830910f5) (w 0x96c64e402d804e 0x15745548555175e 0x9c03a802d0613 0x116608f87b6805b)) (q (w 0x2aca277c0cb1565 0xc400384bd0df6 0x12f41e1821b09de 0x2aec3e3421b800e) (w 0x168c635848f09df 0xb6c4b5886b0436 0x21c40db88750aaa 0x16fa2a8c0b70ac2))) (q (q (w 0x25ac44245658cda 0x223c445821b036e 0x86e2b085550616 0x86a300c6eb1115) (w 0x38c5b4421b85f2 0x38c21e888481c7 0x33840db87ed12d6 0xc2c447888d1116)) (q (w 0x12f426c8555000e 0x2dc2b1821b05f2 0x9c03a8aa90aa2 0x2cfc431402d805a) (w 0xc2401640b790fa 0x2e02016c02700ea 0x7f2071c77904ae 0x6c1b9421b8c46)))) (q (q (q (w 0x97e00d825e85f3 0x255a184c01b1039 0x6c1aa43738036 0xd3e00d834e86ab) (w 0x2b322a8c01b1381 0x6c1a946058036 0x1ab600d86ac86a7 0xb2200cc01b0031)) (q (w 0x6c00f42c98036 0x8e00d8022803f 0x205237dc01b1011 0x6c35f47978036) (w 0x1f6e00d8bc88d7f 0x2e82165c01b0595 0x6c3e048098036 0x205600d8c068f83))) (q (q (w 0x294240ec01b172d 0x6c45c482f8036 0xa8600d82a090b7 0x27aa415c01b1055) (w 0x23c421f401b8036 0x1c5a487090346 0x87401648778062 0x28e08a80a2805b)) (q (w 0x1c32448c6e312d5 0x21c2454c21d004e 0x6440c48b997ee 0x23c669680ee918b) (w 0x224644b88911109 0x196a478c71911e1 0x33438985ab0022 0x46003877910ee))))) (q (q (q (q (w 0x36351833d0019 0x196c3a483291761 0x3bc2d881a3001a 0x1c640088009089a) (w 0xf3c1e68ce50ef2 0x9c25e84db09b2 0x15742ad802d000e 0x22a410e80750aae)) (q (w 0x152c40080b68013 0x15540138aa90012 0x2610e80750aba 0x3610e80271551) (w 0x1ef2008c6dd129d 0x20bc05bc0190046 0x14a40db89d3181e 0x14a40088c9c81df))) (q (q (w 0x155401388b90c1e 0x874504800900ea 0x277c006802d097a 0x4610e8009004e) (w 0x28245548c131109 0x874013802d097a 0xca60048bf70616 0x95c40c80c911e1)) (q (w 0x5243e3807f010a 0x46c0db8529193e 0xca4438886310d6 0x15842b1877d0ef2) (w 0x136406f83cd0022 0x1d425e84db1412 0x22a40168007004e 0x2442008c009043a)))) (q (q (q (w 0xca6445882d0df6 0x11c40db8a6f1121 0x15540038ae708ea 0x14cc44b89ab0a9e) (w 0xb400683290616 0x1d42aa80090022 0x874004802713be 0x16c60dc8c6a8653)) (q (w 0x37c185876b0fd9 0x2d841e681dd09ba 0x31ac3e446a3906e 0x1de412b81b70616) (w 0x12f45fb86a30a9e 0x240168555000e 0x1d42b180110a66 0x95e00688a90652))) (q (q (w 0x2cdc63584ef10d5 0x1fac1e6881105b6 0x38a277c871106e 0x21c40db84ef0a9e) (w 0xca42b1800d04ae 0x1c01380110a66 0x22a401680750aaa 0x1eda004c009043a)) (q (w 0x17fc004400d8046 0x2a62004c21d004e 0x2312008c08d0bf6 0x2a1a013c023003e) (w 0x1e72016c5f303ea 0x1ab203ac0190046 0xe2c62e40e397da 0x97a194c35304af)))))) (q (q (q (q (q (w 0x244bf44ef8716 0x197431c88328a9f 0x168c35286b50d6e 0x18e65a587cc8bff) (w 0x28dc04385fb16e9 0x217a351c3c10f92 0x1c66004871398ee 0x3600c801f0019)) (q (w 0x1d3a3a4c5291885 0x2b723b5c33b0682 0x1bac2d148018a52 0x17cc30a85c290ef) (w 0xc5400488469123 0x4629480109153 0x22a2462c38b18c1 0x90427a48a98616))) (q (q (w 0x4a09dc10d0276 0x9062ab83cd09aa 0x16fc0ea866901c5 0x185444885f3005a) (w 0x90444686810db6 0x1554004884710c6 0x12f426c83c109b6 0xb645487190d4a)) (q (w 0x7042d085290c81 0x222c07586dd0fda 0x136c26c855510c6 0xb438c84bd1152) (w 0x17d409d8748805b 0x6dc3fd413b811a 0xb444b42418356 0x6ac0d987be805b)))) (q (q (q (w 0x1e741aa8a449153 0xa942e4830f1016 0x7c22a8012854b 0x5540ac82a5008e) (w 0x1b5c4d9848d01be 0x46c1c481950332 0x155c34a86a50aaa 0xd5461342a581d6)) (q (w 0x1b6c41687fb0aa2 0xffc0094387870e 0x1c6459f802c8b93 0xc3c43048f18aaa) (w 0xb6004802d11e2 0x2e1a478c1ab0fd1 0x26c2194c6db0652 0x2143ce48ff8012))) (q (q (w 0x14a42cf8149105e 0x7c00c879c905f 0x202c194885e922b 0x24f62aa8009062a) (w 0xd5415dc2bb0179 0x2440bd81830316 0x1b741aa85fe8317 0x155459f887a8bff)) (q (w 0x1fca49ec93d10c6 0x97a4a7c0f301f6 0x222a4abc2bd058e 0x1b6c02a496b861e) (w 0x96a02ac90f0aaa 0x1c4a26ac89509aa 0x135400481ab054a 0x1c2ad881f000a))))) (q (q (q (q (w 0xa962aa802d127a 0x13541528b3f1009 0x156c40f8555000a 0xb449e854b000e) (w 0x16ac19d8b50854b 0xf3c37f82d905e6 0x225426e800704b6 0x26ae0ab825e84b7)) (q (w 0xd540c1817d012a 0x155425e825a9383 0x211c18c887f054a 0x156c2a4877d0012) (w 0x24f40168533000e 0x1c4a016c55509aa 0x242aa802d167e 0x190444a402d80aa))) (q (q (w 0x14a42478885084e 0x225436e85a10b46 0x15601681b70aaa 0x2402a825d0e25) (w 0x974423402d805a 0x96e004805590be 0xa961c2837f04bd 0x225a26ac30b10f9)) (q (w 0x244308641861e 0x136a016c02d127b 0xc224e9c4bd14be 0x2562184c6db0c3a) (w 0x161c58949df8c4a 0x186c35849eb8afe 0x1e3424d4a198d4a 0x1422b846f0822)))) (q (q (q (w 0x165426c89d3034a 0x1440038597128a 0x136649984bd09e2 0x1e36423830b1089) (w 0x84610880ad00cd 0xcb24e9c2810d71 0x18c412f8abf05c2 0x215c2a8881d0c4a)) (q (w 0x202c36d8d110612 0x24cc08688470d2a 0x2426c854b0fd2 0xcb638c802d0a9e) (w 0x1a8c21581a5044d 0x34442fd808d0782 0x137418788850db6 0x12f427883ef1a6e))) (q (q (w 0x12f4278893307ee 0x1c64016854f11fe 0x5541504227865a 0x10ae0aa8818865b) (w 0x13662bf8587188d 0x2252351c3c10021 0x25ac42a445988b2 0x2ee238cc2270012)) (q (w 0x23142ff4a458682 0x217c3f486dd0af2 0x1d2441c4a519016 0x20842ff4839821a) (w 0xfdc36e8579118a 0x2452887491072 0x13c412080df021a 0xb44998719097a)))))))) (q (q (q (q (q (q (q (w 0x15e611388ff01d6 0x1d242bc83f70fe9 0x37c075824114a2 0x12f4278810d0012) (w 0x23fc38c802d1266 0x445184227844e 0x13741e0880514fe 0x1bf22bcc1c1097a)) (q (w 0x1542bc85ff8686 0x136c02880070012 0x1d202ac4bd09ba 0x96c38c4075803e) (w 0x15ac18780ee84b7 0x183c29485a1156e 0x1bf419c87130dba 0x7c05b40ef800e))) (q (q (w 0x136c07784dc816f 0x3be02883f7097a 0x96a2b5c30f1109 0x13c4004805501de) (w 0x89c38c802d1266 0xb647f854f097a 0x97a02ac54b100d 0x24f2077c355155a)) (q (w 0x83c12f402d805a 0x89e089832c841f 0xf24678425b836e 0x153e375885e865b) (w 0x89a2bcc2630741 0x12420c460f8042 0x2aca1fcc3f909ea 0x12f41fc84dd1a76)))) (q (q (q (w 0x1554636471991fe 0x6dc44588850a52 0x157438c830f1116 0x128c2d14719805a) (w 0x217c48a88398dd6 0x213c1fc801308aa 0x89c1508159105e 0x137406f80eb0fd2)) (q (w 0x211c42a811b036e 0x2425e87191016 0x15842ae855511fe 0x28cc12f4013805a) (w 0x127420d4227854a 0x13d40b88049033e 0xcb420a815304da 0xbdc16c82d703de))) (q (q (w 0x2425e834318fe 0x1e1c26b855d11fe 0x1cfc3ad872b0eb2 0x158c2b0845d087e) (w 0xf1c1e483b1005a 0x300c594839882a7 0x22420b8cb931562 0x123c43b41f983f2)) (q (w 0x44442426d8836 0xc3c44583c102a6 0x158422e8563106e 0xb42ae80130762) (w 0x11c0fc87bc87f3 0x1584207832d146e 0x4c1d883c10ac6 0x3ac3f6825b01ca))))) (q (q (q (q (w 0x251406f855511fe 0x2444a897f07f2 0x204c016855d1116 0x172427a41f9861e) (w 0x1d24446810d079a 0x37c0fc88850276 0x6dc4bf83f9128a 0x2425e830f1116)) (q (w 0xb42b0855d11fe 0xf4a09dc0130782 0x194c16b803302e2 0x54c1a18c7f05ee) (w 0x1db43bc84d711fe 0x15842b1845d0e9a 0x274a0a9c3b1005a 0xc1c1c282a506aa))) (q (q (w 0x5c633686610cea 0x157422e8153106d 0xec401685630ac2 0x13d4024826c82a7) (w 0x20bc427832d082a 0x1fa412d82a102b2 0x136c06f80e501d6 0x46c42f897f02a6)) (q (w 0x202c4238855036e 0x158c00983b10276 0x12f42aa855d0ac2 0x4e47f802d0012) (w 0x4c47f84bd1a95 0x4ee1d885fe8093 0x17cc30a86810ac9 0x4c61f41539832)))) (q (q (q (w 0x2ac454a86ca83f3 0x96c1a086fc84b7 0xff422e83b10ef2 0x1a8c024425b80a2) (w 0x9b618781f9110a 0x25fc2a18b6f04b5 0x222c49984f104b7 0xb400484bd04da)) (q (w 0xc3c024801311fe 0x4c691893284db 0x23fc13684bd09b6 0xfe669d84dc84db) (w 0x1fa41fec1c117b9 0x23fc42f83f90276 0x24cc25e84f100a2 0x240fc884f0026))) (q (q (w 0x4ee004897f04da 0x4ec0fccd3b09b5 0x12f4278805111fe 0x12209dc0131266) (w 0x24cc278802d04b6 0x12f409d88550026 0x7e4004826d11fe 0x12f4278805111fe)) (q (w 0xeb2009c0131266 0x244dc402d8596 0x7d452340098026 0x12603484188027) (w 0x20e209dc1a51479 0x18cc32441f58aee 0x96e2bf88c683f3 0x306203cc0791631)))))) (q (q (q (q (q (w 0x17cc2e0426d8dd6 0x188c12f43f98c2a 0x13d608987bc882b 0x219203cc2c500f1) (w 0x1ab22e4c7eb06ba 0xf642e145ff9796 0x161c12d46618c2e 0x1a8e1c1895684b7)) (q (w 0x196c26e82ed0b6d 0x1bf60198af08d5b 0x175227ac11909e9 0x24ba38cc4190096) (w 0xe0c519476d8aba 0x56425188c6905f 0x2f0441d82a10b46 0x6dc4cc42a18382))) (q (q (w 0x20e60ac817a906f 0x137247fc1e91341 0xce17a8b4d0066 0xc48ac54915a5) (w 0xe01984dd09b6 0x7ba019c0011229 0x123c20b473b8e76 0x24f629585a0922b)) (q (w 0x2434471852b1539 0x303c2b688c6928b 0x26e630e825e9333 0x24f648681b71279) (w 0x1a04136866d07f1 0x24f44a2899893a7 0x24340db88e30a56 0x251653d8306927b)))) (q (q (q (w 0x20aa4ccc16104bd 0x54c35384a3095e 0x54e13689d311aa 0x15542ae88c91255) (w 0x13d407d818a91ab 0x5fa0c5c0871026 0x4643da49d382aa 0x1a741db4a318226)) (q (w 0x12f41e385ab0d5a 0x15fc2c380b6876f 0x28ce1aa86b48d5b 0x21a21fcc1d507f1) (w 0x226a523c6b70c22 0x17c2044a518672 0x297e24c8aba8813 0xc6c534c31110fd))) (q (q (w 0x29ee0f285b494df 0x1a94367848915e5 0xcb61d8832c950f 0x21321d8c301117d) (w 0x213a54cc2f7191a 0x9dc0fe4a9d8a5a 0x2ade56185c4955b 0x2ada55dcb371005)) (q (w 0x2ade34083e101f6 0x1a042df821b0b89 0x2434377893c8437 0x2b0e03f88cc927b) (w 0xf6441584a10c99 0x17042df86a70596 0x21542f489069057 0x29063408a40959b))))) (q (q (q (q (w 0x2abc345866d1055 0x224a415c6150d02 0x2b765378ad3861a 0x213c405882b10ad) (w 0x1bb400485d90632 0x2b7400485e30bb6 0x12f450f893c95cf 0xd5c43c835d1006)) (q (w 0x25fa49eca6f15ce 0x24f649e80090bc6 0x221d9c5e50765 0x24f649e8add0bc2) (w 0x295e0ab86a914ad 0x3432415c5f11055 0xdcc0164add8966 0x6400f87ac95cf))) (q (q (w 0x15dc6404af38046 0x1a2e34582ca962f 0x2258cc5db0011 0x24f453788ab0bc6) (w 0x2c3412f493d92fe 0x187413a8644961b 0x2a2e1618a8a966f 0x60c0ac809f118d)) (q (w 0x2145614b4982fa 0x197c0ad85409587 0xa543224b4d8cc6 0x3e007825e96a3) (w 0xe2464c858708a6 0x2d4e4dd86a51192 0x20725a7c5df169d 0x2da61aa83630c62)))) (q (q (q (w 0x27725a8c29f16a1 0x2de45a749dd8672 0x14b434d866703ca 0x22342fb86e70cf6) (w 0x14b64f08311110a 0x1b6c4dd825b1191 0x3ac17b4b758a5a 0x2dd419c8b691006)) (q (w 0x21e448b81e51076 0x14b449586db0a5a 0xab416c82f496eb 0x16dc1e783410676) (w 0xab62ef85ab03ca 0x2d3a1e7cb4b1a4d 0x2aea5bcc1e5138a 0x1441564abb81d6))) (q (q (w 0xbdc49e84bd13e2 0xab62ae893303ca 0xab407683cf1265 0x1bac48682ad8aba) (w 0xf3e2d585df123a 0x16ac2ef891d0559 0xf3c4ee8b78855b 0x14b443c891716ea)) (q (w 0xf3c156890d1576 0x245c471887916ea 0xab629688930a5a 0x46c18343cf8cfa) (w 0x19a433a82a50a5b 0xd8c1aa857516a2 0x24ac62d8803133a 0x1854340893d1a22))))))) (q (q (q (q (q (q (w 0x17024eec5f11076 0x169255dc57504e6 0x9d424482d30a56 0x2aec3368aaf0c6a) (w 0x12cc32182991a22 0x1854340890d15ba 0xe3c4ee88e30be2 0xab41e788e3127a)) (q (w 0x15d43368c188533 0xf3c14c88928a57 0x277635386b88533 0x1ae43368a490b7d) (w 0x29262f886150d02 0x263c3238159177d 0x2d4614a829d053e 0x19d4152811b060e))) (q (q (w 0xd8c1aa85750cd2 0x185434084bd1492 0x316c40185f11076 0x243449e86db1256) (w 0x1fc0334a498dd6 0x5540cc83b90606 0x24dc242848d0912 0x170455b8b4919aa)) (q (w 0x17c441d85750b7e 0x27745df81ab0236 0x1ae2033c6810c2a 0x185434080670cda) (w 0x292462d880301be 0x1bac48686db1256 0x2d440b84067927a 0xd542ba82a50cd2)))) (q (q (q (w 0x46c0d5806706c6 0x18543408a4901be 0x316c40185f11076 0x243449e86db1256) (w 0x238c14c831f0dd6 0x24f41c782ad079e 0x1a4454e869a80cf 0x213c2fb86e70cf6)) (q (w 0x19e033885d108e 0x1b24362836b1529 0x7941e385ba82e3 0xab61c184ee8533) (w 0x341214cc5eb0531 0x271414c43038bd6 0x223214cc88d0dce 0x218c14c83390606))) (q (q (w 0xc0a14cc0670622 0xa141aa43038672 0x12261528198879f 0xeda14cc67d0531) (w 0x2114373867b0bba 0xedc33e8856876f 0x210214cc0670532 0x17ac25e8ce3087a)) (q (w 0xede465891d078e 0xf1c2f58303148d 0xc0e1db890d0dd6 0x24ba1dbc11b0291) (w 0xa6448684bd11aa 0x24f41c7831f00ce 0x1db4495448d8532 0x12f4486848d0db6))))) (q (q (q (q (w 0x245a246c29900ce 0x13be3758303133a 0x12f426e83c114fd 0x4342aa82a09083) (w 0x37c1fb8ab309e2 0xc0c48b84bd1082 0x21e442e848d0dd6 0x2bc2150c0670532)) (q (w 0x9dc56b88418782 0xe3c60c86a906ca 0xc0c48b8615127a 0x3ac27783390dd6) (w 0x123415088791006 0x19e033829910ba 0x1ff214cc11b193d 0x169a150c907143e))) (q (q (w 0x124c2cc43038362 0x13be188888a891b 0x232220ac6a90829 0xa9400744d989b2) (w 0x1372007c6b90c46 0xe00184db0066 0x2df2019c57f00e9 0xb5c4d048d58ca6)) (q (w 0x1ad420a86b6926f 0xfa410d441586aa 0x271604b846a8437 0x292631083d9095a) (w 0xf840a4803f0b89 0x1ac11643e1810a 0x2a7603b88cc94ff 0xcaa050c03d0141)))) (q (q (q (w 0x15ec58d432b81fe 0x29de2878a769567 0x13d255bc5091a3d 0x17c433044f58236) (w 0x37636e80dc8cc3 0x16f2413c5df104d 0x14644b945bd8d12 0xfe60ed83f892e7)) (q (w 0x280256ec6eb15b9 0x16143cb43b5876a 0x28061348b6a8f2f 0x136258dc6db16d1) (w 0x1a0420a44d984ba 0x94e1298308882b 0x3332184c5df19a1 0x6b40c54b49859a))) (q (q (w 0x3e340800e8317 0xfe2021c5bd0085 0x17744d343f98d02 0x1e60d680788b7b) (w 0x2d22307c0f30c1d 0x46c0c549a7894e 0x3e1aa800e8317 0x1afa5a4c31700cd)) (q (w 0x20c41c583838706 0x1dc3d6438b8d4a 0x81451c4b518102 0x2d2618e8b4896d3) (w 0x1ad435b86a91371 0x192a5bac35516d7 0x317a5bcc4a10c66 0x19c41834b818546)))))) (q (q (q (q (q (w 0xc3c0334b978cce 0x97c1aa8b9880cf 0x20be36d882f118a 0x18bc63e86a30da5) (w 0x2d2403388928d47 0xf042b286b880cf 0x23162f889768acb 0x2d24449830b00cd)) (q (w 0x25de03f842e80cf 0x2af61528abd044d 0xcda0a8c32502a1 0xda4305433782c2) (w 0x2e6602388cc9693 0x224a5cdc1590329 0x2040a44ba18616 0x2f2607587ec9773))) (q (q (w 0x2f2e3fa80eb10d5 0x2a242eb804f1a79 0x2f7645b884e9513 0x2fb62f185db10ad) (w 0x242ec8565138d 0x178c42a456580ce 0x2f742f3885697ef 0x178c4304bdd916e)) (q (w 0x28fe1c98a3e9807 0x166436286cb1a76 0x27c4028846f08ee 0x301e25e855d09e6) (w 0x303e2f385ed10ad 0x30fe0338bed0011 0x34ec0014c43816a 0x172c5eb86c50ca6)))) (q (q (q (w 0x27c4603893300a2 0xe00484bd0aba 0x26cc21a80eb14a9 0x12cc29483fd0c86) (w 0x26c400188550dd6 0x310c60185e310b2 0x1c49e85d909da 0x103c61f86150b5e)) (q (w 0x10d603380090212 0x332a259c5e31361 0xc3c21a449f893e 0x24ce2ed891a8b97) (w 0x94c5a988311635 0x1a5400485db0542 0x1554279810d0afe 0x19c25e86db1192))) (q (q (w 0xa862ed887284a7 0x223452acb1900cd 0x24150893304a6 0x295448f425380ce) (w 0xa129c2530b16 0x2448989070bc2 0x241508a55000e 0xe033893d04a6)) (q (w 0x29542f08cfb11b9 0xc37580670012 0xc05a88968007 0x104c19342538b96) (w 0x14469d84db09ba 0x27c46038b6d09e6 0x16bc00484bd0aba 0x2242150c067127a))))) (q (q (q (q (w 0xce41e082f703ba 0x10d425e856509ba 0x222a193c6150d02 0x94c00185cb0542) (w 0x94c2e5886284a7 0x17841fe888484a7 0xc9c075830f0fda 0xc21a80670012)) (q (w 0x10540a942a184a6 0x17844358add057a 0xfe412986eb0542 0x24f41c780090006) (w 0x10d418a843500ce 0x1a141a98b0c8007 0x54e291869a80cf 0x22ea129c1e51531))) (q (q (w 0xa865c982f703d6 0x167a15ec6a70d61 0x132c4d74327894a 0x24ec4a143f981f2) (w 0xeb2209c6830d4a 0xeb61ae8b750582 0x34f221ac84d0ff9 0xaac5d244a5889a)) (q (w 0x148e2f4884c897b 0x3122b2c0ab0331 0x172e055819908fa 0x9a34dc29704bd) (w 0x28042da484d8afe 0xdb41c982a09123 0xcf41a2874e923f 0x130c34f853a9267)))) (q (q (q (w 0xd1c3a7493b8ac2 0xf2c4d4493d867e 0x16da3d5c1eb0f56 0xb5c17949a98056) (w 0x298607c8a6094ab 0x15e61a0857905ed 0x8ba519c6831465 0x8c1dc4a99856e)) (q (w 0xf9c1f18453003e 0x8c1de84e8961b 0x114c00f80190fb6 0x1a9c2648a0c8fb7) (w 0xe6c1b58ba29633 0x2c6c4dd4b538742 0x1d0e2c38742974b 0xfac01e8039017d))) (q (q (w 0x30fe26184f2980f 0xeb65ba83790759 0x1c37b871701e1 0x1c5e01782f081e3) (w 0xbc2621c1ad1381 0x13142794c4f8cb2 0x268262dc0f11a4e 0xe41db4c5d8a9a)) (q (w 0x3d408087f298bf 0x31ae05280be98c3 0x1b24525869d05bd 0x31b626584e885bf) (w 0x2caa63cc4af016d 0x8c22983bd0772 0x1f3c257801f0032 0x148464185a70b72))))))))) (q (q (q (q (q (q (q (q (w 0x66a595c1b70dd6 0x18440f28c7d950a 0x320660c86b1120e 0x94c44d80df15d1) (w 0x29ec4834ae98d06 0x2b9a53dc6110c2a 0x1ad435b86a90c3a 0x384073870495cf)) (q (w 0x13245104c83927a 0x17c46778a7c991b 0x29f6341861507ba 0x326617b82d90ee9) (w 0x32c634184c909c1 0x104c35a816106c9 0x1b44589866b0a82 0x95c51986831922))) (q (q (w 0x205c3528be913d6 0x95c34a86ac997b 0x257c1be86050036 0x114a660cbe90d06) (w 0x7640ed8813191a 0x1a0c1be8c911982 0xe2465e4c8d97d2 0x32361738c8d10fe)) (q (w 0x6640c8853d02c5 0x139407a83b9015a 0x64265ec4e1154e 0x6bc57340db81b6) (w 0x195427841af8d06 0x1f8c253864895cf 0x12ec32a8aaa9983 0x6444f281989557)))) (q (q (q (w 0x95a2e5c0a90b96 0x203c013825f0afe 0x32441ab835b06a2 0x1a0c5f4895f06fa) (w 0x257e189887c86fb 0x257a4f2c4991a25 0x14944b0495f86fa 0xd6c17c801a92c3)) (q (w 0x114c26486788037 0x288217cc1d903b6 0x9d43244a2185c2 0xd0c3f64ccb8c3a) (w 0x11f46654ccd90fe 0x1d0e3178742999f 0x32020a9c5f702a5 0x2ba63418ae90cde))) (q (q (w 0x184427483c110d1 0xce435a86b70cde 0x1a0c12980df15d2 0x13a406f80e895d3) (w 0x8c42744c818d06 0xb2c0fc42318b8e 0x27fa0fcc3510c0a 0x18bc34a881d199e)) (q (w 0x192425387d686a3 0x2daa667c2a9056e 0xd740d74b6b8c0a 0x13a458f817a835f) (w 0x33462928c8e963f 0x6640cb80d902c5 0x337622983bc832f 0x1e041e28d2b1661))))) (q (q (q (q (w 0x179c0f288270336 0xd7c03343c58b56 0xa3c23c842499c3 0x1bfc2de8ac7125e) (w 0x196406680310eea 0x262419c819b05ee 0x31c43c0845f0c22 0xc0f2871d0402)) (q (w 0x16f2066c5ab0d7a 0x211c03ec38900fa 0x33608480cd109e 0x23242c3857f1425) (w 0x2fa434180cd111a 0x2e8c2268704819b 0x196416b82d90062 0x2d040cd889b05ee))) (q (q (w 0x1ff2212c5e903ca 0x27ac37d47058346 0xe0a4c4c81710fe 0xca21c1c6d304ae) (w 0xe2c6488a130afe 0x1f4431432990e6 0x1ab41c1407d90d6 0xe0e5d386a5103a)) (q (w 0x22141708381066d 0x16f435f835315e6 0xe0c31286310c5e 0x161c17c43378d4a) (w 0xcdc40986951192 0x2fa4352868300fa 0xc2c439407d819a 0x33403e82f9911a)))) (q (q (q (w 0x130c31383c480fb 0x33649785bd0cb2 0xcde423830d1091 0x22141c0c30d1139) (w 0x31c467b855d019a 0xc34409438b866e 0x10fc20683c48d7f 0x2b3457443c58ac2)) (q (w 0x1f41c5840d90aa 0x14f40cc438b9a0e 0x12c458a82a50322 0x6cc25382cd0176) (w 0x8bc03887e30236 0x184432286430552 0x7942de87810c4a 0x218442188e7112e))) (q (q (w 0x291410640bb8bb6 0x24bc3148b730cb2 0x213c56385bd0d76 0x14f65b78b6d0bb6) (w 0x68c1a1842513f5 0x94c0188c5a903b 0x14f4100871d103a 0x17f405d855d18e6)) (q (w 0x1f434c80030bb6 0xbc205dc40d0716 0x34f438381e30ed6 0x82c32c84c5021e) (w 0x28e435d892f0412 0x215c2ae8c0f1226 0x241c46e891b081b 0x2ee03e838b0176)))))) (q (q (q (q (q (w 0x1c321c5c95f115d 0x15342cd470d8176 0x25d24f5c49512bf 0x2ed24bacb030ef2) (w 0x31403483ed1a06 0x2dd414282c30152 0x1f1c4ba87eb035a 0x30e424784910932)) (q (w 0x21d440785e70b32 0x2c56433855d16de 0x2045b9c0771031 0x29b41c282c30b96) (w 0x1fac3e3811b16ea 0x2c540ce81a3034a 0x218c407884510fa 0x27c258ac68309da))) (q (q (w 0x16ec2da84110caa 0x24cc1d08a0104c6 0xd7c03382851342 0x27ac2cc84910ef2) (w 0x1fa45b781a31606 0x202c42c886114ce 0x19e2f384ed1096 0x166424889751941)) (q (w 0x157400380431872 0x2e9e0d18ca08b6b 0x15745b68b6f0b6a 0x2c540218067193a) (w 0x19e03e80bb0e1a 0x16d62cc800b12e9 0x2dbc3fa81a31872 0x21ac47380430aba)))) (q (q (q (w 0x19c45888df109e 0x19e38680bb00fa 0x2ec2386c0711531 0x19c45c48b186d6) (w 0xc4c43940678176 0xa1449983a09533 0x12443bc8ce11746 0x2dbc61c85991606)) (q (w 0x1ff454c88a50346 0x21cc48d80430aba 0x20c446088dd10ae 0x2ec03389071226) (w 0x132c617406780fa 0x291a03ec4e50292 0x2ee0018c390eea 0x250c19c861118f9))) (q (q (w 0x1a940f286830d6a 0x294254cc5e9148f 0x113406580bb0eea 0x94c06f8aab09e6) (w 0x17a434180031872 0x2a6467b40bb83ca 0xe2c1be88648eeb 0x26221bec97f0eea)) (q (w 0xb9c1c58be912da 0x33d403e437d86fa 0x2a45b5407d8a4a 0x1f2425a8089018a) (w 0xc343f681a105a2 0x6be0d7819d0d06 0x94c35880df136d 0x6bc05d42d18d06))))) (q (q (q (q (w 0x6be35f840f0aba 0x2aac279810d00f9 0x17a4341825301be 0x6bc40b819d03ca) (w 0x6be2ae840f0176 0x138c08c81130771 0x44e67a852500fa 0x206465e80ad01b5)) (q (w 0xde408980f5026a 0x203c1d68b6b04b2 0x149418981b519ea 0xf0461140ad8d06) (w 0x149408184e31282 0xfbc04140db8bd2 0x327c0868a3109ee 0x2192041c103096a))) (q (q (w 0x25fc0d780ad01b6 0x2b6683806706fa 0x2b60568d431145 0xe244648c910065) (w 0xce430884717d2 0x37c06dc1ab0225 0x291c1298843100e 0x17a4638881d0d06)) (q (w 0x4d605680670066 0x23220d7c52512ed 0x203c4318351109a 0xe0c6a686d28627) (w 0x2d3c10f8abf0c4a 0xe6c1d083691922 0xce44a186110bd2 0x1a9434186b50626)))) (q (q (q (w 0xc4c0218ba717d2 0x2fa435286830d6a 0x11cc23789588627 0x1e144998a7886a3) (w 0x30e42a283510ef2 0x24942f485990b2e 0xd4614281a311a6 0x2cd45a7821f0905)) (q (w 0x1ea4499862d0742 0x234c49287590ef2 0x116c5ae421f850a 0x15342cd837d88ae) (w 0xd442ad8557043e 0x87e0d185e9081e 0x182c1d08d151265 0x68c3bc8785056e))) (q (q (w 0x115c22d85b286a3 0xd462f485ab06a2 0x10c403821f19c1 0xcc189884310fa) (w 0xce0568067026a 0x16ac3c08bfd11fd 0xdb45008bed026b 0xd0c581839b0742)) (q (w 0x30e45b78b6d18e6 0xbb43c0421f8aba 0xbb61d082a11402 0xba435b86110f01) (w 0x196c02882ed0672 0x130c34f89f109e6 0xc2d58bfd192e 0x16645b78b6d18e6))))))) (q (q (q (q (q (q (w 0x2fb42ae8c390b2e 0x87c3f48b75050a 0x44a10fc80b0d06 0x68c3f482ed81fe) (w 0x202c341821f033a 0xc4e1cb8424843f 0x292a1c1cc1d18b5 0x12c1c18185123e)) (q (w 0x2ec1898a1b045e 0x87c2f481e5103a 0x15745b68c730006 0x32843f540bb881e) (w 0x7844d483ec843f 0x196c0678b4716e2 0x13cc1b680510b56 0x130c34f89cd13e2))) (q (q (w 0x30e40058975192e 0x31cc00185990b2e 0x17a42ae8b6f16da 0x44a189c0bb0f1a) (w 0x87c021880f1322 0xc4c0ce81a30d06 0x19c00180330176 0x104c0504033815a)) (q (w 0x6cc50980c71962 0x12d429280891922 0xda415482b70fb2 0x5941a1839b0742) (w 0x2fa4019885700ce 0x2c6c44640bb815a 0x1a0c05d87fd0d6a 0x2ee35280331062)))) (q (q (q (w 0x6740d182ed0ff9 0xca2189c8310d06 0xc4c4188be90176 0x2ee03380ad0066) (w 0x2c0c1d082b70f09 0x3fc03e43298686 0x13cc086838b8356 0xca43fe8c970986)) (q (w 0x165c2cc8c390016 0x244c20786830006 0xc4c42b88c11062 0x2ec48d82f90aba) (w 0xce05680670066 0x2b3442a8ae91171 0x2452019c033120e 0x213c033c1f907ee))) (q (q (w 0xf041ee8b0d0bb2 0xd6c1ab82310a56 0x2674336866f0d4e 0x202c30a86831832) (w 0x239a056c0331092 0xf041ee8b0d00ce 0xd6c1ab82311806 0x210c336866f0d4e)) (q (w 0x1f9405a8c19133a 0x18542d786830006 0x2ee1d4864880cf 0x11f42cc819d032d) (w 0x321c05d848f0902 0x28e45cf86ba8177 0x2c3405d887f113a 0x18544eb8c8107ba))))) (q (q (q (q (w 0x1a9c354866f0cce 0xda43628625133a 0x157460c869d0d92 0x2b8448a40bb80ce) (w 0x17c41e0864910d6 0x203c29582310596 0x1854341835706b6 0x1aa4337866d133a)) (q (w 0x129c58641979832 0x40c16184e90c92 0x1f2a0fcc1a10f96 0x190c16185f11686) (w 0x7e42cc848f0c92 0x205c4328ce10f06 0x1b1431280bb032e 0x2674337869d0d4e))) (q (q (w 0x157430a86831832 0xcc05685e300ce 0x4341028b9680cf 0x1aec51c8369108e) (w 0x2594533884f0d92 0x2b6084869d09da 0x28e44978221189d 0x2ac15480c48177)) (q (w 0x2ec2c883a10366 0x10643f1848f00d2 0x239c1fb8a5f082e 0x123c15486488177) (w 0x6620cbc5990742 0x7e6240847d09ea 0xb0c3e484f5060d 0x14b44094221852a)))) (q (q (q (w 0xd94110841503ae 0x6940fc8ccb0c92 0xda43128197033a 0x2ec2ae86c90d8a) (w 0xf9c5868109015a 0xb9c64083c107ba 0x2d41c785af0006 0x19bc333861513ae)) (q (w 0x306435386a90d3a 0x13a2056c99d0672 0x2ee3418ad705fa 0xe8415482b71981) (w 0x68c05d8b0d0c66 0x21f44218ce11216 0x2d430a85af12ca 0xce460c86a70cde))) (q (q (w 0x18cc0cb4221933a 0x2ec3f48b0d0346 0x202c422804319c2 0x3064353866f0c2a) (w 0x8842ae899d0672 0x2572118c003015a 0x105416182a716d2 0x6943f587c7196e)) (q (w 0x1b1431281970346 0x185440785e310c6 0xce460c869d0cde 0x2b4110855d133a) (w 0x65a118c2310006 0x15743628625174e 0x2b411082310086 0x30644ce869d0672)))))) (q (q (q (q (q (w 0xcc03386150006 0x97a056cd4300cf 0x31413a81978586 0x1c43eb80ab0366) (w 0x105c20c848f00d2 0xf7458688db07ee 0x20b45fb8c810782 0x1aa4337806710aa)) (q (w 0x8860198c190d4e 0xda40fc8beb0fad 0xe841cc819d033e 0xf9c5868633199e) (w 0xd4c05d87fb0142 0x884438804306be 0x185460c866f0d4e 0x228c42a882d0066))) (q (q (w 0x10e19c8067015a 0xda444580a3060d 0xcc021899c80cf 0x24fc07384a48067) (w 0x66c17b865905b2 0x229443287ef03ca 0x24fc01884a48087 0x66c17b865905b2)) (q (w 0x1f2a050c89b03ca 0x6740d0848f161e 0x1722051c5970b2a 0x12ec63340ad8f06) (w 0xf7429284e08177 0x1de4681849a83f3 0x30e4558800b0f16 0xac415b839b0b32)))) (q (q (q (w 0xca110c55d0742 0x2182118c58b186e 0xa9e2c580330db6 0x2ac40f48a851489) (w 0x27ec1cd82891402 0xad43c242cb8686 0xe841cd85e71562 0x1de44d883430596)) (q (w 0x2dbc61c85990016 0x212c153855d1606 0x8c40d1885710b2 0x1e341c5853c854f) (w 0x325c26184f3021a 0x30e42cb85990016 0x202c42586830006 0x299c43087e910b2))) (q (q (w 0x13b42c580330db6 0x172c0408c2c8597 0x211c1b4811b14da 0x129c06242f98732) (w 0x1e7404b8077003e 0xd640c18a6102b2 0x3c20bec0ff02fa 0x27c406581eb00a2)) (q (w 0x27641bd82df05e2 0xbe442283951496 0x5f419c86af06c2 0x1f1462180a90586) (w 0x1a0c001819d034a 0x1b6c53388611016 0x3fc276858b0066 0x8c442b82cb0fd2))))) (q (q (q (q (w 0x157406640cb854e 0x22945b180cb1a42 0x162c01986ed0dca 0x226c0738b58854f) (w 0xc1538d211646 0x1de43d180cb0bd2 0x1664005877d0ede 0x30e45b188a71606)) (q (w 0x1bb445286e50aba 0x1e02153c58b0066 0x2c8c1a481e104e2 0x1e8c153832102de) (w 0x166400587790ec6 0x2d8c5818c390b2e 0x17a4372855d114e 0xcc37688a50196))) (q (q (w 0x1bb45e9416f8b16 0x1b942ae8043054f 0x59445280cb0bd2 0x10e2c580330dda) (w 0x1e8c59182a710c9 0x2d8c24a84910ef2 0xa9e37688a7114a 0x194c22d8b7b1661)) (q (w 0xb2e1a381850a46 0x25e4165808310c9 0x165449d82a7113a 0x10c0b6816902ce) (w 0xc0b781a10f96 0x17a4372855d16c6 0xcc37688a50196 0x2fc40c140438b16)))) (q (q (q (w 0x2b443280839642 0x10443e5889b037a 0x2294341840f0932 0x1f20b3c7ef01fe) (w 0x1a0c0b3889d0356 0x59e3f780ff102e 0x19bc0d7863b1925 0x33d41fc8cb70f6a)) (q (w 0xce43b6889d12f2 0x13cc1f7810d02ce 0x2c64b84c313e2 0x30e42cb8599091e) (w 0x15744538b630006 0x229406585e90dca 0xcc37680430fde 0x19dc59041678b16))) (q (q (w 0x60c36a82ff0226 0x205c34180ad10ca 0x154a056c7ef01fe 0x24bc44e416998f6) (w 0x2aac279810d00fa 0x59c0ce80ad03ca 0x1a0c02187ef01fe 0x17a4372855d102e)) (q (w 0xcc37688a50196 0x2ec03e40438b16 0xbda03ec52509ca 0x226a056c16d02d6) (w 0x2ee0f2819b1932 0x1b92005c00b0b31 0x1c4456341678aba 0x1d643d483510b7a)))))))) (q (q (q (q (q (q (w 0x16642cb85451872 0x5be49280070346 0x13c447384bb12c1 0x21f40b7846f0922) (w 0x68c2cc8007103a 0xa9e5b785b482df 0xb2e0d18c3916da 0x162c01986db02dd)) (q (w 0x32c02180070596 0x13a426587b882df 0x2440628c0700ee 0xb0c5f580a9012e) (w 0x210c3f180ff1382 0xe0a165c683100e 0x2c8c50d822f0096 0x2445b9404b83ca))) (q (q (w 0xb0c5f58a6d0b96 0x218c4e0811b070a 0xb7e3f587c7101e 0xb7c65083610105) (w 0x2dbc5d1804b1322 0x123c3c2840f0596 0x16543cd819d034a 0x5a43a687790b2e)) (q (w 0x10c341800309da 0x5bc00380cb0bd2 0xb7e2c580330db6 0xb2c25884a70fb5) (w 0x69408982fd8fc6 0x210c3418599033a 0xb2a194c80701fe 0x103c24c87e3037a)))) (q (q (q (w 0x14c4194848f100e 0x18ec68d83a08597 0x19bc3f181af056e 0x32dc0ce81bd077a) (w 0x149403e8cf507f2 0xca424782cb11ce 0x1a0c403884301fe 0x13c41f785310db6)) (q (w 0x79c5b841af8986 0x173c32d8229019e 0xe541c980a10b56 0x28627984f100a2) (w 0x17a411083911269 0x203c06d886a83cf 0x1f404140db8fd6 0xc2c40981ab0107))) (q (q (w 0x264406d821f06c2 0x2f5c050892f03ce 0x6bc5b7869f139a 0xc16f84c309e2) (w 0x10c2c580330d06 0x5bc00380cb0bd2 0x6be5b689248143 0x79e230845d16b9)) (q (w 0x2840f3837d0b29 0x1b6c0d780cb0bd2 0x2c7a050c58b0066 0x111426481590226) (w 0x1a0c2cc8329033a 0x79e40380ff1086 0x239c3f181bd00f9 0x3fc0f384910926))))) (q (q (q (q (w 0x1f634188071086 0xfc44e4804b1321 0x20a0f3c4330bd2 0x36c1b0830b1026) (w 0x79c0258991043e 0x1e443c987a11746 0x1a0c00185950aa6 0x10cc0d780cb0bd2)) (q (w 0x2c0ce8b6f0876 0x162c01986db00fa 0x12e02180a102de 0x11bc239898513e1) (w 0x1b6c050807d0096 0x5bc021858b0066 0x207464e887c8097 0x162c01986db000e))) (q (q (w 0x10c065804b0aba 0x3fc34182fc80fb 0x5a451e4083900e 0x20c0d280711046) (w 0x3fc58c811311ce 0x201c49288430356 0x1c34180030db6 0x155c2ad855d0aaa)) (q (w 0x162c019804b00fa 0x12e06585e90086 0x1f60d1855d054d 0x20e0d183430441) (w 0x244c021807d0195 0xcc36d891b1182 0x2372050c04b0b16 0xc2c1c58873081a)))) (q (q (q (w 0x130c279888d021a 0xc005859702d2 0x20c448980430d06 0x1b6c48d855d1182) (w 0x2843fe858b0066 0xfdc4e440db8096 0x1e9a0f3c55d02df 0x25c03b83eb18da)) (q (w 0x3fc5f58969018a 0x79a10fc0a90586 0x23744e0821f091e 0x6740d283130fb2) (w 0x20c4021868301b6 0x162c01986db1236 0x12c05087fd01fe 0x22dc18980da8143))) (q (q (w 0x12c02180cb0142 0x32e2ae800a8143 0x36e1a282b10741 0x79e2ae81a31871) (w 0x13a40bd809107d5 0x129c50984c902b2 0x1f6407f89c1043e 0x1a0c0ce81a50626)) (q (w 0x79c3fe8c391062 0x246c2ae80a108aa 0x10c2c580330db6 0x1c5c1d840438096) (w 0x1964262893d0dfe 0x24bc35d8209009e 0x2bfc270404b9472 0x25e41ee85f119ea)))))) (q (q (q (q (w 0xc432804b113a 0x229c5b180430d06 0xcc372855d0dda 0xc2c5af40a18b16) (w 0x1df43bc80a103cf 0x229c5b182311606 0x1b942ae800b0dda 0x29f2050c58b0066)) (q (w 0x130c497889d12f2 0x2843f78c9701fe 0x229c5b180430006 0x16642cb800b0dda) (w 0x162c01986e50aba 0x87e07f84e28143 0xcc05081671871 0x28611885e30b16))) (q (q (w 0xa9e2c586ed0065 0x5ac17981e710c9 0x5ae32c859502da 0x1df40f3804b10c9) (w 0x5ac24a84910ef2 0x24bc45380070986 0x1d3439781a68097 0x338c52f816f092a)) (q (w 0x12ec26184e90782 0x1fbc07f892f000e 0x162c01986830096 0xa9c45382310142) (w 0x12e2c5803302ce 0x9cc13c80a31625 0x7f43f78cd1015a 0x40c07f867310ca)))) (q (q (q (w 0x32c42df81dd007e 0x17c41598a7d0c2a 0x1bb444e897907ba 0x1a0c00186e50aba) (w 0x284021858b0066 0x149410f403f8096 0x12e473880707ba 0xfc15385e31091)) (q (w 0x1744104862c807f 0x24bc1fb8a390caa 0x28e05a80428143 0xfdc32a863909ed) (w 0x1f405040ad925e 0x1de43a287b1015a 0x151424880a3035e 0x1c01f85970b32))) (q (w 0x1bd42eb40a193d6 0xaac5d1862d05ae 0x13543d8834313f6 0x1de444b892507ee) (w 0x155c0518a67124a 0x13b4050855d0ab6 0x2864f58007007e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,15089819494550180372486),(3,67),(4,66527433515093),(5,4685909895568966672416),(6,138553096519884),(7,76473782494087081736028317),(8,123708548612265),(9,9335097462319832473769),(12,119860593524869),(13,9408979023550479835298),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(19,981897982156111924),(22,77378373754336014845100192),(25,77380587516760990008942679),(26,7674638256168252850309),(31,76472417160271959931150400),(33,76472970765281994583318615),(34,436895897461628957),(36,617050328453922884),(37,9371977430865564729372),(42,9371648620262064889941),(48,977384483971113100),(51,74357202849376718119764031),(57,1148518522240155798),(58,981897982156013608),(60,779215654804922503),(62,2576128492271751845893022402551837),(65,2576128492271751800856475567726621),(80,42041155935927969329673978273627111453),(81,77078356012292994648252503),(86,10847153941385348456488),(88,8191286718315256610966),(89,7933005268139679858836),(90,17114833125),(91,119860593524918),(93,2109620688057955812204622354128902),(101,572010484829118496),(102,2576165631682114530876374743687209),(106,7342691439533838475398),(109,292758717542432797),(110,1148557009711014095),(113,77380661420849020724936866),(116,9445872502352250314772),(119,76470978332271153312407700),(120,3099179116718851145732),(123,118209647976595),(132,109962438058089),(133,954862087519248519),(137,9002970485202682642580),(148,999917878961954963),(149,8560257638483816398993),(154,11053810516852679559751679431097416680350572462112),(156,981901280825409620),(157,436899746289295377),(167,9335115478367811158180),(168,1270064577035599899),(169,9445854497302812205257),(180,262471399174598936929398964252),(184,314473645684378087623936712748),(190,4320618764231511992998838465052712),(192,1004406081533935756),(194,454892702778335252),(197,1139503624994611345),(203,837766849014022289),(205,454896551270432809),(215,17046528094),(223,98967322140813),(229,136903627808916),(230,1121518367436087446),(231,125908511531209),(232,125908377215123),(233,14430150837),(246,10773132750418941878276),(247,10773348923201055662084),(248,141304223744096),(249,495453139924344905),(250,139103322103968),(251,999917878962102407),(252,1099004217455689929),(254,810742502202318980),(255,119989023840511190087385094),(256,544991084812869673),(257,1026919682362613892),(262,32038674249289998237229062),(263,6863013048721104756898),(264,7305698876042572267655),(265,113263121064103),(267,103908211408944),(268,95668787273862),(269,42041541452770861791971978035911262340),(272,2576128492271751800856476037488672),(274,257522056942888122233301475381),(275,549700692219197857197966205078),(282,69827176439887),(283,1013428127954239648),(284,141304223498304),(285,633901769136772302177871241257),(286,9076770979996205637767),(288,10805313564),(290,139101979811997),(293,140202833805519),(295,32038784983802034472189980),(297,77380586976267454355152916),(299,140754602934447),(301,1148554259388268664),(302,140204712927415),(303,102266259734690),(310,139105000005857),(320,1067448230181314708),(321,76471494859125663271723153),(332,972888032712753297),(336,2150185501824687082370019671310342),(338,105015642783906),(342,140200551743650),(345,1139536613296603300),(349,52896740328292604724740232),(350,1153060609204256987),(356,869296994543485073),(360,5192923327529188583950825210421289),(365,1157564204535513140),(366,69825095983177),(369,7748456756011550802067),(374,9002970485202682642589),(380,190085828341001581413366717372942124252396903219986472),(384,238715522013962260),(385,1153045214162190493),(386,2150098845719447346883892655210500),(388,1639365793257193513),(400,69825297096763),(401,100617394061364),(403,8302034751047723122833),(405,86321663098964),(406,262470492295739760873408970758),(410,9445881518899099820187),(411,11274813480),(423,869298643609600157),(426,1139514621251829917),(428,846764701413154949),(435,468412297619251205),(441,106115691282594),(442,12953575550),(445,69825297276990),(448,109963444289600),(451,77078356061845239093788700),(469,66527232049190),(471,80273342496835),(472,2150098844208105591414070947512326),(473,454910296507981865),(474,32039670540121858879045636),(475,972878135564599432),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(482,95043736254013931691301616292735374425703666923126788),(487,1139514620446482479),(488,11953868503918762827780),(489,11953940561512800755716),(490,11953940565911115702276),(496,4949482416688578074037550645952645),(500,954875284611965060),(501,1026932878649892996),(502,3837377666631099293704),(510,139103322054813),(512,12027664488512367419398),(516,963883583378350223),(517,113263121064070),(521,1153061709319676077),(531,468422195371647044),(533,6641535016898080571444),(538,564547810006063499314133696532),(539,1513259508011958288),(540,1148555359906676919),(542,3837314620635906121735),(543,15053020595190753755202),(545,923326993851793540),(547,9408979023552627589310),(548,932334193106534532),(550,3837314625581896466439),(551,986377388634980484),(552,12080119860),(553,119860593524899),(556,138548599734404),(572,468428243692281929),(575,9445877009802585309358),(577,66527836282918),(580,67102135271651103980306574),(582,436900846203306001),(591,1013428677307343008),(601,8121032756),(604,69827176308815),(606,571992889958408224),(620,9445881522746182525024),(625,118761551593620),(629,1130537661385842836),(631,16711942240),(634,1237124),(639,999917878962077846),(642,1148536666665328775),(662,1107989974220161190),(668,52232909922324),(671,8191327264454791561351),(679,141302345039912),(680,1148522920622260386),(690,8191286718314249896081),(691,311992929939422362203222278210),(693,13423157320),(698,604186074354943536044875022504),(700,292763115857379348),(722,1153045214564909201),(726,1868003),(728,139103322226833),(732,1153045214162182304),(734,60479918235721),(737,1062977070777794724),(741,42207532655818064223487422742362464392),(767,9445881518899099697314),(768,141304224202848),(770,1139516821281816738),(772,7932924196748646318227),(773,436884902143926289),(774,3837377684775725842509),(775,122056529387667),(777,200118431744044),(790,1648386740299874350),(794,139654017433774),(800,17047036030),(816,125907840344228),(830,1139547610291798184),(837,77380587539267994372153506),(845,860289795288826018),(849,633902377695404296489691062434),(854,140202699489462),(857,117110270566547),(859,140754468831420),(861,51682885574678),(863,1581219),(879,3837377684775725506565),(882,17248010304),(891,1751936540138848260),(892,436895898602283028),(893,9408979010355669147810),(894,3136216737647807332357),(896,414377898519330836),(897,1751958533056086060),(898,8412417914135516815393),(899,3318039),(900,1842008532686258180),(901,7748447747163028619411),(902,3837251565841264443409),(903,125909182521477),(905,2064424),(906,8053588008),(908,3837364160231941636103),(909,7084401001952498221200),(910,544991086087839751),(912,631424986976067851716553605270),(914,139104663568468),(915,3350807),(918,3350811),(923,3350817),(925,262473513614020486333089488900),(927,3350821),(929,140204713124047),(931,1769972931565568044),(932,8301940149613870891156),(933,1783483730447679532),(934,14352044320389790793794),(935,1819512527466643500),(936,1842030525603495980),(937,3285297),(939,3350833),(940,14499618272979467206722),(941,14794766178158820032578),(943,140754468831293),(944,140204712845505),(946,3350845),(947,3187007),(949,14905446628856040955950),(950,572010484829143113),(951,3252549),(952,3285317),(953,3318085),(955,3318087),(956,14942340130748496445506),(957,103913848479780),(958,14610298737421724516418),(959,9334872255943473397788),(960,66527702065188),(962,262470492148165809933201719312),(964,3285329),(966,11274715176),(970,1153049061915222125),(971,1148557007630278818),(972,80273342496875),(974,756685010740740136),(979,1026900988382969956),(981,3837377671029682503685),(982,900800198816596040),(983,954843394345042004),(986,864771401797632064),(987,138548264091780),(988,1143994578694602878),(989,963850593599782998),(990,100065357119620),(992,1031448024156020871),(993,657604719426961424),(998,10847153943583230590982),(999,9445872496856035664072),(1006,441403896880578610),(1010,864760404399259712),(1016,139104060186781),(1017,1008886589873487968),(1024,123708548628649),(1028,65894390187793823386845316),(1030,515041091276020755919761637440),(1032,468429892288651341),(1034,77380587633871624294744226),(1036,810728206269186100),(1039,123314344747336099095494722),(1041,3837359658831538552840),(1043,55529901039657),(1045,77380587539272392754299042),(1047,631425893596645561652571512982),(1049,9408979023553500029150),(1051,140752589619401),(1052,986376289861664908),(1054,1153060606586691772),(1056,887255859863134228),(1069,76473561164678446676459677),(1076,3984965149812410720297),(1083,1139534415682732192),(1089,3837377668281373466660),(1096,257522057164208510473557360676),(1101,3837377668281373466665),(1108,10804756496),(1112,571992890763640861),(1113,1134992872366907445),(1116,15033172020),(1117,2150098844208105591415719610859524),(1119,2150098844208105591415721020260358),(1121,8449581680390435315848),(1122,9335151505515361149124),(1123,1117012568181407864),(1124,1153061709319749815),(1126,1116972980930379896),(1127,119311306784854),(1128,887309742778802308),(1130,572010484292018208),(1136,76473561164686140237529182),(1144,92369781587996),(1169,3837377681477190885412),(1171,7010605009111415439502),(1175,51682885648457),(1176,1955539539740443426822),(1177,14905446628856040898589),(1179,2150158270771006118239079124811820),(1180,9445804950009323200717),(1186,609128766018704253260907282575),(1187,9408852906269715611798),(1188,140202229817554),(1189,10134519894),(1190,1013428127551529110),(1191,1008892638194090080),(1192,130304208306228),(1193,130306355789908),(1194,1153060609405649132),(1195,102266461036706),(1196,60480119676998),(1197,119305065365576),(1199,436893149487693853),(1201,977373484559269928),(1203,1139528917520556180),(1204,936835043887792261),(1205,15033770080),(1207,119303454752840),(1208,119303454769224),(1209,999917328266281095),(1210,172881056634367762747076662126202952351773),(1213,73753182891143743537709225),(1214,12886286400),(1215,524328),(1216,1581096),(1217,135255031472338),(1219,9002984002601856114889),(1221,119309226115144),(1222,864795044384989340),(1223,855770251199168654),(1224,81919253839900),(1225,85766202261532),(1226,972894631259349140),(1227,999885439275024526),(1228,986383987449807003),(1229,1148536666665304214),(1230,140754468774076),(1231,139104663273524),(1232,262470492037476332793191841836),(1233,7933005284632488460420),(1234,9076901584935490994326),(1235,76473118312215738227761288),(1237,783720904035377307),(1238,972863841108033671),(1239,1139529467276443796),(1240,426024),(1241,10469310492),(1242,8560262140434176327816),(1243,1130537661184376980),(1244,1139541010336301218),(1245,140754468577468),(1246,119305065381960),(1247,9076770979996205916295),(1249,9076770979995400429718),(1250,8707800064226497896593),(1251,47834460618772),(1253,1013428677844189334),(1254,69825498669118),(1255,1139532766213980314),(1256,46733808001044),(1257,846764701413171340),(1258,139654017376430),(1259,140754468831411),(1261,292763116192899092),(1262,1139544861982810300),(1263,131398619668550),(1264,2039860),(1265,16711843924),(1266,3837359656632314044433),(1267,628941247698974383220416757902),(1268,1031448573777617060),(1269,436891499951816733),(1270,8560262140434176311432),(1271,45633759518740),(1272,572010484829143110),(1273,1139547610493419735),(1274,436900846605934609),(1275,887266306565939270),(1276,1148554810553467081),(1277,292763116058705949),(1278,436900845800923153),(1279,9445881522749001547998),(1281,31435023117832311015792677),(1282,436900846270783557),(1283,17614096569012874192139069882590838788),(1284,454914145604223049),(1285,572010484829167686),(1286,1126021967331868829),(1287,69826370871355),(1288,9335097462319832735908),(1290,628940642682630724100044357767),(1291,3984965149814021595204),(1292,1153061709319930061),(1293,3837377660034230853670),(1294,42041825443638678169279933591151755396),(1295,436895898602479645),(1296,77078356151936474907369655),(1297,3726625148993387438100),(1298,8412616123095850721344),(1299,959377231616049297),(1300,1108005919353659542),(1301,3726571094801937383432),(1302,1139534415481462938),(1303,454914145604149268),(1305,77380587633854580723564701),(1306,8412616116498780954676),(1307,1026930678417760325),(1308,468426044132106278),(1309,846779545021554828),(1311,4538191810746502094868),(1312,1139538264443338916),(1313,382843355278901268),(1314,454899300049502253),(1316,9335083938325132976273),(1317,69825297104947),(1318,436895898602676292),(1319,436900846605959197),(1321,1013428127618637984),(1322,32989308690452),(1323,9334908288592877379741),(1324,9445881522749001547966),(1325,47834460635158),(1326,819740900598718549),(1327,3837359656632179826705),(1328,959370085461631123),(1329,7674624745369370738828),(1330,1071986469257216049),(1332,16711680064),(1333,3837377674879584247878),(1334,959367336481177747),(1335,2039872),(1336,9298023808193998979227),(1337,986391683225854100),(1338,7010483410271739207822),(1339,122060220833975),(1340,292766963879641105),(1341,626469296997824359143196500009),(1342,9335083944373252595860),(1343,3837251556495415623687),(1344,8302007728900203405472),(1345,8560262142083443753093),(1347,9445881522749001294014),(1348,4058752118410801463300),(1349,936844940499099784),(1350,8302003217603390636168),(1351,1116998272919339061),(1352,9003042551046480740557),(1353,6936754985170774499476),(1354,38387490355314592152240172),(1355,292763115253374996),(1357,131398619414566),(1358,9150242665829321703544),(1359,136904835514468),(1360,9445746397715736682656),(1361,4990007617582793573218541529907348),(1362,9445746394417134690464),(1363,1098997070630109317),(1364,2064436),(1365,73752333976057706160218148),(1366,851279296895164548),(1367,1153060609606852796),(1368,14905541226988472623148),(1369,1148538315932745878),(1370,3726535066004918345748),(1371,1139534415213011077),(1372,8302021240249378193558),(1373,604186074354943536044875063464),(1374,549700692145365843807141281937),(1376,1139536614974324900),(1377,1117003218305491064),(1378,57181383213094),(1379,55531176271910),(1380,1139544861982556283),(1381,6494006103054195196039),(1383,2398315442904628437009),(1384,77380661402821425928437922),(1385,16644579448),(1386,9261364533069014925476),(1388,959359089606967336),(1389,7969930299079226892424),(1390,1139536614907257008),(1391,17282012711237326575327518455906025508),(1393,9371972920119111884869),(1394,8412670170691841892436),(1395,54432134520902),(1397,103908211294240),(1398,7047444454062500708488),(1399,743151119899574340),(1400,382843355748802580),(1401,981897982156275784),(1402,752191854459879465),(1403,9261373529272213880982),(1404,7674633757517434462344),(1405,139102919516317),(1406,968371786755506323),(1407,70126147096801536703266948),(1408,53332421550148),(1409,572010485097168925),(1410,572010485097603104),(1411,140204712845502),(1412,1153061709319692478),(1413,9445881522747390746814),(1414,1031444175731146949),(1416,1117015317564457080),(1417,981897982156210240),(1419,77379554463060768196919446),(1421,9408978992213727133853),(1422,1098997070630109205),(1426,972895730905170070),(1427,74961370777932934717407352),(1428,69827176046639),(1429,16980386005),(1430,69825296998447),(1431,972895731106496695),(1432,4021795574921199894572),(1433,4021795576570601553969),(1434,4021795574921199894577),(1435,9445872507302469673133),(1436,9076798001594171465878),(1437,1148557009711120606),(1438,67103426624814250410000526),(1439,140204712902839),(1440,58830852235300),(1442,1148557008100319422),(1444,860240859504123921),(1445,57181181501447),(1446,1103503969194827933),(1447,59380406231076),(1448,900800199554834504),(1449,122106193731489567527477280),(1450,1153061709319692471),(1451,1153039714992767040),(1452,11953868506667541897220),(1453,138553432137854),(1454,59380608049220),(1455,17248469056),(1456,468429892825489444),(1458,9076766462650871070886),(1459,968378385771675814),(1461,9445872510598387187874),(1462,8523702366),(1463,69825297129531),(1466,9445872510597112021149),(1467,103908211408928),(1468,9445777914665784180911),(1470,572024229395554336),(1471,108312969494662),(1472,1076482368477593750),(1473,414377900465856589),(1474,140204713083068),(1475,140204712624309),(1476,1139538264443338948),(1477,105011884277854),(1478,16912932928),(1479,13429698115552707969092),(1480,58830852235332),(1481,454899300049461268),(1482,5719867316400044381368080398434316),(1483,1130507972356915350),(1484,1116972980796063751),(1485,8191340761509778399382),(1486,932341890627543180),(1488,16644481144),(1489,14905446628855839596585),(1490,77380661434337277001351325),(1492,981902380337037398),(1493,436895898267099168),(1494,7969961829224622252167),(1495,98964503035956),(1497,116004651442244),(1498,21103644601263457654040081686669410348),(1499,17614238570641620622633775926773809168),(1500,7969714098256210960517),(1501,57181383196708),(1502,105011884048467),(1503,1117012568382709880),(1504,1153045214564819104),(1505,9445872513900344737965),(1506,1139534415213011140),(1507,2064448),(1508,819740899793084437),(1509,7379508363184359145493),(1510,122408425186410819356295234),(1511,119688342092277903713206338),(1512,436900846203641888),(1514,1004420928631717972),(1515,69826371084375),(1516,1004420928095387712),(1517,436895898266763281),(1518,1026930677478531177),(1519,3837161484502867968005),(1520,122060287959238),(1521,65289669010057028514799751),(1522,9408695262138332397718),(1523,7564011834922329342097),(1524,1153061709319676109),(1525,936844940499099788),(1527,6493974569610130817159),(1529,3837359659931050475552),(1530,3837377666632240193568),(1531,1008898683628757088),(1532,1067478469435760772),(1533,468418347013840964),(1534,468428243826499616),(1535,12027664488512367419431),(1536,57181181976655),(1538,1765480330611507246),(1539,564563529583925776382690467982),(1540,292766964148076561),(1541,1148538315999994054),(1542,436900846606229533),(1544,67102983767830900373586054),(1545,16980385993),(1546,122604070322238),(1547,1139548161054703841),(1548,140754468946149),(1549,6198813159129051332648),(1551,9445777926760882086064),(1552,1067410293070250052),(1554,9076798002144061571255),(1555,140754468438189),(1556,131404995559591),(1557,1153045214095081665),(1559,7785431311700773118084),(1560,609131789255712102807176921222),(1561,74356907868128918799302790),(1562,124808865546388),(1563,1157564203729944616),(1564,53332622811168),(1565,9334921799940239065116),(1566,756691059061342248),(1567,51683154124822),(1568,9076770979996407218326),(1569,9334836216703174738065),(1570,4021795574921199894565),(1571,1008926177124515936),(1572,3837377684775725768740),(1573,97318054715526),(1574,1116979029250982008),(1575,45633759518756),(1576,9445746397715669524640),(1577,1121515068766961797),(1578,1108007568621101266),(1579,1121520017173315792),(1580,140752589668568),(1581,28412966872730374338822148),(1582,17614238568165740544017971682778382365),(1583,7969880749585170858117),(1584,1008923424519667808),(1585,1153045214564901065),(1586,972894630990553221),(1588,125356540371049),(1589,7674566190327542120583),(1591,1139548161054703677),(1594,17114521813),(1595,2064553),(1596,1013429776953229494),(1599,382841706011574301),(1601,262463237855265752723526688774),(1602,139103590686908),(1604,12839352759550854438940),(1605,1153045214564843677),(1606,9445881522746785529909),(1607,9335025395928628043977),(1608,140754602811582),(1609,1139548160517644476),(1610,77380587633871627314798765),(1611,2150165702038314504837535380291612),(1613,9076770979996205965462),(1615,972888030498160785),(1617,8560262140434175819909),(1618,144294679032498808326202026140991415001134),(1619,8412679160296561352741),(1620,9076798002144061571207),(1621,999917878962151559),(1622,139104932921559),(1623,1121518367436087431),(1624,1139531116745236676),(1625,1153045214162165920),(1626,1139528917520589001),(1627,1139529467276443805),(1628,139102651064477),(1629,1130525566757953671),(1631,1135017066924613713),(1633,125908377215157),(1634,9445881507353825304784),(1635,1098997070629601427),(1636,9445804952206936891567),(1637,9445872507300859060397),(1638,864791194482745397),(1640,1139527817807634633),(1641,7932955736241568268438),(1642,1071984268623061157),(1643,8560262142083443769513),(1644,9445872495206566863053),(1645,9076798003793396162695),(1646,65894242622850078675615876),(1647,7563957791726800871560),(1649,3837359664329499680836),(1651,1117020815994978345),(1652,436884902144081949),(1653,9076798003793396162710),(1654,9076622340864584368191),(1657,117111478845588),(1658,14295834757),(1659,17046683712),(1660,972863841108107399),(1661,17181712585),(1662,13423255624),(1663,91816603746374),(1664,549500182938050610),(1665,51683154124873),(1667,15301640256),(1668,67627347935270),(1669,1581108),(1671,549493036447842323),(1674,57181181829167),(1676,534850247008262334054359171206),(1678,140204712960225),(1682,162179508748294),(1684,10773132750418941878293),(1685,468429893160902701),(1687,15089914069593136472110),(1688,572008835561627710),(1689,292763115857453076),(1690,262463237560108839246212947972),(1692,123709488275639),(1694,12645591728132),(1697,15033966688),(1698,2064577),(1699,12953288732),(1700,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59e2ab85450b2d 0x1f40b5c6db11cd 0x5aa03ec8df1872 0x284427807d0aba) (w 0xfc003858b0066 0x330c2f88afe80fb 0x2861ee8cf503f2 0x1f6021868300fa)) (q (w 0xc2488d03192d 0x6bc61c807d000e 0x196a0b5c5990b2e 0x173c2e6822905d2) (w 0x13c443582210722 0x14dc4e68bd70616 0x32c64b88850986 0x6bc0b5884f0096))) (q (q (w 0xc2cb85991872 0x28c03e80070086 0x1dc3dc416b807e 0xb0c0548035018a) (w 0x123c24c87e31886 0x109a01ac1ab1086 0x166c0b4816d88ba 0x6ac07f860f006a)) (q (w 0x155c4738807124a 0x5ac2aa855d0ab6 0x1f400380030146 0xd602186830142) (w 0xce417c83951a61 0x1b6c161886102fa 0x213c2c5803309da 0x2a4341819d0226)))) (q (q (q (w 0x1fa440580ff1886 0xd40d287c50346 0x1ac37b407d807e 0x13c420d802b098a) (w 0x154c1f88ce30f1e 0xb0c2e540a382d2 0x16540b680a28227 0xd400381a30006)) (q (w 0x1b6c0d7807d007e 0x43a03ec58b0066 0x13dc32a84c51696 0x1d6c39183f709e2) (w 0x1c03e8491092a 0x162c01986db035e 0x2d442e5407d9a06 0xb0c08d8a6d054a))) (q (q (w 0x3fc621888504a2 0x1f43fa88210fa2 0x6940d1819d09da 0xcc36d803f006a) (w 0x269c00f407d8b16 0x7f43df8cd100fe 0x40407f8673077e 0x29f465885bf0206)) (q (w 0x14940e885f10566 0x1a0c30a807d07ba 0xd40d281a30086 0xf74679407d807e) (w 0x30d431e85be8147 0x105c03483c1018a 0xfdc05482c30836 0x210c3f180ff1886))))) (q (q (q (q (w 0x1b6c30a804b100e 0x162c019855d0d06 0x6940d1819d0086 0xd403e8591007e) (w 0xd42078108806b 0x12c050884e8097 0x21aa025c0430d06 0x237c473808319fa)) (q (w 0x28203ec5ed000e 0x1fd2041c0430d06 0x1b6c01f808300fa 0x12c2f6858b0066) (w 0x28c084403f806a 0xd4021803f01fe 0x323201fc319006b 0x1eaa021c6ed071e))) (q (q (w 0x1a0c176404b81ce 0x13c2628d2480fb 0x28e449780ad0d76 0x20ba027c035043a) (w 0x1f2435687ed0316 0x13d40394083861e 0x76400b81d71026 0x20e36d8be90106)) (q (w 0xd2050c21d12fd 0x223c09a40a392fa 0x2b6003830f111a 0x16cc12681eb140d) (w 0x2ff459a80ad0f02 0x2232056c0070b56 0xa240568109861e 0x59c1a189fb0736)))) (q (q (q (w 0x13c05180350006 0x2b661c8599007e 0x2d045c881eb16b1 0x1dc42d58bfd0e9a) (w 0x4d6644878f0f22 0x22144c5808d15b5 0x130c27883ef061e 0x1c01a8003026a)) (q (w 0x16642478c390b2e 0x13c01a80ad0212 0x20e3418082815b 0x210c473807d100d) (w 0x6740d181a50106 0x13c0518035015a 0xd410e89b1007e 0xe6c1448ca4807f))) (q (q (w 0x28e581834313f6 0x1e243b58c09086d 0x1c7c39187070e8e 0x43c0678d00815b) (w 0x13c41b68051015a 0x1a7c4e68bd709e6 0x2dbc05181690986 0x2c5b680070142)) (q (w 0x26c461c85970b32 0x13c01a821d0006 0x1f4442400b807e 0x68c18788130fda) (w 0x1460ce80a1007f 0x2e01a804f0016 0x10c2050c0a10069 0xf74292808d0bea)))))) (q (q (q (q (q (w 0x1664247856b0147 0x144027800b006a 0xfa005c035009e 0x180c2de403f833a) (w 0x1d641478c04809f 0x13e02785bd158e 0x1f92028c31510e5 0x2b62d7855d0006)) (q (w 0x28cc02789eb0fd9 0x232412b888d1026 0x155400386a50db6 0x2c2ab855b0aba) (w 0x2c2ae80350c82 0x157432040cf816a 0x33e0058035019e 0x13e1fb8a6b009d))) (q (q (w 0x20c44528a330e09 0x1b6c12b8043009e 0x156c2ae8555000e 0x2c06785910aae) (w 0x1c02741098d4a 0x16442ab855b0aba 0x42402880cf0016 0x10c056404f806a)) (q (w 0x20a021c04f0016 0x10c0d281a3033a 0xd432080cf006a 0x8744d8800b0aba) (w 0x6ac03e4043806a 0x10c59f8884809f 0x97a021c00b0aaa 0x13242a081610826)))) (q (q (q (w 0x95c40986a3016e 0x1b6c5f485fb1192 0x2c2aa80430d4a 0x2c2ae8641006a) (w 0x125c4af400b806a 0x14659f888e8087 0x31a203ec3ef0bad 0x2212041c00b016a)) (q (w 0xd42cc848f0146 0x28c2ae88968147 0x20c00585e118d2 0xd42f0803e8107) (w 0x2e04180a10016 0x2e005830f0069 0x1a0c61a877b0d71 0x170c01ac1dd0cda))) (q (q (w 0x2cac445403f8b7e 0x158c1e240838016 0x22f446d80cd0796 0x2d3c22f871d1212) (w 0x1b1a050c82703ca 0x1a74381836d0c52 0xd041848c930f36 0x103c05d83390676)) (q (w 0x29ec5a7845f0142 0x16ac0f288270e3a 0x28600589090006 0x24bc35d84c51a79) (w 0x29406487f28147 0xda436181991512 0x2a6c32340ad8aaa 0x2b41cc82a90446))))) (q (q (q (q (w 0x1bc03887d70146 0x10f420b8419091e 0x236c1fb83c107ce 0x241c30a8683007e) (w 0x65201fc00b0142 0x2a4152825f0662 0x2b606380c504fa 0x1c405187d70aaa)) (q (w 0x10f420c806900de 0xbc2037c3f7105a 0x13145a580a39262 0x24bc35d86590caa) (w 0xf5415b8bde8193 0x1df43c3876f093a 0x33620d84570eb2 0x1a403880ad0fad))) (q (q (w 0x18fc31e806f019a 0x242445e8003007e 0x46c1fb80a1105a 0x3242b085630aaa) (w 0x7c446d82390672 0xadc3eb406f8016 0x1bc0ce81b30742 0x1be00582390672)) (q (w 0x2ac12f8099188d 0x1f5c06380c50152 0x266416806900e2 0x262056c0cd0831) (w 0x6cc01f863f0c7a 0x158405680710fae 0x22f400180c90ac6 0x236c1fb80a11212)))) (q (q (q (w 0xfe005823903e2 0x123c04c863f1575 0x13a41e084170832 0xd0c3fd824101fe) (w 0x19bc35486a7007e 0x1a0c03786b90cda 0x215405089070c2a 0x7c408d88db07ee)) (q (w 0x2c019823910e2 0xacc01a85be807f 0x185401f83dd0be2 0x1a0c43880a1120e) (w 0xcc11c81f110aa 0x2c5fb830b0016 0x2bfa019cb2b0106 0x2c4b540358202))) (q (q (w 0x93a005cb2b0066 0xdb41cc40339a56 0x1be56988aa807f 0xb42041c00b14de) (w 0x2661e086110bbe 0x7942d585b7169e 0x286005885d0bbe 0x7941a18c4f0ed9)) (q (w 0x3fc55589f0815b 0x1b6c49580ad1006 0x7942ef83f70142 0x238c48b885d10f2) (w 0x2860058683121a 0x16dc5a786e70131 0x22342f285ab03ca 0xc444318847110a))))))) (q (q (q (q (q (q (w 0x20e59580830142 0x20c18b800b1742 0x26619c8ac88107 0x28624c81a10b31) (w 0x2b60d181a50f7d 0x142064c5e30ba1 0x23f449289210b0a 0x2c5c4a2819880a3)) (q (w 0x1bac2d281b70cee 0x48c34b85151306 0x26c07d8182819b 0x1741aa82270f32) (w 0x6ac0918835053a 0x33e0d28a788137 0x42602f84870815 0x19dc28085070a32))) (q (q (w 0x6640aa809b19a6 0x1143ff81ab032a 0x29dc47780cd1212 0x2db4363855506d2) (w 0xc2c1868875114e 0x1a5c30186071242 0x136a04dc88f0246 0x26c028413593de)) (q (w 0x18d466a405191fa 0x5ae12884410956 0x13820b6c56d0b3d 0xc9a01ac4e3006a) (w 0x11c4573416f8aee 0x160c205417d9802 0x17745ae41e78a06 0x2c45041eb878e)))) (q (q (q (w 0x306457241f1913e 0x88660c8bf8843f 0x652111c30d110d 0x1ac440a827f1332) (w 0xc3c2fe42278d4e 0x15040b0825f166e 0x1a9c11386630d02 0x26e2113c11b104a)) (q (w 0x1adc331854102c2 0x112c31a82270d6a 0x1f4a0b0c8250d4e 0x6644b180a900e2) (w 0x106c0b08385061e 0x46c2d1848f07ee 0x87c443825d036e 0x1454294896f11d2))) (q (q (w 0x31642c586a70a42 0x67c56741618d32 0x7640ed8678843f 0x8c60328306844f) (w 0x21ba11cc35b184d 0x1eba120c86d0006 0x582126c00b0006 0x100c27e41618ada)) (q (w 0x9f61e38b5c84e7 0x192214ecd090d8d 0x144413942a7890a 0x2ca411642738ade) (w 0xd1c0f74207840e 0x2ea400181388567 0xb4634988328597 0xb7e23d801f0815))))) (q (q (q (q (w 0x30ac2dc830d18f1 0x72428a85a10ad2 0x19744aa41c98dde 0xbb62b48c5885d3) (w 0xbe62b981bb18a1 0x1ac217ec66715ed 0xc2617e82e9134a 0xc4e25a82cd018d)) (q (w 0xa94097823319a5 0x1a4c2b884468467 0x1f1c044886a862b 0xc9e58684e08633) (w 0x19bc34e8c150a01 0x19dc27243298cce 0xabc3c243458cca 0x22240018886855f))) (q (q (w 0xd2600488a0868f 0xd46001800b11d5 0xd4e2c0857b004d 0x906437800b0481) (w 0x1ef21adc6631291 0x5c010835f8622 0x89a1bec83b003a 0xfaa113c4c70d06)) (q (w 0x93441f4383961a 0xb462b882d08717 0x5c3dd894b1335 0xe2a1c8c01d0042) (w 0xdf400b8021003a 0x48c0f38a768717 0x79e28784c70d2e 0x1ef21d4cc0117f5)))) (q (q (q (w 0x1eec3d7840f03ce 0x79e00e8021002e 0x1ef2018c0311a69 0x7400b80210d2e) (w 0x842018a1c875b 0x114a1e2c01d002e 0xf1427e83f18b06 0x1a0c1d682270d4e)) (q (w 0x79c410883f196a 0x1eec3d7850f098e 0x79e00e8021002e 0x8400e80170f79) (w 0xec2113c80f0616 0x20d440d834301d6 0xf6431085c6875b 0xfe634081db03aa))) (q (q (w 0x100c1e284cd08a5 0xfc21e2c3f90d02 0xf1428184ff099a 0x100c59243c587f2) (w 0x27345228a9487e3 0x20b45258b6f0d96 0x1ed440d88430ae6 0xda400e80170042)) (q (w 0x13fc1c883f98aaa 0x146441f83c50f4e 0x7640eb8b650246 0x7400b87bb0d2e) (w 0x25c60843918042 0x6ac35c846b02ee 0xf0410583ad0fce 0x209c1d584ab0c36)))))) (q (q (q (q (q (w 0x32433786630c52 0xe2442183f90a02 0x1e7422a839107de 0xf143d385ab061e) (w 0xfc43da81e7107e 0x1a5c5b281230a32 0x5c3dd81d903ae 0x114a1c8c01d0042)) (q (w 0x14641f883911452 0x5c3dd81230d2e 0x2aba1c8c01d0042 0x2b021d6c6a50db6) (w 0x20fc1e2c1db03aa 0xecc41884d107d2 0x1e740f383910f5a 0x8400e8017061e))) (q (q (w 0x30c0c6817a87e3 0x37c07587c30fce 0x2bc40ce82a9056e 0x5c010839b0732) (w 0x182061c369003a 0x1ae43f382fd0356 0x11a406183390686 0xf1431083c108c6)) (q (w 0x1104205883f0d02 0x1eb41d9883107e2 0x48c187879d0722 0x75c0ec869716ca) (w 0x5c01087b50f76 0xc7a030c1e7003a 0x3940ff40b38166 0x89c03087bc8187)))) (q (q (q (w 0x5c010837d0716 0x130426d4017803a 0x51c063401d81ca 0x76c0ea89e88043) (w 0x15f42c1832680c3 0x63623d840a828f 0x8d20eac6bf002d 0x2ffc2e841d78c9e)) (q (w 0x4bc03941d98ba6 0x79e0978abc83b7 0x7fe28a811d1395 0x141a113c5850a0d) (w 0x13b41de83bb1296 0xdf628484e0864f 0xa042e382771525 0xa0629084e284ef))) (q (q (w 0x32a21c5c56f1951 0x1b7462c43918ad2 0xfc608084e6878b 0xbc417980ed03dd) (w 0x1eea0f7c33b05ae 0x27421fcc08100ee 0x2fd2206cc7f01d6 0x31aa208c5ab1a2a)) (q (w 0x177c5fe407b80f6 0xd0c06744158b56 0x3040c380c6884b 0x9c413483a08183) (w 0x9a60d5860e830f 0x109e0bd8a710305 0x3a626e83c101d1 0x315a21bc56919d5))))) (q (q (q (q (w 0x15f4586443b8946 0xfc61ef83f0888b 0x27ca140c0ff0501 0x140a223c5170bee) (w 0x69418c4453822e 0x2024201801888b7 0x4dc23d84fe88c3 0x4de2b785b90b3a)) (q (w 0x97a238c0fb0291 0x270c183447d8546 0x174c2e8820507de 0x15f423085028903) (w 0x12162638cb51672 0x12120a9c6e702a5 0x12c45f54485825e 0x9a24ec0970937))) (q (q (w 0x128e1768aa51966 0x11f2252c24110f5 0xcbc326864b04fe 0x11f62558c1e84ff) (w 0xb0616086050d15 0x13566058cdb0815 0x141a273c1a316ed 0x21b2274c12f0d2e)) (q (w 0x1454290886f0012 0x13de34b8c2489e7 0x47467545178a32 0x13f2291c68f0a36) (w 0x14a6347850d098e 0x21c2295c55517c1 0xf342ca886d178a 0x21e4120845d08ae)))) (q (q (q (w 0x11761e0887b13c2 0x90427981b70945 0x128e43d89e110f2 0x14de37686051055) (w 0x14f635c86370d69 0x15364f084b310f1 0x154e2be8583004d 0x255c16382e10465)) (q (w 0x21e41208863101e 0x34643f5423393c2 0xe7c3e383190346 0x218c66983690c16) (w 0x101443885d5040a 0x203c281826d07de 0x90428c854d081e 0x211408e89e110f2))) (q (q (w 0xb1e4f088790482 0x902160c6ed0581 0x73e4f08879039e 0x19d433985a9058d) (w 0x8cc55d86690cda 0xaa42f886150d02 0x8ce40782c110ca 0x18543408aeb0d71)) (q (w 0x2e5c009820e858f 0x203c35c866d0d52 0xda42f886150d02 0x2bd42e0401390c6) (w 0x145a107c66d172e 0x83c16345618ce6 0x218c0978013108a 0xe841cf833906d2)))))))) (q (q (q (q (q (q (q (w 0x17c430a86810482 0x4e4f088790a9a 0x4ac5248afb08c1 0x68c3e387eb096a) (w 0x21e4120880f034a 0x2b7443885f113c2 0x2e0c652420f8466 0x27542e882850caa)) (q (w 0x123c1f786470c4a 0x293c2cd855f0a56 0x21d4433854b1162 0x21f42a68b05081e) (w 0x278443c82410a32 0x4740d58b80858f 0x123c2aa864713aa 0x21e4120859b0b2e))) (q (q (w 0xf64541456393c2 0x9a423088190956 0x17c4407855515f6 0x21e412084050a32) (w 0x75c600456b93c2 0x2dbc2cc8b2d194a 0x219c2b185490ad6 0x21f4582840f10ea)) (q (w 0x153405a82c70fd6 0x2b74438820f0026 0x17c40e7886d0466 0x124c18c41d78c2a) (w 0x2cb42478ca5085e 0x14ac5b78c390b32 0x21d4433851903ae 0x2c14009840f0482)))) (q (q (q (w 0x83c2f880b510fa 0x21b41198add10e2 0x4e4f08879039e 0x11f45bc82bd004d) (w 0x4c43286ed0a6e 0x203c30a85f10466 0x4b45bf40138d02 0x73e2df85c1024e)) (q (w 0x30ba0ebc11d193d 0x37c37c420f810a 0x154c27f42338292 0x27423542bd823a) (w 0x34ac1d0409d87b6 0x150c5b78bb5194a 0x16142cb859910fa 0x17541478c110aaa))) (q (q (w 0x21c40d2895917fa 0x103c43a886714a6 0x16ac20183ef0a9a 0x11543e3801310e6) (w 0x9144328cb510da 0x27440c8155024e 0x2bec23084ab0c36 0x21e41208405101e)) (q (w 0x1a4c59d428f93c2 0xa3e0d5828e858f 0x21d443380431799 0xb6c6314043833e) (w 0x278443c824110e2 0xe6c0218932833f 0x15540cf81a110ea 0x273a021c6290d86))))) (q (q (q (q (w 0x32d4270846101aa 0x203c436899f098e 0x278443c8241080a 0x1fac021845081ab) (w 0x10c163887c8087 0x278443c82410c4a 0x21cc2a689590aaa 0x259a021c3ef0026)) (q (w 0x293c436850b01aa 0x21e4120819f0342 0x27d443640d593c2 0x154c2b98cb510e2) (w 0xa3c3f5804301aa 0x1f1c4f088790482 0x3560978cea8087 0x354230419f8d2e))) (q (q (w 0x90434b880f0c36 0x2d9206ac9e110f2 0xb3412f837f05c2 0xa3e34b880f0586) (w 0x904431851901a9 0x90206ac9e110f2 0x67e4f08879033e 0x67c230809308d5)) (q (w 0x108420f81291032 0x218c14780d50c8e 0x10c25a8405101e 0x18942d585d5040a) (w 0xfbc009887312b2 0x278443c82410a9a 0x17ec577823e8127 0x2b1206ac08b059e)))) (q (q (q (w 0xf042d580d5040a 0x15342fd808b0862 0x12d41f7801310e6 0x90404984f90086) (w 0x21c2045c9e110f2 0xa3c43140d58ae6 0x90420282c30432 0x22c02189e110f2)) (q (w 0x15344ef864a833f 0x12d41f7801310e6 0x2a5211fc19f0086 0x11840f0845d0a62) (w 0x184430d878116ba 0x3245b786250c8e 0x1bb436d886510fa 0x203c433819f047e))) (q (q (w 0x9042d583ef0a9a 0x4c43989e110f2 0x24c2aa8043096a 0x24a0f0c08b108a) (w 0x278443c82410aa6 0x1fac0d98232847f 0x30436f83b5012e 0x8fc22a8cb510da)) (q (w 0x3242ea86270416 0x153443a86db10fa 0x4c43985ab07de 0x13e427d8043096a) (w 0x278443c82410126 0x784211808b108a 0x186c2a9408b833e 0x256431286490183)))))) (q (q (q (q (q (w 0x21e412083ef0a9a 0x12d4009887313c2 0x22c0cf80930086 0x21e4120809301aa) (w 0xb6c67d404393c2 0x2d344dc408b90e2 0x26ec0138b750d6e 0xe6a049c80f06aa)) (q (w 0x219430e81a30ebe 0x24c3f5876101c6 0x2d1416383690546 0x904349808b101e) (w 0x1b6c35289e110f2 0x90443e858510fa 0x2eda06ac9e110f2 0x1faa071cb05082a))) (q (q (w 0x116c0d18a8b06aa 0x33c3e380e3033a 0x203c43a88670672 0x12ac22a8873081e) (w 0x4c1208cb510da 0x15544f08879108a 0x31a0cfc9bb0116 0xb0c0f0c19d08b6)) (q (w 0x33c3e380e3012e 0x1fac04989bb0672 0x103c43a8867181a 0x21b4255845510e6) (w 0x4c0458241196a 0x67c4f08879108a 0x1464295419f81aa 0x21e41208043033e)))) (q (q (q (w 0x1464281419f93c2 0x1a5c1aa86b90cc6 0x1f1c01980ce8467 0x218c09782330586) (w 0x1b141b6869d0c9e 0x21cc40788750d96 0x2dbc422861b0086 0x32d44368c0d0fd6)) (q (w 0x22c009854d0482 0x1d32119c9e110f2 0xdb4315875d139a 0x8fe695824f069a) (w 0x10c067812b0f8d 0x211404582410956 0x8fa095c9e110f2 0x18fc119812b0b56))) (q (q (w 0x1154439887510ce 0x4c2a68c0d16de 0x22c1208cb510da 0x782095c9e110f2) (w 0x219c3e380e3012e 0xca071c45510ea 0x38c067860b06da 0x30343f5812b0b56)) (q (w 0x21cc207887516de 0x90465a886d0956 0x2114009854d0116 0xca071c9e110f2) (w 0x182c1b5836d0b56 0x1ec215817e8067 0xcc3e38097035a 0xce3f588750672))))) (q (q (q (q (w 0x2fac40c835513a5 0x1f1c04b81ad00f6 0x1fac04e8033019e 0x186c2558873101e) (w 0x4e009854d0116 0x4c0d188b112e9 0x21140cf80e30abe 0x22c22a887510ce)) (q (w 0x2e3c26e401381aa 0x17ec28c8cd68067 0x21e412084ab0026 0xaf2009c04313c2) (w 0x21e402182410a32 0x4e009808b93c2 0x90427f80c10611 0x47402189e110f2))) (q (q (w 0x4c43286ed0482 0x90428c89e110f2 0x22a009c9e110f2 0xb1a009c0130882) (w 0x2932021c62f0b02 0xdb43a8408b8786 0x1b143f886a110ca 0x152c23b87eb0d96)) (q (w 0x12443d28595082e 0x219c59886130abe 0x1844009886b10ea 0xfbc27488628183) (w 0x12ec2ca84170aaa 0x30430685491022 0x90462485b304de 0x4c43585e71602)))) (q (q (q (w 0x105a060c9e110f2 0x157c24886c508ee 0x28d42d580c081ab 0x31aa060c01310e6) (w 0x6843e380e380ee 0x9bc5988b03033a 0x16ac5ae83a90b6e 0x206422a846308d2)) (q (w 0x3d44c883c107d6 0x143c27284e1154e 0x304436899f098e 0x4c43585e710ce) (w 0x278443c824110e6 0x21c416d84a28257 0x4c43585e70256 0x4ae4f0887910e6))) (q (q (w 0x90427985710789 0x1ac20cfc9e110f2 0x1a94120861b06b6 0x21e4095887d0db6) (w 0xd4c26a41e193c2 0x1a4c00981e1004e 0x21f44f088790482 0x2cc450b41e18256)) (q (w 0x68c2cd84950922 0x187435b801b10ca 0x273c19a825f04c2 0x1a4c2f388670a62) (w 0x2054331801310d6 0xb1c318880f168a 0x21e436d86a50482 0x2cca119c54b13c2))))))) (q (q (q (q (q (q (w 0x124450b839d1602 0x6c43281a30b36 0x9c30d86b70672 0x24c3f5854b0466) (w 0xb1c5a2863106d2 0x1a4c2f3880f10ce 0x4c43586db0482 0x1614013c9e110f2)) (q (w 0x784287886d146a 0x21f40cf88710482 0x4c43585e70256 0x24e4f0887910e6) (w 0x1652095c1ad03cd 0x21ea0cfc55f0922 0x78643580138026 0x154c3418a910125))) (q (q (w 0x326c43d850f098e 0x143c08e84c70d2e 0xeea0f3c86314ee 0x14a465781cd01a6) (w 0x5760ae8afc81a7 0x64a119c26b0b75 0x29403c82111356 0xe7a0c9c1ad025a)) (q (w 0xe7a108cab1165a 0x12c4635423f84ca 0xb241a78a3a8483 0x1b6c5f4424f857e) (w 0x205415189fe84cb 0x72a135c6a50da2 0x131c2868c5301a6 0x7160e2859e81a7)))) (q (q (q (w 0x72e34186db04d5 0xa8e01e846907d1 0x1eba0bec46f02f9 0x1a6a15ec11f022a) (w 0x1ea13ac32f04ea 0xdc4493407b895a 0x2d9215fc1ad0592 0x13fc33b83ef19fe)) (q (w 0xf42161c12f0a02 0x1554193402b8056 0x21e4004886e858f 0xc48042c990da) (w 0x6dc0b642db91e6 0x22c44f589a082db 0x18542f8814e85c3 0xc262be8522829f))) (q (q (w 0xd620aec2e502b9 0x1a1c0fc42e5837a 0xc6628e898683f3 0x114a193c4cd0721) (w 0x19ec0a9432f899e 0xcd63768b6a82a7 0x2af213fc27504fd 0x15cc066434d835a)) (q (w 0x70e0e1824e819b 0xaba01ac6870069 0x326c55142498492 0xabe0208c5e849f) (w 0x1202124c2491949 0x1784472434f8d2e 0xd662f0888486a7 0x37c08681b70e91))))) (q (q (q (q (w 0xfbc1e089c714b6 0x322a008c8010022 0x1544568410d8ada 0x178c008885e86b7) (w 0xd6a008c0030012 0x441a9435b8d2a 0x1ef2008c0090006 0xd4e1dd83bd165e)) (q (w 0x23b21b8c827120d 0xe4647d837f8006 0xe7604f861f08d5 0x1bb430a8ad5155d) (w 0x25c03d43c58d02 0x3e607c8cc680f7 0x10ea1edc5730b41 0x12a420543eb8ade))) (q (q (w 0x11042ce8cbb09fa 0x214220ac66f0cce 0x175a20fc85f0016 0x1ca210c28d0526) (w 0x19dc27f84391852 0x46c28b85190cde 0x6ac5cd40738b0a 0x156c0b444238afe)) (q (w 0x15b42d0442b8aae 0x36257800c8863 0x11c221cc3111129 0x14640eb443b810a) (w 0xc4e04a831283af 0x2463b85e310bd 0x15fc36844519252 0x10e422844538d56)))) (q (q (q (w 0x166c411842a88a3 0x1dc3db442b8b32 0x1304196445b8102 0x117626f84db097e) (w 0x157c25e80db05c1 0x251a170cc0d0346 0x45e28a8117099e 0xbe2231cb310b65)) (q (w 0xf9427142f98de6 0x65e166819687cb 0x3462237c5730b39 0x5e2238c4050112) (w 0x11c427f41798672 0x1184651881888ef 0x33ac267820f080a 0x11f6407850109fe))) (q (q (w 0x120609580cf0f8d 0x298a251c55b17a1 0x68c58144ad812a 0x79c25242e185c2) (w 0x10c1e3802683cf 0x9e43e887b175e 0x9a23bc51908ed 0x3162013c87d0b0a)) (q (w 0x12962c286e30a2a 0x146403985fb08f9 0x1294438802710d6 0x1a5c08d887d0b0a) (w 0x6645a487c6804f 0x63440c848712d2 0x24a039c1ab0816 0xc1c1c2887b001e)))))) (q (q (q (q (q (w 0x1fac0398065080e 0x21d4407884505c2 0x13fc013869710ce 0x19dc33781290236) (w 0xb24009886b09ee 0x4e18789e109a2 0x1202032c0c110f5 0x3c35c82510672)) (q (w 0x16bc407887b12a2 0x9c337866300ca 0x1dc02f80bc80cb 0x2541668b9d0816) (w 0x1ce0d5811b069a 0xfbc03989e50f8d 0xb843f580650a0e 0x1464435830f108a))) (q (q (w 0x21d440788710026 0x9c34b811b10ce 0x4e4f084d10592 0x6dc2d086eb10f5) (w 0x134416480130a2a 0x3ec5dc401393c2 0xcbc2388c32804f 0x203c0138819099e)) (q (w 0x12640f040658356 0xa3a039c1a50b32 0x19401082cf1896 0x1f1c258809701c6) (w 0x30343f581ab00e6 0x15542b9855310e2 0x134416486970026 0x21e4259811b13c2)))) (q (q (q (w 0x199435c401393c2 0x4c0f3886c8043 0x175a009c9e110f2 0xb2032c2870516) (w 0x4c191402d8dda 0x1dbc1e9401390c6 0x24e186888880e7 0x7a060c3570025)) (q (w 0x1672094c3270716 0x21c18f418d8dd6 0x2c1bf41e18292 0x9460ab819683cf) (w 0x23d2147c30b0025 0x209a164c90308a2 0xc22842e18782 0xde430c847e860f))) (q (q (w 0x2832185c3a506e6 0x142c242431f8ada 0x65424581908647 0xcbe16c8d0e864f) (w 0xd5e3fc80110fed 0xdba1bcc51d1329 0x1184283437f8ed2 0xe9661c81688717)) (q (w 0xc8a1a8c35111f1 0x79c47d43238d2e 0x2eec22f802a83cf 0x1d1c1bf402b8f02) (w 0x12f43b58b5286ff 0x114628982ec87a7 0xc3fc44718dd2 0xcec0cd447d8fee))))) (q (q (q (q (w 0xdb4150447f85ae 0x1de41e942a18736 0x9c03b83bc8903 0x155c61f44858292) (w 0x131c28684e0894b 0xf9400c44b38cfe 0x13362578b1287cb 0x248a279c11d1649)) (q (w 0x132427244f983ca 0x38e0d980e289f7 0x214218bc3170cf9 0x5a2291c84f078e) (w 0x9aa0b4c5990a66 0x27344d045298db2 0xcf619e89a08a57 0x228229bc01919b9))) (q (q (w 0x14da2a6c89f0006 0x15f46234537803e 0x133c09385008aa3 0x155e61c8a948aa7) (w 0x1d22adc7970025 0x314c3ce45638af6 0x152c61d86b68ad7 0x160618688468adb)) (q (w 0x15922d1c5870e41 0x197c4db45658b0e 0x100c28c84f28b0f 0x13ce20184f28b4b) (w 0x24ca2dacafb00e9 0x196674839f00ca 0x10c0e582650ac5 0x1922b1c6931016)))) (q (q (q (w 0x27ac3bc85670d86 0x14941ee803480cb 0x131c4d7885e806b 0x1d22e0cad90a1e) (w 0x6322e1caa51966 0x3324367418d895e 0x16142ff45c98c62 0x173e18388528b97)) (q (w 0x2c9207ec0fd0025 0x202c514807508c2 0x112c2bd84d488c3 0x13562c180748897) (w 0xa242bc893705e5 0x2b522eac39b0742 0xe2422945d78cbe 0x248400588ee88a7))) (q (q (w 0x8e637682388bbb 0x26ec04b8beb06a9 0x1bac0fa810d0272 0x4360dc8825096e) (w 0x4a081c1030025 0x414009413985fe 0xbee17d8012820b 0x4a17fc6850025)) (q (w 0xb9c1b245f78d12 0x7ee0fd801286cb 0x80a0fec2e703f9 0xd84009420385ce) (w 0x3de07b801286c3 0x4a2fec6fb0025 0x330c00945ff970e 0x181e38580128c07))))))))) (q (q (q (q (q (q (q (q (w 0x42a0e9c1d30025 0xb9c4c6410b85ce 0x4e3bf80128c1b 0x2f2a2bac2e70ae9) (w 0xb9c059460f85ce 0x109e17384268167 0x6fa315c2e71559 0xb9c0f041bf85ce)) (q (w 0x86e173821a83c3 0x112a01ac2e70069 0x1bf417b42e78a2a 0x36c558444b81da) (w 0x18be0d1877919d2 0x3102319c01706a5 0xeea31bc40517c6 0x18e667a80f503aa))) (q (q (w 0x33d407a81d50885 0x131c18c865d0c6e 0xde428884a907ae 0x253455c801e8633) (w 0x2a321ebc4050a22 0x18e41dc8c410266 0xc6426385110252 0x4ce0ea80f519ea)) (q (w 0x13841dc812107ad 0x3d40ea81330cba 0xc64263851119ea 0xee60ea83b88267) (w 0x197409484e307be 0xc64263813309ca 0x3642a041298a22 0x4a4011856919d6)))) (q (q (q (w 0x139432e865f04e6 0x131c28883190266 0x4a60d88bc081b3 0x23b2099c92f11ad) (w 0x15ec36642739776 0x7c218cc6930d56 0x13b40058347061a 0x34e444a43d7978e)) (q (w 0xf7e47a890f1206 0xc3444f8d3903e1 0x16e441e83828953 0x6ec30286ef05da) (w 0x14245e280d9156e 0x221c444881310fe 0x1a0c19a41bb8952 0x6ec45188eb105a))) (q (q (w 0x24a0ddc3d707be 0x2f1c1838d430392 0x3342a643838376 0x13445e388a310fe) (w 0xa141b681bb0706 0x47428340cd86d2 0x185c2f885be8377 0x4840a4438387b2)) (q (w 0x110a1ebc07f0a32 0x240a254c0fb01e6 0x2402288c3390d6e 0x9d432245418622) (w 0x1504444427594b2 0x16e604988a08a83 0x18410785251185 0x17c401a460583a2))))) (q (q (q (q (w 0x15162a28c5c806b 0x10b4232847b0a6d 0xf7434385f512f6 0x83c26486730a4a) (w 0xd430281d100c2 0x14da01ac1f90c06 0x8c2030c4cb0992 0x1894532406380c6)) (q (w 0x7e6183841e83a3 0x14fc3798a8f0205 0x34e42b985c10b42 0x40e2848699036e) (w 0x40e08181f910a5 0x1352118c04d0e11 0x32e442f43dd8afa 0x218220fc1f910a6))) (q (q (w 0x74c429442d8ac6 0x23542ea44c983f2 0xd0c0d18b0313b6 0x212c42c84c9163a) (w 0x143c42f8683098e 0x68c4f581f910a6 0x2154427841f0fd2 0x7e4429842d0206)) (q (w 0xdcc0c8410390be 0x484281805f036a 0x199c11082e88243 0x2b6407a81630242) (w 0x13942708aa704b2 0x131c4058239066a 0x30dc3e7841f0d06 0x214c08188490a1e)))) (q (q (q (w 0x2b62081c85f03f2 0x323c4b383dd03ee 0x131c42f81030a16 0x54a081c1f910a6) (w 0x486081885d0d1e 0x140c09681270ad5 0x2174347850d098e 0xda403141278206)) (q (w 0x1ac434e86c9108e 0x138423386e713ae 0x160c1ee88610816 0x131c33f85550b0a) (w 0x2174093868f0a1a 0x131c62a81210206 0x40c42e868f0a1a 0x1a34294412190be))) (q (q (w 0x40c18b885c824f 0x54c3488846825b 0x484429812d0106 0x40e42f810310ba) (w 0x2952029c0530419 0xc5c42f41218676 0x23845828556825b 0x58e19c83410726)) (q (w 0x1f141fd80491515 0x176426b80c310b6 0x1df41248261056a 0x11cc54a86470baa) (w 0x212c40588590c4a 0xaa4247810310a2 0xbc4131873a8093 0xe8402486c50ca6)))))) (q (q (q (q (q (w 0x2c142cb85991872 0x30343f48b6f10b2 0xf72024c10310a2 0xd8c1aa834d093a) (w 0xc1c429885f1016 0x8f20fcc10310a2 0x83662182190286 0x2a410a8c1b131d)) (q (w 0xb943378b97041a 0x6943e281f90d72 0xa3c0b1844b0092 0xda41b688470d2e) (w 0x2dbc08e885f1016 0x214c60688f10fd2 0x212c0818851060e 0x1f140fc88468093))) (q (q (w 0xce41cd81a502c7 0x124364869d0d72 0x47460687e911e2 0x2144183885310be) (w 0x19bc4c140498206 0x21543758c1705d2 0x214c34086150092 0x40c428830710be)) (q (w 0x217a024c3370b5e 0x124106c861016a 0x146408e84608093 0x24408281828443) (w 0x8e628a84f6820b 0xcd2154ca0f066d 0xa14405885f0d02 0x1ae41438216850b)))) (q (q (q (w 0x1a7468486810c2a 0x21241b686c710be 0xd8210bc629050a 0x33a413187e905e2) (w 0x22c19c89a10732 0x194c34e86510d72 0x214442588590d8e 0x152c0b9408b8206)) (q (w 0x4ac0ca87e90296 0x99c15a87c50366 0xe545d589a104c2 0x2144425880b10b2) (w 0x52e09783690206 0x68c3e281f90fd1 0x52c1d0819d034a 0x1f20a5c12f0672))) (q (q (w 0x19bc5cb84e9040a 0x211c097814b0d72 0x1784154808b06d2 0x5140cc407d90ba) (w 0xf0c24a84168117 0xa941308a95028b 0xca41f781090116 0x1784207812f09d2)) (q (w 0x194478408b8cde 0x1964258859033a 0x52e0d282b5073d 0x2a2a0b9c23f0735) (w 0xe3414b8cdf05be 0x106c3f480690332 0x1f140b985910346 0x5144d080650296))))) (q (q (q (q (w 0x47428383ef0212 0x13b42aa884b10b2 0x21442f0840f0d7a 0xe3c2af85590206) (w 0x212c405808b0d86 0x1b0c2ac810310a2 0x155442e866f0cce 0x90c0f789b080cb)) (q (w 0x5145e6873d00ca 0x1aa408e850707de 0x2164333866f0d4e 0x21742f085551096) (w 0x58a032c10310a2 0x6740d287e9023a 0x1ae419c839b19d2 0x155403e86c300ca))) (q (q (w 0x4d2032c55f0ab2 0xce4060807d81d6 0x1fc44ce856d0fd2 0x16bc0328849186e) (w 0x85c08188510092 0x1a04096885d0bc2 0x196407440658c2a 0xb7a045c0eb18fe)) (q (w 0x19bc27e859d082a 0x9b417486a70a2a 0x185403288550dd6 0x217c20780490aaa) (w 0x19b41c1822080cb 0x213c30a86b90cce 0x30642f868100ca 0x3a659482871a11)))) (q (q (q (w 0x318a060c3390181 0x1464161412d8dd6 0xda436188470d2e 0x21242aa85910736) (w 0x11da0a5c84f0b02 0x68c3e287e9023a 0x1f120b1c80b034a 0x202c13082b50256)) (q (w 0xdb41b5875082e7 0x152c42387e902e6 0x166c1d0839b103e 0x21540a5855f02c6) (w 0x3042c08849025a 0x1242aa884b10b2 0x40c4288065109e 0x4b442f40c190be))) (q (q (w 0xe7c0e886c6825b 0x1a9c1c1838a8297 0x5ce340866d0cde 0xe8412484550441) (w 0x4bc0b986b90672 0x202c423836b0d2e 0x58c42f86150d02 0x4b442a85590abe)) (q (w 0x160442480490aaa 0x21644258065109e 0xe6c04c814a833b 0x1a042ec848f033a) (w 0x21540b1885f0c2a 0x21240248555025a 0x304032884f0b02 0x19b40e781728133))))))) (q (q (q (q (q (q (w 0x52e30a86810cce 0xd842ba8561108d 0x1fa40a586b906c6 0x185404c859b0a96) (w 0x21540b1885f0d02 0x17642c08849025a 0x40c428880b0182 0x19442780490aaa)) (q (w 0x40c42885cf041a 0x3ac1a181348093 0x266061845c80cb 0x1e72060cab119d1) (w 0x10ec07e80f707ae 0x4b608e81ab0a32 0x21420a5c44710bd 0x21020b1c103060e))) (q (q (w 0x524214833901be 0x198c267820f0d72 0x10144df851905fa 0x1e720b9c11d0a32) (w 0x1a5c0b98c3d0c12 0x1d4255861b151e 0x13cc21d885f15f6 0x202c2c0812d023a)) (q (w 0x1d608188510a32 0x186c4dd85c906a9 0x52c03a412d8956 0x52e31681d880eb) (w 0x1d60b288f100e9 0x1a4c40583630b95 0x26ec2da41738db6 0x217c36d804302e6)))) (q (q (q (w 0x107402686f682e7 0x7b440881450e72 0xbe01784c11662 0x67c4918a0904e2) (w 0x16ea026cb01142e 0x207c598873f1a52 0x308435c419d8a92 0x8ca0e7c69d0c9e)) (q (w 0x1e6c01941d184e2 0x73c06a874d033a 0x74419c8b010a92 0x13426f403385fe) (w 0x193c06a40338066 0x1362dd85b71662 0x194432a80d508c5 0x152402682ef09ba))) (q (q (w 0x2c040e88033044a 0x1524598827c8067 0x184c061879e809b 0x193c20b85b307ea) (w 0x152402680d50922 0x15542748846833b 0x20440a2859507de 0x67c5048b310976)) (q (w 0x220c0f4819d142e 0x215c580884b15e2 0x76608188510092 0x67c26f802f1411) (w 0x352017cb01142e 0x2c04017804d039e 0x9f45dd826f05fe 0x2f7401981d906c2))))) (q (q (q (q (w 0x215c291884b10b2 0x40c428884f0092 0x1d40b9886110be 0x21741888846805f) (w 0xbb42e1402f805e 0x1bac0e085150067 0x173c017885510be 0xca017c10310a2)) (q (w 0x58c4298515036e 0x126022878c8067 0xcc42a802f0fd2 0x153c19b810310a2) (w 0xcc02488548067 0x1fa419b810310a2 0x17b453f402f805e 0x1262b488c68067))) (q (q (w 0x4c410a838519a5 0x105c0148230809b 0x29744434029883a 0x23dc001890480eb) (w 0x221c008888881ab 0xc3ea41039116 0x2a415d40038fa6 0x1c6c14a852c8263)) (q (w 0x24e432485f3032e 0x18940fa8ba9095e 0x1aa436486c506d2 0xba44eb869d0d4e) (w 0x241430a88291832 0x222404986eb1a3a 0x2ea425788770aaa 0x1bac60c86a703ea)))) (q (q (q (w 0xa3c4444163836e 0x58e0b18c8482e7 0x1444441830f194d 0xc3c01741cf91f6) (w 0x73c308886903b3 0x22242f386eb02e6 0x236459588e9078e 0x304c2a0816311f6)) (q (w 0x119c2328428839f 0x7b6255842883d3 0x1fd20f7caed04bd 0x165a0fcc8d70a96) (w 0xba106cbab0ace 0xc74017420f8bf2 0x223401a8884842b 0x8861a8890e842f))) (q (q (w 0xba112c23b005d 0x160c2a842319446 0xdac15887508467 0x12f4697839b0742) (w 0x8fe30e8c948477 0x9446882810579 0xd5a08fc115023e 0x642136c7f90016)) (q (w 0x814669426f814a 0x9f637589ba84e3 0xa16444800b068d 0x66405e809506e5) (w 0x1ef403b80a5057e 0x6f4409835d05ca 0x474547828784d2 0x6640ba8aec852b)))))) (q (q (q (q (q (w 0x17c2428077132e 0x140401383bb142a 0x146c093868f09fe 0x9a408e81bd0cf6) (w 0xa6c2038d4880bf 0x25c03b8b3d016e 0x60c3de82590152 0xd8407e81051886)) (q (w 0x9a4143805f052a 0x47457d81bd1026 0x4162eb86b880bf 0x1dc04b81bd0481) (w 0x96657d8583016e 0x146c1b08131151d 0x6f401382e50102 0x5543de4287823a))) (q (q (w 0x12a4621817b050e 0x25c0de881304b2 0x5ee57d8583016e 0x604254813f17dd) (w 0x25c0bd835d0386 0x6f44098583016e 0x5d40f7417b95f6 0x265c0cc807902ae)) (q (w 0x3fc1a3817b00be 0x1dc08c81bd1026 0x25c16f4079814a 0x17c0c9813115f2) (w 0x6f457d817b12e6 0x1e462180a500ee 0x149c44941199026 0x26b408c8347050a)))) (q (q (q (w 0x20a03cc07700f2 0x12143de83e70316 0x149c65b80f909c6 0x1a0c02780ff1126) (w 0x204c4448347050a 0x310a041c079037a 0x21c07d80910262 0x5ec134805f0f7a)) (q (w 0x6f440980790106 0x1e612880c680bf 0xa0c4ee86810405 0x2f4053825f0c3a) (w 0x7a041c15b032e 0xb9403b80830482 0x5c0c180fd02fe 0x18f410d4083871e))) (q (q (w 0x1eb451187a7133a 0x3fc07e80df096a 0xb941df832b005e 0x50431940a781e6) (w 0x1e40c180f305ca 0x12a422782cb014e 0x3cc0bf82e50106 0x60c1c7801701fe)) (q (w 0x1e62f98b88802f 0x226c58081d10339 0x1eb411883c71246 0x1eec0f283530a32) (w 0x20e01785e9075e 0x1eec28c82250f59 0x1eec1a987a7049a 0x143c1a940a7849a))))) (q (q (q (q (w 0x1eec05387af017b 0x1a0446240a7849a 0x4c63718cc48233 0x2f20a0c69719d9) (w 0xd7c46340bd83aa 0x112405e87bb0016 0x1edc0ea8443089e 0xb2c28c8352817b)) (q (w 0x1124221844f017a 0xba0adc7b703aa 0x56c579417b8bf6 0x7542248443089e) (w 0xbc03c87a682b7 0xee41df85ed0bce 0xb41638b8a82ff 0x8fc0da86670d3a))) (q (q (w 0x113c05e82cb0dda 0x75422484430f6e 0x5c3e1402d84aa 0x11438680251152) (w 0xeb43dc802d0f6a 0x77431581bf03fa 0x1a0430a85c7005e 0x1ebc1dc83bf00f2)) (q (w 0x1edc0ad817f017a 0x1ee200bc1d50892 0x1edc05386db0106 0x75405e87af060e) (w 0x1ef200bc0170f4e 0x89a00bc017061e 0xd4a012c693023a 0xb2c00b87f30a2a)))) (q (q (q (w 0x110c3db844f017a 0xd4a00bc1d50892 0xb2c00b88c70a36 0x110c3db844f017a) (w 0x177200bc1d50892 0x160c655402d860e 0x20e34a845280f3 0x9a053c5730465)) (q (w 0x6b403d4027837a 0x2f609282e280f7 0x5ba083c10707c9 0x14941f841258372) (w 0x49e33d812682b7 0x3a20b7c69305cd 0x6f424240e98516 0x60636d827482ff))) (q (q (w 0xba0c5c2c5005d 0xb3c01741938be6 0x21e043802e833b 0x862017c08d005d) (w 0x8740fe408d843a 0x6fe10e82d28373 0x2a3a047c21d011d 0x5c14741c3843a)) (q (w 0x5c14787bc83a3 0x16fc13d81b8802f 0xd444f41ef8b8a 0xc120fec8a5113a) (w 0x1964226420380d6 0x286a10cc2f10176 0x80e2f58a2b0406 0x86e0a481c3005d)))))))) (q (q (q (q (q (q (w 0x876017817b085d 0x2e92024c56f0091 0x6400b42258db6 0xfaa00cc023003e) (w 0x1cc3a540238a26 0xdf2039cd33156a 0x9e40dc4227898e 0xee01d81b88463)) (q (w 0x8ce2e3846b04f2 0x8fe44486bb1109 0x26d2120c00b11ad 0x133c05e425182f6) (w 0x9561328c46817b 0x66212ccc311881 0x6e2134c4ff0212 0x3ac55a416b82d6))) (q (q (w 0xf642f889ec84eb 0x966263825884f3 0x30cc13dc05b1881 0x9ea141c68f098e) (w 0x13b4110405780ae 0x952110c4ef121a 0xa9a12ac26b0af6 0x1a4c00d426b88f6)) (q (w 0xd44416855a8037 0xbfc50c427b921e 0x120c0188ab4850f 0x22f448383710336) (w 0x98405a83431212 0x1894445835b070e 0x20b42bd83191616 0x22c483403186a2)))) (q (q (q (w 0x23ac0758a9703ca 0x10c0188c4704ca 0x894445428b86a2 0xc4623828b0ff6) (w 0x10c451882d04f6 0x2c2a018c90f06a2 0x894623857b070e 0x222c3fd8043105a)) (q (w 0x95213dc90f06a2 0x1a4c021882d0d06 0x1adc13f8b0884ab 0x13640bd861b0956) (w 0x222c20683c711b6 0x23ac416890704f6 0x243c1a8803104aa 0x18c41aa427b9146))) (q (q (w 0x22c0c981810ff6 0x20b413d8615075a 0x23ac01886931146 0x22e487835104aa) (w 0x794075854b0e01 0x2eec1d48c448303 0x4d20f5c5ab03d6 0x3ac48d86150ebe)) (q (w 0x192212ac1810a96 0x6fe31a8ccb037e 0x32111c223113d 0x14540b781310496) (w 0x4c412584cc801b 0x5a098c51502de 0x1922125c70f0f82 0x6213dc4af0c3e))))) (q (q (q (q (w 0x1fba13fc4310aee 0xa2e2a586b906aa 0x23e214ac349113d 0x2444442218442) (w 0x135c0144297910e 0x2c040f5402981ca 0x2eac05a888d146e 0x1c4c00381d9110a)) (q (w 0x17e02f87c881cb 0x6945aa829b8fda 0xa12153c6db0346 0x39438982a703b2) (w 0xa9e0ec835881cb 0x2d447d40e581ca 0xaee0ec88868553 0xaea15ec5350fb9))) (q (q (w 0x48c43f40e581ca 0x51458983ef1566 0x229458081eb08aa 0x226402180b5144a) (w 0x227444f85e1052a 0x39607288ad01ca 0x22e48786db0115 0x62072c0e51362)) (q (w 0x37428a816f031a 0x7643498571112a 0x73c16440dd81ca 0x39400880dd02df) (w 0x3963718c2681bb 0x6412f83331459 0x10c13e80e50c62 0x2252072c31505a2)))) (q (q (q (w 0x2aa20f5c1d50ab6 0x2ac00c42bf8ab6 0x260406e82ba8587 0x75400d80e481bb) (w 0x2bec09680188037 0x4b635286db0086 0x222c02287ed112a 0x1a4c0ea80dd10fe)) (q (w 0x2d444a42c583b2 0x4b6349812c858f 0xb3e35e86e516ad 0xb462b886e318c5) (w 0x37615d80dd058a 0x52a162c1d9052d 0x1dac69787770f66 0x52e2d5841117fa))) (q (q (w 0x176c18382a90591 0x6206ec0dd058a 0xaa60d984230aca 0x59a06ec0dd0575) (w 0x117c59841678346 0x22d43c08273030e 0x37606e89b0830f 0x372139c57b0031)) (q (w 0x15fc00c40dd9302 0xb4e2578018858b 0x6b404a818b018d 0x62e1058032818f) (w 0x1b5c5f2829f0119 0x2f9a14fc67700c6 0x30c45d42df837a 0xbc426b8a0285c7)))))) (q (q (q (q (q (w 0x145c14f84fe85cf 0x290a14fc1230d26 0x3b60f180ed06ce 0x76c318805d0119) (w 0x1a4c33786770dae 0x9428b8108811b 0x48c0d58199011a 0x2c1c5ad8895100a)) (q (w 0x20c00c40258d7a 0x89408d81ab0b46 0x1fe434a86a50db6 0x75401288890592) (w 0x22c0d183a0804b 0xda40128343071e 0x17fa041c0dd060e 0x2aa40d183a10672))) (q (q (w 0x37418388b9004a 0x16e2041c3690106 0x3512046c307059e 0x16e43728b570ec2) (w 0x20e35e83070106 0x21fa0ccc3830031 0xa1c13941db9a16 0x2aa436d8b450086)) (q (w 0x225433782388087 0x1a4c18a85710da2 0x20c1b482398dc6 0xa1e12e82c884e7) (w 0x20c00882731112 0x9ce18a8bc68107 0x58e47d81630591 0xb3e1cf81a30049)))) (q (q (q (w 0xb3c445808b051d 0x20c045c0dd071e 0x2c245e342cf8012 0xb3c174c6bd0dca) (w 0xbfe464888c859f 0xe6419c86db184d 0xe2444a43058106 0x7541568305061f)) (q (w 0xddc45642ad859e 0xdd40464305912a 0xb3c156808d8d7a 0xb3e035832c855b) (w 0xc601886db121d 0x16e444483890115 0x22e0048083055a 0xc3a046c08d05d1))) (q (q (w 0x8e41cc833901ca 0x5bc045808303aa 0x4c2041c08b0012 0x15c4371801b18c6) (w 0x6c18282728037 0x24041801b8b72 0x20e06e85e30116 0x92045c1170495)) (q (w 0x9606e80450012 0xe2406e838f0062 0x10e0218117858e 0x22541d684e70025) (w 0xda41c485af0d7a 0x3741c780310086 0x2212009c08d022e 0x22543f683b3025a))))) (q (q (q (q (w 0xf344484043911a 0x66c44d865705ae 0xe24012411783ca 0x3740ea80450086) (w 0x3740ea8031057e 0x4e046838f0026 0x11460685550bf9 0xe5c0a5402583aa)) (q (w 0x17fc15581170766 0x1fe458d83ad0722 0x75435e82c9004a 0x37400485b90106) (w 0x144009829711f2 0x4e06e85e30012 0x32012c6990385 0x4c0458013016a))) (q (q (w 0x3417f8918801b 0x3600985710dc6 0x58a018c5fd1551 0x360098011001a) (w 0x16bc0f582750085 0xb441d988e48087 0xaac08b833901ca 0x3740ea80430062)) (q (w 0x4c2b8800d0106 0x341438296801b 0x4400d400d8026 0x178c00640118026) (w 0x23d4006c0dd0022 0x460068887167e 0x4e00686bd17aa 0x2ec0c382eb0579)))) (q (q (w 0x1c742d581e504a6 0x30e40be80b511da 0x1b6c06e85970b32 0xaa200dc00d11ea) (w 0x89416240318236 0x7cc00d81a30fee 0x75452c8a870c4a 0x23d436d85550d2a)) (w 0x441c4828f001a 0x3447588e9110e 0x79410c40118026 0x27)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1139528367697166352),(2,15089819494550180372486),(3,67),(4,66527433515093),(5,139102516093015),(6,140201960611925),(7,76473782494087081736028317),(8,9408848400464755884097),(9,2109620688964945342841769637093417),(11,9798992004),(12,14631420108),(14,50583239565331),(15,119860593524871),(16,1139548160517439667),(17,136904298913999),(18,864791192133869609),(19,972863841242325125),(20,8295763047532366175352370523185173),(21,802221719300347437745439014921),(22,8121049175),(23,13490004008),(24,9408758316381741752465),(25,4464440855001540378631),(26,15369674953),(29,774709855079800873),(31,571992890830880815),(34,436895897461628957),(36,9150598493086072537208),(37,3837377671029682577413),(38,968374537145409671),(39,1139527817203302557),(40,876630),(41,32039153918680209994088487),(42,9371648620262064889941),(43,9076770979996406718599),(47,139100436013072),(48,117112150016204),(49,9076694405056833142919),(50,414377899324776477),(51,74357202849376718119764031),(55,16643981376),(57,1182042953326118601070917242770446118140674052),(58,954863187030450269),(60,118761685901447),(61,923348435066822791),(62,414377898989232157),(67,9731907624),(71,7379346223155702169641),(73,14362878038),(76,8052379083746471807875246555832326),(77,14429446251),(78,8707800064226833440901),(80,436900845800628241),(81,18135842874293773733609478),(83,122609976574048),(86,702640713217089569),(88,8191286718315256610966),(89,5030569956678113783759648618348597),(90,17114833125),(91,119860593524918),(94,968374535735902355),(96,1000293939048506655123223969821),(97,14647097636781151133702),(99,7674624743720103247912),(100,544996034628599849),(101,572010484829118496),(102,572023679572500527),(103,436884902009708561),(105,1121518367436087458),(106,1144053407936053374),(108,123709488275657),(109,292758717542432797),(110,140201960611880),(113,114358941220999),(116,69825968087087),(118,3837305602440192925701),(119,76470978332271153312407700),(120,3099179116718851145732),(123,118208037281844),(124,1098997070629675155),(126,10537312308),(129,963886880704634976),(130,76473561164708684857049252),(131,8043753310768690602117),(132,13423403151),(133,954848892909838389),(134,9335065927771961303124),(137,5152286701149666038394332898271368),(140,1139536614974365892),(143,68008829591320030394089500),(144,35738087759892),(146,123709555335313),(147,1148557009912316066),(148,1153045214564819101),(149,67103315912816914985099409),(150,9408979006508586254493),(153,7822320258861209649234),(154,414377898989232148),(155,1153045214162247887),(156,9002857882567748780084),(157,436899746289295377),(160,7932924208294592167999),(162,3837359663229853835334),(163,73752924609699617221288146),(167,1139536614974365860),(168,1270064577035599899),(169,1139547611432919241),(173,1098995421161267333),(174,118210050556051),(176,9445872500154771120212),(179,436899197473005597),(180,17614238568163927229129579126329704476),(181,628943665218581212605473792041),(182,123709756735696),(184,314473645684378087623936712748),(185,14362001460),(188,5903665253400882282557),(189,15638011944),(191,534853873785721177942084698257),(192,3726679198785985650717),(194,454892702778335252),(197,544975690307805191),(198,1139534415682797773),(201,15638241320),(203,102266460979345),(204,9003042556544374390985),(205,454896551270432809),(206,11879456808),(207,572010485164662857),(215,17046528094),(220,774709854475821097),(221,1108007568553951430),(223,348491351847941157959619153946830913536041),(225,1116998272918396969),(226,8302034751047790207121),(228,139103322169537),(229,9408979023552426188962),(230,1121518367436087446),(231,139103322161238),(232,100615112933508),(233,14430150708),(234,163),(235,118210990080145),(236,1499176),(237,12214337588),(240,5030572429837740226421119087943733),(243,1139536064412590180),(244,8744729581171271843976),(246,7969916788280345002120),(247,604184865318429929678664278057),(248,9335016377178527531072),(250,139103322103968),(251,999917878962102407),(252,7822320292946741272648),(253,125905155432500),(254,864746109674258496),(255,15101255878),(256,544991084812869673),(257,144296506558704021870308485023238975537156),(259,38387896246718663948828679),(262,171519927166718675446301482841313359970336),(263,16712015912),(264,1000293939048493144323469443104),(265,113263121064103),(266,2039848),(267,117110202990664),(269,5030572432558192354520198416597045),(270,972891882211819560),(271,292763115588919313),(272,15034138720),(273,14227767360),(275,1099002018566676676),(280,743171462944694313),(281,4949492320208892321053154258362409),(282,69827176439887),(283,1013428127954239648),(285,123617351006007853526097952),(286,9076770979996205637767),(287,963880283634647062),(288,9334953287748799856712),(290,139101979811997),(292,17614096561584327188257083269163991089),(294,9334710100518767632471),(295,609131789255712102804559675540),(296,7969916788280344510504),(298,5192925808543991708737911847723037),(299,140754602934447),(300,74356907868130568066744454),(301,1148554259388268664),(302,140204712927415),(303,102266259734690),(306,140204712829133),(308,67103352950435645521920150),(309,1153051260872089776),(310,9335065928871405625372),(311,7010483408622471749767),(312,7932955736241568137255),(315,604183958513249633633201004692),(316,1031443075682607240),(317,9445804946159421489325),(318,139103322087612),(319,9445746398265492471968),(320,123709353918621),(321,75263602232841539947774089),(322,139102583701625),(325,344407298648350312670373167700788390830144),(327,1499188),(330,7896161332229927927872),(332,972888032712753297),(333,139100434956304),(334,572017632795410470),(335,5172633486054171598680193917968425),(336,21103644618587364169430307100682256390),(337,116561655931021),(338,105015642783906),(339,109959283810344),(343,972885833689596037),(345,722987208338893936035987955716),(349,14227767336),(352,1139536612759576738),(353,119860458823823),(356,16913187028),(357,9335034403677772824780),(359,2150158272886700121074967832051721),(361,123709689569486),(365,1139547059529613432),(366,69825095983177),(367,923341288241266833),(368,108308673765417),(369,65965089436714193438302656806399295492),(370,103364630290565),(371,141572918638764309229574046302289931853845),(374,1153045214363582679),(380,123709488177345),(381,11074183220),(382,1130522268155822230),(384,238715522013962260),(385,1153045214162190493),(387,712789),(388,16711901399),(389,77380624446286732218327202),(391,17114824895),(393,7416370328338242347144),(399,1126023616599310493),(400,69825297096763),(401,9335020892328396513442),(403,932349587209011350),(404,9261238420729274294334),(405,86321663098964),(406,262470492295739760873408970758),(407,549493036447866899),(410,1139544859096760482),(414,17614096554156082120668584883545014301),(418,118761551454356),(422,67102135271651103778979985),(423,534855083744675554286755446882),(425,7969961802832651796612),(426,1139514621251829917),(428,109963377582185),(432,139100905775156),(434,7084401006900166230069),(441,106115691282594),(444,1013427027905683604),(445,69825297276990),(447,3910998008641085620268),(448,109963444289600),(462,936861435589664925),(466,17614238570642527759756376763237924892),(469,66527232049190),(472,2150098844208105591414070947512326),(473,454910296507981865),(474,32039670540121858879045636),(475,972878135564599432),(478,950348591616016516),(482,9335083933376794034340),(487,1139514620446482479),(488,11953868503918762827780),(489,122106193731489567057715232),(490,11953940565911115702276),(491,968384431541878919),(493,1153045214162247840),(495,138544908255316),(496,4949482416688578074037550645952645),(500,954875284611965060),(502,3837377666631099293704),(508,963850594338021462),(510,139103322054813),(512,12027664488512367419398),(516,963883583378350223),(518,382843356084346909),(521,1153061709319676077),(528,57179302780975),(530,3578961113415241932817),(531,623979814585573784367605579829),(533,144297005506032270926260290091634215059464),(536,1153045214363582624),(538,564547810006063499314133696532),(539,9076811514592278274198),(540,2064633),(541,7969898751339095310469),(542,3837314620635906121735),(543,15053020595190753755202),(546,8449613206687674122437),(547,139104932782281),(549,46733271146501),(550,3837314625581896466439),(552,1153058408905793751),(556,138548599734404),(557,138548264181897),(558,32039928803546089866297350),(567,1153045214162247888),(568,1139547610023682263),(572,468428243692281929),(574,1139528367697264668),(575,454899300452180009),(576,21103644591356310488466182758279225376),(580,67102135271651103980306574),(582,436900846203306001),(589,923334141616988300),(591,1013428677307343008),(593,436896997912944672),(594,53332421566486),(596,923326994590113926),(598,7674624745370176069774),(601,136903627808964),(604,69827176308815),(606,571992889958408224),(629,1130537661385842836),(631,16711942240),(634,1237124),(635,999917878962176183),(636,31435797966661147733434409),(637,1098998720098902164),(639,999917878962077846),(642,1148536666665328775),(661,21103644608687471038461504957935108140),(668,52232909922324),(670,1139548161054728380),(671,8191327264454791561351),(672,14362280022),(674,2150175606465101724096830399414301),(678,1139528367697559616),(681,1108007568621101203),(685,1148557007630123060),(691,311992929939422362203222278210),(700,292763115857379348),(707,138003005079700),(722,14430101705),(726,1868003),(728,139103322226833),(734,60479918235721),(746,17614096554156082120668584334258864148),(763,16443547700),(768,141304224202848),(771,7748326147773932134452),(773,436884902143926289),(774,864795044049289269),(775,7379400237759766896661),(777,200118431744044),(791,172881056634397473912851360449038502928413),(793,7969961819325326213252),(794,139654017433774),(816,125907840344228),(857,117110270566547),(859,140754468831420),(861,51682885574678),(882,17248010304),(892,436895898602283028),(896,414377898519330836),(899,3318039),(900,1842008532686258180),(902,3837251565841264443409),(906,8053588008),(908,3837364160231941636103),(914,139104663568468),(915,3350807),(918,3350811),(923,3350817),(929,140204713124047),(931,1769972931565568044),(933,1783483730447679532),(935,1819512527466643500),(936,1842030525603495980),(937,3285297),(939,3350833),(940,14499618272979467206722),(941,14794766178158820032578),(946,3350845),(947,3187007),(949,14905446628856040955950),(951,3252549),(953,3318085),(955,3318087),(956,14942340130748496445506),(958,14610298737421724516418),(970,1153049061915222125),(988,1143994578694602878),(998,10847153943583230590982),(999,9445872496856035664072),(1016,139104060186781),(1030,515041091276020755919761637440),(1032,468429892288651341),(1034,77380587633871624294744226),(1039,123314344747336099095494722),(1041,3837359658831538552840),(1043,55529901039657),(1051,140752589619401),(1052,986376289861664908),(1069,76473561164678446676459677),(1101,3837377668281373466665),(1108,10804756496),(1113,1134992872366907445),(1119,2150098844208105591415721020260358),(1123,1117012568181407864),(1126,1116972980930379896),(1127,119311306784854),(1177,14905446628856040898589),(1188,140202229817554),(1191,1008892638194090080),(1193,130306355789908),(1197,119305065365576),(1203,1139528917520556180),(1207,119303454752840),(1208,119303454769224),(1215,524328),(1216,1581096),(1217,135255031472338),(1223,855770251199168654),(1225,85766202261532),(1230,140754468774076),(1232,262470492037476332793191841836),(1233,7933005284632488460420),(1238,972863841108033671),(1240,426024),(1241,10469310492),(1242,8560262140434176327816),(1246,119305065381960),(1250,8707800064226497896593),(1254,69825498669118),(1255,1139532766213980314),(1261,292763116192899092),(1262,1139544861982810300),(1264,2039860),(1265,16711843924),(1267,628941247698974383220416757902),(1269,436891499951816733),(1272,572010484829143110),(1273,1139547610493419735),(1275,887266306565939270),(1276,1148554810553467081),(1277,292763116058705949),(1278,436900845800923153),(1282,436900846270783557),(1285,572010484829167686),(1288,9335097462319832735908),(1293,3837377660034230853670),(1295,436895898602479645),(1296,77078356151936474907369655),(1297,3726625148993387438100),(1299,959377231616049297),(1300,1108005919353659542),(1303,454914145604149268),(1307,1026930678417760325),(1308,468426044132106278),(1311,4538191810746502094868),(1312,1139538264443338916),(1313,382843355278901268),(1317,69825297104947),(1319,436900846605959197),(1323,9334908288592877379741),(1324,9445881522749001547966),(1327,3837359656632179826705),(1328,959370085461631123),(1332,16711680064),(1335,2039872),(1337,986391683225854100),(1338,7010483410271739207822),(1339,122060220833975),(1344,8302007728900203405472),(1347,9445881522749001294014),(1349,936844940499099784),(1354,38387490355314592152240172),(1358,9150242665829321703544),(1359,136904835514468),(1360,9445746397715736682656),(1364,2064436),(1367,1153060609606852796),(1368,14905541226988472623148),(1370,3726535066004918345748),(1377,1117003218305491064),(1381,6494006103054195196039),(1383,2398315442904628437009),(1391,17282012711237326575327518455906025508),(1393,9371972920119111884869),(1400,382843355748802580),(1405,139102919516317),(1409,572010485097168925),(1410,572010485097603104),(1414,1031444175731146949),(1416,1117015317564457080),(1421,9408978992213727133853),(1427,74961370777932934717407352),(1429,16980386005),(1445,57181181501447),(1447,59380406231076),(1455,17248469056),(1456,468429892825489444),(1459,968378385771675814),(1463,69825297129531),(1470,572024229395554336),(1474,140204713083068),(1478,16912932928),(1481,454899300049461268),(1482,5719867316400044381368080398434316),(1484,1116972980796063751),(1486,932341890627543180),(1489,14905446628855839596585),(1493,436895898267099168),(1494,7969961829224622252167),(1497,116004651442244),(1498,21103644601263457654040081686669410348),(1502,105011884048467),(1503,1117012568382709880),(1505,9445872513900344737965),(1508,819740899793084437),(1510,122408425186410819356295234),(1511,119688342092277903713206338),(1512,436900846203641888),(1515,69826371084375),(1516,1004420928095387712),(1517,436895898266763281),(1523,7564011834922329342097),(1529,3837359659931050475552),(1534,468428243826499616),(1536,57181181976655),(1539,564563529583925776382690467982),(1542,436900846606229533),(1547,1139548161054703841),(1562,124808865546388),(1564,53332622811168),(1568,9076770979996407218326),(1569,9334836216703174738065),(1574,1116979029250982008),(1581,28412966872730374338822148),(1584,1008923424519667808),(1586,972894630990553221),(1588,125356540371049),(1591,1139548161054703677),(1594,17114521813),(1599,382841706011574301),(1601,262463237855265752723526688774),(1602,139103590686908),(1608,140754602811582),(1609,1139548160517644476),(1613,9076770979996205965462),(1615,972888030498160785),(1622,139104932921559),(1624,1139531116745236676),(1625,1153045214162165920),(1626,1139528917520589001),(1628,139102651064477),(1631,1135017066924613713),(1638,864791194482745397),(1641,7932955736241568268438),(1644,9445872495206566863053),(1647,7563957791726800871560),(1651,1117020815994978345),(1652,436884902144081949),(1659,17046683712),(1660,972863841108107399),(1667,15301640256),(1668,67627347935270),(1669,1581108),(1687,15089914069593136472110),(1688,572008835561627710),(1689,292763115857453076),(1690,262463237560108839246212947972),(1694,12645591728132),(1699,12953288732),(1700,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44006825d11e9 0x3742f1800d110e 0x44186889e8023 0x2740dc4011801a) (w 0x3400888868037 0x166a008cc75001b 0x40400b404382d2 0x22e0de8cde8107)) (q (w 0x22bc47b8045100d 0x15602a88f6811b 0x27607980fb0f71 0xe6c1cf80e91a5d) (w 0x11e205dc5791562 0x64c34085bf0b52 0x641e08ae30c36 0x159c57d846d17e6))) (q (q (w 0x13b42cd8533125a 0x3765d58011124a 0x83405585310031 0x6f40ce808b018a) (w 0x12442c687e3010e 0x13b406e848f0932 0x6206ec011124a 0x22c06280ab15f6)) (q (w 0x24b404381bd033a 0x166424784990fc6 0x1c00888f701ba 0x10fc01480ba81bb) (w 0x2ee2cd8bab160a 0x2eac0038bcd12fe 0x225204dc09b0abe 0x5940ec80e58536)))) (q (q (q (w 0x26e04d8499022f 0x2a2c12f80f302b9 0x21c0ce80c7101a 0x7540b288a90f96) (w 0x26c06e40879302 0x1de41088bb48137 0x195c1fd8718818f 0x1426b826305e2)) (q (w 0x31c1a085790742 0x1664248843f0b2e 0x21a002cbab160a 0x12640028599091e) (w 0x4404d81af0b32 0x312043c0dd000e 0xaea045c08b0586 0x6b40454087810e))) (q (q (w 0x26e0ec88848117 0xe8206ec9811139 0x30e406382490682 0x26a063cb6f0b32) (w 0x26040464087810e 0x351c3f7408d8022 0x1de42cd80bb0a96 0x2eac00385590abe)) (q (w 0x2ee02289b28137 0x28bc38082b30269 0x405d899301d6 0x1cf404d858d0132) (w 0x2eac0038779179e 0x21c04685590abe 0x264a000c4ed00a2 0x40d78a4f000a))))) (q (q (q (q (w 0x21c0088007011a 0x2360ec80748003 0x99c5ca409b8b36 0x16341b58ab101c2) (w 0x27ec04d839b0baa 0x1cac4c0889f0686 0x23bc5e6855f0eb6 0x23dc58189eb116a)) (q (w 0x165a04dc7f70022 0x21c000809b011a 0x19644ed80dc8003 0x235c3fa860f143e) (w 0x2252000c0870002 0x69408b405f80be 0x1b2a043c97f0002 0x26ca046c6c5147e))) (q (q (w 0x4043897f0346 0x37c5214001854e 0xfa450882df03ba 0x21e34081ef0782) (w 0x26e4468a370401 0x2ee16a81411495 0x268206ec0291a65 0x106c29c84750522)) (q (w 0x2e4177833b0682 0x1c424c89fd1756 0xadc067860b0e1a 0x126c00c40b9834a) (w 0x4ac0c8858302ee 0xd541b183850152 0x75457d81ad025e 0x12b42c18488822f)))) (q (q (q (w 0x6b409784a70156 0x38c04e412b83aa 0x6404b84b105be 0x24b40958afb022e) (w 0x13b402880b90fc6 0x1c67b8011112e 0x17a097c0110002 0x2e627680510172)) (q (w 0x22545af835d1339 0x1c05c809b10fe 0x8ec40f409b8002 0x207a05cc55f0b1e) (w 0x150c3138a9501ba 0xb9c68440dd8a92 0x1b1404683930ca6 0x2dbc2c980dd0d96))) (q (q (w 0x120206ec0b9000a 0x4c62ac84950b22 0xa8c13b803b0209 0x1a0435c81830cda) (w 0x105c167841a8077 0x52e1968bb28283 0x5041f783fb0376 0x742aa85590262)) (q (w 0x62c04c4131833e 0x5763bc877d1746 0x5340c580990e51 0x1a7c4e6853b072a) (w 0x165424a815d097e 0x67c098800516de 0x12a2002c0dd003a 0x12c416f80e381c6)))))) (q (q (q (q (q (w 0x45c57d8019012e 0x44406841318256 0x40038004829b 0x4bc0b284ed00a2) (w 0x1f2a0aec09b0d2e 0xf3c4d04163861a 0x1a040ee81df020a 0x9840dc416983aa)) (q (w 0xce41a582e5020a 0x1a040b2816905ee 0x2bc40ef834a82d3 0xa40b483c11486) (w 0x150c0b2881f0eca 0x193c06441698a92 0x32611a862707e6 0x8aa0b4c61502d1))) (q (q (w 0xbca0b7c06b0416 0x44416c80d102a2 0xf2426983fb0e12 0x150c0388a5f0836) (w 0x34601487270e5a 0xc9438483b50299 0xae417980ed0316 0x144121824705ae)) (q (w 0x2e32076c7570e4e 0x3440b180ed02d2 0x15240b2858d0052 0x341c2768051103e) (w 0x126406840298766 0x112c0c582e281a3 0x90c12383210572 0xec04b80e281db)))) (q (q (q (w 0x4ac08b8afb0032 0x2e340ea81ab0c2a 0x58c0d38599091e 0x1cdc683802901a2) (w 0x13b40288007103e 0xecc0ae809b02ca 0xa6000812f0192 0xfbc1fd814b0a0d)) (q (w 0x98c07482b8812f 0x1d5404c818b02de 0x5045e68bcf0932 0x15542ac8097028a) (w 0xdba00ec01d0192 0x273407683fb0842 0x1d643b387530132 0x1cc439787350e66))) (q (q (w 0x165c24c8495034e 0x324014801d0b2a 0x13b40288001000e 0x48c34b812f02ca) (w 0x4c200ec15d0136 0x124c063402983aa 0x1f4204bc1a50b32 0x227405c80970052)) (q (w 0x1c2a188e5061a 0x10fa04bc01111ce 0x69411d859b092e 0x6942cb85590abe) (w 0x1c47280290fa2 0xe0404b801111ce 0x13b4028801d110a 0x14406e401d8002))))) (q (q (q (q (w 0x26618687ee812f 0x1542a58075012e 0x13b400080070022 0x1b9412a4097803a) (w 0x26e4038045125a 0x1143f686970009 0x26c2768051000e 0x160008011003a)) (q (w 0xf040ee83390789 0x1c0409a8895018f 0x2f24446887f09be 0x1ac10389a081a3) (w 0x117432883c3067e 0xc0450f84df026a 0x2662ac809901d6 0xcfc362829306fd))) (q (q (w 0x287c09a865106f6 0xc343f780eb0602 0x13b4028819f0132 0x25c00284f901a2) (w 0x400e809b000e 0x31c44e40058022 0x1c0409a88dd11ca 0x183c0c0804509be)) (q (w 0x7400287f503f2 0x55c19340058002 0x297c01487d2803b 0x23d434081050782) (w 0xce40ee88ed12a6 0x235c17982f5030a 0x10a04bc0050002 0x1c424c8b7d1046)))) (q (q (q (w 0x59401487d3034a 0x10e477801111ee 0x235c04b865311ea 0x25e0008007000a) (w 0xa436089fd0fa5 0x235c00888f70086 0x10e0028001000e 0x45c04ccbe70031)) (q (w 0x182c3e981ad0256 0x140008afb0086 0x1404b88f501be 0x10e00288870446) (w 0x25e449820f1959 0x25a010c6710041 0x764449409783b2 0x7542c281268137))) (q (q (w 0x34610789f2818f 0x6ac272865d049d 0x13b446780ff023a 0x25c49440dd898e) (w 0xe7400d4097842a 0x38e07f87fc8037 0x245a074c5830889 0x75409640ed904e)) (q (w 0xf6400d86608223 0x3a427b88928037 0xf044138917098e 0x23cc26388cf09c2) (w 0x24a404b84ed0e4a 0x1f7c01481c2822f 0x10ec00b412794be 0x1794093412b87ae))))))) (q (q (q (q (q (q (w 0x200c4948097071e 0x49e08b84d70a96 0x10ec10d80bd002d 0x26f40d5811d07ae) (w 0x13b406f812711c6 0x45c2a58803071e 0x1f7c05c89fc824f 0x200c465891d0052)) (q (w 0x245c05a892b0a96 0x25c09381171446 0xd3a096c8931252 0x16ac2ef839f06d2) (w 0x150c5c98a94825f 0xadc23f812f0a92 0x224c01487df034a 0x6430d801b122e))) (q (q (w 0x2bec08e85a5177e 0x238c4de81111256 0x25c2768127025a 0x152c40189291196) (w 0xb84259401b822e 0x34c07484b28223 0x2a7a08bc8f51232 0x45c28d89f30622)) (q (w 0x4444f1411783aa 0x44600d8097022e 0x221451b8a5f00bd 0x27cc18885d90bde) (w 0x45e21c851b088e 0x134408b831100e9 0x6e04b801b0222 0x114204bc0e9120d)))) (q (q (q (w 0x12bc18141118de2 0x144c01184710032 0x10e400d86e709de 0x18d40cb827a822f) (w 0x18340df86a904be 0x186c257827d182e 0x31c33d80230032 0x49e0ea84710dd2)) (q (w 0x8541e08827012d 0x75447580d30966 0x64257846e812f 0x146c01186f10222) (w 0x241a04bc0970047 0x27cc46d85ef1446 0x10e4075851b088e 0x146c3fd843901a2))) (q (q (w 0xe3c093843881a3 0x45c04b821501a2 0x12bc02440978036 0x12637585a70b42) (w 0x63417681370031 0x34628a85730dd6 0x24a400d8097121a 0x9ac283401b812e)) (q (w 0x29bc00d806e812f 0x2e74463401b8036 0x2eb4632801681a7 0x44628584c70d66) (w 0x97a08bca290031 0x7541b9412783aa 0x4be0ea8354825b 0x156a098c1d50779))))) (q (q (q (q (w 0x75440a413783aa 0x5160ea885a8283 0x3a0a5c1d50549 0x754077400f83aa) (w 0x5360ea834c81df 0xcd20a8c1d51635 0x754621415d83aa 0x13e0ea804e82c7)) (q (w 0x72a0b4c1d506a5 0x754160416f83aa 0x5f60ea819682ef 0xc8a0c3c1d50615) (w 0x7540bf418d83aa 0x6460ea84a882ff 0x47a0c9c1d51345 0x754145411f83aa))) (q (q (w 0x2524337829e832f 0x67628c85850712 0xf0404d80e901d9 0x131c268872509c2) (w 0x29dc49484ed119e 0x19447940e99126 0x200c074806f0036 0x1984042816a81d3)) (q (w 0x25a042c5f104f2 0x2c4446386670cde 0x2bec0bb8615155e 0x24a4376835d048a) (w 0x23cc1d98917023a 0x22ac074871501ba 0x133c0bf409791c6 0xa444940dd849e)))) (q (q (q (w 0x6c09d87df01d2 0x243404b88e31252 0x4fc05e88cc812f 0x26d459340ed80fe) (w 0x2cc21d80f30326 0x146407481ab023a 0x1284201821c82d7 0x7640b541778a32)) (q (w 0x5ae1c7817b005e 0x3cc0c982e10851 0x21407689170292 0x28a421d8bbf118e) (w 0x146407481ab0b4a 0x5ac44986970246 0x2ca076c09700de 0x474282819d189a))) (q (q (w 0xe3c28c80e90356 0x3b404b806f02d6 0x7040248928812f 0x12607480970a2a) (w 0x6fa04bc1b707b5 0x1adc234860d017e 0x186c66c813d09c2 0x139407f831b0dce)) (q (w 0x7c05fc4390cfe 0x9641418c9b0212 0x146c34784c71882 0x7e184811d042a) (w 0x2f243e488a901b9 0x288c09d806501be 0x1a3c4428887153e 0x47410a8a6f0a36)))))) (q (q (q (q (q (w 0x27cc44a401f803e 0x7e188851b003e 0x326c0538109017d 0x131c0e68c410506) (w 0x85408e851b0d1e 0xecc4834065803e 0x10e428d89f30bde 0x236c10a806511d6)) (q (w 0x10e200fc01f0046 0x10e200fc01f018e 0x6c024801f088e 0x7e32f84ea8037) (w 0xa82011c1511709 0x121c20440498686 0x179451c406593ce 0x20e07a8082817f))) (q (q (w 0x82c32c84c50145 0x2c0c251862e8147 0x232c1a181a313d6 0x2404471892b123a) (w 0x31e037809b0036 0xfbc0328bbd09e1 0x2060408a9c80cb 0x34a074c30711e5)) (q (w 0x20e421382cd19be 0xe1408940d381fe 0x1bc1c780d281db 0x2940ab898e81a7) (w 0x254466814b024e 0x3b40b180d30122 0x23cc07f86b30102 0x22a408d83f71416)))) (q (q (q (w 0x24ac2ae89fd0fbe 0x6c48088e31126 0x31c401806f0b16 0x4045cc80488103) (w 0x1f7c64f80df01ea 0x256c01a8917084a 0x232c0d1830711e6 0x6c480892b123a)) (q (w 0x1bc04d8081081e 0x522037c8930236 0x256c35980ff1586 0x6ac08d840f11e6) (w 0x24040378803060e 0x1be04088930036 0x49c4638331139d 0x504209866b1922))) (q (q (w 0x13443928b8502de 0x1b6c12b82650d4a 0x23cc494826504b6 0x6c480806f060e) (w 0x2060548a7480df 0x1bc4868b2b1251 0x1be00d890101d2 0x47c07c817f09c9)) (q (w 0x122c60382af0d0e 0x13440e081650882 0x3fc1408521038a 0xbc464182f48137) (w 0x31e01a8918814b 0x62069c3a50b2d 0x32cc218827f1542 0x34d40cd40f58a3e))))) (q (q (q (q (w 0x85403740f987da 0x426537806e8203 0x2fc11f80a313e1 0xe3c207805f199a) (w 0x15042ae89fd07ee 0x40403783110036 0xc4444b40a38212 0x62051c0a300de)) (q (w 0x1b8413287cf0e86 0x103c2938311112a 0x1bc4f1806f0146 0x2fe06388e48147) (w 0x37c04180470091 0x109427a87c9193e 0x19ac3f6815b0346 0x223c10b8153009e))) (q (q (w 0x1c1888897110a 0x256c0808a690cfe 0x10e403780a30636 0xc44442404980de) (w 0x1bc33f804913f2 0x1ba024c0a312b6 0x3d2024c04913c6 0x88403786f1036e)) (q (w 0x1bc4f1801b0092 0x6e00d8541060e 0x12600d80050fed 0x1be00d800511ed) (w 0x28e402800b0ff1 0x31e3fb810d0fa5 0x14e2e880530ba5 0x23dc48880051209)))) (q (q (q (w 0x225a07ac01b001a 0x42644481018022 0x43649680111205 0x2282089c005110d) (w 0x225208fc8af0022 0x2c063413b850a 0x4f60f888ac818f 0x2c0c5e68bd10ef1)) (q (w 0x3040a0c1a313d6 0xcfc17940c18686 0x2f34246415185ae 0x2d9a0a9c76b1342) (w 0x1446b41578296 0xce4010415b8036 0x236418388d682d7 0xb601688fc82df))) (q (q (w 0xa7206ac00d01a9 0x178c3148209019a 0x1f343138400819b 0x1d043a7877700a6) (w 0x90446c40538e8e 0x82468486c482f7 0x443fc417f8c52 0x3447b419d900e)) (q (w 0x18418f8018833f 0x14741bc849f003e 0x222406c8886803f 0x7e0d8801e81b3) (w 0x69e11081cf1205 0x6b644a81c910fd 0x7820b6c52102d9 0x4ea0d7c7c90366)))))))) (q (q (q (q (q (q (q (w 0x3fc0b141b183b2 0x58e00d80a30faa 0x45a0d9c00b1159 0x45e28c811d0b4a) (w 0x2882011c6830045 0x2d420983650b5a 0x2964543853d00c2 0x1fe41a18ce906d2)) (q (w 0x1a5413286db0046 0x8e35286831142 0xb2a030c1b10035 0x2d6375812903ea) (w 0x40600d810100c1 0x15e415a80df035d 0x14a094c01b0d32 0x259c2d58083008e))) (q (q (w 0x4a40608885042e 0x33a41d0836d06d6 0x4743f68ccd0346 0x21fc02888951972) (w 0x18428784ed000e 0x27dc11340538202 0x8dc1f7865d091e 0x131c0ff81b71306)) (q (w 0x14c44580d9110a 0x14e268806109da 0x2dc079819304a1 0x169457d80b30876) (w 0x1143f6811d0356 0x146434c8887112a 0x14c0308001005e 0x1fda000c87f0036)))) (q (q (q (w 0x25a029c8eb07fa 0x25e44585150c02 0x60308001112a 0x1d45e48ccd0269) (w 0x2dc01a888715f6 0xbc28c8c6904f2 0x6c000835902ee 0x1804176407580c2)) (q (w 0x5dc05b80751116 0x31a428c802f04f2 0x18400d889506b2 0x60ec89810002) (w 0xbe0d180db0181 0x9600d80250001 0x75c45980cf0fc1 0x2eb4041818d0222))) (q (q (w 0x26b2030c4c70002 0x624031407581fe 0x310453b824f068a 0x1a5c09184c704b2) (w 0x38c343814680c7 0x18c06f818513b6 0x310400082130176 0x1a5c09184c71936)) (q (w 0x1860308a770aaa 0x2ce35981070c65 0x1fba030c0610049 0x82c08880bb014a) (w 0x7941d5817f040a 0x144003840f03fa 0x134400d800109da 0x31041f78a770aaa))))) (q (q (q (q (w 0x29601281230d2e 0xc040a8837f0a55 0x1d422a80df0fde 0x5fc0648bd900c6) (w 0x144003825900ae 0x48c00d800109da 0x9453b85550d2e 0x18603080a5113a)) (q (w 0x5a2031c34102a5 0x6ac21d83d7017a 0x2b3c3fb40758246 0x1efa052c0010fa6) (w 0x2c142cc87790926 0xf4c5e680a5008a 0x1c64f8075015a 0x427680510246))) (q (q (w 0x29634b811708aa 0x23d4056c12f0d71 0x13741e081ec816f 0x19dc25d804d016e) (w 0x2eb417e81e90cc6 0x3ec0c8819300fe 0x1a5c08b812301e6 0x21447640b781be)) (q (w 0x2f600087f7156a 0x1e9404286130869 0x2f4022817f0ea2 0x14400884f70aaa) (w 0x34cc090845509da 0x23b205ec01b0002 0x1fdc55a88f50232 0x2345fe40c18002)))) (q (q (q (w 0x5c454a89a10c9e 0x136c05c854302fe 0x35c09880410182 0x42c05e84bb0ce6) (w 0x37c0908d33016e 0x1c08b8455014a 0x13b401280510d2e 0x13da020c0610002)) (q (w 0x1be452784bb0aaa 0x1f2c3f781a101d6 0x2360918c9f00ea 0x13426d81971159) (w 0x7a433186770976 0x64c03f8bad05fa 0x48c07980fb0322 0x1fe06f8697022e))) (q (q (w 0x1fbc0c080851149 0x227c08b808d00fe 0x9434b80110082 0x106030801b0002) (w 0xbe0008007005d 0x10e01780430091 0x104002815b113e 0x6c276805100c2)) (q (w 0x13440c683de8083 0x87c3fd404989da 0x464f80750fae 0x13405640618246) (w 0x7a43318677121e 0x4fc0c98bad05fa 0x48c07980fb129e 0x1ca03fc697022e)))))) (q (q (q (q (q (w 0xd0c206844b019a 0x37c090807f0ff6 0x115402488eb00c2 0x14434b840f022e) (w 0x6c00084ed004a 0x31ba024c0411146 0xca406688bf0c2a 0x243c51189070d02)) (q (w 0x40038d33008e 0x326c05940618036 0x1a5c51484c700ae 0x63c0bc839880af) (w 0x55c6698067013e 0x1f5c28182b70cee 0x14fc02d80590032 0x400a807919f2))) (q (q (w 0x6ac0a486971452 0x18640ab40158246 0xdc11685c7040a 0x23c48382b70072) (w 0x198c33b86730fae 0x1a5c12780dd0766 0x52403488db0002 0x23ac00a81230356)) (q (w 0x48c0d5814900ae 0x10402488a3004a 0x139434183de802b 0xde27684d1098e) (w 0xe600082ab007d 0x1ac1fa84b90835 0x151c01c83b11342 0x48469983c30ca6)))) (q (q (q (w 0x3ac2068c7f026a 0xd0c01b88eb007f 0x14400380150ff6 0x236c451800109da) (w 0x19a00ac0410092 0x2ec03082f302d6 0x188427b823d0aaa 0x1444878a23120e)) (q (w 0x1e400c800109da 0xde34b81231452 0x19bc33b804d001d 0x288c483890f006e) (w 0x3fc07d894f11d6 0x106a007c00101be 0x151c4d083f51802 0x23ac20681350786))) (q (q (w 0xec4023806b18c2 0xd0c4ed80390cae 0x484699800f0ff6 0x12446d801501be) (w 0x400380411146 0x3e276802500a2 0x1f200ac6830219 0x4d201bc8f700aa)) (q (w 0x3d2020c8f700aa 0x6ac03a814900ae 0x9400784ed0246 0x131c00a84e48093) (w 0xd0c01b801b09da 0x444888049033a 0x3c00d84ed023e 0xce435c810c802b))))) (q (q (q (q (w 0x1f8c15b81a50742 0xbf40f4807b0cc6 0x64c00c813f175a 0x3cc07d807900de) (w 0x13b4000809d01fe 0x48c514801b0022 0xa241d840378d2e 0x20c023839b0742)) (q (w 0x13b40288001000e 0xd0c020834301be 0x37c01b819d0346 0x3c08f8911002a) (w 0x9400d801109da 0x3d4021815a801f 0x1444f84ed00a2 0x6c007850f0a32))) (q (q (w 0x52c05880ee800b 0x188431180a70032 0x2bec09180010076 0x288c4838339121e) (w 0x243a00ac00111d6 0xe8415b87d70052 0x1060008015006f 0xe64019836904e1)) (q (w 0xb5439881a9056e 0xe417988bf0e8e 0x4846998041002a 0x3d40288123000e) (w 0x59400d800109da 0xa43eb40158356 0xbbc487870d0053 0x25c44518001004a)))) (q (q (q (w 0xce007800509da 0x62a01bc0370001 0x30c39881a9056e 0x4003874b0e8e) (w 0x23ac27680510036 0xadc014404182ca 0x243c020836b0732 0x3d401b80010072)) (q (w 0x8140ab402989da 0xac4178822905aa 0xcc014826103be 0x14642878025002a) (w 0x144b888a30002 0xfa00ac00f09da 0xa600080070686 0xa43fd81430029))) (q (q (w 0x14451897111d6 0x3c287851901ea 0x167a002c4ed00a2 0x7fc28a8a8105a6) (w 0x87c000400f8ae6 0x1a5c21b800e802b 0x6dc08e8515004a 0x400d85e3000a)) (q (w 0x2bec1228018800b 0x61a007c5a5000a 0x5c0af8195074e 0x19a42be83e103ee) (w 0x17c408b80190cba 0x6c0088001010a 0x140da811d0a32 0x32d400c40118b4a))))))) (q (q (q (q (q (q (w 0x1fb40c088871962 0x169428c8001001e 0x223441383c1112a 0xbe444580010022) (w 0x3e002830d000a 0x4600781130035 0xe8c09686671785 0x9637682690a02)) (q (w 0x574258813f1515 0x28400c87c909ca 0x1f3c01285550b06 0x47400788850dda) (w 0x1a0c2638005036a 0x222c0088cb90fda 0x141c781ad112a 0x143c008888a801f))) (q (q (w 0x14186800f0a2a 0x1600d80010bc6 0x3e002813d0035 0x2c3ea8a6107f1) (w 0x4ea008c0050036 0x3c2012c01b000a 0x196416c83cb089a 0x7940cd889b05ee)) (q (w 0x140d340298002 0x1f5400880c48067 0x297c057863d0c7e 0xf045868a4103a2) (w 0x60c082866d007a 0x1a0c35b8c9313ba 0xd446c86150002 0x1acc002890301fe)))) (q (q (q (w 0x3b201bc1ab004a 0x4bc06787d507f2 0x1411080010672 0x8c201fc1ab0236) (w 0x60c01b8587007a 0x1acc0d5803f1926 0x9407f87f1001e 0x240c30a80010d7a)) (q (w 0x3e002822111d2 0xbc01bc30d1141 0xd446c800f0ff2 0x88447488fd004a) (w 0x44076400f800a 0x236438687d502c6 0x1acc0d5804f007e 0x1af448180250236))) (q (q (w 0x6c00280a30002 0x460028025006e 0x37c3ea811b144d 0xbc55a801511b2) (w 0x400288fd004a 0x79c0f28011006e 0x9400d8001001e 0x1411088e91206)) (q (w 0x24140498022801f 0x23a44818025001e 0xca007c0050442 0x3e00780118b16) (w 0x12f419d8bdb00c5 0x1c0d280cf160a 0x8e00282210002 0x22407683130289))))) (q (q (q (q (w 0x1a0400d800d000a 0xbe0d5811b0c2a 0x21c0be863d0115 0x1ae409f866d0d52) (w 0x44ee803b133a 0x6ac30a868109a2 0xfc0a580808067 0x6ac08d8363025e)) (q (w 0x14bc0138033006f 0x46c0118003005e 0x35400688fd0d32 0xce00d800509a2) (w 0xc4c093814b14ad 0x46c002808901da 0xf41d9816e807b 0xc45481e7006e))) (q (q (w 0xc3414a80230066 0x3406a88fd004a 0x134423e801b0002 0x8e0028903001e) (w 0x8c022830d0a99 0x134448180250442 0x3e0088005001e 0x12b40a5801d024d)) (q (w 0x262008c0ab094e 0x9bc00b401d94e6 0x20e404a80910296 0x9da00bc6b302b2) (w 0x1624586814d186a 0x116c0768011002e 0x46c35981ab0fc2 0x94496855d13fa)))) (q (q (q (w 0x1a1c002822101fe 0x3c00585af017e 0x1c421540178036 0x1c3f08cbf034a) (w 0x3c00089210012 0xf8c4e240238036 0xc3c01884b10c2e 0xd405f80170046)) (q (w 0x3c00580250b5e 0x14110801b0146 0x1d2c3b7802a802f 0x8bc1a0833b051a) (w 0x33c305870d1436 0x3c4908009056e 0x8e00081e50036 0x52408a8c6508b1))) (q (q (w 0x6f407f85250112 0x116c07680108057 0x3fc08d86b3003a 0xc2008c1bd000a) (w 0xce45f38011061e 0x6f401588e50052 0x5c48c80230fc2 0x2c00480250442)) (q (w 0x1405180ff001e 0x3fc00f40118036 0x1c41fb8418802f 0x43f0801711ca) (w 0xf0400d800f0016 0x13ec58640178502 0x209c48c401d8d0e 0x12dc015809b003a)))))) (q (q (q (q (q (w 0xa0429083c1002e 0x2c00080250022 0x1405180ff001e 0x2e3401240118036) (w 0x3c00880178016 0x6cc00740118036 0xb5c56f401d8036 0x4c0cd84330cae)) (q (w 0x27ec05f82ab03ca 0x1c0b383430346 0x4400580010012 0x3a00fc01b001e) (w 0x88400f801b002e 0xf5421e4017800a 0x38416b87090336 0x17544d0876f01ce))) (q (q (w 0x128c155843f0efa 0x24844fd89eb01b6 0x1c0b383430346 0x4400580010012) (w 0x6c00780050442 0x94186801d002e 0x71c04483b6802f 0x5455a87e101be)) (q (w 0x445680bf11ca 0x1484008800f0016 0x5c012801b061a 0x13843398232803b) (w 0x400c8b0d0c2e 0x5b409286870a42 0x543f084b70a42 0x6c007800b0022)))) (q (q (q (w 0x1a407c4019802e 0x38416b81490406 0x12c55a819b01be 0x71c08d80191232) (w 0x1c00a83430fc2 0x440058001004a 0x3c00e80170a42 0x2e3400d8005005a)) (q (w 0x3c00d800b004a 0x1734197810e8023 0x129434f89f107fe 0x34c38384c317ae) (w 0xc0d280cb07a6 0x1574012847d005e 0x3447b82210002 0x23d4002800711de))) (q (q (w 0x6c00780090022 0x32c2a28596802f 0xd0c0d1803901b6 0x15745b788ef000e) (w 0x23dc00080050442 0x3c0048011001a 0x5d44c740198036 0x352402e8acb06d2)) (q (w 0xcac09f86c902fa 0x1ae401d869d0d52 0x4400688f70002 0x46c00d800f0012) (w 0x185434081ab004a 0x1dc0aa824c803b 0x52c05480ed131e 0x3c0028363025e))))) (q (q (q (q (w 0x46c00d8011001a 0x9c00e81ab004a 0x14bc03289fd0006 0x157434c801702de) (w 0x11f40d580250236 0x3447b82210032 0x2400888f5000a 0x80200bc01b001e)) (q (w 0x30e4036877307a2 0xadc0d2822f07a6 0x9419c803d0006 0x6423e81ab0aba) (w 0x23bc00688f70442 0x5ec00081e50022 0x6c0078009000a 0x4c22b8a04803b))) (q (q (w 0x1574000801d1136 0x3447b80050442 0x3c00d80090022 0x16f416e8a948027) (w 0x3447b800716c2 0x6c00780090022 0x34c200ec00103ca 0xd0400e85970726)) (q (w 0x5c47680130052 0x8842ae8b6f0032 0x23d400688f7000a 0x6c00780090022) (w 0x5ec4b788368027 0x24375858b000a 0x22fa00bc01b001e 0x77c0f1833918b6)))) (q (q (q (w 0x1c3464285550316 0x9b406380b5056e 0x5840db88ef000e 0x2400280110002) (w 0x1e00d86eb001e 0x276c5a580e71a79 0x1aec32c8655098a 0x24008840f0266)) (q (w 0x16c200cc01b001e 0x5400180190aaa 0x1400b80cd000e 0x23d400688f70002) (w 0x6c00780090022 0xa62003c0130b16 0x5455a800301be 0x140bd896f00a6))) (q (q (w 0x240088001004a 0x1e5200ac01b001e 0xc2de8b4f096e 0x54207870d19ce) (w 0x1bac00388ed03ca 0x1434c80130b16 0x2400888f50002 0xa52001c01b001e)) (q (w 0xc0028025061a 0x6c2f1801b0022 0xe4d880018002 0x2782002c9330c5d) (w 0x40e940078002 0x3c147813a801f 0x414740118002 0x1c14788928027))))))))) (q (q (q (q (w 0x5ca008c0110002 0x455440158002 0x19843348116802f 0x3dc0954019829e) (w 0x47428c80fd0356 0x19a40cc401b8002 0x133c303855302be 0x640fd82fb0326)) (q (w 0x1fb4606855509fe 0x221c08e85a50036 0x400885f70a32 0xd8401081388033) (w 0x430a85f701fa 0x2c0c25e80048037 0x160d1814113d6 0x6c0ee870d00bd))) (q (q (w 0x221406480050fda 0x642f1888f0212 0xc00b88931102 0x40ed40059112) (w 0x13b409d4005800a 0x440744019800a 0x160038019000a 0x4da00cc00101ed)) (q (w 0x407e401b8002 0x60008d0a803b 0x7e00b8005012d 0x7c08180071125) (w 0x23ca002c0050022 0x4c002401f833e 0x22240078886800b 0x74095400f8026)))) (q (q (q (w 0x6628c811d0032 0x28dc4428a5f01c9 0x143f681ab0032 0x204419e862e8033) (w 0x303425e859b0abe 0x152c0d18b0301b6 0x2204001888d0032 0x3e002800f00a2)) (q (w 0x222c00785e30005 0x54009887f1126 0x224a000c0070002 0x400b800b0026) (w 0xb2400982848017 0xc1c00588f309da 0x344000c0070002 0x42c58017034e))) (q (q (w 0x13b4009813a8017 0x2cac16d400f8016 0x2c00b84ed0002 0x7a000c007001e) (w 0x2e008800113c6 0x246c2f480090211 0x1400580030002 0x6000892b0026)) (w 0x4006801b1251 0x400689010022 0x1c00583070022 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3956,(R u1 Z3 1),(R u1 Z3 1)⟩,Z932,Z1787,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z178 76),(R Z4051 u27 27),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z500 76),Z4130,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 Z1368 92),Z2219,Z3322⟩,⟨(R Z722 u110 110),Z1592,Z2425,Z3668⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1852,Z2796⟩,⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R u120 Z2043 120),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z547 76),(R Z4158 u62 62),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1449 21),(R u76 Z2262 76),Z3425⟩,⟨Z792,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2484 u110 110),Z3814⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1045 21),(R u101 Z1889 101),(R u120 Z2904 120)⟩,⟨⟨Z402,Z4087,Z402,Z402⟩,(R u120 Z1217 120),(R u57 Z2074 57),Z3227⟩,⟨(R u76 Z606 76),Z1511,(R Z2325 u110 110),Z3500⟩,⟨(R u76 Z816 76),Z1712,Z2589,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u37 Z1913 37),(R u121 Z2932 121)⟩,⟨⟨Z465,Z4109,Z465,Z465⟩,(R u121 Z1274 121),(R Z2164 u110 110),(R u120 Z3295 120)⟩,⟨(R u79 Z660 79),Z1545,Z2394,Z3602⟩,⟨Z896,Z1754,(R u51 Z2655 51),(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3981,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u51 Z943 51),Z1813,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z185 76),(R Z4055 u27 27),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u121 Z2981 121)⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,(R u92 Z1421 92),Z2250,Z3327⟩,⟨(R u79 Z760 79),(R u79 Z1598 79),Z2429,Z3692⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1011 u28 28) u148 148),Z1866,(R u51 Z2824 51)⟩,⟨⟨(R u79 Z334 79),Z4074,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1182,Z2048,(R u121 Z3138 121)⟩,⟨⟨Z554,(R Z4165 u62 62),Z554,Z554⟩,(R u21 Z1458 21),(R u76 Z2267 76),Z3445⟩,⟨(R (R Z799 u12 12) u15 15),(R u92 Z1643 92),Z2488,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4019,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u101 Z1894 101),(R u120 Z2909 120)⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,Z1222,(R u121 Z2096 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z613 76),(R Z1522 u62 62),Z2340,Z3519⟩,⟨(R u76 Z822 76),Z1727,Z2593,(R Z3902 u27 27)⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,Z1293,(R Z2168 u110 110),Z3302⟩,⟨Z683,Z1553,Z2409,Z3608⟩,⟨Z901,Z1760,Z2662,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3985 u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,Z968,Z1819,Z2753⟩,⟨⟨Z284,(R Z4060 u27 27),Z284,Z284⟩,(R u21 Z1143 21),Z2016,(R u121 Z3029 121)⟩,⟨⟨(R (R (R Z537 u12 12) u15 15) u27 27),Z4140,(R (R (R Z537 u12 12) u15 15) u27 27),(R (R (R Z537 u12 12) u15 15) u27 27)⟩,(R u92 (R u76 Z1430 76) 92),Z2254,Z3357⟩,⟨(R u79 Z771 79),Z1608,Z2444,Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1016,Z1870,(R u120 Z2841 120)⟩,⟨⟨(R u79 Z346 79),Z4079,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1193,(R u120 Z2053 120),(R Z3205 u110 110)⟩,⟨Z558,(R u85 Z1481 85),Z2276,Z3470⟩,⟨(R u79 Z807 79),(R u37 (R u1 Z1666 1) 37),Z2551,Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨(R Z429 u137 137),(R Z4100 u62 62),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1228 120),Z2117,Z3260⟩,⟨(R (R Z642 u5 5) u15 15),Z1530,(R Z2353 u62 62),Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),Z1734,(R (R (R u51 Z2615 51) u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨Z160,Z4041,Z160,Z160⟩,(R u21 Z1085 21),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨(R Z481 u12 12),Z4119,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3307 120)⟩,⟨(R Z692 u142 142),(R u79 Z1582 79),Z2414,Z3637⟩,⟨Z908,Z1770,(R u120 Z2685 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z985 u115 115),(R (R Z1842 u44 44) u164 164),(R u120 Z2792 120)⟩,⟨⟨Z289,Z4065,Z289,Z289⟩,(R u85 Z1159 85),Z2029,Z3052⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4146 u62 62),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u92 (R u76 Z1437 76) 92),(R u76 Z2258 76),Z3415⟩,⟨(R u79 Z775 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4011,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1026 92),(R u37 Z1878 37),(R u120 Z2888 120)⟩,⟨⟨(R Z378 u136 136),Z4083,(R Z378 u136 136),(R Z378 u136 136)⟩,(R Z1206 u56 56),Z2059,(R Z3209 u110 110)⟩,⟨(R u92 (R u76 Z599 76) 92),Z1500,(R u37 Z2287 37),Z3488⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2566 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3291⟩,⟨(R u79 Z648 79),Z1540,Z2385,Z3557⟩,⟨(R u85 (R u65 Z873 65) 85),Z1750,Z2647,Z3910⟩⟩,⟨⟨⟨Z173,Z4047,Z173,Z173⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨⟨Z492,Z4124,Z492,Z492⟩,(R u92 Z1325 92),Z2201,Z3318⟩,⟨Z718,(R u79 Z1587 79),(R u79 Z2418 79),Z3661⟩,⟨Z925,Z1774,(R u120 Z2691 120),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,Z933,Z1796,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z180,(R Z4052 u27 27),Z180,Z180⟩,Z1128,(R u101 Z1995 101),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z501 76),(R Z4131 u62 62),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 Z1372 92),Z2220,Z3323⟩,⟨(R Z723 u110 110),(R u79 Z1595 79),(R u79 Z2426 79),Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,Z995,Z1854,Z2797⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4070,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1170 85),(R u120 Z2045 120),(R Z3129 u62 62)⟩,⟨⟨(R u76 Z548 76),(R Z4159 u62 62),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1452 21),Z2263,Z3427⟩,⟨Z793,(R u92 Z1633 92),(R Z2485 u110 110),Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u101 Z1890 101),(R u120 Z2906 120)⟩,⟨⟨Z403,Z4088,Z403,Z403⟩,(R u120 Z1218 120),(R u57 Z2076 57),Z3231⟩,⟨(R u92 (R u76 Z607 76) 92),Z1512,Z2330,Z3501⟩,⟨Z817,Z1723,Z2590,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u121 Z2933 121)⟩,⟨⟨Z466,Z4111,Z466,Z466⟩,(R u121 Z1277 121),(R Z2165 u110 110),(R u120 Z3298 120)⟩,⟨(R Z669 u69 69),Z1546,Z2399,Z3603⟩,⟨Z897,Z1755,(R u51 Z2656 51),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3982,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u51 Z946 51),(R Z1814 u115 115),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z186,(R Z4056 u27 27),Z186,Z186⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u121 Z2982 121)⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,(R u92 (R u76 Z1423 76) 92),Z2251,Z3328⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),Z2435,Z3694⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u148 148),Z1867,Z2826⟩,⟨⟨(R u79 Z335 79),Z4076,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1187,(R u120 Z2049 120),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z555 79),Z4166,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1462 21),(R u76 Z2268 76),Z3446⟩,⟨(R u79 (R u76 Z804 76) 79),(R u92 Z1651 92),(R u57 (R u51 Z2490 51) 57),Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1053 21),(R u101 Z1895 101),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1223 120),(R u121 Z2100 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z618,(R Z1524 u62 62),Z2342,Z3521⟩,⟨Z830,Z1728,(R u51 Z2600 51),Z3903⟩⟩,⟨⟨⟨Z151,Z4038,Z151,Z151⟩,(R u21 Z1081 21),(R Z1957 u110 110),(R u121 Z2937 121)⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,Z1294,(R Z2169 u110 110),(R u120 Z3304 120)⟩,⟨Z684,Z1557,Z2411,Z3613⟩,⟨Z903,Z1761,Z2663,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3986 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,Z1821,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z286,(R Z4062 u27 27),Z286,Z286⟩,(R u21 Z1144 21),Z2020,(R u121 Z3037 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4142,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u92 (R u76 Z1432 76) 92),Z2255,Z3359⟩,⟨(R u79 Z772 79),Z1609,Z2450,Z3747⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4006,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1020 92),(R u37 Z1873 37),(R u120 Z2842 120)⟩,⟨⟨(R Z349 u69 69),Z4080,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1194,(R u120 Z2054 120),Z3206⟩,⟨(R u76 Z593 76),(R u85 Z1487 85),(R u37 Z2278 37),Z3471⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,Z2122,Z3261⟩,⟨(R (R Z644 u5 5) u15 15),Z1533,(R Z2354 u62 62),Z3548⟩,⟨(R u21 (R u1 Z849 1) 21),Z1735,(R (R (R u51 Z2616 51) u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4042,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z486 76),Z4121,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3310 120)⟩,⟨(R Z695 u142 142),Z1583,(R u79 Z2415 79),Z3639⟩,⟨Z920,(R u51 Z1771 51),(R u120 Z2686 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z988 u115 115),(R (R Z1843 u44 44) u164 164),(R u120 Z2793 120)⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,(R u85 Z1166 85),(R Z2034 u56 56),Z3099⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4147,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u92 (R u76 Z1439 76) 92),(R u76 Z2259 76),Z3420⟩,⟨(R u79 Z776 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1030 92),(R u37 Z1879 37),(R u120 Z2896 120)⟩,⟨⟨Z389,Z4084,Z389,Z389⟩,Z1214,Z2064,(R Z3210 u110 110)⟩,⟨(R u92 (R u76 Z601 76) 92),Z1501,(R Z2299 u173 173),Z3491⟩,⟨(R u79 Z813 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3871⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4029,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z450 65),Z4105,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1256 u27 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3292 120)⟩,⟨Z654,Z1541,Z2387,Z3560⟩,⟨(R u85 (R u65 Z875 65) 85),Z1751,(R u51 Z2649 51),Z3912⟩⟩,⟨⟨⟨Z174,(R Z4048 u62 62),Z174,Z174⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z496 76),Z4125,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1328 92),Z2214,Z3319⟩,⟨(R Z719 u110 110),Z1588,Z2420,Z3663⟩,⟨Z929,(R u51 Z1775 51),(R u120 Z2692 120),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3959 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,Z936,Z1800,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z182 76),(R Z4053 u27 27),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1129,(R u101 Z1996 101),(R u121 Z2979 121)⟩,⟨⟨Z502,Z4132,Z502,Z502⟩,Z1384,Z2221,Z3325⟩,⟨(R u79 Z754 79),(R u79 Z1596 79),(R u79 Z2427 79),Z3689⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,Z1855,Z2806⟩,⟨⟨(R u79 Z331 79),Z4071,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1171 85),Z2046,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z550 79),Z4160,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1455 21),(R u76 Z2264 76),Z3428⟩,⟨Z797,(R u92 Z1637 92),Z2486,Z3817⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,(R u21 Z1049 21),(R u101 Z1891 101),(R u120 Z2907 120)⟩,⟨⟨Z404,Z4092,Z404,Z404⟩,Z1220,(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z610 76) 92),Z1514,Z2333,Z3505⟩,⟨Z818,Z1724,Z2591,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4035,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2934 121)⟩,⟨⟨Z469,(R Z4112 u62 62),Z469,Z469⟩,(R u121 Z1280 121),(R Z2166 u110 110),(R u120 Z3299 120)⟩,⟨Z671,Z1547,(R Z2406 u15 15),Z3604⟩,⟨Z898,Z1756,(R u51 Z2657 51),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z957 u27 27),(R Z1817 u115 115),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z187 76),(R Z4057 u27 27),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u121 Z3026 121)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R u92 (R u76 Z1426 76) 92),Z2252,Z3351⟩,⟨(R u79 Z764 79),Z1601,Z2437,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4000,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1014 u28 28) u148 148),Z1868,(R Z2830 u56 56)⟩,⟨⟨(R u79 Z343 79),(R Z4077 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1188,Z2050,(R u121 Z3144 121)⟩,⟨⟨(R u79 Z556 79),(R Z4167 u62 62),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1470 u157 157),(R u76 Z2269 76),Z3449⟩,⟨(R u79 Z805 79),Z1656,(R Z2537 u115 115),Z3822⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R u120 Z2911 120)⟩,⟨⟨(R u1 Z414 1),Z4098,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1224 120),(R u121 Z2102 121),Z3258⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1525 u62 62),Z2344,Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,(R u51 Z2606 51),Z3904⟩⟩,⟨⟨⟨Z153,Z4039,Z153,Z153⟩,(R u21 Z1082 21),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z479,Z4116,Z479,Z479⟩,Z1296,Z2170,(R u120 Z3305 120)⟩,⟨Z687,Z1562,(R u79 Z2412 79),Z3632⟩,⟨Z904,Z1763,Z2667,(R Z3945 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,Z979,Z1822,(R u120 Z2790 120)⟩,⟨⟨Z287,(R (R Z4063 u27 27) u62 62),Z287,Z287⟩,(R u85 Z1156 85),Z2022,(R u121 Z3038 121)⟩,⟨⟨(R u76 Z541 76),Z4143,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u92 (R u76 Z1434 76) 92),(R u76 Z2256 76),Z3384⟩,⟨(R u79 Z773 79),Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4007,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1021,(R u37 Z1874 37),(R Z2858 u115 115)⟩,⟨⟨Z372,Z4081,Z372,Z372⟩,Z1196,(R u120 Z2056 120),(R Z3207 u110 110)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u85 Z1493 85),(R u37 Z2281 37),Z3472⟩,⟨(R u79 (R u76 Z809 76) 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4025,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),Z1905,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4102,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2124,Z3262⟩,⟨(R u79 Z645 79),Z1536,Z2382,Z3550⟩,⟨(R u85 (R u65 Z862 65) 85),Z1737,(R (R (R u51 Z2618 51) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4044,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z489 76),(R Z4122 u62 62),(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3313⟩,⟨Z702,(R u79 Z1585 79),Z2416,Z3641⟩,⟨Z922,Z1772,Z2689,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R (R Z1844 u44 44) u164 164),(R u120 Z2794 120)⟩,⟨⟨Z291,Z4067,Z291,Z291⟩,(R u85 Z1167 85),(R Z2035 u56 56),Z3105⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4156,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u92 (R u76 Z1440 76) 92),Z2260,Z3422⟩,⟨Z777,(R (R Z1630 u64 64) u160 160),(R Z2482 u110 110),Z3811⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4013 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1033 92),(R u37 Z1882 37),(R u120 Z2902 120)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R u120 Z1215 120),(R u57 Z2067 57),Z3211⟩,⟨(R u92 (R u76 Z603 76) 92),Z1503,(R u101 Z2317 101),Z3495⟩,⟨(R u76 Z814 76),(R u101 (R u65 Z1703 65) 101),Z2586,Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u37 Z1910 37),(R u121 Z2930 121)⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,(R u121 Z1265 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3293⟩,⟨(R u79 Z656 79),Z1542,Z2388,Z3598⟩,⟨Z883,Z1752,(R u51 Z2650 51),Z3913⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4049,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z497 76),Z4127,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1331,Z2217,Z3320⟩,⟨(R Z720 u110 110),(R u79 Z1589 79),(R u79 Z2421 79),Z3665⟩,⟨Z930,(R u51 Z1782 51),(R Z2697 u115 115),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3960,(R u1 Z7 1),(R u1 Z7 1)⟩,Z942,Z1809,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z184 76),(R Z4054 u27 27),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u121 Z2980 121)⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,Z1393,Z2222,Z3326⟩,⟨(R u79 Z759 79),Z1597,(R u79 Z2428 79),Z3690⟩⟩,⟨⟨⟨Z35,Z3997,Z35,Z35⟩,(R (R Z1010 u28 28) u148 148),Z1865,(R u51 Z2823 51)⟩,⟨⟨Z332,Z4073,Z332,Z332⟩,Z1180,(R u120 Z2047 120),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z551 79),Z4161,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1456 21),(R u76 Z2265 76),Z3430⟩,⟨(R (R Z798 u12 12) u15 15),(R u92 Z1639 92),(R Z2487 u110 110),Z3818⟩⟩,⟨⟨⟨Z88,(R Z4018 u27 27),Z88,Z88⟩,(R u21 Z1050 21),(R u101 Z1892 101),(R u120 Z2908 120)⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,(R u120 Z1221 120),(R u121 Z2093 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z611 76) 92),Z1517,Z2336,Z3517⟩,⟨(R u76 Z821 76),Z1726,Z2592,Z3901⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,(R u21 Z1079 21),(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨⟨Z476,Z4113,Z476,Z476⟩,Z1288,Z2167,(R u120 Z3301 120)⟩,⟨Z674,Z1548,(R Z2408 u15 15),Z3606⟩,⟨Z899,Z1758,Z2661,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3984,(R u1 Z15 1),(R u1 Z15 1)⟩,Z967,Z1818,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z190,(R Z4059 u27 27),Z190,Z190⟩,(R u21 Z1142 21),Z2011,(R u121 Z3028 121)⟩,⟨⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R Z4139 u62 62),(R (R (R Z533 u12 12) u15 15) u27 27),(R (R (R Z533 u12 12) u15 15) u27 27)⟩,(R u92 (R u76 Z1428 76) 92),(R u76 Z2253 76),Z3352⟩,⟨(R u79 Z766 79),Z1606,Z2439,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4001,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1015 u28 28) u148 148),Z1869,(R u120 Z2840 120)⟩,⟨⟨(R u79 Z344 79),Z4078,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1190,(R u120 Z2051 120),Z3199⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),Z2270,Z3469⟩,⟨(R u79 Z806 79),Z1659,Z2541,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z420 1),(R Z4099 u62 62),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1227 120),(R u121 Z2106 121),Z3259⟩,⟨(R (R Z640 u5 5) u15 15),Z1529,Z2347,Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R u51 Z2613 51),Z3905⟩⟩,⟨⟨⟨Z157,Z4040,Z157,Z157⟩,(R u21 Z1083 21),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨(R Z480 u12 12),Z4118,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1305,Z2188,Z3306⟩,⟨Z690,(R (R Z1574 u15 15) u27 27),Z2413,Z3635⟩,⟨Z906,Z1765,(R u120 Z2684 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z984 u115 115),(R (R Z1839 u44 44) u164 164),(R u120 Z2791 120)⟩,⟨⟨Z288,(R Z4064 u27 27),Z288,Z288⟩,(R u85 Z1157 85),Z2026,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z542 76),Z4145,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u92 (R u76 Z1436 76) 92),Z2257,Z3412⟩,⟨(R u79 Z774 79),Z1620,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,(R u37 Z1875 37),(R u120 Z2887 120)⟩,⟨⟨(R Z375 u136 136),Z4082,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1199,(R u120 Z2057 120),(R Z3208 u110 110)⟩,⟨(R u92 (R u76 Z597 76) 92),Z1496,(R u37 Z2284 37),Z3475⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),Z2135,Z3263⟩,⟨(R u79 Z647 79),Z1539,Z2383,Z3551⟩,⟨(R u85 (R u65 Z868 65) 85),Z1749,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4045,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨Z705,Z1586,(R u79 Z2417 79),Z3649⟩,⟨Z924,(R u51 Z1773 51),(R u120 Z2690 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1847,(R u120 Z2795 120)⟩,⟨⟨Z293,Z4068,Z293,Z293⟩,(R u85 Z1168 85),Z2042,(R u57 Z3117 57)⟩,⟨⟨(R u76 Z546 76),Z4157,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u92 Z1442 92),Z2261,Z3424⟩,⟨Z791,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2483 u110 110),Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4014 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R u120 Z2903 120)⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,Z1216,(R u57 Z2070 57),Z3226⟩,⟨(R u92 (R u76 Z605 76) 92),Z1506,(R u101 Z2320 101),Z3496⟩,⟨(R u76 Z815 76),(R u101 (R u65 Z1704 65) 101),Z2588,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R u121 Z2931 121)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,(R u121 Z1271 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3294⟩,⟨(R u79 Z657 79),Z1544,Z2390,Z3601⟩,⟨Z894,Z1753,(R u51 Z2651 51),Z3915⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4050 u27 27),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z498 76),Z4128,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1339,Z2218,Z3321⟩,⟨(R Z721 u110 110),(R u79 Z1591 79),(R u79 Z2424 79),Z3666⟩,⟨Z931,(R u51 Z1785 51),Z2700,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
