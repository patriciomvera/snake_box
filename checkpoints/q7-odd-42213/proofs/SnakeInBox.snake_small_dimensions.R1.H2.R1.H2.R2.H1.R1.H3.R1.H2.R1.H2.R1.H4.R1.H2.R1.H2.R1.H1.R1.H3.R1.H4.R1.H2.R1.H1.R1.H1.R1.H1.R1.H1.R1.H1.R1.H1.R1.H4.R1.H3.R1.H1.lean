import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2675446 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550856883) (lf 132506789388457) (lf 105565330604086)) (node (lf 954846693886673028) (lf 4362592287) (lf 2023635) (lf 954846693886673028)) (node (lf 55528088969221) (lf 5436465223) (lf 3326217) (lf 55528088969221)) (node (lf 7315365933) (lf 12839492374438441861196) (lf 3228003) (lf 7315365933))) (node (node (lf 2617319431) (lf 34088551858214) (lf 132507057823917) (lf 117661971955796)) (node (lf 100615985504407) (lf 35738356162593) (lf 16577781975) (lf 100615985504407)) (node (lf 56628003282983) (lf 16174948557) (lf 3326247) (lf 56628003282983)) (node (lf 4228243471) (lf 12913153246644708950046) (lf 100065222246416) (lf 4228243471))) (node (node (lf 9740061023700435124228) (lf 4501284810151336230938) (lf 131407143362735) (lf 131956831289446)) (node (lf 720660063086346376) (lf 46734412128261) (lf 68727664902236) (lf 720660063086346376)) (node (lf 819750800968704134) (lf 9003002017000365523092) (lf 3326269) (lf 819750800968704134)) (node (lf 62125695672361) (lf 55531981545509) (lf 1474612) (lf 62125695672361))) (node (node (lf 7674566190327676371080) (lf 11658900734477227950124) (lf 9445818464106941382832) (lf 7674566190327676371080)) (node (lf 35736342700049) (lf 647245) (lf 1157563659344281824) (lf 35736342700049)) (node (lf 1044931881915957384) (lf 2040033) (lf 3293515) (lf 1044931881915957384)) (node (lf 132503030833297) (lf 60480052543558) (lf 117658348077086) (lf 132503030833297)))) (node (node (node (lf 1106053) (lf 4026966066) (lf 1941613) (lf 125356540198966)) (node (lf 47830433718291) (lf 4228243487) (lf 2056371) (lf 47830433718291)) (node (lf 10773348923201055662084) (lf 909391) (lf 3227927) (lf 10773348923201055662084)) (node (lf 15906250925) (lf 794715) (lf 3195245) (lf 15906250925))) (node (node (lf 4765048839) (lf 855784546461073558) (lf 139104127590573) (lf 131955623329876)) (node (lf 118209782145171) (lf 35738289045536) (lf 1153058410315284712) (lf 118209782145171)) (node (lf 30239724199943) (lf 1728595) (lf 3260715) (lf 30239724199943)) (node (lf 12819243183) (lf 6510223393) (lf 1245208) (lf 12819243183))) (node (node (lf 11342520453) (lf 16845889723) (lf 131407076245678) (lf 11342520453)) (node (lf 119857371898002) (lf 15369609413) (lf 9445872513900345131196) (lf 119857371898002)) (node (lf 26940786663461) (lf 1108003719927611542) (lf 3178821) (lf 26940786663461)) (node (lf 62125695639569) (lf 55531914428452) (lf 1753174) (lf 62125695639569))) (node (node (lf 5570224147) (lf 139100906021045) (lf 1007667) (lf 5570224147)) (node (lf 10625756967207516225552) (lf 1794253) (lf 3162371) (lf 10625756967207516225552)) (node (lf 483375) (lf 761947) (lf 3277139) (lf 483375)) (node (lf 132504104607889) (lf 9076870068535266394310) (lf 131951999451166) (lf 132504104607889)))) (node (node (node (lf 2483101701) (lf 1098981675319574692) (lf 68727060930637) (lf 116561118134336)) (node (lf 30238247673863) (lf 106115691372719) (lf 9224480056518695862450) (lf 30238247673863)) (node (lf 125906229469349) (lf 1712209) (lf 3326241) (lf 125906229469349)) (node (lf 15906349229) (lf 794703) (lf 3285391) (lf 15906349229))) (node (node (lf 11208417415) (lf 1107989974220062870) (lf 62129856897071) (lf 126458199326806)) (node (lf 1253401) (lf 869299194305052832) (lf 8389615675) (lf 1253401)) (node (lf 10847144907794660253702) (lf 12470404365078758055954) (lf 3211569) (lf 10847144907794660253702)) (node (lf 16040583343) (lf 1153045214430625952) (lf 117657945423896) (lf 16040583343))) (node (node (lf 1206988890464952324) (lf 68723839311931) (lf 62129789829200) (lf 1206988890464952324)) (node (lf 88521357615255) (lf 56630687883271) (lf 9445872510601273245884) (lf 88521357615255)) (node (lf 26391030841380) (lf 1843415) (lf 3211591) (lf 26391030841380)) (node (lf 91882494649641645491191824) (lf 8707908163813707907236) (lf 1966192) (lf 91882494649641645491191824))) (node (node (lf 14161191059) (lf 139100905971885) (lf 67076786634802) (lf 14161191059)) (node (lf 123708011454617) (lf 6241787981) (lf 3252619) (lf 123708011454617)) (node (lf 1532079) (lf 1810525) (lf 3244381) (lf 1532079)) (node (lf 3557187603) (lf 9076870067985174806694) (lf 123156577386536) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 1098981675319459988) (lf 13429734148748914294828) (lf 126456722931776)) (node (lf 47832446984199) (lf 105015642808479) (lf 16980549813) (lf 47832446984199)) (node (lf 810742502202318980) (lf 53331750395921) (lf 3211559) (lf 810742502202318980)) (node (lf 7449485359) (lf 745503) (lf 3187075) (lf 7449485359))) (node (node (lf 22541666164743) (lf 4094124083) (lf 7449927727) (lf 125359358771296)) (node (lf 17593863946248) (lf 1153027620231053472) (lf 16980598971) (lf 17593863946248)) (node (lf 100616656707719) (lf 50583239802948) (lf 3309875) (lf 100616656707719)) (node (lf 62126769446959) (lf 15504023779) (lf 136349643374616) (lf 62126769446959))) (node (node (lf 87420906365063) (lf 68723839311917) (lf 141303419363565) (lf 87420906365063)) (node (lf 18144022437905) (lf 15503909063) (lf 8188182590) (lf 18144022437905)) (node (lf 792726454291169416) (lf 1761433) (lf 3162443) (lf 792726454291169416)) (node (lf 132503030849681) (lf 1892455) (lf 98966650126366) (lf 132503030849681))) (node (node (lf 117110136283283) (lf 4362592315) (lf 2007251) (lf 117110136283283)) (node (lf 29140078370853) (lf 7315628109) (lf 3326211) (lf 29140078370853)) (node (lf 4094042157) (lf 53332555767885) (lf 3293535) (lf 4094042157)) (node (lf 11289668611578937106450) (lf 16175145191) (lf 116560312827956) (lf 11289668611578937106450))))) (node (node (node (node (lf 155653) (lf 12282388627) (lf 136904835899561) (lf 116560447045686)) (node (lf 1237015) (lf 4228341815) (lf 2023603) (lf 1237015)) (node (lf 29140078338053) (lf 663631) (lf 3178765) (lf 29140078338053)) (node (lf 11879686309) (lf 12839492372788973043788) (lf 3309923) (lf 11879686309))) (node (node (lf 4764803079) (lf 34088551858198) (lf 139104396091565) (lf 123159530176596)) (node (lf 100615582834823) (lf 35738221944865) (lf 16577781943) (lf 100615582834823)) (node (lf 30239321546759) (lf 16175079633) (lf 3162411) (lf 30239321546759)) (node (lf 7449600047) (lf 1843297) (lf 116557896908816) (lf 7449600047))) (node (node (lf 9731907719) (lf 12819341499) (lf 131957436235982) (lf 138553901154406)) (node (lf 1270064574955216914) (lf 55531042021381) (lf 68727664902204) (lf 1270064574955216914)) (node (lf 1035923583082487942) (lf 1761367) (lf 3211583) (lf 1035923583082487942)) (node (lf 62126769446957) (lf 59930162274341) (lf 1490998) (lf 62126769446957))) (node (node (lf 7674638256168252850316) (lf 11658900736126696718380) (lf 9445818463007429755056) (lf 7674638256168252850316)) (node (lf 53328528744465) (lf 745551) (lf 1157563659344150720) (lf 53328528744465)) (node (lf 1044931881915941000) (lf 1843353) (lf 3342667) (lf 1044931881915941000)) (node (lf 106114751733905) (lf 60480052543526) (lf 123155906297886) (lf 106114751733905)))) (node (node (node (lf 1204359) (lf 3557179428) (lf 68727060930661) (lf 126456051843126)) (node (lf 17044108140551) (lf 96111964126363120197550110) (lf 1859795) (lf 17044108140551)) (node (lf 10773348927599370608644) (lf 16040730831) (lf 3277079) (lf 10773348927599370608644)) (node (lf 12684992677) (lf 6510305311) (lf 3309933) (lf 12684992677))) (node (node (lf 10134560903) (lf 1107989974220161190) (lf 1080994217999302828) (lf 138552693194836)) (node (lf 100615985488007) (lf 35738154827808) (lf 2056315) (lf 100615985488007)) (node (lf 56628540203047) (lf 5839167571) (lf 3309867) (lf 56628540203047)) (node (lf 12819226791) (lf 53332555735073) (lf 86871619387416) (lf 12819226791))) (node (node (lf 10268844169) (lf 9224227824150620029082) (lf 1974385) (lf 10268844169)) (node (lf 119859250946194) (lf 15369543813) (lf 9445872513900345000124) (lf 119859250946194)) (node (lf 22542605918217) (lf 15101255893) (lf 3227973) (lf 22542605918217)) (node (lf 62126769446929) (lf 59380406452260) (lf 1835104) (lf 62126769446929))) (node (node (lf 369322658980085779) (lf 106115557138605) (lf 811091) (lf 369322658980085779)) (node (lf 106113677910169) (lf 14631420108) (lf 3187075) (lf 106113677910169)) (node (lf 163831125229612) (lf 8255152219) (lf 3293523) (lf 163831125229612)) (node (lf 1466419) (lf 9076870068535266394278) (lf 138549069316126) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 1098981675319574676) (lf 68727060930605) (lf 117660629778496)) (node (lf 47830433718279) (lf 106115691372703) (lf 16712114357) (lf 47830433718279)) (node (lf 125905424130181) (lf 62128917192783) (lf 3178789) (lf 125905424130181)) (node (lf 1433647) (lf 6510207007) (lf 3309935) (lf 1433647))) (node (node (lf 13355901063) (lf 9076653868811560468630) (lf 7584211023) (lf 131955757547606)) (node (lf 18143619768329) (lf 1153027620231151792) (lf 1007707) (lf 18143619768329)) (node (lf 10847144912193109417990) (lf 14698602707) (lf 3260721) (lf 10847144912193109417990)) (node (lf 1450033) (lf 1859683) (lf 123155503644696) (lf 1450033))) (node (node (lf 1207006484530044932) (lf 68723570860085) (lf 62129789829168) (lf 1207006484530044932)) (node (lf 720663361889681550) (lf 1468220762757849094) (lf 1007727) (lf 720663361889681550)) (node (lf 22542538801160) (lf 16711950551) (lf 3227975) (lf 22542538801160)) (node (lf 106114751783081) (lf 9003056068993060733092) (lf 2031736) (lf 106114751783081))) (node (node (lf 14161207443) (lf 1135012671898730668) (lf 2023669) (lf 14161207443)) (node (lf 1008894837821472912) (lf 7315529805) (lf 3260675) (lf 1008894837821472912)) (node (lf 12483674284) (lf 53332555817045) (lf 3277149) (lf 12483674284)) (node (lf 3959873587) (lf 132506789404901) (lf 138549740404776) (lf 3959873587)))) (node (node (node (lf 11074183301) (lf 1499191) (lf 13429788193594314162220) (lf 131954281152576)) (node (lf 84023517546408279781031942) (lf 864796144299262110) (lf 16443547829) (lf 84023517546408279781031942)) (node (lf 1026915284316102788) (lf 62128917192721) (lf 3227943) (lf 1026915284316102788)) (node (lf 4228243495) (lf 712783) (lf 3219847) (lf 4228243495))) (node (node (lf 13745036271621) (lf 8254890043) (lf 13503521126143398363182) (lf 126458870415456)) (node (lf 2147688456) (lf 1153027620096835744) (lf 2072701) (lf 2147688456)) (node (lf 127005875314855) (lf 6174711890) (lf 3178813) (lf 127005875314855)) (node (lf 62125695688721) (lf 1876069) (lf 138548666662936) (lf 62125695688721))) (node (node (lf 96217938927759) (lf 68723570810925) (lf 9445818464107210014896) (lf 96217938927759)) (node (lf 35736342749209) (lf 15503777927) (lf 141304224686273) (lf 35736342749209)) (node (lf 1044931881915957412) (lf 16711868569) (lf 3195211) (lf 1044931881915957412)) (node (lf 106114751766697) (lf 61029808365607) (lf 100066161770526) (lf 106114751766697))) (node (node (lf 99516071190661) (lf 35738356211759) (lf 2007219) (lf 99516071190661)) (node (lf 55528357437477) (lf 6241755149) (lf 3350935) (lf 55528357437477)) (node (lf 7315267629) (lf 68725987057749) (lf 3318163) (lf 7315267629)) (node (lf 12282405043) (lf 132506789404841) (lf 123157382692916) (lf 12282405043))))) (node (node (node (node (lf 155655) (lf 1482805) (lf 15638241449) (lf 117659958689846)) (node (lf 17044108140563) (lf 4228309039) (lf 2056419) (lf 17044108140563)) (node (lf 55528894341157) (lf 7449747535) (lf 3195149) (lf 55528894341157)) (node (lf 12685025453) (lf 139103322218701) (lf 3342691) (lf 12685025453))) (node (node (lf 2617434119) (lf 30239925518358) (lf 132507057627309) (lf 125358553464916)) (node (lf 118209782161559) (lf 35738289143856) (lf 16577650871) (lf 118209782161559)) (node (lf 56628540153895) (lf 15101206673) (lf 3195179) (lf 56628540153895)) (node (lf 4058562945784431820814) (lf 6510321745) (lf 117657408552976) (lf 4058562945784431820814))) (node (node (lf 92919001325703) (lf 16845873339) (lf 131957436235950) (lf 136355548954736)) (node (lf 1270064576834289691) (lf 1459212463857246212) (lf 68727664771132) (lf 1270064576834289691)) (node (lf 1035927981531652230) (lf 5839052823) (lf 3277119) (lf 1035927981531652230)) (node (lf 35737416572945) (lf 59380406698052) (lf 1572928) (lf 35737416572945))) (node (node (lf 7674638256168252850312) (lf 106115557187765) (lf 1007715) (lf 7674638256168252850312)) (node (lf 53330676293657) (lf 181425459019852) (lf 1157563658807279808) (lf 53330676293657)) (node (lf 385069) (lf 16711950489) (lf 3211601) (lf 385069)) (node (lf 132504104607913) (lf 56631426072614) (lf 125354929586206) (lf 132504104607913)))) (node (node (node (lf 9798992004) (lf 4026966052) (lf 62129722662989) (lf 131953610063926)) (node (lf 30238650343447) (lf 106115691405495) (lf 1859763) (lf 30238650343447)) (node (lf 99517413531813) (lf 16040714439) (lf 3293463) (lf 99517413531813)) (node (lf 11611185293) (lf 794711) (lf 3342701) (lf 11611185293))) (node (node (lf 11208302727) (lf 1107989974220161174) (lf 1957999) (lf 123159664394326)) (node (lf 118209782210711) (lf 106115691421857) (lf 1024123) (lf 118209782210711)) (node (lf 56628540137479) (lf 6107603027) (lf 3326251) (lf 56628540137479)) (node (lf 11745419407) (lf 53332488618016) (lf 98966247473176) (lf 11745419407))) (node (node (lf 11342585993) (lf 1548349) (lf 62129856946225) (lf 11342585993)) (node (lf 4228128799) (lf 1630279) (lf 9445872513899808129212) (lf 4228128799)) (node (lf 26940786663433) (lf 1761493) (lf 3293509) (lf 26940786663433)) (node (lf 91880723694654925561987088) (lf 9003074085041039229124) (lf 1867876) (lf 91880723694654925561987088))) (node (node (lf 10134659219) (lf 139101174472885) (lf 811059) (lf 10134659219)) (node (lf 106113677910161) (lf 1679437) (lf 3195139) (lf 106113677910161)) (node (lf 1433773) (lf 745555) (lf 3342675) (lf 1433773)) (node (lf 3691421747) (lf 9076843046387410583718) (lf 116559507521576) (lf 3691421747)))) (node (node (node (lf 4630814725) (lf 1098977826827436180) (lf 68726792429645) (lf 123158187999296)) (node (lf 47832447000599) (lf 106115691307167) (lf 16980549861) (lf 47832447000599)) (node (lf 125906229502117) (lf 62127843434513) (lf 3227941) (lf 125906229502117)) (node (lf 3288719399) (lf 794655) (lf 3342703) (lf 3288719399))) (node (node (lf 13356032135) (lf 1531963) (lf 7584210991) (lf 136353804124246)) (node (lf 2147688470) (lf 1153027620231151776) (lf 1007675) (lf 2147688470)) (node (lf 100617059377319) (lf 14430134419) (lf 3309873) (lf 100617059377319)) (node (lf 35737416622121) (lf 6913040483) (lf 125354526933016) (lf 35737416622121))) (node (node (lf 112161729912964) (lf 35738221977645) (lf 62129789599792) (lf 112161729912964)) (node (lf 855771900802154638) (lf 1468229558850871302) (lf 1007679) (lf 855771900802154638)) (node (lf 26391030841352) (lf 15101255833) (lf 3293511) (lf 26391030841352)) (node (lf 106114751783057) (lf 9003074083391570215076) (lf 2064508) (lf 106114751783057))) (node (node (lf 7748434236364146507923) (lf 1564735) (lf 2056437) (lf 7748434236364146507923)) (node (lf 1008911880453030032) (lf 6241755205) (lf 3293443) (lf 1008911880453030032)) (node (lf 1417261) (lf 68725987057755) (lf 3342685) (lf 1417261)) (node (lf 3691405331) (lf 15638257893) (lf 100067638165556) (lf 3691405331)))) (node (node (node (lf 13221798021) (lf 30239992635415) (lf 13429788191944442740780) (lf 136352327729216)) (node (lf 100615582834835) (lf 1581121) (lf 16443416757) (lf 100615582834835)) (node (lf 1368103) (lf 12396716465226540220432) (lf 3260711) (lf 1368103)) (node (lf 3154436111) (lf 712735) (lf 1179664) (lf 3154436111))) (node (node (lf 22541666164741) (lf 4228341811) (lf 132507192058063) (lf 138553498501216)) (node (lf 10805780631) (lf 1613893) (lf 68727732019293) (lf 10805780631)) (node (lf 127005875364007) (lf 5704925252) (lf 3277117) (lf 127005875364007)) (node (lf 35737416605737) (lf 59930162520133) (lf 1294366) (lf 35737416605737))) (node (node (lf 113810124972175) (lf 11658630518499585720364) (lf 8892402629997261095088) (lf 113810124972175)) (node (lf 53328528793625) (lf 127008023044231) (lf 141304224555201) (lf 53328528793625)) (node (lf 8560081976655523119240) (lf 1843413) (lf 3244363) (lf 8560081976655523119240)) (node (lf 106114751766673) (lf 56631493189671) (lf 105563719991326) (lf 106114751766673))) (node (node (lf 117110136316053) (lf 4362592311) (lf 2056439) (lf 117110136316053)) (node (lf 29139809902597) (lf 3984911095072614285324) (lf 3227913) (lf 29139809902597)) (node (lf 4094009381) (lf 68725987057741) (lf 3342687) (lf 4094009381)) (node (lf 12550840499) (lf 15638257833) (lf 131953475846196) (lf 12550840499))))) (node (node (node (node (lf 141838207991812) (lf 32988906012708) (lf 16175145129) (lf 123157516910646)) (node (lf 30238247673875) (lf 4228309023) (lf 2056403) (lf 30238247673875)) (node (lf 55528894275589) (lf 647239) (lf 3211535) (lf 55528894275589)) (node (lf 11879686285) (lf 1008927827197329612) (lf 3178861) (lf 11879686285))) (node (node (lf 4764917767) (lf 34088551759894) (lf 139104127590605) (lf 126458065109076)) (node (lf 100615985488019) (lf 35738289143840) (lf 2039929) (lf 100615985488019)) (node (lf 56627600613383) (lf 16174948497) (lf 3244331) (lf 56627600613383)) (node (lf 11879702695) (lf 6510321697) (lf 138548129792016) (lf 11879702695))) (node (node (lf 11342520455) (lf 12819325083) (lf 131957436039342) (lf 138554572243056)) (node (lf 102815008776339) (lf 1459221259950268420) (lf 68726725247036) (lf 102815008776339)) (node (lf 1384489) (lf 47834259308566) (lf 3350935) (lf 1384489)) (node (lf 62126769446953) (lf 59380406698020) (lf 1736788) (lf 62126769446953))) (node (node (lf 3422740499) (lf 139101174472891) (lf 1007699) (lf 3422740499)) (node (lf 53330676293649) (lf 1695949) (lf 1157561459784024256) (lf 53330676293649)) (node (lf 483373) (lf 1117015867253227672) (lf 3162451) (lf 483373)) (node (lf 132503030800529) (lf 60480052314150) (lf 126454441230366) (lf 132503030800529)))) (node (node (node (lf 1089541) (lf 846776247694688404) (lf 62129722662957) (lf 138550679928886)) (node (lf 47830836387863) (lf 106115691405471) (lf 1728691) (lf 47830836387863)) (node (lf 99517145063557) (lf 16040714383) (lf 3326235) (lf 99517145063557)) (node (lf 12684992653) (lf 6510272543) (lf 3211631) (lf 12684992653))) (node (node (lf 11208351879) (lf 1107986125593821334) (lf 7584211047) (lf 125358687682646)) (node (lf 118209782145159) (lf 106115691323553) (lf 8389615707) (lf 118209782145159)) (node (lf 10846928735012546469894) (lf 5704933395) (lf 3178801) (lf 10846928735012546469894)) (node (lf 16040452263) (lf 15101304993) (lf 116558433779736) (lf 16040452263))) (node (node (lf 11342651529) (lf 35738222026805) (lf 62129856716849) (lf 11342651529)) (node (lf 4228112407) (lf 56630687948871) (lf 9335178535360133824700) (lf 4228112407)) (node (lf 26940786647049) (lf 14430150809) (lf 3342661) (lf 26940786647049)) (node (lf 91882494582086001678942224) (lf 9003074085041039229092) (lf 1884262) (lf 91882494582086001678942224))) (node (node (lf 10403094675) (lf 139101174472877) (lf 679987) (lf 10403094675)) (node (lf 123708011454623) (lf 5436448837) (lf 3227907) (lf 123708011454623)) (node (lf 1532077) (lf 14832853147) (lf 3178845) (lf 1532077)) (node (lf 3959857203) (lf 9076870068535266164902) (lf 117659019165736) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 9002857884217955877012) (lf 68726792429613) (lf 125357211287616)) (node (lf 47832446984211) (lf 105015911309471) (lf 16980549845) (lf 47832446984211)) (node (lf 125906229436549) (lf 62128917192781) (lf 3162407) (lf 125906229436549)) (node (lf 4228259887) (lf 745559) (lf 3252619) (lf 4228259887))) (node (node (lf 1122313) (lf 4228358203) (lf 7449927759) (lf 138552827412566)) (node (lf 1677901832) (lf 9445602264933595480224) (lf 16980599003) (lf 1677901832)) (node (lf 96218610196615) (lf 1744981) (lf 3326257) (lf 96218610196615)) (node (lf 62125695688745) (lf 194620404039779) (lf 126454038577176) (lf 62125695688745))) (node (node (lf 9961593105864873598982) (lf 68723839311925) (lf 62129655382064) (lf 9961593105864873598982)) (node (lf 1318945) (lf 15503843527) (lf 909375) (lf 1318945)) (node (lf 26391030824968) (lf 2040023) (lf 3342663) (lf 26391030824968)) (node (lf 132504104607919) (lf 9003074085041038983332) (lf 92369580261406) (lf 132504104607919))) (node (node (lf 99516071190675) (lf 35738356244535) (lf 2007267) (lf 99516071190675)) (node (lf 1351717) (lf 7315497029) (lf 3318163) (lf 1351717)) (node (lf 3288703013) (lf 68725718605909) (lf 3211615) (lf 3288703013)) (node (lf 3959840787) (lf 128108608659625) (lf 105565196386356) (lf 3959840787)))) (node (node (node (lf 1543577607) (lf 34638307581975) (lf 139104396091621) (lf 138551351017536)) (node (lf 118207768879251) (lf 35738356260913) (lf 16712130743) (lf 118207768879251)) (node (lf 30239724216359) (lf 16174948559) (lf 3309863) (lf 30239724216359)) (node (lf 7449468967) (lf 647199) (lf 98965710602256) (lf 7449468967))) (node (node (lf 22541666230281) (lf 4228341787) (lf 132507192058031) (lf 138553766936676)) (node (lf 10805780629) (lf 55531042086981) (lf 68726792364093) (lf 10805780629)) (node (lf 127005875298439) (lf 6174711876) (lf 3309885) (lf 127005875298439)) (node (lf 26941055115281) (lf 59930162520101) (lf 1376296) (lf 26941055115281))) (node (node (lf 2951623176328392572936) (lf 11658900736126696767532) (lf 9445818464107209818288) (lf 2951623176328392572936)) (node (lf 53330676293663) (lf 1044949476048404616) (lf 141303419248833) (lf 53330676293663)) (node (lf 1044928033423917192) (lf 15101239449) (lf 3260747) (lf 1044928033423917192)) (node (lf 132504104607917) (lf 61029808136231) (lf 116558836432926) (lf 132504104607917))) (node (node (lf 117110136283269) (lf 4362592303) (lf 2023651) (lf 117110136283269)) (node (lf 55528894308389) (lf 1695823) (lf 3293449) (lf 55528894308389)) (node (lf 7315234853) (lf 68725718556749) (lf 3195235) (lf 7315234853)) (node (lf 12148170899) (lf 16175145189) (lf 138550545711156) (lf 12148170899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a611484830461 0x83e107847b0431 0xce2118c1fb0459 0x133223dc4c108ce) (w 0x82223ac4d108ea 0x11dc1eb44cd83da 0x47c11043d187a2 0x149c084816b050a)) (q (w 0x13bc27584f10a26 0x2d21ebc00709d2 0x10bc26c44d1812a 0x192e23482228c93) (w 0xcea326c1ed0445 0x1ec006464f8656 0x12b4262465180ee 0x14762c8851c8ca7))) (q (q (w 0x18f430f80ef0bd5 0xa3c14a81728cab 0x195e2cd855a851f 0x3c607880eb0bc5) (w 0xfb232cc59b0a49 0x12b426c465b85b2 0x197e25c824a8cbb 0x19862e0807d0b8d)) (q (w 0x5ca331c4830425 0x7b4105466583b6 0x882334c0110ccf 0xaa20cec1a1033a) (w 0x79415d41a184fa 0xd8e1b185ca8cd7 0x19b61b88409099d 0x1432337c41f08e9)))) (q (q (q (w 0x125c2fc44f789ee 0x15ec2b0450d8932 0x17e60b582e50a56 0x19c603c81ff0425) (w 0xaca03cc0790019 0x9b4265467383ca 0x5ac27d852c8ceb 0xa4c09c82288a5b)) (q (w 0x19e625c81728cef 0x84a284c5970a11 0x60c0b9467b83f6 0x19fe101800c8cfb) (w 0x1142340c1350451 0x102423a4683885e 0x1204247822e8d0b 0x1a26237833c8d0f))) (q (q (w 0x82a295c52b02d5 0x1294117468b88d2 0x28c04e800c8d1b 0x101c0f281608147) (w 0x1e603f80788d1f 0x130a348c27d054d 0x9f41104693895a 0x11bc104469583da)) (q (w 0x1a66036800c8d2f 0x1a6e17286570b1d 0x13ba34ec2810551 0x9c40b9469f8b2e) (w 0x1a7c2ae426984d2 0x81a34fc2e5000e 0x165c2ae46a183da 0x109e21383cc8d47))))) (q (q (q (q (w 0xf22352c1ed0441 0x13ec27c46a781fe 0xce423583c489f3 0xa5c0c5817289f7) (w 0x7ec11882150426 0x1aae21d84d88d53 0x5ca356c0ff02a1 0x12b426046af8402)) (q (w 0x1ace23783388d63 0x1ad6304840b0c19 0x12a235bc4130985 0x119c19d44938926) (w 0x149e293816a8953 0x1ae600384ef09e2 0x13be27884ef000d 0xaca278c46f0675))) (q (q (w 0x82a35dc1ab034e 0xe542f044f189e2 0x46235fc38d0d7b 0x14b42ca4119803a) (w 0x1b0e04180b48d83 0x8b2362c2f70981 0x1b2609e86c78d5e 0x1302365c1fb0421)) (q (w 0xb92366c33b08ce 0x9940b9455d8aba 0x1b460c582128d9f 0x1a369c0e50b89) (w 0x244274c4eb09d2 0x1b561c685c889d7 0x92a36bc0910171 0x7b411246d98402)))) (q (q (q (w 0x1b761ca85de8db7 0xf3200ec01d0019 0xe542de41198232 0x1b861bd84c48dbf) (w 0x14962cd852502d5 0x171a371c6c10875 0x195c2bb46e586f6 0x9ac367457785ca)) (q (w 0x1b3e0c582728caf 0x9ca272c44b09c9 0xf1a0b8c16d02e2 0x842373c20b08da) (w 0x62426484890306 0x16e02d80648dd3 0x19660b586590a31 0x5b60b6816f0535))) (q (q (w 0xf52375c4650981 0xed41f143d5857a 0x7f408d82108ddb 0xd411746ef82de) (w 0xc3422340338066 0x10dc21c85f8806b 0x8b40d58142861b 0xf8221cc48f0d0e)) (q (w 0x10bc229448f885e 0x1bc620584c28d0f 0x1bce08e8083045d 0x85410982430d9d) (w 0xa440ef81728d9f 0x1bd615a82bb051a 0x132237bc13d0455 0x6a433e46f9883e)))))) (q (q (q (q (q (w 0xaec109821903fa 0x11dc24682108433 0x13e627c800688ef 0x8ba33ec1d70cad) (w 0xa4432b46fb827e 0x19237ec2bb0572 0x90c14d46ff80b2 0x126c08b82148537)) (q (w 0x1c0e0d7822a8e03 0x7ec11881ab045d 0x1bde25186f68357 0xa6a382c4a30461) (w 0x85214dc2310356 0xed41f246d18da2 0x102425584c88e0f 0x6ac354829a8e13))) (q (q (w 0x5ca14dc1fb0426 0x8a2354c26f04ce 0x1a8c2a5470b8526 0x1bd2351c2c705ca) (w 0xad233ec6fd0cfa 0x124a10cc26d0432 0x2ac33b4493893e 0x1ba613886e88cef)) (q (w 0x10e2364c4a30d91 0x13d400344398902 0x13b6276800689eb 0x5aa003c4f3000d) (w 0x14a40b544f38a46 0x7e629c81f882d7 0xb92291c55905c9 0x157c17245298ab6)))) (q (q (q (w 0x15662b082e48a73 0xcc2172c56305c9 0x15a4198455b8ad6 0x15862b683308abf) (w 0xeda198c5670661 0x16141db45638b02 0x15a62bf83b68acf 0x145a1dbc583076d)) (q (w 0x166427945178b32 0x148e2cc852289e7 0x1412198c5990661 0x166c2c445058b36) (w 0x13b62cd84ec8ad7 0x15a2294c59b0a51 0x165c27e45698b36 0x14562cb851489fb))) (q (q (w 0x152a28dc5970a35 0x165c2a9454b8b2e 0x158e2cb85628aa7 0x1a299c5910a65) (w 0x16440b540078b22 0x14e62c8853882d7 0x153227fc57b09fd 0x15ec2aa454d8af6)) (q (w 0x15b62bd85788aab 0x156227ac57b09e9 0x15ec2ad45598af6 0x143e2a3850e8ab7) (w 0x1402290c5470a41 0x151c2a045018a8e 0x14462a385108a83 0x1ba229bc5470a6d))))) (q (q (q (q (w 0x1b2411445478932 0x15ee07f86e68af3 0xa9a2bfc4a307d9 0xbdc2fc45818502) (w 0xf1c1e4817b0b07 0x162608782148b0b 0x13622c8c2910571 0x12ac1f88597885a)) (q (w 0x6c1084599890a 0x1b2637781fd0b37 0x148c08085490589 0xaaa373c3c7078a) (w 0x1bac1e346e9838e 0xcbc196869e8dd7 0x1bf613685c48ddf 0x822386c3170759))) (q (q (w 0x62433c470f8d12 0x5420c4c4750996 0x1b2c11580f7023a 0x1b24109467983f6) (w 0x7540b946c983fa 0x21c27741d583ba 0x11b40f9858483bb 0x10bc09283e28e23)) (q (w 0xb641f84713876a 0xc4c18b82e487e3 0xe4420682e48e2b 0x13e41c4871508ae) (w 0x2d401e8039010e 0x87c05b47178176 0x1034228471982aa 0xe2426b85590e37)))) (q (q (q (w 0xa0c29583a90722 0x2dc0a682268e3b 0x1c861c487148e3f 0xe2426b871b05c9) (w 0xa0c29687210722 0x136425a852c8e43 0x113e1c4844f0e2a 0x19b61d6866d08ad)) (q (w 0xfc2391c0870d3d 0x4740a483c70766 0x4040f986b887e3 0xfc235cc1530442) (w 0x13621f8c42d089a 0xfc2384c4510e12 0x189409286270942 0x1ae40a783c687e3))) (q (q (w 0x884048808708da 0x189422683f1044e 0x11521f8c1c1036e 0x14ec13046b989ae) (w 0x1bbc19d472589e6 0xeac18983170e4f 0xf401c86b90e53 0xe439446b98e32)) (q (w 0x7542d04719807a 0x19e6252867883ab 0x1b2415886b903aa 0x12640a380d701c6) (w 0xe242ae41d584ea 0x75438b85cc8d93 0x26c003850a83ab 0x126433c85c28a17))))))) (q (q (q (q (q (q (w 0x7562e381d504ea 0x1ca6080840d0d3d 0x1cae2ac858b0839 0xde4396c2f7067d) (w 0x2dc04387290e56 0x55c0aa817f0246 0xe9c19d41238976 0x2cc111846f0e53)) (q (w 0x115c22a84330246 0x1c9a091c3890752 0x2d2393c03d0072 0xe427c472f810e) (w 0x1cc639780bb007a 0xeb41bc839105c9 0xe2439887338e2a 0x1cde0fa82228e6b))) (q (q (w 0x48c39a4739810e 0xe9c35982408247 0x98c25a80050186 0x14842a0852d0266) (w 0x10341e182e50a1e 0x19e2061c17f0712 0x9062f286090526 0x30e0ab80c302a9)) (q (w 0x90420683a70e4e 0x11542178433086a 0x12ec10283a908ae 0x98e06e829d0932) (w 0x19e605682930459 0xcea359c4a503f6 0xc5c393c6ef074a 0xef4238473b8626)))) (q (q (q (w 0x90422b845509a6 0x19c39d8069067a 0xe427c80b5010a 0xe2439980bb007a) (w 0x75409182630932 0x1ae438b40678b8e 0x8a406b86c283ab 0x5440c1811d0562)) (q (w 0x84c07b801b0236 0x75430281fb0d96 0x756317814704ea 0x37415882930bc1) (w 0x11f4336424181ae 0x2d4041873b045e 0xf401c811d0482 0x46c0ab81510306))) (q (q (w 0x1b2c10980f70036 0x754091860503f6 0x171c24c814700ce 0x7561b9833880cf) (w 0x2ec01e80390e4d 0x2d2120c3170626 0x1a12131c1510de6 0x19b61d6845706e2)) (q (w 0x48a342c0850169 0x1bbc19e41238d72 0x115420683c30866 0x4401c871908ae) (w 0x4ca35cc15102aa 0xb9406185210072 0xe442178435081a 0xe241d4870908ae))))) (q (q (q (q (w 0x1ae408e823304ea 0x180425281fb015a 0x184c30b85dd0246 0x12ec10280e501ba) (w 0x90433640c38932 0x112c1d184e70186 0x1c32033c0670b8e 0xd342e440c386f2)) (q (w 0x1b2c07b82628247 0x148c2b783828483 0x7ec120426386d2 0xd340334241894a) (w 0xed424740678b92 0x93415585c48707 0x19e033826d0da6 0x1c42247c4690441))) (q (q (w 0x20c11382230292 0x173a2eec3910692 0x1c4c0db85dd05b2 0x12842e745dd8712) (w 0x7040db871d0bba 0xca439445dd8e26 0x1bfa2eec5cd0bba 0x1acc2e140438086)) (q (w 0x3742de86d30c03 0x1bba2eec5dd0cdb 0xcec19f82bf0586 0x17742e446b98122) (w 0xac22eec5c700ce 0x1b7c2e186c38526 0x1bce0e385c50366 0x1bfe01c808b0171)))) (q (q (q (w 0x168607686b30b41 0x1c360e487098dbe 0x1bcc38681c70b89 0x17742e380670e6a) (w 0x19c0e386fd0b92 0x77604881dc80cf 0x88a033c12300cd 0xdec358408d811a)) (q (w 0x180c30786b50bbb 0xe9c1c886b88d6b 0x113426c46b98e3e 0x18fc1bd84ad0982) (w 0x35c15d46b98d72 0xe8c22584e10366 0x6cc38482ba8de7 0x113c1f884508e1b))) (q (q (w 0x18ac312840b0e42 0x724379870d0e6a 0x112c27081c1036e 0xdec1d643f18746) (w 0xa4c1ca844f0bd6 0x1c240d982b904ea 0x19b40e081b70392 0x1bce25686f0889f)) (q (w 0x1ad2384c62b0c4a 0x1732227c44b089e 0x113c39a86b90e3a 0x6dc1f8824d0e12) (w 0xe8c22584e10382 0x184420585dc87e3 0x71c1f8861f0c2e 0x113e29d825c87e3)))))) (q (q (q (q (q (w 0x1ad611d84e189e6 0x12bc11d852d0e29 0x1ae626384c1075a 0x1bae205837b0dd5) (w 0x113a1f8c06707e1 0xc5c257823b0a46 0x115c26384c10626 0xdec375840b01f6)) (q (w 0xa7410285cd089f 0xc2422a47098baa 0x1c4638a82e50e1b 0x1c261f880670e11) (w 0x1b9e23284af0dcd 0xc5c37383a50981 0x189420584570626 0xfc403387090c56))) (q (q (w 0x39422786168dcf 0xaa40d186b88e13 0x102c22780fb08a6 0x1c242e6837b0dd6) (w 0x1c42227c2050baa 0x68c29686b906ea 0x114c1288259062e 0x39415582a908ae)) (q (w 0x18ac31286110816 0x19c1f886e7089e 0x131c35a84c080cf 0x19e1a6806687e3) (w 0x55c1e5803d0589 0x19e03385c8889f 0x1362263c40b0d61 0x165a35ac1970332)))) (q (q (q (w 0x117c13a84ab8956 0x165e19382b70992 0x1b4c2ce84db04da 0x6cc06b80e30ba2) (w 0xcea35cc4990812 0x161c29186e7865a 0xeb417983030836 0x1bac35c85d48dd7)) (q (w 0x10b422f46b982f6 0xa3c254842309b2 0x9b419382b704ea 0x1b4c2ce85bd09b6) (w 0x35c06e80e30ba2 0x2e401281528dd7 0x1cc430047098072 0xe241ca82e50b7a))) (q (q (w 0x14a42b246018606 0x7142e2431d863a 0xc0c3008389063a 0xafc0d986eb075a) (w 0x175403386b909f6 0x106c2b585308acb 0x15ae0bd82f303a2 0x180629185870835)) (q (w 0x17442ce84db0b2d 0x9b424c80e301ae 0x108c14782b68b2f 0x165c2e885bd09b6) (w 0x1b4c06e80d704da 0x180235cc5d50b2f 0x123c35a460182f6 0x14ba247c197032a))))) (q (q (q (q (w 0x1c460e886eb89e6 0x1ae60d980670d71 0x108c26484ab08bd 0x136c15b8275051e) (w 0xa0c11044ab8c1a 0x11b40bb81490e22 0xc7417783c50796 0x12ac2b5c48f0ad6)) (q (w 0xc4614e83110366 0x1acc188856b0b41 0xc46136829d0932 0xe24188834d0bbd) (w 0x106a188c303072a 0xfc05d44ab82f6 0xc461d683110ad7 0xf2c2d0c14f0175))) (q (q (w 0xc7618e82ef05e6 0xc740e2834d0c21 0x89218ec3030712 0x2ea0a6c0b9029a) (w 0xc4418e4711807a 0x1ae41d6856500ce 0xc441a6862a8623 0x14dc17243118aca)) (q (w 0x1ad40bc841503a2 0x194c1c483910982 0x394071831d895a 0xc7412885f88acb) (w 0xc0c32981790d6a 0x130420a8389075a 0xc76033856b095a 0x105620a82bf09f5)))) (q (q (q (w 0xc4403385650639 0xc7601383e48623 0x1bba2b2c3b5078d 0x1ae619d833f057e) (w 0xc1c389c30907c1 0x1c6613685d48e2f 0x1c7624c826d0cf5 0x1b2a18ec0250639)) (q (w 0xf2a38fc49904da 0x13621e5c2f505f2 0x74421d81670516 0x151429b85930d6a) (w 0x14e4172855908ca 0xf2c3008565078e 0xe441b483a70b42 0xc441d383950ad6))) (q (q (w 0x21c276416780ce 0x74405c85310122 0x14de0bb814f0202 0x11b438887230299) (w 0x1c241e58601078e 0x17c17d8052829b 0x13a4283850300ae 0x2e4048808709da)) (q (w 0x5dc0a781010a6e 0xda41ca8391029a 0x59c24783a7074a 0x1802029c31100ce) (w 0x3942d0405785f2 0x9e42c786aa80bf 0x159423285f90a52 0x17c0a6c3cb078e)))))))) (q (q (q (q (q (q (q (w 0x19c1b4839100ae 0x14c0de81b50622 0x15e17c83c480a7 0xc7202fc2d907d1) (w 0xe442944167876a 0x130a17dc1330a32 0x74218ec41702f2 0xe44291852f0ad6)) (q (w 0x1ad41ba837d074e 0xa9a0e8c4ad063a 0x17e425f850384f2 0x3941c885a1029a) (w 0x1ad41ba837d03a2 0x11c20a6c4ad063a 0x53402941d1877e 0x14e2e680670622))) (q (q (w 0x17e20a6c0390dad 0xaa411b83118722 0x964154827f0556 0xc761be83750556) (w 0xaa415582370e49 0x4cc290854e8a0f 0xf2c3848565089e 0x141c07d818102a2)) (q (w 0xf40ab43cb8556 0x9fc154444f8202 0x81418e83cb0a0f 0xbea18ec2a904fa) (w 0x6040a885650e12 0xdec11b872501f6 0x9fc102837306f2 0x14c18e82ab0552)))) (q (q (q (w 0x54410f80b485f7 0x1c29e826101f6 0xdec17d872f029a 0xaa411b844f063a) (w 0x1e02982050556 0x171a10fc4a50461 0xe442ae4261869a 0x175424c824085f7)) (q (w 0x14c2e287190b86 0x1e130837b000e 0x1cbc0a684ef05f5 0xde41b980070e22) (w 0x8ca003c3a704c2 0xe435c4233815a 0xbbc17984fa8483 0x1c4412080ba85f7))) (q (q (w 0x98400383ad0606 0xe41c886b88483 0xf0c19f431d889e 0x55408f83f10797) (w 0x13621f8c15701f6 0x1b4c120444f896a 0x16740f4859689f7 0xfc229bc5d50ba2)) (q (w 0x81433685c7063a 0x38c1a6853701ca 0x19c003824109f6 0xbcc23d400780a6) (w 0x1a1434f405385de 0x19e388838b0dfe 0x9062ac858b0831 0x1c2e6431d85e6))))) (q (q (q (q (w 0xe2e1288502800f 0xfc60da81bd0a55 0x10fe21f813d07d5 0x5ca003c0070b91) (w 0x3b415b4297852e 0x12e426442b783d2 0x13ee39882e488f7 0x1bfc342871109dd)) (q (w 0xe441c485588a07 0x14f61c886c88a6f 0x8820eac32d03a9 0xc641d6454583e6) (w 0x5ca2c7c3790633 0xfb22cbc1df03ae 0xf122d0c3490916 0x166c109466d85de))) (q (q (w 0x1a1625686488b37 0x1e2e48357000d 0x162a355c02905a5 0x1064364c2c70a9a) (w 0x1b5e09582208da7 0x4b411246ff84f6 0x14ac29384f503ba 0xc1418083e0825b)) (q (w 0x1c26161833e8603 0x106238cc2570985 0x8a2390c4f30b0e 0x126410c47238106) (w 0x165c2c8421989ba 0x1bd637a82670d52 0x1bd237dc4a30df5 0xc6c1d646f589b6)))) (q (q (q (w 0x13a42a482c68e4f 0x10a621484ce8e53 0xd22397c49d0425 0xee41e743298652) (w 0x6c60d887028e63 0x1c0e05380ab0019 0x13e2018c0310285 0x50a399c0890126)) (q (w 0x3520d3c229034e 0x1b9a39ac229005e 0x2541a346e786d2 0x1cf613e82228e77) (w 0x7239fc4ad08e1 0x76107821303fe 0xd02109c0e50169 0xb5c1f4401d803a))) (q (q (w 0xfa6250805e8683 0x232064c0eb0191 0x714154408d83da 0x236143808c81d7) (w 0x1d20e2c41f079d 0x27c03b81ff066a 0xa1e20f847a813f 0x1be219ac4dd0ce9)) (q (w 0xb641f7447b892a 0x96435b43ef8942 0x1ade0f6873c8ceb 0x8ba37cc0f707a1) (w 0x127410a473d8276 0xdc4267474180fa 0x7ec24d82148e87 0x8423a3c1110e8b)))))) (q (q (q (q (q (w 0x19923a4c11103fa 0x128c115466583a6 0xbe41b482e48e97 0xf940cf812e8e9b) (w 0x91c065474f87c2 0x6c00b81588ea3 0x1d463a880d2802f 0xd1a025c04b0181)) (q (w 0x30604c82250052 0x1d4e24e807f0b11 0xe161c2842b0991 0x130a02fc3b900bd) (w 0x9943a444198832 0x31c03a442b8936 0xbe4178845680eb 0xa1e24a8286818f))) (q (q (w 0x105219ac4990669 0x127400e441586fe 0x166623e8598803b 0x14a17dc2f105f5) (w 0x3fc333405386fe 0x1d56086871e8e93 0x1d5e1b9837905c9 0x82a353c3b50d4d)) (q (w 0xe40a94759820e 0x784231475b824e 0x8dc11c822083c3 0x1d7604a80b68443) (w 0xf123afc46b0675 0x7d41124761881a 0x1b1419c4763812e 0x5dc085476586fe)))) (q (q (q (w 0x1da61ce862c8ecf 0x1dae0ca819f08a9 0x114422a817b0e55 0xdb61b6855e8edb) (w 0x17e2325c64b09b1 0x8223b7c3970736 0x147c098477183de 0xfd402f477389ea)) (q (w 0x18bc07f85ee80bf 0x1dde09a81728eeb 0x11f424484b9045e 0x149c28d812e8ef3) (w 0x1dee14286a4825f 0x132423a84b7070d 0x132607f820a870f 0x1df60b0801902b5))) (q (q (w 0x1dfe219830308a1 0x1c023c0c1990875 0x128c39e470180f6 0x1e0e07f84f08e7b) (w 0x1e162ae855305a9 0x17e23c3c0a5045d 0xc411644138826 0x11bc39d40318456)) (q (w 0x4641e74789844a 0x158e2b184708233 0x1a723c5c4d508e1 0x6041e3478d81b6) (w 0x954296478f82fa 0x3941544791849e 0x1e5628a85268f27 0x12be25783770981))))) (q (q (q (q (w 0x120e23984830421 0xcf2391c2750e45 0x13d428f47978656 0x103c20685f88f33) (w 0x1e760ee85268f37 0x2da3cfc1ef040d 0xb0c1e447a18112 0xb4438341018202)) (q (w 0xe6c1724127824e 0x1e8e0ee80b48e0f 0x1dc23d2c279089d 0xc0c38647a784a6) (w 0x9640e182a48e1b 0x14e42b983808f53 0x15ca3d5c39b0ae7 0x843c447ad85ea))) (q (q (w 0x3123c4c0950046 0x9d415340c5847e 0x13041788450847f 0x196409842f18822) (w 0x9fc13c852a8cb3 0xae614982b88f5f 0xf8a3b2c32b0ec9 0x14ec12f47b188ca)) (q (w 0xdd42fc44f389e6 0xc661be83188f67 0xa943528149040d 0x3ae07380ea840f) (w 0x1ed601c8093016d 0xb54011802902a9 0xb942a88733068e 0x10d43b747b78a52)))) (q (q (q (w 0x15bc1c0865d04a2 0xbd4373870d0a46 0xa94195833b067a 0x103c3b747b9838e) (w 0x135c22a845305f6 0x1ee217dc27904fe 0x15bc1c082fb0f52 0xbd40e3870d0a46)) (q (w 0xcac19d86e7067a 0x135e00a815685f7 0x17442df82fb0b99 0x13e4168834685f7) (w 0x8e415242d18e66 0xce20fcc1f9047a 0xb9202bc2bf00ae 0x5243768437072e))) (q (q (w 0xb442c684ab0aca 0xe041b584708293 0xb4427a857503f2 0x1b9c183857283f3) (w 0x8140fc8089068e 0xcf4161833b05ea 0x49e09383b50656 0xb4417282cf0e25)) (q (w 0x105c2b241f98656 0x486090814b0bf2 0x1bb40a880fb0619 0x12b423881f70242) (w 0x1e841a38307076a 0xcac1bb81f90112 0xbd409380fb876a 0xcac19e82c30676))))))) (q (q (q (q (q (q (w 0x49e07080408243 0x1b9c18386010ac9 0x2243d08347029e 0xb0c19d82f50292) (w 0x11c20a4c32b067a 0x15942c284bd03ee 0x1e841a3814f060e 0x5241bb81f90112)) (q (w 0xb0c19d82f5076a 0x5260da832b067a 0x173a090c1210b9d 0x48609081c70292) (w 0x1ccc37385750701 0xcec19e82f5068e 0xc8c1b341f78656 0xc1c3db42d185be))) (q (q (w 0xcf417a81f70dce 0x1eda16fc32b0676 0xbd416f83770736 0xcac19e82c30676) (w 0xb8c16a42df87b2 0x1ccc2ab85750702 0xb4401b80b70126 0x7dc0588343059a)) (q (w 0xbd415e8337094e 0xcac19e82c30676 0x130a171c3f907b2 0x4cc25881530786) (w 0x13b427a85190a56 0x2dc05d80930546 0x6d40de82c30f42 0xef411e84708647)))) (q (q (q (w 0x12c412884c3054e 0x22405984f50a56 0xe416882cd068e 0xfe41718323006e) (w 0x2c41a18337094e 0xcac19e82c3057a 0xbec0da81bd07b2 0x2ce1dd812105be)) (q (w 0x1eda090c3070a45 0x4842b7838101f6 0xcf4161833b05ea 0xc1c373838d0656) (w 0x3ec0a4878481f7 0xcf419d82f50896 0xe418386e70656 0x16fc1c680b28293))) (q (q (w 0xe5c20585728167 0x8f61c18687059e 0x1a7a166c7330e0d 0x1e243c281250ec6) (w 0x1d7437382f50586 0x1cec183833b067a 0x2ce05985bf0656 0x54c0ab81950265)) (q (w 0x1c7c00d8080859f 0xc941d8401b8e3a 0x14441ce80e88103 0xfc18383a705ca) (w 0x2243d08347016a 0x2cc19d86e703f2 0xcac1da80570202 0x7dc090856e80af))))) (q (q (q (q (w 0xcf417a86e70702 0x2da059c32b0676 0x1ccc27c81018072 0xd1c00282d48243) (w 0x14a439981210aa2 0xbd4373839b05ca 0xb0c195833b067a 0x16fc02b832b067a)) (q (w 0x364062806a80af 0x13e4020873903ea 0x1e24172850f0a02 0x1d7437382f50586) (w 0xc1c19d833d09a2 0x1ae04a832b0e76 0x1062062c56f0701 0x148c2fc85870962))) (q (q (w 0x12c426140d986ee 0xaec26e85e283eb 0x17aa0fbc26d0d86 0x1ca20fcc60f0e16) (w 0x12ec3d540898112 0x11c216fc3a705a3 0x8e422782e387b6 0x6fc06c876f046e)) (q (w 0xb9428880e90392 0xcac30f839b095a 0xb7e16f8195074e 0x31629180d90189) (w 0xa8c0e381bd0736 0x23c0ca83a705be 0x4c00a815702a6 0x1ed417a80890e22)))) (q (q (q (w 0xcec02b833d0dce 0xe6c29440d98656 0x25406c82cf0a32 0xbd40448013002a) (w 0x15c37387b50676 0x197206cc32b067a 0x31411b823905c6 0x7240df84ad0bf2)) (q (w 0x148428882cf01d2 0x6541d3832b05ca 0x7e41cd815702a6 0x54c08e83a705a2) (w 0x5438880d9053a 0x25404780890026 0x1ed437380570106 0xcac19d833d05ea))) (q (q (w 0xc1c01e86a2811f 0xbd40478347016e 0xcac19d833d0dce 0x9f426c405780ae) (w 0x54c3b38154811f 0x15e02b85be818b 0x2dc18380130d45 0xbd437380d9868e)) (q (w 0x3a6195833b067a 0x3fc0dfc4bf0419 0x71c2fe41c98af6 0x7c40908706859f) (w 0x362090c0ff0416 0xb3a044c7b50112 0xd1c05b80fb0292 0x1b9c0e485f7059a)))))) (q (q (q (q (q (w 0xcac19d833d05ea 0x22207dc0570166 0xcec19e82f50dce 0x2042cf40898656) (w 0x2dc05a803f01ae 0x17ec2ff84dd059a 0xcf417a83710dce 0x1b9c090832b0676)) (q (w 0xcac19d833d05ea 0x7242e0403f8112 0xcec04480fb007e 0xb9201fc0570656) (w 0xe5c1cd84ad0eca 0x15e02b85c08103 0x8340f781790edd 0x55c0ca80570416))) (q (q (w 0xcf417a801502a6 0xcac01f803d0676 0x414106403f871a 0x8c093405784aa) (w 0x1ccc1a380b7016a 0x1cfc05940898a02 0x13e416a81f1076a 0x154c1a380b70046)) (q (w 0xe6c172855d0e66 0xb0c373833b05ea 0x11c2059c32b067a 0x9440fa40fb843a) (w 0x9b426e82ba820b 0x49e11d84708243 0xfb20a4c01309ad 0xa440b94153827e)))) (q (q (q (w 0x7d611681c9851a 0x87607c82550419 0xf5a11dc299052d 0xa5e07f81ed01f2) (w 0xf4214cc559076d 0x1e7a166c41f07fe 0xbd439442cf84a6 0x199a168c33b067a)) (q (w 0x1eb419e42df81fa 0xe341cb839b0676 0x15ca17dc32b05c7 0x31e3868369018e) (w 0x181c30a871f0bf5 0x25c39b43238c7a 0x49e0f9812686d7 0x3c42d980ef0b55))) (q (q (w 0xe0e26f867c81e3 0x9721d8c27b0a55 0x66c32e425d8f1e 0xe342e543bd833e) (w 0x51c01f85a887af 0x10661c68362807f 0x3b42ce403f807e 0x7b406044378b8a)) (q (w 0x172c07785bc8183 0x12c613386648957 0x62421584b90709 0x19ac0e985470cca) (w 0x48624c826d0242 0xaec15a828d0cc9 0x1aa433285908313 0x198a15ac18904ce))))) (q (q (q (q (w 0xf7409842bb88e6 0x93c12a852a870b 0x12f6053800c8857 0x582070c0e10b39) (w 0x3a20f3c1e7080e 0x32035c06b012a 0x17cc2f5861f0cee 0x12fe07785da812b)) (q (w 0x1b2a1c2c38508e1 0xae226bc49b0222 0x6e415442b98962 0xfc2df427b84f6) (w 0x137e0cd81308963 0x129c1a183a306cd 0x4ec3a54367866e 0x14062de85cf0526))) (q (q (w 0x972287c7330101 0x1bc41da8685046e 0x1d1c2e885010b9a 0x172c2e1838303f6) (w 0x14fc25884ab095a 0x12b43b2839b0ab2 0x8f212ec39d072e 0x135c36185cd0366)) (q (w 0x1c2c00b8698847b 0x99432b8665026a 0x19dc2e88501047a 0x170c2de838303f6) (w 0x1d94258825d0b96 0x12ac195833b095a 0x16a211ec39d06ce 0x171401f823d00d6)))) (q (q (q (w 0x12fc303423d8b82 0x195438e825d89a2 0x48225fc0d701e2 0x16cc2dd812189ba) (w 0x181c38e863c89a3 0x7d405380948a03 0x8642f5860f03f6 0x83c15d810d021e)) (q (w 0x11cc2c480948433 0x7ec0fc822b014e 0x17ac3078291026a 0x140410c826d0cae) (w 0xfc25f84d100d6 0x1c2c12587768433 0xebc19a424b851e 0x1bc3bc824b0bc6))) (q (q (w 0x7ec3aa801b00da 0x195412e826d066e 0x197a00dc0d701e2 0x43c006866500de) (w 0xa4c0fd81f704da 0x181c31e83230cee 0x484307406f8bc6 0x193c0d980c681e3)) (q (w 0xe0c2f586470d86 0x2520fbc39d0242 0x4d40fc801700da 0x7dc13286570cca) (w 0xfc03780f10242 0xe7411e82190036 0x134403584b106ce 0x8f401f82190036))))))))) (q (q (q (q (q (q (q (q (w 0x5e2588367073a 0x171200dc03f00d5 0xae40c44017802e 0x1374077801b0bea) (w 0x17dc2d685ff0bb2 0xd9c25880170bf6 0xe1200bc23d073a 0x88c11284d5050a)) (q (w 0x5e20c801680d7 0x10ec19c81c3018d 0x14942ca80810582 0x1464290852909da) (w 0x67c0f980290262 0x192c111822707be 0xe5c1c6832b068e 0xfc13e836b0736))) (q (q (w 0xcac161808880df 0x2041cb80d9007e 0x22625687650656 0x182a04ac1770555) (w 0xf4c1d983b90e9e 0x182424d8111080a 0x148419e82bd0586 0xfc19580810a1e)) (q (w 0xcf2049c093068a 0x1732044c32b0112 0x10141e840c78586 0x135c12684c30812) (w 0x24c39980c70222 0xaf425685a90112 0xe5c32782f505ca 0x15cc195833d0736)))) (q (q (q (w 0xe5c32782f5071a 0x226195833d0736 0xf841f284d301f5 0xf4c1d983b90b6e) (w 0x16d4202849b0222 0xd1404c84f90586 0x9f4037801b06d6 0xaf417a82e50112)) (q (w 0x5c195864f067a 0x5e1cd83970962 0x5a00dc43509b1 0xa9200bc5c10832) (w 0x173a037c4d90f02 0xedc23881eb0e7a 0x24e35a82a48113 0xe341cd83970f59))) (q (q (w 0xe3405980168133 0x3c00640c78b52 0x2ac05380c7058e 0x12b43b285230a92) (w 0x114a007c3970736 0x1d3c04440c7886a 0x541a2820b08da 0x2cc16380e90002)) (q (w 0xcac1c6800f0b52 0x148c2a485210ab2 0x2041cb839b0eca 0x5c3cb8419095a) (w 0x61ce85bd007e 0x193c00080990f2d 0x601f85bf0b86 0x1122007c4db0565))))) (q (q (q (q (w 0x5f40844081863e 0x11c41ee82d48113 0x88c28f84d50aaa 0xe6c1a2806b044a) (w 0xbd400a869e80d7 0xd1c04b833d0416 0xfc1cb839b00d6 0x419580c103da)) (q (w 0x6195833b002e 0xa6a00bc03507d5 0xfe0fd86d103ea 0xcea035c04d03cd) (w 0x4ac1f1409786f6 0x104420940998862 0x3060cf84d88167 0x36622b830508a5))) (q (q (w 0x31a049c27f0125 0x5438740c78372 0x3be019800c81d3 0x1c9a078c3c10679) (w 0xc8423140fb81c6 0x4ae1c686148243 0x4220c4c3610b95 0x426104820b04aa)) (q (w 0x13ca0f3c2770761 0x7ce11b81eb82fa 0x79421181c90565 0x7e607e829683ef) (w 0x15aa10cc26d0b81 0x1b4117423d81c6 0x8ac35d80308497 0x6360c6806284bb)))) (q (q (q (w 0x45e165811707a5 0xb24175831f08c5 0x9961e684b70b2e 0x1d2a0e2c4950389) (w 0x19940b0426d8402 0xa1c242826484ef 0x99620f849508f6 0x99200bc01707d9)) (q (w 0x7c4168426587fe 0x199c04484cc850f 0xa5e16484268113 0x16a15cc42302e5) (w 0x10f41a0405b83b2 0x12e421f817283b3 0xfcc39842c1890a 0xb2e27a842a8593))) (q (q (w 0xb5619584bb05c5 0x1d4a171c1b90855 0x128402f430583f6 0xc7e0fd870080bf) (w 0x76208bc49b022d 0x12842d041d987f2 0x7de26d81f68647 0xae2195c283089d)) (q (w 0xae626584750972 0x82a19ac18108a5 0x3942d4433981fa 0xd163d886488683) (w 0xee4164818b0231 0xd1e16a85c68317 0x4ca1b3c1f10415 0xb8c15441338042)))))) (q (q (q (q (q (w 0x172a171c7af054e 0xe341a3c34706ba 0x17602e80d486d7 0x5ca1c1c35d07ad) (w 0x7dc23143858352 0x70c3d741f783ca 0x178a1cbc2a70556 0x4c1e4439b8d7e)) (q (w 0xe5c0b2842a873b 0x25410642e385c6 0x9e41f8409584aa 0x1a921cbc2ab054e) (w 0x172a08fc285023e 0x10241ea43af86be 0xb2624a82c88763 0xede0f681250449))) (q (q (w 0x62a1eac04f0d1d 0xae20c5c41f07e6 0x112422f42b98d52 0x9fc0da82a887bb) (w 0x4ce0998150836b 0x17121efc6fd0b81 0xf4399441389b6 0x2ec083839c8833)) (q (w 0x9dc146826c873b 0x109e14686d884db 0x1672218c6eb039d 0x33c05a443b81ce) (w 0x1a5c19d40cf819a 0x10fe1c185c6887b 0x1722224c2d50b91 0xd2c2e3445f887e)))) (q (q (q (w 0x1a04354445f88be 0x112422f42ad855a 0x964155447b86a2 0x4c37744b1837a) (w 0x2ec19f833b003e 0x8c1f244b9816a 0x2e60b380b90042 0x59e30282d50c05)) (q (w 0x10721f2c0010c25 0x1c6a25fc52d0b1a 0x8042cb44d1862e 0x134e12b82a48403) (w 0x135616a83830c45 0xe82164c41f0591 0xcbc19d44dd8aee 0x1d5c2a0825e8a03))) (q (q (w 0x32e06580d28a1f 0xf82069c6eb0399 0x154c288c3e30d56 0x15ea2a4c55d0a8f) (w 0x1f439745578816 0x134e0e384d28ad7 0xaaa0fac6af03e9 0x15fa2b7c18102f6)) (q (w 0x5dc10645738772 0x14c1d6457782f2 0x1094090458586f6 0x16262a9853c8243) (w 0x152606187170a91 0x1bba2a3c5470a4d 0x5dc2b2459186f2 0xaca0bbc40f0d0e))))) (q (q (q (q (w 0xa1427042018402 0x127c33c440f8506 0x103e13e840e8b3f 0x9922d0c03b0175) (w 0x132a2d6c4db0d52 0xfa424384cf08b2 0xfb222cc4790916 0xb641dc83f5035e)) (q (w 0x6be22184470942 0x1a42221c3890a91 0x2a4117444781ca 0xaa2054c4a50406) (w 0x6141c2420382f2 0x19a405d43858486 0xb1600982c488f3 0x216042808b09dd))) (q (q (w 0x22e25182db02a5 0x4541e781910d95 0xb6e1fa849b0772 0x1c12121c2430cf5) (w 0x126c038824300e6 0x19ec036870480e3 0x1c424882450492 0x126c0fd83b90946)) (q (w 0x4f416d817280db 0x7ec125407180da 0x85a039c4a300e2 0x126c08a83cf0322) (w 0x4f40d88172827b 0x1b403883eb00e6 0x1b60fd83b90946 0x15fa038c5850bf1)))) (q (q (q (w 0xee4251813f0066 0x45c036800d03f6 0xb740a940338772 0x2a4006406d8946) (w 0x2a600085c880e7 0x1bea09ec0db0b79 0xfdc2df413f815e 0x64605485c682a7)) (q (w 0x1a6a019c3f50065 0x194c261806f05f2 0x12b42628369095a 0x892037c65d0612) (w 0x114210bc22309be 0x123c3604243897e 0x5ec26142458f02 0x19c2124c259054a))) (q (q (w 0x125414b424b893a 0x8ce2528232852f 0x62a132c4db04c9 0x136c15c418b892a) (w 0xae623e82c0854b 0x11c20fbc4db03ed 0x5fc35042998532 0x8aa160c25b0d26)) (q (w 0xf94308422b8392 0x88a16ec61d05b7 0x196a11cc239046e 0xda625083b907ea) (w 0xf9616a83830c4d 0x17b21fbc4a50c15 0x68c1f344878706 0x1dc07743e78336))))))) (q (q (q (q (q (q (w 0x1a32077c1fb00f6 0x11e4165448b83f6 0x166416b82ea8923 0xeb41b884cb096e) (w 0x30c38a84e70a1a 0x165417687810896 0x4c428c85210a52 0x8843d28391023a)) (q (w 0x129c1d185d50e4a 0x5e41c4824d053a 0x123c10980910922 0x111c13e87390342) (w 0x130216bc3d901ca 0x9142fc80b306fa 0x12b432e82510722 0xe2424783d905ae))) (q (q (w 0x3940d0817904fa 0x9b2122c5cf088e 0x106405d426d8276 0x153c16242d7816a) (w 0xc2162c0bb05ae 0x10840f040318362 0x7862b786928363 0x10a216bc5030ab9)) (q (w 0xc9c02142ed892a 0xe7c16b404383d2 0x512066c399019a 0x5ec06942d7805a) (w 0x1702069c45108aa 0xc1c1f043998cae 0xe8e17a86c4860f 0xb12096c0870259)))) (q (q (q (w 0xb161e483c705ee 0xf1e1c180010c49 0x1b521e4c1fb0e81 0x11242ea441986ae) (w 0x106620c81888843 0x206231808108b5 0x21c04881f90ccd 0x49435283b70506)) (q (w 0xede14286d683f3 0x692214c47903b9 0x66c0f541a5891e 0x88e11282230472) (w 0x1b4a17bc2f70da5 0x1b3419f80150786 0x4a43bd44478cce 0x806100825c8893))) (q (q (w 0x64212ec1df0241 0x69a231c35d06a2 0x1dd427841a7855e 0xaf437c42af8c42) (w 0xb401582288923 0x165c21283dc8057 0xb9c14681c90522 0xe8c196824085cf)) (q (w 0x5fc10643dd867e 0x1722212c25b0d26 0xe541c685bd0d66 0x129e23185cb0b82) (w 0xc8409083f905cd 0xd3435f862c8243 0x4841c383830526 0x724211828d0b2e))))) (q (q (q (q (w 0x1e0c311412189b6 0x177a173c5f10c72 0xabe15782d5071e 0xe542eb80ff0bc9) (w 0x118c17386dd09e2 0x174414885ad0526 0x48424b84a706e2 0x724211847508c6)) (q (w 0x3ca090c5d109b6 0x204193826d009e 0x48420382b503ee 0x118c0e485970846) (w 0xa4c14685d109b6 0x13e14886a90522 0x159407f83950bad 0x2041ca85e48103))) (q (q (w 0x136c1b884750812 0x129410040818ba2 0x136c02786730243 0xf9431841c98ba2) (w 0xabc1c186bc83ef 0x18b2040c1f70102 0x724040826d89aa 0x13c33984a708c6)) (q (w 0x2062e8826509b6 0x17bc2d8823d0b49 0x3fc07182c48393 0x121c2d785a3076a) (w 0x7241c182d5078e 0xadc09081f704da 0x19cc25384630102 0x174413284db009e)))) (q (q (q (w 0x2c04e81a68103 0x109c152836f0192 0x8042cb847308fa 0x19cc04086f50566) (w 0x2062e884db009e 0xacc0ef80bd0af1 0x3ca05ec4db0dea 0x165c2bc842701a2)) (q (w 0x1bd415981e903be 0xbaa05ec0bd09b6 0x12dc15c81d904ba 0xfe425180bd090a) (w 0x136c02784630102 0x75c15940818ba2 0x174426d804f0102 0x16fc07f820c8103))) (q (q (w 0x172205ec24d0b9a 0xf1c31740c986d6 0x129c05e808081a3 0x11fc2468030817b) (w 0x107c0c5811908b6 0x81405e83ff092a 0x9bc02784db094e 0x174404086a903ae)) (q (w 0x11c25e80f28063 0x9dc1ea806b0efa 0x101c15a82ad026a 0x1aa413381d70062) (w 0x174426d84630102 0x14942a1828a8063 0x13e1278770808f 0x1ae0da842b072d)))))) (q (q (q (q (q (w 0x14b2040c53705c5 0x1c2e040bd84b2 0x14e02985f8800f 0x81a079c11d0645) (w 0x61c02a411983da 0x137202ac06500c2 0xb5430940618966 0x10cc05940658c22)) (q (w 0x61e12d85268243 0x17020c5c53f04bd 0x3c410541a78b36 0x1eba078c46d08d6) (w 0x7fc2e041c983c2 0x10d435a845483af 0x5fe0bf868683b3 0x1702086c10d0b81))) (q (q (w 0x8542e041df8422 0x7a611885c083c3 0x17020fbc26b0b81 0x83c2e0407d80fa) (w 0x1de03b85c083ff 0x170203dc07b0b81 0x12642e0407f80fe 0x81624e85c08403)) (q (w 0x1702103c49b0b81 0x7ec2e0410f821e 0x7f60fe85c083f7 0x1702088c1110b81) (w 0x9c42e04115822a 0x84636585c0841f 0x170210ac4930b81 0x1b3c2e042318da2)))) (q (q (q (w 0x99e13485c084bb 0x1702134c29b0b81 0x11dc2e041ab8356 0x87e10f85c084d7) (w 0x1702136c6b30b81 0x742e0407980f2 0x27e04f85c0803b 0x1702137c6510b81)) (q (w 0xc142e042718e8a 0xa2e24185c084ef 0x1702146c31f0b81 0x1c142e0403f807e) (w 0xa9626b85c08537 0x1702156c2bb0b81 0x15ac2e04117822e 0x92e12585c0855f))) (q (q (w 0x1702019c0330b81 0x3bc2e042b38916 0xad61e485c081df 0xade16186890eb1) (w 0xae619e846f0415 0x402009c0130022 0x77405b41018122 0x3a6074820c8577)) (q (w 0x7b4112811f0f39 0x3f407c86a50506 0x2f612880bc844b 0x18ac31e834b0c6d) (w 0xb1623d85ca8587 0xd1c2ea42c38586 0xcbc27442c38586 0xd642d98039067a))))) (q (q (q (q (w 0x161c2c5854d058e 0x115407e82f3083a 0x1ab40aa815108a6 0x17c4056821f0062) (w 0x11ec31685e30c0e 0x12ac158421f85f6 0x129405681f503b6 0x18b42f186070d52)) (q (w 0x7d61a885c883b7 0x175417d821f03b6 0xd4430a41db8586 0xcdc2ea81db00ca) (w 0x65c0cd81a30586 0x59413f8289050a 0x17a032c2750326 0xe8c223419b835e))) (q (q (w 0x6be256837b067e 0x16320edc1910ba5 0x87e20d825f0a82 0x14bc27c85a1039d) (w 0x55a144c3310ac2 0x68c35242c38072 0xd442e5419f833e 0x172c1a686d48347)) (q (w 0x72415342e386ba 0x5ec1c583108393 0x24c155837d06ea 0x95c329871901ca) (w 0xa40974093895a 0x4be0df84f08053 0xf3c15e80f70571 0xec419f417b879a)))) (q (q (q (w 0x7643b587b0837f 0x80c1534257885e 0x11942a885108407 0xae622784d90a4a) (w 0x65635a81950f61 0x8e4113812909c1 0x9432641298122 0xbbc25c40258d4a)) (q (w 0x10bc2214227867e 0xb9e1aa85a88473 0x30614280c10d49 0x1ae38884f500d5) (w 0xbc43d2827f0edd 0x12b433a842f0d0a 0xbbe217834485d7 0x13aa152c2a50b7d))) (q (q (w 0x8410b4305810e 0x145c18286db016e 0x1752044c0890a26 0x7b404442178dca) (w 0xc463ad806a8113 0xc7e04d80030081 0x72405e86b50a0d 0xc641c4855905ca)) (q (w 0x16fa05ec4ad01ce 0x4442df40e782c6 0x1dc0eb81e08223 0x7261ca85da82c7) (w 0x6aa172c3590b91 0xe3417241ab814a 0xd7c0ed43198b96 0xb96172834306ca)))))))) (q (q (q (q (q (q (q (w 0x1b9432743198632 0x1142df432185f6 0x57e0af85be808b 0x14b211bc237089d) (w 0xa9c1558279037a 0x1b8a198c1b50f22 0x19400d43458612 0x186179806080cb)) (q (w 0x55a1a3c2f3097d 0x104434141338266 0x4f609e85a886bf 0x1da21b2c3410b95) (w 0xe6c17280a501be 0x28617280a50142 0x37e33083590151 0x174c1ad83210b91))) (q (q (w 0x37e03e866101be 0xb962ea82170ca5 0x28406f804b0875 0x1d42025c36301ae) (w 0x2e02c80ab0016 0x8bc14581830319 0x2c1748055005a 0x8ec055800903f6)) (q (w 0x63c031400980b2 0x1641928009030a 0x8ec1b280d701c2 0x12c2d4804b027a) (w 0x4f406b80ab0e6a 0x1e400e40098096 0x12940a1819102e2 0x2e0f482290872)))) (q (q (q (w 0x2c056835d0321 0xa740a3865306e2 0x9dc006400b8976 0x7605680a70322) (w 0xab4006807504e5 0x64403c82770462 0x7a42398481094a 0xab200ec1fb003a)) (q (w 0x50c0c8817100f2 0x1660f48229094a 0x8140d3824d0015 0x2b40538191001a) (w 0x742df81fb00b2 0x1ba005c29d0976 0x3dc37981510542 0x1e40d381e1049a))) (q (q (w 0x4740c8800d040a 0x1d2c2e680ad014e 0x2c1ec80330536 0x7ec25d801d0b7e) (w 0x12c1b2813d053a 0x2b40f4400b8012 0x2c2ea80c9094a 0x972005c04b027a)) (q (w 0x644064820500f2 0xa740fd800b06a2 0x26004804b06ca 0x24005c4190ba5) (w 0x18141c181668013 0x12e17c83ac803b 0x171a02cc4070b7d 0xbec21f406380f2))))) (q (q (q (q (w 0x10e076804280eb 0x652050c1fb0455 0x10d409040a78332 0x37e0c0821e8157) (w 0x16fa05cc3b50171 0x74c2df40e1821a 0x4860f185be821b 0x16fa09ec1e50b7d)) (q (w 0x10042df41438806 0x5c620285be82cf 0x16fa0c1c3fb0b7d 0x1342df418587fa) (w 0x43e08785be809b 0x16fa09ac1350b7d 0x4ec2df4137826e 0x44e08985be8277))) (q (q (w 0x16fa024c0490b7d 0x56c2df41398272 0x5660ac85be82b7 0x16fa0b0c1610b7d) (w 0x51c0a0415d82ba 0x46e0a3811a8283 0x51e103811107a5 0xfb20b0c13d02c1)) (q (w 0x7ec157418d8276 0x636251818c831f 0x656149813b0451 0x1ca0ccc6b50861) (w 0x11bc14340198032 0x74e252878680e7 0x13d20f1c13b02b1 0xe443ab41e58a02)))) (q (q (q (w 0xe940ec85f8843f 0x8c6256837d0722 0x6a609a81a90451 0x8e0118027016d) (w 0xad2013c13b03a5 0x43c0ff41d3821e 0x81401f425d80f6 0x9c60888270807f)) (q (w 0x151200ac0150ccd 0x79e0de83f103ce 0x9ce09d81530ae5 0x7dc1cc81350141) (w 0x5cc07080e68143 0x4de0ad8137005a 0x9a20fbc0e10421 0xaca04ec09d00ee))) (q (q (w 0x7da057c139015e 0x4b20fbc201041e 0x10a405a412d812a 0x2e4169874e841f) (w 0xafc3b040b9876a 0x364029845684ef 0xaf419f4053895e 0x13407340d987a2)) (q (w 0x7ec01342878242 0x82c248833e804f 0xee41fa82968517 0x107436481d4852f) (w 0x114c18981810e56 0xe4c03341d588aa 0x1772033c0dd0186 0xaa206ec37b037e)))))) (q (q (q (q (q (w 0xcf20dfc4d30012 0x2940f4429b858e 0xdec1e585dc83d3 0x130c1bf87208543) (w 0x60426042ad898a 0x21c10942af898a 0xaec29342b589ea 0x1bfc09682128577)) (q (w 0x133412780e503da 0x39a096c0e508f2 0x12602481710226 0x1b6a089c2630759) (w 0x7ac266421383ba 0x2f40cc41eb8cce 0x2b42d540bd8716 0x93e11b84f28333))) (q (q (w 0x9f408c80250595 0x7cc1054119823e 0x2940cc41f38412 0x98e11d86c68333) (w 0xee41f9841f02f5 0xba61fc84588597 0x6920ddc1bb08a9 0x676142819d0ed6)) (q (w 0x61a0d2c0990a8d 0xce417b418784a6 0xcec19f84c108de 0x1c541af42f78952) (w 0x39a17cc3890a6e 0x19fa16bc15b05ae 0xa4408686f70092 0x6141dc808b002e)))) (q (q (q (w 0xfaa00bc4a30276 0x22e1dc813b02a6 0x1eca0a9c4b30ab1 0x16c0a2429186fa) (w 0xd9c188405b82ba 0x5a40988220828b 0x14ec276825f0a32 0x5f41118305010e)) (q (w 0x149c32c821282bb 0x7b40cf819c8427 0xdd43bf8558833b 0x131c205852b06fa) (w 0x9432c419f84a6 0x7b41db81ea85f7 0xcd2182c42f0656 0x128c045431182f2))) (q (q (w 0x22e2e785cd0b86 0xfda0cac0ad0329 0x21c08c43218942 0x6542de41198d6e) (w 0xaea0cac5cf0b86 0x5fc10642bb8f4e 0x18aa0bfc3110aee 0xa41f1432588f6)) (q (w 0x82423681ef07c2 0x15640c54029849e 0xcd623d86368317 0x11a0bfc42f02fd) (w 0x1e9c342842507ce 0x11c1a2865c86b7 0x1b4246813e86bf 0x4f40b0815b0032))))) (q (q (q (q (w 0x172a00cc13b0306 0x1254165406d872a 0x96c20b8692827f 0x1ad41de815482c3) (w 0x94c266425b895a 0x29c13f879284a7 0x7600e860e814f 0xb2e266817d0ccd)) (q (w 0x12b435a83bd0d59 0xd9627984cc86c7 0x3ea1b7c5370a55 0xdd606984510e9a) (w 0xdd41bec42d0115 0xb8418b84f3099a 0x49a1b7c52d06de 0xe9c2b4833f0ab6))) (q (q (w 0x11e400a85190a3e 0x1a9401287730262 0xa0c26683890e72 0x1dc41be824e86eb) (w 0x18fa1b7c36f06ea 0x173a1c1c63908f6 0x112c2e18383002e 0xdb200bc36f06ca)) (q (w 0x15b423883a1065a 0x146428f851d0ad2 0x1ce435280250262 0xa0c195808d0612) (w 0x1dc2141c4b503de 0xa0c045842d046e 0x1caa00bc36f002e 0x12cc1c88453062e)))) (q (q (q (w 0x10d4060848f033a 0x170c13985cc846f 0x8dc2e7808b006a 0x8de00b81930896) (w 0x114c38682f309b9 0x10d4247808d033a 0x170c1398382811b 0x2340458445006a)) (q (w 0x64c11b80650966 0x5e005844b002e 0x1d640f9802502b9 0xd60f68667099a) (w 0x22e3cd871508ad 0xf140e682f501f5 0x14b42fc879b0116 0x11b41c485250a62))) (q (q (w 0x11c2045c4f30412 0xc6c034811301e2 0x2ec00f80410136 0x2da046c759016a) (w 0x157c00280690082 0xefc19f800588e2 0xea40e684570786 0x14bc04680e3074e)) (q (w 0x148c29c84fd0a12 0x23610587590aba 0x78c302818507d1 0xdc17a83c50766) (w 0x1205bc0bb075a 0x14417e82bf0782 0x14d4299850509fe 0x38c1d381cd0a62))))))) (q (q (q (q (q (q (w 0x103422b81b3016e 0x3dc1c4808d062e 0xe543ac820b0b9e 0xd404581ef096a) (w 0x16219842d002e 0x8240f783910115 0x1600b8005049e 0x82a028c01f0175)) (q (w 0x14405a408b83a2 0x2360c283ee80a3 0x4ec2ea847b0c5a 0xd42e7842d0b86) (w 0x18b2002c005002e 0x33c02340b7866a 0x82423481ef09b2 0xc9431140cf849e))) (q (q (w 0xd400280ce8227 0xc6c0dd4005802e 0x64e001809a819f 0x11a429f825f0411) (w 0xe4400d83890ab2 0xea41ce419d82d2 0x1020ddc75908da 0xea427e80bb00a2)) (q (w 0x11540dd80418a7a 0x33c268819d032e 0xd340894197886a 0xc0c22883c3067a) (w 0x19b422841bb816e 0x6ec0c541cd881a 0x73400b82090416 0x11a423284670966)))) (q (q (q (w 0x5a421a819700ca 0x17140058017000a 0x2ec028831e800b 0x12c2284017816a) (w 0x12e1be8081062e 0x1722032c13b0b85 0x10b42e78065011a 0x194268808080cb)) (q (w 0x2c07282450096 0x9f417d86948097 0x22c18a8152811b 0x114c22a8109081a) (w 0x72c01d81f100d2 0x13dc27f80170136 0x22e02880bb016a 0x21426c80110d15))) (q (q (w 0x2d405d808b0502 0xd7431640118a2a 0x90a042c5c7069a 0x1b9c1d082e10606) (w 0x48c2e34085810a 0x1c34151843c8117 0x9dc37385590702 0x36c042808b01e2)) (q (w 0x15f404680650022 0x14b429585270aea 0x182008c04b009e 0x1154386801b0f26) (w 0x31c21a827f0f1a 0x1600280110372 0x4601a837503d5 0x11240ae81070b99))))) (q (q (q (q (w 0x133407b82c90022 0x1a9200dc1ed0cce 0xa1416c808301e6 0x199c00886370446) (w 0x60c0f6801b099a 0x170c01885c48023 0x1744008801b8016 0x187c00c860e806b)) (q (w 0x173c00880350c6e 0x18ea008c0050ba2 0xd2c2e5403586a2 0xadc23d86388097) (w 0x4fc111809102ba 0x12c08984cd0cce 0x18f201ac03503da 0x182a01ac03506a2))) (q (q (w 0x12e32186190062 0xd4430a80190c0d 0x4405b80350096 0x4600285d10016) (w 0x6609d80ad0645 0x18342f4818505b2 0xd2201ac6410c66 0x8241b8824d05d2)) (q (w 0x20c28581f10a02 0x2ec05a80510026 0x4e16c834d0b8e 0x4c30780190bd5) (w 0x17240c1832105b2 0x9141ca80350b9e 0x1722009c00b01ca 0x4400280130346)))) (q (q (q (w 0x11e41d3833e800b 0x180a008c089002a 0xc4301401384e6 0x4c31240158c22) (w 0x1603a80048027 0x6542e240198596 0x12e11d8232806b 0x634246822b0b89)) (q (w 0x12840ba85c30276 0x1862e782d9030a 0x1b9c1c0854b0ae1 0x10f438782f5058e) (w 0x83407280130206 0x9542e7809500ae 0x173c16c834d00c2 0x17540648019000a))) (q (q (w 0x7b419c8118800b 0xda408e82248027 0x21c19482d08033 0x6431282230106) (w 0x1d2433381010412 0x7b419c82d90942 0x4c00285cf069a 0xe442874013800a)) (q (w 0x1e0c00cc20d03de 0x66c2e680ff0992 0x2b414980ed00ba 0x171c2ce80670b7a) (w 0x2c018823d0896 0xd3416285c30b8a 0x159c3c5879280af 0xd9c03484c9029e)))))) (q (q (q (q (q (w 0x2ec00f806b03e2 0x15c0728331016a 0x68c00985cf000a 0xb0c01e8798803f) (w 0x5940e081570266 0xc430b405781f2 0x6042bd805d8c12 0x174400a813f041a)) (q (w 0x2c1b3834d00ae 0x142e7821d01f2 0x3242ea801f0026 0x82c00c84f0800b) (w 0x1600285d48027 0x173415b85910d71 0xe4413283db08e2 0x93c25a8221004a))) (q (q (w 0xb2c0f581f3049a 0xedc2e382090b8a 0xc142e8800503da 0xa200cc005069a) (w 0xb4a00fc42f02fe 0x6742c483e70046 0x7c12b83170626 0x1d0a00fc00502fe)) (q (w 0x1214104828b049a 0x3a2011c49502f6 0xdcc35184cf049a 0xcf419d82f506e2) (w 0x1214011846f0722 0x17424a841f02f6 0x6a012c5d10016 0xdac2e48019003e)))) (q (q (q (w 0x6e17185c68033 0x11b40a781d50411 0x10bc11c80c30176 0x75200fc0fd01fe) (w 0x93c0db8257062e 0xe9c21e4029885e 0x3fc07e801f0052 0x6c009c17f0026)) (q (w 0x7e00280190686 0x2c01283ff00b9 0x7bc06f40258ba2 0x13242bd820d057e) (w 0x5401280ff0d4e 0xb8c0fc800b003e 0x188200ac0050032 0x74018838d0026))) (q (q (w 0xb8c0fc801505b6 0x4e002800b0032 0x4241da87170171 0x5c04d803b03e2) (w 0x13dc2aa85150a36 0x144295852709fe 0x13c04a80b50176 0xe541a180a701ca)) (q (w 0x3240028013025a 0x115418b8080802b 0x8a00bc1c7085e 0xffc20f805100e6) (w 0xd342e385d10b9a 0x1c4400b814501fe 0x54009800501ca 0xaf434480228033))))) (q (q (q (q (w 0xb341ff841f0c42 0x3dc07f80d105c6 0xe3400b81450c66 0x1400c800b01ca) (w 0xc1a002c0150026 0x9f404782b908ca 0x175400282c48027 0x77401086da800b)) (q (w 0x61c3d382130576 0xdb42b14015899a 0x5ac00a80030eb2 0x7b421287a7030e) (w 0xe25680c1099a 0x1094001819f0021 0x6bc25680c1099a 0xe00284250006))) (q (q (w 0xe2405582310d61 0x14240c940118cba 0x14f40208051016a 0x76417880cf0752) (w 0x12b40088047086a 0x172200ac4250f4e 0xe341ca8003006a 0x16a001c0050126)) (q (w 0x4f40268043064e 0xb8c30885df0b46 0x38c2e881af00b2 0x83c17c80f701ae) (w 0x149c296852b0cce 0xedc1ca821b07b2 0x5412982c103da 0x4bc15083dc802b)))) (q (q (w 0x171c37280970bba 0x12b41c88425002a 0xe540018123000a 0xe1c680050126) (w 0x2c00184630b95 0x2c000845e8007 0xaec0a58224802b 0x109416f811f0cce)) (q (w 0x1a41ad8298802f 0x13bc05a82d303e2 0xe2429e83a90aa6 0x76401e803905e2) (w 0x44023825b086a 0xe442ab87a7084a 0x19895a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,3557097497),(2,8321933337),(3,8412152194057900466201),(4,100609676443681),(5,120),(7,9335137974922853712048),(8,4612194978515755941932),(9,33249260456026792245182508),(10,1843287),(11,562980193548181529),(12,20771479586610885040791844168472444953),(13,84),(19,8523364136589279526952),(21,104465886683271),(25,127008962437172),(31,9076757451601110794292),(34,84121834545192),(36,125905893629992),(37,7932924208294994952351),(41,309519165960628739777614954540),(42,62871669612198455084646532),(44,16175145000),(47,130857387729111),(49,81922609545268),(54,1835039),(55,4612190477665109000252),(56,2535541388028047405901083754987552),(59,84122639949876),(60,117107988676660),(61,84122639835188),(62,117108257234996),(63,117107988668468),(73,563003284097769497),(76,508963389318815791),(78,74357940782199408543555636),(79,968358592548855860),(80,9076667382909312073768),(81,100615582834820),(84,14362288213),(87,968374534258720808),(89,37783101318059662709833774),(94,20771662165438844146949379631884861472),(98,88255274414892394825711620),(101,65893320078456071595901070),(102,342308209048150041),(105,279807697290302658488111005712),(108,8707908163809546305621),(110,73752924623181822760329301),(112,95118829191208),(115,1044931881580167208),(117,436884902143926289),(119,9076694401206528942132),(125,508960090381033489),(130,68726725025851),(134,106114751782952),(135,90718635196456),(136,125905154768936),(138,125905692565556),(139,1044961022799028276),(141,1026915284114505769),(144,106114751537192),(145,1744982),(147,441397847553171511),(148,158475065629483205501621837831),(149,123158187925568),(151,563009882509713444),(154,100617059360808),(155,70124560519167615516966952),(156,100616522227752),(157,127005875298344),(158,132504104607784),(160,819750800901324841),(161,136904835899432),(163,8560320698773867495464),(164,37936372719621),(166,247720521641435143),(172,792724804889280552),(173,1044931881714614312),(175,1044926384022028328),(176,68726255165485),(177,1098968479300739124),(179,132506789388328),(182,105565935476894),(184,15638241320),(187,62129320009773),(194,15638257704),(196,2039904),(199,959370087005102132),(200,14363033721),(204,968374535332282392),(205,1080990919531618510),(208,35737819283488),(210,2292184663154737345834118323560492),(211,1098981675117879348),(212,824256050333138984),(213,9076766458802043297844),(216,77380144830940816776470673),(218,35737282355232),(223,55312968442330208312623145),(226,9335137996365948010660),(228,100066162122806),(233,7859137218253643218984),(235,12013690932),(237,16644751572),(239,1098981675118133300),(240,1098976176620339252),(242,1824008432324231172),(243,14905261975772955222054),(244,9076766462650870865972),(250,1843286),(251,1139511322648936488),(253,12282388532),(254,12550823988),(255,103365100077108),(256,16980549684),(257,35738289020960),(258,16443416628),(259,16443547700),(264,1098981675453677620),(266,1153058409375260724),(267,138552692973661),(268,139101174472756),(271,224306882388053),(272,33539064520742),(275,3394583760066339667993),(276,104465886920854),(281,7932955736241568268447),(284,34155954874798553921396768),(285,105015642783903),(287,105007723020320),(288,33853944789827131569438764),(290,36573769616018470957547545),(292,563017027993190445),(293,117110606028852),(302,846760851511083048),(304,1761364),(305,9076622338665963839638),(306,1139543212245393596),(307,139100905914420),(308,74357940782199408342237236),(309,124807187562548),(310,968380035038961716),(311,84122639843380),(312,1031424929914322984),(317,508942495712141344),(323,1044941227429077032),(324,10231515111921347103787065115611636907383384588294),(326,1031424930250530868),(327,106115691282591),(328,37782510950185111554211884),(331,139103724937421),(333,11953940566461274226692),(338,1031427681042202664),(342,2535603291679657116643798167175212),(343,68727664771117),(345,968374536339898420),(346,122407318197095717618630660),(353,216195324518277127),(359,68723436593188),(362,16979255381),(363,70126183859674299409661992),(366,1117010369560707136),(369,213),(370,138552692973628),(371,15101255704),(373,563012082741207105),(374,9335178527112722612397),(375,62129319690278),(379,309518863434057470982102548521),(384,56631426162767),(390,4095641104608263618604),(392,62129789444141),(396,153),(398,33853944789827131770781740),(405,7382458423),(416,83569393803297),(418,4132570628148563394604),(419,37480722248666069948809260),(431,2535578529855228572827930880999454),(433,563005482315669545),(436,127008962699430),(450,12819341489),(453,68723839295520),(460,106115557081140),(471,14295441504),(491,1835095),(495,139100905013300),(504,1819489987478298665),(519,283760315320401964),(521,141304224686144),(522,68726255427661),(524,249),(528,14362312789),(530,8389042221),(539,88521356869648),(561,1843321),(583,3691388975),(595,106115153993780),(600,562985690569449504),(611,68727060865116),(626,1157563657733275761),(631,218254266122244),(632,50583239565348),(634,222652312633348),(637,27203708975708466122588185),(650,3252517),(653,3252519),(659,217707194990636),(661,222105241501740),(662,224854020571180),(667,27179884620),(670,26575904844),(677,3252549),(678,3318085),(686,217709342736460),(690,59380540940324),(701,59380406329385),(704,35738154696735),(705,32946549349750620708782124),(706,563003285440143392),(711,436895898266763281),(719,9187446928742395822239),(809,8389361724),(814,8389509182),(823,9445872508951536042172),(826,563017031214440493),(835,62129655570480),(846,35737349390367),(849,3689754181594427990020),(851,463926291520200745),(856,8389492828),(879,1294433),(880,563017030140862524),(882,116556621946973),(884,508942496047636512),(889,68727060865084),(897,100615985488004),(900,55531511914501),(902,7583948848),(904,22542136057861),(913,100616454529047),(914,4575067281746565644332),(918,59929558425677),(924,34088551653395),(929,9335178535360133562461),(941,463893304023654407),(943,6644531285),(950,307043285955912527111399260236),(960,13503521126143398363185),(969,436884902143983641),(970,161082346160172),(977,1787959290783539204),(978,7382507579),(979,8389091381),(980,563012080190865453),(983,222105711403052),(984,67627347927078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2675446,get4 s2675446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2675446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x7607f812f0af5 0x1a9c2b283890b05 0x584167835f0722 0xbda00fc0ff06c6) (w 0x7c2e3837b084a 0x172c04980190126 0x7d400280030246 0xc3402f863a8033)) (q (w 0x33432e401f885a 0x7e1bb837f003e 0x3f4196839f0d45 0xcec19f82f70822) (w 0x18e400f86b109e2 0x188c00e84250f4e 0x641ca81230c5a 0x140fa8003002e))) (q (q (w 0xc1eb80150007 0x17241aa80038b52 0xebc00140058b96 0x2c00283430322) (w 0xa002c5c9071a 0xfa001c00506b2 0x1c8c05a4005814a 0xd3c2d4400b854e)) (q (w 0x5e18c85a8802b 0x9241c880bd0f25 0x66256827d01ca 0xc252807d0009) (w 0xe1401540058b52 0x7609c815b02be 0xc103874301b1 0x9341a082a6803f)))) (q (q (q (w 0x107c0e28485003e 0xe441d2876c803f 0x1d7c1f14021885e 0x1e02011c42f024a) (w 0x79c19581250722 0x164c07281a107e2 0xec21781ce804b 0x13bc29a80bb0262)) (q (w 0x88429e85370a36 0xdec1bc87250656 0x89a014c00302f2 0xa4015c3ad0722) (w 0xa9c39c848f0122 0x39413e81a1016a 0x92018c01b0053 0xad407281a1038e))) (q (q (w 0x394018814d0e22 0x85a012c0170b86 0xe2418e403185c6 0x19ba01ac391075a) (w 0xdc401883df0826 0x902018c003004a 0x1ac41c483910e5a 0xeec2ea84ad055e)) (q (w 0xc6018801b0896 0x99201ec0250b89 0xc018803d0432 0x44413580dc8063) (w 0x1b841268003040e 0xf600d85d5095a 0x157419f814909dd 0x4a42e88411089a))))) (q (q (q (q (w 0x1ce41c4865d0722 0x194c35882af081e 0x942ea86e5095a 0xb8c00b801b0062) (w 0x4da01ec003007a 0xfe001811102e2 0x43401f80490019 0x75c0fe82ed02e6)) (q (w 0xf7c2e281df0912 0xc088820706e2 0xaf40b88146807f 0x171410c826b067e) (w 0xfe0018111007e 0x66c21682ff0ed9 0x13ea020c3bb00be 0x66c02082ff0756))) (q (q (w 0x17442e480210b9e 0x12ec1dd837306f2 0xb40a0402185aa 0xc2c220811700aa) (w 0xda414b83f5061e 0x173c1dc805f0336 0xc16a85c90046 0xe542de859d086e)) (q (w 0xfc01085d101f6 0x94018801b007a 0x782010c5c3002e 0xc0ff40238006) (w 0xb60018076804b 0x1fa018c00300f5 0xc100403d8006 0x1060018204807f)))) (q (q (q (w 0x7ea021c003040d 0xc08540478006 0x13600181148093 0x842027c0030431) (w 0xc1cc40518006 0x15e001821480ab 0x1c9202dc00304cd 0xc003405d8006)) (q (w 0x17e00181a6800f 0xa32030c003013d 0xc06240658006 0x1a6001840e80cf) (w 0x9a2035c0030495 0xc03c40738006 0xce001803280eb 0x3ba03bc0030565))) (q (q (w 0xc13740798006 0x1f600184a680f7 0x9b2031c00300c5 0xc094407f8006) (w 0x21600181108103 0x22043c003021d 0xc07040098006 0x22e00181aa8113)) (q (w 0xa92046c00302c5 0xc138408f8006 0x256001818e8127 0x27204bc00304b9) (w 0xc0fb409b8006 0x27e00180ae813b 0x74a050c0030141 0xc01340a78006)))))) (q (q (q (q (q (w 0xe00181e8804f 0xd12010c0210b95 0x1bc32e825104b2 0x2ae17181da80df) (w 0x642057c3510041 0x174a057c0af05c6 0x8601080af06c2 0x1ec057c1670039)) (q (w 0x21417186290b5e 0x1ee0108093011e 0x2d4041823f0459 0x24047824d008e) (w 0x23400640838042 0x84042804300ca 0x27c05bc5a9011b 0x2bc04640b98042))) (q (q (w 0x23c04285b90c8a 0x7405b40af8042 0x2e405480af0286 0x84047808500f6) (w 0x59c00e806280f7 0x24c04282e30c52 0x174200ec021011e 0x2ec01b80e702ce)) (q (w 0x93404282ab0366 0x1ec0108009011e 0x15409a815a806f 0x2842e24055827a) (w 0x8404784a500c7 0x184a049c03700f7 0x2140b380550256 0x24c01b8021011e)))) (q (q (q (w 0x15416e40a98ba2 0x214171816706c2 0x24c01b8021011e 0x127c32240558152) (w 0x18cc30d80010142 0xdc00e809300aa 0x2e2000c021011e 0x7601084a50106)) (q (w 0x28c02281a902b1 0x4d40428065011a 0x2c2d740378042 0x93402d8135006e) (w 0xb8c0108009011e 0x7417586208017 0x18ac01080330c4e 0x2e17180010016))) (q (q (w 0x2e005801d0841 0x200ec01d0155 0x2c25d829d09ca 0x8400e814300ae) (w 0x1ec000c01d06c2 0x127c031400b8156 0x8404780010016 0x1a1c18883468003)) (q (w 0x1ba40da87a508aa 0x840e380090776 0x1ac2005c42f0002 0x98c2de401d806a) (w 0x22c02d8051009a 0x16a401084a50086 0x1754010806d0332 0x136408e87b0806b))))) (q (q (q (q (w 0x11840d8842d0096 0x3ac0d985a7064e 0x401080470f26 0x87c0f2403787fe) (w 0x149c28a80670072 0xeec0de83f10a5a 0x122021c01b0002 0xaac0a8817d0f2a)) (q (w 0x9e4119811d0086 0x11c1dd803704ea 0x840048711036a 0x191c31e84e30002) (w 0xd403685bd053a 0x35419380f4806f 0x5cc21681ad08ba 0x2b414e82350f4a))) (q (q (w 0x17411d80470096 0x80c00f81b3009a 0x2c40da8793054e 0x401080090036) (w 0xa6a00fc3ff083e 0x79427a8379065e 0xe40be87af0a9a 0x10c155815502a2)) (q (w 0x9d413c8233023a 0x1c440da80470776 0x401080090036 0xe400f85d08073) (w 0xdc01a806d0b7a 0x9e402e401f8b96 0xcc00f85ce806b 0xd200fc3510042)))) (q (q (q (w 0x8cc08e815102fa 0x179c0da82a904ea 0x11c34e82ab0016 0x71c01080090066) (w 0x72005c01f0002 0x12c41dd85cb06f6 0x401080090036 0xc1c485b2803b)) (q (w 0x1c3402982750166 0x129400e81c7037e 0x6c0da838b0962 0x7600080210012) (w 0x794197837f0535 0x18ec3ad801f89ea 0x401080330776 0xcc2c285368067))) (q (q (w 0x152c00e87110092 0x6d4293852b0a2a 0x241dd84b10716 0xb9c00080210036) (w 0x7e1dd801e803b 0x1d6c161829f00dd 0x1242a5852b003e 0xab438885270a2a)) (q (w 0xe2c25884ad0776 0x2400d801d036a 0x7a019c0010042 0x12401981c70586) (w 0x149c29585150a96 0x12c41c581b50e22 0x6c00483bb003a 0xd5c00580010042))))))) (q (q (q (q (q (w 0x1722005c0ab0003 0xe340c440018002 0x1714000c0010016 0x171403e80208017) (w 0x16f2000c5d30002 0xd4c2e4401b80da 0x172200dc0010036 0x4005801b0b3e)) (q (w 0xd841eb8021008e 0x542e340018002 0x1c144400b8b92 0x91200dc00101ca) (w 0x17400d8127076a 0x123c1c4809102f2 0x1e4c05a82a70e72 0x18d4317827d0032))) (q (q (w 0x1c07282610c0a 0x172c2e280010016 0x1ac02f800c8017 0x1d403940198082) (w 0x1040028007013e 0x171c00080ad094a 0x21c01140058dbe 0x2a00dc041007a)) (q (w 0x16c00c4005800a 0x8ec11481350272 0x1722005c047013a 0x42002c5cb000a) (w 0x4620587a9020a 0x1e4c21781c30025 0x1c13e824504f6 0x542e1800101ca)))) (q (q (q (w 0x17242e385d3000a 0x9a009c5c50b96 0xbbc1548627038e 0x47400182750012) (w 0x129402380a5045e 0x4ec1778626802b 0x8b41178275023a 0x1c1ca85df015a)) (q (w 0x184431180150b5e 0x11c00284a5069a 0x2a00ac0010026 0x29c2ea85e10146) (w 0x93437486f30b02 0x18bc00485b1012a 0x9fc14840198002 0x131c33a838b0722))) (q (q (w 0x2c31b84ad0022 0x6c1ca85e10e06 0x18b40048019000e 0x5430986210c5e) (w 0x40028013008e 0x2e00085cc800b 0x170a008c3590b51 0x172c00080070052)) (q (w 0x462e280050022 0x1a429e808109dd 0x12b43298415055e 0x1a439c40138e12) (w 0x12b432982af0026 0x91c04481728027 0x340168061004a 0x16c1724015812e))))) (q (q (q (q (w 0xc0458015049a 0x129419b809f0b52 0x194c1288070802b 0x32a00cc37b0962) (w 0x5bc0b680bf0666 0x3408d8349005e 0x16c018807900a2 0x22c03b809b00e6)) (q (w 0x401f84a50006 0xe4400c85d50b52 0xe540cc81b50712 0xaa001c009002a) (w 0x8b411d809d042e 0xc00386df015a 0x142528047066e 0x172c00080110012))) (q (q (w 0x3a001c5c90b8a 0xa3a002c04f027a 0x22416b40098112 0x5a006c295051e) (w 0x1640064007800e 0x34a002c13d000a 0xac2006c1a50602 0x2609082870012)) (q (w 0x32007c37b0025 0x2640bb832b01c6 0x1732006c42f0472 0x414e85d5001e) (w 0x173c1da800c801f 0xa7400285d10016 0xec3d140058436 0x38c2c7853d0176)))) (q (q (w 0x167421b80088017 0x140c2829d0016 0xc36f800f009e 0x722002c261002e) (w 0x1fc2e1400980fa 0x172c00180050012 0x172c00080068007 0xd5c2e985c90006)) (w 0x118c2e5838d0b92 0x4190ba6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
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
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2675446 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1274 121),Z2686,Z4050⟩,⟨(R Z507 u78 78),(R u63 Z1563 63),(R u121 Z2937 121),(R Z507 u78 78)⟩,⟨Z899,(R u37 Z1959 37),Z3359,Z899⟩,⟨(R u21 Z1085 21),(R Z2353 u14 14),Z3769,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2792,Z4114⟩,⟨Z544,Z1614,(R u121 Z3039 121),Z544⟩,⟨Z943,(R u100 Z2049 100),Z3506,Z943⟩,⟨(R u21 Z1143 21),(R u47 Z2404 47),Z3902,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1470 u157 157),Z2851,Z4150⟩,⟨(R Z612 u92 92),Z1730,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z612 u92 92)⟩,⟨(R Z983 u81 81),Z2168,Z3604,(R Z983 u81 81)⟩,⟨Z1195,Z2551,(R (R Z3944 u14 14) u78 78),Z1195⟩⟩,⟨⟨Z401,(R Z1525 u14 14),Z2910,Z401⟩,⟨Z794,(R u37 Z1873 37),(R Z3311 u127 127),Z794⟩,⟨(R Z1040 u92 92),(R u108 (R u100 Z2266 100) 108),Z3668,(R Z1040 u92 92)⟩,⟨Z1224,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3971,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2753,Z4057⟩,⟨Z516,(R u63 Z1573 63),(R u121 Z2941 121),Z516⟩,⟨(R Z906 u17 17),(R u47 (R u37 Z1972 37) 47),Z3425,(R Z906 u17 17)⟩,⟨(R u85 Z1106 85),(R u63 (R u47 Z2385 47) 63),Z3811,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1388 u92 92),Z2797,Z4120⟩,⟨Z554,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z3100 u92 92),Z554⟩,⟨Z953,Z2064,Z3522,Z953⟩,⟨(R u85 Z1157 85),(R u47 Z2444 47),(R (R Z3918 u14 14) u78 78),(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1488 85),(R (R Z2858 u117 117) u127 127),(R u100 Z183 100)⟩,⟨(R (R Z666 u69 69) u78 78),(R u100 Z1750 100),Z3206,(R (R Z666 u69 69) u78 78)⟩,⟨Z990,(R Z2222 u111 111),Z3632,Z990⟩,⟨Z1201,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3951 u14 14) u78 78),Z1201⟩⟩,⟨⟨(R u1 Z421 1),Z1533,(R u57 Z2925 57),(R u1 Z421 1)⟩,⟨(R Z801 u14 14),(R u101 Z1891 101),Z3317,(R Z801 u14 14)⟩,⟨(R u21 Z1050 21),(R u47 (R u37 Z2278 37) 47),Z3703,(R u21 Z1050 21)⟩,⟨Z1228,Z2641,Z3977,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1336 u92 92),Z2767,Z4068⟩,⟨Z520,Z1584,(R u121 Z2945 121),Z520⟩,⟨Z924,Z2011,Z3475,Z924⟩,⟨(R u85 Z1111 85),(R u63 (R u47 Z2390 47) 63),Z3823,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1392 u92 92),Z2813,Z4126⟩,⟨Z565,(R Z1653 u92 92),(R u57 Z3112 57),Z565⟩,⟨(R Z959 u17 17),(R Z2086 u33 33),Z3546,(R Z959 u17 17)⟩,⟨(R u85 Z1170 85),(R Z2485 u111 111),Z3930,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1504,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z268 u5 5) u14 14)⟩,⟨Z751,Z1785,Z3210,Z751⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u108 (R u100 Z2254 100) 108),Z3644,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1206,Z2590,(R (R Z3957 u14 14) u78 78),Z1206⟩⟩,⟨⟨(R u65 Z441 65),Z1544,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z441 65)⟩,⟨Z822,(R u37 Z1907 37),Z3322,Z822⟩,⟨(R u85 Z1066 85),Z2329,Z3745,(R u85 Z1066 85)⟩,⟨(R u57 Z1245 57),Z2646,Z4025,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1340 u92 92),(R Z2776 u53 53),Z4072⟩,⟨Z532,Z1596,(R u121 Z2979 121),Z532⟩,⟨(R Z930 u81 81),Z2026,Z3500,(R Z930 u81 81)⟩,⟨(R u21 Z1133 21),(R u63 (R u47 Z2398 47) 63),Z3866,(R u21 Z1133 21)⟩⟩,⟨⟨Z149,(R u21 Z1452 21),(R u63 Z2824 63),Z4133⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1657 u92 92),(R u121 Z3138 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z970,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3560,Z970⟩,⟨Z1191,(R u121 Z2516 121),Z3937,Z1191⟩⟩,⟨⟨Z331,Z1515,Z2887,Z331⟩,⟨Z782,(R u100 Z1799 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z782⟩,⟨(R Z1036 u92 92),(R u108 (R u100 Z2258 100) 108),Z3661,(R Z1036 u92 92)⟩,⟨Z1218,Z2594,Z3964,Z1218⟩⟩,⟨⟨Z495,(R u63 Z1557 63),(R u121 Z2933 121),Z495⟩,⟨Z894,(R u37 Z1913 37),Z3327,Z894⟩,⟨(R u21 Z1078 21),Z2340,Z3755,(R u21 Z1078 21)⟩,⟨(R Z1256 u17 17),(R u100 Z2679 100),Z4039,(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1277 121),Z2688,Z4054⟩,⟨Z512,(R u63 Z1566 63),(R u121 Z2938 121),Z512⟩,⟨Z900,(R u47 (R u37 Z1960 37) 47),Z3372,Z900⟩,⟨(R u85 Z1103 85),(R Z2354 u14 14),Z3773,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2794,Z4115⟩,⟨Z546,Z1620,(R u121 Z3040 121),Z546⟩,⟨Z944,(R u100 Z2054 100),Z3517,Z944⟩,⟨(R u21 Z1144 21),Z2435,Z3907,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1475 85),(R (R Z2853 u117 117) u127 127),Z4152⟩,⟨(R (R Z640 u5 5) u14 14),Z1732,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z640 u5 5) u14 14)⟩,⟨(R Z985 u81 81),Z2170,Z3608,(R Z985 u81 81)⟩,⟨Z1197,Z2560,(R (R Z3945 u14 14) u78 78),Z1197⟩⟩,⟨⟨Z403,(R Z1526 u14 14),Z2911,Z403⟩,⟨Z795,(R u37 Z1879 37),(R Z3313 u127 127),Z795⟩,⟨(R Z1041 u92 92),(R u108 (R u100 Z2267 100) 108),Z3670,(R Z1041 u92 92)⟩,⟨Z1225,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3972,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2764,Z4058⟩,⟨Z517,Z1574,(R u121 Z2942 121),Z517⟩,⟨(R Z908 u17 17),(R u101 Z1987 101),Z3427,(R Z908 u17 17)⟩,⟨(R u85 Z1107 85),(R u47 Z2386 47),Z3816,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1389 u92 92),(R Z2802 u117 117),Z4122⟩,⟨Z555,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3105,Z555⟩,⟨Z954,(R u57 Z2067 57),Z3524,Z954⟩,⟨(R u85 Z1166 85),Z2450,Z3919,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1496,Z2859,(R u100 Z185 100)⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1754 100),Z3207,(R (R Z669 u69 69) u78 78)⟩,⟨Z992,(R u108 Z2250 108),Z3635,Z992⟩,⟨Z1202,(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3952 u14 14) u78 78),Z1202⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z1537,(R u57 Z2926 57),(R (R Z429 u10 10) u137 137)⟩,⟨Z809,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3318,Z809⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2284 37),Z3704,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1235,Z2642,Z3979,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1337 u92 92),Z2768,Z4069⟩,⟨Z521,Z1585,(R u121 Z2976 121),Z521⟩,⟨Z925,Z2019,Z3488,Z925⟩,⟨Z1129,(R u47 Z2391 47),Z3824,Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1393,(R u63 Z2814 63),Z4129⟩,⟨Z570,(R Z1654 u92 92),(R u63 (R u57 Z3117 57) 63),Z570⟩,⟨(R Z962 u17 17),(R u121 Z2102 121),Z3548,(R Z962 u17 17)⟩,⟨Z1182,Z2488,Z3931,Z1182⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1507,(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z272 u5 5) u14 14)⟩,⟨(R Z772 u111 111),(R (R Z1787 u33 33) u36 36),(R u63 (R u47 Z3225 47) 63),(R Z772 u111 111)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 Z2255 108),Z3645,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1213,Z2591,(R (R Z3958 u14 14) u78 78),Z1213⟩⟩,⟨⟨(R u65 Z447 65),(R Z1550 u78 78),(R u121 Z2930 121),(R u65 Z447 65)⟩,⟨(R Z825 u78 78),(R u37 Z1908 37),Z3323,(R Z825 u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2330,Z3746,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u57 Z1248 57),Z2674,Z4032,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1341,(R Z2777 u53 53),Z4075⟩,⟨Z538,(R Z1603 u127 127),(R u121 Z2981 121),Z538⟩,⟨(R Z932 u81 81),Z2031,Z3501,(R Z932 u81 81)⟩,⟨(R u21 Z1140 21),(R u63 (R u47 Z2399 47) 63),Z3868,(R u21 Z1140 21)⟩⟩,⟨⟨Z152,(R u21 Z1456 21),(R Z2829 u53 53),Z4134⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1658 u92 92),Z3158,(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z971,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3598,Z971⟩,⟨Z1192,Z2541,Z3938,Z1192⟩⟩,⟨⟨Z334,Z1518,Z2907,Z334⟩,⟨Z783,(R u100 Z1801 100),Z3305,Z783⟩,⟨(R Z1037 u92 92),(R u108 Z2259 108),Z3663,(R Z1037 u92 92)⟩,⟨Z1219,Z2607,Z3965,Z1219⟩⟩,⟨⟨Z499,Z1558,(R u121 Z2934 121),Z499⟩,⟨Z896,(R u37 Z1914 37),Z3328,Z896⟩,⟨(R u21 Z1080 21),Z2341,Z3756,(R u21 Z1080 21)⟩,⟨(R u121 Z1265 121),Z2680,Z4041,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1288,(R u100 Z2689 100),Z4055⟩,⟨Z513,(R u63 Z1571 63),(R u121 Z2939 121),Z513⟩,⟨Z901,(R u37 Z1961 37),Z3373,Z901⟩,⟨(R u85 Z1104 85),Z2369,Z3774,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2795,Z4116⟩,⟨Z548,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3041 121),Z548⟩,⟨Z945,(R u100 Z2055 100),Z3519,Z945⟩,⟨(R Z1154 u151 151),(R u47 Z2437 47),Z3908,(R Z1154 u151 151)⟩⟩,⟨⟨Z175,(R u85 Z1482 85),(R (R Z2854 u117 117) u127 127),Z4162⟩,⟨(R (R Z642 u5 5) u14 14),(R (R Z1734 u33 33) u36 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z642 u5 5) u14 14)⟩,⟨(R Z988 u81 81),(R u47 Z2188 47),Z3610,(R Z988 u81 81)⟩,⟨Z1199,(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z3946 u14 14) u78 78),Z1199⟩⟩,⟨⟨Z404,Z1527,(R u57 Z2923 57),Z404⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3314 u127 127),Z796⟩,⟨(R u21 Z1044 21),(R u108 Z2268 108),Z3690,(R u21 Z1044 21)⟩,⟨Z1226,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3973,Z1226⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2765,Z4061⟩,⟨Z518,Z1580,(R u121 Z2943 121),Z518⟩,⟨Z920,(R u101 Z1996 101),Z3428,Z920⟩,⟨(R u85 Z1108 85),(R u63 (R u47 Z2388 47) 63),Z3817,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1390 u92 92),Z2806,Z4124⟩,⟨Z557,Z1635,(R u63 (R u57 Z3106 57) 63),Z557⟩,⟨Z956,(R u57 Z2070 57),Z3525,Z956⟩,⟨(R u85 Z1167 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3923,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1500,Z2863,(R u100 Z186 100)⟩,⟨(R u47 Z734 47),Z1765,Z3208,(R u47 Z734 47)⟩,⟨Z995,(R u108 (R u100 Z2251 100) 108),Z3639,Z995⟩,⟨Z1203,Z2588,(R (R Z3953 u14 14) u78 78),Z1203⟩⟩,⟨⟨(R u65 Z434 65),Z1539,(R u57 Z2927 57),(R u65 Z434 65)⟩,⟨Z811,Z1905,Z3319,Z811⟩,⟨(R u85 Z1060 85),(R u47 (R u37 Z2287 37) 47),Z3706,(R u85 Z1060 85)⟩,⟨(R u57 Z1239 57),Z2644,Z4023,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1338 u92 92),Z2770,Z4070⟩,⟨Z522,Z1587,(R u121 Z2977 121),Z522⟩,⟨Z927,Z2021,Z3491,Z927⟩,⟨(R u21 Z1130 21),(R u63 (R u47 Z2392 47) 63),Z3825,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,(R u63 Z2815 63),Z4130⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1655 u92 92),(R u63 (R u57 Z3118 57) 63),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z967,(R u121 Z2106 121),Z3550,Z967⟩,⟨Z1187,(R u57 Z2490 57),Z3932,Z1187⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1511,(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z298 u69 69) u78 78)⟩,⟨(R Z775 u111 111),(R (R Z1788 u33 33) u36 36),(R u63 (R u47 Z3227 47) 63),(R Z775 u111 111)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u108 Z2256 108),Z3649,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1216,Z2592,(R (R Z3959 u14 14) u78 78),Z1216⟩⟩,⟨⟨Z455,Z1553,(R u121 Z2931 121),Z455⟩,⟨(R Z829 u78 78),(R u37 Z1910 37),Z3325,(R Z829 u78 78)⟩,⟨Z1076,Z2332,Z3749,Z1076⟩,⟨(R u57 Z1251 57),(R u100 Z2676 100),Z4034,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1355,(R Z2778 u53 53),Z4076⟩,⟨Z541,Z1606,(R u121 Z2982 121),Z541⟩,⟨Z936,(R Z2034 u36 36),Z3503,Z936⟩,⟨(R u21 Z1141 21),(R u63 (R u47 Z2401 47) 63),(R (R Z3896 u14 14) u78 78),(R u21 Z1141 21)⟩⟩,⟨⟨Z155,(R u21 Z1458 21),Z2838,Z4139⟩,⟨(R u108 Z598 108),Z1712,Z3166,(R u108 Z598 108)⟩,⟨Z980,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3602,Z980⟩,⟨Z1193,Z2547,(R (R Z3940 u14 14) u78 78),Z1193⟩⟩,⟨⟨Z335,(R Z1521 u14 14),Z2908,Z335⟩,⟨Z784,Z1811,Z3306,Z784⟩,⟨Z1038,(R u108 (R u100 Z2260 100) 108),Z3665,Z1038⟩,⟨Z1222,Z2610,Z3966,Z1222⟩⟩,⟨⟨Z501,(R u63 Z1560 63),(R u121 Z2935 121),Z501⟩,⟨Z897,(R Z1931 u166 166),Z3353,Z897⟩,⟨(R u21 Z1081 21),Z2343,Z3757,(R u21 Z1081 21)⟩,⟨(R u121 Z1268 121),(R u100 Z2683 100),Z4046,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2692 100),Z4056⟩,⟨Z515,(R u63 Z1572 63),(R u121 Z2940 121),Z515⟩,⟨Z903,(R u47 (R u37 Z1969 37) 47),Z3384,Z903⟩,⟨(R u85 Z1105 85),(R Z2377 u78 78),Z3810,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2796,Z4117⟩,⟨Z550,(R (R (R Z1629 u28 28) u64 64) u160 160),Z3052,Z550⟩,⟨Z946,(R u100 Z2056 100),Z3521,Z946⟩,⟨(R u85 Z1156 85),(R u47 Z2439 47),Z3916,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1487 85),(R (R Z2856 u117 117) u127 127),Z4163⟩,⟨Z656,(R (R Z1735 u33 33) u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z656⟩,⟨Z989,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3613,Z989⟩,⟨Z1200,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3950 u14 14) u78 78),Z1200⟩⟩,⟨⟨(R u1 Z420 1),Z1530,(R u57 Z2924 57),(R u1 Z420 1)⟩,⟨Z797,(R u101 Z1889 101),(R Z3315 u127 127),Z797⟩,⟨(R u21 Z1046 21),(R u108 Z2272 108),Z3697,(R u21 Z1046 21)⟩,⟨Z1227,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3974,Z1227⟩⟩⟩,⟨⟨⟨Z35,(R Z1335 u92 92),Z2766,Z4063⟩,⟨Z519,Z1582,(R u121 Z2944 121),Z519⟩,⟨Z923,(R u101 Z2000 101),Z3449,Z923⟩,⟨(R u85 Z1110 85),(R u47 Z2389 47),Z3820,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1391 u92 92),(R u63 Z2811 63),Z4125⟩,⟨Z558,Z1640,(R u57 Z3111 57),Z558⟩,⟨(R Z957 u17 17),(R u57 Z2074 57),Z3545,(R Z957 u17 17)⟩,⟨(R u85 Z1168 85),(R u108 Z2474 108),Z3929,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1501,Z2869,(R u100 Z187 100)⟩,⟨(R u47 Z743 47),Z1782,Z3209,(R u47 Z743 47)⟩,⟨Z1001,(R u108 Z2253 108),Z3641,Z1001⟩,⟨Z1205,Z2589,(R (R Z3954 u14 14) u78 78),Z1205⟩⟩,⟨⟨(R u65 Z437 65),Z1541,(R u57 Z2928 57),(R u65 Z437 65)⟩,⟨Z813,(R u37 Z1906 37),Z3321,Z813⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),Z3742,(R u85 Z1062 85)⟩,⟨(R u57 Z1242 57),Z2645,Z4024,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1339,Z2771,Z4071⟩,⟨Z528,Z1591,(R u121 Z2978 121),Z528⟩,⟨Z929,Z2025,Z3498,Z929⟩,⟨(R u21 Z1131 21),(R u63 (R u47 Z2394 47) 63),Z3854,(R u21 Z1131 21)⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R u63 Z2823 63),Z4131⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1656,(R u121 Z3137 121),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z968,Z2117,Z3551,Z968⟩,⟨Z1189,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3933,Z1189⟩⟩,⟨⟨(R Z326 u5 5),Z1513,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z326 u5 5)⟩,⟨Z777,(R u100 Z1797 100),(R u63 (R u47 Z3231 47) 63),Z777⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u108 (R u100 Z2257 100) 108),Z3651,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1217,Z2593,Z3963,Z1217⟩⟩,⟨⟨Z488,Z1554,(R u121 Z2932 121),Z488⟩,⟨Z883,(R u37 Z1911 37),Z3326,Z883⟩,⟨(R u21 Z1077 21),Z2335,Z3752,(R u21 Z1077 21)⟩,⟨(R u57 Z1254 57),Z2677,Z4035,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1358,Z2790,Z4077⟩,⟨Z542,Z1608,(R u121 Z3029 121),Z542⟩,⟨Z941,(R u100 Z2043 100),Z3505,Z941⟩,⟨(R u21 Z1142 21),(R u63 (R u47 Z2402 47) 63),Z3901,(R u21 Z1142 21)⟩⟩,⟨⟨Z158,(R u21 Z1461 21),Z2839,Z4146⟩,⟨(R u108 Z604 108),Z1729,Z3178,(R u108 Z604 108)⟩,⟨Z982,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3603,Z982⟩,⟨Z1194,Z2548,(R (R Z3943 u14 14) u78 78),Z1194⟩⟩,⟨⟨(R Z375 u136 136),(R Z1524 u14 14),Z2909,(R Z375 u136 136)⟩,⟨Z787,(R u100 Z1867 100),Z3310,Z787⟩,⟨(R Z1039 u92 92),(R u108 Z2262 108),Z3666,(R Z1039 u92 92)⟩,⟨Z1223,Z2613,Z3970,Z1223⟩⟩,⟨⟨Z505,(R u63 Z1562 63),(R u121 Z2936 121),Z505⟩,⟨Z898,Z1958,Z3357,Z898⟩,⟨(R u21 Z1083 21),Z2346,Z3767,(R u21 Z1083 21)⟩,⟨(R u121 Z1271 121),(R u100 Z2685 100),Z4048,(R u121 Z1271 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
