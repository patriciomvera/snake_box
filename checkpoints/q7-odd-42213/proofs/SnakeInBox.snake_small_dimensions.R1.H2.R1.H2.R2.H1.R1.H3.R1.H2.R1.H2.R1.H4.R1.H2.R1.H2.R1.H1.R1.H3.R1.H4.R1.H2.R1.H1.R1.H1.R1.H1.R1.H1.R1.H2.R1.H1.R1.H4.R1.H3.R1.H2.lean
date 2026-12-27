import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2506713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125359358771296) (lf 57349) (lf 57349)) (lf 4228259887) (lf 123709085524113) (lf 2056439)) (node (lf 13490069641) (lf 8389107771) (lf 14967070875) (lf 3211553)) (node (lf 118208171532435) (lf 8412670170696942895236) (lf 53332622934048) (lf 9664118800)) (node (lf 55528357437477) (lf 6241787981) (lf 68727060930661) (lf 14227767348))) (node (node (node (lf 4630585349) (lf 16108052592) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 14698602707) (lf 8389615675)) (node (lf 44532435656713) (lf 11732412989545260630046) (lf 68725718556749) (lf 3178801)) (node (lf 2214813717) (lf 113812943986823) (lf 15504023779) (lf 10603749406)) (node (lf 56628540153895) (lf 1695823) (lf 139104127590605) (lf 15435874358))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 1098999269653250196) (lf 9445872513900345131196)) (node (lf 12013707411) (lf 565315) (lf 1135030266232471756) (lf 3293511)) (node (lf 7010483411371519295630) (lf 43985364631560) (lf 1892455) (lf 442403)) (node (lf 483373) (lf 13893165199) (lf 132507191861423) (lf 15436636262))) (node (node (lf 13356032135) (lf 34088551858198) (lf 1108007568553853078) (lf 3162371)) (node (lf 116558232961156) (lf 46734412128261) (lf 123710025195679) (lf 3342691)) (node (lf 15100813471) (lf 745551) (lf 132506789404873) (lf 548904)) (node (lf 4094042157) (lf 101553310987325458780586000) (lf 8892402629997261095088) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 131956428636256) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 8265082710607389065360) (lf 2056419)) (node (lf 87420906365063) (lf 8389107757) (lf 53332555817045) (lf 3309861)) (node (lf 10805764233) (lf 56630151028807) (lf 123710025212113) (lf 117657408552976)) (node (lf 55528894341157) (lf 7315628109) (lf 68727060930605) (lf 15435874356))) (node (node (lf 4630814725) (lf 62125695639569) (lf 51132995510293) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 1564861) (lf 123709890978005) (lf 3211583)) (node (lf 6241624091) (lf 127008023109831) (lf 55531981545509) (lf 117658348077086)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 1957999) (lf 16912449590))) (node (node (lf 4764803079) (lf 92484965266054652776169490) (lf 52232641372183) (lf 9445872510601273245884)) (node (lf 14161240211) (lf 1614019) (lf 53332690001999) (lf 3244363)) (node (lf 8191210140627843072142) (lf 128107132035271) (lf 60480052543558) (lf 13423108168)) (node (lf 1433773) (lf 8781650092566125265038) (lf 1974385) (lf 16107044931))) (node (node (lf 40134925950983) (lf 1531963) (lf 6241869907) (lf 3252619)) (node (lf 47832446984211) (lf 97926681115943859833552900) (lf 122610245099679) (lf 3211631)) (node (lf 15100813457) (lf 1695949) (lf 131957033582792) (lf 14362001448)) (node (lf 7315365933) (lf 132505178595529) (lf 1007715) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 5839167571) (lf 9224480056518695862450)) (node (lf 113810124972175) (lf 1564735) (lf 6241869909) (lf 3309863)) (node (lf 1269787) (lf 56629748359175) (lf 1013431976714698912) (lf 15771762704)) (node (lf 88255274414894044026257412) (lf 14027432077) (lf 110016382146554406048989228) (lf 16912449588))) (node (node (lf 11074084997) (lf 16174686383) (lf 50583239688212) (lf 68726792364093)) (node (lf 1543675923) (lf 1548465) (lf 139103322218709) (lf 3350935)) (node (lf 6241624097) (lf 8486430125394151096454) (lf 55531914428452) (lf 10604077086)) (node (lf 26940786663461) (lf 7449731087) (lf 7584211023) (lf 14228676692))) (node (node (lf 9597689991) (lf 32988906012708) (lf 51682885550102) (lf 8188182622)) (node (lf 5704425491) (lf 1613893) (lf 6510338079) (lf 3178833)) (node (lf 53328528793617) (lf 1044949476249747652) (lf 9076870068535266394310) (lf 15302156388)) (node (lf 1433763) (lf 62128917192783) (lf 62129789829200) (lf 116561655005256))) (node (node (lf 9740061023700435124228) (lf 8254906427) (lf 8255135771) (lf 3350935)) (node (lf 47832446984199) (lf 125908377215173) (lf 1004422578034032798) (lf 3342703)) (node (lf 811043) (lf 1695939) (lf 909419) (lf 876584)) (node (lf 12684992677) (lf 132505178595473) (lf 811059) (lf 138552693194836)))) (node (node (node (node (lf 873787397950718084) (lf 15772467302) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226767) (lf 5839151123) (lf 16577781975)) (node (lf 113811198828687) (lf 34638307647519) (lf 6510321749) (lf 3244331)) (node (lf 120407194820755) (lf 98531217785703672605851654) (lf 1153045214430625952) (lf 10940039198)) (node (lf 30239724216359) (lf 15906611405) (lf 132507057823949) (lf 14227767350))) (node (node (lf 13221601413) (lf 16174686353) (lf 990909030104334484) (lf 563017030879117372)) (node (lf 5570224147) (lf 2105521) (lf 1008927827197329612) (lf 3342661)) (node (lf 1302559) (lf 44535120453641) (lf 8707908163813707907236) (lf 327715)) (node (lf 22542538801160) (lf 16040730831) (lf 7449731119) (lf 15033983072))) (node (node (lf 10134610055) (lf 34638307680279) (lf 1108007568553951430) (lf 141304224686305)) (node (lf 5704687637) (lf 55531042054213) (lf 6376054815) (lf 3318163)) (node (lf 1319071) (lf 1044949476249747592) (lf 9076870068535266164902) (lf 16107462768)) (node (lf 1925307) (lf 62128917192777) (lf 132507192107217) (lf 126457259802696))) (node (node (lf 13490004103) (lf 12550824091) (lf 16846135515) (lf 3227927)) (node (lf 14429642899) (lf 117111747289221) (lf 53332689952801) (lf 86871082516496)) (node (lf 1859747) (lf 1925339) (lf 1958123) (lf 442420)) (node (lf 15906349229) (lf 132506252353741) (lf 2056437) (lf 14362173526))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 7449485359) (lf 132505178546321) (lf 2023651)) (node (lf 900799099506311300) (lf 4094074925) (lf 14698569883) (lf 3178789)) (node (lf 118208171532423) (lf 8412670172895966150788) (lf 436900847076114464) (lf 13087408144)) (node (lf 29139809902597) (lf 7315529805) (lf 62129722662989) (lf 14362001460))) (node (node (node (lf 4630618117) (lf 16912449643) (lf 4630618117) (lf 4630618117)) (lf 62125695688721) (lf 14430134419) (lf 1007707)) (node (lf 114908697059465) (lf 12819325087) (lf 6241820749) (lf 3211569)) (node (lf 4093911067) (lf 127008023060679) (lf 1876069) (lf 13087522846)) (node (lf 56627600613383) (lf 5436465223) (lf 139104127590573) (lf 876598))) (node (node (lf 1105927) (lf 3557187603) (lf 1761367) (lf 9445872513900345000124)) (node (lf 10403111059) (lf 581699) (lf 1826911) (lf 3342663)) (node (lf 8191075032088930599054) (lf 43985364615176) (lf 61029808365639) (lf 1335350)) (node (lf 876591) (lf 16040845519) (lf 1080995317913796814) (lf 1925187))) (node (node (lf 7305658333200028598407) (lf 30239925518358) (lf 9076798001593970114710) (lf 3187075)) (node (lf 1237015) (lf 55531042021381) (lf 123710025162959) (lf 3178861)) (node (lf 1319057) (lf 876623) (lf 132506789388489) (lf 1597480)) (node (lf 7315267629) (lf 101553901283135817486237712) (lf 9445818464107209818288) (lf 117661971955796)))) (node (node (node (node (lf 1335429) (lf 138553498501216) (lf 1335429) (lf 1335429)) (lf 4228243471) (lf 8855378520966094717072) (lf 2056403)) (node (lf 96216999387271) (lf 16980091067) (lf 68725987057755) (lf 3326245)) (node (lf 1319061) (lf 43435608825863) (lf 141302345474257) (lf 123154966773776)) (node (lf 55528894275589) (lf 14027432133) (lf 62129722466349) (lf 876596))) (node (node (lf 2508919334607006007301) (lf 11215841098488869093392) (lf 50583239802948) (lf 1135045110511911098)) (node (lf 7674638256168252850316) (lf 17248542909) (lf 139103322218715) (lf 3277119)) (node (lf 4093911061) (lf 118211393151111) (lf 59930162274341) (lf 123155906297886)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 7584211047) (lf 13422362691))) (node (node (lf 2617434119) (lf 102266595197074) (lf 51682885648454) (lf 8255299679)) (node (lf 7748434236364146507923) (lf 1630403) (lf 6510338135) (lf 3260747)) (node (lf 1318945) (lf 114912455614601) (lf 60480052543526) (lf 14228414548)) (node (lf 1417379) (lf 1712209) (lf 62129856946257) (lf 16107724912))) (node (node (lf 22541129293829) (lf 4228358203) (lf 8255152219) (lf 3260675)) (node (lf 30238650327047) (lf 117111747322053) (lf 122609976598687) (lf 3244399)) (node (lf 303139) (lf 1679555) (lf 131957033566408) (lf 15033172008)) (node (lf 11879686309) (lf 114912858284177) (lf 1007699) (lf 14227955796)))) (node (node (node (node (lf 1597575) (lf 131956697071716) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 6107603027) (lf 16980549861)) (node (lf 113811198713999) (lf 34638576148511) (lf 8389369947) (lf 3326247)) (node (lf 3959676955) (lf 56630687948871) (lf 1153045214564941984) (lf 131951059927056)) (node (lf 125905692565637) (lf 14832738501) (lf 110016824881924623630434348) (lf 548918))) (node (node (lf 13221568645) (lf 132503030849681) (lf 121510330785941) (lf 68727664902236)) (node (lf 1812111379) (lf 2105533) (lf 139103322218701) (lf 3178821)) (node (lf 6241624085) (lf 8486466157489704943750) (lf 59380406452260) (lf 15771877406)) (node (lf 22542605918217) (lf 4058707078566841466894) (lf 7584210991) (lf 14362001475))) (node (node (lf 10134560903) (lf 32988906012692) (lf 423386199232135190) (lf 8188182590)) (node (lf 46732801122323) (lf 46734412161093) (lf 6376087639) (lf 3211601)) (node (lf 6509830161) (lf 936859236700815496) (lf 9076870068535266394278) (lf 15436374118)) (node (lf 1532079) (lf 53331750395977) (lf 62129789829168) (lf 117661166649416))) (node (node (lf 9740205138888510980100) (lf 8254873627) (lf 4501428942933745877018) (lf 3178761)) (node (lf 10256632915856606773254) (lf 117111478853765) (lf 1843297) (lf 3252619)) (node (lf 1351843) (lf 1794255) (lf 876643) (lf 1925160)) (node (lf 11611185293) (lf 123709085556937) (lf 679987) (lf 123159664394326)))) (node (node (node (node (lf 1089541) (lf 131956831289446) (lf 1089541) (lf 1089541)) (lf 8781505959783715618958) (lf 14430150867) (lf 2056315)) (node (lf 927837190414786694) (lf 4228309039) (lf 68725987057741) (lf 3260715)) (node (lf 120409073901723) (lf 98531217821735768159698950) (lf 1859683) (lf 10603528222)) (node (lf 25841275035655) (lf 14832738445) (lf 132507057823917) (lf 14362001462))) (node (node (lf 11074183301) (lf 1080961229026328720) (lf 1098999269653364884) (lf 563017030879117372)) (node (lf 3025491222364862709779) (lf 2105505) (lf 1135030266232520916) (lf 3162439)) (node (lf 34636831121431) (lf 44535120437257) (lf 9003056068993060733092) (lf 1335336)) (node (lf 26391030841352) (lf 14027448463) (lf 110620845065368920025317422) (lf 15301640259))) (node (node (lf 13355835527) (lf 30239992635415) (lf 999917328870719638) (lf 17249050865)) (node (lf 46732801122309) (lf 46734143692805) (lf 6375989279) (lf 3195235)) (node (lf 15100813471) (lf 1044949476249731208) (lf 9076870067985174806694) (lf 16912769148)) (node (lf 1053944579064430754) (lf 53331750363153) (lf 132507057856721) (lf 13422649416))) (node (node (lf 9731907717) (lf 1548349) (lf 14832853147) (lf 3277079)) (node (lf 10671546503) (lf 125908377182341) (lf 53332555735073) (lf 10939924496)) (node (lf 1351717) (lf 1053962173398220994) (lf 1925347) (lf 548916)) (node (lf 15906218125) (lf 123709085556881) (lf 2007267) (lf 15772336214))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033262176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 132506252353681) (lf 2023635)) (node (lf 3020005381) (lf 68723570810925) (lf 9224371956933029675162) (lf 3195173)) (node (lf 10134659209) (lf 1630279) (lf 53332622835744) (lf 109960827043856)) (node (lf 55528894308389) (lf 6241755205) (lf 62129722662957) (lf 15033172020))) (node (node (node (lf 2483200005) (lf 16913358972) (lf 2483200005) (lf 2483200005)) (lf 26941055115281) (lf 1744981) (lf 1007675)) (node (lf 6493974569610265067656) (lf 12819226783) (lf 8389369941) (lf 3277107)) (node (lf 4093861909) (lf 118210990497927) (lf 59930162520133) (lf 109961766567966)) (node (lf 56628540203047) (lf 6376005711) (lf 8855504637150434525356) (lf 1925174))) (node (node (lf 1543577607) (lf 3959873587) (lf 52232641470535) (lf 9445872513899808129212)) (node (lf 12013723795) (lf 680003) (lf 53332690034775) (lf 3162443)) (node (lf 8191210140627843104918) (lf 114912455614661) (lf 61029808365607) (lf 1335363)) (node (lf 876603) (lf 14966972559) (lf 1080995317913600174) (lf 1597547))) (node (node (lf 1122313) (lf 34088551759894) (lf 1794139) (lf 3195139)) (node (lf 30238650327059) (lf 97926090784102505085681668) (lf 123710025162911) (lf 3309933)) (node (lf 15100813457) (lf 876635) (lf 131957033582820) (lf 13422362664)) (node (lf 4094009381) (lf 101553901350691461298487312) (lf 9445818464106941382832) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 8855446076609906966672) (lf 1859795)) (node (lf 113809185431687) (lf 16980091053) (lf 6510321755) (lf 3211559)) (node (lf 1220745) (lf 56630687899719) (lf 123709890896033) (lf 125353990062096)) (node (lf 88253503491431971867082756) (lf 14832771277) (lf 68726792429645) (lf 1925172))) (node (node (lf 9463472261) (lf 11216124826914795126800) (lf 50583239802900) (lf 2072701)) (node (lf 7674638256168252850312) (lf 1564849) (lf 139103053766869) (lf 3309887)) (node (lf 6241394709) (lf 127008023044231) (lf 59380406698052) (lf 125354929586206)) (node (lf 127005338427527) (lf 5302181903) (lf 62129856897103) (lf 13423370312))) (node (node (lf 4764917767) (lf 33538661834773) (lf 51682885648406) (lf 8255168575)) (node (lf 1220629) (lf 1728707) (lf 53332690001951) (lf 3293515)) (node (lf 2214846481) (lf 128106595147913) (lf 56631426072614) (lf 14362632278)) (node (lf 1532077) (lf 53331750412361) (lf 62129856946225) (lf 16912449603))) (node (node (lf 40134925950981) (lf 4094124083) (lf 6376087635) (lf 3293443)) (node (lf 47830836371463) (lf 125907840344261) (lf 1008928926708973774) (lf 3285391)) (node (lf 319523) (lf 1794253) (lf 1925227) (lf 15301640232)) (node (lf 11879686285) (lf 132506252353743) (lf 1007667) (lf 15772319828)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 11745419407) (lf 5704933395) (lf 16980549845)) (node (lf 96217938911367) (lf 4228341815) (lf 53332555767885) (lf 3162411)) (node (lf 10404369013426501148690) (lf 56630687883271) (lf 9445746397716005126304) (lf 138548129792016)) (node (lf 94569074278532) (lf 15906480325) (lf 110016824868412175078228012) (lf 1597494))) (node (node (lf 10000375941) (lf 11879686289) (lf 121510330671253) (lf 68727664902204)) (node (lf 5570207763) (lf 17248526497) (lf 139103053717709) (lf 3227973)) (node (lf 270233571573268492) (lf 1646665) (lf 9003074085041039229124) (lf 131951999451166)) (node (lf 26940786647049) (lf 14027448519) (lf 7449927759) (lf 14362894422))) (node (node (lf 11208302727) (lf 29140413874196) (lf 118211661586583) (lf 8188051518)) (node (lf 3556941829) (lf 55530505183301) (lf 6376087583) (lf 3342673)) (node (lf 1297089471455674384) (lf 8560226109437932765320) (lf 8781695141208057757862) (lf 1335403)) (node (lf 1925295) (lf 62127843418185) (lf 62129789599792) (lf 123158724870216))) (node (node (lf 9731907719) (lf 4501284810151336230938) (lf 14967087323) (lf 3211529)) (node (lf 10256777031044682629126) (lf 125907571875973) (lf 53332690051153) (lf 3187075)) (node (lf 1368227) (lf 1925327) (lf 1007723) (lf 16107044904)) (node (lf 15906218149) (lf 132505178579145) (lf 67076786634802) (lf 125358687682646)))) (node (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 14698586323) (lf 1024123)) (node (lf 1187857) (lf 4228309023) (lf 6510321741) (lf 3309867)) (node (lf 119859250970779) (lf 118211393167559) (lf 6913040483) (lf 10603626526)) (node (lf 56628003282983) (lf 15906480269) (lf 139104396091597) (lf 15033172022))) (node (node (lf 13221666949) (lf 1466419) (lf 1098995421161226388) (lf 68726725247036)) (node (lf 10134659219) (lf 1153025970829394080) (lf 1135030266232520908) (lf 3211591)) (node (lf 34636696870935) (lf 43985364631620) (lf 9003074083391570215076) (lf 426019)) (node (lf 26391030824968) (lf 14966972615) (lf 132507192058063) (lf 15302418532))) (node (node (lf 11208417415) (lf 34638307581975) (lf 1108007568553951382) (lf 17249050849)) (node (lf 14295408787) (lf 55530236715013) (lf 105784551419033653416149022) (lf 3228003)) (node (lf 10805829777) (lf 647245) (lf 132506789404901) (lf 426024)) (node (lf 1417261) (lf 62127843385361) (lf 9445818464107210014928) (lf 15772221512))) (node (node (lf 110510650499205) (lf 4094124085) (lf 14967070931) (lf 3326231)) (node (lf 14429708439) (lf 7822338331541218279556) (lf 53332622934096) (lf 9664004112)) (node (lf 29140078370853) (lf 1679437) (lf 2056427) (lf 1597492)) (node (lf 1433647) (lf 132505178579089) (lf 2007251) (lf 131955757547606))))) (node (node (node (node (node (lf 1106053) (lf 15772418144) (lf 1106053) (lf 1106053)) (lf 3154436111) (lf 8855446076609906966728) (lf 2023603)) (node (lf 112161729912964) (lf 8389107765) (lf 1810525) (lf 3227941)) (node (lf 1237141) (lf 47834058006599) (lf 53332488618016) (lf 116557896908816)) (node (lf 55528088969221) (lf 7315497029) (lf 68727060930637) (lf 15301640244))) (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 62125695672361) (lf 51132995624981) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 105015844126878) (lf 8389369933) (lf 3326259)) (node (lf 6241345557) (lf 127007083520135) (lf 59930162520101) (lf 116558836432926)) (node (lf 56628540137479) (lf 7449747535) (lf 9298240007368015970476) (lf 16107044918))) (node (node (lf 2617319431) (lf 3691405331) (lf 52232641470487) (lf 9335178535360133824700)) (node (lf 12013756563) (lf 811075) (lf 6510338139) (lf 3195211)) (node (lf 8191210140627843104910) (lf 110514274869385) (lf 56631493189671) (lf 1597603)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 1076488969238724782) (lf 1925315))) (node (node (lf 22541129293831) (lf 279253416822489110) (lf 6376104027) (lf 3227907)) (node (lf 47830836371475) (lf 97926681079912863791333380) (lf 123710025097375) (lf 3342701)) (node (lf 1843361) (lf 12175328519692063703106) (lf 128108541542600) (lf 14227767336)) (node (lf 7315234853) (lf 123709085573321) (lf 9445818463007429755056) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 4058562945784431820814) (lf 1728595) (lf 1728691)) (node (lf 96217938927759) (lf 138551150198956) (lf 68725718605909) (lf 3227943)) (node (lf 87970997764232) (lf 47833655336967) (lf 1153045214564942032) (lf 9664552976)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 68726792429613) (lf 16107044916))) (node (node (lf 10000343173) (lf 11879702673) (lf 46734747664404) (lf 68727731888189)) (node (lf 7674638256168252833928) (lf 2105535) (lf 123709890928845) (lf 3326271)) (node (lf 6241394701) (lf 7896134315035445444742) (lf 59380406698020) (lf 126454441230366)) (node (lf 95668720124038) (lf 7449862223) (lf 62129856897071) (lf 14227767363))) (node (node (lf 4765048839) (lf 33538661720085) (lf 47834259308566) (lf 7449862207)) (node (lf 3556941843) (lf 1859779) (lf 6510338127) (lf 3342667)) (node (lf 6509830175) (lf 114912455598217) (lf 60480052314150) (lf 15033720928)) (node (lf 1925293) (lf 62127843434569) (lf 62129722499121) (lf 16913031292))) (node (node (lf 40134926016521) (lf 4228341811) (lf 8255168603) (lf 3326211)) (node (lf 47832447049751) (lf 112713432342661) (lf 1008928926708908190) (lf 3309935)) (node (lf 417827) (lf 1925325) (lf 893035) (lf 15435874344)) (node (lf 15906250925) (lf 123709085573265) (lf 811091) (lf 131955623329876)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 6107619411) (lf 16443547861)) (node (lf 113810124955783) (lf 4228341791) (lf 68725987057749) (lf 3195179)) (node (lf 102815008776339) (lf 98530627489893313900199942) (lf 1153045214564843680) (lf 10603487262)) (node (lf 1368103) (lf 13758931085) (lf 139104396091621) (lf 13422362678))) (node (node (lf 11074117765) (lf 16174686381) (lf 1098999269653364932) (lf 68727664771132)) (node (lf 3422740499) (lf 1450145) (lf 9298167940976811344076) (lf 3293509)) (node (lf 414364153214615572) (lf 40136939708425) (lf 9003074085041039229092) (lf 138549069316126)) (node (lf 26391030841380) (lf 14966989007) (lf 7449927727) (lf 15033172035))) (node (node (lf 13355786375) (lf 32988905898004) (lf 135804653068487) (lf 7382745150)) (node (lf 5704425477) (lf 42336097181701) (lf 6376054863) (lf 3211615)) (node (lf 10805829777) (lf 1044945627757707400) (lf 9076843046387410583718) (lf 1925283)) (node (lf 1532067) (lf 62128917192781) (lf 62129655382064) (lf 125357748158536))) (node (node (lf 110510650499207) (lf 12819325083) (lf 14832853203) (lf 3211543)) (node (lf 10671546515) (lf 125908377247941) (lf 53332690051105) (lf 3219847)) (node (lf 1466531) (lf 1794243) (lf 1941739) (lf 16912449576)) (node (lf 12684992653) (lf 114912724066449) (lf 2023669) (lf 126458199326806)))) (node (node (node (node (lf 2483101701) (lf 16107044971) (lf 2483101701) (lf 2483101701)) (lf 26941189333009) (lf 14295916691) (lf 8389615707)) (node (lf 26940249612297) (lf 4228243487) (lf 8389402717) (lf 3326251)) (node (lf 119859250946194) (lf 127007486189767) (lf 106993846205060452603936802) (lf 10603642910)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 139104396091565) (lf 15301640246))) (node (node (lf 13221798021) (lf 3691421747) (lf 9003002017000365523092) (lf 9445872513900345131228)) (node (lf 10403094675) (lf 1597507) (lf 1135028616763703500) (lf 3227975)) (node (lf 122606218076303) (lf 40136872591368) (lf 9003074085041038983332) (lf 1335348)) (node (lf 385069) (lf 16040714439) (lf 132507192058031) (lf 15435874371))) (node (node (lf 13355901063) (lf 34088551858214) (lf 1108003719927611542) (lf 17248952545)) (node (lf 14295408773) (lf 55531042086981) (lf 123710025195735) (lf 3309923)) (node (lf 123705863954577) (lf 745549) (lf 128108608659657) (lf 442408)) (node (lf 3288703013) (lf 62128917192721) (lf 9445818464107210014896) (lf 131954818023496))) (node (node (lf 13490004101) (lf 68723570860085) (lf 16846151899) (lf 3277083)) (node (lf 14429642887) (lf 8412634141899923931268) (lf 436900847076114464) (lf 9664102416)) (node (lf 24741763391493) (lf 5436448837) (lf 1941613) (lf 13422362676)) (node (lf 3288719399) (lf 132506252353737) (lf 2007219) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112a414c30d0895 0x1952415c3130992 0x20be14e882d8c3a 0x10aa418c4110899) (w 0x1952419c6330bd6 0x17e432248358bd6 0x17c413146458c92 0xc3422846498a9a)) (q (w 0x20e6268882e906f 0x14e629c85fb0a7d 0x71c14d819904bd 0x19a43418699031e) (w 0x1433086670cc6 0x21c04680a88a7f 0xf417f408d86f6 0x18fc21b843b0b2e))) (q (q (w 0x2a620e86150c4e 0x195441dc5ed04c1 0x139c270837a907b 0x21062f9844c907f) (w 0x10e622085fd0871 0x185431f860b0875 0x210e11f82608883 0x1044216484581de)) (q (w 0x212630e8636908f 0x212e07b80fb0031 0x116e22d860508c1 0x10f2230c4e3063a) (w 0x165c3c3484d85e6 0x1f9a427c78f0f22 0x21463f787f10b2e 0x76a429c6010c7d)))) (q (q (q (w 0x152242ac2a3054a 0x1bdc36348578a3a 0x59c0ac872a90b3 0x2176192806290b7) (w 0x45242fc5ef0a61 0x117a08ac47104e6 0x187432842738646 0x218600e825488e3)) (q (w 0x1942431c4e508b9 0x219e22588658bd6 0x194a434c2eb086d 0xc9422d486b8c3a) (w 0x21be33b80f290db 0x952438c67701e9 0x81c12f4873847e 0xbac21c42078416))) (q (q (w 0x21d61ff85188417 0x191243bc5ed0ca1 0x18543c048798b2e 0x1a7436c86cc90f7) (w 0x219a43ec1c706ce 0x1a7a1d6c3ad0762 0x117a1d8c1c70ce2 0x106c21d469f8bfa)) (q (w 0x21fe2f8853090cf 0x76a440c3050895 0x1bcc33c48838c52 0x22162d586568cf3) (w 0x221e1ab838b06b1 0x117a33ec6710cf9 0x59c3c24889864a 0x22360b387e49117))))) (q (q (q (q (w 0x1912447c1670fe5 0x137c43648918afe 0x2256272845a9127 0x195244bc6230ca9) (w 0x189c24248998bda 0x1a7634e81c69137 0xdea44ec4870a31 0x14641de84750726)) (q (w 0x20d4226489f8a2e 0x1c6439180189143 0x3f407f80f90e47 0x1ed442587289147) (w 0x1f4a425c8a30e9a 0x94a452c329063e 0x20408748a7847e 0x22ae30e86349153))) (q (q (w 0x942456c2fb0879 0xbc429d48af830a 0x22ce14382509163 0x94a45ac4cb0895) (w 0x216437448b78be6 0xcf245cc5bb06ce 0x1bcc33348bb85a2 0x22fe0028699117b)) (q (w 0x14d429d81f50b4d 0x1445e86c89183 0xa40dc48bd86ce 0x231611f82509187) (w 0x14ba463c6f30d91 0x126428348c98bd2 0x23362d085349197 0x97a467c5f104bd)))) (q (q (q (w 0x61429848d1847e 0x19be338866e91a7 0x10ac338c5ef0a59 0x235e0c281b691ab) (w 0x18ca46cc4110895 0x189c30848db8c3a 0x237e06c842c91bb 0x61429948e18932)) (q (w 0x239613d82bc91c7 0x239e3cf85810f4d 0x10aa474c3df0a09 0x199c00248eb85b2) (w 0xa1c31b46678cd2 0x9542f9842c8cd3 0x84c10882bc91db 0x132c26887288423))) (q (q (w 0x1dfc16c87868427 0x23c61c3863291df 0x71a479c3d90681 0xf6419e48bf917e) (w 0x1a6634c81c691eb 0xd9a47bc5e90a59 0x17ac31b46c98d92 0xb6419e48f98856)) (q (w 0x31e063824a91f7 0x140247ec49909f9 0x125421548ff8932 0x198c33080049203) (w 0x198e24c842c8cc3 0x98a481c4111169 0x121c21d4905847e 0x17cc1314907819a)))))) (q (q (q (q (q (w 0xa7439a4909889e 0x24362f9844e9217 0x18da487c5810c65 0x244e12989118bda) (w 0x10e248ac399086d 0x132c3b4491785f6 0x18e630e86389233 0x2b4055807b010d)) (q (w 0x1bc11481ba9237 0x247e0718262923b 0xa1c490c0d904a5 0x24960a785009247) (w 0x18d2493c41b08b9 0x1b5a494c589050a 0x112a36bc36710b2 0x20e438e48598bd6))) (q (q (w 0x24b62d986509257 0x10e2497c4e50a21 0x106c21e493185a2 0xa1c25286369267) (w 0x24de2f8852e926b 0x1294423493984aa 0x10b249ec0d91277 0x23c056493f894a)) (q (w 0x250e2d586509283 0xd4c1ab83ff0ac9 0x251e2718458928b 0x252621084df08b1) (w 0x10da4a5c5e90c65 0xefc2e2494d85ee 0x16d42db887c877f 0x25462528848929f)))) (q (q (q (w 0x153a4a9c5ef0a99 0x255e2d589558342 0x15224acc4d9105d 0x16ac2e9495b8b56) (w 0x5a60b4851492bb 0x146228ac5e90a91 0x145a4afc4b307e6 0x20fc38e49618986)) (q (w 0x145a41fc77d0f1a 0x138c28b496389ca 0x160431a496587da 0x25a606f843a92cf) (w 0xd0a4b5c4870871 0x254c227496d87ba 0x25c6168853092df 0x25ce04380ab0105))) (q (q (w 0x1fa24bac5970c81 0x113a4bbc7ef0b56 0x15c2ab4979861a 0x25f62ad856892f7) (w 0x156a4bfc2d10685 0xe3c28c49818c32 0x19be33780049307 0x155a4c2c4df08b5)) (q (w 0x261e290855d0c32 0x153a4c4c06f0685 0x23c0a4498b861a 0x263e04480ac931b) (w 0xd624c8c51d0a95 0xf742eb4993864e 0x265e28e854c932b 0x8a43f74999861a))))) (q (q (q (q (w 0x15841ac499b8e0e 0x12c421d499d87fe 0xa3414581da933f 0x268e06c893e9343) (w 0xa3e0e481d3051d 0x156a4d2c5210aa1 0xcc21e49a78b52 0x2676193899c9353)) (q (w 0xb9c1b388c70d69 0x26ae304853c918f 0xb6440a49ad8c7e 0x136441649af8fc2) (w 0x92e0bb824a9363 0x171a315c57d0c55 0x15e42e145c78af2 0xcce16583328b87))) (q (q (w 0xcba198c2cb0661 0xb24181432f8596 0xbf616482fc8607 0xc0217fc2c905fd) (w 0x5d40d743018592 0x17162bc85c4835f 0x169a2d2c5770b49 0x5cc0ca45a78aee)) (q (w 0x31e13c80c6832b 0x165213cc579077d 0x15bc2c943bf8ade 0x16462b785908b27) (w 0x6a20d5c16d0355 0x5bc12441a982da 0xba616082e88493 0xc5a173c2c105cd)))) (q (q (q (w 0xb0c18d43178586 0xc6616183188637 0xb920c6c16b0319 0x15c42dd42e58582) (w 0x147e2b9851e8b2b 0x6420c7c16b031d 0x185c458419182d6 0x22c630989ac8b77)) (q (w 0x2a244fc2c9113d 0x135c1d640a986ee 0x253e2b8894e875b 0x14fa046c0130119) (w 0x19b4002453f82d6 0x199633280048cdb 0x71a002c66b0009 0x1a5c0e3466b8d2a))) (q (q (w 0x71e34d81c68d2b 0x92234bc6a50491 0x1b141b342498d4e 0x1a9636383668d37) (w 0xd9a353c6cb06cd 0x1b3c1b346c58d9a 0x1b1e36e851e86cf 0x147a365c6e10a3d)) (q (w 0x1b7c28f46cd8db6 0x1aee37a86ba8a3f 0x1a6a335c6f50cd5 0x1bdc342469b8dea) (w 0x199637b86648d0b 0x1a9234ac6f70d29 0x1bdc36646a58dee 0x1a1e37986868d9b))))))) (q (q (q (q (q (q (w 0x1ad2347c6f30d1d 0x1bcc35f46b58de6 0x1b1e37986c68d7f 0x71a002c6ed0009) (w 0x1bb435341c78dda 0x1ade36c86b68d4f 0x19b2360c6d90d81 0x1b64362466d8db2)) (q (w 0x1abe35886ae8d8b 0x1a4a345c6b10d15 0x1ac412446938d62 0x1ac63e380188493) (w 0x621b8c3710031 0xb2400c42cd859a 0x1b3e3e280188593 0x6215fc2bf0031))) (q (q (w 0xb3c00c42cb8596 0xdae1b58018859f 0x621bbc3770031 0x1ef400c46d98ec6) (w 0x1b763d680188db7 0x6236fc7b10031 0x1f2c00c46e18f9e 0x1bce3da80188ddb)) (q (w 0x6237ac7950031 0x1ee400c46f78f82 0x1df63be80188ec7 0xdea00cc7030031) (w 0x1d1c1bd4017802e 0x36006837a8e07 0x1c0a009c01306f5 0x1d5c358437b8eae)))) (q (q (q (w 0x31e0bb80c68d63 0xafa367c7550d9d 0x5e416742bf8e8a 0x1b2e0b886ca859f) (w 0x1b3228fc1710a3d 0x5c436346cd82e2 0x1b1e39d86d882e3 0x1b7236cc7510db5)) (q (w 0x1d2c36f46db8e92 0x1b7e3ad86e08dbb 0x1bca370c7590dd9 0x1d0c37a46ed8e9a) (w 0x1bd63a986f68de7 0x1df237bc74f0ec5 0x1bec00c47038e7e 0x2a61b680a88033))) (q (q (w 0x24e2046c0070119 0x15fc29e46fb830a 0x10f4243860d0c7a 0x9423a3c6170872) (w 0x26723b1c18510fe 0xbcc166477d80f2 0x12c421d8439083e 0x90445f47958c2a)) (q (w 0x94c0c187ad8486 0xbc41ad47b184ae 0x9423dac3ff0ac6 0x7e432147b9926e) (w 0xe5430587bd8b4a 0x110430a843b0872 0xa7442244418962 0x1f1606c842e8f83))))) (q (q (q (q (w 0x1f1e06e80df0d8d 0x1f2e3bf830d0f11 0x114420c830f0ccd 0x16ac3c447cf889a) (w 0x1ef431f48458f1e 0x21fe168843e8f7b 0x24de4b385ed115d 0x22f249cc94b0a5d)) (q (w 0xd0a45ec4150826 0x7bc441494b87b2 0x22fa441c6450c86 0x76a4cec19d0346) (w 0x1c9a4d6c235045e 0x6842a549b3853a 0x225a4dac51d0b56 0xf5c1b349b7898e))) (q (q (w 0x182c22f49b987a2 0x26f60d089909377 0x26fe2b785710ba5 0x26b24e0c48906cd) (w 0x270e38087a50e86 0xefa4e2c3230ab5 0x9824e3c6c50dca 0x122421549c9848e)) (q (w 0x273626385009397 0x6ac0db49cf8912 0x121c44849d18a52 0x19041cc85a493a7) (w 0x275e29285f493ab 0x26e44e6c48d1399 0x276e1cb808693b3 0x195a4eec1a10a99)))) (q (q (q (w 0xd4a4efc29d09a2 0x38c41e49e18642 0x278e22c845f0986 0x256a4f2c4b510d1) (w 0x67c13149e78a3a 0x27ae31282a093d3 0x27b624c83d70a0d 0x17424f7c2970ca9)) (q (w 0x21b24f8c56f0ae2 0x1604296486d8206 0x27d6066843a93e7 0x18ca4fbc2910579) (w 0x40c44449f98aea 0x27ee12285f49113 0x9924fec4eb08b5 0x188431b49ff8532))) (q (q (w 0x236a501c2811403 0x160446d4a058b12 0x8041018652940f 0x80410186569413) (w 0x1a6c37185929417 0x19ac3504a0d8ade 0x9c299422d845a 0x1b4634d86d08d43)) (q (w 0xc8c22c4a0f87c6 0x19bc35c4a118c32 0x284e160802705ca 0x194a50ac5730a5d) (w 0x80412f4a178b2a 0x27e62b789f89433 0x286e2c682df11a9 0x14ba50ec04d0a99)))))) (q (q (q (q (q (w 0xebc2a44a1f8a3a 0x2872511c3a91443 0x9c2984a1d8096 0xb961bf82e4944b) (w 0x1a82513c51d0a59 0xf3436446a1830e 0xd841af83e29453 0x1ea432d87a69457)) (q (w 0xe141c48532945b 0x1f3432d87c8945f 0x28ce2cf88549463 0x28d62ba85710ca1) (w 0x195251bc5e90ca1 0xe242964a398c4a 0x28f619185509477 0x194251fc57f0c7d))) (q (q (w 0x133c2828a41874e 0x28562b78a149487 0x18d2522c1e10c69 0xf341a04a4791ee) (w 0x292e01f82c89493 0x6e2526c51d0be9 0x4c36c4a4f804a 0x9ca528c00d002e)) (q (w 0x8e44c74a538836 0x2956261882c931f 0x292a52bc2910ca9 0x38c22d4a4b82e6) (w 0x296e261845a94b3 0xe0c46a4a5d81c6 0xc1452d4a5f86fe 0x1c02531c0e314c3)))) (q (q (q (w 0x1652532c7a70472 0x15cc2964a678dd6 0x18943294a698ade 0x29b628d853094d7) (w 0x20ca537c0170595 0x1642538c37f0706 0x7a4539c6c50dca 0x29de378859494eb)) (q (w 0x29e618d86bf0d91 0x28ce15e8a330bcd 0x5c00680130dd9 0xbac1a94a7b8ff6) (w 0x29fe209842a94fb 0x8e4540c15d0579 0x100c0ae8a329507 0x1532519c65b0472))) (q (q (w 0x68428e89bd0756 0x284620d8a10950b 0x1902543c3730979 0x167c3204a898c52) (w 0x2a36168833e9517 0x1b12547c0131495 0x1b22548c4cf098e 0x1562549c4cf098e)) (q (w 0x272a54ac5bd114a 0xed420349cb8826 0x8dc11881da952f 0x2a6635e831a846f) (w 0x117a54dc2590be9 0xc945374a9d865a 0x4c3704a6f863a 0x116a54fc821002e))))) (q (q (q (q (w 0x13ac22c4aa18646 0xc0c1ab4aa3863a 0x23741bd4aa5910e 0x2a9e16782cb02ee) (w 0x155c2a88217035d 0x1dc20183589553 0x2aae1db835880ef 0x2ab61ac803306a1)) (q (w 0xd4a557c30306a1 0xfdc1a94ab180a6 0x174a03ec07d05de 0x264629789910362) (w 0x2aa559c4230599 0x16ac4c84ab5811e 0x1a2c0c649918a3a 0x28861848a20956f))) (q (q (w 0x141255cc39505fd 0x13c18b4a239446 0x2af60d2825e9577 0x152255fc1a704c5) (w 0x288c560c3a70746 0x2b401680aa9447 0x2b0e0f3818c805b 0x12ee260836d0975)) (q (w 0x1306002867b01e5 0x2b160408087015d 0x139c563c3e70a2d 0x50c10c809a9593) (w 0xe6c0434219828a 0x29c05681ed006a 0x7b62c085d2806b 0x10e2565c6590c7d)))) (q (q (q (w 0x165c31f4acd8962 0x218e07e8862959f 0x179a02ac05512f5 0x269c32b497b8b32) (w 0x2b4e268871a95a3 0x2b5624f82871091 0xb3256bc3d90a09 0xef41984ad980f2)) (q (w 0x20b43bb4adb88ba 0x2b7e077883095bb 0x2b8633086b305cd 0xeac2d9862510f9) (w 0x2b8e22586570caa 0x14da572c9531051 0x106c22f4ae78a42 0x2bae1e585e295d3))) (q (q (w 0x2832576c5b10ca1 0x2bc62988aef83ce 0xc1c1d6c3ad0765 0x14744f943b38b62) (w 0x2bce34386c893e7 0x14c257ac41b086d 0xbc421b4af785b2 0x2bee258864495f3)) (q (w 0x10c257ec3ff0bcd 0xffc28b4aff85b2 0xb8617084309603 0x11b6233846d0859) (w 0x1974581c61d0f99 0x2c1e11f85f4960b 0x1874584c2c7058a 0x2c360a888e89617)))))))) (q (q (q (q (q (q (q (w 0x36416082c5085d 0x2c463d7877b161f 0x2122589cb0b0ef5 0xffc2874b15893e) (w 0x11742fb843a962f 0xb0416188f49633 0x2c2e585879291eb 0x22d258dc31f0aa1)) (q (w 0x144258ec2c50586 0x19419f4b1f8796 0x2c8e30c8a3c9643 0xafa592c3cb0679) (w 0x522593c017001a 0x117a594c5170776 0xb044694b2b8c32 0x7d40ca4b2d858e))) (q (q (w 0x1c8614e8720965f 0x2772139c61904e5 0x2c9a598c2c70586 0x144c21c838b076e) (w 0x2cce3e181670a32 0x2aba59ac2f10879 0xa343204aaf955a 0x2ce61438252966f)) (q (w 0x17d259dc615133d 0x2cf616382c50c36 0x117a59fc3ef0a2d 0x22a25a0c45d077a) (w 0xe4c21e4b4382ae 0x2cc43b04b458876 0x18744a14b318f7e 0x2d262578438968f)))) (q (q (q (w 0x2d2e22c805f08b9 0x116a5a6c49911d5 0xcac22d4b4f81fe 0x17125a8c1030657) (w 0x155c2a881ad0786 0x2d561db801296a7 0x256a5abc05d08bd 0x143a4adc2c70586)) (q (w 0x14d25acc3cb0986 0x185c59a4b5b85e2 0x279630a89e4966b 0xaec0874b5d8836) (w 0x2d7e14e82608577 0xd5a5b0c3cb09f9 0x184c5674b63864e 0x59c32e8512959f))) (q (q (w 0x144c1ca8b5496cb 0x190a5aac63f0a32 0x182c5a54b678c16 0x260c3224b698c02) (w 0x2dae272886c9307 0x43a5b6c23f1671 0x130c4174b6f81c2 0xfcc2884b7188b6)) (q (w 0xfcc176835296e7 0x2dde2d5886a96eb 0x2cc25bcc2f10871 0x224c0094b7b8aba) (w 0x4c593489388c2 0x2a262cb8a88964f 0xcaa593c7c3164d 0x2dd4449432b81fe))))) (q (q (q (q (w 0x224e03c80ff064a 0x43a598c55f1661 0x107c59a4b75819a 0x2dfe273851096fb) (w 0x25d25c0c065021d 0x2d5459949758c26 0x10e44cf841d02ce 0x190c13d8253019a)) (q (w 0x1f0c30e87cd0c2a 0x2cce584861b047e 0x1441dd80a30431 0x2cca028c143021e) (w 0x1dec5848b11160a 0x12c458140a38f26 0x1e4c5888b090146 0x182c31f40a38ef6))) (q (q (w 0x18541c5838f086e 0x2c1603f83529607 0x2c2630c83230ab1 0x248a599c1670a2d) (w 0x56c2784b55847e 0x24d630e893489e3 0x2e0e16282c30895 0x2e160518b1d0f6d)) (q (w 0x278a5c3c42304e5 0x1efc30c8aa30e42 0xc743c982c313ce 0x28c3db88f50f56) (w 0x1e459883568e43 0x2cd406f80dd06e2 0xc7439087bb05e2 0x1e4c3a288f50f56)))) (q (q (q (w 0x1c8620d80a30f6e 0x268411885c10bbd 0x8fc59e8a3112ea 0x165c31687c30e8a) (w 0x1efe3bd87930f92 0x1f243df8b7b0f25 0x12d42568b270e42 0x1d84596877a8e43)) (q (w 0x1c8639087bf8f76 0x1c863908b850f65 0x116c03c83b706a5 0x2c2c3e649e381fe) (w 0x37c45647218e42 0x2a8e03c810e915b 0x1eba390c7210ef5 0xb1424387210856))) (q (q (w 0x2c4c3c947218582 0x18544334b0b8f9a 0x2cf4518863e90cf 0x1c843c9877b047e) (w 0x1f242cb86130c5a 0x2bd23c9cb0b0f7e 0x1eac5888a3185e2 0x28c3db879311ea)) (q (w 0x1ecc3df8b0b0c26 0x1172051c721170a 0x52c47f47218842 0x14ec59785348f27) (w 0x1efe2fe860d0f57 0x21e247ac0dd16f9 0x11d42774b0b8cb2 0x12c430a84369623)))))) (q (q (q (q (q (w 0x2c9e1b684ee9627 0x1f220f9c1f30329 0x2104131495b92b6 0x3400b86dc965f) (w 0x2aca598c7ed0026 0x186422d845d065a 0xf421a83029567 0x155430c832e967b)) (q (w 0x119c1b34b7b8aa6 0x18645294b7d8712 0xa5414d887c94a7 0x2e2601f8194970b) (w 0x2e2e06980db0cdd 0x47a47cc49711f1 0xfcc009427784ee 0x3454f4b8d87ce))) (q (q (w 0x19bc5be4a9f9042 0x18dc1298635004a 0x1eb41294b8f84a2 0x28c630b8a308f5b) (w 0x10f213bc2770285 0xa1431b4b9181ba 0xf6c0a885049727 0x90c01484c0972b)) (q (w 0x10a41298257047e 0x21a625788688983 0x1a1c07889e9031d 0x2e5e34e86990cda) (w 0xa1412881e70c79 0x98c027844e9733 0xe8c18c4b9b81e2 0x2e7e1318740973b)))) (q (q (q (w 0x18a4b8c971087d 0xdfc5074063860a 0x2196432844c941f 0x2cd25d0c6191551) (w 0x19f44dc4ba38836 0x15fc13d8646974b 0x28f62908a3c974f 0x13f25d4c3870679)) (q (w 0x54c4744bab890e 0x2ebe2618942975b 0x2ec630e84cb0ca1 0x141a5d9c0650371) (w 0xed45bd4bb587b6 0x5b45d94b7b8aaa 0x104c2fa4bb382d6 0x185c178843e976f))) (q (q (w 0x1abe35783669773 0x952448c27b1121 0x5ae39e816b02de 0x24c25ddc4cb09f9) (w 0x2d9c4cf4931819a 0x14624cfc6150962 0x17ac45a4b67876e 0x18da521ca430746)) (q (w 0x38c5cf4bbd892e 0x274e13d89d2973f 0x2e7a5c3c0f9170d 0x171a0b7c16f02da) (w 0x2e7e2ef85e70772 0x1c5c0ac8bb3021d 0x23440b580cd053a 0x1cf40b687410e72))))) (q (q (q (q (w 0x5b620d884c82d7 0xbf20b5c16f02d5 0x12cc4c1403f807e 0x594202851682df) (w 0x147e163851e8e2f 0x1b2a0b8c2c702e1 0xb1c36646cb858e 0x1b361c98b3c858f)) (q (w 0x2c0a39cc61715f1 0x184c544473d871a 0x260e2b78b7c8e83 0x286a054c4ad0151) (w 0x15bc4e34a1b8942 0x2a1e1b48a86938f 0x15621d9c4d70765 0x297a2aac5550c06))) (q (q (w 0x128453845598702 0xece1e783b294bf 0x10aa538c18510e5 0x1a445e8b8b1382) (w 0xcf419f83d3079a 0xd9a4e0c16b01b6 0x234a544c489092a 0x5c54748d38a3a)) (q (w 0x23ac4e988e2951f 0x287445f49d38ec6 0x944100826b0162 0x234413181b704aa) (w 0x22fe0b581a1047e 0x22fc0db81e104a1 0x8fc43081a1047e 0x684430c1b90146)))) (q (q (q (w 0x26f42b881850a3a 0x2c0e36585f4917f 0xc3407482590cde 0x112c226882d061e) (w 0x95259ec16b0146 0x5ac5704b7d8316 0x2ece0d0826295c3 0xfa5dfc3950c89)) (q (w 0x9b412f4bc18726 0x233c2a5426d84d6 0x1522100c2030402 0x26f43b548cf861a) (w 0x233a5e1c79d1006 0x103c43f48cf8a3a 0x29425e2c44b067a 0x17bc2164a519022))) (q (q (w 0x3c00380e0978f 0xb542c1852c9793 0x91c1314bcb8bde 0x23c42154bcd81d2) (w 0x77c0c84bcf8942 0x2ed624f8bb497a3 0x22825e9c14f15ad 0x2f5607784d9053a)) (q (w 0x1be2464c8c912cd 0x1f7a5ebc14f02a6 0x625ecc3df07b6 0x1c44009800d002e) (w 0x2d9e5b3851297b7 0x2f760ff82090ba9 0x271a5efc5eb15d9 0x2f862e885d503c6))))))) (q (q (q (q (q (q (w 0x98412f804b01e9 0x174030845a97c7 0x14c02b845a97cb 0xe1c2c2887c97cf) (w 0x2fa60b585310a5e 0x2fae30c83231291 0x2fb631184d30ca1 0xc6241dc83b0ca5)) (q (w 0x135c43e4bef8d86 0x325f8c16b09a6 0x18fa5f9c3fb07de 0x14025fac7bd0b46) (w 0x253a5fbc5050702 0x5ac3d8494f82d6 0x26760b5899c8f63 0x12330c16b0cc1))) (q (q (w 0x5ac332400582d6 0x22f60b588bc8ccb 0x199a337c16b0cdd 0x5ac336466782d6) (w 0x1a760b5869c8cdb 0x1a621d8c16b0761 0x5ac335469982d6 0x1a560b586948cd7)) (q (w 0x1f3a0e3c16b038d 0x5ac43e47cf82d6 0x8b60b5822c90fb 0x2b8a509c16b1425) (w 0x5ac5c24ae382d6 0x13060b584c0970b 0x2e3a3d6c16b0f59 0x5ac5c54b8f82d6)))) (q (q (q (w 0x5ae0b58b969717 0x28f25cbc0e30899 0x19b434e4a3d8abe 0x165433386ea97f3) (w 0x20a445a83ab061e 0x2ff6076844c97f7 0x2ffe3f083db0e29 0x30060fa81eb0bc1)) (q (w 0x1a22339c6610ce5 0x195a601c18f0cda 0xf642ea4c0589ae 0x3400986f6980f) (w 0xd9a604c807002e 0x17c42a54c0b8cde 0xe4c5df4c0d84c6 0x303e0c28254977f))) (q (q (w 0x47a608c1670a31 0x43a064c0c90906 0x2172241c0ff17ce 0x217607f8be517ce) (w 0x2f96559833108b5 0x94412980251805 0x7e40f782bc9807 0x19441d285d083df)) (q (w 0x93c2994c138b62 0x112a60ac2d9085e 0x21ba60bc4d7060e 0x624128486f8cca) (w 0x306e10185949833 0x30761cc838f0a21 0x10e260fc2d31815 0xd4a610c2f301be))))) (q (q (q (q (w 0x308e1798439005e 0x1772612c1af0ab5 0x309e2bb857907fe 0x15dc2be86130c81) (w 0x14d401f85369853 0x15ec2bb836f007f 0x185c2af8b5a9857 0x19025adc57b0aee)) (q (w 0x30b62bb857d0c2a 0x1aca617c0cd16d9 0x10a417282090cd6 0x14cc2eb85d30042) (w 0x24e446b81bd0df6 0x160449b828504fe 0x1bc0de4937830a 0x30ce0c281bc9863))) (q (q (w 0x15e42a980610aa1 0x1afc18c4c358af6 0x68412f4c378d92 0x33459c4c39847e) (w 0x30ee1ef85069673 0x3024465c1531195 0x1fb41bc836f06ea 0x30fe0a98506987b)) (q (w 0x30ac1e58c271879 0x30ae2bb85790bba 0x6ec61ec1a10f49 0x158c620c7dd00de) (w 0xdd45ed87731856 0x1f72615c36f06f2 0x14f42b1817b1862 0x15ec2bb821d0a6a)))) (q (q (q (w 0xde41ba823917b6 0xbc46204c3186de 0x87415c8c2b1862 0xdd411c8bdb0ee6) (w 0x1172615c36f06f2 0x132c3998a7b01fa 0x125c27e84c309a2 0x177461383cb1812)) (q (w 0xdd41b785790ac6 0xae4620857706f2 0x185c30987ed104a 0x2f6c61585f70bfa) (w 0xdd41b7821d0472 0x2582615c77306f2 0x18742ea86510796 0x1e92618c8210b56))) (q (q (w 0x16241e884c7170a 0x25742ea86510b0e 0x15b42d5861d16ee 0x20946188c090f86) (w 0x87415b82b11852 0x20841bc837506de 0x30ae15c88111856 0x14dc29e82f10ad1)) (q (w 0x30c630b857b0aee 0x1e32620c58910f9 0x310e10e81b7030a 0x992622c0dd0d61) (w 0x6840dd4c47853a 0x312e0d088d69893 0x6da626c2871049 0x1dcc10e8185187a)))))) (q (q (q (q (q (w 0xcf2615c78d1856 0xa540b54c3d861a 0x51c061811e989f 0x2fbe3378bee98a3) (w 0x314e1d8858714ed 0x1f74528806f1865 0xdd41b785610aba 0x17dc29b4c5586f2)) (q (w 0x5ec0c285531022 0x315e0dd81bd032e 0x2f6c2bb821d00de 0x30ac40c87730472) (w 0xdbc1ba83790af6 0x15e462b4c598af2 0x14d262bc57b0aee 0x73c5c4c5371712))) (q (q (w 0x177262dc57b0aee 0x15dc2bc83450572 0x10f448187ec98bb 0x317415c8c271812) (w 0x1dcc0d98873019a 0x1fec1b7837506f2 0x15ec62c87dd1646 0xc1461588190af2)) (q (w 0x1e9462d8a511886 0x154c2aa85f70c0a 0xdd41bc857b18ae 0x20643b9857906de) (w 0x6ba481c21d1856 0x204429b85f7186a 0x65c0db817b030a 0x75410e89031647)))) (q (q (q (w 0x30ac40c87730aee 0x75459149038af6 0x2c8e2bd87730aee 0x16042eb833b11c5) (w 0xae43208825126e 0x8fc0c2825104f6 0x17dc62d87a514a2 0x1dcc62b8b230aa6)) (q (w 0x15f410e89031042 0xde41ba836f0af2 0x20642bd85770ada 0x34c3f649039856) (w 0x19d461686651647 0xcd449b8073104a 0x29c42b581bd003a 0x1f0c2b68523030a))) (q (q (w 0x17d249bc5c90ee6 0x1a74365866d0832 0x944142827f0762 0x2fc2613c1b300da) (w 0x2c459e8261052a 0x18743e1856d0832 0x2e3c14a882c986b 0x18d41c48c3502d6)) (q (w 0x1f0c2b6824f1092 0x17d261ac61d047e 0x1a6420c8c4382e2 0x30d4129827f0a7e) (w 0x309c0de817d0306 0x1f7441283b30c3a 0x24dc408855f1852 0x1f0c2b68199033e))))) (q (q (q (q (w 0x24de11f87731032 0x5f40c1829b189d 0x6dc46b825f179a 0x1dcc3e1856d126e) (w 0x2e46214937847e 0xa6c14a853f0d32 0x97c0be818300d2 0x8fc0db81bb04c6)) (q (w 0x139441787328173 0x201c28b8c278986 0x30d61a088f30796 0x19b40b880b50be9) (w 0xa1413f869d0d32 0x6cc036887304a2 0x2e40cc819f186a 0x148c61488250c3a))) (q (q (w 0xc1419187dd0ad6 0x24dc53d86190ab6 0x8742e4823b013a 0xdbc0ea8579039e) (w 0x15ec2b6837906ea 0x8fc3b988190f86 0x8e462a8bda813b 0xac43d2809d1042)) (q (w 0xdbc10e82b9056e 0x30ac40c837906ea 0x51204ec7731206 0x1ccc05d84c30222) (w 0x2f540748419089a 0xade06688a68477 0x30a4412861d0171 0x157c3ee82b90562)))) (q (q (q (w 0x1e940db81851022 0x8743b9809d032e 0x30ac40c87c30ada 0x3a4226409d9206) (w 0x27604e878c8173 0x6ba25fc4bf0a25 0x2fc165490380ba 0x128c364403d807a)) (q (w 0x18fa49bc6670922 0x30a62bb857d0c2a 0x2c4a615c89904bd 0x106c4b44c358836) (w 0x3112621c4b10c2a 0x93c2184c4581be 0x315620b844a989f 0x315e0f281e90a5d))) (q (q (w 0x2d8262cc08106b1 0x185c29b4b61890e 0x317e33786c298bb 0x21c2630c2d911a5) (w 0xc3457248718cca 0x1ce339807295cb 0x19ce18a80f112dd 0x25be30f848f0c65)) (q (w 0x20c421680e316e9 0x3f422d4b758822 0x31960d08c2a98c7 0x21f25abc06116ad) (w 0x61450f4c678b5e 0x31ae0bd825698d3 0x21f2636c3d91775 0xcc2637c5850b06))))))))) (q (q (q (q (q (q (q (q (w 0xb642174c7180b6 0x31d6268873298e7 0x65263bcad51049 0x2b0c2964c798076) (w 0x253c3284ac38a62 0x31ee30e84f50916 0x194263ec24104a1 0x29fa63fc4cf0b6a)) (q (w 0x112a640c2d9091e 0x320e186841709a6 0x1532642c66b0dc5 0x1b441f24c87933a) (w 0x68c18a899687cb 0x3226092842c8da3 0x322e1d285b10ba9 0x199a646c2050375))) (q (q (w 0x191a647c699033e 0x119c3194c918c26 0x9fc31a4c938c3e 0x325e43e8c958c42) (w 0x1a62614c4b11851 0x9ec3224c998b66 0x326e2168253090e 0x174264ec1e110f9)) (q (w 0x32862ea8c9f83c6 0x141a651c30f0ccd 0x1a543464ca5892a 0x18cc1c085d0994f) (w 0xea419e4ca98b0e 0x7c3334cab874a 0x2f340db81bb01e2 0x165460d820904ca)))) (q (q (q (w 0x15b436486a50dd2 0x10445e74cad8f86 0x32c613d82b6995f 0x32ce12b817d0f61) (w 0x326a65ac0330871 0x326e11f85770822 0x218a65bc8a70f19 0x190415385f70bfa)) (q (w 0x1fec65b827b057a 0x1fb43d280d91936 0x7542be865d1852 0x1e3404e857703b2) (w 0xa5461c41d582ce 0x2e6c336853f0a3e 0x15b420880d30bea 0x614012823f0f86))) (q (q (w 0x1b2461c8170854f 0x2cf460b8467170a 0xbc420787dd0bea 0x1fb430b84390876) (w 0x15b40c28811054e 0x121c11f861d0f86 0xe243b98025019a 0x229c31a825103ce)) (q (w 0x209411f861d0c6e 0xa1c3d2878d03aa 0xa9e3c681d5104a 0x3f4130829d0e65) (w 0x1ec5f24b3d81c6 0x197c087834b0816 0x33428985110906 0x1d5c31b88a7090e))))) (q (q (q (q (w 0x116c0b3837506de 0x1fec6138b3d050e 0x18743d2823f054e 0x201c3c681d5104a) (w 0xa9e2438c6c83ab 0x250c1a5c5e90a95 0x2d6c59147578b56 0x6140be881102d6)) (q (w 0x15b44538251004a 0x5aa403c23f0f86 0x29c411d8b238306 0x1f0c2b6812b10e6) (w 0xa6c14a8291047e 0x8ec4ec85048477 0x1f0c2b682830762 0xa543c681d50996))) (q (q (w 0x6845e6423b8536 0x6140be881902d6 0x229c1288807004a 0x201e11f87c30ada) (w 0x67c20c801b17f1 0x98c22686b10506 0x8ec07180f701f6 0x75426587c30ada)) (q (w 0xa543c6823f02b2 0x3a43e7423b8536 0x5f43ee816b0d32 0x9444038025030a) (w 0x132c3e1856d114e 0xa6c14a823f03aa 0x201e0d08ae48d63 0xaf4410865b18ed)))) (q (q (q (w 0xa44358827b0476 0x5643c681d5013a 0x20440c28be88477 0x15b42b0855f1042) (w 0x4b445346b18f86 0x121c323827b13b3 0x15dc2be8c6d15ae 0x13f25adc1d50996)) (q (w 0xf4c0c18811145e 0x20846568bfb0aba 0x17dc35887dd16b6 0xc141d585550ab6) (w 0x17a4312881901d2 0x20940cb8199116a 0x26dc32a8c3904c2 0x20b446888350cae))) (q (q (w 0x15e43d2823f0476 0x75426587c30af6 0x1e9211dc7730f1a 0x8ec3c687330f82) (w 0x1ac62fb855a8477 0x199a517c0810159 0x17dc3204b5b81e2 0x2fee0d3867297f3)) (q (w 0x309e102820d0a95 0x19ea5c0c0cd1701 0x1c42614cbe3000a 0x52c0ea88a902a6) (w 0xc140328a8c98ef 0x185c22f810f0a7a 0x15dc06c87ed0836 0x31dc3ee814b0af6)))))) (q (q (q (q (q (w 0x326e11d87fb019a 0x17241168b811891 0x20642b482950536 0x326c2fb861918b6) (w 0x52c3c687730ada 0x8ec3fd80cd18ee 0x14f430b87ec9703 0x13f41a182d10852)) (q (w 0x1f745c083db00de 0x7542bd857718ee 0x31ea5c0c0cd0ee6 0x206432d8825052a) (w 0x15e42f0855d0bc6 0x75404e87c30aee 0x58c45445e18796 0xf641ef87dd0e22))) (q (q (w 0x14145fb85e11042 0x3340ea8b810a02 0x1c4659e87a48bc3 0x6140be85e11021) (w 0x229c388825102f6 0x1fec3d2878d047e 0x20422f0c7730476 0x23cc16c88210aba)) (q (w 0x156c2a98305067e 0x65c0d088190c32 0x1fec0ea857b0af2 0x1e4c0ea4b3d8476) (w 0x1f7447988208f27 0x204418283230aba 0x6cc30c855b0aa6 0x9440cb8819030a)))) (q (q (q (w 0x15e411f88d11872 0x8ec3fd81d50af6 0x1e343b985e10f4a 0x206430c89c48bc3) (w 0x15ec2bc81970342 0xa1c6488824938b 0xde41b7857d0972 0x9ec0ea84f30aee)) (q (w 0x9541b7c1851022 0x1e34212823f019a 0x31dc47f4b818bc2 0x2e060ea87a51702) (w 0x208462dc3d911f9 0xa4415e88250cb6 0x1e4c2f0827b013a 0x1e3411f892303aa))) (q (q (w 0x10a419d84fc813b 0x156c43983051382 0x2cf440c81b30c32 0x2744688c39032e) (w 0x15b42bc8b810fba 0x8ec3fd87c30af6 0x2763c681d50f4a 0x20442dd85631861)) (q (w 0x33406f8a71032a 0x1dcc3c6857b039e 0x61428e8860839f 0x27140e78b351022) (w 0x15b413988190f4a 0x1fec04e87ed0836 0x73e3c687730476 0x208424383d909f9))))) (q (q (q (q (w 0x30b432d86150c8e 0x31340ea85770afa 0x178413d81cf0fba 0x1dcc04e87ed0f1a) (w 0x1e9411f8710813b 0x1e3411d87fb013a 0x73e16c885e813b 0x364439836f04a5)) (q (w 0x10943c687a5047e 0xd1c198436f8ee6 0xdd4241843d021e 0x117430c81590bee) (w 0x106c268873308b6 0x1fec261836f0fda 0xdd60ea809d0476 0x47c2b6c05b0285))) (q (q (w 0x5641ba80dd188a 0x1fb422d84d10e66 0x7541bc81d906de 0x274261823b0ff6) (w 0x27463a81d483b3 0x7563098536813b 0x2721b7c5f708b9 0x8ec3fd81d901fa)) (q (w 0x76606d8666813b 0x175211dc17b10e5 0x13c0dd43758756 0x27421bcc3190092) (w 0x188c5f685f50b66 0x19943528693016e 0xb041bc86bd0d86 0x2e741ba4577809a)))) (q (q (q (w 0x13433786c306f2 0xdd620888310896 0x15e6051883101d2 0x29fa2bdc0f10cdd) (w 0x1ae41b382e708ce 0xb7c51d842a8afb 0x71434b85f48bc3 0xeac23841c58aea)) (q (w 0x1c4626b844b0d2f 0x194a34bc3a90d2d 0x320418c47338bd2 0x1dce33786c306ce) (w 0x26f45e685711815 0x7fc0d5478d8342 0x6e23c9c1b9037a 0x14ac46d47a5809e))) (q (q (w 0x191c30d86508f87 0x6ec0df81aa8fbb 0x6463c98bd10322 0xaf20dfc5d1103d) (w 0x1a240c847ed843a 0x1fee332866d0d1a 0x6846248bd10371 0x20463368bef0d12)) (q (w 0x20660dc8bd10375 0x2086010833715c1 0x21f2412c0170e05 0xb0c2388a350756) (w 0x1874657836690bf 0x2092430c4d309ae 0x217a412c00d0026 0x217e238882d041a))))))) (q (q (q (q (q (q (w 0xc624e0c65910e9 0x19bc35f80b7149a 0x18741d583670d92 0xd424e2c04d08e2) (w 0x15da4e8c56107fe 0x17541d585ab0af2 0xb8c208844b1062 0x100437f822905b2)) (q (w 0x19743c785190796 0x23bc3c8888b1382 0x2712200c5230f0a 0x20c40518401091e) (w 0x10b41c284870896 0x104421782d905c6 0x7143c68bee8aef 0x15cc2fa80b7000a))) (q (q (w 0x15dc2ba836306ca 0xe1405182e305b2 0x112c026842d085e 0x179a0e2c8310822) (w 0x20621b1c5970ac6 0x1a2423585f504b6 0x1b0428f45778d96 0xd8423583190bea)) (q (w 0x6844618ae086c3 0x302a235c821061a 0xf822bcc2db060e 0xeac60243e18452) (w 0x97412d8361186e 0x208457080290372 0xe1402680e908d6 0x19bc336857686c3)))) (q (q (q (w 0x208420882db0af2 0xe1402680e908d6 0x15de1138ae288d7 0x112c3bc846b06c1) (w 0x10bc05188310822 0x28d40e28411085a 0xc4c0ce887c838b 0x10b424c81c486c3)) (q (w 0x35c49b41c58822 0x1e3600e8a4e88d7 0x230e00e80250379 0x15d62ba85730be9) (w 0x24de1d183ab0ba1 0x225a10fc21f0d31 0xb4c40c857904ba 0x134336868905b2))) (q (q (w 0x271641884110896 0x28ee2b788db1045 0x29360be81e104ad 0x1a624f7c62513dd) (w 0xd9a527ca4d1416 0x195c32a83ab0c46 0x17c462b8820967b 0x5f412a8257037a)) (q (w 0x293c59e829f0d32 0x78c0de482193de 0x10bc1c28820949f 0x1343378667085a) (w 0x21bc41884110896 0x1044225804d0146 0x2fb446348219062 0x2e0618683130b56))))) (q (q (q (q (w 0x14fc2bc8295112d 0x21cc0c2817d15c2 0x112c026823f01d2 0x10b421783851062) (w 0xb643fd4c058822 0x12ac41247fb804e 0x23bc200895f1592 0x1e2c316852305be)) (q (w 0x1de456f871d0cba 0x100604e87851116 0x104422583371389 0x2dd40328810904b) (w 0x100441282e706ba 0x10a4013866f0d72 0x1044225804d0146 0x1de441880b10f16))) (q (q (w 0xdd2200c1c51116 0x2d0c3c786ff0452 0xc1c189877f1382 0x13407180a308d6) (w 0x3343c584110896 0x35c24388310162 0x2b7c38e84010856 0x7143c2888b0ef2)) (q (w 0x7a42c943758822 0x10060c286fb04ae 0x21cc35cc1831809 0x1e7c58587a69023) (w 0x5c413586989383 0x186c2fa892d0caa 0x2e043cf86130c86 0x6140be827b1382)))) (q (q (q (w 0x2084121825504a6 0x121c32e844b0146 0x1044216842f070a 0x250c0d549c5946a) (w 0x7fc34a89c10d1a 0x17b4120827b03c2 0x95412b81bd0372 0x27140c182e30042)) (q (w 0x20c4225804d146a 0x10442168487085e 0x21cc2ba86b89383 0x28c20889c1047e) (w 0x27062d986568d73 0x28e24e2c2d913a5 0x5f429f49d3852a 0x36435c4adf847e))) (q (q (w 0x20443ce46b986ea 0x2b7a5bac8050146 0x3645ba4adf830a 0x1b2a1bac3750d72) (w 0x150c3c6866f0ee6 0x1de412e82590bea 0x20b42388bcf0756 0x1e2c3c880b10c3a)) (q (w 0x112c02680a3038a 0x150e1ba88310822 0x1ea4247827f10bd 0xe14225824304a6) (w 0x1ae6208842d085e 0x1dce2b884711045 0x1a3c3c9849106c1 0x9040ff8a4d0d32)))))) (q (q (q (q (q (w 0x8412a81b9037a 0x20c4225804d0306 0x1044216842f070a 0x9540be86b88923) (w 0x28c24888210486 0x123c23944918ee6 0x2f3c09e83ab0d92 0x1ea430e882d08e2)) (q (w 0x36c069866710de 0x112c02680a30922 0x12463b988310822 0x1dcc24880d91021) (w 0xdd605183750a86 0x23fc06b814f10dd 0x112c02680b10146 0xf8a248c8310822))) (q (q (w 0xdfc5708b9d136a 0x13f40a988250746 0x23fc36186d50856 0x28d4051866f0932) (w 0x2c4208844b009a 0x306a2a1c4911062 0xec436282270dde 0x195459e83ab0c4a)) (q (w 0x9740d084950cae 0x6e421589cb1416 0x7401380251186 0x28c0e284910a86) (w 0x28d4208844b1062 0x9ac32a41c586ea 0x23840e244918c4a 0x147a0e2c3750822)))) (q (q (q (w 0x147c2fa43758d8a 0x89c11086988a87 0x87e112821e8d73 0x87c0ff80730371) (w 0x1ce05186670d32 0x1fea10fc27f18f9 0x18ea36ac30d066e 0x17423b9c6210502)) (q (w 0xe1457043e187c2 0x21ca3fdc42d085e 0x17d2408c0db0306 0x22c2138c25f04e2) (w 0x165c43c827b18d6 0xb4c18785789043 0x1e9602487a48af3 0x113c02580450371))) (q (q (w 0xe1c2eb47a58f4a 0x14f401b81f2904b 0x26e44128366806f 0x130c5b2879c83e7) (w 0xa0c12b48258996 0x121c412485f82fa 0x3640e28411085a 0x90c33748258f52)) (q (w 0x2b7c07480ba9417 0x15d4408827d0252 0x10b411f82531736 0x153a05dc8730822) (w 0x4a60d08c390c9e 0x9840d0864d1605 0x36405d4a4d84c6 0x2ee49e80a3104a))))) (q (q (q (q (w 0x20961878069067d 0x113c4bc83370321 0xcde26581c48323 0x24f63c286590f1d) (w 0x150e32585ab0a85 0x206417386b70d11 0x113c022804b0682 0x25e600083a9074a)) (q (w 0x1a440c804b089d 0x1b144638689061e 0x6424bcc00112f2 0x64605886890d22) (w 0x104443786d5089d 0x1b140c880270146 0x104401382d312f2 0x9c05188c70146))) (q (q (w 0x1b5630485348323 0x2094235c0d108d5 0x2c0e05d8778904b 0x1e125bac64d0be9) (w 0x121c2618b8196ca 0x14d25cec411085a 0x3a44e44c058aba 0x2dd61238b751393)) (q (w 0x6e418c825b089d 0x19bc01482db0042 0x104428f8b750bea 0x840dc425b89ae) (w 0x306e5e6866f0052 0x78411281550269 0xa40108023037a 0x189408a866f17e2)))) (q (q (q (w 0x68428f825b16ea 0x1af433f8c1b0332 0x1a9435383670d02 0x208c4bc84d70d8a) (w 0x11b41c284d9173a 0x28c208842d085e 0x9c2bc8bee8047 0x5560248818822b)) (q (w 0x5542274225833e 0x1a1433280f1033e 0x96e2d1819482ab 0x306c35d81a10631) (w 0xb9c34586b3044a 0xd7e1af83650afa 0x184c28fc5211809 0x1e1c3c4884f0f1e))) (q (q (w 0x76e04e81da8afb 0x227a046c09d0119 0x27442a467f813a 0x1aee04e88c08d03) (w 0x3242ac09d1341 0x274441400d813a 0x227e04e89ac9107 0x5a009c09d0025)) (q (w 0x2745194017813a 0x8de04e82369183 0x224a4d0c09d14dd 0x2745c64893813a) (w 0x28ce04e8bf2935b 0x15f204ec09d151d 0x1a1c35c4a6f85a2 0x2e6c1128379048a)))))))) (q (q (q (q (q (q (q (w 0x55408a85790d7a 0x1e2c06880270822 0x28c53784d709a6 0x28c41241158046) (w 0x10ac2438b8082ab 0x71405d84c30822 0x150c12286b8844b 0xe1c2bcc5d10bae)) (q (w 0x1e2c2be836706fe 0x3c433786670cda 0x9c08a844f0162 0x28c208822505a2) (w 0x18b405d8b030046 0x4560e284d709a6 0x1dfc2bc8b010f1d 0xd9c1bf82d3070e))) (q (q (w 0x1e143c5888b0cba 0x9c60d86670cda 0x8c26180a30822 0x71426b84d30176) (w 0x4540d08673179a 0x11aa112c62d1606 0x19cc112842b0f16 0x8c26b81150342)) (q (w 0x28c05d81c50822 0x9c208ac62d1606 0x132c08a4225848a 0x2c44374115838a) (w 0x11440c42718146 0x2f441bc844f0096 0xc3c1af43798f4a 0x10440788979089e)))) (q (q (q (w 0xd7e05180bb038a 0xd7c2bcc66f10c1 0x34426b80a3038a 0x28ec0138b03038a) (w 0x2dd21afc429022a 0xd9c364866f02e2 0x208c26984d712f2 0x28c05d841106be)) (q (w 0x9c5818115038a 0xe1c46d879086bf 0x10a408a80bb06be 0x11ac0aa837886bf) (w 0x1b2434586bf01ae 0x119c05180bb06ce 0x128c0e284110856 0x135c208835f0856))) (q (q (w 0x18844fd4155838a 0x554252882286f3 0x454208835f0856 0x1874657819082ab) (w 0x10ac26c84d309ae 0x2ec0e28411094a 0x19cc3c685788323 0x7140c881a1179a)) (q (w 0x2ec3c581550146 0x45608a80bb0f22 0x1ae42ea41559276 0xd7e00687028323) (w 0x132c0aa80231605 0x8e05d81c5022a 0x218446d824913ad 0x10442158a030c3a))))) (q (q (q (q (w 0x8c05180bb038a 0x21aa08ac84701a2 0x4520aac209040a 0x129451d4115894a) (w 0x27e208ac62d022a 0x134c61b4249894a 0x1a640cc81b688d7 0x163c1bc807380e6)) (q (w 0x128e05186670a4a 0x1ce051866700e5 0x1cc2f482890c75 0x1e9425187730a5e) (w 0x10ac06880d70f86 0x1044252893f11d6 0x1ce1248023022a 0x113c0d083a908d5))) (q (q (w 0x104400180e9179a 0xa6c5f841158146 0x1e9412282650302 0x199c0788b9b033e) (w 0x45426984d70d92 0x23ac21582e305be 0x28c0e284111606 0x2d943c840238046)) (q (w 0x1cc26180bb0f0a 0x71419b8023090e 0x3400b86f28047 0x45600b86de80e7) (w 0x3400b80130de9 0x2ec3c58022838b 0x2ee11f8b9a8047 0x92600b801306bd)))) (q (q (q (w 0xb8e00680170d8d 0x3ec04b82770291 0x9de2f68250812f 0x45219bc3b10d95) (w 0x6a208ac00d0026 0x9dc31b435f8a8e 0x3c4187844e84ef 0x128e2c0853288d7)) (q (w 0x11ca1afc35f0be9 0x4c17145258c3e 0x1ce009807285c7 0x6a22bcc5af0ba9) (w 0x18ee5e689c9040a 0xd7a251c4290945 0x984131864d0536 0x19ce148814886bf))) (q (q (w 0xcfa345c0230eb9 0x1dce16d842f003a 0x6a23e1c2db183d 0x16cc32948258d26) (w 0x218628e85e0908f 0x24ee27084e70491 0x174a4bcc1e704a1 0x8c3af49d78b66)) (q (w 0x1b2c60a8c1893f7 0xa5434a89830bea 0x1a3434982050c9a 0xc341af826304c2) (w 0x28c11f84110892 0xe0419e469389ae 0x19bc3e1836714df 0x1a4c227877301d2)))))) (q (q (q (q (q (w 0x28c20880bb0046 0x135c269868b13f6 0x17d42a383188d27 0x984348864d0d82) (w 0x135c224835f04c6 0xe140148c0a86bf 0x3a406c842f04aa 0x135c349835f089e)) (q (w 0x2ec11f802309a6 0x27ec34580a30822 0x1a6414d8b3c86bf 0xa40f2866f0cce) (w 0xe1426082550922 0x20c407487c50852 0x2ec11f835f11b2 0x1a2c3e080a30822))) (q (q (w 0x1a2c20888df13f6 0x104611b82bc86bf 0x8e1af80230ee1 0x155a1afc14f0e39) (w 0x17042f144298a36 0x151e4128a888983 0x2b3a345c3830679 0x16ac28a46938cb2)) (q (w 0x1f1647b890e8ee7 0xe3c28c84f10a1d 0x1ef431f836906da 0x209650489d689e3) (w 0x20c62d781a50a95 0x1c0a46cc5871881 0x17a45f448df81ee 0x15b602f856c91ef)))) (q (q (q (w 0x1652487c2090ca5 0xbb429c49fb8412 0x11d425c4a898b32 0x12ac2598248951f) (w 0x2cf61878c0a9607 0x2dd62fb86030a75 0x21f25c0c5b110f9 0x16425c6c4a1091e)) (q (w 0xfe428c4b9d990a 0x2fbe0c4887c97a3 0xc5618a83131815 0x10ba5f9c6231285) (w 0x1fee12a87fb0052 0x76a602c0910159 0xf5c5714c15811e 0xbb436a863e9833))) (q (q (w 0x2b7a36ac6130b42 0x4a42254adf8306 0x19142bf88e28253 0x30b61ed8988983f) (w 0xc52618c1850a5d 0x220a18ac8b517da 0x8bc11a862913aa 0x293211ac2bd113e)) (q (w 0x62465349d58762 0x12ac1714c418352 0x1f0e16087c2988b 0x1bea626c4750491) (w 0x1c6a448c2571122 0x7c40ca4c6b82c2 0x31de06c8c7298eb 0x19542d985b111ed))))) (q (q (q (q (w 0x14ea47bc9ef0cae 0x96e309853504b6 0x179a02ec05d0aad 0x8dc176809d07d2) (w 0x182429b85350c4e 0x165c30989750e82 0xffc1b1409d8ac6 0x31ee340841086c7)) (q (w 0x5c00680130db5 0x2ca62738b2898fb 0x32462ef85bf10a9 0x23323a0c741046d) (w 0x167c0ed48cd85da 0x8ce119894083b7 0x31124a0c5bd1635 0x9046434b1b92be))) (q (q (w 0x2662622c5f10486 0x157457349998342 0x18fc3048b8895cf 0x326e56f8250990f) (w 0x1ef2138c04d04e1 0x23ca653c63f071e 0x2fb443e4cad80d2 0x16b62d68c66995f)) (q (w 0x14ea633c17d04a1 0x1fc17a810f0076 0x32e603481ba996f 0x28f24edc03913b5) (w 0x158c5444a3d8c32 0xd8e32c83629513 0x22f24a0c5611281 0xb0457048bd858a)))) (q (q (q (w 0x21be051886e95c3 0x2c322bec62d0af9 0xb044634b0d89a2 0x30de1618c36918f) (w 0x236204bc00f012d 0x15bc63748d98ade 0x16b62b885ac98df 0x18ea0d2c1a50401)) (q (w 0xb0c1b040038006 0x7ce16081f28403 0x25a160ca1517d1 0x26fc0f9409786e6) (w 0xb0e0ad8ac883e7 0xd861ea806d1815 0x190c322862903b5 0xfa42e085e483b7))) (q (q (w 0x18ee1488c388bcb 0x26fe31384ab09e1 0xcfa5f4c1e90ba5 0x21f21b0c33d06c2) (w 0x16a44aa4cbb8c46 0x32fe3e18360997b 0x1de2660c29d1871 0x3643bf4cc381b2)) (q (w 0x26604c81ae998b 0xbf61a2838b05f9 0x331e25584e10a25 0x2e225bfc3e716fd) (w 0x7c62908ae703e2 0x237a664c6c10631 0x61444848df81f6 0x6ae02381aa9123))))))) (q (q (q (q (q (q (w 0x1ef243bc5cb10ed 0x189c31f4ccb8c4e 0x96c01d8acc999b 0x14842af82f10b76) (w 0x33461f78510999f 0x334e25684b505c5 0x335615e822f1105 0x141266bc2310579)) (q (w 0x172c3ee4cd99486 0x60c3c947dd8afe 0x3376048814899b7 0x12cc5984cdf89ce) (w 0x157c2dd4ce18956 0xedc0564ce38a42 0x14f2672c0910292 0x339e30a85a105ee))) (q (q (w 0x33a625684b500e5 0x134c20b862308e5 0x9f4141869c99d7 0x33be1c582fe99db) (w 0x2b5a678c24104a5 0x33ce2658c6d0262 0x3c4131804f08a1 0x33d61ea85d4809f)) (q (w 0xb223dcc1850f71 0xbdc1bd8013002e 0xb5459e4cf785f6 0x299a59ec3430682) (w 0x114443287cf0756 0x33e635982e894cf 0x2194226820d1069 0x5f40b54a6794ce)))) (q (q (q (w 0x33ee051823f030a 0x33f625684b50491 0x33fe01c8033014d 0x340626984170899) (w 0x105c53382710895 0x3262138c0a309a6 0xf542eb85d50b16 0x1f3a35cc6c90d72)) (q (w 0x2e2076c66701da 0x273451440b98832 0x22ba514cbf70a0a 0x6644684c998256) (w 0x32645144d038536 0x132c53380f10cce 0x299e06780d5047e 0x2d9264cc49d10f9))) (q (q (w 0x1bda682c44d0986 0x29a683c0dd01be 0x24b467d40a78112 0x190c0c180b90c36) (w 0x9ec13e86c70986 0x21cc453865d16ca 0x24b637986e10d9e 0x102c684c08b0149)) (q (w 0x333c42a82b113b6 0x26fc3218bf51626 0x1cf40098627083a 0x4432e851916ce) (w 0x110c086810b125a 0x37406684b10c2a 0x2d9c67b410b81be 0x2b34258865d0882))))) (q (q (q (q (w 0x59c496cb3b083a 0x1d4031410b8216 0x102c228808b035a 0x190c39c80ef10aa) (w 0x189c20e89bf0e3a 0x1cf426182491276 0x19745b2851916ce 0x37406f87031116)) (q (w 0x1cfc25886150886 0x24b2031c10b0ef2 0x18c5ea871d02b6 0x4a031c10b0ef2) (w 0x3412045c38b0772 0x2cec20784b101c6 0x2e12031c063020e 0x42e269864f19ea))) (q (q (w 0x2e452682050761 0x10640748bcd1392 0x79411f8a7115be 0x1dac496c873114e) (w 0x341c453804304fa 0x2b3640280a3019a 0x24b44f4c0f113d1 0x19b42a1492d847e)) (q (w 0x9844e4819f088e 0xa541368a6b0922 0x21cc5388183125a 0x33ac35c4ccf847e) (w 0x33c09281330cce 0x333c092c27d01aa 0x150a67ac8050146 0x29ac1308655088e)))) (q (q (q (w 0x2b7c33682950c4a 0x42a2a1c23f13d2 0x272405c810b8362 0x5f4682c543179a) (w 0x22bc4538251004a 0x1dac4f481249a0f 0x342e11f88050146 0x342a085c17d0215)) (q (w 0x1c2c04087d50766 0x333c12781bd0452 0x1943b588050146 0x342e3e0885b021e) (w 0x2e43ea84d70215 0x150c6718bcd1392 0x22bc0bd80251002 0x1dac68588a704a2))) (q (q (w 0x2b3411f88050146 0x494496410b9012 0x28c1d9876b13d2 0x8fc1308295100a) (w 0x2ec664844e824b 0x30242078ced0742 0xbcc25684b5087a 0x185409287d51842)) (q (w 0x8fc130829b100a 0x106452680b88177 0x22bc0be8cfb0762 0x6c05d82510ed6) (w 0x98437b829b052a 0x150408580e301ee 0x1f04395823f100a 0x33d205dc809159a)))))) (q (q (q (q (q (w 0xecc68383b30086 0x42e11f88050146 0x1dac0858aa30fa9 0x216c56680bb01f6) (w 0x20243ce87c10e56 0x2242031c0630f0a 0x9ec3b140bb819a 0xb341648b128217)) (q (w 0x4c006801706f6 0x14645b380a907f2 0x49632c84b110ea 0x2a8e0318a4d82ce) (w 0x18fc400857f0f71 0x33443f4acd959e 0x1854448876310ff 0x305c3d28c0a9993))) (q (q (w 0x90c01382d504e2 0x22bc3b182570be6 0x95a138c0a3030a 0x24c60c287631262) (w 0x31ea53bc3b114ed 0x190c32286290b3e 0x33c06a866c98f7 0x9f4676892d19eb)) (q (w 0x340c11f89e9100a 0x20042cb8ae69a0f 0x341c12888af02f6 0x28c3ce823f0ed6) (w 0x18c5518d078c2a 0x1e1444581249547 0x2c4a031c0631546 0x33d46764aa385fe)))) (q (q (q (w 0x340c685c9e919eb 0x1e6411f8767199e 0x1fbc3c087eb0146 0xa544ea4d0d8046) (w 0x106407489c90172 0x944012817d0a86 0x8fc68188a7115e 0x28c3f78d0d0f32)) (q (w 0x8c3c087670fd6 0x34363f58cf493ab 0x1f9c687c61315cd 0x29c4688c17b10a2) (w 0x344e2e4862d10e6 0x34344578d1104a1 0x8fc68189e91a26 0x1d9c4ea85c90f32))) (q (q (w 0x18c3c080a30c5a 0x8fc45749d58046 0x344606a8b7c9a1b 0x344e12b82431425) (w 0x1854256841d086d 0x345e06e86e09a2b 0x47a68cc3b70bc5 0x2540a481410902)) (q (w 0x25a421d80dd0592 0xf142764d1b886e 0x7c21e2c1450282 0x2cf20f8c5970aba) (w 0x13fc16e8307091a 0x1bc1ed8c2d0682 0x13fe064814089db 0x65c13180e31a36))))) (q (q (q (q (w 0x25c6124b3d8436 0x180430483b7076a 0xa942cf86410bc6 0x16f40ac82bd0d02) (w 0x94c20789f4984b 0x238a4fac841089a 0x17bc4b8487f90fe 0xf7c3864971881e)) (q (w 0x8b40358666985b 0x340c0f182950d32 0x23440dc8bcd13d2 0x8fc0d08c4b18d2) (w 0x1902035c1850146 0x31a44014c4b84f6 0x34763c2876b1002 0x1854664860b1599))) (q (q (w 0x347e16888e2959b 0x1914305857f087e 0x334566827b0c86 0x1e72566c6151122) (w 0x1e72690c251047e 0x2004402880300d6 0x21ca035c7850ed6 0x342e11f8d031a16)) (q (w 0x348e40287b71a42 0xcf2692c60b086d 0x302416885c115d6 0x34840bd8ce70a7a) (w 0x189c2b187d5061a 0x165c5678c870c12 0xac4146827b0f0a 0x7c4401874f10aa)))) (q (q (q (w 0x1bc1a04aeb8c2a 0x1f54385830d1a4f 0x178c1e583e907e2 0x12b425a8c090b82) (w 0xac442a880315d6 0x1d3c2cb861503e2 0x18ec40145c18ed6 0x5ec42d8ae7057a)) (q (w 0x1d043ce8d230f82 0x1dac3a786150b82 0x20822e0c7850b2e 0x208630a843f019a) (w 0x2bae29e8c79087d 0xa2c42a82370981 0x76e42a81da8983 0x31e625684b51811))) (q (q (w 0x12c430a89691545 0x34a65ea875e9547 0xdec00982c9086d 0x182c06f80dd0e7a) (w 0x13c42208519137e 0x13c6258861502ce 0x26fe1bb80751a11 0x215420580dd113e)) (q (w 0x25a421d89db0516 0x34543218bf50e72 0x1d6454f8627083a 0x59c28c873d0c2a) (w 0x59c5b349db8962 0x522684c4b117eb 0xf9c2874c5198a2 0x12c45fa84f09a57)))))))))) (q (q (q (q (w 0x1cf43058aa29a5b 0x2a8e2588615194e 0x2832653c37b0599 0x22bc50f82d518ae) (w 0xb5628e818511a6 0x34be1f684e70a2d 0x68418689530251 0x254e14a869c8253)) (q (w 0x20dc414825d1069 0x110c3b2891915ca 0x2b9645f876b106f 0x1c92698cbd50e35) (w 0x29c450a87c114ce 0x34c60518d31030a 0x1dbc40b8a6714e1 0x299e2e480a30fb2))) (q (q (w 0x13f41e983cd06cd 0x28a4090812d19d6 0x944012866f0cce 0x13c05c80a3114e) (w 0x8e437e4d33847e 0x334c2808c2502a6 0x34cc13d8c7b090e 0x5643b8873b0c2a)) (q (w 0x34d622187651232 0x285469bc0a31a15 0x299c69a8185115e 0x299e11f85c91a62) (w 0x2b9453389d51005 0x105c2da82d494cf 0x233e41488cf0be6 0x172431684cb0f2e)))) (q (q (q (w 0x3b2572c75f165a 0x121c44880cf01aa 0x1c7c0a785011452 0x84c5c184430426) (w 0x1e5c0c28a150886 0x29946124a298ebe 0x12d427e807307b6 0x9ec63d8487095a)) (q (w 0x18543d0815904e2 0x61450a81390b92 0x2b943cb84cb0ebe 0xb52514c7431452) (w 0xb7426983671416 0x234c36888cf070e 0x27541d088031a3a 0x1dac3ea8acd18f2))) (q (w 0x299c51487b7100a 0x2c8a16ac5c90c5a 0x34cc68584910506 0x203c11f8d030172) (w 0x1db43cf84cb0f76 0xb5616a88010fae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(17,712789),(22,7674638256168252850309),(26,66800826099900788803485832),(27,9003074083391570215053),(30,7342691439533838475398),(31,604186074354943536047022768328),(39,423386197420032007),(40,67103094448298091678449812),(42,9076843046387410083975),(46,74357498236005667501695111),(49,1139537713612718167),(53,8486529217774253506647),(57,119860593524790),(59,8892375589155761168519),(62,923348437818286213),(69,1076480171736342663),(70,539804728798110070748749037703),(75,999912927468445831),(76,932336942758092934),(78,77380587593330981982404770),(81,67),(83,62870046294216368882516103),(84,9445872508950864896200),(92,51682885427219),(93,77380587498711402630520873),(99,1466523),(100,14161494171),(118,982952804159415149939734495236),(133,851235859474063401),(138,1135026966690889852),(146,1139543211977121952),(148,3800421132487614701609),(170,8388993063),(180,9445746397716005126289),(181,1182075622925584638699248678375628351238979588),(182,9002979499001624297605),(183,9445872500153832145056),(184,218259904036963),(198,10773132750418941878276),(199,10773348923201055662084),(200,119687825601463185150787625),(202,11544076420),(210,56628540219439),(212,10847144907794660253702),(213,10847144912193109417993),(215,11678310534),(223,1080924390957080656),(226,1035947774888738918),(227,1806001728584532012),(231,454910297179234340),(234,9335115478367811158180),(236,119989023840511190087385094),(237,77380587606848379209236642),(246,563012083211083824),(247,1153051809486839968),(248,9335151512112766689469),(249,123314603001751481291939888),(256,17614360255194815450199064448174727207),(259,30239925592079),(261,990909029768831124),(264,1153024870445277344),(265,117658348167263),(268,549707643026093256057979797638),(271,68723436593188),(274,441397847418920998),(278,33853833920188962826453008),(281,72845455265533977341075592),(282,42540427918934314938552621390523269265),(283,132503634845858),(285,90713400713236),(292,119860593524788),(293,12483715218),(301,9335097462319832662148),(310,33539064520742),(312,152464114720580451524143901129744285245470),(313,1040449725517078678),(315,563000534983155748),(316,131957435981998),(327,16912982191),(339,995357646566121545),(347,81917643251765),(349,141297311711368),(351,80273342496835),(352,2292162378722577750530310229311524),(353,1153045213558153375),(355,216060880781411),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(362,5192923329040899386952042559496245),(368,414377900129812485),(369,119860593524776),(370,11953868506667541897220),(371,11953940561512800755716),(372,11953940565911115702276),(382,954878033323925636),(383,1026932878649892996),(384,1026937276696404100),(385,1026937276964839556),(394,18279035132505548083509082654974820356),(395,12027664488512367419398),(396,12027736546106405347334),(397,12027736550504854511622),(405,122060220784775),(407,963883583378350214),(408,1035941177416278150),(409,1035945575865442438),(411,32040297805993102333558828),(421,67627347927078),(431,86867928580129),(432,153825243944818340661019213899207897399302),(433,9335137994716411928752),(435,15053020595190753755202),(437,923326993851793540),(439,1103503968926580886),(440,932334193106534532),(442,262474119626695511910847709250),(443,986377388634980484),(444,563003834994483255),(445,119860593524899),(470,4058707082415199346758),(472,1842030525603495980),(473,62128246087753),(479,13429788191944442740780),(482,554663031953081595893319418006),(496,55829868007631132482757242746137092137),(498,2271892347914856037619194541916176),(512,901257829432690471489281269780),(520,77380144641767090962055328),(532,9076843046385531273315),(540,120960574849172),(544,77380587588826834210037908),(557,122060220711062),(560,1013428127551529110),(565,391858252457369607),(566,52232909922324),(568,8389509214),(577,999917325514866823),(584,6308732987),(593,37783101282032515427893269),(605,138553499295956),(607,633901470742785174533928747168),(608,633901773564598933446817456290),(630,144296507045551183649794025242833857953809),(632,633901773527669425848698183886),(639,63777847585177200888037518),(650,67627347927110),(655,9003096605238333579460),(658,4612109407376003186714),(668,1062977070777794724),(671,144296340263207871467024375518977994047492),(673,153825244147664717502069400768077677871108),(675,144296673199048180279921125094338419023878),(682,1071984270166769830),(684,55531042119757),(694,8191250673024489439367),(698,7181320242),(699,153825244025977693868251871259364050739241),(700,508963388110798895),(701,123615875086332472095555588),(702,9334935268403494813748),(712,13429734148748914294828),(713,13429788193594314162220),(714,13503521126143398363182),(722,1080994217999302828),(723,1135039063399170220),(726,279808000370424893023302664236),(733,8560320698775009566884),(736,633901773564567417045920776279),(737,131957436235982),(738,131957436039342),(739,131407076245678),(752,454917444139106381),(754,77380144830928721678827695),(789,138555311210682),(796,68726725247036),(797,860244157368016937),(802,1153060608667254972),(804,463909248217432086),(816,1751936540138848260),(817,53332018872340),(818,1769950938648330244),(819,1787965337157812228),(820,68727664771125),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,59380406575172),(825,8191075032088662097983),(828,3252503),(830,3350807),(831,9445746390018014355616),(832,105014904504479),(834,3219749),(835,3252517),(837,490934695480574020),(839,3252519),(841,9335178533710396661980),(842,1769972931565568044),(843,8389255239),(844,1783483730447679532),(845,14352044320389790793794),(846,1819512527466643500),(847,1108020212937572502),(848,486444287844851717),(850,14499618272979467206722),(851,14794766178158820032578),(855,11769500150070453567554),(856,9039976579837755703462),(858,3252549),(859,3318085),(860,8032114009534794968867087099314217),(861,623995533130310267332200071364),(863,3252551),(864,3318087),(866,14942340130748496445506),(867,80273342496808),(868,14610298737421724516418),(869,224307217989731),(870,125359158239381),(871,80273342496875),(874,77380587552798586611278025),(875,12950091770787864870978),(876,1026900988382969956),(877,900800198816596040),(878,954843394345042004),(879,1134987379439861884),(880,1080944183911415920),(886,963850593599782998),(889,80273342496822),(890,1035908187637710950),(891,1008886589873487968),(893,486444288650321940),(897,80273342496820),(904,68725315878991),(907,1153054010859307153),(912,1108007568822427798),(913,711649014467035166),(921,7382786110),(924,1031445275242807497),(926,1153060607123661005),(928,77380587593330981109899426),(931,69218862368708617372147772),(939,62129319952422),(945,454900949786730537),(953,67627549253702),(958,1085494518890438791),(966,22542538678277),(969,88859811120683203371794438),(970,76472860084835697019748486),(978,391858250309730311),(981,9003056068993060733060),(982,2150098844208105591415719610859524),(984,2150098844208105591415721020260358),(986,8892362091552025682056),(988,486444289120182313),(990,633901773896676373164203933900),(991,1044961021792911492),(992,47832447229983),(993,262470492295739760873408970758),(994,4612194984565687418948),(995,117107988676648),(997,1035937871297044532),(999,119989355976491107170304004),(1006,626471412470813042770484904017),(1014,1153025970829262897),(1021,16617074155171688346047988177509171206),(1027,3800452665382795665449),(1032,382836208453361669),(1036,88255274414892394825711620),(1040,5192923329040936262425792141099061),(1042,67077793480751),(1044,463922444504809545),(1045,463924093772251215),(1046,8389378110),(1047,68725785419807),(1048,508963389318815791),(1049,563009333223923780),(1050,6308913214),(1051,7379161553577592676392),(1052,68725986746399),(1053,60477300727830),(1054,51681207705622),(1055,1013432525395492894),(1056,51682885394454),(1057,34088551882774),(1058,131956831281204),(1059,67077793103919),(1060,8389361724),(1061,83021986971678),(1062,9002970490153102114949),(1063,1067421288924741684),(1064,8744711522236567945300),(1065,9445872512251077689564),(1066,139100905914530),(1067,60480052568134),(1068,67626274054214),(1069,10805313566),(1070,999917328266281095),(1071,29140078370836),(1072,463926292661289037),(1073,1108009217821393055),(1074,60479448473622),(1075,1139531666433941652),(1076,9003024534998502449353),(1077,8389509182),(1078,999917328266420359),(1079,1992383480595044417540),(1080,25994340227052891329839108),(1081,30240126828564),(1082,9445818456959310438560),(1083,508966687585476659),(1084,9445872508951536042172),(1085,139104663273524),(1086,262470492037476332793191841836),(1087,4949452701291341164198335143550997),(1088,109407715909714),(1089,633901773675207329297907171490),(1090,62129319952446),(1091,1044947826982305928),(1092,9076766473647195152519),(1093,10805313588),(1094,116559037857876),(1095,117658549485654),(1096,77380587498685011130130452),(1097,1031448024156020871),(1098,1013428126947205270),(1099,6308978750),(1100,6308741171),(1101,9335052421375286984858),(1102,1153045213624926301),(1103,102266460979345),(1104,51682885484566),(1105,118207634505758),(1106,1040445326731427912),(1107,32989040254996),(1108,905311496099233937),(1109,8389492796),(1110,1099004217455689861),(1111,454896551270432809),(1112,77380587570812985120686244),(1113,68723033915428),(1114,53332153090118),(1115,45633759518740),(1116,2271904730338006202848682145497134),(1117,108307264643142),(1118,32039670540121858879045636),(1119,463926290647785513),(1120,626470506219228777598032273553),(1121,26391030702085),(1122,32989040255012),(1123,262473514794756239832910438404),(1124,4612194984565687156772),(1125,53332018855953),(1126,76473561146694288360972489),(1127,20605305819587981955209836703951265833),(1128,34088551882790),(1129,463926291520200745),(1130,486444291267928132),(1131,454892702644117542),(1132,309519165997544756919495245870),(1133,8389492828),(1134,76473634987712128990462130),(1135,87421308928052),(1136,53332018872373),(1137,486444289657053225),(1138,1153025970023956541),(1139,1080989263283986486),(1140,508960090515308561),(1141,454914145604223049),(1142,414377898519330836),(1143,1026930671908069428),(1144,563017029805252677),(1145,508960089106333704),(1146,125908377215123),(1147,2292174759029812597039816574795807),(1148,563003285440069692),(1149,454910296977907782),(1150,53332622876752),(1151,53332622876704),(1152,436895898602676292),(1153,11678310551),(1154,30240126844950),(1155,1098995421160382485),(1156,391851654179504150),(1157,1080950779504222263),(1158,47833453846550),(1159,67074370428967),(1160,68725651243059),(1161,563000534983155732),(1162,9003078578194030895300),(1163,1031445275242299525),(1164,117654254510120),(1165,62871669684270893737582734),(1166,508946892819054609),(1167,83016819294246),(1168,46733271146546),(1169,68725181423666),(1170,53332622934047),(1171,1108007568553975958),(1172,563017031214342189),(1173,711637467111284788),(1174,262469584900308693211339366420),(1175,8302025743298779676831),(1176,8117526714682196795433),(1177,1098996520874180756),(1178,8389304373),(1179,62129655373895),(1180,563009333827960868),(1181,1013432525396369460),(1182,1157564199972110388),(1183,68725181661204),(1184,9076883578784056991945),(1185,67077793439838),(1186,69521647356559219467255944),(1187,9076811512392852299974),(1188,1108009218089869510),(1189,508960089106317320),(1190,9003042553245503996109),(1191,33551491928950896100589612),(1192,8389304380),(1193,14905446627756126617644),(1194,495452588557656105),(1195,508963387439767593),(1196,68725315657759),(1197,16106971203),(1198,62129655570480),(1199,9445872500153832251552),(1200,1153045213624926303),(1201,9445746393866908729503),(1202,9445818456958974943392),(1203,563017031214735420),(1204,1098999269653364869),(1205,117111142907997),(1206,508946894630821896),(1207,68726725238869),(1208,73752592523232903128834084),(1209,34564065997196172432881237820873687172),(1210,9445872513900143747260),(1211,1080990368634101844),(1212,490925348289396781),(1213,77380144830940816776732848),(1214,609139043659283615058012717222),(1215,108307264643080),(1216,8781690634858913120422),(1217,15053034108739421585474),(1218,1013430327111630998),(1219,8892371100950437871782),(1220,360328106927792145),(1221,495452589698654246),(1222,67102393539577835217404049),(1223,72845455197979432235106439),(1224,508966138433806377),(1225,8560329696077853819015),(1226,508966136420106257),(1227,56631627399206),(1228,3800484190580187258921),(1229,8855391997672062066729),(1230,2150190453584585897409895756611588),(1231,9445872500154369015956),(1232,65894390187793823386845316),(1233,68725181661237),(1234,9076870068535266418886),(1235,9076838540037124833391),(1236,9002970490149545255045),(1237,9261364533069014925476),(1238,1013429776953188487),(1239,9298185943824139460677),(1240,68725315715103),(1241,954849988058800183),(1242,508963389520142377),(1243,6510305342),(1244,123314603042287727034376258),(1245,1130538760830238870),(1246,495452590638030889),(1247,4442283510990026350577335271522436),(1248,62128715710511),(1249,102266460094480),(1250,633901768398830479986183807017),(1251,307042076661112988414421516332),(1252,47832917008403),(1253,53332421550148),(1254,6510305312),(1255,53332421550112),(1256,8892371098750475092164),(1257,6308716599),(1258,139103723847767),(1259,62129655119919),(1260,418867754385711137),(1261,633901773527673929448258388080),(1262,463924642386993193),(1263,60479649538079),(1264,7674777890300112208007),(1265,7933032307332180639879),(1266,1139527817807634633),(1267,62129320009798),(1268,391843407506776071),(1269,11732683208271681929246),(1270,508960089911697440),(1271,6308716575),(1272,7584178256),(1273,563012082741321796),(1274,604181237950080740353406050326),(1275,1153024870512328767),(1276,8389484636),(1277,13503521126143398363175),(1278,968387732626989206),(1279,247723820579020822),(1280,68725651243067),(1281,8389361723),(1282,68727060791341),(1283,68727060865116),(1284,8187682863),(1286,307042983687519092713074475052),(1287,2271892346101135253289826121170960),(1288,1040453574143418569),(1289,25390246441303524251942918),(1290,7181475876),(1291,110621214004751793209720878),(1292,247725470584791078),(1293,68726255427661),(1294,56631425687559),(1295,59380540940324),(1296,463924644064911433),(1297,463924644199129120),(1298,454917440850272261),(1299,59380540940356),(1301,12396716470724299653136),(1302,141295566585910),(1303,7674750854956036792462),(1304,1031445275377049801),(1305,1013429776952729733),(1306,876638),(1307,7382786142),(1308,6308741179),(1309,16912310364),(1310,1071983720276877513),(1311,9445872513900345000045),(1312,67076518191183),(1313,436896998047211552),(1314,563017030878765101),(1315,563009333827764284),(1316,436892599463755784),(1317,108312969494662),(1318,139104395993301),(1319,490917101146767368),(1320,1026940575633997924),(1321,1040449725718405270),(1322,14966300734),(1323,12818792542),(1324,122060220710935),(1325,118210788769887),(1326,118210788319255),(1327,68725181653069),(1328,118207567093831),(1329,118203875909655),(1330,97314295693328),(1332,7181475908),(1333,7382483003),(1334,124801348304932),(1335,418877101442646084),(1336,454893802491289620),(1337,2271899778577775274351287710793772),(1338,2271899778577775274351287710793789),(1339,277332120402588641210264829996),(1340,2150187984959095415146879673450502),(1341,981902380337037398),(1342,7859249836836194402440),(1343,50583642480708),(1344,9445588753034396295313),(1345,9445818437715709124753),(1346,463926292258414633),(1347,138553499295951),(1348,1085493418036633764),(1349,77380587633871627650302125),(1350,108306794856456),(1351,1008928926910283980),(1352,14942340134597927993410),(1353,14610298741271156064322),(1354,609139345669368572183893950536),(1355,8855446076609772716231),(1356,14462706768234515324934),(1357,4501446951832817950743),(1358,9076838533990616055943),(1359,1080983771162443888),(1360,1040453574143320214),(1361,633901773527669425848631042248),(1362,70126110207819738898301060),(1363,42041825443638678169279933591151755396),(1364,9076843046387410583686),(1365,8560293666731079549064),(1366,1044949476249747589),(1367,70126110207823587592184006),(1368,7674750867053080666247),(1369,8523395679379461947524),(1370,62870636662092569238446220),(1371,15089670863666976956420),(1372,1067478469435760772),(1373,12027664488512367419431),(1374,463904850171019311),(1375,463901001544548359),(1376,56631426162767),(1377,88255311515560969450618884),(1378,515044718975902386180341244036),(1379,9445746397715132653728),(1380,9445746389468392456351),(1381,76473782561672966145056988),(1383,9445872513900143747292),(1384,74357461319984126634999870),(1385,86867928932392),(1386,8389402677),(1387,508960090515644448),(1388,7785431311700773118084),(1389,609136020496080754009288392838),(1390,138544773840936),(1391,2150098843603716500108249126813702),(1392,30225949719762040749342724),(1393,18777495608639855208526839753340338220),(1395,9003096605238333579428),(1396,1108003720128938134),(1397,4949492320208892375100748774015148),(1398,67077793366095),(1399,307042983687519092713074475045),(1400,20605305834443262574221866140749561922),(1401,10810269458237556883522),(1402,1098999269787607236),(1403,454917444139032612),(1404,9003042553245503996105),(1405,9445872506202488479932),(1406,77380144848956865694474416),(1407,454914145604149268),(1408,9445818456959444656288),(1409,1139534415615606836),(1410,936859236700815493),(1411,549493036112338997),(1412,8781695141207319584934),(1413,9335137994716412084412),(1414,62128916783121),(1415,5704802357),(1416,1008928926910234782),(1417,1139534415078768836),(1418,8389402684),(1419,9445818456959444811977),(1420,67103500524395383366008980),(1421,633901772974235567993786728488),(1422,6510272579),(1423,1013431976714305617),(1424,75321446023236),(1426,114903864623172),(1427,1008928925903593630),(1428,77379554422519023688474774),(1429,1040449725517054102),(1431,423386197419933718),(1432,981901280825409620),(1433,140752589668560),(1434,1031441426750709908),(1435,9445872513900345131181),(1436,81922005311538),(1437,1139534415078768788),(1438,182604218838702260934181267619087767638357259160313906),(1439,9445746397715132317841),(1440,1108003719927685270),(1441,905310946343420049),(1442,1098995421161300116),(1443,68727060881502),(1444,1013427027905642644),(1445,1108007568553951367),(1446,454916894383292489),(1447,122060220711047),(1448,999917328669073543),(1449,609139043437913678975786860679),(1450,68725181440053),(1451,1108003719927357575),(1452,1153045214429700177),(1453,119989097627488584571437060),(1454,1139528917520589001),(1455,30239925461014),(1456,121510061416542),(1457,8560329692229227577479),(1458,139103322226908),(1459,1153045214430617760),(1460,138003609215111),(1461,1013428127148531847),(1462,68723168157716),(1463,7822140145666400256132),(1464,7932991746893087694879),(1465,8302034753246612496544),(1466,1112516666678870180),(1467,68727060881470),(1468,1031445275242733716),(1469,589329584920792349826102902918),(1470,454892702778163205),(1471,8302025738900263403679),(1472,2292187139941215088357867306467372),(1473,6308945987),(1474,262470492037476332793527459884),(1475,127008023060627),(1476,9003074085041039229100),(1477,15089819494550180372486),(1478,2535563671855448907461402672087084),(1479,170161456337575601869779096912309474443270),(1480,1098995421161226387),(1481,563017029805056045),(1482,436900845800644625),(1483,83019436843090),(1484,563000534513369133),(1485,391858251249369095),(1486,277331515939669825596911108140),(1487,77380144848956866029813934),(1488,8560329705974398500998),(1489,1031442526463664276),(1490,84326745359715936150102082),(1491,9335178535359059173437),(1492,490936345016475718),(1493,121502545199184),(1494,62128917299217),(1495,122603734704231),(1496,68726859505751),(1497,463901001544704022),(1498,563003284634468369),(1499,549493036716564530),(1500,8449599694789079015572),(1501,53332488675408),(1502,563017030140862524),(1503,1153060606586691772),(1504,995412079304810661),(1505,1035951066980327520),(1506,4949452701289053704875105606770758),(1507,54432000286740),(1508,14228299911),(1509,508962288800735305),(1510,47832447107091),(1511,563017029335531597),(1512,9445818456959310471328),(1513,508960090515644447),(1514,5838921759),(1515,86871083065377),(1516,1080973868241920017),(1517,981897982155816976),(1518,62127776063527),(1519,62128715882575),(1520,2515298598550835422096582739853378),(1521,84023517582450822507380754),(1522,549710364806472495737670254724),(1523,122060220211335),(1524,508967235126427693),(1525,1040455223679312073),(1526,7382720599),(1527,17614319690372888063741565640496234533),(1528,262472003526792244406432153644),(1529,62129319952475),(1530,140752589652175),(1531,53332622811168),(1532,9445872513900546457788),(1533,56630687752199),(1534,423386199231815687),(1535,9298059812248247607377),(1536,8892402627796626940069),(1537,2028404386586195586886435954900998),(1538,62871780364728738858016904),(1539,508967237542551600),(1540,1008926177124515936),(1541,262470492037476332790507159556),(1542,495452587550883862),(1543,454892702778335252),(1544,140752589652176),(1545,67077793480783),(1546,6862963503626974273679),(1547,47834259382345),(1548,153825244086834827106400024754958344110124),(1549,1012661248817965633038679588870),(1550,1067476821644779680),(1551,633901772789619450735701172265),(1552,120960574890117),(1553,8117526773515532419205),(1554,42540427918934617280764550684679094431),(1555,56631426015279),(1556,1744450652739608897727085804568580),(1557,51681207705638),(1558,8412363878087015538769),(1559,81922005327925),(1560,486444291670319145),(1561,454892702644117512),(1562,1139534415213011140),(1563,262474119257666047147497807878),(1564,463904850171043881),(1565,508960090381090833),(1566,463918595744276548),(1567,53332488618001),(1568,17614340000011127101951973209923690502),(1569,1139534415213011077),(1570,2150190454793806905467598824349700),(1571,30239120154646),(1572,463901001410486280),(1573,9445872513900345131069),(1574,1004424226764587060),(1575,3394583752918373408805),(1576,67103426624814251081195662),(1577,20771439051508284711458845205685714988),(1578,51683154124870),(1579,55531914371117),(1580,1044949476249747601),(1581,508960090515742793),(1582,8707908163813708046500),(1583,1472713363241877508),(1584,3800484189480675614761),(1585,122060220711071),(1586,463922442826866729),(1587,270245118056177705),(1588,486445391383273513),(1589,123705862979614),(1590,508960090381541449),(1591,279807395833728110513388732462),(1592,1035941177416278159),(1593,454910297112125460),(1594,12684927108),(1595,454910297112125493),(1596,9335061429123894853728),(1597,5192923329948073348980785934499999),(1598,981897982156275784),(1599,67077122302031),(1600,563005484866117705),(1601,56630956449865),(1602,1643872141999194156),(1603,633901773675279411084690948268),(1604,414377900465692699),(1605,62128782958640),(1606,283753167957860360),(1607,17613609726801645310645872814238875652),(1608,5192923329041194570895913798467746),(1609,68726725271643),(1610,68726724976693),(1611,20771378196846996932004104412875571244),(1612,2150175606465544500002193808932908),(1613,17613609731754312494234035557071208454),(1614,2150158270771006118243477641109550),(1615,508967236401504301),(1616,62129789599789),(1617,119989097659022580941733892),(1618,436895898468458528),(1619,65894242622850078675615876),(1620,563017031214809165),(1621,52232104517700),(1622,4169401049959085973511),(1623,2231327525987026858256018952273964),(1624,103913848496181),(1625,262463237818372264576912883718),(1626,990909025943101573),(1627,604184865318429932429323190405),(1628,328789163828887559),(1629,304565289076457720656460890156),(1630,1076416940488450089),(1631,153825243944835673332837173212984465571846),(1632,463901001746030623),(1633,5704695829),(1634,109956867620885),(1635,9445872500154771439775),(1636,5192923322693485368541051275878441),(1637,633901773675297423283573186764),(1638,9445872510601273245915),(1639,2292174754797539080110049616797716),(1640,8302034753246746378385),(1641,1139532216055480360),(1642,5192923329947298450621701312217233),(1643,9445818437715709255840),(1644,436900846740561952),(1645,727939572700690847966047551493),(1646,67103020796430335752716433),(1647,68009715161141307633746065),(1648,9335065932723455115348),(1649,1040457422299799716),(1650,512564606734553706001419346056),(1651,9335083949870810767524),(1652,1139532216055480374),(1653,50583642497050),(1654,1819512527668027438),(1655,1026935627428962436),(1656,32989308690452),(1657,508960090045882429),(1658,32038969464754120205443078),(1659,1031444175731146949),(1660,14315123807345938309124),(1661,17614035657403322253988199937570127876),(1662,1139532216055480372),(1663,7674732831760427630725),(1664,6107619350),(1665,30240126918697),(1666,10323037389272427687878280149466233856450237865988),(1667,626470506182438885981508263989),(1668,1153060607929000143),(1669,262469584900322204010221477924),(1670,454896551404675113),(1671,9335137998565105508516),(1672,55528894382085),(1673,1703910595355922367403968960954374),(1674,139102919499972),(1675,8855396504023824629872),(1676,77380144857966263838302384),(1677,332152148205393263351903540273097362104470),(1679,887268506998317097),(1680,1008859097116090404),(1681,67703388065124793725558820),(1682,1130537661654278340),(1683,360328107062009873),(1684,5838798879),(1685,9445746397716005118153),(1686,77380587588826834210046165),(1687,9445818456958437687455),(1689,262472608248006012197279293493),(1691,32039744228006315988164644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506713,get4 s2506713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b460a084810291 0x246a3ddc9990efd 0x1bfc2f1808f0b3a 0x72428284ed0796) (w 0x2cbc12c8b3c89db 0x23c10d81971856 0x13b40a986ff0437 0x74c11885bf054a)) (q (w 0x28d405c861503b6 0x13b60ac873f0996 0x244612828d1235 0xf2c1ed86ff0472) (w 0x12b425a84fd0492 0x1e240ac84ed090e 0x13b626586150e7e 0x61c16e806d0055))) (q (q (w 0xc3c36486670057 0x4bc096848d060e 0x61e27e8bc5093a 0x1eec05184ed0e39) (w 0x1dfc16a875d17aa 0x13b616a877905aa 0x13b627682d50f09 0x16fe1e9849d0a0d)) (q (w 0xb5616a84ed0f0d 0x10ec087841f15b1 0x27d406680e309db 0x308463d827b114e) (w 0x30123ddc1590c2a 0x1bf44ccc2390102 0x334c28083e902a6 0x1c6c0ac87bb090e)))) (q (q (q (w 0x1d7c265873b17aa 0x121c60f49f58eba 0x8c5fb85011426 0x282c509810a9417) (w 0x25c422687a50162 0x14042438891019a 0x61430a802317ee 0x8fc69b88ae8163)) (q (w 0x6142658a350217 0x13b661084ec92e3 0x132c058814f0e3d 0x33a40ed4a0b866a) (w 0x2040568091011e 0x54c53287010806 0x2c40a585c90c2a 0x246a058c3350996))) (q (q (w 0x2c2509c2390122 0x2c64b88a0b0e86 0x10e407d80f70591 0x13fa07bcc2109da) (w 0x41c3818d1b012a 0x74c15280f701ba 0x564610873f03b6 0x121c38e80958c2a)) (q (w 0x41e5ea84cb0a02 0xf2c0a989990dfd 0x12b425a84fd0492 0x1c740a58095090e) (w 0x2c45ea84cb020e 0x2c43bc409593ea 0x25616a809513ea 0x1d445ea87bb0e59))))) (q (q (q (q (w 0x1e7c2658501090e 0x2b40488a508163 0x100c04084ad096a 0x54c38687bb0472) (w 0x132c3a88bd50e5a 0x2c6058879f0296 0x3be14e80ef1141 0xb5404a80b10f0d)) (q (w 0x1724683806a812b 0x1ae04a8785012a 0x1d94260830d1649 0x1dbc16882f119ee) (w 0x189c14681f115d6 0x2b3c43c86090c16 0x25639d85970c2a 0x20461288370edd))) (q (q (w 0xfc43af80ad0982 0x1bf438d82390122 0x14040a58153029e 0x132c04a848719a6) (w 0x1ac2cb86150e76 0x2e414a8c9a812b 0x178a058c23f13d2 0x31445eb41078562)) (q (w 0xfc41db85050296 0x33dc08383cb0776 0x18a430585971042 0x19442d488790c4e) (w 0x2b3c30d86550522 0x1f2c59241078996 0x158c16885e30efe 0x1cfc6438aeb046e)))) (q (q (q (w 0x165c30a828d03e2 0x18a4305860910f2 0x19442d48107159e 0x41e2658acf0c36) (w 0x9444f48a3915bd 0x28d411f80b90162 0x12b426080728163 0x284c38c42d5896a)) (q (w 0xdec0a9814f0032 0xb5400a800b0022 0x132c13d828d0162 0x52c25a84ad163a) (w 0x440a9801885ab 0x8e43a080150016 0x186c32885a90bc6 0x132c2cb82d512ea))) (q (q (w 0x2ac0fb891a8033 0x1cfc260824885ab 0x178c39f87408777 0x25d430d86510b52) (w 0x12d425685970776 0x140427e83cb0032 0x662658107090e 0x21e4304828d1711)) (q (w 0x252083c597159e 0x1aa00cc06b0032 0x2ad200cc0190b82 0x1bf438d806b913e) (w 0xa2c42a8153029e 0x1c7204ac14b0e76 0x54c0a786ff00d6 0x1ae39f828b10aa)))))) (q (q (q (q (q (w 0xeee047815d0155 0x1bf444f8d290e36 0x1dd4474828b10aa 0x1e7a27fc4cb0e76) (w 0x132c13d87b90162 0x6ac0db45c1963a 0x6041138a1f037a 0x28d407789ef0762)) (q (w 0x6ac1dd871c8357 0x273436283670d22 0x215437f81fd113e 0x1e1c39f88e90516) (w 0x290c27f85c10f1e 0xe3c1be857f0a0a 0x2c740fc85a5073a 0x1aa0d5c4cb146a))) (q (q (w 0x6ac0a580950b82 0x7e42d2838f073a 0x6b4197406b8afe 0x27942b585530aa2) (w 0x250c42a876f012b 0x110c39d877505c6 0x33242e588128357 0x132c282827b0b82)) (q (w 0x2c4664879e835b 0x25442a41f984f6 0x7e4124873f108a 0x2c7432885a90356) (w 0x182c30d86270996 0x1ac31f86010c12 0x1ae00c86150886 0x227c04981631235)))) (q (q (q (w 0x141437e83cb012b 0x6ae39d836911d2 0xed41f5856b0aa1 0xcbe44f80931236) (w 0x6ac0a581530dfa 0x250c14688550ede 0x132c1b4873b0eea 0x215404a86fe8357)) (q (w 0x1cfc1e583df051a 0x6ac0d685050f1e 0x182c26586510b52 0x1804304861b0c52) (w 0x25630a83690f7a 0x21540a9832f0dfd 0x7e439f8845051a 0x16a40d580950296))) (q (q (w 0x18042658b1d0ca2 0x18a430d860b0c12 0x1ac30a83690f7a 0x53c38d406b8032) (w 0x24c48d40958a02 0xf2c37e81ab913e 0x140427e814b02a6 0xa2c14688551232)) (q (w 0x121c221873b19a6 0x21dc3dc41ad896a 0x294454f8249115e 0x1e9409d886e83f3) (w 0x22641218841004e 0x61445782570be6 0x215209dc0b10ec6 0x6ae146828b0356))))) (q (q (q (q (w 0x1e3c1ef86ff0e7e 0x6ac616432f8796 0xcbc09d87511026 0x52c1e58b1d03f2) (w 0x9ec265850109fa 0x121c25684b5035a 0x3352035c01900d6 0x2eb437e41ab82c6)) (q (w 0x1dd439d86150356 0x190c30d86550522 0x7e622189190c2a 0x24404082ad0159) (w 0xf2c37e871b046a 0x1d940a58153029e 0x334c636850109fa 0x1dd448c81f9090e))) (q (q (w 0x7e630a84430e76 0xcbe30a887f1121 0xd9c3d280cf0cdd 0x14bc350837f0bde) (w 0x61437d88e3142a 0x140428384c50992 0xeee3dc86fb0256 0x204c47481ab0e19)) (q (w 0x1bfa262c4cb0ea2 0x1e3c39f88e90356 0x19142bf84c5065e 0x132c32a82910c16) (w 0x131630a86430c36 0x7bc2d28bbf086d 0x195414884c50296 0x186c30586450996)))) (q (q (q (w 0x1ac0fc86150c86 0x7bc2d244c58032 0x28469b89c283df 0x2c7409d8185037a) (w 0x28610e84cb146a 0x1cfc1ef82350dfd 0x8d461644ff8f1e 0x13fc05087511026)) (q (w 0xaf40f786410c52 0x2b8c3c740a18296 0x14bc296818506fe 0x306440941ef906a) (w 0x15fc2d281dd03de 0x20d430d85e90c82 0x28d458e8655136e 0xa4405041dd8996))) (q (q (w 0x132c28084fd03ba 0x18542628487096a 0x1ae00c806b03f2 0x204207888106a5) (w 0x308456240a193ca 0x776380879702c6 0x112a0f7c0cd1771 0x17cc42087b1009a)) (q (w 0x94c42f85710406 0x13ec09685d10bae 0x270c0ee41f99706 0x8d6040835283bb) (w 0xd6a262c3d912fd 0x65445844fb8102 0x57416a802d0b42 0x34a438d802d811e))))))) (q (q (q (q (q (q (w 0xf2c37e82f1045e 0x2b5c28288e90eca 0xa3439d88550996 0x33407b44ff835a) (w 0x169669988a70eca 0x52c0a7871b0ebe 0x1dd43ae81ad09fe 0x132c30a873b0ee2)) (q (w 0x2c43d341ad84f6 0x13fe2658b1d04f6 0x1e5c2e0c2f70141 0x250a0eec1dd0e02) (w 0x772314c88513d6 0x14042438b1d0162 0x23a456b85050796 0x9ec146828b0996))) (q (q (w 0x3bc3bc41dd89fe 0x13fc016871c89ff 0x121c1e586ff045e 0xbc4280850511d2) (w 0x1cfc56b88550efe 0x6b426581dd0f1e 0x17b4576402d851a 0x123442f8253138e)) (q (w 0x132c24e812d03f2 0xf2c51741dd963a 0x77463684fd0f2e 0x54c38089c3011e) (w 0x18b438f814b0996 0x53c42a828b04f6 0x2c7405887430f4e 0x28fa0fcc27b0996)))) (q (q (q (w 0x19442e886a18c36 0x13f4243821b0b52 0x1dfa10dc4cb0c2a 0xf2c1ec82d50b82) (w 0x23c15287790436 0x215437f871d045e 0x1e3c39f8153029e 0x6b4265852303f2)) (q (w 0x1ac016814b0516 0x103c5cb402d8032 0x250c2f58828835b 0x1c4c57c8bd883f3) (w 0x186c32a82910356 0x141424386430c16 0x132c3ac86150a02 0x86e00c806b005a))) (q (q (w 0x2c4667824f1a6d 0x17062658a35163a 0x2be43a481ab0e09 0xa4430a86430c16) (w 0x121c321861b0caa 0x86c56b850111d2 0xb4265806b0c2a 0x124456f8d368357)) (q (w 0x2c411f804f0172 0x207c3e4821b8996 0x1c163d3878f0eea 0x168c2eb86810fd9) (w 0x31b424386450afe 0x3494321471387b2 0x103c45a47a58c2a 0xd418287bb966a))))) (q (q (q (q (w 0x1ef6040809106a6 0x13f41e583df0dfa 0xbc43d2848719a6 0x3bc38d87130eca) (w 0x52c265873b0ebe 0x1fb610e89f68e27 0x15fc30d85d70caa 0x31b424386450c86)) (q (w 0x1c7a410c4cb07b2 0xf7c0a787010f7a 0x12d427e80730796 0xbc468a87a5090e) (w 0x20de0a584cb0f2e 0x185438985c11042 0xbc43d247138296 0xbc43de486f8efe))) (q (q (w 0x1dfc38e82490dfe 0x52c41b80ef0f7b 0xf7c1e584b5095a 0x21bc265848709fa) (w 0x52c30a87131042 0x20860d087568e27 0x1ac00c87130e09 0x3032016c1ab005a)) (q (w 0xc84171406b8342 0x28468a86c706a6 0xbc447a8c210102 0x14143b284870796) (w 0x1aaa050cad70a02 0x61469041ab838e 0x250c350895c8e0b 0x15a41788aea8d43)))) (q (q (q (w 0x18fc64386090c16 0x18542a0895d0afe 0x20de3e0879c8e27 0x94c3ea80c903dd) (w 0x130c2f8830d028e 0x6c43ab854b0a9e 0x1a04047815d1a42 0x8a438588370e56)) (q (w 0x18c40185ab0e26 0x1e1438288010516 0x9ec146874f10aa 0xb43b580191012) (w 0x3540d1866e828f 0x5f442f81b7019e 0x17541c18367138e 0x7be2d5895d17da))) (q (q (w 0xfac0d8898b0fa9 0x1cac0ae82d51a42 0x8a438588370126 0x200c2d581ef043a) (w 0x12d463c83a100c6 0x21543c28705028e 0x1d3c40287b70c5a 0x6401688090ed6)) (q (w 0x18c401414784f6 0x182c19787848e0b 0x185432286430afe 0xb440081470ed6) (w 0x9c4ce8704865f 0x95c2c282410486 0x1edc3dc88af0ec6 0x20de0c288d7100a)))))) (q (q (q (q (q (w 0x14740ce8bed0581 0x20dc13e87050b56 0x6141d087b711ae 0x17341208cae8583) (w 0x8843dc88af0b06 0x342c3ce45cd844e 0x1edc0c282c10b9a 0x31e43c283a1100a)) (q (w 0x20243b58801065e 0x1caa160c02d0032 0x1364148870b1502 0x250c329821d0452) (w 0x18c40185ab0e26 0x191432185a30c36 0xb4404876b0c2a 0x18a197c1470032))) (q (q (w 0x18ec3ce4063805a 0x8a43858163057a 0x18c40181ef043a 0x18b41978c790742) (w 0x20243b588050f6e 0x148c0a38019005a 0x1ae2d5806a80c7 0xb416080630f09)) (q (w 0x1dc439d85a4805b 0x33b414d89c080c7 0x3dc0668b7d0cda 0x5640318cf30eca) (w 0x8fc02780b90e36 0x1cec3b687610f82 0x1d7c22189190ee2 0xb0615c80ac828f)))) (q (q (q (w 0x1c6c197c0910102 0xf7c0a5814f0dfa 0x13f428087650796 0x51c2438cd318da) (w 0x1dd422189190c2a 0x1d74279802d0cb6 0x131603284c4828f 0x33c06a80ed04e1)) (q (w 0x1b242008d33119e 0x141452186c50dca 0x9c64e684cb17ee 0x3b63e780e701d9) (w 0x1d8c172c0d505c9 0x2eac0c345a58802 0xe0c5208a0c830f 0xa0c60786fb0bda))) (q (q (w 0x13cc32d802c8b9b 0x28c13885a48c77 0x1ad43c784010266 0x290c36286c90dca) (w 0x8c316881f1026 0x95a138c48d0146 0xb960c2876305ca 0x6b621d81ad09d9)) (q (w 0x1c72160c0890581 0x37438182c109fe 0x1bfc39f8081035a 0x1bfa200c6151842) (w 0x13b63bf840102c6 0x9ec09987dd0df5 0x1b2435a84ed05ca 0x28c30a8023146a))))) (q (q (q (q (w 0x1e7a099c3cb090e 0x1c340b184010b82 0xf441ef81330fae 0x13cc016827115ae) (w 0x12342438bf7028e 0x18ec28283cb0a02 0x13f467585cc8267 0x4ec098812b0246)) (q (w 0x51c31688130f1e 0x4ee09980a30c76 0x9c6098812d04ad 0x6144578d130ec5) (w 0x3cc2398ba485cb 0x17b42f982431082 0x4ac0918c0f14e2 0x235c0de804705ca))) (q (q (w 0xeec1eb83d90b9e 0x61450a827109fa 0x1de2079c14f0146 0x28c30a81870172) (w 0xac3374187946a 0x1c0c02187790172 0xd9c0c380df01ba 0x12740518a350766)) (q (w 0x13f4096812f091a 0x1cfc0d6877e8057 0xabc368412d8c2a 0xfac04480fb0492) (w 0x1bfc38e870307ee 0x4b406f80dd0efe 0x13cc016802b09da 0x3cc0a781530296)))) (q (q (q (w 0x8c0a381330276 0x922015c4fd090e 0x1dfc37f871d065e 0xf6427684ad096a) (w 0x8c079802b0796 0x52c0a384f3005a 0x4ec099814f02a6 0x1e7c2e087868057)) (q (w 0x132c0a3813b0056 0x1b416e894a8057 0x2e0c05c857a81e7 0x4b4420804e825b) (w 0x13e05c8b830cde 0x4b61eb849d09f9 0x1d5c44282050c51 0x23a405086fc825f))) (q (q (w 0x1dd422189190056 0x286279802d0cb6 0x4ce328820d0b29 0x28b209dc5eb106a) (w 0x207c31680a30436 0x7a409a41478f1e 0x89c042895d1186 0x39c09e83150d3a)) (q (w 0x21940ce85eb0c4a 0x1d5c4428943025e 0x1aac36285ab1042 0x123428283d10d4e) (w 0x13461b40858a02 0x1e5a073c44b089a 0x2b5c09ac77f0b82 0x214073840f15f2)))))))) (q (q (q (q (q (q (q (w 0x51c56b83d1146a 0x14042828487091a 0xba2042c0a30c2a 0xf64479833d00da) (w 0x18ec2658084830f 0x13cc016802b0142 0x2142658bf6810b 0x1854031875c810b)) (q (w 0x1c6c22189190296 0x4c43af8085029e 0x1dd46368487010a 0x18e279802d0cb6) (w 0x2e12050c65b028d 0xa40de8793044e 0x20d4337806d1296 0x1a441b381f90832))) (q (q (w 0x9742bb41478d8a 0x252c0148c1b037a 0x11341b3804f00da 0x772027c3b3028e) (w 0x13c3bc81478262 0x1a6c3598187061e 0x8c316812d091a 0xf6427e8a350146)) (q (w 0x14842b4404f8766 0x15fc0bd853d0a72 0x26242eb81bd05a2 0x61e19a822900de) (w 0xac291804f0141 0x13cc0168063010a 0x1bbc09d404f8996 0x198435940638d8a)))) (q (q (q (w 0x6b632d87748277 0x286279802d0142 0x7761fb83eb05c5 0xb0418287c70f75) (w 0x1c6c04081dd06a6 0x52c0a9814f0dfa 0x1d941788d1505e2 0xf12016c4f3005a)) (q (w 0x26dc67582910222 0x13f41e880e708ca 0x38c51a84f30886 0x33b4129421b889a) (w 0x33427e83cb0f7a 0x10f4362820d090e 0x20d43288af913ca 0x17ac207841717be))) (q (q (w 0x4b405186150be6 0x4ba121c2f11a2a 0x20844158bed0d5e 0x51c10d425d8b56) (w 0x1efc2af872f0f12 0x52c2918c2115f2 0x51e178812d029e 0x86c1e582350df1)) (q (w 0x9740a3848709fa 0xbc4121844b060a 0x18b451a812d026a 0x284051814b0c2a) (w 0x54c015804f005a 0xae2658085029e 0x13f4016c13113b1 0x1c0a027cad707b2))))) (q (q (q (q (w 0x37c68b408581be 0x4b60748b5a8143 0x4c62b78571037d 0xd0419e802105d1) (w 0x17bc2228548826b 0x7c0108532828f 0x1e84077872e803f 0x3be00682cc8043)) (q (w 0x6632d8a4d0031 0x1dac3c281290f39 0xac401802b0faa 0xb442078b128253) (w 0xf2c261833d1052 0x12c40b385190a26 0x15fc66641bf861a 0xf2c39e85d118fa))) (q (q (w 0x16ac0b38bf50a32 0x12c430a81bf0fbe 0x189411381aa837f 0x250c350812f033a) (w 0x331c010412f8eae 0x1464261873d038a 0x12c40b38bf50a26 0x19740948019037e)) (q (w 0x59428840218252 0x59606f87be8253 0x12c422080bb0f11 0xbc468a40bb901a) (w 0x2fd44af82e309e2 0x110c258865d02ce 0x84015876b0032 0x20242d58bc28357)))) (q (q (q (w 0xac40080190056 0x2b042f48942837f 0x16ac0f785d509ae 0x17441e5808c83df) (w 0x191c2bf85a10b46 0x8843858cb304f6 0x16ac0f7821d0452 0x148c40287b70c5a)) (q (w 0x33430580790086 0x2de457c86f70f0a 0x23d401586151842 0x2b2046c2f11a2a) (w 0x58c1f583530782 0x874114870b0102 0x1edc316878503de 0x23463c802b100a))) (q (q (w 0x840df852305e2 0xac00c88090356 0x110c32e8d2c811b 0x17520dfc019011a) (w 0x7be2d586a116b2 0x86e32e8d0913b5 0x80409e8381026d 0x112c226812f0c4a)) (q (w 0x20843ab8943110a 0x1464261814b146a 0x2fb42e883cb0a1e 0x15fc0f782270b56) (w 0x18543d2863f04f6 0x1ce4207860b05e2 0x86c2588b79019a 0x6ac04681bf0cba)))))) (q (q (q (q (q (w 0x2ea046c0210032 0x200c00c876f0cba 0x71200cc02b011a 0x197431f85a117ea) (w 0x182c1788d150c2a 0x200c25880190e72 0x66010802b011a 0x861f483f50019)) (q (w 0xae01589d50031 0x2361ed81530a09 0x203a05dc89711ed 0xf64098412f9862) (w 0x61457b4131903e 0x3400b86ce826f 0x106c22c41ab8026 0x7be1438966837f))) (q (q (w 0x86e2b985710a95 0x269211ac2d914d1 0x17f422c42438b7a 0x12ac25981aa84bb) (w 0x9c655682c88357 0x3002160c8b70859 0x7241b483f50b8e 0xc560cc8c8e85cb)) (q (w 0x28c33384930d91 0x44e0898274865f 0xe0627084a90a21 0x59621c8165086d) (w 0x1f821ddc4e719a1 0x202c3f888150f6a 0x10061c38590878b 0x117422f84eb0661)))) (q (q (q (w 0x154403081ae8883 0x2d2c19840618aa6 0x11162558b64835f 0x5de0bb81790c21) (w 0x1912239c4df0889 0x12762cf828d851a 0x13b63c080230f05 0xac278c0230db9)) (q (w 0x2c008874d09ff 0x8c3a54577802a 0x169618e84588af7 0x289a2dec4e31a55) (w 0x138c2d245c185b2 0xc142d4897c8b4b 0x66c50481ba8b9b 0x173e2718ac68337))) (q (q (w 0x71416489a113a1 0x4c00b800d153e 0x29ec0118b308c53 0x1a4630981868c77) (w 0x1164350c60d0ab5 0x4c19846a78c32 0xa7413346af876a 0x1cc11f88a30342)) (q (w 0x2c0c00682e3038a 0x99e07184ab0966 0x1cba368c23f1765 0x1bbe11f86d116be) (w 0x1dbc2d5829d1075 0x1bbe37787750e36 0x1be62d582290ba9 0x1e843af87010f4e))))) (q (q (q (q (w 0x1ac3c446ef8dde 0x1bbc3bc875d0f1e 0x38c1e5826712ca 0x145c357845b01fa) (w 0x12cc25581670cba 0x99c0418b6e80d7 0x138c0098017001a 0x12ac259816700d6)) (q (w 0x38c5af88a28ddf 0x1cc041823f16de 0x2c0c0098017001a 0x20e25584b302ce) (w 0x9ec382c23f1241 0x1c0448e87a68e1b 0x1c72389c7970ebe 0x1c4e389870d188e))) (q (q (w 0x1c9c3c9c29d11a1 0x84438987810f32 0x3f435381971206 0x145c22d83b901c6) (w 0x20c4b284e30652 0x20e0b3865d0dde 0x1f9c458817b0379 0xe2c037899b1866)) (q (w 0x1c1c3c083f9071e 0x30443e88b310ece 0x59c28984df16ce 0xb6452842118cba) (w 0xb8c5ed85971312 0x19140b7840b18fa 0xf2c32e8b670e1a 0x59c28984df1822)))) (q (q (q (w 0x1e7a377c2110cba 0x1e9c66188910d22 0x1e5c3af870107f2 0xf2c5b386ef00e6) (w 0x59c28984df1822 0x32ea348c2110cba 0x27bc32a85b103ce 0x8a44ca8657037a)) (q (w 0x1bc42a878f03fa 0xdf40b783f9053a 0x1dfc124871d0dfe 0x1a443c587790eba) (w 0x2d9c26184df09ca 0x28c0418c110a26 0xfec041c65d02ce 0x2d9c608873f0492))) (q (q (w 0x19740b3851309be 0x65c30c8ad08ddf 0xa7461c8c2b038a 0xdec16582cf0e46) (w 0x4c00b82e300e6 0x1bbc34883fb1466 0x2d9c26184df09ca 0x19740b38c110a26)) (q (w 0x18641334691884a 0xb2c1668be508b2 0x28cc009801706f6 0x12ac25983ef0a12) (w 0x39413e853e84cf 0x234413088a7033e 0x23b40c1818502fa 0x1c8c11f80d9053a))))))) (q (q (q (q (q (q (w 0x5c00682e300e6 0x258c27181ab0026 0x19740b380a30a2e 0x6ae25584b3090e) (w 0xed41dc86a700d5 0x99c041817506f6 0x12ac25984250a12 0x138c581406b8d22)) (q (w 0x1a4403585170356 0x20a035c1670cba 0x33843a584e3167e 0x1ac0b3865d0962) (w 0xdec1648c348107 0x28cc5988013002e 0x1cf420541ab87f6 0x137c0d58211024a))) (q (q (w 0x20c608851316ce 0x1ae0b3865d00d6 0x972041c5f710a5 0xa7442141ab8bee) (w 0x9760718b5e8423 0x99e431845f0e46 0x6844108a5d04c5 0x8fc13386190dea)) (q (w 0x1cc54f82e30492 0x5c1bd82cd1342 0x11cc4af800d0026 0x19740b3806b0b9e) (w 0x1c8c3c9824884cf 0x18a417184e50342 0x1cc13385c91602 0xdec00680170026)))) (q (q (q (w 0x11cc035895f0b9e 0x26ea035c65d02ce 0x1a7c31f40738c02 0x13ba133c0730106) (w 0x11f622d845f08fa 0x142626785b10cad 0x1a462c485811805 0x1a7e37f80810efd)) (q (w 0x1bbe67b84af086d 0x2d12389c28518cd 0x1132307c5ff0c1e 0x1a6423481711536) (w 0x274c2d8820d11b2 0x1874238882d1286 0x111c13044698b12 0x5c434e824506f2))) (q (q (w 0x1b24362884716ee 0x11a426b8467170a 0x11a62c483890c3a 0x11623c9c48b06cd) (w 0x1e623d2c2cb059a 0x61a3dac79b0046 0x1384222418787ba 0xec437383be888b)) (q (w 0x188430f88d8877f 0x8c01587e48c43 0x4dc2f78c728f73 0x5d40bc8556826f) (w 0x1eee3a686190646 0x2e1c1a88b5704e1 0x13b2138c3230c32 0x1a623dec7830056))))) (q (q (q (q (w 0x6da3e7c3170d7e 0x1f760c08a1f03c6 0x260241bc5ab0de9 0x343a41dc17902ea) (w 0x16a443548418b2e 0x219667b82fe90a7 0x1372437c38514dd 0xc8c41d44dd8dae)) (q (w 0x10e424386388daf 0x5e40b98c5c90ef 0xb44295887690ff 0x2b04184833c90ef) (w 0x2246210837a9103 0x5cc30985970a79 0x36c614489782f2 0x21f244cc23f01a6))) (q (q (w 0x34c0ec48a18752 0x22de188866683b3 0x230e0d383110a9d 0x34c467c4150859) (w 0x13ac08f814491d3 0x5640eb801506e6 0xb4c43e48f78522 0x229c21886db0506)) (q (w 0x38406c84991152 0x52414a829b0136 0x23dc1bd846509d2 0x744008800b002a) (w 0x10940ac87550e8a 0x309c43e48a98522 0x1d543a285ef0826 0x95413581e511c2)))) (q (q (q (w 0xdf406c823f114e 0x2c376884b1152 0x22a638c8011002a 0x26c19880e11685) (w 0x13940a4845b0782 0x744008800b002a 0x26c454874e8137 0x1c640ac85410522)) (q (w 0x212c00880150dda 0x50a04dc4250016 0x38622d82190782 0x26c10ccc390e75) (w 0x13a4275837a8137 0x5cc2b185ba9153 0xf040a445bb82f2 0x1104198845711ef))) (q (q (w 0x25542d586e10b76 0x440058015060a 0x14f2220c41b0a82 0x13ac4548cf7122a) (w 0xa44220845b09d2 0x5cc30b86c71872 0x2c20d815902f2 0x1cea220c011002a)) (q (w 0x2c22086d9117e 0x26c36e8011002a 0x2c00a86ed1096 0x254a04dc7190022) (w 0x30e43898c49034a 0x19b408786c700ca 0xa1c45380cf01aa 0x1d14008800b002a)))))) (q (q (q (q (q (w 0x1d6c59c81590eaa 0x150400c8bfb047e 0x2ecc36340198e32 0x8fc008800b002a) (w 0x15ec04d801901c6 0xa7410c40198136 0x69646c85d08137 0xcc200cc09b0031)) (q (w 0x64379409b876a 0x1cfc008800b002a 0x866425845a8033 0x25542a583a9146d) (w 0x1bcc00c85b50342 0x4400a800b0d8e 0x1106655887c8033 0x156c1948891154d))) (q (q (w 0x5d4008800b002a 0x6437a445782f2 0x13f401687028e33 0x2c3a183d915ae) (w 0x14f2448c011002a 0x1684454c3051176 0x160424f88da9177 0x2c00a86d91207)) (q (w 0x69248ac75b0022 0x16ac43582950536 0x4400580150dea 0x156a0d2c75b0e8a) (w 0xdb42e285a71152 0x18640bb862b06e6 0x133c376841b034a 0x245430b84c70996)))) (q (q (q (w 0x2c00a81cb0b92 0x5e40ba81730022 0x1d0c1ec81d703a2 0x9e422c41a59122) (w 0x7442e4861908ae 0x5cc67386150986 0x1bb420d81a502f2 0x5400588910996)) (q (w 0x2c00a87190022 0xa5453541cb8022 0x20c42e88c6f03af 0x1d1437a851d0b56) (w 0x133c263874307b2 0x5444881cb0db2 0x31ba13cc0110016 0x194c2e882950536))) (q (q (w 0x16a42b585528c57 0x1d140bc81750c56 0x133c263874307b2 0x5dc30d81cb0db2) (w 0x1bb420d82790c32 0x22442e483350996 0x185400880150016 0x746054177834a)) (q (w 0x23ac57f84151796 0x32ac4e587550e8a 0xd0c47d80491122 0x2c00a86d905b2) (w 0xf640bb874b0022 0x1afc00c831a834b 0x1240d284950d92 0x272c47d8cab0686))))) (q (q (q (q (w 0x5436c82d90046 0x1d543a280110016 0x5dc3a5889107b2 0x156c45d8456834b) (w 0x16ac3a986190397 0x1bb42678be10b52 0x125c3ad80230c26 0x2c00a8467092a)) (q (w 0x5e40ba81730022 0x1d2c44883d90e8a 0x9e60d2852302ee 0x5e40ba81730395) (w 0x2f842d488370c26 0x69429183d90e8a 0x4400a800b0dda 0x6454c41cb8eb6))) (q (q (w 0x12420a801d0cca 0xb4c19e842b0862 0x9e401187450396 0x133c0bb874b07b2) (w 0x1c620e5c891098e 0x8c37681cb0c32 0x1d2c00880150016 0xa6c46c41cb82ee)) (q (w 0x131c26788db052a 0x5430c86f516ee 0x115e3a280110016 0x105403487c30679) (w 0x156c1bc86c7060a 0x1d4c0b885a911b2 0x2e145bb8653108e 0x18742c485870d92)))) (q (q (q (w 0x44005801511b6 0x1d543a2817902ea 0x53c28344678a46 0xb4c2c388328c57) (w 0x20ce26788909063 0x115c41984c708cd 0x5401186ed0396 0x1d0c1ec80110016)) (q (w 0x6940bb874b1122 0x5dc2bd41cb84f2 0x15fc0d5853c84f3 0x5e40b9849711b6) (w 0x9e437681a50986 0xd04182834305a2 0x2c0e581770e96 0x22441ec8011002a))) (q (q (w 0x16a441d871888af 0xea422b84c717c2 0xd0c1a082d3060a 0x1d2c44883d90e8a) (w 0x72c0d2852302ee 0x5400582790dda 0x2aec2a441778022 0xf0c10c41a58a96)) (q (w 0x16a437985c513be 0x643a983230dae 0x7442e484ff0dda 0x5400581770e92) (w 0x15ec3dd41cb8022 0x1d4c0b9855f19c6 0x5dc3a487510032 0x5de0e5875b1206))))))))) (q (q (q (q (q (q (q (q (w 0x72e0c282871189 0x1c620e8c16112c5 0x86600a80110016 0x144a13cc38d0a25) (w 0x115e26f83a98952 0x18dc31a84690e85 0x18743aa874512ce 0x5400584ff0eb6)) (q (w 0x1d6c38182870022 0x4400a800b09fe 0x12bc254837a88cf 0x38c10886f28af7) (w 0x106c4318723124e 0x1c6641787228daf 0x106c36b88630986 0x130c27287188daf))) (q (q (w 0x1b5c49a874a8e33 0x2c00886ed0c32 0x1d4c3ad86f3002a 0x5dc3a7801900d6) (w 0x2c23386ed0e06 0x1b620bbc011002a 0x3f444a41ef83de 0x1b5e243863688cf)) (q (w 0x982250c4a11061 0x1bca3a2c5ed14b2 0x1d26221884b053a 0x1bcc37a88210d8d) (w 0xb34165845f0c32 0x116c261874902ee 0x1d260bb82cb0e92 0xe1c0d285ef0855)))) (q (q (q (w 0x1d4630b843c8e9f 0x155c2a882170b89 0x1b2435f81a48eab 0x20ce26187a49063) (w 0xb2c37987450ca5 0x5dc2d588850986 0x1d163a486190dea 0x221432b89a70de9)) (q (w 0x65c07184630986 0x1bcc11f88d104c2 0xb3416582cf0e06 0x1d163a2874902ee) (w 0x25aa3a4c49709f9 0x93c5234837819a 0x14ce16c8c730a66 0x2ddc654820517e1))) (q (q (w 0x209443e483b8a9e 0x129c24982810512 0x185c0f7484b92ce 0x1c0c27f86df086e) (w 0x29ec01186dd059a 0xddc1b583710e8a 0x19a20f7c1770592 0x1c0c0f78669890e)) (q (w 0x1d1453d84ff0dbe 0x5dc1bb836b06e2 0x29ec27f86df0c3a 0xddc1b8836b0e8a) (w 0x138c5a541ef82ee 0x224626f8b4a8e8b 0xe3c0ca803106a9 0x7d635d853503ea))))) (q (q (q (q (w 0xec446c82890c69 0x225606f843c86ab 0x187446d8c131095 0x12453c484b8b02) (w 0xf6447d894b126e 0x22a616c84950912 0x10aa45dc911115d 0xca412141cf839e)) (q (w 0x244627487209207 0x145c25484af0d5d 0xef467b49158a26 0x106c559845f08ea) (w 0x17455443bd8c32 0x1864194894680bb 0x137c2548b18923b 0x12bc5e849218836))) (q (q (w 0x251e0a98bb4926f 0x1940d9891f021d 0x25ae1bf82e892cf 0x33da4b8c4df0e41) (w 0xc8c4e8497d89d2 0x2256179889492ff 0x26060f081df04ad 0x262e24b8a5f0a0d)) (q (w 0x117a4ccca910d39 0x130c5f2499b81f2 0x268418e800c934b 0xedc1c682489343) (w 0xbdc5a449a788ea 0x270625482489377 0xfee1fd83ef0491 0x6ea4e1c0f90e05)))) (q (q (q (w 0x270a4e8c1a100de 0x2a4c5f949c381fe 0x276635e86bf0d4a 0x20c64f68a231061) (w 0x276e28289ed1525 0x2acc08181010f49 0x1e96034831a8207 0x23ee1ec88fb1296)) (q (w 0x279640c86871525 0x25945818bd10491 0xfe412449eb88e6 0x146426f89f587da) (w 0x349c37f49f78a26 0x26462c089909417 0x17541fd82290dfd 0x145c28983cb0952))) (q (q (w 0x1e3c4228b470986 0x1e443c480230f02 0x282a509c4430f7a 0xffc202877f0f96) (w 0x25842384a0b8796 0x16a422187bd0f22 0x227446d4a238bba 0x284c5058a230afe)) (q (w 0x1ef43c8875d02ce 0x9bc100489d8886 0x146c2a4854b0bea 0x8062bf85890a6a) (w 0xbc410083e112b9 0x80630b861d066a 0x8043e589550ef1 0x1a9436989910f0e)))))) (q (q (q (q (q (w 0x2fb45a384d7028e 0x1e043ae886b1952 0x197c3c788450046 0x1ef43c8861d113a) (w 0x1e243c5877b0886 0xc14233414789e6 0x1c743ae878312aa 0x8063c488450ef2)) (q (w 0x236443e8a4512b9 0xa7c14b84d509b6 0x21ac6548b470402 0x51c3c5877b0c3a) (w 0x8063c788450f12 0x1e0c100806b0f21 0x24dc4e04201828e 0x59c137c9f712ca))) (q (q (w 0x26223e5c65f07c3 0x101437186ff0802 0x16dc2ee866b0796 0x15fc2e4878b0b52) (w 0x1bfc4e887788803 0x130c15e8717043a 0x100443584710522 0x13cc445865f0eba)) (q (w 0x177411885c68803 0x10043bf83ff15fa 0x280c13d82890afe 0x259424386370c66) (w 0x13cc30e888b13ee 0x1e0c100865f0a46 0x179a200c789028e 0x2c0c1f684c10e82)))) (q (q (q (w 0x1e444278613020e 0x8042e4865f0802 0x922100c73f0a46 0xa3c2e344018b7a) (w 0x15fc2f385df07da 0x1e4430e827b0c6a 0x15fc2e0877e851f 0x16a426185df1602)) (q (w 0xaf4148886b105a 0x1e022eec65f02ce 0x1e1c14785dd07c2 0x1e0c03587910cbe) (w 0xa3e3c48201028e 0x16dc03780490f9d 0x2a1462487dd132e 0x9a43bc81a1137a))) (q (q (w 0x87411c82370dfe 0x51c3c5873f051e 0x8043c387890eba 0x1e3c4da8778828f) (w 0x1d741008787028e 0x279c3c441478f12 0x2552100c3050646 0xf642e84239860a)) (q (w 0xa3e4ec81a484d3 0x25ea113c2270bad 0x21543a043e187ea 0x166462642318462) (w 0x2dd429c8b4b1682 0x3744e181950e06 0x185c21e816501be 0x1bbc12445998836))))) (q (q (q (q (w 0x11fc30845dd8c2e 0x30605e80c108ba 0x11e41de80c50c21 0x106c060843b087a) (w 0x30629086190c2e 0x270a062c6191205 0x2406043bd9842 0x17140e9824a8013)) (q (w 0xcb423f855b0c22 0x186420d8b571696 0x92c45687028497 0x185c20d873f0012) (w 0x270c22f40098a42 0x92e30c8703065a 0xe6429e803b01ba 0x92467b8b45086e))) (q (q (w 0x148430b841b0012 0x2d0445689c28013 0x186430b841b0012 0x30467b843c8013) (w 0x30630b841b01ba 0x654243803b087d 0x1e442bf859b11b6 0x148c2be851f0a76)) (q (w 0x172429085410c2e 0x2a741bb443f8aba 0xbec67b89c30182 0x30630c841b0e7e) (w 0x185c28f859b0b31 0x157406280c10aba 0x1f2c3c240098012 0x11e6417871c8183)))) (q (q (q (w 0xe2c1a7861705fd 0x1c721a7c4390876 0x14ee0a8847f98c6 0x18aa2ccc06b0f79) (w 0x16643c284870796 0xed422d80fd0e3a 0x15f22efc7bd134e 0x17242a082d105b2)) (q (w 0x1dfc203809b067a 0x1d722bec3050796 0x1e24422861192aa 0xc142be83230806) (w 0x3f40a1808908b6 0x53c0a9871d0dfe 0x121c1e585070296 0x92423d87bd134e))) (q (q (w 0x1e1467e8781071a 0x15f63bc85df1606 0x177e1f38beb0491 0x1e12315c92b0ef1) (w 0x9241f386ef9776 0x1e0c1c684870796 0x1bba38bc9a71422 0x28443c187170952)) (q (w 0x1bbe4d384870796 0x269c191847708b1 0x177c2be84b70c32 0x1bbc3c080230f06) (w 0x2a1c20345df871a 0x105418a82628ddf 0x27fc34e47178be6 0x24fc068866d062a))))))) (q (q (q (q (q (q (w 0xd043ae80690e2e 0x1c7400d8a03140a 0x38c4e18779060a 0x1864390845910c6) (w 0x11dc3c080230f06 0x1e2c3bd82490952 0xe344d384870796 0x1dfc2be87910f1e)) (q (w 0x1ac40c347178bbe 0x65c29587870a42 0x6ec0de896d0bae 0x1e3c3ae822900de) (w 0xee41da83ef0dfe 0x177c3bf83cb0e2e 0x1e14153877e87df 0xa9e3c785df07de))) (q (q (w 0xa9c3c18619037d 0x101c54b8373096e 0x15f41c689a707de 0x1bc3ae42a78bbe) (w 0x186422c83050682 0x11dc3c080230f06 0x27d43bf86ff0952 0x269c1e583ff080a)) (q (w 0x3f431542a7854e 0xa9c2be84ba87df 0x18641f7872088ef 0x9241da81be87df) (w 0x1e141c689a707de 0x18642be8791054e 0x2eec3c141bf88ee 0x1e1424383cb037e)))) (q (q (q (w 0x211443541bf854e 0x119c3bc871d053a 0xfbe14e886a854f 0x265c23bc1a10eb9) (w 0x236c2bf85350f0e 0x1de439085f70c06 0x175e0a885068977 0x100c1ff86ff0f0a)) (q (w 0x20e43c245df8796 0x3f438e87790c57 0x26841a283490976 0x269c1c683050e7e) (w 0x1e4424381bf0f12 0x6fc1a481470afa 0x1c742ef82a68693 0x269c1a4845b01fa))) (q (q (w 0x121c2be8791037e 0x3f43bc871d0c56 0x1e444d3834908b6 0x2240a142a78afa) (w 0x116c04d805f0693 0x269c0a7871d01fa 0x11ec0a582a7037e 0x141c1c683f10492)) (q (w 0x11fa1f8c4870796 0x1bfc2048151076a 0xf2c279850707e2 0xa9c1c689a7090e) (w 0x26c5e4805087e3 0x1d72028c46701fa 0xa244a782d31312 0x1874424829d0ca6))))) (q (q (q (q (w 0x1dec3bc80510e3a 0x1bfc153877f0796 0x27d423d8465080a 0x269c501826f0f02) (w 0xfc43c2850b0a1a 0x15f43c881bf0f12 0x1fb42ea4051890e 0x21244228b7704f6)) (q (w 0x121c1e5850b0a1a 0x6fc3c480510f1e 0xe34377857d0f22 0x1462be82a700a2) (w 0x2fc2137c4a913e9 0x250c2c385d50446 0x1e3c4228a030dfe 0x1e14254826f07f6))) (q (q (w 0x212446d81e91776 0x1e0c01187810c3a 0x1e440df878900a2 0xf2c3c5877b0afa) (w 0x1ad409a4051890e 0x130c268847e837f 0x9be632875c8447 0x13a4153c71d053a)) (q (w 0x10dc3bc82eb0492 0x1e2426183b70bee 0xef4139845b08be 0x2bba1f8c41b00a2) (w 0xb4429685310b96 0x2fdc1d38487086e 0x106c0a785050a02 0x1ef43c3877b0c2a)))) (q (q (q (w 0x16e464243fb8f22 0x1e12202ca0d0b26 0xb7c27e8781186a 0x1e443de838506fe) (w 0x6043ae440985a2 0x31bc296840910fa 0x1dec05d85b30b62 0x17a432b89d30f16)) (q (w 0x20bc14e86550c46 0x31944fd8c2a8303 0xe9c35286e90eba 0x195c47e878b0ef6) (w 0x11fe14e86550c46 0x25fc137c26f0f11 0xa74477847f0f0a 0x148c41787910f7a))) (q (q (w 0x11fe16881810f1e 0x195c61a83fb0f09 0xa7432a86230bd2 0x12ee41787910f7a) (w 0xb4425d847f0f01 0x79c202447f8a46 0x1dec23f852d0a62 0x17a432b89d30f16)) (q (w 0x20bc14e86550c46 0x12c456544058302 0xe0c1c484fd0f0a 0x1e0443d852d0afe) (w 0x1e3c20285e10812 0x186c3c888350302 0x20bc14e86550bd2 0x1442608b028303)))))) (q (q (q (q (q (w 0x195430d869312ea 0x1e442cb873f053a 0x287455f44058ef2 0x11fe4e182728813) (w 0x12ee32d88550139 0x142e27484eb0491 0x8c2286c1010e05 0x15f639f82318cb6)) (q (w 0x33322c9c027118d 0x179c2f2824900a2 0x15f432d84bb07c2 0x184c39f85970ac6) (w 0x3f4285898c87c3 0x1264283814f0e3a 0xaac32e8785081a 0x191c31f82b510aa))) (q (q (w 0x1cfc1b9836d0c4e 0xaae02883cb0f7a 0x1254244884517c1 0x1bfc3c2853b0a0e) (w 0xee41f583e7147a 0x9244d083a1076e 0x1e3c291873f0ef6 0x28c43c083cb07c2)) (q (w 0xad631687bd00a2 0xfdc3c288cb0dfd 0x184c15582b507e6 0x28c43c083cb07c2) (w 0x2112155c7bd00a2 0x21121fbc5a9147a 0x1c742e880fd04e6 0x1e3c3de8507029e)))) (q (q (q (w 0x28c43c083e10932 0x1e12244c7bd0842 0xe3c15a848908e6 0xf2c02882ab0afe) (w 0x1b5420042ab8f7a 0xad63de865d08e6 0x2f82146c5a30519 0x142c29d89ed139e)) (q (w 0x1dec1ef8b0d0e3a 0xf841fb878f0a46 0x23fa200c62d0f7a 0x316437f448989a2) (w 0x9244d083a10802 0xad43c282ab0e7e 0x10063de8a310f02 0x1b5430482b30c8d))) (q (q (w 0x12ee30985a1119a 0xb5229dc4d11249 0x8be117815d011e 0x1c7416ac14f0911) (w 0x1e0439f8855045e 0x1de2117c7bd1462 0x46c60a448993be 0x142c0ae889b1236)) (q (w 0x174c10e84890e3a 0x191c2bf85a307ee 0xf843c7873f045e 0x189c3de84210c26) (w 0x1bfc1ef88ca8237 0x1e1425d84010236 0x1ef45188781056a 0x46e15583e10f1e))))) (q (q (q (q (w 0x1e243ae83f712a9 0x3f41398779060a 0x53c37f871d18b2 0x121c155850702a6) (w 0x46c3de842107c2 0x198c2c9842a82bb 0xc8c2908754845f 0xfdc0d287890c32)) (q (w 0xf8419a87bd0886 0x119435286bd06e6 0x8bc2f7877b0f16 0x1e040ae83d707a2) (w 0xcd43c58465095a 0x1e3c08d84870a46 0xa3c3c4415d87c2 0x12e4466851b0a42))) (q (q (w 0x110c3c5877b084a 0xfdc2798613066a 0x1e3c1e883d70f7a 0x26841a8422f87c2) (w 0x1bfa15acb5d05e2 0xbb4283815309f6 0x13cc24384b9045e 0x1cfc3de82b50f02)) (q (w 0x10ac2c9842c845f 0xaac0ae822e856b 0x1ac3c2411b8236 0x46e3de811b02bb) (w 0x30340718a5b0ead 0x8be3de87790342 0x157c3c482ab8eba 0xfdc18e878f0236)))) (q (q (q (w 0x1de21e8c7bd07c2 0x33f451844019042 0x13d415a44898f7a 0x27b44188be10bde) (w 0x33407e8b42856b 0x8a41c386ff0862 0x13dc2ea85d117c2 0x134438e82b509f2)) (q (w 0x1e0420084c7099e 0x1e2c3bd83d10912 0x1d7429183350886 0x1e1408d855f0f12) (w 0xf841fb878f0b32 0x152208dc62d0f7a 0x103c2f78459060a 0x157c10b8556856b))) (q (q (w 0x171430c83230a42 0x1e41a942178b86 0x1e1c10087bc87a3 0x1fc56c42018236) (w 0x43c066866287c3 0x103c39f83e10803 0x1ef420d87810846 0x3f41af44898296)) (q (w 0x2dba1afc7bd0912 0x122620d84231386 0x24c15882b91105 0x33fc05782490972) (w 0xd4c37f82ef0072 0x115428383cb07be 0x103c2fe84890802 0xf841af84f30842)))))))) (q (q (q (q (q (w 0x1e0424c873f0846 0x1bfa01cc7bd0836 0x126401c81631876 0xd7c3de841b0f02) (w 0x116a01cc7bd02ba 0x23fa049c0fd0a16 0x6043bc40af829e 0x13440c0c11b0f0e)) (q (w 0xaaa158c5990f0a 0x3f41398789108a 0x1c7401c85c90f7a 0x25a201cc2010562) (w 0xda4593420199fa 0x153423b87788557 0x46c3c3851d060a 0xac63de83230f12))) (q (q (w 0x1e3c49e816713d5 0xbbe3de87850072 0x13a422d886d0a19 0x99c2ce850a86bf) (w 0xe43c787bd08b6 0x3f43de42678562 0x1bfa200c1810e3a 0x142c03e88ff02a6)) (q (w 0xac43de840108b6 0x1f60c0871d05de 0x1e0443d841b0401 0x99a03ec7bd00fa) (w 0x3f408783530d9a 0x23fc0a581530d3e 0x9241fa8b5d0f02 0x60438e807d06be)))) (q (q (q (w 0x196c15883350f7a 0x46c17780390f1e 0xbbc15887bd0446 0xbbc158822280fb) (w 0x24c3de41818f7a 0x80603e83690562 0xa7422c861904dd 0x1c740c087bd0562)) (q (w 0x9ba0c0c7790402 0x1c743bc829d0986 0x1ef403e818109d6 0x15841388a948303) (w 0x110c39f81810c32 0x1f41f483350f7a 0x289a0c0c0390f1e 0xd4c16889cb15e2))) (q (q (w 0x1e2428e886107c2 0x108c20d89410f02 0x604302840f0c1a 0xbbc03e83a107d2) (w 0x1e1c01c878f0562 0x1ef439f877b0236 0xb4c48040398c5a 0x3162ae80c480fb)) (q (w 0x283426783cd11f9 0xe43bf85c90ef6 0x3d45d9411b8c5a 0x19dc3bc831b031a) (w 0x19b433286c30d12 0x9426880490cde 0x10c427e8343067a 0x12542ac85f3082a))))) (q (q (q (w 0x79c08d835d0bc2 0x110c3bd8af70a5a 0xe43bf89cb0f7a 0x4ce09986548237) (w 0xf3432883ab0679 0x17bc5a64181899e 0x1dfc3c388ef0236 0x1d4053411b8072)) (q (w 0x54c38e86ff014f 0x28344e6814b029e 0x289c440853103ce 0xe2c1cb87890a3a) (w 0xbfc125870306fa 0x10dc4b480dd05a2 0x21ec20d8cfd0876 0x1dfc3bd811b0f02))) (q (w 0x17243de87870072 0x5763de815d0c5a 0xcf41a180490635 0x133c1e684fc831b) (w 0x403 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,1805979735667294212),(4,1040457422434115636),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1335399),(15,59380405968901),(16,1085487370991116421),(17,712789),(21,16980287575),(22,51130982113313),(26,66800826099900788803485832),(27,9003074083391570215053),(28,16980189236),(30,7342691439533838475398),(31,604186074354943536047022768328),(39,4169401061504159506485),(40,14832771124),(42,9076843046387410083975),(46,9076843046387410583703),(48,9076870068535266394286),(49,2271892349728392381528873540091970),(53,16980386007),(57,138003139313814),(59,8892375589155761168519),(62,436895898602676297),(65,1153060609405583580),(66,959348644045176884),(69,1076480171736342663),(70,53332622778385),(73,968386083359547444),(74,711622073747472424),(75,999912927468445831),(76,932336942758092934),(77,1035942826683719814),(78,77380587593330981982404770),(80,1080981018557595760),(81,67),(83,7674566198024459092103),(84,9445872508950864896200),(87,53332622876703),(88,28412966791683175514284073),(92,51682885427219),(93,279806489139381407342678802463),(96,1085485721991249972),(98,1085494519158989007),(99,1466523),(100,14161494171),(112,549710363109187388973622886534),(115,2150187986168168849249794175631432),(118,119989355976491107170377732),(119,65894242622850079749456006),(121,4169419077551936315397),(123,604181237950562666751932489876),(129,74357461301979073706451076),(131,77380587606848380014993628),(133,32040260853933970167242788),(137,4501284810151336230943),(138,1135026966690889852),(141,9335137994158065229876),(146,1139543211977121952),(148,1013431976714698897),(150,14647106643980540108804),(151,8412201745201760739369),(152,131948576776265),(153,13503566162689428013134),(154,97926681115946059326627910),(155,3726625148993387438100),(157,1463706163987136516),(163,127558785703988),(170,8388993063),(174,1139543212178391092),(178,9003056068992658219204),(180,9445746397716005126289),(181,1182075622925584638699248678375628351238979588),(182,9002979499001624297605),(183,9445872500153832145056),(184,218259904036963),(187,1335409),(192,549492486155345988),(195,73753330465034202215948305),(198,98531217821736868141146180),(199,10773348923201055662084),(200,119687825601463185150787625),(202,11544076420),(205,549464995813982215),(210,98531513046213137300832328),(212,10847144907794660253702),(213,134705074331846),(214,141304223629352),(215,609136020754357694537387278535),(223,119989577323913041765015622),(226,1035947774888738918),(227,1806001728584532012),(229,563005482449936425),(231,3726656680789191196708),(232,1153045214095081631),(234,9335115478367811158180),(235,7382458423),(236,14647097636781151133702),(237,77380587606848379209236642),(238,981899631221940264),(246,563012083211083824),(247,80273342496881),(248,9335151512112766689469),(249,123314603001751481291939888),(250,41875631369449486008200255760825352357),(252,508963389050642505),(256,53332488609865),(259,30239925592079),(261,990909029768831124),(264,30240126787606),(265,117658348167263),(267,8855513641600037798089),(268,1884323),(269,7181492262),(271,68723436593188),(273,968382778046144564),(274,441397847418920998),(275,508966136889843753),(278,33853833920188962826453008),(279,76471863510245722227638313),(280,1139543212245262498),(281,72845455265533977341075592),(282,58830650777673),(283,132503634845858),(284,896276805898919977),(285,90713400713236),(289,74357830281905344760897734),(292,119860593524788),(293,8523364151432217395252),(301,9335097462319832662148),(302,83016819294239),(308,508967238280945737),(310,33539064520742),(311,1035879595502919732),(312,574474001627545014367587459234),(313,1040449725517078678),(315,563000534983155748),(316,9445746397715266904224),(326,1153060608197492909),(327,153825908883396691336129239442444383748162),(339,711625372282052660),(341,123160269267102),(346,9076798001587258450003),(347,81917643251765),(349,141297311711368),(351,80273342496835),(352,414377898989232148),(353,1153045213558153375),(355,216060880781411),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(362,6510256159),(368,414377900129812485),(369,119860593524776),(370,72846340956972236735357093),(371,11953940561512800755716),(372,11953940565911115702276),(382,954878033323925636),(383,1026932878649892996),(384,1026937276696404100),(385,1026937276964839556),(394,2150098843603716459575852614696964),(395,12027664488512367419398),(396,12027736546106405347334),(397,12027736550504854511622),(405,122060220784775),(407,309517049787010576661472133124),(408,1035941177416278150),(409,1035945575865442438),(411,32040297805993102333558828),(420,67101286662872519467475079),(421,67627347927078),(423,66498779337650835523969156),(426,67959316887795806112162140191086559278),(432,153825243944818340661019213899207897399302),(433,9335137994716411928752),(435,15053020595190753755202),(437,923326993851793540),(439,1103503968926580886),(440,932334193106534532),(442,262474119626695511910847709250),(443,986377388634980484),(444,563003834994483255),(445,119860593524899),(448,8302021238599640678559),(468,9445746397715938058400),(470,4058707082415199346758),(472,1842030525603495980),(473,62128246087753),(477,8302025738897511932049),(478,8117535783463565844532),(479,307042076882518952194490089516),(482,623994622598536329341751165000),(488,936859236700815495),(496,950370033166598281),(498,2271892347914856037619194541916176),(503,68726859161631),(504,7933059333328192716852),(507,8855468597906242396212),(509,37887318340158361233826155411108429855),(514,633898146344368646007290232863),(516,463924641380319239),(520,77380144641767090962055328),(532,9076843046385531273315),(540,120960574849172),(543,72846304058984888339562548),(544,17614197995914661580137761797780652076),(546,139103322202271),(555,9445746396066402181280),(557,122060220711062),(560,1013428127551529110),(563,123709488152735),(564,2535581007852477043588900915265591),(565,391858252457369607),(566,52232909922324),(568,8389509214),(569,139103322202327),(572,711637466909958196),(574,74357203016031898994720918),(575,8523364151435908382772),(577,999917325514866823),(584,6308732987),(590,1153060609002799277),(592,563012081533165641),(593,37783101282032515427893269),(607,633901470742785174533928747168),(608,633901773564598933446817456290),(610,887284450722586697),(622,2150173131189928875084353894891550),(630,14363033652),(632,954843394345042007),(639,1139490979067232343),(644,62128917176382),(645,1004420928095117364),(650,67627347927110),(655,9003096605238333579460),(658,4612109407376003186714),(665,37782916814587380084842549),(668,1062977070777794724),(669,6510313503),(671,144296340263207871467024375518977994047492),(673,153825244147664717502069400768077677871108),(675,144296673199048180279921125094338419023878),(682,1071984270166769830),(684,55531042119757),(694,8191250673024489439367),(698,7181320242),(699,16980295843),(700,508963388110798895),(701,1013431426489106595),(712,13429734148748914294828),(713,262473514794756239832910438421),(714,13503521126143398363182),(716,16980385844),(722,9076811512392852299977),(723,1135039063399170220),(726,279808000370424893023302664236),(733,1085493418573504675),(734,9445746396616157946057),(735,53331481927712),(736,486445391383535689),(739,131407076245678),(742,609139043474784634827592032327),(743,9445746393866841956512),(747,436899746758778897),(750,69219305189672520399831092),(752,454917444139106381),(775,117111747141780),(776,495452588557656116),(784,37783470270965980770877486),(788,4564081967666118052877509807964262),(796,68726725247036),(797,981902380739707084),(802,1153060608667254972),(804,463909248217432086),(816,1751936540138848260),(817,53332018872340),(818,1769950938648330244),(819,1787965337157812228),(820,121504424476725),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,59380406575172),(825,8191075032088662097983),(828,3252503),(830,3350807),(831,9445746390018014355616),(832,105014904504479),(834,3219749),(835,3252517),(837,490934695480574020),(839,3252519),(840,20771479616315401206964439781539463174),(841,9335178533710396661980),(842,1769972931565568044),(843,8389255239),(844,1783483730447679532),(845,14352044320389790793794),(846,1819512527466643500),(848,9076870067984168173734),(850,14499618272979467206722),(851,8781690632659889864870),(855,8486484173537817460935),(858,3252549),(859,3318085),(860,8032114009534794968867087099314217),(861,623995533130310267332200071364),(863,3252551),(864,3318087),(866,14942340130748496445506),(867,80273342496808),(868,14610298737421724516418),(869,224307217989731),(871,80273342496875),(872,463901001746030614),(875,121504424476732),(876,1026900988382969956),(877,900800198816596040),(878,954843394345042004),(879,1134987379439861884),(880,1080944183911415920),(886,963850593599782998),(889,80273342496822),(890,1035908187637710950),(891,1008886589873487968),(892,508963388110741521),(893,486444288650321940),(897,80273342496820),(898,46733271162933),(902,103909553528885),(904,68725315878991),(905,562979093835259945),(908,557140423225622190197937512503),(912,1108007568822427798),(913,711649014467035166),(921,7382786110),(924,1031445275242807497),(926,1153060607123661005),(930,9076811512392852299911),(931,69218862368708617372147772),(932,563003286044188752),(935,54168272163193785303233014398313930824),(936,1031441426750668948),(938,74357793388417197140459718),(945,454900949786730537),(953,67627549253702),(958,1085494518890438791),(966,22542538678277),(969,1010196854899879905402200621122),(970,76472860084835697019748486),(978,807167736395659413864101257225),(981,9003056068993060733060),(982,2150098844208105591415719610859524),(984,2150098844208105591415721020260358),(986,14363033654),(988,139103254085719),(989,1044962120633180246),(990,16980295732),(991,1044961021792911492),(992,47832447229983),(993,262470492295739760873408970758),(994,4612194984565687418948),(995,117107988676648),(1006,463926289976598566),(1021,16617074155171688346047988177509171206),(1027,3800452665382795665449),(1032,382836208453361669),(1036,88255274414892394825711620),(1040,508963389050380329),(1042,67077793480751),(1044,463922444504809545),(1045,463924093772251215),(1046,8389378110),(1047,68725785419807),(1049,74356870735914802328141919),(1050,6308913214),(1051,117111142457365),(1052,68725986746399),(1053,1393962651480798132308912580990778860707987500),(1054,51681207705622),(1055,1013432525395492894),(1056,1139543212379906212),(1057,34088551882774),(1058,131956831281204),(1059,67077793103919),(1060,8389361724),(1061,563012082942648386),(1062,9002970490153102114949),(1064,8744711522236567945300),(1065,16040042558),(1066,139100905914530),(1067,60480052568134),(1068,67626274054214),(1069,10805313566),(1070,999917328266281095),(1071,29140078370836),(1073,1108009217821393055),(1074,65894316409826377138217092),(1075,1139531666433941652),(1076,9003024534998502449353),(1077,8389509182),(1078,999917328266420359),(1079,51132458672198),(1080,25994340227052891329839108),(1081,30240126828564),(1082,9445818456959310438560),(1083,64380760693730304969900069),(1084,9445872508951536042172),(1086,262470492037476332793191841836),(1087,1062977070777933987),(1090,62129319952446),(1091,1044947826982305928),(1092,9076766473647195152519),(1093,10805313588),(1094,116559037857876),(1095,117658549485654),(1096,9076811514592211124359),(1097,1031448024156020871),(1098,1098995421161267333),(1099,1139543212245418147),(1100,1744497695670285838739836405719046),(1101,9335052421375286984858),(1103,102266460979345),(1104,2150170653798176453410861072367660),(1105,118207634505758),(1106,1040445326731427912),(1107,32989040254996),(1108,153825576576395270133776838970697438535746),(1109,8389492796),(1111,454896551270432809),(1112,77380587570812985120686244),(1113,68723033915428),(1114,53332153090118),(1115,119989687954832939647385604),(1116,2271904730338006202848682145497134),(1117,4612140932571314167849),(1118,32039670540121858879045636),(1119,463926290647785513),(1120,626470506219228777598032273553),(1121,495452588758982663),(1122,32989040255012),(1124,4612194984565687156772),(1126,76473561146694288360972489),(1127,50583239294995),(1128,34088551882790),(1129,463926291520200745),(1130,486444291267928132),(1131,454892702644117542),(1132,309519165997544756919495245870),(1133,8389492828),(1134,76473634987712128990462130),(1135,87421308928052),(1136,53332018872373),(1137,486444289657053225),(1138,1153025970023956541),(1139,1080989263283986486),(1140,50583239565331),(1141,454914145604223049),(1142,414377898519330836),(1143,1026930671908069428),(1144,563017029805252677),(1145,508960089106333704),(1146,125908377215123),(1147,67103020836979225140650134),(1148,563003285440069692),(1149,443746983879400091072975632908191170854953),(1151,53332622876704),(1154,30240126844950),(1155,1098995421160382485),(1156,391851654179504150),(1157,1080950779504222263),(1158,47833453846550),(1159,67074370428967),(1160,1108005919286091926),(1161,563000534983155732),(1162,633894821650777291323883446432),(1163,1031445275242299525),(1164,117654254510120),(1166,1040455223410835663),(1167,83016819294246),(1168,8302021239699487768724),(1169,68725181423666),(1170,53332622934047),(1171,1108007568553975958),(1172,563017031214342189),(1174,262469584900308693211339366420),(1175,8302025743298779676831),(1176,8117526714682196795433),(1177,1098996520874180756),(1178,8389304373),(1179,9445818456958840709280),(1180,563009333827960868),(1181,1013432525396369460),(1182,1157564199972110388),(1184,9076883578784056991945),(1185,67077793439838),(1186,69521647356559219467255944),(1187,68725986893841),(1188,1108009218089869510),(1189,508960089106317320),(1190,9003042553245503996109),(1191,33551491928950896100589612),(1192,8389304380),(1193,14905446627756126617644),(1194,495452588557656105),(1195,508963387439767593),(1196,68725315657759),(1197,16106971203),(1198,62129655570480),(1199,9445872500153832251552),(1200,1153045213624926303),(1201,9445746393866908729503),(1202,9445818456958974943392),(1203,48362493268556455063363593),(1204,1098999269653364869),(1205,11953940565911451246596),(1206,508946894630821896),(1207,68726725238869),(1208,1108009218089869462),(1209,34564065997196172432881237820873687172),(1210,9445872513900143747260),(1211,1080990368634101844),(1212,490925348289396781),(1214,69219231389185426411004063),(1215,8892371098751414640836),(1216,29140346839060),(1217,15053034108739421585474),(1218,1013430327111630998),(1219,8892371100950437871782),(1221,563003285440143392),(1223,72845455197979432235106439),(1225,8560329696077853819015),(1226,508966136420106257),(1228,262472608284849956900372332588),(1229,1108003719927611539),(1230,2150190453584585897409895756611588),(1231,9445872500154369015956),(1232,8043748802220925706402),(1233,68725181661237),(1234,532376483951850966704941203551),(1236,9002970490149545255045),(1237,9261364533069014925476),(1238,1013429776953188487),(1239,9298185943824139460677),(1240,68725315715103),(1241,954849988058800183),(1243,6510305342),(1244,123314603042287727034376258),(1245,1031448024021835924),(1247,4442283510990026350577335271522436),(1249,118207634505780),(1250,633901768398830479986183807017),(1251,307042076661112988414421516332),(1252,47832917008403),(1253,53332421550148),(1254,6510305312),(1255,53332421550112),(1257,6308716599),(1258,139103723847767),(1259,62129655119919),(1261,980482667179571930519185145888),(1262,463924642386993193),(1263,60479649538079),(1264,7674777890300112208007),(1265,7933032307332180639879),(1266,144296340892054183090584161619844576378884),(1268,391843407506776071),(1269,77380587593328783898443828),(1271,6308716575),(1272,7584178256),(1273,563012082741321796),(1276,8389484636),(1278,968387732626989206),(1280,68725651243067),(1281,8389361723),(1282,68727060791341),(1283,68727060865116),(1284,8187682863),(1286,307042983687519092713074475052),(1287,2271892346101135253289826121170960),(1288,1040453574143418569),(1290,7181475876),(1291,110621214004751793209720878),(1292,247725470584791078),(1293,68726255427661),(1295,59380540940324),(1296,463924644064911433),(1298,454917440850272261),(1299,59380540940356),(1301,12396716470724299653136),(1302,141295566585910),(1304,1031445275377049801),(1306,876638),(1309,16912310364),(1310,1071983720276877513),(1315,563009333827764284),(1316,436892599463755784),(1317,108312969494662),(1318,139104395993301),(1319,490917101146767368),(1321,1040449725718405270),(1322,14966300734),(1323,12818792542),(1328,118207567093831),(1329,118203875909655),(1333,7382483003),(1334,124801348304932),(1336,454893802491289620),(1337,2271899778577775274351287710793772),(1338,2271899778577775274351287710793789),(1339,277332120402588641210264829996),(1341,981902380337037398),(1342,7859249836836194402440),(1343,50583642480708),(1345,9445818437715709124753),(1347,138553499295951),(1348,1085493418036633764),(1349,77380587633871627650302125),(1350,108306794856456),(1351,1008928926910283980),(1352,14942340134597927993410),(1353,14610298741271156064322),(1359,1080983771162443888),(1360,1040453574143320214),(1361,633901773527669425848631042248),(1362,70126110207819738898301060),(1364,9076843046387410583686),(1365,8560293666731079549064),(1366,1044949476249747589),(1367,70126110207823587592184006),(1368,7674750867053080666247),(1369,8523395679379461947524),(1371,15089670863666976956420),(1372,1067478469435760772),(1374,463904850171019311),(1377,88255311515560969450618884),(1380,9445746389468392456351),(1381,76473782561672966145056988),(1383,9445872513900143747292),(1384,74357461319984126634999870),(1385,86867928932392),(1386,8389402677),(1387,508960090515644448),(1389,609136020496080754009288392838),(1390,138544773840936),(1391,2150098843603716500108249126813702),(1392,30225949719762040749342724),(1395,9003096605238333579428),(1396,1108003720128938134),(1401,10810269458237556883522),(1402,1098999269787607236),(1405,9445872506202488479932),(1407,454914145604149268),(1408,9445818456959444656288),(1410,936859236700815493),(1411,549493036112338997),(1412,8781695141207319584934),(1413,9335137994716412084412),(1415,5704802357),(1416,1008928926910234782),(1418,8389402684),(1419,9445818456959444811977),(1421,633901772974235567993786728488),(1423,1013431976714305617),(1424,75321446023236),(1428,77379554422519023688474774),(1429,1040449725517054102),(1433,140752589668560),(1434,1031441426750709908),(1435,9445872513900345131181),(1437,1139534415078768788),(1440,1108003719927685270),(1442,1098995421161300116),(1443,68727060881502),(1445,1108007568553951367),(1447,122060220711047),(1448,999917328669073543),(1449,609139043437913678975786860679),(1450,68725181440053),(1454,1139528917520589001),(1455,30239925461014),(1456,121510061416542),(1457,8560329692229227577479),(1458,139103322226908),(1459,1153045214430617760),(1460,138003609215111),(1461,1013428127148531847),(1462,68723168157716),(1463,7822140145666400256132),(1464,7932991746893087694879),(1465,8302034753246612496544),(1467,68727060881470),(1468,1031445275242733716),(1469,589329584920792349826102902918),(1470,454892702778163205),(1471,8302025738900263403679),(1472,2292187139941215088357867306467372),(1473,6308945987),(1474,262470492037476332793527459884),(1475,127008023060627),(1477,15089819494550180372486),(1478,2535563671855448907461402672087084),(1479,170161456337575601869779096912309474443270),(1480,1098995421161226387),(1481,563017029805056045),(1482,436900845800644625),(1484,563000534513369133),(1485,391858251249369095),(1486,277331515939669825596911108140),(1487,77380144848956866029813934),(1488,8560329705974398500998),(1489,1031442526463664276),(1491,9335178535359059173437),(1492,490936345016475718),(1495,122603734704231),(1496,68726859505751),(1499,549493036716564530),(1501,53332488675408),(1502,563017030140862524),(1503,1153060606586691772),(1504,995412079304810661),(1507,54432000286740),(1508,14228299911),(1509,508962288800735305),(1510,47832447107091),(1511,563017029335531597),(1513,508960090515644447),(1514,5838921759),(1515,86871083065377),(1518,62127776063527),(1519,62128715882575),(1520,2515298598550835422096582739853378),(1521,84023517582450822507380754),(1522,549710364806472495737670254724),(1523,122060220211335),(1524,508967235126427693),(1525,1040455223679312073),(1527,17614319690372888063741565640496234533),(1528,262472003526792244406432153644),(1530,140752589652175),(1531,53332622811168),(1532,9445872513900546457788),(1533,56630687752199),(1534,423386199231815687),(1535,9298059812248247607377),(1537,2028404386586195586886435954900998),(1539,508967237542551600),(1540,1008926177124515936),(1542,495452587550883862),(1543,454892702778335252),(1544,140752589652176),(1545,67077793480783),(1547,47834259382345),(1550,1067476821644779680),(1552,120960574890117),(1553,8117526773515532419205),(1555,56631426015279),(1556,1744450652739608897727085804568580),(1557,51681207705638),(1559,81922005327925),(1562,1139534415213011140),(1564,463904850171043881),(1566,463918595744276548),(1567,53332488618001),(1568,17614340000011127101951973209923690502),(1569,1139534415213011077),(1570,2150190454793806905467598824349700),(1571,30239120154646),(1572,463901001410486280),(1573,9445872513900345131069),(1575,3394583752918373408805),(1577,20771439051508284711458845205685714988),(1578,51683154124870),(1579,55531914371117),(1581,508960090515742793),(1583,1472713363241877508),(1584,3800484189480675614761),(1586,463922442826866729),(1588,486445391383273513),(1589,123705862979614),(1591,279807395833728110513388732462),(1592,1035941177416278159),(1593,454910297112125460),(1594,12684927108),(1595,454910297112125493),(1598,981897982156275784),(1599,67077122302031),(1600,563005484866117705),(1601,56630956449865),(1604,414377900465692699),(1605,62128782958640),(1606,283753167957860360),(1608,5192923329041194570895913798467746),(1609,68726725271643),(1610,68726724976693),(1611,20771378196846996932004104412875571244),(1612,2150175606465544500002193808932908),(1614,2150158270771006118243477641109550),(1615,508967236401504301),(1616,62129789599789),(1617,119989097659022580941733892),(1618,436895898468458528),(1619,65894242622850078675615876),(1620,563017031214809165),(1621,52232104517700),(1622,4169401049959085973511),(1624,103913848496181),(1625,262463237818372264576912883718),(1626,990909025943101573),(1627,604184865318429932429323190405),(1628,328789163828887559),(1630,1076416940488450089),(1631,153825243944835673332837173212984465571846),(1632,463901001746030623),(1634,109956867620885),(1635,9445872500154771439775),(1637,633901773675297423283573186764),(1641,1139532216055480360),(1643,9445818437715709255840),(1644,436900846740561952),(1645,727939572700690847966047551493),(1646,67103020796430335752716433),(1647,68009715161141307633746065),(1648,9335065932723455115348),(1649,1040457422299799716),(1650,512564606734553706001419346056),(1653,50583642497050),(1654,1819512527668027438),(1655,1026935627428962436),(1656,32989308690452),(1658,32038969464754120205443078),(1659,1031444175731146949),(1660,14315123807345938309124),(1661,17614035657403322253988199937570127876),(1662,1139532216055480372),(1664,6107619350),(1665,30240126918697),(1666,10323037389272427687878280149466233856450237865988),(1668,1153060607929000143),(1670,454896551404675113),(1672,55528894382085),(1674,139102919499972),(1676,77380144857966263838302384),(1679,887268506998317097),(1681,67703388065124793725558820),(1687,9445818456958437687455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144a043c1f7010d 0x2caa0fbc51700a2 0x12044d04267865a 0xef44cd89270196) (w 0x17dc21c82eb0e7e 0xac620d843b0bfe 0x130c175850b054d 0xfc43c4845b06a6)) (q (w 0x1de403c847f01fe 0x1dfc20d8007064a 0xe452a8790854f 0xe4416879085df) (w 0x12a44d08352865b 0x1cfc61082f300a2 0x116c49089a086bf 0xd7c38189c301ba))) (q (q (w 0xef41b7435f8e7e 0x1e141af84af10d2 0xbbc20d832d09a2 0x51c3c2432d853a) (w 0x319422d84d1069a 0xcb403f875d1386 0xa741778a110f12 0x7dc15c897285df)) (q (w 0x32c08e81cd1116 0x4e4279870301ba 0xcb606f89a88573 0x7dc1a6c2af0291) (w 0xcb415c871d02b6 0x26c1b483730782 0x17dc30386190662 0x26e20d845b08ba)))) (q (q (q (w 0x1e1c425865f0f1d 0xcc0fb87910ea2 0x270c08481051886 0x106c3c5877b0136) (w 0x270c0828cb48067 0x42606f8cb48137 0x2cec3c8882f0ef1 0x12bc084870301ba)) (q (w 0x137c27282490e3a 0x106c01984c309c6 0x17742b381468067 0x2f9c133898509c6) (w 0x106c01980ff00ae 0x1dfc1ed85d68067 0x1fc38e84870dfe 0x270c07e809b00f6))) (q (q (w 0x26e243853a80af 0x1c0c06e8a8d0879 0x13ac0498be7060a 0x33f425a877f065a) (w 0x19420d80390c2a 0x2e4438141098e3a 0x17dc19f832d05a2 0x24c5f3845d060a)) (q (w 0x51e032841b0a16 0x45c09f82370155 0x183c2e580cb0f1e 0x130c06e847109fa) (w 0x1d403d8be50e06 0xe6c4a386ff02b2 0xcd446d814706d2 0x144243841b0e7e))))) (q (q (q (q (w 0x4243c880570e3a 0x24c2fb8b448157 0x14742a683051336 0x23d406e81a10f0e) (w 0x9cc3ae87030f12 0x2ac3bf82a700fe 0x1de402b841b0e3a 0x37415880938136)) (q (w 0x1dfc153807f0e06 0x117c182833e8213 0x10ec21c85f705a2 0x1c0c06e8093022f) (w 0x24e08480650836 0x2f9c37f84c31729 0x141209fc10900ea 0xf6c0a8845d0986))) (q (q (w 0x1ec19686ff0bee 0x106c084813f0126 0x1e417787788127 0x24e04987850066) (w 0x38438180bf0879 0x20403f83470bee 0x218c272815b00f2 0x1c7420d803308ce)) (q (w 0x106c08b40818126 0x1e1408480ab021a 0x20603280930102 0x15c03f80330f09) (w 0x1e1a019c0811386 0xa2400486350b1e 0x91c0d083150f12 0x98413285ed048a)))) (q (q (q (w 0xa743bc878b0ef6 0x1c743bc801b0eba 0x6e07189c301fa 0x310c4b4809b0f09) (w 0x106c00d87910c2a 0x6e07e871d1386 0x195c1fd800904dd 0x20b432a86230bd2)) (q (w 0x2b2a02bc779053a 0x12c461a84051572 0x15c3c2893d1886 0x1e4430d80390c2a) (w 0xa742e4882d0caa 0x25340ae40578ef2 0x263a040c615096a 0x251c27e86ff0796))) (q (q (w 0x374042849f054e 0x2043c88159021e 0x142c27584e50f0a 0x106c26180570e3a) (w 0x19ca040c01b0066 0x17c4381825f00b6 0x43c2a680df01ba 0xc143ae81590342)) (q (w 0x1e2422d87790066 0x106c040845d0c32 0x134406040818036 0x15e040871d00ae) (w 0x21144108a6112a9 0x212c3c380090f12 0x6c3c5877b0eba 0x263bc80570f1e)))))) (q (q (q (q (q (w 0x2f4a040c61908b9 0x8e4117408589a2 0x1de41258789108a 0x56408780df01ba) (w 0x1e14042871d0eba 0x6c019841b00d6 0xe43bf80570f1e 0x922004c0090f22)) (q (w 0x309c329401b895e 0x83424882a08067 0x1ab430e865508e2 0x197c49b40578d8a) (w 0x10dc01e8484810b 0x6e254801a807b 0xb642c0867118e5 0x17a420486908127))) (q (q (w 0x229c06786370c7a 0x336204dc287047e 0x10641b040ab8996 0xdc1cf40c1882e) (w 0x1f3401587ae806f 0x5dc420875881c3 0x1b82084c75b02e6 0x5dc3ac411783de)) (q (w 0x51e25288da827f 0x191a0aec42111b9 0x8c3b4422f896a 0x1f8211cc767046f) (w 0xda125c7d11246 0xe6c1ce83970722 0x9be16c88d484cb 0xa9e209848f0a49)))) (q (q (q (w 0xac606e80df06e1 0xae625484af05c5 0x2422177c3f506b5 0x2102023c049008e) (w 0xcb62cb851f1782 0x7e16e801f0685 0x7521a3c5f308d5 0x5e40b985970ac6)) (q (w 0x1a2a0b9c1770eb2 0x21bc33688db05ae 0x5de2db894f0d3a 0xe9c2c882dd0679) (w 0x5e62b886c50766 0x1a740bc835d18a5 0x5e62b883b10dce 0x1b141d3801f0269))) (q (q (w 0x19b40bc88db10de 0x20b414d869d0d6e 0x15c4078844702ee 0x7e20c80230146) (w 0x21bc46d83831751 0x5e6106847082ef 0x225c09f41d5905a 0xb762dd813e85af)) (q (w 0x23321afc4b119c1 0x57c66f436f8c26 0x90e2ae8242872f 0x8ba1cec4211121) (w 0x196c04e422f8c2a 0x7c630981f0813b 0xefa0edc65b03b5 0x1864081439f8ade))))) (q (q (q (q (w 0xef62b88a768207 0x41a1dfc65b0981 0xdec31441078cb6 0x9c60ba827087b7) (w 0x3b20e7c2d9039d 0x185c0b240ed9706 0xfc6051889882cb 0x2ea02bca3500ad)) (q (w 0x211c34e40bb942a 0x59c58043f58d8a 0x27e42c943fb8cbe 0x39a200c42b085a) (w 0x11ec0a240e7946a 0x108e0068116880b 0xdd62ba83750be9 0x6dc0f181e11155))) (q (q (w 0x79c462417f82fe 0xd5222ac2851156 0x22aa1aac3670c3a 0xbb41ed446b8512) (w 0x15044bf80c517d6 0xf4c65240c58b92 0x6de50c81b688ef 0x8342e583a70779)) (q (w 0x20b423884fd129e 0x165c4d5897488ff 0x2bea240c6130cb6 0x9e44b144898cb2) (w 0xac3f4427989ca 0xfcc19844b98046 0xda42878b6908b2 0x11c225dc60b0c02)))) (q (q (q (w 0x1d9a260c3a7074a 0x153a27bc7770056 0xcfa102c205041a 0xea227cc34112d6) (w 0x6bc0d543a989c2 0x13ee0d08648835f 0x142e20e84a90e71 0x73a286c29d0e6d)) (q (w 0x114023451b8932 0x231467a8872808f 0x13a402e84628acf 0x7d202ec4210c32) (w 0x185c2908ce305e2 0x104c20a87c283eb 0x20f22b8c431085a 0x12643f8457d853a))) (q (q (w 0x2e1433e8be28b27 0x17cc209841506ce 0x168e00487808b3b 0x16e62c78c571155) (w 0x33ac28081231091 0x7522ddc4cb0916 0xec29e45c38996 0x171600487bc8077)) (q (w 0x10a22ccc5990f21 0x6cc3c485310c32 0x23ea214c1970342 0x22f435f82250b5a) (w 0x149c60383ab0d92 0x160c2c2851b036a 0x272c221877b0f16 0xc14214806901e6))))))) (q (q (q (q (q (q (w 0x1e144a583d9067a 0x1de43bf82d90b32 0x1e4401c856b0f7a 0x22a2079c5c90a46) (w 0x1e1407988d50b82 0x110c3bd878b0b32 0xe43bf82d90f7a 0x1e443de85a30f22)) (q (w 0x1dec3c5884a81e7 0x152a079c0f3044b 0x29221d5c5af033a 0x24341304429860e) (w 0xbe617c84388a37 0x14e20d7c5fd035d 0xdcc25b4531871e 0x17c44ee437386d2))) (q (q (w 0xd9c2c8896e896f 0x185c57345858dce 0x16b642587868b47 0x59429a83990d75) (w 0x1ef4276861705e2 0xb9617281948b5f 0x2ec2282c3cd0a09 0xe0c31945d7908a)) (q (w 0x10422eec49b09fa 0x6c5b944118cb6 0xf4c2ce45df8492 0x22c4168842b0686) (w 0x31240dc81df02f6 0x99412441df8342 0x1bfc0478ce5014a 0x1a040ef806500de)))) (q (q (q (w 0x1e2c39f871d01fa 0x1e043ae87790ef6 0x184c01c877f0886 0x1344632408f851a) (w 0x126463f808f053a 0x182430d86270f12 0x21e456781f103b6 0x46c30985970462)) (q (w 0x1d743c087790e7e 0x13445ca408f8cb6 0x5640b1871d0dfe 0x1e34068887083bf) (w 0x230c0d08571181a 0xcb42d4878913be 0x165c11882010bc6 0x46c24380510c26))) (q (q (w 0x196c3bf81df011e 0x1dec3c5873f0072 0x110c3ae87810ef2 0x29cc2ce88ea811f) (w 0x15342f78bce8237 0xc8c3c481a1129e 0x21ac32a8223060a 0x18743bc877b136e)) (q (w 0xc8c4aa878883bf 0x1de4111864f060a 0x54c26083e283e3 0x7c42ee88ff09fa) (w 0x77c14d86950da6 0x7a43c5877f1406 0x125c30e86370c66 0x14920efc7790f02))))) (q (q (q (q (w 0x23fc08d859d0246 0x18cc0f488390bba 0x125c100861d0c6e 0xb4c09584308247) (w 0x46c24b81f19316 0x77c1008123098e 0x110c2e4877b0f16 0x18cc0f487791072)) (q (w 0x1e1424b861d0c6e 0x1d7404787910f02 0xb9a047c4ed0f0a 0x10545f1411b804e) (w 0x1a44f241238be6 0x15c416982db033e 0x1de43bd878b0862 0x67c034881883bf))) (q (q (w 0x1de43bd86870cce 0xa5412282748447 0x88c35c82498c4a 0x4ac06880d70242) (w 0x80427e84c703be 0x1de43bd878b0932 0x1d743c083d901e6 0x486047878f0f0a)) (q (w 0x416d831b06c1 0x48c1ba82470446 0x2f842d5864f0c96 0x133c24b86790d7e) (w 0x11dc28389db09a2 0xf640908ad7139e 0x3cc3bc877b0f16 0x23c3c787810046)))) (q (q (q (w 0x2662090c75d0f0a 0x1624238829b1952 0x75c24b861d11b6 0xe41fb879110d6) (w 0x1dec3c581210efe 0x1e1c27687810ef2 0x1e14047878f01e6 0x162411340398eba)) (q (w 0x1b405c813a811f 0x10a42648135008e 0x157c0fa4047860e 0x157c29085ae8243) (w 0x22e40d087dc826b 0x127c5dd413b970a 0x1e2c079813b074e 0x20b45d885c30ef6))) (q (q (w 0x243c184cb0bba 0x1e22079c61d0ef2 0x1c4463f840f087e 0x4ee00487830c3a) (w 0x6845fd817f0cdd 0x4ec5c288b906ce 0x2ec42e1877b0f1e 0x132c2ee882d0172)) (q (w 0x3cc3c382f10c3a 0x1de400487830b76 0x175a09dc75d0f16 0x1e1c09d85c9026a) (w 0x243c185bb01e6 0x23c5c240f38eba 0x11a09ac3d90b62 0x17bc228801f0b72)))))) (q (q (q (q (q (w 0x22e460b8307079a 0x3cc3bf8135100e 0x16ec41689d30bba 0x1e0c26585c31762) (w 0x1dec3c580090c3a 0x10943ae87850ef2 0xe42e287910072 0x1ef432c89ea803f)) (q (w 0x139423c4039803e 0x1e0a079c783008f 0x24042883f17aa 0x222c32f81f70ef2) (w 0x3ca09ac01f09e6 0x1de409a87810046 0x1e4432f81f70986 0x7c279888b0072))) (q (q (w 0x135425083f48073 0x20b4140828909b6 0x1dec3c5877f1092 0x129430e80390f1e) (w 0x7a079c779053a 0x4d63c887bd00d6 0x1c740cb80e3188d 0x1de423386a708b6)) (q (w 0x11a09dc5a9003e 0x7c3bc813b0986 0x8943c74047826a 0x124c502413b8072) (w 0x17d409d86cb0762 0xd5420b844d04b2 0x24ec41689d306fa 0x18743bd878b0986)))) (q (q (q (w 0x7c2d885b30a82 0x1e0c3bc89590e3a 0x4d401c878f008e 0x1bfc044834c82ff) (w 0x1d74090877f030e 0x8c3c086170c5a 0x256438e816103ee 0x4d401c878f0ef2)) (q (w 0x37c15d41df803e 0xabc1cb407b80f6 0x37420f843b0036 0x1ee00f807b0e06) (w 0x1d7409081870efd 0x18b40ef807b0dfe 0x7dc01187810c2e 0x1de44ac871d02c2))) (q (q (w 0x7c09a80390f1e 0xf2404c855a80f7 0x10f4028801b0c0a 0x3ec06f82fb0872) (w 0x1c742d4807b11be 0x4d43bc817f12b2 0x1e0c01187810c2e 0x16b4290801f008e)) (q (w 0x1e3c09a877b0f16 0x119c27640478072 0xa7438e8051884a 0x11c09a801f10d6) (w 0x1624235407b8ef2 0x1e04004878317e2 0xa6c238807b0133 0x11c4358ca9052a))))) (q (q (q (q (w 0x1e3c3bc877b0f16 0x11e09a861d0072 0x1ee3bd878b0131 0xa6c14a861d1952) (w 0x21143c7847110d6 0x1c7402887790072 0x11c422886b053a 0x4d401c801f0ef2)) (q (w 0x177c28585ac808f 0x1e3c3bd878b063e 0x14600f80470072 0x111c122813b06e9) (w 0x1dfc0bb851b06aa 0x26c438e816100a2 0x1e2c3c184ed09a6 0x11c182801f0ef6))) (q (q (w 0x16c42d9861d0a82 0x130c01c878f0ef2 0x3f40874051905a 0xd04032815b0133) (w 0x25bc23685cb019a 0x1dec3c5813909ba 0x1e3c2d8801f09e6 0x5dc221882d0072)) (q (w 0x11c18280090f02 0x484079871c8243 0x2419187810efe 0x2122028c04700a2) (w 0x2e3420982a71912 0x1dec3c5858911b2 0xe43c785b10b66 0x31543c140f3828e)))) (q (q (q (w 0x3cc3c083550012 0xc143bd878b02ee 0x1e3c2d885b3008e 0x4ec3c340098072) (w 0x6c225840f0e72 0xc8c18f878309da 0xc1400f80090efe 0x1443278295008e)) (q (w 0x1ec23840098ef2 0x1d7200dc0390f1e 0x9c06886990446 0x11b453f8c810b12) (w 0x11c43c5848f12de 0x109427683230efe 0xa5414d801b008e 0x1de430e8ca910d6))) (q (q (w 0x14600480390f1e 0x26408185fd0075 0x1c740b0873f10c6 0x304c2bf86190986) (w 0x13041a0806505a2 0x32ac4778521060a 0x13cc011805109ba 0x1dec14e878b003e)) (q (w 0x13b4191877f08e2 0xa5414d801b084a 0x1de430e8ca910d6 0x11c00480390f1e) (w 0x1842004c01f0b32 0x1e244228047060a 0x263bc80390012 0x120c07e88f70661)))))))) (q (q (q (q (q (q (q (w 0x7e1e08c708037 0x194414183a71709 0x104c1bf88a7106a 0x36447084310bd6) (w 0x25a01cc49909fa 0x2941c88407076e 0xee0448075015a 0x29ea023c199036d)) (q (w 0x1902028c95f198e 0x8c41b14075877e 0x36409287e280f7 0x1e6c13d88a70113) (w 0xa4461c87f6812f 0x2c2c24482bd065a 0x184c2cb823100f6 0x1ee04b879b0e9a))) (q (q (w 0x1ec3fa8089181d 0x1ee3cd823f0ed2 0x22625584b314f5 0x4a04bc38511e1) (w 0x27a204cc39d0e8a 0x127c2c940a5868e 0xac01187e6815b 0x3ce100857081a3)) (q (w 0x40e41a8bdf1709 0x238a090c7731285 0x12bc17c41358b02 0x51e07f82668277) (w 0x5fe3ff80230fe1 0x2e7a0dbc2d111a5 0xab434082a50b36 0x7d614d8abc83bf)))) (q (q (q (w 0x7de01580230fdd 0x2382111c27f1401 0x204a112c459081e 0x89e5d187751a1a) (w 0x22ea122cb15104d 0x347c21c4259890e 0x912132c4870c62 0x45a122c827050e)) (q (w 0x9d65c3832307a2 0x3f426189250e69 0x18641918273044a 0x896470840f0932) (w 0x7d467684090cd9 0x105411280291036 0x21cc45384310bde 0x207c06c849911c2))) (q (q (w 0x7dc3fe823f0f92 0x3f4485884283eb 0x5b408b422581c6 0x5b607f80f90142) (w 0x204c16888d30ee9 0x294c40d8ba31266 0x2e9c453428d82da 0xbc421a8813144e)) (q (w 0x33440d861505a2 0xd4c1db8a9e854f 0x116c03982a71a2a 0xa340508079064a) (w 0x18545ae816d14a6 0x7dc3fe81f50fde 0x1fba0fac7df048a 0x89a122c4a916aa))))) (q (q (q (q (w 0xa1c5aa87ef0142 0x20240358325104e 0xa3615b8438844f 0xa1c1228381068a) (w 0xa9e36b8b7e848b 0xbac14642ad82ce 0x9141568a9f095e 0x18744ac8735050e)) (q (w 0x209c01187ef02ce 0x202411387fd03ee 0x30c07d8116844f 0xd3c2fc810f090a) (w 0x107409f8c2f01ee 0x6ac0b640f79842 0x25643fe898502db 0x144441380f70e6a))) (q (q (w 0x3de254816716ca 0x7dc122c959104d 0x138426f87350ffa 0x97439a40f781ee) (w 0x8c3fe8467130a 0x3de11f80f70fde 0x1cd4413822516e1 0x8c3fe806b08ce)) (q (w 0x9120fbc809044e 0x2d9c3fe87350962 0x2dfa112c5cf0586 0x91641381670cd2) (w 0x1ff4271816d08c1 0x1874122873512b2 0x59c112865d104e 0x10e403c80a082db)))) (q (q (q (w 0xfcc25782eb06a6 0x7dc3f7816d153e 0x7d4404822701ee 0x12bc10540a18fbe) (w 0x1e9c050800881ef 0x15841918aac8143 0xc7427183c882db 0x7de14388aa83eb)) (q (w 0x24d43f1420b8afe 0x89e1438008844b 0x1eea122c48711b5 0x79c12b425d8ac2) (w 0x21f2146c2851156 0x11fa156c297053e 0xa042dd88db0bba 0x127c30e88490512))) (q (q (w 0xbe01783708513 0x1fca16dc4b90fed 0x3443fa42f98f72 0x1a5435482a081a3) (w 0x1e6218fc82d060f 0x3341324331926a 0x9960c289390df6 0x24c21a2c9350ecd)) (q (w 0xf0c2aa425984b2 0xd3e2c088c8868f 0x11421b0c5810f89 0x325a187c0f1061e) (w 0x12c1f843639252 0xe1611f826104be 0xd8404984270a65 0x3fc08b40938b02)))))) (q (q (q (q (q (w 0x12c4551851886c3 0xd861b08ab28723 0x42a1cbc0cd181d 0x3e4559410b830a) (w 0x3f44fe436186c2 0x291c43b834e873b 0x55c053434f8b02 0xe9e02a8992814f)) (q (w 0xf063b282d90ecd 0xfcc1f389ad01dd 0xc9c02a835681df 0xc9e0068ca680ab) (w 0xf2600b80130845 0xc9a1e8c6270c75 0x133c27e43278026 0x12b425a83c887c7))) (q (q (w 0xfd60b0827887e3 0x25a424280bf0591 0xfcc1e440bf886e 0x101e34d8cf887ef) (w 0x108e14289790c69 0x10ea214c4df05c5 0x189c2568615007a 0xa06140894e807b)) (q (w 0xea40428d2f05c5 0x10da21fc71b18d6 0x11ae15c844799ee 0x332a23cc56d0665) (w 0x1b2223fc4ad06da 0x2e6c3338c030b1a 0x17ac30f80cf01aa 0x2e6431b88a70c72)))) (q (q (q (w 0x2162241c23f050e 0xa1c24186370746 0x1dc43b084fd0012 0x2f5421f43a3893e) (w 0x197c3b480230ece 0x130c56e44838ebe 0xa7428b85191636 0x197c1ff81d10e36)) (q (w 0x12260b3875f0906 0x197c244816712c9 0x54450744838906 0x126428084fd0856) (w 0xa744db883502a3 0xe7438d84d10ebe 0x1d840118769063a 0x1dac2e483350ee2))) (q (q (w 0x22244c3a10906 0x1d7c32188671962 0x186c0d686150ed2 0x20b432a877709ee) (w 0x1d7a247c7670b92 0x121c24784b9853a 0x2494241876b09a2 0x123e241876b09a2)) (q (w 0xc741ce44c98912 0x246414484f689db 0x132438d84ed0ed2 0x120c3b587610912) (w 0x2e1c07f86c68913 0x158458444c994a6 0x1dbc2da81508a37 0x30ac2d481970a36))))) (q (q (q (q (w 0xa744ef89b7106a 0x134424782370ebe 0x172419a87710ec2 0x1d720a8c4830ed6) (w 0x1dc43b0875f0072 0x1496241876b091f 0x1a9433280d705c1 0x35e20a81230cee)) (q (w 0x69c06b8b070eb9 0x1d842a284990ebe 0x16d422181510ee2 0x193c241876b098e) (w 0x1d7206bc5250c96 0x35c0d3c75f11a2 0x9c206bc5250c9e 0x69c32784fd0796))) (q (q (w 0x146c30681970932 0x158419186190aa2 0x1dac2d480d70ede 0x23843ae40d78906) (w 0x69e07e8273081e 0x12045c282df0ed9 0x5ec0f2827b0ebe 0x94c63f865305a2)) (q (w 0x17ac209843111da 0x238406c87770be6 0x69c3b7875d15aa 0x54438d87710ec2) (w 0x120c3b5849901ae 0x124443e40d7846e 0x1da448c85c30bba 0x18dc0f487710ec2)))) (q (q (q (w 0x15a0d3c61d0c66 0x69202bc82d170a 0x28443b7851d0502 0x1a9435e80570986) (w 0xcd43b8876114e6 0x110c0f481510b92 0x2e8a02bc0d70ece 0x130c3b6886d0f8e)) (q (w 0x69c02b85dd0b1a 0x35c3b381510e36 0x120c3b586330c6e 0x54c51540578c3a) (w 0x124410686950da6 0x26dc238850109fa 0x172419a8771098e 0x1dac319863703d2))) (q (q (w 0xf8a0d3c61d0906 0x1dac0d380570982 0x120c3b5849f0906 0x13a443680be80af) (w 0x2d7443382e30c4e 0x334c30a87690836 0x1d9c39d877709ee 0x1c6c06b8057034f)) (q (w 0x1dba02bc48902a2 0x3f43ae8a530136 0x54602b87750ec2 0x5443b489190745) (w 0x1c6a0a8c75f093e 0x54624f81510a76 0x9c63ba8b770edd 0x26b4171805314f9))))))) (q (q (q (q (q (q (w 0x9c45f5891d14a6 0x2dac192871b053a 0x1d7c0a8876b00ae 0x16040fb42818836) (w 0xf8e004876d05c3 0x1dd414087c71746 0x2de41f1428180ae 0x1f1c02b87750572)) (q (w 0x1c6a1f1c1510ed6 0x244ac8287054e 0x1d7c0a8876b0c3a 0x59c1f182810ed2) (w 0x1d72153c1510ed6 0x3ec08783e3985e 0xa9c03c89590e36 0x1d7c0a8876b02ce))) (q (q (w 0xb8a0a8c2810ed2 0x12c432e85bd08e6 0x109427b876916ba 0x219a140c1510eee) (w 0x1ddc27b87690f8e 0x1d72153c151084a 0x2ec44285b31882 0x1d7c14e89df1856)) (q (w 0x13444f782a70086 0x1dc43b081a70e36 0x28c43b682810ed6 0x10940a884f70ed2) (w 0x2aaa0d3c0570eea 0x132403c832b0aca 0x13dc3b48057063a 0x1f1c153c42502a2)))) (q (q (q (w 0x28c44b48867034e 0x1da420d87770c2a 0x69e212815109ee 0x1dba080c10108b5) (w 0x134414e84c9110a 0x1d7c21e871b05e6 0x15c3ba87c709da 0x13dc3b4841b0c2a)) (q (w 0x334c140876b084a 0xa060a88777034e 0xbc4241c31d13c5 0x334c1408007054e) (w 0x13dc3b48777034e 0x1d7a0a8c42502a2 0xa44399402d805a 0x1dbc0a485ab0a92))) (q (q (w 0x116c30c8305003e 0x134438d80fd08ba 0xb400441a78986 0xf640d38ad709fa) (w 0xb620d81510eca 0x52c0ac8ad315ad 0xb60a88765005a 0x69e24b8ca90801)) (q (w 0x5dc5de8a7511b5 0x133c263861d092e 0x1a9437481328503 0x13da153c3cd09ea) (w 0xbc40b243cd8046 0x1006261888482cb 0x1f1c2618b3b15b9 0x984071826708ba))))) (q (q (q (q (w 0x1c6c14e8009047e 0x99e20d861910c6 0xa74138865f12c9 0x2452138c77702ce) (w 0x56c233801b055e 0x2cec27182710e36 0x29540d7401b8836 0xae421d829d0bee)) (q (w 0xf8c38d841b0036 0x6be2f984228037 0x175209dc0df0275 0x1faa138c5b31412) (w 0x159a1f1c8230056 0x2456f84239a06 0x132c18780b913a6 0x18b407083e313aa))) (q (q (w 0xc3e31683cd0046 0xf32244c65b0939 0x18b407087990162 0x24011827b0996) (w 0x18c07340b18056 0xf8c0558bf7139a 0x132c011862d01c2 0xc3c3da40638b92)) (q (w 0x1504031802b0886 0x1c9c460870680c7 0x1f442b0814f02a6 0x1d2c0318799061e) (w 0x18e05880230056 0x2a0c1e6829118c9 0x53c0a987270e0e 0x196c31680b10996)))) (q (q (q (w 0x8c415e40ab8046 0x42c61c80d10522 0x110c3168009079a 0x8c3a5865b0fd6) (w 0x2c442883be8163 0xfb44ea87e90216 0x172431682f906be 0x243b387eb0886)) (q (w 0x178a058c0230e96 0xf2c2248231197a 0x141c13180d110a2 0x2ac0d088bf0a02) (w 0x110c32d85c90c5a 0x2411f80230e96 0x2ac03182da8157 0x1d9c05884870886))) (q (q (w 0xbe444688750046 0x18e32d80230886 0xd0a055c1e712b9 0x113a04bc09707aa) (w 0x8140608375016e 0x7b419c833b0cce 0x211c13886b91952 0x18740e185b31412)) (q (w 0x28c03680690766 0x130c28888048163 0x28d409881630796 0x1bc2e489f10e1e) (w 0x2dc2538354816f 0x2c446c88db090e 0xa82058c0a30766 0x71c076812d0d56)))))) (q (q (q (q (q (w 0x113419c808f0d32 0x134c225882d03aa 0x1b40588365082e 0xb2c22d408f8146) (w 0x4c00680171146 0x2de07f8a528163 0x22ca060c207041d 0x38629c800902f6)) (q (w 0x190a073c2290379 0x220a7cb6707a2 0x20d4216816381b2 0x145c26184870fc6) (w 0x2b24394829d07ce 0x6f632e87b50112 0xa440cf891f1651 0x197409c81230ed2))) (q (q (w 0x3ac5af41238be6 0xd9c33e81230e52 0x10b416985f30826 0x1f4c3d985710862) (w 0x121c04483a1037a 0x58c3f187f90f6a 0x88465c40898fc6 0x2ec2f08bee8247)) (q (w 0x16c432a85e9106a 0x1fea0dec6570b66 0x39407581bd01b2 0x119414e8261106a) (w 0x130c31d872913a6 0x1ff45b2895f00a2 0xcd43d987f900f6 0x1f8c0448b67047e)))) (q (q (q (w 0x146004865d0f6a 0x274c14e81bd0ff9 0x1384068872900f6 0x29ec261861308ca) (w 0x1fe45b38513029e 0x1f8c3da865d0f66 0x31da03dc0890012 0x34416c852d0bde)) (q (w 0x14400487d30fc6 0x22432e86450afe 0x1974322807b0b42 0x1f8c004870d0112) (w 0x692028c1670f6a 0xd8a03dc51d0b56 0x1604609896f104a 0x135415640898c3a))) (q (q (w 0x286c044414f89b6 0x24112817e837b 0x1a5c1a041c380a2 0xa6434e41c78982) (w 0x19b433d80f50526 0x11b426e4005800a 0x65c2e6853881eb 0x15fc2ea83410bf6)) (q (w 0x61c0dd82d102f6 0x25b4073899507ba 0xcd42e4822900de 0x7b614a8ade81cf) (w 0x7da103c4010a25 0x282464e420f91b2 0x304c2e98c9304d6 0x32a4238886b1156))))) (q (q (q (q (w 0xadc21d42258c3a 0x2d9a149c41d0012 0xab6279888f0566 0x19bc0c7819f0245) (w 0x188436283670d12 0x18e4067861f0b0e 0x1ffc091cb990c6e 0xe8415684870962)) (q (w 0x1fe429189bb0792 0x3342e481c30f66 0x229c11f8251004a 0x19741c842ad8f36) (w 0x223c3fa834f0ffe 0x229c06685c90386 0x267a159c4f30f36 0x121c09142b78cba))) (q (q (w 0x9411f87b30ff2 0x9242a083368247 0x14dc68180b30ad2 0x15fc2c38769065e) (w 0x115445585f50c6e 0x107c37680430c3a 0x48c21d840f0c1a 0xadc3ff874705f6)) (q (w 0x26ec15683c90742 0x9415985230c2e 0x229c066825102f6 0x1e6c0e187f9047e) (w 0x2ce00483350b92 0x2414986170565 0x1e6c0e180b30952 0x2d9c1e440b3866a)))) (q (q (q (w 0x1c9a091c65d02de 0x1ca20b7c02b0046 0xfda149c7270046 0x185c22342ad87ce) (w 0x2c1413a42b38836 0x31d429e42758646 0x10dc21c860d01be 0xcbe06f8916856f)) (q (w 0xce661189490559 0xcee1ed85c90791 0xd3e26f865f162d 0x20741a782e11035) (w 0x2644a48009007a 0x1d4c518880d0836 0x2d3a01ecbeb09be 0x180421d80bf064a))) (q (q (w 0x137c3a9803d0bee 0x207201ec41b17d6 0xa742d4886b00d6 0x2dac02c872f03ea) (w 0x17dc21d80bd0dea 0x169418e8c230f42 0x106c23083e7123a 0x1cbc0b0892e817f)) (q (w 0x1cba1a7c843053a 0x249c26184e5105e 0xfcc3d0834f01c6 0x17dc0048b5d103a) (w 0xcea1a7c41b10d2 0xd3c01ec0bf007a 0xd4c0298116817f 0x294c1918339017a))))))))) (q (q (q (q (q (q (q (q (w 0x21a42fb80bf12fe 0xf41f982eb01ee 0x2ac4574403d8836 0x641654053864a) (w 0xdaa05ecc2101ba 0x14c61080dd0032 0xbac20d88690bee 0x14e01e80f707e6)) (q (w 0x160c35286bd00f5 0x136c26a8a270ade 0x11844c2801280f7 0x4144a240bf864a) (w 0x26405e82c915d2 0x14c2a08a310836 0xf400c80dd1842 0xb2407f80be817b))) (q (q (w 0x6405e85f7086e 0xf420d8c2101ba 0x6416440bd80a6 0x26421c82f3007a) (w 0x106c05e843b0bee 0x30c242403d80a6 0xf400b84df0e42 0x10ec2fb85f90b4a)) (q (w 0xf620d8053017a 0x206a029c2871225 0x26640e880d140e 0x1e7c3d389f30f51) (w 0x5c07c8460817b 0x2fe01e84af0952 0xbe1a98be7005d 0x30e20d82f1166a)))) (q (q (q (w 0x1cb2017c435005d 0x28207bc81507de 0x2212082ca270b02 0x1cdc413829d00f6) (w 0x110c05e80f7020a 0x4fc06180a3066a 0x106c0d5843d05a2 0x1640fa85a90132)) (q (w 0x10f4179811716d6 0x24740d580c3005e 0xab44d0846109c6 0x121c20d813f0792) (w 0xf425784a90962 0xa74429407b817e 0x2dac02c872f03ea 0xbc21e82f30dea))) (q (q (w 0x12c440e87a10ea6 0x1ec1ff80bf007a 0x138c0d5891d08c2 0xdc202cc41b063a) (w 0x6ac20d802f109a 0x1641958019063a 0xffc05f803d09c6 0x89c31b402f80f6)) (q (w 0x12bc01781150c3a 0xf424384b10952 0x12ac25989a0805f 0xffc32f81d0807b) (w 0x56c32f887480b3 0x2d1c32e817e80f7 0x1464288892f0986 0x1ec3f7815b055a))))) (q (q (q (q (w 0x26632e8ac880f7 0x1fbc5a387f102b6 0x1ec2708b64817b 0x2d1c3f880bd06be) (w 0x2641af407b8fde 0x1ec261815b16ca 0x2f650387ee8133 0x121c28883cb0ba1)) (q (w 0x2643f88581017a 0x56c3f3807b0986 0x1ee2a089770fde 0xc3404cc4b704bd) (w 0x18a05ec1a10fa2 0xb0c1e4406389e6 0x243e08727088a 0x1f44031888d12be))) (q (q (w 0x1fa427987e3061e 0xa1c13b40bf8cba 0x3de01587b48187 0x2192082c7a90886) (w 0x19742398b67177e 0x12c4621816110aa 0x1c7c3a18c35005e 0x1ea43ce87990f36)) (q (w 0x1ac0284105820a 0x1ea4011879d084a 0x7f414f829b020a 0x97c204800480a3) (w 0x4162f9841504c6 0x2e0204cc1a10131 0x136423889ef03aa 0x67c07582628357)))) (q (q (q (w 0x7d60be8a4e83a3 0x98e03c80ff021d 0x10b421883870b39 0xa7e1c4859084ef) (w 0x2342082c5ef0209 0xa7a104c209041a 0x70410f8c95030a 0x1fdc18b8956853f)) (q (w 0xfc467186c10742 0x1ffc021817b19da 0x30bc3768255114e 0x2cd439c8895019a) (w 0x185c19a823f0ff2 0x642175c5c911ea 0xc5c1a986bf0796 0x24142678305009a))) (q (q (w 0x68441081d70a9e 0x29ea026c3350b56 0xd5c1ad838d114a 0x1343fb855f02ca) (w 0x340c175841d07c2 0xcd43b4874d0ff2 0x102026c8f505e2 0x1060c9853d03f6)) (q (w 0x2414023819f0acd 0x2e4c41d4191847e 0x114c2d5861d043e 0x6443cd87a10f52) (w 0x106c20780a31476 0x43c0b384bc8323 0x14f40bd819101c6 0x104243841d0b4e)))))) (q (q (q (q (q (w 0x1e6a020c6170c1a 0x1e5401582f9009a 0xcd40a880a10082 0xb2c5bc841b060a) (w 0xda41a983210562 0xf841ad85630abe 0x2416e82f111ea 0x2554109879c8083)) (q (w 0x5440ac85ab0242 0x136219810f0836 0x28402680c31039 0x14f40bd8487066a) (w 0x158c25a84af0732 0x106c199805f060a 0xbc41a9835b0abe 0x185c00482dd07c2))) (q (q (w 0x23d420e8041064e 0x17b431a404d8c1a 0x17e45382530f52 0x33ea061c2870f51) (w 0x26413e8bcd040a 0x60c3ff881d0342 0x8fc4398575185e 0x33420780c302a2)) (q (w 0x1684066805f0836 0x1345bc80370afe 0xc1402083270012 0x185c1ad83530abe) (w 0xf8420e860d05e2 0x14a020c8f505ba 0xe3425e404d893e 0x4861da800c80bf)))) (q (q (q (w 0xb7402080ef00bd 0xeaa0c8c8f5083a 0x217c12987b10be2 0x202440282870327) (w 0x15e20fdc76b1006 0x1340fd42058442 0xbae2468c988427 0x64c102827d1776)) (q (w 0x2074405885f1056 0x208c3ff88270eee 0x158c2af80430426 0x2de40b282cd019a) (w 0x103c05181911842 0x10407783cb0836 0x3be47a841d05ba 0xd5c3df836f0241))) (q (q (w 0xadc11741218c1a 0x185c19383f1071e 0x1c220b2c41d0c16 0xb6c3b487fd0df2) (w 0xfac20d81918056 0x4842b1855f02ca 0xf2c1f082f101de 0x23d420e82dd0082)) (q (w 0x64454340418012 0x3be1e5838d081a 0x4863f9804d0ffd 0x209c38a83df187d) (w 0x7ec4054165809a 0xc841f881650323 0x10c24380ef06a6 0x26b44f083c881df))))) (q (q (q (q (w 0x1ce4178850b095e 0x225447a811700f2 0x27820b2c6170082 0x13439b419387d6) (w 0x52c0ab8501099a 0xd4c02d803483f7 0x1cdc07d8348806b 0x11d423d84cd009a)) (q (w 0xd41e5805f09fa 0xfc4090819103f6 0x33405180ef0326 0xd603c8043090e) (w 0x17a026c55f16c5 0x116c1a983f108ea 0x1e407f83250906 0x13459a8009006a))) (q (q (w 0x23d408b816500f2 0x10439c8617112a 0x1e4165403585e2 0x2f5a02fc35b06a2) (w 0x3be283814b08f2 0xc9407780530789 0xd5c23a847b095a 0x148c03c8013009a)) (q (w 0x2cd40668425066a 0x1ce41c683cb090e 0x158c02f83e90806 0xb7447a8617112a) (w 0xbc40208009006a 0xb3c12d84bc809b 0xe341ff804d06ee 0x225401a856300be)))) (q (q (q (w 0xb7447a80410e72 0xc9a01ac2f10c2e 0x1d7a020c41f083a 0xf3432f843f12b2) (w 0x134144876a809b 0x2452029c3cd0ec2 0x119c30c801f069a 0x56c43184e501fa)) (q (w 0x1dda02fc41b005e 0xbc00d80ef80d6 0x6e3af826700be 0xfb432f896100a5) (w 0x1d7a029c01b0ed2 0x89c42488ab08d2 0x59c02987751096 0x1da41e687610ee2))) (q (q (w 0x1343b440538036 0x2db4004404d8036 0x6c3b483cd0ebe 0x15ac3aa405f819a) (w 0x10ec2fb85fb0c2e 0x30f402083050ede 0x10e4168838b067a 0x14c15c83cb00be)) (q (w 0x1da40a88765009a 0x1dc4425405f8036 0xf3402687750ec2 0xda07dc01b0ed2) (w 0x11ac30680090416 0x3ec3b6861705ee 0xf3402982b906da 0xde02f801b0ed2))))))) (q (q (q (q (q (q (w 0x7dc38d85870355 0x59c00483811252 0x17c3ba87610ee2 0x6c3b483cd0c3a) (w 0x14c01b83c908ca 0x124337401b809a 0x132c1d183cc806f 0x1363af801b0ed6)) (q (w 0x19ac5488179136d 0x80437186e514e6 0x21f2029c6310b22 0x13444f7405f9826) (w 0x6c56a876a81f7 0x1a040a041218eba 0x2d04277805b02b2 0x16e07f8b4b08be))) (q (q (w 0x18040418acf1571 0x1f1c06e811f00b6 0x10ec21b896903a6 0x106c39d848903b6) (w 0x1dd40d680a90c2a 0x1da400d876b005a 0xb60908777009a 0x16e26184eb0129)) (q (w 0xe7408783051641 0x14ec38d80fd02b2 0xcac158893305a2 0xb42438cd300b6) (w 0x6c3b5873b0eca 0x1ddc30a804d0ed2 0x174200dc1510242 0x2384004402d9372)))) (q (q (q (w 0x250c2f5806b0ed6 0x1ddc3b4801b0ece 0x6c3b38b470046 0x25941fc8428809b) (w 0x197c0b38c110a26 0x1dd404ac23900b7 0x1d9a026c01b009a 0x14a08fc01b091e)) (q (w 0x236c2ee826b03d2 0x18744168bbd092e 0x47e08f876a80a7 0x1874077404d809a) (w 0x47c00d80948243 0x47e1ec8748812b 0x218c20789a30eb9 0x1dac3af882f0e36))) (q (q (w 0x1dd411c8619023e 0x6c3b38765012a 0x1daa08fc04d0ede 0x1dd411c806b18b6) (w 0x6c3b38765012a 0x217204ac11f0eee 0x85c1e38aa916a6 0x186408fca3d0646)) (q (w 0x35c2af85210472 0x1dbc04a801b0ece 0xe9c554404d809a 0x14845f580c5055a) (w 0x25619186190abe 0x31630c800f1551 0x8401885310819 0x2ab41ab81dd0772))))) (q (q (q (q (w 0x22c1d3402185ea 0x31401086c700aa 0x28f430c855f0a42 0x2b4a010c0950646) (w 0xc8c2af852100ba 0x13401080950ed6 0x17cc48f81488043 0x21f44c5807d0296)) (q (w 0xa9410a875f04da 0x7a43b0877103fa 0x125c46d861d177a 0x1840cb801b0ece) (w 0x2e12018c5210aa6 0xc42d4886b03e2 0x1c6c5de81e90ebe 0x187426384cf11b6))) (q (q (w 0x1dc43bb849709a2 0x186402684c30ec2 0x6c3b380210eca 0x15fc1be803e8063) (w 0x1dd41ec85d117c2 0x1d8408384c7099e 0x6c3b2804d0a46 0xc42d486130c5a)) (q (w 0x10c201fc5210042 0xb4402ac49902c6 0xc429086130a6a 0x1d7a02ec01b0ece) (w 0x9a411e864f04be 0x165c171877502ba 0x65c02e857f0b42 0xfc2a885530652)))) (q (q (q (w 0x148402680310c26 0xc601087650c32 0x1dac077801b0689 0x1ac3b540318062) (w 0xc60188008807f 0x1a341638bb70d49 0x97c130804b0352 0x17411f875c80bb)) (q (w 0x18744358847075e 0x148c3b087710942 0x15743ba8541009a 0x1d9c01087650062) (w 0x15c202ec75f0036 0xf642678bdd0a8e 0xfc46884d1070a 0x2442188d10096))) (q (q (w 0x1d843b8805d0eee 0x1dd42a08443009a 0x843b280310aba 0x1763af801b0ece) (w 0x5c4583840f10c5 0x1ac3bb84550d32 0x1c6c004875f0ee2 0x13430c864d053a)) (q (w 0x1d7c02e82950536 0x632030c5410a46 0x1a54169808b8d7a 0x301c46c81e317c2) (w 0xf6426384cf04d2 0xa6c14a80610ed6 0x1dd43af805d0c9e 0x843b280310aba)))))) (q (q (q (q (q (w 0x1d9c3b087710a82 0x110c02685230036 0x27c18880708043 0x10c44a5833d003a) (w 0x125416984770cea 0x23640f18be10d2a 0x131c2678269180e 0x1d9c3b0877107b2)) (q (w 0xc63b785ab0036 0x1bf202ec65d02d1 0x1861e583dd0252 0x1c62d581e30baa) (w 0xcf400e8415116d 0xf54218842b0686 0xec41cf898305a6 0x1dc446c80710d32))) (q (q (w 0x6c3b384c30ec2 0xf7402e86fc80e3 0x8942e887770796 0x130c3b0877100e2) (w 0x18202ec76b0b56 0x1c602680618986 0xa8446181d90eb9 0x78c34a86990d52)) (q (w 0x194c03885d50ba2 0x17423684d508de 0x1dac2d587610ee2 0x1dbc291804d0062) (w 0xc600d87670042 0x78c2bf80e1073d 0x322c16885f10ba2 0xd746558a21079e)))) (q (q (q (w 0x13429185690062 0x1dbc2d585c9066a 0x16ac53540318042 0xa543af405d8ede) (w 0x2f741a5405d80ba 0x16ac1ec807184e2 0x16ac03840958ede 0x254030876a80e3)) (q (w 0x134010805d0062 0x1dbc02e803100e2 0xf4c19e40318042 0x364160405d85a6) (w 0x21e424c827b0012 0x1dd400d8767035a 0x12ec35740618062 0x189c30584590a1e))) (q (q (w 0x1dac32c86930106 0x134261859700c2 0x840188775066a 0xc402d877480c3) (w 0x29cc095847680b7 0x236c18881e90ae2 0x133c24b8bbd0502 0x1daa04ac61d098e)) (q (w 0x1843bb809500b6 0x1d9c3b087710062 0x1dbc02685230036 0x12943b340318042) (w 0xa6c3af405b8036 0xa8404d875c80c3 0x1dc434a86a90ec2 0x135426d8366812b))))) (q (q (q (q (w 0x9ac03083b1012a 0x1dc42d58ca916ee 0x187431b81e90ec2 0x15c3ba406191b6) (w 0x13402d806100af 0x843b780310eca 0x17a435e81a480b7 0x18653586530d2a)) (q (w 0x25650481ff0695 0x1a8c11583df007d 0x254030826b0d2a 0x25742e881e1074a) (w 0x16ac3bb84430ee2 0x1af44c1874e807f 0x26e34a83b1073e 0x24ba04fc1d70ebd))) (q (q (w 0xf7c3b580c598d6 0x25742e8822b0796 0x27c34a809b0d46 0x1d9c2d5871b0ec2) (w 0x26e3b884430036 0xe942e8809f073d 0x26e2d5809b06ba 0x27e1d28c9f1915)) (q (w 0x10b2062c0c50e35 0x1ad42f7842b0236 0x16ac27a8a93051e 0x384062876a81c3) (w 0x162c0f185d50796 0x27c22187610ee2 0x3be00d87670b56 0x3143b583d701c1)))) (q (q (q (w 0x27c07785d10796 0x1d9c22187610ee2 0x194a04fc5ab0036 0x271c070846f00a2) (w 0x2541d2895d0706 0x16ac04f809b00e2 0x1d9c22187610ee2 0x196458b40718036)) (q (w 0x148c03880568137 0x1d94010876f009a 0x194a02bc05b0062 0x1dd42d581210972) (w 0x15c268876b0136 0x134261805b0eee 0xc43b280210ede 0x8600d8767046e))) (q (q (w 0x6c3b389350eb9 0x8c03587688063 0xc43bb801b0ece 0x104c1698af2809b) (w 0x210a02bc029031e 0x317a025c8d10096 0x63420a804901b6 0x1f402e84311296)) (q (w 0x15a02dc3d905a6 0x79447084310402 0x1dc406c88ed0582 0x8424385230ec2) (w 0x1d9c3b2804d0ed6 0xad202bc75d0036 0x23842d585eb175e 0x6c3b380d70eea)))))))) (q (q (q (q (q (w 0x157c08f407180ae 0x6c3b380d70a42 0x1c43ae407d80ae 0xfa038c07d0ede) (w 0xe414184cf04ee 0x277c00480d90e0a 0x18643b7875f0b56 0x1d843b8862d00e2)) (q (w 0x1dd419a8021090e 0x1da400d876701ae 0x17bc0d3403f80ae 0x2d1c63f828f098e) (w 0x161c51e876f0b56 0xdcc30e88db042e 0x1dc43b4803f0eee 0x8424385230ec2))) (q (q (w 0x35c3ba84f3066a 0x8c00d876700ae 0x1d9a01fc01b0ece 0x2c12038c01b0046) (w 0x118407c86c705ea 0x12ac01e82e307ce 0x224c010873b0966 0x1c43b4803f0ed6)) (q (w 0xc43bb402180ae 0x1a9404540218042 0x941278ab68063 0x73c4e5843106ce) (w 0x2124100858d0b1e 0x1dc43bb849711b6 0x843b683c10ec2 0xf600d87670eca)))) (q (q (q (w 0x1a0c1a180490cc1 0x73a01fc55900ba 0xfc5614049989e 0x149c5068025082a) (w 0x2354100843111d6 0xa9c018403f9396 0x9bc2f484950302 0xc64e585c10a5a)) (q (w 0x2bfc0f380d9007d 0xf4018862d039e 0x126406b87650782 0x1d843b8804d0ed6) (w 0x843b6801b0ece 0x1daa018c5c900e2 0x6c3b3806b00aa 0x212c3bb80710ed2))) (q (q (w 0x1dc43b080210eda 0x211a01ec0310eea 0x9cc43e876f184e 0x17ac20784131826) (w 0x9f414185290a56 0x36416088ed11c2 0x14ec38d800901fa 0x1da4035876b0932)) (q (w 0x1d84425877700e2 0xb7c01887750ee2 0x6c01e83c10ece 0x70a00dc0210eda) (w 0xf22010c4250046 0xd45fa812508fe 0x19740b3895f0962 0x197410380be8063))))) (q (q (q (q (w 0x331c149829d02ce 0x21d428c80a1055a 0x840b383350cba 0x2214050403d8062) (w 0xa4c261829d00c6 0xd7c1f382c30a2e 0xc43f180bf007a 0x840b383350cba)) (q (w 0x1ec3e082928063 0x243f180bf00c6 0x8401886150c26 0xa2c08e403180d6) (w 0x1974684403d8196 0x17bc3278828807f 0x6c05e895513ba 0x70c3e880bf061a))) (q (q (w 0xfc018806b0042 0x1f6c11a880e807f 0x3c40f68566809b 0x26427d820d01d2) (w 0x1f44186801b12aa 0x840e180bf0fd6 0x15601880a300d6 0x189c0914057949a)) (q (w 0x59c32e86150c86 0x6c4bb895480bb 0x1f4405f830f061a 0x15c018805d0fc6) (w 0xfc035802106be 0x2cec06e89be80bb 0x21c1e48041113e 0x1464197873d0816)))) (w 0xa2c42a80550722 0x59c010835f00ba 0xfc02b813f00d6 0x8600480310cba)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,10847144930335655264275),(2,17614015394803177156301048845757890564),(4,52),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1335399),(13,40),(15,126457260597391),(16,16980385847),(17,712789),(21,16980287575),(22,1010193228270044560848354754626),(23,123709488275657),(25,549499634591744047),(26,15369674953),(27,15089756444153048276996),(28,32040113311523071429369909),(29,594278926082371302175202746503),(30,5131989435056580243814009634193555),(32,117112150016204),(35,247725470450524196),(36,30528771529025054283636789),(37,34088551882759),(38,125357748215893),(39,4169401061504159506485),(40,68176163889199),(41,2535578531065482733678245460910146),(44,1085491219684466847),(45,153824579472831981679306806722807531585589),(47,20273019115432268041159133887186976812),(48,2231327530823025293630213061984300),(53,16980386007),(57,138003139313814),(58,5192923331761572853469155495108770),(59,8892375589155761168519),(64,1040453574143393942),(65,1153060609405583580),(66,1085491219550281888),(68,309519165886913835922100863029),(70,53332622778385),(71,37783101218971123716530185),(73,37783101282028116576337973),(74,60480052142127),(75,4612235519709502054408),(78,9335137994714801209506),(80,16107044936),(81,67),(82,391853303446970375),(83,936836143399403655),(84,9445872508950864896200),(85,508963385963290661),(86,138552692973661),(87,53332622876703),(88,67103426737415239834550302),(89,8301998665617734443068),(91,1040449725718405255),(92,51682885427219),(93,34155881069790816532463647),(96,33247747683392912806502438),(97,138542559182901),(99,1466523),(100,14161494171),(104,139103523487844),(115,9076829470707073490961),(118,14647138180724011819012),(121,32040113302515872644104198),(122,17614218290706688381977924330357768212),(123,139102582923318),(125,6510043167),(128,999917328065093779),(129,2292174756914044807241926277783596),(130,17614360245290690931238112318923784196),(132,127008962273404),(133,3911164655021236592681),(137,4501284810151336230943),(138,1135026966690889852),(139,131951194325124),(150,14647106643980540108804),(151,8412201745201760739369),(152,131948576776265),(153,13503566162689428013134),(154,4612194980715181809705),(155,3726625148993387438100),(157,123709353992325),(159,1966243),(163,127008023134343),(167,32040039443471537736613919),(170,8388993063),(174,76473634987712128990503090),(181,1182075622925584638699248678375628351238979588),(182,8892371093253386739845),(183,139098824826910),(184,218259904036963),(185,139103590490275),(187,68724644716614),(191,138552828133500),(192,549492486155345988),(195,73753330465034202215948305),(198,98531217821736868141146180),(199,10773348923201055662084),(202,11544076420),(205,549464995813982215),(215,563017029201076269),(219,887265758219247657),(222,37783101304554911611502645),(223,119989577323913041765015622),(225,123709421158486),(226,1035947774888738918),(227,68724778934280),(229,563005482449936425),(232,247725470047789063),(234,8389378095),(236,14647097636781151133702),(237,9335151512112028041378),(239,633898146455071686178555314335),(246,2150098845114873774626535595196422),(247,80273342496881),(249,123314603001751481291939888),(250,490921499461754888),(251,8389492789),(252,508963389050642505),(256,53332488609865),(260,61026586763311),(263,309519165296514432325397159982),(264,30240126787606),(267,8855513641600037798089),(268,1884323),(269,7181492262),(271,68723436593188),(273,68725651234869),(275,1024061),(278,33853833920188962826453008),(279,9335178530960543686844),(280,1139543212245262498),(281,72845455265533977341075592),(285,90713400713236),(289,9076883578784258318534),(290,14832083052),(292,32989308706842),(293,9298113886226611609650),(300,7858875980883054469161),(302,1085494517279514710),(305,968384431541878919),(306,64379912066941720128299049),(308,508967238280945737),(312,67077793251375),(313,1040449725517078678),(314,8855477605105967636676),(315,148380726114667955120609724848413004251156),(316,9445746393866707402911),(326,68723033874452),(329,117661972545566),(335,110016861775403971802210345),(339,166076406399546946067321369661004118040642),(341,123160269267102),(342,1080987620258488521),(345,8449599697538193727694),(349,141297311711368),(351,80273342496835),(352,414377898989232148),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(362,6510256159),(363,139103590449315),(365,139103657705574),(366,125908377215139),(368,68727060865077),(370,72846340956972236735291524),(371,11953940561512800755716),(372,11953940565911115702276),(373,262472608211071987804788867116),(375,8892375591354986168456),(380,139103255052384),(382,954878033323925636),(383,1026932878649892996),(384,1026937276696404100),(385,1026937276964839556),(387,32038858770779428822024222),(394,2150098843603716459575852614696964),(395,12027664488512367419398),(396,12027736546106405347334),(397,12027736550504854511622),(399,309517049823813980723595280414),(405,122060220784775),(406,626471413245770012429454573768),(408,116556621594677),(411,32040297805993102333558828),(419,8560329704324594188454),(421,67627347927078),(432,8855477608954727776388),(435,15053020595190753755202),(437,923326993851793540),(440,932334193106534532),(442,2474706541639984282934696663859250),(443,986377388634980484),(444,563003834994483255),(445,119860593524899),(450,25995041347460474903707669),(459,671091873372586025),(462,118211393142943),(463,37480722248663321169739820),(467,74357498236005668173193351),(468,9445746396066267529375),(470,4058707082415199346758),(472,1842030525603495980),(473,62128246087753),(477,8302025738897511932049),(478,33854018585804027250196524),(496,950370033166598281),(497,68176902283348),(498,2271892347914856037619194541916176),(504,1139542661952872654),(506,1153045214095057055),(509,132506252460233),(514,67103537435885281555505302),(515,2150183033198864486649485104529412),(520,76473450277056119081025696),(529,32038969437732522105798662),(540,120960574849172),(544,17614197995914661580137761797780652076),(554,68723168157741),(555,9445746396066402181280),(557,122060220711062),(563,123709488152735),(568,8389509214),(574,74357203016031898994720918),(576,9335137994714465665188),(577,968387732828618887),(580,139104395952301),(592,563012081533165641),(593,37783101282032515427893269),(607,633901470742785174533928747168),(608,8389271631),(610,887284450722586697),(630,118211393167519),(632,954843394345042007),(636,97926681115942210632744964),(639,1139490979067232343),(642,436900846203641888),(644,62128917176382),(646,1134993975837974583),(650,67627347927110),(655,9003096605238333579460),(669,6510313503),(671,144296340263207871467024375518977994047492),(673,153825244147664717502069400768077677871108),(691,32038969437732522441342982),(696,32039928803546089866297350),(698,7181320242),(699,16980295843),(701,1013431426489106595),(702,51680737746966),(706,67793163363561775000773786327532978220),(714,13503521126143398363182),(718,17614015441850944126937938658496708638),(721,8892393620049025999012),(735,53331481927712),(737,68725987008559),(739,131407076245678),(797,981902380739707084),(816,1751936540138848260),(817,53332018872340),(818,1769950938648330244),(819,1787965337157812228),(820,121504424476725),(822,1823994134176776196),(823,1842008532686258180),(828,3252503),(831,9445746390018014355616),(832,105014904504479),(834,3219749),(839,3252519),(842,1769972931565568044),(843,8389255239),(844,1783483730447679532),(846,1819512527466643500),(848,9076870067984168173734),(855,8486484173537817460935),(859,3318085),(860,8032114009534794968867087099314217),(863,3252551),(866,14942340130748496445506),(868,14610298737421724516418),(869,224307217989731),(871,80273342496875),(872,463901001746030614),(876,1026900988382969956),(877,900800198816596040),(878,954843394345042004),(879,1134987379439861884),(886,963850593599782998),(889,80273342496822),(890,1035908187637710950),(891,1008886589873487968),(898,46733271162933),(904,68725315878991),(905,562979093835259945),(908,557140423225622190197937512503),(913,711649014467035166),(945,454900949786730537),(958,1085494518890438791),(969,1010196854899879905402200621122),(978,807167736395659413864101257225),(981,9003056068993060733060),(982,2150098844208105591415719610859524),(986,14363033654),(992,47832447229983),(1032,382836208453361669),(1040,508963389050380329),(1046,8389378110),(1047,68725785419807),(1049,74356870735914802328141919),(1050,6308913214),(1051,117111142457365),(1056,1139543212379906212),(1057,34088551882774),(1059,67077793103919),(1060,8389361724),(1061,563012082942648386),(1067,60480052568134),(1069,10805313566),(1071,29140078370836),(1073,1108009217821393055),(1075,1139531666433941652),(1077,8389509182),(1078,999917328266420359),(1081,30240126828564),(1082,9445818456959310438560),(1084,9445872508951536042172),(1086,262470492037476332793191841836),(1087,1062977070777933987),(1091,1044947826982305928),(1092,9076766473647195152519),(1101,9335052421375286984858),(1104,2150170653798176453410861072367660),(1107,32989040254996),(1109,8389492796),(1111,454896551270432809),(1114,53332153090118),(1119,463926290647785513),(1122,32989040255012),(1127,50583239294995),(1128,34088551882790),(1129,463926291520200745),(1131,454892702644117542),(1132,309519165997544756919495245870),(1133,8389492828),(1136,53332018872373),(1138,1153025970023956541),(1139,1080989263283986486),(1140,50583239565331),(1142,414377898519330836),(1145,508960089106333704),(1148,563003285440069692),(1154,30240126844950),(1155,1098995421160382485),(1157,1080950779504222263),(1159,67074370428967),(1160,1108005919286091926),(1162,633894821650777291323883446432),(1166,1040455223410835663),(1172,563017031214342189),(1174,262469584900308693211339366420),(1177,1098996520874180756),(1178,8389304373),(1179,9445818456958840709280),(1184,9076883578784056991945),(1185,67077793439838),(1189,508960089106317320),(1191,33551491928950896100589612),(1192,8389304380),(1193,14905446627756126617644),(1194,495452588557656105),(1196,68725315657759),(1197,16106971203),(1202,9445818456958974943392),(1203,48362493268556455063363593),(1208,1108009218089869462),(1210,9445872513900143747260),(1214,69219231389185426411004063),(1216,29140346839060),(1219,8892371100950437871782),(1230,2150190453584585897409895756611588),(1232,8043748802220925706402),(1234,532376483951850966704941203551),(1239,9298185943824139460677),(1240,68725315715103),(1241,954849988058800183),(1243,6510305342),(1245,1031448024021835924),(1250,633901768398830479986183807017),(1251,307042076661112988414421516332),(1252,47832917008403),(1254,6510305312),(1257,6308716599),(1259,62129655119919),(1263,60479649538079),(1268,391843407506776071),(1271,6308716575),(1272,7584178256),(1276,8389484636),(1284,8187682863),(1288,1040453574143418569),(1291,110621214004751793209720878),(1295,59380540940324),(1298,454917440850272261),(1302,141295566585910),(1306,876638),(1309,16912310364),(1310,1071983720276877513),(1317,108312969494662),(1321,1040449725718405270),(1323,12818792542),(1329,118203875909655),(1334,124801348304932),(1336,454893802491289620),(1337,2271899778577775274351287710793772),(1348,1085493418036633764),(1349,77380587633871627650302125),(1351,1008928926910283980),(1352,14942340134597927993410),(1360,1040453574143320214),(1362,70126110207819738898301060),(1366,1044949476249747589),(1367,70126110207823587592184006),(1369,8523395679379461947524),(1383,9445872513900143747292),(1384,74357461319984126634999870),(1386,8389402677),(1389,609136020496080754009288392838),(1391,2150098843603716500108249126813702),(1392,30225949719762040749342724),(1395,9003096605238333579428),(1396,1108003720128938134),(1402,1098999269787607236),(1411,549493036112338997),(1415,5704802357),(1416,1008928926910234782),(1423,1013431976714305617),(1433,140752589668560),(1435,9445872513900345131181),(1440,1108003719927685270),(1442,1098995421161300116),(1445,1108007568553951367),(1448,999917328669073543),(1454,1139528917520589001),(1456,121510061416542),(1462,68723168157716),(1463,7822140145666400256132),(1467,68727060881470),(1469,589329584920792349826102902918),(1470,454892702778163205),(1474,262470492037476332793527459884),(1475,127008023060627),(1477,15089819494550180372486),(1479,170161456337575601869779096912309474443270),(1486,277331515939669825596911108140),(1488,8560329705974398500998),(1503,1153060606586691772),(1507,54432000286740),(1508,14228299911),(1509,508962288800735305),(1510,47832447107091),(1514,5838921759),(1515,86871083065377),(1521,84023517582450822507380754),(1524,508967235126427693),(1525,1040455223679312073),(1528,262472003526792244406432153644),(1532,9445872513900546457788),(1533,56630687752199),(1534,423386199231815687),(1535,9298059812248247607377),(1539,508967237542551600),(1540,1008926177124515936),(1543,454892702778335252),(1544,140752589652176),(1547,47834259382345),(1550,1067476821644779680),(1552,120960574890117),(1555,56631426015279),(1556,1744450652739608897727085804568580),(1564,463904850171043881),(1570,2150190454793806905467598824349700),(1571,30239120154646),(1573,9445872513900345131069),(1584,3800484189480675614761),(1588,486445391383273513),(1591,279807395833728110513388732462),(1593,454910297112125460),(1594,12684927108),(1598,981897982156275784),(1599,67077122302031),(1601,56630956449865),(1606,283753167957860360),(1608,5192923329041194570895913798467746),(1610,68726724976693),(1616,62129789599789),(1617,119989097659022580941733892),(1620,563017031214809165),(1622,4169401049959085973511),(1624,103913848496181),(1625,262463237818372264576912883718),(1627,604184865318429932429323190405),(1631,153825243944835673332837173212984465571846),(1632,463901001746030623),(1634,109956867620885),(1643,9445818437715709255840),(1645,727939572700690847966047551493),(1646,67103020796430335752716433),(1653,50583642497050),(1654,1819512527668027438),(1655,1026935627428962436),(1656,32989308690452),(1658,32038969464754120205443078),(1659,1031444175731146949),(1661,17614035657403322253988199937570127876),(1664,6107619350),(1665,30240126918697),(1666,10323037389272427687878280149466233856450237865988),(1670,454896551404675113),(1672,55528894382085),(1674,139102919499972),(1676,77380144857966263838302384),(1679,887268506998317097),(1681,67703388065124793725558820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2342018c1570075 0x6fa01dc29b121e 0xeb201fc6c907ca 0x15626085b509ae) (w 0xda02bc9070c6d 0x761a1833d003a 0x354093824902d5 0x115401d88a7118a)) (q (w 0xa1c11f861d1092 0xa6c22a8952806f 0x18e24c879880bb 0x3372038c0210f35) (w 0x1264079407b82ae 0x21e24c87d080fb 0x2f5c395814d0e15 0x15e02b88a68117))) (q (q (w 0x2663cf80350f2d 0x4a04dc59b0bc5 0x24b204fc4b5095a 0x15fc4558c95049e) (w 0x28c186880315ce 0x614400817b100a 0x6cc0f688d0817b 0x198405fc6b309f2)) (q (w 0x185c05e844f01d2 0x28c0c181851002 0x8fc4f487e5100a 0x198405e80be818b) (w 0x31440084190c2e 0x27a46918183030a 0x201405180230fca 0x1243b140bd847e)))) (q (q (q (w 0x271416c8137084e 0x302205fc01b0093 0x2cda062c4eb09d2 0xebc1de40cb8b3e) (w 0x146028884681af 0x2e8206dc0f70f35 0x2fc36d40e18ac2 0x1cc13d8bf881d3)) (q (w 0x15fc07188c508be 0x7140d08c69120a 0x1bcc05f8c7d01c2 0x13fc37682cf022e) (w 0xddc1b882cd0596 0x6c36c818506d6 0x10f411f8396817f 0x2fc36e86150de6))) (q (q (w 0x6c36c82c9059a 0x45c12e8218817f 0x3be22180e18592 0x19fc17e85d90b45) (w 0x59c30c89870aa6 0xb3c08b82190cbe 0x3c616481751496 0x862079c0210de5)) (q (w 0x45c07880f78aba 0x197c60840f18592 0xc0417f84af022e 0x3be07780f119de) (w 0x13cc42d865f0a31 0xe2c1c986f312b2 0x3bc376802b0dbe 0x2dec10c40f1822e))))) (q (q (q (q (w 0x5d4167887f0bb2 0x3c41ff82ff0592 0xffc17f80f7022e 0x3c607882c9022e) (w 0x41e16480f7022d 0x145c33f83470af5 0x41c10c81670a32 0x45c32f82c902ea)) (q (w 0x42c00440f181e2 0x3c436c801b0de6 0x13c407786ed0d9e 0xc02077c0ef0dda) (w 0x6a070c4f101c2 0x2efc13d80090ec6 0x1b7a078c2d10cb6 0x6c45780f1044e))) (q (q (w 0x1bcc12e823f05fe 0xb2408b82190012 0xa1c3b140f18db2 0x2416886d90036) (w 0x384078802b0dbe 0x3c6084821881c3 0x23e2083c2c901c2 0x1b740838009050e)) (q (w 0x41e07786f705a2 0xd9c1ba80b50039 0x126c24582a7049a 0x6042bf88db1156) (w 0x86400485a30c3a 0x7bc08b85230032 0x292c16882bf0d9e 0x1bdc08382dd0db6)))) (q (q (q (w 0x7616480e101de 0xcf42e186bf0f49 0xa9c43e86c90686 0x236c64a849b0916) (w 0x187414681810afe 0x86400485a30036 0x7bc08b801d0032 0x292c16882bf0d9e)) (q (w 0xb2408382dd0db6 0x3c407786f701c2 0x21ca00cc0e10592 0x15dc3798933019a) (w 0xb5c36c8009030a 0x1d2c00d86150032 0x974074401d8dbe 0xb5c36c80090432))) (q (q (w 0x8c08b865b0032 0x2fc00ec6df003a 0x2d636f81170cb6 0x8ec29e40bf8012) (w 0x24cc06680bf0b2e 0x2401586ed0de6 0x185400c82cf022e 0x2d8404d40bf8dbe)) (q (w 0x74268865b03b6 0x64167853d03d6 0x1b7c08b85970c26 0x20cc52b409b8392) (w 0x564300861b0822 0x18ec08b865b0196 0xdac36f8377017e 0x1c8c0e6801d06e2)))))) (q (q (q (q (q (w 0x6540e485c70136 0x165c29e851f18ea 0x6416781170c26 0x2d400e83710dbe) (w 0x7407986f6803b 0x8c1f1401d8dbe 0x2d61ff82ac8137 0x31205fc4eb16a1)) (q (w 0x5cc04e40c589ca 0x32e0af83ba813b 0xd82070c6130659 0x15bc5ce40e9827e) (w 0x3c62b78a7281df 0x252058c37b0161 0x196c03a40958406 0x156189805480eb))) (q (q (w 0x12079c18319f5 0x1c6400e40058146 0x4261328258820f 0x61a081c2c50205) (w 0x74004411b8b92 0x20bc07189a4803b 0x7408ec723188e 0x14c062411f86e2)) (q (w 0x47c09c80b10986 0x7bc15f86cf0342 0x741b8837706d6 0x1b7437986db0dea) (w 0xa140fa88aa80a7 0x47e56a801c8163 0x47c37b84670239 0x158c1b882cb003a)))) (q (q (q (w 0x157437a86f30342 0x47600481170036 0xcd4291861700a5 0x6408e87ab0a82) (w 0x20cc2384053859e 0x14c37a85510b52 0x6416787ab0bee 0x14e08e82cb003a)) (q (w 0x47636e89350039 0x962019c5b70065 0x6c08fc01d050e 0x14c07b87aa8243) (w 0x45c09086d90c2e 0x1bb400d82cf0032 0x250407e8b1080a7 0x10e450882730c32))) (q (q (w 0x303c45f80cd0dea 0x1b6c01a802f0db2 0xb3c00c811700a6 0x1bcc11f841b0036) (w 0x60c62240538dda 0x33412b825310be 0xb34186843d050e 0x1eac2ae82190dea)) (q (w 0xafc01a86170db6 0xb3c00c81170d9e 0x66029801b003a 0x6c00c811f0db1) (w 0x11400240198012 0x6408e8008800b 0x760f9894a8033 0x116168853d135d))))) (q (q (q (q (w 0x21f2029c22113ad 0x3400c40f784e2 0x1c9a006c0170026 0xda009c7e309ca) (w 0xa1c42588a7019e 0x2f5439b87310e6a 0x1ff414380b2802f 0x212424988d88167)) (q (w 0x1b466d411783ee 0x3b634780ed0002 0x17240b780170e3d 0x124c67540178146) (w 0x36c3d48d01027a 0x26c40ea820f0886 0x1f044f780db0f52 0x110c1d9801709b2))) (q (q (w 0x28c107411d8146 0x27bc0ea84710b62 0x1f4401587e109b2 0xc64225411f8046) (w 0x1afc08f841717fa 0x11c40ea86990b62 0x13643ed892913de 0x1f4401587e10c3a)) (q (w 0x47608e87250046 0x1f4208bc287022d 0x11c40fc87e10056 0x5c26c80230b56) (w 0x940c74017823a 0x9fc120821f04a6 0x422012c6850d2a 0x2ab400c41098b02)))) (q (q (q (w 0x148410b83b9074e 0xc8c30c8a3d0abe 0x38c108879c823b 0x48656d8ae8823f) (w 0x1caa091c2fb1265 0x7c0a4411f823e 0x27c041401f88b6 0x27e20d8b4b0656)) (q (w 0x27c27783c31a31 0xbba04fc5970462 0x472092c2ed0ac6 0x106c090411d970e) (w 0x6e403687d48243 0x1740f680350cda 0x2fec61c8bcd1002 0x6c3ce81a1117e))) (q (q (w 0x1edc01187e50012 0x110c17c880b100a 0x9fc4e48b8e80db 0x8fc30e89d3052a) (w 0x29440483b3022e 0xec40287b7017a 0xbe4405861d0f3a 0xc01b40a58886)) (q (w 0xec05280250d1a 0x187440287b708aa 0x110c17c880b0f3a 0xd43ea806d0a46) (w 0xe01187850fca 0x16342c08bf10265 0x7dc1d886f10c3a 0x11540018801100a))))))) (q (q (q (q (q (q (w 0x1b43db861d0076 0x1e7422182f91016 0x2df40c58a24804b 0x1a5c2f78451025a) (w 0x1a64012871109ae 0x11540018801100a 0x1edc30e803b047e 0x110c17c880b0f3a)) (q (w 0x27240258b8e8007 0x274c14a827f09ae 0x20143db823f0006 0xbe4405879d0c3a) (w 0x21ca001c7850886 0x33c2012c029004e 0x309c450402784fe 0x253c329885708e2))) (q (q (w 0x14ba014c61d0a3a 0x8b201bc58f0312 0xc5446b81b900ce 0xa0c13e8567019e) (w 0x34340c28c0f008e 0x23b201dc23f1a22 0x11e0c280d90932 0x1af42a6835d062d)) (q (w 0x19942f7899d15c2 0x60c4708431119e 0xb04141827d11da 0x274070406781b2) (w 0x15742cb8c9110f2 0x843cb406d8462 0x2960108798813b 0x20743d48cc10e6d)))) (q (q (q (w 0x38649b800c817b 0x144c1f684a90019 0x45e0b38b33126e 0x9e41d489650019) (w 0x115c070412982c2 0x139c00640e192ca 0x4c43ed412b8752 0xe00187f2825b)) (q (w 0x2c1a099c2910709 0x4400c4137882a 0x24a005c0150016 0xc44656401185b2) (w 0x24e0ec87ac802b 0xf3c034830b0681 0x1a643658378827b 0x229c0498b8b084e))) (q (q (w 0x5c409b86668127 0x24c13f862f0d32 0x88414c80c08127 0x30611f81990412) (w 0x23a433382230d31 0x6142514137961e 0x30409b809314e2 0x1c4c4088b0f03a2)) (q (w 0x10542fa4093847e 0x8fc38940c1848e 0x229c13d822e826f 0x2d1421b80cd072a) (w 0x3209fc615096a 0x3c464a4141895a 0x185c09141498382 0x53606f80188247))))) (q (q (q (q (w 0x19dc21880250cc9 0x28c0258be3070a 0x1672012c8e9047e 0xb4c07b415185a6) (w 0x8042f5841304fa 0x217c47082c10862 0x28c1ec80d90932 0xb4c019887c82af)) (q (w 0x2f1c2f5841304fa 0x238410082c10862 0x206c24c80d910be 0x152a0abc0a302ae) (w 0x19c2d585ef0346 0x21c3ef87d911c2 0x1e8c051852302ae 0x1f20abc01b0886))) (q (q (w 0x203200ac01501b2 0x54409407d808e 0x11c3eb401598c2 0x6c0ab807d002a) (w 0x9f407b40158f46 0xb042f5841300b6 0x36442f88e10402 0x6c05183d90932)) (q (w 0x542a084430f46 0x145200ac7970f4e 0x16e63f85b50612 0xb440bd827b0901) (w 0x1a40cd887c81ef 0x15c42f582d304fa 0x217c47084310582 0xc1a0abc4c701b2)))) (q (q (q (w 0x20d413e8651041a 0x238429d82c10bd6 0x8040ab80d910be 0x6c05184990f46) (w 0x1f5c07b87e082af 0x24d421888ed0582 0x55c0438cc5008e 0x10c200ac01b002a)) (q (w 0x36442f88e102a2 0x10c20a8c53b0402 0x364382887301ee 0x544098804d1476) (w 0x5405184430932 0x17443ef404d8036 0xb4413b837f0902 0x133c3278a9102f6))) (q (q (w 0x10c43eb802504f6 0xe429d8ced10e6 0x340c023885f0e0a 0x1f6c0438cc50496) (w 0x110c00a823f009a 0x60200ac01b0146 0x60c07886b705d2 0xa7c10f88af0dca)) (q (w 0x7041208c9504fe 0x136245849b0c3a 0xaca043c4eb12f9 0x382078c4df09c6) (w 0xa1434c40e18cbe 0x8b40dd40f784fe 0x546488800c8263 0x26820abc00b0d01)))))) (q (q (q (q (q (w 0x2c559415b8016 0x58600581da82bf 0x8c20b1c00b07c1 0x2c0ef41658016) (w 0x1d6005807482d3 0x27a036c00b00d9 0x37c091400b8016 0xfd448884be813f)) (q (w 0x59c03584e501fa 0x33c06a8c2881bf 0x1fc1724123847e 0x4962b181251512) (w 0x3ae07580e50ccd 0xda412183e9155d 0x2540dd416b8ac2 0x12bc0064095833a))) (q (q (w 0x7a078c4e301e2 0x21f20b7c4e50522 0x140dc4173870e 0x5840ab8cd682eb) (w 0x3740a641798912 0x106020843a81bb 0x5361288cf504a9 0xd440a40f381e6)) (q (w 0x14e4e380528303 0x2fa20c3c1810fc1 0xe1c0c6418983c2 0x63600a87ee8317) (w 0x63e1108c8d108d 0x88a0c8c2db1039 0x208a0c9c027106e 0x21f2010c7a30042)))) (q (q (q (w 0x2ac12b405380a6 0x2943f840ab9302 0x1c603887fe814b 0x2ae2d581890155) (w 0x101c3648ca3067d 0x20b406b886a8313 0xa1c02b40d7860e 0x4f45c240578c2e)) (q (w 0x17d429f8be30826 0x3dc33c81710182 0x28c4538873004e 0x340c11f861d1252) (w 0x204404980110942 0x63c5f8831e8023 0x1874494808f012e 0x24e26f800c811f))) (q (q (w 0x4ba04bc0150fd1 0x1fc2060c56f0ae6 0x163c45540f7802a 0x543cc412f850a) (w 0x36e06d87a8831f 0x1b12098c99d0261 0x16fc4e68a910a0a 0x229c0f28872832b)) (q (w 0x66e2da85848333 0xda093c1270491 0x6bc45a40378a3a 0x55446b41a38c3a) (w 0x5020aac61d1412 0x1341114141896a 0x13601185c30d3a 0x524037809510f9))))) (q (q (q (q (w 0xa204ac177007e 0x13404a8185043e 0x320c02a81770d8a 0xfa014c30d0046) (w 0xdc05881a300de 0x320c02a81770052 0x94a014c30d0046 0x1fca01bc24104fa)) (q (w 0x2943f2403f80e2 0x15600a87d0809b 0x10da037c09b0ff1 0x2743ea4071836e) (w 0x26e0108804812b 0xfc011802b0149 0xd74173409d85f2 0x1a7418386b700c2))) (q (q (w 0x6741a5865080c3 0x126c3c940b18b6e 0x4a632f81288293 0x5de3cd802f0f31) (w 0x24a44ad814f1285 0x17242d58b771952 0x26dc0b9414f8c3a 0xc1c63f88d3143e)) (q (w 0x554097821f01ae 0x9206bc61d030a 0x62097c4870522 0x56c27580bf0202) (w 0x10f4256814105e6 0x2fe30a841b10ce 0x20843688a6312a9 0x5560b380e08203)))) (q (q (q (w 0x1fa20adc06b0f51 0x11020b9c28712a2 0x2f2c209810300a2 0x66401b8c730bd6) (w 0x14616c80a301b2 0x45a081c0fd023d 0x59c32f80850256 0x20620d8080823f)) (q (w 0x542095c65b00d9 0xa0a8c0fd09da 0x54c0ca419d95aa 0xd4c1db8b1082a7) (w 0xc8c50882f31842 0x189413e8112832b 0x98421180e515be 0x28c11f829d03a2))) (q (q (w 0x2e1c00c41138036 0x2b3c056407f80fe 0x2f2404582bb0a06 0x1dc01a84c300e6) (w 0xd641db8b110796 0x3fc22d80790ac6 0x33043954077864a 0x22e00d88030f3a)) (q (w 0x208438f80af0f31 0xc9407f845b0986 0x2be19a80a10036 0x68e39781130f41) (w 0x22c01a8077015e 0x3fc22d84c3146a 0x44c3964077864a 0xb44469879f015f)))))))) (q (q (q (q (q (q (q (w 0x312a0d2c01b1266 0x32cc2bf80bd145a 0x1e7c0c28a1f15aa 0x2ba0d3c01b0146) (w 0x69406681a7117e 0x10c0458ae90bee 0x2c403b8a3500e6 0x3fc22d84c30036)) (q (w 0x20c0564043864a 0xf2c2ed847d0a06 0xd4c24182bb0296 0xc0c5e48b6f151e) (w 0x3c0458043154a 0xaac2618079000e 0x1dc19280ff08b6 0x130c51a81a30b92))) (q (q (w 0x3e19280ff08b6 0x6c46988210f3d 0x15941ab82d10346 0x28d403b800f0142) (w 0x1e4192845b0986 0x412007c33501fe 0x204447080d910be 0x86c14e87270087)) (q (w 0x6c05181a11872 0x1de16a879880e7 0x110c01a80730e3e 0x22fc14e872c80e7) (w 0x24ca03cc01b1872 0x2f43cc861501ba 0x234c1688ad5008e 0x6c03980790f3e)))) (q (q (q (w 0x16ac080801a80e7 0x2be40b8112815b 0x3c039872f0f42 0x28f4181400f8116) (w 0x11f415583c30906 0x1c07f80b702be 0x29b2003c3230c32 0x65c3968557030a)) (q (w 0x38c4218905053a 0xd5c23e82d105ea 0x186400d856102d6 0x2e1c00c81950646) (w 0x9ca039c00700fe 0x16a407181970d42 0xa744ef857d11a2 0x2de191861909a2))) (q (q (w 0x2dc39680470e4d 0x2ea05bc01b023a 0x61414e8aa10986 0x2dc400872b0206) (w 0x28c03980a1023a 0x640ca801b066a 0x1ce003807f170e 0x1cc38f80770f39)) (q (w 0x1fc5c38019032a 0x21d2003c00f000e 0x1c0b3865f0cd2 0x1ce057872e801f) (w 0x187400780a1015a 0x1c035801b017a 0x53c3d04077866a 0x28403b87a30e3e))))) (q (q (q (q (w 0x2f419a861d001e 0x1de003806b0036 0xfec3be816d020d 0x1fe5f580b5170e) (w 0x9cc261860d15a1 0x210c0cb80e31542 0x2be191861911a2 0xa7439681350e6d)) (q (w 0x47413a82d1015e 0x6c19a807f0142 0x1dc5f580b500d6 0x239c68f407f800e) (w 0x3c08e82750f3e 0x6c03f815b0c3a 0x1c03b8beb016a 0x303c09f8180800f))) (q (q (w 0x180427480cd001a 0x6c444886d04c6 0x8fc00384ed02b2 0x22fc40a400f8836) (w 0x2fa03bc01b103a 0x3c06e807716ba 0x3e56a8035000e 0x21b40a281190031)) (q (w 0x17dc30184e9196e 0x158c1488151001a 0x207403b8c39024a 0x13b40ac80fd0036) (w 0x13a4202407f800e 0x5a40a8800d0106 0x3f409285630b2e 0x196c003815909da)))) (q (q (q (w 0x22fc02187e68107 0x6c06080a30342 0x10c03e87e88087 0x1f6221801b0106) (w 0x4640a282af02d1 0x13a465b886d0032 0x54400685f70c06 0x56407e81250ac6)) (q (w 0x1fa041c00709da 0x1f6007807d15aa 0x1e6468a8b5d0019 0x1c276801b008e) (w 0x1fc06b87a880ff 0x1e7c3d088d305a2 0x1c09c80a300fa 0x6c04180c10b92))) (q (q (w 0x200c45f880080fb 0x6c041807d0f3a 0x9dc327802c80fb 0x133c26380250762) (w 0xe424c8199006e 0x6c68180a301b2 0x3c3f48817004b 0x4e422180ad1006)) (q (w 0x3e19a80a1000e 0x2641f8861500e1 0x13b419a801b0836 0xcc030402d800e) (w 0x10c42f585ef0002 0x198c03380ab006e 0x28c291806301b2 0x1e8c00381390886)))))) (q (q (q (q (q (w 0x1e6419a80a10b56 0x1e7a000c01b005a 0xb43cc8001008e 0x1e7456a801b0f52) (w 0x603e800f0f42 0x29c440080390fcd 0x28d4529801b0146 0x43c0668aa10986)) (q (w 0x58c443855f02b2 0xc8c5c380fd04e6 0x3e003861902a2 0x3c3ce88e10f31) (w 0x41398a53081e 0x2072000c00701fa 0x24d40bb400f82e6 0x28400780ad02b6))) (q (q (w 0x119c01780590646 0xcd4221800100d6 0xf44ba4001800e 0x48400c86010c0e) (w 0x38c005809f01ba 0x1ac00d86d100f2 0x432d80a90836 0x26cc61c400780e6)) (q (w 0x400d8097002a 0x2f4035808b000e 0x29c5ff40078036 0xe6c1c680dd09fa) (w 0x3421b8933090e 0x13ac27480871016 0xa4400f84c309ca 0x207403b8c390c2e)))) (q (q (q (w 0x56407e80010036 0x32c40bc400b8836 0x185432d81590876 0x55c2cf8074805b) (w 0x2d04357801f0c02 0x12d40a0839d09d6 0x196c30a80a9005a 0x3f4000841b0016)) (q (w 0x5bc61c400b82b2 0x6c07b881d1016 0xb60ac80fd0002 0x3540be89670261) (w 0x229c46280cd019e 0x59404682bd04f6 0x110c05180550086 0x196c2e4823f0002))) (q (q (w 0x30e414881a10436 0x2394382402f8036 0x20043f281650067 0xa5400f84c3005e) (w 0x461c88bf0522 0x1ac0ac80fd1a06 0x6c005802d0cb6 0xbc04b8802805f)) (q (w 0x4005802d00d6 0x5540454007800e 0x1c9a005c00715aa 0x3c61c829d126a) (w 0x2c003862d0036 0x236c1be80ee8017 0x13ac2748149001a 0xa4414a801f0762))))) (q (q (q (q (w 0x30e445f8c7f0436 0x4dc00080a30342 0x3f430e801b1a06 0x3bc122402d82b2) (w 0x33dc1be8617086e 0x13ac27480c51002 0xa4414a801f09ca 0x4dc0008c39117e)) (q (w 0x56407e801b1a06 0x200a017cad50836 0x172456a802f0252 0x401680968073) (w 0x1f941be819a807b 0x130c27280c508e2 0xa4414a801f0762 0x68461c88bf0436))) (q (q (w 0x340c09b80010146 0x10e0ac80fd0036 0x172401c803d001e 0x1e003800b0c5a) (w 0x6c61c80ad1215 0x2c089872e8017 0x2f4035808b025a 0x3e003801b0002)) (q (w 0x63425a82f715e9 0x13ac2748809001a 0x209c00f861300d6 0x22fc05682911026) (w 0x3f400d80011872 0xec400e403982b2 0x66401b81b30362 0x12c4db81230ace)))) (q (q (q (w 0x340c051850911a2 0x130c027401d8036 0x200c00e8291003e 0x205c40e881b00d6) (w 0x3f40ac80390fb2 0x4221800f0272 0x2c039400f800e 0xbc021400b800e)) (q (w 0x2032016c0ad005a 0x6c20d810900ae 0x44099801e805f 0x25c3f4880309ca) (w 0x1f6440b881b005e 0x4e407e8159005a 0x110c007861d0016 0x1e003801b0002))) (q (q (w 0xbac21d80cd10bd 0x106c30a853b090e 0x2e3d1801b0146 0x2c007c001031d) (w 0x16c26880fb0162 0x6c0ad87a90116 0x1c7c3d080010f2e 0xb656a800b800e)) (q (w 0x1e9c01681550f39 0x1e8c38f800b029e 0x2c19880070f42 0x1804545400b800e) (w 0x7c22e82a902ae 0x434119402d8cb6 0x1c0421d816107fa 0x13ac0468141001a))))))) (q (q (q (q (q (q (w 0x196c054802d0986 0x56407e80010f2e 0x24ca016c6150836 0xc406e810f098a) (w 0x301c10e82290e02 0x185401687a70b56 0x56c3d4879d001e 0x1e8400087970036)) (q (w 0x2c0ac80fd000e 0x1e9a017cad5005b 0x7c32f829116ee 0x1e7423384e5122a) (w 0x1c3d08001005e 0xb4005815901fa 0x1e003802d0662 0x27c398803b0e59))) (q (q (w 0x3e44218019053a 0x2e00d80a301c6 0x185400fc1130e6d 0x130c5888a350876) (w 0x37430c8b410102 0xb6003841b028e 0x4b439681850845 0x172414e819f013e)) (q (w 0x2c42189050032 0x28c01680e301f2 0x106c0a3801b0002 0xea005c4f3000e) (w 0x185c3f0881511e6 0x1945a28a350c2a 0x43c00684c3060a 0x24445a0808115d2)))) (q (q (q (w 0x28c00580fd02b2 0x37430c801b0002 0x2b54003841b028e 0x1ac010801e8017) (w 0x1ac2864021805a 0x8407181031086 0x42439a40218016 0x3c4006872d010a)) (q (w 0x20bc42d872b12e2 0x6c5a080810986 0x2c20d80070c32 0x197c39a402d8042) (w 0x1cb4006810908ae 0x247414e809f0276 0x40c421801902ce 0x6c01680e301f2))) (q (q (w 0x2c003841b028e 0x72c40040198042 0x2d1430a86171016 0x24444318b41001a) (w 0x374005801901fa 0x186400d841b028e 0xca41ce400b800e 0x1b401d87e68033)) (q (w 0x6c051818d0cb6 0x400a87eb000e 0x62c1cf40218016 0x9a465086bf18de) (w 0x133c263864f0d72 0xf6400e804f052a 0x110c05187f10042 0x340c02a80070a82))))) (q (q (q (q (w 0x543f581130036 0x5656a80010016 0x1ac404812b1001 0x202432d80488043) (w 0x403580950042 0x5400580070036 0x84411801e8043 0xb60058015009a)) (q (w 0x195c31185b10d71 0x6c05189d30caa 0x135418d8cbe805f 0x19bc361802f09b6) (w 0x74442180e501d6 0x1ac04a872b053a 0x150400080a3003e 0x2044221823f000e))) (q (q (w 0x6c0058015009a 0x7e00a809b005a 0x209c016c65f01bd 0x1c30c80211016) (w 0x7c0058015009a 0x10bc0bd80448043 0x183460e80d910e6 0x218c08a85fd081e)) (q (w 0x202c488801909ca 0x13400386190002 0x56407e800b002a 0x4bc44d402f803e) (w 0x13a40ae80c7028a 0x3f409c84430842 0x104c02f403182b2 0x14f4168842f0bd6)))) (q (q (q (w 0x28c1be85a1073e 0x3240a140378c26 0x1ec04884630546 0xdc062800d0652) (w 0x39c0bd870b0062 0x9f443985210c26 0x1c1406c88010506 0xbc035809500a2)) (q (w 0x7c07e81590042 0x40268d030136 0x2c00386190036 0x44c393401f802a) (w 0x2c00f89350fd6 0x2c1c2098b848043 0x1a643368171027a 0xbe069829500ba))) (q (q (w 0xb63f2802d0fdd 0x21ac1c283af01e9 0x32018c0a3105a 0x3f430c89110032) (w 0x186449a802c801b 0x7c00a800b000e 0x92434c40198042 0xa1c0a281710222)) (q (w 0xfd42fa82af05c2 0x1874431800d081e 0x1fac3f280131a06 0x18642a084430036) (w 0x56407e8139047e 0x4401780308027 0x18740de88110942 0x28c40287d51a06)))))) (q (q (q (q (q (w 0x4e42a080010886 0x4dc01080190026 0x1c0058015003e 0xa5419b40018036) (w 0x340c30e8031160e 0x103c1be85750112 0x4c0008863001a 0x4dc01081390032)) (q (w 0x8fc0058015003e 0x150400d84430146 0x1c7a000c0070c32 0x10ec00684870a76) (w 0x18540a380dd168a 0x1ea43ce800f0836 0x2e000800702b6 0x384198400d95aa))) (q (q (w 0x3e0b3800b0002 0x27c4dd809301d1 0x51c48e879f01ba 0x1c00d841b0212) (w 0x400787a70016 0x2c006879d0662 0xac39b40018002 0x44a003c0010e52)) (q (w 0x3ca005c00100de 0x27a426589d30172 0x8fc000806f0146 0x285a006c01b1a06) (w 0x186c37482011872 0x25d434a84870522 0xa0c13e8179057a 0x6c681815904f6)))) (q (q (q (w 0x4c2007c1650cb6 0x1414a869d02a6 0x21040c886d11872 0x33c06a817b02fa) (w 0x1f4c00788a7118a 0x1ff401d80d1006a 0x2c003806f0146 0x343ff86151a06)) (q (w 0x2412002c0010036 0x33c025819f02ea 0x29c4688814d0506 0xd406881851a1a) (w 0x8fc000801b0146 0x1a40da8566801f 0x31bc02983871296 0x193c60382691942))) (q (q (w 0x13c14a84cf098e 0x3c3e983d9003a 0x340c00687ff000a 0x4037801b0146) (w 0x1600080db0016 0x5f40c183b31a09 0x209c0858423030e 0x28c3e08007023e)) (q (w 0x27a404e800300de 0x6c11f8001007e 0x1600080db000a 0x6c01a81090fe9) (w 0xd439640078002 0xec3fa400b8e4a 0x6c0518035000e 0x1ca2003c0010ff2))))) (q (q (q (q (w 0x45c08f84c3105e 0xc05980010cbe 0x400387d315aa 0x47c01d800a800f) (w 0x2e00d80a30142 0x124c25381c70311 0x33c06a884912ce 0x2db41438423019a)) (q (w 0x6c11f89e90146 0x1094051800b0076 0x456a800302ce 0x2e003801b0f82) (w 0x2c398811f103d 0x1f040008ad50006 0x3542a1400b800e 0x28c5b68423019e))) (q (q (w 0x3e00d823f13d2 0x2c7a008c01b0212 0x28d44f884870986 0x59c005801113f2) (w 0x1c0008ad50006 0x40ce4007800a 0x17cc60b400b800a 0x1bac34c85950e26)) (q (w 0x754051802901da 0x6c416829708e2 0x26406182588023 0x47c261871f0022) (w 0x6c005865f022e 0x1e6c3d180050c5a 0x4600387a70002 0x4e00080170f35)))) (q (q (q (w 0x121c17b80cb0081 0x9c1118193019a 0x4c09c808f0c2e 0xd430b811b0e02) (w 0x2c084879f0132 0x1c3d1879b0022 0x6c00080a3000a 0x1bc08987b4800b)) (q (w 0xca003c0050002 0x1b40c88c390522 0x6c0ac865b02ca 0x43f1817f0526) (w 0x2c02380d08017 0x1ed400d87e30ffa 0x34002800102fe 0x1400187b5000e))) (q (q (w 0x40018ad50002 0x13cc04e817e800f 0x2e0008005000e 0x400281c3000d) (w 0x21240938ade800f 0x2db41438423019e 0x1fac11f89e90146 0x6c3da80070046)) (q (w 0x1e00280010016 0x143da87f90225 0x943da400b8002 0x1f8c3fc8003000e) (w 0x2e0058001000a 0xc0058ad50019 0xe00080050f6a 0x2e00080050386))))))))) (q (w 0x2943f5810b001d 0x1c001800b0046 0x6c00080050f6a 0x12) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h96 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2506713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4133,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),Z2055,(R u121 Z2935 121)⟩,⟨(R u76 Z185 76),(R u14 Z1510 14),(R u101 Z2317 101),Z3470⟩,⟨Z551,Z1762,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3902 u91 91)⟩,⟨Z896,(R u37 Z1907 37),Z2764,(R Z4039 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4155,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨Z371,(R Z1574 u32 32),Z2346,Z3545⟩,⟨(R u14 Z672 14),Z1798,(R u121 Z2516 121),Z3967⟩,⟨Z945,Z1958,Z2796,(R Z4058 u91 91)⟩⟩,⟨⟨Z87,(R u57 Z1242 57),(R Z2169 u108 108),Z3206⟩,⟨(R u65 Z440 65),(R u37 (R u1 Z1666 1) 37),(R Z2381 u78 78),Z3649⟩,⟨Z771,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2594,(R Z3985 u91 91)⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),Z2842,Z4090⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3317⟩,⟨(R (R Z510 u78 78) u90 90),Z1730,Z2412,Z3774⟩,⟨(R u96 Z813 96),(R u37 Z1879 37),Z2679,(R Z4020 u84 84)⟩,⟨(R u21 Z1078 21),Z2033,Z2908,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4137,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),Z2059,(R u121 Z2939 121)⟩,⟨Z331,(R u14 Z1520 14),Z2330,Z3495⟩,⟨(R u76 Z596 76),Z1771,Z2463,Z3908⟩,⟨Z901,(R u37 Z1913 37),Z2768,(R Z4043 u90 90)⟩⟩,⟨⟨(R u1 Z45 1),Z1201,Z2135,(R u121 Z3138 121)⟩,⟨Z402,(R u96 (R u92 Z1633 92) 96),Z2356,Z3608⟩,⟨(R u14 Z681 14),Z1808,Z2551,Z3971⟩,⟨Z959,(R u37 Z1969 37),Z2806,(R Z4063 u91 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1256,Z2188,Z3210⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1692 65) 101),Z2387,Z3665⟩,⟨Z775,Z1850,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3994⟩,⟨(R u85 Z1060 85),Z2009,Z2859,Z4095⟩⟩,⟨⟨Z151,Z1447,(R u37 Z2281 37),Z3322⟩,⟨Z528,Z1737,Z2421,Z3820⟩,⟨(R u96 Z823 96),(R u101 Z1889 101),(R (R Z2698 u84 84) u124 124),(R Z4024 u84 84)⟩,⟨(R u21 Z1085 21),Z2043,(R u57 Z2923 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨Z335,Z1553,(R u14 Z2336 14),Z3505⟩,⟨Z618,Z1775,(R Z2483 u108 108),Z3913⟩,⟨Z908,(R u101 Z1935 101),Z2776,(R Z4048 u90 90)⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1217 96),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3178⟩,⟨(R u1 Z408 1),(R u96 (R u92 Z1643 92) 96),Z2367,Z3613⟩,⟨(R u14 Z687 14),Z1814,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3975⟩,⟨Z990,(R u37 Z1974 37),(R u63 Z2814 63),Z4082⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z466 14),Z1712,(R u63 Z2392 63),Z3689⟩,⟨Z786,(R Z1865 u108 108),Z2641,Z4002⟩,⟨(R u85 Z1065 85),Z2019,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4103⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1462 21),(R u37 Z2296 37),Z3328⟩,⟨Z532,Z1752,(R Z2434 u127 127),Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37),(R Z4028 u84 84)⟩,⟨(R u85 Z1107 85),Z2047,(R u57 Z2927 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1169 85),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z346,Z1570,(R u14 Z2342 14),Z3521⟩,⟨Z657,Z1788,(R Z2487 u108 108),Z3962⟩,⟨Z941,(R u101 Z1939 101),Z2791,(R Z4054 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1228 96),(R Z2165 u108 108),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u96 (R u92 Z1650 92) 96),(R Z2377 u78 78),Z3641⟩,⟨Z724,Z1825,Z2590,(R Z3981 u84 84)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u63 Z2826 63),Z4086⟩⟩,⟨⟨(R u65 Z125 65),Z1353,(R Z2217 u108 108),Z3304⟩,⟨(R u14 Z478 14),Z1726,(R u63 Z2401 63),Z3756⟩,⟨(R u96 (R u76 Z809 76) 96),(R Z1869 u108 108),Z2645,Z4010⟩,⟨(R u85 Z1073 85),Z2028,Z2888,Z4107⟩⟩,⟨⟨(R u76 Z176 76),(R u85 Z1490 85),(R u101 Z2310 101),Z3425⟩,⟨(R u76 Z542 76),Z1756,Z2444,Z3897⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101),(R (R Z4034 u90 90) u91 91)⟩,⟨(R u85 Z1111 85),Z2051,(R u121 Z2931 121),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1133 21),Z2056,(R u121 Z2936 121)⟩,⟨(R Z190 u84 84),(R u14 Z1517 14),(R u101 Z2320 101),Z3488⟩,⟨Z556,Z1763,(R (R Z2459 u64 64) u176 176),Z3905⟩,⟨Z897,(R u37 Z1908 37),Z2765,(R Z4040 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4158,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1192,(R u121 Z2106 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z386,(R u96 Z1582 96),(R u14 Z2347 14),Z3546⟩,⟨(R u14 Z674 14),Z1799,Z2541,Z3968⟩,⟨Z946,(R u37 Z1959 37),Z2797,(R Z4059 u91 91)⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2170,Z3207⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),Z2382,Z3651⟩,⟨Z772,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2606,(R Z3986 u91 91)⟩,⟨(R u21 Z1052 21),(R u101 Z1998 101),(R Z2853 u127 127),Z4092⟩⟩,⟨⟨Z139,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2222,Z3318⟩,⟨Z512,Z1732,Z2413,Z3810⟩,⟨(R u96 (R u76 Z820 76) 96),(R u37 Z1880 37),Z2685,(R Z4021 u84 84)⟩,⟨(R u21 Z1080 21),Z2034,Z2909,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4139,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1143 21),Z2060,(R u121 Z2940 121)⟩,⟨Z332,(R u96 Z1530 96),Z2332,Z3496⟩,⟨(R u92 (R u76 Z603 76) 92),Z1772,Z2475,Z3909⟩,⟨Z903,(R u101 Z1932 101),Z2769,(R Z4044 u90 90)⟩⟩,⟨⟨(R Z61 u130 130),(R Z1203 u32 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3155 u127 127)⟩,⟨Z403,(R u96 Z1636 96),Z2358,Z3610⟩,⟨(R u14 Z683 14),Z1809,Z2560,Z3972⟩,⟨Z962,(R u37 Z1970 37),(R u63 Z2811 63),Z4079⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1282 u90 90) u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z3225 63)⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),(R u63 Z2388 63),Z3666⟩,⟨Z777,Z1851,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3996⟩,⟨(R u85 Z1061 85),Z2011,Z2862,Z4096⟩⟩,⟨⟨Z153,(R u21 Z1449 21),(R u37 Z2284 37),Z3323⟩,⟨Z529,Z1749,Z2426,Z3821⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R (R Z2699 u84 84) u124 124),(R Z4025 u84 84)⟩,⟨(R u85 Z1103 85),Z2044,(R u57 Z2924 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1166 85),(R u57 Z2070 57),(R u121 Z2977 121)⟩,⟨Z336,Z1565,(R u14 Z2339 14),Z3506⟩,⟨(R u14 Z621 14),Z1782,(R Z2484 u108 108),Z3914⟩,⟨Z928,(R u101 Z1936 101),Z2777,(R Z4051 u91 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1218,Z2150,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z411 1),(R u96 (R u92 Z1645 92) 96),Z2369,Z3632⟩,⟨(R u14 Z690 14),Z1817,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3976⟩,⟨Z992,(R Z1983 u167 167),(R u63 Z2815 63),Z4083⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z469,Z1723,(R u63 Z2394 63),Z3690⟩,⟨(R u14 Z792 14),(R Z1866 u108 108),Z2642,Z4004⟩,⟨(R u85 Z1066 85),Z2022,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4104⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1467 21),(R Z2299 u173 173),Z3351⟩,⟨(R Z533 u12 12),Z1753,Z2435,Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37),(R Z4029 u84 84)⟩,⟨(R u85 Z1108 85),Z2048,(R u57 Z2928 57),Z4124⟩⟩⟩,⟨⟨⟨⟨Z35,Z4150,Z35,Z35⟩,Z1180,(R u121 Z2093 121),Z3105⟩,⟨(R Z349 u69 69),(R u63 Z1571 63),Z2343,Z3522⟩,⟨Z660,Z1791,Z2488,(R Z3963 u84 84)⟩,⟨Z942,(R u101 Z1940 101),Z2792,(R Z4055 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1231 u84 84),(R Z2166 u108 108),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z429 u137 137),(R u96 (R u92 Z1651 92) 96),(R Z2378 u78 78),Z3642⟩,⟨Z730,Z1831,Z2591,(R Z3982 u84 84)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1988 101),Z2829,Z4087⟩⟩,⟨⟨(R u65 Z127 65),Z1355,(R Z2218 u108 108),(R u96 Z3305 96)⟩,⟨Z479,Z1727,(R u63 Z2402 63),Z3767⟩,⟨(R u76 Z810 76),(R Z1870 u108 108),Z2646,Z4014⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2029,Z2897,Z4108⟩⟩,⟨⟨(R u76 Z178 76),Z1500,(R u101 Z2311 101),Z3427⟩,⟨(R u76 Z543 76),Z1758,Z2450,Z3899⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),(R Z4036 u90 90)⟩,⟨(R u85 Z1112 85),Z2052,(R u121 Z2932 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4135,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),Z2057,(R u121 Z2937 121)⟩,⟨(R u14 Z264 14),Z1518,Z2325,Z3489⟩,⟨(R u76 Z593 76),Z1765,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3906⟩,⟨Z898,(R u37 Z1910 37),Z2766,(R Z4041 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4159,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1194,Z2117,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z400,(R u96 Z1587 96),(R u14 Z2348 14),Z3559⟩,⟨(R u14 Z677 14),Z1800,Z2547,Z3969⟩,⟨Z954,(R u37 Z1960 37),Z2802,(R Z4060 u91 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),Z2181,Z3208⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1677 1) 37),Z2383,Z3661⟩,⟨Z773,Z1845,Z2607,Z3991⟩,⟨(R u21 Z1057 21),(R u101 Z1999 101),(R Z2856 u127 127),Z4093⟩⟩,⟨⟨Z141,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,Z3319⟩,⟨Z524,Z1734,Z2415,Z3816⟩,⟨(R u76 Z821 76),(R u37 Z1885 37),(R (R Z2695 u84 84) u124 124),(R Z4022 u84 84)⟩,⟨(R u21 Z1081 21),Z2035,Z2910,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),Z2061,(R u121 Z2942 121)⟩,⟨Z333,(R u96 Z1541 96),(R u14 Z2333 14),Z3500⟩,⟨(R u92 (R u76 Z605 76) 92),Z1773,Z2476,Z3910⟩,⟨Z904,(R u101 Z1933 101),Z2770,(R Z4045 u90 90)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1206 u32 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨Z404,(R u96 (R u92 Z1637 92) 96),Z2361,Z3611⟩,⟨(R u14 Z684 14),Z1811,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3973⟩,⟨Z981,(R u37 Z1971 37),Z2812,Z4080⟩⟩,⟨⟨(R u1 Z103 1),Z1294,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 Z3227 63)⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),Z2389,Z3668⟩,⟨(R u14 Z779 14),Z1854,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3998⟩,⟨(R u85 Z1062 85),Z2016,Z2863,Z4099⟩⟩,⟨⟨Z157,(R u21 Z1452 21),(R u37 Z2287 37),Z3325⟩,⟨Z530,Z1750,(R Z2429 u127 127),Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2700,(R Z4026 u84 84)⟩,⟨(R u85 Z1105 85),Z2045,(R u57 Z2925 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R u121 Z2978 121)⟩,⟨Z343,(R u63 Z1566 63),Z2340,Z3517⟩,⟨(R Z644 u5 5),Z1785,Z2485,Z3916⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 Z1937 101),Z2778,(R Z4052 u91 91)⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1222 96),Z2161,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z415 1),(R u96 Z1648 96),Z2372,Z3635⟩,⟨(R (R u14 Z692 14) u142 142),Z1818,Z2588,Z3977⟩,⟨Z1001,(R u101 Z1985 101),(R u63 Z2823 63),Z4084⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2211,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z476 14),Z1724,(R u63 Z2398 63),Z3696⟩,⟨(R (R Z802 u12 12) u32 32),Z1867,Z2643,Z4007⟩,⟨(R u85 Z1068 85),Z2023,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4105⟩⟩,⟨⟨(R u76 Z172 76),(R Z1470 u157 157),(R u101 Z2304 101),Z3352⟩,⟨(R Z534 u12 12),Z1754,Z2437,Z3866⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),(R Z4030 u84 84)⟩,⟨(R u85 Z1109 85),Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R u121 Z2096 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z353,(R u63 Z1572 63),(R u14 Z2344 14),Z3524⟩,⟨(R (R Z668 u69 69) u78 78),Z1796,(R u57 Z2490 57),(R Z3964 u90 90)⟩,⟨Z943,(R u101 Z1941 101),Z2793,(R Z4056 u91 91)⟩⟩,⟨⟨(R u65 Z70 65),Z1235,(R Z2167 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R u96 Z1656 96),(R Z2379 u78 78),Z3644⟩,⟨Z736,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2592,(R Z3983 u90 90)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1995 101),Z2838,Z4088⟩⟩,⟨⟨(R u65 Z128 65),Z1358,(R Z2219 u108 108),(R u96 Z3306 96)⟩,⟨(R u76 Z489 76),Z1728,Z2404,Z3769⟩,⟨(R u96 Z811 96),(R u37 Z1873 37),Z2674,(R (R Z4017 u84 84) u90 90)⟩,⟨Z1076,Z2030,Z2906,Z4109⟩⟩,⟨⟨Z180,(R u14 Z1506 14),(R u101 Z2313 101),Z3430⟩,⟨(R u76 Z545 76),Z1760,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3900 u84 84)⟩,⟨Z894,Z1905,(R u101 (R u85 Z2746 85) 101),(R Z4037 u90 90)⟩,⟨Z1129,Z2053,(R u121 Z2933 121),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1141 21),Z2058,(R u121 Z2938 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u14 Z1519 14),Z2329,Z3491⟩,⟨(R u92 (R u76 Z594 76) 92),Z1770,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨Z899,(R u37 Z1911 37),Z2767,(R Z4042 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1195,Z2124,(R u121 Z3137 121)⟩,⟨Z401,(R (R Z1605 u91 91) u127 127),(R u14 Z2349 14),Z3561⟩,⟨(R u14 Z678 14),Z1801,Z2548,Z3970⟩,⟨Z956,(R u37 Z1961 37),Z2803,(R Z4061 u91 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),Z2183,Z3209⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1678 1) 37),(R u63 Z2385 63),Z3663⟩,⟨Z774,Z1848,Z2610,Z3992⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R Z2858 u127 127),Z4094⟩⟩,⟨⟨Z147,(R (R Z1367 u59 59) u155 155),(R u37 Z2278 37),Z3321⟩,⟨Z525,Z1735,Z2417,Z3817⟩,⟨(R u96 (R u76 Z822 76) 96),(R u37 (R Z1888 u5 5) 37),(R (R Z2697 u84 84) u124 124),(R Z4023 u84 84)⟩,⟨(R u21 Z1083 21),Z2042,Z2911,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u151 151),Z2064,(R u121 Z2944 121)⟩,⟨Z334,(R (R Z1551 u78 78) u90 90),Z2335,Z3501⟩,⟨(R (R u76 Z613 76) u108 108),Z1774,(R Z2482 u108 108),Z3912⟩,⟨Z906,(R u101 Z1934 101),Z2771,(R Z4046 u90 90)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1216 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3168⟩,⟨Z405,(R u96 (R u92 Z1639 92) 96),Z2366,Z3612⟩,⟨(R u14 Z686 14),Z1813,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3974⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1972 37),Z2813,Z4081⟩⟩,⟨⟨(R u1 Z104 1),Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 Z3231 63)⟩,⟨(R u14 Z465 14),(R u101 (R u65 Z1704 65) 101),(R u63 Z2390 63),Z3670⟩,⟨(R u14 Z781 14),Z1857,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4000⟩,⟨(R u85 Z1064 85),Z2017,Z2875,Z4100⟩⟩,⟨⟨Z160,(R u21 Z1458 21),(R u37 Z2290 37),Z3327⟩,⟨Z531,Z1751,(R Z2432 u127 127),Z3824⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37),(R Z4027 u84 84)⟩,⟨(R u85 Z1106 85),Z2046,(R u57 Z2926 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u121 Z2980 121)⟩,⟨Z344,(R u63 Z1569 63),Z2341,Z3519⟩,⟨Z656,Z1787,(R Z2486 u108 108),Z3961⟩,⟨Z936,(R u101 Z1938 101),Z2790,(R Z4053 u91 91)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1223 96),(R Z2164 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R u96 (R u92 Z1649 92) 96),Z2376,Z3639⟩,⟨(R (R u14 Z694 14) u142 142),Z1822,Z2589,Z3979⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u63 Z2824 63),Z4085⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2213,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u14 Z477 14),Z1725,(R u63 Z2399 63),Z3752⟩,⟨(R u76 Z808 76),(R Z1868 u108 108),Z2644,Z4008⟩,⟨(R u85 Z1069 85),Z2025,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4106⟩⟩,⟨⟨Z174,(R u85 Z1487 85),(R u101 Z2307 101),Z3424⟩,⟨(R u76 Z539 76),Z1755,Z2439,Z3868⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),(R Z4032 u84 84)⟩,⟨(R u85 Z1110 85),Z2050,(R u121 Z2930 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4154,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1188,(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨Z370,(R u63 Z1573 63),(R u14 Z2345 14),Z3525⟩,⟨(R (R Z669 u69 69) u78 78),Z1797,Z2511,(R Z3965 u91 91)⟩,⟨Z944,Z1957,Z2794,(R Z4057 u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1239 57),Z2168,Z3205⟩,⟨(R u65 Z437 65),Z1659,(R Z2380 u78 78),Z3645⟩,⟨Z765,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2593,(R Z3984 u90 90)⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),Z2839,Z4089⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2220 u108 108),(R u96 Z3310 96)⟩,⟨(R u76 Z500 76),Z1729,Z2409,Z3773⟩,⟨Z812,(R u37 Z1875 37),Z2676,(R (R Z4018 u84 84) u91 91)⟩,⟨(R u21 Z1077 21),Z2031,Z2907,Z4110⟩⟩,⟨⟨(R u76 Z182 76),Z1507,(R u101 Z2316 101),Z3446⟩,⟨(R u76 Z547 76),Z1761,(R (R Z2457 u44 44) u176 176),(R Z3901 u90 90)⟩,⟨Z895,(R u37 Z1906 37),Z2753,(R Z4038 u90 90)⟩,⟨(R u21 Z1130 21),Z2054,(R u121 Z2934 121),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
