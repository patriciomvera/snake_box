import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2744255 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094009381) (lf 51682885648406) (lf 3211583)) (node (lf 84122371432583) (lf 4228341811) (lf 52232909938719) (lf 83572547584016)) (node (lf 117108257235077) (lf 97926681115943859833552900) (lf 13429788191944845393964) (lf 11274616867)) (node (lf 417827) (lf 14832771277) (lf 3227907) (lf 1597547))) (node (node (lf 1335443) (lf 7449468967) (lf 6376087579) (lf 3162443)) (node (lf 25840603766799) (lf 8389107757) (lf 9445746397716005191888) (lf 10200793112)) (node (lf 10268893331) (lf 56630687883271) (lf 15906513073) (lf 15301640227)) (node (lf 99517413531813) (lf 14966972615) (lf 3293455) (lf 14227914836))) (node (node (lf 13221601413) (lf 11879686289) (lf 68725987057693) (lf 3277149)) (node (lf 10403111059) (lf 4228341791) (lf 59380406452260) (lf 10469228572)) (node (lf 7969822190145161576584) (lf 7969930299079227113608) (lf 8523833435) (lf 11274993704)) (node (lf 11342766215) (lf 114912858284177) (lf 3195173) (lf 138553498501216))) (node (node (lf 1122313) (lf 101716973625493) (lf 139103322218701) (lf 3244397)) (node (lf 46731190509573) (lf 565315) (lf 15638241481) (lf 286750)) (node (lf 103914386186381) (lf 1794253) (lf 140754468700348) (lf 138550545711156)) (node (lf 8560118009301034107016) (lf 51132995510293) (lf 3326251) (lf 8560118009301034107016)))) (node (node (node (lf 286727) (lf 3984766962290204639244) (lf 123709622493337) (lf 3178821)) (node (lf 84122371432581) (lf 12685107355) (lf 69825364418591) (lf 10939924496)) (node (lf 117110136283269) (lf 125907571875973) (lf 16980484269) (lf 548899)) (node (lf 1351717) (lf 5436465223) (lf 3318163) (lf 1597566))) (node (node (lf 1409359877) (lf 12819226767) (lf 1810525) (lf 3293515)) (node (lf 360314359609671692) (lf 95509714816837451367415836) (lf 9445746397715736690848) (lf 98966247473176)) (node (lf 13745371906056) (lf 113263053914246) (lf 1153052362061512880) (lf 876579)) (node (lf 125906229502117) (lf 14966972559) (lf 3277077) (lf 14228111444))) (node (node (lf 1105927) (lf 3959840787) (lf 68725718491165) (lf 3211615)) (node (lf 29138736029715) (lf 8523341855) (lf 129757943210148) (lf 98966515908636)) (node (lf 50029859676187) (lf 8560262142083443753096) (lf 2072701) (lf 11275165736)) (node (lf 26940786663433) (lf 15101206729) (lf 3326245) (lf 138553766936676))) (node (node (lf 40133852209159) (lf 101167217803412) (lf 139103053717661) (lf 3211631)) (node (lf 83418980732527781374738436) (lf 1614019) (lf 128108407095464) (lf 548894)) (node (lf 34636696870935) (lf 1053962173398220994) (lf 69827243663423) (lf 14227767363)) (node (lf 876589) (lf 50583239688212) (lf 3326257) (lf 876589)))) (node (node (node (lf 9518817198302440767492) (lf 11611185293) (lf 123159866671256) (lf 3293509)) (node (lf 110511187435657) (lf 8389107771) (lf 105785658223678075989245982) (lf 109960827043856)) (node (lf 47830433718291) (lf 8412670172895966150788) (lf 69826438291535) (lf 13422362659)) (node (lf 55528894308389) (lf 7449731143) (lf 3211529) (lf 125357748158536))) (node (node (lf 4630618117) (lf 3288719377) (lf 68725718605909) (lf 3244369)) (node (lf 7674638256168252850312) (lf 103915996946589) (lf 1876069) (lf 10201251864)) (node (lf 1677885448) (lf 44535120453641) (lf 1007667) (lf 16912769148)) (node (lf 8412526040113556504708) (lf 53331750395977) (lf 3227927) (lf 876630))) (node (node (lf 2617434119) (lf 33538661834773) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 46732801122323) (lf 4228358193) (lf 61029808365639) (lf 116558702215196)) (node (lf 1286173) (lf 876621) (lf 68726792364093) (lf 13087703092)) (node (lf 26391030841352) (lf 5839167571) (lf 3260711) (lf 16912449638))) (node (node (lf 40133852209157) (lf 12416622761) (lf 69825498701915) (lf 3309935)) (node (lf 117108257235091) (lf 55530505183301) (lf 876643) (lf 704542)) (node (lf 88521223381137) (lf 7315529805) (lf 69827176546366) (lf 15033172035)) (node (lf 483363) (lf 120960776315028) (lf 3309875) (lf 483363)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 8255152219) (lf 3227975)) (node (lf 9887797121270329483268) (lf 4094074925) (lf 53332622934096) (lf 125353990062096)) (node (lf 47830836371475) (lf 56630687899719) (lf 16040714415) (lf 704547)) (node (lf 55528894275589) (lf 7449731087) (lf 3195149) (lf 13422805064))) (node (node (lf 9463472261) (lf 3288670225) (lf 68725987057749) (lf 3277139)) (node (lf 1812127763) (lf 851282596235411612) (lf 59930162274341) (lf 10201423896)) (node (lf 6789122479188201341064) (lf 43985364631560) (lf 67076786634802) (lf 11274838056)) (node (lf 56627600613383) (lf 12396576851988690042896) (lf 3244315) (lf 125359358771296))) (node (node (lf 11208302727) (lf 32988906012692) (lf 139103053766869) (lf 3309923)) (node (lf 29138736029701) (lf 4161241136) (lf 60480052543558) (lf 10469818396)) (node (lf 51131384569877) (lf 876635) (lf 563017030879117372) (lf 123157382692916)) (node (lf 8560118009301034123428) (lf 5839151123) (lf 3195179) (lf 1032299))) (node (node (lf 40134926082057) (lf 4228358203) (lf 53332690001951) (lf 3195259)) (node (lf 86321931657349) (lf 55531042086981) (lf 68726792429645) (lf 876574)) (node (lf 88521156264080) (lf 5167947789) (lf 17249042656) (lf 835651)) (node (lf 3288703013) (lf 52232641470535) (lf 3244349) (lf 3288703013))))) (node (node (node (node (lf 155653) (lf 3020201997) (lf 47834259308566) (lf 3277119)) (node (lf 92919001325703) (lf 8254906427) (lf 69825364451359) (lf 85771570872336)) (node (lf 117110136316053) (lf 117111747322053) (lf 16980484325) (lf 11275624488)) (node (lf 811043) (lf 14832738501) (lf 3252619) (lf 16912449603))) (node (node (lf 1597587) (lf 7449600047) (lf 4501428942933745877018) (lf 3195211)) (node (lf 9961593105863934074886) (lf 8389107741) (lf 8302034753247350751392) (lf 10200834072)) (node (lf 10268893319) (lf 98530627489893313900199942) (lf 1153052362330144976) (lf 15302156388)) (node (lf 99517145063557) (lf 16040714439) (lf 3326223) (lf 14227955796))) (node (node (lf 11074183301) (lf 11879653521) (lf 68725718556749) (lf 3293533)) (node (lf 84672462880915) (lf 8523341883) (lf 128108474179749) (lf 10469269532)) (node (lf 7969822190145161560200) (lf 8560226109437932765320) (lf 8523833403) (lf 123156577386536)) (node (lf 1384489) (lf 15101206735) (lf 3227941) (lf 15033417824))) (node (node (lf 13745036271623) (lf 103915996881045) (lf 139103322218653) (lf 3309933)) (node (lf 46732801187861) (lf 581699) (lf 15638241449) (lf 1335326)) (node (lf 8117288054694580748428) (lf 1695939) (lf 139104060407996) (lf 12080627764)) (node (lf 385069) (lf 50583239802948) (lf 3178801) (lf 385069)))) (node (node (node (lf 548871) (lf 12685025453) (lf 119311307448473) (lf 3195205)) (node (lf 92919001325701) (lf 1548349) (lf 69825364353055) (lf 92368640737296)) (node (lf 6641530511650192507012) (lf 125908377247941) (lf 139104127590573) (lf 1597475)) (node (lf 29140078370853) (lf 6376005711) (lf 3326211) (lf 116561655005256))) (node (node (lf 2483101701) (lf 1450033) (lf 53332555817045) (lf 3342667)) (node (lf 114908697043081) (lf 103916399665309) (lf 9445746396616225063072) (lf 13087473688)) (node (lf 1677901844) (lf 1646665) (lf 1153051262549885104) (lf 1335403)) (node (lf 125906229436549) (lf 1712209) (lf 3293461) (lf 15033172054))) (node (node (lf 1543577607) (lf 11289668610479358230546) (lf 105180088500219139439820828) (lf 3244383)) (node (lf 46730922074131) (lf 69823216705567) (lf 127558718357668) (lf 10469531676)) (node (lf 10404224882845128286226) (lf 647245) (lf 68727732019293) (lf 138549740404776)) (node (lf 26940786647049) (lf 123709085524113) (lf 3162407) (lf 15301853284))) (node (node (lf 40134925950983) (lf 103366241058964) (lf 9298167940976811278492) (lf 3244399)) (node (lf 83418980840616371454885892) (lf 1630403) (lf 1925227) (lf 1597470)) (node (lf 52231030431767) (lf 1679437) (lf 69827243532351) (lf 14228676692)) (node (lf 385059) (lf 121510599237781) (lf 3195187) (lf 385059)))) (node (node (node (lf 1106053) (lf 15906349229) (lf 123159866572952) (lf 3342661)) (node (lf 110512261177481) (lf 33539064504349) (lf 14967062734) (lf 116557896908816)) (node (lf 17044108140551) (lf 1630279) (lf 69826438291503) (lf 13423108168)) (node (lf 55528088969221) (lf 5302181903) (lf 3227913) (lf 13422608456))) (node (node (lf 2483200005) (lf 3288703017) (lf 51133398294557) (lf 3260753)) (node (lf 7674638256168252833928) (lf 139100905971885) (lf 59930162520133) (lf 123155503644696)) (node (lf 119307280507017) (lf 44535120437257) (lf 811091) (lf 1032227)) (node (lf 1368103) (lf 44535388905489) (lf 3277079) (lf 1925206))) (node (node (lf 4764917767) (lf 29140480991253) (lf 105181121531399715324264476) (lf 3342687)) (node (lf 15944596496389) (lf 4161241136) (lf 61029808365607) (lf 10469687324)) (node (lf 33537051025429) (lf 647235) (lf 68727664902236) (lf 109963242962996)) (node (lf 26391030824968) (lf 6107603027) (lf 3309863) (lf 1032294))) (node (node (lf 22541666230281) (lf 12416622745) (lf 53332690034719) (lf 3342703)) (node (lf 99516339626131) (lf 55531042054213) (lf 1007723) (lf 15033171998)) (node (lf 123705863938201) (lf 5436448781) (lf 69827176415294) (lf 15033983072)) (node (lf 876603) (lf 118761551593620) (lf 3326259) (lf 876603)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 6241869851) (lf 3260743)) (node (lf 9887797121271134789636) (lf 4094074909) (lf 6510329948) (lf 138548129792016)) (node (lf 47830836371463) (lf 47833655336967) (lf 17248919785) (lf 1335382)) (node (lf 88253503491431971867082756) (lf 4058707078566841466894) (lf 3293453) (lf 14227783764))) (node (node (lf 10000343173) (lf 11215841098488869093392) (lf 53332555767837) (lf 3178845)) (node (lf 3422740499) (lf 1135011022429913260) (lf 59380406698052) (lf 15771828248)) (node (lf 7969714099905612644488) (lf 43985364615176) (lf 8523849851) (lf 13087604776)) (node (lf 10846892702916925472774) (lf 12396644407632502292496) (lf 3277083) (lf 15033221216))) (node (node (lf 13355786375) (lf 29140413874196) (lf 121510733455517) (lf 3342691)) (node (lf 46730922074117) (lf 507952) (lf 60480052543526) (lf 10469859356)) (node (lf 270231922305826828) (lf 12175328519692063703106) (lf 68726725247036) (lf 125356405981236)) (node (lf 8560081976655523119240) (lf 102157552558725185994768402) (lf 3244331) (lf 1925246))) (node (node (lf 79790579942186610048679940) (lf 4094124083) (lf 69825498701903) (lf 3219847)) (node (lf 99516339658901) (lf 55531042021381) (lf 68726792429613) (lf 1925150)) (node (lf 1335331) (lf 7315628109) (lf 3162371) (lf 1597542)) (node (lf 4094042157) (lf 47834326425623) (lf 3277117) (lf 4094042157))))) (node (node (node (node (lf 286725) (lf 7315234853) (lf 51682885550102) (lf 3326271)) (node (lf 110511187370119) (lf 4501284810151336230938) (lf 69825364418639) (lf 9663922192)) (node (lf 117108525670533) (lf 125908377215173) (lf 15906676909) (lf 12080021539)) (node (lf 1351843) (lf 13758931085) (lf 3260675) (lf 16913031292))) (node (node (lf 873787397950718084) (lf 12819243183) (lf 14967087323) (lf 3244363)) (node (lf 113261375783055) (lf 68723570810925) (lf 9445746397716005191840) (lf 10939990040)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 1071986469257216176) (lf 835619)) (node (lf 125906229469349) (lf 13893165199) (lf 3178773) (lf 15772319828))) (node (node (lf 13221666949) (lf 3959857203) (lf 51132995575837) (lf 3342685)) (node (lf 1220629) (lf 4228243487) (lf 130307497435301) (lf 10940022812)) (node (lf 17044376608787) (lf 8560262138234951729288) (lf 8255135803) (lf 125355600674856)) (node (lf 26940786663461) (lf 14027432137) (lf 3260709) (lf 15301656676))) (node (node (lf 40133315338247) (lf 103366442524836) (lf 139103053717709) (lf 3342701)) (node (lf 46732801122309) (lf 680003) (lf 128108474212521) (lf 11274616862)) (node (lf 8117414155484147122316) (lf 1794255) (lf 1153060608667254972) (lf 13422362691)) (node (lf 368675) (lf 50583239802900) (lf 3211569) (lf 368675)))) (node (node (node (lf 286739) (lf 15906250925) (lf 123709622395033) (lf 3227973)) (node (lf 110511187370117) (lf 4094124085) (lf 105784551419033653416149022) (lf 98965710602256)) (node (lf 1237015) (lf 125908377182341) (lf 9298226494919463764140) (lf 1335363)) (node (lf 55528357437477) (lf 7449747535) (lf 3350935) (lf 13422477384))) (node (node (lf 4630585349) (lf 3288719401) (lf 68725987057755) (lf 3178833)) (node (lf 7674566190327676371080) (lf 139100906021045) (lf 6913040483) (lf 109961363914776)) (node (lf 13745371906056) (lf 44535120453701) (lf 1007715) (lf 1925283)) (node (lf 6641602578041397330052) (lf 53331750412361) (lf 3326229) (lf 15301640278))) (node (node (lf 2617319431) (lf 1482805) (lf 105181121531399715726983196) (lf 3277151)) (node (lf 29139004465171) (lf 69823216607263) (lf 129757741613220) (lf 13087506460)) (node (lf 10404369013426366930962) (lf 630851) (lf 68727732019261) (lf 11275321384)) (node (lf 26391030841380) (lf 14027399313) (lf 3211559) (lf 876646))) (node (node (lf 13745036271621) (lf 846777897163456660) (lf 1826911) (lf 3260783)) (node (lf 86321931657363) (lf 1613893) (lf 893035) (lf 13422362654)) (node (lf 279240221072211982) (lf 5436448837) (lf 69826438225983) (lf 704579)) (node (lf 483375) (lf 121510330671253) (lf 3227955) (lf 483375)))) (node (node (node (lf 1204357) (lf 1433647) (lf 6376104027) (lf 3162439)) (node (lf 110512261243017) (lf 68723570860085) (lf 1843297) (lf 9664380944)) (node (lf 47830836387863) (lf 47834058006599) (lf 13503516619794991923246) (lf 14227767331)) (node (lf 55528894341157) (lf 7449862223) (lf 3293449) (lf 13422649416))) (node (node (lf 4630683653) (lf 26941055115281) (lf 68725718605853) (lf 3293521)) (node (lf 1543675923) (lf 139100905971869) (lf 59930162520101) (lf 125354526933016)) (node (lf 101715631349909) (lf 43985364631620) (lf 811059) (lf 1335422)) (node (lf 25841275035655) (lf 53331750395921) (lf 3293463) (lf 16912449622))) (node (node (lf 4765048839) (lf 33538661720085) (lf 123709890978005) (lf 3162467)) (node (lf 29139004497941) (lf 4161241136) (lf 56631493189671) (lf 123155772080156)) (node (lf 51129237069845) (lf 745551) (lf 68727664902204) (lf 116560312827956)) (node (lf 101716168319113) (lf 5704933395) (lf 3326247) (lf 16912449643))) (node (node (lf 40133852274697) (lf 12416524441) (lf 53332690001999) (lf 3252619)) (node (lf 117108525670547) (lf 46734143692805) (lf 1941739) (lf 15301640222)) (node (lf 123705863938193) (lf 6241755205) (lf 69826371108926) (lf 15301640259)) (node (lf 10994736881380318609442) (lf 120960574849172) (lf 3178813) (lf 10994736881380318609442)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 6376087635) (lf 3293511)) (node (lf 86321394720901) (lf 8389107765) (lf 6510329936) (lf 9664708624)) (node (lf 10256524826167014998022) (lf 56629748359175) (lf 17248919761) (lf 15033172003)) (node (lf 88255274378863047984037892) (lf 14027448519) (lf 3326221) (lf 123159530176596))) (node (node (lf 11074084997) (lf 11879702697) (lf 68725987057741) (lf 3195229)) (node (lf 3025491222364862709779) (lf 1135011022429847708) (lf 59380406698020) (lf 138548666662936)) (node (lf 7969822190145161576596) (lf 119311039013001) (lf 8389615707) (lf 109962437656616)) (node (lf 10847144907794593103878) (lf 123709085573321) (lf 3326235) (lf 15033262176))) (node (node (lf 13356032135) (lf 32988905898004) (lf 139103322218709) (lf 3178861)) (node (lf 46732801155093) (lf 491568) (lf 56631426072614) (lf 138548935098396)) (node (lf 414347110381682700) (lf 1695949) (lf 140754468831452) (lf 12080431156)) (node (lf 8560118005452542083208) (lf 1744981) (lf 3260715) (lf 16912466044))) (node (node (lf 79791760533807327459983364) (lf 4094124059) (lf 69825498701855) (lf 3309947)) (node (lf 117108525703317) (lf 97926090784102505085681668) (lf 13429788191944845590604) (lf 16912449566)) (node (lf 303139) (lf 6241755149) (lf 3187075) (lf 876611)) (node (lf 3288702989) (lf 52232641372183) (lf 3309885) (lf 3288702989))))) (node (node (node (node (lf 155655) (lf 7315365933) (lf 123709622493385) (lf 3350935)) (node (lf 110512261111943) (lf 12819341499) (lf 52232641437727) (lf 9663963152)) (node (lf 117110136348821) (lf 117111478853765) (lf 16980484301) (lf 12080930868)) (node (lf 1368227) (lf 1695823) (lf 3293443) (lf 1032259))) (node (node (lf 1089541) (lf 16040468655) (lf 122060556427418) (lf 3260747)) (node (lf 44533509398543) (lf 68723570810909) (lf 9445746397716005126304) (lf 92369177608216)) (node (lf 13745439023113) (lf 113812943986823) (lf 1153052362329948336) (lf 1335398)) (node (lf 125905424130181) (lf 16040845519) (lf 3227925) (lf 138552693194836))) (node (node (lf 13221798021) (lf 3557187603) (lf 68725718556701) (lf 3162463)) (node (lf 15944596496403) (lf 8523341871) (lf 129757943210180) (lf 92369446043676)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 114248139091603012690067514) (lf 11275124776)) (node (lf 22542605918217) (lf 15101206733) (lf 3309861) (lf 15301697636))) (node (node (lf 22541666164743) (lf 103366442524820) (lf 121510330736797) (lf 3162479)) (node (lf 83417800140907063963435012) (lf 811075) (lf 15638012073) (lf 12080021534)) (node (lf 8117414157133615890572) (lf 1794243) (lf 69827243663455) (lf 13423370312)) (node (lf 483373) (lf 46734747664404) (lf 3244337) (lf 483373)))) (node (node (node (lf 548883) (lf 12684992677) (lf 123159866671304) (lf 3260741)) (node (lf 92919001391241) (lf 4094124061) (lf 105785658228184424664121374) (lf 13087408144)) (node (lf 17044108140563) (lf 8412634141899923931268) (lf 1957999) (lf 1597603)) (node (lf 29139809902597) (lf 6375989319) (lf 3178761) (lf 123158724870216))) (node (node (lf 1409392645) (lf 26941189333009) (lf 53332555816989) (lf 3211601)) (node (lf 7674638256168252850316) (lf 139100906021021) (lf 106993846205060452603936802) (lf 116558433779736)) (node (lf 1677901832) (lf 40136939708425) (lf 1007699) (lf 16912449571)) (node (lf 8412490009117514285188) (lf 53331750412305) (lf 3211543) (lf 835670))) (node (node (lf 4764803079) (lf 33538661834789) (lf 105181121531399715726917660) (lf 3293535)) (node (lf 46731190509587) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 109961632350236)) (node (lf 10404369013426501148690) (lf 745549) (lf 68727731888189) (lf 12080144436)) (node (lf 22542538801160) (lf 15101206673) (lf 3227943) (lf 1925222))) (node (node (lf 22541666164741) (lf 104465954029718) (lf 53332690034775) (lf 3285391)) (node (lf 99516071190675) (lf 46734412161093) (lf 909419) (lf 14227767326)) (node (lf 423372451913875470) (lf 6241787981) (lf 69827176546398) (lf 1597526)) (node (lf 876591) (lf 120960776315076) (lf 3277107) (lf 876591)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 6241869907) (lf 3211591)) (node (lf 42333143965709) (lf 68723570860061) (lf 53332690051153) (lf 123154966773776)) (node (lf 47830433718279) (lf 56630151028807) (lf 13503584176538449985582) (lf 14228414548)) (node (lf 55528357404677) (lf 6375989263) (lf 3326217) (lf 138551887888456))) (node (node (lf 4630814725) (lf 3288702993) (lf 53332555767885) (lf 3342673)) (node (lf 3422724115) (lf 139100905906333) (lf 55531981545509) (lf 10201382936)) (node (lf 119309428007049) (lf 40136872591368) (lf 679987) (lf 98967321215016)) (node (lf 56628003282983) (lf 53331750363153) (lf 3326231) (lf 1032278))) (node (node (lf 10134560903) (lf 32988906012708) (lf 139103322218715) (lf 3228003)) (node (lf 46731190542357) (lf 507964) (lf 61029808136231) (lf 125354795368476)) (node (lf 51129237020685) (lf 745539) (lf 68727664771132) (lf 12080300084)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 3162411) (lf 16913358972))) (node (node (lf 40134926016521) (lf 101716973658265) (lf 69825498701911) (lf 3187075)) (node (lf 117110136283283) (lf 55530236715013) (lf 1941613) (lf 835614)) (node (lf 123705863905425) (lf 7315497029) (lf 17249050849) (lf 15302418532)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 3195197) (lf 1053944579064430754)))) (node (node (node (lf 1597575) (lf 3154436111) (lf 8255168603) (lf 3342663)) (node (lf 918828892453707908) (lf 4094009373) (lf 6510313552) (lf 85772107743256)) (node (lf 10256777031044682629126) (lf 56630687948871) (lf 17248919729) (lf 15033720928)) (node (lf 88255274414894044026257412) (lf 14966989007) (lf 3244303) (lf 125358553464916))) (node (node (lf 11074117765) (lf 11879686313) (lf 53332555702301) (lf 3244381)) (node (lf 10134659219) (lf 1564735) (lf 55531914428452) (lf 10201579544)) (node (lf 7969822186296669536392) (lf 8560262142083443769540) (lf 8389615675) (lf 116559507521576)) (node (lf 11745435815) (lf 14027448521) (lf 3178789) (lf 15772418144))) (node (node (lf 7305658333200028598407) (lf 103916265447589) (lf 123709890928797) (lf 3195245)) (node (lf 29139004465157) (lf 1597507) (lf 60480052314150) (lf 10470015004)) (node (lf 414364153013239820) (lf 1679555) (lf 140754468831420) (lf 12080472116)) (node (lf 8560118009301034123400) (lf 51132995625029) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 79791760605864921497911300) (lf 8254890043) (lf 69825364451415) (lf 3342715)) (node (lf 99516071190661) (lf 97926681079912863791333380) (lf 13429720636300764741676) (lf 1032222)) (node (lf 319523) (lf 3984911095072614285324) (lf 3195139) (lf 1925187)) (node (lf 7315267629) (lf 51682885648454) (lf 3162431) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffa2a3c4f30a8d 0x11d41ff47df8632 0x14ec2b947e1863e 0x1f961e884008fc7) (w 0x10123f3c52f0ae5 0x37412c47e988f2 0x1fb618c84048fd7 0xfc42818045061d)) (q (w 0x4ba3f7c55d07de 0x14dc20047f180ea 0x1fd61e883e48fe7 0x9623fbc53b0aad) (w 0x1fe629b829b01aa 0x17423f4c1150fd1 0x12b426c45d18cde 0x1d4c20587548ff7))) (q (q (w 0x1ffe08183f08ffb 0x1282400c67b0c45 0x102c3ce48038792 0x10243c548058f1e) (w 0x12fa402c805081a 0x14bc2b748078a66 0xfba405c3ff1013 0x10343e1480d8606)) (q (w 0x1034379480f8f32 0x16bc08e48118dda 0x1b2408186d09027 0x205e1e484aa902b) (w 0x2066367840d0da9 0x14c4122856f059d 0x1cfc08187369037 0x1e2c0818752903b)))) (q (q (q (w 0x208629684be903f 0x16d2411c5030ac9 0x40c3d445898b12 0x194431445b58ec6) (w 0x20960fa835b0bbe 0xe661c983991015 0x1782405c28b0ac1 0x7722f0c1f50b1a)) (q (w 0x704137482780ba 0x20ae0e0805e9053 0x1582416c535097d 0x19d42d8482f856a) (w 0x3ec07e87548b63 0x11a41f84815902a 0x9cc13a87369063 0x16de2c685b69067))) (q (q (w 0x11dc24e4835823a 0x20e615a8266906f 0x1bca41dc1bf04dd 0x61c0ee483d82e6) (w 0x13dc2b2483f830a 0x210e2a085729083 0xf9a422c5030a45 0x177c0fa48478a6e)) (q (w 0x2126231882e8bbf 0xe84212838306d1 0x14aa212c4a90956 0x1002425c509047e) (w 0x1bac012484d8fce 0x48401246eb8dc6 0x962427c7890246 0x24409d48518536))))) (q (q (q (q (w 0x215611582dc90a7 0x215e1d580610691 0x50a42cc29d0fed 0xc14265485b81f2) (w 0xc0c1e2834890bb 0x217e29885568607 0x1a82430c47707fd 0x11dc24d486388f2)) (q (w 0x219e14e855690cb 0x21a61ad88010cd1 0xa8c16e486b8a2a 0x21be16482da90db) (w 0x176c438c6750b01 0xacc0fb48738022 0x21de0c881cc90eb 0x21d243cc42907e9))) (q (q (w 0x21c43124875855a 0x1552438c35b0022 0x19d4312487b89ee 0x21fe29684bc90fb) (w 0x99a440c3d110c1 0xadc0fb48838516 0x64425f42af855e 0x162e2c6858a856f)) (q (w 0x16361f185330975 0x154a079c0f304cd 0x38c1f248858a76 0x13dc29148878876) (w 0x222e14e82589113 0x126a446c0dd07c9 0x834291488f8872 0x1436291850d0a52)))) (q (q (q (w 0x4ba448c29d05b9 0x225603c8893822a 0x224c37f48978dce 0x226e3cc80791133) (w 0xf8a44ec0790671 0x1604008489f85e6 0x1e409845818b06 0x228603c83368b07)) (q (w 0x1d6a451c073025d 0x19ca452c75305e6 0xddc2a948a78bc2 0x22ae03c81d09153) (w 0x962439c87303e9 0x219c14e80dd0a62 0x176c0fa48ad8872 0x22be29684ba8bb7))) (q (q (w 0x7da312c62506b5 0x155a155c2b10556 0x18409842b18a5e 0x22ce10782669163) (w 0x15ca45ac0dd04b5 0x10dc1f148b78a62 0x15f42bd80109173 0x15f621d849a8af7)) (q (w 0x22d245dc4790dcd 0xb5a45ac17d0302 0x1fa437f48bd8546 0x2306062812a917f) (w 0x100a461c28b05b9 0xb0c45348c587a2 0x15bc2b982230a2a 0x231e0c881ce914f)))))) (q (q (q (q (q (w 0xfc2464c061025d 0x1492465c0c50852 0xa742aa485590aa 0x233e06c8130919b) (w 0x96243dc29d10f5 0x35444548d190be 0x234e29b88609117 0x1d3246ac079118d)) (q (w 0x23663a088d788ee 0x962044c0890159 0xa7412b40ad81c6 0x2376164857291b7) (w 0x192246fc0610271 0x2006248835b1002 0x50a044c09d0111 0x434201409d812a))) (q (q (w 0x238e11c82dc91c3 0x972472c53310c1 0xbb41fb48e78312 0x237624488dc91d3) (w 0x96c475c5350979 0x23be22387f491db 0x23c618c84890809 0x23ce201853309b1)) (q (w 0xf92106c20d0abd 0x52441248f5888e 0xf241a04149828e 0xbcc40383e691ef) (w 0x182e33d860a900f 0x144c41248f98c5e 0x14cc26e48fb8a22 0x23fe046885a91fb)))) (q (q (q (w 0x24063ee84890df9 0x3ec13649038f6a 0xf8c2148560920b 0x242617684be920f) (w 0x100a485c5030abd 0x23d4360490d8632 0x243e1e887e30912 0x42488c10307e5)) (q (w 0x1dc19d458b8b16 0x240c3f287b49227 0x6ac1344915821a 0x246625684da922f) (w 0x1372459c8b304d1 0x247618c891b895a 0xfc248fc53b11b9 0x38c47a492188ba))) (q (q (w 0x248e29d857091eb 0x1832492c2a311c5 0x21f617f835b10fa 0x249e204845d0ffd) (w 0x6ba494c4890fc5 0x24ae0c2803f0422 0xc42194c2eb0651 0xba4187431185d2)) (q (w 0x6be0c281ae861f 0x6c20d6c1850359 0x13b427e41b1830a 0x1406276850089fb) (w 0x6ea27fc4ed09fd 0x5fc0de41bb82fe 0x92e0c0824a837b 0xc021edc2e507b5))))) (q (q (q (q (w 0xb8417f430185c2 0xc8e171832285ff 0x66a192c2e30649 0x13bc28b419b82fa) (w 0xbf617082fc8a2f 0x12ba28ac4ef0a29 0x5f40ce44af89e2 0x67e0be819e833b)) (q (w 0x222427c735109d 0x454478408982e2 0x836159820c91e3 0x1fba159c2e90849) (w 0x12141cc442586ce 0x1fbe220849a8733 0x4247dc4ef11f5 0x15fc00845878b0e))) (q (q (w 0x462c280108aff 0x7d22c2c5d703e9 0x17740fa45d78bb2 0x17662f6824a83eb) (w 0x92a2eec5ef0495 0x17c412545eb8bd6 0x92e2f9824a8bdb 0xd6a2f7c62106b5)) (q (w 0x189c1ad45f18c46 0x1886314835a8be7 0xf6a1adc62b06b5 0x195c25743db8c72) (w 0x189e32d84ae8c47 0x12ba314c659095d 0x19fc2a344af8caa 0x18e633c85468c57)))) (q (q (q (w 0x17fa2a3c67d0a8d 0x19dc2e545ff8cee 0x185633b86148b97 0x199a323c6770c8d) (w 0x19dc2c246558cee 0x17be33b85ee8b0b 0x1662257c677095d 0x19ec2e045998cf6)) (q (w 0x17de33d85f68b83 0x197a31ec67b0c79 0x19ec2bf46578cf6 0x175e33d85d68aff) (w 0x17c22f5c67b0bd5 0x19ec31c45f18cf6 0x164e33a85928c73 0x170a2d3c6750b4d))) (q (q (w 0x19d42e745c38cea 0x183633a860c8b9f 0x176230cc6750c31 0x19d431145d98cea) (w 0x171633785c48c47 0x183a32cc66f0cd9 0x19bc30d460f8cde 0x18ce33786328c37)) (q (w 0x7d2008c66f0021 0x19bc2f941f58cde 0x165632885948be7 0x16822cdc6510b35) (w 0x19442d545a18ca2 0x184632886108b57 0x18d230ec6510c39 0x194432146358ca2))))))) (q (q (q (q (q (q (w 0x193e328864e8c87 0x18822c3c6510b0d 0x181c30246218ca2 0x168e30385a28c0b) (w 0x16f22e4c6070b91 0x181c2ea45bd8c0e 0x165e30385968bab 0x16722d6c6070b59)) (q (w 0x181c2f4459d8c0e 0x92e303824a8bd3 0x921b1c3630049 0x1c2c01242e985d2) (w 0x19463c080248c0f 0x9216fc2df0049 0xd7c01242eb85d6 0xd9e1b3802486bf))) (q (q (w 0x9232dc73b0049 0x1d9c012465f8eee 0x19b63b580248ccf 0x92337c7850049) (w 0x1dbc01246758f12 0x19e63bd80248cef 0x9233dc6ab0049 0x1d44012467d8ee6)) (q (w 0x1a3e34780248cff 0xda2012c6cd0049 0x1c3c1b440238046 0x6600c83688d57) (w 0x1aaa00fc01f06d1 0x5ec30343698e5a 0x181e395865082f7 0x189a16fc70d05bd)))) (q (q (q (w 0x60c31446278306 0x12be0c184ae8c53 0x196a311c1830c45 0x1c8c32f46518e06) (w 0x197e38986668cb7 0x19ba333c7170cd9 0x1cd433a466d8e62 0x19d638d86768cdf)) (q (w 0x19ea33bc7270cf1 0x1c7c33e46798d4a 0x19f6383867e8cf7 0x9233fc6890d1d) (w 0xd8421240258d8a 0x1a260c888ec884b 0x95a347c1910981 0x1b72355c191105a))) (q (q (w 0x21ca366c29b053a 0x63c385c247048a 0xd22387c25d04b2 0x1c6e1e484e1060a) (w 0x9a4459803d035d 0xf2418483488e5b 0x484174473b89c2 0x69413447518246)) (q (w 0x1dae16482d68ecf 0xf9a3b7c29b05b9 0x139c1a3477381c6 0xa6c3b547778792) (w 0x7fc1bb88248ef7 0x1e0625e84bf09da 0x1d4c3c2c3190eb9 0xf6418d85808f13))))) (q (q (q (q (w 0xdfa476c401080a 0x112417880970766 0x1204310409789f2 0xbcc3cc43b3890e) (w 0x68c134492d8f96 0xa7415186c8925f 0x24ce214849a9263 0xbf249ac2ed07e9)) (q (w 0xf4c43849378c12 0x62425f493987aa 0xf8c062853304da 0x211c12c493b87d2) (w 0x6dc0dc8872908f 0x24fe03080b2927b 0x210a4a0c87f0ae1 0x34c098484388e2))) (q (q (w 0x11ce239849a9287 0x7324a2c56d0939 0x16ca4a3c17f02fa 0x252e08f89498022) (w 0x10ac1f1494d80a2 0x2546238849a929f 0x10a442049538856 0x11ce215847292ab)) (q (w 0x32c4abc10f0255 0x256e259853892b3 0x3144aec18904d5 0xaa40fa85fa92bf) (w 0x258e00885a892c3 0x27a4a8c42f12a1 0x34c4a64965870a 0x4c409781d1018e)))) (q (q (q (w 0x12f40c982fc929b 0x25a629689678976 0xfc24b5c20712c1 0x25be234896d820e) (w 0x161a406c4651019 0xbcc19d4971818e 0x7c337497380f2 0x15ca4bac7db0032)) (q (w 0x44c09749778596 0x12f43e5497980ce 0x60c25e872092f7 0x31443c497d82fa) (w 0x13cc2aa87d492ff 0x3141f8498189da 0x261627985529307 0x13044c3c06f05f9))) (q (q (w 0x14fc2ab498983a6 0x15c214bc2971317 0xf8a4c6c2190436 0x15d24c7c2e505c2) (w 0x21c24c8c2190436 0x31409849938226 0x1e040c481cb04d6 0x17c40f981ef09e2)) (q (w 0x8e41dc49958c5e 0x73a4cac995132f 0x2666033812f00a2 0x1b6c04c80d702bd) (w 0x18bc2cc85f103d2 0x263c4ca828b0772 0x1974280415f8472 0x7fc1b885998bde)))))) (q (q (q (q (q (w 0x13b42cc499b89da 0x178a4cec1ff0b33 0xd4260499f8b0a 0x268e2f7862c9343) (w 0xb9c4b349a58772 0xee4317860b0be2 0x26a60ff8500934f 0xd417e858b0c25)) (q (w 0x13c44b349ab85c2 0x182c32b89a9134e 0xb5a305c3b90c5e 0xd409849a782d6) (w 0xb8c17088a0935b 0x26c627884bc935f 0x130408f82f71291 0x4c405a89af1332))) (q (q (w 0x176a4a4c079025e 0x15c24d9c2810bb2 0x264c40049b58a2a 0x261627689849003) (w 0x264e2b8850f0a4d 0x152411582d10af2 0x12b429c49b78a76 0x5fc0be81ce9373)) (q (w 0x154c27b89b69377 0xeac24a853b0fee 0x7ec2ad49b7893e 0x13e417c858c937b) (w 0x2706148898a937f 0x13e41b688af0aa5 0x23e647c83b89387 0x13724b1c96301d5)))) (q (q (q (w 0x85c48c49c580a6 0x36c09849c78436 0x12b425e49c980de 0xfa417c89389397) (w 0x13624e6c98f07ca 0x27461c789cf872a 0x27124d6c06f1359 0x16042f349c580a2)) (q (w 0x274e1b682fc8bcf 0x26824eac4ad0975 0xd3c1dc49a18326 0xdec26049d786aa) (w 0x31c22849d986ea 0x17cc2c086410196 0xf8425d49db8c4a 0xdec4ce496792ce))) (q (q (w 0xb0c33489b493bb 0x14b427888250be2 0x26d64ec84bd1396 0x13b44d485e10cc9) (w 0x13cc277856e93bf 0x10ac21780ea93c3 0x259c296856e93c7 0x278c41283ad071a)) (q (w 0x7d42f085a90c26 0xa2c16b82c313be 0x4c406280b504d6 0x5f40e58193025e) (w 0x8cc116824d0312 0x278e4f0849d06de 0x277c4ee82c31085 0x272c29688a693cb))))) (q (q (q (q (w 0x27964f089e5097a 0xb0c29689df0979 0x27941c685750ade 0x12b44b349e586de) (w 0x14c2b883390a2a 0x19a430682c30a86 0x17c4312882513b6 0xb0c2a1857292cf)) (q (w 0x12744f189e493cf 0x27961bd84ba93c7 0x6f24f4c4ad1389 0xa3c0ad49eb9396) (w 0x27be14582d693db 0x11ec24e838d0add 0x26c627689b093e3 0x27ce27d81fb0aa9))) (q (q (w 0x14e24fac2c305ad 0x15524fbc54b096a 0x2d44b148af915e 0xa4416082d693f3) (w 0x13ec43f89f293f7 0x26644af813093fb 0xcc0e749ff80ce 0x26f60ff89bc9403)) (q (w 0x81c0e6899913d5 0x180c2eb85d1031a 0x27c24f5c9470c02 0x1884280807912d2) (w 0xaa4217843f129a 0x177c2fa86090cba 0x27ac16789470b0a 0x25a616d82dd04f2)))) (q (q (q (w 0x26240de85d50c25 0x26644a489cb1313 0x63410381cd13b2 0x25264a382dd12d2) (w 0x25a60c9806f03a5 0x161c15480c712ad 0x255e2c285df0bea 0x27644e580791311)) (q (w 0x63410381cd03a6 0x251c4a4897912ae 0x25a416e82db04f2 0x27c408782ce9293) (w 0x6f42e685f10afe 0xf84296812b1332 0x73426089cb097a 0x27ac4b0818d040e))) (q (q (w 0x10e44b48279128e 0x255e215843b086e 0x15ec09580bb0a71 0x17d41f083df13fe) (w 0x7a427882a90976 0x9344ab84ed09e6 0x25a413c828b128e 0x19b21efc43b0872)) (q (w 0x257c0e949578212 0x5ac4a6495f8262 0x4bc4a389af0936 0x18c24a6c07905b6) (w 0x27341dc80cb0b02 0x26264c7806700e6 0x1fdc2ab853d1001 0x4c4097828b016a)))))))) (q (q (q (q (q (q (q (w 0x26fc4c2898912be 0x20061c5898f1392 0x26661b683710b19 0x18bc16e85f70551) (w 0x26241dc81f303d2 0x230c4af498980e6 0x26264e4824d1312 0x1cc2c086310771)) (q (w 0xf9409883d500ce 0x20044cc898901ae 0x263c24f849b0716 0x24e21eac9471392) (w 0x263c1f184ed00a2 0xeb42c6812f03a2 0x4c406d833b1332 0x1e417981d302fa))) (q (q (w 0x18c616282da8b1b 0x20064e9836d11f1 0x26c4260821d12d5 0x23e613c8947039a) (w 0x12441a882c712c1 0x191c31989d70772 0x63415485f50bf6 0x9e41c5894711f2)) (q (w 0x17d62e781bc8923 0x12fc10e85db095a 0xb6c4a381cd1362 0xee42ce86368bf7) (w 0xee204cc3730132 0x16ec3198011069a 0x57405c8421029e 0x9ac062812b0132)))) (q (q (q (w 0x124414f85fb0312 0x257c03380731002 0xb7416d828b04f2 0xe2c4b48947049a) (w 0x12ea04cc49f0936 0x15c205cc4ed09e2 0x11a4360415d8a86 0xdce2c683d4869b)) (q (w 0x11cc4bc895910e1 0x198c27f43d59392 0x19cc28a44218c42 0x163630c86248923) (w 0x155a2cec2a110e5 0x14c4a545fb8a7a 0xeb41d8833707aa 0x2d44e4897305e6))) (q (q (w 0xf5603c812f0262 0x27e42c5895106b5 0x11c44cd4647816a 0x12b44538497136e) (w 0x268425f82330a5a 0xec4323819312d2 0xcdc19d80530712 0x1e6c1fb82ed0f6e)) (q (w 0x4bc09880c507aa 0x4943c6841300f2 0x1db438c824d092a 0x27d2323c7ad0f62) (w 0x8cc2ef48018522 0xb1c4124873845a 0xb7447cc2db0542 0x27c4310880110e6))))) (q (q (q (q (w 0x257e29d843d085a 0x25ae119822d13c5 0x64c09789670261 0x8b44ce89b50396) (w 0xad413549678466 0x1b4c0c48989820e 0x259a4d7c43f13b2 0x25ac24b841508f6)) (q (w 0xb1c4a4496792be 0x1ed44d7896705b6 0x1db438c824d12be 0xb6a4a4c3dd0f62) (w 0x26dc47c495f858e 0x1c643fb89c11386 0x127c1c587b10eda 0x23e63d6849b08e2))) (q (q (w 0xdb425d84ad0f5d 0x8e44cd860b8c16 0x11c423e88f90132 0x252424d849f0716) (w 0x1eb43b683dd0f6e 0xf7a4a4c6470656 0x259c16e82db058e 0x1ec43b68719086e)) (q (w 0x8e41c589a487bf 0xdcc24d849f1332 0x1e6c3db895307be 0x1db4323832b1292) (w 0x14521efc7ad0f62 0x19c4161815d13d2 0x209405a80d30b02 0x4bc09886250c42)))) (q (q (q (w 0x8cc11680790762 0x1c6411c899b0c16 0x127c1c587b10eda 0xf74214849b08e2) (w 0x182e3da84690da6 0x1b4c305894d0131 0x126c23e83dd08d2 0x265204cc7b50852)) (q (w 0xdcc4cc815f056a 0x2643cd89c907aa 0x1edc47c84710f6a 0x10a424d849f0716) (w 0x1ec43b6871907be 0x7c33a40998f5a 0x57e3d980230032 0xb3a1b9c3ad0939))) (q (q (w 0x1e419d43d58c06 0x182e14782d687bf 0x2092323c2ed066d 0x54c21148f993ce) (w 0x25361e983e29293 0x15d24b3c9a50939 0xbdc19b496b8592 0x26be25684be932b)) (q (w 0xc3a4dac6710a29 0x3dc1f883f30706 0x11f43ee4015802a 0x27242c049b78dfa) (w 0x7424bcc97912b2 0x6418749c3836a 0x11ec238862093c7 0x11ec238862493d7)))))) (q (q (q (q (q (w 0xf4e1e9894e93eb 0x25d24a7c22d03a1 0x12fa4bac7db0046 0xed424f49ff838a) (w 0x281607b82ea9407 0x15ba503c0f707e5 0xaac1334a098a76 0x8c431842ab820e)) (q (w 0x283615082dc9417 0x12ea507c9c705b5 0x1272508c2f109f2 0x15419149d193a2) (w 0x28560fc823a9427 0x13624cfc99f0475 0x274450bc38d0712 0xb8417384ba93a3))) (q (q (w 0x286e28b89189433 0xb7250ec6690a2d 0x8140cd4a1f846e 0xbec06d83e89443) (w 0x288e28784da87d3 0x1614512c65d09fd 0x28a618281ae944f 0x28ae00885b30239)) (q (w 0x2bc0588039013d 0x2be086826e8073 0x27c05940b18366 0x28b61d08328813f) (w 0x140c517c5770ab9 0x28ce281855c9463 0x28a251ac4790935 0xeac1a14a29860e)))) (q (q (q (w 0x15ec30482fe946f 0x6be45981ae9473 0x6cc47ec8fd0fbd 0x1fb415f810d04de) (w 0x28f618c87e31477 0xf9c19d80c511bd 0x28fe23c849c91bf 0x1662520ca2907ed)) (q (w 0x45c2c54a43840a 0x18941ad88ed0222 0xe661cc839a948b 0xfba1cdc2f3097d) (w 0x29262038a47860a 0x14aa520c4071481 0x11bc24d4a4b8792 0x26f416e4a4d885a))) (q (q (w 0xf2425449bd8542 0x105420e83e48953 0x29460e482da949f 0xfc2529c53b0a71) (w 0xb6a022c3ef008a 0x22c42d4a558472 0x295e21c898e90b7 0xcda52cc0d50255)) (q (w 0x15f252dc2e105c6 0x10243ff4a5d88ee 0x41418383f694bf 0x15dc1e784a6820b) (w 0x9dc0d2826c94c3 0xb94171886084db 0x299614e82d694c7 0x100a533c061066d))))) (q (q (q (q (w 0xada534c2e505c6 0xfca535c2e705c2 0x25409f4a6d860a 0x29c6234856294df) (w 0x2b2539c305099d 0x23c09c40ad8536 0xfc41c183f294eb 0x29de24486e88707)) (q (w 0xfca53cc0a302dd 0x244253dc259018a 0x178c11d4a7d8816 0x2a0607e883094ff) (w 0xfda541c3bf0691 0x23439d4a85860a 0xb9c1728a528e77 0x2a2614e855a950f))) (q (q (w 0x1cb2545c4790dd1 0xad44114a8d812a 0x1df4384899e951f 0x4c442b849e8efb) (w 0x267e0e184e890af 0xf8a548c2bf05ad 0xf241a44a938872 0xb8c54583fe952b)) (q (w 0xa6c16b4a8b85ca 0xffc53b8786952f 0x29de172876d05c6 0x50254cc0f114d9) (w 0x208a54dc123010a 0x88428b48238aee 0x2a7e11c81d2953b 0x9a2550c45d07dd)))) (q (q (q (w 0x56416b4aa38206 0x6940778268954b 0x2aa604a8140954f 0x2a3409f4aab881a) (w 0x2ab614182d4951b 0x174a557c2110359 0xb5a558c3bb0c6a 0x9c41334ab38506)) (q (w 0x2ade1388766956b 0x7c00c80230ccd 0x3fc33347a58f4a 0xc7c4404ab981de) (w 0xe8c02d83289103 0xd6a55dc33f0692 0x6ea55ec37b082a 0x2afe26c84dd0442))) (q (q (w 0x2b0606880e50b15 0x6400f80230cf1 0x3dc06146bb8d76 0x84c14381f69587) (w 0x962109c5610aba 0xa942ab470b8e16 0x91c01b8a2a958b 0x28ae1f0825904ba)) (q (w 0xdec4fb8205144d 0x156a513c5570aaa 0x2b1e1528257040a 0x1b82564c3890649) (w 0x236a565c7e508f2 0x151a566c17d0302 0x2b343824acf8c42 0x534053816e959b))))))) (q (q (q (q (q (q (w 0x16ec343886f0592 0x18842f981710a8e 0x11cc1c4836f0d86 0xffc51f849b0afa) (w 0x340c083d10a72 0x1ca438481f10306 0xb24426447388f2 0x1e44dd484d8912)) (q (w 0x5fc18c84dc95a3 0xf4438c4ad38306 0x14e256bc71515ab 0x6040c1853b15aa) (w 0x2b6621487f695ab 0x130c56dc28b07ea 0x1c540818aa304ce 0x99a56ec27315aa))) (q (q (w 0xbb456b810315b6 0x14e456e8721097e 0x60c0be818104e6 0x138c3804ad78a76) (w 0x2b6e270871115a2 0x14442f783d70645 0x185439284db09ba 0x12fc27c82fd0c12)) (q (w 0x2b6c29c872112fa 0x24002818102fe 0x1ca4384818302fa 0x1a8c56a832b0a76) (w 0x424497470995ae 0x1c9456987188e53 0x1ccc3848ad58e22 0x145c32a858e8e13)))) (q (q (q (w 0x137411c839100fa 0x5f41cd465589b6 0x139c56a4ad78306 0x2b562708ad495bb) (w 0x1f428086570b21 0x25f425f8ad706ee 0x8e456a8adf8e42 0x140bf8947039e)) (q (w 0x7940c1817d0012 0x2b5656e87010e12 0xa2c16b82c90dc1 0x2b5438a810304ce) (w 0x2b5639986a304e6 0x1c9431a89d10771 0x60c24e85010cc6 0x73c0398ad103ca))) (q (q (w 0x11dc1bb817d02fe 0x1c8404c84bf097a 0x1c0456a873315b6 0x1c240c1817d15ba) (w 0x1c94511852695ab 0x1c8425e84f71447 0x60c0be817f15b6 0x240028ade95b7)) (q (w 0x7960f2818302fa 0x1c540f285031445 0xf3c56d86a3124e 0x73c11582390d0e) (w 0x5f40bf8577128e 0x1c74384872f0306 0x2b74380470995aa 0x3fc49747098e12))))) (q (q (q (q (w 0x5ea56ac2711447 0x25f256dc1230242 0x1cbc214856309ee 0x98c0d2890f0fea) (w 0x20c13781dd057e 0x3fc38a817b0382 0x31408180ef01f6 0x1c6439982710e12)) (q (w 0xeac41b871c82f7 0x2545468343081a 0x137417687110626 0x5f40bf84bf15a6) (w 0x1ccc13887090306 0x2adc39087250e32 0x288c56d417b82f6 0x21320bdc27102f6))) (q (q (w 0x25f6370890f822a 0x5ec35187330e32 0x73c569865482f7 0xa2c3b54655928e) (w 0x2b6e27b84bc9447 0xf4429c853b0e65 0x140c182872f0e2a 0xd0c27b89cb0e42)) (q (w 0x143c34383cd0a4a 0x8ac11c80610626 0x251c0e784dd09b6 0x60c0be818102fe) (w 0x15e4281872095bb 0xd1c27b840d1396 0x1a1c1e685290a4a 0x1c44189850f0472)))) (q (q (q (w 0x1c9456984dd09b6 0x8ac38481830e32 0x5fc0e78061128e 0x1a1e0bd870102fa) (w 0x1c92404c8090801 0x2b44388870915ba 0x5ec38086870d46 0xee431a867082f7)) (q (w 0xdbc2b789f10a2a 0x1a1e23b849d0936 0x4c20bdc17b0e31 0x5fc32a470980e6) (w 0x60c0be8009000a 0xeac24e41eb83d6 0x2b461bb83348cab 0x15ba1edc5f307b5))) (q (q (w 0x1fd256ec53b08ee 0x13fc2aa4adf8872 0x2b8e196849895c3 0x4e2572c8690a2d) (w 0x2b32573c1230106 0xc141fa4acd82f6 0x238618988e095d3 0x22d60bd88b50e09)) (q (w 0x95a40bc40d102d 0x6040b986c30536 0x2bae0bd870502fa 0x205c3908ad70e21) (w 0x1c862bb8aeb1466 0x118c1f280e30d85 0x2b5e0bd87050852 0x272575c28b1081)))))) (q (q (q (q (q (w 0x2b5c390409d881a 0x1a8c1e88acd0e5e 0x2b4c3924721916a 0x2b2e0868aca8e4b) (w 0x1c4404a8ad38272 0x25420747118e4a 0x1c72392c13d0272 0x1840e747118e22)) (q (w 0x2b4c0be817f15af 0x1c4638e87110e02 0x18e40f586170649 0x1f9423b838f08de) (w 0x2b340f880090806 0x20d431541eb87a2 0x2423b847908de 0x158a004c1f1001a))) (q (q (w 0xe1418881f18a06 0xf8c21481670082 0x792188c3dd05da 0x13844dd89470472) (w 0xffc32a83130686 0x103c19581eb0012 0xf441ee8acd0276 0xc4456b871d0d46)) (q (w 0x2b34397817f1596 0x95c14581830a72 0x1c7444386c302fa 0x1c841e8817b0e0a) (w 0x9d43808181116a 0x1c8445a86a30e22 0x5fe23986e08013 0x1c140be818104b5)))) (q (q (q (w 0x2406281e582f6 0x1a8c390871d02fe 0x1b0a004cacd116a 0xa2c14d856108d2) (w 0x7ae06288e882ff 0x5fe0bd817f0e09 0x1c52188c0950275 0x2b34397800902fe)) (q (w 0x1c140be818104ae 0xe7c255417f82f6 0x2b342bb872e870b 0x150429c417f82fe) (w 0x60c0c083d7073f 0x11ce1b784508307 0x11dc0c188370936 0x3a42d686450e66))) (q (q (w 0x1c740f282570536 0x34002818102fe 0x1c140048acd02fa 0x12aa002c97d02f6) (w 0x2182004c3c9080e 0x364f883890a5e 0x2552002c0050e65 0x10a424f417b8516)) (q (w 0x5fe287888882fb 0x18a2002c0050e31 0xb9c311418185ce 0x79617386268307) (w 0x2ae2257c2e7095d 0x102c54c46238206 0x18a6203871a8c4f 0x1cea31cc271125d))))) (q (q (q (q (w 0x13b455e4655881a 0x1b0e13b8aa68d47 0x1092370c27515cd 0x110c4df442588b2) (w 0x1c160fc89fc8e03 0xd6a388c36f1331 0xada38ac42b086e 0x34c4b842b7895a)) (q (w 0x118c5474719800a 0xad423485608e37 0x1c864e381cc8e3b 0x73a397c19904b5) (w 0x28e2399c1b900ce 0x444201473b800a 0x221e18c883787b2 0x1411d877d0bcd))) (q (q (w 0x11c261830e8bcf 0x1df618c84d88987 0x24d419a4889895a 0xf2420384a0916b) (w 0x24be02681ba91d3 0x4c409780b51355 0x4442004947800a 0x20c0e081dc92ab)) (q (w 0x44418f887092e3 0x21c600287e507fe 0x17c44bec649091d 0x26ee3c387d91333) (w 0xf8a4dfc1091409 0x162c39d835b0862 0x22a41f149fd800a 0xd42ce4a058886)))) (q (q (q (w 0x141f283e30aae 0x15ec2d280e68b3b 0x9dc3924a39800a 0x2a660fc819e951f) (w 0x6be08181af1545 0x2a9e23e84790f6d 0x2a9c37884770dfd 0x1a0c220869a954f)) (q (w 0x12ec10285009573 0x129255ec533097e 0x3743444385870a 0x2b2e1508556894b) (w 0x5607b87670029 0x1d9e2a0847f0add 0x2b3608a84810801 0x2092569c61f0649))) (q (q (w 0x2b5e002847f090a 0x126a3f5c2450fd5 0x229a573c49d06de 0x140a448a7800a) (w 0x23ee00288fa8293 0x24f2387c0050e1d 0x143c0493d800a 0x15ee002857a8f03)) (q (w 0x15fa008c0050021 0x1449c457f800a 0x162e002858a9273 0x161a2c0c0050b01) (w 0x142ef4587800a 0x178600285e08bbf 0x16122edc0050bb5 0x142eb4585800a))))))))) (q (q (q (q (q (q (q (q (w 0x7d600281f48baf 0x2732476c00511d9 0x144a549cd800a 0x23e600288f89297) (w 0x26ca412c0051049 0x1443949b3800a 0x2586002896090e7 0x276a4bcc00512f1)) (q (w 0x144b149db800a 0x27e600289f892c7 0x277a4d5c0051355 0x1452249df800a) (w 0x28ae0028a2a948b 0x289a385c0050e15 0x145604a27800a 0x2b061d68824800b))) (q (q (w 0x2bb604181c103bd 0x1902577c2750d79 0x2bce2398af18be6 0x6ea57ac5870bbd) (w 0x2d44e285870ba6 0x14542c0866a95ef 0x1f7c43083910636 0x269411b882495f3)) (q (w 0x2bf624e8ae715f7 0x95a57fc11b0801 0x6443a04b018322 0xddc2804b038f5a) (w 0x64425682b7097a 0x2c1e2bd858e960b 0x161c2e34b0980fe 0x173c0dd4b0b833a)))) (q (q (q (w 0x12142ba4b0d8bb6 0x273420c8ace961f 0x7c33d49cd8a72 0x2b3e3df80230032) (w 0xe24588c58b06b5 0x10e42b186bc9627 0x64412d4b158852 0x17bc31d844a962f)) (q (w 0x9640198b0a9633 0xc541ff4b0b84ae 0x140f24b1b890a 0x204a58ec3190636) (w 0x45409548138afe 0x2c860ca8256963f 0x28e2591c27104c9 0x11bc3124b25816a))) (q (q (w 0x86c28a4b2788ea 0x2cae1778b109653 0x404596c40b07ed 0x9c43944b2f860e) (w 0x122408a84008e53 0x13d627a855e9663 0xc92599c5850c11 0x50a59ac6250c32)) (q (w 0x4b259bc141017e 0x4040a14b3981ba 0x2b4e2c58ad28287 0x1bea59dc2c90df5) (w 0x9cc1344b3d923e 0x6be13981ae967f 0x66a484c90907e9 0x81c25e4b418066))))) (q (q (q (q (w 0x1f9c3ef4b438402 0x914123893c968b 0x2d261508824968f 0x63c0e94b4b8522) (w 0x23f618c88fc969b 0xb72583cb0700f9 0x170c2ed4b4f8402 0x1e40e94b518336)) (q (w 0x2d5649e81cc96a7 0xb72057c2bf015d 0x14ec2aa4b5784aa 0x2d6e081826696b3) (w 0x2afc5aec5870ba5 0x2d8621688fa96bf 0x1f7a5b1c0dd108d 0xbdc25f4b658a6e))) (q (q (w 0xbcc1f34b678326 0x28f623b8a3c96d3 0x2dae25f8a210975 0x95a5b6c0c91621) (w 0x14442b74b6f848a 0xd44fc447b88f6 0x374179884696e3 0x1c40348b5e96e7)) (q (w 0x2dd618c88870672 0x2dde17984311299 0xc641eb847f07fd 0x2dee2c2865c96f3) (w 0x74a5bec4d7039d 0xeea5bfc18d0466 0xff455f49a39346 0x4b25c0c4ad13d2)))) (q (q (q (w 0x12fa5c1c1110196 0x246a5c2c19305f6 0x127a5c3c1b90642 0x2e261d8833b06ea) (w 0x17925c5c033097d 0x8ec03880690afe 0x2e3e2ec8538971b 0x2e46098806f0b0d)) (q (w 0x154a5c9c3cb0945 0x162a5cac53d082a 0x15525cbc111022e 0x95a5ccc53f052a) (w 0x2a441374b9b8972 0x2e7e50f807e973b 0x2e8616382c30bbd 0x2cec2bb89ef09e9))) (q (q (w 0x13d63d98b3d0fae 0x1efa3ebc3d11409 0x62c5d044f589ea 0x8e403b82d503a6) (w 0x27be1c8835a8f7f 0x95a27ac4f50fb5 0x2b9c5604a0583f2 0x28fc4218233045a)) (q (w 0x2bf259dc2c910de 0x14b44c889d10fbe 0x237443787e71086 0x279c3bf84eb0592) (w 0x1f3c37d84f508ee 0x8e43b744eb8fb6 0x1bee29684da89eb 0x3a23bfc38d1049)))))) (q (q (q (q (q (w 0x280a3e7c5db0b4e 0x88c26d47db887a 0xebc4124a03843a 0x13ae27587b2967b) (w 0x1ece03381170259 0x13c5d1c05503a1 0xa7c5d04ba5864a 0x14c5924ba785ba)) (q (w 0xf443f283ff1753 0x2d44624bab94ee 0x16b430c80e7174a 0x2eb653b835b0c4a) (w 0x2ebe014819303a5 0x100a5d8c1190d41 0xe3c2014bb3966a 0x9e410085de976b))) (q (q (w 0x7440e98587043a 0x49c08b82db05ba 0x7345a7819e976f 0x162c1908402969f) (w 0x10544a64bb9972e 0x2536309835b05fe 0xc840e8804b1189 0x2e8458741b98372)) (q (w 0xb8417f887d0c22 0xa0413d82d4918b 0x1a8c25d4bbb8bda 0x107c31282f907c6) (w 0x2edc3f28403071e 0x13cc06580db07a2 0x161c2c08bbb0a72 0x32c06d83d11772)))) (q (q (q (w 0x2ef653b84ad0372 0x272a424c5771091 0xaa40cd85390a9a 0x2d0c2e385fd1776) (w 0xb6c16e858704f2 0xf8a5dfc4ad13d2 0x14e24f2c2f913ca 0x13cc0f98bc18bba)) (q (w 0x246c1c885169787 0x26a44e581c51232 0x2f164e386650ce6 0x10a427b82b50ac9) (w 0x263c50c86cb0f06 0xd6c23f89e69433 0x13bc28885df178f 0x26a44e581c51232))) (q (q (w 0x2ee42c38665178a 0x26a65c3822d0466 0x1dc43c185771431 0x32c06d80d71352) (w 0x28661e884ad13ca 0x21c40e283951231 0xf8421884bf0c4a 0x8cc1e885df1382)) (q (w 0x16042c384ad045a 0x445e180cb01b6 0x12b406580db07a2 0xb844ff891a9793) (w 0x279450c8bc905c6 0x9341e884ad170e 0x286614082d693ff 0x177c29f82910a72))))) (q (q (q (q (w 0x32c06d83d10b0e 0x2f3620c85389797 0x161c3228bbb089e 0x71c48c4bcf9772) (w 0x17bc5e8c4ef1362 0x293c1c7844f0c76 0x4445c187e50806 0xdd4170824d179e)) (q (w 0xf441f382fb07ca 0x273a5e7cb87095a 0xd6c438c871063e 0x2eec29c84f3139f) (w 0x2f4e1e88bb90b0e 0x71c41284fb1395 0x63447d4bd5836e 0x2f525ebc919039a))) (q (q (w 0x9245eb81c71362 0x2f56256853b0a72 0x123c3248bd10be1 0x1f94201838f17aa) (w 0x10c45e981111706 0x2f465c384ad07a2 0x2e5c0088bc3139d 0x2f3c219812b0222)) (q (w 0x9342568b8717a2 0xf941ba82e1163e 0x273e1e883e705f6 0xffc5e7c3911411) (w 0x26744e54bd1890a 0x100c0e58a4f071e 0x26a40888b830fca 0xbec1f2837505c2)))) (q (q (q (w 0x18925e9c3d107ce 0x442c08bc310e2 0x92429c487187a2 0xe3c4e587810a96) (w 0x2e0c3f284030396 0x2f4c21888710222 0xdd417084ad170e 0xf441f382fb07ca)) (q (w 0x19042274871845a 0x273c37b4b838be6 0x21c437b49cf963e 0x273e58f824d139e) (w 0x2e5c5278645089d 0xdd4170840307fe 0x2f4e1e883e507ce 0x1a1a5eac355089d))) (q (q (w 0x2d0c167852d095a 0xb7413c82a903c6 0x2b241ff468785b6 0x72c4d88b27093a) (w 0xdd458f868710e2 0xf9421d843905e6 0x187c2c0813100e6 0x17f42bf8601172e)) (q (w 0x45c17081110b0e 0xf441f382fb0256 0x1a1e12689cf0bfb 0x1a1c438cb1f0dc9) (w 0x27fc1268bbd0d0f 0x19c5d149cf8d0e 0x27fe5cb858b0806 0xaa610e82a905a5))))))) (q (q (q (q (q (q (w 0x2dfc0e881bd03da 0xe3c1924ba3824e 0xe3c5d24bd98806 0xf443f28bdb8806) (w 0x6f40f78bb697bb 0x45c0e8857f0b9a 0x27fc30f8bdd024e 0x2f7606580db07a2)) (q (w 0x2f7e53481150dd1 0x10c420a8ba30fc9 0x15fc1ad85f90b9a 0x228418d83150b02) (w 0xbcc44f87110172 0x2f7c4ff8bdd12e6 0x36c06b824d07a2 0x212436040b98196))) (q (q (w 0x45437985f98dfa 0x5725d1c0d70fca 0x2f765d084851652 0x176a2fcc5f90f85) (w 0x13c45e14bdf97ba 0x2f6408a85f897c3 0x19cc5d18be117be 0x16042c380110c3e)) (q (w 0x35c12683d10b16 0x8b411980cb01b6 0x2e8e033812e8bf3 0x2e42fc8bd9822e) (w 0x12d414885548bf3 0x2f2c2ed81cf0a5a 0x442e68be1037a 0x49c08b85810afe)))) (q (q (q (w 0x8cc06580db07a2 0x10c42fd44b5845a 0xe3c5d18ad28bf7 0x17e425a87e50806) (w 0x32c06d824d07a2 0x18dc1dd44b58172 0x228418d83150b16 0x12d44b982f30e22)) (q (w 0x2e411c80cb01b6 0xad44ae40b994ee 0x17e65d18580896b 0x2e634389cf0171) (w 0x2ef44f28bc91351 0xf4454584ad170e 0x189231bc0cb01b6 0x2b9c24d83890856))) (q (q (w 0x25761e8849d07fe 0x2c9c38a8711093d 0x445f0895d08ea 0xf4408b8b970b02) (w 0x19c03c8ad29353 0x1f94201812f08ea 0x1e0a4e7c3d11352 0x295c36584bf096a)) (q (w 0x18dc4e782e105ce 0x35c062824d0172 0x2e634380cb01b6 0x12d63a6890f0dc9) (w 0x12d231bc4fb0aa9 0xbe41f140b98172 0x162c38a835b0d0f 0x273e14085ec8d97))))) (q (q (q (q (w 0x73c0e982170379 0x18ec1c785ee94af 0xdd4527844f17a6 0x2a2e1e883e507ce) (w 0x11d40958b970e29 0x4b25dec3d107ca 0x2f265cb858b00ce 0x100c5e9c055039d)) (q (w 0x113a5efc11700ce 0x79c2f64be38c76 0x295c29c8be5833e 0x29142e685c70832) (w 0x161c0f28079062a 0x4445cb873b0afe 0xdd41ff82e3022e 0x1f0c2bb871a97cf))) (q (q (w 0x2fa6360871b8f96 0xb8c18c89c90e75 0x445f08be697d7 0xffc17181170222) (w 0x2b825f6c9c917cf 0x209432e8ae18a7e 0x2faa5f7c4310bde 0x14fc2aa4beb86ea)) (q (w 0xf9c5f58bec97e3 0xf441ff824d07ca 0x2fae3f281170222 0x67c0e881e30379) (w 0x2eda5f6ca571532 0x45c2c389e710e6 0xb3c1694bf38222 0x67c0f381e30402)))) (q (q (q (w 0x2f2c37e4bf59532 0x6dc26a823317d2 0x2fcc5fa81cf03a6 0x171c5f08bed12ba) (w 0x442c085cd0c02 0x36c093857f0b0e 0x2e41268beb01ae 0x1f9408a81170222)) (q (w 0x2f2e1e883ff05c6 0x4445f383190e75 0xdd41ff82e3022e 0x22741c5835a97cf) (w 0x2e5c008873b17c2 0x2fa61fe811105c2 0x9ec0ae84d30a71 0x17bc5f78be289a7))) (q (q (w 0xdd44e48be897d7 0x2f2c52787b307ca 0xf441f3824d0172 0xa445704bf38256) (w 0x2edc439823315c3 0x160406b8b27089e 0x2f842bd863b0cc6 0x32c2c383d10022)) (q (w 0x1054126811701b6 0x150c26982d697ef 0x2a6443981cf0586 0x10dc269c48f176e) (w 0x2f2c20a8bf70696 0x445f08649022a 0x161c2e38bed07a2 0x49c065857f0b9a)))))) (q (q (q (q (q (w 0x2e408b8bf301b6 0x8e41dd4bb7849a 0x11fc44e8bf503a6 0x2fa4593873b06aa) (w 0x18042c083fd022a 0x171c0088be10c5e 0x93408b857f0b0e 0x192408a84d297eb)) (q (w 0x171c5f6801117c2 0x49c2bf85cd0b0e 0xdb424f824d022e 0xf8c5fa834b069e) (w 0x2f2c05c83d1176e 0x2fcc09380cb01b6 0x2f7a269c1150dd2 0x17244ff858b1532))) (q (q (w 0x440cf8bde93ff 0x7a60f48be10b8a 0x13445dbc27b0a71 0x2e842a1815d05ae) (w 0x14e25efc23310e6 0x2d3c5dd856b09aa 0x2b4c2e38bdf05b6 0x2fd609780670b0e)) (q (w 0xdbc1ef8653091e 0x29a44ff81e906b6 0x93405c80db0196 0xf442698403071e) (w 0x2fcc1f08bcb082a 0x100c1c781e90e2a 0x134c53489ff1796 0x2e45f980db0196)))) (q (q (q (w 0x5b25fbc3d1049a 0x28c16082d704fa 0x14e20b6c22d10e6 0x9e426a827d8a8e) (w 0xb7416d8b4f1776 0x161c56985c702da 0x25e403380730b3e 0x110c1b783df1126)) (q (w 0x27fc20181e906b6 0x93406d80cb14d2 0x2fdc24483e107a2 0x2f2c201838f082a) (w 0xf4405c8bf309a6 0x17342e38bec97ef 0xc6c5fcc57f0b0e 0xd3c4a680790632))) (q (q (w 0xbbc5fa4bfb891e 0x100c1c7847f06b6 0x32c53481e913fe 0x7a45fd83d101b6) (w 0x27fc3298403071e 0xf4406d80cb14d2 0x2e45f984d31796 0xf445fb83e3049a)) (q (w 0x1e41b682fe83d3 0x184c0f4812f093e 0x32c2698a6913fe 0x93405c8bf301b6) (w 0x7a61e88bf707c6 0x1c6e3ee871b0dbd 0x24f429c89bd0c55 0x2d3c5dd827909aa))))) (q (q (q (q (w 0x2b340b682dd05b6 0xd444bc859f00e6 0x27fc30983e305fe 0x19c56985870b8e) (w 0x32c06d83d10806 0x224c03c824d14d2 0x2e45fb81e90912 0x134c201838f17e6)) (q (w 0x74205ccbcb07a2 0x74a0f4c1cf1532 0xcbc39d44d38402 0xcbc43e459f805a) (w 0x100c096838f005a 0x2f2e0168130969f 0x2ef61e883e7177a 0xdd43f28a4f169d))) (q (q (w 0x2fce1e883e507ce 0x127a05cc0b90969 0x1c541f18bf586da 0x135c43b4bf786b6) (w 0x97414c8b0490ef 0xd5456986e70322 0x972582c2e3089e 0x2fee25281910aa2)) (q (w 0x45c1798b050dce 0xf941f38375022a 0xb8c5e486650c8a 0x1f9408883d107fe) (w 0x87416a4bfd82a2 0x93c2ef88731156 0xd6420c8539048a 0x5445e48645089e)))) (q (q (q (w 0x295c0c585870302 0x15fc2e6873b0632 0xb8c08b81110b3e 0xf945f3837507fe) (w 0x22ae1e887e507ce 0x2ffe27684f31199 0xc544558431148a 0x4445fe8be70e76)) (q (w 0xffc17187e5022e 0xf441f283e706ea 0x2e9e5d382da9157 0x30064f38bfd90e6) (w 0x644601c29b04b9 0xdd408a8b050dce 0x1994322811707ca 0x4441ff82e31792))) (q (q (w 0xf441f382f30fca 0x23bc5fd86c8960b 0x22ac1e883e5160a 0x2c162cf81309157) (w 0x1f9408b81111156 0xf9c1ba83ff05c6 0x15d2455c3d107ca 0x27244554bc989ae)) (q (w 0x301606e86e69157 0x2e43f281151156 0xd661ac844e9157 0x28244f083911049) (w 0xc7c4124c0785c6 0x13b414d8a8a9813 0xb84252819104ba 0x1b9a605c3d107ce)))))))) (q (q (q (q (q (q (q (w 0x302e6058c0d963e 0x1ecc3af8be9169d 0x160c39d4be985c2 0xdd417087b30222) (w 0x303e1e883e507ce 0x13cc27882470a71 0x100c0968bf30b3e 0x302c5f4cbe9181e)) (q (w 0xdd41708a4f0f66 0x2fce1e883e507ce 0xf441f28bfb1819 0x2fce05c88ab17e6) (w 0xb8452787b317d1 0xf441f283e706ea 0x2fa645580b917e6 0x1d8a5f9c5870bd9))) (q (q (w 0x2fee06e8c050912 0x121429d87d706b5 0x2fec4554c0b88fe 0x22ae4e48be90172) (w 0xf9c3f285fd17cd 0x17f64e483d107ca 0x257245cc2f91171 0x17f406d85810ebe)) (q (w 0xb8c3f28111022e 0x12722fec3d107fe 0x2fa638a8be78712 0xbec2528b9709da) (w 0xf9c1ff82e30fca 0x12961e880dd07ca 0x2e5c39d831506b5 0x2fee17181170222)))) (q (q (q (w 0xf9c21b84a51609 0xb8c2fe80dd07ca 0x1f941ff8111022e 0x2e5c5d144a587a2) (w 0x11d4593835b0b02 0x2ef406580db08de 0x22e43a784a50ebe 0x27fc5fb45fd87a2)) (q (w 0x2ef406d80cb0bfa 0x11d41e8874f0ebe 0x22ac05c84a508de 0x37437c8bbc8bfb) (w 0x129423c85fd14ee 0x972252c0b91156 0x27ba2fec299032a 0x2e842b985750832))) (q (q (w 0x17f45cb88ab8b0e 0x4441ba80dd05f6 0x88c60348b9822e 0x4aa4f7ca090fc6) (w 0x37443849ff972e 0x2e605c84a50e6e 0x12b4192861d1369 0xb1c40980bb0a72)) (q (w 0x29dc2b9876711ba 0x10641aa83ff00a6 0xbec3f280b907a2 0x1884600487185e6) (w 0xa8431b4ba394ee 0x17bc5d18be28c6f 0x15dc40b4ba394ee 0x2fde16486f697c7))))) (q (q (q (q (w 0x2e8c1c8831f161e 0x2c3e1e883ff06ea 0x2ec4dcc9b90649 0xd6c312858b0c32) (w 0x14c504853b0722 0xdd453b8871161e 0xbec3f283ff07ca 0x21c61e883e705e6)) (q (w 0x161c2c58bc51775 0x2c3e25685390176 0x6f40f681e30551 0x295c03e8239039a) (w 0x17dc2ea8597096e 0x2ec30b861f0a72 0x29dc5878ad3064a 0xdd41ff82a980a6))) (q (q (w 0xd5420c84330862 0xbec3f280b907a2 0x71448c45f785e6 0x267428b89cb161f) (w 0xa3c14182d51747 0x12b429c89cd03da 0x19a405d8325089e 0x17c42c586190c76)) (q (w 0x29dc1ad86250bde 0xbec02983e506ea 0x2eee1e883e705e6 0x1f4a5e2c87305a5) (w 0xf9c2fb8bbb063e 0xffc3f2887107ca 0x88c48c4bbb87a2 0x21cc16a82cf036e)))) (q (q (q (w 0x46429c853f0a9e 0x1884302858b0176 0x14c256831f06b6 0xdd453b83d10fa6) (w 0x1f941e883ff05f6 0xf944388bbb0bee 0x2f0a2fbc3d107ce 0x13c429c80bb0022)) (q (w 0x29dc17d85f709e6 0xf441ff805307ce 0x134429c45f78fca 0xd5420c8767064a) (w 0x21c4600844e90e3 0x184430686150c7e 0x1cec17f80bb0c12 0xffc029837514ee))) (q (q (w 0x16fc2e78bec8c7f 0x14aa5ddc5ef0c4a 0x2fb25e1c50309c2 0xc645dd4c078baa) (w 0x2fb2606c315065e 0x172443e832f0632 0x2cd2607c35b0baa 0xbd4016803716fa)) (q (w 0x10c45048391181e 0x3ec139883896fb 0x7942df8c06981f 0xc6429c8c07895e) (w 0x204c31f80bb065e 0xffc0298a7711ba 0x1064606863e9823 0x14c1ba8a771822)))))) (q (q (q (q (q (w 0x18fe1e887e507fe 0x17640de88711811 0x18742eb85cd0bb6 0x85c4f3823310e6) (w 0xb401b81d3039e 0x29dc31f800305ea 0xf441ff805306ea 0xdd453b8b7d0fca)) (q (w 0x1f941e883ff00a6 0x1cec08c86fe8c7f 0x2df61ba8a7700a6 0x301c29c84191775) (w 0xc645ddcbf90176 0x2df4604c315065e 0x14c1ba8a7707a2 0x3036219871a96fb))) (q (q (w 0x28c0a482c102dd 0x16c42d1844f023a 0x18941ad88250c76 0x5ba051ca770bde) (w 0x113c08e82c1028e 0x174c31e85d70b12 0xe4c18f8a570b9a 0x85c0298c0d0146)) (q (w 0x74c1198239039e 0xc01680370ec6 0xffc1ba87e516fa 0x732051c63f07a2) (w 0xb3c0f1821d033e 0x14fc2a7887305aa 0x17fc25785c90a72 0x46430486130c22)))) (q (q (q (w 0x1cec17f831f0176 0x51e029837510fa 0x10c4412829117d5 0x2df61488bf08bff) (w 0x195e32b8ae10bad 0x17fc18f8a570b9a 0x74c0e782170466 0x2b861ba802d006e)) (q (w 0xf445708c09028d 0x51e218805306ea 0x2fae17a83151621 0x18fc05188ef028d) (w 0xffc1f283e714ee 0x2e42fb87e507a2 0x51e13982668147 0x18fe07d85f78516))) (q (q (w 0x28c604c9e10fb1 0x22ae2c588aa8147 0x20bc28e851b067d 0x1a7c15a8429162a) (w 0x20be21c86bd0876 0x104458ac6ad0626 0xffc05c83dd0d52 0x2092606c49507a2)) (q (w 0x30464f3822d17ce 0x304e18f81b71049 0x30422fac5f50bb5 0x2d0c16e4c118466) (w 0x29dc2568bd71826 0x2f9c59a4bd78856 0x279c6088bd7182b 0x1f941e883ff00a6))))) (q (q (q (q (w 0xbcc1ba8a770856 0x2cd43388ba297af 0x1b7a5d1c22d0c42 0x28fc37e8c11981e) (w 0x29dc5d18c178712 0x151c13f8aac9833 0x29dc31082a9155b 0x14c60c8c170553)) (q (w 0x306613f8538982f 0x305a60dc58112b9 0x1f941e883ff06ea 0xbec21d84390856) (w 0x1d7260bcbd705e6 0x307e5d18c1d8fc2 0xaa41c48a3f0dcd 0x30345eb8c17183e))) (q (q (w 0x2e453b82fb05e6 0xffc029837505da 0x10e421587e507a2 0xc08e42a98876) (w 0x2f5e38a887d0b6e 0xc4c176882f0d59 0xc541978bba905f 0xdd41e887df05ea)) (q (w 0x10444174bbb80a6 0x2eec354849507ba 0x29dc3f283d107fe 0xdd453b8bd6981b) (w 0x265c0e94bd78856 0x18b40168037147e 0x29dc2f7887d17ae 0x1b024cbc42b06ea)))) (q (q (q (w 0x28fc37e8c17981e 0x10e402989970712 0x30744cb4c1f8876 0xaa45dd8c0d183e) (w 0xffc02980b914ee 0x1b6a154c7e507a2 0x1ae43af87d5181e 0x28c21c843b0552)) (q (w 0x2e41e883e507ce 0x10cc2228b108147 0xa450042a981c2 0xa401981d29403) (w 0x303613986bc9777 0x47452b82c91791 0x21cc2ed85890b9e 0x2eec0e7822d0466))) (q (q (w 0x14c05a80290066 0x204c0ac876a9793 0x27844f38bc9164a 0x28c05a80b914ee) (w 0x1f941e883ff00a6 0x307660886be82b3 0x13543ec8b850bfd 0x1f7422187d3063e)) (q (w 0x73c1168233183a 0x2eac01480331776 0x307e1e883ff14ee 0x744054c0a900f9) (w 0xb1416081bd10e6 0xe4c18a831f02de 0x17345f082a90712 0x15fc2c380110b22))))))) (q (q (q (q (q (q (w 0x3840ab81551026 0x14c05a8a77183e 0x55e3f283d107fe 0x307e27984f10a71) (w 0x55a610c1770d09 0x56605180b902b2 0x295a611cc1d0fb9 0x9340ac4c258b9a)) (q (w 0x9345f08c0082b3 0xffc02980110b0e 0x21cc16d4c2794ee 0x30ae177835a9853) (w 0xd459280b5184d 0x14c53b815907c6 0x28c3f283d107fe 0x176a0acc0b9049a))) (q (q (w 0xa6412e422f845e 0xb4445b4c278316 0xdc12d825d03a6 0x8842ed4c2d805a) (w 0x15d412a8299039a 0x204c43982c905aa 0x39406885810b0e 0x30b44554c2f94ee)) (q (w 0x30b61f38c2706ea 0x2f2459285871801 0x279c05a805314ee 0x56405c80a30ebe) (w 0x5663f283d107fe 0x2f260c581fb04b9 0x176a4bbc54312ed 0xd6a5e4cbc91322)))) (q (q (q (w 0x15d42b983910a82 0x14d45a1859e9803 0x62c12d825d03a6 0x2f2460082cd0bb6) (w 0x17846004bc992ee 0x2e0a618c22d05a2 0x15cc2ba85410722 0xc640de81d09867)) (q (w 0x18442e782ff065e 0x30cc1638ba10bb6 0x30d60568c319862 0x96405681911861) (w 0x309c616824704b6 0xffc0298a7713ce 0xdd44f085490fca 0x30c61e883e507ce))) (q (q (w 0xf9461880031859 0xf441ff805314ee 0x30ba618c9e10fca 0x2c741cf4c3793ce) (w 0xf4417982ef17d6 0x30dc6184c3981a2 0x14c05c815913c2 0x30c63f283d107fe)) (q (w 0x2fe601a82f317f1 0x10341e484e1067d 0x9741038500986f 0x2f2261dc1910d12) (w 0x16041f283e706ea 0xf441ff80530b16 0x14c53b88130fca 0x2f263f283d107fe))))) (q (q (q (q (w 0xf8c347817b0d55 0xcbc18c8a5682f7 0x96c1238bc8987b 0xf441f3819105f6) (w 0x14c4f38c34987f 0xf9c1ba87e507fe 0x9644f083d107ca 0x10c414a89ee986b)) (q (w 0x2f241238259186a 0x29dc0c781910316 0xf941f3837507fe 0x30b24f7c9e107a2) (w 0x27bc616c25b048e 0xffc0298a7713c2 0x27be1e883e50fca 0x30d62778a090fa9))) (q (q (w 0x204c61a8977185d 0x29dc02980e501a2 0x1f941e883ff13de 0x56605c81591862) (w 0x15bc4e783910c41 0x22de4f08531116e 0x17c42e887e114ad 0x295a4f7c5af0b66)) (q (w 0x176c6098c2f8b9e 0x1f7c4b34c31839e 0x2f9c2f849678fc2 0x8d44b38a570b9a) (w 0x27bc08e89771862 0xf8c1e98991086e 0xa401a80331776 0x278453b857d1756)))) (q (q (q (w 0x2d41e883ff00a6 0x56405c80a30fca 0x1f843ef887c87a7 0x150c13c857292cf) (w 0x2e84110857484f3 0x2094197899103a2 0x10ac4f08b350c42 0x23124f7c279086e)) (q (w 0x259c4f78391062a 0x62c5e4824704b2 0xffc0298a77031e 0x10dc21583e70fca) (w 0x27841e883e5187e 0x278453b83e5185a 0x1f941e883ff00a6 0x259e4f08be8918b))) (q (q (w 0x29dc46280050936 0x1f941e883ff00a6 0x5660ac80b907a6 0x176c43982c505a9) (w 0x14e4122824f07a7 0xc645f581810832 0x204c2c085870e76 0x29dc1e8818f0322)) (q (w 0x74a462c05306ea 0x21cc5058c3d160e 0x15fc2c385db0b9a 0x14c53b88130b02) (w 0x106c53c811c93df 0x30c42d0858906aa 0x85c439823905a2 0x27bc01681cf03a6)))))) (q (q (q (q (q (w 0x231412d825d048a 0x14c1ba8a77184e 0xf441ff83e507ce 0x140c26645a18fca) (w 0x62437e82ed0dea 0xbfa462c29d0322 0x19042f7860f062a 0x183e1ba844f0c76)) (q (w 0xc5418c86210301 0x182418f84ae94f3 0x14e453c82ff10fa 0x2f261ba860f0a9e) (w 0xc5453c862104f9 0x96c462825884fb 0xf9c2d082470232 0x1f522d0c7e507a2))) (q (q (w 0x1682462c981053a 0x56405c80a30fb2 0x161c2c083d28b43 0xb0414243d394ee) (w 0x34420c841b07a6 0x954129818b01ca 0x1ad45f1879097d3 0x1ad436b81730f72)) (q (w 0x5cc40b4c2d8f72 0xa3420c862a9863 0xd62315c2570a72 0x10c4312435986a2) (w 0x8d41174c358886 0x1e3c23186ce845f 0x140c27084ce846b 0x21cc10483d2987f)))) (q (q (q (w 0x29dc2c3824504a2 0x85c58381ce87a7 0x29dc2c085db045e 0x2dbe14a8b6e845f) (w 0x310616082c50bb5 0x28410f8b0703a1 0xa3c0a985db02de 0x29dc2c08c4105a6)) (q (w 0xaa41c9816e8143 0xcbc5fc415382aa 0x72c19d41558632 0x310422782d506de) (w 0x38c0c5825517d2 0xf8453b80050c8a 0xb5416281bc8727 0x9141288873039a))) (q (q (w 0xf441c9862b160f 0x2c7418c8a77000a 0x29dc002864506b2 0x310416b439381c6) (w 0x18ae2c0818b04aa 0x19141ac80b501ca 0x38c0298a77000a 0x2f561a58bd497d3)) (q (w 0x135429c825105b9 0x9141424bf9839a 0x8cc4398c41051a 0x160420c841b17f2) (w 0x2d52142ca770b0e 0x95c14c828d10e6 0x113c1be837b07a6 0x2b4c1ac8587050a))))) (q (w 0xe4c5f48a7717aa 0x160440980e307a2 0x173400286450b0e 0x2d402980e50afe) (w 0x28594ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,9445746396616023679136),(6,572010484829134927),(8,1805979735667294212),(10,65289853472986468395065491),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(28,515044718053547161499015979150),(34,120960776315013),(68,7674552683927042113669),(75,4612140924325849178129),(76,8412530502476195242009),(78,68009493773195773224362132),(79,4219246330294658346999938901147780),(80,9683496580350860706119594182333520364731440873476),(81,50778352803560183048773652),(84,43866146631948389591896456435440074756),(86,46732801359901),(87,101166210342935),(88,104465952989207),(92,92364815900697),(121,846777897163399315),(130,8117540287063193264261),(161,65289853400915678338285701),(163,103366240968852),(164,2150128559605231334346751075393563),(169,1182067457146084930987047853879083186602000390),(170,118432388216733509424960024063260781330438),(171,246385370939037142761162885275928913707029),(172,6198678017601971068969),(174,69826370846779),(175,119860593524822),(182,67131490300198101722605409701690736646),(189,633901768398830479985848262697),(190,14831853648),(191,1153049061915222125),(192,222108194734179),(193,218259904036963),(205,10773132750418941878276),(206,10773348923201055662084),(207,10773348927599370608644),(214,810742502202318980),(215,8412674663849263308932),(216,1026919682631049348),(220,3800421139084214607879),(221,1324083581899038726),(222,1324114368627269638),(242,224307217989731),(244,88255274414892394825711620),(245,990910679572062229),(248,139103590645948),(250,1806001728584532012),(262,1153060604975915181),(265,77380587561800836117282978),(279,144291687802941061186670630588239971401732),(282,9335047906772287815708),(293,1842004136921817106),(310,8449455562006065258644),(316,69825297096763),(318,11510708184479510129546303910325294441523952697394),(322,11510708176312068770293118046732670413219874136085),(331,68725651234845),(340,2150165700526935801809428260470790),(341,70730019589193055906054301),(343,9335106447525364908189),(344,68725651431484),(345,633896030576569881606447734944),(347,463926291520200745),(367,80273342496835),(372,887298196832829572),(373,896305396087570564),(382,11953868503918762827780),(383,11953940561512800755716),(384,11953940565911115702276),(385,8560262144832491298952),(391,1026932878649892996),(392,65289410611503914898604180),(401,12027664488512367419398),(402,12027736546106405347334),(404,13826056326),(422,1139532216054038556),(429,15053020595190753755202),(431,923326993851793540),(433,932334193106534532),(435,986377388634980484),(436,119860593524899),(441,53332622827593),(449,118761551667348),(450,9445746396616225054880),(460,38387453479846891496267846),(461,454917444139032612),(463,572011034853392434),(473,122407650373614628820762655),(489,1204384529251398104038255848306337938094997508),(490,14757962747159198941214),(493,2150158273189152981948456065581074),(495,360328106927792153),(500,454914145603756037),(528,269902968788186869195566759980),(530,9445872496856035664072),(569,105181121517887267174752284),(573,572024229798355023),(584,1837529677708247086),(594,756652571858640921),(596,9445746397715736633504),(599,213861857525859),(602,92364815532057),(609,1049450876786745509),(617,274745968568901640),(629,235),(634,29139809837073),(638,1639378441399468108),(639,1639370194458083372),(640,1639378441399271468),(646,633901471222454571343560704204),(650,1648378493358686254),(651,1648386740299874350),(675,14905536733288342437946),(701,1751936540138848260),(702,53332622876701),(703,1769950938648330244),(704,1787965337157812228),(705,40134926082068),(706,1751958533056086060),(707,1823994134176776196),(708,3318039),(709,1842008532686258180),(710,12064648055249806393410),(713,3252489),(714,3318025),(715,3350793),(716,37480722203628425615786028),(717,3318029),(718,170161456337568176345753891790966115942406),(719,247610980067397176060280905734),(720,6198529394965842567188),(721,3350799),(723,3252501),(725,3318037),(726,3350805),(728,3252503),(730,689132665060360244),(731,3350807),(734,3350811),(736,3219749),(737,3252517),(738,3285285),(740,3350821),(741,3186983),(743,3252519),(744,3285287),(746,3350823),(747,1769972931565568044),(748,1787960941393371154),(749,1783483730447679532),(750,1801471740275482642),(751,1819512527466643500),(752,1842030525603495980),(755,1176501089039917271056484411686916),(756,3350833),(757,1769946542883889170),(758,1819486138784964626),(759,14352044320389790793794),(760,14499618272979467206722),(761,14794766178158820032578),(762,32040297616812779986280454),(763,99516071182397),(764,119988322751631005344481284),(765,68725584339004),(766,55528894341140),(767,1393940871249035713170429693314288212014104604),(770,3350847),(771,80273342496875),(773,4161232925),(774,3252549),(775,1382790498649770401601173323471359296974061572),(776,3318085),(778,3187015),(780,3252551),(781,3285319),(782,3318087),(784,14942340130748496445506),(785,815235655193903188),(786,14610298737421724516418),(787,1031441426146336915),(788,1031448024021803144),(789,17613609714418013345323467744682754052),(792,3221610527),(793,3285329),(794,3318097),(795,68727664844845),(796,99517144924293),(798,3219805),(799,99516339658813),(801,3318109),(803,108306794856456),(807,3318111),(808,756685010740740136),(810,1031448023216103557),(811,118781573940592284986097708),(812,3285359),(813,1026900988382969956),(815,900800198816596040),(819,954843394345042004),(822,1134987379439861884),(823,80273342496894),(826,80273342496854),(827,80273342496870),(828,684627416702812184),(829,1008886589873487968),(830,810728206269186100),(831,657604719426961424),(835,454914145604223053),(836,486444288650321940),(839,486444289657053225),(849,15053034108739421585474),(853,454900949786730537),(861,981897982155882520),(865,1031423831812808851),(869,144296507045541279525348927843585333706756),(870,138548934582325),(880,761196308224704647),(885,80273342496798),(893,67627347927078),(896,68726255427661),(898,68726255132717),(900,22541666254865),(901,2150098844208105591415719610859524),(903,2150098844208105591415721020260358),(904,55531042119757),(906,123314344747336099095494722),(908,14942159953224739758086),(909,6678288876412338962460),(910,1153060607123431581),(912,3800484168587807080484),(914,554661217457452953934406795412),(916,117110136447109),(918,8412544059460069523593),(919,454892702778163205),(921,463893304023654407),(925,247610980104290664207699984388),(936,887298197302730884),(947,69826371084375),(949,8523317279),(951,3557163037),(953,382851052867067933),(955,8302007721203017785480),(957,69822545387549),(958,495452590436966473),(959,2251609936497483573855380341899308),(960,2048766033420227578026672261546020),(962,810695766582026292),(964,900818887359651892),(978,981901280825409620),(985,391835709247488007),(991,1000293939048398565982918221841),(999,17613974810171790883760327713186004996),(1003,563017029469773901),(1005,68725986926609),(1007,463922444504809545),(1008,463924093772251215),(1009,69827377741886),(1010,51682885672982),(1011,69825297276990),(1012,436896997308620825),(1013,382838957635182617),(1014,463922444504735766),(1015,68725987065885),(1016,40133852315665),(1017,51682885394454),(1018,50583374045204),(1019,69827377725500),(1020,45633289560089),(1021,60480052568134),(1022,8006697660041149349940),(1023,990910679572979865),(1024,8523849787),(1025,9445746397716005191881),(1026,977365238222061640),(1027,454910296507842580),(1028,572017632124526614),(1029,140754468700221),(1030,1139529467276402889),(1031,977365240235425864),(1032,977365238221963294),(1033,19948382936384840604368900),(1034,689132662241525788),(1035,9445746396615218036889),(1036,8006589573650897764380),(1037,787363113913812898912548536350),(1038,6198795141428650868776),(1039,7379386762146062336052),(1040,67626743660580),(1041,1139536614907412668),(1042,262470492037476332793191841836),(1043,70125040170545079710187655),(1044,855785095612776583),(1045,7305671843998910709895),(1046,55529901023268),(1047,35892827378694081346108026672359448600),(1048,1139529467276009620),(1049,101715093651496),(1050,15089571773478917521414),(1051,47833453633555),(1052,1139511872942481556),(1053,855785096015585430),(1054,725165861937872926),(1055,1044936279962443912),(1056,1153060607593250925),(1057,69825498669118),(1058,9445872507302470000848),(1059,382843355748802580),(1060,139103321890973),(1061,9445872504002324045993),(1062,69824827088918),(1063,84122774044798),(1064,29140413816852),(1065,65289410570967669760229521),(1066,1071986469257216060),(1067,574469467639149514019320307732),(1068,69827377725493),(1069,65288783422205409042309253),(1070,1044961021927170212),(1071,68725651243059),(1072,572010484829143110),(1073,684600476050317336),(1074,69825498677335),(1075,68727664771125),(1076,13540387581146570522690),(1077,274854729019115366590001463342),(1078,8389001245),(1079,8523218975),(1080,54168616924539339162553746534389137414),(1081,1819512527466668073),(1082,9335106447525834768546),(1083,33551491978487742350098473),(1084,117111142907997),(1085,130300517498933),(1086,2150183033198643116711202311913476),(1087,67627213692964),(1088,4685936918815998386255),(1089,101167217672253),(1090,69827377856604),(1091,463918595274121235),(1092,495452590638293065),(1093,562979093835128857),(1094,414377900465627161),(1095,68725987065941),(1096,8389042224),(1097,47830836387848),(1098,391853302507364377),(1099,6641219719838684225561),(1100,69275071225864),(1101,900789200545456153),(1102,360328107062009881),(1103,454914145604223049),(1104,328801260268757017),(1105,22541666271249),(1106,8412616116498780954676),(1107,38387896255756103330676780),(1108,563017029805252677),(1109,172881056573557672137484684199246769995780),(1110,563003285439946777),(1111,563009333827764284),(1112,9194119188),(1113,101167217877140),(1114,8117526740522062389318),(1115,2576098779594782961553203148513298),(1116,11601851323299260587757382152198328815996698304535),(1117,810701265616691252),(1118,8389115933),(1119,567506885201674265),(1120,9999425558),(1121,1548336),(1122,16912310325),(1123,454892702174330888),(1124,9194119190),(1125,118761550749717),(1126,68727664902197),(1127,29138735923205),(1128,563000534983155732),(1129,572010484829044787),(1130,3726571094801937383449),(1131,756658070088245288),(1132,92365487071272),(1133,68723033915428),(1134,69827176357919),(1135,3732359554131425686026994426912836),(1136,109411541114962),(1137,4026867729),(1138,572011585011900486),(1139,90713736257556),(1140,9445746397716005167305),(1141,59380406312996),(1142,119989355976491107170304004),(1143,562997787881611284),(1144,4685936913317500280857),(1145,495452589698629654),(1146,562996688168853533),(1147,8302007721203018006664),(1148,2576128491365168170659189658861612),(1149,314470321470415540720478142508),(1150,463922444504735782),(1151,65289410679057909577621637),(1152,138546787377239),(1153,16912449631),(1154,6936804533563037032601),(1155,9445872479804813099076),(1156,8117526740523471880228),(1157,140754468774076),(1158,463918595878494230),(1159,69824827088921),(1160,972894630655205529),(1161,360328106927792145),(1162,138548599554133),(1163,1031425481885515909),(1164,60480052568102),(1165,56631627399206),(1166,463926292795432998),(1167,69827377684511),(1168,1139534415280119956),(1169,69827377872958),(1170,68722228437009),(1171,1139534415078531225),(1172,572025877991768095),(1173,125355601207437),(1174,1026930674659663941),(1175,1324083581899038729),(1176,98966516506685),(1177,14831853662),(1178,120960574455877),(1179,14315051745353585434628),(1180,262468981064678267941168398340),(1181,56826302738913760392159300),(1182,2150190453584585897409895756611588),(1183,7674638256168252833801),(1184,4685968450061643268132),(1185,15944596389893),(1186,572018182081609791),(1187,25390246441303524520296454),(1188,302085782737004513073710735381),(1189,25994340227052891329839108),(1190,67792777968065419576748815993490915332),(1191,25841275027464),(1192,69825498669085),(1193,69825498669141),(1194,423386199231766547),(1195,76170185763930494244798588),(1196,46731324760083),(1197,4501496501875354673202),(1198,119687567288492761461465154),(1199,8523218991),(1200,307041168527758110209454997532),(1201,207993875794555023565875363844),(1202,887303695062114436),(1203,1010197459030734808591603654722),(1204,454889953395154949),(1205,69826371108895),(1206,990910679572979869),(1207,1139529467276206237),(1208,8560118005452407775367),(1209,3726625152843020312601),(1210,119860593524862),(1211,69825297080351),(1212,14647097636780345909273),(1213,1026889991521583140),(1214,118479379334138030998536222),(1215,117111142457365),(1216,16912310332),(1217,120960776314901),(1218,8389484636),(1219,802210535703367721660226674697),(1220,1139527815861141661),(1221,68725651243067),(1222,69827176046639),(1223,6174711875),(1224,69825296998447),(1225,77379960255384546129690686),(1226,454903699236519941),(1227,9683563516622170769811721174554827796840360108038),(1228,2555846082366163931527589801771038),(1229,37480722203630075017445425),(1230,37480722203628425615786033),(1231,128108407095337),(1232,486444287844851717),(1233,262472305868950137102397882384),(1234,262470492148165809933201719312),(1235,52230829105175),(1236,16783471055943376051969084377547292676),(1237,25390246441303524251942918),(1238,37935902826501),(1239,56631627382820),(1240,7181475876),(1241,32038858743756181790359570),(1242,1819515279198765102),(1243,138546787393631),(1244,6612367618688432753611712451985414),(1245,38084705520614419095715870),(1246,8389361709),(1247,7859209291242790887558),(1248,8389361723),(1249,216198623388565511),(1250,56631425687559),(1251,56631627227183),(1252,46731995848709),(1253,59380540940324),(1254,772470550095933517331647990608296416822087462681416089604),(1255,1819488887564034066),(1256,56631426293839),(1257,11953868506667541897220),(1258,59380540940356),(1259,1513259508011958288),(1260,55531578957860),(1261,168797668150216573936684183442075429158916),(1262,37480722217145821701881905),(1263,37480722140567033904218156),(1264,8523702366),(1265,70730573144651400432124101),(1266,454917444139106381),(1267,8523595835),(1268,56631627014151),(1269,122408425186410819356295234),(1270,265728322678456332),(1271,1182057925584109605554802914009319071153274884),(1272,69827176439887),(1273,563017030409003053),(1274,119688342092277903713206338),(1275,37782953708079925550268453),(1276,207993875794555024665588318212),(1277,8389091359),(1278,1393940871248812579427992966671942448186441732),(1279,15089828501747556057092),(1280,22542538678277),(1281,56631426015279),(1282,270245118056210477),(1283,972894630655205523),(1284,69827377872990),(1285,3154370577),(1286,8389001261),(1287,56631627333679),(1288,563005485335814217),(1289,12027664488512367419431),(1290,11215841098488600633360),(1291,56631426162767),(1292,4027015219),(1293,110621361538171436483854374),(1294,1765480330611507246),(1295,4026900497),(1296,10773389459995748507652),(1297,12684615711),(1298,1747456585514975276),(1299,2535603289865604191844110128496677),(1300,7859218307238809895077),(1301,15453999626671632325746908029262159878),(1302,14966907014),(1303,139104060448988),(1304,139103590686940),(1305,140754468774108),(1306,53332488675359),(1307,8560194582591139020881),(1308,163423802254450952530827460612),(1309,55614388154938324832272447),(1310,55615273738274249043009609),(1311,53332153073695),(1312,557139516457718221803860828308),(1313,37480722203628425615786021),(1314,17614177713508382658974751463701684228),(1315,1031445275444158665),(1316,1031448024491663561),(1317,9445795942809799827632),(1318,68725987041367),(1319,52232909922324),(1320,34087612243977),(1321,572025878730129458),(1322,4161085457),(1323,10847144905045612494854),(1324,29139004497942),(1325,4899495944),(1326,572010484829167645),(1327,1013430876733087897),(1328,9335065933273747423377),(1329,69825498636355),(1330,8389115957),(1331,75321446023236),(1332,5839020054),(1333,55529833930793),(1334,1031443076219478164),(1335,65289410679062857111486612),(1336,1139540462392541341),(1337,8707908163812835532964),(1338,55616823422429918951276689),(1339,67),(1340,2150183035919168982243682177048642),(1341,7969952814319322701874),(1342,959377234703327385),(1343,14314894102872073764880),(1344,1139529467276009625),(1345,8560262141533687939208),(1346,8449599696438547783828),(1347,69827377520690),(1348,68726725247029),(1349,168797668211076184868447184044558125268996),(1350,564565947324812474808181899412),(1351,554661217346772489492149485716),(1352,1564732),(1353,563003285440184388),(1354,8560302678878136598664),(1355,4161183773),(1356,10773348927599706152964),(1357,7969898764533436194951),(1358,1648386740299874343),(1359,22542404427784),(1360,1139534415280120004),(1361,959367887847719065),(1362,51131451678741),(1363,794719),(1364,65289410679062857581273238),(1365,68009493773195773224362134),(1366,14905536733288342437936),(1367,810740302977540228),(1368,10884011393588319059984),(1369,8254881851),(1370,103366241099924),(1371,125906229469332),(1372,9297861653862831333392),(1373,8818588621107931717828),(1374,13429788187545255379012),(1375,10847149439983603220486),(1376,17614238560735380151456110419145769004),(1377,959366236768223379),(1378,563017029805056045),(1379,563000534513369133),(1380,12027736547755672788998),(1381,68727664771117),(1382,409875400349704217),(1383,1008926177124515936),(1384,490936345016475718),(1385,252563344724350999821138575364),(1386,99517144965253),(1387,2576128491667288936085707345477676),(1388,121504558719036),(1389,130298906689572),(1390,572025879535558743),(1391,563003285574426644),(1392,93545788352693047806337957259047083709045954110865413),(1393,3579091739247060246597),(1394,311994441502525245713119985710),(1395,6510329933),(1396,1031445275242733716),(1397,1153060607592603709),(1398,8560118009301034016903),(1399,1135008822265348120),(1400,12876304794493026664514),(1401,20605184100368234344513846969725632540),(1402,262463237744553761983627837444),(1403,2089330845372795292462036887445508),(1404,172881887401904745725890694958196736540676),(1405,17614096561584327188257083268694155310),(1406,17614238570641620622615758229192712238),(1407,423386199231815687),(1408,454896551270432809),(1409,1026913079789002789),(1410,2028429148712117666289670208765958),(1411,549945156223269626390382725490423741194246),(1412,178283314408939000453610389508),(1413,2028404386586195586886435954900998),(1414,32038674249289998237229062),(1415,4058747622506346389541),(1416,262470492037476332790507159556),(1417,2150158271677700505475193753354244),(1418,35893131686655281277346131510018236440),(1419,454892702778335252),(1420,2150173130585465956269840052797468),(1421,572004986935435337),(1422,2028486098790218399601680219283477),(1423,47830836387860),(1424,454896551270432813),(1425,103366241099940),(1426,163423802254450953630540414980),(1427,119687567288493311217205314),(1428,1648378493358686257),(1429,17614096571487847391846150224063021060),(1430,8117526769666905809044),(1431,990909029500002437),(1432,572004986935042073),(1433,1463728156904374316),(1434,2150187984958800258232302042628102),(1435,7969822190145161552008),(1436,382835107062530056),(1437,21103644608692307147599860492658876447),(1438,17614238560735380151424580822902341649),(1439,99516809420948),(1440,10773132750418941878293),(1441,55531914371117),(1442,4685936917166730846270),(1443,2150190453584401461496005454520324),(1444,2535563670948496279326199804018734),(1445,309517049676330112222436499502),(1446,238717171281231877),(1447,1182075624255299484123335678538351554777497620),(1448,262460819671553603842240454660),(1449,328789163828871193),(1451,29140279664661),(1452,69827377856572),(1453,959370087072440473),(1454,1328598175166021636),(1455,255045269358210324930184134660),(1456,21104030009139818081447655068085469228),(1457,382843355748802585),(1458,463922444504735795),(1459,454917443333464069),(1460,454910297112125460),(1461,88255311515560969450618884),(1462,17614096554156082120614521895129235460),(1463,68723436593188),(1464,207994783005536658841307095046),(1465,3726625148993857298457),(1466,255045269985462691976255438873),(1467,563005484866117705),(1468,572013783632502857),(1469,1643872141999194156),(1470,8389492795),(1471,55528357437448),(1472,88859848225870223514075159),(1473,2515281263158786803703400460992540),(1474,454917444138770437),(1475,463926292795170823),(1476,53331481927688),(1477,454917442997755909),(1478,12130544221903226470881691335905116169),(1479,119990389043703778071969810),(1480,122406174390860263559675910),(1481,68010268698602296885641361),(1482,68726725271643),(1483,15089828501747556081668),(1484,68726724976693),(1485,4021845109568224796722),(1486,101166211055676),(1487,653654103621245821291096752132),(1488,1819524075560099884),(1489,11510708184479676283023492290565958187975690231814),(1490,98531217785703672605704233),(1491,1819524075559976989),(1492,175807434773135138068101242884),(1493,232759024658408804971605827588),(1494,649854443010561753129370673470208325091668797967483183108),(1495,454889953395122181),(1496,684594973726924819),(1497,144296673057056456867193687902728659058694),(1498,427889798859579414),(1499,549493036112388155),(1500,1012666085185398941849200246788),(1501,26391030702085),(1502,262472608284899506942170570772),(1503,140213118338194442812235116366621021716484),(1504,120897083408414749952999442),(1505,9445872502353056833712),(1506,14905446627206706446377),(1507,1010197459362744668474042761275),(1508,79327752317018450845533381432954128795916466720571396),(1509,37934829043717),(1510,441403896880578610),(1511,572025878461669447),(1512,572025877991931983),(1513,319778115947659271),(1514,12839492374438441771036),(1515,1182075624587667325345406371240467051877425158),(1516,47831507476487),(1517,6612318099273657094433906786377750),(1518,67133437463521998369287479569699708972),(1519,1000293939048533686067575267369),(1520,1801498680323637266),(1521,9335065932172960727193),(1522,1000343807017002160010809196548),(1523,53332622827591),(1525,144294679154210597108698960016868626284550),(1526,5963751411287831749918539980521476),(1527,170158797759884624772029103481517429342252),(1528,68726724984891),(1529,19949416080169151068422148),(1530,53332488593477),(1531,8523661375),(1532,2474709012079195558533729995751445),(1533,17614299407966004495187798652459606020),(1534,14905541226988002680861),(1535,8389484597),(1536,1010197459362776192571587182654),(1537,29139474292756),(1538,810694664184340501),(1539,252569994812397478124428771332),(1540,876638),(1541,1010197460063806521014512951362),(1542,1135008823070654488),(1543,139100368904345),(1544,1139510221795737628),(1545,144296839210555928168030771995941166981159),(1546,17614339990118488485239649710964752390),(1547,1139510221794951196),(1548,441397847553171506),(1549,2150175606767665305966603552210948),(1550,1139510219982995480),(1551,7181320242),(1552,1013398437112299536),(1553,815220810108338200),(1554,14462706743492684611590),(1555,29140078370836),(1556,1819512527735177257),(1557,1010191111911886874112713859138),(1558,626466576767138258138245070872),(1559,14647174184229780127750),(1560,9445746396615218012313),(1561,172884047579944536523232365190066219761692),(1562,119688268305299409180672066),(1563,8449622206189340754073),(1564,1416241614287347687134003805873288013120970758),(1565,110016824832366882230444052),(1566,727935039929924648096275660806),(1567,1139536613296603300),(1568,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744255,get4 s2744255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc16a8bf110e5 0xd662a489811882 0xd640c58b0704ad 0x110c4c0835b063e) (w 0xa142a4829d0bf6 0x19942c385811026 0x3942bf85cd000a 0xa1653b80b500a6)) (q (w 0x276414e82990a01 0xa140c8868f0d56 0x14c002866507c2 0x15145e2428594ee) (w 0x307c29c8beb1882 0x30f40c5825304aa 0x16041e88b1d05de 0x3942bf85cd0b0e))) (q (q (w 0x29dc05a862a86b3 0xa6414689ee86fb 0xdf41e982570727 0x1cec1a8837706f2) (w 0x2d4072881306b2 0x2fe21a8c05314ee 0x14c41228b0710e6 0x6444d8839304ae)) (q (w 0xf4414283e306a2 0x15fc2e685871026 0x29dc05a805301ca 0x87410f816e850b) (w 0x24f411781cc843f 0x2e4142435194ee 0xf441ff85a102b2 0xdbc55842858fca)))) (q (q (q (w 0x2eec19d8a570472 0xaa45d580290066 0x5541f181570ebe 0x29dc1e883150632) (w 0x3104305887286b3 0x29dc2c385810142 0x8cc14f82dc8143 0x445f080a106f3)) (q (w 0x2d453b8bab1026 0x1f941e883ff00a6 0x10340bb88528143 0x1d6435487530d1a) (w 0x2eec1f1823902ae 0x2e41ac80a1006a 0x2d408680c502b2 0xf441ff80530b42))) (q (q (w 0x6f2050c2850fca 0xc5418c835b0baa 0xf9c1ba873a82af 0x118c36041bd87ca) (w 0x30ac1f142858dfa 0xdf61bb855a86b3 0xf442fd853d1291 0x1f6438a4393888e)) (q (w 0xcb424e43d3800a 0x15141e983e68a8b 0xc540298a7707a2 0xf4c57183e287a7) (w 0x306412c43d387a2 0x29e45f5824704fa 0xf4c1ff427d87a2 0x265a1e9c3d10fca))))) (q (q (q (q (w 0xf441ff805317ce 0x15161e987d90fca 0x167e39d859f1699 0x29dc05a80e51835) (w 0x16861e883ff00a6 0x1f642d0462b8fca 0xf442a283e70fca 0x1cec1b684988a8b)) (q (w 0xf941f180b501ca 0xffc0298a770a8a 0x2841e987e507a2 0x1d8a1e9c0b902b2) (w 0x10e40ac80b91846 0x5661e980a10876 0xf8c1ff80351751 0xf4e53b83d10fca))) (q (q (w 0x56605081590935 0x91c2c586651875 0x96c21b843905f6 0x64453b83e507ce) (w 0xffc3f280530c56 0xf4405081911362 0x2f9c4ce454582b2 0x10ec5d58baf1342)) (q (w 0x2e453b842b086e 0x151405181590142 0x282315c3d107fe 0x2c4a315c62b0936) (w 0xf4c24c82fb0726 0x10e4380898507c6 0x2d41ff80530c56 0x2e453b83d10fca)))) (q (q (q (w 0x151405181590142 0x28e12288728143 0x56614d80ad05a6 0x96a13ec31b04f9) (w 0x40c7859f0146 0x28e13e887d0006 0x29dc515828b0ac5 0xce417f427d8852)) (q (w 0x9f4000804b0727 0x100a13ec37507fa 0x1884306827d0146 0x11e423a8497164e) (w 0x1f2c2818a310f86 0x10a41ba87d90fba 0xf441f283e7149e 0xc6c5f540a394ee))) (q (q (w 0x46c002427d85de 0xbbc13e835b0806 0x12a21e9c0d107a2 0x12041e944a9881a) (w 0x118c51743d3890e 0x167e55387c28a8b 0x1f2c36f85030a8a 0x2e405180e30fba)) (q (w 0x190c5ea40a38142 0x166414d866308ea 0x309c12e89d90a02 0xf441f28689149e) (w 0x118c61845458322 0x25260278bd28c57 0xd6c002811b0806 0x265e1e884870902)))))) (q (q (q (q (q (w 0x24b24f7c04b039d 0x12c42bb817b0c56 0x100c02889ee82f7 0x11bc36589499292) (w 0x1b7c0bd87c308ea 0x39406886bf0fba 0x6444d8854501c6 0x2e453b83d10146)) (q (w 0x56422740a38142 0x18842f98ba10c82 0x1f1c51887d482b3 0x10a41ba81590f7a) (w 0x5661f283e7184e 0xce412a87bf0775 0x18bc13e806b1292 0x18842f8887d000a))) (q (q (w 0x34407283d106b6 0x19065d082d682f7 0x12a43c882351465 0x5cc36042358aee) (w 0xbbc35086f3046a 0x5ee0718a7702f6 0x30845308a330d31 0x230c41142358aee)) (q (w 0x8d411c8913185a 0x10a4050846d0172 0x1a8437983d107c6 0x5ec1f18b8306de) (w 0x38c244846d0df2 0x11dc23f848502b2 0x2e453b80a30142 0x566050890307a2)))) (q (q (q (w 0x162c1ad89d90d0d 0x26c44a480e501a2 0x12140ac81910a8a 0x29dc1e880a308fe) (w 0xfc55740a38142 0x56608d8402807f 0x162a0bdc06b0671 0xbec3518545848e)) (q (w 0xf941f3868904b6 0x204c20146878322 0xbec123838f090e 0xf441f3825b0d0e) (w 0xd42343c19114ee 0x15ec5124351848a 0x91c12e818f184e 0x21cc4e146a384b2))) (q (q (w 0x21f4310882500d6 0x197411685848d97 0x12c02884ff03a2 0x1b2e365838f0806) (w 0x14c412285550d46 0x97412c8981031e 0x1a8e2a4829d184e 0x6dc24788fb09bd)) (q (w 0x162c0c186490232 0xd6c31285f1104a 0x293c22186a28f7f 0xf4453b83e507ce) (w 0x204c61e84028d47 0x13b41bb89970e76 0x94429883e10ab2 0x94c4a4857f0b9a))))) (q (q (q (q (w 0x29dc06880e507a2 0x30d44098bb48ab3 0xf444a48581132e 0x110c53b80d101ca) (w 0x15641f189811047 0xf442a4825304a2 0xddc27f42518d46 0x199414e8ac70ab6)) (q (w 0xf841288a77000a 0xddc36545598d46 0xf444e085fb0ab6 0x17c41e9897c8d97) (w 0x1b2a489c0e510fa 0x15644a4818b04aa 0xf441288c1f07c2 0x28405186a301ca))) (q (q (w 0x100a2acc0b914ee 0xe3c24386cb823a 0x14008835b0b66 0x3440728a7707a2) (w 0xc6c03583368023 0x110c1168bee92fb 0xb3c16b49c385ba 0x19824f7c1f50c06)) (q (w 0x14e4512c4ff0306 0x8b44f7853f17e2 0x12c02881d109be 0xe5424284870806) (w 0x307c53b89c3071e 0x1552557c44307a2 0x42512c539144a 0x208c0c58255155e)))) (q (q (q (w 0x15641f184150886 0x2e43518251183e 0x9461e880a30142 0x272c29c84fb06a1) (w 0x107c2018ad3095a 0x44409889f06aa 0x39406889971046 0x1c044d889490d0e)) (q (w 0x29dc1e882510322 0x28e05180a10172 0x100c486832f17d9 0xbfc2c580bb04a3) (w 0x273c13d82d684ab 0x182412a80030bda 0x17bc1ad85c70ba6 0xdd45278a770c42))) (q (q (w 0xd461e883e507ce 0xb41aac5d114ad 0x47440985b3006e 0x121c20184d90176) (w 0x29dc1a8838f072a 0xd461e883e70a6a 0x5ea2acc5c717c9 0x188417f838f0716)) (q (w 0x44a485590c22 0x293c1ba8351000e 0x29dc1e883e507ce 0x5ee05180a10172) (w 0x1f641a8c4890df1 0x5ee0bd80a10ab3 0x2f60a281190179 0x8cc439814913d9))))))) (q (q (q (q (q (q (w 0x295c0e781d3036e 0x162c01b802d0062 0x174c324848f017a 0x18842f8835b1706) (w 0x15dc3e1403186ea 0x1bf437a8a33017b 0x10a453b8031090e 0x10a451986f48063)) (q (w 0x52611c8ba6828b 0x5142e8c5770de5 0x122437e80a10912 0x293c0bd8c1f0062) (w 0xf441f283e70142 0xc6c0ac848e8063 0x42f8887d0c92 0xbfc30885c6828b))) (q (q (w 0x12c028833903d2 0x41c7838b0806 0x7a4028840282b3 0x21f42e3831b00d6) (w 0x1ae00081590c42 0xf9c52783750062 0x29dc1e88c1f07ca 0xc60bd80a30142)) (q (w 0xf9421d8c1d0dcd 0x11dc23c86fd07a2 0x28c05080b90062 0x100c1908ba48063) (w 0x25244be811b1532 0x185c06780e10552 0x18842f88b830b8e 0x11142ac83e107a2)))) (q (q (q (w 0x121c20a8a770e36 0x2c420bdc6ff0ec6 0x1a1e240848700d6 0x1e6440785771005) (w 0x1a1c17786bf0f86 0x29dc1e8871b019e 0x11b43ee87d9006a 0x171c2e982508d47)) (q (w 0x1ac43e8251816a 0x121c01a86870766 0xe8c291471b8902 0x13841e48c3712ea) (w 0x1e6422b85030aee 0xbbc35f87cb0f86 0x1f64351871b06d6 0xbb43ee8a7707a2))) (q (q (w 0xf440bd83e30ec6 0x204c0aa840282f7 0x55601a8a7707a2 0x5ec37f43a38e76) (w 0x1884128815482f7 0xf4401a82ef00d6 0x1224373425194ee 0x21f2401c17b0d47)) (q (w 0x208e01a8a7704a2 0x9a44cbc1891291 0x9cc05b8bf313db 0x29dc0f986b9183e) (w 0x52411a41f3818a 0x252436080cf0b0e 0x9cc60782690312 0x8d60628a7707a2))))) (q (q (q (q (w 0x8d4557ca330d69 0x2f7c0e94235806a 0x524201807d064a 0x161c409858f0c2e) (w 0x6244a4857b0afe 0x9cc3608269019e 0x121424480c514ee 0x131a558c3d103e6)) (q (w 0x2c1e2818ae389c2 0x118c55886b50d5a 0x944176846d046a 0x12141e8803503e6) (w 0x1224379848908fe 0xaa211ac4890ba2 0x25243608251819e 0x9cc60782690312))) (q (q (w 0x29dc35080c507a2 0x8d42ac83d107c6 0x200c0bd84850912 0x2e40bd84890dfa) (w 0x5ee01880a30142 0x7cc11acbf51045 0x11bc23a847907a2 0x30722acc03507c2)) (q (w 0xf442ac83e30876 0x11e437e88bb08ee 0x28405c803102f6 0xa419d40318146) (w 0x142e28581ac82f7 0x7da2acc0cf0d81 0x13ac15941f789d6 0xabe27582ae8567)))) (q (q (q (w 0x21d2286c4eb0a19 0x13ac00c45d189d6 0x7e275801e8033 0x278a011c4eb0045) (w 0x13ac155480389d6 0x84e27582128557 0xd6a0bdc36f02f5 0xd453b858b17ea)) (q (w 0x70c2a4803089d7 0x22ee4c287d490eb 0x17724f1c205033d 0x1714257853904f6) (w 0x2e542fd89e30b7e 0x12944c28823083e 0x1c01a83e10062 0x28405181591292))) (q (q (w 0x301a2eec3d10386 0x2dc2018539065e 0x12941e88155016a 0x55601a81c30146) (w 0x2dc30484af0a71 0x107c0aa89fd05fe 0x28c05083d11046 0x70c01884a514ee)) (q (w 0x204a0aac5dd006a 0x1d7a257ca77016a 0x12bc5da41f383e6 0x7cc05085dd02aa) (w 0x70c25280a3006a 0x12c0f4415587a2 0x2e942eec40300a2 0x100a4fec9491532)))))) (q (q (q (q (q (w 0x186c4fe84af064a 0x123c324864d0b82 0xd3c1778377110a 0x12941e881550696) (w 0x70c01880a30142 0x17720aac03507c2 0x16a42f785c5071e 0x407381f30b4a)) (q (w 0x26622eeca77000e 0xe3c59a8a7914a6 0x12bc51c8403016e 0xe3c365461b94ee) (w 0x17342e985f10b12 0xc014803314ae 0x186e2ee8a770c36 0x16b448680b501cd))) (q (q (w 0xd453b835b10fa 0x6e42e28a988c9b 0x39c51c85a91292 0x129453b80a307a2) (w 0x12bc20141b98386 0x5661a5838f02b2 0x8d22d4c10d1219 0x11d423c80a3094a)) (q (w 0x21d445d80a108de 0xf4454981c30872 0x1c6c03583a2846b 0xf8c2fd855b06ee) (w 0x38422382a303e6 0x28c05083d1019e 0xe8e0e184a514ee 0x175c0cf81b70399)))) (q (q (q (w 0x1704439855b0542 0x2664324864f06ee 0x28c0508155091e 0xd44e0823514ee) (w 0x17161e881c307c6 0x192653b811b1649 0x193e06281470d7d 0x1d643548c370eb5)) (q (w 0x100c189864f0f12 0xddc2ad828b0c92 0x29dc05180a10e36 0xbb41d18235094a) (w 0xf440e183e3006a 0x278c11681cc8c93 0x253426a85c90bc2 0x2b2c201890d0a72))) (q (q (w 0x107c5ca80b5016e 0x5542e281b9069e 0x29dc05180a10c92 0xd44e083a3046a) (w 0x5561e881c307c6 0xd40aa848702b1 0x28425283d107c6 0xb720aac1c30146)) (q (w 0x17164e181598466 0x14e40e684d50301 0xa842a78873033e 0x18842e185c50522) (w 0x2dc201838f186a 0x28c1e88a39164a 0x28420a84a514ee 0x16ba0c0c4430386))))) (q (q (q (q (w 0x100c324c11d0cae 0x8cc2ff838f090e 0x6040018bbb045a 0x55420a84430bba) (w 0x29dc05180a107a2 0xe8c11a81c3094a 0x1d7c2fb898082ab 0x28c25281550d72)) (q (w 0x55606281c310ea 0x6062ed81830a71 0x7320c1c2910a9e 0x2e8411c82a1144e) (w 0x248c03e82c70586 0x14e426a84d103d2 0x2c9405b8403121a 0x121431085dd0372))) (q (q (w 0x14ec3eb84890c36 0x28c23f82350746 0x302c2cb85c907a2 0x2842528a7702aa) (w 0x8cc2ff41b98386 0xf8c0dc8bbb045a 0x29dc05183d11046 0x11fc2448235094a)) (q (w 0x14ec3eb80a1090a 0x6e61d181c302aa 0x260449182d11775 0xf440dc84ef03e6) (w 0x70c43a80a3094a 0x87416d415582aa 0x17240cf81b9839a 0xa840c181e5045a)))) (q (q (q (w 0xce20c1c54f0a72 0x180c17f82cf14a2 0x6dc2f081f50c26 0x204c05d818309be) (w 0xe3c1c583950806 0xa4453b806b1332 0x2f2420141838542 0x174c08c860d04aa)) (q (w 0x1a1c312835b0b8e 0x1ac0c184870766 0x8b44f7418394ee 0x14fc0f9c2dd033f) (w 0x72416e4235944a 0x184417f83390747 0x14b42aa84ff0cc6 0x56411a84d909be))) (q (q (w 0xe5420188130176 0x1ac4cc838f0716 0x121c2e2415994ee 0x29dc051818302b2) (w 0x28452783e7094a 0xf9422188ef15be 0x5660e183d102aa 0x8cc2ff84870c91)) (q (w 0x2b840e98403045a 0x2b7c0018037005a 0x110c1f3806b11de 0x28c0aa8a4f07ca) (w 0x70c2528a770142 0xa843df418387a2 0x29e420185c50522 0x175430682550a72)))))))) (q (q (q (q (q (q (q (w 0x302c312887d0b92 0x60c0ac84850a76 0xf9c53b80a300d6 0x110c56f80a1149e) (w 0x70c1e8815507ca 0x260431f86da80d7 0x129403586b90ebe 0x55447788750146)) (q (w 0xc60e180310386 0x1ae0e8804b0805 0x556442824b12b5 0x20940accc130e41) (w 0x2c94201838f166a 0x14fc25c84fb1292 0x2842fd85570ab6 0x70c2528a770146))) (q (q (w 0xf8c17d889f0e02 0x28e20c1c03107a2 0x12cc4a48539016e 0x29dc20f8b950972) (w 0x88410e8922846b 0x92e29d898d039a 0xcc5c284ad14ad 0x95607380010052)) (q (w 0x14e412481590bbd 0x12b425e854b09f6 0x13562a5895a82b3 0x7441118a5500f9) (w 0x178400381b71232 0x21cc15080e7175a 0xbec0c185930b4e 0xd6c310889f1382)))) (q (q (q (w 0x10e45498adf164e 0x2841e8847508de 0x1c042528a770146 0x7422a5c1c30062) (w 0x21cc2cbca0b00fa 0x188441289990b26 0xe3c59a8c130c4a 0x29dc00380b50806)) (q (w 0xe3c0da806a8b8b 0x16ac2f7858510e6 0x29dc0738a390b4a 0x14ec4ad888480d7) (w 0x8d403580b70b8a 0x27040c182fb0542 0xf443fa889f07c6 0x1c0405180a1094a))) (q (q (w 0x60e2a581c30062 0x21cc4128c130b2d 0x2cd431285930c42 0x63425c8b7d14ee) (w 0x4642018b3502b2 0x105453b86211332 0x6e42ef41b5800e 0x2a40e941b990e6)) (q (w 0x176c03e8c2e8153 0x26c054822d0472 0xa840dc85950b36 0x12f429685550522) (w 0x7ca03ec2f305f6 0x12dc29c853f0a9e 0x13543fd807d031a 0xe5424384030176))))) (q (q (q (q (w 0x6d41c7838b072e 0x28425283d1000e 0x60c2a581c30e02 0x1f601882f305f6) (w 0x12e45d28b7d10e5 0x46c5c389490806 0x18844cc86190b02 0x2fc40cf409b8c4a)) (q (w 0x153c5c785da8153 0x12e411680a90522 0x25245bf81d1096e 0x100c40980510096) (w 0x1f404d838f090e 0x28c1e882fb05e6 0xc438084a514ee 0x2840c184150a96))) (q (q (w 0x27dc25d407d8386 0x55a04dc4ad02b2 0x2a60e682d5043a 0x295c2a8807702da) (w 0x18942e786210982 0xe3c59a835b0b46 0x21cc318416d882a 0x27dc4578291104a)) (q (w 0x266404d816d031a 0x2dc201838f0c42 0x5b620a8007016a 0x67e2d385cf04a9) (w 0x47401483550b65 0x6d653b89491472 0x27dc0dcc9b305ad 0x1ac0f68291115e)))) (q (q (q (w 0x1fec0da8033031a 0xe3c1ca84870806 0xf9c0b6819f186a 0x29dc05183d100fa) (w 0x152c0188701094a 0x70c0508183082a 0x18840ac8b3480d7 0x2d2c2aa407d800e)) (q (w 0x1f420180bb09aa 0x2eca03ec53b0496 0x15c412480bb11f6 0x63425b8ba10a72) (w 0x14ec1e882f300fa 0xc438084850c42 0x70c53b80a1082a 0x2f74054407d800e))) (q (q (w 0x92c27d855115ae 0x2cd431086710982 0x30a2054c415090a 0x27dc5d088af0522) (w 0x100c04d80a9031a 0x1f41f380b5016e 0x121431083d1000e 0x60c20a80310e02)) (q (w 0x70c0508a7700d6 0x155414885d880fb 0x252425b84b90a72 0x67c1f382fb0b02) (w 0x121429d862500fa 0xf440c1841500d6 0x129453b80a30142 0x1ae0e180310e02)))))) (q (q (q (q (q (w 0xb6c0e6821d0bb5 0x13ec4a4822f0b02 0x156c06780e10972 0xa5c477889f07c6) (w 0xf4403584470546 0x70c01884a514ee 0xa2c48286da80d7 0x26041398189088e)) (q (w 0x1ae43af89b1130a 0x70c05184a500d6 0xf9a035c5490062 0x2ab429c407d84a2) (w 0x2dc5d18b35095a 0x188425784eb0806 0xa3c559409b94ee 0x273c30540a98a8e))) (q (q (w 0x12dc05485390bb2 0x26c003894901ce 0xbe459386210b4e 0xf9444f83e305f6) (w 0x129453b80a307a2 0x11d423c806b0062 0x70c050846f08ee 0x1b9c60b86a08137)) (q (w 0x129437e809b0876 0x28423c806b0146 0x1ac3ee409b8386 0x9a44cb85808153) (w 0x1afc60e8273019e 0x1bfc24384810c4a 0x31405084a514ee 0xf8c17c82fb07ca)))) (q (q (q (w 0x2a401883d10386 0x5660e180a30ec6 0x5640b6c4890d41 0x60e0e184a50142) (w 0x6244a485590b01 0xbec607827304d2 0xbe424286250912 0x240c53b847f07c6)) (q (w 0xf441f280c502b2 0x70c050806b0062 0x56424486e70306 0x5660e180a30142) (w 0x1f4a0c1c31311ed 0x67e1c783950ff6 0x29dc60b84451331 0x27b412841b5882a))) (q (q (w 0x74653b83d1018a 0x4340c1c1830805 0x7b60e18a8d0e5a 0x2142c081190305) (w 0x3bc07f866f0092 0x1894407879903da 0xf9c17682fb05e6 0x6d4608844503a2)) (q (w 0x2a43e18273033e 0xc42588a7707a2 0x26c0ac86bf082a 0x1d8c0e184a50142) (w 0x2402054c1c30146 0x60e0e180a100d6 0x28424484a50d41 0x2cfa0cfc0a90386))))) (q (q (q (q (w 0xbe40c483e7018a 0x1a420dacb8313b2 0xf9c1798a6117c6 0x524610827303a2) (w 0x1bcc0da84450c42 0x11b453b83d1033e 0x10a404d806b0062 0x12142448159082a)) (q (w 0x60c05481c30142 0x28c05484890dce 0x1f64018c1c30142 0x70c050803106a2) (w 0xc405c86a68063 0xbe45dc835a80d7 0xf941f1898f0196 0x1fea04dc3d107d2))) (q (q (w 0xbe44cc838f072a 0x2861e883e3131e 0x28e3b1888d0d7d 0x2a61c7838b0669) (w 0x52604a84e71529 0x2543bb88e1027d 0x6141344159881a 0xd2c1a7848e8307)) (q (w 0x6d660286a0833f 0x1aa43ae80cb1771 0x9c403541d187a2 0x7ce4e28abe83db) (w 0x100a117c4b90339 0x4bc11ac58b009e 0x92e1e880cb172e 0x7b212ac53104ad)))) (q (q (q (w 0x219c35441ed84e6 0xdb41ad42978d7a 0x45411a889286ab 0xd0a11ac3d10196) (w 0x23c348439789ce 0xc46206831087d3 0x95c58581f905a9 0x12de0fc82dc894b)) (q (w 0x135614682990bbd 0x13ae4cc823506b5 0xce417f80a10ded 0x100c5cb81270c26) (w 0x13ac1c7838b090e 0xf8c01a898f154e 0x1f2a050c7f507a2 0x2adc35f80a105f2))) (q (q (w 0xf8c3fa80c500d6 0xc43a640a187a2 0x1f0c0ac87988a8f 0x31455383d1113e) (w 0x2842a381ed0fea 0x3142a38ab70f96 0x220c2ab40a18fea 0x3140f680a1083e)) (q (w 0x3743ac40a18fea 0xa745cd454b8d66 0xa5c35485311512 0x13ac24381b48ab3) (w 0x263c55382f90ab2 0x2843fa83e3006a 0x136435b455987a2 0x14b4489838f072a))))))) (q (q (q (q (q (q (w 0x1fd455382970d52 0x2841e883e3131e 0xce439d45938ab2 0xe2c2018127022e) (w 0x164c06584eb071e 0xf8c01a898f154e 0x13ae2ac87f507a2 0x176c2c78a0b00fd)) (q (w 0x67c2c0857b1126 0x7443ae86530642 0x67a0e8c6a90196 0x100c08a8b970ca6) (w 0x156c35482a103a2 0x13ac17783771512 0x27044c78aa70062 0x1fd41e883e3006a))) (q (q (w 0x12040da419f8142 0x67e05087f5033e 0x12e40e8c2550aad 0x1cdc275ca89053a) (w 0x1d640ac88a48ab3 0x9d427584b107a2 0x13643a341598ab2 0x14b4489838f072a)) (q (w 0xa741bb85570bf6 0x5644c787371512 0xf441f180a1033e 0xc455387f5018a) (w 0x33c326875c89d7 0xf4431281450b02 0x5cc4984145806a 0xddc3a9855b013a)))) (q (q (q (w 0x121c240814505de 0x4944c787590dce 0xf441f180a102b2 0xc455387f5018a) (w 0x5160cf84eb04ea 0x171c02586110725 0xe3c1c5819d0806 0x14c44898ac704ae)) (q (w 0xddc2ab85fb0022 0x5640a28a89053a 0xd4050819f024a 0x1fd406283e3131e) (w 0x286553803107a2 0x1dda0a2c0c50fe9 0x1f720acc40d012a 0x8542e840a18142))) (q (q (w 0x35c41c86de833f 0x7b435f83e5018a 0x100a050c0a107a2 0x10340a443938636) (w 0x24b44078a8c8293 0x2adc3e583e3113e 0x514240c1ed07a2 0x2a9c2a38ad5109e)) (q (w 0x37435a40a18142 0xbe437a41458eb6 0x151e41e86c089d7 0x156636081710d09) (w 0x1bfa2c7c4e71495 0x5cc04e879907a6 0x38c36f8aa70f86 0x9d41f283e3018a))))) (q (q (q (q (w 0x1d343c380a30ec6 0x28601883d10142 0x272051c0db0495 0x1d2c3e0879704ee) (w 0x69427281dc8497 0x164e14882d687a7 0x8d658f80db0469 0x165604a840d027d)) (q (w 0x4ba2cbc0a31779 0x8d44cc459b80c6 0x8d6050841506b6 0x19ea2d1c1231051) (w 0x6d2076c0ed01f2 0x2f2c54540f9849a 0x171608a8a588b57 0x91c12c828d1399))) (q (q (w 0xf9c17d84ad0b02 0x7e416288248bbb 0x97416e82d7048a 0x111414d80e3015a) (w 0x194c00283e68bef 0x10544cc848f06ea 0x8142df819c891f 0xdc2aa857b0972)) (q (w 0x2d8c12c825d0a62 0xc406e81170222 0xcd4027848e8bff 0x2e4a247c0a90676) (w 0x46c1c94603881a 0x96417a85448727 0xf441c9801107ce 0x4653b848706b6)))) (q (q (q (w 0x1bfa305c1a51645 0x12b455f461b890e 0xe4c3e983190c63 0x27455b87990f96) (w 0x173c35f817301f6 0x186c4dd8c35046a 0x10541e8876303da 0x110c3c380310e9a)) (q (w 0x111c36f84390f86 0x213c0a0463f8142 0x203c3cc885b012a 0x193648687d28c93) (w 0x1e1c17a85810232 0x2ed2327c3d10726 0x1e1c1e882350bfe 0xa7405084430872))) (q (q (w 0x12c51545ff8c7e 0xe2c05484030672 0x19240088999071e 0x17fc35f817304ea) (w 0x10541e8863f053a 0x110c3c380310e9a 0x111c36f84390f86 0x165c38a40118142)) (q (w 0xdd41f340a988ea 0x20e430d80c51706 0x28420a83d102a2 0x7b400887dd0f0e) (w 0x6ec0cf860a8873 0x17345c084df0f96 0x444016857f0fa6 0x4c41c78395022e)))))) (q (q (q (q (q (w 0x35c11a83e70256 0xf4421c86df088a 0x1f7439a80310e9a 0x1e1c35f80a90022) (w 0x442d5419f8142 0xf9c05087870152 0x1f4a21cc3d101ba 0x10e4056853509b2)) (q (w 0xdd411a838f072a 0x67c3b180dd07ce 0x2841e886bf0152 0xe4c3cc40a98f0e) (w 0xf4406282510b2a 0x8a4052419f8f0e 0x17e1a0805f077a 0x2afc25683d30f95))) (q (q (w 0x7042d1805f0626 0x1654077866f0092 0x193c4078799012a 0x1f0c1e883e705da) (w 0x1d3413a884f0fa6 0x67c02fc6ff0062 0x1d3413a8ad5109e 0x121c31281770062)) (q (w 0x1bfc1d985d3082a 0x30442228aa70f86 0x28405480110fba 0x193c3cc40a58f0e) (w 0xf4402f860307ce 0x26640cf85cf0f86 0x1054214846d0c4a 0x111455387c30f0e)))) (q (q (q (w 0x2b5442780a11822 0x2a413a80110fba 0x186c05280310e9a 0x1b7c24385f6814b) (w 0x1e1c20a81730dfe 0x2943b18aa70f86 0x19220cfc0a10152 0x2a9c13a86df0c9a)) (q (w 0x1d34054810d033e 0x1bfc2fb83d10062 0x2943b18787082a 0x123c32442358142) (w 0x11141b783750dbe 0x9d43c384151376 0xdbc1ba88de8727 0x1e1c36f8b830c92))) (q (q (w 0x8d41c985f704ea 0x2a9c3c3841507a2 0x4405480a50ec6 0x67c05080310e9a) (w 0x123c518892c846b 0x10a436f86490656 0x2a9c3e182750f0e 0x8d4243838b033e)) (q (w 0x1f7405480a50ec6 0x284018874d0022 0x27143e9401187a2 0x1dcc0568a2b0a6a) (w 0x121c20180110536 0x2943b18235071e 0x2841e880a9024a 0x2f2c1f340118f0e))))) (q (q (q (q (w 0x2861e880a3172e 0x18c2051c0e5095d 0x143c3fd40a58b9a 0x1d6455b87b88153) (w 0x8d64e382d8833f 0xe4e37e81150d79 0x22c34c86c30cfd 0x14a21dec083011e)) (q (w 0x1f21e9c3c909ce 0x10cc1e8831504fa 0x3b6076872480fb 0x9f42aa84b90379) (w 0xf9c2988247006e 0x17ec1e8825904ba 0x110e14c8b208873 0x123e585828d0bbd))) (q (q (w 0xc5413e8c3507c5 0x8dc620459787a2 0x214a2d5c2dd05ae 0x1cf43458173081a) (w 0x5dc34145f78d8e 0x9d453a45ff82e6 0x17dc2ff83110d22 0x43409284af0b56)) (q (w 0x3942c08597018a 0xa742fd843901a2 0x29dc01883d111ea 0x13542d5431180a6) (w 0x2aac3cb44399416 0x1e622cbc12515de 0x1c522d5c80f1552 0x1f4a050c49b0142)))) (q (q (q (w 0x45437f45fb8632 0x4435f87e50c07 0x4424d84808c37 0x1d3456a884f018a) (w 0x12fa240c61b0062 0x1f4c256848107c2 0x2adc13487cb0312 0x1d3430d8277018a)) (q (w 0x18fe3fa84818062 0x1f72324c10d0fc9 0x10ee447843b1822 0x188431285d300bd) (w 0x1e1c1e883ff063e 0x3fc0bb87d30902 0x111421987990b2a 0x19242d581730dbe))) (q (q (w 0x1f0c018874d04ee 0x18fc008861b0876 0x441e887d30fbe 0x16542fd879880bf) (w 0x3142d082750f86 0x43430d80310e9a 0x17c3b183ff0fca 0x28fa21dc01107a2)) (q (w 0x11165eb84e5146e 0xc7c31285dd0f96 0xbb402983130f0e 0x10ac3cc83e706ea) (w 0x49444783d107ca 0x186c3e980950876 0x1f941e883ff0f32 0x1d34008805f0ec6))))))))) (q (q (q (q (q (q (q (q (w 0x5643e1405f8062 0x186c018874d00be 0x441e883ff0626 0x441ff85fb0f32) (w 0xe241ad401187a2 0x12744a98ae7172e 0x17e171847701b6 0x302a21dc18915b5)) (q (w 0x1840eb4481972e 0x9442c583588b43 0x2a6a1acc0e1019e 0xbd459545ab881a) (w 0x4424486e48bbb 0x1dac372461b8062 0x20cc133828b0c7f 0x2cd414f88fa8c93))) (q (q (w 0x15d413e82d70722 0xdd437282c90232 0x1fd41f386c70866 0x14c32480c501f6) (w 0x186c4f387e507fe 0xc41e8873900d6 0xbec4ff461b8022 0x36c2c5464d87c2)) (q (w 0x19345a7464f8196 0x302c23f87f50c9b 0x1f5c1e8840305c6 0x552329c0110a76) (w 0x36c1f0887d1382 0x121423f86530196 0xf4420182e31816 0x32e008853b0fae)))) (q (q (q (w 0x12cc29c80b70bd9 0xf8443e89c1110a 0x556310853b006a 0x12fc25d80331441) (w 0x12ce35a86b7095a 0x1bda2f6c64f16d1 0xf9c32786538642 0x100c1718c0b0196)) (q (w 0x32e008848907a2 0x1bd4065831b0bd9 0x186c60586a1156e 0x4420182e30912) (w 0x15dc48340cb87a2 0x20e436c45ed856a 0x20e436b46578fa2 0x20e4360467f8f92))) (q (q (w 0x122435086fd01ae 0xd6a341c1ed0022 0xf9c3fa83750c9a 0x100c171848508fe) (w 0x1a8434183d10022 0x32e00884890196 0xd6c326cbcb13fd 0x1724259468386ea)) (q (w 0x29dc60581550967 0x121423f803107a2 0x1a1e008853b0fae 0x1a1c06d86e90901) (w 0x32c55b80110912 0xbcc25946878c36 0xc453b86b51816 0x296c24044b38022))))) (q (q (q (q (w 0x1a1c259812701b6 0x186c0658ab70022 0x1adc4f486308967 0x2adc37a46878d6a) (w 0x1a1c24082fb0d17 0xf9c1708c0b0baa 0x122401883d10966 0x32c55b83fd0022)) (q (w 0x9ec2f544818c36 0x15b42b3853905ae 0x2e043fd84ad0b9a 0xf4406b867f0cae) (w 0x4440f683fd0062 0xf9c170868284f7 0x1204350827b0fea 0x186c1e880cb156e))) (q (q (w 0x44242847f0912 0x1ad40d28c3e8197 0x162c356835b05f2 0x9ee17680350bba) (w 0xd6c326816d0021 0x121423f87f506ea 0xf4406283e705c2 0x13fa065c0cb0022)) (q (w 0x554565888505e6 0x188433183d107c2 0x1e420aac53b0fae 0x26e20b6c19f013a) (w 0xc920cfc007016e 0x39c0008033135e 0x49455b816d033e 0x243437b416d84ee)))) (q (q (q (w 0x14ec201816d033f 0x29dc24285f10c2e 0x11dc244854708fe 0x47400080e682db) (w 0xf8c223816d016a 0x122430d83d102aa 0x14ec3eb848508fe 0x29dc60585b70b5a)) (q (w 0x39e00880cb024a 0x1e4a0aac2f30d15 0x151c13b87bb013a 0x120604e86ec82db) (w 0x151c13b81550de6 0xf4407383e711de 0x186c008848908ee 0x305c48a40e78196))) (q (q (w 0x9dc19d80610272 0x12cc60b824a8967 0xc42a38b8306de 0x12c19b44b394ee) (w 0x1bb22b3c31b0806 0x100c08686f30b2a 0x159c2f5c2770ca6 0xf441f084b304a2)) (q (w 0x121423f848908ee 0x32c53b861b0022 0x305c481425181ce 0x39c06580110912) (w 0x186c244815481cf 0xf44008825107c6 0x162c275835a8c9b 0x29dc1e88ab70bd6)))))) (q (q (q (q (q (w 0xd407380cf0c9a 0x11dc1e8825107c6 0x44242847f0912 0x1baa067c61b0196) (w 0x1bb42ca81210246 0x39e13b86390de6 0xf4406783e702aa 0x32c008848908ee)) (q (w 0x23bc36040cf8c36 0x174411281d682ab 0x182c04185a30382 0x1b8c37a86eb034a) (w 0x3fc07782770dfa 0x3141f382f304a3 0x52437644eb87a2 0x55427585eb8de6))) (q (q (w 0x31407d83e705da 0x122423b83d1019e 0x32e065861b0022 0x33e3c885950f71) (w 0x151c36788191551 0x16c461a859c8c73 0x14ec3f1811d058e 0x14c17189e7123e)) (q (w 0x443f283d107fe 0x194e11185148c9b 0x19641a787671802 0x16cc2db83e30966) (w 0x204c08e82f501c2 0xc6402982e30c36 0x1f9405a864d07fe 0x49400883d11636)))) (q (q (q (w 0xdbc19d44b38196 0x2c940bd8c328cb3 0x15042ee835907c6 0xb8c25988dd0592) (w 0x2d432683ff00a6 0x441e88b1b0fca 0xef20bdc0cb024a 0x4741db88dd1042)) (q (w 0x16dc09f8033093a 0x1c542078b2507c2 0x5ec24a8a5d0936 0xb8c08683dd016a) (w 0x32c3f283ff00a6 0xcac30d8277024a 0x5ee00883d11636 0xb2408c807d1865))) (q (q (w 0xb8c345807d923e 0xbcc196849d00a6 0x5ec3fa83e706ea 0x32c3f283d107fe) (w 0x13aa0bdc61b0022 0x1f406280fb02aa 0x1f941ff805305c6 0x1fd41e883e706ea)) (q (w 0x94203ec011018a 0xcb403e888f147e 0x5ec06283e705e6 0x186c1e880cb07fe) (w 0x92c18f864c80fb 0x151c54785ed02da 0x204c01a80e10c72 0xb8c086803107ba))))) (q (q (q (q (w 0x4941e883ff00a6 0x3863f280b504ee 0x33e13b8ab7019d 0xd6c2c580351715) (w 0x15d41c880cf13ca 0x2374164852d0a82 0xb8c086861b01c2 0x1f41e883ff00a6)) (q (w 0x4406587e5016a 0xa2c136867e81c3 0x12fc053815585b2 0x5341dc852d02de) (w 0x16f431788dd0592 0x16c438a85f1023a 0xcc24e895d0712 0x10dc2158b2507c2))) (q (q (w 0x38452e849b111e 0x14c17189e7016a 0x32c3f283d107fe 0x186c13b81250022) (w 0x162c60040e180fa 0xbec07382c90232 0x14c171810d019e 0x33e1ba83d107fe)) (q (w 0x23ec57e8b4305b1 0x39e25685750a26 0xb1c2b481bb1231 0x2ec256853901ce) (w 0x10ac1ba811d17ae 0x144c57e815482db 0x5b4164857501ce 0xe242d885cf166a)))) (q (q (q (w 0x223c215849d12ba 0xf9c1ba80cf14ba 0x279c01880e10fea 0xf441ff805305c6) (w 0x49400880cb0fca 0x33e03e861b04ee 0x10342cb8a310f21 0x19ec2728aec81c3)) (q (w 0x5020aac78f0f72 0x1a42070c27701c2 0xc4c070817702b2 0x8ac11b8155077a) (w 0xbec47d829f05b2 0x30041c8858b166a 0x4642a085751866 0x17ac48f88dd0592))) (q (q (w 0x14c171810d13ce 0x443f283d107fe 0xdd4176842904ee 0x158c28e839681c3) (w 0x20ac11485d10426 0x1b7401280950b46 0x297444786cf0d8a 0xf9c21482ed01c2)) (q (w 0x3ec07780ff0fea 0x9dc03e80cf018a 0xc4c3f2810d0c36 0x441e880cb07fe) (w 0xd6c06d8b9680fb 0x14ec3eb864d0862 0x2d41f183ff05c6 0x443f283d107ce))))))) (q (q (q (q (q (q (w 0xf9c0628656819f 0xaa406783d103da 0x14c1f383e3016a 0xffc17187e50632) (w 0x38600883d11636 0x2e5c5f981e5073d 0x44417a82f304fa 0x279c18c86b701c2)) (q (w 0xf441ff805305c6 0x1f400880cb0fca 0x28241c880ce81c3 0x33e00883d107fe) (w 0x12b443889dd0975 0x19fc30f831f177e 0x35c327865717e6 0xc455b86a101b6))) (q (q (w 0xffc02982e313ce 0xf9c05a80c507c6 0x279206dc7e507a2 0x1ad461980ef895a) (w 0x243c16481530d6e 0x186c0f68ab701b6 0x1f41ff805305c6 0x2d406283e301c2)) (q (w 0x443f283d107ce 0x20e206dc0cb019e 0x17c34f86bd03da 0x31406780db14ba) (w 0x32c1ff87e507ce 0x17e03e801107a2 0x36e05a83e10b39 0x134429c80bb116d)))) (q (q (q (w 0x36c3fa8431166a 0x28243eb82c70722 0xb8c4f3853b0fc6 0x1f941e883ff00a6) (w 0xe7c04d40db8022 0x195c33f831f095a 0x12bc06b83d1156e 0x9ea04dc0c500a6)) (q (w 0x1af435b8541063e 0xb8c008890f11ba 0xf840f6809a81ff 0xffc02980ff006a) (w 0x443f280b507a2 0x186c05a803517e6 0xffc02982e313ce 0x1f400887e507a2))) (q (q (w 0x32c070805f01b6 0xb409886a08137 0xa7c5cf813081ff 0x19142c88871089e) (w 0x2fcc45588130c3e 0xb8c4f3858b0afe 0x54e1e883ff00a6 0xdd40a9807d01fd)) (q (w 0x38406d809b0fea 0xc400880cb0fca 0x15dc55740ff80be 0x1af4600858b05f6) (w 0x3fc48782c90d66 0xf441ff805305c6 0x38406d807d0fca 0x1fd41ba84290196))))) (q (q (q (q (w 0x36e02f80110136 0x1f9406d81111761 0x204a06dc0cb00fa 0x3fe1e881bd1352) (w 0x54e0168131105d 0x10441e88b1507fd 0x3fa0aac3dd092a 0x554487811102a6)) (q (w 0x1fd406d84950822 0x38402f82ed0136 0x14c17183dd00fa 0x32c3f283d107fe) (w 0x1a8c008405f8022 0x17c3c2407d80be 0x26e03e83d107fe 0x1d6c104828b03e1))) (q (q (w 0x39c27e88fb014e 0x1a34164857502de 0xbc331814d023a 0x16f42db81710066) (w 0x12743648b250c42 0x297421b842b0e2a 0x4e43ae87591102 0x26c3a980950b2a)) (q (w 0x1cdc3a781251066 0x14c08689e70062 0xf9c05a80c507fe 0x441f184290fca) (w 0x1f4067876107a2 0x243c373402f80be 0xbc053c6a90137 0x1d62017c01100be)))) (q (q (q (w 0x3141f085950936 0x1f9408680310e6e 0x162c08c816c8197 0x49402989e705f6) (w 0x1d6438a85b70baa 0x1d7418f832b02b2 0x1fd43a787e50626 0xffc3c488330196)) (q (w 0xbc018873707a2 0x33e008805f00fa 0x1d6406784450eb5 0xc7c06587f502b2) (w 0x49441980950eba 0xbb43f280530626 0xf441ff87890656 0xbc02f80310e6e))) (q (q (w 0x2f9c050402f80fa 0x29a03ec3d107fe 0xbe02f8011005e 0x159c1f380a3033d) (w 0x44244802f07a2 0x6d41f3405f824a 0x1224017824d07a2 0x17e02f80a18022)) (q (w 0x151c053c2750901 0xf441f380c501c6 0x17c2448477005e 0x151c09c405f8022) (w 0x1bca065c0c501c6 0x44244847700be 0x15c459482d480bf 0x17e02f80a0819f)))))) (q (q (q (q (q (w 0x286126854b07cd 0x1224018805f0dc9 0x8140ce405f8022 0x36e14e825d0aaa) (w 0x6740a7820302b5 0x2b412e8247048a 0x122401780310536 0x17242f985bb07c2)) (q (w 0x121423f837506b6 0xbcc17a82e10022 0x36a073cb8301c3 0xbc01882f505e6) (w 0x1baa06dc0110a76 0x2aac2d588ff017e 0x36c3768811014e 0x11dc22385470d82))) (q (q (w 0x17241f082750912 0x121423f837506b6 0x39a053c2e10022 0xb8423f8375090a) (w 0x2fe00880a708ee 0x2b5c06dc98d05a9 0x21f4073c5fd1742 0x9742988245006e)) (q (w 0x2e0c05f829b015a 0xf841ba8621014e 0x121423f8477005e 0x29e02f82e10022) (w 0x2fe01788590021 0x129a07fc10d033d 0x18419c83ab0aee 0x38c065827d050a)))) (q (q (q (w 0xb8401787f501a2 0x27437680ff0dfa 0x1fd406280e30a8e 0xbc1e880a7017e) (w 0x11fc244847708da 0x1bcc13a805f0022 0x276008848908ee 0x97425c820509fd)) (q (w 0xbc1f0829d0aaa 0x14ec3eb86210cc6 0xb84008847f090a 0xdc11740a780be) (w 0xa742aa825d040a 0x29c4468296817f 0x14ec2a4809d049a 0x29e1e8802f0022))) (q (q (w 0x91401b80e705fd 0xa6c056825d0a62 0x18841f0802f01c2 0x12141ba85ef0c12) (w 0x2e0c170801108fe 0x121423f847706ea 0x29c02f82e10022 0x17c07c87f480bf)) (q (w 0xbc0088489013a 0x4401884890dca 0x3942c08c3480bf 0x2761f383e301a2) (w 0xf8461a85c3017d 0x28241c8809d0a76 0xf4453b83ff00a6 0x3440728af4813b))))) (q (q (q (q (w 0x1fdc1f28ac504f2 0x28240298223013a 0x1f8c53b87e507fe 0x4401883d10a76) (w 0xfa204ec05f005e 0x17fc1b781390676 0xb2421c8c0100f6 0x16442ca812514ee)) (q (w 0x15fc2c385810b16 0x38c0728053095e 0xf9c1ff80c501a2 0xc41e887e5021a) (w 0x29dc02f802f0022 0x1a5a053c275024a 0x259c36a81710872 0x204c2c385810b16))) (q (q (w 0x38c07280530e4a 0xf9c1ff80c501a2 0xf441ee87e5021a 0x29dc02f802f0022) (w 0x29e0538275024a 0x2fe600807b0cb1 0xc9414c8513091d 0xdbc4f2833b094a)) (q (w 0x14b42ba8c0100f6 0x237416484390a62 0x164430b863b17aa 0x15ec2c385810b16) (w 0x39402988130afe 0xffc06e80d101c6 0xf4453b87e507ce 0x17c01780110062)))) (q (q (q (w 0x259a03dc495013a 0x34407280530b16 0x29dc3f283e707fe 0x17c017801107a2) (w 0x32c03d80a08197 0x1ee01783d1014e 0x204c14c82470301 0xb2416385411456)) (q (w 0xb841e88c330c1e 0xbd44f3805306ea 0x28aa050c31905e6 0x29e170877b0536) (w 0x188408e824710e1 0x2e8418f85890c3a 0x28ac55582990f26 0x30cc05082c90a8e))) (q (q (w 0x12541ba82e1014e 0x14c0868275024a 0x443f283d107fe 0x1ec04e805f005e) (w 0x10cc5fd80a681c3 0xbcc17a805306ea 0x39c09880a081cf 0xffc1f08011065e)) (q (w 0xbc02f87e507a2 0x22e40888b048143 0x14c1ba83e105c2 0x30cc16486a101cf) (w 0x3e624a837505c2 0x3e402980e7014d 0xf441ff802f0022 0x1ec04e805f0fca)))))))) (q (q (q (w 0x67412d40e181c2 0x204c2e48299048e 0x28451f87151456 0xf84170802f0062) (w 0xbcc17a87e500a6 0xffc19680111636 0x274050c05f07a2 0x15d207cc12500f6)) (q (w 0x28aa07fcba111f6 0x188407f82990ed6 0x3b207fc37505c2 0x237415f883d0b46) (w 0x10ac2a086d51866 0x3fa076c27507ba 0x1eea07fc053063e 0x3fc59a8389093a))) (q (w 0xb844f380a701da 0x14c086812506ea 0xf443f283ff01f2 0x27402f802f0022) (w 0x1ada04ec0e100f6 0xc643dd842b148a 0xbd41e883ff1636 0x76c37505c2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,9445746396616023679136),(6,572010484829134927),(8,69276346802261),(10,65289853472986468395065491),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(23,58279955439668),(24,5839167529),(28,515044718053547161499015979150),(31,98967322140813),(34,120960776315013),(47,58280492326997),(53,92369177993301),(61,6235476929607459577924),(62,262472608248006018794751467543),(68,7674552683927042113669),(75,4612140924325849178129),(76,8412530502476195242009),(77,810717757753950233),(78,6235688605937174241365),(79,4219246330294658346999938901147780),(80,307041169708480353459814047768),(81,25691629156803867679301638),(82,14462711280079942778886),(83,2576096302203288780772198811099142),(84,131398552559686),(86,46732801359901),(87,101166210342935),(88,104465952989207),(92,92364815900697),(94,141304223744096),(95,20490078474635646354208013178999553642814971431914589172842500),(101,3911146643923409739844),(103,110621398517228526578942012),(109,572024227046588463),(112,8301795999786681950293),(115,172881056573557675462547219505285249048599),(118,37221467122706209476324183624754208837),(119,463926292661289037),(121,846777897163399315),(127,95042366062768287933499949917146854255227301857001495),(130,8117540287063193264261),(161,65289853400915678338285701),(162,8412526029114077519893),(163,103366240968852),(164,1013420430231675033),(171,17614096576439003086086871210206224390),(172,1013420430365892761),(174,69826370846779),(175,119860593524822),(190,14831853648),(191,1153049061915222125),(193,101167217795220),(205,10773132750418941878276),(206,10773348923201055662084),(214,810742502202318980),(215,8412674663849263308932),(216,1026919682631049348),(220,32038748063291739533049874),(221,1324083581899038726),(232,563000534983155748),(244,88255274414892394825711620),(245,990910679572062229),(249,10847149439983603220503),(250,1806001728584532012),(251,102266259734690),(262,1153060604975915181),(271,423364206113579034),(282,463926291117604911),(298,67623992074276),(316,69825297096763),(318,2150158273491421285300415744196626),(341,7859141737249185743005),(343,1139514621251829917),(344,68725651431484),(345,77379554463061318557016224),(347,463926291520200745),(367,80273342496835),(372,887298196832829572),(373,896305396087570564),(382,11953868503918762827780),(384,11953940565911115702276),(385,8560262144832491298952),(391,1026932878649892996),(392,4563921008256490136312940396453911),(401,12027664488512367419398),(402,12027736546106405347334),(404,13826056326),(422,1139532216054038556),(424,69826169790551),(426,123314344715804304164298818),(429,15053020595190753755202),(431,923326993851793540),(433,932334193106534532),(435,986377388634980484),(436,119860593524899),(441,53332622827593),(444,3020234781),(446,563000536124137532),(449,118761551667348),(450,9445746396616225054880),(457,1134990677303287831),(460,38387453479846891496267846),(461,454917444139032612),(465,32988100616201),(473,122407650373614628820762655),(489,9445804946159153053865),(490,14757962747159198941214),(493,2150158273189152981948456065581074),(495,360328106927792153),(500,7379458821942680289296),(528,269902968788186869195566759980),(530,9445872496856035664072),(540,14906752695287429718033),(541,130303201681506),(545,55528894382125),(569,105181121517887267174752284),(573,572024229798355023),(584,1837529677708247086),(596,9445746397714729664665),(602,92364815532057),(603,4026900517),(609,1049450876786745509),(617,274745968568901640),(618,1819512527668027438),(634,29139809837073),(639,1639370194458083372),(640,1639378441399271468),(645,76473302878739515617616004),(646,77380550686333686760734924),(650,1648378493358686254),(651,1648386740299874350),(674,15089733919010300411908),(684,725163654659670032),(701,1751936540138848260),(702,53332622876701),(703,1769950938648330244),(704,1787965337157812228),(705,40134926082068),(706,1751958533056086060),(707,1823994134176776196),(708,3318039),(709,1842008532686258180),(710,12064648055249806393410),(711,9445795938959898312873),(713,8389115963),(714,68009493773195772754575508),(716,37480722203628425615786028),(717,13745371881479),(719,15033417823),(720,6789194545579406163977),(721,855785095612801159),(723,3252501),(724,680100174420918345),(726,3350805),(728,3252503),(730,689132665060360244),(736,3219749),(737,3252517),(738,391842306719981593),(740,3350821),(741,3186983),(743,3252519),(744,1139514621721690274),(746,3350823),(747,1769972931565568044),(748,1787960941393371154),(749,1783483730447679532),(750,2150158272886700121074969509773318),(751,1819512527466643500),(752,1842030525603495980),(755,1176501089039917271056484411686916),(756,3350833),(759,14352044320389790793794),(760,14499618272979467206722),(762,32040297616812779986280454),(763,4563958154921773023214506397106192),(764,119988322751631005344481284),(765,69275071619143),(766,55528894341140),(769,69275071225879),(770,3350847),(771,80273342496875),(773,125906699329705),(774,3252549),(776,3318085),(778,3187015),(780,3252551),(782,3318087),(784,14942340130748496445506),(785,815235655193903188),(786,14610298737421724516418),(787,1031441426146336915),(788,1031448024021803144),(789,9445872500153563455641),(792,10847149441632870662150),(793,3285329),(794,3318097),(795,68727664844845),(798,3219805),(799,92367500050472),(800,1819524075560075308),(801,3318109),(803,108306794856456),(804,54710092132702851936190504),(807,15089819494548301324294),(808,756685010740740136),(809,1648378493358686271),(810,1031448023216103557),(813,1026900988382969956),(815,900800198816596040),(819,954843394345042004),(822,1134987379439861884),(823,80273342496894),(826,80273342496854),(827,80273342496870),(828,684627416702812184),(829,1008886589873487968),(830,810728206269186100),(836,486444288650321940),(839,486444289657053225),(853,454900949786730537),(861,981897982155882520),(870,138548934582325),(880,761196308224704647),(885,80273342496798),(893,67627347927078),(896,68726255427661),(898,68726255132717),(900,22541666254865),(901,2150098844208105591415719610859524),(903,2150098844208105591415721020260358),(904,55531042119757),(906,123314344747336099095494722),(908,14942159953224739758086),(910,1153060607123431581),(914,554661217457452953934406795412),(916,117110136447109),(919,454892702778163205),(921,463893304023654407),(936,887298197302730884),(947,69826371084375),(949,8523317279),(951,3557163037),(953,382851052867067933),(957,69822545387549),(958,495452590436966473),(959,2251609936497483573855380341899308),(960,2048766033420227578026672261546020),(978,981901280825409620),(985,391835709247488007),(999,17613974810171790883760327713186004996),(1005,68725986926609),(1007,463922444504809545),(1008,463924093772251215),(1009,69827377741886),(1010,51682885672982),(1011,69825297276990),(1012,436896997308620825),(1013,382838957635182617),(1014,463922444504735766),(1015,68725987065885),(1016,40133852315665),(1017,51682885394454),(1018,50583374045204),(1019,69827377725500),(1020,45633289560089),(1021,60480052568134),(1022,8006697660041149349940),(1023,990910679572979865),(1024,8523849787),(1025,8412697195593711812805),(1026,977365238222061640),(1027,454910296507842580),(1028,572017632124526614),(1029,140754468700221),(1030,1139529467276402889),(1033,19948382936384840604368900),(1034,689132662241525788),(1035,9445746396615218036889),(1037,787363113913812898912548536350),(1038,6198795141428650868776),(1039,7379386762146062336052),(1042,262470492037476332793191841836),(1043,70125040170545079710187655),(1046,55529901023268),(1048,1139529467276009620),(1049,101715093651496),(1050,15089571773478917521414),(1051,47833453633555),(1053,855785096015585430),(1054,725165861937872926),(1055,1044936279962443912),(1056,1153060607593250925),(1057,69825498669118),(1058,9445872507302470000848),(1059,382843355748802580),(1060,139103321890973),(1061,9445872504002324045993),(1062,69824827088918),(1063,84122774044798),(1064,29140413816852),(1066,1071986469257216060),(1067,574469467639149514019320307732),(1070,1044961021927170212),(1071,68725651243059),(1072,572010484829143110),(1073,684600476050317336),(1074,69825498677335),(1076,13540387581146570522690),(1077,274854729019115366590001463342),(1078,8389001245),(1079,8523218975),(1081,1819512527466668073),(1083,33551491978487742350098473),(1084,117111142907997),(1085,130300517498933),(1087,67627213692964),(1090,69827377856604),(1091,463918595274121235),(1092,495452590638293065),(1093,562979093835128857),(1094,414377900465627161),(1096,8389042224),(1097,47830836387848),(1098,391853302507364377),(1099,6641219719838684225561),(1100,69275071225864),(1101,900789200545456153),(1102,360328107062009881),(1104,328801260268757017),(1105,22541666271249),(1107,38387896255756103330676780),(1108,563017029805252677),(1110,563003285439946777),(1112,9194119188),(1113,101167217877140),(1114,8117526740522062389318),(1118,8389115933),(1119,567506885201674265),(1120,9999425558),(1121,1548336),(1122,16912310325),(1123,454892702174330888),(1124,9194119190),(1125,118761550749717),(1126,68727664902197),(1127,29138735923205),(1128,563000534983155732),(1129,572010484829044787),(1130,3726571094801937383449),(1131,756658070088245288),(1132,92365487071272),(1133,68723033915428),(1134,69827176357919),(1137,4026867729),(1138,572011585011900486),(1139,90713736257556),(1140,9445746397716005167305),(1141,59380406312996),(1142,119989355976491107170304004),(1144,4685936913317500280857),(1145,495452589698629654),(1148,2576128491365168170659189658861612),(1149,314470321470415540720478142508),(1150,463922444504735782),(1151,65289410679057909577621637),(1155,9445872479804813099076),(1156,8117526740523471880228),(1157,140754468774076),(1158,463918595878494230),(1159,69824827088921),(1160,972894630655205529),(1163,1031425481885515909),(1164,60480052568102),(1165,56631627399206),(1166,463926292795432998),(1167,69827377684511),(1168,1139534415280119956),(1169,69827377872958),(1170,68722228437009),(1171,1139534415078531225),(1172,572025877991768095),(1173,125355601207437),(1175,1324083581899038729),(1177,14831853662),(1178,120960574455877),(1179,14315051745353585434628),(1180,262468981064678267941168398340),(1181,56826302738913760392159300),(1182,2150190453584585897409895756611588),(1183,7674638256168252833801),(1184,4685968450061643268132),(1185,15944596389893),(1186,572018182081609791),(1187,25390246441303524520296454),(1188,391858250309730311),(1189,25994340227052891329839108),(1191,25841275027464),(1192,69825498669085),(1194,423386199231766547),(1195,76170185763930494244798588),(1196,46731324760083),(1199,8523218991),(1200,307041168527758110209454997532),(1201,207993875794555023565875363844),(1202,887303695062114436),(1204,454889953395154949),(1205,69826371108895),(1206,990910679572979869),(1207,1139529467276206237),(1208,8560118005452407775367),(1209,3726625152843020312601),(1210,119860593524862),(1211,69825297080351),(1212,14647097636780345909273),(1213,1026889991521583140),(1214,391853304319385607),(1215,117111142457365),(1216,16912310332),(1217,120960776314901),(1218,8389484636),(1219,802210535703367721660226674697),(1220,1139527815861141661),(1221,68725651243067),(1222,69827176046639),(1224,69825296998447),(1225,77379960255384546129690686),(1226,454903699236519941),(1229,37480722203630075017445425),(1230,37480722203628425615786033),(1231,128108407095337),(1232,486444287844851717),(1233,262472305868950137102397882384),(1234,262470492148165809933201719312),(1235,52230829105175),(1237,25390246441303524251942918),(1238,37935902826501),(1239,56631627382820),(1240,7181475876),(1241,32038858743756181790359570),(1242,1819515279198765102),(1243,138546787393631),(1246,8389361709),(1247,7859209291242790887558),(1248,8389361723),(1250,56631425687559),(1251,56631627227183),(1252,46731995848709),(1253,59380540940324),(1256,56631426293839),(1257,11953868506667541897220),(1258,59380540940356),(1259,1513259508011958288),(1260,55531578957860),(1261,168797668150216573936684183442075429158916),(1263,37480722140567033904218156),(1264,8523702366),(1267,8523595835),(1268,56631627014151),(1269,122408425186410819356295234),(1272,69827176439887),(1273,563017030409003053),(1274,119688342092277903713206338),(1275,37782953708079925550268453),(1276,207993875794555024665588318212),(1277,8389091359),(1280,22542538678277),(1281,56631426015279),(1282,270245118056210477),(1283,972894630655205523),(1284,69827377872990),(1285,3154370577),(1286,8389001261),(1287,56631627333679),(1288,563005485335814217),(1289,12027664488512367419431),(1290,11215841098488600633360),(1291,56631426162767),(1292,4027015219),(1293,110621361538171436483854374),(1294,1765480330611507246),(1295,4026900497),(1297,12684615711),(1300,7859218307238809895077),(1302,14966907014),(1303,139104060448988),(1304,139103590686940),(1305,140754468774108),(1306,53332488675359),(1309,55614388154938324832272447),(1310,55615273738274249043009609),(1311,53332153073695),(1312,557139516457718221803860828308),(1313,37480722203628425615786021),(1314,17614177713508382658974751463701684228),(1315,1031445275444158665),(1316,1031448024491663561),(1317,9445795942809799827632),(1318,68725987041367),(1322,4161085457),(1323,10847144905045612494854),(1325,4899495944),(1327,1013430876733087897),(1328,9335065933273747423377),(1329,69825498636355),(1330,8389115957),(1331,75321446023236),(1332,5839020054),(1333,55529833930793),(1334,1031443076219478164),(1335,65289410679062857111486612),(1336,1139540462392541341),(1337,8707908163812835532964),(1339,67),(1341,7969952814319322701874),(1342,959377234703327385),(1343,14314894102872073764880),(1344,1139529467276009625),(1345,8560262141533687939208),(1346,8449599696438547783828),(1347,69827377520690),(1348,68726725247029),(1350,564565947324812474808181899412),(1352,1564732),(1354,8560302678878136598664),(1355,4161183773),(1358,1648386740299874343),(1359,22542404427784),(1360,1139534415280120004),(1361,959367887847719065),(1362,51131451678741),(1363,794719),(1370,103366241099924),(1371,125906229469332),(1372,9297861653862831333392),(1373,8818588621107931717828),(1374,13429788187545255379012),(1375,10847149439983603220486),(1376,17614238560735380151456110419145769004),(1377,959366236768223379),(1378,563017029805056045),(1379,563000534513369133),(1380,12027736547755672788998),(1382,409875400349704217),(1383,1008926177124515936),(1384,490936345016475718),(1385,252563344724350999821138575364),(1386,99517144965253),(1387,2576128491667288936085707345477676),(1388,121504558719036),(1390,572025879535558743),(1393,129757741654212),(1394,311994441502525245713119985710),(1395,6510329933),(1396,1031445275242733716),(1397,1153060607592603709),(1398,8560118009301034016903),(1400,12876304794493026664514),(1401,20605184100368234344513846969725632540),(1402,262463237744553761983627837444),(1403,2089330845372795292462036887445508),(1404,172881887401904745725890694958196736540676),(1405,17614096561584327188257083268694155310),(1407,423386199231815687),(1408,454896551270432809),(1409,1026913079789002789),(1411,139103590490308),(1412,178283314408939000453610389508),(1413,2028404386586195586886435954900998),(1414,32038674249289998237229062),(1415,4058747622506346389541),(1416,262470492037476332790507159556),(1419,454892702778335252),(1420,2150173130585465956269840052797468),(1421,572004986935435337),(1423,47830836387860),(1425,103366241099940),(1427,119687567288493311217205314),(1428,1648378493358686257),(1430,8117526769666905809044),(1431,990909029500002437),(1432,572004986935042073),(1433,1463728156904374316),(1434,2150187984958800258232302042628102),(1435,7969822190145161552008),(1436,382835107062530056),(1437,21103644608692307147599860492658876447),(1438,17614238560735380151424580822902341649),(1440,10773132750418941878293),(1441,55531914371117),(1442,4685936917166730846270),(1443,2150190453584401461496005454520324),(1444,2535563670948496279326199804018734),(1446,238717171281231877),(1448,262460819671553603842240454660),(1449,328789163828871193),(1451,29140279664661),(1452,69827377856572),(1453,959370087072440473),(1454,1328598175166021636),(1455,255045269358210324930184134660),(1456,21104030009139818081447655068085469228),(1458,463922444504735795),(1459,454917443333464069),(1460,454910297112125460),(1461,88255311515560969450618884),(1462,17614096554156082120614521895129235460),(1463,68723436593188),(1464,207994783005536658841307095046),(1465,3726625148993857298457),(1466,255045269985462691976255438873),(1467,563005484866117705),(1468,572013783632502857),(1469,1643872141999194156),(1470,8389492795),(1471,55528357437448),(1474,454917444138770437),(1475,463926292795170823),(1476,53331481927688),(1478,12130544221903226470881691335905116169),(1480,122406174390860263559675910),(1482,68726725271643),(1483,15089828501747556081668),(1484,68726724976693),(1486,101166211055676),(1488,1819524075560099884),(1499,549493036112388155),(1500,1012666085185398941849200246788),(1501,26391030702085),(1504,120897083408414749952999442),(1505,9445872502353056833712),(1507,1010197459362744668474042761275),(1510,441403896880578610),(1511,572025878461669447),(1512,572025877991931983),(1516,47831507476487),(1517,6612318099273657094433906786377750),(1521,9335065932172960727193),(1528,68726724984891),(1529,19949416080169151068422148),(1531,8523661375),(1534,14905541226988002680861),(1535,8389484597),(1536,1010197459362776192571587182654),(1537,29139474292756),(1540,876638),(1542,1135008823070654488),(1543,139100368904345),(1544,1139510221795737628),(1546,17614339990118488485239649710964752390),(1550,1139510219982995480),(1551,7181320242),(1552,1013398437112299536),(1554,14462706743492684611590),(1555,29140078370836),(1564,1416241614287347687134003805873288013120970758),(1567,1139536613296603300),(1568,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3052073c0e70d65 0x10ac03e80f981fe 0xdd417089e701ce 0x1f941e883ff00a6) (w 0x38404e802f01da 0x1ee008805f00f6 0xdd417089e701f1 0x108a03ec0530856)) (q (w 0x1774600853102d2 0xf8c1778b1b1872 0xffc029800501a2 0xfa204ec3d107ca) (w 0x1b3c0b981390872 0x28c2c08587013a 0x4342ca83ff00a6 0x29dc02f80110fca))) (q (q (w 0x3440628275111a 0xf441f280e501c6 0x10e2070c02f00f6 0x1a5c073c5810b0e) (w 0xffc0b8883d00a6 0x38c07287250daa 0x126c08680c501a2 0x29dc1ee87e50fea)) (q (w 0x9d407083d1005e 0xd0a070c07b00be 0xf2c049814509ca 0x10e4600868105f2) (w 0xbb453b824d0592 0x126c35940938626 0x161c04e86ad0126 0x14c00280a30b02)))) (q (q (q (w 0x34407283e307fe 0x17c00887e50fea 0xbc03d888d14ee 0x2fa03dc0e107a2) (w 0x15fc16484390b22 0x1405185810b0e 0x2841f380d101ca 0x2e401780110622)) (q (w 0xffc029806b0e72 0xc403d87e507a2 0x39c2fb400580be 0x31406880e50146) (w 0x43439c83e70ee6 0x1b1c0b98be28127 0xc443a58093014e 0x1ac05c802f0022))) (q (q (w 0x1f941e883ff00a6 0x1439e842900be 0x17da002c07b0062 0x16042c3809d0872) (w 0x34407180e50146 0x4400283e5018a 0x1ac39c80b9005e 0xf441ff8053021a)) (q (w 0x17c018807b0fca 0x964100819c800b 0x91c2e4806b84b6 0xbd4179827d0e2a) (w 0xf8421583d11636 0x2e400880cb00fa 0x17c3f283ff0e72 0xbc1e880050e86))))) (q (q (q (q (w 0x1d0c24d803100f6 0x17c018807b000a 0x461b78334800b 0x13bc27983510add) (w 0x1600287d9000a 0xbe3b0891f0dcd 0xc628184e30991 0x2540ac84e7104d)) (q (w 0x1ee23c86ec80bf 0x1f8a03ec2a30dbd 0x11dc3f14093858e 0x28603a8892813b) (w 0xc2051c17514c1 0x94c25f4031834a 0x2e616380da814f 0xca205fc91f0d41))) (q (q (w 0x32e1a28349073a 0x211a068c31b1621 0x247c37940db806e 0x39e3b586fc81c3) (w 0xd02076c04d09b9 0x2dec27f40f9874a 0x564159814881ff 0x160462041458792)) (q (w 0xc8418f8b108293 0x53e2c38ba0829b 0x233a0a9c23105b5 0xac12e415580da) (w 0x5a651f86fe82b7 0x5b62b284f70d1d 0x1a220b7c1910979 0x132a0bdc25d15d6)))) (q (q (q (w 0x132a0c0c4c70a16 0x20fa0cfc3090356 0x2f0a0dac713012a 0x21cc43741bd8792) (w 0x7b6123825a83cb 0x15cc2b782c311f5 0x80646e86f483e3 0x12ea101c28b0d55)) (q (w 0x1bfa104c4291082 0x9144124213963e 0x8be0c582568453 0x168a020c04112c9) (w 0x9d44b8424b84ea 0x9b613a8aec84a3 0x6f213dc5770c55 0xb9449c41bd8aee))) (q (q (w 0xa160ff89de84fb 0x204a14bc3d71599 0xb8c56942a994ee 0x516206814485b3) (w 0x532177c2e31669 0xc6c0ab414d85c6 0xbfe4f088a682af 0xc2615a810704cd)) (q (w 0x1bfa0abc2e302ad 0x61c2e84311946a 0xefc28c85288637 0xd4655d85228683) (w 0xb4a1acc8c90685 0x174413342d3853e 0x1ad448786f486df 0xe7e56a884e872f)))))) (q (q (q (q (q (w 0x26921d2c5d10ac1 0xa3414243bd8712 0xf465bf82fe8797 0x4aa0bdc19102f5) (w 0x45c09543e18222 0x9740cc870a87c7 0x105c1ff43e58bfa 0xf9e30e86211592)) (q (w 0x105c1f4c1170801 0x1a82207c62107ce 0x3d44184411947e 0x10c602183f68857) (w 0x2182219c0050ddd 0xeb41988a4507ae 0xa34439443780e2 0xe461c882d88873))) (q (q (w 0x1a820c7c18f14ad 0x2134350444591ba 0xf560fa83d4888f 0x2912112c22503ed) (w 0x118c368444f875a 0xa7c2ef448188ba 0xbdc416448f851e 0x12fa252c1990e5e)) (q (w 0x91412c44a7805a 0xb4447381d8895f 0x12dc12e44b38456 0x101c54244b78532) (w 0x13ce48786f289d7 0xba227ecb5703a5 0xc2c1b4801f0046 0x200c1fa430d861a)))) (q (q (q (w 0x147648786ee8a17 0xcec19c82f101a1 0x296c0938a6881a3 0xb8c17283fe8a8f) (w 0x210c1638af88a97 0xeb452283d70ece 0x15fc612456788ee 0x165e1b683368b2b)) (q (w 0x202403c80670721 0x1bca1c8c12f080a 0x159c24e459d909a 0x32423b89e11712) (w 0xb0c43945a381b2 0x276a2d5c2dd05ae 0x1274573804f0712 0x1fa414b8a35025e))) (q (q (w 0x1e1c55386ff022a 0x2a9c24e45b78fb2 0x15ec2d280e88b77 0x46c47645a594ee) (w 0x4342ce45bd8b02 0x1b543bd86f28b3b 0x3c4080867a8bbb 0x1b1c3bd86e48bd7)) (q (w 0xda41748aa08bdb 0xf1c00f80190046 0x205c2558385084a 0x8e2bb840908ba) (w 0x5ec35580c51269 0x140c0b787b886d3 0x7ac12e416f89ee 0x12420f5c1910d56))))) (q (q (q (q (w 0x1dac37943858bc2 0x12ae1878aa08923 0x17ce12e82471355 0x27522fbc45907dd) (w 0x9622ffc4f705da 0x2422307c7f31306 0x102c3ff46178a66 0x18ae40583688c37)) (q (w 0x1174405845d06d1 0x18e63a687cb06d3 0x193620388c11241 0x226a32bc9270d7d) (w 0x84a32cc921080e 0x1d3432c8663818a 0x19fe0e287808cb3 0x119622c8465159d))) (q (q (w 0x1a0635b88890d59 0x10942ae85070a15 0x124c1e384a08a17 0x1174204842512ea) (w 0x6c41288328884b 0x139c0ac8b2f1096 0x117435f84250792 0x4542fd8404884b)) (q (w 0x1a72249c46d0dfe 0xae405186ff0142 0x142424984270512 0x28622e8a2f0ac2) (w 0x149c28788890fa5 0x25d42838a2e8573 0x109422e87990142 0x109e0628b1e8143)))) (q (q (q (w 0x17ee22e866307e1 0x1a0e3758b1f0cf1 0x117420481030a15 0x98c2d081308a17) (w 0x6fc18783f5018a 0xd842b0872904e2 0xae2131c23d08ba 0x98c4ba8507078e)) (q (w 0x1f2c3cc850b0d7e 0x98e22e83a5047a 0xfc437f84270d7d 0x1174131840714be) (w 0x4d402f82ea84c7 0x2cbc0d883f101e2 0x19aa02fc40702b2 0x2afc11085170b9e))) (q (q (w 0x12b418c8889123a 0xa6c307811b0fa6 0x1f2c3cc876308da 0x5cc25086ff0dbe) (w 0x11740e184090046 0x1a7209ac3c3070e 0x224c36f80750146 0x1d8c24986ff0b8a)) (q (w 0x4d435f845d0f32 0x2ee420e88ec8147 0x19cc33585f1172e 0xbdc17885170cd2) (w 0xc6425d88870ff6 0x1e6435f87d3095a 0x13dc3e587d90f0e 0x85411e85190a4e))))))) (q (q (q (q (q (q (w 0x1cd41e18387074a 0x28e22e80a3124e 0x90c2b082af02f1 0x1cd41e98159047a) (w 0x2447483a70742 0x12aa051c45d0146 0x2032022c45d008a 0x2d0c2cc41358816)) (q (w 0xadc58089cb05e2 0x161a0bcc4ad0322 0x91c01a88731292 0x1aac12e8537048a) (w 0x90e0c889b11602 0x14dc1eb851102f1 0x1692157c7df1112 0x15140bc42b99342))) (q (q (w 0x5a20bcc47f06b6 0x143c27b85230756 0x1e640c888891396 0x14bc46e42f18e9a) (w 0xc3e39e86e50fbe 0x21bc42189d11335 0x272c37682c9147e 0x12b41878191055e)) (q (w 0x2c321b0ca6308ee 0xe9e29b83a18886 0x107614d82430edd 0x1524274836105e1) (w 0xae21b0c7d305e3 0x46c5738991050a 0x213408c886f02f6 0x1b6437b8469121e)))) (q (q (q (w 0x11dc4f380050a92 0x2cea15cca63083a 0x1d1a213c47713c2 0xae617883610572) (w 0xa6c2b6824305a9 0x1eec36a82af1112 0x1e3c31587c308d2 0x152415c87710e86)) (q (w 0x279c21386f48573 0x1e443a287cb08ee 0xae615c87b90eea 0xec4178c43f093d) (w 0x124e11682da86c3 0x12ae4a8862117f9 0xf5c2a087df05fd 0x279c21386e68a0f))) (q (q (w 0x1cdc3a7876308ee 0x12f419688e48a17 0xb7414281f90982 0xe9410a8825091e) (w 0x126c1d684290c42 0x279c4a88361093a 0x1d243a688d90d8e 0x14662a487390e06)) (q (w 0xb7443982c10dfd 0xe9410a848f05ae 0xeb4214842f0c42 0x1f6453b849d0936) (w 0x1b7c55383610e6a 0x1b022a2c71d0a32 0x2b9c24e83ad0956 0x109c23b8a770e3a))))) (q (q (q (q (w 0x151423b89e113ce 0x142c38e851914ee 0x3425544278572 0x1b3c573850b893a) (w 0x1e6438e847713ce 0x1d943ca873d0ea6 0x51a213c2b9084e 0x1dac359828b0206)) (q (w 0x1dc54f4147921e 0x51e0a386f28a33 0xae421387590f86 0x151624782dc884f) (w 0x18841d28873042a 0x126c4a883ad0852 0x1b5c4f38ae7093a 0x1d6c3e5871d08ee))) (q (q (w 0x1c8c3ba87910e8a 0xae421387b90f8e 0x2694036858a8573 0x4c41f083e306b6) (w 0x1274573895101aa 0x10a40b643e388ee 0x14573849b1356 0x5b44d5820282db)) (q (w 0x185c2008949016a 0x126c214817b018a 0x5b60c8800515ce 0x5b20bdcb2f035d) (w 0xae4195874d154e 0x2c7c06985b68407 0x10a436f817b0d7e 0x1bfc3b18a350e3a)))) (q (q (q (w 0x80e10182b90a92 0x295416e8a03091d 0x109e31089a50472 0x109c1b683710975) (w 0x11a44054427895a 0x5b437285ed0ed6 0x272a0b6c4770656 0xb741f2828504a6)) (q (w 0x209414f8a1e84a7 0x85414fc00d134a 0x126c5738429074a 0x1c743638951093a) (w 0x298c19587030e6e 0x168623b89e713c2 0x2fcc2dbc06f16fd 0x129c5bf460f9366))) (q (q (w 0x2ec4d98bf3031a 0x1c743ae84ad0a72 0x237416380530d82 0x150442188610802) (w 0x342558af307ae 0x152424e849b15ce 0x279c4f08a63000a 0x5b60b685a108ee)) (q (w 0x12ae364817b0d3d 0x5b615c816d0405 0x254416e82391349 0x150410042038536) (w 0x2b9c006820315e6 0x142a4849b093a 0x1d143ba87c70656 0x254414f420388ee)))))) (q (q (q (q (q (w 0x11dc4f3849d15ce 0x1d6c0bd8396853f 0x1f2c23b89330406 0x2e420b6c2b902da) (w 0x15120bdc71907c2 0x45c1c8420390e6 0x5ec0038001170e 0x1e02003c9e70406)) (q (w 0xb5c161856d161e 0x246a0bdc4ad05ba 0x4c44e583fd038e 0x159438c84f70256) (w 0x2e1c0bd828b091e 0x80e003847f090a 0x18ac0a3c1470eb1 0x5b43e187b90e86))) (q (q (w 0x16741398a8c8573 0x124a1c8c40b0206 0x10740a34397858e 0x1dc415c84690daa) (w 0x5b43e187b90e86 0x5b62148310828f 0x28cc21488651466 0xa2c24842b9828e)) (q (w 0x51c48582b90f86 0xc1420583ee828f 0x188428383b88573 0x2b9c5d0800d0c6a) (w 0x8cc11c82d7093a 0x29b2188c47705ba 0x40c1fa43e18816 0x124e27986b28923)))) (q (q (q (w 0x2e840ca88eb0885 0x1dbc16b8219050a 0x207432445078536 0x3431085070e6e) (w 0x25444f38ae7093a 0x142a4874d08ee 0x141e3a287490e72 0x159621b89431489)) (q (w 0xa7c163899105b5 0x2b9c24e800d0aca 0x1d3446c829f92a2 0x159635387490e72) (w 0x237437245078a0e 0x12740068af30a82 0x142a48ae70936 0x23643a687490e72))) (q (q (w 0x5544eb45078a0e 0xbfc31a85870fbe 0xb1c2a0829909aa 0xf5c20081111086) (w 0x23b408c85bc82ab 0x114657884508b43 0x102c1f845bd93b2 0x2c042f986aa8c2f)) (q (w 0x1bc5cb45f38322 0x4bc03389da8c57 0x250a324cb970256 0x1bc467468780de) (w 0x1a2e228849a8d13 0x2472351c00d0939 0x1f4c2138889153a 0x10bc57385f10cd2))))) (q (q (q (q (w 0x1f6453b849d0936 0xeb430d8798884f 0x29dc20e8763084e 0x107624d8429093a) (w 0x2784213c9e70a15 0x29dc20e850b95ce 0x1524345441d8a0e 0x107453b861b800a)) (q (w 0xa3410f82848d17 0x1a3c35588c703a6 0x307420d87630322 0xcb419886ff146a) (w 0x87e0b481250a92 0x87c196c6170f31 0xffc36f846901fa 0xcc41e8421f87ae))) (q (q (w 0x21dc1f343d18fbe 0xb1c18884d505a2 0x1b3a1f3c49d0936 0xf9c3738c0f0956) (w 0x126c24e842907a2 0x1504421876711ba 0xffc2008053043e 0x29dc283868b07ae)) (q (w 0x3024573841d024a 0x5a41d6832c843f 0x1a8c36f846901fa 0x2a020b4c21f083a) (w 0x2a9c0b4421f8816 0xcb6324835a82d3 0x184c33289d31579 0xeb41ff8405172e)))) (q (q (q (w 0x10bc343832d0712 0x126c24e8c090d7e 0x106e2a5850b15ce 0x228c09780790771) (w 0xcb43168b97093e 0x106a196c5ef06b6 0x141c0028549154e 0x152c30d83b982d2)) (q (w 0x111435f441b9812 0x106c24d841902d2 0xffc1e886fe883b 0x12b420789b487a3) (w 0xe5c1f3860f0a72 0x1bfc4f388430ece 0x107414b811107a2 0x30242a5849b0832))) (q (q (w 0xf5c1ff840100a6 0xf46283841b093a 0x341c488bf0d7d 0x2b9c1e88169093a) (w 0x4c44ce89a0801b 0xcb6196806f12d2 0x6240c889890ec5 0xdc41b684c087a3)) (q (w 0xcb41e885bd093e 0x1afc3c387d90dbe 0x3423b847508de 0x5a428380050a92) (w 0x11dc213400d8772 0x1dd43e3850702d3 0x802196c00d0f96 0x1a8c24d84510832)))))))) (q (q (q (q (q (q (q (w 0x1dd43e380050a92 0x3419687cb08ee 0xcb623b86a28403 0x1f7c5dd823305fd) (w 0x127419685830ace 0xee623b84010222 0x45c19681550621 0xf4623b83d70802)) (q (w 0x1f2c23b8ae70401 0x194c2b7400d801a 0xf9e07e83f68403 0x182220dc2470239) (w 0x11a41f3441d8af6 0x1e6436f83050816 0x13640db8516884f 0x1f7c18c88fd0a66))) (q (q (w 0x21bc5948574888b 0xc3e3a6830f0592 0xc3c0b484450fa5 0xeb460486210ce2) (w 0x11e451a8a3f085e 0x1012187c36114ee 0xc64299844583e6 0x5a437f44ab8fbe)) (q (w 0xd8453b8c090dca 0x2a9c24d4507954e 0xc3e18785068a17 0x141e237842f0935) (w 0x1e5457381690f31 0xc3c39e807b0acf 0x10a415c407b94ee 0x16d22dec49b061f)))) (q (q (q (w 0x29b40c480c51806 0x11dc2058305187e 0x34002807b0b7a 0x183e46e87d280f7) (w 0xbfc11984d305b9 0xcc43a3860f0dfe 0xf5c20c83ff0fbe 0x142a483ad15e6)) (q (w 0x3024573807b14ee 0x14e2269c49d0936 0x135c26881cd049e 0x1d4c188879305a2) (w 0x210c3b38c0f07fe 0xcb457983d70832 0x134c39e84270d9e 0x126c24e8ae71812))) (q (q (w 0x29dc00680050a92 0x1b02127caa700f6 0x102c18283f701fa 0x93c2de8479069a) (w 0x159a03dc00d00f6 0x5a435f8687089e 0x12742838c090aca 0x2c1a0b4c54b15ce)) (q (w 0x340b4824f860a 0x2e5c097416980f6 0xd8403c868706b6 0x1e643c386bf0fb2) (w 0x11d423b85070aca 0xc4c1fe835885a3 0xc1458382d08623 0x1ec006816905a2))))) (q (q (q (q (w 0xb4625a86a682d3 0x6244e8806f14ad 0x30fc2998117172e 0x1e641ff8405060a) (w 0xeb41c485cb0d7e 0x114431d86450d46 0x1274002854908e6 0xd36604854b15ce)) (q (w 0xf5c35687df0d6d 0x2b9c1dc86fe86b3 0x1d4a1dccc090a96 0x1b3c3cc83d112de) (w 0x104c1ac82970772 0x30242a5849d092a 0x126c1a683d70832 0xd661828ae2869b))) (q (q (w 0x341688503069a 0x235c1a6c16900f6 0xff432383f68773 0x1e42c1812f018a) (w 0x1afc24a84130f32 0x1b7c234835908ee 0xd341dc84770a06 0x36006807b02d2)) (q (w 0x129203dc3051659 0x87c3cc416981be 0x1684312421f8dbe 0x141c3e58c0902d2) (w 0xd3624e83ad15ce 0xf5c2e6863d08e5 0x1f4c1dcc7df0956 0x70c0028549069a)))) (q (q (q (w 0x126c24e8a77001a 0xf4625587d2869b 0xf421a6c34d0dfd 0x70c60486250b9e) (w 0x30443b143d194ee 0x2b9c1d683d1085e 0x341a6849d0936 0x173c23d8624869b)) (q (w 0x1f7c255852f07ae 0x264424743d193c2 0x1bdc4f0876b10de 0x278453b89510c42) (w 0x1bda227cae70d46 0x113c579854111ba 0x127424d8ae707a2 0x70c4f08a770d46))) (q (q (w 0x340028549069a 0xf944d584ba869b 0xffc08c811b0a66 0x1f6457d8389080a) (w 0x152416082850f96 0x2b9c24e8a77000a 0xb5c3b782190a0e 0x46637f834d0536)) (q (w 0x46608c834d043d 0x1e641cf840b1519 0x70c41987630206 0x4661a6800d0232) (w 0x1dec164884308a1 0x126c35189e114ee 0x86457d411b95ce 0x254414d876f05ae)))))) (q (q (q (q (q (w 0x135450f89d6843f 0x16cc2c485d70c66 0x134417f42858b5e 0x2d405d84b70a72) (w 0xb1c0298285023a 0x210c3b3840107fe 0x87c22883d70a82 0x49453b811b13ce)) (q (w 0x126c24e86a313c2 0x264457d40bb95ce 0x25dc164886f1086 0x12b4222411b93c2) (w 0x139c1a3875d0626 0x1d6c3a987fd012a 0x2bec2a2411d8386 0x40c0c1836f042a))) (q (q (w 0x189431085cf023a 0x1a8c4f08a7712a2 0x20cc24e83ab15ce 0x1405d89e70386) (w 0x464006834d0a92 0xafc086883a823b 0x210c0c1836f0802 0x205422886e707ae)) (q (w 0x2ec419811b023a 0x1a8c24e849b15ce 0x340e180050a92 0x4644f0834d14ee) (w 0xfdc3a8813e8177 0x97410c8a148233 0xa6c3b780df05ae 0x168440d8a04823b)))) (q (q (q (w 0xb5c10c8b290476 0x1d7414d876f023a 0x17542f486690956 0xd6c31285f10c0a) (w 0xeb41db842f1812 0x70c24e849b15ce 0x2ec006803114ee 0x143c14c8854823b)) (q (w 0x10643e9876705fe 0xee43ae8c0908a2 0x126c57383ab075a 0x70c0028549093a) (w 0xc428184e314ee 0xc608e80bb001a 0x102c04a84e50691 0x2a44125411d860a))) (q (q (w 0x3c440f865f0536 0x1dec3cc41838202 0x1bb424e83ab023a 0x140c18ab70ea6) (w 0xc424e83ab023a 0x46a0c1c00d0176 0x127453b84270d46 0x4740c186ed15ce)) (q (w 0x2ec006849d0756 0x102c53740318062 0x13bc44487cc8177 0x17c41108a1c8307) (w 0x60c444891d05ff 0xcd40168300869b 0x1834593439f8672 0x2a9c01843ad873e))))) (q (q (q (q (w 0x364064858a8063 0x12741988404884f 0x276a222c361164e 0x2b9c2028389085e) (w 0xbc2217c49d0936 0x1fc2178b27076a 0x16042bf8591088a 0x14e203fc029018e)) (q (w 0x134402982850836 0x1d9c20083ff058e 0x2bcc1eb84191086 0x127453b811b043e) (w 0x279c3518ae70936 0x1adc57386bf07a2 0x340e180050a92 0x46e01886b914ee))) (q (q (w 0x87e1e8843f0935 0x7041b780f70cf1 0x9c4352826f1076 0x43422342858e52) (w 0xb4c47d4285850a 0x144c24e8ae715f6 0x210c3f385750fc2 0x279c10f8285057e)) (q (w 0x1a7c35c8a770386 0x1afc00682710612 0x1adc018811b0d52 0xfe426c411b8062) (w 0x218c08d421f8a66 0x9c418440318062 0xf6406c8b088237 0x152c200812b025e)))) (q (q (q (w 0x276a142c4050642 0x100409583d701b2 0xb4e573849b0a96 0xa5c3f4831f15e5) (w 0x1fe41dc42f18b8a 0x13c16943098fbe 0xa140978405075e 0x1b40a64285893a)) (q (w 0x3542838131134a 0x274457942d3863e 0xed629983d70ff2 0x13c03f83d912c5) (w 0x4ac20084050052 0x149203fc54b025e 0x94c3c884e30a06 0x134416e85390456))) (q (q (w 0x1d9c0aa82c70a1e 0xeac3cc89e71086 0x2bcc20c83fb022e 0x70c142811105a6) (w 0x12745738c090a96 0x126c2a48005063e 0xb1c12985388773 0x279c4218155095a)) (q (w 0x30242a586ff0dea 0x233c0cc84a682ab 0x2b9c0aa849c87a3 0x131a0aac49b0832) (w 0x139c0aa8503060a 0xfec08b82f10772 0xa1408882d315e6 0x152c00681c30612))))))) (q (q (q (q (q (q (w 0x126c24e8ae71812 0x1524002831f0062 0x142a483b507fe 0x126c24e8ae70a96) (w 0x1d8a0aac0311812 0x26e01881550136 0x152c21b85a30261 0x14520aacae7093a)) (q (w 0x2bcc4218767058e 0x55420783e30ce2 0x1f343ae87d3065a 0x127424d8ae70136) (w 0xc400285490a96 0xc6c137409b954e 0xa2c16b82bf1076 0x182c32d415584e2))) (q (q (w 0x147c4e581df0382 0x158c03084f70a36 0x3dc0c481310ac2 0x55455a8265018a) (w 0x10a408682710e52 0x1524604849b00fe 0xc400681c3000a 0x1fe553809b049a)) (q (w 0x302436c829f0fa5 0x26c08d807f0062 0x1fc3bc8aa7001a 0xca409a801e801b) (w 0x4742fb8345073a 0xc6182840b012a 0x9b4128823f0361 0x26e0ad813080ff)))) (q (q (q (w 0x15dc35383690d69 0x1cf41b487908237 0x46c354411d8aee 0x4d618c88a08237) (w 0xabc17b848502f1 0x2e1c3de87710f1e 0xadc0c889cb06ee 0x56e20583e682ab)) (q (w 0xa2c14d8a710da9 0xddc0aa832b0be6 0xadc5c3816f1396 0x142a484ad0322) (w 0x14bc3ef4155801a 0xaa20b7c8dd0912 0x5e63ef87ed07b2 0xeec18082391699))) (q (q (w 0x17c4312862f0c1a 0x8fe19b833906da 0x1e3c128c16f0de5 0x340a380bd04db) (w 0x121423f823e850b 0x140c1ac8284853f 0x1d0c3ac81550f72 0x5560068147017a)) (q (w 0x2a8c53e88b31451 0x2f2154c2730206 0xaa400681470926 0x343dd8155050a) (w 0x1cdc2f6874c828f 0x1a620aac02302e6 0xa162bb868d06d2 0xa1411c880b05b9))))) (q (q (q (q (w 0x15dc22e8155050b 0x1174518802302ee 0xaa60a382d102ab 0x14cc1eb8a17047d) (w 0x1e444e829f0fbe 0x18e43ba87c70632 0x340028369023a 0x225c3a9411d8aee)) (q (w 0x55408d82a9023a 0xda43e2411d828e 0x1bd20aac5770eba 0x8fe373857706d2) (w 0x51c154811d02a9 0x4760a3845d1462 0x1cf43a6816f0dc9 0x11fc0bd41558e8e))) (q (q (w 0xa3c33f417b94ee 0x11fc2b6817b05b6 0x8542888b6702f2 0x12b45c38681123a) (w 0x195c34f83a502de 0x1a9435686b70d6a 0x15dc38e845d14ee 0x5540a3811d124e)) (q (w 0x24f42c58bc682f3 0x60c5bf82f7142e 0xdb42568b87123a 0xc0408b841c82f7) (w 0x5ec36b8687025e 0x221c09a889d06da 0x5ee53b831900f2 0x1b3c1d282150405)))) (q (q (q (w 0x1d943c887130f2a 0x22820bdc00502f6 0xff45cb80d106aa 0x4bc05a848508fe) (w 0x1a1c10a8583000e 0x1f1436c83a500f2 0x1de43e687270f26 0x5540bc865902f6)) (q (w 0x4742bb871d08ba 0x51c22e8a31028e 0xc142708350800f 0x202c31f40d18a06) (w 0x47622e85770e9a 0x15dc22e81770509 0x193408a823e82ab 0x2408e81550236))) (q (q (w 0x1daa004c45d0aee 0x195c350811b9016 0x1b0208ec57708ba 0x243c37b86f50406) (w 0x19642a58c09072e 0x1c7449382d1023a 0x23a423680d10012 0x15dc00384070792)) (q (w 0x184a003c14708ba 0x1a1c0978301172e 0x34648786f68013 0xcfa08ec719091d) (w 0x1afa0a3c34900b6 0x15b43f641558b6a 0x91c2bf41799112 0x15ac0dd85390b9a)))))) (q (q (q (q (q (w 0x12cc16b417b9406 0x17ac40581c105ba 0x2545978119018a 0x9443c7880509ce) (w 0x3413a871f000a 0x60c23485dc8307 0x11943ff4183801a 0x1e3c40284e70682)) (q (w 0x9dc081836f047a 0x60c3ac82510e3e 0x17aa0c1c00d000a 0x1c7c597811900fe) (w 0x1fe13a809509ce 0x60e00681830f85 0x4fc23283ed1505 0x2014273809500fe))) (q (q (w 0x1412682510f1e 0x60c05e859d04ea 0xe44136407f801a 0x60c05e807f0eb2) (w 0x3400386b3001a 0x15dc051842480ff 0x15dc0518262817b 0x1cd405ec0bd027f)) (q (w 0xc640f981788307 0x28b40ac4203895a 0x2c40bc415991d2 0x92c0ac86ed123a) (w 0xafc16486f504ea 0x15dc22e811a8163 0x12841e380448237 0x11743768b4508da)))) (q (q (q (w 0x17a022c4090aee 0x139c1e489271096 0x1c08d86e3008a 0x2c4011857708ba) (w 0x1162bb845d000e 0x28bc18985ff067d 0xffc20384e70792 0x12240b787e70d5a)) (q (w 0x1ad4350845d0592 0x1fc0038183008a 0x17e00687c2808b 0x15bc19085310741) (w 0xb1c16189190ff6 0xffc4f483a680ff 0x17f2058c4d7080a 0xc840bd8b0d01b2))) (q (q (w 0x15b448c87fb043e 0x46e16382c3095a 0x5661df83c50031 0x17e00684f300bd) (w 0x4fc05084070bf5 0x17c2bb80a30e6a 0x53a050c007008a 0x10043f983d90886)) (q (w 0x272c1bb82528147 0x2e8426a8195097e 0x4441fd85870a72 0x2c426e83210146) (w 0x12b44f0807f0ad2 0x1e5203fc2c70586 0x28e2b6811b1112 0x28c03fc3d100fd))))) (q (q (q (q (w 0x1fa051ca77095a 0x28c474846d0a96 0x202c16b407f895a 0x152403f857708ba) (w 0x2d7203fc45d0aee 0x221c0bc820313d2 0x2c603889948147 0xe92051c3190146)) (q (w 0x43437182711076 0x15dc22e864d0dce 0x70c15f80a30dda 0x6243c040a394ee) (w 0xb5c145828f1646 0x144423f86c105b6 0x1bb44448b450a26 0x15dc53b86e70e3a))) (q (q (w 0x70c03f80a3095a 0x11402f80a1121e 0x8ac1e9410d800e 0x11b42ba82db0a1e) (w 0x1fc051810d11d2 0x17c2bb845d0386 0x114050890f000e 0x114050890f0dea)) (q (w 0x45c1908404808b 0x2861ec895480ff 0x28e18c888716bd 0x1f0c086c45d1461) (w 0xc627280308237 0x46e006811b0089 0x34359803104d9 0x43408d8045000e)))) (q (q (q (w 0x43402f4031808a 0x1a018c031008a 0x1c9c00687bb017a 0x249c3ae40078062) (w 0x5cc36c86f70ef6 0x1adc00687bb0046 0x1eea003c0070062 0xc4003800d021a)) (q (w 0x34401887d2800f 0x1692003c0070062 0x243c376400d816a 0x8ec2c285e28063) (w 0x17e1eb83fe808b 0x136205ec1910735 0x245a068c4f109de 0xb24532410d8212))) (q (q (w 0x4fe23e896a8237 0x1bf40a7c6cd0ed5 0x1f24314879682f3 0xffa0bdc7c10f4e) (w 0x60e50b838b0a66 0x1d5a101c2f313a9 0x199a10ac755000a 0x946003823f800a)) (q (w 0x1e92129c6fb0ae1 0x4aa131c15f000a 0x2832014c12f0052 0xa4456b426d8466) (w 0x27042ed42858542 0x1384188428f937a 0x904059429f860a 0xa941174241879a))))))))) (q (q (q (q (q (q (q (q (w 0xaa614482bc845f 0x1fa451f8ae70779 0xd6a157c479052e 0x219457382bd885a) (w 0xb3c29d89f108ee 0xb462f085d70c02 0x4bc026804f09b9 0x8c44d242d393d2)) (q (w 0x4bc4fc813085e3 0xb4c25f82f70666 0x247c3774309895a 0x14c443d84ce8637) (w 0xa7412e82590312 0x14003879c8667 0xc3e18785568683 0x2f605e853316d1))) (q (q (w 0x8563ab80070429 0x6344e581ff0399 0xd5648f86e286a3 0xa8c383881504d5) (w 0xda60c2828b053a 0xdbe1eb841507fd 0x2c62008c3750021 0x10a42ad439186f6)) (q (w 0x139c381439d87ee 0xc3c32d81910743 0x19f412c825d0a62 0x5c01080c50206) (w 0x6bc383430f803a 0x12fc27386510322 0xfdc32d82ed095a 0x842ab842900f6)))) (q (q (q (w 0x6be205801d002e 0x6141d2c2731545 0x196c58083a0874f 0x14c41d3867d14da) (w 0xda4205830f035e 0x1cc439380050cce 0x7400b802104a2 0xe9c580867c835f)) (q (w 0x10a432885570a62 0x102c06583f7012a 0x217432d83dd06d2 0x741288731030a) (w 0x6d2065c0170042 0x6d60c8870304ea 0x12fc0da83a50e0d 0x196c25680cb05da))) (q (q (w 0x84393818510ba 0x6bc195801d002e 0x32c00287168197 0x196c0da825c8197) (w 0xda4311885d0cfa 0x32c06280050cce 0x9443988185035e 0xcac00e80170042)) (q (w 0x6be0c284c88197 0x23e447d856d0b25 0x222427d85130a22 0xdec27b81af0cb6) (w 0x14ec3fb855506de 0xda418c872b0e1a 0x741288731000a 0x1c0a0dac0170042))))) (q (q (q (q (w 0xce403081c903b6 0x61411585250756 0xc6427b82dd030e 0x2474287800506d2) (w 0x7412887311112 0x7ca0c3c0170042 0x188441285d3031a 0x14f448683ff072a)) (q (w 0x15545f884bd0a5e 0x24745088221030e 0x1cac38684ad1112 0x1cc400283690632) (w 0x5c010801d04a2 0x1df417f84dc830f 0x14b429e8011142e 0xbb42aa855b066a))) (q (q (w 0x1c8c0d784cb09ee 0x1c340c281b5030e 0x141b483190e56 0x8400e82510e62) (w 0xe545724187802e 0x1df426e83ff0442 0x14bc29d853d0022 0x1c342aa855b0a5a)) (q (w 0x94439883190e56 0x6be00b8021003a 0x61c27183a30ca1 0x13dc26682ed066e) (w 0x1c8c0c28369035e 0x1cc43938319000a 0x1a94065865f04a2 0x6d6010801d002e)))) (q (q (q (w 0x1dc1b784971345 0x14cc328855707fe 0x6d426e84e30a5a 0xcd419b83710306) (w 0x6bc27b84cd05da 0x1cac38681850e46 0x1cc400283690632 0x32c32f818704a2)) (q (w 0x7400b80210e4e 0x2e842c940778d4a 0x13ec310834d11f6 0x1c342ab855506de) (w 0x222400283690e56 0x1cc40c184ad1422 0x5c010801d04a2 0x14f41a641af8632))) (q (q (w 0x1c340c181af0a76 0x1cc42568a110632 0x5c010801d04a2 0x61413b8aa2835f) (w 0x100c1ec857e836b 0xf944978af70b9a 0xb402681b50cfa 0x70c0d78339066a)) (q (w 0x222448e84e90442 0x61c03b84b1095a 0xc64002866706d2 0x94439880cb0cbe) (w 0x5c010872b0e1a 0x1de3528727003a 0x32e17684b90739 0x19d20c3c4e110b9)))))) (q (q (q (q (q (w 0x74010801700ee 0x6160c2818680ef 0x136205ec0dd0179 0xbf20c3c4db1426) (w 0x117c1fb41af8c26 0xf5c23f83e8836b 0x354064844b0b0e 0x72632180d901ba)) (q (w 0x822128c04d0259 0x28d437542098a66 0xf5c5ca83fe84ef 0x6d620481b485ff) (w 0xc3e0978b710261 0x15fa080c10107e5 0x280c11a43698192 0x7e45a84235895a))) (q (q (w 0xb5c14187810396 0xc007823505ba 0x71c50d400f895a 0x14ec33985bf0336) (w 0xc4b085e10b0a 0x280c507419b84fe 0x153425e41c7895a 0x2d0c0e389610336)) (q (w 0x307c20f800f04fe 0x4ac06480b70a72 0xfca007c4ad025e 0x2c020cdc3830986) (w 0x71c41241cb90be 0x1c403480a2838f 0xec421e849e8147 0xa0e0238430846b)))) (q (q (q (w 0x624141842903a1 0x232c12e436f8812 0x4ba1c1c29d03a2 0x621cec06900a2) (w 0x1f4a00cc46708b6 0xb721d0c7cb135e 0x282103c20703fe 0x26fc1f943a38b3e)) (q (w 0xf2454a833f010e 0xe9e2738735080e 0x8f416e82ab00f9 0x16ea03ec7350456) (w 0x15e403e852b0756 0x1f7427383a70f86 0x1d8c13887b7000e 0x10a429a890880fb))) (q (q (w 0x198c55a828b0aae 0x1c29887dd0ec6 0x8ea1d3c1890f6e 0x161c2f281170b36) (w 0xb5c10c85df0bae 0x97406c83b585ba 0xe9c14e8247048a 0x6243c387d90e9a)) (q (w 0xe9e3db80070fba 0xa741218b530be5 0x8741408b328487 0x73416a896905fa) (w 0x9242bd43b996a6 0x92617e86090b0a 0x25243c387d9135a 0xef629b81890f6e))))) (q (q (q (q (w 0x1e40dc8111025d 0x1f641dc822d077a 0x25241218535097e 0x1ea400387dd0a6e) (w 0x6e63c381890f6e 0xc3c3088079130d 0x18545ed43b990e6 0x18240db81110142)) (q (w 0x25a417e824917e6 0xa8c1dc8b53039a 0x252412181b90522 0x13ec27c83a7097e) (w 0x1f740c487870fb2 0x14d43db87a9000e 0x2c7c16741b98a6e 0x175c2c38601016e))) (q (q (w 0xb6c140821d0bbe 0x25240e981cd00de 0x14dc0c487870fb2 0x16141488a188487) (w 0x1f743ec84ff0cba 0x6e43db87a9000e 0x28418884028493 0xc141e684e10222)) (q (w 0x176c14e87990bb2 0xdc44e0855707be 0x1a74124837b06ee 0x1f641218239045a) (w 0x14c43db80070fba 0x1ea40dc87cb0a6e 0xecc3f94249840e 0x161c3008117059e)))) (q (q (q (w 0xb5c10c85df0bae 0x3641bd820705ba 0x91c122825d03a2 0x1d340d28763053a) (w 0x1f640dc87cb0492 0x1c3ee81890f0e 0x4aa0dcc7b70f52 0x176c2ec8111016e)) (q (w 0x2ad43a68243045a 0xa8c3b186df020e 0x233414582a10522 0x1f6429881b90aaa) (w 0x1edc3d480070fba 0x2d4c5748798816f 0x1b7c0838ab50e9a 0x236c3b1828b0546))) (q (q (w 0x6e600387dd0312 0xb6c304821d0b09 0x2d4c0e684c105fa 0x6e43e5896913b2) (w 0xa843ec85530852 0x41c55a874d0522 0x1d8c14582a30dbe 0x1f740c480b711b6)) (q (w 0x6e63d487b7000e 0x28d43e1845f09d5 0x8742eb8601059e 0x2d4c0e6879905b6) (w 0x25ec3a681890fb2 0x2ad40dc852d0a9e 0xa4415186df020e 0x236c3b1828b0542))))))) (q (q (q (q (q (q (w 0x1c3ee8189016e 0x6e616e87a90f6e 0x90e33188c31569 0x9042c381750745) (w 0x1cc10e869d0bbe 0x74c0e6806100ce 0x6a410887cb12d2 0x1e643db87870fb2)) (q (w 0x1ce0c4874d16a6 0xb42120c45f1481 0x1f0c1488551146a 0x1f64120820705ba) (w 0xb6c0e6821d0f0e 0x6243a68b530f32 0x73600387dd0486 0x81c16e829100e5))) (q (q (w 0x1b7c12182db039a 0x1edc00387dd10da 0x6e443686df020e 0x62405b88db0ec6) (w 0x1edc3d480070fba 0x12b41848b7480e7 0x1d340d287cb0fa6 0x2dc46d87630f0e)) (q (w 0x1ea400387dd0312 0x1f4a0dcc7990f6e 0x73c1ce830f026a 0x1e1c3cc81b900f2) (w 0x1f740c480b711b6 0x6e63db87a9000e 0x13e417782970dfd 0xa7c1c787cb001e)))) (q (q (q (w 0x258c05083d90806 0x19c03786030256 0x8e434e83cd1132 0x2dc46d87870fb2) (w 0x6e419580730312 0x1edc3d480070fba 0xbb403e400f82a2 0x3c3a681a50742)) (q (w 0x2dc46d87630372 0x1ea400387dd0312 0x3e27b81510f6e 0x117c0ba84070945) (w 0x2841e687c308da 0x1bc4b18799055e 0x224c58f806700f2 0x1d3411c869d0dfe))) (q (q (w 0x2dc46d87870fb2 0x1ea400387dd0312 0x1f60a880730f6e 0x6943e589cb0fa5) (w 0x236c3b1800f00fa 0x1c3ee8189016e 0xed2007c7b70f52 0x70c0d287cb0e0a)) (q (w 0x1f63ee87870fb2 0x1d34033871910e5 0x2c7c01480c700fa 0x1f6408a889313f6) (w 0x19e3ee82a30f0e 0x1bfa03ec2a91585 0x1cc00786df00ce 0x62405b88db0ec6))))) (q (q (q (q (w 0x1ea43db80070fba 0xecc18f83fe801f 0xdec21a85df104a 0x15542ab87d303fe) (w 0x1e1c3ec85310a6e 0x213c03e866e80cf 0x1d8c0d081a316b6 0x1bfc4fd806711b6)) (q (w 0x1afc0c482750496 0x86415f8151001e 0x1f7415182dd05ae 0x19e3db87a9000e) (w 0x624062825d02a9 0x2143374073801e 0x1f631386550c52 0x1a740bb80910165))) (q (q (w 0x24ac16e822b0472 0x1f63a683c900fa 0x127c23a83711349 0x8e429e855b0fde) (w 0x1f0c22082dd0aae 0x1e1c3ec832b00fa 0x1c3ee82a30e9a 0x27041c5882480fb)) (q (w 0x127c1b085070fde 0xe2c1ff40b78882 0x31e1b883bb0712 0x12c419c892b127d) (w 0x199441284ff062a 0x18404f41558bc2 0x1f2c19d81ab0352 0x5541b58a1106ee)))) (q (q (q (w 0x1d8c4398635018e 0x27042ad852d0a7a 0x1f642ab81d10562 0x8b411581890f0e) (w 0x1d3411c869d0466 0x1061088040813f 0x1840e78157066d 0xfdc17680410166)) (q (w 0x27c2148449086a 0x1f0c2048177079e 0x8cc34e8073016e 0xb741158239045a) (w 0x19c3a6807d0f32 0x1e1c3ec81510546 0x3c35f87dd0312 0x1063d487b7000e))) (q (q (w 0x10a422f850b0f85 0x30409b8b9c80cf 0x59c0b183f10516 0x19bc0b880fd00ce) (w 0x73c0d9803d0102 0x23c3a680610312 0x3cc0b080c280e7 0x14aa03ec1370266)) (q (w 0x117c26285790156 0x1f41f88a070336 0x8ac039892b007e 0x2043a6866f03a6) (w 0x1c0c4808f0122 0xf403080fd0f6e 0x18454f874c80e7 0x541c1876280fb)))))) (q (q (q (q (q (w 0x2061db85ba802b 0x54204809f8f86 0x75404187990cde 0x1cc34e807d012a) (w 0x1c3ee8189007a 0x213c09d40158f6e 0x1f0c2048173007b 0x2ea039c0fd0102)) (q (w 0x8440b280c104ea 0x3f43ff81b1041e 0x1e6403386270816 0xe82039c01500e6) (w 0x3f403d815b05da 0x3f40b986e080f7 0x19c03d8799013e 0x19e0c480730cde))) (q (q (w 0x8dc11887cf04b9 0x236c16e8245048e 0x9c0d18763053a 0x1f740c487d900ce) (w 0x1edc003800f0d7e 0x19e02086df0f52 0x16945538aff07a9 0xb5c12e89f30432)) (q (w 0x14c429b8245048e 0xdbc3e188db05ba 0x69c3b187cb053a 0x6243ec80270346) (w 0x1ea43db80070fba 0x9e020800f0d7e 0x9c42782750271 0x3f4033869d02e2)))) (q (q (q (w 0x1afc02086df002a 0xf2013c7a9001e 0xfa01ec0fd0812 0x3f4427813904e6) (w 0x83c12f82ba807f 0xfc0b181670512 0x5b407e884f0272 0xf63db803d0f86)) (q (w 0x282c150842d1679 0x27ec51a8a3f15ce 0x1bfc553869d11c6 0x1f640b981710f86) (w 0x28d201fc7b70f0e 0x11e02386ff10f2 0x1f0c204845f0505 0x1d3401f803d008e))) (q (q (w 0x1b7c07e8015004e 0x3c35f87dd0082 0x3e3d487b7000e 0x40200ac36d0601) (w 0x116c1f84027860e 0xfe07e81b4807b 0x11aa020c45f07e1 0x222023c35d06ca)) (q (w 0x19e04683c101f2 0x2822009c0130215 0x1602039c92302d6 0x21ba03dc07100d2) (w 0x3bc521407d8456 0x15ca040c39b0406 0x11742b040898402 0x27e13c8b48811b))))) (q (q (q (q (w 0x2bd2009c01b0025 0x6e25689c705a6 0x60a055c0d906d1 0x82c11240b38712) (w 0x35436940b7850e 0xb417e40bb8d62 0xffc29981f2805b 0x44c0a440c1880a)) (q (w 0x4bc11980c3821e 0x1612063c2d705ba 0x1132077c2c50582 0x1da2079c453069e) (w 0x1ea207cc783000e 0x247c3a64101800a 0x8b41ea41338dca 0x1abc00286b0826f))) (q (q (w 0x52618684c68273 0x86c1ca841510d5 0x260416a85730ae2 0x14ec466837b0a92) (w 0x20920aac29d0fee 0xb5c2ad821906e2 0x55e4de89c105ba 0x16020adc0070a39)) (q (w 0x21a20b0c68717b2 0x1fdc2aa80cf06f6 0x14ec2ab84150a76 0x33e49187e3072a) (w 0x58e48d8a9d0ff5 0x126c24e842d1581 0x7fc2aa416595ce 0x2b420b3c2a105aa)))) (q (q (q (w 0x5ae008888506e2 0x7b20b6c4ef0709 0x152c2d041758192 0x66e0f782f08307) (w 0x2bea051c0790145 0x2614147419b8336 0x31e03c80c68343 0x55a004c2e10011)) (q (w 0x10542ab4157930a 0x143cf41a38a7a 0x1400387a0834f 0xe3c5e741a98f5e) (w 0xe341c58a088357 0x1d2c003873e8363 0x87411184de836b 0xce400a83368373))) (q (q (w 0x70e1598a94802b 0x29220e6c45f0209 0x7ec16b41cf88aa 0x116c57441d385b6) (w 0x7b60928c0c83ab 0x7b45ad828b01cd 0x28ec5a240e78fba 0x1ed20f6c31908ee)) (q (w 0x39c0f7c7a7000a 0x4bc029864e81cf 0xe241ad89a30e12 0x22843808b7712e6) (w 0x1ec43b6807905e6 0x12c405e87570132 0x35c42486d28403 0x1eac10087b50b06)))))))) (q (q (q (q (q (q (w 0x12c405e87570132 0x4ac3158130817b 0x13ec5a18b5881af 0x24e23b80928403) (w 0x17c403d85970671 0x82e28b86690cd6 0x1882107c5ef126d 0x11bc02f4211887a)) (q (w 0x87623a837280bf 0xba111c20716b1 0xd6a017c757042a 0x55c24f42158166) (w 0x89622082a302af 0x137a017c02f0ec5 0x6e416d82170436 0x906014814c8473))) (q (q (w 0x10f424c83710aa5 0x45405082408487 0x1012120c4790fd2 0x2a9c2be4249822a) (w 0x97e2bb88448497 0x2b9c24e81fb0efd 0x4fc4c8884312ee 0x4fe16482db0ed6)) (q (w 0x57e22b846102bd 0x255a0fdc3751151 0x28044b1428381ee 0x69e00381a6850f) (w 0x217a144c327067d 0xa3e44582a70882 0xe24027824105b1 0x29343f4849d15ce)))) (q (q (q (w 0xa6014812f08f2 0x1eda120c2a716b1 0x14368429f8202 0x15c13742a98da6) (w 0x143d0405780b2 0x972157c7af00b3 0xa945ac82b3840a 0xb3e07386bc8577)) (q (w 0x1142168c42915d1 0xd043d542d595ce 0xbbe0d387ac85b3 0x272c4d783770059) (w 0xbc621e8b60805b 0x1faa17ec0d916d9 0x13542d54309851a 0x46c378430d872e))) (q (q (w 0x2332188c7b7061f 0xa7412b83278a62 0xd0648f86f48677 0x9621a7c2a10bc1) (w 0x10a40e54327864e 0x8b40b241eb83d6 0x11e44fd82dd0466 0xd9614e81ea82cb)) (q (w 0x1bc204cc099005d 0xf240e143698ed6 0xdae14583688387 0xba1b7c0050de1) (w 0x21fc46643759276 0xe1623486d28707 0xa21c4c2a30da5 0x4b2014c0a1022a))))) (q (q (q (q (w 0x177a1c6c07101b2 0x11f409f439b8e32 0x88e1118ba0827f 0xa20dac0050369) (w 0x41c017402988f2 0x3ee07d802e820f 0x9621d0c29d11a1 0xb7410c84b70452)) (q (w 0x10b424d422985ae 0xe9e5be88248747 0xede3ea80070f45 0x9521dcc0d5096d) (w 0x81c16e88cd03f2 0x9840ef42558532 0x9a401741db83b6 0x99e133802e84c3))) (q (q (w 0xba081c103005d 0x934085426984d6 0x3de07b802e8217 0xba084c109005d) (w 0x9cc017426b84e2 0x9ce156802e84e3 0x6b20d2c1a5005d 0xad401741ad849a)) (q (w 0x996132802e855b 0xba15ac911005d 0x1744017420d841a 0xaae155802e8777) (w 0xba1deca5f005d 0x2a8c01743c18c46 0xf46607802e878f 0x6021e9c60b005d)))) (q (q (q (w 0x67c0174181849a 0xf8e5ad802e833f 0xba1f3c491005d 0x93400943e9940e) (w 0x436086802e8027 0xba073c0e7005d 0xb3c017424d874a 0xa0e141802e859f)) (q (w 0xba1d2c96d005d 0x36c12e402f83b6 0x1c21940db81ca 0x76e1b786ee81cb) (w 0xd3a020c4090081 0xa9c468434f8522 0x2d640d1839086df 0xa2c56c43ed8fee))) (q (q (w 0xda61b487b687e3 0xa7414d83850f69 0xfe61bd84fe870b 0x199414e8557119a) (w 0xff64f8882487f7 0x101627281a5099d 0x56627081590691 0x103e16b82c90f6d)) (q (w 0x40c207828b04cd 0x15dc48544158de2 0xe243da824b0f56 0x1e6c13380fb0da6) (w 0x1eaa07dc28b082a 0x3ec207424b827e 0x6441fc40fb8de2 0xfe60f38b6f1732)))))) (q (q (q (q (q (w 0xbaa1f0c0fd07c1 0xd261a4833f010a 0x127c0bd836f0da9 0x12c4042801f08b2) (w 0x3141f083dd0656 0xe041d5842914da 0xd241df83c90572 0x614313802709c2)) (q (w 0x216182840b056a 0xd1423580950301 0xf2404282eb06ce 0x9c27083490702) (w 0x102c15a83e10572 0x9e18281850c4e 0x21623585030291 0x1b4c3da828f0d61))) (q (q (w 0x127c09886b28293 0xeac030802702f7 0xcfc53680c50792 0x10a42708305068a) (w 0x11e02383288303 0xa3e24a8181000e 0xa3c05d88570d61 0x10a42708027060a)) (q (w 0xad622e82d8851f 0xa3c15a80470301 0x29b406288b0808f 0x29b2023c0470c52) (w 0x314199403b8076 0x11c53686bd0303 0x13840138305056a 0x10a44684047851e)))) (q (q (q (w 0x29b2147c2a701aa 0xfbc01380470026 0xefc1444013860a 0x215c33d401f803e) (w 0x29b406280f50cf2 0x7c22f8429004e 0x4c523846708b6 0x562023c30509c2)) (q (w 0x291c22d80470076 0x29b2009c3050026 0x21201dc013020e 0xd8c19f83ef0792) (w 0x13840c282eb06be 0xec182801307d2 0x7c1e281468077 0x4c0cf83050076))) (q (q (w 0x127c359401f89c2 0x1a5c38487428077 0x9c1d5803b093e 0x10a453680c5039e) (w 0x67c1b38147079a 0xfbc1f4818509c2 0xee00f83050026 0xec2028521005d)) (q (w 0xd9c0a3805b00ba 0x29b41f48185033e 0xc142708013003e 0x1841d5817a805f) (w 0x73c013802f068a 0xfbc2148a6d018a 0x67c00f8367028e 0x138400983e9030a))))) (q (w 0x41c0ea4013860a 0xbe20886b0803f 0x1a6c01dc7090e95 0xc1457480c50666) (w 0x127c017842909c2 0xbe01383ab079a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,16980287575),(4,2028456387322249126339890320187400),(6,25388475337674377253666820),(7,11073994836),(8,51132458672198),(9,125908578640073),(10,97926681115942210632744964),(12,995412629462950021),(13,17614360282423148789742580149585592324),(15,8449595191188847304756),(17,1139534415078359193),(18,702641815212294172),(19,125908377215129),(20,37782843009597785577349145),(22,97926791872973894003752969),(23,623990998662258934303993634869),(24,900789750301523993),(28,515044718053547161499015979150),(29,9297915686058411065361),(30,986407079945412756),(31,1013427027301343385),(32,1013427024684064916),(34,32038674262801896899411984),(43,104465953792135),(44,14227914839),(47,53332421566534),(51,534852666298923245296348700805),(53,88255274419400942389723140),(57,572025879535018007),(59,1335320),(61,14647043593583743614985),(62,11879309343),(63,463922444504342535),(64,20605123272948882091086834266888806466),(68,13503588686185123004494),(70,1153060607929000124),(73,572025878663061551),(75,4612140924325849178129),(76,8412152194057900466201),(77,270245116378251269),(78,572025878663061566),(79,21104029996757697347177748377106882606),(80,51682885181459),(81,31133455808768452505837577),(82,14462711280079942778886),(83,3726683693039764267029),(84,131398552559686),(85,14499438108649850052614),(86,46732801359901),(87,101166210342935),(88,454903699236659205),(89,56630687965263),(91,105016045478050),(92,69827176136751),(93,702645110525304853),(94,3726629659191426752537),(95,684616970737999896),(96,10847149437785721061416),(97,262463237929012188375112933380),(99,262465353659949041510424715268),(101,534854477731978009061391564837),(103,38388006936220543708807228),(104,7181492294),(107,15089828501748629839892),(109,46733271146501),(112,1008876143908749399),(114,16979255326),(115,138548733771828),(118,463924642386616327),(119,1751958533391613983),(121,12839492374438441811996),(123,117107988783156),(124,68175560081475),(125,1031425480005959732),(127,32947139744644019507281964),(128,14228111447),(129,117108257234996),(130,8117540287063193264261),(131,117108525670452),(132,117107988668468),(133,5756068780064155664437),(134,1031441425005322292),(140,4462664967282427803512542579458180),(141,69827377405983),(142,262463237855234218180017823750),(153,92367366053928),(154,3800421132488487018521),(155,311992928758686605954488016926),(156,14228324376),(159,572015433302425631),(161,65289853400915678338285701),(162,9445746386167710089369),(164,9297861658260877787189),(166,262474421489161483201370275844),(167,1134992876527591455),(169,4161134609),(170,4686036000755170132021),(171,37782510945688110338949180),(173,1139480530552258585),(174,69826370846779),(175,1139534415615606870),(176,119989097627480888392753170),(177,13503584172140067930182),(178,2535563673064448491534328682323999),(179,68727664525357),(180,454903698095841285),(181,572025877320769606),(182,4095636594410358423596),(183,572013783363952671),(186,29139474259987),(188,1134992876528173109),(190,14831853648),(191,1153049061915222125),(192,8560320682278039560245),(193,14647138180724011819012),(194,125908377215139),(195,98531513046213137300832328),(199,88859811116179601865359365),(205,2150158271677774314972788484948017),(206,10773348923201055662084),(208,217711691661358),(209,68725852823612),(210,125905424130100),(211,139103522553943),(212,2072678),(213,69827377619015),(214,774711505958502453),(215,15052921508301967499268),(216,69827377635407),(218,92367298945064),(220,56629546967087),(221,1324083581899038726),(222,1139536614907257008),(225,633895426113660070443569381512),(227,2150190464163867563800249042944044),(228,67294743390343628106073905321132367893),(229,4612140932571314167849),(230,8302007727800288780421),(232,563000534983155748),(233,507949),(237,1736734),(242,14905541226988002680863),(244,88255274414892394825711620),(245,65289853135170858488602665),(246,6788973832909150150729),(247,16913170556),(248,314473646016437503046470615084),(249,10847149439983603220503),(250,1806001728584532012),(251,102266259734690),(253,68727664648261),(256,572025878931587117),(257,486445391383535689),(259,892973),(260,77380587354569825738973252),(261,171520758116752772064172798264754435203090),(262,1153060604707446836),(263,2150158272584468679683760567369732),(264,1002769214664167623753611198530),(265,69275071225876),(266,1010191112391524742975638306882),(270,53332153065545),(271,495452590235639891),(273,14905541237436584550460),(274,4612122917074501124125),(276,262470492037476332793326116884),(279,562979093835259945),(282,68725986926665),(284,6912786479),(287,954843394345042007),(288,572025879400980509),(289,563017030140936269),(292,423386198426509337),(293,8264713360454443352095),(294,117108995465268),(295,139103590588617),(296,175654130839355399),(297,572017632728301606),(298,8389042221),(303,9335124485567065891024),(304,101166076821556),(305,119860996194508),(306,103366442385460),(307,103366442254388),(308,103365100077108),(309,12416524340),(310,8388976681),(312,12416393268),(313,139100906020916),(315,5387052824447534465111),(316,69825297096763),(317,1139534414273028249),(318,32039670540121858879045636),(321,9298118361792853803060),(322,2576175536713622981926657091674158),(323,1703885830509474444964259659137030),(327,995364240682623001),(331,50033617788953),(335,1736830),(340,14228357148),(341,7859141733400089698356),(342,139100905775156),(343,1736806),(344,68725651431484),(345,490925348289355796),(346,139103053717600),(347,463926291520200745),(349,572025875709927444),(350,1010196854899879905402200621122),(359,138546787024920),(360,1031441426146295901),(361,463926293533237255),(362,20605184110272963916698432820180697116),(364,16980377696),(367,80273342496835),(372,887298196832829572),(373,896305396087570564),(375,16980410468),(376,2576175538225075449395465035399212),(382,2150158270771006118239077379776518),(383,563009333156831302),(384,11953940565911115702276),(385,8560262144832491298952),(388,46733204037657),(390,1819524075560017961),(391,69827377676341),(392,8389312565),(397,954832948380229716),(401,12027664488512367419398),(402,12027736546106405347334),(403,563009331076177940),(406,69825498636367),(409,8560320682276428357652),(413,68726724927524),(416,1026890542418264151),(422,2555838656236901012812690897838146),(423,1842040974185308206),(424,463926289976598566),(426,89618721513559),(428,129757741752521),(429,15053020595190753755202),(431,923326993851793540),(432,53331481927709),(433,932334193106534532),(434,7969952775289411379241),(435,986377388634980484),(436,704572),(437,12684615766),(441,53332622827593),(442,56826302378620841930293300),(444,3020234781),(446,563000536124137532),(449,563009333827641380),(450,995412621409099829),(452,85770296279101),(454,328791911534084101),(456,2211045119104011747347490360803356),(457,1134990677303287831),(459,8523210793),(460,38387453479846891496267846),(461,2150098843603384418175927833501702),(462,40134791864327),(463,97926681115946059326627910),(464,68725651185684),(465,68725987065947),(466,990910679572783156),(467,2535568627544799430176282276905004),(470,144296340892054186415794374466761719857218),(473,122407650373614628820762655),(474,17614035677211874224287235609704153092),(475,68176902283348),(476,29140078272537),(477,1139514621251829812),(478,1013430876732858420),(480,689132665597231156),(483,959367886706778164),(485,37480722140568683440119854),(488,139098758258740),(489,125906699231284),(490,38085074311363110877102110),(493,2150158273189152981948456065581074),(495,360328106927792153),(497,959370087072210996),(498,262473816140686350512724017158),(499,990909029164458036),(502,21104029996758301994582019126065594396),(504,121508719485053),(508,13429792686745225437225),(509,15053106181177336045612),(510,21103969149529793086522174809884180524),(514,8707894637619649519668),(528,269902968788186869195566759980),(531,15089733919008555704326),(533,1139529467276009619),(540,14905446626656480796713),(541,130303201681506),(573,572024229798355023),(576,1139534415614607388),(583,1819512527667970077),(585,1008889887938314327),(594,454903698095767557),(596,9445746397714729664665),(597,10847149437785721085992),(599,32989308690452),(603,3557138452),(618,1819512527668027438),(629,8449622216635707891860),(634,29139809837073),(638,238717171281338376),(639,1639370194458083372),(640,1639378441399271468),(643,53332421566493),(646,77380550686333686760734924),(650,1648378493358686254),(651,1648386740299874350),(652,40134926172177),(675,391853304252145685),(684,725163654659670032),(701,1751936540138848260),(704,1787965337157812228),(705,40134926082068),(706,1751958533056086060),(707,1823994134176776196),(708,3318039),(709,1842008532686258180),(710,12064648055249806393410),(711,9445795938959898312873),(714,252559716803036370987714134020),(716,37480722203628425615786028),(722,25388475337673277540712452),(723,3252501),(724,680100174420918345),(726,3350805),(728,3252503),(731,454888304127713285),(736,3219749),(737,3252517),(740,3350821),(743,3252519),(746,3350823),(747,1769972931565568044),(748,1787960941393371154),(749,1783483730447679532),(751,1819512527466643500),(752,1842030525603495980),(755,1176501089039917271056484411686916),(759,14352044320389790793794),(761,250089278182088114108220383238),(762,32040297616812779986280454),(764,119988322751631005344481284),(766,55528894341140),(771,80273342496875),(774,3252549),(776,3318085),(780,3252551),(782,3318087),(784,14942340130748496445506),(786,14610298737421724516418),(792,10847149441632870662150),(795,68727664844845),(800,1819524075560075308),(813,1026900988382969956),(815,900800198816596040),(819,954843394345042004),(822,1134987379439861884),(823,80273342496894),(826,80273342496854),(827,80273342496870),(828,684627416702812184),(829,1008886589873487968),(833,5608467797629437927444),(835,22541934731269),(836,29139809804293),(853,454900949786730537),(861,981897982155882520),(885,80273342496798),(893,67627347927078),(900,22541666254865),(901,2150098844208105591415719610859524),(903,2150098844208105591415721020260358),(904,55531042119757),(921,463893304023654407),(947,69826371084375),(949,8523317279),(951,3557163037),(957,69822545387549),(958,495452590436966473),(960,2048766033420227578026672261546020),(985,391835709247488007),(1005,68725986926609),(1007,463922444504809545),(1009,69827377741886),(1014,463922444504735766),(1015,68725987065885),(1016,40133852315665),(1017,51682885394454),(1019,69827377725500),(1024,8523849787),(1026,977365238222061640),(1027,454910296507842580),(1029,140754468700221),(1042,262470492037476332793191841836),(1049,101715093651496),(1050,15089571773478917521414),(1051,47833453633555),(1057,69825498669118),(1059,382843355748802580),(1064,29140413816852),(1070,1044961021927170212),(1072,572010484829143110),(1074,69825498677335),(1077,274854729019115366590001463342),(1078,8389001245),(1079,8523218975),(1081,1819512527466668073),(1090,69827377856604),(1091,463918595274121235),(1092,495452590638293065),(1096,8389042224),(1097,47830836387848),(1098,391853302507364377),(1102,360328107062009881),(1104,328801260268757017),(1110,563003285439946777),(1114,8117526740522062389318),(1118,8389115933),(1122,16912310325),(1126,68727664902197),(1128,563000534983155732),(1129,572010484829044787),(1130,3726571094801937383449),(1134,69827176357919),(1137,4026867729),(1144,4685936913317500280857),(1145,495452589698629654),(1148,2576128491365168170659189658861612),(1149,314470321470415540720478142508),(1151,65289410679057909577621637),(1155,9445872479804813099076),(1157,140754468774076),(1158,463918595878494230),(1159,69824827088921),(1165,56631627399206),(1166,463926292795432998),(1167,69827377684511),(1168,1139534415280119956),(1169,69827377872958),(1170,68722228437009),(1172,572025877991768095),(1175,1324083581899038729),(1182,2150190453584585897409895756611588),(1184,4685968450061643268132),(1186,572018182081609791),(1187,25390246441303524520296454),(1188,391858250309730311),(1189,25994340227052891329839108),(1191,25841275027464),(1192,69825498669085),(1196,46731324760083),(1199,8523218991),(1200,307041168527758110209454997532),(1204,454889953395154949),(1209,3726625152843020312601),(1212,14647097636780345909273),(1214,391853304319385607),(1215,117111142457365),(1216,16912310332),(1221,68725651243067),(1222,69827176046639),(1225,77379960255384546129690686),(1231,128108407095337),(1232,486444287844851717),(1233,262472305868950137102397882384),(1234,262470492148165809933201719312),(1235,52230829105175),(1239,56631627382820),(1241,32038858743756181790359570),(1243,138546787393631),(1250,56631425687559),(1252,46731995848709),(1253,59380540940324),(1256,56631426293839),(1258,59380540940356),(1264,8523702366),(1267,8523595835),(1268,56631627014151),(1269,122408425186410819356295234),(1272,69827176439887),(1274,119688342092277903713206338),(1275,37782953708079925550268453),(1276,207993875794555024665588318212),(1277,8389091359),(1280,22542538678277),(1284,69827377872990),(1288,563005485335814217),(1291,56631426162767),(1297,12684615711),(1310,55615273738274249043009609),(1311,53332153073695),(1316,1031448024491663561),(1317,9445795942809799827632),(1318,68725987041367),(1322,4161085457),(1323,10847144905045612494854),(1329,69825498636355),(1330,8389115957),(1331,75321446023236),(1332,5839020054),(1333,55529833930793),(1334,1031443076219478164),(1336,1139540462392541341),(1337,8707908163812835532964),(1339,67),(1341,7969952814319322701874),(1343,14314894102872073764880),(1347,69827377520690),(1348,68726725247029),(1355,4161183773),(1362,51131451678741),(1363,794719),(1372,9297861653862831333392),(1375,10847149439983603220486),(1378,563017029805056045),(1379,563000534513369133),(1383,1008926177124515936),(1387,2576128491667288936085707345477676),(1390,572025879535558743),(1395,6510329933),(1396,1031445275242733716),(1408,454896551270432809),(1409,1026913079789002789),(1413,2028404386586195586886435954900998),(1414,32038674249289998237229062),(1419,454892702778335252),(1423,47830836387860),(1431,990909029500002437),(1432,572004986935042073),(1435,7969822190145161552008),(1436,382835107062530056),(1440,10773132750418941878293),(1442,4685936917166730846270),(1443,2150190453584401461496005454520324),(1449,328789163828871193),(1452,69827377856572),(1458,463922444504735795),(1460,454910297112125460),(1461,88255311515560969450618884),(1463,68723436593188),(1464,207994783005536658841307095046),(1465,3726625148993857298457),(1468,572013783632502857),(1471,55528357437448),(1474,454917444138770437),(1476,53331481927688),(1478,12130544221903226470881691335905116169),(1483,15089828501747556081668),(1484,68726724976693),(1488,1819524075560099884),(1499,549493036112388155),(1500,1012666085185398941849200246788),(1504,120897083408414749952999442),(1510,441403896880578610),(1512,572025877991931983),(1516,47831507476487),(1531,8523661375),(1535,8389484597),(1552,1013398437112299536),(1555,29140078370836),(1567,1139536613296603300),(1568,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744255 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e34f87090d8d 0x11c220803b059d 0xfd406281071572 0xc1424f8429005e) (w 0xbe1e683ab004e 0xc140178503098d 0x314168402f89c2 0xee14e833303a2)) (q (w 0x6940c4830509c2 0xc1401d4047805e 0x5f40c08ae88077 0x133c29081e104d6) (w 0xcf41d584e1008e 0xbe0098305005e 0xeac24e824f136d 0x116c36a402f805e))) (q (q (w 0x1acc06280d515d2 0xc14023c333004e 0xb643e08acf09c2 0x101c1e283bf005e) (w 0x9ac0f0405b8026 0x16c0d284050a42 0x4c19e84e1060a 0x249400f86d480b7)) (q (w 0x1f041e68697159e 0xefc017874305b2 0x11c0098407078a 0x1f0456784e1060a) (w 0xf141df802f05b2 0x7e02d8013080e 0x1f0c3d580270925 0x972017c013080e)))) (q (q (q (w 0x11a40c483850176 0x9c1828c3f000e 0x16e43287b4808f 0x10a41ee800f110a) (w 0xd6427b802f008e 0x2822023c4e110ba 0x13dc291850f154e 0x10a402d8429110a)) (q (w 0x13dc145855a80b7 0x3c3ee84cf04d2 0x16e2bc842900b6 0x1ec402ec13f0de1) (w 0x16c61f8007001e 0x7c20383dd14ee 0x11c00983eb005e 0x19e2009c30509c2))) (q (q (w 0x1fbc34f40478262 0x234c12d405b8d7a 0x2ee0a48313010b 0xd0c030813100b5) (w 0x3d40a484770176 0x624062801f004e 0xbc1ee800f0a06 0x138442e8305098e)) (q (w 0xd0c030804680b7 0x9c0c2805b05d6 0x10c18280c5003e 0x1ed2023c4e110ba) (w 0xd0c18980850076 0x14140d68047010e 0x624021800f0a06 0xc141ee885d098e))))) (q (q (q (q (w 0x314017801f09c2 0x2ba200fc01315d2 0x243c3ee40138026 0x9c35e87b50dfa) (w 0x11dc23d809e8077 0xe2436d86d90126 0x2d642168441087a 0x3c27b853b110a)) (q (w 0xc1427083dd098e 0xbc53b8013020e 0x132c127803b003e 0xc9a009c4e1060a) (w 0x2f64213401f853a 0x88c16b402f81ae 0x1d0409981b48077 0x7fc40083fc8087))) (q (q (w 0x2e416e843d085a 0x14ec14e87f7119a 0x16e23883a2808f 0x127c112838b0fdd) (w 0x21622085570a7a 0x12ba02ac0551619 0x85c37d4087851a 0x144c491409f931a)) (q (w 0x35e2988ac68177 0xbcc1ba8209120d 0x4ce2c581ae81eb 0xe620a3c0bf0d79) (w 0x5260d88511090a 0x1afa0acc6371741 0x1c09c4147828e 0x10a09cc6b1028e)))) (q (q (q (w 0x143db414787a6 0x5f645687a882f7 0x60634980050d29 0x1eda0c2c0531295) (w 0x3ea0cfc6f11446 0x67c48540fb84e2 0x9fc5db41ad8aee 0x21bc169801b04fa)) (q (w 0x1db43d889590ed6 0xea401c41af895a 0x1ac40bb84a904f6 0x29540c68695035e) (w 0xbec17c84e70086 0x80c25e89d50f1a 0xe1c1ae84f70a12 0x15dc1e1807d0592))) (q (q (w 0x6b43d681a9095a 0x1db4040878c8073 0x18740f24081895a 0xcac2c781870086) (w 0x14bc2a085430102 0xe429389930a1e 0xb241c385490f62 0x12b42bb83c300fa)) (q (w 0xe60d687ad0352 0x15040c382f90b19 0x13dc2b8820313aa 0xe4294852b0a1e) (w 0xb2403e81a9095a 0x1eb42bb876d0f62 0xe61e18387035a 0x2c0c0a28b690f19)))))) (q (q (q (q (q (w 0xa6c056825d0a6e 0x8c3cd80e30f5a 0x1b4a03ec1ad0aee 0x1bc40b987b70ef6) (w 0x125415a8023077a 0x9c414580f48047 0x1b4c378877b0ed6 0x67c07a408182e6)) (q (w 0x8c3cd857704e2 0x2b63c681ad0f5a 0x6a2071c4630ab9 0x1b4c07184f70406) (w 0x1edc04080ad00fa 0x1e34011879b0aee 0xda2011c1ad0f5a 0x1f62bb815f1016))) (q (q (w 0x1e6c15a877b0779 0x1edc03e86f10072 0x1254011827b0da6 0xd3c4c6895e8047) (w 0x16c310835b0076 0x10a01cc53b0fb6 0x694021403b83c2 0x2060d888b480fb)) (q (w 0x102041c0830085 0x774021404181fa 0x38e0c88382815b 0x1c2a07ac39502d9) (w 0x12c16b83b90432 0xa6c098812b05ba 0xcc006414581aa 0x57e20381cc801b)))) (q (q (q (w 0x275205ec0bd0f19 0xfb20c6c4f903f6 0x1f8c2898511050a 0x2020cfc53b0ae2) (w 0x3943784081862a 0x138412f40e58dfa 0x34c06341a58792 0x25e42ed40d38b06)) (q (w 0x1e8c09f86ee835f 0x1e5409f86ec8363 0xba41aa8674836b 0x7340038730839b) (w 0x8fc17486750cde 0x68c1d141cd8cea 0x27c402d88f88347 0x73e003867480b7))) (q (q (w 0x199c0eac0050ce9 0x73e33681cf03bb 0x3e20f0c4e70085 0x141db40f9800a) (w 0x3fe27680fe83cb 0x10820fdc4ef10d5 0xb84107420389da 0x27e10d809e8413)) (q (w 0x52205cc53b0171 0x12b41694149863e 0x85e2718042841f 0x10a10dc4e50085) (w 0x23c0214223847a 0x25604a8042811f 0x10a045c08b0085 0x9ac021422584ea))))) (q (q (q (q (w 0x6fe0df8042847b 0x10a0e0c1c10085 0x75c02141d983b2 0x10e0ef804283af) (w 0x132a0efc4ef0415 0x7841a2420b80fa 0x85c265423f812a 0x97e0928076849f)) (q (w 0x1692134c4f70675 0x9dc33a426b8882 0x7444bf825c84eb 0x131c0c4826884ef) (w 0x73c0e68217049e 0x89451e8674849f 0x9a60e786770cde 0x8ea11fc40b047d))) (q (q (w 0x60c2f183b3012e 0x9542ef85db0b0a 0x22f416282c105ba 0xb7c0b486750dd6) (w 0xa9c127865b0c0e 0x19ec0e7803f004a 0xbac11f865f04d2 0x19ea01fc25f039a)) (q (w 0x102401a894904d6 0x72c12e8537048e 0x64458081eb0d56 0x25e1ee8125039e) (w 0x13dc544897f003d 0x196c13b8189099a 0x73c0e6829d012e 0xf8a01fc675007e)))) (q (q (q (w 0x10a413a409784e2 0xfcc20483e70cf6 0xfe0e6803f0206 0x98a0b4c2170415) (w 0xd8c1b3835f007e 0xfda01fc12500ee 0x73c0858025051e 0x9601f8679039a)) (q (w 0xfdc0628b1f0dd5 0x19e40e6802508be 0x1a0a012c675007e 0x55203bc675007e) (w 0x2d641bd8ba1033e 0x131a085c29d0fee 0x7fc32d8b53042e 0x7240858637040a))) (q (q (w 0x1fdc5ac84f706f6 0x35414e866f0a76 0x73430382df00ee 0x197c24a83dd039e) (w 0x9401f8679080e 0x14dc4a440258cea 0x68203bc2570be6 0x161c2c0887307f2)) (q (w 0x1a24332870f0192 0x42e14e802f17b2 0x181c16f80470cdd 0x774012867b039e) (w 0x1164c68044804b 0x58c1eb8bb90ce5 0x58e4438319069a 0x268c1ad8b970fe1))))))) (q (q (q (q (q (q (w 0x285c0b181ed16f2 0x2c4051823d0672 0x181c16f83191422 0x19e433b84ad004a) (w 0x60e33a81cf007e 0x4c20cfc20916d5 0x19e40128b410056 0xb44a341a1807e)) (q (w 0x67c00081a1135e 0x18842f785c70c12 0x754012860705be 0x63425682010306) (w 0x73c33b81490a76 0xb601f86790cea 0x144c3f180a11365 0xf5c3b3847f0a72))) (q (q (w 0x181c29d8201005a 0x19e433b84ad004a 0x19bc33a81cf007e 0xf5c0508bc0805b) (w 0x5240c6862115ae 0x7d42ef853b095a 0xe5c40086370cee 0x19e4012860705be)) (q (w 0x14ec0168675007e 0xb632d866f039e 0x2f642c18b71025d 0xce41b680790012) (w 0xb7c33b8319026a 0x4c32f80790962 0xb40b481d50cce 0xfc33c81cd004a)))) (q (q (q (w 0xac12d40098cea 0x1bf2015c0d9025a 0x243c3da402d827e 0x254021403f8dfa) (w 0x27a40268b388087 0xa6c04d8144809b 0x7841a3409b81aa 0x184c00a4145812a)) (q (w 0x504091800882d3 0x1c3574183966e 0x1c3c5419f8d7a 0x964019819c8343) (w 0x175c14a824516de 0x1442ca41cd8b82 0x12940968247168e 0x235403c8191162e))) (q (q (w 0x2d4c4b48132839f 0x13c029812c8267 0x6600c8104809f 0x416233830b07ed) (w 0x9820a1c1430305 0x3843e041d580fa 0x7763e180e185b2 0x10020fac295095d)) (q (w 0x1f7a0ffc403071e 0x2ea104c90d134e 0x65425e40bb858e 0x2cc0b1419589f6) (w 0x28c50880b10672 0x92051c4ad0632 0x1eaa012c0830116 0x105c5e6408383ba))))) (q (q (q (q (w 0x77610183a68117 0x82e0ce85c907f5 0x2c3211fc2b3003d 0x121c0ef424f8442) (w 0x92414b88f30472 0x97e4438319022a 0x98e0fa80ff003d 0x3fc2e1819d0675)) (q (w 0x9a612a89fb1882 0xf5429f820b16dd 0x1f6c13180d904d2 0x8640e685e50476) (w 0xa7412a82dd05ae 0x89447f818284d3 0x60e2068173012a 0x12b41078323157d))) (q (q (w 0x2a618980a884d7 0x9d616d843905ad 0x9d213bc9c51295 0x16042c384b71882) (w 0x4c4087811300de 0xa544c542758256 0x30c2fc8c4084fb 0x42a13fc6890192)) (q (w 0x64403b410b845a 0x42e12a810a80ef 0x1d45c6428585ba 0x161c26a870a80eb) (w 0x4c4089810f00e2 0x212087c4b70256 0x7400440858546 0x75a00bc021002e)))) (q (q (q (w 0x2e6200ec22b00c2 0x4ba010c1e70406 0x36406480c300ea 0xb5c10c810f04aa) (w 0x9fa101c29d1122 0xb7416b82750466 0x9fe042869e84eb 0x184a144c689018d)) (q (w 0x3bc53f428f8b5a 0x78404a830281df 0x6c63b481b0852b 0xa5e1178b0101fd) (w 0x21ba159c9c5023d 0xe7426e423b8476 0x82e17a820a856b 0xae618b831d05f9))) (q (q (w 0x7da061c0c305ad 0x5c1dd41f7802e 0xaae00b82aa8583 0x2da08cc0170231) (w 0x3c40124017802e 0x1fdc1c88554816f 0x81410540f18a76 0x7c4238b7304ba)) (q (w 0x2e840a94205853a 0x1b42c085870bb6 0x484012406380c6 0x1af401387c8804b) (w 0x5dc047814282a7 0x5de16a849a811f 0x81606e853b0409 0x1c3a0e1c1c3068d)))))) (q (q (q (q (q (w 0x2e5c0b4420b8172 0xb4611084dc82d3 0xeb2169c16f0df9 0x11d41a642d5892e) (w 0x4c35a42db88de 0x54c3cb42df8d5a 0xbae0d487d085d3 0xbce36e80070da5)) (q (w 0x15626c805509b5 0x63e2e7818f0b01 0xbd614f80070fb9 0x1982093c12702d1) (w 0xdec27f8111031e 0x309c00f812d039e 0x7e03c87b30742 0x248a087c09f021d))) (q (q (w 0xaec47d88250372 0xc640a48b7902d6 0x140cf412d83ea 0x4bc0c2833682d3) (w 0xb63c1802c830b 0x27da0c7c76d00b9 0x27d404441b987b6 0x13c19b41cf8cd6)) (q (w 0x91c25c807b07ca 0x96412e85db01fe 0x23341bd80b90576 0xbee14e87f70a76) (w 0xbf62778add0f79 0x2e82181ca630ee1 0x1db4101430584aa 0x1bc2101c6f10f62)))) (q (q (q (w 0x80c53b8bff0512 0x179a101c2eb053a 0xb7412a80c9058a 0x1fc403489fb05ae) (w 0x4544498b1f071a 0x80c175829d0dee 0x2ffc08584fc8513 0x29dc03c8bff003e)) (q (w 0x7e17582030512 0x9f421681b90041 0x861228b6f1732 0x21ba085c09f12bd) (w 0x6b4177410f821e 0x43c37841b98f56 0x43e3b6801f0f62 0x61400d86110601))) (q (q (w 0x1d41618ba11712 0x36406e82dd05ae 0x1ec409f810b0192 0xc741078014830b) (w 0x176c308858700f6 0x61414684d500f7 0x32406c80dd0f62 0xcc44a241858216)) (q (w 0x17340dd8abf09b6 0x4ba0ddc0690156 0x95c29a81bb04ee 0xa640e982dd03f2) (w 0x3643d8813f030a 0x6163b6810b0192 0x18442c3831d0029 0x2e8403a801b0377))))) (q (q (q (q (w 0xb5c16e82c70586 0x32406c80dd0037 0x1ee03d85de80eb 0x1d4101c28d0216) (w 0x32406c80dd0f62 0xdfc21182b880eb 0x136c19783310ada 0x3cc4978abf0296)) (q (w 0x19142e685b9025e 0x109c05585811296 0x32406a80d901ba 0x3cc18e82b481e7) (w 0x95c29885350a6e 0xb7410381f903fa 0x78c0f387b103a6 0x61403a82990ed6))) (q (q (w 0x1d63b6801f021e 0xb8c00585cf0c61 0xaec17d85db01fe 0x2d641bd80bb03ea) (w 0x1ea079c29d0fee 0x36410280bb1002 0x1d412a80f30192 0x2c3203dc01f0f62)) (q (w 0x2a1c26e824504aa 0x1ec171800b05ce 0x7c3d880750176 0x1c37740758f6e) (w 0x14096807b8dfa 0x3ce18c80d111e2 0x243200dc2030035 0x95c4e58537024e)))) (q (q (q (w 0xa6410382dd03f2 0x1406c88870036 0x6e079831901a2 0x15ec30880690029) (w 0x93a034c5bf0b8e 0x1df426e890d00a2 0x67412d85350a6e 0x1372028c31901a2)) (q (w 0xa9429a877d049e 0xcdc01b825d04b6 0xc64068800100e2 0xa9411f403783ea) (w 0xdc034805100e3 0x1418c81f50146 0x97c03d4037910e 0xde00d8005006e))) (q (q (w 0xf5c1ca82d103bd 0x1fb448688f30a66 0x292028c8870632 0x14408b81270156) (w 0xc6400d803701b2 0xaec28b401b800a 0x8842ea8b0d0ce6 0x1df426e81f303ea)) (q (w 0xb9c07c8a690a8e 0x34400d83530016 0x6e00f80750632 0x23540dd40378b06) (w 0x1e453b893d0bbe 0x1d606480d901ba 0x1ee0c5823316a5 0x29dc03a893d129d)))))))) (q (q (q (q (q (q (q (w 0x1d606480d900f2 0x1d414680c70de1 0x1ec3d880d914ee 0xde00d801f006e) (w 0xdb45bc802f06b5 0x22740598a77026a 0x49a017c31901a2 0x1442c180d902c6)) (q (w 0x2274059836d005e 0xdc18c8135000a 0x6e00f801b14ee 0x25444f583730c41) (w 0x6c35b401f86c2 0xde4008824805f 0x14629d847b085a 0x3c203ac01b0d61))) (q (q (w 0x18840288ba1154a 0x2de43fb80bb025a 0x1418c814902d6 0x4416a4051853a) (w 0xc643f6890d0562 0xb545b24011800a 0xc64468825900f7 0x1ec0e840a5800a)) (q (w 0x1418c800d1616 0x29dc00880a5016a 0x10f41be83348157 0x14435f40c78762) (w 0x140cf86b914ee 0x95401780750036 0x6c03a8005033e 0xe7c17f82148037)))) (q (q (q (w 0x184c18c800501fe 0xa4c12c402f8bc2 0x14d40534075848a 0x3461cb81ae814f) (w 0x9aa079c1e50f61 0x63a087c4ad13a2 0x4fc0ed4117800e 0x45c0a5ca77025b)) (q (w 0x1c3db411781e6 0x45e08b8163853e 0x246a07cc0f90ed9 0x13606e804f009a) (w 0x144c0db82c704a5 0x18c1598128830b 0x91c5d080450b12 0x1dbc16b85310a6a))) (q (q (w 0xee4428877b00ea 0x1163d880d50536 0x4c408f806d0475 0xe00080030256) (w 0x15455f85110645 0x177c2c4800280ab 0x1ec404385d70bca 0x271412884dc8007)) (q (w 0x14d41238587009e 0x16142df800300d6 0x12dc04387b10bbe 0x177c30e80548007) (w 0x192a027c5d70b9a 0xe3c0c3848d0c32 0x21bc296854109b2 0x27c16385710aea))))) (q (q (q (q (w 0x17f402740558a26 0xc256804d009f 0x21c02740038612 0x314490404f895a) (w 0x12452487ad009e 0x101c215815f0012 0x1143cd86d30902 0x56c16c80f30f1a)) (q (w 0x15400140458216 0x3cc022800501ba 0xe00d82eb022e 0x2e1402681750b0d) (w 0x1e32022c191095a 0x56c0d640498342 0x4ca026c2ef05b2 0x272c1bb85f30796))) (q (q (w 0x64415b873302ea 0x1360c280f9009a 0x309c2ef80450371 0x13400280dd0612) (w 0x3e4001818501e6 0x58c00d82eb022e 0xb63ea802c8007 0xc3ee8003007d)) (q (w 0x2ffc3bc80468007 0x29ca01fc7d30006 0x1ba402340458436 0x82026cbff0236) (w 0x1143e584ad13a2 0x32421e818909ee 0x7d413e8b6f1732 0x9a2010c7a90eda)))) (q (q (q (w 0x175c30e85cd021e 0x1343c680210bbe 0x2ffc16e82550432 0x6c14e88ad14ca) (w 0x11a010c03f0006 0x11624a8a6305fa 0x1272023c43d0579 0xaa026c4750166)) (q (w 0x3b4097402b8fe6 0x109c5dc8b970a66 0x10f42168047029a 0x13e02680c901b2) (w 0x13a02ac0d71589 0xb9c29c404f97fe 0x9f429f804f05ca 0x8641ea824503ea))) (q (q (w 0x2ffc16e82550052 0x84022829d14ca 0x86001801b007e 0x1bd40aa81c902b1) (w 0x247c29d8bff0dd2 0xa743fb8b5906f6 0xa743fb842909d6 0x1de41da403f818a)) (q (w 0x2ffc14e89fb04aa 0x13e37b80c901b2 0xc0278b1f0ded 0x12b4053808a809f) (w 0xa7437486f501e2 0x13ac1fb82ed17fe 0x18e0628429080e 0x1fdc0a4891f0dde)))))) (q (q (q (q (q (w 0x1ae06a8005053a 0x72423f83050fc5 0x354035876501e2 0x2d641bd814917fe) (w 0x1ae002829d0fee 0xd5c23f807f0e15 0x5340058abe80db 0x6642e6806d104a)) (q (w 0x175c07f8535048e 0x21c038825904ba 0xdec0a480bb17fe 0x2e14e87f716b2) (w 0x247c005806b0de5 0x95453483b48017 0x2ffc14e89fb022a 0x84c37f80c901b2))) (q (q (w 0xc010804f0016 0xc3c001400b8036 0x2c3db800b0043 0x1c406d80c28017) (w 0x82a027c29d0256 0x1c4131406b853a 0xfc0a4806280db 0x2e404d837b00da)) (q (w 0xd9414e87f7119a 0x101c00284950a76 0x29ac0098774807f 0xfe5ff803f00c7) (w 0x161c33983210111 0x8bc2ef85e10356 0xb2c16689e10492 0x122401587f307b2)))) (q (q (q (w 0xfc08a8b311252 0x1aa015c53b00c6 0xc3201fc7b300e2 0xdec01f80638392) (w 0x14ec14e87f7119a 0x143d18a77092a 0x1e5401f402b8056 0x18a035c02b0eca)) (q (w 0xa743fb88cd06f6 0x125403580638a76 0x8401587650f2a 0xae00d80030016) (w 0x18a01fc2fd007d 0xc0c17e803f008a 0x2c00180210056 0x4c0f587ca8043))) (q (q (w 0x13c3d4402b880e 0x1db43d8829d0056 0xa74015403f8f1a 0x1bc401f80dd0f52) (w 0x843c6800b0006 0x95409b402b8036 0x2dbc14e8a6505ba 0x1ec400987cb0322)) (q (w 0x9d201fc78d02fa 0xfc3b687b1053a 0xc00d802b0f56 0x1da015c0210016) (w 0xa7407181cb06f6 0xa743ba8284807f 0xc00d803f0026 0x2ffc1ee802b0016))))) (q (q (q (q (w 0xa7414240458006 0x6c02287950eca 0xac080800b0006 0x2e35880038042) (w 0x6e00280bf033d 0xc00586bf0006 0x20c01187b48007 0x2fdc0aa82ea8017)) (q (w 0x502010c7d314ee 0x8e001813d016e 0x962015c7b1031d 0xc0928257001a) (w 0x116007803a801b 0xc0a180250045 0x32c53381d68047 0x96412b80c50312))) (q (q (w 0x2c2c0328336804b 0x96453d80cd05da 0xb6c3f6404f94ee 0x914586406394ee) (w 0x88403189c5001a 0x654444891d1422 0x1340e34063895a 0x11e44fd8ae70746)) (q (w 0x12b40ca80630dda 0x29dc042829d07ba 0x5414780e880c7 0x5605a80010096) (w 0x2ac006807b00a9 0x4406380a5002a 0xc0928a770632 0x2244026819a801b)))) (q (q (q (w 0x28fc4fd8ae70746 0x18c00686ed08f2 0x29dc042829d07ba 0x360108007118a) (w 0x9413785370b51 0x224416b822b057e 0xa7448e81b3044a 0x4618c80030812)) (q (w 0xac412a8449005d 0x2a5c10489fb0432 0x5614e8a770ede 0x8242438517043d) (w 0xa040274025853a 0x94360868507aa 0x7342e686690956 0x5cc12a82d70472))) (q (q (w 0x44112808f0046 0xc204829d0632 0x20c3cc8007118a 0x1c3ee8021001a) (w 0x8a40628118801b 0x55c214843d165e 0xa74001840b14ee 0xebc07785588023)) (q (w 0x8640088475093a 0x224416b8255118a 0x1c53b8085149a 0x102c011829d012a) (w 0x112008c003044a 0x89404a83dd03c2 0x3414e82dd0456 0x1edc00387dd0006))))))) (q (q (q (q (q (q (w 0x29dc51e81b4801b 0x142011c003044a 0x1be43768685046e 0x23c53b891f05ba) (w 0xc1128409053a 0x3401080230106 0x10d456b81f08047 0x8c411b82c309f2)) (q (w 0xb7416b8b590fee 0x1a1437a853b14ee 0xa7448f86f90d82 0x840418183011e) (w 0x8c20580270022 0x460018225001a 0x4417582d30019 0x2a42864021800e))) (q (q (w 0xeac0f08295028a 0x125423b849d0af2 0x54c01382eb001a 0x843cb840b024a) (w 0x8e00180070022 0x8c041818302f1 0x3400180210f2e 0x32008c0070022)) (q (w 0x32010c0110056 0x2a006c011061e 0x44001800d0042 0xc6a008c101001b) (w 0x86008800d000a 0x84079814b0021 0x5bc0ed4023801a 0xbac008878b004b)))) (q (q (q (w 0xae0068021000a 0xaa4017c77b03b5 0x8c16c802b0306 0xc006802103de) (w 0x8618880118022 0x8e3d8814b0f6d 0x84005800d0022 0x1b42006c0110006)) (q (w 0x32008c79d04f6 0x1c37e402189ea 0x20d4023402b8de2 0x1fcc4308bd100a6) (w 0xb0c14b8537048e 0x11dc3fb8b590486 0x4fc049853b013a 0x34001812514ee))) (q (q (w 0x25242d24045853a 0x97429b824705ee 0x4940c88b010d56 0x1f2a025c00d0006) (w 0xa027c799004e 0x4fc01540518016 0x1e6c3d8805394ee 0xaa02ac7b70106)) (q (w 0x1254028402b8ef6 0x20a02ac05500a3 0x14402a83dd0046 0xc1c03380188047) (w 0x1edc18780228033 0x231402987dc8047 0x10401180070106 0x1a62028c00305e6))))) (q (q (q (q (w 0xc1958027007e 0x8c14e88e3000a 0x5943424053801a 0x238c53b80530d22) (w 0x23140418051053a 0x14e0068023000e 0x231401180450f31 0xc0138023000e)) (q (w 0x1540b286fe80ab 0x144022829d14ee 0x8c00388c50106 0x6432d4045801a) (w 0x24409d81210246 0x3401f87910816 0x5c407e8023000a 0x59437a40198006))) (q (q (w 0x29dc02280190096 0x20c028829d000a 0x340118007118a 0x12c01f401980a6) (w 0xa740118005001a 0x6402286d6807f 0xc0208051007e 0x1b7c0a786c08033)) (q (w 0x6601180070032 0xd2c29a82450f01 0x8b40c880771602 0xa6c042876f05d2) (w 0xc0928a770a0e 0x64003800d000a 0x25f201fc0830046 0x9142c58b010602)))) (q (q (q (w 0x209430680df019a 0x8b41ad86250452 0x1dbc1b08379043a 0x29dc283829b118a) (w 0x64003800d000a 0xfe01f80230106 0x64011802b05e9 0xde440080fe8057)) (q (w 0x9043fb80b90892 0x13c020c2a7001a 0xa9c01f840903d6 0xc00680190056) (w 0x11400a87d2808b 0xc01f840903d6 0x3400c82a71302 0x10437f8023000e))) (q (q (w 0xc01f840903d6 0x64015800d054e 0x29dc0968082802b 0x1400a87a30f52) (w 0x2440e140198046 0x843bd81811842 0x201400884e10792 0x12543d480030092)) (q (w 0x8c00280150aee 0x8401282ae8043 0x1400a87a70f52 0x42010c0190046) (w 0x1ea40018049005e 0xe0118005002a 0x22244e583cf02fd 0x1464157899f0302)))))) (q (q (q (q (q (w 0x1e7c0c880030656 0x6424a85770042 0x1400a87a7001a 0x543d4831b0046) (w 0x3ea001c023000a 0x3600180e7000e 0x4600182ad14e1 0x2ba00ac02d0fb9)) (q (w 0xa0c16b812b0382 0x51c0ea828b018a 0xc00686bd047a 0x4bc01a81268033) (w 0x1e409a85830632 0x8e00683928043 0x8c09580c514d9 0x640108797080e))) (q (q (w 0x543e087b505d6 0x3435e83dd0962 0x3435840158f06 0x4aa006c015000e) (w 0x3140df82d7015e 0x51c0ea828b0582 0xc00a800d047a 0xde42478640801b)) (q (w 0x661cb8a77003e 0x1c00c80110da5 0x12428180f3001a 0x1edc009801507ba) (w 0x1eaa006c015000e 0x54003800d035a 0xc139890a801b 0x5604081fa8023)))) (q (q (q (w 0x6600180f704c1 0x7ea00fc003050d 0x11c21685d50956 0x126c10e809305fa) (w 0x125423b8add0486 0x20cc1e340238a76 0x9609c800300fa 0xae00180fb0d61)) (q (w 0xa2c21487f7009d 0x342588097077a 0x8440ab402d8006 0x68c16b804f1742) (w 0x1e4c145826d009a 0x12c401380970f2a 0x12c416f8003001a 0x52013c02514ee))) (q (q (w 0x1fdc1218429085a 0x2b74049847703da 0xa2c13881030a76 0x9340078003012e) (w 0x56001800d07ba 0x9b411c805f03b9 0xf435d8387046a 0x342588107020a)) (q (w 0x5435b83190d72 0xc0138a77004a 0xcac00a841304fe 0xac53b8083004e) (w 0xb416f4015801a 0x1fdc00740278962 0x25c14583bd0852 0xb600183dd049a))))) (q (q (q (q (w 0x5245bc816b006d 0x9b435f83190472 0xb435b86b914ee 0x940068015004e) (w 0x5c02b40158056 0x70411e81d9015a 0x7409840178006 0x76001823d10da)) (q (w 0x2400bc217002d 0x51c11e810d0032 0x1e3200cc00300fa 0x135c03940258026) (w 0x280408f88a114ae 0x3ac00080350066 0x2d42d385b10b9e 0xe5c400812f0bb6))) (q (q (w 0x1e43d8858304da 0x341ee80018006 0x1edc012801902a2 0x436f4027802a) (w 0xc7403481e8805b 0x1a1c37b894b073a 0x2d401682a301a6 0x1e43d88583025e)) (q (w 0x9c012800314ee 0x6400683dd0962 0xc43cc400d802a 0x4e00680150026) (w 0x9658f89fb0735 0x29dc44a80210ded 0xf74258800d0026 0xe92006c0150032)))) (q (q (q (w 0x982009c00308be 0xc13340158006 0x8600181068033 0x422013c00301ed) (w 0xc132402d8006 0xc6001820c805f 0x26ca019c0030bb1 0xc4b040358006)) (q (w 0xf600189f8806f 0xaaa01fc0030131 0xc1e840418006 0x11e0018b6a808b) (w 0xb3a025c0030499 0xc1e0404f8006 0x14e001827080a3 0xef202ac00300f9))) (q (q (w 0xc11e40578006 0x18e001814680bf 0x25a032c00303a9 0xa8407a40038006) (w 0x33c3f189230522 0xc411381f680cf 0x15dc00881a5037a 0x59c4fd80d08023)) (q (w 0x142018c53b0592 0x15400686af002e 0x5e02f806500c6 0x5e00b80050055) (w 0x4c403082170075 0xa2c02a82dd0456 0x17c03280c500c6 0x4fc3d44017802e))))))))) (q (q (q (q (q (q (w 0x29dc00680050f46 0x40201dc0830056 0x2d143c54051801a 0x1ea416484890022) (w 0x340f780050352 0x1ea2008c03b0056 0x14015800d123e 0x92a008c02b0022)) (q (w 0x3cc487876d035a 0xae008800d03de 0x5c00887b10061 0xc6487879a802f) (w 0x44018876d002d 0x46015891f001a 0x4600880510f6d 0x4437740178de2))) (q (q (w 0x3600b8005001a 0x22008c2cb02b9 0x1662004c027005a 0xe3c1ef83710906) (w 0x2c417b89a104f2 0x474000803d006e 0x160c3d8876b0226 0x1e45bf812f072e)) (q (w 0x5e02e87aa8003 0x9e16481d301a1 0x71430f83231235 0x83c25f89730b16) (w 0x145417c8711095a 0x120c33586250022 0x25644bc80270916 0x461cb89c910de)))) (q (q (q (w 0x5e3b687b1002d 0x26bc4ea81970a01 0xc4c1a182ed008e 0x170c2e7865d0182) (w 0x25431285ef0756 0x141c573849d03c2 0x12b40f6804d0092 0x894079800508ee)) (q (w 0x1c02282a9034e 0x29dc0b482eb001a 0x10a015c017009e 0x6fc111802d83c2) (w 0x89451e80410f22 0xbc424d4031801a 0x1f8c50482c30402 0x1e7a01bc477095a))) (q (q (w 0x1b5c00286b50062 0x11dc3f78a77006e 0x8940164031801a 0xb40118792805b) (w 0x89402081bf0446 0x16423b87ef0db2 0xac53b80310d6e 0x243c072402b802e)) (q (w 0xae00b802b005b 0x8c01c842d1349 0xbf44f88865093a 0x5c23b82430606) (w 0x13a011c02b0a76 0xd2015c017000e 0x22c1ff84d706a2 0x11dc1eb88430ece))))) (q (q (q (q (w 0x5843124031895a 0xd6573800502ee 0x73c0b685b70b01 0xd42a087670062) (w 0x279c196886515ce 0x1e0c1cb8bd90142 0x3423b87c90faa 0xc400380168063)) (q (w 0x6c4011802b002e 0x16a015c017000a 0x14ec121809304da 0x5c18182fd08ee) (w 0x1f22011c02b0046 0x382015c00d05de 0x1e0200bc0170046 0x64c4b4853907ae))) (q (q (w 0xc92011c5870066 0x20dc09781ff00f2 0xc65ec811107b2 0x1eb2013c9e7004d) (w 0xd040154035801a 0x1ac2015c00d006a 0x157a005c4950016 0x5a01ac0170aee)) (q (w 0x634412400b8016 0x26341ca848300ce 0xb2443789230fc6 0xac29d86371002) (w 0x29dc3d886f1006f 0x1a82005c00b0073 0xde35c8a77006e 0x9a01ac4f70069)))) (q (q (q (w 0xd425d40118022 0x4417082e70f06 0x2502008c76b0516 0xbc27b850f0312) (w 0x8ac1458a4b0a52 0x15dc164886f0ed6 0x17c0f080170792 0xa2c04640278de2)) (q (w 0x1ec4008876b0f36 0x1bc43da80170aee 0x1e6a008c7b5004e 0x6240628807011a) (w 0xdac02f802f0032 0x1e3400b87b50aee 0x66015800b0022 0x6405e80010de1))) (q (q (w 0xac00580110f1a 0x6a000c0390eda 0x13a005c001044a 0x1c02b800307e2) (w 0x10ec0174003802e 0x14b414585770abe 0x247c46e876b03de 0x5c00280030dde)) (q (w 0x2c001c0010056 0x2005c0010036 0xcc29c4011805a 0x2b5c2ed83d70142) (w 0x63405d8149104a 0x1be440086f7095a 0x14ec31b890f0dd2 0x46008802b0002)))))) (q (q (q (q (w 0x5e1728b310dd1 0xa005c0110015 0xb4000816900a6 0x14c01b40118002) (w 0xc35040198022 0x4008891f0032 0x2b5c05080228007 0xac256818d0292)) (q (w 0x177c2ed80010a76 0x4c40b0801e8033 0xc42fa858100de 0x17842ed861f0032) (w 0x2f6400280170df2 0x18dc1cb88010002 0x4015891f0a76 0x600580110006))) (q (q (w 0x3c02540038f6e 0x41ee8139000b 0x2e00080030202 0xc00380010fb9) (w 0x1b7c0e0801c8007 0x5406280210012 0x41ee805f001e 0x414f800b0006)) (q (w 0x1afc00287a88007 0xa437f40058002 0x1f6401f80070fba 0x1400680030002) (w 0x262038012800f 0x21b410c80250dfd 0x2f6400486df117a 0x1e1c3ec82f504da)))) (q (w 0xc00087990f6e 0x400280070f86 0x1f4a001c0010f52 0x1e1c3db82f50146) (w 0xc00680010f96 0x817b000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744255 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1081 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3608⟩,⟨Z172,(R u21 Z1458 21),Z2395,Z3895⟩,⟨Z500,Z1737,(R Z2777 u56 56),Z3981⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z3321,Z4093⟩⟩,⟨⟨(R u65 Z31 65),(R u21 Z1142 21),(R u37 Z2291 37),Z3661⟩,⟨Z308,(R u32 Z1515 32),Z2482,(R Z3919 u79 79)⟩,⟨(R u91 Z541 91),Z1785,(R u120 Z2901 120),Z4001⟩,⟨Z920,(R u101 Z1995 101),Z3388,(R Z4117 u115 115)⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1224 120),Z2345,Z3746⟩,⟨(R u65 Z443 65),(R u32 Z1556 32),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3940 u79 79)⟩,⟨Z616,Z1866,(R u57 Z3117 57),(R Z4024 u107 107)⟩,⟨(R u91 Z970 91),Z2044,Z3489,Z4139⟩⟩,⟨⟨Z141,Z1328,Z2369,Z3813⟩,⟨Z477,(R u37 (R u1 Z1666 1) 37),(R u120 Z2685 120),(R Z3961 u79 79)⟩,⟨Z705,(R u101 Z1891 101),(R (R Z3207 u122 122) u125 125),Z4048⟩,⟨Z1041,Z2135,Z3525,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R Z1102 u150 150),Z2262,Z3632⟩,⟨Z178,(R u85 Z1481 85),Z2401,Z3899⟩,⟨Z505,Z1754,(R u120 Z2794 120),Z3989⟩,⟨Z883,(R u37 Z1959 37),Z3326,(R Z4102 u127 127)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1169 85),Z2329,Z3668⟩,⟨(R (R Z377 u16 16) u136 136),Z1525,Z2486,Z3923⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R (R Z1817 u107 107) u115 115),(R u120 Z2910 120),Z4005⟩,⟨Z927,(R u101 Z1999 101),Z3417,(R Z4123 u127 127)⟩⟩,⟨⟨Z88,(R u57 Z1254 57),Z2349,Z3752⟩,⟨Z462,(R u32 Z1563 32),(R (R Z2589 u113 113) u122 122),Z3944⟩,⟨Z622,Z1870,Z3158,Z4028⟩,⟨Z995,(R u120 Z2054 120),Z3496,Z4146⟩⟩,⟨⟨Z150,(R (R Z1338 u89 89) u122 122),Z2374,Z3820⟩,⟨Z481,(R u101 (R u65 Z1692 65) 101),(R (R Z2697 u115 115) u124 124),(R Z3967 u79 79)⟩,⟨Z736,(R u101 (R Z1904 u69 69) 101),Z3226,Z4081⟩,⟨(R u21 Z1048 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3551,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1108 85),(R (R Z2272 u107 107) u124 124),Z3639⟩,⟨Z185,(R u32 Z1504 32),Z2408,Z3906⟩,⟨Z516,Z1763,Z2823,Z3993⟩,⟨Z898,(R u37 Z1970 37),Z3352,Z4106⟩⟩,⟨⟨(R u1 Z42 1),(R u32 Z1190 32),Z2335,Z3691⟩,⟨Z404,Z1543,Z2541,(R Z3930 u107 107)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1825,(R u57 Z2925 57),Z4014⟩,⟨Z934,Z2022,Z3425,(R Z4127 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),Z1294,Z2354,Z3756⟩,⟨Z469,(R u32 Z1608 32),Z2606,Z3950⟩,⟨Z671,(R u37 Z1876 37),Z3178,Z4037⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2067 57),Z3503,(R Z4152 u115 115)⟩⟩,⟨⟨Z156,(R u91 Z1422 91),Z2385,Z3824⟩,⟨Z489,Z1724,(R u37 (R u21 Z2719 21) 37),(R (R Z3971 u79 79) u107 107)⟩,⟨Z814,(R u37 Z1908 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4085⟩,⟨(R u21 Z1053 21),(R (R Z2166 u105 105) u122 122),Z3560,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R u37 Z2284 37),Z3645⟩,⟨(R Z270 u5 5),(R u32 Z1511 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3910⟩,⟨Z525,Z1773,(R u120 Z2842 120),(R Z3997 u107 107)⟩,⟨Z903,(R u37 Z1974 37),Z3373,(R Z4113 u127 127)⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1199 32),Z2341,Z3703⟩,⟨(R u1 Z417 1),(R Z1547 u96 96),Z2560,Z3934⟩,⟨Z612,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4020⟩,⟨Z946,(R Z2034 u56 56),Z3445,Z4133⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2361,Z3773⟩,⟨Z473,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3954 u115 115)⟩,⟨Z690,(R u37 Z1885 37),(R (R Z3183 u58 58) u190 190),Z4041⟩,⟨Z1037,(R u57 Z2080 57),Z3519,(R Z4160 u127 127)⟩⟩,⟨⟨Z161,(R u21 Z1449 21),Z2389,Z3867⟩,⟨Z496,Z1729,Z2770,(R Z3975 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1912 37),(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z4089 u115 115)⟩,⟨(R u21 Z1077 21),Z2181,Z3601,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1082 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3610⟩,⟨Z175,(R u21 Z1462 21),Z2398,Z3896⟩,⟨Z501,Z1749,(R u120 Z2790 120),Z3982⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),Z3322,Z4099⟩⟩,⟨⟨(R u65 Z32 65),(R u21 Z1144 21),(R Z2299 u173 173),Z3663⟩,⟨(R Z323 u5 5),(R u32 Z1516 32),Z2483,Z3920⟩,⟨(R u91 Z546 91),Z1787,(R u120 Z2906 120),Z4002⟩,⟨Z923,(R u101 Z1996 101),Z3390,Z4118⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1227 120),Z2346,Z3747⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1557 32),Z2583,Z3941⟩,⟨Z617,Z1867,(R u57 Z3118 57),Z4025⟩,⟨Z989,(R u120 Z2045 120),Z3491,(R Z4140 u127 127)⟩⟩,⟨⟨Z146,Z1331,Z2371,Z3816⟩,⟨Z478,(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120),(R Z3962 u79 79)⟩,⟨Z719,(R u101 Z1894 101),(R (R Z3209 u122 122) u125 125),(R Z4049 u127 127)⟩,⟨(R u21 Z1044 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3545,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1104 85),Z2264,Z3633⟩,⟨Z181,Z1500,Z2402,Z3900⟩,⟨Z506,Z1755,Z2797,Z3990⟩,⟨Z894,(R u37 Z1960 37),Z3327,Z4103⟩⟩,⟨⟨(R u1 Z38 1),Z1182,Z2330,Z3670⟩,⟨Z392,Z1532,Z2487,Z3927⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1818,(R u120 Z2911 120),Z4007⟩,⟨Z929,Z2011,Z3418,(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1256 u27 27),Z2351,Z3753⟩,⟨Z463,Z1569,(R (R Z2591 u113 113) u122 122),Z3947⟩,⟨(R Z639 u5 5),(R u37 Z1873 37),Z3166,Z4032⟩,⟨Z1001,Z2055,Z3498,(R Z4147 u127 127)⟩⟩,⟨⟨Z151,(R (R Z1339 u89 89) u122 122),Z2379,Z3821⟩,⟨Z484,(R u101 (R u65 Z1698 65) 101),Z2700,(R Z3968 u79 79)⟩,⟨Z743,Z1905,Z3227,Z4082⟩,⟨(R u21 Z1049 21),Z2156,Z3555,(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),(R (R Z2274 u107 107) u124 124),Z3641⟩,⟨Z186,Z1506,(R (R (R Z2434 u79 79) u107 107) u127 127),Z3907⟩,⟨Z517,Z1765,Z2824,Z3994⟩,⟨Z899,(R u37 Z1971 37),Z3353,(R Z4107 u115 115)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1193 32),Z2336,Z3692⟩,⟨Z405,Z1544,Z2547,Z3931⟩,⟨Z600,Z1831,(R u57 Z2926 57),(R Z4015 u127 127)⟩,⟨Z936,Z2024,Z3427,(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),Z1296,Z2355,Z3757⟩,⟨Z470,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2607,(R Z3951 u107 107)⟩,⟨Z677,(R u37 Z1878 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4038⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z3505,(R (R Z4153 u115 115) u127 127)⟩⟩,⟨⟨Z158,(R u91 Z1423 91),Z2386,Z3825⟩,⟨Z491,Z1726,(R u37 (R u21 Z2720 21) 37),(R Z3972 u79 79)⟩,⟨Z816,(R u37 Z1909 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4086⟩,⟨(R u21 Z1057 21),(R (R Z2167 u105 105) u122 122),Z3561,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R u37 Z2285 37),Z3647⟩,⟨(R Z272 u5 5),(R u32 Z1512 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3916⟩,⟨Z530,Z1774,(R u120 Z2896 120),(R Z3998 u107 107)⟩,⟨Z904,(R Z1983 u167 167),Z3378,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1205 u56 56),Z2342,Z3742⟩,⟨(R u1 Z420 1),(R Z1548 u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3935⟩,⟨Z613,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z3106 57),Z4021⟩,⟨(R Z957 u27 27),(R Z2035 u56 56),Z3446,(R Z4134 u115 115)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2362,Z3774⟩,⟨Z474,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3955⟩,⟨(R (R Z692 u16 16) u142 142),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4042⟩,⟨Z1038,Z2086,Z3521,(R Z4161 u127 127)⟩⟩,⟨⟨Z162,(R u21 Z1452 21),Z2390,Z3868⟩,⟨Z497,Z1732,Z2771,(R Z3976 u79 79)⟩,⟨Z830,(R u37 Z1913 37),Z3317,(R Z4090 u115 115)⟩,⟨(R u21 Z1078 21),Z2185,Z3602,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1083 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3612⟩,⟨Z176,(R Z1470 u157 157),Z2399,(R Z3897 u79 79)⟩,⟨Z503,Z1752,(R u120 Z2792 120),Z3983⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),Z3323,Z4100⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),(R u101 Z2304 101),Z3665⟩,⟨(R (R Z350 u69 69) u79 79),Z1518,Z2484,Z3921⟩,⟨Z565,Z1788,(R u120 Z2908 120),(R Z4003 u115 115)⟩,⟨Z924,(R u101 Z1997 101),Z3412,Z4119⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),Z2347,Z3749⟩,⟨Z459,(R u32 Z1561 32),Z2586,Z3942⟩,⟨Z619,Z1868,(R u57 Z3124 57),Z4026⟩,⟨Z990,(R u120 Z2049 120),Z3493,(R Z4141 u115 115)⟩⟩,⟨⟨Z148,(R (R Z1336 u89 89) u122 122),Z2372,Z3817⟩,⟨Z479,(R u37 (R u1 Z1677 1) 37),Z2689,(R Z3963 u79 79)⟩,⟨Z722,(R u101 Z1895 101),(R Z3210 u122 122),Z4079⟩,⟨(R u21 Z1045 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3546,(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1106 85),Z2267,Z3635⟩,⟨Z182,(R u32 Z1501 32),Z2404,Z3901⟩,⟨Z512,Z1758,Z2804,Z3991⟩,⟨Z896,(R u37 Z1961 37),Z3328,(R Z4104 u107 107)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1187 32),Z2332,Z3689⟩,⟨Z401,Z1533,(R u57 Z2490 57),Z3928⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1819,(R u57 Z2923 57),Z4008⟩,⟨Z930,Z2016,Z3420,(R Z4125 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1288,Z2352,Z3754⟩,⟨Z465,Z1573,(R (R Z2592 u113 113) u122 122),Z3948⟩,⟨(R Z643 u5 5),(R u37 Z1874 37),Z3167,(R Z4033 u127 127)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u120 Z2056 120),Z3500,(R Z4148 u115 115)⟩⟩,⟨⟨Z152,(R Z1340 u122 122),Z2382,Z3822⟩,⟨Z486,Z1712,(R u37 (R u21 Z2710 21) 37),(R Z3969 u79 79)⟩,⟨(R (R Z745 u16 16) u143 143),(R u37 Z1906 37),Z3231,(R Z4083 u107 107)⟩,⟨(R u21 Z1050 21),Z2161,Z3557,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,(R u37 Z2278 37),Z3642⟩,⟨Z187,Z1507,Z2435,(R Z3908 u107 107)⟩,⟨Z519,Z1770,(R Z2829 u56 56),Z3995⟩,⟨Z901,(R u37 Z1972 37),Z3357,Z4108⟩⟩,⟨⟨(R u1 Z44 1),Z1194,Z2339,Z3694⟩,⟨(R u1 Z408 1),Z1545,Z2548,Z3932⟩,⟨Z603,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2927 57),(R Z4016 u127 127)⟩,⟨Z942,Z2026,Z3428,(R Z4131 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1305,Z2356,Z3765⟩,⟨Z471,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2610,Z3952⟩,⟨Z678,(R u37 Z1879 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4039⟩,⟨Z1029,(R u57 Z2074 57),Z3506,Z4158⟩⟩,⟨⟨Z159,(R u91 Z1428 91),Z2387,Z3854⟩,⟨Z492,Z1727,(R u101 (R u85 Z2736 85) 101),(R Z3973 u79 79)⟩,⟨Z818,(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4087⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2168 u105 105) u122 122),Z3598,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1140 21),(R u37 Z2287 37),Z3649⟩,⟨Z284,(R u32 Z1513 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3917 u127 127)⟩,⟨(R Z533 u27 27),Z1775,(R u120 Z2899 120),Z3999⟩,⟨Z906,(R u101 Z1985 101),Z3380,Z4115⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1215 120),Z2343,Z3743⟩,⟨(R Z429 u137 137),(R Z1550 u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3938⟩,⟨Z614,Z1862,(R u57 Z3111 57),Z4022⟩,⟨(R Z962 u27 27),Z2042,Z3449,Z4135⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2367,Z3810⟩,⟨Z475,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3959⟩,⟨(R (R Z693 u16 16) u142 142),(R u101 Z1889 101),(R (R Z3205 u122 122) u125 125),(R Z4043 u115 115)⟩,⟨Z1039,Z2117,Z3522,(R Z4167 u127 127)⟩⟩,⟨⟨Z163,(R u21 Z1455 21),Z2392,Z3871⟩,⟨Z498,Z1734,(R Z2774 u56 56),(R Z3979 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1914 37),Z3318,Z4091⟩,⟨(R u21 Z1079 21),Z2188,Z3603,(R u21 Z1079 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1085 21),Z2260,Z3613⟩,⟨Z177,(R u85 Z1475 85),Z2400,Z3898⟩,⟨Z504,Z1753,(R u120 Z2793 120),Z3984⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,Z3325,(R Z4101 u127 127)⟩⟩,⟨⟨Z35,(R u85 Z1159 85),(R (R Z2325 u105 105) u125 125),Z3666⟩,⟨Z363,Z1519,Z2485,Z3922⟩,⟨Z567,Z1798,(R u120 Z2909 120),(R Z4004 u115 115)⟩,⟨Z925,(R u101 Z1998 101),Z3415,Z4122⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2348,Z3750⟩,⟨Z460,(R u32 Z1562 32),(R (R Z2588 u113 113) u122 122),Z3943⟩,⟨Z621,Z1869,Z3129,(R Z4027 u115 115)⟩,⟨Z992,(R u120 Z2051 120),Z3495,Z4142⟩⟩,⟨⟨Z149,(R (R Z1337 u89 89) u122 122),Z2373,Z3818⟩,⟨Z480,(R u37 (R u1 Z1678 1) 37),(R u120 Z2692 120),(R Z3964 u79 79)⟩,⟨Z723,(R u101 Z1898 101),Z3225,Z4080⟩,⟨(R u21 Z1046 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3547,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1107 85),(R (R Z2270 u107 107) u124 124),Z3637⟩,⟨Z184,(R u32 Z1503 32),Z2406,Z3905⟩,⟨Z513,Z1761,Z2806,Z3992⟩,⟨Z897,(R u37 Z1969 37),Z3351,Z4105⟩⟩,⟨⟨(R u1 Z40 1),Z1188,Z2333,Z3690⟩,⟨Z403,Z1536,Z2511,Z3929⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1822,(R u57 Z2924 57),Z4013⟩,⟨Z932,Z2020,Z3424,(R (R Z4126 u107 107) u115 115)⟩⟩,⟨⟨(R u1 Z92 1),Z1293,Z2353,Z3755⟩,⟨Z466,(R Z1579 u27 27),(R Z2593 u122 122),Z3949⟩,⟨(R Z644 u5 5),(R u37 Z1875 37),Z3168,Z4036⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u120 Z2057 120),Z3501,(R Z4149 u115 115)⟩⟩,⟨⟨Z155,(R u91 (R Z1388 u89 89) 91),Z2383,Z3823⟩,⟨Z488,Z1723,(R u37 (R u21 Z2716 21) 37),(R Z3970 u79 79)⟩,⟨(R (R Z748 u16 16) u143 143),(R u37 Z1907 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4084 u107 107)⟩,⟨(R u21 Z1052 21),(R (R Z2164 u105 105) u122 122),Z3559,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R u37 Z2281 37),Z3644⟩,⟨Z262,Z1510,Z2437,Z3909⟩,⟨Z521,Z1771,(R Z2830 u56 56),Z3996⟩,⟨Z902,(R u37 Z1973 37),Z3359,Z4112⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1196 32),Z2340,Z3696⟩,⟨(R u1 Z414 1),Z1546,Z2551,(R Z3933 u115 115)⟩,⟨Z611,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2928 57),Z4017⟩,⟨Z943,Z2029,Z3430,(R (R Z4132 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2358,Z3769⟩,⟨Z472,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2613,Z3953⟩,⟨Z689,(R u37 Z1882 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4040 u107 107)⟩,⟨Z1036,(R u57 Z2076 57),Z3517,Z4159⟩⟩,⟨⟨Z160,Z1434,Z2388,Z3866⟩,⟨Z495,Z1728,Z2753,(R (R Z3974 u79 79) u115 115)⟩,⟨Z821,(R u37 Z1911 37),(R u120 Z3304 120),Z4088⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2169 u122 122),Z3599,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1141 21),(R u37 Z2290 37),Z3651⟩,⟨(R Z298 u69 69),(R u32 Z1514 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3918⟩,⟨(R Z538 u27 27),Z1782,(R u120 Z2900 120),Z4000⟩,⟨Z908,(R u101 Z1986 101),Z3385,Z4116⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1221 120),Z2344,Z3745⟩,⟨(R u65 Z434 65),Z1553,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3939 u127 127)⟩,⟨Z615,Z1865,(R u57 Z3112 57),Z4023⟩,⟨(R u91 Z967 91),(R u120 Z2043 120),Z3488,Z4136⟩⟩,⟨⟨Z139,Z1325,Z2368,Z3811⟩,⟨Z476,Z1659,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3960 u127 127)⟩,⟨(R (R Z697 u16 16) u142 142),(R u101 Z1890 101),(R (R Z3206 u122 122) u125 125),Z4044⟩,⟨Z1040,Z2122,Z3524,Z1040⟩⟩,⟨⟨Z164,(R u21 Z1456 21),Z2394,Z3872⟩,⟨Z499,Z1735,(R Z2776 u56 56),(R (R Z3980 u79 79) u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1931 u166 166),Z3319,Z4092⟩,⟨(R u21 Z1080 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3606,(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
