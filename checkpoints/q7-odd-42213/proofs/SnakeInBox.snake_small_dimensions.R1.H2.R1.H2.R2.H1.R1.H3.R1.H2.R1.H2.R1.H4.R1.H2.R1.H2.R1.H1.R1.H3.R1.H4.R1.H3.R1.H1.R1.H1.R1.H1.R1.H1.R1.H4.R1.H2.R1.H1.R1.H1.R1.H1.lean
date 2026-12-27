import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819226791) (lf 999917878962077846) (lf 141304358887647)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 69825364451415) (lf 3424567)) (node (lf 121506572230797) (lf 15369543813) (lf 13208364209916567371846) (lf 3211625)) (node (lf 10847144907794660253702) (lf 7449862223) (lf 1657385143260479568) (lf 126456051843126))) (node (node (lf 11074084997) (lf 97318524493969) (lf 16846135515) (lf 3219847)) (node (lf 14161240211) (lf 16845873339) (lf 14967038159) (lf 3293509)) (node (lf 14966841495) (lf 14430036103) (lf 7047258153) (lf 3391859)) (node (lf 10920688686960707141640) (lf 15101206735) (lf 1859763) (lf 138553766936676))) (node (node (lf 11208302727) (lf 837769598330101906) (lf 53332555767837) (lf 3293461)) (node (lf 117108525670533) (lf 1135011022429847708) (lf 9445746397716005191888) (lf 3490133)) (node (lf 29140078370853) (lf 1044953874094915720) (lf 8389501005) (lf 3408255)) (node (lf 385069) (lf 14698602707) (lf 8255135803) (lf 385069))) (node (node (lf 9887797121270329483268) (lf 846776247694688404) (lf 139103322218701) (lf 3457321)) (node (lf 12282159239) (lf 4228259873) (lf 59930162274341) (lf 3514795)) (node (lf 125906229502117) (lf 14027432133) (lf 69826438291535) (lf 1867876)) (node (lf 15906349229) (lf 990910679573217428) (lf 141304224653533) (lf 15906349229)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 15101272279) (lf 1153061709118554302)) (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 140202833862875) (lf 3211583)) (node (lf 8117288054694580748428) (lf 1026937276964839556) (lf 13208364209366475784230) (lf 3342701)) (node (lf 127005338443943) (lf 14027448463) (lf 1657384043480219696) (lf 125358553464916))) (node (node (lf 11074183301) (lf 1466419) (lf 14967070875) (lf 3293443)) (node (lf 46731190509587) (lf 12550824091) (lf 1843297) (lf 3342663)) (node (lf 999903581619568782) (lf 1035945575865442438) (lf 128108608659625) (lf 3449251)) (node (lf 10920940892388331929608) (lf 14027432081) (lf 17248755897) (lf 10920940892388331929608))) (node (node (lf 13355901063) (lf 169328347856916) (lf 68725718556749) (lf 3326231)) (node (lf 954848892909928580) (lf 4228309039) (lf 9445746396616225063072) (lf 3424599)) (node (lf 55528088969221) (lf 745551) (lf 139104127590605) (lf 3539327)) (node (lf 1532079) (lf 1744981) (lf 17114816731) (lf 1532079))) (node (node (lf 95118293082253) (lf 34638307581975) (lf 121510330736797) (lf 3244331)) (node (lf 963870385950048390) (lf 175926021586976) (lf 13134568226422339960868) (lf 3342691)) (node (lf 1026915284316102788) (lf 15906480325) (lf 140203773452463) (lf 100066027552796)) (node (lf 4228259887) (lf 1761367) (lf 1153060609606910140) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 401455) (lf 15101272277) (lf 17249067261)) (node (lf 10134659219) (lf 12416639157) (lf 15101321431) (lf 3408193)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 1071984270166999238) (lf 3375473)) (node (lf 127005875364007) (lf 16040845519) (lf 811091) (lf 123159664394326))) (node (node (lf 1105927) (lf 3959873587) (lf 1810525) (lf 3449251)) (node (lf 46732801187861) (lf 139100906021045) (lf 53332555735073) (lf 3260747)) (node (lf 2214830097) (lf 15638143175) (lf 1908965) (lf 3391869)) (node (lf 101716168335497) (lf 5839167571) (lf 15571026104) (lf 101716168335497))) (node (node (lf 1188959098322862084) (lf 101716973740197) (lf 139103322218715) (lf 3309861)) (node (lf 1237015) (lf 12819325111) (lf 15504023779) (lf 3391835)) (node (lf 10773348923201055662084) (lf 1794255) (lf 130307430383788) (lf 126453501706256)) (node (lf 3020201997) (lf 1531274456545771588) (lf 2072701) (lf 3020201997))) (node (node (lf 918828891648401540) (lf 1396149973036613654) (lf 8265136760400524181660) (lf 3375413)) (node (lf 14698127515) (lf 55531042021381) (lf 1062977070778040516) (lf 3457381)) (node (lf 56628003282983) (lf 15906480269) (lf 131407076245678) (lf 126454307012636)) (node (lf 7449468967) (lf 1540278906820018198) (lf 2089087) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 3288670225) (lf 6376104027) (lf 141304291885280)) (node (lf 10403111059) (lf 1531963) (lf 140202699612375) (lf 3522881)) (node (lf 12819062935) (lf 14430101703) (lf 1908841) (lf 3482023)) (node (lf 1035923583082487942) (lf 6510223439) (lf 2056419) (lf 126458870415456))) (node (node (lf 2617434119) (lf 12148170899) (lf 68725718605909) (lf 3178761)) (node (lf 99516339626131) (lf 139100905971869) (lf 1585320401457250336) (lf 3375445)) (node (lf 10805813393) (lf 14564237449) (lf 1941613) (lf 3506557)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 8389615707) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 103915996881045) (lf 139103053766813) (lf 3326247)) (node (lf 1252047976952643590) (lf 140200551833775) (lf 57731139264549) (lf 3375457)) (node (lf 99517145063557) (lf 6241787981) (lf 7449927759) (lf 1490998)) (node (lf 15906250925) (lf 1531274456545656852) (lf 1711436586065690716) (lf 15906250925))) (node (node (lf 13892722831) (lf 105015777091751) (lf 69825498701915) (lf 3506485)) (node (lf 51129505521685) (lf 15369609413) (lf 1892455) (lf 3424615)) (node (lf 30239724199943) (lf 6376005711) (lf 7449944113) (lf 116560447045686)) (node (lf 11879702695) (lf 119311441649815) (lf 1720444884831944766) (lf 11879702695))))) (node (node (node (node (lf 155655) (lf 11745419407) (lf 999917328870719638) (lf 141304358887615)) (node (lf 7674566190327676371080) (lf 105015642742935) (lf 69825364418639) (lf 3473719)) (node (lf 103914654638229) (lf 125908377247941) (lf 13208364209916567371814) (lf 3228009)) (node (lf 10847144912193109417990) (lf 14027448519) (lf 1657385143260479536) (lf 138550679928886))) (node (node (lf 13221568645) (lf 97318390276241) (lf 14832853147) (lf 3227907)) (node (lf 7748434236364146507923) (lf 12819325107) (lf 17114587351) (lf 3342661)) (node (lf 855771900466610318) (lf 15503777927) (lf 1621353597059760168) (lf 3424627)) (node (lf 10920940892388331929636) (lf 14027448465) (lf 1728691) (lf 139653278580836))) (node (node (lf 13355786375) (lf 1482805) (lf 68725987057741) (lf 3326229)) (node (lf 117110136348821) (lf 1564735) (lf 8302034753247350751392) (lf 3539285)) (node (lf 55528357437477) (lf 1044953874766020744) (lf 8389500973) (lf 3441023)) (node (lf 163831125229612) (lf 14430134419) (lf 17114833147) (lf 163831125229612))) (node (node (lf 86321394720901) (lf 846777897163456660) (lf 123709890863261) (lf 3506473)) (node (lf 14429642887) (lf 21475344432) (lf 13134568226422340206660) (lf 3539297)) (node (lf 125905692565637) (lf 14832771277) (lf 69826438291503) (lf 1884262)) (node (lf 15906218125) (lf 972894631594852500) (lf 141304224653501) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 1450033) (lf 15101272279) (lf 1153061709118423230)) (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 15101321435) (lf 3309887)) (node (lf 8117414157133615939732) (lf 1630279) (lf 128108608413863) (lf 3211631)) (node (lf 100616656707719) (lf 14966972615) (lf 1007715) (lf 126458065109076))) (node (node (lf 13221666949) (lf 3691421747) (lf 14698569883) (lf 3326211)) (node (lf 46732801122323) (lf 16845856923) (lf 53332690051153) (lf 3162443)) (node (lf 999903581619536014) (lf 14027382981) (lf 1908967) (lf 3187075)) (node (lf 10920940892388331913224) (lf 123709085556881) (lf 17181769944) (lf 10920940892388331913224))) (node (node (lf 13356032135) (lf 1387137825643986964) (lf 68725718556701) (lf 3293467)) (node (lf 954862087519248530) (lf 8523341879) (lf 1859683) (lf 3473751)) (node (lf 55528894341157) (lf 181425459019852) (lf 139104127590573) (lf 1179664)) (node (lf 12483674284) (lf 51132995624981) (lf 17114816699) (lf 12483674284))) (node (node (lf 112710479126669) (lf 1396149973036711974) (lf 139103053717661) (lf 3309867)) (node (lf 1270046982634954770) (lf 21475229728) (lf 130307766132933) (lf 3375461)) (node (lf 1026919682631049348) (lf 13758931085) (lf 131407143362735) (lf 116558702215196)) (node (lf 7449485359) (lf 52232641470487) (lf 1153060609606779068) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 3288703017) (lf 1777877) (lf 141304359002337)) (node (lf 10403094675) (lf 12416639145) (lf 140202833862863) (lf 3440961)) (node (lf 12819112087) (lf 56630687883271) (lf 1071984270166999206) (lf 3408241)) (node (lf 127005338427527) (lf 16040714383) (lf 811059) (lf 126458199326806))) (node (node (lf 1543577607) (lf 3691405331) (lf 53332555817045) (lf 3514795)) (node (lf 46732801122309) (lf 139100906021021) (lf 1585320401457348688) (lf 3293515)) (node (lf 53328528777233) (lf 14564253833) (lf 15638241449) (lf 3416479)) (node (lf 101716168319113) (lf 6107603027) (lf 140753059381432) (lf 101716168319113))) (node (node (lf 92918464454791) (lf 103916265447589) (lf 123709890977949) (lf 3211559)) (node (lf 47832446984211) (lf 140200551866551) (lf 15436906723) (lf 3277149)) (node (lf 99517413531813) (lf 14631420108) (lf 138554371571884) (lf 1277980)) (node (lf 7315234853) (lf 1531274456545771540) (lf 1711436586065690716) (lf 7315234853))) (node (node (lf 9731956871) (lf 11437260579116744491030) (lf 9298154428528259072156) (lf 3391797)) (node (lf 102814874558611) (lf 1459212463857246212) (lf 1062977070778040484) (lf 3539301)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 139654017433774) (lf 138548935098396)) (node (lf 4228243471) (lf 1540282755446259734) (lf 69827243532351) (lf 4228243471)))) (node (node (node (lf 4630814725) (lf 401449) (lf 104576584825608357357961242) (lf 3162371)) (node (lf 12013723795) (lf 8254906427) (lf 14967070935) (lf 3547567)) (node (lf 14966546583) (lf 15503843527) (lf 7047274597) (lf 3506545)) (node (lf 1035927981531652230) (lf 6510223437) (lf 2056403) (lf 138553498501216))) (node (node (lf 4764917767) (lf 12550856883) (lf 68725718605853) (lf 3227913)) (node (lf 117108525670547) (lf 139100905906333) (lf 1585320401323032608) (lf 3391829)) (node (lf 15100813469) (lf 1044953874766020804) (lf 8389501029) (lf 3539325)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 8389615675) (lf 8560118005452542083208))) (node (node (lf 9731907717) (lf 846777897163571364) (lf 123709890928845) (lf 3375401)) (node (lf 12282159251) (lf 17114325175) (lf 59930162520101) (lf 3408225)) (node (lf 125906229469349) (lf 6241755205) (lf 7449927727) (lf 1736788)) (node (lf 12684992677) (lf 121510599237843) (lf 208915598770268) (lf 12684992677))) (node (node (lf 11745222791) (lf 105015777091735) (lf 53332690001999) (lf 3522869)) (node (lf 10478164982626875768844) (lf 13758931077) (lf 57731273252903) (lf 3457383)) (node (lf 56628540203047) (lf 7449747535) (lf 7449747505) (lf 117659958689846)) (node (lf 12819243183) (lf 999917878962176198) (lf 1720444884026638398) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 16040452263) (lf 14564384981) (lf 140204578824383)) (node (lf 7674638247921714299016) (lf 855785096552530086) (lf 12913288357382577635406) (lf 3506487)) (node (lf 121506840682645) (lf 117111747289221) (lf 13208337187768711561254) (lf 3342697)) (node (lf 100617059377319) (lf 14966989007) (lf 1657385143260282928) (lf 139650191573046))) (node (node (lf 11074117765) (lf 97318457409704) (lf 14967070931) (lf 3252619)) (node (lf 1220629) (lf 12819325083) (lf 17114587343) (lf 3211591)) (node (lf 999887088542466190) (lf 127008023109831) (lf 15638257893) (lf 3539315)) (node (lf 89464347790445215167578120) (lf 123709085573265) (lf 137454121795762) (lf 138553901154406))) (node (node (lf 11208351879) (lf 29140480991253) (lf 53332555702301) (lf 3211543)) (node (lf 117110136283269) (lf 4228341815) (lf 9445746397716005191840) (lf 3359063)) (node (lf 29139809902597) (lf 1044953874766004360) (lf 68726792429645) (lf 3473791)) (node (lf 1433773) (lf 14698569875) (lf 16980599003) (lf 1433773))) (node (node (lf 95117487743109) (lf 1499191) (lf 139103322218653) (lf 3522857)) (node (lf 14429905047) (lf 21475344416) (lf 13134568226422340206628) (lf 3228003)) (node (lf 125906229436549) (lf 15906513101) (lf 13503584176538181550126) (lf 2064508)) (node (lf 1433647) (lf 990909030104334484) (lf 141304224522429) (lf 1433647)))) (node (node (node (lf 9798992004) (lf 3288719401) (lf 1777879) (lf 1153061708313116862)) (node (lf 1204243) (lf 855784546461073558) (lf 123710025162959) (lf 3350935)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 127008828350631) (lf 3285391)) (node (lf 127005875314855) (lf 16040714439) (lf 1007699) (lf 138552693194836))) (node (node (lf 13221798021) (lf 3959857203) (lf 16846119067) (lf 3350935)) (node (lf 29139004465157) (lf 9224227824150620029082) (lf 53332690051105) (lf 3195211)) (node (lf 999903581216882830) (lf 14564253893) (lf 15638257833) (lf 3219847)) (node (lf 101716168335525) (lf 15101206673) (lf 17181769912) (lf 101716168335525))) (node (node (lf 7305658333200028598407) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3522845)) (node (lf 954862087049461892) (lf 8523341871) (lf 6913040483) (lf 3490135)) (node (lf 55528894275589) (lf 1695949) (lf 130307497500845) (lf 116557896908816)) (node (lf 1417261) (lf 46734814781461) (lf 16846119099) (lf 1417261))) (node (node (lf 95118293049477) (lf 1396149973036711958) (lf 139103053652125) (lf 3326251)) (node (lf 10537361555) (lf 1613893) (lf 130307766132901) (lf 3391845)) (node (lf 1368103) (lf 15906611405) (lf 140203773255855) (lf 123155772080156)) (node (lf 4228243495) (lf 1540282755446358086) (lf 1139548160517701820) (lf 4228243495)))) (node (node (node (lf 2483134469) (lf 3288703017) (lf 1843417) (lf 17249067233)) (node (lf 12013707411) (lf 12416622761) (lf 15101321423) (lf 3473729)) (node (lf 14966841505) (lf 1468220762757849094) (lf 1044962122311188646) (lf 3441009)) (node (lf 127005875298439) (lf 8781650092566125265038) (lf 679987) (lf 139652339056726))) (node (node (lf 2617319431) (lf 12282405043) (lf 68725987057755) (lf 3547567)) (node (lf 10182836931262867980292) (lf 103915996946589) (lf 1585320401457348640) (lf 3342667)) (node (lf 6509830173) (lf 15637995657) (lf 15638241449) (lf 3441021)) (node (lf 6789194545579406164104) (lf 5704933395) (lf 2056315) (lf 6789194545579406164104))) (node (node (lf 9731907719) (lf 103916265447573) (lf 139103053766869) (lf 3227943)) (node (lf 47832446984199) (lf 17114325179) (lf 1876069) (lf 3293535)) (node (lf 95119098552453) (lf 1679437) (lf 1957999) (lf 1376296)) (node (lf 11879686309) (lf 1531270608053633044) (lf 208915598884972) (lf 11879686309))) (node (node (lf 113809185431687) (lf 105015777091763) (lf 1826911) (lf 3424565)) (node (lf 120407060603027) (lf 1459221259950268420) (lf 1044961022799544484) (lf 3359079)) (node (lf 56628540153895) (lf 1695823) (lf 7449976913) (lf 139648446742556)) (node (lf 7449600047) (lf 119311441748119) (lf 1720444884832075870) (lf 7449600047)))) (node (node (node (lf 9463472261) (lf 3288670225) (lf 14967087323) (lf 3187075)) (node (lf 14161207443) (lf 12819341499) (lf 17114587355) (lf 3178821)) (node (lf 14966841499) (lf 13893165191) (lf 57731273498665) (lf 3539313)) (node (lf 1384489) (lf 6510223377) (lf 2056371) (lf 139653010145376))) (node (node (lf 4765048839) (lf 12282388627) (lf 53332555767885) (lf 3326221)) (node (lf 117110136283283) (lf 851282596235411612) (lf 141302345490653) (lf 3424597)) (node (lf 15100813457) (lf 972891882010476680) (lf 7315693645) (lf 3359103)) (node (lf 8560118009301034123400) (lf 14698586323) (lf 8523833435) (lf 8560118009301034123400))) (node (node (lf 11342520453) (lf 846777897163571348) (lf 139103322218709) (lf 3408169)) (node (lf 14429642899) (lf 17114325167) (lf 55531981545509) (lf 3473761)) (node (lf 125905424130181) (lf 7315497029) (lf 8523735119) (lf 1753174)) (node (lf 11611185293) (lf 121510599237829) (lf 141304224768237) (lf 11611185293))) (node (node (lf 13892968591) (lf 101717107859607) (lf 69825498701911) (lf 3359031)) (node (lf 103914386186389) (lf 15369674949) (lf 56631493189671) (lf 3506535)) (node (lf 56628540137479) (lf 6375989319) (lf 7315726385) (lf 123157516910646)) (node (lf 11879702671) (lf 999917878962176150) (lf 14093884496544365527102) (lf 11879702671))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 14564384981) (lf 1153061709118554334)) (node (lf 7674638256168252850316) (lf 855785096552530070) (lf 123710025195735) (lf 3522871)) (node (lf 6936696433977169445004) (lf 125908377182341) (lf 13208364209916567142438) (lf 3309933)) (node (lf 96218610196615) (lf 16040730831) (lf 1657385142991847472) (lf 117661971955796))) (node (node (lf 13221601413) (lf 97318457409680) (lf 16846151899) (lf 3260675)) (node (lf 29139004465171) (lf 16845889723) (lf 9371954918371161194702) (lf 3227975)) (node (lf 999903581619568790) (lf 127008023044231) (lf 15638257893) (lf 3252619)) (node (lf 10920940888539839889416) (lf 15101206733) (lf 17248887001) (lf 139653412798566))) (node (node (lf 11208417415) (lf 169328347856932) (lf 68725987057693) (lf 3277079)) (node (lf 810733704834072708) (lf 8523341883) (lf 9445746397715736690848) (lf 3408215)) (node (lf 55528894308389) (lf 647245) (lf 13429788191944442740780) (lf 3506559)) (node (lf 1532077) (lf 981902380739747986) (lf 16980598971) (lf 1532077))) (node (node (lf 112709673787525) (lf 34638307680295) (lf 139103053717709) (lf 3195179)) (node (lf 118209782145159) (lf 175926021586976) (lf 13134550210374361710628) (lf 3309923)) (node (lf 810742502202318980) (lf 14832738501) (lf 140203773452495) (lf 2080894)) (node (lf 3288719399) (lf 990910679573102740) (lf 1153060609606910172) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 15101272277) (lf 1148555359906676926)) (node (lf 1543675923) (lf 101717107974313) (lf 140202833862871) (lf 3375425)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 131407143297191) (lf 3342703)) (node (lf 127004935774343) (lf 13893165199) (lf 1007667) (lf 139652204838996))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 9224371956933029675162) (lf 3416479)) (node (lf 46731190509573) (lf 103916399665309) (lf 53332689952801) (lf 3244363)) (node (lf 1318945) (lf 13356277897) (lf 15638257833) (lf 3375485)) (node (lf 101716705222823) (lf 1728595) (lf 17181638840) (lf 101716705222823))) (node (node (lf 1122313) (lf 169328347742228) (lf 123709890978005) (lf 3227941)) (node (lf 954862087519248516) (lf 11732696719070832541742) (lf 194620404039779) (lf 3539287)) (node (lf 10773132750418941878276) (lf 1794253) (lf 139104127393965) (lf 125353990062096)) (node (lf 3288703013) (lf 51132995510293) (lf 1144052860663316666) (lf 3288703013))) (node (node (lf 112711552966797) (lf 1396146124410372118) (lf 9298167940976811344076) (lf 3408175)) (node (lf 12550643867) (lf 55531042086981) (lf 130307497435301) (lf 3424613)) (node (lf 30239724216359) (lf 14832738445) (lf 139654017630414) (lf 125354795368476)) (node (lf 3154436111) (lf 1540282755446358038) (lf 1153060608667254972) (lf 3154436111)))) (node (node (node (lf 2483200005) (lf 401453) (lf 1794139) (lf 17249050849)) (node (lf 14161191059) (lf 101717040857256) (lf 17114603743) (lf 3506497)) (node (lf 10403111055) (lf 1468229558850871302) (lf 1071984270166769830) (lf 3457393)) (node (lf 819750800968704134) (lf 1712209) (lf 1666398938913718322) (lf 125359358771296))) (node (node (lf 4764803079) (lf 12550840499) (lf 53332555816989) (lf 3383707)) (node (lf 10182981046450943836164) (lf 139100905971885) (lf 12986944728738600452128) (lf 3211601)) (node (lf 6509830161) (lf 14564335813) (lf 1908905) (lf 3473789)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 8523849851) (lf 8560118009301034123428))) (node (node (lf 11342520455) (lf 101716973625493) (lf 121510733455517) (lf 3309863)) (node (lf 1252030384766599174) (lf 12819292335) (lf 59930430972003) (lf 3318163)) (node (lf 125905692598437) (lf 5436448837) (lf 8523735143) (lf 1474612)) (node (lf 12685025453) (lf 12544200348022960848916) (lf 208915598884956) (lf 12685025453))) (node (node (lf 11745239183) (lf 101717107957927) (lf 53332690034775) (lf 3473717)) (node (lf 1286173) (lf 14295867589) (lf 1062977070777794724) (lf 3408231)) (node (lf 56627600613383) (lf 5436465223) (lf 7449976881) (lf 100067638165556)) (node (lf 91277957943850287122137102) (lf 122610110881991) (lf 1720444884832075838) (lf 91277957943850287122137102)))) (node (node (node (lf 10000343173) (lf 401425) (lf 14832853203) (lf 3195139)) (node (lf 12013756563) (lf 12685107355) (lf 140202699579599) (lf 3227973)) (node (lf 12819030159) (lf 15503909063) (lf 7047274537) (lf 3359091)) (node (lf 26940786663461) (lf 12396644407632502292496) (lf 1859795) (lf 126459138850916))) (node (node (lf 10134560903) (lf 12550824083) (lf 68725987057749) (lf 3178773)) (node (lf 99516339626117) (lf 1135011022429913260) (lf 141302345474209) (lf 3473749)) (node (lf 1351717) (lf 1044949476048404616) (lf 7315693613) (lf 3383707)) (node (lf 8560118009301034107016) (lf 14295916691) (lf 8523833403) (lf 8560118009301034107016))) (node (node (lf 11342585993) (lf 828761849185206420) (lf 123709890928797) (lf 3424553)) (node (lf 118209782145171) (lf 1144019321196298414) (lf 57731139018789) (lf 3490145)) (node (lf 99517413499013) (lf 7315628109) (lf 8523735087) (lf 1835104)) (node (lf 15906218149) (lf 990910679573217476) (lf 141304224768189) (lf 15906218149))) (node (node (lf 927837190414786694) (lf 105015642841255) (lf 69825498701903) (lf 3408183)) (node (lf 103914386186381) (lf 14295801989) (lf 61029808136231) (lf 3539303)) (node (lf 10846928735012546469894) (lf 7449731143) (lf 7047094321) (lf 125356540198966)) (node (lf 16040468655) (lf 972895731106496662) (lf 141304358985967) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea6186847b07d9 0x1eae06980d50009 0x2fc0af82b504c5 0x1eb611a828682bf) (w 0x1ebe05f815904c5 0xfba3d8c5b70bf1 0x77408347b38762 0x16342fc47b583b6)) (q (w 0x1ee6297833e8f6f 0x1c4c3ddc7330dd9 0x1c61b580708f7b 0x1b121b5c49f07f5) (w 0x1cfc33e47bf8e7e 0x1f0e39987308f83 0x1f1e2e987c58db6 0x10741a947c9896a))) (q (q (w 0x41c085836f0f97 0x1f3e2d085128f9b 0x181a3e8c5570bed 0x163c13647d38b36) (w 0x18cc3a186850bf2 0x1f5636486cd0c62 0x323ebc59507dd 0xf8401587d98176)) (q (w 0x166c1f047db87be 0x170c2f347dd8bce 0x1f861d883d28fbf 0x1cbc3f1c73f0e79) (w 0x3b405c81068fcb 0x123418c84008fcf 0x31417f83e28fd3 0x174c3e187128fd7)))) (q (q (q (w 0x18443ef47ed8b02 0x1fbe26685008fbf 0x1d7a3f8c4130eb5 0x14dc2d947f3882a) (w 0x1b1439f86b88feb 0x1fe639986908fef 0x1b623fdc5c30bd5 0x1ffe39e87fd8e7e)) (q (w 0x1c7c2cb48018972 0xadc2f5471f8c6e 0x16aa401c6130b86 0x1e6c29588058c22) (w 0x19d2403c7990f3a 0x1c6436548098e52 0xb6c145480b8df6 0x203e16d8286901b))) (q (q (w 0x1b6c408c7330d75 0x205629887609027 0x1b1240bc80f0ecd 0x206e1f688198ffa) (w 0x1b7a40ec31f0a29 0x208634b881f8dc2 0x1fe433948238972 0x205e40b8758904b)) (q (w 0x1af2413c31f07fd 0x12441fe48298e52 0x20b639c85d69057 0x17a2417c2f707bd) (w 0xc8420048318b86 0x17e241ac4a31067 0x1cfc34748378596 0x20ee30987fa9073))))) (q (q (q (q (w 0x35a41ec73f0e5d 0x1f04347483f8c8a 0x210e0a981ca9083 0x9aa322c64501b1) (w 0xf9a0f7c1f303de 0x19f413541f385ee 0x8b42fa82ce908b 0x1cfc38842cf8b1e)) (q (w 0x16c2424c6f5108f 0x1b5c359484b8a6e 0x21360e1834b0cd6 0x2f4427c23904b9) (w 0x214e05e800c90a3 0x19b242ac3210019 0xfb2336c1c30c5a 0x164c27348578f6e))) (q (q (w 0x216e15c85ea90b3 0xd4a42ec46b07c1 0xd0a42fc45708d2 0x1922430c34106c2) (w 0x7540e546498c5a 0x2196399867290c7 0x219e36086e10cf1 0x8ac1ea88698496)) (q (w 0x1bc438c86be90d7 0x21be27383d510db 0xffa438c8130975 0x2ec1f348738642) (w 0x1d9a43ac2f708d2 0xae412e48778b86 0xb4e16981ca90f3 0x1cf243dc53b0ec1)))) (q (q (q (w 0x21f617488399072 0x1b0243fc82505d5 0x18442d648818dc2 0x221621f87649107) (w 0xffa443c2950b59 0x14e42f748898b46 0x223624884009117 0x17e2447c73f0de9)) (q (w 0x168c14448918b7a 0x225622c83529127 0x70a44bc59507a9 0x117441d466b8cd6) (w 0x1cf6423873c9133 0x63c0de48478bee 0xd9c1a9489b8a5e 0x3d4217489d883a))) (q (q (w 0x1bd428040f5878a 0x1edc1f7489f8c6e 0x21e611a88789143 0x1cd2451c84105c9) (w 0x217c3ed48099012 0x229639487348fb7 0x214a453c8090bad 0x21fc1274853818a)) (q (w 0x98243fc1470436 0xd8c16083450042 0x3417b83e708ce 0x168c1de83bf06a6) (w 0x22ae21085a49153 0xbdc00683530472 0x22a41f183e105fe 0x3041f348a990a6)))))) (q (q (q (q (q (w 0xd4c006846905ee 0x22b63ed83bd077e 0xd4c457c46903e5 0x209412448b1877a) (w 0x22d610d82ea9167 0xf8245bc12f05d5 0x175244ec3e3113a 0x1f0439748b98fca)) (q (w 0xb2c45dc5d704d6 0xa443ac48bd8b6e 0x9aa460c757117f 0x228c13548c38596) (w 0x1d82462c2cb1147 0x14e429d88c789e6 0x1fe63fc87309193 0x1ccc32e48cb85ca))) (q (q (w 0x148412381a30ce6 0x1a4a466c1470436 0x233e175865f0e52 0x129a468c3690aa5) (w 0x4ac091838b0852 0x29445982ea91a7 0x13d2459c21f026e 0x51c3b088d585fa)) (q (w 0x4d443f48d7827e 0x30446a87530ec2 0x119c1f380a50052 0x229c3b248d985ee) (w 0x2942188467049e 0xf9a453c3e307be 0xea41b1874b1166 0x22c2459c2f7068a)))) (q (q (q (w 0x72445487db0186 0xa5a3edc197038a 0x22ca454c265033a 0x104c45487550362) (w 0x1d82454c7570456 0x22cc01088d5119a 0x183c3b348b18826 0xfb423a847d1167)) (q (w 0x175c39786370d8a 0x1d9422388b10b1e 0xa4c13c875511b2 0x5b43ab88a90eb2) (w 0x1f6a46cc4130b62 0x104c2d882950522 0x229c2cd88d88fb7 0x5b4458858f0b2a))) (q (q (w 0xa4c3aa88d705ee 0x104c2d888a90eb2 0x16d445348b18eae 0x22c400683bf0b4a) (w 0xa4c13b875511ae 0xc2c17b88a90eb2 0x1d5c20985b10096 0xfb42ca8248914f)) (q (w 0x18dc31886c50cea 0x11f42eb872f0e6a 0xf843b38447014a 0x171421085c90eca) (w 0x228a210c3bd0b6a 0x22f43b3860f0586 0x10c422a8765026a 0x8a4209889d07c2))))) (q (q (q (q (w 0x22ca44ec3bd0b4a 0xf7c09a841d118a 0x3412082ff0546 0x9dc3ac889d012a) (w 0xef421085a50452 0x1f6c3ab88a706a6 0x1d742d888ad0ea6 0xc2c18f831b0826)) (q (w 0x143c285804b02da 0x9e409644218a1a 0x227613b82968fb7 0x18cc3a186cd10ad) (w 0x9ac34086850c62 0x1b2242bc2cb08fa 0xfb43a188a38e52 0x163c2ca8837114f))) (q (q (w 0x181a42bc47d10ae 0x1ca434048a98b86 0x17e413586818e86 0x22c63938622915b) (w 0x21ea459c0050cd2 0x77c2a948d789e2 0x6fa46cc4f109ea 0x236e2a981d903be)) (q (w 0x92a46ec2b70395 0x1b1433983ed0b2a 0x196c32e86370c5e 0x197a46fc1470346) (w 0xac446e465f8e52 0x1445886ae91bb 0x1cbc2e948b18696 0x188441f48e18c6e)))) (q (q (q (w 0x12ca41fc0050c3e 0x1cc42eb47c78f8e 0x1f142eb48e38c5e 0x19f63fe867c91cb) (w 0x23623fec84304bd 0x8ac12348e7860e 0x23ae39386ae91d3 0x97a476c58b09c9)) (q (w 0x11f41f648ef846a 0x211631b884491e3 0x23ce0788459085d 0x13ca47ac54909e1) (w 0x164c13548f78a92 0x23ee115826a91f3 0x23f615982bb0395 0xdca44ac46d1129))) (q (q (w 0x72c006854f0056 0x3c4077809306a6 0x225447e8111021a 0x342e280f491ff) (w 0x23fc035806306a6 0x51c27348ff912a 0x49415282de9203 0x18b431542a58256)) (q (w 0x18b611c80a28c57 0x6fc27a81d911a1 0x240e14a815b09e6 0x1bb41e8859109c5) (w 0x72a376c62f0d76 0x97c12e82d103b6 0x32482c2350f5a 0x1692483c0bf0172))))))) (q (q (q (q (q (q (w 0x207c25949098476 0x1cba486c7471217 0x14e446b490f8f7e 0x244637086cc91af) (w 0x235c2ed49138d0a 0x1ae439783d105da 0xfb248ac43f0762 0x245648a86370d8a)) (q (w 0xb9a48bc30b0762 0x16242b284af03ea 0x1c2c17a85210b06 0x1ab430e86210d3a) (w 0xd4c1aa834b0d56 0x1d54307821b0b92 0x17c427c818d05b6 0xbbc46c876083eb))) (q (q (w 0x1894357834b06aa 0x1d641f887ab0c46 0xbb400c88d703ea 0x1c4c35e83d107a6) (w 0x18bc31886c50d22 0x1cbc39887350c6e 0x1434287850b0616 0x1d9421f83b10636)) (q (w 0x11dc23d84210eb6 0x22720fac31f0eba 0xf142e485a504a2 0x16c40068353035a) (w 0x1d84196802d05f2 0x176c464853b11ae 0x186421f891703ea 0x142c02584a90eca)))) (q (q (q (w 0xc7c3ae831b0a1a 0x3a2310c4210eb6 0x64446981290132 0x1d4c47f82030402) (w 0xe7409781350e96 0x12a425984b5072e 0x1d743b3847d0096 0x1c2e05c884e8133)) (q (w 0x17e23d5c30b10ad 0xa1c2d282c30b6a 0x227611e8091012e 0x4bc2d280a10215) (w 0x23262fc82e90b6a 0x232416180db050d 0x1fa44ec23d113a 0x3b4085812d0272))) (q (q (w 0x1d8429088de9193 0xbb42ee84f111bf 0x29404b83d50b4a 0x230413e82791192) (w 0x1a3c0b6823d113a 0x1d0c36286370d72 0x1d9c1f686c90c62 0x23f43ac83b10c22)) (q (w 0x13d446f46c98436 0x2276052802b0052 0x1484464c1470345 0x43c21585a491bf) (w 0x152401285dd06a6 0xc042eec4f509e2 0x9dc44e88df0ec2 0x1d640b6830b1182))))) (q (q (q (q (w 0x245e11d81ca91ff 0x1d84278854b0bba 0x23f4185889d11be 0x246605f88788bbb) (w 0xcb448c85dd0ead 0x1b2400688ff0b62 0x6443aa88fd0436 0x1d4c3d58759031a)) (q (w 0x1b6404c84310882 0xfb436286370cb6 0x1884308876708fa 0x1434285804b02da) (w 0xc7c3ae83b10636 0x26618584210eb6 0x1b1431b872f0bad 0x16dc1d885dd87da))) (q (q (w 0xc7c3ae4621887e 0x23fe16588fa8d93 0x1f343ac819111f9 0x4bc09a87530f56) (w 0x1b641e984b5014a 0xfb436286370d72 0x18443b384a70852 0xe2c23a816d0952)) (q (w 0xc7c3ae83b10132 0x1f3618584210eb6 0x1d643ab88c10f59 0x1f3448a87649237) (w 0x26423a850d0a16 0x1d6c18f875d0762 0xba3e6c30b0842 0x1b40ef8333065a)))) (q (q (q (w 0x16c410d85ed113a 0x23f448d800d0396 0x8f411d82770eaa 0x6340c8827f0502) (w 0x10942e287590b4a 0xc7c3ae84a70f56 0x1d4c3b286110ece 0x1f342188441087e)) (q (w 0xc2c04c84750716 0x142c025816d0952 0x266210875b0a1a 0xf4a13fc5c50b49) (w 0x72a140c4410162 0x17142e383530a9e 0x225447e85ef0bd6 0x6240c88296884b))) (q (q (w 0x174a212c243084a 0x1d9421f85b711ae 0x16b418d832d084a 0x264286850b0b56) (w 0x1ae414087530e5e 0x11f41f686c50c6e 0x10843ad83b10616 0x16b442b88c0884b)) (q (w 0x142c0b6830b084a 0x1f1425d44258132 0x1d9c21286c8894f 0x9e445d8758884b) (w 0x16b41fb860d0586 0x16541d8875d0b56 0x1b2621f816d0b1a 0x1b141f6847503e9)))))) (q (q (q (q (q (w 0x14ec2ed872f0c6e 0x1d7419684f50ec2 0x143418581ad063e 0x1094364843f0ba2) (w 0x16ac28784210eb6 0x7d604c850b0b5a 0xfdc2da85dd0eb9 0x9e4306860908ea)) (q (w 0x1776121830b052e 0xfb436288d711c1 0xfdc2da875d065a 0x804306860908ea) (w 0x18de025830b032e 0x18dc13285dd1181 0x1b2421f850d03ea 0x143c210875b084a))) (q (q (w 0x26428585ad0b56 0x18cc34288fa83eb 0x143616183ed0d9a 0x177625a882105c9) (w 0x143431bc2950ead 0x1d743ac81970762 0xfdc13c84750402 0x16ac2d686070c12)) (q (w 0x12c0b6830b0b86 0x14340fa87648a1b 0x10843ad8099084a 0x12d204cc50f0a16) (w 0x14ec3bf41f59036 0x10961d883ec8843 0xb92286c8cb0bad 0x1b26124850f904a)))) (q (q (q (w 0x12d23d5c8e50969 0x101c2d547c59032 0x206e20985aa8f9b 0x65a042c0690109) (w 0x72a0d7c1f9035e 0x1fe42ea48578b96 0x22ee489826e913b 0x1752465c5430ba9)) (q (w 0x126c1fe48d78aee 0x23961ce84b891c3 0x1cd248ac53b0ba5 0x174c1ec891b9052) (w 0x13cc27a853905da 0x175c2c683d287b3 0x18cc39a86c1123b 0x18ce33a86790c62))) (q (q (w 0x188e31286230009 0x189631886bd07a5 0x175c12487350b2a 0x1fdc47846318c66) (w 0xf4a33ac3b107a6 0x3bc09346bd8b2a 0x188623e86208d83 0x174a48fc0d104e1)) (q (w 0x8d412d492186ba 0x199631a86649247 0x72a343c6350d0d 0x18d433d49258312) (w 0x22ce45981c2924f 0x23ba494c1611245 0x18cc124492b8522 0x70a497c58f125b))))) (q (q (q (q (w 0x246c1e946698cd2 0x138a499c5d31263 0x1abc1a549358b16 0xad415781ca8d5f) (w 0x24de3fc85da855f 0x1ff62ce82a10ff9 0xf4449cc58d0bad 0x24ee31786bb0e62)) (q (w 0x1b7438bc7190e2d 0x24f625d85890dbb 0x172424e80f1085d 0x250610d88de927f) (w 0x1a642c486350e39 0x250e014825c8c6b 0x9024a2c1db04b9 0xa44491409f813e))) (q (q (w 0x251e07782ac8483 0x13ca4a4c2910f59 0x163c2fc494b8a96 0x253e21e83d0929b) (w 0x186e30e861b0009 0x187631786bb07a5 0x169235dc69105d5 0x1efc3384951813a)) (q (w 0x198638c866092a7 0xfc24aac4410969 0x1f1447849579176 0x187434847c588fa) (w 0x170c304495985d2 0x25761d888f092b7 0x16c24afc58f0be9 0xc1c27a49618826)))) (q (q (q (w 0x2596034808692c7 0x259e124858f0bad 0x18be31786730e62 0x1692339c69105c9) (w 0x183a398c3bf047a 0x19e44b3496985aa 0x208425d49678e72 0x1cfe39f865a92d7)) (q (w 0xec422088710501 0x24b6058892c90e3 0x91a4b6c0930249 0xaa42d2450f8a1e) (w 0xa7c15f42ab8556 0xafe2e58968853f 0xbaa03fc20300fd 0x12ec36f86e10d2e))) (q (q (w 0x9cc48983f08d2f 0x1b7e39c891484e7 0x160a4b4c1db0581 0x20da4b7c5f50e7a) (w 0x25ce23e89718b6e 0x9c24bac7f30b55 0x181a4bbc2e91082 0x2644ba4979892e)) (q (w 0x10542d5450b8a16 0x25f614885ac92f7 0x68a4bfc2ed07cd 0x18543af49818cca) (w 0x26428587671307 0x26161dd83e28a17 0x1392496c44b1259 0x262612589878b26)))))))) (q (q (q (q (q (q (q (w 0x1a6c394867b0dde 0x160a33dc73b0e6a 0x162c2fe4847908e 0x1f409445fd8a02) (w 0x262e03b808880fb 0xf4a4c6c5570be9 0x1cf42c3498f8896 0x264e39487429323)) (q (w 0x14524cac4110b5d 0x1bba4cbc52509a2 0x12341fd48a5914a 0x8d44a182409333) (w 0xf0424383fa9287 0x37c1e183fe9337 0x1b1639f86c4933b 0x1fde3d987f707a5))) (q (q (w 0x1bd24cfc4970c15 0x14ec28185d5107a 0x14c42d8483d899a 0x175a4d1c4151343) (w 0x12c14449319262 0x11cc26049a58092 0x26a61c68572934f 0x158e2b085631099)) (q (w 0x14024d5c5910a09 0x144a4d6c5831092 0x14ac2d849af89a2 0x1c524d9c4151363) (w 0x1c5637c85830e52 0x224c14382010331 0x1c5428149b58b46 0x16dc2ab883c8e2b)))) (q (q (q (w 0x155c29d8714907b 0x1ef42c149b7899a 0x1b8437e85048f7b 0x1402366c6cd0b26) (w 0x1b3413946e18b16 0xe9c264427387e2 0x17624dcc4610d9b 0xbbc2a283d71236)) (q (w 0x1bbe39486ee8bb3 0x1be2436c86d09c5 0x1c6437d49939326 0x1bd639f86f48df7) (w 0x1bc239fc53b0ba9 0x14942d846f18e32 0x97414e89688e33 0x644142496984be))) (q (q (w 0x26ae4d583f09377 0x26f600f802104c5 0x1e2a4dfc5550a21 0x7ec43149c18aae) (w 0x270e021851490c7 0x97a4e2c5a104b5 0x18ac00249c78b42 0x27260ca82888c57)) (q (w 0x175a169c2d905a5 0x72416049cb8896 0x273e0b2825e939b 0x18244e8c2050509) (w 0xa224e9c5c305b2 0x275611a87ad0402 0xb9c4ebc8390bf5 0x140a4edc55713b3))))) (q (q (q (q (w 0xc8c1a149dd899a 0x25164a2825e93bf 0x27860b682c30515 0x22724f1c5570b05) (w 0x1a6c34c49e58a76 0x279e16182848d33 0x8924f4c2d30f59 0x275448249eb83aa)) (q (w 0x27b62db85d6920b 0xe5210ec21d0e95 0x274c46e439580f2 0x11404049ef846a) (w 0x25c2d249f18082 0x27d62da85a493e7 0x2c4fbc0070191 0x27ee023828493f3))) (q (q (w 0x1be24fec9930bf5 0xc2c4df46f98e52 0x27fe058898e937f 0xb9a3fbc3b10fed) (w 0x1ec2173c53b126e 0x23ac34f47b19172 0x150445cc2f50696 0x1a6417448eb8a76)) (q (w 0x72c16a860a9403 0x7740b44a0390ae 0x9c0384025804a 0x1c6022807e804f) (w 0x27a03fc4090fd1 0x38c41a409f8552 0xaa602b889a83bb 0x212a3f4c2911285)))) (q (q (q (w 0x146c4db48358526 0x20f628d883c9137 0xb3a2ecc4490bb1 0x18a400242cf8456) (w 0x187e30f80048c53 0x70a002c6270009 0x19bc0fb41c38cce 0x189e355834a83ef)) (q (w 0xd2a333c6ad0695 0x1acc1a5466f8d62 0xd2e35a834a8d57 0x133a20dc6d10835) (w 0x1ba426746ad8dca 0x133e37384ce8d63 0x165a359c7210b2d 0x1c942cb46b58e46))) (q (q (w 0x106e399841a8b2f 0x1ad2359c7330d65 0x1a6c32646b58e52 0x189e39586268c9b) (w 0x70a30fc72d0c3d 0x1cb433341c38e5a 0x18ee393863a8ccf 0x1952327c7270c9d)) (q (w 0x1c9c34f46558e4e 0x1a7e39386a68d37 0x1ab2353c7270e05 0x1c3400246ad8e4e) (w 0x19be386866e800b 0x192a320c6d70c81 0x1b5c350464b8dae 0x1b4636b86d48d43)))))) (q (q (q (q (q (w 0x1aaa314c6d70c51 0x1a3432c46ab8dae 0x190e34686428cb3 0x240a31ec68d0c79) (w 0x51c4c4468d8a66 0x1b5e0a384e88dab 0x1b960a38859048d 0x1b9e1df82ff0019)) (q (w 0x1ba6117822d1165 0x1c0e1278249028a 0x1b9643287bb0dc9 0xbac386c62f0d21) (w 0x91a390c0b10896 0x1cd449386ef130e 0x148429d85d50e76 0x63428a4723828e))) (q (q (w 0x1c9e343826c8e4b 0x25a414247298e92 0x122424983528e57 0x15440f085ea8e5b) (w 0xf9c1b4859b0e67 0x216622e87dd07c2 0xaa40dd81d502d5 0x972481c18f0a5e)) (q (w 0x16742e589450582 0x56c11c825e8b97 0x261e16982869287 0x262611a815904bd) (w 0x1eca399c7330bcd 0x1bc427249b78faa 0x91c2c58677140b 0x14ec0a385210e46)))) (q (q (q (w 0x20da391c7230b1e 0xa412d4a078b7e 0x282e34e82f29413 0x139427186270292) (w 0x16e421f84430732 0x1cfc2ed85890b16 0x1a543dd87c30e2e 0x14ec29082eb0d22)) (q (w 0x162c2e94a0d8436 0x283e3dd87c309ca 0xed61da83b31161 0x1542508c6650355) (w 0x225c1244a1383be 0x18c250ac8651022 0x5dc4594631925e 0x170c305492f82e2))) (q (q (w 0x28662aa8582942f 0x140a50dc04f0115 0x2876266855702ea 0xd2a448c4791121) (w 0x17b250fc3990736 0x1ac13085510b3a 0x96088802500d2 0x2772510c59b07fd)) (q (w 0x8dc4a34a2382ea 0x126c1e088f2944b 0x37405148f38b8a 0x2e407682390786) (w 0x1aac3838546944f 0x22443ff84b48e0f 0x9b23ffc43308f2 0x11e425a4a298466))))) (q (q (q (q (w 0x222e218888a9457 0x28aa516c5550b0d 0x7540b44a2b886e 0x28c625183fa945f) (w 0x1334519c1750a09 0x28de18e833c946b 0x28e623580c307c1 0xdaa51dc36d0bd5)) (q (w 0x119c4174a3d8632 0x290606283e0947f 0x290e250849b06a5 0x291626685570a01) (w 0x22a523c17304dd 0x202524c06300b6 0x20ca525c07300d2 0x16dc39f483381c6))) (q (q (w 0x14ec21f8a0e949b 0x21ce0718872941f 0x32527c5bb0bad 0x17da528c0dd01c6) (w 0xfea0f5c1e903d6 0x18ac3514a53863e 0x285a52ac01905e6 0x81446e4a5785b6)) (q (w 0x151417786ec94b3 0xe401d850494b7 0x297626684e28a0b 0x297e130859d0bd5) (w 0x1442530c35f09c5 0x24d42ea4a63863e 0x2996016800c926b 0x1002533c0e50519)))) (q (q (q (w 0x17da534c30b08ea 0xe5c1a14a6b8b7e 0x834109866a94db 0xc8407383fe8427) (w 0x29c61d983d094df 0x138a539c5c70bd9 0xd5c2e98a75914a 0xeec5294a778a8a)) (q (w 0xc2c2004a53880a 0x248c3f4816894f3 0x16642894a7b8522 0x29fe34386fe94fb) (w 0xb92286c4470a19 0x11e4355489d913a 0x11e43574a8188fe 0x128c3c7447988fe))) (q (q (w 0xeec20383e09507 0x2a1e2aa85fa950b 0x203a410c8210969 0x18444184a8981ca) (w 0x14e421886ec9517 0x1bb62e18a8b0bd6 0x12d2546c43f0969 0xc641a94a8f888e)) (q (w 0x1a3c3e0826c9523 0x1fae1dd87ea9527 0x24de2a1893705d5 0x2a5618c84a107f5) (w 0xd0254bc3a30685 0x65a54cc8610612 0x2a6e28a8511040a 0x2a761a180230675))))))) (q (q (q (q (q (q (w 0xba254fc3090675 0x5d44bb4aa18d1e 0x2a8e05e83e292ef 0x12d4409c81307a5) (w 0x2826504825c954b 0x22a4553c2070ae1 0x28ec5454aa9942e 0x253e408894e9477)) (q (w 0x17d2555c3c30019 0x7f44f54aad8b6e 0x27bc53d49eb8106 0xabc12e4a7b8522) (w 0x77c1204aaf8186 0x170c4f78a7b0bd2 0x1a4a53dc2910c22 0x1a641754ab18df2))) (q (q (w 0x15ca559ca230dfe 0xf418a4ab5870e 0xb240bd826a956f 0x2aee0be826e9573) (w 0xdee1bd83770a01 0x76044801d010d 0xfea55ec1850509 0x15542814abf8932)) (q (w 0x2b0e28585129583 0x5a2562c5f10a22 0x4d44aa4ac785fa 0x2b261d084c692ab) (w 0x16dc4b74acb892a 0x185c2d74acd8aae 0x2b4630a85ae959f 0x211a1c5c38b0651)))) (q (q (q (w 0x2672423c53b0b6e 0xf1c2d2499d863e 0x2b5622e83e695a7 0x17ea56bc4eb0e65) (w 0x1c5c2c34ad98e8e 0x270e02089c295b7 0x29d629d8a750bb5 0x2b7625a881907dd)) (q (w 0x1622471c8e30e81 0x18f40304adf873a 0x87c1ce893c80c3 0x2b862ab85fa8c7b) (w 0x2b8e2c386dd0975 0x2b1a452c8a50bb5 0x271c27a4ac785fe 0x186c34e82f495cb))) (q (q (w 0x129e25385da8d3b 0x144a573c37f062d 0x2b6204cc5110132 0x13442794ad99222) (w 0x149426884f095d3 0x1dc0fc808095d7 0x274610389d095db 0xf9a577c3bb07fd)) (q (w 0x265a563c413158e 0x27ec4a44af1832a 0x11c0cc49fb846a 0x1494268809895e7) (w 0x2bde29285ac95eb 0x140257cc55d0be9 0x11c21f9c3f31016 0xc7c19d4afb869a))))) (q (q (q (q (w 0x1cf42c04afd881a 0x2bfe1dd83de8e7b 0x14c4580c40d0b61 0x2c1620689b09607) (w 0x2c1e20782fd07bd 0x24a2584c45d0bdd 0x2fc4e74929856a 0x2bbe0738aee9617)) (q (w 0x2232586c0e10511 0x8d44d2840b01ce 0x133428d84e4911b 0x2c4626885a4961f) (w 0xf82589c22b0491 0x1f5258ac3df0056 0x17da58bc47d0596 0x2c6617188d791ae))) (q (q (w 0xf9a4aac47d12a9 0x144258dc0c105fe 0xf8a58ec5670636 0x2c41244b1f85fa) (w 0x2c8e0ef81669643 0x1832592c4ef07c9 0xc7c1a04b27892e 0x2cae23585ec9653)) (q (w 0x1b3a54fca9d153d 0x260437947278e4e 0x12e42bd85fa9303 0x1a6436c874705d2) (w 0x11f436787bf1222 0xb744cf457b92ba 0x1bca596c6170b86 0xc641ff4b2f924e)))) (q (q (q (w 0x2cce20383fc9663 0x2cd638f86710491 0x285a415c40b1055 0x14ac2d54b378c22) (w 0x2cee32e81aa9673 0x2cf61f0836707c5 0xb9259fc32506d5 0x15542804a939526)) (q (w 0x2d0e30a85aa9683 0x14025a2c5310b55 0xb2c2fb4b479326 0x2d2e29285aa9693) (w 0xff25a6c13d098d 0x21ca5a7c3fb0092 0x15425a8c4070776 0x101c5a74b5386d2))) (q (q (w 0xf041a94b4f8776 0x21841ff8401070a 0x104023840d0686 0x2ad41a140478a2a) (w 0x2d5609d84c490c3 0x8ac5abc2cb04d9 0x2d6e2cc8ac496b3 0x1f7456a84eb0b55)) (q (w 0x181c553860a95ab 0x2d7634388c2954f 0x101451f4b5f8dfe 0x12844194b618776) (w 0x2d9611586b296c7 0x20ce24884091065 0xf9a5b3c3a70985 0xefc1f04b6985fa)))))) (q (q (q (q (q (w 0x2db60f1855296d7 0x13d25b7c3bf163d 0x12542614b7189a2 0x2d3624b8b4c96e7) (w 0x16c25bac1e10aa5 0x86c2c34b778a5a 0xc7c0238a9a96f3 0x20042fd40478a56)) (q (w 0x2df6268804696f7 0x13da5bfc16d036d 0x4d41724b81827e 0x2e160c781ba9707) (w 0x238257fc2fd15fd 0xf041fe48e18782 0x13d459184f0970f 0x6340dd4b238b3e))) (q (q (w 0x2e2e10d82e29713 0xf7a5c6c6110b5d 0x6341444b8f88ba 0x28061618a009723) (w 0x23ba5c9c28f04b9 0x6ea5cac28f02b6 0x2e662978b9780ba 0xcec54e83690611)) (q (w 0x289616a8a249737 0x10041fe83271555 0xb1404788b2973b 0x2e7e1358ab904de) (w 0x231445e84ad1159 0x15ca5d0c2cb0b6e 0x8dc12d4ba383fe 0xc344ae4ba582b6)))) (q (q (q (w 0xd7c20c834a974f 0x2eae20885aa9753 0x1c925d6c02d02cd 0xe8c1ca4baf89a2) (w 0x2ac059862a872b 0x24ee21f893a9763 0xd4a4b6c09112d9 0x256a5d9c3a1074e)) (q (w 0xa740e54bb585a6 0x2ede2f585e703c2 0x2ee6014801f0369 0x2afa374c6e90491) (w 0x14a45d74abf8782 0x20be22d882e975f 0x193c06a8a4702a1 0x2eee33586690c52))) (q (q (w 0x15c25dec1d30bb5 0x91a5dfc2090726 0x2ef63e18865177a 0x22825e0c377062d) (w 0x1eaa5e1c2cb08fa 0xa9c4f94bc5888e 0x2f1e20a8ace93e7 0x2ee25e4c41515a1)) (q (w 0x16e438f4bb983ae 0x1fae20287ea9797 0x97a4d7c191135d 0x5844a54bcd8b46) (w 0xeec2028b1e979f 0x298e2688a6297a3 0x100a4fec9fd0a05 0x2b425e9c60f0b36))))) (q (q (q (q (w 0x11d44c64bd58816 0x2f6630a85ac97af 0x2f6e2db847d0be9 0x1f825eec4470975) (w 0xbf41f247e1887e 0x2f861b2834497bf 0x16c25f1c36509e1 0x78c2a84be58526)) (q (w 0x14dc2d64be786e2 0x17aa5f5c29317d3 0x2944bf4bed88ca 0x2fbe24b84c492ff) (w 0x1aca4c5c2211315 0x8ec4a34bf18b7a 0x2fce1768aea928f 0x16925fac43f0c61))) (q (q (w 0xaac04f80f10b9e 0x264e4c9898c97ef 0x27ea5b6c37116d9 0xeec59949fb8522) (w 0x2bfe2028afe9667 0x28724c4c28f1311 0x146c5224a1d8a3e 0x172e2e185ca948b)) (q (w 0x240a51dc5c31475 0x4d42864903800e 0x29de1ac8a768a1b 0x1bb249bc217126d) (w 0x2406746ed8c22 0x147451140cb8196 0x288e3088a3a819f 0x2232481c0571205)))) (q (q (q (w 0xac54c488d8522 0x10f41a54a3b8682 0x13344804a998866 0x297c2cd8b249203) (w 0xae423585eb0bde 0x2d4c1f24b258186 0x297c2f7859b03be 0x11ac06182b910b6)) (q (w 0x17bc5f3811097f3 0x8ac493824697f7 0x1bcc2bb84e497fb 0x14740d180cf17fa) (w 0x92a2bbc4cd02ea 0x184c4544bfd829a 0x300614985ac97ff 0x300e1e98867049d))) (q (q (w 0x216a602c5e70862 0x17ba603c5c508b2 0xa442d74c0986d2 0x92c59784e68b5f) (w 0x175c48d898e9817 0x140a606c58f0b2a 0x170c2d248f991f2 0x138e29e84e2981f)) (q (w 0x214c1f2832d07c1 0xd2c21c83d09823 0x9ba609c62b0d3a 0xf42119c0d30466) (w 0x1f0c40884491242 0x30560f885649243 0x2d630d863f0169 0x169260bc5690a2d))))))))) (q (q (q (q (q (q (q (q (w 0x15a43074c198bfe 0x23b6476873e9837 0x2e82452c8a5161d 0x18444544ba18456) (w 0x12cc40c87b2983b 0x35405a4819887e 0x7c42c34c1f81a6 0x163457c41e783ce)) (q (w 0x2006400898c95f3 0x1f25c9c2351725 0xe406c407d85ba 0x2e7206cc26d04d6) (w 0x3086004849101ba 0x21324c8c9910bf5 0x139c272835d0a7e 0x308e18f899a86bb))) (q (q (w 0x30962de84810be9 0xc5a613c13d0249 0x120c4264c298d52 0x1a641714c2b8902) (w 0xe941a94c2d8e76 0x184c52b43a58756 0x12e41ac84b48757 0x30c62998be4985f)) (q (w 0x602619c4070eb9 0x298a61ac6290cae 0x30cc3ad4a638a4e 0x6342948512986f) (w 0x146c4fe4c3989a2 0x18e261dc4cd0aae 0x18a432846398c36 0x19540bf4c3d82a2)))) (q (q (q (w 0x120c2fd4c3f8cd2 0x310e2058ace9883 0x311623b84331549 0x22c2623c47d0bf5) (w 0xbbc047803b06ee 0xfb43d984b30032 0x228c40f83d307a2 0x1d043a187471022)) (q (w 0x84a624c47d0762 0x84e17282eb058a 0x32547c135151d 0x164c2814c4b8472) (w 0x3136343888f04de 0x313e1e180df07f9 0x92a604c3671811 0x1740064c51828e))) (q (q (w 0x14bc15481bd18a7 0x6f401081b698ab 0x1684297851298af 0x78c0f0811098b3) (w 0x3176492851698b7 0x91c12480171879 0x317e0b184f6987b 0x31860e281c90579)) (q (w 0x1452631c28f1245 0x1aba632c18f064e 0x245a633c47b08ee 0xa2c1438917830a) (w 0x245c4c34c698526 0xb4c30749178516 0xf9c00f833c98d7 0x1a7c18b4c6d85fe))))) (q (q (q (q (w 0x5d447d43178d5e 0x31c62db87d098df 0x141a639c557108d 0x150c4264a7994f2) (w 0x1c6e485871a98eb 0x51c32e886511d1 0xa1457982869217 0x26064c084e495e7)) (q (w 0x922485c90b0345 0x18ac614495f92be 0x13cc5d684f09853 0x31de06983ee975b) (w 0x24e01580930019 0xff263cc4150b61 0x10c41e848939126 0x31f641282e298f7))) (q (q (w 0x242a639c51b18e5 0x242e28e8175028e 0x142322c61f0c89 0x3544d546398c72) (w 0x67411249ab8626 0x3206327866898ff 0x320e2dc84390ba5 0x2132642c0ab107d)) (q (w 0x319c2594c878ab6 0x232437a89dc9913 0x232629e893c8deb 0x924136808f1879) (w 0x1cfc0be822b18de 0x1a1c2db88ff1196 0x1d043e18749124e 0xf42645c2cb18e2)))) (q (q (q (w 0x1f0c39f4c8d8762 0xbaa647c5b70dee 0x14f442648219042 0x1f5c3944c918a7e) (w 0x2632394c9710faa 0x51c12347d5914e 0x229e616873e8faf 0x30b6638883905c5)) (q (w 0x17d2649c02902cd 0x29c264ac47f0ac2 0xbc42734c978872 0x120c3574c998292) (w 0xb1c5354c9b8902 0x32762ae858694d7 0x175264fc21b0b11 0x13841234ca18b76))) (q (q (w 0x329614787ac9947 0x12e2653c5b71319 0xdc3114ca9943e 0xd661ac85889957) (w 0x32b650f85410b01 0x32be16682c70cd5 0x155c658c6e10fa1 0x24861d889209967)) (q (w 0x32d612781410e05 0xcd619a832f09ed 0x140a283c16d0a0d 0x155c4c68cb78b16) (w 0x32ee23b884c9973 0x19a265ec0d50c45 0x67c47d4cbf858a 0x5f44d5419f85c6)))))) (q (q (q (q (q (w 0x36400286469357 0x2c842ca828081b3 0x188a660c9271022 0x50c3354cc38166) (w 0x161a663c6ab198b 0xeaa1bcc38106f2 0x35431543ab892e 0x332e3098a169993)) (q (w 0x4ac02282030331 0xbbc53083d0808b 0x19bc369844c8407 0x19be5e083ec889b) (w 0x17d2369c03d034d 0xd6c34e4a618b6a 0x33360a3824e9783 0x120c2db89210695))) (q (q (w 0x52c1274ccf8902 0x15a416e895a99a3 0x4ac5df860e99a7 0x2b9c2fd4cd585b6) (w 0x192400080d695cf 0x10cc1ad8a991172 0x32e44f08ae08003 0x27860ca851486b7)) (q (w 0x335e00880170355 0xdde1bb837f0b01 0x321266cc141049d 0x16f41a54c858166) (w 0xdfe2fd85f906fe 0x13266dc55f0bf5 0x8543364cdd80e6 0x1e5c1d587a299bf)))) (q (q (q (w 0x51441f43ab8efe 0x10e43574ce18076 0x23c41f4ce38892 0x19a42e0871e99cb) (w 0x339e27f85808b83 0x2f061e98bc107a9 0xa6e135829b0e3d 0x174a134c26905c5)) (q (w 0xdc36945d38b1e 0xe401981a6806f 0xd6201bc03707e2 0xde420c844d06be) (w 0xde602781a886b3 0x191c1be80d707e1 0xec45d880050696 0x922002c0ab0166))) (q (q (w 0x6445c4419924e 0x1b4e2cc84f08c8f 0x69a514c0d31451 0x8cc315801b0026) (w 0x33a62a58166834f 0x1c7a07cc0f905c9 0x8c414d4ceb8462 0xd2c1ab84ba8463)) (q (w 0x6405a862b026a 0x33ae2dd8cea8537 0x19aa676c0e10515 0x191c1e84cef8592) (w 0x2744635464787a6 0x179c1d3855099e3 0x184c2e188030982 0x33163148cc49007))))) (q (q (q (q (w 0xd4a679c3650e65 0x2ef461e4cf588a6 0x245e16d891699ef 0x6ea67cc2ef18cd) (w 0x13342724cfb82ba 0x33fe16e81ca99fb 0x2b92680c063005d 0x91a572c15b0a6a)) (q (w 0x14a45b84d038b1e 0x30f40e782e29a0b 0x328c2ed4d07848e 0x340e68185d69947) (w 0x131a230c46106a5 0x170c6784d09875a 0x1d4c058875699e3 0xe8c18d87b89a17))) (q (q (w 0x306e16e8c1a9a1b 0x3c40e5806f06a5 0x2254088810b01de 0x170c60d856711fa) (w 0x16189800480df 0x145c1cb820b1459 0x63429787b918ae 0x251467888dc945b)) (q (w 0x342a678c2351726 0x3bc0e54d0f8276 0x23f4088810b00d2 0x34460ad8c6281df) (w 0xb4616b82d10395 0x132631c15318c5 0x239203dc18700f6 0x88447e48e5826e)))) (q (q (q (w 0xea4035808b0222 0x345646e85ea9a27 0x1d4a68bc365067d 0x16e420d4d19920e) (w 0x346e48883ec8837 0x91a68ec01b1781 0xb2447d4d1f8296 0x1dd22b2c565182a)) (q (w 0x156c2c34c158882 0x348e1ba85729a43 0x1c92692c2351721 0x349e2978b910b42) (w 0x8cc51481ed0301 0x34ae0c682849a53 0x602676c18b19d9 0x3840064d2d83e2))) (q (q (w 0x34c606d800c9a5f 0x1eec40884cd0405 0x2dc60ad8b709a67 0x113469ac5bd1319) (w 0x26a461c444d861a 0x1b040e54d37975e 0x7ac17146c185a2 0x34e62af858283d7)) (q (w 0x34185805d1459 0x34ee06880db07e2 0x1aba69ec3771851 0x17ea0bfc17f0caa) (w 0xd4a32ac8fb1a5a 0x8d43954d2d8916 0xabc1688abc8e57 0x2af611a825d128a))))))) (q (q (q (q (q (q (w 0x144a63cc53718f1 0x31e43af4d3f9352 0x10543fa4d4188fa 0x15c26a1c6150feb) (w 0x169430783c706a2 0x351e5b6802e9a8b 0x1b742c34d4989ee 0x353655e87569a97)) (q (w 0x63426989511a89 0xb4c635872b13a2 0x1d9c2e58cf113d2 0xf2411a8b95128a) (w 0x342c23a80a507d2 0x25460528d411a9a 0x1db2635c0a51579 0x1db64f6844b087e))) (q (q (w 0x1e6e3b989550f35 0x23740c282d70509 0x31e43b6879b19e3 0x1efc3e186d918d6) (w 0x241406887b30d8e 0x2544052823504ba 0xa2c10389a88edb 0x1e6e6938b9118b2)) (q (w 0x1db43ab4951831a 0xa1416c87668edb 0x8d412e82af030a 0x169404e800c98d7) (w 0xa140c68d2789a6 0x172c4f482d313f6 0x24ac4a281590ece 0x29411a8b9518d6)))) (q (q (q (w 0x318a3b6c76d0eae 0x27a616b82d1055e 0xec44aa84411025 0x318e4f482849027) (w 0x2af405c80bf1a5d 0x2af44f48948957b 0x6f4199851693d3 0x1ff46934abd8b62)) (q (w 0xb423fec185031a 0x25f25dcc2831772 0x134c2d285df0a6e 0x14b455e45df846a) (w 0x344e8809d0bbe 0x1cac14e88dd10c6 0x8d412e8b95050a 0x2e543fe892b02b2))) (q (q (w 0x24ac0ac823504ba 0x218c29b81bc8bbf 0x27ec0c5803f053a 0x8d4495825d0bbe) (w 0x2445dc80c88bbf 0x1cac3f4800c8e57 0x1cae0488235050a 0x16b2064c3c90191)) (q (w 0x1ff629b8c790c32 0xafc44784cb1581 0x1fdc23a86b91a8a 0x1d8c3a9844b131e) (w 0x6fc0eb81cb10ae 0xec41f483c90a6e 0x32400f87fd0eca 0x34411a825911ba))))) (q (q (q (q (w 0x6340c2816d0122 0x1db42ef872b0506 0x32212cc3c913d2 0x177c04882590fd2) (w 0x2444fb40c993d2 0x27a41e485df0192 0x97446e89688193 0x237416d87fc84b3)) (q (w 0x3215fc94913aa 0x54c26981cb13e6 0xafc3f482411a22 0x2754144818b04b2) (w 0x27a40648d251292 0x2efc09440c9846a 0x1b60368106857f 0x1fea2efc537172d))) (q (q (w 0x1d1c65c472b8c22 0x1db636589110df6 0x1d5a3fdc61717d9 0x132c1ec40c98192) (w 0xca419f43d98b16 0x218e0ab894a8ffb 0x2892064c2930191 0x29f24c7c1cb10ae)) (q (w 0x6242978c1b0ad2 0x27ce24e835293d3 0x20443dd820306fd 0x2bc36d858b0c56) (w 0x11f462487c50bf2 0xb2c40989550ffe 0x1ffe09a84410762 0x27de23e8b170f65)))) (q (q (q (w 0x292a512c55309ed 0x155c370405380a6 0x292e4a581ca8dc3 0x28ea53ec52f1709) (w 0x292a55ec52f0646 0x7e446e8ba5138a 0x2b12525c1bb037e 0x183a560c52d0ad2)) (q (w 0x263a5c2c55505ba 0x26ac315498f855e 0x32ea5cac7a90696 0x2a3c1cc82170422) (w 0x23442794a8f8532 0x1a6438e48d189ea 0x288c2a88a8a972f 0x17dc2aa85128aa3))) (q (q (w 0x292e0ad8a4a974b 0x2ee60c48221036d 0x1c7c28182670bed 0x2c3c375888f0fc6) (w 0x30a2133c4cd0aae 0x4fc5bf4bed807a 0x211c13385030416 0x133429d8c8f0596)) (q (w 0x1d9c3b185b70aae 0x99e3ac87610eca 0x9ce189817d04e5 0x99a423ca7f13b9) (w 0x350c4d987f50c2e 0x99e29b80c90762 0x238e2db88e312e1 0x3243ac8b7f88fa)))))) (q (q (q (q (q (w 0x99c3af8765087e 0x160c547875298d7 0x155415781cb0fda 0x162c26580991582) (w 0x1bbc1e884e505de 0x1b6c38987351052 0x251409f8a0f0bb6 0x10fc1d8825f04ba)) (q (w 0x314c0df4a0f8a76 0x54c13181d70552 0x8dc11c8ac10396 0x283e29b8a0f0b42) (w 0x176a53ec05714f9 0x2a3e1e988810e72 0x10fc1d88a0f014a 0x2e142c14a0f8a76))) (q (q (w 0x1d4c10b8475055e 0x34c054814f0f66 0x1abc14d82f10c9e 0x16e41e88203161e) (w 0x1c5c40f87a91356 0x223c38f88290dde 0x1cd439b87390f7e 0x8a42ce85db0e5e)) (q (w 0x10fc1d8825f04c6 0x53e05284cd0a76 0x53c101c13f1149 0x14ec21f8759033a) (w 0x2a3c0648a0f0ec6 0x10fc63587670a76 0x99c3af83b10eca 0x7fc0db414f8ec2)))) (q (q (q (w 0x98c04c88dd14b2 0x35456e429b938e 0x110405481350ffe 0x31523ffc47d0762) (w 0x72c49288a583fe 0x168411b82390132 0x1ffc3a982b904ba 0x14dc052829b02a6)) (q (w 0xd3418487b8941f 0x145c0ff8ba3156a 0x15c0c782a90646 0x3468c884e8f73) (w 0x1d4c15c87af0f72 0xf2450788130f5f 0x213e2f887610a6e 0x139c2de83cf1891))) (q (q (w 0x2b843a087bb0d66 0x98c12e813f0452 0x2943ff87530572 0xb2c266847d0762) (w 0xbc40698b94941f 0xf4c1ea87b30866 0x204469988a30df2 0x283c57087410e86)) (q (w 0x11f43b083b10596 0x221a427c84f0ec6 0x2a3e3b38a0f8c22 0x1d643af814f109e) (w 0x53e13385370192 0x97413182371085 0x88c0294267855e 0x1ee629b87b89087))))) (q (q (q (q (w 0x271c346c3390d19 0x14dc2d8815b15ca 0x13443468b70909f 0x5ec281468d8a6e) (w 0x150463a4ab58ab6 0x2dc62eb85b91583 0x1d8c55a87a90bb6 0x223c67587390d1a)) (q (w 0xf4c35c88810f7e 0x16c442780a507b2 0x1d643b2875f087e 0x31e40ad85370762) (w 0x1fd21ecc14f0192 0x11042ee484f8c2e 0xb2c098875f08fa 0x343a589431a32))) (q (q (w 0x213c2eec7590ece 0x283c02b805d00be 0x14dc0a783d91496 0x118c1a940c98192) (w 0x21b41e843d988a6 0x22042c586de88a7 0x14ec229c3d108a6 0x32606487568dbf)) (q (w 0x114e2a282ef08a5 0x3222a2c56d0c1d 0x14dc4bd40c9852a 0x2d525c2c61510db) (w 0x3243ab4c5388ca 0x1bec3a385fc8193 0x15841f686cb1222 0x27ca2b0c30d0906)))) (q (q (q (w 0x114423045fd894a 0x27ce0a6886a88c3 0x34f20f5c2cd03d5 0x133401e80ab0166) (w 0x1c5c137824907e2 0x1a1c49387bf0e3e 0x1cfc39d872f0e6e 0x31ae115853b0762)) (q (w 0xfb263ac2111a71 0x1ba4615884d061e 0xc3e124822d18ea 0x14dc6358be50eb1) (w 0xec52287629977 0x1d9c3ac8c8512a2 0x35461a4d2581a2 0x8ac693c8c31916))) (q (q (w 0x31d43f98cbb1a4a 0x67405580b30ece 0x223c39d86870a76 0x1cfc39b87170e5e) (w 0xc3c3b34cbb8192 0xf54668843905e2 0x1c5c65d89330bb2 0x1cdc49387bf1052)) (q (w 0x1cfc39d872f0e6a 0x32ee064853b0762 0x12a465d85b70ecd 0x349c6354cbb8c2a) (w 0x2ac05987590456 0x31d439d8687033a 0x16dc39f87370e2e 0xc3a635c53b0192)))))))) (q (q (q (q (q (q (q (w 0x19ec6688439029a 0x1c5c63586310bb2 0x1cbc39b89270f7e 0xec42db873f0e76) (w 0x1d9c187c53b0192 0x176630a8cbb0526 0xd041a283830651 0x31ae2aa85168cf7)) (q (w 0x31d6241830d07e5 0x17663b085d90ec9 0x14d40ae830109ed 0x32ee4328cf68a6b) (w 0x91c52782c91775 0x249c3e18bbd04da 0x8ac36786c70d0e 0x1a644938d06977b))) (q (q (w 0x1b1c4938cf69a0f 0x26ac5d84cf78d9e 0x24443558249099e 0x333c35989210df6) (w 0x1a14241848110ca 0x9b44db867f0d06 0x8ac1d885b70596 0xc046a385348903)) (q (w 0x12043ac44cf82ba 0xb44634492189aa 0x34961498c78999f 0x341c5d886b10b2d) (w 0x8ac1658c8b01aa 0x16dc1d880ab0eb2 0x1d243488b188d63 0x92468388650e76)))) (q (q (q (w 0x8ac16580d501a6 0x1ac43ac8b198b6e 0x32426a819d1242 0x18542ec8d250ece) (w 0x328c49d45d98eca 0x8ac21f88650f86 0x9bc1be8bec9243 0xdf61d883f10f66)) (q (w 0x11f44f6890f0f65 0x8ac1be490f887e 0x1cd4642862497db 0xec431089ed0076) (w 0x136c2ea4621887e 0x21943e186b3048e 0xa2c30187ce89b7 0x18f2312c18d1722))) (q (q (w 0x87c34b463d826e 0x17643af47cf826e 0x11dc00287628bb3 0xfc43d983d31a76) (w 0x1cdc3df88290e2e 0x176c176872f0e6a 0x344070853b0dbe 0xec421f84530192)) (q (w 0x243a002c29304ca 0x4fc58746218c42 0x18940df8763121f 0x14dc377805f0446) (w 0x176c31e87350e96 0x18843b389170a76 0x10fc1328293000a 0x287c64440058192))))) (q (q (q (q (w 0x2fb406a8bb10c46 0x137438f85b9172a 0x1cec3978927048e 0x2cc29d86df0bb6) (w 0x1b1c36d86f70156 0x8ac49086310cfe 0x114c06480050eb2 0x17643b083b1087e)) (q (w 0x13764d2800c800b 0x189236fc0b11025 0x219c59046258a5a 0x2e46115828110cf) (w 0x1ff2002c0050ec9 0x2e2446d834d06ca 0x57402e83010a6a 0xfa406d80e1001a))) (q (q (w 0x3229ac5330526 0x168411e84f50602 0x55c16d880f19da 0x9943108767122e) (w 0x176429a85330526 0x66a29ac0c9000a 0x1504673419b83f2 0x1c4c50f834b04de)) (q (w 0xc4c65d8bb10cfe 0x2ac115843f033a 0x23ac2ed46218192 0x2fb433f87c31276) (w 0x10fc31880b30156 0x1ff63d9847708f6 0x1ecc23d84770c42 0x2ac0598bbd07e2)))) (q (q (q (w 0x13541d887590c62 0x176421f8535000a 0x1d2246dc0d10192 0x25cc01c89179a0e) (w 0x8ac5d089f70596 0x2fb621f86310156 0x1882644c16d04dd 0x2ef41f887b308ee)) (q (w 0x18c405980ab0762 0x20b2310c0c9087e 0x304c50f88810b72 0xe6431080d51762) (w 0x2cc05583b10736 0x20b6064843f0c62 0x188640c847b0c41 0x162439d82e11a0d))) (q (q (w 0x12cc63385410bb6 0x188c36d87130976 0x67431080d51976 0x18c405980ab0456) (w 0x188641680c9087e 0x4ac07680730019 0x17c09c84cf024e 0x1d2c1ce87ce824f)) (q (w 0x2bd43008603024e 0x1d9c05286210ec6 0x2e445f686310ea6 0x176421f88db0eb2) (w 0x3240ce83b10a6a 0x163b2800509aa 0x332093c5291711 0x133e04880e9000e)))))) (q (q (q (q (q (w 0x14d622484391099 0x24ca2ecc5330b61 0xec42db8bdb0aea 0x1f8c36d84b3087e) (w 0xec41e986b91022 0xd6a2bac47d087e 0x1b2c48886fb0e8e 0x9b426d867e8c07)) (q (w 0x8ac2db83b10902 0x219c4ff44818596 0x2ef43fe44db8456 0x10fc31880b30156) (w 0x19be33784b28f9f 0x2e2240cc2d70519 0xa4c3fa482d827e 0xc3c3584867800a))) (q (q (w 0x6743b387590902 0xc3c58c46b18192 0x1d9c3ac86b10902 0x33d2187c0c9033a) (w 0x2b2c26384c5074e 0x12a43f984970276 0x141d884db0ea6 0x219c18787590192)) (q (w 0x125c5aa430f8eca 0x160028bea8903 0x176c5ca8bcb0e5d 0x1b1c37b80ab0166) (w 0x133422986310a76 0x1d8c21f822b1242 0x3241d8875f0eb2 0x1aa4633866e8d63)))) (q (q (q (w 0x1ff406a862b0c46 0x1b1c36d80ab0166 0x10fc49084530c62 0x1ac427c875f0eb2) (w 0x1d8a229c0c90762 0x114c3af87590c42 0x11dc6568c668c43 0x1aa436d87130cde)) (q (w 0x33dc31586231976 0x2bd42aa87cf01aa 0x18c405580b30ec2 0x1d7c21f87590456) (w 0xec4229862109f2 0x1418780c9033a 0xccc0de40058eca 0x1df2187c18d0e4a))) (q (q (w 0xc3445844538fea 0xc2c63546218626 0xc4c0f6817e8d63 0x2b8465c8c75184a) (w 0x13342ab8d33148a 0x1bec363819d0762 0x1ecc48887470d96 0x19ac0a5835c82ff)) (q (w 0x1bec35585bf156a 0x10f421987bb0d66 0x1fdc63a86c70d96 0x8ac23e83b10f66) (w 0x2e523e7c557099a 0x228c37c8bfd0b7a 0x1d0c4938d330d66 0xec457087490e82))))) (q (q (q (q (w 0x34c266822b08fa 0xe742c347cf8f9e 0x2f0400d83d48feb 0x1ff643288110496) (w 0x219e09b821f05d1 0x22c611588650491 0x30d43a2871703cd 0x194c16588ff0caa)) (q (w 0x2fc43a041e78c3e 0x13342b08ae10696 0x2486185842491b7 0x72a4f9c2f113e5) (w 0x19a24ffc2230442 0x10f41bf4b19842e 0x24443a483d112ba 0x19fc34286871022))) (q (q (w 0x244c4784b558762 0x31242b0837f0caa 0x3240ce83b10696 0x1c9e39387b29227) (w 0x2e5609b882310cd 0x19bc266817b0b81 0x1efc36d826b1a3e 0x1ae44088687124e)) (q (w 0x2e522e0c22b0d86 0x13fc32a466f873a 0x1efc3f1895d0bf6 0x1a1c30f88ff0ca6) (w 0x21ac36186b9029a 0x35416583b107aa 0xf4a27fc9f701a6 0x32040a846538b82)))) (q (q (q (w 0x5f4189895690d7 0xb1416488b292af 0x257610f8ade9167 0x2b8446d8d330e81) (w 0x2d540f348db8762 0x67421983cf143e 0x2ec416580b30156 0x11b46894adf8192)) (q (w 0x310434081e6972b 0x10cc54c8a1f0aba 0x18ac16580c9033a 0xf4c2e08912977b) (w 0x244e1628cee8b83 0x93a5e0c54b1061 0x21944088a151a3a 0x2fb617586911797))) (q (q (w 0x152417c86d30bcd 0x2fc630b875e8da7 0x18443b34c41800a 0x14620847d18d7) (w 0xc6c5d18c5898eb 0xb41688a2d050a 0x3402e8b9902aa 0x63448180db18aa)) (q (w 0x13540bf876312a2 0x1430880c90486 0x31d43d986cb0e2e 0x34dc06d88a482ff) (w 0x22964a8818d1872 0x36c0b68cfb0019 0x1d8c3018cb901c2 0x1d2c299805f114a))))))) (q (q (q (q (q (q (w 0x14308817f0ec2 0x24443a386cb0df6 0x1d641498c750f66 0x1efc36c8c4111ca) (w 0x25420bfcc750f66 0x1d8c3ac86038526 0x244437d87471972 0xec01c83ed0d96)) (q (w 0x1430883b1190a 0x5fc06880c918ea 0x87c6a588e4914b 0x3b40864903873a) (w 0x5541d1800d112a 0x88c02981bf0116 0x1d2c09c805f00d2 0x1d8c15d85571206))) (q (q (w 0x1d4c3018ccf0a6e 0x31d400286110526 0x1d640648c410dbe 0x18443b3817f01a2) (w 0x1a1c5ac4053800a 0x14c63a87b30d9e 0x1ff43a0410d8192 0x8ac1d88ae10f9e)) (q (w 0x1f8c32a417f8596 0xec41e88b550d72 0x19f425946038596 0xd4c20b8a1f03ce) (w 0x2b7c30182ed1a1a 0x195c5d8819d0ec6 0x35405981e78c52 0x4e402f8b9501a6)))) (q (q (q (w 0x31d4337874b021a 0x1d4c05280530596 0x140648c410dbe 0x2b8446d89168c07) (w 0x6745d886030cab 0x34c06a822b18ea 0x14c16580c9021a 0x2bac0b58bb88c07)) (q (w 0x178c15d88fd00c6 0xd4c078810b0212 0x225429b8139172a 0x17020b5c05f1a1a) (w 0x188c5de86570d4a 0xbbc314861f0c56 0x5fc16583b113e6 0x43406a80d30c06))) (q (q (w 0x3246208c7500a6 0x2bd43a08a868b83 0x13fa33ec7610ffa 0x5fc3b1867d0b82) (w 0x6741d882cb0c06 0x3241158c751882 0x14c08680d301aa 0x14e00286110ece)) (q (w 0x1fcc3af8c530ea5 0x14c002847508fa 0x16aa086c0c90162 0x14c2e0c7f30a6e) (w 0x27dc06a81e68c07 0x17c5ca80ab0166 0xb2c337874b0272 0x14dc6008759021a))))) (q (q (q (q (w 0x1d4c05280530c06 0x195400280c90162 0xb2c4fb80d51762 0x14dc60087590456) (w 0x674055810d0c06 0xd2a086c0530192 0xbbc3528a990ca6 0x13fc30f862b0c46)) (q (w 0xb2c23e83b113e6 0x79e4fb80d301aa 0x194e0298beb0eb1 0xd2433a8c4906fd) (w 0x79c5de862b05de 0x1d8c33e89f309fe 0x27dc06a80d302fe 0x8ac165860308fa))) (q (q (w 0x6741d8810d0ca6 0x2edc4cf417f8192 0x2fac436877c8c07 0x12942b38c1c8cab) (w 0x23f42f588950f9f 0x1d8c436c75319a6 0xec45c887670b86 0x14029817f0b82)) (q (w 0x1d9a46dc0c90ca6 0x1294501417f82fe 0x17c09c8080933f 0x18f460e874b177e) (w 0x14e40ec81e3094a 0x17a42a88431112a 0x2b4a516c5c30bd6 0x12e2543c09f01da)))) (q (q (q (w 0xe7436ec5810dba 0x42409781390e96 0x179c29c8371150e 0x12942aa8353112a) (w 0x2cdc4ad8475093a 0x134c51688fd05ba 0x152c4cf4a878b86 0x23f42f585e9112a)) (q (w 0x2254369499f8b86 0x2cdc24e84a506a6 0x256a4cfc99f05ba 0x133c16e81230412) (w 0x2a1c47e810301fa 0x1d4c29b899f145a 0x2e4446d84f902fe 0xec41f483c90b82))) (q (q (w 0x99402980050486 0xfba002c0c90ca6 0x3544ab40539176 0x40e43483d281fb) (w 0x5fe0e5856b06a5 0x133e34382cb18dd 0x15ac1c883930549 0x82446989968ca7)) (q (w 0x15cc102820710d3 0x1acc2de86209177 0x1ecc1f986c71a66 0xd6a1f9c4cd0762) (w 0x223c3f183ef01a2 0x1f0411846b38f7e 0x18241c88a168463 0x309431048db8b86)))))) (q (q (q (q (q (w 0x1eca516c8f112af 0xec423e8a2d01a6 0x194c45d4a2d8aae 0x1d1464c8a2c8ca7) (w 0x1bec3dd8d331222 0xec450e86f70dfa 0x29842f548bb899a 0x1fdc48884310e8e)) (q (w 0x14ac4bd4a2d8f66 0x25ee298897a94c3 0xb7446e8bc11405 0x2fcc1e84ad3942e) (w 0x1b061c886c095bf 0x15ca434c19110d1 0x1b0616888690d82 0x2532434c4df07a9))) (q (q (w 0x14a4f3c22913ce 0x13d25aac0d502e6 0x13d25cac4f119d2 0x144a5dcc30102ca) (w 0x5746824bbd8ad2 0x1bec2bb4bbf8602 0x15de0a386830cc2 0x2f0644787e31971)) (q (w 0x1eec1e9888b0da9 0x145236ac8651022 0x24945de488b9a7e 0xbe447a4bbd8396) (w 0x2af602b8abc91eb 0x23c22d6c2970b59 0x19c43df87e306fe 0xec44f9824b0c56)))) (q (q (q (w 0xb2c4db80d30456 0x251c0e549f388fa 0x2fae20a8798928f 0xb2c2bbc57718dd) (w 0x310628e8cfc97e7 0x301433b85390de2 0x170c624c147049e 0x3166441876698ab)) (q (w 0x20e44a64c75852e 0x141440588f09073 0x2eea405cce50076 0x31bc55c8233058a) (w 0x1b0c0a081450d0e 0x8ac1d883d30206 0xb1c2b1410382ea 0x33fa2b1c5f90bea))) (q (q (w 0x5b428b42d585aa 0x17ec18588c30aaa 0x1efc3f188f1129a 0x11f436186b90d0e) (w 0x249c65a45f98596 0x201e3f98806929b 0x18e23e7c7cf0ecd 0x19944a081ab006a)) (q (w 0x1f1436781371903 0x86c23e814707da 0x1b141f74ca38a42 0x30a401e803b11be) (w 0x237e23e821b1946 0xdd43e787610ebe 0xec405980ab06a6 0x51c3b047cf89f2))))) (q (q (q (q (w 0xf4c3618927049e 0x1f3e1d887cf195b 0x32e636189271999 0xec46564cbb87a6) (w 0x300e1d88c02995b 0x5dc508c6391421 0x31044c0863d0de6 0x86c3b38a8b0a72)) (q (w 0x2cc3b1851d099a 0x33363af81470156 0x18e43d986c50355 0x328c48183131016) (w 0x13345f9821b0aae 0xec423e87630a3a 0x1d7c0a380ab0166 0x41a5f9cccd1017))) (q (q (w 0x1d2457041e383c6 0x2fcc3b044cf899e 0xb4c2bb875897e7 0x1d9c1a988db0586) (w 0x32b45f982bb0ec6 0x10c422c846d0f9e 0x23f416e88da8aef 0x2fcc2bb83530f46)) (q (w 0x116423687cf195a 0xe8c04145778862 0x15dc405876097e7 0x116423687cf195a) (w 0x15a447e44598862 0x1dfc3d18bb50aef 0x924127822b028e 0x1c4c50c47cf8576)))) (q (q (q (w 0x14ac36a80991433 0x170c3ce821b0a42 0x17bc2f585390b32 0x2ed666988fc8dab) (w 0x148443f84b1193d 0x1d9c2e185e70a72 0x33345da879c999b 0x1b543e786770e2e)) (q (w 0x2ed42f546d58762 0x1b543d185c30f9f 0xc5c2588c9c8dab 0xec10d852110fe) (w 0x11f421988f10f66 0xbbc3af84f90762 0x1efc38b888107aa 0x93c33886770cf2))) (q (q (w 0x1d8418bc3b1028e 0x1b5622c8cad0daa 0x19dc38b8ccd1975 0x1e7264ec147049e) (w 0xec464e879918aa 0x315601d87b28f3b 0x1efc66c870307da 0x160c38e8711124e)) (q (w 0x11d416e895b0aaa 0x14e41a681e5154e 0x17ac2f3873311fa 0x1e8c10d851f0b86) (w 0x32761d8879d0f3e 0x327c2c3855d1921 0xb8c25882c7059a 0x10cc10d852110fe)))))))))) (q (q (q (q (w 0x219434886770e2e 0x93c33c888107a6 0x1132656c3b1028e 0x86c2908a4506b2) (w 0xf541778cad0f32 0x1f8c38b888107a6 0x19c433b8679111e 0x17441d88147049e)) (q (w 0x14e42da896e86b3 0x1c0a226c5ef0bd6 0x1b0c0a0803b124e 0xf4c60186750fee) (w 0x22e24b7c47d0762 0x1efc0d5801b174e 0x1c440278665142a 0x160c041871d0e26))) (q (q (w 0x1ccc29c837106ca 0x240c3a7821b0bce 0x333623e851f0aae 0x1f543a483131299) (w 0x10cc66685b50bea 0x79403b896f087a 0x1d3c09c844d11fa 0x11f428f85571206)) (q (w 0xd643cb879f0436 0x3dc1d886d5193a 0x45408446d588b2 0x4564ad8c1d023a) (w 0x179c39983710aee 0x2943b385c30bd6 0x157438d8586823b 0x148410d88df0732)))) (q (w 0xb2c642457788fa 0x1b1c17180370f66 0xf3c37286910cba 0x4743af847d0aee) (w 0x1d840a3821b0a42 0x2ac05983b109f2 0x23b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028481148843450010019422204518406),(2,92915712581717),(14,7674638256168252850309),(18,42041460300838040539006814173208412305),(19,108313439240333),(27,846840451219166216171825692679),(34,69521425837986203972141206),(35,1040455773166420136),(41,28412966863738020437475350),(48,15089778950056423038980),(54,56825896815999337094086789),(55,631425893412218686297471164564),(56,113260906021007),(61,7305698876042572267655),(62,9408839390520346411162),(63,123709488226454),(66,62870636653083719776714888),(73,108312298430598),(76,1071984270166999137),(79,100067639189659),(90,1918587496001439842308),(100,761165517469425716),(101,116560313417877),(103,13208364209366676987945),(108,767548818549701475573201682436),(119,76472675441732034132869265),(122,9224371956933029240979),(124,1441203012210237461),(126,3800421137435417001991),(129,2089335804992483097163051640889364),(134,6235571511246948311061),(138,633902378470239612323402776716),(142,2854839789553327074184309597554466865681866773),(147,69823915520293541906776200),(167,564556275180318198496364240948),(175,828761848849604741),(181,42706581386207688593871424276348960913),(191,8818584118607547416748),(205,1035927981732978822),(207,96725502829749450922336293),(211,67963069564372894558337910142627266566),(215,833265998501306502),(225,216057927548972),(238,140202229817479),(241,71635791567149200395419796),(243,21103543196642173195298950810995851284),(245,1720550988039798831),(247,1396146124410445839),(249,990910679573176468),(250,29319919527919614859722784),(251,125732343802867218601263118),(257,6087988553658114285660),(265,1819630175009447968),(270,9664077865),(280,15237452002731508555814),(281,1396163716931960851),(288,103366375415972),(300,57732997103667068974366868),(307,6789217066326523355284),(308,1441182120549867543),(313,257522661221316971963724513287),(319,1139534965237235890),(320,12544222866021097578525),(333,5132024103724356333514620016951393),(335,1135011022027194523),(338,76774980719648480066453646),(340,1040432680804884615),(341,124258908332187),(343,103915996954781),(351,8818579617206003564698),(359,945882303675396962261567692846),(360,12819292332),(361,140200551833772),(362,17114325164),(371,4612140932571448344608),(391,574474002033404895991241769129),(395,38386001952507962591190509871281020948),(410,1062975419496824969),(421,224306412503116),(428,344403975172442759872820810301261415153684),(429,7748766889280406320438367570681950),(430,7220795340957158942497085518626852),(437,9408812373322977894598),(443,1657384043480211527),(444,10921089541962830520358),(445,13208337187768711651407),(446,56830784619348350871457587738250985476),(447,123324527485173324740878398),(453,1035950524204638342),(458,1071978770998018193),(466,123709689569425),(469,9335079391288017813558),(474,3136320334185749331972),(492,123709890871453),(505,1416247061630193065896825367467660882454134788),(524,238047824592916),(525,126035128804232467466305562),(528,1026920778988101686),(530,1540282755446382662),(550,5192923322692562657543547481997360),(553,9445561728137626910774),(556,42540427879315397719738902726910058537),(560,139103322218702),(572,1783495277937418316),(576,9445881507354093748381),(595,4612172460519632535584),(615,38387195225416113989263401),(621,4612068869479382556701),(622,7342632904285098229892),(625,13134550210374361784388),(639,172880225866910014581160223139768662556692),(642,13208337187768711176199),(643,13208620918393929523270),(645,127006949040254),(646,563017030140674077),(647,279252317310844960),(666,37782363340203724858834988),(674,9408965499558397722799),(680,1148557008502751404),(688,38387232159450403762200638),(689,945824577910272770929064509484),(690,906265805156997957200971751477),(698,4686035998007800537108),(699,172880392101546555261717854636965370150916),(701,38386973832974677473476640),(715,1945622115810689074),(726,1153049060170956968),(727,140751985369269),(736,17181253728),(741,9408969982265559056532),(745,1711436585126035507),(748,125908578402473),(750,2832506376083605014617169449295424362772095061),(751,828755251310133381),(764,844345233013134768511977668663),(766,17114587340),(769,77380661434362018832023726),(781,213856219611140),(782,1878051627853299732),(783,216055242866692),(784,31133160660864922755940356),(785,218254266122244),(786,77682892790150197620842646),(787,213861052039244),(788,222652312633348),(789,224851335888900),(790,7748447747163028619411),(791,1878069770264682516),(792,563000536660877332),(793,1391681010508931092),(794,1445714860993806384),(795,12416524340),(796,81073589989720068),(797,3252489),(798,486445940870971409),(800,3318037),(801,3350805),(802,387322213545590788),(803,841829453254155232924540715084),(804,3350807),(805,3318043),(806,3547421),(807,3252517),(809,5152323844490218399908573912236182),(810,140748830539830),(812,3350823),(815,3449129),(816,3481897),(818,3547433),(819,216060075294796),(820,217707194990636),(821,222105241501740),(822,224854020571180),(823,53332622688273),(825,27917795360),(826,38386973855493776128655380),(829,70126184012817578937352326),(830,21101846122414083140716442115962922481633261142022),(832,3137847),(835,3547447),(838,9298199470572182085801),(843,436899746758918176),(844,3547457),(845,3252549),(846,3689691126247949647876),(847,3252551),(848,3318085),(851,3252585),(853,222657145061452),(854,218259904036963),(855,217709342736460),(856,1044962118283944007),(857,8377090783555639093826377032065106),(858,1896082519909613618),(861,27917680672),(862,1531274456545517588),(864,345766600163851215929762103620403243229334),(866,2810153),(868,279252317310812180),(870,9445746396616225038496),(872,3318111),(873,9445872504003733717197),(874,42540427879315395358240408216512307220),(875,107598382910851808959569961),(878,33249445004549917436936224),(879,4685909891720541544477),(880,13208440781555660283974),(882,15385052987364913618985),(883,117112149942406),(884,93089243672388033121927172),(886,1032519071119906817084119228484),(887,3449189),(888,3481957),(890,272378244514577812723161440294),(892,3449191),(893,3481959),(897,93089243672388034531328006),(899,37480722248671019093557292),(901,846777897163399315),(902,1445724206037114900),(906,33249445004553216239992870),(907,3481969),(908,127008962707640),(911,1860053722890649650),(912,4612068853535994019869),(913,68726255165481),(914,8560329705973257527465),(915,28412966877252667945926678),(916,38388006882169101574660118),(917,140204712886460),(918,140202833862860),(920,1126024165952250003),(921,9445872513899271258316),(926,1724939137671037008),(927,208915598884965),(950,12655038448898946088998),(973,76775312770053954499559574),(974,2854839789387092435140848369680472953873309716),(980,12618036870511105556559),(981,4612235510914550038560),(982,855785096552554646),(983,42208120890274804944482487106285150236),(984,4686036011753105244222),(985,1540282755446382614),(986,6383316631413488566420),(987,1720444882952806462),(988,628943363835726086382564728964),(989,3416421),(990,1607845547359404080),(991,3383639),(992,3383607),(993,3416445),(994,38386973855493775927328800),(995,37783433354953239219109968),(996,37783433354953239219109920),(997,122610379243724),(998,140753059373269),(999,77380661434362019234676893),(1000,1720444884832018494),(1001,1153061708313116883),(1002,38387896242240905932324934),(1003,1387164214124494889),(1004,959353042293014660),(1005,67102209108169743096004750),(1006,77380587570808037050065044),(1007,140204713017564),(1008,12544348973408069525524),(1009,3383679),(1010,3137917),(1011,6936791011218812985484),(1012,103366375415941),(1013,118211795656837),(1014,37783433363966486458892368),(1015,13208364209916567396422),(1016,1777748),(1017,1777760),(1018,13577299091390355341329),(1019,3468402264857574031380),(1020,3121473),(1021,1139548159779242141),(1022,8458012418423302814398211323740166),(1023,2576123541720889508418066762145813),(1024,38387896242242555669512224),(1025,631425893006363295082123821237),(1026,140204712984792),(1027,1008875594085875808),(1028,3121461),(1029,38219848453034848070184045841326874645),(1030,1148519072331514006),(1031,1148519072331612310),(1032,3416405),(1033,4685909891720541347860),(1034,1908836),(1035,828760198038405174),(1036,824256600089084054),(1037,17181769941),(1038,1044962122311327910),(1039,3514721),(1040,436900847075852320),(1041,1445708813008764960),(1042,2629941),(1043,1040450275608510614),(1044,3449173),(1045,123709488251030),(1046,70126220762173494038429733),(1047,1013428677710069965),(1048,1153061709319864508),(1049,15101255815),(1050,14497013929),(1051,1720444884831944759),(1052,1445725305683034163),(1053,1148557008301686972),(1054,572025879065829414),(1055,243207025469734916),(1056,2629943),(1057,6383334645811997974663),(1058,1860020734655873062),(1059,11474370266987869544486),(1060,3023207),(1061,14497022121),(1062,3320765255823988736044),(1063,139103321915561),(1064,959370087072440467),(1065,117110136283270),(1066,118210855846020),(1067,140204578291884),(1068,77380587534781988810170516),(1069,9445872513898734067869),(1070,9335025395928627650708),(1071,121510330744989),(1072,76775608134150059854250120),(1073,9335097462319832473769),(1074,3416373),(1075,175928370511889),(1076,102762568938409255967694868),(1077,30225285519868054475153412),(1078,9445881522749269925916),(1079,257522057164249056065618214932),(1080,29319661241973535297241117),(1081,118761685926023),(1082,972894631258988691),(1083,16980598910),(1084,9334881264245931221140),(1085,15301845101),(1086,210560637861920),(1087,454892702174281748),(1088,3514709),(1089,140204712984760),(1090,138544975421525),(1091,140753059094697),(1092,972895730301034646),(1093,9371990951566763212966),(1094,1013428125940752519),(1095,3383655),(1096,1720444883154198590),(1097,67103352950426848959185046),(1098,139103053660317),(1099,1531270607113969684),(1100,1148557008301629628),(1101,4686036001307274641446),(1102,563017030878871584),(1103,15237506058024618049606),(1104,115465033918152339079282710),(1105,3449175),(1106,636352261994505596298714333205),(1107,563017030409109552),(1108,1153061709319880926),(1109,1017935026519163058),(1110,38387896201690914952200230),(1111,972894631258988692),(1112,229251865813012),(1113,2324537475457372700676),(1114,21475172384),(1115,21476155440),(1116,3689754181594427990020),(1117,2576123542325500037215068824723497),(1118,4686035995256873697318),(1119,12416622646),(1120,12415582260),(1121,1396185707164614694),(1122,571987392601571360),(1123,1062977070576205924),(1124,257522057127387092016683155488),(1125,208915598884909),(1126,454892702778335270),(1127,19931725856),(1128,9298203974172413362340),(1129,628941247698974383220416757902),(1130,1044961022799683748),(1131,115466435870718985784246321),(1132,9298203974172413624516),(1133,1153061709319626942),(1134,139100905971886),(1136,120411020517526),(1137,572025878461775927),(1138,193520556818449),(1139,76170886956420413016080517),(1140,169328482099236),(1141,4612176960270029594628),(1142,114861087508179586827198500),(1143,828762948898160788),(1144,12618144956902162448454),(1145,139102919516317),(1146,1139538264443338957),(1147,9335097462319832735908),(1148,886458763938104537795170590758),(1149,1396149973036736550),(1150,139100905914525),(1151,1396185707164639270),(1152,107598235332395619655786537),(1153,495453140125728785),(1154,828762948898046100),(1155,99516339626118),(1156,1126024165750956215),(1157,3800484172986658979881),(1158,1724931989905834064),(1159,1603372184301789285),(1160,3514711),(1161,222105577119788),(1162,1711436586065633372),(1163,948292295525726639712807043078),(1164,9334881264245931221125),(1165,3121493),(1166,14021056788618216644628),(1167,1396198901773951014),(1168,1540340480276619349),(1169,846777897297813668),(1170,1040433780048076967),(1171,3547445),(1172,8449437548707872874653),(1173,100617461989524),(1174,562996686222671901),(1175,31131979875570177766735876),(1176,4612235508165166907412),(1177,37783433354950489835978772),(1178,114861087508179586827198532),(1179,68725651120160),(1180,208915598639187),(1181,1878069770600489028),(1182,32644834489262066062721056),(1183,1148538865957093533),(1184,1333121018595975206),(1185,8449437547607555735699),(1186,828761849185280148),(1187,75564874335439679986696349),(1188,104465887043734),(1189,9335097462319832473764),(1191,15385021453372368724036),(1192,9371986422125726867606),(1193,2810165),(1194,12987079838376353505309),(1195,7748194938614177049074114628829188),(1196,27808430166958259168346132),(1197,1153061709319880894),(1198,1657384043480358929),(1199,115463779539564123392483348),(1200,15571001528),(1201,8560320698775009263749),(1202,62870636653085369849487502),(1203,1927609366165757972),(1204,76169374120719644240347284),(1205,1445708812874547232),(1206,999887088206897294),(1207,2576106207839887475055036295618580),(1208,1720444885033271351),(1209,14093884498192760496183),(1210,17181769824),(1211,31132127499066211769253910),(1212,1153061709118554337),(1213,17181745377),(1214,140753059111093),(1215,990910679572062229),(1216,267426484283635801780595769380),(1217,17249067104),(1218,972895731307806868),(1219,9408668240540568223894),(1220,824258248953725061),(1221,7674633757517434462344),(1222,1720444884832018526),(1223,1148517422460141725),(1224,38387453524886736060530736),(1225,1616862093402497118),(1226,140752589594808),(1227,127008962560166),(1228,8302007728900404797638),(1229,1013430327178879174),(1230,1040450275608289427),(1231,9445881522748061950109),(1232,15369699512),(1233,15369773240),(1234,896317493198864519),(1235,42540407589477549259031706479166587036),(1236,139654017376430),(1237,108211478896886720403791879),(1238,33249445004553216240173104),(1239,8781695141208258961583),(1240,15503917240),(1241,15503990968),(1242,69521019982603231002017926),(1243,38386863152510234679238678),(1244,9445872500154570481824),(1245,8523251547150365376687),(1246,846777897163235461),(1247,1044962122310475847),(1248,1035944471051493460),(1249,1044962122310688903),(1250,1022420481855627428),(1251,1022418282630906004),(1252,8523224525002509566087),(1253,1711436586065502237),(1254,1135011021691650204),(1255,8449437547608159715461),(1256,1076461478293684399),(1257,77380661434325732129390767),(1258,828762948898250902),(1259,1445725306757038142),(1260,4685968442362444513312),(1261,4685936917165052919840),(1262,13208364209916567396390),(1263,8560329700476370092167),(1264,8560329705973257527431),(1265,13577375654783514107952),(1266,176480005865573),(1267,115459204999266211096936499),(1268,1148544913472086185),(1269,515036557509085332374604054664),(1270,208915733127260),(1271,77380661434328480975610037),(1272,6494006103054195196039),(1273,172880225866892682815815218067382907076614),(1274,124258908258427),(1275,4685909891720541560854),(1276,116558702747783),(1277,104465887043719),(1278,314470019275912684102266372134),(1279,102266461036689),(1280,238057085599776),(1281,1153061707238981804),(1282,15680218908594258329636),(1283,1720444882952609847),(1284,846777897163571333),(1285,1747442840008957956),(1286,563005485268410400),(1287,1148557008771129513),(1288,8782540864417967283195416368168964),(1289,130307430383781),(1290,1878047778421514260),(1291,1153061709319749822),(1292,1873628843874254896),(1293,7674638256168252833801),(1294,13208440770560342286377),(1295,224306882363473),(1296,1130522268155822230),(1297,140204712763580),(1298,76170886956408317247062180),(1299,118209647976595),(1300,1396163717401862163),(1301,12987079838376621506589),(1302,42540427780250874030321914837448441876),(1303,1026918033095172228),(1304,1148536666665402566),(1305,108202698242201285109932073),(1306,108202698242202934377373737),(1307,7969930302377627287687),(1308,9335025395928627847325),(1309,70126110225840184721842312),(1310,1148536666665402575),(1311,1139529467276443853),(1312,8117540287063797440645),(1313,14967038156),(1314,1612358492500041798),(1315,11437229051169969717255),(1316,7674638256169058181253),(1317,76473118411300978417803400),(1318,208915733127269),(1319,208915598639163),(1320,14429642884),(1321,127008492937429),(1322,3099395315889445421062),(1323,1153061709319749815),(1324,1139542110049312935),(1325,126035128849273411609469005),(1326,13134568226422474448964),(1327,77380587498732848476881044),(1328,17181761761),(1329,130857387729111),(1330,108312969494662),(1331,968378385771675814),(1332,972895727079120967),(1333,210015244632123),(1334,1044953874094424145),(1335,972895731106373767),(1336,1531274456948449348),(1337,1139540462862303419),(1338,4612154448320549060676),(1339,37783433336941040001228877),(1340,7261652348774667755357265938145318),(1341,9408979013654204031144),(1342,1040432680335081607),(1343,2941239),(1344,1824027674583752780),(1345,1004420928631717972),(1346,120960709206164),(1347,191585238111938433839082180878337988453812422461685857),(1348,1148536114828992690),(1349,140204713017532),(1350,12987070831177568526368),(1351,1139538261221646462),(1352,119861197504711),(1353,279253416822439958),(1354,118761685926095),(1355,8560262141533486194824),(1356,1837521980522930254),(1357,70126220951332925597876358),(1358,1044953874766020741),(1359,70126110225840185393381574),(1360,226503556464672),(1361,7969952822025031950483),(1362,29319919527918515347783700),(1363,9445881521098660233422),(1364,9445881522747927675086),(1365,118211661054084),(1366,1720444885033402462),(1367,7859141737249454276765),(1368,2941249),(1369,272378244514577813822673068064),(1370,13208337187768711438383),(1371,1468220762757849127),(1372,1396172513025081391),(1373,11437445226701466550279),(1374,69823878770936525482008711),(1375,1148538315999994054),(1376,4612176960270029504558),(1377,8781695141208057766014),(1378,1148548762434330850),(1379,8117526753722108256404),(1380,9445746397715736682656),(1381,1153045214162182304),(1382,38388006945228844958466096),(1383,139103322177720),(1384,140202833805496),(1385,9445881522747860566197),(1386,633901773121827542679561085076),(1387,633901773896644844117984641221),(1388,1544804498559189054),(1389,1914090321751965744),(1390,29319919527919614859411478),(1391,102767402570903684937064530),(1392,1720444883556876350),(1393,33249297399069380650074144),(1394,8449491592453157101716),(1395,945884722154261535866699104262),(1396,1062977070912282788),(1397,129757876101316),(1398,6457112614906776092808),(1399,7969961830873688367239),(1400,1040457421293019271),(1401,69520245219352135872135336),(1402,130857387728993),(1403,140752992379064),(1404,1720444882952806479),(1405,8265136760400524206236),(1406,1044962121573073092),(1407,125908847091925),(1408,15571017912),(1409,15369691320),(1410,15503909048),(1411,1031448024491663570),(1412,9445872506202488479932),(1413,8449437547608159789189),(1414,828762948696850567),(1415,1603340847884836900),(1416,1126026915805282482),(1417,169328482099220),(1418,990910679573217413),(1419,12655038445049581330454),(1420,217707195015214),(1421,990910679572783237),(1422,1148545463832297679),(1423,1031443076219551892),(1424,1387155418031472669),(1425,70126147096801536703266948),(1426,9445872502353392214173),(1427,1153061708313141438),(1428,8560329700476840345736),(1429,9335178530960543547549),(1430,140204712927407),(1431,2924853),(1432,972895731106570390),(1433,122060220833942),(1434,4501446951832146821140),(1435,140204712902846),(1436,17181761752),(1437,15348159470078624301064),(1438,972894631594926228),(1439,9408879927867479834831),(1440,13208945174268498165830),(1441,140203303641304),(1442,17181745368),(1443,14130701413602044952646),(1444,1720444884832075831),(1445,140752992379096),(1446,9445881507353825247377),(1447,122060220833927),(1448,14430150791),(1449,130307430326444),(1450,28412966863738020437499911),(1451,1396185707164614678),(1452,1396185707164639254),(1453,1148555909662572775),(1454,1950128461331185702),(1455,1616862088905768998),(1456,139102651064525),(1457,118761685901447),(1458,15385134050509878386741),(1459,8302034753247350726816),(1460,1031445275444158612),(1461,990910679572709523),(1462,16913375373),(1463,1031443076219043987),(1464,114852565040351141138219054),(1465,8302025743848535875744),(1466,138554371571901),(1467,127008090030249),(1468,1657385142991847465),(1469,38387453493361538668937248),(1470,1040457422433861800),(1471,4686035998008136097847),(1472,1062977070777794597),(1473,175928370511901),(1474,17114603689),(1475,999919528296767638),(1476,70126220762173494038659208),(1477,21475344425),(1478,140204712853688),(1479,9335065929974743187652),(1480,3579051201351647666205),(1481,846777347407683732),(1482,626467786025566774630070681732),(1483,3023169),(1484,8523224517305122979973),(1485,71637415128356456358346950),(1486,8523395679932774531204),(1487,6287802009404685512048074960191492),(1488,4686035998005652791334),(1489,139654017433777),(1490,945856316234981845352651374654),(1491,103367843513969610435764303),(1492,1837528577726980174),(1493,140753059455189),(1494,71335183677961894102401192),(1495,1040457421293019305),(1496,1842018980395655174),(1497,15101280465),(1498,9445881522747994513565),(1499,9445872513898734149806),(1500,1044961022799421573),(1501,421966752096624259329823143097241952206852),(1502,77077581330138582339649705),(1503,127008962322565),(1504,15237582619218283315238),(1505,115465033918153988346667030),(1506,4612235510914549547037),(1507,16980385976),(1508,17114603704),(1509,1032472219045813331833705873414),(1510,950360688592978068),(1511,9335097462319832539309),(1512,125908511531156),(1513,77077802650529023699435670),(1514,140202833797304),(1515,1720497661725851751),(1516,140203303641272),(1517,14093884498193632993367),(1518,12987070831176628568093),(1519,1031445275242807444),(1520,8744801644812892143752),(1521,8560320698774741164228),(1522,127557845835945),(1523,15906668685),(1524,17181376681),(1525,126458400653408),(1526,2028451434956780430203544915820550),(1527,9445881507354093748384),(1528,17249050720),(1529,7637672702180257267848),(1530,563003285439946772),(1531,628949710622483078592865738907),(1532,9445872501803636400285),(1533,633901773084911518938060529812),(1534,11363649242107861958661),(1535,1148557009174143198),(1536,140753059111081),(1537,3394592769462939975700),(1538,5192923331761277002917761473871892),(1539,1153060607526084765),(1540,1153060606586691772),(1541,257522057164172478927826354196),(1542,4612100396325772959764),(1543,1148557008368713906),(1544,8117526774614909689990),(1545,56494725369673081613575009960063975428),(1546,9371648620262064889941),(1547,9408884439712303276198),(1548,9482775003198496850098),(1549,1148555359436914863),(1550,140204713033950),(1551,26296165952668867930267652),(1552,1040455223477985427),(1553,1040455223679320279),(1554,1720444884026613847),(1555,8302034716959037333646),(1556,3763487110841554223108),(1557,38386900045993434027507756),(1558,572025879065509936),(1559,1585320401457225760),(1560,125908578394281),(1561,14564368470),(1562,30829305680793252013326340),(1563,14563328084),(1564,1071983720276615337),(1565,4685936921015491215398),(1566,762601289300864691053749485574),(1567,17531416839961858464342022),(1568,13134568225872583925796),(1569,139103322169528),(1570,29319808824936074953621524),(1571,14093884489946423287870),(1572,42540427933748185014709452675546947604),(1573,99517815898244),(1574,1072180899670766655730818007062),(1575,999917878961954963),(1576,11363649242107862130708),(1577,9445872500154973225117),(1578,12617996332616766775303),(1579,8560118009301034123397),(1580,139103791677566),(1581,8744747577974843482260),(1582,71939646596761015184359593),(1583,8707908163811694452869),(1584,103915929854108),(1585,55617340025853320164065437),(1586,8560329705974398263431),(1587,1783478785128718412),(1588,855784546058444950),(1589,17249050750),(1590,8117540287063663362181),(1591,11437445230550093045801),(1592,1720444885033345086),(1593,4686036001307274756144),(1594,9335097436478222172286),(1595,12617996332616565317651),(1596,15101001897),(1597,1531345375045763140),(1598,20737146928),(1599,97318457409577),(1600,71946574892537259368471455471251881988),(1601,1711436585126027349),(1602,3136189716049103593478),(1603,33551491928951996283306028),(1604,1396207697397170198),(1605,572025879065452597),(1606,1531274456680013892),(1607,197370861035621),(1608,4021845121114304888878),(1609,810742502202318997),(1610,14093884496543895789647),(1611,1531292598890307652),(1612,107598235323386772274356229),(1613,1783495277803135052),(1615,1657384043480219689),(1616,208915598770235),(1617,172880225866905062820892410160325746376708),(1618,855784546662424726),(1619,1720444885033345118),(1620,15054128484548451450912),(1621,1787968085936906244),(1622,314467298934492069411074416660),(1623,222109872152620),(1624,945894393560854487196821405758),(1625,115465624213968196416880702),(1626,11363433065476853497862),(1627,13208422760010325221414),(1628,1535783001827647508),(1629,30528771529030001079164948),(1630,14647106637931078631428),(1631,1783460090746355756),(1632,15976758422209103831069),(1633,14647097629632178044934),(1634,250081419057316350360830394372),(1635,250091091644622525645348741157),(1636,15089828495700107870212),(1637,1148557008301703358),(1639,100616858050710),(1640,1387164214124453908),(1641,1153061709319823535),(1642,77078245408419437031456918),(1643,10920940892388331790341),(1644,1387137825308483604),(1645,1720444882952634415),(1646,7305658333200229924999),(1647,1842004136720449577),(1648,21460425785232951204831250),(1649,1783494178157273166),(1653,15237573608719084118071),(1654,855785096552456327),(1656,76471531788648106408951977),(1657,77380587633867778487451857),(1660,119687382821052574121762885),(1664,59243416400319521383055493),(1665,14020912673430140526628),(1668,9445746397715736297617),(1669,98966516178965),(1671,1013408883010084885),(1672,1031427681043259561),(1674,9445872513898734067886),(1675,8744801638765108428936),(1676,99515802632220),(1677,1932095923027591238),(1679,1387164214124494893),(1680,13577272069241694453807),(1681,139654017171535),(1684,767611684168205080125381959686),(1685,8523251547150365376681),(1686,123710025089228),(1688,100615448477828),(1690,1720444883556876379),(1691,9371986446864738533545),(1700,623991905946860888497117528197),(1701,1589831148581290032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286238dc8770bd5 0xdc462081150f76 0x170c2f387330a72 0x51c05287630ece) (w 0x1b5408e85210436 0x18e208ac76108b2 0x1b6c01b81ab11ca 0x11f4372865d0d8e)) (q (w 0x51c05580b30762 0xf3c3af85210436 0x47408a87611016 0xbaa08ac4590daa) (w 0x1e5c3b7821b026a 0x47636186991972 0x174440382810ea5 0xdc61d8811d09f2))) (q (q (w 0xa063cb82810edd 0x300a22cc4410ebd 0xdc43b08147062e 0x10c43ce4317822a) (w 0xec408e83d30502 0x300c22c8358823b 0x1dba140c11d028e 0x47414087970dbe)) (q (w 0x4546858115062e 0x8bc4ab8a44822b 0x19c459a888f0fc6 0xbbc624824f0b6a) (w 0x13342ab886f05e2 0x47629081470762 0x314c56589b91a59 0xc5e20a82818276)))) (q (q (q (w 0x15c44ad4359822a 0x1e9c2e1860286e3 0x116443b8c4888b3 0x32ec218871b18c2) (w 0xeaa22cca610762 0xdc2081c4a90206 0x1ccc630834d176e 0x170c08184311076)) (q (w 0x298422c879f0f46 0x13241d687508207 0x2fac43f812f0262 0x32ec218811d0ee2) (w 0x29843b084a90762 0x40e08a83590206 0x342a08ac7bd161d 0x40e3aa810306b2))) (q (q (w 0x22c04181fd0449 0x1d7c65687608117 0x476081861718d6 0x1efc34882690f65) (w 0x91c466867110ca 0x7f611581470436 0xfbc2ae8adb0d95 0x2ec46428a99143e)) (q (w 0x9a6219847d0762 0xde32e86c7006d 0xec41e782690dca 0x14840a381fd0436) (w 0x8b4335426988fa 0x32140b8853f07e6 0xc4c37a81150c52 0x9a42bb8ca30aae))))) (q (q (q (q (w 0x2cc1d8847d03fa 0x148410d81470156 0x31ac3b086170ebe 0x40e3aa8103023a) (w 0x15241b38b811809 0x267c3a9411d8da6 0x9a6298813503fb 0x9a4552844103f9)) (q (w 0x7f61d885310ece 0x14c43b38a5718e9 0x2d120fec1fd08ea 0x40c0fe83598fe6) (w 0x152c168894683fb 0x14e42c243ab8bda 0x7f663581fc87e7 0x1166298899f1a15))) (q (q (w 0x15c62a4846d0bcd 0x7f408184590ecd 0x338433a41fd98d6 0xc4c3ea44599806) (w 0x644324876301ae 0xb441ba828d1532 0x171c2a583530396 0x17bc2ce85b50b8a)) (q (w 0x116421886d30bd6 0x99423e83b101a2 0x155c57a876281af 0x35c51644598aaa) (w 0x1c4c2c240d788fa 0x15de5f68bcb0962 0x1c5c17584b10b09 0x17be36786cb0d32)))) (q (q (q (w 0xec42bb803b11e2 0x179c2cc8bac8aef 0x15dc2f783ee8c07 0x25bc21886030a72) (w 0x35c47e82bb03ca 0x86c23e84d50762 0x179a06bc6df0ea6 0x16d421884b107e6)) (q (w 0x1a442fa83d305d6 0x21943f187171102 0x92433886770cf2 0xec422c80d7045e) (w 0x16b410d853108fa 0xfb206bc7550a62 0x147c0bb83130eda 0x7f406b835887e7))) (q (q (w 0x32bc56c40d78206 0xec4642862907de 0x15de23e80ab0166 0xcc47886c50341) (w 0x91a019c03b0072 0x249c3a382e3059e 0x50436789110d32 0x15dc1f7868b0382)) (q (w 0x2cc1d88c850c52 0x1b020d0c47d0156 0x1b3c4a58699116e 0xec01988f1027e) (w 0x12a42f883e901a2 0x1b02019caf509a2 0x13d44a583011a62 0x4bc2c78247027e)))))) (q (q (q (q (q (w 0x249c3a382eb0bea 0xfbc36789110d32 0x1d8c2688af50066 0x11640d0803107e6) (w 0xec41f482651a16 0x14c423e84a90be2 0x2b9c478403b8436 0x1f043df87e318de)) (q (w 0xb8c5d8868f0d52 0x1d6411582cb16aa 0x11f41d8821b0076 0x40c06b83590eaa) (w 0x2bac3b140d783fa 0x42c28ba70a72 0x1ecc000c4b105da 0x228c38b83d307aa))) (q (q (w 0x1d043a187451022 0x13541d889d90bf6 0x23c20d0c45908fa 0x6843a188a318aa) (w 0x116423e83b10bf6 0xf5400082ea8343 0x1c5c44086910f66 0x19dc33c88650f7e)) (q (w 0x11f41d88cb50ce2 0x684166896f08b2 0x257a000c4d50436 0x1b3c48889270e8e) (w 0xfcc3b1803307de 0xec43a984590002 0x86c29886df08fa 0xce3298af48003)))) (q (q (q (w 0x27643a084b10c39 0x147c2ab8ae11322 0x43ac41a18436 0x1ff434882e28003) (w 0xb2c4fb8b5501a6 0xec410d80010456 0x1d7c3aa847d09aa 0x4bc01940018c2e)) (q (w 0x133c4ec80d10ec6 0xfa43ac845913ee 0x185c10d847d0be2 0xb2c3ac41c18076) (w 0x43aa803b0382 0x7f406b86170ebe 0x68a000c7570206 0x26ac55a8c99198a))) (q (q (w 0x1d242c98b5c8077 0x2fea06bc5fb13fa 0x19941bc4103976a 0x7f646d83708383) (w 0x179a15ec29d0579 0x64440c435999e6 0xde62b489ae86e3 0xdca1f9c559190d)) (q (w 0xbe423683a900d6 0x208c175446d8a92 0x50412344cf826e 0x15ec4df89d88aef) (w 0x31f4127457b88fa 0x179e41c86c88b5b 0x10ae050842b078d 0xab22f7c717193d))))) (q (q (q (q (w 0xab611d89090856 0x8ac1658c7d0491 0x18762048c228c07 0x1f231cc51d1201) (w 0xa4c312407d894a 0x19262258c0c8c4b 0x9ca187c52f061d 0xedc622427381aa)) (q (w 0x19e628e86f48ceb 0x452001c0031a51 0xa5414d41158a36 0x1a2e298899e8537) (w 0x1c2a1dac3b51825 0x77c5a946a98572 0x17b42d183e509de 0x98c235825d0b3a))) (q (q (w 0x26521f2c2b90186 0x2c945fc44ef8c2e 0x1b1614a8c788d83 0xa6a369c1391085) (w 0x1844345429b8a5a 0xeae47e83aa8d17 0x298236ac1951619 0x129445446f58c2e)) (q (w 0x288c30883530ace 0x1c6e30882b9180e 0xec43a9813512b1 0x285c161875f0436) (w 0x17ac2188471083a 0x18442e183c91446 0x107466988dc883b 0x184453086110e36)))) (q (q (q (w 0x107600087550ece 0x2bca38dc2d113f5 0xa4430889d305b6 0x10740008767046a) (w 0x10c424b88028e8b 0xd4c46e8a228e9f 0x256c252849d05ba 0x223c06785551152)) (q (w 0x1d4a3a8c6110d72 0x1db6218844110b6 0x1db41d8875107a5 0x2a923a8c5c30c22) (w 0x11d42e1876d0762 0x288c12984f68f3b 0x2b4a3dec54905f2 0x1d443b082690f3a))) (q (q (w 0x8cc01d42698c22 0x1efc44782310de2 0x1ae435f86870cca 0x13340ba83b10d86) (w 0xec3a783d28077 0x25ec3b0851f0436 0x1d8c134875f0fe6 0x8c630883b1117e)) (q (w 0x1d8c3f987511029 0x8c45c688830eb2 0x10743a287670eaa 0x125c56942318002) (w 0x1076295897c84d3 0x1d4c43c86d51a31 0x1b5611a82911026 0x8c436a87f31361))))))) (q (q (q (q (q (q (w 0xcf236ac0010522 0x2694226833f0b4e 0x346421882ed00aa 0xf4c1ea874b072e) (w 0x240c5bc82b910f2 0x155c3a986b90e22 0x147440986b30436 0x8d414883b10ec2)) (q (w 0x3462226c76308fa 0x1d4c43c89290e36 0x147c35986d912aa 0x1d8c148847d0762) (w 0x2b3c3af444d889a 0xa4436a844d0fe6 0x2642226c2310002 0x86c2908a1f0aba))) (q (q (w 0x10cc178862b1532 0x11f41d883d307aa 0x4bc10d857a8b4f 0x1d842688af50ca6) (w 0x34406a80d30b4e 0x1bd43af89f70bf2 0x17c41d883e90a56 0x147445d457b8596)) (q (w 0x169e3b187610ebe 0x1a1c33281a71751 0x1bfc38a83d307aa 0x30ec2b082730076) (w 0x147410d8a1d0aae 0x1d8c3b08175099a 0x6820d3c2cb0762 0x35a0d0c3b108fa)))) (q (q (q (w 0x6844ba40d78aae 0x69c29882cb0ec6 0x8c422687590af6 0x1d8c0d0875e834f) (w 0xb2c2bd81a70c2e 0x1d54118844d0eb2 0x18ac1bf84248343 0x35406987bf0fc6)) (q (w 0xb2c17189b70d1e 0x8c61498758834f 0x12139c52d18b2 0xd4455343d58a36) (w 0x152c54588fd08e2 0x285c16e8bb71406 0xf543bf811d0bfa 0x1e042e186110a6e))) (q (q (w 0xf2414987770f0a 0x2fa208ec2730762 0x195208ec11d18d6 0x68408e86170952) (w 0x170c308886c823b 0x1d5c3b3875f1722 0x1d82139c11d0762 0x143a9868b0a36)) (q (w 0x1d9c3af87631722 0x6841d882730eae 0x185c2e0411d823a 0x4760d0811d0952) (w 0x16642e388630395 0x300422942738756 0x177a1d5c4a90c2e 0x17c41643d582ba))))) (q (q (q (q (w 0x23944f3874b0496 0x244449386d90e8e 0x3443d986cf0f7e 0x11f42f8818d12a2) (w 0x1e41118084889b 0x1d2c66783370672 0x4fc09b80d109ee 0x17846018aa50fee)) (q (w 0x11f41d88431112a 0x1b7c3a98be51802 0x36c1ea800c810b 0xb5c0c28ccf19da) (w 0x1d4c0428273038a 0x1d8c28d87610dbe 0x1d2a042c005089a 0x1b6401488e502d6))) (q (q (w 0x343df8b99005a 0x34406d80e10f66 0x11f42f8818d12a2 0x8c429b808482d7) (w 0x1fcc5f240858eb2 0x2143ab42238efa 0x14dc11883ab0446 0x27ca042c11d0342)) (q (w 0x79c27f84df068e 0x79e4fb80d508fa 0x23ec47884fb0ec5 0x22c433f86c70cfa) (w 0x6741d8800503ce 0x35423e822b0596 0x92a0f3c9f701a6 0x249c40887fd10d2)))) (q (q (q (w 0x1ff219bc6cf0d8e 0x13ec47d867f0a36 0x1c9c0698337084a 0xec411580fd000a) (w 0x4bc684874a866f 0x11d430186c9043e 0x185c37a8763066e 0x79c11582cb0ebe)) (q (w 0xf565f885b2866f 0x2140f387f3066d 0x2163ab81a1023a 0x178c08ec33909ed) (w 0x79e6888a4b02b6 0x1d8c3a9818d18c5 0x79c3b0851b1026 0x8d46008be50192))) (q (q (w 0x1d9c14a82430eb2 0x14dc1d58223141e 0x79e0d08085052a 0x6840428537151d) (w 0x15c02e85dc8447 0x204c3d78762866f 0xf243b080c90a36 0x32614a8a0f0486)) (q (w 0x324525805f066d 0x12a414a8537141e 0x3243f983d48193 0xa540f382650446) (w 0x2160d08537010a 0x1d9c064c8151685 0x79e29887a28343 0x15ca111c59d0519)))))) (q (q (q (q (q (w 0x1ec1a185170712 0x136191818f009a 0x1ee2ae85571851 0xcde25285670729) (w 0x19b21c4c51f0345 0x2b221d5c2c50592 0x179c17243d58926 0x11f42208adc889b)) (q (w 0x21e41d887670ea6 0x4d43a94453814a 0x3443af845309f7 0x294148890510f2) (w 0xcfa229c001010a 0x10c452f44ff8082 0xbb418483d1005a 0x23241a543098792))) (q (q (w 0x265a2b0ca99143e 0x31ea0c9c3230326 0xae409c802505e2 0x17e43ff8753016a) (w 0xec43b085a70a42 0x3540478243014a 0xb2c337874b13ee 0x335a012c47d0eaa)) (q (w 0x2d433287630a3e 0x4bc09a87490066 0xfa422c89d90bf6 0xb2c23e821b0486) (w 0x27dc06a808f01a2 0x922bdc7590ece 0x1d642bd85a70a56 0x114c3af87550ece)))) (q (q (q (w 0x32a2012c0850002 0x2b743df84330db2 0x1582229c3b107de 0x114e229847b08ee) (w 0x2cea2b0ca7b0eb1 0x4410d85210dda 0x307c3b08019002e 0x14ac58e83528023)) (q (w 0x1d8c06787608af7 0x1a0c45486fb0aaa 0xb0c393826d08ea 0x44308857b03fa) (w 0x77c13082290b42 0x20c45118551038a 0x29407b82b9180e 0x462b086110486))) (q (q (w 0x11c449e8417143d 0x20c451185eb0a72 0x33a114c6110b86 0x18243b1888f0aaa) (w 0x84c16e8cd30d1e 0x18a4315822911ba 0x2bc09a821b0a42 0x3543b687610ea6)) (q (w 0x18442e183c9011e 0x9c442082e28427 0x18ac59b81730586 0x148456e845308ea) (w 0x2bc05481350436 0xec43b687610ea6 0x4410986110b86 0x1ef42fe40118ac2))))) (q (q (q (q (w 0x135440a888315a6 0x184400080850022 0x219a008c755004a 0x9609b839d12d6) (w 0x2a625282dd0a89 0x1a403cc07917e5 0x46008875e82e7 0x84e26885251639)) (q (w 0x40088291178d 0x2ac417142298eb2 0x1d8c229c21b143a 0xb2c3aa86f50ec2) (w 0x8a600882290ece 0x442a2c61712f5 0x70437f42298452 0xd3418480cf067a))) (q (q (w 0x23742aa838d070e 0x125c5968bff154e 0x146437a85c30c2e 0xec0ba84151686) (w 0x14643b087630436 0xec437a84151686 0x1d5453d8759014a 0x4114861704d2)) (q (w 0x1f42000c011010a 0xc6c19b4011996e 0x1d2c08188950077 0x1bc60e41038cde) (w 0x342c052810308ea 0x19bc3a5406f8ebe 0x159c44a8bb68207 0x40c23a8b37183a)))) (q (q (q (w 0x342c669806f0272 0x2143b1875f0b86 0x13e428d8a8680df 0x405283c907d2) (w 0x40e04287611a16 0x236c3b188950f9d 0x170c081806f0586 0x1d7c6858c010ece)) (q (w 0x31ac0008537010a 0x1a44177894e80df 0x11f41d882e3034e 0x16fc45641038596) (w 0x85c10886690302 0x18a432b851b0206 0x434059822b0c46 0x27dc04780d50eae))) (q (q (w 0xb2c23e8761033a 0x429b8c010eb2 0x146c3b141a7810a 0x1d6414988a502d6) (w 0x7060428d0b0002 0xc2c6148d230a2d 0x228c47d88f102da 0x17ec3a487430d0e)) (q (w 0x11f42f881e50abe 0x40c2df8b1883cb 0x195c0f28181115a 0x1d8c06a86230c52) (w 0x2cc115851b13ee 0xb2c3ab810d0156 0x1bc23e81a70382 0x1d843af819d0762)))))))) (q (q (q (q (q (q (q (w 0x1be0008537010a 0x1c14291891715c1 0xb2c4fb80d51762 0x2ac000819d0456) (w 0x40e23e8757010a 0x1ecc086c313107d 0x60623e83b111e2 0xa140de823b13fd)) (q (w 0x10c41cd84b2834f 0x61428482730c42 0xb0c02f81a702da 0x2b84612874b0b16) (w 0x1b643a388e50bea 0x1b2c3df89110df6 0x5ac3b184590302 0x40c3ac82311802))) (q (q (w 0x2ac059876708fa 0x342c3ab868b000a 0x429984d5010a 0x342a037c75f00de) (w 0x2140378617062e 0x2e4c11a8cf080df 0x1bc04280a5052a 0x1ba081c7590002)) (q (w 0x17ea0b5c001151e 0x1f143f180d500f6 0x4d422086d915ba 0x1aa43a980af12aa) (w 0x11f416583b1011a 0x56c3dc800c80f7 0x1d8c14d815900f6 0x21405282950792)))) (q (q (q (w 0x40378537141e 0x429b816b0ebe 0x15c006407b8206 0x2b944a18a4b0602) (w 0x1d8428d814e815f 0xa54121807b015e 0x1bc29b8085014a 0x1bc14a884f0002)) (q (w 0x84433640018002 0xe845b9406f842e 0xa3416185fa80f7 0x145428b85a10aaa) (w 0x23c41f7830b01a2 0x21623e87bf0fc6 0x2be3a98d1910f1 0xa142d0823b1779))) (q (q (w 0x34da081c18d05a6 0x3445ac414f840e 0x93c0a686e882d7 0x184440d418199a2) (w 0x70630b8baa834f 0x79618d82f706a5 0x16441db8af906b9 0x1bc44a0816d010a)) (q (w 0xb1c16687e30cc2 0x93c2d686710cee 0x11f410d81470a42 0x43ad81a70ece) (w 0x2140e0875e810b 0x1cca042c0010eb6 0x14ac04241a78b8a 0x1d643ab87550ec2))))) (q (q (q (q (w 0x17840148ac6810b 0x206c2788b9503be 0xd4a114c2fd11aa 0x8a2134c45508ce) (w 0x214268875b0a4a 0x352c25c40858002 0x2ec1df885c84e7 0xc2601483e68537)) (q (w 0x20a18bc30712c6 0x45e0788117074a 0xcde268852711a9 0x1e6a19ec52d1801) (w 0xd760c682930c4a 0x32ba0fdc1fb0395 0x5744b143b7842e 0x53c61c446789a2))) (q (q (w 0x18c09d8116829f 0xb941db82ea822f 0x30414d800c876f 0x14b411889608a13) (w 0x21600080850eb6 0x73e12781cf05d5 0x206a118c52b12c1 0x1c3c2b245518a56)) (q (w 0x159610b86028ac3 0x13bc0e0852d052d 0x15ee000875b04ca 0xc2c5fe895311e1) (w 0x5b40f88517186a 0x2d6447f8a2901aa 0x1554165822b09f2 0x354069862883e3)))) (q (q (q (w 0x21944888bfd1786 0x1d840f8867f0d0a 0x157c22c85650cd6 0x20dc3db85fb0b7e) (w 0x674165847d0456 0x10643a441f18a5a 0x7c63af822b03e2 0x148464885ef0ced)) (q (w 0x19b43b08a1f18a2 0x157c22c855d0aca 0x20dc44885fb0b7e 0x1d8220cc2cb0456) (w 0x314409780d10066 0x1a1c49382e916b2 0x86c20c87490d32 0xfa416581f10eaa))) (q (q (w 0x17c43ab822b04ca 0x2142bd875f08fa 0x21630885508067 0xcc3b380010eb6) (w 0x16642da8ba48067 0x10662078b6883e3 0x2eea181c30306a5 0x300222cc1470282)) (q (w 0x21621aec52d06ba 0x159630b84111696 0xd141f083230dcd 0x15ee29584130686) (w 0x167c1df89c30019 0x15ec1f083e70046 0x22822bdc52b0826 0xb2c5ac8b170d02)))))) (q (q (q (q (q (w 0x2784006459188fa 0xbfc2cf83bf0656 0x14ac1f383e10af6 0x116611584588af7) (w 0x2da2bdc4130af5 0x1aaa2d3c61b0c7e 0x30bc25c8a2b0732 0x31da2d6c135076e)) (q (w 0x4e407743b98772 0x5b435888f081df 0x1f8c46187b70bf6 0xb2c23e87c10f7e) (w 0x86c09a88208bbb 0x10c423587550ea6 0x15943af857b17ca 0x3c006457b8a56))) (q (q (w 0x1d4c2d3804d0536 0x1b643a585ad00be 0x34406a808f0d1e 0xb2c2c885dd0cde) (w 0x15ec3ac82970456 0x1d5c3f8852b12c2 0x1d6c2b2875f08fa 0x1d9c01980a50002)) (q (w 0xce000875b010a 0xd4a026c0730105 0x291a042c361070e 0x25fc127408f81aa) (w 0x31f43eb45658dca 0x93c1178a548af7 0x11541de83de8b23 0x9c453f80ce8b5b)))) (q (q (q (w 0x2cdc60e82c30aaa 0x2cbc12740cf82ea 0x103c1d084c08bbb 0x178e04880c68bbf) (w 0x2b522f3c59b171d 0x179a2fac41108ba 0x117458485eb09d6 0x1cca0e0c4110382)) (q (w 0x83417444eb947e 0x179e3608756841b 0x892106c2cd0419 0x1634359422583ae) (w 0x85c48945f9931a 0x1b922fec2eb05ca 0x16460a387d70b22 0x85610782151099))) (q (q (w 0x1fba1dcc3b91991 0xe5230dc559061a 0xe8c1a94625863a 0xef41a9462b8752) (w 0x194e2ab8c248c7f 0x32f232ac6ab0bf9 0x1f8c2fc466f81a6 0x19f601987628bf3)) (q (w 0x19a40dc866f1911 0x1a2e2c5898c8d0b 0xd12358c3bd127d 0x10c19d46b39766) (w 0x19bc55d46b9868a 0xb1448986690c52 0x17b450982608d83 0x1b560ff81b88d97))))) (q (q (q (q (w 0x1f5a36fc1350a1d 0x1b9e09a82eb104a 0x168c59583690d95 0x16a451c83e70b36) (w 0x11ac06183e50572 0x1aee37286ba87cb 0x35461a814d048d 0x249c47d8a2904da)) (q (w 0x11ba365c22b0d0e 0x14bc28a446f8846 0x102c5a1452f863e 0x288c2768a128ddb) (w 0x25f44f782411516 0xb0c23a85fa89db 0x26b2387c28b1126 0x144238dc21b0a3e))) (q (q (w 0x287c25b47278a56 0x338c21d85a68e8b 0x235a2d3c6230d5e 0x19c449387e30e76) (w 0x16dc11582490c06 0x188e01c8c348c07 0x13ca373c21b0dcd 0x68c281813f0996)) (q (w 0x160a0d1c6610df6 0x65a3a7c53b0a42 0x12e28985110096 0x2aa20cbc52109d1) (w 0x25ec1ac44e98c26 0x114426085c508a2 0xb7e10382de86b3 0x1234204831907f5)))) (q (q (q (w 0x123654e800c88a3 0x1ac21acc48706b1 0x37c006475188ae 0x14ec61e40e781ce) (w 0x123c665476d8a86 0x13d401181b88eef 0x1494288479b82ba 0x16dc453479d89a2)) (q (w 0x43bc47af8596 0x1c242a3477b8ef6 0x149427a45478cda 0x111c5278b708e13) (w 0x1ee610d8c2c8f6f 0x1ef6149852d1711 0x1f1624f849906a5 0x2d9a3e7c48f17fd))) (q (q (w 0x2cc06c446388c6 0x2f4a06cc22b0156 0x1f46095838f0726 0x1b323ebc0ab1985) (w 0x2adc28046cd88b6 0x162c50247ef8a06 0x144c5a189a88fef 0x176a3fec525132e)) (q (w 0x10e42eb47ff879e 0x103429b88049007 0x202e30887cc900f 0x15ca409c22b1525) (w 0x206628a8511040a 0x212a411c40707c5 0x14ac54d4825881a 0x20c60348106905b))))))) (q (q (q (q (q (q (w 0x1afa41cc53111b1 0x1fde1e989330fee 0x120241dc41307bd 0x104456844818c2a) (w 0x210e1d4833e907f 0xcec425cbe311b1 0x2c840588896909f 0x2fba42dc81110ca)) (q (w 0x13242ec4150c2a 0x1fe445a404d80aa 0xc6c54f48698bb6 0x1f0c681486d8a56) (w 0x163c2ca893090df 0x21ba126c633049a 0x17d442c459590ca 0x2b5c2d546338822))) (q (q (w 0xf9c3ee859b06d2 0x13344c047dd87c2 0xb4184486f82ea 0xe2610d83888613) (w 0x91c43bc58f0e7d 0x1bcc37889270e6e 0x208a43cc53b161e 0xa441148938776)) (q (w 0x1002016c3bb005a 0x2662411c38d0722 0x113c1a94897864a 0x302a451c45b1143) (w 0xefc55148a5899a 0x42414f8110914f 0x22b609882ea853f 0x2e1a452c1471149)))) (q (q (q (w 0x13443844487890e 0x22c624d83028e13 0x13d245bc45707c1 0xbf42988b1f0b3e) (w 0x330436d48bb8826 0x2b0c3ce48bf8dc6 0xe1c436479d89a2 0x1c9e3938819069a)) (q (w 0x15fe5bd857f13b1 0x34d2436cc8f1489 0x1a9434f866708f2 0xc2c444828c8ccf) (w 0x1a7e281850102da 0x147c165817501ad 0x222658a800c81af 0x31a464ca511739))) (q (q (w 0x1be447c48d5800e 0x39414b48d78d0e 0x239624884c491bf 0x23c629d851b14b9) (w 0x23e639d8c4d0e5d 0x17dc3a488d70e85 0x199e33387ee91af 0x2fda480c88f0fc6)) (q (w 0x109c2d249178856 0x24c6048809507fa 0xdaa15fc2bf0c1d 0xdae1c383830fa6) (w 0xe0e20383bb07f5 0x20e23e9c1d50205 0x104c58f82fd0b3e 0x223c3f18cb09267))))) (q (q (q (q (w 0x141455d493d8aae 0x24fe2c68b488a0b 0x2d8417e8a910675 0x2efc0064943880a) (w 0x149c1028514928f 0x15bc2b9831f09a2 0x252e1d68b4c8adf 0xe52274c48f09d1)) (q (w 0x14a4632494d9046 0xc9c1ff494f89a2 0x8f406f828892a3 0x2126424858092a7) (w 0x2d3c59980910019 0x38e071895092ab 0x10ba46ac00b11a9 0x21a049c3df0126))) (q (q (w 0x1724553495780e6 0x2edc10388a892b3 0x2a124adc5c30c16 0xeec2038b1512aa) (w 0x235c2c5871492bf 0x24d24b5c2cb0aae 0x15ca49ac7bb0f86 0x14a4431496f840e)) (q (w 0xcbc384486389a2 0x14c40d881b30a2a 0xd7c35541b189a2 0x17542eb8483195e) (w 0x1cec6128aad0bee 0x16dc33889270fc6 0x7c01f800c865f 0x75c0fd435f8122)))) (q (q (q (w 0xea402641fb853a 0x25fe09a8bc492eb 0x168c185850714cd 0x141e07283fd0802) (w 0xdca009c01305e5 0x2782033c30500ce 0xf1445542f38646 0xb4c4b78512860b)) (q (w 0x8d4156825d04f2 0x97413e862c86e7 0x81c14645a3846a 0xdca316c191135e) (w 0x1454146838d053a 0x166c0e3823509a2 0x27404b83c3077e 0xa7413c825c86e7))) (q (q (w 0x94c468429d846a 0x134415687ad0562 0xf0c1df859b038e 0xdcc28942ad813a) (w 0x134404b82ad053a 0x169442b888a853b 0x7242688235053a 0x95c46842ad838e)) (q (w 0xab42d180910f5a 0xaac2e382a1054e 0x13440e3829d0b4a 0x784120429d846a) (w 0x6440e5816109e6 0x25ba0c8c29d09a2 0x25c14685a50c0a 0x14541c682350122)))))) (q (q (q (q (q (w 0x64626881910a26 0x58427981e104c1 0x72c06d862c8543 0x134414e81910542) (w 0x13441794191846a 0x13445dc8191001a 0x5944b1800c8323 0xc9c4f0429d801a)) (q (w 0x9fe1e0827e8543 0x642153c0bf005d 0x122c61341918a4e 0xd442b942ab81e2) (w 0x43ae42ad8b9e 0x2c432442b18eb6 0xc0c2784327925a 0xbe468b8aea8607))) (q (q (w 0x134429289c30646 0x26a40e485ce86e7 0x122e30a85ae8783 0xece1d984390835) (w 0x236220dc2191159 0x14943ce443986da 0x594625825c8b47 0x2d04307460584c6)) (q (w 0x27b2324c5b50b16 0x1e7616582e30ff2 0x17d2233c52908cd 0x185c0e045f58c2e) (w 0x1fe6207882e8383 0xdaa319c6170c65 0x1844276436b893e 0x1f4625287d089db)))) (q (q (q (w 0x22923fec4d10ff9 0x1474437482f8a3a 0x1646432859090df 0x22965b68c5b053d) (w 0x1d92013c027053d 0x8f44a348ab8002 0x251e0e289cc91a3 0xba412c2951049)) (q (w 0xd8414f811103b6 0x16dc48a402f86c6 0x149c18084f483b7 0x1344293881c86c3) (w 0x134421c83e686c7 0xbfc17d846e8873 0x18c1538111020e 0x1ac4ba42a7817e))) (q (q (w 0x207616588d688df 0x2dda4b1c0bb16d5 0x4ec472496f852a 0x1196205861708ca) (w 0x3a21b5c36b098d 0xa41a087bd063e 0x2af4066802b003e 0x15545a440cd8122)) (q (w 0x14e40d140e98a26 0x155c0ba821b12d6 0x147c4f141a38a3e 0x241a783c691cb) (w 0x14c42cf8b231072 0xef42278b068013 0x1a1c34c819e878f 0x1b0655c86c0833f))))) (q (q (q (q (w 0xafa41cc2f91085 0x16c215fc5c901e2 0x54c53e48438522 0x99e133898f120e) (w 0x324a32ac6990ca9 0xa224b5cbdf1822 0xc741a14975846a 0x14ec101825e932b)) (q (w 0x22b610f88ac8407 0x2bf2313c6271415 0x5c428149998a56 0x274457945038ab6) (w 0x269630a897a933f 0x16923cec44b0f39 0x111c34b49af813e 0x10fc64649b1826a))) (q (q (w 0x26e61658b82936f 0x2e624d7c42b135d 0x76419a415582aa 0x40c0ab81b7024e) (w 0x40e0c68baf0a52 0x49e0e588571211 0x1e320abc35112b1 0xb2465f43358882)) (q (w 0x193c32080b71452 0x54600b81510ca2 0x67e493819f11d1 0x53a294c13908dd) (w 0x40e0c682850206 0x26320a7c9510019 0x172c3ab46418dc2 0x194624c81568c9f)))) (q (q (q (w 0x1f621e9c43f07a5 0x16dc3d846e18182 0x1f66419800c8f63 0x172424c80f510a9) (w 0x7ce22d81f281eb 0xa2a2b6c56d0c49 0x7ca312c041007e 0x111c3b541f3881e)) (q (w 0x7c0064857887e 0xdb4097829e9213 0x14e45b6855310d2 0x7840f14951975a) (w 0x4420f1c7b509e6 0xda4384825704a6 0x4465b6855306da 0x11ec2a088110c8d))) (q (q (w 0x2084434869108ee 0x10fc1d8821b116a 0x72c079800c8c8f 0x5841b68373021e) (w 0x2bac38488d916da 0x1f841e880a505da 0x13445dc843f0762 0x2baa079c2af0a4a)) (q (w 0xcdc17e82570872 0x267219bc7190a4a 0xdb45754373881a 0x134418b88e7060e) (w 0x1344398800d0a4a 0xc7c180884e862f 0x58c093443989a2 0xc041b084390012))))))))) (q (q (q (q (q (q (q (q (w 0xde4618819109a2 0xbe41a944398a4a 0x313c60c83c50012 0xc5c21c800d047a) (w 0x2642ff86010322 0x2d2c30c821309a2 0xbcc61885250952 0x2c4221cc52509a2)) (q (w 0x31a23dac5c9078a 0xb4c0938167013a 0xbe457587090a9a 0x84c1bc87b506a6) (w 0x8f40c8852509a2 0xde62a98bac824f 0x14541c883930fb5 0x24316832d0ae6))) (q (q (w 0x134404c809d0142 0x10e4209823d0a4a 0x12a430c833d15ee 0xd341bc40098322) (w 0x173c1e081c71032 0x2640c880090b4a 0xcf411e852509a2 0x2362004c4a90c32)) (q (w 0xd441a78819065a 0xbcc00681270012 0x103421c852509a2 0x25443a940098872) (w 0x1d5c21f83270eaa 0x58c014875b013b 0x104c5df83610eca 0x149426884390012)))) (q (q (q (w 0x103459440098322 0xd8401082b10053 0x134400485250602 0x341b982b08143) (w 0x149417980090142 0x8a2050c75909a2 0x64405084131862 0x1d64004852509a2)) (q (w 0x8f41e18b108013 0x149426882a114ca 0x185c20583588143 0x59c010802882c7) (w 0x644575870903be 0x7141bc42298a4a 0x28842ff89a88543 0x13cc5d680a1038a))) (q (q (w 0x2d2c0c8852509a2 0xda447083528143 0x298c20688230142 0x2863ac822901ca) (w 0xc5c2d2842b0259 0x9dc13c83910726 0x1ff42b982ad15e2 0x71e0e281c71352)) (q (w 0x1c64268861706f2 0x8a65a581910a4a 0x9e63c880330c31 0x2eb2114c3690451) (w 0x9e430b8229038e 0x149438c8b4b09a2 0x71e5a589830322 0x9e44d486170541))))) (q (q (q (q (w 0xbe4180800d024e 0x71c13e89970092 0x2d2c292819109a2 0x2f8446c40498e32) (w 0x59c010852509a2 0x1c240c88aeb03be 0xcc30b8790824f 0x130c09d80ca838f)) (q (w 0x2c4421684270146 0x341a983c5060a 0xbe4180831b0656 0x9dc13c84d105fa) (w 0x1444562819504fa 0x71c09380490a26 0x14942688b4b0e32 0x2405087f30322))) (q (q (w 0x20242ea40098eb2 0x173420f8b108093 0x40c17988d08143 0x14943ac80090526) (w 0x1f4c3de400989a2 0xc3c1c683331746 0xa4c29687250a26 0x29f469840a3831a)) (q (w 0xb440c6815503aa 0x34c2081c5a11a56 0x6340818c570552 0x14b45f280a306ba) (w 0x62460b40a38526 0x28e05187588207 0x32093ca81076d 0x258c006415590e6)))) (q (q (q (w 0x11dc3e4418d9636 0x90c14b41958b72 0x75630a8a60838f 0x28c114c7230ea9) (w 0x9dc46089b284ef 0x1d9213bc0090ec2 0x159213bc2770dea 0x26ea13cc14710ca)) (q (w 0x186420e427d85b2 0x53e073814e8543 0x53a154ca890c31 0x53e235829b162a) (w 0xa6e39180330ec9 0x1d52156c7610eba 0x1d5c00482ad0146 0x22d2156c7590522))) (q (q (w 0x11ac54242f38d22 0xc3e3a9875b060b 0xc5e05280a70156 0x29405680b3061d) (w 0xcf61cb8998861f 0xf3c4cc83970d2d 0x29417688930eb6 0x103418f872686b3)) (q (w 0xd64372435d8a56 0xa443ab82ad05e6 0x86c00487610a42 0xbce05187590eaa) (w 0x23342bd81ed0305 0x13e431486570436 0x1c8c3b2830f062e 0x28c3aa80090ec2)))))) (q (q (q (q (q (w 0x1d641488757055a 0x20141ae41838b26 0x224c0f6c52b081a 0xd40d5435985da) (w 0x51c372865d1282 0xd8610d87610a42 0x60c2738a110de5 0x14840a3835906c2)) (q (w 0xc3c18b80a50436 0x243b087230eca 0x1d5c15680a30eaa 0x1d6417981370522) (w 0x22542d48b308307 0xdc447e80ef0bd2 0x60c2cc85a10b3e 0x243b087230eca))) (q (q (w 0x13ec05287570eaa 0xbcc46f81370e96 0x28c3ac8291055a 0xc9425084028307) (w 0x167c1b880ef112a 0x320437943618b42 0x14e41b08359032e 0x4dc3a588df0306)) (q (w 0xc5c18782f309f6 0x14840a382ad014a 0x1d8439187650436 0x1d5c05187550012) (w 0x21fa0c1c7590522 0xeec0a7419789f6 0x209a0a7c3e91866 0x7b42cf840d01ca)))) (q (q (q (w 0x1d940c18197029e 0x243aa87610e46 0x1d6414887570146 0x103459c414f855a) (w 0x65e0a78b048307 0x7b611682c70af5 0x243b082430535 0xa6c0cb875c8537)) (q (w 0xa8214dc0a30eaa 0xa863ab82310562 0x97409f80a50fed 0x1d3a156c2350482) (w 0x11dc3078555042a 0xfc43d9837708ea 0x172c0e580d10532 0xbbc4a2890504b2))) (q (q (w 0x1c5c3f083d1014a 0x1cd439b87bf1052 0xab415785db0e5e 0xec411a85210a76) (w 0x8d413e8761087e 0x8c43ad42158eca 0x1d743aa8a7b042a 0x65c14d87570542)) (q (w 0x1d640518009029e 0x9dc3af400984ee 0x167c41340098012 0x53e02c81b88147) (w 0x21820cbc85f1629 0x265c41682050082 0x106268800904ca 0x6e600087e10ec9))))) (q (q (q (q (w 0x892102c6170b55 0x6be0d7851703fe 0x85602d80550019 0x15ca13bc22b0dcd) (w 0x4f4261898b092a 0xeec20383de827b 0x12945ad860e84fb 0x87c26742998ace)) (q (w 0x84436581508537 0x546343821705c2 0x2da150c5510eb5 0xe32c86430006) (w 0xc38b85610b09 0x176c09a873702a2 0x1a1c2218541094e 0x249c1248247002e))) (q (q (w 0x4d400140b78456 0x2dc355834b0bfa 0x1a1c34c847b08ee 0x249c1248247002e) (w 0x24dc1d540b78456 0xc22381351706 0x91c00b86870d32 0xe11589270492)) (q (w 0x82c10b805f0d09 0xb9417582c9058a 0x5c09f86870d32 0x8ac4938249048e) (w 0x1640178066855b 0x42436980ed001a 0x11a403588a5053e 0xbc14c8352805f)))) (q (q (q (w 0x5443a882e30586 0xab4097813509f6 0x13e405b829b0e96 0x1d6c2e8852d033a) (w 0x2941218699048e 0x1d9c11589270492 0x7941a1402f8012 0x1d2c20b805f068a)) (q (w 0xe5c1ce8a1f0fe2 0x2427c8003005e 0xe3ad852d033a 0x176c2c684ab07d9) (w 0xc2c3b0853b0e7e 0x17c1a2834305fa 0xe5c1ce87f10e96 0x13ec5ee402f8eb6))) (q (q (w 0x27c21784570ea6 0x17fc0ad83bd1622 0x84c27983030c02 0x14ec3b084d10b46) (w 0x14b400482650a72 0x166150875b0ece 0xd0428b80850685 0x6341918057031e)) (q (w 0x1d6c21884470ea6 0x1ac43a940678a5a 0x176c218844700ce 0x1b8c39d802f00b2) (w 0x25bc3ab80030d9e 0x1d6c29685f10826 0x249c3b687b08007 0x1d2411580d501a6))))))) (q (q (q (q (q (q (w 0xb2c4b987570e52 0x12a40048619110e 0x11f4296819d0ba2 0xc12001c0030ece) (w 0x29c322402f8a12 0xe436f86c9002e 0x1d4c27d88c51526 0xeec11580e3005e)) (q (w 0x1d9c00482cb0eba 0xcc3ae8c371016 0x2322019c7570eb6 0x1d4c0cb80598946) (w 0x19e3ad83bb167e 0xbac3a5820b029d 0x176c39d8699115a 0xb428587610a76))) (q (q (w 0x128c02c83fb08ce 0x17c40338447026a 0x30dc1dd87cd0c32 0x1d94254875b0eba) (w 0xc14a852d0066 0xa5429680330eca 0x5b43f180e88007 0x16dc4f688bd0e5e)) (q (w 0x3e40a882468067 0x1a6449382e505c6 0x150464d40678456 0x29342ea89710d5a) (w 0x19c39d87490b2e 0x13e41d7859f0066 0xb2c30185b70456 0x1c7c1f58b5880cf)))) (q (q (q (w 0x1cec39784cb0d0e 0x10c44f6803311c6 0x16dc115806707c2 0x1d5c1658603014a) (w 0x2a1459e88a080cf 0x19c3ae83bb112e 0x1d9c1658603014a 0x2eac30b86150eca)) (q (w 0x1d5c001875f0822 0x67400482950eb6 0x5c31440038a5a 0x92468f891301aa) (w 0x23ec1378233048e 0x5e1158687124e 0xe3ad80030461 0x1a443a081eb0d95))) (q (q (w 0xec41158b650b2e 0x23a2033c2cb0b6e 0x19c26c84d70092 0x18542e040498b6e) (w 0x1d9c024800480cf 0xc0ce84f900ce 0x1d7c3ae87570012 0xcac09e85128093)) (q (w 0x20640f18027035a 0x245c0d88aeb09e6 0x10c468788a500f6 0x1d8426887190066) (w 0x17441e4852d04ca 0x2943b380090456 0xc3ab80b10ea6 0xb2c3014027882a))))) (q (q (q (q (w 0x1d5c0048767004e 0x18544bd8760804f 0x9e3af8049004e 0x9e01387f312dd) (w 0xf2401382b10ec9 0xe406c40278006 0x2d6447f824b0073 0x8ac1658687124e)) (q (w 0x19e21f8b7e8093 0x6f409b89ff0e95 0x11d4185833303ea 0x7240c489e90206) (w 0x14b44b7829504ce 0x19c3b383b1087e 0xf2415887650012 0x1ee3ae80270006))) (q (q (w 0x20a412384df07a1 0x176c39d8735124e 0x1efc1be40858a76 0x2de39d872f0d0e) (w 0x19b4633817900a5 0x293c2ed85430a82 0x1a9c30f80d5016e 0x21429187010e0a)) (q (w 0x8ac31880ab0166 0x2427c807b0eae 0x1d741d88005033a 0xf241588765087e) (w 0x1952029c0270006 0x129c39d839b0732 0x1d8429d85db032a 0x136c3ab896f0d1a)))) (q (q (q (w 0x10fc029875309f6 0xac43ae87650762 0xc1e48009004e 0x2d62029c825004f) (w 0x11d406885fb0d02 0x1ee16583fb07fe 0x1d2205bc4ad0bf5 0x40c47e40d38092)) (q (w 0x20144ad85eb07ee 0x36629686110b86 0x167c071c55500f5 0xaec0c4852f18ba) (w 0x3a618f88fd0566 0xd94087842906a5 0x2e6c5f380cd070a 0x167c2f6882707f6))) (q (q (w 0x1034074835d0b32 0xf242968009063e 0x3643b380530eae 0x10fc3b284410ea6) (w 0x135401384310006 0x3a64798352819b 0x48c09f812f0a1d 0xd4c06e80ed11ee)) (q (w 0x15ac3cd88f3001a 0x6240ff82070412 0x3e64a784d111fa 0x17b409f80d303e1) (w 0x1344165854911ee 0xfa42b9818901d2 0x34e11582cb01f2 0x1a3c3a480b7076d)))))) (q (q (q (q (q (w 0x5b447f87c10d0e 0xdd419286ab132e 0x1d8457a855501a6 0x3643b382cb019a) (w 0x10f421987650ea6 0xc296843f0882 0x240298757004e 0x132c46340b78862)) (q (w 0x1f0c5b288a5149a 0x23fc462867f025e 0x16dc115816d035a 0x1d5c1658603014a) (w 0x2d6431188fe819b 0x1ebc39d82110d0e 0x3341b187610e7e 0x180c05580b30796))) (q (q (w 0xc0ce84f916ee 0x9c20582050862 0xb2c2db87570a5a 0x1d9449687530012) (w 0x14b4013840b040a 0x8ac00180b70ebe 0x33600480530eae 0x334069c4810ecd)) (q (w 0x8143b2892d0ea6 0x14b405b875f0816 0x1d5c11580270006 0x2de218800900a6) (w 0x336013852d0dd9 0xb8c5a4857914e9 0x1d8434c87e3079a 0x1cec39787350d6a)))) (q (q (q (w 0xcc4f684cb09a2 0x3343b385b70596 0xc318822b0a5a 0x2dc00480530eae) (w 0x1a1c01c8b588067 0xb2c5d089ed0e76 0x9b401c826a819b 0x36634380398456)) (q (w 0x1d5c05b86310e76 0xc01383e900a6 0x2bac43d40e98012 0x36436183d105da) (w 0x176c2eb85390b1a 0x1d5c05b863101d2 0xc01383e900a6 0x2b7c3b040e98012))) (q (q (w 0x175c29c853b0b1a 0x3e6361873b0bb6 0x14e429d8ae90ec1 0x21419e85808207) (w 0xf4417687090ec2 0x16d42c6860f0aaa 0x1c5c39a88290946 0x4fc08185db0e6e)) (q (w 0x8ac07c8927048e 0x3343b380e90586 0xc01383e90c62 0x14b4019875f0012) (w 0x2160298757016e 0xa43a5805b00b1 0xbb426f895d081a 0x1612014c0270a5a))))) (q (q (q (q (w 0x12ec24282e10702 0xa45388a1f0f8e 0x347c489866d0da2 0x1cd441482c50592) (w 0x1ce440f87370e2e 0x91c09f81030bb6 0x3a411580f9124e 0xfa431880cd0ece)) (q (w 0x1d7c0048003004e 0x1d5c05b852d0066 0x21aa014c08500a6 0x13cc1b48553039a) (w 0xa43b084d10e12 0x3e44938247027e 0x2cc07482c9058a 0x14b40ce85d10c62))) (q (q (w 0x14c3ab80030456 0x2cda014c0b70012 0xce24c827f0546 0x15243ef836715d5) (w 0x84c5de803306a6 0x218c26880270a5a 0x171c11f8b108067 0x1d2449f83d080b3)) (q (w 0x144c2aa80490d86 0x29941e18059124a 0x23dc575813f05da 0xfa429680090a92) (w 0x2dc00180530eae 0x218c013894f09a2 0xa43b280330ece 0x26c23a812c810b)))) (q (q (q (w 0x1d2413f85fb013e 0x15ac2aa804906a6 0x72c28982070412 0x341e18059124a) (w 0x14b4132813f02ba 0x13443ab83e90006 0xb2c4318027129e 0x12600480330ece)) (q (w 0xf0c02c892506c5 0x1b54289405990c6 0x1d7a04dc9250396 0x2d243fd855515ea) (w 0xf443a9858d11fa 0x1a1c408885b0e92 0x222c0b688ff0cfe 0x8c04d81c90b8e))) (q (q (w 0x1c241768059001a 0xcc3b380850092 0x14b4268894f10c6 0x14c3ab8003004e) (w 0xa43b280b70012 0xce20582048047 0xc7c20680e30a2d 0x22fc25d40498012)) (q (w 0x1d9202cc75309f6 0x2160138029100e 0x62402c889501dd 0xd0c02483970746) (w 0x103402f859f1476 0x943a5831f06ba 0x8c04287670596 0x14c3ab80030792)))))))) (q (q (q (q (q (q (w 0xcc3af80b70012 0x14b401380290eca 0x2d0c3d787668007 0x86c00487610a56) (w 0x8e00187550822 0x8c38c8337052d 0x99420886f50eca 0x102011c0030012)) (q (w 0x24132804b1352 0x130a013c52509a2 0xcac08583530852 0x2bac18d83d905f2) (w 0x64c08889071536 0x241328027038a 0x1c6429284d10006 0xa60ea8766804f))) (q (q (w 0x4ec0818253004d 0x1d4c34887c30baa 0xb2c2db879d1716 0x105414b86150342) (w 0x99410d89b312f6 0x1d9400187550012 0x13543af80230eb6 0x1ebc01440238a4a)) (q (w 0xc3aa821b0012 0x1d943af80230ec2 0x272011c75f0dea 0x294685812f03c6) (w 0x26bc21f86310c8e 0x1d743aa89610fe2 0x1c6429284d109aa 0xa5c57b86190bfe)))) (q (q (q (w 0xc00482650486 0x8c57a84a90ba2 0xa62098336804f 0xb240b781ef03ed) (w 0x174c1cd8399109a 0x40c65085851906 0x58434387170e72 0x1afc4088881039a)) (q (w 0x1494079898f0d86 0xa43ad843f0aaa 0x1d5410d80090ba2 0x8c57a85690006) (w 0x10627d86468067 0x10401980670ecd 0x9c3ab80290eb6 0x1d542e8802309aa))) (q (q (w 0x9e3ae80030012 0x1d9c30c80670541 0x174401184a90012 0x98409f89808053) (w 0x145c2d084cb02da 0xce18d8b1d0ace 0xaba020c3bd116d 0x2c7401985990152)) (q (w 0x30c457804106a6 0x148410d875b0fe2 0xce39187570a76 0x13435f83970bdd) (w 0x41c0528d190372 0x306c4c782af00d2 0x3dc2e480f1093a 0x27ac15340498272))))) (q (q (q (q (w 0x1f9c006805b1492 0x24840d7404b8272 0x1efc0b489c708ea 0x2642cc860f010e) (w 0x15a403b872f00b6 0xabc2ed82d50116 0xea4483804b056a 0x1241a9806b08de)) (q (w 0x18f43a581390076 0x12a40148033087e 0x2413280230ba2 0x1c8c3ab853b0a42) (w 0x14ac00187550ec2 0xa427d8a0c8053 0x8c00187550ec2 0x277a013c75d004e))) (q (q (w 0x23c45940299386 0xce1158687033e 0x60c2cf8a310c31 0x9942068047063e) (w 0x8c25480030012 0x11a013c0270ba2 0x24132840d0146 0x8dc05083528077)) (q (w 0x237468a81cb1446 0x220c2b48297179e 0x2bd410985c30c22 0x1d843b284d10a4a) (w 0x8c001800904ca 0x4e41524049804e 0x15ac1c9839107ea 0xf6c1a982b108e2)))) (q (q (q (w 0xfe4096404b883e 0x2064158849b0846 0x15ac10483dd06a6 0x94416f81cb0e12) (w 0x1d2c0258b11046e 0xb2c2548431004a 0xa5c2688bcf1696 0x9c3b28af704ca)) (q (w 0x2400187670a4a 0x265a025c02315ea 0x94c52c8709065a 0x9c3b2804b0bd6) (w 0xa5c5a5802315ea 0xc004826515ee 0x17142e3817e8097 0x2f3c0118af50096))) (q (q (w 0x241328af7052e 0x149401387650006 0x94c604404b89a2 0x12c2a488f715d6) (w 0x241328af7052e 0x134401387650006 0x134447a404b8a4a 0x14e01387650a4a)) (q (w 0x241328b7d0561 0xbf401387650006 0xac41de896a80b3 0x15cc40c8b7d0326) (w 0x1494268826506a2 0x8c57a80090006 0x152c02585e10e12 0x9c3b2805915d6)))))) (q (q (q (q (w 0x222c27f8a9a8097 0xd4c2b5838d070e 0x2bd402980590096 0x9943b084d10a4a) (w 0x2402480030046 0x12e308895a8093 0x1624272839b198d 0x20dc5038c910b16)) (q (w 0x1f8c3dd87171122 0x1a4434a855f0aba 0x86c17489d90d1e 0x294c3ae40538596) (w 0x13ec029847508fa 0x1d5414b83e50a42 0x24001802304ca 0x14ac4b0804909aa))) (q (q (w 0x1d942a886110ece 0x9c3b24059804e 0x99414b85b0804f 0x24121852b0006) (w 0x21e20682b0810b 0x46c44a89070215 0x13ec15c8a9510e6 0xfec23a8053025e)) (q (w 0xc7c01d85210b3e 0x1d5c3aa82b1008e 0x21c40280850ece 0x1242958059004e) (w 0x2413280030046 0x1dc16e81288007 0x263c15788308013 0x8e05c80ed0012)))) (q (q (w 0x240838069131d 0x3141848bcc804f 0x15745bd403b9482 0x17aa023c4790d5e) (w 0x170c3088a230f96 0x11e50f80468093 0x16636b83570b11 0x249c378873b11d9)) (w 0xf62042c2470cee 0x105430a885d07aa 0x117 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,231),(2,92915712581717),(4,9408839372927153684625),(8,945894393560854487196821340198),(9,1459212463857246217),(11,15975335279227283349542),(14,7674638256168252850309),(17,77077212170040840950014097),(18,53332488470545),(19,5172564151134810630853120736002193),(20,8560329705974465691783),(22,118211795525765),(23,9335025397028340605062),(25,1072082370187096499327500173316),(27,125732122554547016065908743),(28,93694924242954495960981525),(29,8117540287062052610181),(32,986407079945412756),(34,69521425837986203972141206),(35,1010278760398922045975186358304),(36,1148557008167354556),(37,140204712902876),(38,936836693155217543),(41,314468205776475773916842106912),(44,7464808180096620414036533072756777),(48,15089778950056423038980),(51,4686035998007800537143),(54,56825896815999337094086789),(55,27448000561),(56,113260906021007),(60,932333093527847048),(61,534855084482612858585163948085),(62,1148531716178313370),(63,123709488226454),(66,37782916828106973113630756),(67,16980320468),(69,140202833346717),(73,5071152112789361040432389019574406),(84,140204511453359),(87,9334881264245931032604),(90,1918587496001439842308),(100,140202833805412),(101,116560313417877),(103,631425892784452860511542124566),(105,1013430876934217854),(107,572013783833567273),(108,130869393196104343083196437),(115,118209782145156),(122,77077138554231571340304516),(126,3800421137435417001991),(134,31133049908330788611571716),(138,4058770141607484588068),(139,68007870329103000978653317),(142,8707908163813103665289),(147,11806488217659478999072),(170,972895731106070660),(171,1153061707776245979),(175,828761848849604741),(177,139103322202327),(181,1396198906136027189),(185,7637731257222756966536),(192,11363649242107593523206),(198,990910679572783238),(200,127008962437301),(202,37782916796576830470152224),(205,1035927981732978822),(208,123709554671716),(209,128456928654698691613351977),(211,9445872501804106473676),(220,1531277205459083284),(224,1139536614907355324),(225,216057927548972),(227,101717040758837),(231,11807303344999421444116),(237,1711437685778587740),(238,140202229817479),(243,139653614125156),(246,4685927890723740713001),(249,123709353992340),(250,29319919527919614859722784),(253,12819341489),(254,9445881522747927412910),(257,455616644918064994844874154076),(258,139103792013528),(262,1441221702901375008),(266,9799082121),(270,9664077865),(273,1130507972356915350),(274,103915728519336),(276,92367366168629),(281,1396163716931960851),(288,103366375415972),(294,4612100396325907234836),(300,57732997103667068974366868),(308,139103053717710),(313,33249297399070480161701920),(315,3726679182293311234077),(316,1032508491654038717615017730089),(318,120960709206212),(320,1153060607929024669),(334,70126147164364877029589126),(340,77682782078177600469393586),(341,8302021207809422663822),(343,103915996954781),(344,16980295892),(350,860291444757594268),(351,77077507502626042832748701),(359,945882303675396962261567692846),(360,12819292332),(361,140200551833772),(362,17114325164),(371,4612140932571448344608),(385,71335183677961896652873934),(403,68725181423645),(407,11400659863432038375468),(410,9298113844446847803421),(421,224306412503116),(429,7748766889280406320438367570681950),(431,10134659209),(437,633902377437149884406499500192),(445,13208337187768711651407),(447,123324527485173324740878398),(449,122060220833990),(452,1333122117302272036),(453,1035950524204638342),(458,1071978770998018193),(466,123709689569425),(473,15385147559110341468186),(474,6896328780477671077391603794493444),(476,123625283051928447866822660),(483,125909182669013),(489,12544348973407935283220),(498,9482765989951055503517),(505,4095641104608263618604),(524,1031448024491663508),(525,175924612145169),(528,1026920778988101686),(530,1540282755446382662),(550,4685896367175616430100),(552,123709488251087),(553,4685936921013343674409),(556,51509349549918677013035279974718914564),(560,139103322218702),(561,8302034751047588905117),(562,139103322169501),(566,1139536613564719249),(572,1783495277937418316),(579,1013430327178879126),(581,1148541614534615221),(582,8560262142083242016902),(595,4612172460519632535584),(622,7342632904285098229892),(625,13134550210374361784388),(628,9408979014756534509774),(629,633901773896604304574244364498),(630,1148557005549920437),(631,139103322153144),(637,10469777441),(641,13208337187768711372841),(642,886458763716739102561779728391),(643,7261652348774667935541383610040423),(646,563017030140674077),(660,112710479126663),(666,37782363340203724858834988),(674,16980418785),(675,37480722248663321169739820),(689,945824577910272770929064509484),(694,9408839390520346288263),(695,1144045712361316558),(696,9445872513899338244253),(698,4686035998007800537108),(699,1387137825644060713),(703,38387453529391985894866976),(712,1032473428561937776667439472646),(714,1878069770264682532),(723,309513120224685469469543284740),(726,1139531116745236676),(727,140751985369269),(748,125908578402473),(750,196266382622740),(751,9445746397716005167311),(753,810733704968315012),(755,1153060607123234868),(762,1139536614907355284),(764,1022594089789506725320602665047),(770,8449455563656137965702),(781,13208337187768913027151),(782,127008694296791),(783,216055242866692),(784,31133160660864922755940356),(786,855785096552194183),(787,3320792278522472734724),(789,14631444625),(791,1878069770264682516),(792,563000536660877332),(793,139103322153108),(794,1445714860993806384),(795,12416524340),(796,13134545706772720951337),(797,3252489),(798,486445940870971409),(799,117112150016204),(800,115465624213968196417077318),(804,886442145340542829720847048774),(805,3318043),(806,3547421),(807,9408969982263881269300),(808,1153061707776221399),(809,1720444883556851799),(815,3449129),(816,3481897),(818,3547433),(819,520010942184143745065625553689106371428428),(820,217707194990636),(821,222105241501740),(822,224854020571180),(823,1787976884513071108),(825,27917795360),(826,3579078225700204052500),(828,33249260523574189116170278),(829,70126184012817578937352326),(830,139100301344855),(832,3137847),(835,3547447),(837,1720444883556917342),(844,3547457),(845,3252549),(846,3689691126247949647876),(847,59487334344221021694586083048166318178),(848,3318085),(852,1139511872942481555),(853,222657145061452),(855,217709342736460),(857,8560302679978654859400),(858,1896082519909613618),(860,1044953874766004359),(861,31435797858557162812678176),(862,1531274456545517588),(864,6287802019076571733857219320627204),(866,15100977321),(868,279252317310812180),(870,9445746394417000456352),(873,779215654804922503),(878,33249445004549917436936224),(880,117108525670534),(884,93089243672388033121927172),(886,140203303641303),(887,3449189),(892,3449191),(893,3481959),(897,93089243672388034531328006),(899,37480722248671019093557292),(901,846777897163399315),(902,1445724206037114900),(903,7748415323678461416582051009650798),(906,33249445004553216239992870),(907,3481969),(909,4058770141607283441705),(912,4612068853535994019869),(913,68726255165481),(917,140204712886460),(918,140202833862860),(920,1126024165952250003),(921,9445872513899271258316),(926,1724939137671037008),(930,123323420545420914420564000),(936,140202431127709),(955,1148557008301646014),(957,1139528367697477686),(974,4686035991408582983709),(980,12618036870511105556559),(981,4612235510914550038560),(982,855785096552554646),(985,1540282755446382614),(987,114852565040353889917190173),(988,572025879065509929),(989,3416421),(991,3383639),(992,3383607),(993,3416445),(994,140202699579596),(999,1148557009174143191),(1000,9408807865323961450646),(1002,38387896242240905932324934),(1003,1787975784867209222),(1004,123709487726724),(1006,9445872497405791477908),(1007,140204713017564),(1009,3383679),(1010,3137917),(1012,103366375415941),(1013,118211795656837),(1014,37783433363966486458892368),(1015,886463599641382996314285588558),(1016,1777748),(1017,1777760),(1018,13577299091390355341329),(1020,123709354033357),(1023,14020088505352013258773),(1024,38387896242242555669512224),(1025,1711436586065551445),(1026,140204712984792),(1030,1148519072331514006),(1031,1148519072331612310),(1032,3416405),(1033,279253417023766550),(1034,1908836),(1035,828760198038405174),(1037,17181769941),(1038,38387896273771601955577894),(1039,3514721),(1040,436900847075852320),(1041,1076479072627450006),(1044,3449173),(1045,123709488251030),(1047,31133566403653505653219348),(1049,15101255815),(1050,14497013929),(1052,8560320687229130383496),(1053,120960574963908),(1054,572025879065829414),(1055,140202833780920),(1056,2629943),(1057,127557845835957),(1058,1860020734655873062),(1059,11474370266987869544486),(1060,1616852746614145104),(1061,9298203974172413665476),(1062,3320765255823988736044),(1064,959370087072440467),(1065,117110136283270),(1066,118210855846020),(1067,954848891298914397),(1068,77380587534781988810170516),(1070,140202833838240),(1071,121510330744989),(1074,3416373),(1075,175928370511889),(1076,563009333223563296),(1078,572025879065829446),(1079,32644797613767974040444964),(1080,29319661241973535297241117),(1081,118761685926023),(1082,972894631258988691),(1083,208915598712883),(1084,563006585048571940),(1086,210560637861920),(1087,454892702174281748),(1088,3514709),(1089,140204712984760),(1090,138544975421525),(1092,8117540287063797153926),(1094,1013428125940752519),(1095,3383655),(1097,118211795779732),(1100,1148557008301629628),(1101,4686036001307274641446),(1102,563017030878871584),(1103,15237506058024618049606),(1105,123709890928846),(1107,972894630655205523),(1108,1153061709319880926),(1109,8322211925),(1110,21475074065),(1111,972894631258988692),(1112,8449613206687674122437),(1114,21475172384),(1116,3689754181594427990020),(1117,125908376912020),(1120,12415582260),(1121,1396185707164614694),(1125,208915598884909),(1126,454892702778335270),(1127,19931725856),(1129,628941247698974383220416757902),(1130,98966516703367),(1131,314473646274736963220564008998),(1133,1153061709319626942),(1134,139100905971886),(1138,13577375654783446548521),(1140,169328482099236),(1141,4612176960270029594628),(1143,828762948898160788),(1144,1603350193733673028),(1145,139102919516317),(1148,115154243070420634778779670),(1151,1396185707164639270),(1152,68623971420794190215367206903971692620),(1153,495453140125728785),(1154,828762948898046100),(1155,99516339626118),(1156,81923415285894),(1157,3800484172986658979881),(1158,1724931989905834064),(1159,1603372184301789285),(1160,3514711),(1161,222105577119788),(1162,1711436586065633372),(1164,9334881264245931221125),(1165,3121493),(1166,14021056788618216644628),(1167,1396198901773951014),(1169,846777897297813668),(1171,3547445),(1172,8449437548707872874653),(1173,100617461989524),(1175,31131979875570177766735876),(1176,68312389455026564260602003),(1177,1135033014474604692),(1178,15385147566807795408964),(1179,68725651120160),(1180,208915598639187),(1181,1878069770600489028),(1182,15237582619218283118654),(1184,1333121018595975206),(1185,76473118411319672397537488),(1186,828761849185280148),(1187,138551150108828),(1188,104465887043734),(1189,1153061707440652433),(1190,67103352950439494349406353),(1193,968375087236694163),(1194,999917329071644804),(1195,7674638256168252833927),(1197,1153061709319749852),(1199,122060556394709),(1200,15571001528),(1202,62870636653085369849487502),(1203,1927609366165757972),(1204,76169374120719644240347284),(1206,999887088206897294),(1210,828762948898177174),(1211,31132127499066211769253910),(1212,1153061709118554337),(1213,17181745377),(1214,140753059111093),(1215,563017030140936221),(1216,267426484283635801780595769380),(1218,972895731307806868),(1219,9408668240540568223894),(1220,824258248953725061),(1222,1720444884832018526),(1223,1148517422460141725),(1224,38387453524886736060530736),(1225,1616862093402497118),(1226,8560262142083845914759),(1229,1013430327178879174),(1231,72241804080033096134967464),(1232,15369699512),(1233,15369773240),(1234,17114636513),(1235,42540407589477549259031706479166587036),(1237,108211478896886720403791879),(1238,33249445004553216240173104),(1240,563003285104361501),(1242,69521019982603231002017926),(1243,12544348973408069525572),(1244,1441221706256932893),(1246,846777897163235461),(1248,1035944471051493460),(1250,1022420481855627428),(1251,1022418282630906004),(1252,8523224525002509566087),(1253,1711436586065502237),(1255,8449437547608159715461),(1258,828762948898250902),(1259,1445725306757038142),(1261,4685936917165052919840),(1262,13208364209916567396390),(1266,176480005865573),(1270,208915733127260),(1272,6494006103054195196039),(1274,124258908258427),(1276,116558702747783),(1277,104465887043719),(1280,238057085599776),(1284,846777897163571333),(1290,1878047778421514260),(1291,1153061709319749822),(1293,7674638256168252833801),(1295,224306882363473),(1298,76170886956408317247062180),(1299,118209647976595),(1300,1396163717401862163),(1303,1026918033095172228),(1305,108202698242201285109932073),(1306,108202698242202934377373737),(1307,7969930302377627287687),(1310,1148536666665402575),(1311,1139529467276443853),(1313,14967038156),(1314,1612358492500041798),(1318,208915733127269),(1319,208915598639163),(1325,126035128849273411609469005),(1329,130857387729111),(1332,972895727079120967),(1333,210015244632123),(1334,1044953874094424145),(1335,972895731106373767),(1337,1139540462862303419),(1338,4612154448320549060676),(1339,37783433336941040001228877),(1340,7261652348774667755357265938145318),(1344,1824027674583752780),(1345,1004420928631717972),(1346,120960709206164),(1348,1148536114828992690),(1350,12987070831177568526368),(1352,119861197504711),(1354,118761685926095),(1355,8560262141533486194824),(1356,1837521980522930254),(1358,1044953874766020741),(1360,226503556464672),(1363,9445881521098660233422),(1364,9445881522747927675086),(1365,118211661054084),(1367,7859141737249454276765),(1369,272378244514577813822673068064),(1372,1396172513025081391),(1375,1148538315999994054),(1376,4612176960270029504558),(1382,38388006945228844958466096),(1383,139103322177720),(1389,1914090321751965744),(1392,1720444883556876350),(1393,33249297399069380650074144),(1398,6457112614906776092808),(1399,7969961830873688367239),(1401,69520245219352135872135336),(1405,8265136760400524206236),(1407,125908847091925),(1408,15571017912),(1409,15369691320),(1411,1031448024491663570),(1413,8449437547608159789189),(1414,828762948696850567),(1415,1603340847884836900),(1417,169328482099220),(1418,990910679573217413),(1421,990910679572783237),(1423,1031443076219551892),(1427,1153061708313141438),(1432,972895731106570390),(1441,140203303641304),(1442,17181745368),(1443,14130701413602044952646),(1444,1720444884832075831),(1447,122060220833927),(1448,14430150791),(1449,130307430326444),(1451,1396185707164614678),(1455,1616862088905768998),(1456,139102651064525),(1457,118761685901447),(1463,1031443076219043987),(1466,138554371571901),(1468,1657385142991847465),(1469,38387453493361538668937248),(1473,175928370511901),(1474,17114603689),(1478,140204712853688),(1483,3023169),(1487,6287802009404685512048074960191492),(1496,1842018980395655174),(1497,15101280465),(1500,1044961022799421573),(1501,421966752096624259329823143097241952206852),(1504,15237582619218283315238),(1507,16980385976),(1508,17114603704),(1512,125908511531156),(1514,140202833797304),(1515,1720497661725851751),(1516,140203303641272),(1517,14093884498193632993367),(1530,563003285439946772),(1541,257522057164172478927826354196),(1543,1148557008368713906),(1546,9371648620262064889941),(1550,140204713033950),(1552,1040455223477985427),(1556,3763487110841554223108),(1557,38386900045993434027507756),(1558,572025879065509936),(1560,125908578394281),(1565,4685936921015491215398),(1566,762601289300864691053749485574),(1567,17531416839961858464342022),(1569,139103322169528),(1571,14093884489946423287870),(1576,11363649242107862130708),(1583,8707908163811694452869),(1584,103915929854108),(1587,1783478785128718412),(1590,8117540287063663362181),(1592,1720444885033345086),(1593,4686036001307274756144),(1596,15101001897),(1599,97318457409577),(1601,1711436585126027349),(1605,572025879065452597),(1607,197370861035621),(1610,14093884496543895789647),(1611,1531292598890307652),(1612,107598235323386772274356229),(1615,1657384043480219689),(1616,208915598770235),(1618,855784546662424726),(1619,1720444885033345118),(1621,1787968085936906244),(1623,222109872152620),(1625,115465624213968196416880702),(1627,13208422760010325221414),(1640,1387164214124453908),(1642,77078245408419437031456918),(1644,1387137825308483604),(1645,1720444882952634415),(1646,7305658333200229924999),(1647,1842004136720449577),(1649,1783494178157273166),(1653,15237573608719084118071),(1660,119687382821052574121762885),(1664,59243416400319521383055493),(1669,98966516178965),(1672,1031427681043259561),(1676,99515802632220),(1677,1932095923027591238),(1680,13577272069241694453807),(1688,100615448477828),(1700,623991905946860888497117528197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181c1a68387134d 0x2932047c157154e 0x26e65380998fca 0x1d6204ecc8b0ec5) (w 0x1d5a04fc7f3106a 0x1ffc12440a18d8a 0x28e43287c3126a 0xc3b18c8b0141)) (q (w 0x8143b284a9013e 0x29d204fc537082a 0x1d9a050c4cd0a36 0x28a04fcb85013e) (w 0x28e29d87c310ee 0x2de1e180dd07f9 0x2e611582cb0d91 0x33617e83c70d65))) (q (q (w 0x1fb4397839b1201 0x155c29d851b122a 0x199a06ec5b7099a 0x37422184ab1092) (w 0x146c2668ca7192a 0x3762ab853b0b6e 0x85c29f814b0229 0x3a642388fe81c7)) (q (w 0xd4c54884a11299 0x3be0ba838881db 0xf82079c1d918bd 0x24e2e284550126) (w 0x3e63a486ff1965 0x55a081c34f034d 0x329a084c0030912 0x1f940ed410b921a)))) (q (q (q (w 0x53460540dd81ba 0x1154081410f85e2 0xe6423d84b28207 0x46e50487568223) (w 0xd4a091c59b07c5 0x4b61d383a1078e 0x1d5a061c0c30ead 0x25243ab413d8406)) (q (w 0xe6c2a084a6829f 0x58611c875682a3 0x5e62dc84350f55 0x20609481fb0101) (w 0x1b22094c7e90ead 0x5fe28681350b1e 0x60e361873b1239 0x112c0c1864d01f5))) (q (q (w 0x60e15a875681f7 0x1d5a0a9c1530ead 0x97c3ab418984b6 0x57e0af8756831f) (w 0x1d5a0c9c7ad0ead 0xa443ab419784ba 0x69e1308756833f 0x31a0d6c2630ead)) (q (w 0x2fc3ab40c78486 0x2f605e8756817f 0x1d5a0d7c2550ead 0x95c3ab40c5818a) (w 0x5660ac87568363 0x1d5a0e2c28f0ead 0x8dc3ab41c9846a 0x56e0ad875683ab))))) (q (q (q (q (w 0x59a0b2c1650ead 0xae43ab41678486 0x79615b875683c7 0x1d5a0f5c9230ead) (w 0x24143ab41ef8482 0x7de48c875683e3 0x1d5a0ffc2af0ead 0x25f43ab42039256)) (q (w 0x8264de8756840f 0x1d5a105c9450ead 0x23743ab421192d2 0x8c64ea87568427) (w 0x1d5a11ac9cf0ead 0x271c3ab4237938a 0x8fe51387568473 0x1d5a120caaf0ead))) (q (q (w 0x22343ab424b93f6 0x94e494875684a3 0x1d5a12acb0b0ead 0x23bc3ab42578fd6) (w 0x976429875684b7 0x3182065c2430195 0x32943ab425f8486 0x98e1218d0a84c3)) (q (w 0x1d5a133cd190ead 0x9643ab426d931e 0x9be385875684b3 0x1d5a13fcd110ead) (w 0x2ee43ab428f8d52 0x2be05787568523 0x19f214ac2430579 0x13b43ab42978486)))) (q (q (q (w 0xa6e2d787568533 0x1d5a14fc2430bc5 0x229c3ab42a187ca 0xa9642887568547) (w 0x1d5a153c48b0ead 0x241c3ab429d853a 0x90e12188d4855b 0x1d5a157c6050ead)) (q (w 0x25d43ab41918322 0xad64c487568567 0x1d5a15bc8430ead 0x9c3ab40238046) (w 0xee01d8756804f 0x1fba15cc0030f15 0x49a15dc4cd0aae 0x4bc43442bd8d32))) (q (q (w 0x177c29d84c70862 0xd4c3b284930742 0x1d5408481f30c66 0x18544bd8761013e) (w 0x89450d874a83e7 0x22b40d483a706de 0x19943a98473128e 0x4bc39d808b0d32)) (q (w 0x146c08488690bb6 0x14ec2e880030ec6 0x86c30a897b0ec2 0x426218809f0eaa) (w 0x4240d3859d12f1 0x1554437813f0e46 0x1d5410d81750e2a 0x146c29d84cd013e)))))) (q (q (q (q (q (w 0x25ec3b080030ec6 0xb1429a41098c2a 0x25e42da8869113a 0x156c084885d025e) (w 0x1c540a185550ab2 0xa9c3ac817510de 0x1d5429d87230436 0x1d8c28d84cd013e)) (q (w 0x1d840f9875b0006 0x1d62084c61512f6 0x1fc068827b019e 0xac43bb848f09d2) (w 0x7cc0848765159e 0x25ec3b187550ec2 0x1fcc0018615013e 0x86c4bb40cf8952))) (q (q (w 0xae400087928213 0x89638688b483e7 0x320c29a8a5b1099 0x1f62153c53b0f86) (w 0x18740ab42dd847e 0xb7e24784c71766 0x97414e859f163d 0xa8c19d83450086)) (q (w 0xa7611c84f48087 0x26013800903fd 0x542013c14b10f1 0x101451e414b8886) (w 0x16344bf41518776 0xefc12189088547 0x33658380cd0832 0xd4a170c3bb0ff1)))) (q (q (q (w 0x1024048807f090e 0x1024444407f85c2 0xf8403f88330776 0xd4a03fc3bb0812) (w 0x116c22783bb08a2 0x123c1b5407f80fe 0xb8605282248123 0x31c2171c2cb08a5)) (q (w 0x2d7c65b40998132 0x1bec65b42f18b1e 0x23fc2ab868311ae 0x5d440e42f38596) (w 0xc1617680a085f3 0x32da06ec43f01b9 0x24bc2dc830987e6 0x83e1078d20861f))) (q (q (w 0x28da18bc4470c5d 0x2ec5b7431b8746 0xc6e02a831a8647 0x32192c7070b11) (w 0x2f65e88257017a 0x232a12bc19f0531 0x16dc493832f0e76 0x13040ab8bb28533)) (q (w 0x2ecc260432b8006 0x91c0e98582865b 0xf461f41d3842e 0x85e1668cda807b) (w 0x1652033c0671155 0x10fc2ed893b09c2 0x128c02542478f86 0x1854082832a865f))))) (q (q (q (q (w 0x12a045c0cf0116 0x18443288aa915f6 0x98c3ad41058006 0x7f412f85ea8657) (w 0x264c52241fd8b86 0x223c3f1801084bf 0x1fc44d040118aae 0x9fe13f87548667)) (q (w 0x1fd219bc5b91005 0x1dca10ec74b043a 0x1e5219ac857066a 0x12ea19ec78f0002) (w 0x1c72099c39d0266 0x86c5bc8273057a 0xc5618a825e857b 0x53a1a8c73d0bed))) (q (q (w 0x1d521abc24b1a62 0x56c3aa41bf837e 0xd664db88aa82b7 0x8a21aec5d90ea9) (w 0x111c2ed4229813e 0x6ee0dd875486c3 0xeec5b080931521 0xb1c66f40938642)) (q (w 0x83610682e505d6 0x9b4031802115d9 0x36c101820b001a 0x92c0a7828504ce) (w 0x13ec16d81c9033e 0x4bc09a81370e96 0x1464002899e8643 0x67c30a8bd9164e)))) (q (q (q (w 0x20fa002c2db0392 0x251c5794363833e 0x1d6a1b2c1c90236 0x3943ae800506c6) (w 0xa32002c3210ebe 0xb6c0028261008a 0x1d7c09781c9092e 0x1d7a002c0030642)) (q (w 0x45c083404589f6 0x1d7a083c0630412 0x28bc0f74117826e 0x94c03486d313e2) (w 0xb4405f826703fe 0x53c0f882890462 0x1d2c07b812f0392 0x2bb41424137822e))) (q (q (w 0x18c16881ff0042 0x341058197031e 0x36c07b81c904ce 0x45c3a5813701c2) (w 0xeb400e4137825e 0x3840fc800d00ee 0x72416b828501b6 0x3405f8106803b)) (q (w 0x7406d80e103fe 0x226a00ec137025e 0x1d54142821902da 0x8d415a82d10ec2) (w 0x2bc006820b0eca 0x1d8c07080db04ce 0x7243b3874b0006 0x7600e80f7000a))))))) (q (q (q (q (q (q (w 0x1d744c0853b1155 0x1d8412884cd0a3a 0x1d54129813f0432 0x1d6c0c582d103de) (w 0x30c133816d03fe 0x7c43b182890462 0x7243a58003029e 0x2be00e813701ee)) (q (w 0x7fc0af826f0019 0x41e0c982d705a2 0x1b4c4b28a2f0311 0xb5c16881ff04a6) (w 0x1cc15583a50326 0x740578107000e 0x1e09781c9026e 0x1d943b387b90ec5))) (q (q (w 0x27e40c584ef0eaa 0x1416181f10512 0x3840e489c9008a 0x760708193000e) (w 0x30c40b6883d0ec1 0x102c1598765136a 0x1d8c0728c431056 0x27c0cc40af8006)) (q (w 0xc0e482890462 0x13bc1088364813f 0x41e00181c904ba 0x47c032801f0101) (w 0xb4412c81210232 0x41c1588365128e 0x36c006811b18f2 0x4c43a580af013e)))) (q (q (q (w 0x4bc0e487670ea6 0xc00e8045000a 0x325a002c19f000e 0x104c043400785da) (w 0x7e205899a803b 0x186a032c1170e95 0x103c36640818a36 0x27e20482de810f)) (q (w 0x179a057ca8d1155 0x147c28141078542 0x47e203802e822f 0x24c2090c51f041d) (w 0x2cc0874131812e 0x4de24e82be821f 0x220afc4350329 0x51422c40098272))) (q (q (w 0x16629e80588327 0xaea066c40f0199 0x54c3aa41958a36 0x826299875482a7) (w 0x1d52107c5370ea9 0x8843aa42118526 0x17e02f87548433 0x1d5202bc0570ea9)) (q (w 0x7143aa415982b2 0x6160c28754838b 0x1d520c3c1870ea9 0x1743aa415d82ba) (w 0x6ce0d9875480bb 0x1d520c5c18b0ea9 0x6dc3aa42218c6e 0x6d60da8754836f))))) (q (q (q (q (w 0x6620dec1bd0ea9 0x6740b44199833a 0x59e0ce816682d3 0x59a0cec19d038d) (w 0x59e27884f503be 0x320e3c05f0689 0x60c03642358316 0x2fc08982d50232)) (q (w 0x1d1c37e864080db 0x8ac01c8248817f 0x176a08cc9270d0e 0x14ec17a4183887e) (w 0x1cec35085db0a82 0x24dc36489271226 0x3522128c22b1626 0x662129c15d0602))) (q (q (w 0xa4246425980e6 0x149c268856f070e 0x2c6a014c31f14c6 0x115c07a426190be) (w 0x3d60a88261157e 0x64a060c0c112a9 0x8cc55c80ef058a 0x1f04330819384d6)) (q (w 0x5d411586710cee 0x251c0cc828484d7 0x83c11085b0851b 0xa8618389848527) (w 0x1c3c23a816d14f1 0x155c44787e306b6 0x2b84534893c8557 0x2bbc00642b58fc6)))) (q (q (q (w 0xb410142bb89ba 0xb0c550402d818a 0x14072814f0556 0x53e15b8519033e) (w 0x5d40d1868304e1 0xb2c4d085310442 0x84410785b08347 0xaae43e85f684e3)) (q (w 0x27d215fc2b50d1d 0xc7413a825f0c7e 0x1cc66e88d30616 0x197213ac1390a52) (w 0x167c0b3427984f2 0xa1c100819882cf 0x37e11e80df12a6 0x66e0df819b0375))) (q (q (w 0x8ec14581850395 0x8d2100c98705a6 0x8d6407880d047a 0xa6200cc0190169) (w 0x56c12d40b58aae 0x34169824a8477 0x258211ec15902a6 0x7ec0db425b841e)) (q (w 0x104c1384287850a 0x147c0ba82f28517 0xbf40b3883a8533 0x11844ad41678a62) (w 0x96603b825885a3 0x131c262844f1765 0x21e043872d081e 0x7660ec81df037d)))))) (q (q (q (q (q (w 0x33520efc15303d5 0x7940ef42d78946 0x1bc1a541df838a 0xb7e188850080df) (w 0x224035807506a5 0x87c3fa407592ae 0x94e10482528113 0x182c553817305a9)) (q (w 0xbbc27141738272 0x1abc2a085da85df 0xf4a183cce3066e 0x10fc40887c31272) (w 0xa0c0fd81b48623 0x1a742ac82de836b 0x175c2a088eb0b16 0x10fc49d83370bb6))) (q (q (w 0x17400642838f86 0x22ac3ae42df80ae 0x123c30982d0863f 0x88c12c807085a3) (w 0x39416b87d10256 0x244274407185b6 0x1f5c37440918c26 0x88e15682ae8257)) (q (w 0x9663e7882305a1 0xabe24e80f10011 0x1d2a168c22b0aed 0x5740df42d79296) (w 0x2a420aec05d0412 0x98407a885510ea 0x1e3a07ac151080a 0x83454c4261982a)))) (q (q (q (w 0x1b22190c47f095a 0x844580422d845a 0x2e5c044434b841e 0x2b6c34a436390ce) (w 0x11fc255812700de 0xd96402876680df 0x11321b3c20f081a 0x10f4219822d00de)) (q (w 0xda600d88b880df 0x1bc3eb8bb1008d 0x1d8c179855702fa 0xb2c001843d0866) (w 0x249c06c8248808f 0x12b43b18ae10e92 0x1d6411582cb008e 0xd2c1b383e90006))) (q (q (w 0xb944208038808f 0x33441b4406f8596 0x19cc4328a15049e 0x8b421e8433109a) (w 0x2e206cc2cb00de 0x1f0455c406f80de 0x11fc09380d90d1e 0xb2c115843d0afe)) (q (w 0x17c3a540d98aae 0x1d8c1f480d8824f 0x20143b387590006 0x11c28c834b081a) (w 0x2b8408c8748808f 0xd2c3ac82cb0ec6 0x11c256832f0ece 0x11e21883e90006))))) (q (q (q (q (w 0x3663c78a830095 0x4665488a9706a5 0xba116c32f0ecd 0x11c3ad840716a2) (w 0x7f42a78294805f 0x12c39586110f8a 0x1d4a023c0030fbe 0x7f6017875b0882)) (q (w 0x4c61a984d30261 0x31c5988b6115fe 0x2a1458a83bb053e 0x7f414ac3bb080e) (w 0xbe218802f0006 0x206c17b87c50c31 0x257c13e81fd841e 0x1d6a1b3c4a90862))) (q (q (w 0x1d940178367087e 0x2ec0aa402f805e 0x2ee1dd840d0ed2 0x5560a385dd0c71) (w 0x5543b084a11161 0x2a1417680a50ec6 0x1d6c001895f04fa 0x5560178431087e)) (q (w 0x219438b8cd90649 0xc9610d86910d2a 0xd9e28f821b0d75 0xc9438b855916f1) (w 0x1f12192c51f0d2a 0x170c02586110ae2 0xda600187628097 0x3b6479846d01d9)))) (q (q (q (w 0x10c40528a850eb5 0x1e84485878286d7 0x2a143708aff14de 0x1e3410d83bb080e) (w 0x184402584ea86df 0xdc620383bb0b86 0x1e8c3c2822b105d 0xbb41b88aff14de)) (q (w 0x9f42038a850dc2 0x2ea06cc0d90776 0x101c1dd829914de 0x101c5428b150dc2) (w 0xdbc06c80f70776 0x1e8205dc75b0862 0x9f409a887f05fa 0x2ec218878d0ee6))) (q (q (w 0x21fc17e87a281b3 0x1dd4130813504fa 0xc14a42618862 0x336442642958862) (w 0xe64255821714d6 0x1a4419287e310ca 0x4d4175887f0d1e 0x1dac10d8445086e)) (q (w 0x11c13082951382 0x10c41b580bb01b2 0xda40018155005e 0x1abc2ac8586808f) (w 0x5dc1b387d70962 0x1eec33287131282 0x10f421986390de6 0x2ee28f821b079e)))))))) (q (q (q (q (q (q (q (w 0x1d9a06cc32f0f45 0x10c405d80d90096 0xe7415e404b8eca 0x103407680650e96) (w 0x1d84254875901ca 0x147c05d82990aae 0x98c0258765087a 0x10c411687648097)) (q (w 0x1f8c1678c508177 0x2de438e8711124e 0x86c5408a1f1322 0x19ac33681c30d12) (w 0x7b4071867902e2 0x36610d85570a3e 0x1f8c190868b0d3d 0x1c4419282c3111e))) (q (q (w 0x1d2c10e839d06c6 0x1d64072840d01da 0x3642ab851f0ec2 0xa643b28433087a) (w 0x3b2025c04b0176 0x12c3a940bb881a 0x55401780470882 0x10345a2402f86d2)) (q (w 0x1f040b582b4808f 0xbc3af404b8596 0x37a0aac46501db 0x1c2005c0030016) (w 0x121c5d940718946 0x124420584c301ca 0x37c645875881bf 0x37e00187630276)))) (q (q (q (w 0x3b406f840b01a5 0x34e21881550eca 0x2cc457f82f70261 0x2a1458a829f018e) (w 0xc1dd827d080e 0xcb2076c75b01bf 0x58c30b840b0922 0x4c63af84310eca)) (q (w 0x3b4098844b0ea5 0xbe069802f0862 0x1d6a069c55706a1 0xf405f40ed910a) (w 0x83c2d9403d9782 0x14fc0f4803c8263 0x2dec36c881f0b7e 0x12e440086dd04e6))) (q (q (w 0x26b201ec51b0aae 0x13dc27a85390996 0x2a741a2830b0042 0xc2c44f40218602) (w 0x161c00f84cb0e22 0x841cb8bb31096 0x7e20585310602 0x219440886bd18a1)) (q (w 0x13dc079855282ab 0x94a079c20902ba 0x11e41bf415d80ba 0x1f5c5d8874901f2) (w 0xbcc01c817d0d0e 0xa8400640398596 0x128c05b8b4f0182 0x1922060c4a9008a))))) (q (q (q (q (w 0x128c2eb83830616 0x1bdc49382c30e76 0x1d8c3178b130d92 0x1c207cc22b0006) (w 0x44c12c4071825e 0xd72048c0910eee 0xafc17441638422 0x2a441c2838282d7)) (q (w 0x2bfc2d682691286 0x10341dd8a3f05fa 0x1ec521809283d3 0x155c20683bb147e) (w 0x2e2049c75b00f7 0x46205cc32b09f6 0x1ba08cc05f08da 0x2e4479811900ca))) (q (q (w 0x1ec20683e90126 0xe40c0406f841e 0x5ec33886eb05de 0x1334074804b02fa) (w 0x1bc3ad87610a36 0x10341f4855700f6 0x47c13480de8073 0xeec2068873152a)) (q (w 0xda401c87668097 0x322c3b240398ebe 0xe400187630ece 0x1be1a587588073) (w 0x2743b340398072 0x8444d1876080f7 0x2763ac80938452 0xe4102876500f6)))) (q (q (q (w 0xe6107840d0006 0x217c1c181fd07bd 0x83c40286ed01ea 0x1ee1dd8151081a) (w 0x1cec175857d0bb5 0x2c4c31789270d22 0xc143b040b981f2 0x2e40528bd11126)) (q (w 0xc27d87630eca 0x1034107880500f6 0x1ee10786ed0ebe 0xd0442a84a3016d) (w 0xbd427b800f0366 0x19ac1eb86a105da 0x14e42a085430b1a 0x2ae42ed8a4f0bae))) (q (q (w 0x249c33f88810e76 0x8ac589862f12ce 0x2dc006400f89aa 0x57405cc4a303ba) (w 0x1d94581800f014a 0x1d6c206820f100a 0x3e001876300f6 0x4ac1e68ceb0cd1)) (q (w 0x2ae428289271626 0x19fc37b873b0e5e 0x9c051810f0bb6 0x146c266853b0142) (w 0x1d943ad800f0ec2 0x83c40280030ec6 0xbc03d822b081a 0x7a007c06f0072)))))) (q (q (q (q (q (w 0x1d8a00fc51f0436 0x5d446640398532 0xe411587a70f46 0xc132819d1606) (w 0x1f8c5eb85068073 0x151a037c557111e 0x73c5bc85830736 0x1bc34786710e22)) (q (w 0xaac16182c7059a 0x1ee2ab851f0436 0x1a6440f820d0e89 0x17cc34f86ff0dfa) (w 0x11405d80648147 0x162c2de80a281bf 0x147c0b582c30aae 0x2ec10e40a38436))) (q (q (w 0x1bc03d871104c6 0x37c0b582c30146 0x147c2ab875b01ca 0x18640f485d106d2) (w 0x103426a8b450a62 0x86c01c87590952 0xd242de831480df 0x1a943eb8a8101b2)) (q (w 0x70c334866b0eb6 0x14f40b881770096 0x45407186790eca 0x1d840a3872303da) (w 0x86c03783690aae 0x1d9c007802f07d2 0x6541bd8b788097 0x155c28f86f70e26)))) (q (q (q (w 0x20cc555406f899a 0x151400f80e71056 0x7e00187630aae 0x1a943eb815500dd) (w 0x5c40bb81c30cd2 0x1d840f680e30cf2 0x155c03f875b003e 0x86c3b1875f0eb2)) (q (w 0x3c01c8003005e 0x7e3b3804b07d2 0x127c46d827b0801 0x30417040398632) (w 0x2d14308876517a2 0x24bc184404b881a 0x1f0c52785d7066e 0x2ac0598541111e))) (q (q (w 0x24dc434868f0d22 0x1d6c03888b5044a 0x67430887650096 0x147c2068b03168a) (w 0x2082025c0030ec6 0xe40388aa908ea 0x1d943088b8d033a 0x103402587610e46)) (q (w 0x32a01cc21b0006 0x1fc24780cf0116 0x3c00f80390ebe 0x1ea2007c40d005e) (w 0x120c3ea401f9222 0x120c12f402f861a 0x346a01cc5b7061a 0x12e12f80bf0b1a))))) (q (q (q (q (w 0xbaa037c01b0c4d 0x44418340718c6a 0x24ec44086db0e72 0x7d203dc43f06b2) (w 0x28e09a84470546 0x213448985bb0a19 0x16e435a40bb8d56 0x5c6148a1f09fa)) (q (w 0x1cec39a80d50772 0x1ecc21281110966 0x14ec36386db0306 0x2ac1d8822b048e) (w 0x22ac21f86310166 0x6ac01a8590802f 0x197c38b80591282 0x1a4434986950f76))) (q (q (w 0x148410d8135116a 0x3c3ae4035828e 0x2fe23e876680b3 0x30600182970f49) (w 0x155c16589d71371 0x16405f80c10ece 0x67410740bf8eb2 0x83c40287648183)) (q (w 0x1e7c0ba81928197 0x8ac0018611168a 0x1a4c3e0865f0eca 0x32c13b88b50d1e) (w 0x4d43ac88ab0fe2 0xd6a05fc059017e 0x213206ac88f0fc6 0x163c186839b03a6)))) (q (q (q (w 0x26343208587058e 0x147c4ed85570ca6 0x1d9c23e82170ec6 0x223c3f188650e2e) (w 0x22d434786910d2a 0x1d6c14580030436 0x220c3c640d99156 0x3a610782110516)) (q (w 0x1fc43b288151009 0x22ac06c80e9006a 0xd602c80bf026a 0x287c00a81d100c1) (w 0x3ec126839d0736 0x111c05888710cea 0xe740938344802b 0x1edc1b04061872e))) (q (q (w 0x249c25b873b08f6 0x5fc58986db0592 0xc0a058c447062e 0xd341a7836d0b3e) (w 0x2944998b1f07ce 0x174417e80610162 0x1b045c14061841e 0x94434c8687014e)) (q (w 0x21e41b0801b0e76 0x1843b0853b0142 0x24dc3ac87630456 0x1fc43ad84470006) (w 0x28cc2104061802a 0x1d8c45d851f0c42 0x2eea058c5410006 0x2c43c58779022e))))))) (q (q (q (q (q (q (w 0x4fc122858b0b72 0x1f0c2ca85d7149e 0x1a3c34887c1111e 0x1c8405280a7015a) (w 0x21a439188b5126e 0x184001821b044a 0x4d402c8035088e 0x175c527830e80c3)) (q (w 0x1a4428f888f0f86 0x2b42a087630d1e 0x21a445a8937014e 0x543ad828b044a) (w 0xd402c84470006 0x201200ac13500c2 0x1d4a01acb8d0182 0x2b0200ac75f002a))) (q (q (w 0x83c10240598906 0x6742774061882a 0xa6401a833c814f 0x184053877b03e6) (w 0x1d9420a8003001e 0x26340f34035802a 0x25c3988c0f0b6a 0x1e7c06387e3012a)) (q (w 0x22d443f8c6d0d1e 0x130409784750716 0x2941218bb30992 0x3c22e86330206) (w 0x185c4bd84d3040a 0x5420a82710006 0x1d7400080350eb6 0x1e8a01ac765001e)))) (q (q (q (w 0x1d9a030c77f1916 0x10541078b431916 0xd400a83690eb2 0x24e01a80150126) (w 0xe3c499896d0019 0x228c22d86b90042 0x2ecc19d84bd097e 0xf1c17e897b019a)) (q (w 0x86c2e884150a62 0x1d9c3b085570a3e 0x105406483690e46 0x24c01a8723002a) (w 0x54193875a802b 0xd4a00ac753006a 0x212a010c5ad0636 0xbf41a2883b0b3e))) (q (q (w 0x1a0462340358826 0x155c11582cb16ae 0xc2c52287608127 0x14a40108cdd05fa) (w 0x219c461874b02da 0x1d0c34c86870df2 0x24c62380d10e92 0x8ac3b385570596)) (q (w 0xa2c0c680570eb2 0x22ac23587f10196 0x1d7c00a875d06d2 0x59a010c765001e) (w 0x9d410e40939636 0x1bac3dd80d50e26 0x6ac009804f0c72 0x14f433482790d36))))) (q (q (q (q (w 0x19e408a816d02e2 0x3840a381ed01c6 0x155c2f887590ec2 0x24c269818d0a3e) (w 0xa6410d800f0ebe 0xc00a87f108d6 0x841b4875f08fa 0x4e007875d1156)) (q (w 0x1d84294806510fd 0x18443ee8733014a 0x63404987670b86 0x11ac45587f10026) (w 0x3c3ae8021002a 0xac43c640138eca 0x3c3ae88ab0026 0x185c20882808027))) (q (q (w 0x4c3b282b10eca 0x217a009c015001e 0xd41a0867b063a 0xc17e832305be) (w 0x2652010c413041e 0xd629483530746 0x244c05084ad1025 0x319c35586270cde)) (q (w 0x534013847b08ee 0x14ec28d822b010a 0xe8c17681c6804f 0x52c1a980a100ca) (w 0x1d4401383550886 0x11f41e487670eb2 0x83c3af83690ec2 0x843ae828b0826)))) (q (q (q (w 0x3c00a80130ba2 0x19ec2188304804f 0x3c02f8035031a 0x83c00980150006) (w 0x87c03840858826 0x1c6032874b073a 0x146c3b38751010a 0x843b0809b0a76)) (q (w 0x1d7c1b480270ba2 0x9e0098015001e 0x1b84112831b00c9 0x217c2348933014a) (w 0x1d8417e80930862 0x9c39184130ba2 0x182013c013002a 0x83c14580211686))) (q (q (w 0x10442e88015001e 0x4c01382290ec6 0x24c3b040218006 0x104400982290042) (w 0x8600a802708be 0x2e7c37f82830cfd 0x9ac07e82d10066 0xec4391822b02ea)) (q (w 0x10fc31880b30156 0x30ac18687d4804f 0x16dc1d884490a6a 0x1f0c0ed83b48067) (w 0x1d041cd83131022 0x2ac059810b0faa 0x15d423e802f17b6 0x10fc1d885b70aae)))))) (q (q (q (q (q (w 0x216698823480c3 0x212049c0210eb5 0x24a042c23501c2 0x256009875f17ea) (w 0x30f409f81cd1449 0xc1c39d892711d2 0x1d8417a834706aa 0x8ac05980ab0ba2)) (q (w 0xbb45d886a30fae 0x25c67c8016812f 0x8ac07e87d700f6 0x5e10783b10026) (w 0x1d2c68086ef121d 0x176c31e82ed0e6a 0x1d8429d851b0142 0x844042805d02ba))) (q (q (w 0x10fc2e887670eb2 0x25400b80a500c2 0x24c00a801306d2 0x5e007875f0eba) (w 0x1761f7810d07d9 0x2b041ac891b149d 0x12bc64f812111d6 0x22d43d4805d08ee)) (q (w 0xec434886c70e26 0x18c405980ab0a3e 0x7c475405d887e 0x24ec0c183370dfa) (w 0x7e1d887c30506 0x2cc00f802700b9 0x1c8c28f86310156 0x24c21f8369002e)))) (q (q (q (w 0x4c007875f0eba 0xda4645809c802f 0x5c20a82290342 0x18845a3401f8026) (w 0x8bc6158563028a 0x92466c824f0b26 0x155c28f85b7016a 0x86c61682c7059a)) (q (w 0x9c61583b2804f 0x140407585410dee 0x32bc189864b0e36 0x33642c9822f0e06) (w 0xb342ab851f0492 0x2d410d8c2d058e 0x232c3e18036804f 0xbc01985a70282))) (q (q (w 0x147c1d885b70892 0x86c61682c7059a 0x2392017c0b30156 0x1c5c653865300b2) (w 0xce39787370fc6 0xcc4f6802f004d 0xda461682cd058e 0x1d740d0821b0eb6)) (q (w 0x3c00f8723082a 0x84009801501ee 0x11dc0bc400f802e 0x5614587588027) (w 0x5e19d86b90651 0x49200fc1850509 0x3084014402181a2 0x40403c40278812))))) (q (q (q (q (w 0x10145b182688053 0x3c3b28aff017a 0x3c110835c805f 0xf2411083328067) (w 0xadc3ac4037801e 0x11f406b88150fe2 0x3c00187630792 0x13bc0d781c080b3)) (q (w 0x16202ec00f0bea 0x1d7c3ae803709aa 0xbe017876500ba 0x1d9c40a87f11009) (w 0x1d941e484d5005e 0x16611b84f2805f 0x189202ec55705f1 0x7140db81bb03f6))) (q (q (w 0x1d8a030c00f0316 0x21a203dc75900ba 0x10a042c4f70a72 0x3c17e8531025a) (w 0x13ec04240938ebe 0x20ec06181b10862 0x10c425859f163e 0x174417e85311342)) (q (w 0x24c01b800f005e 0x92c006402f8826 0x72416d880f01b6 0x72a01bc00f033e) (w 0x163c422404394e6 0x4d428682e50d1e 0x25609a87708127 0xbc202ec51f00b9)))) (q (q (q (w 0x155c02e81750a3e 0xb241cc80ba812f 0x4d404989b1126e 0x75c0ec80588127) (w 0x166007815b037e 0xe64049816f0175 0x26c449b814b0026 0x100a009c21b026a)) (q (w 0x1d6a049c3fd0662 0x3440b5409b805e 0x8840d1851f0436 0xc581801d0ec6) (w 0x1d743b2800f0596 0xd9204ec09b1156 0x274050c531003a 0x19c3ae409d8eca))) (q (q (w 0x12a42f88619008e 0x5941808084814f 0x103430c82210172 0x174425480471606) (w 0xa72042c00f0a62 0x56c02b8339055a 0x7e41364057801e 0x15c0df80590376)) (q (w 0xb0202bc00f02b6 0x754279833903b2 0x63c0d68239053a 0x1d2a055c00f02b6) (w 0x66c36d805f0266 0x2ac05289f90622 0x1d9c01980570ea6 0xc017815b0442))))))))) (q (q (q (q (q (q (q (w 0x3c298843f0ba2 0x13dc408800680af 0x150436d8559109a 0x2b8c16482c50a72) (w 0xe74012863d0976 0x32003c43f126e 0xd141c583010046 0x18ac09c80350686)) (q (w 0x11d40574025801e 0x343318023103e 0x13c02a805b0352 0x42201ac00f0272) (w 0x99c16180730042 0x1274157813701e2 0x86c09c8035004a 0x1d4c3b1851f02ea))) (q (q (w 0x19940774021801e 0x1c25d813f0dc6 0x147c10d843f073a 0x31fc252856c800f) (w 0x14a403a806906a6 0x1363158139009a 0x5cc00685990521 0x1a600781390046)) (q (w 0x12941c5883906a5 0x55a034c04d00d2 0x16a4034c069093a 0x1c3a580350042) (w 0x4c0ba851f0ea6 0x29c00187630ece 0x2143ae85310ba2 0x32010c21b087e)))) (q (q (q (w 0xabc0b08291009a 0x1d6007818f0472 0x1343618a01026d 0x4e405282670372) (w 0x3ba055c00f0ea6 0x2ac03a813f119e 0x1c3a9874b006a 0x1d9c00981750a3e)) (q (w 0x15c10d80210ec6 0xc29880850eba 0x2742e880a7087e 0x19c02b40078136) (w 0x884581875d1156 0x68a009c00f0136 0x2843b180df01a2 0x1d94455801d0eba))) (q (q (w 0x352200ec00f0006 0xab40b2830100b6 0x8fc30c81dd001a 0x3c2988047081a) (w 0xd6417680168043 0x19740118811094a 0x15402d81a9001a 0x3c3158025009e)) (q (w 0x494343891e802f 0xb0c0dc80730d86 0x4dc07880a504ce 0x96007849d055e) (w 0x6e41ac89ab0031 0x23440887bf111e 0x6a4006865d0cb6 0x5d4027805500b6))))) (q (q (q (q (w 0x1f41a94019801e 0x1dc041806b01fe 0x1342d4822303fe 0x18ac00b801900d2) (w 0x1d740338767004a 0x1940ba851f0042 0x742e8876309f6 0x12a429880130436)) (q (w 0x4d4097809b0006 0x1e3ac800f000e 0x63a009c00f0311 0x3c0cb4017801e) (w 0x7600781a68033 0x30a010c00f0359 0x3c0d74025801e 0x11e00780c4806b))) (q (q (w 0x722026c00f02c1 0x3c0ea404f801e 0x15e007816480ab 0x79202dc00f03c5) (w 0x3c0f54069801e 0x1ce00781ee80d7 0x230203ac00f03e1 0x3c0fb4077801e)) (q (w 0x20e00781fe80fb 0x4a2042c00f0405 0x3c103408d801e 0x286007820a813b) (w 0x8c2053c00f0425 0x3c32740ab801e 0x2be0078240815b 0x46a058c00f0495)))) (q (q (q (w 0x3c12a40b3801e 0x2ee007826e816b 0xa4205ec00f051d 0x3c12b40bf801e) (w 0x30e007829a8183 0xa92062c00f020d 0x3c12e40c7801e 0x32e00781908193)) (q (w 0x4f2066c00f0565 0x3c15b40d5801e 0x36e007819e81b3 0xea004c00f0011) (w 0x3c011403b801e 0x37e00782ac8047 0x882071c00f05b9 0x3c0ad40e9801e))) (q (q (w 0x3be007835681d7 0x12078c00f02b1 0x3c0a94005801e 0x3de007827e81eb) (w 0x77a07cc00f0475 0x3c11e40fb801e 0x3fe007829281fb 0xb2080c00f029d)) (q (w 0x3c036402d801e 0x3e00782ae80db 0x13dc2d08b750039 0x37c02b8301017e) (w 0x20cc09d80e308c6 0x102c019401d8922 0x2fe003875e80af 0x151405f40e380ae)))))) (q (q (q (q (q (w 0x14c400e41038eca 0x1e742e887710816 0x16dc02e802f0572 0x2fc071821b0206) (w 0x7605f85f1004e 0x9e00387f30065 0xbe01780970571 0xc7c2db805d06d1)) (q (w 0x1d9c00e8027005e 0x1d64003875f134a 0x61405382a8800f 0x13c104809d050e) (w 0x1c10880f701d6 0x78408e401d80ae 0x3dc10880eb00b2 0xca441c4027800e))) (q (q (w 0xac11380f3069a 0xb4c1af80ef037e 0x9e30c80270402 0xae04d801d063d) (w 0x7407c80cb004d 0x2740b1802b0ba2 0x824143818500c2 0x13c07b821101d6)) (q (w 0x1c10889a3000e 0x1c06d8b02803b 0x11f421f87aa804f 0x662015c8ab0b6e) (w 0x2d4146402f928e 0x9c3ae4033811a 0xac4d1875e804f 0x14013809b01b6)))) (q (q (q (w 0x384019402b800e 0x1d9c40b803705b6 0x74065804f04ca 0x26c000800701b6) (w 0x32000c02b004e 0x5a003c0c70166 0x1d8200ec04701e2 0x1f400640278002)) (q (w 0x16dc3d5402b817a 0xde20680fe8067 0xb415d40578eba 0x662016c407009e) (w 0x33403a80ab13f2 0xb8c3b1405981ca 0xc02ec0010ec2 0x14203ac05700c3))) (q (q (w 0x69464c80890c76 0x196c375871108f2 0x5b429e80111876 0x4fc06682c3022a) (w 0x4c07380310162 0x1d9402d807d0056 0x2c016875b01ba 0x133428e8557009e)) (q (w 0x1d843b187590436 0x15c001807500ee 0xb402c40118002 0x4400187590016) (w 0x2e02b806100ee 0xb8c3be840d0201 0x1e643cb80570436 0x1d7400080030016))))) (q (q (q (q (w 0x46033875a8017 0x11f43ac80050065 0x5a2009c75b087e 0x179401d402b8142) (w 0x214050801902d2 0x406180db009e 0xb8c04a80528033 0x17c536402d8a42)) (q (w 0x1143a5820f16f6 0x1d0c37c8a450616 0x155c57087f11206 0xf24005847d0a36) (w 0x1d8c00082cb018a 0xc63b280270006 0x1d94062802d004d 0xc4001800b08fa))) (q (q (w 0x5b4586402d8002 0x32407782c31876 0x1d8c0278019008e 0x1dc001847d0eb2) (w 0x1d943f88015004e 0x146c02540158792 0x2c01680148033 0xf243f88130802b)) (q (w 0xc02e802d81d2 0x17c400a85d10c32 0x108428c8acc8063 0x30c2d9821b0f02) (w 0x11f403b87f1005a 0xc400083c90006 0x542f885d10c32 0x4400540158016)))) (q (q (q (w 0x29c0214011802a 0xc610c81bc805b 0x10c45a9802d030a 0x1b6402f84b5067e) (w 0x17e41cb830b0e9a 0x1401e80191206 0x83c008877901f6 0x27043b2847d01d2)) (q (w 0xae43c4851b0006 0x5400583e9063e 0x1a3c45a40198002 0x1de406d80050bf2) (w 0xae428d801901ae 0x11f41f4831f0f12 0x6600080150016 0x5400580110025))) (q (q (w 0x5a005c75f0032 0x1a008c0010056 0xc0588285005e 0x3fa003c0db009e) (w 0x102c001875900ba 0x262009c00b0eba 0x27740b682850586 0x1d8c2ab8015991e)) (q (w 0x2b3c28c87650ec2 0x4c02780db01b2 0x2c001875d0816 0x3a427740138002) (w 0x6c30f40178016 0x28a447884e50d6e 0x29dc34387bb073e 0x34c3a48741043e))))))) (q (q (q (q (q (q (w 0x12a41658b4918e6 0xe429d85b70016 0x21b418984cd0aae 0x9c3ac80198026) (w 0xda428d80170eca 0x146c00c4017804e 0xc02e80768033 0x1d942db807a8037)) (q (w 0x2c001801b09de 0x5e01380170a42 0x4e00988ab0eb5 0x4c01380190ec5) (w 0x4e00b87590006 0x36c0058bc70ec9 0x146c00a400b8026 0x4c06d804f0aae))) (q (q (w 0xc3b187610016 0xc34051400b8002 0x2b4398401388f6 0x7a00ac0c9001a) (w 0x5e108804f05b2 0xb4c07a81b500d5 0x62c1448285007e 0x13c00e80af002a)) (q (w 0x1d9a00ac0170422 0x20a40dc40198016 0x6e2ed80a50e6a 0x48c1f380a910bd) (w 0x3a412d875a803b 0xae01b831e803f 0x72c00681870061 0x15402680f501e2)))) (q (q (q (w 0x61c0eb81ca801b 0x840cd81bb037e 0xc06a8055001a 0x1d2c02f801b01d2) (w 0x1d7c3ae80ed0c7a 0x146c5e48037041e 0x17441e480030ec6 0x6400f802b0a76)) (q (w 0x36000876101d2 0x20c03980bb01f9 0x5e006801701d2 0x1bbc478806f09c9) (w 0x4c0a585db0e6a 0x57c00b876b066a 0x146c29d80370f0e 0x1e343c58789099a))) (q (q (w 0x134c00c80c1002a 0x400680050006 0xcf430c809c8027 0x2c0068037041e) (w 0x35429d801a8017 0x43ae87630ec2 0x13c00d80d4802b 0x5418f401b8a76)) (q (w 0x13c0748003006e 0x2c0608017066a 0x4c1e4800d0952 0x3a45e4875e8017) (w 0x2c3a005c00b0032 0x14ec478808100de 0x1cb42ef863e801b 0x34176835507be))))) (q (q (q (q (w 0xb5a006c40f11e2 0x72009c00b0836 0x94057801105fe 0x632008c00b009e) (w 0x8c18e82150052 0x129409c83950012 0x9402088af06a6 0x14ec29080708013)) (q (w 0x5600580010ec2 0x1143a9844710d1 0x1c542aa80150012 0x13340ba85210a76) (w 0x4005821b0ec2 0xb5403480488013 0x170c60e8609094a 0x155455940158c22))) (q (q (w 0x1d940628045002a 0x148400187630012 0x2c3af821b0ec2 0x643f887590002) (w 0x147c001879e8013 0x56000800b0a42 0x1d4c161844705cd 0x1d7c06d8011000e)) (q (w 0x86c06087650ec2 0x1fc4000800b000a 0x163ad80090032 0x226442c803509dd) (w 0x1e00087650c26 0x1eec218843b0019 0x1a3c3488869111e 0x1d4c0438013025e)))) (q (q (q (w 0x33c29d80250c2a 0x1d7400c80070ec2 0x2c00287f100fe 0x163ad83690002) (w 0x32ac51a40078792 0x197437b82330352 0x52415386690cfe 0x156c2ac886f0286)) (q (w 0x14ec26681750e2a 0x26002800b002a 0x246508ceb0e5d 0x14ec10d83b1099a) (w 0x22d2004c0050016 0x2a22006c00b13ca 0x208a008c04f01b6 0x4144548aa900da))) (q (q (w 0x1c0018611142e 0x56434800a8027 0x340403c82fb06a5 0x19410a8063001e) (w 0x77406f8015025e 0x114434400f816e 0x14ec437813f001e 0x2e4009876501da)) (q (w 0xc3b087630436 0x4003800b081a 0x1d6400c84a30ebe 0x23e2007c0190022) (w 0x1e7c3b789cb02ea 0x4002800b0efe 0x44c3068555001a 0x166c2da809301a2)))))) (q (q (w 0x22c04f808f025e 0x185400180910eca 0x2f5406d848f0816 0x6400786ed0a32) (w 0x243ae4001800e 0x9c0028001063e 0x1d62003c0030ec6 0xc7c21f80770036)) (q (w 0x43ae80050002 0x1d8c00380270ebe 0x1dc5e440018006 0x380010032) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h28 h30 h32 h44 h56 h58 h59 h64 h76 h79 h100 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R Z2221 u123 123),Z3245⟩,⟨Z400,Z1381,Z2394,Z3575⟩,⟨Z706,(R u100 Z1754 100),(R Z2615 u59 59),Z3794⟩,⟨(R Z959 u17 17),(R u37 Z1972 37),(R (R u56 Z2880 56) u64 64),Z4058⟩⟩,⟨⟨(R u65 Z64 65),Z1214,(R u101 Z2310 101),Z3320⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),(R u79 Z2426 79),Z3639⟩,⟨(R u79 Z769 79),(R u100 Z1800 100),(R u56 Z2660 56),Z3835⟩,⟨(R Z1010 u28 28),(R u100 Z2042 100),(R u121 Z2943 121),Z4146⟩⟩,⟨⟨(R u65 Z117 65),(R Z1282 u81 81),Z2342,Z3418⟩,⟨Z503,(R Z1550 u96 96),Z2482,Z3713⟩,⟨Z894,(R u100 Z1868 100),(R u56 Z2767 56),Z3882⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),(R u57 Z3124 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1339 u122 122),Z2369,Z3512⟩,⟨(R u79 Z555 79),(R u32 Z1614 32),Z2560,Z3763⟩,⟨Z927,(R u101 Z1932 101),Z2823,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u85 Z1111 85),(R Z2166 u122 122),Z3198,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R u100 Z2254 100),(R Z3259 u123 123)⟩,⟨Z404,(R Z1391 u123 123),Z2411,Z3608⟩,⟨Z719,(R Z1763 u97 97),(R Z2620 u59 59),Z3817⟩,⟨Z969,(R u101 Z1988 101),(R (R u56 Z2885 56) u64 64),Z4116⟩⟩,⟨⟨(R u65 Z69 65),Z1235,(R u101 Z2317 101),Z3325⟩,⟨Z466,(R u85 Z1490 85),Z2435,Z3651⟩,⟨(R u79 Z774 79),(R Z1817 u97 97),Z2677,Z3861⟩,⟨(R Z1014 u28 28),(R u100 Z2050 100),(R u124 Z3097 124),(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2346,Z3430⟩,⟨(R Z507 u76 76),(R u32 Z1558 32),Z2487,Z3719⟩,⟨Z899,(R u37 Z1879 37),Z2796,Z3886⟩,⟨(R u85 Z1066 85),Z2117,(R u121 Z3143 121),(R u85 Z1066 85)⟩⟩,⟨⟨Z287,Z1358,Z2373,Z3521⟩,⟨(R Z562 u76 76),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2567 u58 58),Z3774⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),Z2850,Z3945⟩,⟨(R u21 Z1131 21),Z2170,(R Z3206 u122 122),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 (R u32 Z1191 32) 56),(R u124 Z2261 124),(R u124 Z3291 124)⟩,⟨(R u65 Z434 65),(R u124 Z1424 124),(R u79 Z2415 79),Z3615⟩,⟨Z723,Z1784,(R Z2641 u123 123),Z3826⟩,⟨Z980,(R u101 Z1998 101),(R u57 Z2926 57),Z4124⟩⟩,⟨⟨Z88,(R u57 Z1248 57),Z2329,Z3333⟩,⟨Z478,Z1533,Z2450,Z3666⟩,⟨(R u32 Z791 32),(R u100 Z1852 100),(R u124 (R u100 Z2687 100) 124),Z3874⟩,⟨Z1023,(R u57 Z2067 57),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1023⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1316,Z2358,Z3495⟩,⟨Z512,(R u79 Z1591 79),(R u121 Z2516 121),Z3735⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),(R (R Z2802 u117 117) u120 120),Z3911⟩,⟨(R u21 Z1082 21),(R (R Z2138 u44 44) u58 58),Z3158,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1366 u28 28) u59 59),Z2377,Z3563⟩,⟨(R u79 Z648 79),Z1732,(R Z2588 u122 122),Z3780⟩,⟨Z943,(R u101 Z1941 101),(R (R Z2855 u117 117) u120 120),Z3954⟩,⟨(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3211,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1199 32),(R u37 Z2278 37),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u65 Z443 65),Z1447,Z2420,Z3619⟩,⟨(R u79 Z762 79),(R u100 Z1796 100),Z2647,Z3830⟩,⟨(R Z985 u81 81),(R u56 Z2019 56),(R u121 Z2939 121),Z4134⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2335,Z3351⟩,⟨Z491,Z1545,(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨(R u79 Z805 79),(R u100 Z1859 100),Z2753,Z3878⟩,⟨Z1038,(R u57 Z2080 57),(R u57 Z3111 57),Z1038⟩⟩,⟨⟨Z179,Z1331,Z2365,Z3506⟩,⟨(R (R Z534 u12 12) u15 15),Z1597,Z2545,Z3758⟩,⟨Z923,(R u37 Z1907 37),(R u56 Z2812 56),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),(R (R Z3183 u30 30) u58 58),(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1372,Z2385,Z3569⟩,⟨Z684,(R u100 Z1750 100),Z2594,Z3787⟩,⟨Z953,(R u37 Z1960 37),(R u56 Z2866 56),Z4054⟩,⟨(R u85 Z1156 85),Z2205,(R (R Z3234 u59 59) u64 64),(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),(R Z2222 u123 123),Z3246⟩,⟨Z401,Z1384,Z2399,Z3577⟩,⟨Z709,Z1755,(R Z2616 u59 59),Z3795⟩,⟨(R Z962 u17 17),(R u101 Z1985 101),(R (R u56 Z2881 56) u64 64),Z4063⟩⟩,⟨⟨(R u65 Z65 65),Z1220,(R u101 Z2311 101),Z3321⟩,⟨Z455,(R u85 Z1484 85),(R u79 Z2427 79),Z3641⟩,⟨(R u79 Z771 79),(R u100 Z1801 100),(R (R Z2671 u36 36) u60 60),Z3837⟩,⟨(R Z1011 u28 28),(R u100 Z2044 100),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2343,Z3420⟩,⟨Z504,Z1553,Z2483,Z3715⟩,⟨Z896,(R u100 Z1869 100),(R u56 Z2768 56),Z3883⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2106 121),(R u121 Z3132 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z284,(R Z1340 u122 122),Z2370,Z3514⟩,⟨(R u79 Z556 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2562 u58 58),Z3764⟩,⟨Z928,(R u101 Z1933 101),Z2824,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u85 Z1112 85),(R Z2167 u122 122),Z3199,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R u124 Z2255 124),(R Z3260 u123 123)⟩,⟨Z405,(R Z1392 u123 123),(R u79 Z2412 79),Z3611⟩,⟨Z720,Z1765,Z2630,Z3820⟩,⟨Z970,(R u101 Z1995 101),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),(R u101 Z2320 101),Z3327⟩,⟨Z469,(R u85 Z1493 85),Z2437,Z3661⟩,⟨(R u79 Z775 79),(R u100 Z1845 100),(R u124 (R u100 Z2681 100) 124),Z3866⟩,⟨(R Z1015 u28 28),Z2052,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1312 u28 28) u58 58),Z2348,Z3447⟩,⟨(R Z508 u76 76),(R u32 Z1560 32),Z2488,Z3721⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2797,(R (R Z3895 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2124,(R u121 Z3144 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z288,(R (R Z1363 u28 28) u59 59),Z2374,Z3524⟩,⟨(R (R Z639 u5 5) u15 15),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2579,Z3775⟩,⟨(R Z934 u81 81),(R u101 Z1938 101),Z2851,Z3950⟩,⟨(R u21 Z1133 21),Z2183,(R Z3207 u122 122),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1193 32),(R u124 (R u100 Z2263 100) 124),Z3293⟩,⟨(R u65 Z437 65),(R u124 Z1429 124),Z2416,Z3616⟩,⟨(R u79 Z756 79),Z1785,(R Z2642 u123 123),Z3827⟩,⟨Z981,(R u101 Z2000 101),(R u57 Z2927 57),Z4126⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),Z2330,Z3337⟩,⟨Z479,Z1536,(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨Z792,(R u100 Z1853 100),(R u124 Z2688 124),Z3875⟩,⟨Z1029,(R u57 Z2070 57),(R u124 (R Z3104 u122 122) 124),Z1029⟩⟩,⟨⟨Z173,Z1325,Z2359,Z3500⟩,⟨Z528,Z1592,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3746⟩,⟨Z920,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2803 u117 117) u120 120),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),(R (R Z2140 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1367 u59 59),Z2380,Z3564⟩,⟨Z650,(R (R Z1734 u33 33) u36 36),(R Z2589 u122 122),Z3783⟩,⟨Z944,Z1957,(R (R Z2856 u117 117) u120 120),Z3959⟩,⟨(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),Z3227,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 (R u32 Z1200 32) 56),Z2299,Z3317⟩,⟨(R u65 Z446 65),(R u21 Z1462 21),(R u79 Z2421 79),Z3620⟩,⟨(R u79 Z763 79),(R u100 Z1797 100),(R u56 Z2648 56),Z3831⟩,⟨(R Z988 u81 81),(R u56 Z2025 56),(R u121 Z2940 121),Z4139⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),Z2339,Z3353⟩,⟨Z492,Z1546,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨(R u79 Z807 79),(R u100 Z1865 100),(R u56 Z2764 56),Z3879⟩,⟨Z1039,(R u121 Z2093 121),(R u57 Z3112 57),Z1039⟩⟩,⟨⟨(R u100 Z180 100),(R Z1336 u122 122),Z2366,Z3508⟩,⟨(R u79 Z550 79),(R u79 Z1598 79),Z2548,Z3759⟩,⟨Z924,(R u37 Z1910 37),(R u56 Z2813 56),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u85 Z1107 85),Z2144,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1373,Z2387,Z3570⟩,⟨(R Z697 u30 30),(R u100 Z1751 100),Z2604,Z3789⟩,⟨Z954,(R u37 Z1961 37),(R u56 Z2869 56),Z4055⟩,⟨(R u85 Z1157 85),(R Z2217 u123 123),(R (R Z3236 u59 59) u64 64),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1168 85),(R u100 Z2251 100),Z3252⟩,⟨Z402,(R Z1389 u123 123),(R Z2408 u15 15),Z3578⟩,⟨Z710,Z1756,(R Z2618 u59 59),Z3800⟩,⟨Z967,(R u101 Z1986 101),(R (R u56 Z2883 56) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1230 u96 96) u120 120),(R u101 Z2313 101),Z3322⟩,⟨Z459,(R u85 Z1487 85),(R u79 Z2428 79),Z3644⟩,⟨(R u79 Z772 79),Z1808,(R u124 Z2675 124),Z3841⟩,⟨Z1012,Z2046,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4152⟩⟩,⟨⟨(R u65 Z126 65),Z1296,Z2344,Z3424⟩,⟨Z505,(R u32 Z1554 32),Z2484,Z3716⟩,⟨Z897,(R u100 Z1870 100),Z2770,Z3884⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),(R u121 Z3137 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z285,Z1341,Z2371,Z3515⟩,⟨(R u79 Z557 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2563 u58 58),Z3769⟩,⟨Z929,(R u101 Z1934 101),(R Z2832 u53 53),(R (R Z3938 u12 12) u76 76)⟩,⟨Z1129,(R Z2168 u122 122),Z3200,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1187 32),(R u124 (R u100 Z2257 100) 124),(R Z3262 u123 123)⟩,⟨Z406,(R Z1393 u123 123),Z2413,Z3613⟩,⟨Z721,Z1782,Z2636,Z3823⟩,⟨Z971,(R u101 Z1996 101),(R u57 Z2924 57),Z4122⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R u101 Z2322 101),Z3328⟩,⟨Z476,Z1496,Z2439,Z3663⟩,⟨(R u79 Z776 79),(R u100 Z1846 100),(R u124 Z2682 124),Z3868⟩,⟨Z1017,(R u100 Z2055 100),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z1017⟩⟩,⟨⟨Z139,(R (R Z1313 u30 30) u58 58),Z2353,Z3458⟩,⟨(R Z509 u76 76),(R u32 Z1562 32),(R u57 Z2490 57),Z3722⟩,⟨Z903,(R u101 Z1889 101),Z2798,Z3907⟩,⟨Z1076,Z2126,(R u121 Z3150 121),Z1076⟩⟩,⟨⟨Z290,(R (R Z1364 u28 28) u59 59),Z2375,Z3525⟩,⟨(R u79 Z645 79),Z1712,Z2580,Z3776⟩,⟨Z936,(R u101 Z1939 101),Z2852,Z3952⟩,⟨(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u56 Z1195 56),(R u124 (R u100 Z2266 100) 124),(R u124 Z3296 124)⟩,⟨(R u65 Z440 65),(R u124 Z1435 124),(R u79 Z2417 79),Z3617⟩,⟨(R u79 Z760 79),(R (R Z1787 u33 33) u36 36),(R Z2644 u123 123),Z3828⟩,⟨Z982,Z2009,(R u57 Z2928 57),Z4132⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1265 121),Z2332,Z3339⟩,⟨(R Z480 u12 12),Z1543,(R (R Z2458 u44 44) u64 64),Z3670⟩,⟨(R u32 Z793 32),(R u100 Z1854 100),(R u100 Z2689 100),Z3876⟩,⟨Z1036,(R u57 Z2074 57),Z3105,Z1036⟩⟩,⟨⟨(R u100 Z174 100),Z1326,Z2361,Z3501⟩,⟨Z532,(R u79 Z1595 79),Z2541,Z3755⟩,⟨Z921,Z1905,Z2806,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u85 Z1103 85)⟩⟩,⟨⟨Z333,Z1368,Z2382,Z3566⟩,⟨Z651,(R (R Z1735 u33 33) u36 36),(R Z2591 u122 122),Z3784⟩,⟨Z945,Z1958,(R u56 Z2862 56),Z3960⟩,⟨(R u21 Z1144 21),Z2200,(R (R Z3232 u59 59) u64 64),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z1201 56),(R u101 Z2304 101),Z3318⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R u79 Z2424 79),Z3632⟩,⟨(R u79 Z766 79),(R u100 Z1798 100),Z2651,Z3832⟩,⟨Z989,(R u56 Z2031 56),(R u121 Z2941 121),Z4140⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2340,Z3380⟩,⟨Z495,(R Z1547 u96 96),Z2464,Z3710⟩,⟨(R u79 Z812 79),(R u100 Z1866 100),(R u56 Z2765 56),Z3880⟩,⟨Z1040,(R u121 Z2096 121),(R u57 Z3117 57),Z1040⟩⟩,⟨⟨(R u100 Z183 100),(R Z1337 u122 122),Z2367,Z3509⟩,⟨(R u79 Z551 79),(R u79 Z1599 79),Z2551,Z3761⟩,⟨Z925,(R u37 Z1911 37),(R u56 Z2814 56),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u85 Z1108 85),Z2154,Z3186,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1375,Z2388,Z3572⟩,⟨Z703,(R u100 Z1752 100),Z2610,Z3791⟩,⟨Z956,(R u37 Z1969 37),(R u56 Z2872 56),Z4056⟩,⟨(R u85 Z1158 85),(R Z2219 u123 123),(R Z3237 u59 59),(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R u124 Z2252 124),(R Z3258 u123 123)⟩,⟨Z403,(R Z1390 u123 123),Z2409,Z3579⟩,⟨Z718,Z1758,(R Z2619 u59 59),Z3816⟩,⟨Z968,(R u101 Z1987 101),(R (R u56 Z2884 56) u64 64),Z4114⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1232 u96 96) u120 120),(R u101 Z2316 101),Z3323⟩,⟨Z465,(R u85 Z1488 85),Z2429,Z3645⟩,⟨(R u79 Z773 79),Z1811,(R u100 Z2676 100),Z3854⟩,⟨(R Z1013 u28 28),(R u100 Z2048 100),(R u124 Z3095 124),Z4153⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2345,Z3427⟩,⟨(R Z506 u76 76),(R u32 Z1557 32),Z2486,Z3718⟩,⟨Z898,(R u37 Z1873 37),(R Z2778 u53 53),Z3885⟩,⟨(R u85 Z1062 85),(R Z2112 u97 97),(R u121 Z3138 121),(R u85 Z1062 85)⟩⟩,⟨⟨Z286,Z1352,Z2372,Z3519⟩,⟨Z558,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2565 u58 58),Z3773⟩,⟨(R Z930 u81 81),(R u101 Z1936 101),Z2849,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1130 21),(R Z2169 u122 122),(R Z3205 u122 122),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1189 56),(R u100 Z2260 100),(R Z3263 u123 123)⟩,⟨(R u1 Z408 1),Z1422,Z2414,Z3614⟩,⟨Z722,Z1783,Z2639,Z3825⟩,⟨Z972,(R u101 Z1997 101),(R u57 Z2925 57),Z4123⟩⟩,⟨⟨Z87,(R u57 Z1245 57),Z2325,Z3331⟩,⟨Z477,Z1532,Z2444,Z3665⟩,⟨Z777,(R u100 Z1848 100),(R u100 Z2683 100),Z3873⟩,⟨Z1020,Z2064,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z1020⟩⟩,⟨⟨Z141,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2356,Z3491⟩,⟨(R Z511 u76 76),(R Z1579 u15 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3724⟩,⟨(R Z904 u17 17),(R u101 Z1891 101),Z2799,Z3910⟩,⟨(R u21 Z1077 21),Z2135,(R Z3155 u117 117),(R u21 Z1077 21)⟩⟩,⟨⟨Z293,(R (R Z1365 u28 28) u59 59),Z2376,Z3538⟩,⟨(R u79 Z647 79),Z1729,Z2586,Z3778⟩,⟨Z941,(R u101 Z1940 101),(R (R Z2853 u117 117) u120 120),Z3953⟩,⟨(R u21 Z1141 21),(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 (R u32 Z1197 32) 56),Z2276,(R u124 Z3302 124)⟩,⟨(R u65 Z441 65),(R (R Z1441 u76 76) u96 96),(R u79 Z2418 79),Z3618⟩,⟨(R u79 Z761 79),(R (R Z1788 u33 33) u36 36),(R Z2645 u123 123),Z3829⟩,⟨(R Z983 u81 81),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4133⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),Z2333,Z3341⟩,⟨(R Z481 u12 12),Z1544,(R Z2459 u64 64),Z3690⟩,⟨(R u32 Z797 32),(R u100 Z1855 100),(R u124 (R u100 Z2693 100) 124),Z3877⟩,⟨Z1037,(R u57 Z2076 57),(R u57 Z3106 57),Z1037⟩⟩,⟨⟨(R u100 Z177 100),Z1328,Z2362,Z3505⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1596 79),Z2542,Z3756⟩,⟨Z922,(R u37 Z1906 37),(R u56 Z2811 56),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u85 Z1104 85),(R Z2142 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1369,Z2383,Z3568⟩,⟨Z671,(R u100 Z1749 100),(R Z2593 u122 122),Z3786⟩,⟨Z946,(R u37 Z1959 37),(R u56 Z2863 56),Z4034⟩,⟨Z1154,Z2201,(R (R Z3233 u59 59) u64 64),Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 (R u32 Z1202 32) 56),(R u101 Z2307 101),Z3319⟩,⟨(R u65 Z449 65),(R u85 Z1481 85),Z2425,Z3635⟩,⟨(R u79 Z767 79),(R u100 Z1799 100),(R u56 Z2654 56),Z3833⟩,⟨Z990,(R Z2033 u36 36),(R u121 Z2942 121),Z4141⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1280 121),Z2341,Z3412⟩,⟨Z502,(R Z1548 u96 96),Z2477,Z3712⟩,⟨Z883,(R u100 Z1867 100),(R u56 Z2766 56),Z3881⟩,⟨Z1041,(R u121 Z2100 121),(R u57 Z3118 57),Z1041⟩⟩,⟨⟨(R u100 Z186 100),(R Z1338 u122 122),Z2368,Z3510⟩,⟨Z554,(R Z1601 u96 96),Z2557,Z3762⟩,⟨Z926,(R u37 Z1913 37),(R u56 Z2815 56),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u85 Z1109 85),(R Z2164 u122 122),Z3188,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1378,Z2390,Z3574⟩,⟨Z705,(R u100 Z1753 100),Z2613,Z3792⟩,⟨(R Z957 u17 17),(R u37 Z1970 37),(R u56 Z2878 56),Z4057⟩,⟨(R u85 Z1159 85),(R Z2220 u123 123),Z3239,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
