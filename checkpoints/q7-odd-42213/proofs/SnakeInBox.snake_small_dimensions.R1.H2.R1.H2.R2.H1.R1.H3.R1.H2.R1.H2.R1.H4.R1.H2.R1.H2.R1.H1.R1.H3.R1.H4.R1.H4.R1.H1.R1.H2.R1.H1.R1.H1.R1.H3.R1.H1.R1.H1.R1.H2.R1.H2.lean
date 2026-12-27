import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2703233 : Store4 := (node (node (node (node (node (lf 57349) (lf 101716973658265) (lf 194620404039779) (lf 116560447045686)) (node (lf 2951695242168969052172) (lf 11953940565911115702276) (lf 140203773255855) (lf 2951695242168969052172)) (node (lf 35736342700049) (lf 14027448519) (lf 1157563658807279808) (lf 35736342700049)) (node (lf 499725) (lf 123709622395033) (lf 3252619) (lf 499725))) (node (node (lf 1543577607) (lf 1564735) (lf 56631426072614) (lf 139650862661696)) (node (lf 954862087049461892) (lf 127008023060679) (lf 1007715) (lf 954862087049461892)) (node (lf 1351717) (lf 62127843385361) (lf 3244321) (lf 1351717)) (node (lf 4362477585) (lf 123709890978005) (lf 139647641436176) (lf 4362477585))) (node (node (lf 22541666164743) (lf 12819292335) (lf 132506789388457) (lf 123159664394326)) (node (lf 14429659287) (lf 8560262142083443769540) (lf 1702429936701104218) (lf 14429659287)) (node (lf 1324114368224616454) (lf 6107603027) (lf 3178821) (lf 1324114368224616454)) (node (lf 3557187603) (lf 12913288357382577635406) (lf 1490998) (lf 3557187603))) (node (node (lf 84122371432581) (lf 141300197728417) (lf 138554573168868) (lf 138553901154406)) (node (lf 6789122479188201341064) (lf 7315497029) (lf 140754603065566) (lf 6789122479188201341064)) (node (lf 22542538801160) (lf 122610110881943) (lf 3178833) (lf 22542538801160)) (node (lf 30239925518358) (lf 1843297) (lf 117659019165736) (lf 30239925518358)))) (node (node (node (lf 1204359) (lf 864792845361676440) (lf 59930162274341) (lf 126456051843126)) (node (lf 369322658980085779) (lf 125907571875973) (lf 62129856946225) (lf 369322658980085779)) (node (lf 1297089471455625232) (lf 13893165199) (lf 3227907) (lf 1297089471455625232)) (node (lf 16040468655) (lf 6376104027) (lf 3342715) (lf 16040468655))) (node (node (lf 4764917767) (lf 106115691405495) (lf 130857454854310) (lf 125357748158536)) (node (lf 30238247673863) (lf 127008023044231) (lf 811059) (lf 30238247673863)) (node (lf 55528894308389) (lf 101553901350691461298487312) (lf 3211559) (lf 55528894308389)) (node (lf 62125695639569) (lf 139103322218701) (lf 100065759117336) (lf 62125695639569))) (node (node (lf 40133852209157) (lf 1581121) (lf 1080992019110232232) (lf 138552827412566)) (node (lf 12282159251) (lf 8560262142083443769480) (lf 68726792364093) (lf 12282159251)) (node (lf 127005338443943) (lf 1744981) (lf 3342661) (lf 127005338443943)) (node (lf 32988906012708) (lf 123710025162959) (lf 1753174) (lf 32988906012708))) (node (node (lf 92919001391241) (lf 9445602264933595480224) (lf 69826572574823) (lf 139654889193596)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 140203706269886) (lf 7969822190145161576584)) (node (lf 6789194545579406164104) (lf 118761685827734) (lf 3244381) (lf 6789194545579406164104)) (node (lf 104465954168998) (lf 53332622934096) (lf 139649252048936) (lf 104465954168998)))) (node (node (node (lf 4630618117) (lf 4362575925) (lf 59380406452260) (lf 109964048269376)) (node (lf 99516071190675) (lf 47834058006599) (lf 62129655382064) (lf 99516071190675)) (node (lf 12953329817) (lf 53331750412361) (lf 3326211) (lf 12953329817)) (node (lf 12819226767) (lf 1810525) (lf 105562780467216) (lf 12819226767))) (node (node (lf 13355786375) (lf 12953575607) (lf 130857387475110) (lf 139651399532616)) (node (lf 47832446984199) (lf 1646665) (lf 2072789) (lf 47832446984199)) (node (lf 99517145063557) (lf 123709085556937) (lf 3227955) (lf 99517145063557)) (node (lf 106114751783057) (lf 69825498701915) (lf 123155503644696) (lf 106114751783057))) (node (node (lf 40134926082057) (lf 35738289143856) (lf 68727060930637) (lf 131956428636256)) (node (lf 14429905047) (lf 181425459019852) (lf 68726725247036) (lf 14429905047)) (node (lf 127005875298439) (lf 6174711876) (lf 3293511) (lf 127005875298439)) (node (lf 103915996881045) (lf 15101321423) (lf 1966192) (lf 103915996881045))) (node (node (lf 7379454313395251101828) (lf 46734412161093) (lf 1648386740300070990) (lf 7379454313395251101828)) (node (lf 10805797015) (lf 1695823) (lf 141304358904033) (lf 10805797015)) (node (lf 8560118009301034107016) (lf 119311441764553) (lf 3318163) (lf 8560118009301034107016)) (node (lf 106115288719541) (lf 141302345441441) (lf 123157382692916) (lf 106115288719541)))) (node (node (node (lf 10000375941) (lf 106115557187765) (lf 56631493189671) (lf 125357211287616)) (node (lf 117108257235077) (lf 56630687948871) (lf 9445818464107210014928) (lf 117108257235077)) (node (lf 15101075617) (lf 62127843418185) (lf 3326217) (lf 15101075617)) (node (lf 1450033) (lf 68725987057749) (lf 125353990062096) (lf 1450033))) (node (node (lf 13355901063) (lf 17114341567) (lf 132506789404873) (lf 126458065109076)) (node (lf 100615582834835) (lf 43985364631620) (lf 1745077) (lf 100615582834835)) (node (lf 1368103) (lf 132506252353737) (lf 3211583) (lf 1368103)) (node (lf 132503030800529) (lf 69825364451415) (lf 138548666662936) (lf 132503030800529))) (node (node (lf 84122371432583) (lf 106115691421857) (lf 139104396091621) (lf 131956697071716)) (node (lf 1677901832) (lf 1679437) (lf 69827176546398) (lf 1677901832)) (node (lf 1384489) (lf 51682885648454) (lf 3244363) (lf 1384489)) (node (lf 30239992635415) (lf 17114587355) (lf 100066832859176) (lf 30239992635415))) (node (node (lf 11745222791) (lf 46734412128261) (lf 140203907735727) (lf 11745222791)) (node (lf 855771900466610318) (lf 6375989319) (lf 141304224686273) (lf 855771900466610318)) (node (lf 499761) (lf 119311441666201) (lf 3211631) (lf 499761)) (node (lf 106115288719513) (lf 9445746397716005126304) (lf 138550545711156) (lf 106115288719513))))) (node (node (node (node (lf 155655) (lf 106115288604825) (lf 1876069) (lf 117659958689846)) (node (lf 7674638256168252850312) (lf 117111747322053) (lf 1080995317645164718) (lf 7674638256168252850312)) (node (lf 53328528744465) (lf 14966989007) (lf 3162371) (lf 53328528744465)) (node (lf 892989) (lf 1008925627905638600) (lf 3187075) (lf 892989))) (node (node (lf 2617319431) (lf 69823350956087) (lf 60480052314150) (lf 116561655005256)) (node (lf 1237015) (lf 118210990497927) (lf 1007699) (lf 1237015)) (node (lf 3557105701) (lf 62128917192721) (lf 3293473) (lf 3557105701)) (node (lf 7583834161) (lf 139103322218715) (lf 1245208) (lf 7583834161))) (node (node (lf 40133852209159) (lf 140200551833775) (lf 128108474212521) (lf 125358687682646)) (node (lf 100615582834823) (lf 7969930299079227113608) (lf 2072701) (lf 100615582834823)) (node (lf 1324114369164140550) (lf 5704933395) (lf 3195205) (lf 1324114369164140550)) (node (lf 3691405331) (lf 123710025195735) (lf 1572928) (lf 3691405331))) (node (node (lf 92919001325701) (lf 7121298999747529801888) (lf 131957302001868) (lf 139653412798566)) (node (lf 7969714099905612644488) (lf 7315628109) (lf 140754603065534) (lf 7969714099905612644488)) (node (lf 26391030841352) (lf 122060287959238) (lf 3211601) (lf 26391030841352)) (node (lf 34088551759894) (lf 53332690051153) (lf 123156577386536) (lf 34088551759894)))) (node (node (node (lf 9798992004) (lf 12819341499) (lf 59380406698052) (lf 131953610063926)) (node (lf 10134659219) (lf 1026932878649892996) (lf 62129789829200) (lf 10134659219)) (node (lf 1297089473536073752) (lf 16040845519) (lf 3252619) (lf 1297089473536073752)) (node (lf 12819226791) (lf 8255152219) (lf 1179664) (lf 12819226791))) (node (node (lf 4765048839) (lf 12953575611) (lf 1071984270166769830) (lf 126457259802696)) (node (lf 47830433718279) (lf 963883583378350214) (lf 679987) (lf 47830433718279)) (node (lf 55528088969221) (lf 123709085573321) (lf 3227943) (lf 55528088969221)) (node (lf 62126769446929) (lf 1135028616763703500) (lf 105563317338136) (lf 62126769446929))) (node (node (lf 22541666230281) (lf 35738356260897) (lf 1941613) (lf 139652339056726)) (node (lf 118209782145171) (lf 8560262142083443753096) (lf 68727664902236) (lf 118209782145171)) (node (lf 100616656707719) (lf 50583239802948) (lf 3162439) (lf 100616656707719)) (node (lf 4026966066) (lf 140202833862871) (lf 1835104) (lf 4026966066))) (node (node (lf 110511187435657) (lf 9445602264933327044768) (lf 62129856897103) (lf 110511187435657)) (node (lf 7969822190145161560200) (lf 14832738501) (lf 141304359002353) (lf 7969822190145161560200)) (node (lf 8560118009301034123428) (lf 999917878962077846) (lf 3277149) (lf 8560118009301034123428)) (node (lf 104465954168982) (lf 53332622934048) (lf 100067638165556) (lf 104465954168982)))) (node (node (node (lf 4630814725) (lf 68723839311925) (lf 1062977070777794724) (lf 116561118134336)) (node (lf 117108257235091) (lf 56630151028807) (lf 132507192107185) (lf 117108257235091)) (node (lf 15100813465) (lf 62127843434569) (lf 3350935) (lf 15100813465)) (node (lf 16040583343) (lf 53332555817045) (lf 109960827043856) (lf 16040583343))) (node (node (lf 11208351879) (lf 140200686117047) (lf 132506789404901) (lf 117661971955796)) (node (lf 10256632912558071889926) (lf 44535120453701) (lf 2072757) (lf 10256632912558071889926)) (node (lf 125906229469349) (lf 132505178579145) (lf 3309875) (lf 125906229469349)) (node (lf 132504104607919) (lf 53332690001999) (lf 125354526933016) (lf 132504104607919))) (node (node (lf 79790579942186610048679940) (lf 35738289143840) (lf 8389533805) (lf 138553498501216)) (node (lf 1253401) (lf 1695949) (lf 1153060608667254972) (lf 1253401)) (node (lf 819750800968704134) (lf 990910679573102740) (lf 3342663) (lf 819750800968704134)) (node (lf 846777897163456660) (lf 17114603743) (lf 2064508) (lf 846777897163456660))) (node (node (lf 9664831620) (lf 55531042054213) (lf 140203907735783) (lf 9664831620)) (node (lf 14966595739) (lf 5436465223) (lf 141304358904001) (lf 14966595739)) (node (lf 1532079) (lf 119311441764505) (lf 3162467) (lf 1532079)) (node (lf 101717107974313) (lf 9445746397716005191888) (lf 125356405981236) (lf 101717107974313)))) (node (node (node (lf 11074183301) (lf 139101174472891) (lf 61029808136231) (lf 126456722931776)) (node (lf 117110136316053) (lf 56630687883271) (lf 9445818464107210014896) (lf 117110136316053)) (node (lf 106113677861009) (lf 62128917192781) (lf 3277079) (lf 106113677861009)) (node (lf 4362477609) (lf 68725987057741) (lf 126453501706256) (lf 4362477609))) (node (node (lf 13356032135) (lf 12819325111) (lf 132506789404841) (lf 131955623329876)) (node (lf 118207768879251) (lf 43985364631560) (lf 8523849851) (lf 118207768879251)) (node (lf 30239321546759) (lf 123709085524113) (lf 3309887) (lf 30239321546759)) (node (lf 132504104607889) (lf 69825364418639) (lf 139648178307096) (lf 132504104607889))) (node (node (lf 92919001325703) (lf 141300197744829) (lf 132507057823949) (lf 138553766936676)) (node (lf 2147688456) (lf 5436448837) (lf 69827176546366) (lf 2147688456)) (node (lf 26940786663461) (lf 51682885648406) (lf 3260747) (lf 26940786663461)) (node (lf 34638307581975) (lf 140202699579599) (lf 105564391079976) (lf 34638307581975))) (node (node (lf 927837190414786694) (lf 55531042021381) (lf 140203773452495) (lf 927837190414786694)) (node (lf 999887088542466190) (lf 7449731143) (lf 141304224555201) (lf 999887088542466190)) (node (lf 892977) (lf 123709622493385) (lf 3285391) (lf 892977)) (node (lf 101717107875993) (lf 9445746397715736690848) (lf 139650057355316) (lf 101717107875993))))) (node (node (node (node (lf 141838207991812) (lf 864792845495992488) (lf 59930162520133) (lf 123157516910646)) (node (lf 1204243) (lf 125907840344261) (lf 1144046262788145326) (lf 1204243)) (node (lf 53330676293657) (lf 16040730831) (lf 3187075) (lf 53330676293657)) (node (lf 11879702695) (lf 1008925627905638552) (lf 3219847) (lf 11879702695))) (node (node (lf 4764803079) (lf 174826644299830) (lf 131407143297191) (lf 117661166649416)) (node (lf 30238247673875) (lf 127008023109831) (lf 1007667) (lf 30238247673875)) (node (lf 6778331173) (lf 101553310987325458780586000) (lf 3326241) (lf 6778331173)) (node (lf 35737416572945) (lf 123709890928845) (lf 92369177608216) (lf 35737416572945))) (node (node (lf 40134925950983) (lf 17114325175) (lf 132506789159081) (lf 126458199326806)) (node (lf 118207768879239) (lf 8560226109437932765320) (lf 68727732019293) (lf 118207768879239)) (node (lf 100617059377319) (lf 6107619411) (lf 3227973) (lf 100617059377319)) (node (lf 1378131176279400466) (lf 140202833862875) (lf 1638472) (lf 1378131176279400466))) (node (node (lf 110511187370117) (lf 9445602264933595545776) (lf 138554371768524) (lf 138554572243056)) (node (lf 7969822190145161576596) (lf 14027432133) (lf 140754602934462) (lf 7969822190145161576596)) (node (lf 26391030824968) (lf 999917878962077846) (lf 3293521) (lf 26391030824968)) (node (lf 101717107859607) (lf 53332690051105) (lf 125355600674856) (lf 101717107859607)))) (node (node (node (lf 2483101701) (lf 104466222637210) (lf 59380406698020) (lf 138550679928886)) (node (lf 10403094675) (lf 1026937276964839556) (lf 62129789829168) (lf 10403094675)) (node (lf 1297089473536073744) (lf 16040714383) (lf 3260675) (lf 1297089473536073744)) (node (lf 11745419407) (lf 6376087635) (lf 98965710602256) (lf 11745419407))) (node (node (lf 10134560903) (lf 140200686117051) (lf 127558852591782) (lf 131954818023496)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 67076786634802) (lf 47832447000599)) (node (lf 3557072901) (lf 132505178595529) (lf 3309863) (lf 3557072901)) (node (lf 106114751783081) (lf 1826911) (lf 116558433779736) (lf 106114751783081))) (node (node (lf 40133852274697) (lf 35738356162593) (lf 68727060930661) (lf 125359358771296)) (node (lf 12282159239) (lf 647245) (lf 68727664902204) (lf 12282159239)) (node (lf 127005875314855) (lf 6174711890) (lf 3211591) (lf 127005875314855)) (node (lf 3557179428) (lf 15101321431) (lf 1867876) (lf 3557179428))) (node (node (lf 110512261177481) (lf 9445602263833815416992) (lf 69826572574799) (lf 110512261177481)) (node (lf 18925436955) (lf 15906480325) (lf 141304359002337) (lf 18925436955)) (node (lf 8560118005452542083208) (lf 122060220711062) (lf 3342685) (lf 8560118005452542083208)) (node (lf 101167352037526) (lf 53332622835744) (lf 105565196386356) (lf 101167352037526)))) (node (node (node (lf 10000343173) (lf 8389140541) (lf 1892455) (lf 117660629778496)) (node (lf 117110136283283) (lf 56630687899719) (lf 141303419347177) (lf 117110136283283)) (node (lf 12953329809) (lf 62128917192783) (lf 3178761) (lf 12953329809)) (node (lf 16040452239) (lf 68725718605909) (lf 116557896908816) (lf 16040452239))) (node (node (lf 13355835527) (lf 12953575599) (lf 128108608659657) (lf 123159530176596)) (node (lf 10256777044238822162438) (lf 40136939708425) (lf 1876181) (lf 10256777044238822162438)) (node (lf 125905424130181) (lf 132506252353741) (lf 3326259) (lf 125905424130181)) (node (lf 106114751733905) (lf 69825498701911) (lf 126454038577176) (lf 106114751733905))) (node (node (lf 79791760533807327459983364) (lf 35738289045536) (lf 68726792429645) (lf 139653010145376)) (node (lf 18143619768329) (lf 1794255) (lf 2089087) (lf 18143619768329)) (node (lf 1035923583082487942) (lf 1761367) (lf 3162443) (lf 1035923583082487942)) (node (lf 1499191) (lf 140202699612375) (lf 2080894) (lf 1499191))) (node (node (lf 11745239183) (lf 46734143692805) (lf 132507192058031) (lf 11745239183)) (node (lf 12819112087) (lf 6376005711) (lf 141304358772929) (lf 12819112087)) (node (lf 1523886) (lf 123709622509769) (lf 3309923) (lf 1523886)) (node (lf 101717107974297) (lf 8302034753247350751392) (lf 126455917625396) (lf 101717107974297)))) (node (node (node (lf 13221798021) (lf 139101174472885) (lf 60480052543558) (lf 131954281152576)) (node (lf 117110136283269) (lf 12027736546106405347334) (lf 9445818464107209818288) (lf 117110136283269)) (node (lf 123708011454617) (lf 62128917192777) (lf 3326235) (lf 123708011454617)) (node (lf 3288670225) (lf 68725718556749) (lf 131951059927056) (lf 3288670225))) (node (node (lf 1122313) (lf 140200551866551) (lf 128108608430249) (lf 138552693194836)) (node (lf 10268893319) (lf 43985364615176) (lf 8389615707) (lf 10268893319)) (node (lf 56628540153895) (lf 132506252353681) (lf 3326271) (lf 56628540153895)) (node (lf 1080961229026295952) (lf 12913153249393756520526) (lf 1376296) (lf 1080961229026295952))) (node (node (lf 110511187370119) (lf 106115557105825) (lf 139104396091597) (lf 139653278580836)) (node (lf 88520954929301) (lf 6241787981) (lf 69827176415294) (lf 88520954929301)) (node (lf 22542605918217) (lf 47834259308566) (lf 3293515) (lf 22542605918217)) (node (lf 34088551858214) (lf 14967038159) (lf 109962437656616) (lf 34088551858214))) (node (node (lf 44533509529617) (lf 11953868503918762827780) (lf 140203773452463) (lf 44533509529617)) (node (lf 999903581619536014) (lf 7449862223) (lf 141303419248833) (lf 999903581619536014)) (node (lf 499749) (lf 123709622493337) (lf 3309935) (lf 499749)) (node (lf 106115288703145) (lf 9445746396616225063072) (lf 105565330604086) (lf 106115288703145))))) (node (node (node (node (lf 1106053) (lf 833265998702641304) (lf 55531981545509) (lf 125356540198966)) (node (lf 3422740499) (lf 117111478853765) (lf 1974385) (lf 3422740499)) (node (lf 53330676293649) (lf 16040714439) (lf 3195139) (lf 53330676293649)) (node (lf 11879702671) (lf 1008925627771322520) (lf 3309947) (lf 11879702671))) (node (node (lf 2617434119) (lf 174830805049398) (lf 130857454854342) (lf 123158724870216)) (node (lf 47830433718291) (lf 118211393151111) (lf 811091) (lf 47830433718291)) (node (lf 29139809902597) (lf 101553901283135817486237712) (lf 3162407) (lf 29139809902597)) (node (lf 62126769446953) (lf 139103322218709) (lf 98966247473176) (lf 62126769446953))) (node (node (lf 22541666164741) (lf 17114325167) (lf 1080992019110461608) (lf 131955757547606)) (node (lf 118209782161559) (lf 8560262138234951729288) (lf 68727731888189) (lf 118209782161559)) (node (lf 96218610196615) (lf 5839151123) (lf 3260741) (lf 96218610196615)) (node (lf 1482805) (lf 15101321435) (lf 1736788) (lf 1482805))) (node (node (lf 110512261111941) (lf 9445602264933595545760) (lf 1957999) (lf 139654083887216)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 1153061708313116862) (lf 7969822186296669536392)) (node (lf 97318121808009) (lf 122060287959190) (lf 3178845) (lf 97318121808009)) (node (lf 855785096552431766) (lf 53332689952801) (lf 138549740404776) (lf 855785096552431766)))) (node (node (node (lf 4630585349) (lf 1548349) (lf 55531914428452) (lf 139650191573046)) (node (lf 10403111059) (lf 1630279) (lf 62129789599792) (lf 10403111059)) (node (lf 10805780625) (lf 1712209) (lf 3293443) (lf 10805780625)) (node (lf 16040452263) (lf 122060556427418) (lf 100065222246416) (lf 16040452263))) (node (node (lf 11208302727) (lf 106115691372719) (lf 1071984270166769830) (lf 138551887888456)) (node (lf 47832446984211) (lf 1035945575865442438) (lf 2072805) (lf 47832446984211)) (node (lf 6778429477) (lf 132506252353743) (lf 3326247) (lf 6778429477)) (node (lf 132503030849705) (lf 53332690034775) (lf 117657945423896) (lf 132503030849705))) (node (node (lf 40134926016521) (lf 35738221944865) (lf 7584194661) (lf 126458870415456)) (node (lf 14429642887) (lf 745551) (lf 68727664771132) (lf 14429642887)) (node (lf 127005875364007) (lf 5704925252) (lf 3227975) (lf 127005875364007)) (node (lf 4026966052) (lf 140202833862863) (lf 1884262) (lf 4026966052))) (node (node (lf 110512261243017) (lf 1613893) (lf 1648379043718676558) (lf 110512261243017)) (node (lf 14698373275) (lf 8707854109071898083468) (lf 141304359002305) (lf 14698373275)) (node (lf 8560118009301034123400) (lf 123709622509781) (lf 3211615) (lf 8560118009301034123400)) (node (lf 104465886920854) (lf 53332488618016) (lf 109963242962996) (lf 104465886920854)))) (node (node (node (lf 11074084997) (lf 8389107765) (lf 61029808365639) (lf 123158187999296)) (node (lf 99516071190661) (lf 47833655336967) (lf 132507057660081) (lf 99516071190661)) (node (lf 15100813457) (lf 53331750395977) (lf 3211529) (lf 15100813457)) (node (lf 8781505959783715618958) (lf 53332555767885) (lf 117657408552976) (lf 8781505959783715618958))) (node (node (lf 11208417415) (lf 140200686117039) (lf 128108608659625) (lf 125358553464916)) (node (lf 10268893331) (lf 44535120437257) (lf 1876149) (lf 10268893331)) (node (lf 98967322140804) (lf 132505178579089) (lf 3162431) (lf 98967322140804)) (node (lf 132504104607913) (lf 69825498701903) (lf 131951596797976) (lf 132504104607913))) (node (node (lf 79791760605864921497911300) (lf 35738154827808) (lf 8389501029) (lf 126459138850916)) (node (lf 2147688470) (lf 14631420108) (lf 69827243532351) (lf 2147688470)) (node (lf 1035927981531652230) (lf 52232641372183) (lf 3195211) (lf 1035927981531652230)) (node (lf 34638307680279) (lf 14967070935) (lf 98967321215016) (lf 34638307680279))) (node (node (lf 13892722831) (lf 55531042086981) (lf 140203907735759) (lf 13892722831)) (node (lf 14966595735) (lf 7449747535) (lf 141304224686305) (lf 14966595735)) (node (lf 401445) (lf 123709622509721) (lf 3342691) (lf 401445)) (node (lf 106115288719529) (lf 9445746397716005191840) (lf 131953475846196) (lf 106115288719529)))) (node (node (node (lf 1105927) (lf 138551351550138) (lf 60480052543526) (lf 138551351017536)) (node (lf 810731505810817156) (lf 118211393167559) (lf 9445818464106941382832) (lf 810731505810817156)) (node (lf 123708011454609) (lf 53331750363153) (lf 3211553) (lf 123708011454609)) (node (lf 7583703081) (lf 12839492374438441861196) (lf 138548129792016) (lf 7583703081))) (node (node (lf 40133315338247) (lf 17114325179) (lf 132506789388489) (lf 139652204838996)) (node (lf 12282175639) (lf 114912455598217) (lf 8523833435) (lf 12282175639)) (node (lf 56627600613383) (lf 5839167571) (lf 3350935) (lf 56627600613383)) (node (lf 3691421747) (lf 12913288357932669026382) (lf 1474612) (lf 3691421747))) (node (node (lf 110512261111943) (lf 141300197728433) (lf 139104127590605) (lf 131956831289446)) (node (lf 119307280490633) (lf 6241755205) (lf 69826371108926) (lf 119307280490633)) (node (lf 26391030841380) (lf 51682885550102) (lf 3342667) (lf 26391030841380)) (node (lf 34088551858198) (lf 17114587351) (lf 116559507521576) (lf 34088551858198))) (node (node (lf 2951695233922430500872) (lf 11953940561512800755716) (lf 131407143362735) (lf 2951695233922430500872)) (node (lf 1318945) (lf 6375989263) (lf 1157564759124345056) (lf 1318945)) (node (lf 892965) (lf 119311307448473) (lf 3342703) (lf 892965)) (node (lf 106115288703129) (lf 6913040483) (lf 109963377180726) (lf 106115288703129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd62335c29506b1 0x1372336c2990766 0xcfc1ad466f8976 0x8b411b81748ce3) (w 0x19ce25184dc845b 0xd8a33ac1bf0395 0xa541af467787b6 0x19ee25281de8cf3)) (q (w 0x19f61e883c705ad 0xd3233fc1bf03bd 0x3041b34681867e 0x1a1625d84ce8d07) (w 0x2de05b80bd0015 0x1a1e32981190c3d 0x176a344c11301d1 0x5d2345c20103fe))) (q (q (w 0x3a2115c22b046a 0x1a3610182358222 0xfda347c5850aad 0x5d2348c3d309ea) (w 0xf7c1b34693848e 0x178c34686168d2b 0x79a346c0e90226 0x129c2074697848a)) (q (w 0x1a6e12281ea8d33 0x176c30884430c31 0x176c0fd85fc8d3b 0x7e410185d88d3f) (w 0x7dc2d5469f8d3e 0x1a8634f85a90b4a 0x1a8e310869b0bf9 0x1362352c2a106d1)))) (q (q (q (w 0x6fc0e646a78976 0x1aae1e683668d53 0x16aa356c4a309b1 0x1abe34585a503fa) (w 0x1ac630883810c2d 0x1ace31883810ca9 0xdaa35ac4bb09b5 0x88c26e436b8546)) (q (w 0x16fc04d85c68d6f 0x1aee10185bc8d73 0xa0c1a946bd8b86 0x1b0619c83fc8d7f) (w 0x172a361c22104a9 0x134a362c5c50702 0x80c2eb445988b2 0x992345c68b0bda))) (q (q (w 0xa8c00546c7836e 0x1b2e11081ea8d93 0x444366c23904d5 0x1b460a581e68d9f) (w 0xcfc1a746d38462 0x1b5e11c80fc8dab 0x17aa341c3df0d05 0x176236cc5d703f6)) (q (w 0x1b6636c820103ea 0x1b6e2de81fb0b81 0x1b7616382e50591 0x7aa36fc14503cd) (w 0x4742f646e18462 0x6dc0b846e38be2 0x1b9e22584d28dcb 0x3e2374c3cd06c9))))) (q (q (q (q (w 0x44407040f9811a 0x1bb61d483f28dd7 0x137a377c4ab069d 0xf4c36b46f188d2) (w 0x2e400546d78232 0x1ac07446f38186 0x1bd611181dc80d7 0x72a37bc1ab04ad)) (q (w 0x1a3c2bc46f98956 0x1bee237857985a2 0x142ac85810a11 0x6fc0e446fd85a2) (w 0x1c062c085588dff 0xd62381c4a10819 0x6fc0ee4705876a 0x144628985108e0f))) (q (q (w 0xd2c289c4a70815 0x1c2e094815e8e13 0x132a386c33f06b1 0x4a4207470f8976) (w 0x186413986108e23 0x181c226860a8e27 0x1c5e18e83ee8e2b 0x1332232c4650931)) (q (w 0xc8c1f6449988a6 0x1c6e139834a8e33 0x142628585090009 0x142e0e684ab0699) (w 0x1c762f782730be5 0x35a38fc213099d 0x9cc2ff47218146 0xb8426547238c0e)))) (q (q (q (w 0x1c9e18e82ba8e4b 0x12940e5472980a2 0x1c7e38f82130e57 0x1cb61a684a30995) (w 0x5d22acc55905a1 0x128c267472f8432 0x1cce13982b88e63 0x164a39ac6ef0399)) (q (w 0x170a39bc31d0646 0x129426e4739820a 0x141428180048e77 0x1416051835e8a07) (w 0x13a239ec3ad07d5 0x8fc274473f848a 0x17f40a685da8e83 0x23604680fa8e87))) (q (q (w 0x3ee22982170999 0x1a3e168868f0add 0x63403d43c18782 0x63603780ea80f7) (w 0x10321fac3cd07e9 0x126a3a2c1cd0952 0x58a24dc49f05d2 0x129c20e474780a2)) (q (w 0x1cba3a5c35d0e93 0x1d3613582670362 0x13623a7c3210575 0xf0c1b1475188d2) (w 0x1d561e584e48ea7 0xf4c27247578466 0x1c4e389834e8eb3 0x150a3adc3ff083d)))))) (q (q (q (q (q (w 0x28c35145438b0a 0x1d7609081d28d47 0x12121d5c3ab07e5 0x129c210475f860e) (w 0x1d8e0d9826a8ec3 0x1d961d4833107f9 0xd3a3b3c22b04cd 0xfea3b4c33f0e3a)) (q (w 0xf241fd476b879a 0x1134266476d865e 0x1dc605181ec8edf 0x1dce074801501c9) (w 0x13c3bac3210579 0x8ac0c2826a8eef 0x1d40cb47798e5e 0x1cbc3bc822b0362))) (q (q (w 0x8bc0ba41978ece 0x1dee13387798452 0x1a123bec4670839 0x8a40ba477f8722) (w 0x1e0e11981e88f03 0x74a3c2c36f06cd 0x1d5a3c3c015002e 0xa541ae475789ea)) (q (w 0x112621884488f13 0x1cba288c5110009 0xc84248478b8366 0x9ac117872e8f1b) (w 0x63c0f4478f84da 0x7b2121c24309c6 0xd9a3c8c1eb0316 0x8840f347938796)))) (q (q (q (w 0x1e5e26f87958272 0x1d723ccc4690919 0x119c274475d841e 0x1e760c281e68f37) (w 0x7aa3cfc3ff0841 0x8ac13547a18466 0x86c0ba47a38232 0x8bc3ce826a8f4b)) (q (w 0x1e9e11881e68f3b 0x9fc16887010a89 0x1ea605f869a8e03 0x1e3e3c7878b0ef5) (w 0x1eae0ba823f09c9 0x1eb631782730cb5 0x1e8203dc03300f5 0x7d43d447af83e2))) (q (q (w 0x33606686d28f63 0x1d9a351c0ad0d45 0x4540cb46d3822a 0x143e2878004832f) (w 0x12283c5070009 0x14c40e240058a1a 0x14c629981c48a1b 0xb420e2c5350389)) (q (w 0x155c16845338aaa 0x15562ad82d08a6b 0xb422abc55d05a1 0x15dc20042d18abe) (w 0x15762ba84008ab7 0x1302200c5730801 0x161c260455f8b12 0x14de2c185368983))))) (q (q (q (q (w 0x152a293c5830a4d 0x160c299454b8b06 0x10062c184008a67 0x14d2283c5850a0d) (w 0x160429545358b0a 0x15162c085448a57 0x14322a7c5810a9d 0x15ec2a3450d8b02)) (q (w 0x162bd80048a8f 0x148a2aac57b0aa9 0x15c42a845238ae2 0x15962b885648aa3) (w 0x155a287c5710a1d 0x14fc29e45578ae2 0x147629f851c8a7b 0x1462297c53f0a5d))) (q (q (w 0x14fc29245198a7e 0x71629f81c48a4b 0x732066c1f70199 0x4a43a2453f8952) (w 0x15ce143800a8ae3 0xb2a2bac2130ba5 0xa2621f83390512 0x1d6a2bbc14d0859)) (q (w 0x2a2bdc4690f2e 0xb222c0c0930132 0x10322c1c339088a 0xa5c284458582f6) (w 0x161e1ad835f068e 0x162632e82730c61 0x13923a2c32f07e5 0x1ece1ef87978472)))) (q (q (q (w 0x9b413381b10f01 0x1ed6117826a8f03 0x1e063c087a50362 0x132a38bc1050e2d) (w 0x1bf23dbc40d0942 0xfba3dcc3430682 0xeb41b647bb8636 0x1bbe37781ca8f7b)) (q (w 0x5d23dfc72b099d 0x29428441b18362 0x1f0e11082628f83 0xc6e18a831b05a1) (w 0x2d23adc13d0eb5 0x95a05ac0050a36 0x70c0ef47c5834e 0x1f2606886e08f8f))) (q (q (w 0x101425647cb83e2 0xe4c1d883ea880b 0x1f3e0a1815e8f9b 0xf7c27247d1880e) (w 0x8c411c860e8fa7 0x77e25581de8fab 0x1eea3ebc7b9069d 0x13bc3d947bb872e)) (q (w 0x1f6e09e84208fb3 0xd9a3eec29f0ced 0x4ec28847df8146 0x9cc15e47e183c6) (w 0x13bc27242bd80a2 0x1f9629e82248fc7 0x7aa3f3c1f104c5 0x8c43f347e983e2))))))) (q (q (q (q (q (q (w 0x1fae17e848a8fcf 0x36a3e0c0a90f81 0x13bc3cb47ed80a2 0x33e067836a8fdf) (w 0x1cb21b5c39907dd 0x1fce1cc87f1889a 0x1fde2e987f58b9a 0x95a3fcc12502bd)) (q (w 0xf741b247fb842a 0x1ffe25985d28ffb 0x13922b1c5350ac5 0x9cc2e24801848a) (w 0x201611582689007 0xb5a403c2a106c5 0x12c06d4809853e 0x20361b883669017))) (q (q (w 0x36a407c4eb09c1 0x8cc2724811808e 0x12a4210481389e6 0x12cc25c863c902b) (w 0x20661ff84ac902f 0x1c2240dc17909a1 0x108222ac45504ee 0xffc20647098052)) (q (w 0xd4413b87b8903b 0xbf420e481f869a 0x208e10e85d29043 0x1f4a384c0270e11) (w 0x18842fe8825848a 0x20a61ef8668904f 0x1832415c22103b9 0x13bc30e482d8966)))) (q (q (q (w 0x13e4333482f89d6 0x19a2417c82f0c42 0x20bc332861f09e6 0x102e171840a905f) (w 0x1f4a418c2a1084d 0x14415d483389d6 0x104622b8410906b 0xedc1f682f709b1)) (q (w 0x115c0bc84cc906f 0x1c0e0bb84570e06 0x140240dc17b1035 0x20e627284e908e6) (w 0x2a41dc3710d49 0x4e40b1409d813a 0x20fe25c85c6907b 0x20fc420c3990ffd))) (q (q (w 0x211611084dc9087 0x28c14783ad06c9 0x21260c184ce908f 0xd34251884b8996) (w 0x210c41f87ff109b 0x213e2bf846e9087 0x133a428c39907d5 0x53c2144853897a)) (q (w 0x5d242bc47510ab 0x13cc3cb423b8476 0x6ec08a82688f2f 0x1d6c17d842090b3) (w 0x126a3adc13d07fe 0x201a42dc43908e6 0xa84164485d86e2 0x217e17a83ea8593))))) (q (q (q (q (w 0x139427081930f55 0xedc1d8855890c3 0x218e23384de8763 0x21961eb83dd05ad) (w 0x1cba433c0d10d35 0x1b4c0cb874d0326 0x6cc0ba4197822a 0x21a618f83ec8e9b)) (q (w 0x21ae051828f06d9 0xd92436c3990c19 0xa34163486f8542 0x25404e428d8dba) (w 0x13840c98482812b 0xb4161409d89ca 0xd9405181e28327 0x119623b846490e3))) (q (q (w 0x95a42fc85f07dd 0xf541b141a18342 0x21d613d835090e7 0x2ca43bc2130999) (w 0xfea002c0050a36 0x146e1e880b38656 0x3a4048805d0015 0x25c075487981ca)) (q (w 0x6f4136487b80ca 0x1e943a687b490fb 0xd4243fc77b0436 0x304355488184e6) (w 0x31c1b346ab86ee 0x221627784e29107 0xfb243fc4f910fd 0xc8c1f74887863a)))) (q (q (q (w 0x11ac149841c9113 0x222e11682668527 0x9fa446c2950571 0x19aa447c5030a82) (w 0x28c0f381390ec2 0xa5433786790442 0x11b623684d89123 0x224e05380ab0a21)) (q (w 0x161e2ac82d10b0e 0x1e023a7c04d0e9d 0x206c12b4781823e 0xce41fd4895842a) (w 0xe341a6489786ea 0x2b41ae438d8712 0x226e23c84e69133 0x2276273819501f9))) (q (q (w 0x227e19c837507e5 0x13dc19ec33d07f1 0x228e23984e09143 0xb5a452c3730d05) (w 0x6dc36748a7865e 0x22ae08880e49153 0x139a456c06f01cd 0xe41b348af87a6)) (q (w 0x84c33a48b186c6 0x22d611582629167 0x22de27d811d07ed 0xa22067c3cd019d) (w 0xf0c1c7428980ca 0x22ee11182509173 0x126245ec11d07f5 0x69c2474499842a)))))) (q (q (q (q (q (w 0xcb6196849e917f 0xd8a24fc1210825 0xf5c1b348c1855a 0x231602e80e89187) (w 0x9140f748c78186 0x232e18783f89193 0x79a466c1f910fd 0x5340f64845908a)) (q (w 0x234603780e8919f 0x4641fc48d38702 0x108409c88c891ab 0xb4c197846491af) (w 0x25c005446589e2 0x62424248d98122 0x236e0d68174890b 0xb4246ec33f06b9))) (q (q (w 0x10ba46fc2e30712 0x3541f6442f88e6 0x1eca471c2bb11c3 0x22c04648e589ea) (w 0x22e61d188b8811b 0x239e195833105ad 0x7e4474c0bf03cd 0x540b4407b80f6)) (q (w 0x85c26748eb8036 0x704009800491db 0x23be0e581cf037e 0x13422bbc4370aed) (w 0xc3424148f182fe 0xac1ae4195832a 0xa72186c0b103c2 0x1ab41ad48f385e6)))) (q (q (q (w 0xc9c2b2857c91eb 0xb7426c883708de 0xed408283ed07d6 0x15960888266864f) (w 0x139a41bc47309c5 0x1a0247bc467075a 0x44445a48f98732 0x1cbc1168762916b)) (q (w 0x16c07047639116 0x11dc19648fb8186 0x1b061c086c0865b 0x63247ec20f0dcd) (w 0x1bc1c1418d8702 0xc6a47fc0e501c2 0x159218dc0570a32 0xf4c1fb45658406))) (q (q (w 0xc0c1fe49018226 0xce41bd83fc8607 0x241618783ec9207 0x241e101806301d5) (w 0x33a484c0bb0d49 0x13ac41b40cf86ea 0x24261bc8908906f 0x23ea144c3810511)) (q (w 0xe7422a48fb83f6 0x1e3e0f8878e88ab 0x1e023b1c4f30ec5 0x68c3fd478189f6) (w 0x243609486a89217 0x243e1c9839705a1 0x75c288855b0959 0x19bc14b8295015e))))) (q (q (q (q (w 0x1382488c35906b6 0x13c419e491389da 0x245609e81e0867b 0xd72176c2ed09a5) (w 0xd1e14a8347014e 0x107248bc05b0015 0x2b406c441d852a 0x1fa611887e89233)) (q (w 0x246e1d183a905ad 0x19a248ec4a70699 0x17e42dc860d0f62 0x2400380a0923f) (w 0x29c14c86fc8013 0xefa490c67106b2 0x7821dfc5350ade 0xd2a2b7c0af0386))) (q (q (w 0x23fa491c39d0e4a 0xbd415d49258402 0x392386c2910e1a 0x3aa493c0bb0122) (w 0x9aa075c37d023a 0xf6416b492991b6 0x63e0c7816887b3 0x382495c47d09d1)) (q (w 0xc7c316492d817a 0xc0c1fb492f8646 0x24c61cc83e88607 0x79a499c3cb06d9) (w 0x11b249ac23103ee 0xf3c1fc446d8946 0x8e43ac432b8656 0x122c0bd848e8eb3)))) (q (q (q (w 0x68608081a0926f 0xde01b803b06c9 0x24e6016803106c9 0x1d4a49dc44f0819) (w 0xee426c47538542 0x19ec26d493d897e 0x24fe2a9829c8cf7 0x20024a0c279069d)) (q (w 0x7ec306494389da 0x10d441849458b72 0x189618e8624928f 0x15c28ac5030a29) (w 0x252e1dd84de9293 0x95a4a6c31d091d 0x12a420f494f8336 0xbb24a8c13d03c2))) (q (q (w 0x5c0b542eb85d6 0x7d43c8401782de 0x1e460ff887a85db 0xd624a9c273069d) (w 0x7224aac3bb0522 0xebc2ac4957825e 0x9c437e49598766 0x2641bf835292b7)) (q (w 0xc4155495d850e 0x2586219842892bf 0x258e2ac854f0539 0x7724b2c0c703d9) (w 0x4f40b14967827a 0x259e0df896692d3 0x22224b5c0b10df9 0x26407548898206)))))))) (q (q (q (q (q (q (q (w 0x3ae288893e8133 0x14160f7828f0a09 0x24fe0f084ab1131 0xd7226bc4d70959) (w 0x1cec0ee496d800a 0x2b40ef889892df 0x255e108895683bf 0x10324b8c35703c5)) (q (w 0x3824b9c17d0306 0x205437a49758182 0x145402a46f5827a 0x205608282548a2b) (w 0xd924bbc0c703cd 0x1440b249798182 0x1bd44b8896e92f7 0xab24b8c13d0446))) (q (q (w 0xe6438f497d8076 0x260625d84cc92ff 0xc7414a88e306bd 0x14b6287852c91c7) (w 0x220201ac0350559 0xed444849838732 0x26160e080b49123 0x5924c3c41b02c1)) (q (w 0x262e09289898336 0x362194c5630651 0x9ec2074563814e 0xa6c3cf412b8256) (w 0xdd41fa413f827e 0xbcc236835887eb 0xb44292810c88db 0x263602880d88f3f)))) (q (q (q (w 0x19c24c7c1a704a1 0xe242654991815a 0x7cc0f54993897a 0x8540d18250932b) (w 0x15542b5839e932f 0x15524ccc3bb0aab 0xe5c1f7499b85be 0x94011893e933b)) (q (w 0x3b4044493f815a 0xb4428e85110386 0xb7616e8490933f 0x268617a82f90571) (w 0x1e124d1c44d0915 0xcfc49149a581a2 0x269e10786749247 0x107a4d4c4f50d9d))) (q (q (w 0x107e23487510942 0x7224d5c04f0575 0x6fc128870702b6 0x1c1e1bc88ac82b7) (w 0x4a4139853f0e21 0xb0e18782c28a7f 0x1a62388c1830921 0xbec247469984e6)) (q (w 0x1534479829d115b 0xd6405380ab0a0e 0x3624d6c33f0ce2 0x58a4d7c0410156) (w 0x26c614e80250056 0xb442a6889306ba 0xbd424749b38a6a 0xe344d989b585fa))))) (q (q (q (q (w 0xd341a782df135a 0x1f4425649ad867e 0x14d42978087097e 0x26c42a685530a0e) (w 0x11b445647d18052 0x250a236c3590fa2 0x23cc45649b787a6 0xa428885531362)) (q (w 0x2bc19f867106b2 0x13b427248ad8ce2 0x144414d835c9373 0x102c1a549bb9126) (w 0x23242ea440b84ee 0xe2c25649bd8b82 0x143c2b68531073e 0xbe42aa49bf9376))) (q (q (w 0x29c338835d071a 0xd3416f81c7137e 0xffc19f834f04f6 0xa6441049bf827e) (w 0xcfc4dd82d11242 0x26ee22b881c9043 0x20842b187f902ba 0x57609f83ff072a)) (q (w 0x9ec1a682df137e 0x1a9a4dfc33f069e 0x40402b49c185f6 0x66c4df85ce80af) (w 0xe342b6839e937f 0xb7c1ae83591126 0x270e19f834d069e 0xb1c16283390709)))) (q (q (q (w 0x271414789c2938b 0x9bc06983550692 0x271e21c833f069e 0x26c44e4c2cf073d) (w 0x154c2b689c31363 0x271c01e80d91126 0xcfc1a6834f05be 0x14a40a149c7882a)) (q (w 0x3640b180ab0a0e 0x1fea4e5c27b0ac6 0x2714147835d01aa 0x10e44e389cb007a) (w 0x9bc06983550692 0xcfc1a7827b04e6 0x15b44d847fb882a 0xbe44d949b18aa6))) (q (q (w 0x26c44498671071a 0xd341a782df1386 0x101c0af49b1867e 0x14c42638139095a) (w 0x199c28782571192 0x1a9c05380d5138f 0xd3417c82fb0ce2 0x182c19f834f04f6)) (q (w 0xeec4e349cd8082 0xd741ac80a701aa 0xe5402089b3139a 0x26b430589b11396) (w 0xd3416f81c70ff6 0xcfc1a7827b04e6 0x1fee4df819b082a 0x1fec19f8803069d)))))) (q (q (q (q (q (w 0x12841ff83268ff7 0x205412b8973044e 0x12c139819b020a 0x29c283853901b6) (w 0x9ec08280d70156 0x243a193c33f069e 0xc9c0d389ad0cda 0xd3408280d71126)) (q (w 0xcfc1a7827b04e6 0x19b617c8532864f 0x159c1cf815d1365 0x9cc1a682df0cda) (w 0xc9c19f834f04f6 0xd740cd82f9071a 0xc9c3fd80a30ce2 0x139a0aec5bd067e))) (q (q (w 0x214a193c24509e2 0x115c26647fb872a 0x4f42b786fc9007 0x9ec49f8963102b) (w 0x24641c682df04e6 0x226417c834d069e 0x214e0568671067e 0x20f20aec15d0b7a)) (q (w 0x1f9c11881e70332 0x183430f81f11046 0x20f606d80ff0966 0xcec0dd84470589) (w 0x167c3d688230fce 0x194c30686870c3e 0x20f401e804b0966 0xd3c1c9839504de)))) (q (q (q (w 0x28c0ae8403069a 0xd6420a828f0ce2 0x1ebc2e14447867e 0x208241ec5d50b82) (w 0xffc095840b088e 0x19c405580a7067e 0x18343f4861e888f 0x1fa4353883c8fd3)) (q (w 0x3ac17d84b3135b 0x5741a7827304f6 0x29c051833f06b2 0x111e22386710156) (w 0x1e7a4d8c14302c1 0x35c02582f907ca 0x2084053856306ba 0x111c0ae834d071a))) (q (q (w 0xffc205812b027e 0x19b42b34563867e 0xb7c1c6839f1386 0x19b619f834d069e) (w 0xecc06b8893121d 0x1e7e19f834d07ca 0x224c288804101b1 0xd74001829c9043)) (q (w 0x14d444988210a9a 0x28c41e454d85a2 0xcfc17c83bb06ba 0xb7c139827b0a9a) (w 0xcfc1a6834f071a 0x208601581608a9b 0x57422385630a99 0x267a0aec5bd10a6))))) (q (q (q (q (w 0xe3416f827b127e 0xbe41a6834f1232 0x2b4338833f1132 0x15362b3839e888f) (w 0x158e261893d0aa9 0x158c48787e509bd 0x4e420d88c90c42 0x223c007801302c2)) (q (w 0x29c05182950532 0xd3c16f83590156 0x2b42fe833f069a 0x14c425645638ce2) (w 0x156c14885870716 0x2b4449888f0a1e 0xb7c1ac80ab014e 0x10d409c842c90a7))) (q (q (w 0x3c009861102c2 0xa3c30d885304ea 0x246630c833f06b2 0xcfc1a6834f0ac6) (w 0x187a2b1c1c70ce2 0x232431085630d4e 0x4c0b081390836 0x246414a888f001e)) (q (w 0x2b405181c70bfa 0xd6433880ab014e 0xcfc1a6834f05be 0x3c00989888ac7) (w 0x223a49fc8531233 0x24fc16f82951232 0x71c1a6834f0ac6 0x2ac053833f06b2)))) (q (q (q (w 0x50c0b145638ce2 0x158a49fc9b102ee 0xa54447456382ba 0xd6405580a710a6) (w 0x9244d6485385be 0x18340f887a69313 0xb4429789b08f4f 0xe544c4841b05f6)) (q (w 0x4c0b081390f4e 0xb7c2598853001e 0x28c0e3834d069e 0xd6433880ab015a) (w 0x158e0ae8563067e 0x223c41a82f505a1 0xd5e1ab80a71126 0x4c0b2819b0b85))) (q (q (w 0x26bc16f8357001e 0xd340ae834f071a 0x4324c4c563067e 0xf941688525033a) (w 0x92441e419d82ca 0x267c1dd819c933f 0x4c40889890492 0x28c0568357001e)) (q (w 0x26bc2b1838d02ba 0xcfc1a6834f05be 0x1440238700833b 0x6741ae80d905f2) (w 0xd341a7838d05be 0x5762b1815d067e 0x24fa0cec4c10959 0x3aa260c5070a52))))))) (q (q (q (q (q (q (w 0x78c09d82d104e2 0xbe41dc822312e2 0x58a2b1c33f06ba 0x16f2408c16102ee) (w 0xad4447415d82ba 0xad43804971801e 0xd7406c82f9001e 0x26b600780da9313)) (q (w 0xd3c1a6879f07ca 0xe344c4479f867e 0xd341a782df0ce2 0x25cc0e749b3867e) (w 0x8440e749bf8252 0x4a426481ce9387 0x26dc2fd49c78ae2 0x272e2f585f90be2))) (q (q (w 0x26c24e3c9c70b7d 0x25c444782950246 0x5e40e7485390a6 0x4a40c181ce939b) (w 0x2b442985bf0ae2 0xd6405385070a52 0xd3c16f86710156 0x16fa429c33f069a)) (q (w 0x106c4d849cf939a 0x274e10b81ce93a3 0xd3c00989cf02c9 0x57419f8853008e) (w 0x26bc1ab898890a7 0xcfc4e3834c86af 0x26be0ae88530cda 0xd3c16f838d06ad)))) (q (q (q (w 0x214c4d7833f069a 0x143e287853086af 0xeec25d892305a1 0x5742df48538772) (w 0xd3c0098165139a 0xd5e19f8357008e 0xb4449b852f13a1 0xbcc1f649af82c2)) (q (w 0xbcc47089b0938f 0x141c48785291242 0x2b413d81291126 0xd6433880ab014e) (w 0xd341cb8393069e 0xa4416848e1867e 0x2ac0538893111e 0x73c0bc8164939b))) (q (q (w 0x25c44e68013139f 0xd3c1c9839711c2 0x29c05585bf069a 0x1e7c19f867106b2) (w 0x73a0aec35702ba 0x16f21abc211025e 0x9402b48e182ba 0x224c1ae80d901ae)) (q (w 0x1f9416840578a32 0x11ba4e6c2fb0fcb 0x15442be819b08da 0x21c25683ff053a) (w 0xa449e86b7000a 0xe2c2e182cf06b2 0xb7c33888e1067e 0x200a4e8c27304f6))))) (q (q (q (q (w 0x231c0054803842a 0x17f40fa811310f6 0x252a463c085015e 0x17f40fa81eb0442) (w 0x275619f835905f6 0x76c092858502bd 0x275426c894b0942 0x231c28882d105f6)) (q (w 0x28c30b86110d62 0x9ec19f83590052 0x7d40f5458584e6 0x275627b86c0918f) (w 0x182a236c1a708d9 0x1c8c089860d13aa 0x18124ebc403118e 0x88c23689d7118e))) (q (q (w 0xbec14c894b0442 0xe4405185850aaa 0x19c419f835905be 0xa722c2c27304f6) (w 0x14442a780871032 0x12ec17d82d10ab2 0x275240cc0290d4e 0x88c23685f70226)) (q (w 0x155417d82991296 0x17c438e85ed0bf2 0x27442d188190b0a 0xd3416f839111c2) (w 0x9ec201867106b2 0x11b619f834f04e6 0xffc25680870a1d 0x1540d287ce8b0b)))) (q (q (q (w 0x14bc28c84071362 0xa740438553095a 0xd64014858501d6 0x4f40cd87f880ab) (w 0x170c02a80af01d6 0xb3c1c583590052 0x9ec33888e1067e 0x26dc2d4405584e6)) (q (w 0x161647085a28a33 0xd3c3e7c99b0699 0xce416047f9867e 0x12cc48f48c78872) (w 0x24024e8c8e11363 0x2406358862109da 0x15324ebc1130d81 0xb7c4e880af0a06))) (q (q (w 0xd3c02a827b0052 0xd64338846d069a 0x12cc329454d867e 0x276645f85f693a3) (w 0xbec14c85f5118e 0x272a4edc28f05e6 0x276c1688511015e 0x17c438e85ed0702)) (q (w 0xa416f826f0a9a 0x9ec201867106b2 0xd341a7846d00aa 0x9422a6c585067e) (w 0x276e263819b044e 0x144404384ad0b86 0xffc14c82d10a7a 0x231c33349dd8052)))))) (q (q (q (q (q (w 0x1acc2c4866313bf 0x1626139840304de 0x173a4ebc4f113ad 0x17142e88381118e) (w 0x258c17982fb117e 0x9bc19f89dd0b86 0x9ec014828f05be 0x275c2e248c784e6)) (q (w 0x268c2c489dd8ba2 0xb4417982fb0532 0xe4446380af0a22 0xd64014828f05be) (w 0x9cc13d8671067e 0x16142a685cb00aa 0xcfc1a7834d08da 0xe043c8887880ab))) (q (q (w 0x7fc08e84b30f5a 0x100c33880a313a2 0x11a445687d088db 0xd64338848f05f6) (w 0x1536139827b067e 0x17ec2c4c3c505ad 0xcec2c681a90a9a 0x17dc1fe8303061e)) (q (w 0x275427d88b70eca 0x1c742fc86e30702 0x23842d1846d0be2 0x1a42181c2490806) (w 0x172c08e85d50d8a 0xe5440c85a308db 0x19c447080550606 0xd3416f839106b2)))) (q (q (q (w 0xcfc1a7827304f6 0xa7420b84ac80ab 0xc0e167838b127a 0x15142a58569073e) (w 0x223c13f80870a82 0x152e1ac802905be 0x14ae2ac852b127d 0x14bc28880af127d)) (q (w 0xa4415a829505a2 0xa54488893e8a9b 0x14bc25d8701056a 0x261c4b1469185a2) (w 0x1a4413a800f0026 0x1f461ca86a705f6 0x206625681d91021 0x21e62ad852f127d))) (q (q (w 0x21c15a8295095a 0xa435b80050a96 0x15342a548ad86b2 0xa416f88ad0716) (w 0xcfc33885c306b2 0x15360fa81ec8a97 0x218c21548ad8272 0x76c09e861b086a)) (q (w 0x186430888ad0bfa 0xd6414780a30bda 0x5840cd8139067e 0x9d4007801302ca) (w 0xb7c3e886710a96 0x19c419f83590052 0x247c25989ca8a97 0xa444780af0fa3))))) (q (q (q (q (w 0xe2c295486385be 0x13040438879095a 0x156c1c588188983 0x2bc28882d10a57) (w 0xa4415a82950982 0xa416f833f10c6 0x185c480861e8ab7 0x218e2a685c09033)) (q (w 0x17e42f9c4af0be5 0x4e4051886290f3 0x15442ae486382c2 0xb3c1c5829d095a) (w 0x18c435989de859f 0x275c33245518cc6 0x69c2a884b30c5e 0x194421a842e8cc7))) (q (q (w 0x193431386550c9e 0x218c09e8663085f 0x4e440c81a710f2 0x3c009816502c2) (w 0xe44338855b04ea 0xcfc1ac828f04de 0x20f42f6455b8a96 0x10044ed84ac8cc7)) (q (w 0xa6404385410a6e 0xb7c380888f04fe 0xa5426045378052 0x246429b8291056a) (w 0xb7c051833f0cc6 0x58229bc3950052 0xa5409e888f0026 0xa4437e466392e2)))) (q (q (q (w 0x27742a846b384ea 0x4e42e188bf085e 0x4c17982fb02c2 0x198c359888f12c6) (w 0xe5429b80af12e2 0x9bc1c8854b0ab6 0xa3c1a6834f05be 0x19c419f83590052)) (q (w 0x10be47080550b46 0xe2c25684191021 0xb7c4478701010e 0x1e7430644198052) (w 0x14de136821d0e5e 0x14dc27d84fd0cc9 0x116229bc1ff023a 0x194c328821d09f2))) (q (q (w 0xc9222cc5370c9a 0xc960b289af0352 0x17e437189d50bed 0x116622c85f10bde) (w 0x24f42998561064a 0x5940b081990836 0xe4405184190026 0x924338802905be)) (q (w 0xcfc1ac8299052a 0x12b420b893c864b 0x25c438080870716 0xa5414c8325001e) (w 0xcfc1ac802905be 0x149c49f43258ce2 0x116220cc27f0a82 0x4c0b28199033e))))))))) (q (q (q (q (q (q (q (q (w 0x130220cc2490832 0xcfc20c82750522 0xa416f83910146 0x116625987e88833) (w 0x7e411a44c18492 0x17c42f785eb0702 0x106401e82b50982 0xcfc1ac80a3064a)) (q (w 0xbec4a543258ce2 0x76c0ec82cf12c6 0x25c4447801302c2 0xb7c01480af0cc6) (w 0x1acc288852a83b7 0x198c4b8833f04ea 0xb3e16f8029015e 0xcfc1ac832503b6))) (q (q (w 0x13ec13641db8ce2 0x26a43344325843a 0x27440ff811d064a 0xe041e988b6864b) (w 0x17c42f785f90bf6 0x4c0b28199064a 0x2bc1678971111e 0xb7c1c881db0fa2)) (q (w 0x19c419f83590052 0x4c4c3829c83b7 0x1564348854f04ea 0xd6401486a705f6) (w 0x16fa20cc671067e 0xb3c23644c1933e 0xe4405184190982 0x19c419f835905be)))) (q (q (q (w 0xb3e47081db072a 0x2bc17d86a70981 0x3c15a89710e02 0x10bc0ed8395059e) (w 0xb7c05188e10b46 0xd64014834d069e 0x15602a8671067e 0x1e820edc4af0b99)) (q (w 0x1ffc2df42cf83f2 0x1162217c3990833 0x10bc02a44598146 0x1bc202ac33f069a) (w 0x10b2236c41f0f2a 0x7d4306415182a2 0xbec24545278b72 0xa4002452b85e6))) (q (q (w 0x14de338833f06b2 0x8ea2a5c1231385 0x15460f5823b8482 0x137c25f82fb0aa9) (w 0x48c0e6455b89ba 0x14de29b81c10ac3 0x14dc2fbc1230d51 0x49c00789ce8a6f)) (q (w 0x15419f834f0a6e 0xe8c16b405591c2 0x59404085148a6f 0x155a040c1790302) (w 0x129426c853105f6 0x10cc23984268303 0x19344db865c8867 0x25cc44745158c0e))))) (q (q (q (q (w 0x145625785148a63 0x14cc2a3829104fd 0xb7c1cf85670ad6 0xa542ab855c8a67) (w 0xa6420045478522 0x151c13f87010a82 0xb7c29984c7095a 0x151c2ab819c8803)) (q (w 0x7e4072419d8522 0x15ae1c080e48a83 0x198e1ce83950ab1 0x170a348c2cd1391) (w 0xb7c44744c18982 0x157a371c34d069e 0x49c354438b8716 0x1bf617084d08abf))) (q (q (w 0xcfc35981c10339 0xe4c1cb834f033b 0x7fc0e94795867e 0x18bc18789aa8f43) (w 0xcf436083f90b3e 0xa5c0ce433d89e2 0xce0198154833b 0x1b0613882970d65)) (q (w 0x5823f4c0251041 0x1fa41ae80270042 0x20664cd834e8fd3 0x208627b84f90c2d) (w 0xb762aa82e305b9 0x170228cc5190b75 0xe2416e45bb936e 0x8cc3f142dd936a)))) (q (q (q (w 0x218e40085fc907b 0x1f8e43187d50fc5 0x17543f184ef0b85 0x152c02a85d3075a) (w 0xee41dd87f88fc7 0x1f8e3f18055076a 0x9ec46f81c10a21 0xd341a78571039a)) (q (w 0xbe44b647f98252 0x7343fc827b0382 0x1fa4094833f069e 0x2bc28147f98252) (w 0xe7c299856706ba 0x2bc044450385be 0x674057835c8113 0xed44ac87010a12))) (q (q (w 0xe3416f85030766 0xc342af834d069e 0x1f8c02a833f037e 0x25b20cec7e3121a) (w 0xcfc0e0888f0d66 0xe341a6839d0ac2 0x1fa2281c33f069e 0x140e19f85030246)) (q (w 0x140e281812713a5 0x140a2afc47312c1 0x1fe40ce805511c2 0x67602a88e1067e) (w 0x672211c13d0845 0x12cc2f8419d8bee 0x9c40845038ca6 0x158617c835d0042)))))) (q (q (q (q (q (w 0x114408802706b9 0x42b08701052e 0xd3c1c687ce8003 0x1f42013c055067e) (w 0x15447080270776 0x9143cd4027833a 0x247c2598878808b 0x1544708027076a)) (q (w 0x44c2b54027833a 0x2bc3e34297817e 0x135e0e184d70ac3 0x58414e81d906b9) (w 0x14440098275001e 0xcfc2ae84d7095a 0x3c0b041d98776 0x5862b785110026))) (q (q (w 0x1cba26bc4b30be5 0x8e436b8267030e 0x187c27a832503fe 0xcf40518665117e) (w 0xbe417a82fd06ba 0x44c1d68669077e 0x16e44cc81878ca6 0xe4416f84d70bf2)) (q (w 0xcfc1a6834f071a 0xcf62af8664864b 0x4ec1ae80251021 0x139a09dc5070162) (w 0x108423384a91056 0xc9226bc13d0846 0x15764708055033a 0x88c2b087e10ac5)))) (q (q (q (w 0x17b43f785fa8ac7 0xa7614e835c8acf 0x15ae0f881ff0b51 0x16c22f9c1ff0dd5) (w 0x172a375c1110232 0x13f43c747c7823a 0x153c09e81d88f1f 0xaec36241d982c2)) (q (w 0x7fc07080e5007a 0x1e40de47cf8f8e 0x1b5c3b186cf032e 0x172c2ea800b09ea) (w 0x28c3e780970122 0xefc17c82f506ba 0x1f1c1ce8055071a 0x56419f834d11f2))) (q (q (w 0x5742d185c303fe 0x5640ce85bf02b2 0x11c449b882e80f3 0x584133857d027a) (w 0x243c41180010aae 0xd341a783e3072e 0xecc1d781110472 0x16e4334832503fe)) (q (w 0xcfc03c80270bf2 0x5640ae819d00aa 0x1b8203cc5c303b6 0x15ac2d185c1017e) (w 0x40ec41978b7e 0xcfc42986630aae 0x56402a83bb0772 0x65c0dec39d0976))))) (q (q (q (q (w 0x57419f8681069e 0x56403c85c3033a 0x57403c83b5064a 0x1e60ac819d00aa) (w 0x148c13f89ab0211 0x89c29c853b0a86 0xbd40cd825104ae 0x57410a83bf05f2)) (q (w 0x23e402a838d069e 0x1e419f834d073a 0x24641a7419782b2 0x4220ecc33f00f2) (w 0x5fc12b8165009e 0x149410a84cd0336 0xeec25d88530e02 0xd3c0ae81d9032e))) (q (q (w 0xe7447c8055071a 0x56403c833f069a 0x42410a894e832f 0x4ec386851f009e) (w 0xd7405780010dc6 0xd3c0de83bf05f2 0xd341ce88f9071a 0x56403c805502ba)) (q (w 0xd3c48c8197067e 0xcf203cc079067e 0x4f42388661126e 0x15f4334865b0272) (w 0x40b041098aae 0xe5c4878109069e 0xed41d7868107c6 0x1e4013855d0766)))) (q (q (q (w 0x56402a833f03b6 0x1edc3ae84d08003 0xe241df4027889a 0x426262840480f3) (w 0xbe41ae80a30981 0xcfc1ce805500f2 0x5640ce86810732 0x133420489ba8277)) (q (w 0x57a0b0c3ff12e6 0x12b420381430e06 0x5844b1835d010e 0x12b20b0c4bb0006) (w 0x14443f48407038a 0x12ec429852f02c2 0x9ec139813b0776 0x1a041c4839d069e))) (q (q (w 0x5640ce8055067e 0x854266413b8002 0x49420684a102c3 0xd740438109032f) (w 0x15419f807905f2 0x1a0447c815908aa 0x262a03cc0010276 0xbe41ae80050042)) (q (w 0xcfc13d8079077e 0x23e4000845502ba 0x15409d86810712 0x1e619f834f02b2) (w 0x6f600189bb12c5 0xd74043810902c1 0x9cc09284bb037a 0x422a83bb067e))))))) (q (q (q (q (q (q (w 0xd3c0ac80550712 0x4ec03c8681067e 0x101c28684ac8213 0xd3c13d85090fd2) (w 0xeec25d85590212 0xcfc340838900f2 0x422a819d00aa 0x494208407982b2)) (q (w 0x4f417c896304e6 0xc057856f06ba 0x403c8455067e 0x1e60ac80550712) (w 0x103425080810999 0xbd417f810b08ae 0x1fa428485210cc6 0x5741cc8055067e))) (q (q (w 0x9ec340807902b2 0x4092800104e6 0x65a03cc33f069e 0x1e603c800108ae) (w 0xc05788150539 0x142409287e88007 0xebc4ac854f0006 0x159c2fc40038766)) (q (w 0xeb40ce83b50ffe 0x2060ac805500f2 0x4fc205812b1029 0x419f83ff0eb6) (w 0x12cc03c85d28213 0x22dc1c087688217 0x42c2f885a70bf2 0x100c1d6815d033a)))) (q (q (q (w 0x4340839100f2 0x170c0ac80550102 0x13ac23389d88103 0x17ec122880109d2) (w 0x1a041f184b30bd6 0xeb40ce815d123e 0x1541da808100f2 0x9dc001410b82b2)) (q (w 0xcfc38d834b04f6 0x42c0ac800100aa 0x9ec1398002824b 0x40ac8055067e) (w 0xd3c09283970216 0xa5c3174003867e 0x16e430686530a4e 0x12cc2dc410b8bf2))) (q (q (w 0x67403c89b0824b 0x6744e5815902ba 0x4ae0ac800300f2 0xcfc2aa8277069d) (w 0xe2400180790002 0x1541dd86810277 0x152095c12b02b2 0x61a09dc1590276)) (q (w 0xe441c4813b059a 0xcfc2fc85b90d02 0x1e40ae819d00aa 0x169a03cc00302b2) (w 0x12cc03c413b8966 0x119c23989d8827f 0x44c1fc8913061e 0x4fc2fd85f509da))))) (q (q (q (q (w 0xe2408485cb0276 0x57403c86810722 0x20402a83ad033a 0xe095800302b2) (w 0x9ec13b896b0ac5 0x1541dd83b90002 0x20400182230ac2 0xcfc1a7812b02b2)) (q (w 0x170c08a858a8003 0x99c0d6872e8007 0x15611c84f504d6 0xc3203cc0010b79) (w 0xbd43f54081837e 0x4262268993077e 0x4ae27e81b70f45 0x222a09dc71b0c61))) (q (q (w 0x4fe36681ad0e5e 0x2a0aec1190b95 0x8b4494416180c6 0x61e277888b0436) (w 0x9b4133822911b5 0x1e9446d87b4832f 0x7220cec1970436 0x7cc2c241bd894a)) (q (w 0x32400541c583ea 0x89e0de84ce83b3 0x9de1c0806f0b05 0x63214bc1010b15) (w 0x3f214ec5c50226 0x91c44e42cd832a 0x91e123892a861b 0xc961fb87650a6d)))) (q (q (q (w 0x26d438681ab00a5 0x119c27340538002 0xc3618687aa8357 0x162a19ec1130b95) (w 0xfbc1918405821e 0x2104340432381fe 0x104619f88988817 0xbe42e088990b45)) (q (w 0xe741c4833f077e 0x111c4d944558d02 0x115622a85d2888f 0x2062238c2df069d) (w 0xcfc2d1841105f2 0x170426186810712 0xefa22ac40b08aa 0xe2419f847188e2))) (q (q (w 0x170a260c40b0d02 0x1a2c2de85cb00aa 0x1c3202ac33d0002 0x131614e80e1007a) (w 0xfe40b884970825 0x14c2e884f10882 0x141c2e685170266 0x1a24362827504e6)) (q (w 0x1b54005826f00b6 0x8042628091012e 0x2c405785bd0b96 0x402a88dd0146) (w 0xcf40698391075a 0x102c34084c105f2 0x2372029c5c108aa 0xefc34d82f90146)))))) (q (q (q (q (q (w 0x1a041ce81c50712 0x1532029c0530816 0xe0407340558296 0x14c3ff445580de) (w 0xe641ce83be80a7 0x104417c86810712 0x111e05684468823 0x14c2df44c18b4e)) (q (w 0x131606186d080a7 0x143634083990b95 0x22228bc79f0b51 0xd3c009850901da) (w 0xcfc04081bf039a 0x24dc2db40898a3a 0x91427484eb08ce 0xeb43cf85b91002))) (q (q (w 0x256448780890a2e 0xe241d983e3072e 0x1932076c0530d02 0x194c336827b095e) (w 0x3b42d8833f069e 0x2242e040ed8a1a 0xecc48783970ab2 0x145e340838900a6)) (q (w 0x179c30f80cd0015 0x174423389368a3b 0x200412284eb09d2 0xeb41f185170ba6) (w 0x1ea228bc50d0d02 0x178c076860503f6 0x11c2076c5170002 0x2242b444718712)))) (q (q (q (w 0xe2423886910ada 0x145c0768089867e 0x3b602986810a1a 0x17042e181f70d35) (w 0x161419f835d0146 0xe241ce83bf05f2 0x143607683e10d02 0x129428bc17f0999)) (q (w 0x84c28fc1cb039e 0x1436029850d0a43 0x1494086817900fd 0x442b680db039e) (w 0xbfc348800f0026 0x19b4238834f05ea 0xf840298681067e 0x14642dc401181da))) (q (q (w 0x19b400989c280ff 0x143403f834f0022 0x3b41f08053067e 0x1fe3d485c08023) (w 0x186a086c11d0b85 0x234430842ff8aee 0x2684238450d8d62 0x436d807e88e3)) (q (w 0x14664db85d280ff 0x1762008c07f0021 0x1fe00085e7136e 0x18740098109111d) (w 0x80c27886a9069e 0x1bc1c080e907ee 0x4261f083ad0562 0x1714238821711dd))))) (q (q (q (q (w 0xd7405180af0212 0xe241c883bf05f2 0xe7419f808107c2 0x4420885a3021a) (w 0x1e4076868100a6 0x22402980111166 0x4407683e10d02 0x17f2008c5d500a6)) (q (w 0x1a02029c1c503fa 0x7dc2f64089885e 0xd3a029c0530bd6 0x3b619f8893135a) (w 0x3b41f682f3121d 0x154c47983ec8213 0x36c00788931242 0xd6405586b301fe))) (q (q (w 0x174a086c0a7067e 0xd3c08686a3030e 0x161419f85a30ce2 0x1a041cb83990726) (w 0x7dc2e0410d8022 0xfb401e82c2830f 0x248430d42c381b6 0xcfc34e843d04f6)) (q (w 0x40c2c844118c22 0xb1c01e806d01b6 0xa3c0c386110822 0xd3c1ac826f0d82) (w 0x1a8433880ab014e 0x1a041c98397021a 0x16140088001067e 0xf841a48355070a)))) (q (q (q (w 0x43613987948157 0x168c08281090699 0xcfc055867106b2 0x26442d140ab8022) (w 0x2ae00880ab0213 0x12b20c3c0ff11fd 0x1b8c28884070716 0xe2e354834f0026)) (q (w 0xe6419f810d069d 0xe2e0df838a821b 0x1a6a1cbc4b30b7d 0x28c00085c10db6) (w 0x2ae05580110ce2 0x43405580af0715 0xa434083990112 0x4419f867106b2))) (q (q (w 0x17c425b864c8113 0x4362dd85d28157 0x19c4051869b0b81 0x1702217c0110717) (w 0x10bc2df8471838a 0x173a217c0110212 0x170446785c5052a 0x148e00085bd08aa)) (q (w 0x25c2e080550015 0x1b642de85230122 0x171202ac0a30002 0xcfc22a834f0d66) (w 0xe541ce80290146 0x1a2222ac055015e 0x2c359805b0d8a 0x11540488097069e)))))))) (q (q (q (q (q (q (q (w 0xa4051833f00f2 0x1540578395073a 0x11560cc86c280ab 0x172c02a82010b79) (w 0x19c419f83590002 0x10bc3ff85bf0d02 0x1562df80110112 0x10be32785770c99)) (q (w 0xe5425684070801 0xd3c1ac8013098e 0x100635481cb069a 0x1b0426684090dc5) (w 0xd3c25281c10026 0x1fec19f81cb039e 0x172a203c0290426 0x1f540f544098112))) (q (q (w 0x131e2e080a30d46 0x131c2e081f70b85 0x161400886710b46 0x1982263c0110212) (w 0x1462291c7ad0aee 0x19c419f8359080e 0x15420484c70b82 0x131e00881090022)) (q (w 0x44000869f0715 0x6fc200438b898e 0x224008833f0716 0x5f40e5438b80aa) (w 0x434200c1bf0d52 0xe2e20480550716 0xcfc1ac840700fd 0x10241c580110ce2)))) (q (q (q (w 0x234c317407f80aa 0x162228cc0d3128a 0xe0419583f70eca 0x28c28c85c509da) (w 0xcae19f834d0722 0x14541c0c5230c19 0xcac158829504e6 0x1fc19f834f051e)) (q (w 0x19c41ac8407067a 0x22420484c70022 0x4602a838b067e 0x1fe0df82110395) (w 0x175402a838b0022 0x65c3ce87a48023 0xfac076890e80ab 0x11643384089820a))) (q (q (w 0x4447c83b501db 0x441da81090b7e 0x8c40a681e88213 0xffc4b941978b9e) (w 0x65c2e6876f0657 0x17043c784b70ba2 0x1e40ae84bb0b96 0x168a0cbc1090022)) (q (w 0x16fc2e18197088e 0x422386ae832f 0x1e40cb80530b7e 0xe2e2598686832f) (w 0x183437080c90a39 0x3260e981310966 0x1834117814503d1 0x111c064821d0e5e))))) (q (q (q (q (w 0xb72064c001024a 0x19943f386810332 0x1472117c4b30f1e 0x5143d388eb0116) (w 0x8bc10c872f11b6 0x4281882d0966 0x4240cb80c90716 0x65c092844700f2)) (q (w 0x6742f540c98b86 0x17e427d8119088e 0x3242f885ed0b4e 0x3260cb810900f2) (w 0x14c26081fd0b85 0x492064c0790192 0x105c4b141979322 0x1362117c6c1095a))) (q (q (w 0xe2e19f8359139a 0xe2c05781d7045d 0xd6426c802905f6 0x19c41ce8395069e) (w 0xcfc25d866f0d02 0x32407681d78022 0x3b606481d7032e 0x65e27d81190339)) (q (w 0x14c2f581d70bf2 0x17c42f685a71322 0x1e408480c901da 0x59c05b85f280a7) (w 0x3260e98131116a 0x172c09584530ba1 0x12ec064820f099a 0x12b2064c011076a)))) (q (q (q (w 0x2bc0e1835d0a8e 0x1b1413a82730a22 0x3341a7868d0b82 0x214c00f805b017a) (w 0x24404b839d0016 0xcfc25d80c90d02 0x441dc83b50002 0x14c34580790ffe)) (q (w 0x16c49640538002 0x16fc02985c2817b 0x326115856480a7 0x3360a3805b02d1) (w 0x16fc02981d70ffd 0xd2c0d182dc80a7 0x15fc429827908de 0x14a429785350a0e))) (q (q (w 0x78c20d802b0282 0xed419f835d0cf6 0x88c2b083bb0772 0x256a015c0010022) (w 0x250428340ed84ea 0x106c0a085290a6a 0x137c4b784bf05f6 0x411186b7015e)) (q (w 0x19c419f83590052 0x9ec02b40af8022 0xee44c48001067e 0x12ec491833f10a6) (w 0x233c2e741098022 0x5060bb82568257 0x3620a3c4b70b99 0xd3c1ae8109056a)))))) (q (q (q (q (q (w 0x9ec2e64109867e 0x42444984b70387 0x1a0416f82d10b46 0xcfc1a783bb0772) (w 0x15dc2d941098022 0x4242aa41d78b6a 0xee434082df076a 0x4419f834f0776)) (q (w 0x6342ff410980a6 0x2fc467422f8c0a 0xb46139814684f3 0x9e4327818d0c55) (w 0x3820c6c33d0402 0x21405f820102c2 0x9ec0c6829b0a22 0xb4411788fb028e))) (q (q (w 0xcf4100833f06ba 0x2494168829c828f 0xd3c19e81470146 0xcfc1aa834910a6) (w 0x1e41008011076a 0x12cc3d641478212 0x42a0c6c2b1096e 0x51c1a7818d0966)) (q (w 0x34c00883b5067e 0x8ec262410b8212 0x25c10085c10016 0x1e408581478122) (w 0x3b41a7410b8212 0x88c2b0833f031b 0x2c605880530022 0xcf42e286c511a1)))) (q (q (q (w 0xac05180b1045f 0xeec08482010216 0x4402983b50772 0x2f40b0402b80f2) (w 0x214089820101c2 0x2ac06980a3000a 0x61c1f640ab8052 0x9cc15980ab07c2)) (q (w 0xd541a4834f04ea 0x19c4051833f06b2 0x51c03c82010056 0x28c11740ab80f2) (w 0x2ac20586710402 0x1702055c02b00f2 0xa5405184710256 0x1e419f83590ce2))) (q (q (w 0x21c0c040b18056 0xe544b18417095a 0x1a9c49182fb0d02 0xcfc1ac80290976) (w 0x1982043c0110ce2 0x19c405188cf0966 0x24842a98302817b 0x2f40e180570a1e)) (q (w 0x1e400084b7024a 0x19c419f83590052 0xac05880870156 0x44029868105be) (w 0x2c4043882d0daa 0x12fc2aa40578056 0x20b205ec2990ea2 0x2c40438057038a))))) (q (q (q (q (w 0x29c09240578056 0x21c055867100ae 0xac057802b0162 0x271a015c5bf00a6) (w 0xcfc1ac8089020a 0x15e088887e80a7 0x21e30d81970cc1 0x15e32980570ca1)) (q (w 0x136a044c4bb01f5 0xcbc1fc40ab88de 0x145c0e740af89ee 0x13dc30f40b18426) (w 0x15dc043410989fa 0x266a043c28f052a 0x441da83bb0772 0x4960bf81ce8217))) (q (q (w 0xac0a3c2170a3d 0x58408586d482c3 0x8920b0c6810217 0xe5429a85390162) (w 0x1a9c17d84bb1246 0x19bc1a6833f06b2 0x5840158011067e 0x6060a685ce8163)) (q (w 0x14320c3c11d00a9 0xf840fd851900aa 0x70e10888ee80ab 0x34c0e141c58052) (w 0xcfc1ac822f8052 0x60425f88448477 0x1c4a13cc3e10a66 0x21e158833f010e)))) (q (q (q (w 0xe0404384fb030d 0x28c0fd82b1052a 0x13ec2864087851e 0x7ec1f0851900aa) (w 0x186c2bd869c80ab 0x9dc46782c70c3a 0x47430886b100de 0xa3c11d808700aa)) (q (w 0xcfc33880a306b2 0x58401580110002 0xf8436a826f0162 0x21fc2e8405583f6) (w 0x224c427893c810f 0x9cc13a81c50a66 0x5fc2484187852a 0x36c125824d039e))) (q (q (w 0xad42ad81c5030e 0xb7c00882b312aa 0x584338833f06b2 0x92c0e741878056) (w 0x25c437180db0026 0xb7c19f8357014e 0xf4416b423b8052 0x156c11d85a284ef)) (q (w 0x440c383e105be 0xcfc1ac83e10056 0x1c4a0c3c1610ce2 0x7dc13c429b85fe) (w 0x9d413982950536 0xd6414780a30562 0x5740434279867e 0xf842e181f70ba6))))))) (q (q (q (q (q (q (w 0x113c29580ea810f 0x186c2bb861904f6 0xa414785ab014e 0x29e338833f06b2) (w 0x21c05e8181126a 0x28c1f082df0022 0x21e19f83590ce2 0x29c37882990fc9)) (q (w 0xd6436a82df0022 0x21a053c161067e 0x44338818704f2 0x15436a80b102c2) (w 0xa40e1802a80ab 0x58419f83590ce2 0x3fc1f6864e810f 0x3a205ec87f119e))) (q (q (w 0x4440428773122e 0x28c0fd80d3000a 0xa541c180870536 0xd541a482b104ea) (w 0xa3c06980550daa 0x19c419f83590052 0x7ec095400582c2 0x3fc43f85d2810b)) (q (w 0x1114162830f07da 0x15542e8806f03f6 0x21c1c98056810f 0x21414c85c50b86) (w 0xa3c0fd82df04de 0x11b404240578146 0xd64002822f00ae 0x4419f86710146)))) (q (q (q (w 0x1b5405881610056 0x75a002c1fb00aa 0xa5421783930b0e 0xcfc1ac8955051e) (w 0x15e16f827504e6 0xb7c2d8823b0ab5 0x21402981c4810b 0x14e338833f06b2)) (q (w 0x19440db84f904c9 0x193c36f846d0f4a 0x185c0fb88cf0462 0x2f2042c0a30ca6) (w 0x186c330865f05e6 0x1b42c8408792c6 0x104416189c50206 0xd541a485ab0c3a))) (q (q (w 0xd64014828f04de 0x1cea05ec671067e 0x248400981cd044a 0xa64487853d0b46) (w 0xa405188cf010e 0xcfc1ac80850726 0x15c05880530ce2 0xb7c00280550022)) (q (w 0x7dc01581610daa 0xb7c00085c5017a 0xe4c1a48355070a 0x1b5402b8053010a) (w 0x154002802b0ce2 0x600881610162 0x9ac13187a509fd 0x3fc11081990dbe))))) (q (q (q (q (w 0xbec1f684df091e 0x7dc236896305e6 0xe4c0008487014e 0x2c426a8053010a) (w 0xd6401480a305be 0xac02b8671067e 0x58436a8055000a 0x634085c10022)) (q (w 0x1e2002c7a510f9 0x5f40e640018002 0x19c436a88ef0023 0x2040df810b1322) (w 0xd34000802b067e 0x1d341344001867e 0x2fc08980e48057 0x1563af842880a7))) (q (q (w 0xfe202bc4750851 0x11ec489407985d2 0x116c14284128103 0x21e02180d8810b) (w 0xb1c1658301055d 0x2c623d82aa814f 0x2f607e819509d1 0x1f0a075c18502ad)) (q (w 0x40437b410b841e 0x55e12081ee8257 0xaea0b0c33507f9 0xc642aa4181863e) (w 0xd6c051846c830b 0x138c18584e4830f 0x716081880a8387 0x75e0e788fd0ae1)))) (q (q (q (w 0x5ba112c1110ef5 0x11f4442422f91b6 0x44405f879c8477 0x6260c4885484eb) (w 0x8ea02ac0550859 0x65a11dc7a5045a 0x704371419783ee 0x8fe11f869284f3)) (q (w 0x3a213dc48309c5 0x1d9433e429b817e 0x146c48d829d87ee 0x70e0e1827a855f) (w 0x1cfa0a7c14f02ad 0x55e12280bf059a 0x1d4a13dc1230391 0xdcc44142b386ea))) (q (q (w 0x21621f8084856b 0x4fa161c4f50eb1 0x7dc0ce413f83fa 0xb1602680da833b) (w 0x732166c1830919 0x4142d14127824e 0x92e125872a85a3 0xb76382828f0859)) (q (w 0x7320ebc12903ad 0x8c0a142f38382 0x6e00d83528287 0x177a17dc0a303d5) (w 0x12c42e342ff8962 0x171a197c0010607 0x12d42e6433d8002 0x1de03b80fc867f)))))) (q (q (q (q (w 0xd6e0bf81770921 0x88423385050855 0xb74251867309b2 0x68c12b42dd876a) (w 0x10c21c0c2110347 0xd7c47a828f08ce 0x8440a081ce8707 0xf8437582ae8283)) (q (w 0xc0416b42af89f6 0xe2e08b88a0870b 0x23321c9c129039d 0x7e411243b98222) (w 0xeee05f8696844b 0x24521e8c0930015 0x12ac33543fd837e 0x1360268180880f))) (q (q (w 0x1d2a0c0c3c51145 0x8840d5440991ee 0x6ae05681df0e96 0xfca04fc08b013d) (w 0x23320efc37b0662 0xf3c040440b823a 0x6ac1d6835e8103 0x6cc3d241ab815a)) (q (w 0xf3e1c881d686bf 0x16fa208c3b90b81 0x50c0af44178972 0x7e413a414382ca) (w 0x1d44251818684eb 0x107e09e841e830f 0x1fb2215c0471125 0x6443d2442f820a)))) (w 0xae400782808323 0x15144ac42818576 0x2818502 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,10805051408),(2,5192923328737376479797797878759568),(4,116560313360519),(8,4094074930),(11,8560118009301034123397),(13,8117540287062857785477),(19,55617266090229096805867612),(21,77380144655278989490208928),(25,1035923583082487951),(26,1035941177416278159),(27,999917878961823879),(34,140202632208495),(38,436889300727177233),(41,8302007711856162185364),(42,9372026980913873535142),(43,1085495069048692902),(53,65289410679057909309161617),(59,8191286718314249896081),(60,77379997225459182223335584),(61,62266801009150399167463567),(63,4362526773),(64,1148557008704381135),(66,1085493418036633764),(67,40133852315655),(68,69827377897525),(70,999887088206897294),(74,117110136283270),(76,68009936535594184767242373),(78,9445881515601102094542),(79,810731505945059460),(83,574473699433001609407595872390),(85,110621398517234025747824702),(87,76473450434700800018735264),(88,77077839584549018143350918),(89,77379554490087314904653984),(90,3173083187703512612868),(91,10268893316),(94,77077876473537963310186646),(100,1153027620096778393),(102,55617081744409742328144007),(103,123709488177287),(117,1035927981732978822),(118,27203967239142594794635270),(124,7010483406423381401742),(125,68727664943157),(132,1157557610485874752),(133,7121271971551084273725),(134,140202833051702),(146,7315357749),(147,29140413915141),(149,508942496047505425),(157,76774168810667520975085650),(159,9445881489759290073248),(160,4362510368),(161,10847144912193243652132),(163,1024053),(167,127005875363990),(168,1044962120432017543),(171,77077876473537962840424601),(173,2398355985748178935849),(174,12953329760),(176,77380144799410672119685280),(192,9445881516150925041883),(194,307043285439372167850207330377),(195,55617339782623201728381015),(196,1044962119425335471),(198,27203967257159742351622150),(199,72240106916522971331068040),(200,1139516821416157327),(201,65289669010057028514799751),(202,131957436235919),(203,1139534413736370345),(206,9445872482560169549984),(208,35738154639377),(209,62126769537056),(213,77380660758732454125559833),(216,106115355779217),(222,67623992074276),(225,9445881515601101832366),(226,53329065615377),(235,9445872497398072647721),(236,100615448477828),(237,2072676),(239,77379554490089514330595529),(274,1153027620096893081),(275,563000534983155748),(277,1581247),(278,17114341567),(279,70124818818631641123307656),(282,7969862735735947444360),(285,1148557008704118973),(287,2089151),(289,1153061704688918703),(291,140203236507823),(293,553978492522766369),(314,1153027619761283225),(315,123710025187532),(316,247613700556333182251805229060),(317,32988906012713),(320,2028481149447986733830678185058374),(324,8892362091551219982469),(326,574473094970082794893887996036),(329,508963389319012425),(331,79169199546393),(333,7969822202790015082632),(334,77380587521268441148891296),(343,9335065929973937741848),(345,1040455223679312073),(346,999917329071923353),(350,3726625152843020312601),(353,17114603713),(354,40134322102289),(356,70126220906306276918108296),(358,62129789444144),(359,1148524020133732502),(360,83569393803297),(366,70126220757660545743331415),(373,1153060606586691772),(374,824258249356419222),(377,3557064723),(381,104465954168855),(383,139099495890984),(385,2072660),(390,1153061707238867094),(397,18777313057047181392524342728432074756),(401,725163660230271068),(402,633901772974240077091308118176),(403,9408924975959052632247),(404,33853465129440271045066768),(405,6913040445),(406,77380661380308926490812592),(407,2072663),(414,1736791),(415,1744996),(419,463918595274121235),(427,6778527797),(429,7583957029),(431,1139543209829441713),(437,563003285440167968),(448,62126769479712),(449,8523143429417253658646),(450,119860794851527),(453,9335137992517187502225),(454,6376087637),(457,55529364168745),(459,2072628),(469,5192920848324896149784143857320140),(472,1783495277937418316),(476,1139543209829392537),(477,1148519072331514009),(479,4649011904371877331020),(480,4649007398023202455628),(487,9445872431976593924137),(488,959350843269759108),(492,140202699505868),(506,8302025743298780012704),(510,463901001746030614),(512,450613),(514,10805780496),(515,463922444504735795),(516,633902376145341804362129260566),(517,9335137992515241042073),(520,1139543209829146678),(523,1744948),(524,1015860),(526,495452590436966473),(527,4685981958111276490793),(529,495452588557656105),(533,15089828488003660734473),(535,436889300391763993),(537,1148550411634647238),(547,47834460512281),(548,72544330876505513857974438),(554,105015239254048),(562,77078319244940828349309135),(566,55617339886213690410459230),(578,1144046262788145329),(588,68727664943169),(589,9445818464106941358256),(591,1062977070777794597),(619,77380661294669605875671081),(644,218254266122244),(645,50583239565348),(649,59380406575172),(653,9445746394416597770400),(656,8389140533),(662,162179173105668),(664,242659219947149140359324418052),(667,1139534415615606988),(671,454910296507981865),(672,65289115526649130328965268),(674,3252549),(677,4362510377),(680,12349530262),(684,217709342736460),(687,1148550411634647206),(696,59380406329385),(697,959377234770149510),(698,138542827675701),(700,201766424133708),(704,117108257235078),(707,232759931426677612220204130308),(763,3691421737),(786,7896107245602079424593),(821,463922444504809545),(823,69827377741886),(825,69825297276990),(826,4026982453),(827,1148536666665377990),(828,463922444504735766),(831,34088551882774),(833,140202229817497),(834,69827377725500),(835,1134995625105686592),(836,8302007711854148894856),(838,534845713204365852970920181800),(839,192970331111500),(842,140202229817494),(843,1148519072331514006),(844,454910297179234340),(845,140200082071702),(848,833201119059836952),(850,1040450275608436886),(851,69827377872990),(852,3691421732),(853,15101255833),(854,69826371108947),(858,69827377872958),(860,84122639433780),(861,106115288473640),(862,101715093749800),(863,8117540287063462060180),(867,77380144655278989490192553),(868,968384434159108228),(869,101167351906367),(871,9445881489759491457177),(873,1153027620096901265),(875,1148541612990840974),(877,101715093667880),(878,8560262140434176327816),(879,7010591510958125162646),(882,72846340790327503502999688),(883,1153060607593250925),(884,1013428677844189334),(886,77380587521269540660576461),(887,46733808074805),(889,100615582834820),(890,4685936903971114770473),(892,5570527285),(893,4132570628150711140428),(894,563000536124137532),(895,32989040255012),(899,64987179224159199817810068),(900,56631425687559),(901,454892702644117542),(903,69827377856604),(904,62127776178224),(906,8855464076159572877366),(907,4169401060404647960601),(908,508960090515308561),(910,8412616116498780954676),(911,68725651284021),(912,10133700633),(913,8412616117598292582454),(914,563017029805252677),(915,508960089106333704),(916,4169401049959085973529),(918,68726725247061),(919,106115557138606),(920,68725651431484),(921,454910296977907782),(922,46733808017444),(923,900799097895395409),(924,105559626096665),(926,122602056810528),(928,140203706269883),(929,8523260544995784310824),(930,77380144799411771899838671),(931,328789163828887577),(932,60480052420678),(934,132504104681649),(935,508946894765105169),(938,1153061707440644286),(939,1148541614467588279),(944,56630419439654),(945,9408924951217289207968),(946,77380587521266241387438240),(947,1153027620096901280),(949,9445746394417134698656),(950,77380144799408473029337248),(951,563017031214735420),(952,101167352037399),(953,7969822190145161576581),(954,508946894630821896),(955,508946894631018513),(956,12953575607),(958,131398552535110),(959,121504558719036),(960,9335065917328413089937),(961,1148524020201087142),(962,1013431976379195542),(963,846777897163235461),(964,463918595878494230),(965,1085473625753428145),(966,508966136420106257),(967,8892344059559316725920),(968,65289410719601851297374341),(969,1148541614534877334),(971,140203907596481),(972,572019282331623472),(973,140202632265839),(976,7121289988698641997972),(977,1153045212618490032),(978,139101174472878),(980,140200082071705),(982,9298185943824139460677),(983,1148524020133961878),(984,140200014946457),(985,140754602877121),(988,3136320334185749331972),(989,508960089911697440),(990,118210788769887),(991,68725651243061),(992,1787959290313760772),(994,508942496047636512),(996,118210453504183),(997,118210453495989),(998,572010485097603104),(1001,140754602877118),(1002,106115690905654),(1003,3136297815087563980804),(1004,140204712845505),(1005,463924642386993193),(1006,1148536666665377993),(1007,122060287959063),(1014,40134926139417),(1016,563012082607030357),(1017,563012082607071317),(1018,1026889442101305429),(1019,1135032458007027797),(1021,68725584339004),(1022,972895730905170070),(1025,68727664844865),(1026,1153027620096835744),(1027,1040453574210543817),(1028,981902929958609095),(1029,22542136057873),(1030,999917329072070806),(1031,1148557009375576286),(1033,1148550411030372535),(1035,12147720276),(1037,8389361713),(1038,59380540940324),(1039,3726656680789526233092),(1040,1157564208629153856),(1042,140754602877111),(1043,9445701345220747591734),(1044,1135029716073300092),(1045,105007051849766),(1047,1157494381789184064),(1048,1071984270166909129),(1049,1148557009375387838),(1050,360328107062009881),(1051,1148557009375518910),(1052,77078319199900433626169534),(1053,1040449725718405270),(1054,1148557008100139191),(1055,1482836),(1057,1482849),(1059,972895723387936791),(1060,68727664910428),(1061,8389607516),(1062,8389361749),(1064,563003286044188704),(1067,1085495069048758447),(1068,9445818439365111021713),(1069,77380661380308376600780976),(1070,1040453574143418569),(1071,53332488609824),(1072,17181958366),(1074,14967038156),(1075,140202162454711),(1076,436900845800652817),(1077,122060219670551),(1078,9297978721614351212598),(1079,8523395679932774949014),(1080,67103352950434537419497510),(1081,1148538315999994054),(1082,55531511914501),(1083,563017030878896181),(1085,65289410679069454651039877),(1087,9335137974922451017888),(1088,55531511914569),(1091,508960090515644448),(1092,508960090381033489),(1094,463918595744276548),(1096,455617247499303311754627047497),(1098,68725651284000),(1099,77380144799411771564171424),(1101,9445881516150320775343),(1103,77380144799411771899830473),(1105,1153061708514517214),(1106,140202162692249),(1107,1085491219885859020),(1108,77380661380287484470304921),(1109,7969862735735947444372),(1111,1153061708313141438),(1112,122060287959175),(1113,68723839262773),(1114,869298094524989593),(1116,1139534415481462938),(1117,571992890830938160),(1118,77379554490087314971697305),(1120,69521425955105635424600198),(1121,120411020517526),(1122,65289410679057909309161607),(1124,140200014823574),(1125,9445746397716004733009),(1130,9445746397716005126337),(1131,9408663718793965224006),(1132,99516071190662),(1133,106115355779241),(1137,34155954870293305093595161),(1138,140202833797313),(1139,123709689569481),(1140,855785096552431769),(1142,68727664771125),(1144,68725651243045),(1150,1153060607592603709),(1153,77380144799410671918325920),(1154,114905475432480),(1155,65289115463598735545761925),(1156,1040449724912705683),(1157,68727060570144),(1158,55529028624425),(1161,1148557009174143198),(1165,139103322218702),(1166,6644531285),(1171,65289927187903518518485139),(1175,1080973868241920017),(1176,563003286044188752),(1177,1148541614467629206),(1179,7584202832),(1180,999917878961578119),(1181,62129185767460),(1185,1148557008301703351),(1187,1071983720276877513),(1188,21762140573662811898560516),(1190,508967237542551600),(1192,495452587550908438),(1193,55531042127945),(1195,55529699713074),(1196,1783478785128718412),(1198,990909029500002437),(1199,963883583378350217),(1202,968375087236694169),(1203,463904850171043881),(1204,463901001410486280),(1209,6778798141),(1210,7932928701997742456968),(1211,7932955736791659626649),(1212,999917878962077849),(1213,328789163828871193),(1214,1035941177416278183),(1215,563003285440045109),(1216,69827377856572),(1217,563005485268770889),(1218,25993897608793307228454916),(1222,40134926082070),(1223,508942496182009897),(1226,855784546662424726),(1227,68727060570174),(1230,436895898468458528),(1234,1013431976379195575),(1235,12684025909),(1243,140204712927415),(1244,1148557008301703358),(1246,91269532467254),(1247,55531914305577),(1248,572025878461669447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703233,get4 s2703233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6aa100c2010b7d 0x4642ed41ab852a 0x113e08c89028863 0x13ec1bd81190539) (w 0xf44072429d874e 0x8a410644598ee6 0x5340f981e8841b 0x11be05180d888b7)) (q (w 0x255a083c10710d1 0xe642674471837e 0x12b61b7836288eb 0xd32237c46f06d9) (w 0x113424644b98df2 0x1d9c3c587a2897f 0x1316276809c8983 0xe3c07883670b91))) (q (q (w 0x131e1d183f7065e 0x184a281c4af08c5 0x6fc4c245058962 0x36c0e580210092) (w 0x53c4be450781ae 0x143600085c8829f 0xc0a287c02101b5 0x3bc0ba45118a1a)) (q (w 0x7ba28ac5111172 0xdd4068836d029e 0x131c16a85c90482 0xf0c28a83030002) (w 0x53e19785c909f6 0x1e92120c29f06c5 0x9660fb82590dbe 0x9061e483750481)))) (q (q (q (w 0x112614784670891 0x1c7428ac1290a15 0x12cc2de85cd06a2 0x145e1c881970606) (w 0x16942d981d70b4d 0xf3408c88ca8a33 0x14640eb85ef057a 0x144418185170966)) (q (w 0xfe228cc4fb032e 0x14642e6451d879a 0xd3c22585128a33 0x9cc377820f09a6) (w 0x14642eb85dd0bca 0x145c259830309f6 0xb5a28bc4af032e 0x75c2c645198482))) (q (q (w 0x12cc218880b0b32 0x47c25785190752 0x53c27d824901fe 0x65e2888517032e) (w 0x2ce1ba83c90165 0x13ec0cb876505ae 0x144428b8375029e 0x144428b8375055e)) (q (w 0x1e0413a8004829f 0x7e427d840b033a 0x25e2002c14f023a 0x47427d83fb070a) (w 0x53e1bb83a90746 0xea40a783c905ad 0xf341fb414f8746 0x13ec1bb811d029e))))) (q (q (q (q (w 0x65e1e184c6829f 0x75e23d82a5084d 0x207a13ac3cb1371 0x21d406b80db0042) (w 0x10cc01d855e855f 0x9ee10b827a8077 0xd34010800f0f71 0x102e06b80db06a2)) (q (w 0x109e30180010c01 0x1414218c0010c29 0x425886348867 0xd141c4835888f7) (w 0xef634783bc8a0b 0x12fa28bc3cb1225 0xe6439644bf834e 0x148e1e587848a3f))) (q (q (w 0xfda292c1190ed5 0xe841fb452785ce 0x2322295c3c30a53 0x8c06c452f81a2) (w 0xfd619d83f48a67 0x14d61bb80c10dd1 0x22c220ec4690839 0xf0c45845398792)) (q (w 0xd76251835c8a77 0x82e1058237043d 0xd2a10fc4ed098d 0xe6c1f742378d32) (w 0x7400d434b862e 0x760d3815e8037 0xd920afc4a50edd 0x582185c3070616)))) (q (q (q (w 0x14ac16b4161874a 0x95a263c76d02c2 0x612295c18302f6 0x5dc0e741858626) (w 0x3d41fd453d82f2 0x131e1b784c687f7 0x67c24845438232 0x7be11481ee8923)) (q (w 0x1422114c0d106d9 0xa2a284c0490086 0xd4c17282bf096a 0xafe27988a28517) (w 0x1312172c3010ced 0xf6c40743018796 0x60c265447788ee 0xda2262c4bb0d0a))) (q (q (w 0x32c0f644cb8552 0x9560bc82548a8f 0x254a2a6c5090ab1 0x153e139844d0a26) (w 0x9ea2a9c0c10469 0xd9a2aac499094a 0x3c13e455781a2 0x156e000863484fb)) (q (w 0x157632580010c7d 0x2a0a8c2a902a1 0x10dc2de45618a8e 0x16b400085ae886f) (w 0x159628685c68ac7 0x122417e83890df5 0xb8c12884dd09b6 0x84c34284bb10ee)))))) (q (q (q (q (q (w 0x136e19982ca8913 0x15e226ec6850ba9 0x1a1426680ab05c6 0x12ec26783890976) (w 0x2ae35a866f05fa 0xb8e250877d09d1 0x87a17ec3cd1349 0xe940ef421f878a)) (q (w 0xf1608b83f483bf 0x8da1fac4fd0981 0x13c40c0423784e6 0x128610a81a08303) (w 0x85c4c0817f0dfd 0x133647385248983 0x190c267c0010c6d 0x15ae18b899c8acf))) (q (q (w 0x184a2b6c1770819 0x31400544318862 0x15de1e588b08adf 0x149e1e685270ed5) (w 0x15e600084b10c71 0x19122bdc38d0779 0xbe44e045798af2 0xbdc17a86a685f3)) (q (w 0x15f625885d285ef 0xbfc2f3457f8b8e 0xf1e1e3852885ff 0x304294c37910dd) (w 0xa3c438458387be 0xd0c07645858dea 0x3b61a8834d0682 0xddc07483cd1271)))) (q (q (q (w 0x3141bc88c48b13 0x1634493800a8b1b 0xde40ff87910b1b 0xe541ce83288b23) (w 0x35c21580da8653 0xce41ba85248857 0x25cc4c0433989fa 0x46c035452588ae)) (q (w 0x169e1ef84e080d7 0x9f21b5c10506d5 0x9f606d842b0a92 0x13a2215c4fd089d) (w 0x2032212c36d084a 0xaa227c0d107be 0x114c248402b89f2 0x88c09e85848923))) (q (q (w 0x3b405480868a93 0xb5616a809c810f 0x1d8a01ac3090069 0x16fa184c5bf03fe) (w 0x20dc32245858e5e 0x12de25b85be8b63 0x1c9210ec21d0b7d 0xe8445345b585be)) (q (w 0x175e1e687848b77 0x103c20682e104f9 0x14ec29c82d684fb 0xc9e239832685c3) (w 0x812207c4f70dd9 0x38e07180e500d2 0x24c2102c4b1099d 0x31426544cf863a))))) (q (q (q (q (w 0x14e609086a88997 0x1afa29dc0c10d49 0x21ec2c645d9874a 0x7fc1bc81110b1b) (w 0xabe42f82ae8bb7 0x177604880bb0e0d 0x1592025c04b0b29 0xe9421545e78672)) (q (w 0x9bc24f45e78bce 0x13f428d449f8896 0xb40f3451b86f6 0x46428d402d805e) (w 0x10aa017c56505ae 0x17442b2802f0742 0x1762017c5d10672 0x179c017437b86f6))) (q (q (w 0x1cb2017c5c50ba2 0x16fa215c4bb1092 0x7dc363451b8f96 0x85c09289808bb3) (w 0x13141cc883e824b 0x171a2f3c5d30b7e 0x42c34245eb8732 0x179c2e5410b8cde)) (q (w 0x156c32045e7805e 0x204c07b87ae8ab7 0x179c2ea81f10ec6 0x16fc25985bf0ba2) (w 0x7c6404836c81ef 0x18d41e7c3cf0a15 0x178c32681290962 0x11ec32044b389f2)))) (q (q (q (w 0x16bc0e2859688f7 0x40c13e45af8bc2 0x16b42ca83ff0252 0x12c4000820505fe) (w 0x130c2bc847b0b5e 0x18dc1ff89be8207 0x4a41e742058bbe 0x16f40e2c1c50b32)) (q (w 0x8162e884f9040a 0x129c1a185310395 0xd441a680130956 0xbac17783910a16) (w 0x4e16c833308ba 0x4c16b83dd03e1 0x554003801f00e6 0x13e410681ef01de))) (q (q (w 0x176442c817501a2 0x12bc42c810309f2 0x18e2009c4f90bb2 0x12c400985ad040a) (w 0x3dc01788590966 0x12bc27c82310bb2 0x17441dc85d10b8a 0x7e27c82248027)) (q (w 0x1d340f580f10419 0x1ce27c887f04ca 0x158c2f081c50c65 0x6ec249883108f6) (w 0x3be197843909f2 0x3c62f085710c85 0x10b40f280f306d9 0x3bc13480f10542))))))) (q (q (q (q (q (q (w 0x176426984b10896 0xcbc21c84af09f2 0xd3200fc01f00e6 0x1c2c32e40ef8d5a) (w 0x6642e380ef0bd2 0xdb41d680f304d2 0x10b4233813903ca 0x12bc15084b11062)) (q (w 0x1cc21c84f90bb2 0x83400f85c90722 0xbc0098175065e 0x17442e2823101ee) (w 0x7e21c88568027 0x178c32685150c69 0x16cc28a85ac80e7 0x71402540ef8b4a))) (q (q (w 0x177c15785e48097 0x3bc03980db0096 0xbc1c881150962 0x9940fc80ff01ee) (w 0x4c0d981730056 0x12bc27c82310bb2 0x20742e7402b8ba2 0x3dc2de85cd0252)) (q (w 0x8c42ec8013003e 0x134c22585c5095e 0x4e2e884f90056 0x83c2e683930b79) (w 0xae482849c803f 0x12bc07b801f0025 0x5c02f81d8803f 0x67412c8145045e)))) (q (q (q (w 0x6cc00f81f7088a 0x171400987a50436 0x21da009c5d109f2 0x1c8c1a74017894a) (w 0x7e30387230a26 0x184200bc0170395 0xbe30c86130a7e 0x16fa025c53f0b99)) (q (w 0x3043fe40739086 0x3c6497859c81df 0x145c17283fb0615 0xeaa079c3cb0602) (w 0x27427082d3060a 0xf3432140f785aa 0x5160af81ca8207 0x29a00ec13d0039))) (q (q (w 0x140c26940a7850e 0x5ce06088aa82bf 0x3be14f837901dd 0x676135835f04cd) (w 0xe6423a81830e1d 0xcd420741b38976 0x7161ef88608377 0x16fa0ecc3470a99)) (q (w 0x5fc3cc41e583fe 0x21dc0bb81bc82ff 0x6f6108852b04ae 0x16fa0f7c0c51075) (w 0x26c2df41f18432 0x74e0e985be8137 0x16fa050c1c70141 0x25c2df40918122))))) (q (q (q (q (w 0x7f60fe85be812f 0x16fa098c1310b7d 0x7d42df41f383e6 0x4ce09985be83eb) (w 0x81a0ffc1c70411 0x71c09b4205838e 0x7460e885be826f 0x16fa103c7870b7d)) (q (w 0x205c2df42098f62 0x25604a85be841b 0x16fa10cc8d90b7d 0x71c0044225924e) (w 0x8be17685be8013 0x16fa12cc9950b7d 0x4fc2df4027804e 0x9a63c785be827f))) (q (q (w 0x16fa13ec45b0b7d 0x71c04f429f87ea 0xb563d085be813f 0x16fa16cc5910b7d) (w 0x176c2df42e58b1a 0x38e0e380e285d7 0x1cd20e3c5dd0b7d 0x592006c00f001a)) (q (w 0x1124209400f8352 0x112c24782bb0272 0xc840b1826f0242 0x13c3ba800f0f1a) (w 0x56415884870352 0x13e09181ce801f 0x9d4276837501e5 0x58e1ba82c881e7)))) (q (q (q (w 0x1f72164c3df12f1 0x7d40f542ed86e2 0xa8c0c9836885ff 0x6423082ee8327) (w 0x12c425a808b0016 0xcc4141819306f6 0xf42045c5d706ea 0x125417742a392ba)) (q (w 0x27c00a80190596 0x105c1e681df0f0a 0xa0c0c982a30116 0x661bd83750662) (w 0xbf4045c4010b81 0xd4a04ac0cf012a 0x6404a82e10ae6 0x23c1c7409586ea))) (q (q (w 0x25416b83c306ce 0x661ba80190482 0x641d283a10a31 0x23e19e86328033) (w 0x138204ac17b0ad9 0x2cc19240cf87aa 0x13e40ce40b386ea 0x106020816482f7)) (q (w 0x64e27c822b0339 0xa7a0cec62507dd 0x642e541df8232 0xa643a483588483) (w 0xfca14cc3b308d6 0x5dc37f429f91ce 0xf2c1ba880682ef 0xb86189848a8547)))))) (q (q (q (q (q (w 0xdb2129c25504a5 0xb6c20540cb8196 0xc740c2425586a2 0x13b410f829e830b) (w 0x2ca10fc3750796 0x1332059c3cd09f6 0x159427d8375032e 0x53c2b2429d853a)) (q (w 0x134a14fc5a30962 0xe4405782db88c6 0x13ec0e5820f010e 0x4641e482d3037e) (w 0x1434178829f095e 0x21e14e85c50606 0xea422e89a709a5 0x125c40240af89f6))) (q (q (w 0xf3429b84d307f2 0x13ec33a820f0232 0x2bc181850d010e 0xb5c1d1815e815f) (w 0x83c057808709f6 0x40c46a415f8cea 0xea4269845f05d2 0x83c1aa84fb02be)) (q (w 0x1e426941038cea 0xe8c16d40798752 0x4641e6807905ae 0x83c081840309f6) (w 0x1e605780870cea 0x12c403c808f0a1a 0x4c40e94079872e 0x84c0a2408783fa)))) (q (q (q (w 0x40e1118488811f 0x1b920a2c86d0c01 0x17ac2e9415f8406 0x10a4058842c8407) (w 0x6c408a826a8163 0x1e40028602822b 0x1de08780768363 0x26c0f2837302e5)) (q (w 0x5c60b885bc853b 0x25c2e5837702e5 0x2a14fc5c903ca 0x79408e82d3844a) (w 0x172414f85cb06ee 0x4ce09985bc853f 0x3142e5811d0b11 0xa7e2e481e5053e))) (q (q (w 0xfa4085807d0b41 0x105c02c85eb07d6 0x5ca03ec19903ca 0x1f60f2807d0432) (w 0x24e4005809702e5 0x794112807d075a 0x83c2f584dc80fb 0x206a085c1e5040e)) (q (w 0x44403e83730bd6 0xa3c05d87bc80fb 0xc74393800b07d2 0xb6e18485d08433) (w 0xf402c80610432 0xb6c0d4858a80c3 0x18608885c500c2 0x130c03084170405))))) (q (q (q (q (w 0xb4a030c5bd00fa 0x1941bc805d0222 0xa7c2e481e500c2 0x83c2f588f080bb) (w 0x484048829d05aa 0xf7c12380bc80c3 0x105c115810b0612 0x4440f282070b0a)) (q (w 0xf7c26e407d8182 0x30416a836d041e 0xb2426285d48217 0xc42f5810b01be) (w 0xc603e8071082e 0xc402c80610015 0x59409082eb00fa 0xf414f85c900ba))) (q (q (w 0x242400540318b7a 0x17639e836480b3 0x172030c6850cb9 0xde42a9405d8d92) (w 0x17ac42686b880e3 0x3c203ec29f0136 0x4444ba409b8e6e 0x17240f2803100fa)) (q (w 0x63c27440318832 0x8b41b0858504be 0x4c40318907010e 0x79405d80c50016) (w 0x1204156407d827e 0xf7c274836d08fa 0x37e16c858504b6 0x74c0b3822d04c5)))) (q (q (q (w 0x1f4070805b01be 0x120a03ec13f03ca 0x13a41b682a70552 0x37e13181ad07be) (w 0x16140e8825f0199 0x2c062823901be 0x4fc03e80970122 0x26c1f7407d83ca)) (q (w 0x17204dc0ff0123 0x71c07f809701ba 0x138a02ec37903ca 0x1614130825d031e) (w 0x3140058131010e 0x1bc11c805d0e0e 0x1f408d809b038e 0x7941cb85d30bd6))) (q (q (w 0x1b24146407d882e 0x11140af84b70262 0x7940e3837900de 0x13cc0f288a8812f) (w 0x1724018829f00fa 0x197409d863e80fb 0x22d204dc6850e62 0x17ac0f2809b041e)) (q (w 0x12dc20b8097036e 0x172414f807d0ba6 0x80a04bc3970062 0x1c1a04dc417072e) (w 0x21e0f280870ade 0x24607f811b0121 0x13fc46d81f10191 0x9b2064c3e1072e)))))))) (q (q (q (q (q (q (q (w 0x1372048c1e50122 0x26c0648091041e 0xe5c2e983e109fe 0x83c01380608123) (w 0x12dc02e85d1010e 0x174c04881c705b2 0x1f404b809b072e 0xa7c2e481e50062)) (q (w 0xc6063822e804f 0x9e01384170679 0x16f202ec4170ac9 0x12d4303405b80b6) (w 0x1f60b685bc80c3 0x21e27184550935 0x168a048c1f912ed 0x1d401940978412))) (q (q (w 0xf4c12280fd04b2 0x3fc0ea8297137a 0x4142e5809709aa 0x34402e4033812e) (w 0x11425f40338066 0x12dc2e685d30ba2 0x16f44db83d3064e 0xce019824504fa)) (q (w 0x82402ec2d10b95 0x3440f540338066 0x25e25b85cc80eb 0x12ec25b88030b99) (w 0x200a019c0330baa 0xcc20c409b8976 0x3261e682288067 0x12e2066c4b1084d)))) (q (q (q (w 0x36206ec50b02fa 0x156407685090e12 0xe34149834304e2 0x37e48e834d06a2) (w 0x16f2078c1050281 0x42bf410b888a 0x4fe1ed88068277 0x5a0afc37905c9)) (q (w 0xe6419440178426 0x5b60da85bc82cf 0x16f20c7c1b70b79 0x110c2de41a98882) (w 0x6d621d85bc835b 0x16f20dbc43d0b79 0x7f42de41c783ee 0x6e60dc85bc83a3))) (q (q (w 0x16f20d7c1af0b79 0x1b42de406980d2 0x1be03785bc80db 0x16f2031c0630b79) (w 0x4c42de405f80be 0x74e0fd85bc8263 0x16f20f2c1f30b79 0x5342de41498292)) (q (w 0x4d609a85bc829b 0x16f2033c0670b79 0x8042de414b8296 0x5ae0b585bc83e3) (w 0x16f20b4c1690b79 0x5640a9416f82de 0x5560ac815482a7 0x7fa09bc159026d))))) (q (q (q (q (w 0x56410241f382b2 0x7de0c7816e82b3 0xb1a0fdc14d0859 0x54a0fec37900de) (w 0x71c0f341538316 0x9aa0c5c231029a 0x18c2b041e7838e 0x71c0fb41ff83a6)) (q (w 0x806255827883ef 0x2592102c06f02dd 0x914212420783a6 0x74413242199192) (w 0x6be0d78174845b 0x29a117c3df0179 0x1e0a003c00706fe 0x7aa053c14d038e))) (q (q (w 0x1de40e382ab0072 0x11ac17041eb83f6 0xf84343851c848f 0x24e049854084b3) (w 0x24a04cc0630131 0xb400540938172 0x1d843c4402d8536 0x5343b8838284b7)) (q (w 0x97e02d800a84bb 0x4d40b542618536 0x9401480d8826b 0xa611981e6804b) (w 0x5520b5c14d040d 0x20ac2744037806e 0x108c3ed84670952 0x1aec3464155827a)))) (q (q (q (w 0x160407341e780b6 0xa1421f84da840f 0x7fe0a681fe84cb 0x3a4138c05b0b01) (w 0x3ac03e40e581ca 0x6d40b740eb82e2 0x10dc2164279829a 0xd1c284427d829a)) (q (w 0x115c097840c850b 0x63c11c822c851b 0xa760ea8826845b 0x7da14fc4730b4d) (w 0x17e02f810b0296 0x1c635d806f00e1 0x15e0da814900ad 0x17fa0a4c3c90e89))) (q (q (w 0x18020a5c079000a 0xa9e3098079000a 0x6a60d481330825 0xaa61e585771181) (w 0xdbc25684e7060e 0x28c49942c98796 0x4f426b81e3051e 0xf2c45142d18796)) (q (w 0xb561be88bc85a7 0xb540b085bb07ed 0x98216ac37d023a 0x47404981f90132) (w 0x49c2c3409386fa 0x49e33584ab068a 0xb540b083c704ed 0x2a130c11d06fa)))))) (q (q (q (q (q (w 0x219a02dc05b00c6 0x159413bc5c103a6 0xf7c12280bc85ab 0x3441c3869485b3) (w 0xb8616a82db8b82 0x10cc172c0f10ac5 0xb5428082e108f6 0x1a6a170c501072e)) (q (w 0x74c3d442e9818e 0x9de13b80cd05d7 0x17f430681450e3d 0x181213bc27705d6) (w 0x170213bc27705d6 0x191a104c2770412 0x6760008399033a 0x9de2e082e11049))) (q (q (w 0x9dc2ad82e50861 0x79443342098412 0xa5409c825a85c3 0x18e431981e90146) (w 0x674122869b0c46 0x174c21880330ab6 0x8240f2839704ee 0xe042e840338b82)) (q (w 0x3fc11f80bc833b 0x67606083df033a 0x170a0f2c1790e21 0x25fc2e9419d833a) (w 0x6760ce85648413 0xeb407f80c10619 0xe6418e84cf07de 0x106426185010ba2)))) (q (q (q (w 0x171c2e280010b92 0xca0cec5cb033a 0x9de20c825b8802 0xfba172c22109c9) (w 0xbbe1cc831d00ba 0xbbc2db81051129 0x17140ce82770732 0x91c26481a284ef)) (q (w 0xe6c28081ab0782 0x221c1c4820d0986 0x18e431d8717020a 0x135413b86230b5a) (w 0x170c12d819d0066 0xe6444a40338b96 0x13ac41285c0833b 0x6ae4c185c48347))) (q (q (w 0x8361cb807f05a9 0x9bc0d442098412 0x147c1a885cd0896 0x8242e981ab0732) (w 0x15920d4c033041a 0xe5c019807f0346 0x68e06886948067 0xcc2e9805d0339)) (q (w 0x95a019c5c70352 0x170a04ac215012a 0x127c1a840338066 0x172a0d4c50b0a3e) (w 0xf4c0ab40338066 0x1004086803282af 0x1064086c5c30a42 0x83635580328413))))) (q (q (q (q (w 0x78205ec3cb0179 0x1294171848d0836 0x786110849908a6 0x29425182470319) (w 0x78424c84530152 0x93439040a58ff6 0x265c11080a5017a 0x162c08b82e10b82)) (q (w 0xf2c2e785d10256 0xb842e040a58b46 0x83410a80a48153 0x1594104810d0066) (w 0x2962e385c50b86 0x712086c11302ad 0xcc052811789e2 0x30411740338aca))) (q (q (w 0x29601981110472 0x55e2e081c70f91 0x100420c418d8066 0x37c267418d831a) (w 0x172c2d185d10732 0x2940c685cf0b8a 0x37e0ed85d2814b 0x2940c6c4f30f65)) (q (w 0x171c01988e50066 0x762019c5c70a1a 0xa6444682bb0b6a 0x1a0a052c295063a) (w 0x78601981d986f2 0x1404412897f0c19 0x170c02e81408413 0x20bc14e41e183c2)))) (q (q (q (w 0x19d2106c48709aa 0x14842e9422f8aea 0x246a126c0f3048f 0x13c444f824708ee) (w 0xcc0f0824d0796 0x140441241e18b86 0x171c0f0850c848f 0x3ac098800a83c3)) (q (w 0x2ee0f880c50176 0xe5a054c1e10151 0x57a062c5d303c2 0x3ae1cc81f10646) (w 0x172c075805d1215 0x3160f08033018a 0x2252075c4b70cb1 0x7c405d80e901fe))) (q (q (w 0xe640ea806f06f2 0x4c425b85b28263 0x952075c0eb0216 0x4141b5885105ea) (w 0x16da075c39901d6 0x2ec074413183b2 0x168c037837903e2 0x4c4085819d01fe)) (q (w 0x41415740bb83aa 0x10641cc80eb0176 0x2561ff80948177 0xcc06280bb0b95) (w 0x14342e180a903c2 0x2ee07980328153 0x168c0f8811302bd 0x3160f080a90066))))))) (q (q (q (q (q (q (w 0xb2c1c8826f06a1 0xdd419d806d078a 0x3ac250858a81d7 0xe441e240eb835a) (w 0xcac09584d10b16 0x3ac2e785cd089a 0x2ec01980c50ba6 0x2ee2e180a9090e)) (q (w 0x2a405d81170ba1 0x6a2054c5c70aca 0x1f6405dc60d028a 0xcc0d680a90802) (w 0x1c5428f40c58b96 0x3ae30287d90c1a 0x174a08bc7f30b65 0x4ae2e682030fe2))) (q (q (w 0x172c05485d10fb2 0x3da062c50d018a 0x159407983cb06ea 0x2a401980c509ea) (w 0x112c28f85d2818b 0x4841a8826f0826 0x1f642e582030a16 0x3de01980a9035a)) (q (w 0x8cc27782430385 0x174407b85cb0256 0x1d5c06280a9038e 0x3162b280c50152) (w 0x3de0b6806d02e1 0x80c2d188890b15 0x4cc25780f70b96 0x9c01985d1035a)))) (q (q (q (w 0x3de05480c503a2 0xe5c2e587f70ba1 0x2a447280c501ee 0x35a062c5c70a1a) (w 0x85c33a40f785f6 0x16a435086ce8257 0x314279818f0492 0x14e40b841318152)) (q (w 0x63c08585a300de 0x4cc35d85a28267 0x2a406280330262 0x2a40c680c48263) (w 0x172422384268267 0xba2098c1310266 0x4c428685a3038e 0x9ac07f80f70152))) (q (q (w 0x63c0988233038e 0x171c05480c509e6 0x4c6279822c81ef 0x11e444d849b07b1) (w 0x13cc19685850416 0x42c0c78131043a 0xcc05480c501ee 0xd441a081848067)) (q (w 0x53429740a992a6 0x14340458033018b 0xddc060879281ef 0x4ce45986648263) (w 0xb5a0a2c0d10431 0xde4439813f0dba 0x4fe15081b700de 0x121c26a882f053d))))) (q (q (q (q (w 0x16c0d7827882bf 0x7b40f480b9047a 0xb4a0b8c14d03a6 0x12bc2e9418589e2) (w 0x33c0eb82d6833b 0x1b9a0d4c47309e6 0x7c040823b1236 0x106200fc4f50c1a)) (q (w 0x6ac2e641ad81ee 0xdac18a82548357 0x17441cc8117020a 0xcc25b81ab027e) (w 0x1fcc30c411781ee 0x3dc08b861d096e 0x5d208bc5cb035a 0x11cc1ef874100ae))) (q (q (w 0x45e2868033022e 0x17440d684b70fe9 0x126c0d4413f81ee 0x63c2798473036a) (w 0x6a409f85ca8353 0x45e2868033022e 0x174207bc0f7096d 0xa8c2e285cd0a9e)) (q (w 0x6b4019811701ee 0x6142b240f78aca 0x171c08b803301ee 0x3de08281bc8067) (w 0x45e1a58959110d 0x10b4058803903d9 0x138201cc14d086e 0x2c6278847307a6)))) (q (q (q (w 0x13a41108211131d 0xf7c0d3894d08ce 0xcc2e585d10b8a 0x17041bc81a2827f) (w 0x219c2e0413f827e 0xcc09f81a383e6 0x4fe00085c90492 0x4fc2e781230039)) (q (w 0x259a00ec5d10066 0x1f642e1413f85ca 0x186a00ec01d0353 0x742e441ab8fb2) (w 0x91c2fe401d8002 0x6be06882d8835b 0x3720e1c38706cd 0x172c00e85d30732))) (q (q (w 0x174c1e58942803b 0x170a06ec01d0b82 0x239401980dd0aaa 0xfc405e40dd803a) (w 0x4fc11080a306ce 0xf2c06e896707fa 0xff200ec033003a 0x742e840dd8fbe)) (q (w 0x253200ec5650b9e 0x172c01981a7008a 0x20f42e185c50b82 0x170406385290b82) (w 0x862022c3df003a 0x13540228829018e 0xb3a022c5c1003a 0x1142618247018e)))))) (q (q (q (q (q (w 0x12bc02540458b82 0x17120ebc0330097 0x174c00e81d70b06 0xcc02281bf04f6) (w 0x11412481a2808b 0x7cc43341a38066 0x174c3ec85fd03af 0x68e02280330346)) (q (w 0x76626182490411 0x2ea0f0c5570b81 0x6b416d80eb086a 0x1140d184c303b2) (w 0xb6c1508229003a 0x172c022801d07be 0x6a42a58032808b 0x1140df827b0ba6))) (q (q (w 0x1232022c5d10066 0x2ee0d3898f11fa 0xbc3ab8079003d 0x88410f84af0176) (w 0x145c13a891b08ce 0x11400e84ed0102 0x514306401f8066 0x1141e5801d003e)) (q (w 0x7e2aa8032803b 0x170a040c8e50bf9 0x7400f80810eae 0x174401985f7008a) (w 0x1e6a00ec0010b92 0x4f40f189510442 0x11641484e6803f 0x1f12040c01d00e5)))) (q (q (q (w 0x2042e540bb842a 0x1ddc00787228103 0xf2c00f400f8bfe 0x7e1e583670146) (w 0x1702075c1310101 0x4e42974131835e 0x4e60d385c50e8e 0x170409c851b0b85)) (q (w 0x7407580330b46 0x4c604081310546 0x173c2e2805112d1 0x4e62d185c3034e) (w 0x119c05e80a312a1 0xf2c168822109ce 0x3ac09c84f50b9e 0x2f601980810262))) (q (q (w 0x2f41ba801f0b9d 0x2f601980810262 0xe5c2e9854f012d 0x2f415185c5003a) (w 0x1fb42e2401d8102 0x3ac00e85a301fe 0x3ac2d140bd8066 0xdd41e581e081d7)) (q (w 0xd92098c081017a 0x198209cc2a10e42 0x3fc079861b0176 0x2f41ba801f003a) (w 0x4e409880330102 0x7407f83cb01d6 0x46404080bd06ea 0x14342e88081003a))))) (q (q (q (q (w 0x1dcc016401d8b8e 0xb618e8490803f 0x174a040c5b10ba5 0x2ee00e85c91066) (w 0x17f205ec0010442 0x3ae00085c9041a 0xe6410b8123044d 0x46606382fe81e7)) (q (w 0x1cc05e80f30065 0x6fc13d40bd8b96 0x4c6278875481e7 0x2f41108139803a) (w 0x88409840bd8a1a 0x4c6000801d0b92 0x13c400087550b91 0x20bc3e94145803a))) (q (q (w 0x68e00e848709aa 0x7430d84f309c9 0x6b6122860c8353 0x13543ea80eb0039) (w 0x1f5412285fc81d7 0xec0a941af89aa 0x6ac330403b8abe 0x740af803312ce)) (q (w 0x8e430d41538832 0x7427581c482bf 0x94410a85d30b92 0x68a0d5c001017a) (w 0x42e480eb81d6 0xe6410b82268347 0x1cc01981230346 0x1722039c1ab0b96)))) (q (q (q (w 0x6a20a9c00102a6 0x130c00e87971072 0x4f411f85c907be 0xe6442584a503ba) (w 0x40d580bd02a6 0x1ce2e580730066 0x51411c81ab0b85 0x405d407380e6)) (q (w 0xcc0cd80728177 0xe6440d8072817b 0x172c05e80eb027b 0x66e09e85ca81d7) (w 0x3ae00080eb0b91 0x195a0d4c3df027d 0x6a601981a9121a 0x13ac0d5c90d0cb5))) (q (q (w 0x1064019801d0352 0x66c075850d033a 0x2ee0d680ba81d7 0x171419b853f0b31) (w 0xb5c22e885b093a 0xcc2758477019e 0x7423980730332 0x1cc0d280eb0176)) (q (w 0x159420c819d0066 0x93c01540bb8346 0xeb416b815b08ba 0xe5c40780cf0442) (w 0x6642758477106e 0x1cc00e85d308e6 0xae01980bb01d6 0xec2b3890d072d))))))))) (q (q (q (q (q (q (q (q (w 0x7401580810ba6 0x75400080eb082a 0x112015c0330176 0x54c2e48221106e) (w 0x121c26a802b105e 0x400e80eb08e6 0x172c09e85cb0176 0x17240d781388057)) (q (w 0xee01580bd0002 0x1724278813105a1 0xcc0158001003a 0xcc0af81448067) (w 0xce01d802b017a 0x400e81850b91 0xae2e380330056 0x12c40154033914a))) (q (q (w 0x168a022c5010077 0x41412940738066 0x11444383ad05ca 0x17142e88073020a) (w 0x272022c5c30b96 0xbb4258850107be 0x91a022c0450056 0x22cc2dc40818076)) (q (w 0xac25880330b52 0x16aa04ec02b082e 0x27604e802b114a 0x2ee04e80f10b95) (w 0x25201dc03b0ba5 0xec2e78097020a 0x2562e580bb013a 0x168a04bc8a50b71)))) (q (q (q (w 0x884274409d856a 0x148c05185c10cfe 0xdbc15484ad060e 0xac17e802b008a) (w 0x1160158417008a 0xec05dc12b0b81 0x8cc0e38074817b 0x105c05e804500eb)) (q (w 0x113c05e40458056 0xac20b802b008a 0x2f64598610808b 0xc740df81e50395) (w 0x114015885d0b8a 0x1162e585c10ba2 0xac258822f0b85 0x13d427240cf8b82))) (q (q (w 0x170433f8221019e 0xac02285230146 0x5a2040c081008b 0x1d404040cf807a) (w 0xac02282fd008a 0x170a022c02b082e 0x6340224075812a 0x22cc2e1407580ea)) (q (w 0x11cc3a081748103 0x15e03a804500ae 0x196a03ac4170055 0x198446b83ff096a) (w 0x344114828f0962 0x3fc0de40958056 0xc02685c481d7 0xa3c15a80eb0b46))))) (q (q (q (q (w 0xac114803501fa 0x172c04a80d1048a 0x15c015844f00ae 0xac20b8057018a) (w 0x61407a82c88007 0x13c400c8523098e 0xe01580450006 0x193c1fe886b02a9)) (q (w 0x21ac39440458c0a 0x1984332862f07fa 0x11425885b90c1a 0x11600180330056) (w 0x1ca4028828f08dd 0x182c2ff85a9009b 0x1142e5800301e6 0x3742e740338066))) (q (q (w 0xcc1b880458b82 0x1ca019c0030056 0x21742e28003009a 0x172c2e880330056) (w 0x1ca414782288067 0x14604e802a809b 0xcc028804d0b89 0xac22785d10006)) (q (w 0xa019c5cb0066 0x17fa026c5c3085e 0x173a026c04d017a 0x13cc00185c1027e) (w 0xec039804d057e 0x114001403b8066 0xac01d837110ba 0xad40eb80028077)))) (q (q (q (w 0xcc409802b0076 0xce03a85cb0076 0x25a01dc4b10c19 0xec33f822104ea) (w 0xac01985230146 0xec07985c08077 0x28c001898d0006 0x105c01580330a46)) (q (w 0xcc00c85c50056 0xcc01582fd0056 0x84c2e1400387be 0xb9c04f828a8067) (w 0x20ec16382c100ce 0xee14183710542 0x76a022c0030ba9 0x136101831d0e66))) (q (q (w 0x1460a682310121 0xdb4147804d0b8d 0x221c1f783ad0182 0x1362d185d1063a) (w 0x16c15d828f0195 0x1342e2403d807a 0x14240be82f2809b 0xadc3eb40578762)) (q (w 0x55a033c3ed0622 0xe041d886110f82 0x1ce31680030c62 0x1cc38c831b07d9) (w 0x1f3406d800d0042 0x18c431680d70f76 0xd9a010c0030c46 0x35c0518887075a)))))) (q (q (q (q (q (w 0x34c1c380210ba2 0x382010c3e1009a 0x141a026c1d3018e 0x36c2b5835500ae) (w 0x10442d1405780ce 0x50410185c30802 0x1af40c9406787de 0x23b2039c4050b86)) (q (w 0x1cc2e940758976 0xf8c0a080750b46 0x840228067063e 0x5ec0c8826c80cf) (w 0x6e408d84f90106 0x170c35e85d300d2 0xc440b385a30b16 0xfac0a0830f063e))) (q (q (w 0x84243806707da 0x15ac02b85d48043 0x8406d80490086 0x862e285c70006) (w 0x137a01ec03d0099 0x1542021c4d90496 0x17436d85c10182 0x5ac30d404987c2)) (q (w 0x166c03b82ac809b 0x108402680510462 0xa3c15d803f0046 0x2448e80ed0452) (w 0x3440e180d1007a 0xedc1d680ff07c2 0x1241f283e70b82 0x262e28021008a)))) (q (q (q (w 0x174423680510b9d 0x168c2e180c710fe 0x1b2c33940238406 0x3fc01180c7069a) (w 0x12435080090b82 0x262d18021008a 0x8400481570e71 0x174a004c5c70802)) (q (w 0x4a411b40218366 0x2402582028047 0x8c21580de807b 0xc00485d5007a) (w 0x440e540238b8a 0xf60a686968023 0x6ec0cb814905ad 0x85c027403f89ee))) (q (q (w 0x2c24281348093 0x5442a38429054a 0x2e21b814d03f6 0x5ca025c8c305ad) (w 0x136060823504e2 0x13e06081d30aa1 0x9940428065026d 0x1dac293838480a3)) (q (w 0x7aa02bc1130a6a 0x53402a842908fe 0x10dc214405d886e 0x74c12e4065829a) (w 0x74c0a681ec80cf 0x1ce0f3845880d3 0x44c02982710535 0x16a029c37d03a6))))) (q (q (q (q (w 0xf4086405b8172 0x7a01ec1d3017e 0x8c42a0807b01f2 0x22ba00fc0bf03f2) (w 0x183c3ea86d7032a 0x1de1f1828080eb 0x170203dc1790599 0x20e2e785cd00ca)) (q (w 0xd6c0e484a91276 0x79418e893708ce 0x3440c54085863a 0x48406780da8123) (w 0x2142e84095839a 0x71c00540858802 0x11a449b400b80ba 0x2142ea85d1063a))) (q (q (w 0x8ac08a405d8b96 0x171a042c6d30436 0xac425880238046 0x12442e9832f0b92) (w 0x172c2e8805d063a 0x174c258801c80bb 0xc2e4409780ba 0x27e05d8096813b)) (q (w 0x3dc2e780a70b85 0x27e04b809f00ba 0x174404f802d012d 0x45c06a835c805b) (w 0xaec1d78285014a 0x174414a831d11c6 0x17400180970b92 0x20d2016c5cb005a)))) (q (q (q (w 0x3ea02ec2910626 0x25e14a80ad06ba 0x27e14a84090cf1 0x2012016c02d0b45) (w 0x5b428380a5841e 0x13ec002858f023e 0x252056c02d058a 0xd3c2cf84ab02da)) (q (w 0x71c00587ad058a 0x1984306863d029a 0xac420085c3015a 0x1702005c1410afa) (w 0x2443064095800a 0x10042e180950cc2 0x1fc2e040ad805a 0x2ee13981da8173))) (q (q (w 0x2ec15c828f0191 0x119c02140b98172 0x2a2021c5d50106 0xc642bd804304e6) (w 0x171c03f80b90626 0x2c05685d307c2 0x2e2e4802d0afa 0xac403c84af005d)) (q (w 0x3c042858e805f 0x170c00284fb02b2 0xb425882a7005e 0x6c430a400f8562) (w 0x3e007800a805f 0x3c0d3812312f5 0x1702005c5d30016 0x2242ea400f85fa))))))) (q (q (q (q (q (q (w 0x173c04885c08087 0x10c005407f8b86 0x14f40bf81ce8017 0x18f2021c46900f6) (w 0x10c005407b854e 0xbe01786488017 0x1603c80050c1d 0x2e04e800b0ba9)) (q (w 0x12c433440838276 0x1752042c3550aba 0xefc3354089824a 0x12a42558293083a) (w 0x1c7c0e584510a0a 0x5e14a8213002e 0x173a044c0890105 0x22420085c1014e))) (q (q (w 0x12943b7833e8123 0x7404880330396 0x20c02480830112 0x1d4051809e803b) (w 0x25c20a84d50472 0x13d40058083003a 0x5b4014802d0112 0x22427a858b023e)) (q (w 0x7414a874f005a 0x5c2e140298016 0x2c01683e10052 0x3ea00bc01d0106) (w 0xc6409383bf097a 0xa5400b805d106a 0x22426a8083003a 0x174401683e10016)))) (q (q (q (w 0x29433a400b8b46 0x172200bc0af0d0e 0xc307401d808a 0xc32440298c06) (w 0x53416e402d8cd2 0x85c22b89808093 0x1884001861480bb 0xac42be800880eb)) (q (w 0x5a041c5cb0b92 0x5e0c7810907c2 0x2c00b80950ba5 0xe9c01f40178106) (w 0x49400b85c2807f 0xf341c54017803a 0xd341c882970ba6 0x2c2e5800f0b8e))) (q (q (w 0x17240e584ab002e 0x3c420082110282 0x2e00e8125002e 0x4ea007c0cd0c19) (w 0x2e0058017828e 0x2c091853d12f5 0x5dc45d400b8b46 0xffc14640838422)) (q (w 0x72c03b84068113 0x1de00082950f7e 0xc5c1cd86fd0571 0x180c4a386068123) (w 0x166204ac5ff0c12 0x164c2cb859b128e 0x27628780d6812f 0x18d2017c02f0c81))))) (q (q (q (q (w 0x1432a409f80f6 0x16016802f0006 0xa841ba83cd06c5 0xacc4738162805b) (w 0x190c314864d036e 0x18a2051c09500ca 0x28c04b806500da 0xf3444b406d812a)) (q (w 0x25e13e8600812b 0x170c00180130b81 0xf5c01d82d68147 0x18da01dc85d07ba) (w 0x2c2e24097812e 0xee0db803a814b 0xe341cf85450ad1 0x119c26c82df04fe))) (q (q (w 0x129409684b90dde 0x73c082809700da 0x173c0a083570396 0x1fc10881a106aa) (w 0x173c05282a10076 0xa201dc4010016 0xa84200803b03f6 0x173c1aa80a5036e)) (q (w 0x14b2014c5d30a22 0x5940a18041008e 0x186201dc123033e 0x60c2b886070026) (w 0xc01d84af039e 0x2c2a5812305e6 0x14442e984010052 0x28c02180298ba6)))) (q (q (q (w 0xc2ea84010016 0xee078832f0b92 0x189a020c02b0ab9 0x904023c6110296) (w 0x46100801080db 0x1fe2fe80b30c09 0x4c41080950c2d 0x4e023807f0ba2)) (q (w 0x4405a812f05e5 0x35c06d809d001a 0x13540218012801b 0xd54200800d01fe) (w 0x1ea006c06d013e 0x11ec01780010962 0x1d2006c00d0023 0x441aa800d000a))) (q (q (w 0x1c242998420800b 0x252406c400d804a 0x704096800d016a 0x4040e581cf0952) (w 0x404181410422 0xa401d80050606 0x152c002400d8016 0x2c014803b001a)) (q (w 0x195400c863e800b 0x102001c0030c62 0x1752001c0030962 0xc1a4800d8056) (w 0x174c005803b000a 0x16015863e8007 0xe2d181470005 0x107c1fe88470845)))))) (q (q (q (q (q (w 0x30c14482aa8017 0xa008c0690de6 0x65c02b40138d56 0x9605f80688033) (w 0x1722014c4fd04c1 0xbdc15c40138026 0x4c2e5402f85f2 0xee03880028027)) (q (w 0x1060e9814d11d1 0xa01cc1d30071 0x17430340418082 0x10624482210082) (w 0x104021c0530c19 0x10625880030b96 0xd540208025084d 0x1dfa020c0130006))) (q (q (w 0x18c03e801b0066 0x1a404986f30c3e 0x12c406986a1029a 0x6d400185cb06fa) (w 0x6c01485fc8037 0x187200dc0030b96 0x172c00d860b0126 0x16c0fb401b8006)) (q (w 0x10c40da814d00d2 0x10400d863b084e 0x4c001800106aa 0xce258822e8037) (w 0xa020c4c10035 0x10430f40298052 0x6c2e580330052 0x4ea014c5d10962)))) (q (q (q (w 0x15e00980418206 0x1aec0c784fd0f45 0xa431d80570862 0x172c00083550036) (w 0x1c5200dc0130006 0x172c109898100a6 0x12c402184870006 0x196a014c0030b96)) (q (w 0x12c4014810308e2 0x10e02980028053 0x15e04c80b700e5 0xdf402185fd023a) (w 0x10e00180d30d42 0x44c2e186bb00ad 0xa400185cb06fa 0x4c1aa85650036))) (q (q (w 0xc0b885d48037 0x58407f80868053 0x13c4239846505ae 0x6d4014860f0302) (w 0x15e001800506fa 0x15c333803d0c15 0x22cc042403d8006 0x14258803d0162)) (q (w 0x4c2e580010036 0x14258803d0266 0x4c2e580010036 0x3c0478606807b) (w 0x14c002405786aa 0x15a031c0030002 0x12c401e8063045e 0x172c000801b000a))))) (q (q (q (q (w 0x14021803d8026 0x4c2e5801b0002 0xb0c040861e8087 0x12c401e80430baa) (w 0x172c000801b000a 0x6e25a80058026 0xc1c4af818902dd 0x534032827d00aa)) (q (w 0xe601c843703a6 0xa01ec0e50005 0x4603283070022 0x4401c84850409) (w 0x74c0a68065060e 0x100c0018427012e 0x18fa008c02b086e 0x6c008802b0082))) (q (q (w 0xd542e58001000a 0x4ac04f402b8026 0x1400d80110056 0x4c2e5800106aa) (w 0x9430140018b9e 0xa1c02c40058006 0x6dc15081ef03fa 0x39a002c003000a)) (q (w 0x460e980c703fe 0x41c2c7810f01c5 0x17fc0608367075a 0xdcc26585810022) (w 0x1412480030b92 0xe2002c4150002 0xd542e080030052 0x1242e04011800a)))) (q (q (q (w 0x105400084370022 0xeec2ea4011800a 0x17040a6800303a6 0x181c02e800e8027) (w 0x4400983b500ce 0x105400083550006 0x15d412b4005800a 0xa6c0b780ff0332)) (q (w 0x12c42e081d3029a 0x6dc001806f06fe 0x170c002c033000a 0x4e095857c8023) (w 0x18843a183bb0bf9 0x34c00280130d42 0x29c2ea401b8006 0x4e009801b0b82))) (q (q (w 0x98c133818f09fd 0x19d40888221041e 0xed426a83e10cde 0x42be80030d76) (w 0x1400985c30962 0x9742e0401b882a 0x10540008013076a 0x34c002801b0d42)) (q (w 0xdcc02640058006 0x1aec00285c90027 0x14ea002c0030022 0x201a008c00306f2) (w 0x1b74001837910ca 0xde403781b70542 0x142b2401b8012 0x304077804a804b)))))))) (q (q (q (q (q (w 0x6c012402986f2 0xc20a8001000a 0xf2002c5cf0003 0x6e001829b00b6) (w 0x171414a809100ed 0x170c00282130112 0xc02985c0804b 0x9620080250b96)) (q (w 0x12c433482eb0005 0xce02985ca8057 0x1004012802b001d 0x34c35087a8801f) (w 0xc20086210bfa 0x6c07f8140804b 0x6e00181d306fe 0x3e045800f004a))) (q (q (w 0xc16780bf0005 0x74007808b0baa 0x130402e8060801f 0x1712012c57d001e) (w 0xc0e9802b9122 0x9400780050066 0x6c2e140338006 0x1200dc0250066)) (q (w 0x1600181d30056 0x17c00386f3040d 0x173c0c385d10216 0xed4002837f00de) (w 0x400d80930b96 0xc01281d3001e 0x162b285c90afa 0xd5400e80830b81)))) (q (q (q (w 0x12003c5c3000a 0x4c004400f8076 0x1c35d8005001e 0x53c2e940098006) (w 0xddc2e540138b96 0x5404680a08037 0x3041e68689006a 0x172c29a8173009a)) (q (w 0x44435d80050002 0xc007801b0006 0x60038009000a 0x14000804f0005) (w 0x162e1854b0003 0x1e234800b0001 0x1732004c1ab0001 0xa2005c001121a))) (q (q (w 0xc1bc800100a2 0x173a005c5c10016 0x17440018379000e 0x44022800b0b82) (w 0x7e4035801e800f 0x30408880ef000e 0x1e002800306f2 0x2625884b50011)) (q (w 0xc00980070045 0x407980050012 0x7e43e440018b82 0x17240008003000a) (w 0xeb42a44001802e 0x1600084168007 0x77a003c001096d 0x9c2e140098002))))) (q (q (q (q (w 0xc337400b8002 0x41cb40038446 0x460008224801f 0x7d2009c00104d1) (w 0x40f840158002 0x6e00081d0802f 0x46200ec0010061 0xddc00c40018002)) (q (w 0x854055401989ee 0x2600d8008803f 0xe541de86fb0d4d 0x8e262801b873a) (w 0x171a012c0470c5d 0x1c2e64027800a 0xae00785d28053 0x172c013800f0041))) (q (q (w 0x861ff8524801f 0x97a003c0070b9a 0x30400880e90ee6 0x3c1bb80170226) (w 0x3c00c85d08023 0x5e2e485d30b46 0x7a008c0110b91 0xe00b82230006)) (q (w 0x7c1d68415006d 0x740f682210cde 0xddc06380150002 0xddc00185c1001e) (w 0x17240088017001e 0x62d1800b0b46 0xe015809b0051 0x2e17b82bd0b89)))) (q (q (q (w 0x3c00183390b85 0x1a1c1e6803e8023 0xf8404f836f098e 0x220200ac00f0212) (w 0xaf418782590722 0x542e180790012 0x3c1f08109004a 0x4401480030002)) (q (w 0x13f42a185c6802b 0x5e00780030b86 0x8a004c0090c21 0x24139802f0042) (w 0x26014800f07c2 0x1314010800b0035 0xa4000800f07c2 0x4400a80170012))) (q (q (w 0xc2e140018006 0x57400985c08007 0x400783e10006 0x1592000c5d10b92) (w 0x4001c355000a 0x1e003802a8003 0x262e7802d001d 0x24013854f0b89)) (q (w 0xac00380290002 0x32000c0030b92 0x1000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h22 h28 h44 h52 h58 h59 h60 h64 h78 h79 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u23 := (R u22 (R u21 Z1044 21) 22)
  have u17 := (R u22 (R u21 Z1045 21) 22)
  have u29 := (R u22 (R u21 Z1046 21) 22)
  have u53 := (R u22 (R u21 Z1048 21) 22)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703233 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1434,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4054⟩,⟨(R Z377 u136 136),(R Z1737 u33 33),Z2852,(R Z377 u136 136)⟩,⟨Z794,(R u101 Z1985 101),(R Z3316 u124 124),Z794⟩,⟨(R u22 (R u21 Z1084 21) 22),Z2267,Z3854,(R u22 (R u21 Z1084 21) 22)⟩⟩,⟨⟨(R u1 Z90 1),Z1553,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4078⟩,⟨(R Z510 u78 78),Z1799,(R u57 Z2923 57),(R Z510 u78 78)⟩,⟨Z883,Z2030,Z3471,Z883⟩,⟨(R u22 Z1196 22),Z2356,Z3917,(R u22 Z1196 22)⟩⟩,⟨⟨Z149,(R u79 Z1596 79),Z2686,Z4124⟩,⟨(R u79 Z545 79),Z1865,(R (R Z3129 u29 29) u53 53),(R u79 Z545 79)⟩,⟨(R (R Z959 u17 17) u23 23),(R u57 Z2070 57),Z3632,(R (R Z959 u17 17) u23 23)⟩,⟨(R u57 Z1245 57),(R Z2408 u15 15),(R (R Z3945 u14 14) u78 78),(R u57 Z1245 57)⟩⟩,⟨⟨Z178,Z1648,(R (R Z2801 u86 86) u117 117),Z4152⟩,⟨Z612,(R u37 Z1911 37),(R (R Z3258 u123 123) u125 125),Z612⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2203,Z3689,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2435,Z4024,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1446 u124 124),Z2560,Z4058⟩,⟨(R (R Z429 u10 10) u137 137),Z1754,Z2863,(R (R Z429 u10 10) u137 137)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1997 101),Z3321,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1159 85),(R u37 Z2278 37),Z3872,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1580,(R (R Z2642 u113 113) u123 123),Z4106⟩,⟨Z520,Z1811,(R u57 Z2927 57),Z520⟩,⟨Z898,Z2035,Z3500,Z898⟩,⟨Z1201,Z2369,Z3924,Z1201⟩⟩,⟨⟨Z156,Z1606,(R Z2698 u124 124),Z4131⟩,⟨(R u79 Z550 79),Z1869,Z3178,(R u79 Z550 79)⟩,⟨Z969,Z2117,Z3641,Z969⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,(R (R Z3951 u14 14) u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z184,Z1656,Z2811,Z4167⟩,⟨Z616,(R u101 Z1934 101),(R (R Z3263 u123 123) u125 125),Z616⟩,⟨Z1036,(R (R Z2220 u105 105) u123 123),Z3745,Z1036⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4033,(R (R Z1389 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u22 Z1511 22),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4067⟩,⟨Z488,Z1770,(R (R (R Z2885 u52 52) u64 64) u184 184),Z488⟩,⟨(R u79 Z809 79),Z2016,Z3327,(R u79 Z809 79)⟩,⟨(R u85 Z1169 85),Z2329,Z3903,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u79 Z1585 79),(R (R Z2646 u113 113) u123 123),Z4113⟩,⟨Z532,Z1818,(R u122 (R u121 Z2978 121) 122),Z532⟩,⟨Z923,Z2048,Z3557,Z923⟩,⟨Z1216,Z2385,Z3931,Z1216⟩⟩,⟨⟨Z161,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2767,Z4137⟩,⟨(R u79 Z557 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z557 79)⟩,⟨Z982,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3649,Z982⟩,⟨Z1331,(R u79 Z2417 79),(R (R Z3957 u14 14) u78 78),Z1331⟩⟩,⟨⟨Z190,Z1723,(R (R Z2832 u23 23) u53 53),Z190⟩,⟨(R u79 Z751 79),Z1958,Z3298,(R u79 Z751 79)⟩,⟨Z1041,Z2251,Z3756,Z1041⟩,⟨Z1421,Z2480,Z4041,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1527,Z2610,Z4071⟩,⟨Z500,Z1782,Z2906,Z500⟩,⟨(R u79 Z813 79),Z2023,Z3359,(R u79 Z813 79)⟩,⟨Z1182,Z2341,Z3910,Z1182⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1589 79),Z2679,Z4117⟩,⟨Z541,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u122 (R u121 Z2982 121) 122),Z541⟩,⟨Z936,Z2054,Z3608,Z936⟩,⟨Z1227,Z2394,Z3938,Z1227⟩⟩,⟨⟨Z172,Z1635,Z2790,Z4144⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1905,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z989,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3665,Z989⟩,⟨Z1355,(R u79 Z2424 79),Z4018,Z1355⟩⟩,⟨⟨(R u79 Z343 79),Z1730,Z2841,(R u79 Z343 79)⟩,⟨(R u79 Z771 79),(R u37 Z1969 37),Z3305,(R u79 Z771 79)⟩,⟨(R u22 (R u21 Z1078 21) 22),Z2258,Z3820,(R u22 (R u21 Z1078 21) 22)⟩,⟨Z1426,Z2485,Z4048,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1437,Z2541,Z4055⟩,⟨Z404,Z1749,(R Z2855 u117 117),Z404⟩,⟨Z795,(R u101 Z1986 101),Z3317,Z795⟩,⟨(R u22 (R u21 Z1085 21) 22),(R Z2270 u124 124),Z3866,(R u22 (R u21 Z1085 21) 22)⟩⟩,⟨⟨(R u1 Z91 1),Z1560,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4103⟩,⟨Z512,Z1800,(R u57 Z2924 57),Z512⟩,⟨(R u22 Z894 22),Z2031,Z3473,(R u22 Z894 22)⟩,⟨(R u22 Z1197 22),Z2358,(R (R Z3918 u14 14) u78 78),(R u22 Z1197 22)⟩⟩,⟨⟨Z150,Z1597,Z2689,Z4125⟩,⟨Z546,Z1866,Z3158,Z546⟩,⟨(R (R Z962 u17 17) u23 23),(R u57 Z2074 57),Z3633,(R (R Z962 u17 17) u23 23)⟩,⟨(R u57 Z1251 57),Z2409,(R (R Z3946 u14 14) u78 78),(R u57 Z1251 57)⟩⟩,⟨⟨Z181,Z1653,(R (R Z2802 u86 86) u117 117),Z4153⟩,⟨Z613,(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125),Z613⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z2217 u105 105) u123 123),Z3690,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2437,Z4025,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1475 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4061⟩,⟨(R u65 Z434 65),(R Z1761 u97 97),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z434 65)⟩,⟨(R (R Z800 u14 14) u15 15),(R u101 Z1998 101),Z3322,(R (R Z800 u14 14) u15 15)⟩,⟨(R u85 Z1166 85),(R u37 Z2284 37),(R (R Z3896 u14 14) u78 78),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1582 79),(R Z2643 u113 113),Z4107⟩,⟨Z521,(R Z1813 u97 97),(R u57 Z2928 57),Z521⟩,⟨Z899,Z2042,Z3501,Z899⟩,⟨Z1202,(R Z2380 u78 78),Z3925,Z1202⟩⟩,⟨⟨Z158,Z1609,Z2753,Z4132⟩,⟨Z554,Z1870,(R (R (R Z3179 u58 58) u64 64) u190 190),Z554⟩,⟨Z970,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3642,Z970⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2414,(R (R Z3952 u14 14) u78 78),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z185,Z1657,Z2812,Z185⟩,⟨Z617,(R u101 Z1936 101),Z3292,Z617⟩,⟨Z1037,(R Z2221 u123 123),Z3746,Z1037⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4034,(R (R Z1390 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1513,(R Z2590 u113 113),Z4068⟩,⟨Z489,Z1771,Z2889,Z489⟩,⟨(R u79 Z810 79),Z2017,Z3328,(R u79 Z810 79)⟩,⟨(R u85 Z1170 85),Z2330,Z3906,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1586,Z2674,Z4114⟩,⟨(R Z533 u15 15),Z1819,(R u122 (R u121 Z2979 121) 122),(R Z533 u15 15)⟩,⟨Z924,Z2049,Z3560,Z924⟩,⟨Z1217,Z2387,Z3932,Z1217⟩⟩,⟨⟨Z162,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u22 Z2768 22),Z4139⟩,⟨Z565,(R u101 Z1889 101),(R Z3208 u125 125),Z565⟩,⟨(R Z983 u81 81),(R Z2165 u105 105),Z3651,(R Z983 u81 81)⟩,⟨(R Z1335 u89 89),(R u79 Z2418 79),(R (R Z3959 u14 14) u78 78),(R Z1335 u89 89)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z1726,Z2837,(R (R (R Z294 u69 69) u78 78) u86 86)⟩,⟨(R u79 Z754 79),(R u37 Z1959 37),Z3299,(R u79 Z754 79)⟩,⟨(R u85 Z1066 85),Z2253,Z3765,(R u85 Z1066 85)⟩,⟨Z1422,Z2482,Z4042,Z1422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1530,Z2613,Z4072⟩,⟨Z501,Z1785,Z2907,Z501⟩,⟨Z820,Z2025,Z3427,Z820⟩,⟨(R u22 Z1193 22),Z2343,Z3911,(R u22 Z1193 22)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1591 79),Z2680,Z4120⟩,⟨Z542,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3106 57),Z542⟩,⟨Z944,Z2055,Z3611,Z944⟩,⟨Z1228,Z2399,Z3939,Z1228⟩⟩,⟨⟨Z175,Z1636,Z2791,Z4146⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u37 Z1906 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z990,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3666,Z990⟩,⟨Z1358,Z2425,Z4019,Z1358⟩⟩,⟨⟨(R Z349 u69 69),Z1732,Z2849,(R Z349 u69 69)⟩,⟨(R u79 Z772 79),(R u37 Z1970 37),Z3306,(R u79 Z772 79)⟩,⟨(R u22 (R u21 Z1080 21) 22),Z2260,Z3823,(R u22 (R u21 Z1080 21) 22)⟩,⟨Z1428,Z2486,Z4049,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1442 u124 124),Z2547,Z4056⟩,⟨Z406,Z1750,(R Z2856 u117 117),Z406⟩,⟨Z796,(R u101 Z1987 101),Z3318,Z796⟩,⟨(R u85 Z1156 85),(R Z2272 u124 124),Z3868,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1574 u15 15) u23 23) u29 29),Z2639,Z4104⟩,⟨Z515,Z1808,(R u57 Z2925 57),Z515⟩,⟨(R u22 Z896 22),Z2033,Z3475,(R u22 Z896 22)⟩,⟨Z1199,Z2366,Z3922,Z1199⟩⟩,⟨⟨Z151,(R u79 Z1598 79),Z2692,Z4126⟩,⟨Z547,Z1867,Z3166,Z547⟩,⟨Z967,(R u57 Z2076 57),Z3635,Z967⟩,⟨(R (R Z1256 u17 17) u29 29),Z2411,(R (R Z3949 u14 14) u78 78),(R (R Z1256 u17 17) u29 29)⟩⟩,⟨⟨Z182,Z1654,(R (R Z2804 u86 86) u117 117),Z4163⟩,⟨Z614,(R u101 Z1932 101),(R (R Z3260 u123 123) u125 125),Z614⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2218 u105 105),Z3694,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1375,Z2439,Z4026,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1496 u89 89) u125 125),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4063⟩,⟨(R u65 Z437 65),(R Z1763 u97 97),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z437 65)⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z2000 101),Z3323,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1167 85),(R u37 Z2287 37),Z3901,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1583,(R (R Z2644 u113 113) u123 123),Z4110⟩,⟨Z522,(R Z1814 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z522⟩,⟨(R u22 Z900 22),Z2043,Z3505,(R u22 Z900 22)⟩,⟨Z1213,Z2382,Z3929,Z1213⟩⟩,⟨⟨Z159,Z1614,Z2764,Z4133⟩,⟨(R u79 Z555 79),(R u37 Z1873 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z555 79)⟩,⟨Z971,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3644,Z971⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u79 Z2415 79),(R (R Z3953 u14 14) u78 78),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z186,Z1658,Z2814,Z186⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29),(R u101 Z1937 101),Z3293,(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29)⟩,⟨Z1039,(R (R Z2222 u105 105) u123 123),Z3749,Z1039⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4035,(R (R Z1391 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u22 Z1515 22),Z2594,Z4069⟩,⟨Z495,Z1773,Z2896,Z495⟩,⟨(R u79 Z811 79),Z2019,Z3351,(R u79 Z811 79)⟩,⟨(R u85 Z1171 85),Z2335,Z3907,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1587 79),Z2676,Z4115⟩,⟨(R Z538 u15 15),Z1822,(R u122 (R u121 Z2980 121) 122),(R Z538 u15 15)⟩,⟨Z925,Z2051,Z3561,Z925⟩,⟨Z1225,Z2388,Z3933,Z1225⟩⟩,⟨⟨Z163,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2770,Z4140⟩,⟨Z570,(R u101 Z1895 101),Z3211,Z570⟩,⟨(R Z985 u81 81),Z2170,Z3661,(R Z985 u81 81)⟩,⟨Z1341,Z2420,(R (R Z3960 u14 14) u78 78),Z1341⟩⟩,⟨⟨(R u79 Z334 79),Z1727,Z2839,(R u79 Z334 79)⟩,⟨(R u79 Z756 79),(R u37 Z1960 37),Z3300,(R u79 Z756 79)⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u117 117),Z2254,Z3773,(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u117 117)⟩,⟨Z1423,Z2483,Z4043,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1539,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4075⟩,⟨Z505,(R Z1788 u33 33),Z2909,Z505⟩,⟨Z822,Z2028,Z3449,Z822⟩,⟨(R u22 Z1194 22),Z2346,Z3914,(R u22 Z1194 22)⟩⟩,⟨⟨Z141,Z1592,Z2683,Z4122⟩,⟨(R u79 Z543 79),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z3111 57),(R u79 Z543 79)⟩,⟨Z945,Z2057,Z3612,Z945⟩,⟨(R Z1231 u86 86),(R Z2404 u15 15),(R (R Z3943 u14 14) u78 78),(R Z1231 u86 86)⟩⟩,⟨⟨Z176,Z1646,Z2793,Z4147⟩,⟨Z592,(R u37 Z1907 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z592⟩,⟨Z992,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3668,Z992⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z4022,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z373,(R Z1734 u33 33),Z2850,Z373⟩,⟨(R u79 Z775 79),(R u37 Z1972 37),Z3310,(R u79 Z775 79)⟩,⟨(R u22 (R u21 Z1081 21) 22),Z2262,Z3824,(R u22 (R u21 Z1081 21) 22)⟩,⟨Z1431,Z2487,Z4050,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1444 u124 124),Z2551,Z4057⟩,⟨(R u1 Z420 1),Z1753,Z2859,(R u1 Z420 1)⟩,⟨Z797,(R u101 Z1996 101),Z3319,Z797⟩,⟨(R u85 Z1158 85),(R Z2275 u124 124),Z3871,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1579 u15 15) u23 23) u29 29),(R (R Z2641 u113 113) u123 123),Z4105⟩,⟨Z516,Z1809,(R u57 Z2926 57),Z516⟩,⟨Z897,Z2034,Z3498,Z897⟩,⟨Z1200,Z2367,Z3923,Z1200⟩⟩,⟨⟨Z155,(R u79 Z1599 79),(R Z2695 u124 124),Z4129⟩,⟨Z548,Z1868,Z3168,Z548⟩,⟨Z968,(R u57 Z2080 57),Z3637,Z968⟩,⟨Z1288,(R u79 Z2412 79),(R (R Z3950 u14 14) u78 78),Z1288⟩⟩,⟨⟨Z183,Z1655,Z2806,Z4164⟩,⟨Z615,(R u101 Z1933 101),(R Z3261 u125 125),Z615⟩,⟨Z1027,(R (R Z2219 u105 105) u123 123),Z3742,Z1027⟩,⟨(R Z1388 u89 89),Z2444,Z4032,(R Z1388 u89 89)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1500,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4064⟩,⟨(R u65 Z443 65),Z1765,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z443 65)⟩,⟨(R u79 Z808 79),Z2011,Z3325,(R u79 Z808 79)⟩,⟨(R u85 Z1168 85),(R (R Z2325 u105 105) u125 125),Z3902,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1584,(R Z2645 u123 123),Z4112⟩,⟨Z528,(R Z1817 u97 97),(R u122 (R u121 Z2977 121) 122),Z528⟩,⟨(R u22 Z901 22),Z2045,Z3506,(R u22 Z901 22)⟩,⟨Z1215,Z2383,Z3930,Z1215⟩⟩,⟨⟨Z160,Z1620,(R u22 Z2766 22),Z4134⟩,⟨(R u79 Z556 79),(R u37 Z1879 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z556 79)⟩,⟨Z980,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3645,Z980⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2416,(R (R Z3954 u14 14) u78 78),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z187,Z1712,(R (R Z2829 u23 23) u53 53),Z187⟩,⟨(R u79 Z660 79),Z1957,Z3294,(R u79 Z660 79)⟩,⟨Z1040,Z2250,Z3752,Z1040⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4038,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u22 Z1518 22),Z2606,Z4070⟩,⟨Z499,Z1774,Z2901,Z499⟩,⟨(R u79 Z812 79),Z2022,Z3352,(R u79 Z812 79)⟩,⟨Z1180,Z2340,Z3908,Z1180⟩⟩,⟨⟨(R u65 Z128 65),Z1588,Z2677,Z4116⟩,⟨(R u79 Z539 79),Z1831,(R u122 (R u121 Z2981 121) 122),(R u79 Z539 79)⟩,⟨(R (R Z930 u81 81) u86 86),Z2053,Z3606,(R (R Z930 u81 81) u86 86)⟩,⟨Z1226,Z2390,Z3936,Z1226⟩⟩,⟨⟨Z164,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u22 Z2771 22),Z4141⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3227,(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R Z988 u81 81),Z2188,Z3663,(R Z988 u81 81)⟩,⟨Z1353,(R u79 Z2421 79),Z4017,Z1353⟩⟩,⟨⟨(R u79 Z335 79),Z1729,Z2840,(R u79 Z335 79)⟩,⟨(R u79 Z757 79),(R u37 Z1961 37),Z3304,(R u79 Z757 79)⟩,⟨(R u22 (R u21 Z1077 21) 22),Z2256,Z3774,(R u22 (R u21 Z1077 21) 22)⟩,⟨Z1425,Z2484,Z4046,Z1425⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1550 u78 78) u86 86),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4077⟩,⟨(R Z506 u78 78),Z1796,Z2910,(R Z506 u78 78)⟩,⟨Z823,Z2029,Z3470,Z823⟩,⟨(R u22 Z1195 22),(R Z2353 u14 14),Z3916,(R u22 Z1195 22)⟩⟩,⟨⟨Z148,(R u79 Z1595 79),Z2685,Z4123⟩,⟨(R u79 Z544 79),Z1857,(R u57 Z3117 57),(R u79 Z544 79)⟩,⟨Z946,(R u57 Z2067 57),Z3613,Z946⟩,⟨(R u57 Z1239 57),(R Z2406 u15 15),(R (R Z3944 u14 14) u78 78),(R u57 Z1239 57)⟩⟩,⟨⟨Z177,Z1647,Z2796,Z4150⟩,⟨Z606,(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z606⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3670,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z4023,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z376 u136 136),(R Z1735 u33 33),Z2851,(R Z376 u136 136)⟩,⟨Z777,(R u37 Z1973 37),(R Z3311 u124 124),Z777⟩,⟨(R u22 (R u21 Z1083 21) 22),Z2264,Z3825,(R u22 (R u21 Z1083 21) 22)⟩,⟨Z1432,(R u57 Z2490 57),Z4053,Z1432⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
