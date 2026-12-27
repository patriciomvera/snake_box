import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 139103053652125) (lf 3514795)) (node (lf 1155085) (lf 9298010295745849426076) (lf 128108608659625) (lf 109961632350236)) (node (lf 17044376608787) (lf 127008023109831) (lf 17181909224) (lf 117659824472116)) (node (lf 56628540203047) (lf 6510223433) (lf 3309867) (lf 126459138850916))) (node (node (lf 2483101701) (lf 11879653521) (lf 123710025195735) (lf 3309933)) (node (lf 927837191354310790) (lf 12819341489) (lf 1007723) (lf 109961766567966)) (node (lf 85837127537679366701088780) (lf 12175328519692063703106) (lf 17249050873) (lf 12214689846)) (node (lf 10920724719606218145800) (lf 1744981) (lf 3522871) (lf 10920724719606218145800))) (node (node (lf 4764803079) (lf 11437260579666835947558) (lf 1585320401457250336) (lf 3539321)) (node (lf 29139004465157) (lf 46734412161093) (lf 131407344877774) (lf 1597603)) (node (lf 1297054836638056464) (lf 7315628109) (lf 3383707) (lf 16643981379)) (node (lf 1925295) (lf 188022797295686) (lf 3408201) (lf 1925295))) (node (node (lf 9740205138888510980100) (lf 12685107355) (lf 1603340847750348836) (lf 9664225296)) (node (lf 7822230220957683957892) (lf 8412670172895966150788) (lf 2040037) (lf 11274838056)) (node (lf 99517413531813) (lf 7449731087) (lf 3178789) (lf 14227955796)) (node (lf 11611185293) (lf 53332555767885) (lf 3539285) (lf 11611185293)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 6510338139) (lf 3342691)) (node (lf 95118293082253) (lf 4228341791) (lf 136904835899593) (lf 126454307012636)) (node (lf 102815008792731) (lf 1646665) (lf 141304224522429) (lf 12080472116)) (node (lf 88859811120685952352403462) (lf 123709085573321) (lf 3178801) (lf 16913301604))) (node (node (lf 4630814725) (lf 3557187603) (lf 123710025097375) (lf 3441009)) (node (lf 936845489248256140) (lf 17181425852) (lf 7315693645) (lf 125354929586206)) (node (lf 990895282651873428) (lf 1925325) (lf 3162371) (lf 13422362691)) (node (lf 792726454291169416) (lf 51132995510293) (lf 3350935) (lf 792726454291169416))) (node (node (lf 11208302727) (lf 1396149973036711974) (lf 140752589668572) (lf 3359103)) (node (lf 10182836931262867980292) (lf 46734143692805) (lf 202317522370640) (lf 14362632278)) (node (lf 811043) (lf 14027432077) (lf 3490067) (lf 116561655005256)) (node (lf 3288703013) (lf 1794139) (lf 3162443) (lf 3288703013))) (node (node (lf 13490004103) (lf 33539064504349) (lf 1612349146651181126) (lf 117657408552976)) (node (lf 1302663) (lf 56630687899719) (lf 2072789) (lf 117659019165736)) (node (lf 125905424130181) (lf 16040730831) (lf 3227943) (lf 123159664394326)) (node (lf 3288719399) (lf 12839366271999406604316) (lf 3473751) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 6510338127) (lf 3457381)) (node (lf 918828892453707908) (lf 4228243487) (lf 1117020816129425608) (lf 16912711708)) (node (lf 981886983818403986) (lf 1477224663142137864) (lf 8255299647) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 3473717) (lf 16643981419))) (node (node (lf 13221568645) (lf 33538661720085) (lf 1843297) (lf 3391859)) (node (lf 10109185075051814354963) (lf 1597507) (lf 1067481769849749676) (lf 136350046027806)) (node (lf 10551960982613844549658) (lf 1794243) (lf 3252619) (lf 14362894422)) (node (lf 1044931881915941000) (lf 12544200348022960848916) (lf 3260741) (lf 1044931881915941000))) (node (node (lf 13356032135) (lf 66524279136297) (lf 6913040483) (lf 3506559)) (node (lf 14295408787) (lf 97926681079912863791333380) (lf 1007715) (lf 15436374118)) (node (lf 29140078370853) (lf 1695823) (lf 3522845) (lf 13422649416)) (node (lf 3020201997) (lf 14967087323) (lf 3293515) (lf 3020201997))) (node (node (lf 11342520453) (lf 12685107357) (lf 131407143297191) (lf 86871887822876)) (node (lf 1761415) (lf 56630687883271) (lf 1745077) (lf 15771959336)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 3408169) (lf 15772336214)) (node (lf 3154436111) (lf 139103053766813) (lf 3277149) (lf 3154436111)))) (node (node (node (lf 1597587) (lf 11879702697) (lf 6376087583) (lf 3424615)) (node (lf 9961593105863934074886) (lf 12819292335) (lf 1925227) (lf 98966650126366)) (node (lf 51129505521685) (lf 1044945627757707400) (lf 210014909087806) (lf 117659958689846)) (node (lf 22542605918217) (lf 6107603027) (lf 3408183) (lf 16913465464))) (node (node (lf 13221666949) (lf 11363464594523139899412) (lf 1585320401457348688) (lf 3424633)) (node (lf 1220629) (lf 811075) (lf 7449927727) (lf 12080930868)) (node (lf 18144022470673) (lf 5436448837) (lf 3416479) (lf 15302418532)) (node (lf 1433773) (lf 1761367) (lf 3227975) (lf 1433773))) (node (node (lf 40133315338245) (lf 4094124083) (lf 59930162274341) (lf 10939924496)) (node (lf 14295474325) (lf 117111478853765) (lf 811059) (lf 2064419)) (node (lf 55528894341157) (lf 6375989319) (lf 3490079) (lf 117661971955796)) (node (lf 11879686309) (lf 1810525) (lf 3375445) (lf 11879686309))) (node (node (lf 13490069641) (lf 16980091061) (lf 127558852591782) (lf 98966515908636)) (node (lf 14429905055) (lf 118211393167559) (lf 25233924152) (lf 12080144436)) (node (lf 56628003282983) (lf 6510223439) (lf 3162411) (lf 15033262176)) (node (lf 91277957943850287122137102) (lf 139103322218701) (lf 3408225) (lf 91277957943850287122137102))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 9298154428528259072156) (lf 3539297)) (node (lf 24740957921293) (lf 1564735) (lf 136904835915977) (lf 116558702215196)) (node (lf 32437673631771) (lf 7896134315035445444742) (lf 1007707) (lf 123157382692916)) (node (lf 56628540137479) (lf 53331750363153) (lf 3326251) (lf 15301697636))) (node (node (lf 4630585349) (lf 797232803100295312) (lf 123710025195679) (lf 3342701)) (node (lf 1187857) (lf 17248542897) (lf 1941739) (lf 116558836432926)) (node (lf 85837127663781805736230924) (lf 1695949) (lf 17249050849) (lf 15772074038)) (node (lf 10920724719606218129416) (lf 51132995625029) (lf 3277117) (lf 10920724719606218129416))) (node (node (lf 4765048839) (lf 1396149973103861810) (lf 1585320401323032608) (lf 3187075)) (node (lf 46731190509573) (lf 55530505183301) (lf 131407344681134) (lf 14227767331)) (node (lf 303139) (lf 100344827939109294114897932) (lf 3178761) (lf 16644595832)) (node (lf 1925307) (lf 1540282755446358086) (lf 3424585) (lf 1925307))) (node (node (lf 9731907719) (lf 12819325083) (lf 1062977070777794724) (lf 13087408144)) (node (lf 1302675) (lf 1630279) (lf 2040021) (lf 13087604776)) (node (lf 95119098552453) (lf 100949364644900102929432590) (lf 3195173) (lf 15772319828)) (node (lf 15906349229) (lf 53332555767837) (lf 3359063) (lf 15906349229)))) (node (node (node (lf 1204357) (lf 1450033) (lf 53332690001999) (lf 3375461)) (node (lf 112710479126669) (lf 34638307647519) (lf 136904835899561) (lf 10469859356)) (node (lf 120407194837147) (lf 1477224663142154308) (lf 16980353213) (lf 15772057652)) (node (lf 127005875314855) (lf 123709085573265) (lf 3326257) (lf 15772467302))) (node (node (lf 9463472261) (lf 3959873587) (lf 122610245099679) (lf 3457393)) (node (lf 936845489248256136) (lf 140750240579760) (lf 7315693613) (lf 126454441230366)) (node (lf 990895282651824268) (lf 1695939) (lf 3187075) (lf 14227767363)) (node (lf 1044931881915957412) (lf 1531274456545771588) (lf 3547567) (lf 1044931881915957412))) (node (node (lf 13355786375) (lf 12752183462) (lf 1153045214564942032) (lf 3383707)) (node (lf 10182981046450943836164) (lf 55531042086981) (lf 202317522370608) (lf 15033172003)) (node (lf 1351843) (lf 14832738501) (lf 3522835) (lf 117661166649416)) (node (lf 4094042157) (lf 6376104027) (lf 3195211) (lf 4094042157))) (node (node (lf 110512261111943) (lf 33538661785629) (lf 1612349146651181094) (lf 15771762704)) (node (lf 1499295) (lf 47833655336967) (lf 2072757) (lf 123156577386536)) (node (lf 125906229436549) (lf 14027448463) (lf 3309863) (lf 125358687682646)) (node (lf 4228259887) (lf 123709890978005) (lf 3490135) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 3288703017) (lf 53332689936415) (lf 3506533)) (node (lf 1171471) (lf 11732412989545260630046) (lf 1049465172316979368) (lf 10603487262)) (node (lf 981886983952621714) (lf 128107132035209) (lf 8255168575) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 1008921229322191048) (lf 3506485) (lf 16644923512))) (node (node (lf 10000375941) (lf 11363464596172608782372) (lf 53332690051105) (lf 3252619)) (node (lf 1220755) (lf 565315) (lf 1957999) (lf 16912728094)) (node (lf 10551960982613844549646) (lf 1925339) (lf 3293443) (lf 15033172035)) (node (lf 876591) (lf 1531274456545656852) (lf 3342661) (lf 876591))) (node (node (lf 1122313) (lf 66524279119913) (lf 106993846205060452603936802) (lf 3539327)) (node (lf 117108525670547) (lf 97926681115943859833552900) (lf 1007699) (lf 1925283)) (node (lf 55528357437477) (lf 5436465223) (lf 3359007) (lf 15772221512)) (node (lf 7315234853) (lf 14832853147) (lf 3342667) (lf 7315234853))) (node (node (lf 13490004101) (lf 16980091067) (lf 130857454854342) (lf 10469269532)) (node (lf 1761463) (lf 98530627489893313900199942) (lf 2039929) (lf 136350717116456)) (node (lf 8412526040113556504708) (lf 1712209) (lf 3457321) (lf 136353804124246)) (node (lf 7449468967) (lf 123709890928845) (lf 3342685) (lf 7449468967)))) (node (node (node (lf 873787397950718084) (lf 11879702673) (lf 6376054863) (lf 3457383)) (node (lf 87420906365063) (lf 12819292319) (lf 893035) (lf 100066161770526)) (node (lf 33537319477261) (lf 1044949476249747592) (lf 210014908956734) (lf 123157516910646)) (node (lf 26940786663433) (lf 5704933395) (lf 3424567) (lf 26940786663433))) (node (node (lf 13221798021) (lf 11363464596172608667668) (lf 12986944728738600452128) (lf 3449251)) (node (lf 29139004465171) (lf 1614019) (lf 909391) (lf 12214255651)) (node (lf 53328528793629) (lf 6241787981) (lf 3449251) (lf 15436636262)) (node (lf 1532077) (lf 1540282755446358086) (lf 3293511) (lf 1532077))) (node (node (lf 40134925950981) (lf 4094124059) (lf 1603340847750594628) (lf 92368640737296)) (node (lf 12147925125) (lf 125907571875973) (lf 679987) (lf 2064547)) (node (lf 55528894275589) (lf 7449731143) (lf 3522847) (lf 123159530176596)) (node (lf 11879686285) (lf 53332555817045) (lf 3391829) (lf 11879686285))) (node (node (lf 110512261177481) (lf 12684992669) (lf 130857387475110) (lf 100066027552796)) (node (lf 963870386419810438) (lf 127008023060679) (lf 25233924152) (lf 13087703092)) (node (lf 30239321546759) (lf 53331750395977) (lf 3195179) (lf 15772418144)) (node (lf 11879702695) (lf 123709890863261) (lf 3440993) (lf 11879702695))))) (node (node (node (node (lf 548871) (lf 12819226767) (lf 1826911) (lf 3228003)) (node (lf 86321394720901) (lf 34638576148511) (lf 136904835915945) (lf 117658213859356)) (node (lf 10404369013426501148690) (lf 8486430125394151096454) (lf 1007675) (lf 125356405981236)) (node (lf 88858040197222780681601030) (lf 5436416017) (lf 3440941) (lf 15772450916))) (node (node (lf 2483200005) (lf 3691421747) (lf 123710025162959) (lf 3285391)) (node (lf 26940249612297) (lf 17248526513) (lf 1958123) (lf 117658348077086)) (node (lf 121508719730837) (lf 1679555) (lf 17249018081) (lf 136351656640566)) (node (lf 128104984289447) (lf 51132995624981) (lf 3326269) (lf 128104984289447))) (node (node (lf 9597689991) (lf 1396146674501828646) (lf 123710025212113) (lf 3219847)) (node (lf 46732801187861) (lf 42336097181701) (lf 7449976913) (lf 14228414548)) (node (lf 319523) (lf 14027432133) (lf 3244303) (lf 2064451)) (node (lf 1053944579064430754) (lf 14967038151) (lf 3457353) (lf 1053944579064430754))) (node (node (lf 110510650499207) (lf 104466222637210) (lf 1892455) (lf 109960827043856)) (node (lf 1499283) (lf 47834058006599) (lf 2039989) (lf 109962437656616)) (node (lf 99517145063557) (lf 14027448519) (lf 3227941) (lf 136353669906516)) (node (lf 15906218125) (lf 53332555702301) (lf 3408215) (lf 15906218125)))) (node (node (node (lf 1335429) (lf 26941189333009) (lf 6510338135) (lf 3391845)) (node (lf 112711552868493) (lf 4228309039) (lf 128108474212521) (lf 15771861020)) (node (lf 120407060603027) (lf 1477220814650114056) (lf 1153060608667254972) (lf 136351522422836)) (node (lf 127004935774343) (lf 123709085556937) (lf 3375413) (lf 136354877866086))) (node (node (lf 10000343173) (lf 3691405331) (lf 1008928926708908190) (lf 3482023)) (node (lf 936845489248239752) (lf 17181425840) (lf 7315497005) (lf 10604077086)) (node (lf 1302559) (lf 1794255) (lf 3195139) (lf 14228676692)) (node (lf 1044928033423917192) (lf 1531274456545771540) (lf 3178821) (lf 1044928033423917192))) (node (node (lf 1368199) (lf 31339772813353) (lf 140752589668560) (lf 3408255)) (node (lf 10537312403) (lf 55531042021381) (lf 202317522141232) (lf 15033720928)) (node (lf 1368227) (lf 14832738445) (lf 3178773) (lf 125357748158536)) (node (lf 7315267629) (lf 6376087635) (lf 3244363) (lf 7315267629))) (node (node (lf 9731907717) (lf 1423171021246398492) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 1761439) (lf 56629748359175) (lf 1876181) (lf 125355600674856)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 3326247) (lf 126458199326806)) (node (lf 7449485359) (lf 139103322218715) (lf 3539287) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 3288670225) (lf 6510338079) (lf 3539301)) (node (lf 17043571204103) (lf 12819325111) (lf 1117020816129196200) (lf 10940039198)) (node (lf 1286173) (lf 1044949476249747652) (lf 7449862207) (lf 109963377180726)) (node (lf 8486322024707295297670) (lf 941365585509941392) (lf 3522869) (lf 2064491))) (node (node (lf 11074117765) (lf 11363464596172608782356) (lf 53332689952801) (lf 3375481)) (node (lf 10403094675) (lf 581699) (lf 909415) (lf 11275624488)) (node (lf 10551960982613777399822) (lf 1053962173398220994) (lf 3326211) (lf 15033983072)) (node (lf 876603) (lf 121510330671253) (lf 3162439) (lf 876603))) (node (node (lf 40133315338247) (lf 1531963) (lf 1876069) (lf 85771570872336)) (node (lf 10537312389) (lf 117111747322053) (lf 1007667) (lf 16643981347)) (node (lf 29139809902597) (lf 6376005711) (lf 3408159) (lf 136352864600136)) (node (lf 7315365933) (lf 14967070875) (lf 3490125) (lf 7315365933))) (node (node (lf 110512261111941) (lf 12685058221) (lf 130857454854310) (lf 10940022812)) (node (lf 14429905043) (lf 98531217785703672605851654) (lf 3080313) (lf 16912810024)) (node (lf 1368103) (lf 53331750412361) (lf 3506473) (lf 16913186902)) (node (lf 4228243471) (lf 139103322218709) (lf 3318163) (lf 4228243471)))) (node (node (node (lf 1089541) (lf 11879686313) (lf 6376054815) (lf 3506535)) (node (lf 113809185431687) (lf 12819226783) (lf 909419) (lf 10603749406)) (node (lf 51131384602653) (lf 647245) (lf 210014103650366) (lf 125356540198966)) (node (lf 10920724719606218145828) (lf 6107619411) (lf 3473719) (lf 10920724719606218145828))) (node (node (lf 7231862348606289805445) (lf 103366241058964) (lf 1585320401457348640) (lf 3473785)) (node (lf 46731190509587) (lf 1630403) (lf 909359) (lf 12215148598)) (node (lf 53328528793617) (lf 6241755205) (lf 3514795) (lf 1925187)) (node (lf 1925293) (lf 188022797295698) (lf 3342663) (lf 1925293))) (node (node (lf 40134926016521) (lf 4228341811) (lf 1603340847750594596) (lf 98965710602256)) (node (lf 14295408773) (lf 125908377247941) (lf 1666398938913718322) (lf 98967321215016)) (node (lf 88255274378863047984037892) (lf 5302181903) (lf 3211553) (lf 125358553464916)) (node (lf 15906250925) (lf 53332555816989) (lf 3473749) (lf 15906250925))) (node (node (lf 13490266249) (lf 16980091053) (lf 136904835916005) (lf 10469531676)) (node (lf 1212552) (lf 118210990497927) (lf 25233924152) (lf 109963242962996)) (node (lf 56628540153895) (lf 5436448841) (lf 3244331) (lf 136354475212896)) (node (lf 12819243183) (lf 139103322218653) (lf 3473761) (lf 12819243183))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 53332690034775) (lf 3309923)) (node (lf 95117487743109) (lf 4228341815) (lf 128108608430249) (lf 125354795368476)) (node (lf 87421711769747) (lf 8486466157489704943750) (lf 17249050813) (lf 126455917625396)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 3457327) (lf 136354743648356))) (node (node (lf 4630683653) (lf 3959857203) (lf 123710025162911) (lf 3375473)) (node (lf 792713258540826760) (lf 12752224432) (lf 1941613) (lf 123155906297886)) (node (lf 846763051944411276) (lf 1794253) (lf 141304157634784) (lf 16912924726)) (node (lf 128104984289417) (lf 46734814781461) (lf 3162431) (lf 128104984289417))) (node (node (lf 1122439) (lf 1396149973103861798) (lf 123709958095056) (lf 3416479)) (node (lf 46732801122309) (lf 55531042054213) (lf 7449976881) (lf 14362001443)) (node (lf 417827) (lf 15906513101) (lf 3424531) (lf 2064579)) (node (lf 1417261) (lf 14899929286) (lf 3490121) (lf 1417261))) (node (node (lf 11342520455) (lf 1548349) (lf 56631493189671) (lf 116557896908816)) (node (lf 1761427) (lf 56630151028807) (lf 2072805) (lf 116559507521576)) (node (lf 125906229469349) (lf 14966989007) (lf 3211559) (lf 16913170516)) (node (lf 1433647) (lf 51132995575837) (lf 3424599) (lf 1433647)))) (node (node (node (lf 1597573) (lf 3288719401) (lf 53332690001951) (lf 3424613)) (node (lf 918828891648401540) (lf 4228309023) (lf 136904835670185) (lf 136349911810076)) (node (lf 981871590655615122) (lf 1477224663142154248) (lf 8255299679) (lf 16912908340)) (node (lf 127005875364007) (lf 123709085556881) (lf 3391797) (lf 16913317990))) (node (node (lf 11074084997) (lf 1482805) (lf 1004422578034032798) (lf 3359091)) (node (lf 1204243) (lf 17181409456) (lf 13429720636300764741676) (lf 15771877406)) (node (lf 52231030448159) (lf 1925327) (lf 3227907) (lf 14362001475)) (node (lf 1044931881915957384) (lf 1531270608053633044) (lf 3227973) (lf 1044931881915957384))) (node (node (lf 1630343) (lf 66524279136309) (lf 140752589652176) (lf 3441023)) (node (lf 12147925139) (lf 97926090784102505085681668) (lf 202317387923504) (lf 15302156388)) (node (lf 1351717) (lf 15906480269) (lf 3326235) (lf 126457259802696)) (node (lf 4094009381) (lf 8255168603) (lf 3260747) (lf 4094009381))) (node (node (lf 110510650499205) (lf 12685107381) (lf 13208364209366475784230) (lf 16912613392)) (node (lf 1499271) (lf 56630687948871) (lf 1876149) (lf 11275165736)) (node (lf 8412526040113757855906) (lf 16040714439) (lf 3375401) (lf 14362173526)) (node (lf 4228243495) (lf 123709890977949) (lf 3178845) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 11215841098488869093392) (lf 6376087639) (lf 3359079)) (node (lf 25840603766799) (lf 12819325087) (lf 1117020815994978472) (lf 92369580261406)) (node (lf 51131384569883) (lf 936859236700815496) (lf 210014909087838) (lf 116560447045686)) (node (lf 1384489) (lf 5839167571) (lf 3359031) (lf 2064619))) (node (node (lf 11074183301) (lf 11363446580124630417428) (lf 53332555735073) (lf 3408249)) (node (lf 1269907) (lf 680003) (lf 7449927759) (lf 12080021539)) (node (lf 12819095707) (lf 1679437) (lf 3350935) (lf 15301640259)) (node (lf 10994736881380318609442) (lf 120960574849172) (lf 3211591) (lf 10994736881380318609442))) (node (node (lf 40134925950983) (lf 4228358203) (lf 59930162520101) (lf 86871082516496)) (node (lf 12147990677) (lf 112713432342661) (lf 811091) (lf 16644333688)) (node (lf 55528894308389) (lf 7449747535) (lf 3440927) (lf 16913072200)) (node (lf 90673421238059478307602444) (lf 122060556427418) (lf 3359055) (lf 90673421238059478307602444))) (node (node (lf 11342585993) (lf 12685058205) (lf 1071984270166769830) (lf 92369446043676)) (node (lf 14429708423) (lf 98531217821735768159698950) (lf 25233924152) (lf 100067638165556)) (node (lf 30239724216359) (lf 5436465225) (lf 3522857) (lf 126458870415456)) (node (lf 7449600047) (lf 123709890928797) (lf 3375457) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 11879686289) (lf 6375989279) (lf 3539303)) (node (lf 96217938927759) (lf 860289795624386718) (lf 876643) (lf 13087522846)) (node (lf 51131384569877) (lf 647235) (lf 1720442135247568958) (lf 126456051843126)) (node (lf 10920724715757726105608) (lf 5839151123) (lf 3506487) (lf 10920724715757726105608))) (node (node (lf 2617319431) (lf 1499191) (lf 12986944728738600452128) (lf 3506553)) (node (lf 46732801122323) (lf 1613893) (lf 7449927727) (lf 1335363)) (node (lf 53328528777233) (lf 7315497029) (lf 3547567) (lf 1925315)) (node (lf 1532079) (lf 188022327492678) (lf 3375433) (lf 1532079))) (node (node (lf 9740061023700435124228) (lf 12819341499) (lf 1603336999258325028) (lf 100065222246416)) (node (lf 117108525670533) (lf 125908377182341) (lf 2072825) (lf 100066832859176)) (node (lf 88255274414894044026257412) (lf 7449862223) (lf 3244321) (lf 126458065109076)) (node (lf 12684992677) (lf 51133398294557) (lf 3490133) (lf 12684992677))) (node (node (lf 7379454313395251101828) (lf 16980091037) (lf 128108608659657) (lf 13087506460)) (node (lf 1269787) (lf 127007083520135) (lf 17249018089) (lf 116560312827956)) (node (lf 56627600613383) (lf 6510223437) (lf 3260715) (lf 16913268832)) (node (lf 16040468655) (lf 139103053717661) (lf 3490145) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a3cdc2e90775 0xef23cec06300da 0x784093479f872e 0x134c28d41df83be) (w 0x1a4039801a8f43 0x1e96323860c8f47 0x165a3d3c64b0bc5 0x5dc12047a98c96)) (q (w 0x15f40ae81b7051a 0x14bc29585310ac2 0x90a2b0c0070a52 0x167c3d5c51b09aa) (w 0x17ac29d853d0c9e 0x136c1de453b8bce 0x1ebe11282428f5b 0x19223d8c3970759))) (q (q (w 0x3a400d47b38c96 0x13ac3cc47b581c6 0x1dfa3dcc4e50f6f 0x7123ddc5210a4a) (w 0x176214bc297053a 0x17da14ec5e30c96 0x1efe32487bd8c96 0xa741d747c18882)) (q (w 0x150431784dc8f87 0x186c31685e88c5f 0x1f1e3d4858c8f8b 0x117a3e4c48f0a01) (w 0x191c2ed47cb89ae 0x178a3e7c5f90f9b 0x93c11b47bd8f7a 0x1f4e3de83ba8fa3)))) (q (q (q (w 0x17fa3eac2fb08f1 0x134c28b47d78c02 0x10ea3edc3bb0fb3 0x71221dc3b30f9e) (w 0x7c412047dd843a 0xb541db41f183ea 0xb5611287d083eb 0x1c3a3e8c64b0c4d)) (q (w 0x1f8627287df89be 0x1f8e26f84e90ec9 0x13ac3f2c4e90dfd 0x13e429e863e8fcf) (w 0x17d42e8453d8bfe 0x17fe0db83210b02 0x1fa627584df0e19 0xd761ae83610fb5))) (q (q (w 0xd860db85370b05 0x18da1d8c7a10761 0x13e42c1c58f0c8e 0x1fae12782d50fb7) (w 0xd1618c83450635 0x163a3f6c1d90389 0x1d0c00d47ef8c8e 0x18042c947f18dae)) (q (w 0x1fd611b87f38bbe 0x18b42ee47f7875e 0x1fe622f83af0c22 0x1fee1d987cf0885) (w 0x14323fec6010bbd 0x18ec31c47ff894e 0x200e3e686369003 0x712402c4f9075e))))) (q (q (q (q (w 0x192c30b480783ba 0x202e281851a9013 0x6da406c4db075d 0x1f4432445818b02) (w 0x13d23e8c51d099a 0x1e841de480f9006 0x15042f186491023 0x3c4073801a8a83)) (q (w 0x204e06b80fc8c93 0x1a5634a869f0035 0x1a7e07680f101ce 0x1b2439887b50d49) (w 0x1ed435148158d3e 0x6a40bc72d0d8a 0xaba40cc0ef01ca 0x14c07e481b84fe))) (q (q (w 0x354066801a903b 0x163c3238570903f 0x208606a80fc8b1f 0x1e8e07288190f46) (w 0x179a411c4db0469 0x20961dd864f0c76 0x209e2fd863b0b85 0x166e327863b0b35)) (q (w 0x15f4414c6330a5d 0x20a42e6482b800e 0x1102414c321000e 0x894119482d8fae) (w 0x20c631985cc905f 0x1702419c40d0775 0xf5a2e0c5db0c8e 0x90241ac10b07e2)))) (q (q (q (w 0x55c22f4837844a 0x14d629b85349073 0x18341d584d708b5 0x17aa29bc5390bb6) (w 0x18362cf85398c02 0xeb241dc1570339 0x10f241ec3e3018a 0x1f3c21e47d38fa6)) (q (w 0x21061cb83ba907f 0x171a421c60d0489 0x15d62ba88458c02 0xabc156827b052d) (w 0x21261c38440908f 0x1a425c2c70755 0x20ca297c5310a5e 0x14c61cb83ad053a))) (q (q (w 0x213611b84db0759 0x213e37e82c70e09 0x214638e82c70e29 0x16822bbc53f0aed) (w 0xe0418745a18a7e 0x14fe29f859490a7 0x110a2cac82b036d 0xe04185482b904e)) (q (w 0x15f62be81b690ab 0xc8242bc4d90481 0x9bc0e245cd8b9a 0x2166316862a84df) (w 0xc2a42dc2c70615 0x18b42e2485d908a 0xe041c386648b8b 0x2186042812a90bf)))))) (q (q (q (q (q (w 0xeaa431c4d50a35 0x14a4003486587c2 0x55c3c445298a56 0xeb2295c4e10fc2) (w 0x18b42b9486787c6 0x21a61f1843c8ae7 0x20ca435c843077d 0xf8c33d486d872e)) (q (w 0x21c6112824490df 0x1ba2439c1070251 0x22c1c94875881a 0x14c243bc0a70156) (w 0x16fc42d453187c6 0x21b42f1864b0702 0x1d9c3ba87570f12 0x3cc17184df09c2))) (q (q (w 0x14c6062853090f3 0x176441e87a30d21 0xb8c43685e30c96 0x1d9c3ba8397057a) (w 0x1f840a682fb09be 0x21e6271887909c6 0x2ac05383490725 0x21ee325856e8693)) (q (w 0x3b435945978b2e 0x91243fc41510fb 0x216c2e386010b3e 0x89417181750702) (w 0x1e2427187670eae 0x171e26f872709c2 0x207c07e80710c91 0x17ec21c83e30d22)))) (q (q (q (w 0xe0442d85c30c76 0x21fc2e3824d0dea 0x14415e82e3029a 0x1d9c27087890e4e) (w 0xbec26f875709c6 0x1ed22e1c7e110f2 0xa3c37a86b300e2 0x3f41228249049a)) (q (w 0x167c41e8691103e 0x17ac32586010bb2 0x1dd41cb886d0bc6 0x1c9c3b382250b86) (w 0x1f8443c84df09c6 0xaf4171814d02ea 0x3b435145c380a2 0x178e03e80fc8b8f))) (q (q (w 0x17ae124860d077d 0x111a137c27504dd 0x129c265460d884e 0x8dc26c845c8c93) (w 0x17ae14785ea8f6b 0x207e1df84d708d1 0xab4154821b04dd 0x21e625a851690db)) (q (w 0xc4243fc63b0c9d 0xa741d648818b82 0x1e5c137429d8f3e 0x9ec0e2488384f2) (w 0xfbc089427b84e2 0xabc0ed81270256 0xdbe1b784c283b7 0x18a2442c4d708d9))))) (q (q (q (q (w 0x135412448878c76 0x18b4327859d0a3e 0x222630c861b0c76 0x9ea445c5250a01) (w 0x223615682af0532 0x113a447c4d108d1 0x11aa448c3f9071a 0x18ec30748899112)) (q (w 0x21fe43f86188c1f 0x113230dc62d0c35 0xfbc2244893884e 0x185e43d8616912b) (w 0x5340fd80ef0325 0xf14183487b8496 0xc9416b8009062e 0x49420180e10646))) (q (q (w 0x113c07e83d10166 0x4961c88079089a 0x1c9a16bc0731041 0x225e26f87e1049a) (w 0x14940cb82ad10f6 0x18ec2f383bc90f7 0x25404b85949133 0x4c409981030202)) (q (w 0x194428e40958272 0x19bc04a85590c02 0x71c10f8691003a 0x1e8c20e84b51032) (w 0x1d1c3ba86b3038a 0x1e5c36c87450f2a 0x3cc14d82950db6 0xa0c26f81fd112e)))) (q (q (q (w 0x135428f409790f6 0x18042c686510472 0x2542a985590c96 0x71c062841d096a) (w 0xa0434886b3003a 0x223414d87751032 0x1d1c44b866f01e6 0x1e5c36c87450f2a)) (q (w 0x137c3f0852b0db6 0x97c133828309ca 0xabc0928525055e 0x139427184df012e) (w 0x124c3b3887b0a4a 0x222c26f84e109c6 0x22643274097832e 0x25c26f878e8207))) (q (q (w 0xef406287c2812f 0x9ec16383970d22 0x1d9c3c487570eea 0x107435941258f2e) (w 0x1f8409281398eea 0x92c0a6818f01e6 0x120c23e82a901d6 0x140444b84e309be)) (q (w 0x9ec0ed41258a4a 0x155c04a41db838a 0x179c33786910c76 0x1e7c3ce81db003a) (w 0x1b6407e80e51032 0x1acc3a387950e8a 0x1b6c3cb81c5038e 0x20e4268851a83b7))))))) (q (q (q (q (q (q (w 0x191c300864d0c26 0x2e41d785db0bbe 0x4e4163839703b6 0x1d9c3c487570eea) (w 0x138c26f848308fa 0xa6414a829b0506 0x140444b80f3024a 0x1842092c7e10a4a)) (q (w 0x49404b41db8c5a 0x4960fd82ac812f 0x97e13a826f052e 0xaa4157821f052d) (w 0x86c04f82088503 0x9d4137825f052e 0x63c12542098502 0x9d644283be84bf))) (q (q (w 0xf0423ec7a70c69 0xef2249c2e909ea 0xe5c28fc4f508fa 0x156614a81c48a4b) (w 0x176e016802f0479 0x13d42efc8030759 0x18463b885e7872e 0x184e316863d09e9)) (q (w 0x1c8a326c4b50ebd 0x1fb23cec79304a2 0x12c23c47a383fa 0x1fb623e84f48097) (w 0x149224ac47b0929 0xe14188487b883a 0x113a44bc05d110b 0x14d40034899868e)))) (q (q (q (w 0x226e14182a88a6b 0x13ac3dc82510e4d 0xa64092824a913b 0x20642ed826f113f) (w 0x36c40c48a181fa 0x1abc43d87709147 0x1d8c452c0eb01e6 0x1e5c45188a0914f)) (q (w 0x228644e84eb0e8e 0x3cc09c85250ee9 0x13c43b388a381d6 0x22743dc88a10a46) (w 0x228610a8666913b 0x2aa454c5230f31 0x1144235409b8136 0x184e309862a9157))) (q (q (w 0x18e217fc2ff0635 0x2407d462b910e 0x12d4265400b8016 0xba4228846c8c73) (w 0x22b610a866e910f 0xab2457c20b054d 0x21fc28e48b1852e 0x186631d861890ff)) (q (w 0x227644e84eb0db5 0x22ce075887b0d31 0x71245ac4050891 0x22ca45bc27d04e6) (w 0x1c3a459c89d04a6 0x94c45987e78fce 0x3cc38048b3913a 0x22ce44e82531166))))) (q (q (q (q (w 0x1e4c3cc889f116d 0x17641d6489f9166 0x31404a85530c96 0x14341ec83fd0d1e) (w 0xe5c36a87410f22 0x87c0ee866d0f32 0xa5414c81c5038e 0x227c15782a90506)) (q (w 0x22743868793083a 0x206400e80eb0d62 0x22cc45488b30e86 0xedc1fa87988aa7) (w 0x1d9406e80fd0062 0x22cc3a188190aa6 0xa761cb829c8aa7 0x1dca3a1c4b308f5))) (q (q (w 0x22cc2a9881981e6 0x16ac2ad4553812e 0x227e26f87748ab7 0x22a638682510ded) (w 0x22ce129824d0e49 0x154c04b88a99152 0xf6445a4097913a 0x22d626f86da8aa7)) (q (w 0x25c35c82530dae 0x20c42d74097913a 0x1e22418c2d10642 0x5c244ec757058e) (w 0xd60a5803503c2 0xc1a0f0c4a50981 0xaf41824307857a 0xc0e15e8302860b)))) (q (q (q (w 0x642170c2bb05c1 0x5340ca4191829a 0x64e0a68192832b 0x12c2260c4a50985) (w 0x52c0b844b18946 0x5b60a5816c82e3 0x5ba0b9c14b02e5 0x137c295416f8296)) (q (w 0x14ae0a587a28987 0x12ba1b7c4a506dd 0x5140c244af8936 0x6260a28188830b) (w 0xb4a0c3c145030d 0xacc16842d38566 0xbce15a82f285a3 0xbd217bc2b505ed))) (q (q (w 0xacc16742f5856a 0x114e24f8452859f 0x57a0aec14302b9 0x106c1ae415f8286) (w 0x50e0a1856086bb 0x1a299c533000d 0x151c05840078a5a 0x151e2a480b08a5b)) (q (w 0x6da058c54b0161 0x15ec0db45498af2 0x6de2bf81b68a97 0x7e20ebc58503ad) (w 0x172419041f98b0e 0x15e62e583208ac3 0xc822bdc5cf0641 0x174c190457f8ba2)))))) (q (q (q (q (q (w 0xd0e2ea83428643 0x114a1b1c5d706c5 0x182422945858c0a 0x114e30384528b0f) (w 0xd8a26ec63109b9 0x191c26e43638c96 0x7e631681f889bb 0x151a296c63b0a59)) (q (w 0x18041a145478c02 0x15462d585508687 0x169a058c5ab0161 0x190c2da45a78c86) (w 0x152632185488b57 0x158a2b0c6430ac1 0x191400345638c8a 0x152e322854a800f))) (q (q (w 0x15922bcc6450af1 0x18cc2b445658c66 0x16be31985ae8ad3 0x16122dac6330b71) (w 0x18942d845858c66 0x6de31281b68b63 0x16ea2bdc6250af5 0x17d429945b98bea)) (q (w 0x15fe2fa857e8a67 0x15b22a7c5a90a9d 0x16a42d2456d8b52 0x162e2d4858a8b4b) (w 0x6a2d4c73f0035 0xaec00d432b8656 0xac6158801a8577 0x6a15ec2bd0035)))) (q (q (q (w 0xcc400d4325864a 0x16ee371801a8663 0x6a2e4c7390035 0x1d1c00d45cb8e5a) (w 0x1746398801a8b9f 0x6a2e9c7130035 0x1cd400d45d58e76 0x17d637d801a8baf)) (q (w 0x6a300c6630035 0x6419a401b8cfe 0x181636083348033 0xcd2007c00f0669) (w 0x1b4c3024015802a 0x16a636985a8866b 0x161a158c6bf0561 0x52422945878292))) (q (q (w 0x5260a4858488a7 0x17222c2c6b50b75 0x1b142e545bb8d9e 0x172e36d85ce8b93) (w 0x174a2e7c6c90ba1 0x1b442ea45d18d7a 0x175636685d68ba7 0x18022ebc6b90be9)) (q (w 0x19d400d45f58cb2 0x18060ab87b48037 0x1652302c15708c1 0x8d40aa8229044e) (w 0x643f846078476 0x18263c9800f002a 0x189607780e50fe1 0x130c3ab805d0345))))) (q (q (q (q (w 0x62c23c462d89be 0x18ce2d082428c63 0x7640b9463b8ca6 0x93c3d741d9835a) (w 0x8d2322c28f0c87 0x93c11284f70b06 0xe7c175852e8b07 0x1c1a323c3bd0782)) (q (w 0x3942c2464b896a 0x14ec3cf465981de 0x13d431584ce8cc7 0x62c23a462b870a) (w 0x86c10f85588cff 0xab22acc2af0552 0x22dc10d86c18532 0x81405346cd8ab2))) (q (q (w 0xd409546cf83fa 0xe644144035847a 0xe0418846d18736 0x1bee41583108dc7) (w 0x135c11e814f08bd 0x1e941d983ab0172 0x203411a47138f9a 0x1652396c7ef0f9a)) (q (w 0x7120bcc17902fe 0xa9a2cac21f0436 0x5f423547318506 0x202a39ac451096a) (w 0xdfc19047398812 0x5f4455473b86f2 0x10ae21588348e7f 0x1b5c3c985950cd9)))) (q (q (q (w 0x15fc31084ae8e8f 0x1ce43df843c8c43 0x90a3d1c3db0812 0x2e41d747b5845a) (w 0x20361ed83aa8f7f 0x20a61ed84090879 0x68a415c7a10759 0x105428e483580a6)) (q (w 0x135412048b9851e 0x22f60bd82449177 0x1be042806f0159 0x11a2032c0650135) (w 0x110a04dc451096a 0xa2428d437f86fe 0x126c24e84c88513 0x4c62ad8130917f))) (q (q (w 0x17dc2d087b30f55 0x1943f848c18c06 0x7b428c406580de 0xacc1d5406f83d6) (w 0x7b428e48c3856e 0x22ec03748c583d6 0x90245dc1eb03d2 0xbec1e348c7850e)) (q (w 0x231e11588c69193 0x9c16785350b65 0x127c22e42cf8566 0x232e0f582408b67) (w 0x13ec22e81db0c79 0x9dc34848cd88a2 0x114422d48cf84f2 0xcf41a0846091a3)))))))) (q (q (q (q (q (q (q (w 0xa4e149851891a7 0x2356250849d0a2d 0x1d9a46bc34108b5 0xbec23948d989e2) (w 0x16ce24d85b291b7 0x16ea46ec025033d 0x16ee0078019002a 0x220a46cc4eb11b1)) (q (w 0x4a2441c2790db6 0x141428c48df8172 0x13ec30d863c91c3 0x239600c82bc91c7) (w 0x6400780150b9d 0x209c18848e78ee2 0xe641d548278882 0x23ae43f873e91d3))) (q (q (w 0x1742476c4150d65 0x168430f48ef802a 0x1044204857e8c3f 0x104420485cc91e3) (w 0x20361cc880c91e7 0x824436820704dd 0xbf447242078502 0xb8418c420985f2)) (q (w 0x80c0c8426f868a 0xc5217cc47908e6 0xeb2018c31b0062 0xc5a17ec43d0f9e) (w 0x187c1234345808e 0x21b6461872a8c3f 0xbca472c569030d 0x60c12248f58086)))) (q (q (q (w 0x23e6176818491ef 0x13d2209c4130881 0xc0a2fdc5fb1002 0x23ee027836d078a) (w 0x10e247ec0b70225 0x1f5c31f48ff8702 0x240e1c184409203 0x10a4482c3890899)) (q (w 0x14b6080852c920f 0x1b74484c4eb0de9 0x243603c80fc9217 0x1ba2487c4df0de9) (w 0x1b9c06285e701e6 0xf641fe83f50cee 0x71415781dd0a1a 0x1b7c14c8295116e))) (q (q (w 0x1bc427586dd049e 0x148c48786f30d6a 0x244e16b86589223 0x1cc48ac0db01f9) (w 0x244648886f4922f 0x196436f824f1215 0x243c37980fd00e6 0x1ba443d86e69217)) (q (w 0x1b7c32c80f301ba 0xaa413c86dd049e 0x244448586f50a46 0x242e48786f30d2e) (w 0x245c07180e90b09 0x3ac36f824f0dba 0x242e48786f31216 0x244621783270729))))) (q (q (q (q (w 0xf64227844906ce 0x1ba434b841d053a 0x88a48cc6dd018a 0xaa4286829903ba) (w 0x1b3440d827f07fa 0x246e37886b50a46 0x246633b80f31231 0x11241b380f31221)) (q (w 0x246437383f5089e 0x148c366891b01d6 0x242c35a86f109d6 0x93c26f86f28d6b) (w 0x1ad436f84eb0dba 0x242e27486e68d6b 0x12a488c0ed0d2d 0x1ad437a40498092))) (q (q (w 0x1ad63a1851c8097 0xef248cc4e90de9 0x11023dec43d0f7a 0x2404220491b8bf6) (w 0x24761c186e49203 0x246a43ac0f310e9 0x12c3758875070e 0x246e1c0891a923f)) (q (w 0x2e4490c3e30539 0x1e448980fd0cee 0x1ba443a891b0dca 0x1bac48f865b01e6) (w 0x21d648c86e70096 0x354489c06d01f9 0x4ec09e86770cb6 0x21d432c80eb0d2e)))) (q (q (q (w 0x1bca32cc04b0dd6 0x196632c8875921e 0x248248fc7a70779 0x93c43a4921818a) (w 0x5c232cc6590dbe 0x161405b81df09de 0x9dc02385db047a 0x196436e80d71026)) (q (w 0x3a4036858482e3 0x14720efc0fd01c6 0x33c2c24813896a 0x77e07481df01b6) (w 0x196a491c5fb10d1 0x4ec09f869703be 0x1ba4207879e83bf 0x38c07389258d2e))) (q (q (w 0x3a40788924924f 0x1b448e865a924b 0x161406d80fd122e 0x17ec2218925124e) (w 0x5c433b81df07c6 0x1bac32c86dd0dce 0x18d427a404b8096 0x12e3f6804a82e3)) (q (w 0x1b7402584e50de5 0x17ec221404b8cb2 0x1b74278804a83bf 0x11c07e404b8cb2) (w 0x14a42d682d08bf7 0x4fc1c384428b5b 0x196e3e6883c8cb3 0xd6c25e85050bfd)))))) (q (q (q (q (q (w 0x1ecc1dd851d0a36 0x141428d491d8f4e 0x4ec20a891a924b 0x27c1b980aa924f) (w 0x24ae062829c9253 0x11d2496c7a70f3d 0x64a2e1c4730b86 0x16544234193809a)) (q (w 0x12ec28b427184e2 0xb941ae8362925f 0xd763d987a70976 0xf041b1c7c508d1) (w 0x9c613882809263 0x207e3d38809103d 0xeca499c5bf061d 0xf341d64935858e))) (q (q (w 0x11f427c43cd8796 0x200e40184f888fb 0xabc15482630a55 0x11242918744926f) (w 0x24ee3d486349273 0x208249ec4df0e89 0x2d4158493f80e2 0x20f43f98234816b)) (q (w 0x37405a4941818a 0x250e09e8848816b 0x251615982b71009 0xe1c31f84151059) (w 0x214330813d09f2 0x9fc095869d0562 0x31433e810b021a 0x1be412789450172)))) (q (q (q (w 0x1d1427484eb0e56 0x24e4399410d87a6 0xf4c49e8741021a 0xefa086c71107aa) (w 0x1cda416c2b7056a 0x59c11e473788be 0xf0c09885ec82cf 0xc32098c2b7056a)) (q (w 0xf0e15982b500a6 0x24e612788031185 0x13e24a2c0c50469 0xf6449c49478c6e) (w 0x93c27c49398e56 0x98413b81109293 0x53c0b587368223 0x1be406d8111047a))) (q (q (w 0x76c05b82b11272 0xacc39588c30bba 0xefa088c3d90572 0xf0c394416b88fa) (w 0x3f42e280730787 0xadc15a83bf0bd2 0x44405a80b70562 0x1bea39bc10d0e22)) (q (w 0xfdc399813d0706 0x1984394869d021e 0x14c036807301da 0xac439b872f01fa) (w 0x2d41ec82b3016e 0x436388810d0222 0x1432088c7a5128d 0x2074186466184fe))))) (q (q (q (q (w 0x211415982b5061b 0xac237dc0b50c7e 0x1bec39482d9016e 0x3f205ac0b5076e) (w 0x2dc1e182b100e6 0x1efc31f884501fa 0x18dc3e680b50e56 0x13e408682b3056e)) (q (w 0x43649b823c816b 0x1be4158c4eb0e89 0x2d638880b5049e 0x4c21e1c6330bd9) (w 0x137c3a04131881e 0xe2c22640b5816a 0x1ca629f86148df7 0x201a39bc2630551))) (q (q (w 0x1afc15482af03fa 0x1c407e41fd8e7a 0x2d605a87448d7f 0x43a3dfc04f078d) (w 0x3de00883fd01ee 0x20b2403c5a10489 0x1512416c5d90f4e 0x26425a85eb11ca)) (q (w 0x4d425e813d09aa 0xa3c45c81310a36 0xc7c12880e90d3a 0x17b42ad840d000a) (w 0xad441985390ca2 0x1e9c31a84f9056e 0x3fc15b82b51066 0x1c4449e8741016a)))) (q (q (q (w 0x90c49d84f8800b 0x3fe14b82a68133 0x2d400280f10e5d 0x4c62918448800b) (w 0xacc15b882d075d 0x1be413c810c826b 0x148c09a80b9018a 0x13a4395867d0e7a)) (q (w 0x7f2086c0050e66 0x148c13f850d0e6e 0x14399810d07fa 0xf54213810e821b) (w 0x4d644c850c821f 0x541fe82610a46 0x109c212810f0226 0x43e008873d07aa))) (q (q (w 0x4c207bc0f70261 0x1cbc08780f707a6 0x1439980b5021a 0x2d611284dc800b) (w 0x21b207bc2250469 0x1d12086c3d907ee 0x94427d4005800a 0x44e2148446821f)) (q (w 0xacc15b80b91009 0x7f639586f9049e 0x14094827f0e89 0x7f638882b103fa) (w 0x93c0fe88030219 0x43615886f90e22 0xacc15b80c51009 0x43433e41fd849e))))))) (q (q (q (q (q (q (w 0x1be4388872b03fa 0x13a43a2410d8562 0xc5a086c10d04c3 0x24f43a042b180e6) (w 0x13423c410d821a 0xbe624182fb05f2 0x205218fc7c10a39 0x203c1d543d3851e)) (q (w 0x1cac15982b707b2 0x98649e874104c2 0x25041eac4e90e55 0xadc133827f0cfa) (w 0x8943a2810d0e66 0x1c4449e8741049e 0xebc46f867c821b 0x434274872b03fa))) (q (q (w 0x98400282b3056e 0x93c27b86370f9a 0x1c443a2893d0e82 0x1427586f8800b) (w 0x43607980058e8a 0xadc15a87ed077d 0x6b2086c10d0e5e 0x4343a041fd8316)) (q (w 0x9861b9844a821b 0x432088c2530221 0x1eb4122410d927a 0x3c00c85c88a8b) (w 0x13022f5c763002a 0x8643ee41ff83fe 0x5ae1cb816a8cfb 0xb8601c83b505c1)))) (q (q (q (w 0xf8c41e813b107d 0xd041e58320876b 0xa1c14685fe8d3b 0x6dc2d1826c8e23) (w 0x14d2395c1f704ae 0x52399c0bf018e 0x6a239bc389071a 0x18c2016c037005a)) (q (w 0x22f40ae46318902 0x16042be85330aca 0x91402183be8f83 0x190431a85a10f4e) (w 0x167c29c879e8fbb 0x105421e459f8f5e 0x2016163845e9007 0x13da416c4eb0db1))) (q (q (w 0x1a4a41fc5730c7a 0x1f641de4693881e 0x21b640386408fb3 0x22660a3814509f6) (w 0x1aea43fc87f08d5 0x31433948999132 0x1adc1ec83fd075a 0x99c3ff4673905a)) (q (w 0x1124202879e8fff 0xe5c33987a70a46 0x79425846738db2 0x1a4c3cf434f869e) (w 0x93c122469381d6 0x51c0a286930d76 0x1b2c36a882d0d6e 0x51e1f0837e828b))))) (q (q (q (q (w 0x19cc3d387a90289 0x1b5440786d502e2 0xdfe26f86d8828b 0x13a43614145828a) (w 0x113a0a2c6d9028a 0x13c181467386ce 0x1b0e3f983ac8d27 0x226235dc0f30d75)) (q (w 0x1b540a286c701e6 0x93c35d46cb86fe 0xdfc36a81450d8e 0x516365882d0d6e) (w 0x8ca09ac3f90269 0xae4229437f8fb6 0x52615c814888a7 0xb8215cc2b90b0d))) (q (q (w 0x126c34e42e18696 0x161e24d86208697 0xd72310c5230d99 0x9ba1aec3770836) (w 0x1fc201cc3190072 0x1faa035c6f300d6 0xf84190437782ae 0x114441c469d87b6)) (q (w 0x4aa088c1110d6f 0x201a1a7c50d069e 0x1b1e0be86bb844a 0x8942b787a90489) (w 0x131c22e46cb82fa 0x674263c6c70c2a 0x55c228817d0d96 0x131c39f46158e7e)))) (q (q (q (w 0x131e228817d033a 0x8da365c2b90c5d 0x22041d546cd82b6 0x16b236ac397058e) (w 0x1e9c2a245ad828a 0x1ccc34e45458f52 0x1b660a2884b075e 0x1ca611b872908bd)) (q (w 0x7ac39fc85708d5 0xba423441eb83da 0x16ee3c285ba900f 0x12c2407c2eb077d) (w 0xba41df4347868e 0x20b611682448963 0x514294854d0191 0x57e0e4815e8193))) (q (q (w 0x1e7a42bc0db1225 0x1034352447d88fa 0xa3c4084881882a 0x4fc3384899883a) (w 0x4f432a46578cae 0x199232ac6570276 0xe041c387530b2a 0x3c00c85f48caf)) (q (w 0x1122461c66b002a 0x7cc26646738ce6 0x134c49748df83d2 0x13340e6858691cb) (w 0x12ac2ff492f8992 0x51422f845d067e 0x24e61478246926f 0x24f628184170a2d)))))) (q (q (q (q (q (w 0x17fa4a0c5bd05e9 0x251e0a284170836 0x217627c885d0c7d 0x252e1c7838b001d) (w 0x2524a6c5370c6d 0x5143034095828a 0x5e60a281788c0f 0x1a294c1450a51)) (q (w 0x5143684007828a 0x14d60a285348da3 0x14ca297c1450a5d 0x5142c04533828a) (w 0xd860a283608b03 0x15222bec1450af9 0x5142a54549828a 0x6de0a281b68a97))) (q (q (w 0x17fa323c1450c8d 0x51416745ff828a 0x24760a2891c859f 0x1c42395c1450e55) (w 0x5143994711828a 0x5160a287c08e67 0x33606680d50fe1 0x236a1e8c3d10859)) (q (w 0x14cc2c0442d88fe 0x1dac0ab86e88f83 0x254603b81a8929f 0x254e3ab83830cdd) (w 0x21fe22884b510fd 0x6124aac5290a85 0x13324abc57d0ad2 0x24fc31249598702)))) (q (q (q (w 0x3c00a85d492b7 0xc822eac77b0032 0xb94185495d8a6a 0x55c11b495f86ea) (w 0x6bc01781aa92c3 0x7940f1812a805f 0x165404380a683c7 0xd5426440a780da)) (q (w 0x18d43d984bb0a2e 0x11820f2c63d10b2 0x1f343d283af0462 0x8c616384f50c6e) (w 0x17321bfc15906fd 0x25722cac40b080e 0x3741db49638582 0x137c3cb496585b2))) (q (q (w 0x8dc26c883892cf 0x17842ee853f03b6 0xff434680c50766 0xb1c251850d07b2) (w 0xa8c129879702ae 0x62c23d49698542 0x2524171872312d7 0x1f342e286370616)) (q (w 0x1a3406283b30bba 0x113c1ec879707fa 0x8844618395070a 0xc2416389690de2) (w 0xccc1978329094a 0x25a64b387930546 0x1c8c1cb85df1291 0x11d446d818b0ee2))))) (q (q (q (q (w 0x177e3c984a5090e 0x18dc29f87cd1099 0x25b627d884d8c82 0x177c378825302ae) (w 0x23c09345df8f26 0x3f42d48079016e 0x31434682d70bf6 0x25be19481bd0172)) (q (w 0x25c61ec850d0f2d 0x259c15184a30bbe 0xa844b4875312de 0x1e14273879692d3) (w 0xa7a4b4c96912e7 0x5d423a497581da 0x139c2dd84971076 0x13f432085770f2e))) (q (q (w 0xcbc19484a50416 0x1e4c37882530666 0x1b4436c497792ce 0x15402c835b0952) (w 0xc4442d8959099e 0x18f43e6884510b2 0x1cf424c86370c7e 0x13d44b982c70706)) (q (w 0x82c4bb82211186 0xccc194832f0baa 0xe0e3a989670f26 0x18424b8c4a312e1) (w 0x177c3c2847f11b6 0x25a41c1896f12e2 0x1e4c15082a3094a 0x18cc32042a192ce)))) (q (q (q (w 0x93c11280988707 0x3cc308c7230bbf 0x1d8c27487968c67 0x14423942a18542) (w 0x1e5a028c4a508ea 0xa8438588db89d6 0x17342da82f48543 0x176e2ed891492d3)) (q (w 0xa7c48ac0e90b51 0x25c607885a892df 0x25de3d486351291 0x1c2c14180ef0c21) (w 0x394391461191b6 0x236c38582830bbe 0x3f22efc6110b52 0x165c0d046118166))) (q (q (w 0x1bc4126817d106e 0x69e1058053034e 0x1f1e12187c7046d 0x8fc0d3861112dd) (w 0x1e2c14181c30382 0x140446d870b0542 0x69e15185df0f26 0x177e07280ef0b51)) (q (w 0x1d4a0d3c1a70e46 0x37407e80730926 0x1e4c129847d0ec6 0x259c3c9449392ce) (w 0x3743b1887b12df 0x124c378807101fa 0x3cc3578771083a 0x1c2c150878b0536))))))))) (q (q (q (q (q (q (q (q (w 0x2620d3c1a711b6 0xa0c4b38793049e 0x1c8c46d870b044a 0x5f441b4099834e) (w 0xa8641f81a2834f 0x25c2249c24b0e45 0x14843cb483f8c22 0x1226244850090f7)) (q (w 0x1c8c3ce817d1271 0x25c607680f30d5e 0x25e6128817d0341 0x13d432085a112e1) (w 0xccc47386f109e6 0x18524b8c329065e 0x92a2b7c56f1012 0x15bc39181938326))) (q (q (w 0x1bc423280990382 0x3cc391461592e6 0x18540ce817d12f7 0x1bc44b9820b02ae) (w 0xca4197833311ce 0x25c43c984e50e16 0x1bc4126897a8c2b 0x25ec272870a92f7)) (q (w 0x239c4b887930c2a 0x1856199832f0652 0x26443d88830551 0x245c48a487b8382) (w 0x25e435780530c22 0x19042d085771272 0x221c3a9817d021e 0x1e4c30a89730416)))) (q (q (q (w 0x1c8c0be887b0f3a 0x1bc43ce88e30de2 0x7040c9887b0f26 0xb3a0c9c4650132) (w 0xef41748237073e 0x107423e83c10f5a 0x6740bf80eb0d5e 0x18d42bb853f0f4e)) (q (w 0x13ec466833f0c82 0x55c30a820b0222 0x1c2c378825312e6 0x37407e42cf8326) (w 0xb3e167896e8c2b 0x93443dc56f0339 0x55c167872302fa 0x25cc10581930e16))) (q (q (w 0x142c22741938de2 0xdcc1c3877b0552 0x5d41278492859f 0x202440088ab09ee) (w 0xb3c26686270c52 0x13ac273870b0b76 0xb3e199832f0652 0x229403886150ec5)) (q (w 0x82c16744938bbe 0xcbc11088c30132 0x1e5c25a83290666 0x184c26642cf8326) (w 0xb3c29185d5070e 0xcbc11088c30416 0x64c25a83290666 0x137c3c941938f2e))))) (q (q (q (q (w 0x8ca0c9c7970326 0x55c11281a30b1e 0x88e2438222859f 0x195a285c5351281) (w 0x17522c7c1c30da6 0x3f2309c88b0b86 0x13d44b746298172 0x105407686ae8caf)) (q (w 0x1c8c12786ba9003 0x1e4c32081750316 0x12940c9878b0c26 0xcbc19483330cae) (w 0x64c3c584a508ea 0x21c612788708d77 0x644079816b0ee1 0x11cc028876305c6))) (q (q (w 0x5d441d878509da 0x1e4c37882530382 0xca419783330c26 0x2e440e4051894a) (w 0x1aec028847482d7 0x64c3c584a50416 0x14632b86410aee 0x21b2309c0bf0ec5)) (q (w 0xb5235dc225049a 0x14fc02981990c52 0x195c32087930d76 0x144c26e41998de2) (w 0x3b43b8839f077a 0xa3c2be86af0292 0x18dc24c8243050e 0x89431a87a70b42)))) (q (q (q (w 0x55c0c986bb02ee 0x19042bb81a302a2 0x21b6105824d0cae 0x50c441c2870485) (w 0x55c0a8815510da 0x1aec0bd81990346 0x168439e84990416 0x15dc378824d044a)) (q (w 0x6664b386570c82 0x1abc436c41d0781 0x3cc07582e30ee2 0x12940cc872308f6) (w 0x18d43d381930f16 0x185445341998cae 0x94c0d080530f26 0x15dc0ba86f10f26))) (q (q (w 0x177c10586570c82 0x1aec39148878332 0x6640ba8967110e 0x10e20ccc6570de2) (w 0x175428a872b023e 0x99c15485230486 0x93c11282d50466 0x1aee171847a8bab)) (q (w 0x12942ea845910ba 0x1264199832f0652 0xe1429f85a10f16 0x190412787970956) (w 0x1e4c0d2863f0fae 0xe1426784cd090a 0x88446184870ea6 0x195c31e88590416)))))) (q (q (q (q (q (w 0x1440cc84810b76 0x1e2c19783290666 0xc0a2ddc0990326 0x1c8c23d80f301de) (w 0x66424381a50b76 0x1e2c19784a500a2 0x13bc24b40518326 0x1c2c125818b12ce)) (q (w 0x64c3c5809900a2 0x26448682228133 0x177c06d81c1037a 0x14438581930f16) (w 0x11cc171886c8133 0x3ac3b886af0132 0x64c3c584a501e6 0x26632b86350f4e))) (q (q (w 0xaf20ccc0970095 0x3b4181891701c6 0x1c2a0dec32f0da6 0x22620dec1bd00a2) (w 0x18d439187a70f66 0x1abc3b886570132 0x100c22441bd837a 0x9e413b82a511f6)) (q (w 0x1b4c07382bd0bb6 0x6f417d83330652 0x14438581930f16 0xb1c27787848447) (w 0x88c3bd858f0616 0x14438582e30742 0x1d4c32b863f108a 0x64c3c581bd05f6)))) (q (q (q (w 0x88e2788762837b 0x13c028870b037a 0x694026819080a3 0x129404c847b08e6) (w 0x1440c9878b0382 0x266252867e80a3 0x16843d988630481 0x25aa0c8c6410c6a)) (q (w 0x13c1834193894a 0x73c0ea845c834b 0x5f40ab887a837b 0x89c11481788483) (w 0xc1e29a85bc8607 0x182194c2c70d6d 0xbc413a406192aa 0x20ec30b88aa84eb))) (q (q (w 0x164c3fe87b08667 0x20fa201c0c5046a 0x39c42b85a900c6 0x163e13b868c88f7) (w 0x1dc22ddc2e90135 0x103421c45bd81e6 0x17fa2edc3810bab 0x18ea30bc4ab0952)) (q (w 0x209443c463b8f5a 0x135c30c88068caf 0x12d443c86570c9e 0x55c119465785d2) (w 0x1ade20d83208cff 0x1b4e3c582e30325 0x1432395c4bd0af9 0xeb411a83d904ce))))) (q (q (q (q (w 0x64c24386928f5b 0x132204cc32f0132 0x1cec0c9c4cd039a 0x1a4e1f08442865f) (w 0x133a3d8c54b0acd 0x1ec40c3433b8676 0x1e4c20e847c8f63 0xa6c35785bd12ce)) (q (w 0x13a43b18051055a 0xff433048258a46 0x1f343d646618a46 0xe5c32086370a7e) (w 0x259c3c984a31292 0x160c3c947ad844a 0x20fe46d870b12ce 0x20fc13389750555))) (q (q (w 0x1a3406287ad0ee2 0x1d8c41287230cc2 0x70c0e0852309d2 0x236c38580510946) (w 0xa3c35744a38f2e 0x1dea3d6c0ed0486 0x124c0cc44a38946 0x236c385824f0e46)) (q (w 0x1dec25189670f26 0x128e23e87628927 0x21e43bdc4d108d5 0x1b4c4194825896a) (w 0xa0c369c7a11026 0x5142768612907f 0x940ab81510f0a 0x1cf424c85830466)))) (q (q (q (w 0x13f4320853f0b42 0x184e11289670f26 0x259c3c984e90945 0x14413382ab0a4e) (w 0x259c249840d0862 0xa1c30942ab8506 0x236c38582ab051a 0x1e140ab89368557)) (q (w 0x126639e849908fe 0x5d441986bb0f15 0x20dc3d081a70947 0x129407587230556) (w 0x1e9c32085a1081a 0x124c27e86350f66 0x259c3c988db0e16 0x21a43b142ab8de2))) (q (q (w 0x142434689650276 0xa9c156852704fe 0x259c249843100a2 0x1f5c284c6af0bbe) (w 0x259c3c984fd0c7e 0x4ec13f868c8bbf 0x259c3c9891b0a4e 0xa9c15684930862)) (q (w 0x103402885df0ea6 0x168435786450e46 0x1e4c24984fd0c82 0x177e46d870b12ce) (w 0x12f43c5849908e5 0x126628e84a51026 0x11cc4b384e7092d 0x12643a9879b0f16))))))) (q (q (q (q (q (q (w 0x134428282e306b6 0x1ce428d87971066 0x177c14187a10a3a 0x103425286f10556) (w 0x1ecc3d386370f4a 0x1e4c24984fd0c6a 0xaae46d870b12ce 0xa9c15685070a4d)) (q (w 0x259c249843100a2 0x1e8440984a2892f 0x129424b8283106e 0x1c2c07587230f4e) (w 0x168431a87b311b6 0x124c20684fd0c82 0xa7a24bc9670f26 0x125c2ef82830da6))) (q (q (w 0x18d43d387b30556 0x1e4c0e181c109fa 0x706249840d12ce 0x1e4c0e1c5250445) (w 0x88e249840d12ce 0x1e4c12780eb0e45 0x1c2a14fc1c112ce 0x1d4a111c29f0446)) (q (w 0x12d428484d1100e 0x2024111840d10f2 0x18fc3eb86350f66 0x2643c5849309ea) (w 0x236c38582530de2 0x7041dc89670f26 0x18d43d387b3107e 0x1c2c12984f50de2)))) (q (q (q (w 0x10344b3879311b6 0x1c2a04cc1c10926 0x264391824f0386 0x259c3c9840d0382) (w 0xe1c03040998926 0x70e04c85bc8383 0x14409f858f054d 0x88e24988490926)) (q (w 0x1f5c111847b0cd5 0x1e4c27e82238c7e 0xa7e04c877112ce 0x19042d087ad0e45) (w 0xa7c385822509ee 0x259c3c981c30e46 0xa7e04c87710506 0x1bc414f80f30f39))) (q (q (w 0xa7e04c877112ce 0x259c3c9822309e9 0x88e04c87710506 0x16a40ba80710351) (w 0x14407880e7048a 0x168429f8233029e 0x1c8c11284f70c82 0xa7c04c87710386)) (q (w 0x259c3c982230e16 0x93c0e18722853f 0x1e4c111870b053e 0x18cc3b841c392ce) (w 0x236c38581c30132 0x133a0e1c9670f26 0x1cc4121422383aa 0x1444a486410b42))))) (q (q (q (q (w 0x1e4c12781c304ce 0x3cc391822512ce 0x236c38580990ee2 0x70e16387ca80a3) (w 0x2643b8880100a1 0x31c29740518926 0x10402181a08133 0xd54266429f85ea)) (q (w 0xd641df42ab86be 0xeac1a5845a86ab 0xb2c46b83aa86bf 0x15ec2f883e888f7) (w 0x125e16583aa8927 0x67c0d181e90311 0x1266021819e8313 0x57e0cf815f0341))) (q (q (w 0x6de13681b70b45 0x1a42e544a38396 0x35c13b8034894b 0xb24172895c806b) (w 0x9e429182ae84ef 0xd4c1ad84c88a0f 0xf7c1f3895c86a7 0x7c46e45098186)) (q (w 0x7c01281a28af7 0x128424f862e8b1f 0x16a616083208b47 0xa22106c20d0af9) (w 0xa6c15442898a0a 0x177e14389248b7b 0x55c11281510285 0x141412b851a8287)))) (q (q (q (w 0x16c417282d08c27 0xfa42f785f10ac2 0x114c31742d1867a 0x158613f867a85cb) (w 0x83e109820f0af9 0x67a106c2110419 0x15f410681e900c2 0x5e40ce810d0a5e)) (q (w 0xcf42d64211821a 0xb522d8c3ad075e 0xeaa2f8c0c702aa 0xff434545a98b52) (w 0xbac13b46338ef2 0x19ae1df82778582 0x12661df80410931 0xcea346c33f099d))) (q (q (w 0xaac1e584930682 0x1cec34683208557 0x1c9c07586b28677 0x12742d382928d1b) (w 0x17bc25081b50366 0x1a9a0d9c3e90926 0x103420e84050262 0x98426441b581d6)) (q (w 0x98624d849d0ef2 0x10140da81310e35 0x9ac11d41b5881a 0x3ac353429382a2) (w 0xeb41ec81b48927 0x13ec31b87cd072e 0x20c20dac52504a6 0x105c3d383970cd6)))))) (q (q (q (q (q (w 0x169e05f80c70836 0x1de4319852304c1 0xab414d867084c3 0x148c24945ef9036) (w 0xff409845ef8bde 0x82c2f7871b0cf6 0x169c19c833f099e 0x31420e840d080a)) (q (w 0x41c04288ee8b4f 0x4a4095838b0216 0x19ec32f85230896 0x17bc38d869b0ac2) (w 0xaac19b820b042a 0x169c1d583d90366 0x6d405c80c504c2 0x1f34202810d072e))) (q (q (w 0x216431a87b30c6e 0x103412984fb0c7a 0x149420d8417083a 0x228c393410780a2) (w 0x8a429a4107820e 0x180411b82cd0696 0xd540ab83ad075e 0x8420d9c10d072e)) (q (w 0xf3c31784ab044e 0x142c1908451119a 0xb1c16583bf06b2 0x1ccc05f80c70b66) (w 0x18dc3e687a50366 0x55c24c810d0a7e 0x19042bb86350f4e 0x6d61cb825309f6)))) (q (q (q (w 0x234c1e5859507d1 0x14bc2f981b50756 0x31406380bf0e66 0x55c2d984990366) (w 0x14940868397020e 0x1f34320853f0aee 0x18d43d386370f4a 0xefa083c25309f6)) (q (w 0x151c0a141b385a2 0x168431f8269022e 0x1f7431a85a30be2 0xe5c1d68225046a) (w 0x14fc16a86370f9a 0x45e12984fb0c82 0xf3408b840d0365 0x18dc3e683ad075e))) (q (q (w 0x190429f85f10f4e 0x13ec11286350b46 0x1b2a08bc253072e 0x914121817d0a26) (w 0x1ccc31a85a10367 0x1f743208525022e 0x94c1cb84fb044a 0x50208bc10d020e)) (q (w 0xf2c1f441b5842a 0x105c35b421191a6 0x168c10883ab0596 0x3140ab8397044a) (w 0x84608687330be6 0x102c2ca869d092d 0x2fc399852f0422 0x1f7408b815705aa))))) (q (q (q (q (w 0x41c11285f10b46 0x18d4292810d072e 0x1e943e686410a7e 0x41e12984fb0c6e) (w 0x149208bc05710a5 0x13ac3ca4211881a 0xb92155c70904c3 0x20c2168c50f096a)) (q (w 0xb960008355101e 0x14221aac0ef0b95 0x3ac34c43cf817a 0x1a3420e84eb0dee) (w 0xfa60838525083a 0x1c0a205c5130c5d 0xf64202844b8262 0x18dc3e68397075a))) (q (q (w 0x1ed2284c25109f6 0xefa205c22d0816 0x102c29a82c905ea 0x106c3d3839708a6) (w 0xa4011819e88a7 0x114a2a3c82d0a6a 0xc842db854702fa 0x1422229c57f0af2)) (q (w 0x106c229450989d6 0xcf4284879505ca 0xe5c1d683af079a 0x19042bb85a1021a) (w 0x18d43d386370f9a 0x142a172c25109f6 0x57a19ec02704ee 0xf360bd815f8082)))) (q (q (q (w 0x1c0bd815f077d 0x1440e2415f8ac6 0xa5e0288296838b 0x9ea229c051108d) (w 0x144446427b80a2 0x14ae028852a8a13 0x22c2140c0510501 0x14445b456380a2)) (q (w 0x3e028800e8af3 0x522acc0510ab1 0x14400c401580a2 0x81e02882068033) (w 0x9c2104c0510411 0x144310427180a2 0x1656028867c8aff 0x252a2d1c0510e6d))) (q (q (w 0x14407f45a780a2 0x14602880a681ff 0xa7c1158565041d 0x9dc2db87dd079a) (w 0x15dc1cb815f067a 0x9c31a87a70c82 0x19841078648814f 0x19e428a82870292)) (q (w 0x29c05e87b50816 0x18d41cb87030e12 0x18f442c86410b42 0x434275841b082e) (w 0x29e12884fb05ca 0xeac1ec84eb0895 0x18dc3e68405072e 0x41c1f4825109f6)))))))) (q (q (q (q (q (q (q (w 0x8ac107415f8a4a 0x9de26484cf05a2 0x1840cd88c70419 0x9da0cdc10d0a5e) (w 0x1c241908339067e 0x57c05383be841b 0x13ec31a87a7072e 0x149408383e904a2)) (q (w 0x14cc275820c814f 0xe5c01385470a5e 0x18f442c8577021a 0x106c20b810705ca) (w 0x19042d0882d0a4a 0x2024053817d04ea 0x94427d86350f4e 0x13ac384415f87d2))) (q (q (w 0xeac2bd80c9079e 0x5f4416827502be 0xe5c172841b014e 0x168408681070a4a) (w 0x18dc3e686410aee 0x13ec31a88090f4e 0x149420683e904a2 0x32607185ca814f)) (q (w 0x41c3c484ef0e1d 0x3c2eb40a7814e 0xd6420b896882bf 0xc41683bf02fa) (w 0xe128810d072e 0x91c0a9828d128d 0x1f740bd84990456 0x106c2e6852f041b)))) (q (q (q (w 0xb341658003082e 0x1f343d3884b0756 0x18dc31a85a10aee 0xfa4128810f0c82) (w 0x29c0868525072e 0x8ae48b85ca8007 0x1c3a13ac27f069d 0x3a411542778262)) (q (w 0xf3a14fc89d01c6 0xf9c14f83af041a 0xee409c80350d22 0xf6422a810d072e) (w 0x15dc2d082510006 0x1e9c31b87cd0c82 0x29c1f4810f0c6a 0x13ac0cb85250836))) (q (q (w 0x29c13b8702814f 0xc1ec8405020e 0x1742001c5250422 0x172a053c00f0032) (w 0x168c007810f8032 0x174a106c38d0712 0x8460078019002a 0xe08382ab0005)) (q (w 0x2c2083c4870629 0x93c3ee40b18202 0x178c3ab4101844a 0xa7e080873284ef) (w 0x57e00c801502bd 0xa9a02ac055061d 0x1612155c2970b2a 0x1652166c00f0032))))) (q (q (q (q (w 0xb9615782a9052a 0x9cc2bc85950d81 0xe5c14f42e585ca 0x3c00a810e853f) (w 0xc562338186821f 0xf3a13bc2770de9 0x21141d7830b05d6 0xe5c31b863f0f9a)) (q (w 0xc5618a862e867b 0x6a1e6c3870871 0xfa60078019002a 0x102e350884b0d51) (w 0x1c9a225c4ef1139 0x12341a3435586aa 0xd1e03e8319062e 0xb32058c2290161))) (q (q (w 0x540534229802a 0xa5614a81c4814f 0xc36e80031211 0x42608482aa859b) (w 0xa9c10e82ab8252 0xd34110808e8933 0xa5c1558127054e 0xa3418a408f8212)) (q (w 0x42612182450a26 0x1c4a093c1751049 0x19bc31b8385067a 0x23c110869109ea) (w 0x4e444e878901fe 0x5942f184eb0eae 0x8f40b3814b02c2 0x23e20d810d0772)))) (q (q (q (w 0x203c1e785350b51 0x18dc31a87cd0f4e 0x9dc06180bd09ea 0x2e40478279119e) (w 0x105c0868003072e 0x112c1d740bd8836 0x178c27a86370f9a 0x2f41cb808f04f2)) (q (w 0x4e407485ca811f 0x36c06783b909d6 0xa5a047c2cd011e 0x2f615482af043a) (w 0x9f413985950ac5 0x58629180c3817a 0x1ae438186990e1e 0xb34206841d011e))) (q (q (w 0x59614c8294811f 0x258a047c08f0a49 0x15b40c341678592 0x9de25e8518830f) (w 0x1c6c35e81610e4d 0x1b7c0758696852b 0xb8c31886aa8557 0x1aca166c3bf0962)) (q (w 0x10141ec80eb0262 0x1fb41664315883a 0x1f342f1840b0d42 0x13d42f386370172) (w 0x10741cb831501d6 0xb3620e840d0926 0x103416682950d35 0x12f42654295883a)))))) (q (q (q (q (q (w 0xa5420e82aa859b 0x6aa14ac5250006 0x572017c02f02e6 0xa0c45741ab839e) (w 0xdfa155c51d099a 0xd2c26e82b90462 0x7bc28982870a96 0x91412185670ada)) (q (w 0x93c1cb82e90212 0x106c11f8005044a 0xe5c0808003077e 0x1e9c32085a10c6e) (w 0x23c14a89490c6a 0x137423382f48463 0x90c2b585130b72 0xefc20d8109048a))) (q (q (w 0x89412780030462 0x1e9c31b83970202 0x252432085a10c6a 0x93c23e8295011e) (w 0x1322001c295011e 0xb2c19c833f05a2 0x89420b841b0642 0xeac31e88590c6a)) (q (w 0x4040638533053e 0xeb405f823f000a 0x18dc3e683970006 0x11f404782951292) (w 0xe14a808f049e 0x23e001870904c2 0x1c84075841d0d59 0x127c25084dd044a)))) (q (q (q (w 0xe5c04784f50c6e 0x1ecc24e85170006 0xc25084f50c6a 0x23e1b784748007) (w 0x12c205bc0b704c9 0x137c2e541018f8a 0x8c607780e50213 0x1eda130c4eb0b95)) (q (w 0x1c32132c4e50006 0xa5613280030fc2 0xa7e07180e90fe1 0xae61c5838f0c11) (w 0x12f412481870d39 0x147443188130976 0xb4625a888e830f 0xbd607480e30ba1))) (q (q (w 0x32218ac2970551 0x19c2e540c981d2 0x1f3c425433d80e2 0xdfe3e785da869b) (w 0x132a1e7c0430a15 0x53c0d6440b8392 0x12e40c0846a8897 0x996132870e88cf)) (q (w 0x24da0ecc1d9035d 0x16fc4af447589a2 0x8c1d7447d86ba 0xfb41fc815e8927) (w 0x12862598476893b 0x106e20d82ef1261 0x1cb225cc04f0b95 0xd641e744dd8052))))) (q (q (q (q (w 0xe5c1df879f048a 0xe406a84b886b3 0x1f424785e30166 0x6b40fd81948167) (w 0x4dc09441958362 0x12040fe41378932 0xba440f893283f7 0x1eec3cc41fd896a)) (q (w 0x10c429343bf8006 0x256c34743cf877e 0x3ac358840f076a 0x10436c440f872e) (w 0x1e2423e86e30616 0x17943e68397113a 0xe0418485e90b8a 0x12e614a849989c2))) (q (q (w 0x12e43ab84e10165 0x17943e6883d0d22 0xa541cb83a10f3e 0xefc20683cf021a) (w 0x1e6c26883628167 0x10341b1c65705d2 0x12643cf43bf896a 0x1e621e7c40d021a)) (q (w 0x5642ff44998006 0x1e2408085ba8973 0x222c242848b0f1e 0x1dfa080c757072e) (w 0x1f243ab8101079e 0x1264059c0b3052a 0xbc4177895c8203 0xf3e0c187c085df)))) (q (q (q (w 0x1df2245c2e30941 0x103c00181010a46 0x1a3a250c003052a 0x1e7c49f85e50cb6) (w 0x144e0018397053e 0xc291840f0ef9 0x14962918100881f 0x61c175803f061d)) (q (w 0x17dc32882490bb6 0x1e9c29c85a10b8a 0xa3c3cf85ed0bd2 0x10341c085130d62) (w 0x1d040cb85250efa 0x103c39282250eaa 0xfe14a80030202 0xe1c336822100c9))) (q (q (w 0x4dc1ec843906e6 0x1b5c14f80e301aa 0x24dc243844a80cb 0x12f43c684d102ea) (w 0x146c39c82490976 0xa3c45c82891026 0x1a3c13f80650d62 0x1e942fb8651107a)) (q (w 0x1e9c29c85a10f9a 0xe5c3cf85ed0bca 0x1f400187410202 0x1c9414a8225081a) (w 0xc292877d0942 0x6b4093878c826f 0x49e312816903f6 0xaf415180b70b29))))))) (q (q (q (q (q (q (w 0x1e3423b81af009e 0x92440984b302ea 0x2c112828f1172 0x19435881270e4a) (w 0x194441e868f04fe 0x16843e6861b0bee 0x17942f487a70a72 0xe5c1dc879f0bda)) (q (w 0x1034246807d0dae 0x19600185230efa 0x8dc2d88029075d 0x1e1a05bc7ef0f9a) (w 0x40414a813700ca 0x1e7a01fc03f0006 0x10343be40658786 0x3ac35841278a46))) (q (q (w 0x1fe426c8238826f 0xfb41fc860882d3 0x58420e86b0830f 0x1fcc0b441fb8dae) (w 0xfb43044169875e 0x1d544488449120e 0x4040fd877c8493 0xbc443541fb8006)) (q (w 0x10340fd429f8306 0x1df4448875483f7 0x1a3c1fe82748547 0xd1a13ac0b9018a) (w 0x13c40d8661043a 0xb9400580fb01c2 0x1d5403e85e30c22 0x9d41d782bf058e)))) (q (q (q (w 0x5843cf85e50f9a 0x8bc1cb83b90742 0xfc36b8101052a 0xc3be81fb08aa) (w 0x241c21186088017 0x19b44a186b0809f 0x206c13f8221017a 0x1f342fb883d0d1e)) (q (w 0xe5c3cf85e50f4e 0xfc08082950dae 0x2e00581fb0006 0x13a01fc2490ef9) (w 0x1df43aa803f0546 0x13e2738786807f 0x2e00181010016 0xc2a05ec1cf036d))) (q (q (w 0x12d41b140fb85d6 0x171407d86d88203 0xe5c2f285e90f9a 0x202426340fb858e) (w 0x55c2b782370b1a 0x50a0fdc24d044a 0x210c1de414382aa 0x1fda14ac24d0493)) (q (w 0xeb2151c157058e 0x1e9c3fe83bd0aa6 0xbc61cb858d0b26 0xd8e23e80fb0779) (w 0x164c0cd87fd0925 0x50c11b819d033e 0x16642b881a7050e 0x5f4112810d016e))))) (q (q (q (q (w 0xd3421c40b783f6 0x1a742fc85da8337 0xbac36c87330f9a 0xe0423e80fb1066) (w 0xeb207dc2c7072e 0x7ee1f1839706fe 0x5a6163815702d1 0xd3606287f51079)) (q (w 0x1fe20fdc0c503f5 0xf0e151837f89b2 0xf0a207c3610365 0x59a225c157058e) (w 0xa3c03241678566 0x129c3004065883a 0x1794286853f0f4a 0xa741de83d90bda))) (q (q (w 0x14fc11d4477872e 0x11dc3cf82670bda 0x1ffc300447782ae 0x17dc1e6448d8476) (w 0x1f4c2ae87a70282 0xe5c28580071082 0x1b321e6c40d021a 0xf32249c0c70d86)) (q (w 0x92414e80bf02f6 0x18241a88225072e 0xf641f884010926 0x55c112834d0d1e) (w 0x68a1e6c4df072e 0x83c25584cf0382 0x2fc299852f0b02 0x14fc42c8237018e)))) (q (q (q (w 0x17b42f4817b0aee 0xef41248287051a 0x89408683970cc6 0x5ec12441c182ae) (w 0x7741e6850c8927 0x19420686b1052e 0x9fc154881b0dae 0x55c112834d0d1e)) (q (w 0xc26f8397049a 0x1f3424b891c879b 0x14342fc85f707b2 0x71c0ee87a30882) (w 0xa0c0b2813d070e 0x206c2ac82a90cda 0x1ac420686d7072e 0xed434744978b7a))) (q (q (w 0x16f424b86b10943 0x1a3a285c40d072e 0x142c289c27f1242 0x4341e68725081a) (w 0x137c001800b0de6 0x142e275870c879b 0xf3626f8003079a 0x14c0d185970485)) (q (w 0xaa407e820b0506 0x2e4347827f1036 0x89412682a3069a 0xa8e0ab8003072e) (w 0x7ee24b81fb0d1d 0x7ec07d826702d1 0x1bcc1cb82a30e4a 0xf3428580030016)))))) (q (q (q (q (w 0x3ee26f8003021a 0x11da032c22500c9 0x19840b4c68f018a 0xaa4157816503ba) (w 0x77600186d7012e 0x10740ee827f02d1 0xfc35880650e4a 0xfe001877d012e)) (q (w 0x1c3401f82750895 0x3ec3be809709d6 0x2c379839708aa 0xc02784df0006) (w 0x7043be403f89be 0x1bcc12681270a46 0x137c001803f0016 0x3ee00184df009e))) (q (q (w 0xb2c1bc84bd0bfd 0x10e414487390a3a 0x1f342fb86510756 0x5a62f287a70a72) (w 0x146c25e84bb08e9 0xf20e0c2890a3a 0x19b410f808502de 0x1ef41d5813d057e)) (q (w 0xe5c1da868f045e 0x7ee3cf85e50f9a 0x4ac04289430cd9 0x1e9c2fb81fb07b2) (w 0x18943cf807301aa 0x1ac41da868f054e 0xef20fdc39701d6 0x7020b4c39702d2)))) (q (w 0xf6c48e860b0206 0x5940e3816907c2 0x3ac35881fb0506 0x1d543be86d7072e) (w 0x2c379815708aa 0x1038006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,1491011),(3,1769950938648330244),(5,1116985623434682453),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,792726454291046533),(23,70126110063690805182537894),(24,1044949476249747589),(26,1026941673467609245),(28,70126110207819738898407560),(31,9445872434725977251925),(36,127558852092039),(37,11274756136),(39,139104864895076),(40,6862968007225662095493),(42,12101424440460527673351),(48,21763099804354644795244548),(50,3210116305583805472799),(53,74960817064825511073480744),(55,210014908588079),(71,1044962120499052710),(74,47522051017481406482645614444041871364),(75,15099961385),(76,119989023840511190087385094),(77,196819494412358),(83,981897982156128310),(88,130869245478019521155596307),(89,9298280502372676067413),(90,15385134050509878386741),(91,1182079705982005244230863213316264561955979270),(94,3910984495092619059228),(97,1153060604170485919),(100,16912736388),(102,1116979029250982008),(123,11363464596172743024660),(125,626429700176149857710492803125),(127,846773498512949407),(128,463922444504809545),(129,2765597328859128274790500692209337378961637429),(131,8523332621290513662121),(132,136898996650116),(134,67),(135,138553096519884),(136,4464575992129231691817),(137,1013430876397756575),(139,12101501001654193168391),(146,140750240473255),(147,9482766000939929952343),(152,139103322226908),(154,1153060607928934588),(155,136351723749406),(156,138552827691103),(161,421967748591690496642458695917587398803462),(162,28317776298905680239081928889019481727974089310212),(163,1585320400853245984),(164,218259904036963),(174,10773348923201055662084),(175,981897982156111924),(176,1139534412125585567),(178,105015642783906),(179,262470492295739760873408970758),(181,172041),(182,810742502202318980),(183,1026919682631073957),(184,3375225),(185,1026919682631049348),(188,2150190453584585897409895756611588),(194,10846928735012546469894),(195,9335169517714511872120),(196,6004321182253668927816248772853766),(200,13909268404030593753126),(201,202317522141229),(202,70126183859670450447646854),(204,15100870713),(205,250093207855174734044971270217),(210,126458200178887),(211,93695551328666912121331753),(213,10773348932546904498180),(217,68629671273067622827868846096598319145),(218,10625545285380646092828),(219,3910984495092619116572),(222,1603336999258267693),(224,63477857599022450099666846127023751199),(225,13134536690778379984932),(226,102266259734690),(235,126941195826498353548787724),(236,70126110063686956488917124),(237,3481957),(238,2854839792377875628855577414081159958001786921),(239,544988887400448032),(240,16040902862),(241,1067474069576982676),(242,207266130001999),(245,886458763679633921591971536934),(248,11437233557518980341775),(250,990909029768831124),(252,128452426897000134244352014),(254,463918595744276488),(255,16040706225),(259,1153021021282099345),(260,65894390187793823386845316),(262,1135030815786934473),(263,1783483730447704105),(264,1035947774888738918),(273,1657368647431487533),(276,981897982156013608),(277,1135017619163857030),(280,16711606404),(288,31133566349611409837785129),(292,28412966863738570528931878),(303,127006345191599),(304,99515601305732),(306,138544304267316),(311,70126110207819738898301060),(312,1153010575720292497),(315,210014908694575),(317,103915527094429),(320,1153024869572796561),(324,210013029621791),(329,93089354384378223936118804),(330,232759024547741865073870970918),(331,105014904504479),(334,423388948346871828),(335,31133049957871486172020743),(336,4464364293807875063816),(341,14094969900338445533264),(344,936859236700815493),(348,9150598490336890331256),(349,887298196832829572),(350,896305396087570564),(358,202317387661359),(359,250082023889224098342498541576),(360,196820836606022),(361,11953940565911115702276),(362,11363739315200122454036),(363,13490167941),(368,125359158239381),(370,1153060605110067362),(375,2150190460839210870385628521054212),(376,11401240882758007037972),(377,12027664488512367419398),(378,100066229518390),(379,12027736550504854511622),(380,9187518998432269648040),(382,29319919527918515347783700),(383,8560329696077853819015),(385,2150190453584401461496005454520324),(386,1035941177416278150),(387,1472713363241877508),(390,1477262046537498692),(394,1153024870243909791),(399,4058720597062372016160),(400,15053020595190753755202),(402,923326993851793540),(404,107598198429891477224464425),(405,932334193106534532),(407,1010270297291035981310715248685),(408,986377388634980484),(409,272377942209133270787797884966),(410,119860593524899),(413,8276134274198908866357629110730800),(414,138549807693961),(417,129661279064764051601522700),(418,936859236700815495),(419,8744662023328234832041),(420,67707446857794294348103816),(421,15053034108739421585474),(423,77380587534779238151594132),(425,202317387915335),(426,138548264075318),(428,3813849396033140247262067262476668246255878148),(430,227054990254153),(431,555399980357053359880263014483896390156354),(432,1842030525603495980),(433,1182076985717155296462740022719612139399036981),(439,16040648878),(443,4464566959640202780692),(447,30528513261094473547677716),(449,1697891148137685042),(472,945888952177100037259702812692),(474,29319919496391666742583325),(479,463924093772251209),(481,16783227654645105135416356461735084052),(487,17614360195764928077432756408097587204),(488,1008928926910234782),(489,72573539311671),(490,16979230787),(500,981897982155915292),(513,227807264501303328064137478173),(517,1657385143259996197),(519,37728467773406044674176724782545607194146626699305),(521,12986944721041146249247),(525,495452590436966479),(533,1139531116677685405),(534,1071983720276877513),(541,240188780772708476631948460052),(553,1153018272503029917),(563,1612345298024587311),(573,107606942186589563183054925),(574,436896997912944708),(580,140754200338633),(581,1044962118283944007),(582,484613270966177413922304841842466893365268),(585,232759024547746369773009969159),(586,74962182515734772207386790),(587,23386847579153409370627969782779918458517575082050),(588,138555108810837),(590,9335065932723052249140),(592,5030423855269224983958961460256799),(593,3910984495092820459548),(594,1135017616814973060),(599,1639370194458083372),(600,1540287703248683081),(604,17614319690372888063741565640496234533),(608,16040706222),(609,16710443045),(611,7261835529744121306507266079662116),(622,1032467684651535479699652378629),(643,139103321890992),(644,1153022121733275805),(645,139104864895028),(649,5132063705109530798144770078842933),(655,66526762426450),(660,1751936540138848260),(661,105015844151461),(662,127242468005664834749366291),(663,1787965337157812228),(664,3579060210201176481821),(665,1823994134176776196),(666,1842008532686258180),(667,15385071001765033975876),(668,3514711),(669,1544786353395793975),(670,23690420280),(671,3547445),(672,227055460081726),(674,15237433991081576816678),(676,1751958533056086060),(679,3350811),(680,3547421),(684,1153024870982107281),(685,3547423),(688,1139514621787815964),(690,3252517),(692,3252519),(694,3350823),(697,3481897),(698,2695465),(699,3547433),(700,139100905914530),(702,1783483730447679532),(703,1139534413065109649),(704,1819512527466643500),(705,544968543952085012),(706,756685010740740136),(707,32946918338680239438708780),(709,3350833),(711,10920724719606218006533),(714,102266461036706),(717,3137847),(719,28412966877252668013076533),(720,3547447),(722,3350845),(723,1013429776952729733),(725,3187015),(726,247610980104290664207699984388),(727,3252549),(729,195720251220004),(730,3252551),(732,3318087),(734,140750106321055),(736,2793801),(737,1121527164670107745),(738,3481929),(739,118211727753246),(740,954843394345042004),(741,138548264091780),(742,14610298737421724516418),(743,963850593599782998),(744,819735405523927094),(746,1585320401323090000),(747,810728206269186100),(749,1585320401323089993),(751,210013029621815),(753,13490266260),(757,981901280825409620),(762,657604719426961424),(765,1212551),(767,262470492037476332793191841836),(770,13134568224770857803817),(771,419245489656327940694835022079390155702278),(772,1117012568181407864),(774,1013430876867526815),(775,3449189),(776,1204360),(777,210013029638203),(778,14295302277),(779,269902968825080357342314709038),(780,3449191),(781,3481959),(783,1616826354845016102),(786,136351723847800),(788,1114133),(789,544994933439070225),(790,89469698030781981306200081),(791,1860053722890649650),(796,202317388111920),(797,115767265224433358701264951),(801,1396182409099534389),(802,1396182408629755935),(803,119998505593084561551015940),(805,126455917699124),(806,126458065182804),(810,711654512695975969),(811,549495785696976969),(812,1585320401322614801),(816,139104060448925),(817,3468379745758382325815),(825,140752589652175),(831,93091014622876103306788905),(841,12986944723789992796192),(842,711649014467035166),(846,123314344747336099095494722),(847,14429487134),(858,14094352912690812010558),(863,11342610565),(867,15975344269384107860009),(871,860283745827127432),(872,262468981064678267941168398340),(874,30528771538038851413549064),(881,1477234008990973960),(893,1153045214564835473),(904,262470492037476332793527459884),(916,250093509127236798688449036308),(917,1783486482448072748),(921,15089819494550180372486),(922,1612345298225913897),(925,15053020599039849799746),(927,886458763938100011655152197670),(929,127006881923183),(931,1116994974048518160),(957,1612356293946564646),(975,188022797295701),(976,210013029818430),(978,3416421),(979,3383639),(980,3383607),(981,14094708639879790002231),(983,1396149973103861813),(984,262474118076930293647676858374),(985,3383679),(986,1396149973103861779),(988,1482872),(989,17249017952),(991,14899929223),(993,1544781406935744532),(995,18740416487090127596978196),(996,140754200109225),(998,3416405),(1000,495447641426477104),(1002,1044962121573015718),(1003,3514721),(1004,1720563081526624343),(1005,20737630264),(1007,16711581748),(1008,2039860),(1009,16979525716),(1010,139100301197364),(1011,12080283700),(1012,16979525684),(1013,544965795038658580),(1015,3416373),(1016,1116972980930379896),(1019,210474592166826171374978236436),(1020,30528992889958886600376340),(1021,29319845709414273399390228),(1022,3514709),(1025,1585320401322639391),(1026,13134536697925339783204),(1028,3383655),(1029,210013029883966),(1030,1531277205727518788),(1032,1720563080452825150),(1033,210013633888318),(1034,8859074590),(1035,116557091602462),(1036,136351723749462),(1037,140754468339869),(1038,1212425),(1039,1860047126156468294),(1040,10537205893),(1041,11363568181163262910484),(1042,1720571877149884454),(1043,29319919473868721810046984),(1044,1585320401255964704),(1045,115464959982556156892004372),(1046,1396146674501730323),(1047,11363464596172743024676),(1049,1540284404713799750),(1050,10921089515574551453732),(1051,11437260579666835972134),(1052,13134536697924198768681),(1053,89464237146016167670128678),(1054,12544222866021097578525),(1058,3514697),(1062,113944653082425120482689044),(1063,8412616116498780954676),(1064,8412616117598292582454),(1066,1477234008990990404),(1067,12147892357),(1068,3481969),(1069,12101519022650443767878),(1071,109960827248721),(1072,8117414155483744444549),(1073,210013029646387),(1074,12544222866021097775172),(1075,12544222866021097381908),(1079,6715317457704702353462),(1080,1396182408629755942),(1081,8117414156583860076691),(1082,11275272232),(1083,554659404659050865896937603208),(1084,210014909030494),(1086,16913195038),(1087,463926293265104934),(1088,117658348167263),(1089,1396148323836420146),(1090,1477220814515478536),(1092,33249260510085931162066982),(1093,16712007905),(1096,1153060607928934601),(1097,1153045214095081631),(1098,1153045214564933789),(1099,1477220814515675153),(1100,1720563079982800927),(1101,17181409343),(1102,1135032463845400645),(1103,16711860310),(1104,954842291477291049),(1108,1116992775226073129),(1109,1612349146651205670),(1110,138548129177641),(1111,12752224305),(1113,1116992766971650089),(1114,2039971),(1116,1720435537305067551),(1117,14094708618988599255087),(1118,11437233557518980292615),(1119,24696938576),(1120,1589822349669498935),(1122,210013029539887),(1124,127008492937417),(1125,93693817303195487094300710),(1128,1603340847884836932),(1130,25636462686),(1132,1482836),(1135,202315508604967),(1136,210014103388219),(1138,210013029818447),(1139,981902380337037398),(1140,1531274456948449348),(1141,33249260523596730044178473),(1142,138549069095007),(1144,14942340134597927993410),(1145,14610298741271156064322),(1146,12027664488512367419431),(1147,11437445227251558137863),(1148,727939875633203098366972854311),(1150,119859250970779),(1151,1585320401457348681),(1152,1697910392141512736),(1153,12986944728737324990481),(1154,1153045214564835529),(1155,1153045213558153375),(1157,139099495890984),(1159,16711483432),(1160,118208774602782),(1161,9933299845),(1163,13490364549),(1164,14295564328),(1165,544988887534608416),(1167,227055460081746),(1169,4464548966684317450269),(1171,544988886124978205),(1172,6494042131301458313297),(1173,3468402264857574285341),(1174,227055460081749),(1175,911157118063833467322133741634),(1178,12544240884268099248148),(1181,3088695),(1182,210014103625815),(1183,11342684293),(1185,1585320401456848913),(1186,93090424327065744601137181),(1188,206716306645045),(1190,13909331475868269846596),(1191,8412679160296561352741),(1192,792726454291169425),(1193,1135017066924613713),(1195,262460819745340580137078677510),(1196,1657385142522028080),(1200,93091014604860055328464916),(1202,120960574890117),(1206,36573400627088853301493780),(1211,170982178742325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a629185130ef9 0x1c940b48103009d 0x148c093810d01f6 0x1fa400184df007e) (w 0xb1c1b140fb8006 0x4340278381072e 0x3ec001877d024e 0x1fa426f803f0a46)) (q (w 0x94c025403f8006 0xfc001879081f7 0x22a4120403f89be 0x206c24b820b0e4a) (w 0x131a081c22f0f22 0x55c2ce85730c36 0x5a444d81a682d3 0x2c379804f049a))) (q (q (w 0x40c25041698f22 0x7743be4103872e 0x2c379810d0206 0x16f4358841d0f22) (w 0x1fa402781690e4a 0xa52081c4df007e 0x1bcc1cb817d044a 0x1c920b4c7910016)) (q (w 0x1ccc19d4137826e 0xf64105829d0756 0x134409582a70836 0x354042817f0506) (w 0x2094409893d0a2e 0x14e430d86510c4a 0x1bcc25a879f0bd2 0x1a3c31387910016)))) (q (q (q (w 0xe5c48f85d9107a 0x17dc09b89430cda 0xe5c0b48725123e 0x4de291877d021a) (w 0x5a640487b31049 0x40c09381370a15 0x4de001803f09be 0x2dc2c687a91059)) (q (w 0x934112829f046a 0x11ba05bc39702fa 0x1364113817905de 0xa4c11a80b10c36) (w 0x17b42f483e707be 0x1e7c14e82f1003a 0xed43be81990c4a 0x1c9407586b1083a))) (q (q (w 0x4341cb84b5016e 0x1e4400586f3018a 0x9fc3478267007e 0x137c09b82790e1a) (w 0x10e403c89288163 0x1f3409f85f90cda 0xf8c41e86b105fa 0x49c152877d076a)) (q (w 0x15e406280b10a46 0x1b5c3aa868f0e1a 0x9e413f84df072e 0x167a058c003026e) (w 0x5943588725083a 0x2de14186d7052e 0x7f2005c00b0de5 0xab43a3805d070a))))) (q (q (q (q (w 0x14c43be8199016e 0x2c386819705d2 0x9cc13f82790d1e 0x2c401f810304fa) (w 0x1df2005c4df0f22 0xe5c0058523077e 0xc058803f09be 0xfe04784788017)) (q (w 0x122a047c24f01ed 0x166c40940b182ea 0x15d437140b7834e 0x40e06a886081ef) (w 0x1b42093c0eb05e9 0xacc2d64137856e 0x186086806083bb 0x250a0fdc24d0481))) (q (q (w 0x3402841fd882a 0x89e24d861680a3 0x50a0f5c18103d5 0x4341ac4143849a) (w 0x69e12681a68483 0xeba05bc24d016d 0x7542654273858e 0x3f4170831684eb)) (q (w 0xa7628185fe852b 0xa7e0be861f0e69 0x19ea07bc0f70345 0xa9637b82a3818a) (w 0xace34080c50df9 0x1a1a170c0c50d11 0xbc638282ef818a 0x20cc0c880b10a39)))) (q (q (q (w 0x18d43d987a7081a 0xfb4211844885eb 0x44e1c4811285fb 0x55c3f787a50919) (w 0xd361c584468677 0x4aa0c4c1550311 0x17aa06fc08501be 0x1a0a1acc3ed07f2)) (q (w 0xd0a1b1c3f507fa 0xb0e25482c306fa 0xd0e134826b0b01 0xf043ec82e30e85) (w 0x1f621dfc7a70f66 0x34c43940b18162 0x1ecc3d082f481a7 0xf0217ac40d0c6a))) (q (q (w 0xaea1e6c2450086 0xb7419a80150032 0xadc1dd42dd85be 0xe0448042b5856a) (w 0x5440a243bb89fa 0x8fc002822502ae 0x1561c28054828b 0x105c1cec39d0779)) (q (w 0x14a42a680ca87bf 0x12b439540cb821a 0x83c1be84cf099a 0xe7c1de420f8b9a) (w 0xa340bb883686fb 0xf9e1f285fe877b 0xdf40d981ef06c1 0x50c1cf882d0f6a)))))) (q (q (q (q (q (w 0x1e9c2d0822506ee 0x14fc04781cf0c6a 0x22f43f584f90c82 0x13e432085a1044a) (w 0x19042d082251106 0x220c0a141b389f2 0x11720a1c225117a 0x304299436182ae)) (q (w 0x10742a040bb8176 0xaa435186350506 0xb942de80fb09f2 0x2c29186c50dfe) (w 0x2ec1a140c184ce 0x14340f183148177 0x2e405d83630d06 0x1b9c0d983bd117a))) (q (q (w 0x168432286a30186 0x89412784f90c82 0x43413380c10e2e 0x148c37f86c50ec2) (w 0x25dc32240c18016 0xb9435187170367 0x148c00586c502c2 0x8ec0b581a283c7)) (q (w 0xc56273875c82d7 0x15fc450816b02ae 0x103a0b5c75b0d8a 0xe7c3da837d050e) (w 0x19fc11981510286 0x5ac38b8225077a 0x1b9c3b0810d0182 0x190429f85770b42)))) (q (q (q (w 0x3ec27c86350f4e 0x2c37f875b03c6 0x137c00584e90eca 0x3ee112867e8183) (w 0x15e20a1c7ef12c1 0x5ae15682af0402 0xa7a0f1c24d0095 0x128c2c7429f851e)) (q (w 0xf9422143638196 0x18ec408437786f6 0x10f21cfc28f0a76 0x134c48f440f8a7a) (w 0x134c080441790f2 0x1ecc20b41018cae 0x157a20dc635082f 0x160a0a0c1410a5e))) (q (q (w 0xb3208cc11d0232 0xa4428e42cd9176 0xab41028578888f 0x88403b80ab055e) (w 0x32e01280ca8897 0x52c0a689510be9 0x52e00b800d0026 0x18d20a6c32d10ed)) (q (w 0x106c27a446f903e 0x258405d867e8837 0x11de2a4858888eb 0xe7a0e0c80b0381) (w 0xd843c1439f883a 0x122e1c088be86c3 0xb1c39484db0ff1 0x3cc390448d82ae))))) (q (q (q (q (w 0x208c1d644978ede 0xd36214834c8943 0x4c2092c2010249 0x1c02100c42107da) (w 0x1f8a251c6ff0016 0x1722256c7730016 0x1daa263c4e90016 0x12ec11384cb89ce)) (q (w 0xa2426684cf097a 0x113c20286a506e6 0xfb41e4844905fa 0xb9437482150e5e) (w 0x1b242bf86690a46 0x18f43d988590402 0xb940cc84f70c6a 0xf2610086c90a46))) (q (q (w 0x8041e484df0ee5 0xf2627584310182 0x142e364800b0d89 0x1252289c2c711a1) (w 0x241224ac2e30966 0x15dc41a44b3884a 0x13dc1b68641052a 0x253c10a8525889a)) (q (w 0x239c38086690712 0x2c0cc86e90ee6 0x55c29245299122 0x1b9c3ae88a10712) (w 0x15fc29487650bd6 0x3cc251819909be 0x13ac1fa83c91122 0x3cc285852309ce)))) (q (q (q (w 0x34070452587ea 0x178c17284eb0c22 0xfd41fe852500fa 0x3cc47345258a46) (w 0x19cc27485eb0016 0xf2429188910a4a 0x3ac079842e8a4b 0xf2429184490ce6)) (q (w 0x239c00585ea8793 0x142e079850a885f 0x211444282c70995 0x1d2c02e84fb0c7e) (w 0x2c37487730cd2 0x6642bf852509be 0xf241fa850b05ca 0x13ac06087590a46))) (q (q (w 0x3cc21883c907ea 0x38403f80fc85cb 0xf2649d883680ff 0x10942268365078d) (w 0x39c03f800f0997 0xff41fc852301e2 0xb3c18a407f87da 0x4d402e82671142)) (q (w 0x1b9c33386ff0e2e 0x66417287490bd6 0x148c22484210ce6 0x19fc27382f0862b) (w 0x89404780c50cee 0xe52178c26704fe 0x190429f82f1026a 0x148c339819909ee))))))) (q (q (q (q (q (q (w 0x854167804e85e3 0x1d5409a805d04ce 0xbc437986090cda 0x19cc22784df0332) (w 0xc5429184490842 0xb3e273871c809f 0x13ec15286370676 0x1c9436f813504fe)) (q (w 0x664172804f014e 0x1124210867309be 0xa72027c3150a46 0xa2428d84bb03a6) (w 0x1ecc31587d10346 0x18d40f382150aee 0x17427d85790c82 0x197419b8135051e))) (q (q (w 0x1c3437e815f0d32 0x13c38486f70dba 0xdcc2028421084e 0x1fc22784490ce6) (w 0x137c0cc82e5000a 0x57c1c781e78a46 0x1084339844f0d72 0x1ad214ec5230892)) (q (w 0x18d410881750f66 0x13dc14780b70322 0x29c19a82bd0d2a 0x169c00a80190452) (w 0xa7402782b9071e 0x19cc2028421084e 0x137c172844f0892 0x13e1d081990a46)))) (q (q (q (w 0x6419a82bd078d 0xe2c22285a7002a 0x25220c8c3ed07f2 0x846112828f0706) (w 0x6400780a70d2a 0x224c2128187002a 0x148c26f82e5089a 0x61e1f683f90332)) (q (w 0x13c1d0819100fd 0x61c212849c80ff 0x148c027807f089a 0x109437d81e6809f) (w 0x148c1fa83590d8a 0x13a42f5407f809e 0x13a418a4187871e 0x11243398421030e))) (q (q (w 0x148c027807f089e 0xb4048404f89d6 0x112c0b586cf071e 0x206c07e827d0af2) (w 0x1dc15782ad0296 0x1fe29180a30442 0x13ac27480e701c1 0x13c29182191036)) (q (w 0x3143f7808e8123 0x89412185c90b32 0x6c2eb824f09d2 0x17ec07385d10fe2) (w 0x13ac26f82e50122 0xa0c15782671036 0x13c2918219055a 0x6c01686be8037))))) (q (q (q (q (w 0x13c2918219024a 0x3c2bc81348037 0x160a048c523001a 0x1b5c33a86c5018a) (w 0x15e427486bd0d72 0xb9409a826704fe 0x28e275852309be 0x1f343d980c51055)) (q (w 0x101431b863507d2 0x113427a83d907fa 0x13a42e48395089e 0x29c0618695051e) (w 0x57c00c8609002a 0x6c04880a3066a 0x148c10084df05ca 0x132c027807f09d6))) (q (q (w 0x8640d4401b8a46 0x10141e3404f80fa 0x1a7c147824310c6 0x1ecc19a800f0412) (w 0x13dc32086350b42 0x494027807f8332 0x224430482e5014e 0x137c00d84b30402)) (q (w 0x1fc053404f8a46 0x224426f860905ca 0x148c100801b0966 0x3841a3866080ff) (w 0x1fc2f184eb043a 0x13a41048579055e 0x5400c83350576 0x12cc1008891001e)))) (q (q (q (w 0x38203fc5230036 0x178c27582191036 0x14ac15440918a46 0x2440b6850704f2) (w 0x1fc0dc81bf009e 0x804007801909d2 0x148c00d88910966 0x104425d851c8037)) (q (w 0x1c640058716809f 0x24626f876680ff 0x28e00584e90eb5 0x1742053c4e90945) (w 0x2fc04c40c381e6 0x3861cd83ac8133 0x4fc4814125817e 0x52e0068814826b))) (q (q (w 0x1b6a0afc4e90db5 0x57c362814b0016 0xc141b2844c8297 0x5ae2d0864482bf) (w 0x19020b6c28f0485 0x6cc0a5416b82d6 0x5c00688b50fe2 0x4bc0ef414b8026)) (q (w 0x131c36d412f8872 0x342e880f30d92 0x360a58013002e 0x3436d84eb0d71) (w 0x4e1e98242801b 0x238200bc477042d 0x23d4234414b850e 0xfdc1db418788d6)))))) (q (q (q (q (q (w 0x66614780b68323 0x17420dfc3eb0891 0xee40798815051e 0x8062d582f683cf) (w 0x11e423982030981 0x61e2da81868413 0x175c07987af0ba1 0x13dc32085a104c2)) (q (w 0x79e08487f103ce 0x9842eb824f0185 0x30e08487f103ce 0x30c2e584e9085d) (w 0x3419883250656 0x79e21287be8187 0x8a607280ef0b9d 0x1f343d281c30755))) (q (q (w 0x86e10d827a8387 0x9862398371078d 0x20ba01bc0370d7d 0x1340ca42798fb6) (w 0x3640c8404d835a 0x72c0e4823a8323 0x9f607986f6832b 0x23ca0c3c1870af9)) (q (w 0x186439f429d8aca 0x57c1e342a58b42 0x1c1a0afc42503ce 0x79e17182fb0136) (w 0x193a156c4830a01 0xa9628c8653054a 0xba157c3810991 0x86c2ac402f8372)))) (q (q (q (w 0x6c053421b8a12 0x13c25e82268573 0xb2c3f242bb88b6 0x79c08342bd8e1e) (w 0x133c1b987e7109e 0x17fc0a981c90dba 0x89c22d82bf057a 0x70425e84bb0c96)) (q (w 0x14742ef87090df2 0xa3c28d850309a2 0x18dc3d2870f014e 0x18f442c86351012) (w 0x11543ef870d09ea 0x11fc1018478820f 0x54e0f084c105f6 0x18d43d9810704f9))) (q (q (w 0x139c38280a709ea 0x1c0c20a87df0e1a 0x3b405341078572 0x2192053c1070d32) (w 0xd6c18541078582 0x72620883750a2e 0xc2c188804105ed 0x10441ba843883c3)) (q (w 0x80e0e7846083cf 0x1ca213ec3750825 0xae61d784db09ae 0x1ba215ec3d50e89) (w 0x13f2165c6e70016 0x12b2171c2c7129a 0xfd41ac42f189be 0x8a6079822885ef))))) (q (q (q (q (w 0xef2028c1bb00a1 0xc0413041bb849a 0x70e16381c284c3 0x51215ac2b50c8d) (w 0x16cc0e04145849a 0x3e00780c28383 0xc0620a828f063d 0x1a4a18ac00b0eb9)) (q (w 0x232c0ce431f86f6 0xcae06d86be864b 0x96612c82570485 0x1d7a19ac47f0fa9) (w 0x1bd219dc00b09d2 0x108c0df43479216 0xe5c3e184b0837f 0x14cc1cd852c86b3))) (q (q (w 0xd9604a85810aae 0x9ac289860f03ad 0xd9425581590106 0x165411082550cde) (w 0x60c0c0802d0416 0xf1c202888902ea 0x24fc18280b90d22 0xa3c00e815f01fa)) (q (w 0x1c9c08484b5044a 0x3cc07886b3067a 0x1d143ca80ed01ce 0x138c3b387e10db6) (w 0x1144247875709fe 0x13843c484850f1e 0x17a42e2830c805b 0xe5c1ac84b10172)))) (q (q (q (w 0x1e3c016877505d2 0x123c2428757113a 0x222c271876709c2 0x15d4442402d8dea) (w 0x174270889d0c5a 0x25c1c788ad0cde 0x1d5c2718767005a 0x1b5427087888107)) (q (w 0x19cc33783d900ba 0x1d9c041810f0716 0xb4106875709c6 0x20e1b980ed0eea) (w 0x1c3c13382250805 0x1b6c1ca82070502 0x3b43ba802d012e 0x22543488327065a))) (q (q (w 0x11241ec81bf0ece 0x1f7a041c0830846 0x18440fd80e90456 0x22b418987890f1e) (w 0xe442808489055a 0x1c9a041c02d0106 0x1c3a041c08301d6 0x101407687751256)) (q (w 0x1a441f9876707b2 0x108c214810f07f6 0x1ee4041844f089a 0xdb40d2408389e6) (w 0x11342278295078a 0xab4244839100f2 0xc0c0a1855480f3 0xa0c0b281c7012a)))))))) (q (q (q (q (q (q (q (w 0x3cc0ba81390496 0x1c3c34887270666 0x7448b82d7053e 0x184407e85cb0172) (w 0x25c36d87450f2a 0x12243c480830d66 0x19bc156878f096a 0x1e60168079115a)) (q (w 0x44004829f06a9 0x20c359809700f2 0xab43c784890f12 0xa7c3c74011805a) (w 0x1e4118872680f3 0xab43c4801100e6 0x1acc01680970912 0x22741e140118106))) (q (q (w 0xe5c27084c30f12 0x1d9c01680970eea 0x46008875709c6 0x1acc393828f0cc5) (w 0x25645681a280f3 0x8c42bb806d0986 0x4e43cf80790bda 0x20c01680970eea)) (q (w 0x1e602984e30ece 0x90c2ce85730129 0x1c9c036828f044a 0x3cc3f084c30b96) (w 0x14c023807901ce 0x20c359802d012e 0x3f405c87c6808f 0x3cc393828f044a)))) (q (q (q (w 0xb404b87e10986 0xb602380830d66 0xb43f086290021 0x4621887bb008e) (w 0xf5a016c37f0fed 0x1aca023c10b07de 0x4424c4079851e 0x36c06785ca8107)) (q (w 0x25e2708498812b 0x1ccc0cd847d0d39 0x1d5c44e83810fee 0x10341cb87450f2a) (w 0x33e3c480830efe 0x189c22081b50999 0x1e9c12041098bee 0x14bc2af81090f52))) (q (q (w 0x124c03280c7017e 0xf8c1128397081a 0x1a7425d83db0e76 0x2584496858c8213) (w 0x103411281090217 0x124c399810a8213 0x24b2085c225072e 0xe1c0a0410f881a)) (q (w 0x175421e80c7017e 0x17642fb8961107a 0x42c084810f0b1a 0x1e240ab80cf0612) (w 0x1943a28795012e 0x20c3bf840d0926 0x78c11286f5072e 0x103412440658e1e))))) (q (q (q (q (w 0x1dfc11281e302fa 0x19437a83970106 0x126427987b90e1e 0x25e03984a480cb) (w 0x7f406a89130cdd 0x1e9c1da85f70d22 0x3941aa879f0d66 0x194393839701d6)) (q (w 0x994041877f081a 0x1943ca80b280cb 0xcf407e40658932 0x20bc05d82d48107) (w 0x18c2e540b3849e 0x39c2e5406380da 0x39c04140cf81e2 0x13c43b380650eea))) (q (q (w 0xe641cd81668107 0x20c06d80ce8213 0x13c43b380650eea 0xecc08483ac8107) (w 0x194078877481b7 0x1e22084c4f10ece 0x13bc0b3853506be 0x136426d822d02f6)) (q (w 0x107c20c8243048e 0x1acc00e8757051e 0x39c07680cf012e 0x1dd43a2879501fa) (w 0x1684084809500ca 0x18dc3d287cd0c82 0x20c37a825109ee 0x1eaa00ec4f10ece)))) (q (q (q (w 0x3b43598097851e 0x18d42d087b3003a 0x1943ba84f70c82 0x1bd412884f10ece) (w 0x3cc393401d8106 0x1d9c0328775003a 0x138444e401d89e2 0x443bf8415104e)) (q (w 0x14c09e87570f32 0x215c07e866f12a6 0x33c3598095122e 0x443bf80ed01e2) (w 0x1943ba801d0f32 0x4da00ec4f10ece 0xb1c1d982730682 0xe6438882428107))) (q (q (w 0x29c387409589b6 0x8c01482a0814f 0x17fc38882768047 0x13340e68016819f) (w 0xd5c38840178992 0x23c3d0851704d6 0x190431a853f0f66 0x134c1cc84f90672)) (q (w 0x31441e824f0766 0xf8c3eb84390ffa 0x42e275801c8213 0x5dc2d085770649) (w 0x224417e88e6821f 0x4e61e48948826f 0x5061f683f911cd 0xc520a1c3e30ecd)))))) (q (q (q (q (q (w 0x79c06d415f89d2 0x1e84472871082cf 0x60e168887882ef 0x66e07480e30185) (w 0x68e3ba80650ecd 0x7e2023c423008d 0x7c425f818103d6 0x22ec0fc41a5851a)) (q (w 0x7c425f8181036b 0x7bc05e4181851a 0x6fe122824304b2 0x39c17d83450185) (w 0x9140f783ce838f 0x736112824f0c86 0x103a0ebc3f303e9 0x39406141eb87c6))) (q (q (w 0x1a14001868283df 0x7e6001875e83eb 0x1da20fdc33b0ed9 0x57c3b540a38146) (w 0x81e008877e82bf 0x34e06f80d30185 0x19206fc4df0e4d 0x13a439340658016)) (q (w 0x1a0c00586848417 0x4626f8010841b 0x37a115c06d0185 0x13a404840df81e6) (w 0x39411540918016 0xb2072c0fd0bf6 0x68a016c48d09ae 0x227c04880df09c6)))) (q (q (q (w 0x137c0d1409181be 0x137c3bf40df89c6 0x55c01640118022 0x101c1ce402d858e) (w 0x8b617583c08457 0xdbc0ff8471005d 0x138427285c30412 0x81c06f848504c2)) (q (w 0x76c0e0402f89be 0x43c45e847483ff 0x8fc00285a10a7e 0x22b2087c157044a) (w 0x39c07b80fd00c6 0xb444e80b9103a 0x55c3ab84e30ece 0x7405384e10f12))) (q (q (w 0x138c3b3406389be 0x29c0f1806281ef 0x137c17c86f5003a 0x440178091047e) (w 0x12417f401181be 0x1b9416386e6805f 0x6400a800e8093 0x561f88401001f)) (q (w 0x1e2200cc38d001d 0x762031c7c90a42 0xa3c43f8175006e 0x23b43598727009a) (w 0x7403e80ed01e6 0x44031878f0346 0x1f2429084e1091e 0x1bd200ec7c90f76))))) (q (q (q (q (w 0x12d418040378596 0x243c00186f2809b 0x24627580a680c7 0x37e255840b08b9) (w 0x10e20ecc3a71215 0x116c2628347074a 0x1bac053823503b2 0x1bd431782e509d6)) (q (w 0x1414309851b04ba 0x18dc3d286410a7e 0x18fc3eb86350f66 0x243c379804b09ee) (w 0xf6c11387110dbe 0x12f425d84c50872 0x1bbc370851b0a2e 0x18fc3eb86350f66))) (q (q (w 0x12ac254804b09ee 0xaea0ecc90f0de6 0xaac28285030a22 0x14fc370823308b2) (w 0x18d43d987a50c82 0x9fc26a863d10b2 0x764269883d0cee 0x13dc37a86370f9a)) (q (w 0x78e48786f30096 0x6dc25e88c50999 0x18d43d986ef03c6 0x1414255863d10b2) (w 0x1f340ec84d3107a 0x1bcc02584f70c6e 0xa4448841e3921e 0xde426282270a3a)))) (q (q (q (w 0x764281850503c6 0x13dc31a87b30dc2 0xb2c48786f30096 0x1baa0ecc6f50742) (w 0xe8416581d90036 0x76637a890b0dea 0x29a0f1c003068d 0x1bc26640d781ae)) (q (w 0x13a43b04209897a 0x13ac06042318f2a 0x8c10981768183 0x14bc02d86e3058a) (w 0x8ac3ec835b041e 0xaf4118851f0782 0xdf411682510006 0x1ecc20685df0f4e))) (q (q (w 0x216431f88450182 0x8e27a86350c7a 0x464106893f0335 0x29c12785db0776) (w 0x10341dc863f0fae 0x1a8c01181e30182 0x18d43d387b31132 0x30600184e909ea)) (q (w 0x2264060832b102d 0xc274802303c6 0x13d431a87b30f4e 0x30612780908047) (w 0x29a0e9c1d30c71 0x8bc0b941e3847a 0x5be117816e82e7 0x29a115c8d9014d))))))) (q (q (q (q (q (q (w 0x8bc1594035806a 0x29e08580a6845b 0xa82085c2251289 0x314048422f842a) (w 0x1ecc3d083ad047b 0x13d431b86350f9a 0xff40fa83d90eb2 0xa3c1c4844d080a)) (q (w 0x1fc0a089070d4a 0x1ba2120c52305ca 0x136c3648161117a 0x9160b686a482c3) (w 0x36c1d684db02c2 0x5041a882410e96 0x16843b7807f07b2 0x13e431b87cd0c82))) (q (q (w 0x8f406082e50eb2 0x7d4172807f0eb2 0x11ec25c414187fa 0x18dc3d287cd0382) (w 0x12ec28d84d10f42 0x18d43d9851d097a 0x89409b824482c3 0x19042d081410ce6)) (q (w 0xb9403f80c109f2 0x7d209bc0910a46 0x9cc05c80c5069e 0x57c163845b09ae) (w 0x13e431b87a50f9a 0xb943ac807f0182 0x129c09b80910e96 0x139c0a085230a1a)))) (q (q (q (w 0x9fc08581f48173 0x14fc04880b904ce 0x1d6406084f90c82 0x2460d182e500fe) (w 0x2e606381550fd5 0x18dc06384dd0475 0x118a09bc6410a7e 0x13341878175092a)) (q (w 0x68415f814f094e 0x2214117862b070a 0xc24279821500ba 0x18fc42286410aee) (w 0x65c27e863d10b2 0x13a400586a280bb 0x1a8c00586a48283 0x661c480188343))) (q (q (w 0x71e17d82b1038d 0x1e9c2a280b10781 0x148c0d140b18f66 0x6600c844f0c1a) (w 0x7d63b38523120d 0xbdc00c84230261 0x1c5a00cc76703ea 0x4ec401413189d2)) (q (w 0x1c94032881883eb 0x1fbc3e684a0842b 0xecc19f8094845f 0xbc43ba423d875a) (w 0xa9430d877a8483 0x5f60be81a70b3a 0x93c0f981f70271 0x7ce20a80968273))))) (q (q (q (q (w 0x105a0fbc3dd07cd 0x10429a4245881a 0x92620a8288848f 0x1bd2128c04312ad) (w 0x237c3bd425589ce 0x1ecc40484b50412 0x96631e88590c6a 0x976160837b0615)) (q (w 0x1dea130c8af0999 0xc1a037c06f03d2 0x7841cd8041018e 0x41c12e83b30dc6) (w 0x2442083c3810582 0x18c37341e983ea 0xb5c2c240639232 0xd212ec0f101ce))) (q (q (w 0x91c185426584aa 0x1bac1c086e30d3a 0x99405f86f50036 0xf640f28273004a) (w 0xb8c23084d109ae 0x12437086ef08b6 0x211431b87a50f9a 0x246437384fd0c7e)) (q (w 0x95437686e50096 0x264041402584ba 0x840ec841111e6 0x1f3437086ef08ae) (w 0x246437384fd0c6e 0x95437684a90096 0x13440e485cc83b3 0x76415c845f0132)))) (q (q (q (w 0x1ecc3d286e10dde 0x1f3440684a90c6a 0xc2c37180410c6e 0x18fc42280490702) (w 0x954376804b09fa 0x12648c86e70dca 0x1bb40e183d90069 0x1b9427e863704aa)) (q (w 0x12c48c86e704ba 0x53c06b81e2806b 0x19843758049006a 0x9425386f504fe) (w 0x80a012c87504ba 0x9401b403583aa 0xf8c0f440259232 0x18c374801b0dd6))) (q (q (w 0x13dc37a863f0fae 0x19dc48786f30096 0x9648c86e7004a 0x9041d0800b0121) (w 0x5ac0d040378016 0x1f8c060801909ee 0x6c01b84e90456 0x12602180548033)) (q (w 0x1d22025c01b05e1 0x12c27487590046 0x6600d80370032 0xc44185801f048d) (w 0x12e0a18690806f 0x1c6202ac86f0e2d 0x19a2031c7170006 0x1c62005c6670016)))))) (q (q (q (q (q (w 0x18da04cc01905ca 0x6c401240c1845e 0x50e07380c281af 0x5ae07983810e29) (w 0x1a020b3c3e302cd 0x1a020d8c6a103ea 0x25620eac74907c6 0x39c3f841d98c9a)) (q (w 0x3cc39241e381e2 0x7a607781ee83cb 0x1a82033c0670049 0x3cc38a420381da) (w 0x2b41b580a08457 0x1b40dc821f00a2 0x1b649f80c280a3 0x19412084df10f9))) (q (q (w 0x3c403640a189e6 0x2dc09d80250d22 0x3cc393828f009a 0x1e3c053838101ce) (w 0x81c05084150022 0x13cc032824109be 0x9414788ea809b 0x3cc00e87890e4e)) (q (w 0x1054026875709c2 0x12d410383a10142 0x19412084df0f1e 0x1a42008c01109e6) (w 0x4407b401d818a 0x3cc34d401189be 0x1b607780c2809b 0xb52050c1ad0049)))) (q (q (q (w 0x95c47040b78a7e 0x8dc26c81bc81df 0x33207bc0bd036e 0x13a403f40cd81e2) (w 0x20e041851280ff 0x3ea0d6c0650461 0x2402840fb849a 0x1460f6806e8013)) (q (w 0x5f2037c13b03d5 0x5540a2417d849a 0x5de15b8176828b 0x920dcc21d0049) (w 0x864012416382c6 0x7ae1108024837b 0x920f6c4810049 0x1dc0124207890e))) (q (q (w 0x1ee03d802480ef 0x9203ec07d0049 0x634012407180e2 0x62e0c58024831b) (w 0x9203ac0750049 0x6bc01241a98352 0x5be0cb816e804b 0x12ba0cbc07d0631)) (q (w 0xd6c26683530426 0x92c0b18164835f 0xb9c04141638142 0x59610485fe8107) (w 0x84e328861d0305 0x2a210cc1eb0159 0x1852022c0ad008a 0x184403640a980e2))))) (q (q (q (q (w 0x8760c583be80db 0x87403fc07f0e4d 0x93c1dc84f50c6a 0x5c210fc41d04a6) (w 0x2a40f44171843a 0xc10ec6a303d3 0x93c129821f0d36 0x5c420e821c843f)) (q (w 0x402d8188843b 0x83a000c569056a 0xa2446a800107be 0x1aca000c23f083a) (w 0x874000805b8282 0x1e9c3208577021a 0x216431a835d0f66 0x1fa000c4f50c7a))) (q (q (w 0x1684000805b0c8a 0xc1dc84f50c82 0x13a43ab4001843e 0xc0a0c74900b7) (w 0x7ec3c740018002 0x61dc80010313 0x40600181010281 0x1a84174846f09e9)) (q (w 0x425a8101083a 0xbc01880c28003 0x10b423f815306d2 0x191438d402f85f6) (w 0x5ca018c6a701e6 0x9405081b902c6 0x5ca080c2070316 0x9601280a10372)))) (q (q (q (w 0x1b2017c0e7005d 0x28c3bf406d8c2a 0x50614386428143 0xb52004c0870011) (w 0x13ea013c029004e 0x25b2014c2530182 0x55c12980c507c6 0x11b418e82f2810f)) (q (w 0x135c0bc81dd0b6e 0x20f41d980e1000e 0x21343e6880902aa 0x9ac13486370c6a) (w 0x314129802909f6 0xa62768788800f 0x1c5a060c24f04f1 0x69a00cc01905ca))) (q (q (w 0x1c9c35980e1851e 0x5d443841538f1e 0x19c03880c282ab 0x58e245875080cf) (w 0xde05f83a9006d 0xdc2c181bf0fd5 0x77c13e83e30d3a 0x894127823f000a)) (q (w 0x1f5c42286410b42 0x5ce1c089490c7e 0xdc0c984b70641 0x4bc0e683db07c2) (w 0x168411f8005050a 0x216431f87d7108a 0x93c09b83810c7a 0x190429f808f017e))))))))) (q (q (q (q (q (q (q (q (w 0x19042d086431292 0x72c111408f9292 0xa1414581b6825f 0x4ec047812f0c86) (w 0x216432085a102e6 0x23e1c089490c7a 0x2ac045809d001d 0x1644424045808a)) (q (w 0x8400f87ea80b3 0xa9a00fc0270dc6 0x1ec06b402183d6 0x354114407b83d6) (w 0x65c16d8142813b 0xcd40c682fb040e 0x3f40718066826f 0x45e176811681c7))) (q (q (w 0x94c27e86c70c81 0x15e02b819e82e7 0x1d9a0cfc2bf038d 0x37406140198032) (w 0x69e47883ba81bb 0x9640a581930bfd 0x1a8c3558147096a 0x18d43d984150822)) (q (w 0x18f442c863f0fae 0x93c1dd838109ea 0x3cc05a869a828f 0xb1c49781490a1e) (w 0x23cc2da81e10746 0x11941dc86a307c2 0x2d620a84110702 0x24c099414981da)))) (q (q (q (w 0xbb404140938506 0x85c163809b00b2 0x9644ac8193125e 0x1a242c58037096a) (w 0x1f3418f83e30d3a 0x18d440486370f4a 0x216431f87d7108a 0x23e202cc3810c7a)) (q (w 0x15b404d88ab0296 0xf941a585870bfe 0x1a0c02882af0326 0x1640ec875f0c9a) (w 0xe0448d81df0822 0x122c31a87b31012 0x14627a863d10b2 0x10541e581470099))) (q (q (w 0x1361c081df1236 0x18f442c848b01da 0x18da02cc10d09ea 0x18fc42283cb0292) (w 0x2164245863d10b2 0x13d448d81df0c7a 0x1661c0810d00b2 0x160c13982c90355)) (q (w 0x77c01b81e10fd6 0x11408181428107 0x1a82022c1eb04fe 0x110420a87570856) (w 0x26e27a863f0fae 0x1a84215852704e1 0x3421884f3082a 0x8404980aa8267))))) (q (q (q (q (w 0x10ac350827f03d6 0x217c03b81330eae 0x10c400783930136 0x24e27a86410ab6) (w 0x110404dc4150405 0x2ae27a863f0fae 0x10f41ec80450ead 0xdcc42f80770136)) (q (w 0x1f5c049832d0156 0x412022c4f50c7e 0x204090812304b6 0x1dc2a781eb015a) (w 0x7d433283730e76 0x8b432c81df024a 0x20a4022868103aa 0x18fc2a887cd0fae))) (q (q (w 0x1d4427a86410c6e 0x11608680590e92 0x102431b80b50099 0x216431f88451236) (w 0xe040ef84f50c7a 0x21640b1810d01da 0x862026c4f50c7a 0xdcc42f80770116)) (q (w 0x18fc3eb809b0882 0x136022804d09ea 0x19c404180f90cf5 0x1f3408683e30746) (w 0x78420a81df0c6e 0x13d431f884508ca 0x246c20883b90702 0xd0c22c82cc80b3)))) (q (q (q (w 0x19042d085830fd6 0x18f442c86350f66 0x1c42040c24f09ea 0x47c121823302b2) (w 0x89400f82d30102 0x1a0c07c8055049e 0x11940f080590d46 0x15942d785b500a2)) (q (w 0x23c420484150642 0x246c0ef841111e6 0x168408683b90702 0x18fc42286410a7e) (w 0x15e407f405189ea 0x14202cc08d013e 0x13d431e885902c6 0x1460268045066e))) (q (q (w 0x7ac1a480590159 0xdcc42f86a100ee 0x248c0ef8757082a 0x1443a4868103aa) (w 0x10c40228323009a 0x2f42c14045801a 0x584167404d8fd6 0x92432f80210506)) (q (w 0x1a6c393856103fa 0x1f5c31a87b3022a 0x3cc1ed84f50c7e 0x1ecc022843311aa) (w 0x43407684f50c6a 0x1fac0e7826c80a3 0x1662d280370b06 0x13405283a90dc5)))))) (q (q (q (q (q (w 0x12ec14684cd002e 0x216431f8845009e 0x1ecc2ef84370c7a 0x13e21984f50c6a) (w 0x20614681390a39 0x177c02c804f0d39 0x2114086811500a2 0x10cc46a84370c7e)) (q (w 0x11427a86350f66 0x19042d08096809f 0x14631a87b3049e 0x105407980ed0d35) (w 0x20c0b584388107 0x20e27a863f0fae 0x1c4405282c10dc5 0xa340c984cd002e))) (q (q (w 0x190c28a808b850e 0x168408684350812 0x18f442c88450c82 0x13d431f87d703ce) (w 0x3c40428142811b 0x217c03b81eb015a 0x20c046843906e6 0x122c27a863f0fae)) (q (w 0x13d431e8859009e 0x1914350404f808a 0x20e32085a101da 0x1454130408d89ea) (w 0x23438a40938506 0x13d2027c04f01e6 0x23621985c700a2 0x1d9c13f80930c85)))) (q (q (q (w 0x18f442c86410b42 0x23447f843509ea 0x1d2402280f30e2e 0x13c27a863f0fae) (w 0x1c9c2738850809f 0x18dc3e682a30766 0x11421980f309ea 0x15447f408d809e)) (q (w 0x18fc3eb80f30e2a 0x236027808d09ea 0x10cc02880ed0ce1 0x13c04689490232) (w 0x140454051808a 0x216431f8845047e 0x104421a89490c7a 0x216424585150812))) (q (q (w 0x5a045c9490c7a 0x22c3a88681027e 0x190c14682870a2a 0x216432085a1086a) (w 0x13c04689490c7a 0xe04340408b808a 0x22c46a81090872 0x18d43d9823f000a)) (q (w 0x1444a4863f0fae 0x171a028c04f011a 0x13c02886830276 0x86c3374045808a) (w 0x1c9c293875700ba 0x114129843109ce 0x442027c00d09e6 0x14638f871d10a2))))) (q (q (q (q (w 0x14202ec0ef036d 0x146022804f01e6 0x12c0f3801d01b5 0x18dc3e6811709ce) (w 0x13f431f87d7108a 0xb040b2401d84a6 0x79c269839904d2 0xa4c41e822f0766)) (q (w 0x7434482e107c6 0x190429f810d0702 0x18d43d986370f9a 0x18f442c863f0fae) (w 0x11aa00ec25309fa 0x1c25a84d702fe 0x1a040ea874f107a 0x1f340868455003a))) (q (q (w 0x13f431a88090c6e 0xee424b805104a6 0xbbc0b34007808a 0x1f3408b83290d0e) (w 0x1f5c42286370f4a 0x21c3c0401d8c7e 0x21c3a6404b8d12 0x1c025801d0d02)) (q (w 0x11412984fd00a2 0x1a72003c3b9092e 0x70c01b84d10392 0x21440ab802d1072) (w 0xe0407987a50e3a 0x18d43d983b9092e 0x2114027810d0c6e 0x11412984fd0c7e)))) (q (q (q (w 0x9a40b2401d8456 0x8bc2698399020e 0x314149883d03ce 0xb61c087cd07c6) (w 0x119401680f30cf5 0x21143eb863d10b2 0x14fc31a87b30c7e 0x1c00e86370c82)) (q (w 0x4341dc849709fa 0x6c2003c04504a6 0x1c0ea871501d6 0x13f431f87d7003a) (w 0x70a003c04504a6 0x504026401d82ae 0x13f432085a10376 0x6bc34e402d84a6))) (q (q (w 0xe0442a80590c46 0x18f442c863f108a 0xde1f0825309fa 0xb43d783a9050e) (w 0x13f432085a1022a 0x724388404b84a6 0x18143d784d10956 0x58c02582c71072)) (q (w 0x1e9432085a1021a 0x211431a87b30c6e 0x13f431e88590c7e 0xf6c003804504a6) (w 0x5ec02b404b87c2 0x1c4434e81510a6a 0x41a027c3e107b6 0x1ebc28a892f02e6))))))) (q (q (q (q (q (q (w 0x216442286410b42 0x18dc00e87cd0c7a 0xe0421c840903ce 0x94c27e863f0fae) (w 0x12c08683b9003b 0x13f2025c007008a 0x1c02582530106 0x134441c404b808a)) (q (w 0xa1c02780370392 0xb405f83a90f5e 0x168408683e30d16 0x18dc3d286410aee) (w 0x18fc42286350f66 0x1c05c825309fa 0xee400e804b008a 0x760228007021a))) (q (q (w 0x23c411e83390991 0xecc32184110a2a 0xa4c08581090686 0x1a040ea822d0376) (w 0x1c025801d0ea2 0x190429f85a1021a 0x216431f86370f9a 0x11412984fd0c7a)) (q (w 0x37c46f8250800f 0x11440b482130492 0x763d98415096a 0x40407a807500d5) (w 0x1c40f1402d801a 0x66201bc0cd01fa 0x1e62025c6b1082a 0x334347404f8fc6)))) (q (q (q (w 0xac0f1405187c6 0xf64028812b01fa 0xf8c347879904fe 0x1ac2015c77d009e) (w 0x5f4147805181da 0x15e0798725096a 0xac02cc01b0f31 0x237c0da402b8022)) (q (w 0x61a035c28d03e2 0x340e2407588ce 0x22e00682968107 0x9ea046c00d08a5) (w 0x342bc4093801a 0x26e0068330812f 0x572006c00d0201 0x48c0e88177053a))) (q (q (w 0x33a04fc2250472 0x9ac13481770822 0xeb42698399013e 0x14fc2a887cd0f66) (w 0xb0430185f90bee 0xe043fd84430592 0x4ec028409f818a 0x1e440158725013e)) (q (w 0x1d543be868f0e82 0x27e3f180f308aa 0x12442a184650401 0x53c0ad80d700be) (w 0x89a020c04100a6 0x118426882690412 0x7ac02088050472 0x19640f384090cda))))) (q (q (q (q (w 0x8943a083b90872 0x17643d985e10a7e 0x1f342fc885903b6 0x1714371838110b6) (w 0x31401589350bba 0x27c3aa8787058e 0x1a3c3f180f30e4a 0x230421f40418efa)) (q (w 0x1ac420a828f0276 0xe04015824d01da 0x14e0f2877d0eaa 0xb041d985c103c1) (w 0x3141a185ff0b72 0x1024208826904d6 0x1a3c029804080bf 0x22e40f240418f32))) (q (q (w 0x1ac409b878d096a 0x14e2fb87b301da 0x1ecc25a88b90039 0xafc14783b0803b) (w 0x81c01681970e4a 0x1e1c00e878d05f6 0x1e943d9885900a6 0x17dc2fe87d70f9a)) (q (w 0x1e44015843f0bf2 0x3b435884150fc6 0x3f401981e2803b 0xe1c33681eb015a) (w 0x31400e807d06e6 0x3b4358813b0fc6 0x76020877d0d1e 0x3cc076804b0e49)))) (q (q (q (w 0xb63be801d0f1a 0x2582019c41500a1 0x7fa025c225049a 0x12c2c685910f66) (w 0x1ac40798725051e 0x1e1c0ab803301da 0x1f8c0628741005e 0xb4347877d003a)) (q (w 0x67a00ec7990082 0x16400e402d86e6 0x24c04582a8803b 0x149c04681bd0372) (w 0x7601b801c8083 0x10e201bc78d00ae 0xa3c20a824d1182 0x1e62028c381042a))) (q (q (w 0x144358405389d2 0xac029876501da 0x16400e877d0eaa 0x1e9432981c08057) (w 0x55c12185990b42 0xbc019828f0f0e 0x22cc3be80370e82 0x3cc3928225003a)) (q (w 0x16407686b10056 0xa6412f401d8022 0xae0c58207007e 0x743b98065009d) (w 0x1cc03481ee803b 0x4bc0db403380da 0x23f4102814c806f 0x8404482630106)))))) (q (q (q (q (q (w 0x37201fc07703d6 0x14607e804f81a2 0x8da029c0711041 0x7202bc2330176) (w 0x32c41740118022 0x1c9a00ec225046a 0x69a02cc6b3073e 0xb0c478406986ee)) (q (w 0x1a408e811b11fe 0x4e403540698fae 0x19042d0824f044a 0x18f442c86350f66) (w 0xd0a035c0111292 0x8fc002824f00d2 0x1600889490c7e 0x3da034c1cb04e9))) (q (q (w 0x89411b815d000a 0x7c31b87a5049e 0x190429f863f108a 0x15f42b280111292) (w 0x1b62748690803f 0x1c60ca81d30475 0x1c2041c0990ee9 0x174303406980d2)) (q (w 0x18d43d986410a7e 0x1a625a806880bb 0x443ad80450eb1 0x126c24f836080e3) (w 0x22e00387168113 0x160c32081cf016d 0x111a046c01109ee 0x20c3b44093882a)))) (q (q (q (w 0x26600c875a8107 0x27e3a580650e91 0x62052c1ad0edd 0x28c041800309d2) (w 0x14fc034805c8147 0x12d431e88590c82 0x44c023800e80bb 0x182007c3f703ae)) (q (w 0x30a023c2a102f6 0x39c07880671042 0x19e00d872680c3 0xc600880ed0061) (w 0x1aca029c0530451 0x19c00d80ed0c8a 0x4427b86410b42 0x19a034c08301e6))) (q (q (w 0x20c0798069049e 0x168401840698022 0x20c03484f50c82 0x2a409340698022) (w 0x92055c1e90d36 0x2a407e804f031a 0x4b4000807d040e 0x66a012c0110156)) (q (w 0x84427486b30152 0x440348025049e 0x4403480030132 0x1a4001809909da) (w 0x1a41dc81890022 0x65c16c8142804b 0x13e10382fb01e2 0x35a034c4e90ee9))))) (q (q (q (q (w 0x6a2055c07703d6 0x4403b81eb02aa 0x13cc020806c80ef 0x8fc01280590862) (w 0x1194008824f09d2 0x53c14680b28083 0x14fc08680ab05ea 0x89432085a1079a)) (q (w 0x1ecc46a824f0f4e 0x9420689490c6a 0x7da055c01108ca 0x2cc1ae85db02b2) (w 0x2ac0f680810f12 0x14fc08681350cde 0x16841e6863f0fae 0x93c3d382250c82))) (q (q (w 0x18d43d985df11aa 0x1194012840d1292 0x3a402840818022 0x2043ab807d00a3) (w 0x8fc12780590082 0x1c9a020c01109d2 0x13a4206804102e2 0x1060088465004a)) (q (w 0x206036806100d2 0x1dc3d880490cd1 0x14417814f02b2 0x190c27682870ed6) (w 0x1ac3b7824f10e2 0x190429f85a10702 0x2044a4863f108a 0x1040088465004a)))) (q (q (q (w 0x1aca002c0410e96 0x16c2748011124e 0x1194012800501da 0x191435240058102) (w 0x13dc32085a100a2 0x93c002804f00fa 0x4a2002c0410022 0x9fc334812b007e)) (q (w 0x1b409e80d907fe 0x1a9444089271236 0x1c643a5877501d6 0x4423280250862) (w 0x82a01fc041000a 0xfe002803f01e6 0x13c03e800d0e31 0x104002803f09da))) (q (q (w 0x38c06a8814800b 0x42c1f1805e801b 0x44127810d0212 0xfe320853f0c7e) (w 0x190c147800d0341 0xe04035803f041a 0x27c052802300e2 0x252432085a10346)) (q (w 0x1423280250862 0x103405840238022 0x81c4a48635049e 0x440118465004a) (w 0x68c0d0800d007f 0x1ec0054041800a 0xf8c11b8659029e 0x14fc112824f018a)))))))) (q (q (q (q (q (q (w 0x252431f87d70c82 0x11940128011040e 0xfc3ac81a30046 0x7cc0204023800a) (w 0x1ecc0d18023041a 0x252432086350b42 0x93c0028465004a 0xe407e40238022)) (q (w 0x4dc03e820705f6 0x11940128023008a 0x2011c011000a 0x4438b800181d6) (w 0x440018023000a 0xac03180108073 0xe601180050072 0x1d2c02989270d09))) (q (q (w 0x1c64075802b0d4a 0x4423280250072 0xa8c21d402b8046 0x1ec410865500aa) (w 0xdcc076869b082a 0x65c18d82bf0076 0x3cc17d826f0e2e 0x11409b807d040e)) (q (w 0x9400280230056 0x322002c01108ca 0x1fc12780590152 0x8e0f4801109d2) (w 0x19042d080a90025 0x44127802309ee 0x7a438c4013844a 0x18d2009c0230026)))) (q (q (q (w 0x1fc04c8949048a 0x14008818900ca 0x140fc40238026 0x1a8a012c0130022) (w 0x4c20d841d01d6 0x4400180250046 0x52c0c9801e8047 0x12d41c080c50216)) (q (w 0x1d640d0800d0d0a 0x14fc0d180830ede 0x19042d0818110b2 0x1db411286350f66) (w 0x252431e824f000a 0x4c00880230e96 0x1dbc3ac874b011e 0x8c04180050eda))) (q (q (w 0x64a006c0110026 0x840e6800b070e 0x2fc06387af0506 0x434106804d04fe) (w 0x2164041876f0eb2 0x89432085a10302 0x12d40a5863d049e 0x1ecc002876d0346)) (q (w 0x4c01189490c6a 0x135c03a401f8022 0x424433808d0822 0x12d40a5801f018a) (w 0x1db43b78759021a 0x18fc1278083000a 0x1ecc40486370f9a 0x4c01189490c6a))))) (q (q (q (q (w 0x3600683090022 0x4e00680eb00fd 0x10c0c2856d0e75 0x5a404980170a06) (w 0x12d44a188790306 0x4c35288810492 0x20243d987d710b2 0x13d431a863f0c7a)) (q (w 0x143b6876f021a 0x4400680230106 0x4e0d98010801b 0x3407680610ce1) (w 0x23dc013852e802f 0x9a409283b30afa 0x42c1f180c5011a 0x1ab400b84e90d46))) (q (q (w 0x4340d280130d66 0x14fc2d0863d044a 0x202431b87cd0c82 0x4412784f70c6a) (w 0x1aaa00bc00d01da 0x894076801702da 0x93c27b86410b42 0x160088005001a)) (q (w 0x3200bc4e90d65 0x21f4006401f80c2 0x8400d80308043 0x13dc32085a10026) (w 0x14008800d049e 0x10544918130800b 0x3b433d869b0276 0x440068005003e)))) (q (q (q (w 0x1c6a00fc0050e4e 0x34002801f00ce 0x14079800c800b 0xc5c1b383d0800b) (w 0xbec46482d912ca 0x7e0398142801b 0x1ddc38d80e10d4d 0x5cc0024021800a)) (q (w 0xcbc0bc40238022 0x17406380bf0e66 0x18f442c810d00de 0x12d4049800504a6) (w 0x5a440481830086 0x1ecc20a88790a06 0x54c09880110c6a 0x8c390869b0492))) (q (q (w 0x18d43d986410b42 0x44002825309ee 0x1aac0f9871e8047 0x19042d080210046) (w 0x94c27b86350f66 0x7ca010c011000a 0x8e008800504a6 0x6dc01b802d0069)) (q (w 0x3ec04387af050e 0x14fc01186a90d46 0x18f442c86350f66 0x22432085a10376) (w 0x13dc31b87a5005e 0xc4002801104a6 0x94c27b86410b42 0x39c061800d000a)))))) (q (q (q (w 0x8e00880f1003e 0x23a429b8351044d 0xf6400a8291057e 0x40c0e0816f007a) (w 0x197c0ab8009010a 0x35401789430e3a 0x1bc393867b0ac2 0x1c6c38b84150492)) (q (w 0x1f3408680230d36 0x18d43d986370f4a 0x94c27b863f0fae 0x39c061800d000a) (w 0x4401080f1003e 0x1e432180108013 0x94c27b86410b42 0x2400d8011000a))) (q (q (w 0x3b4079800900ce 0x2404580108013 0x190c1478016801b 0x94c27b86410b42) (w 0x560768011000a 0xc4321801b00f1 0x94c27b86410b42 0x1c00985c68037)) (w 0x6c00a80110012 0x1e0768011000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,900820538908926005),(1,8120885333),(2,434216),(3,14428856373),(5,1139528367697166352),(6,7933054814878177869877),(7,8301994210401518330004),(8,983093),(11,14295482398),(12,15101231188),(14,6247190149987268011744747982045190),(20,16913178724),(25,14295834807),(27,111225086474611019684888604),(35,164708629777647406276567023881575477673988),(37,11363649243207575085076),(43,51177427936562260286586388410324459526),(49,963886880704634934),(51,123709488021558),(52,14363041878),(54,14295466012),(63,14362787894),(72,1013427578130604118),(74,51509734982558371919393497640738414636),(75,16980091054),(76,14227865684),(77,120406322233476),(78,100615851253846),(80,15034138720),(81,139102583201888),(82,1753195),(83,52),(92,4464494902046164852741),(94,3910984495092619059228),(96,544968543952085028),(105,66498779238544156535169158),(114,12282134673),(125,11363649245956488470569),(132,71282305708000763784584952374337380381),(133,93090424327065744735379485),(134,67),(135,1072088114281853640444360335389),(162,6287809437951800097018229366759442),(175,139103523487844),(200,123709353918621),(208,1139528367697281054),(209,16913187028),(219,3910984495092619116572),(221,1396146124611772457),(224,945893788138641909561826770975),(250,1585320401322631197),(253,139103657705574),(254,193520556302353),(262,1139528367697264668),(286,3791548651998069503549892316408871769069682708),(362,11363739315200122454036),(366,1031444175731146949),(422,1013430876330254481),(433,3300654583064238029201205408435177945196281862),(446,188022797295635),(523,227056064118871),(671,3547445),(699,3547433),(720,3547447),(751,210013029621815),(801,1396182409099534389),(802,1396182408629755935),(978,3416421),(979,3383639),(983,1396149973103861813),(985,3383679),(998,3416405),(1003,3514721),(1053,89464237146016167670128678),(1054,12544222866021097578525),(1058,3514697),(1068,3481969),(1099,1477220814515675153),(1111,12752224305),(1118,11437233557518980292615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1c9c38d84e90019 0x1e079800700ce 0x30416a805706c5 0x10342ef837d028a) (w 0x15dc129810d117a 0x18d43d987a70a7e 0x8940088007014a 0x19042d080050376)) (q (w 0x1c1d080690013 0x44002825309ee 0xb72006c00700fe 0x1e2405782df0136) (w 0x34c13380fb003a 0x225c33780e9069a 0x6441fb8757057e 0x14fc03680d9001e))) (q (q (w 0x22f41d0863f108a 0x14112801104a6 0xa2007c6410b42 0x191400b800f021e) (w 0x1c05180a1014a 0x94c27b86410b42 0x1fc0068011000a 0x11c0ce400d800e)) (q (w 0x6dc01b81cb070e 0x21643208577017a 0x1412984f70c7a 0x44003800d00c6) (w 0x1c27381a2801f 0x1c0d1815f001a 0x14542644013801a 0x190c11e80950672)))) (q (q (q (w 0xf8c208826b0766 0x42408580c5107a 0x14fc2d0863f021a 0x216431b87cd0c82) (w 0x1412984f70c7a 0x1d643b780a100c6 0x560038011001a 0xa1c01b8381001d)) (q (w 0x3ec02580bf0f5e 0x216429f80150026 0x2e43b780a10c7a 0x3403181bb0eb2) (w 0x1c27b86410b42 0x3e008800504a6 0x28400780030011 0x18c002825309ee))) (q (q (w 0x260088007001a 0x44003800d0122 0x3c0018018801f 0x26008800d0012) (w 0x1c3ac800700d1 0x3e07581a0801b 0x13dc31f87d703fa 0x44050800504a6)) (q (w 0x1dd400683a10012 0x2740724013800e 0x83400480130016 0x1c3ba800d0742) (w 0xf8c0fa800e8017 0x1dd400480a10016 0xe8427b863f0fae 0x141298007001a))))) (q (q (q (w 0x341d080910022 0x2005c0070022 0x4400580090066 0xc27387668003) (w 0x3600880010016 0x63c41d8097115d 0x19042bb824b02ea 0x264206841703f6)) (q (w 0x1412984f70c6a 0x1d9c006875d0012 0x1c000800b0006 0x70435140078022) (w 0x55c00382830536 0x264206800d0eba 0x18dc3d28009021a 0x94c27b86350f66))) (q (w 0x40058003000a 0xa70022 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h52 h56 h58 h59 h62 h63 h64 h75 h76 h80 h92 h96 h108 h120 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),Z2375,Z3763⟩,⟨Z247,Z1551,Z2677,Z3949⟩,⟨Z619,Z1808,(R (R (R Z3103 u92 92) u108 108) u123 123),Z4040⟩,⟨Z954,(R u56 Z2028 56),Z3524,Z4141⟩⟩,⟨⟨(R u1 Z38 1),(R u96 Z1225 96),Z2409,Z3816⟩,⟨(R Z352 u69 69),(R u96 Z1634 96),(R u37 (R u21 Z2720 21) 37),Z3969⟩,⟨Z693,(R u37 (R Z1888 u5 5) 37),(R u96 Z3303 96),Z4059⟩,⟨(R Z1014 u52 52),Z2117,Z3579,(R Z1014 u52 52)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1363 u59 59),(R (R Z2460 u44 44) u64 64),Z3864⟩,⟨Z476,Z1723,(R (R Z2853 u120 120) u127 127),Z3992⟩,⟨(R (R Z798 u12 12) u32 32),(R u37 Z1913 37),Z3341,Z4097⟩,⟨(R u85 Z1068 85),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3653,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1481 85),(R (R Z2567 u52 52) u58 58),Z3904⟩,⟨Z510,Z1763,(R u122 (R u121 Z2974 121) 122),Z4020⟩,⟨Z920,(R u37 Z1974 37),Z3488,Z4118⟩,⟨(R u85 Z1108 85),Z2340,Z3715,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,(R u63 Z2385 63),Z3774⟩,⟨Z287,(R u63 Z1569 63),Z2687,Z3954⟩,⟨Z647,Z1818,Z3200,Z4044⟩,⟨Z962,Z2042,Z3545,(R Z4146 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1245 57),Z2417,Z3828⟩,⟨(R Z403 u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u56 Z2765 56),Z3973⟩,⟨(R Z720 u80 80),(R u101 Z1892 101),Z3317,Z4079⟩,⟨(R Z1036 u92 92),Z2135,Z3613,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1367 u11 11) u59 59),(R (R Z2484 u80 80) u108 108),Z3880⟩,⟨(R Z480 u12 12),Z1727,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3998⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1935 101),Z3408,Z4103⟩,⟨(R u21 Z1077 21),Z2276,Z3661,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z176 76),Z1506,(R (R Z2615 u52 52) u59 59),Z3908⟩,⟨(R u76 (R u75 Z543 75) 76),Z1773,(R u122 (R u121 Z2978 121) 122),Z4024⟩,⟨Z925,(R u101 Z1987 101),Z3501,Z4124⟩,⟨(R u21 Z1130 21),(R Z2353 u62 62),Z3721,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R u63 Z2390 63),Z3780⟩,⟨(R Z298 u69 69),(R u63 Z1573 63),(R Z2694 u120 120),(R Z3959 u62 62)⟩,⟨(R Z669 u69 69),(R (R Z1844 u44 44) u52 52),(R u63 Z3226 63),Z4051⟩,⟨Z983,Z2055,Z3568,Z4156⟩⟩,⟨⟨(R u65 Z65 65),Z1305,Z2435,Z3835⟩,⟨(R Z429 u11 11),Z1659,(R Z2802 u120 120),Z3978⟩,⟨(R Z747 u11 11),(R u101 Z1898 101),Z3322,Z4084⟩,⟨(R Z1041 u92 92),(R Z2142 u58 58),Z3637,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),Z1403,(R u57 Z2490 57),Z3885⟩,⟨(R u76 Z489 76),Z1735,(R u57 Z2923 57),Z4004⟩,⟨Z894,Z1958,Z3458,Z4108⟩,⟨(R u21 Z1082 21),(R u101 Z2304 101),Z3668,(R u21 Z1082 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u96 Z1529 96),Z2639,Z3940⟩,⟨(R u76 (R u75 Z547 75) 76),Z1785,(R u122 (R u121 Z2982 121) 122),Z4029⟩,⟨Z932,(R u101 Z1998 101),Z3509,Z4128⟩,⟨(R u21 Z1141 21),Z2365,Z3746,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1213 96),(R u63 Z2398 63),Z3787⟩,⟨(R Z323 u5 5),(R u96 Z1584 96),Z2700,Z3964⟩,⟨Z684,(R Z1868 u108 108),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4055⟩,⟨Z992,(R u57 Z2070 57),Z3574,(R Z4165 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1313 u58 58),(R (R Z2456 u44 44) u64 64),Z3860⟩,⟨Z459,(R u37 (R u1 Z1678 1) 37),(R u56 Z2813 56),Z3984⟩,⟨Z779,(R u37 Z1906 37),Z3331,Z4088⟩,⟨(R u85 Z1060 85),Z2170,Z3645,(R u85 Z1060 85)⟩⟩,⟨⟨Z154,(R u21 Z1452 21),Z2560,Z3899⟩,⟨(R u76 Z498 76),Z1753,(R u57 Z2927 57),(R Z4013 u62 62)⟩,⟨Z901,(R u37 Z1969 37),Z3465,Z4114⟩,⟨(R u85 Z1103 85),Z2329,Z3707,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u96 Z1539 96),(R (R Z2644 u113 113) u123 123),Z3944⟩,⟨(R u75 Z557 75),Z1796,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4036⟩,⟨Z943,(R u56 Z2019 56),Z3517,Z4135⟩,⟨Z1154,Z2369,Z3759,Z1154⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),Z2380,Z3764⟩,⟨Z261,Z1553,Z2681,Z3950⟩,⟨Z621,Z1813,(R u63 (R u57 Z3117 57) 63),Z4041⟩,⟨Z956,Z2029,Z3525,Z4142⟩⟩,⟨⟨(R u1 Z39 1),(R Z1231 u120 120),Z2412,Z3817⟩,⟨Z353,(R u96 Z1641 96),(R u101 (R u85 Z2736 85) 101),Z3970⟩,⟨Z697,(R u101 Z1889 101),(R u96 Z3306 96),Z4060⟩,⟨(R Z1015 u52 52),Z2122,Z3602,(R Z1015 u52 52)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1364 u11 11) u59 59),(R (R Z2461 u44 44) u64 64),Z3866⟩,⟨Z477,Z1724,(R (R Z2856 u120 120) u127 127),Z3995⟩,⟨(R u21 (R u1 Z836 1) 21),Z1931,Z3351,Z4098⟩,⟨(R u85 Z1073 85),(R (R Z2196 u11 11) u59 59),Z3654,(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1487 85),(R Z2590 u113 113),Z3905⟩,⟨(R u76 (R u75 Z539 75) 76),Z1765,(R u122 (R u121 Z2975 121) 122),Z4021⟩,⟨Z921,Z1983,Z3489,Z4119⟩,⟨(R u85 Z1111 85),Z2342,Z3716,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,Z2387,Z3775⟩,⟨Z288,Z1570,Z2688,Z3955⟩,⟨Z648,(R (R Z1839 u44 44) u52 52),(R u122 Z3203 122),Z4045⟩,⟨Z971,Z2046,Z3551,Z4149⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1248 57),Z2421,Z3829⟩,⟨(R Z404 u80 80),(R u96 (R Z1656 u80 80) 96),(R u56 Z2766 56),Z3974⟩,⟨(R Z723 u80 80),(R u101 Z1894 101),Z3318,Z4081⟩,⟨(R Z1037 u92 92),(R (R Z2138 u44 44) u58 58),Z3620,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2485 u80 80),Z3881⟩,⟨(R Z481 u12 12),Z1729,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3999⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),Z3410,Z4104⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),Z3663,(R u21 Z1078 21)⟩⟩,⟨⟨Z177,Z1517,(R (R Z2616 u52 52) u59 59),Z3913⟩,⟨(R u76 (R u75 Z544 75) 76),Z1774,(R u122 (R u121 Z2979 121) 122),Z4025⟩,⟨Z929,(R u101 Z1988 101),Z3505,Z4125⟩,⟨(R u21 Z1131 21),Z2356,Z3722,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1195 56),Z2391,Z3782⟩,⟨Z300,(R Z1574 u32 32),(R Z2696 u120 120),Z3961⟩,⟨(R Z670 u69 69),Z1863,(R u63 Z3227 63),Z4052⟩,⟨Z985,(R Z2058 u120 120),Z3569,Z4157⟩⟩,⟨⟨(R u65 Z66 65),(R Z1310 u58 58),Z2439,Z3854⟩,⟨(R u75 (R u65 Z434 65) 75),(R u37 (R u1 Z1666 1) 37),Z2806,(R Z3979 u62 62)⟩,⟨(R Z749 u11 11),(R u101 Z1901 101),Z3325,Z4085⟩,⟨(R u21 Z1052 21),(R (R Z2143 u44 44) u58 58),Z3641,(R u21 Z1052 21)⟩⟩,⟨⟨Z141,Z1409,Z2511,Z3886⟩,⟨Z492,Z1737,(R u57 Z2924 57),Z4008⟩,⟨Z896,(R u37 Z1959 37),Z3460,Z4109⟩,⟨(R u21 Z1083 21),(R u101 Z2311 101),Z3670,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z182 76),(R u96 Z1530 96),(R (R Z2641 u113 113) u123 123),Z3941⟩,⟨(R u76 (R u75 Z548 75) 76),Z1787,Z3052,Z4031⟩,⟨Z934,Z2011,Z3512,Z4130⟩,⟨(R u21 Z1142 21),Z2366,Z3749,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1216 96),(R u63 Z2399 63),Z3789⟩,⟨Z331,(R u96 Z1585 96),(R u37 (R u21 Z2710 21) 37),Z3965⟩,⟨Z685,(R Z1869 u108 108),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4056⟩,⟨Z995,(R u57 Z2074 57),Z3575,Z995⟩⟩,⟨⟨(R u65 Z71 65),(R Z1314 u58 58),(R Z2457 u44 44),Z3861⟩,⟨Z465,(R u101 (R u65 Z1692 65) 101),(R u63 (R u56 Z2814 56) 63),Z3985⟩,⟨Z781,(R u37 Z1907 37),Z3333,Z4090⟩,⟨(R u85 Z1062 85),(R (R Z2191 u44 44) u59 59),Z3649,(R u85 Z1062 85)⟩⟩,⟨⟨Z157,(R u21 Z1455 21),(R (R Z2562 u52 52) u58 58),Z3900⟩,⟨(R u76 Z499 76),Z1754,(R u57 Z2928 57),(R Z4014 u62 62)⟩,⟨Z903,(R u37 Z1970 37),Z3467,Z4115⟩,⟨(R u85 Z1105 85),Z2330,Z3708,(R u85 Z1105 85)⟩⟩,⟨⟨Z186,(R u96 Z1540 96),(R (R Z2646 u113 113) u123 123),Z3945⟩,⟨(R u75 Z564 75),Z1799,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4037⟩,⟨Z944,Z2022,Z3519,Z4136⟩,⟨(R u85 Z1156 85),Z2370,Z3760,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1169 85),Z2382,Z3769⟩,⟨Z284,Z1565,Z2682,Z3951⟩,⟨(R Z644 u5 5),Z1814,(R u63 (R u57 Z3118 57) 63),Z4042⟩,⟨Z957,(R u56 Z2030 56),Z3530,Z4143⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1239 57),Z2413,Z3823⟩,⟨Z370,(R u96 Z1647 96),(R u101 (R u85 Z2742 85) 101),Z3971⟩,⟨Z716,(R u101 Z1890 101),(R u96 Z3309 96),Z4062⟩,⟨Z1022,Z2124,Z3604,Z1022⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1365 u11 11) u59 59),Z2463,Z3868⟩,⟨Z478,Z1725,(R u56 Z2862 56),Z3996⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z3385,(R Z4099 u62 62)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u75 Z2214 75),Z3656,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z174,(R (R Z1496 u89 89) u125 125),Z2594,Z3906⟩,⟨(R u76 (R u75 Z541 75) 76),Z1770,(R u122 (R u121 Z2976 121) 122),Z4022⟩,⟨Z923,(R u101 Z1985 101),Z3491,Z4121⟩,⟨(R u85 Z1112 85),Z2344,Z3718,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1188,(R u63 Z2388 63),Z3776⟩,⟨Z289,(R u63 Z1571 63),Z2689,Z3956⟩,⟨Z651,(R (R Z1842 u44 44) u52 52),(R Z3208 u125 125),Z4047⟩,⟨Z972,Z2048,Z3563,Z4151⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1251 57),(R Z2432 u127 127),Z3830⟩,⟨(R Z405 u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 Z2769 56),Z3975⟩,⟨Z724,(R u101 Z1895 101),Z3319,Z4082⟩,⟨(R Z1039 u92 92),(R (R Z2140 u44 44) u58 58),Z3632,(R Z1039 u92 92)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1396,(R (R Z2486 u80 80) u108 108),Z3882⟩,⟨(R u76 Z486 76),Z1732,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4000⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1940 101),Z3412,Z4106⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3665,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1524 u32 32) u62 62),(R (R Z2618 u52 52) u59 59),Z3915⟩,⟨(R u76 (R u75 Z545 75) 76),Z1775,(R u122 (R u121 Z2980 121) 122),Z4026⟩,⟨Z930,(R u101 Z1995 101),Z3506,Z4126⟩,⟨(R u21 Z1133 21),Z2358,Z3724,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z1201 56),(R u63 Z2392 63),Z3783⟩,⟨Z305,(R u96 Z1580 96),(R Z2698 u120 120),Z3962⟩,⟨Z671,(R Z1865 u108 108),(R u63 Z3231 63),Z4053⟩,⟨Z988,(R Z2060 u120 120),Z3570,(R Z4158 u62 62)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1311 u58 58),Z2444,Z3858⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1672 1) 37),(R u63 (R u56 Z2811 56) 63),Z3982⟩,⟨(R Z750 u11 11),(R u101 (R Z1904 u69 69) 101),Z3327,Z4086⟩,⟨(R u21 Z1057 21),Z2161,Z3642,(R u21 Z1057 21)⟩⟩,⟨⟨Z148,Z1447,Z2541,Z3896⟩,⟨(R u76 Z496 76),Z1749,(R u57 Z2925 57),Z4011⟩,⟨Z897,(R u37 Z1960 37),Z3462,Z4111⟩,⟨(R u21 Z1085 21),(R u101 Z2317 101),Z3677,(R u21 Z1085 21)⟩⟩,⟨⟨Z183,(R u96 Z1537 96),(R (R Z2642 u113 113) u123 123),Z3942⟩,⟨(R u75 Z554 75),Z1788,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4032 u62 62)⟩,⟨Z936,Z2016,Z3514,(R Z4131 u62 62)⟩,⟨(R u21 Z1143 21),Z2367,Z3756,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1219 96),(R u63 Z2401 63),Z3791⟩,⟨Z333,(R u96 Z1587 96),(R u37 (R u21 Z2716 21) 37),Z3967⟩,⟨Z687,(R u37 Z1873 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4057⟩,⟨(R Z1011 u52 52),(R u57 Z2076 57),Z3577,(R Z1011 u52 52)⟩⟩,⟨⟨Z87,(R (R Z1335 u89 89) u92 92),(R (R Z2458 u44 44) u64 64),Z3862⟩,⟨Z466,(R u101 (R u65 Z1698 65) 101),(R u63 (R u56 Z2815 56) 63),Z3986⟩,⟨Z786,(R u37 Z1910 37),Z3337,Z4092⟩,⟨(R u85 Z1064 85),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3651,(R u85 Z1064 85)⟩⟩,⟨⟨Z160,(R u21 Z1458 21),(R (R Z2563 u52 52) u58 58),Z3901⟩,⟨(R u76 Z500 76),Z1755,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩,⟨Z906,(R u37 Z1971 37),Z3470,Z4116⟩,⟨(R u85 Z1106 85),Z2333,Z3712,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u96 Z1541 96),Z2675,Z3947⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1800,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4038⟩,⟨Z945,(R u56 Z2023 56),Z3521,Z4138⟩,⟨(R u85 Z1157 85),Z2371,Z3761,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1170 85),Z2383,Z3773⟩,⟨Z285,(R u63 Z1566 63),Z2683,Z3953⟩,⟨Z645,Z1817,(R u122 Z3197 122),Z4043⟩,⟨Z959,(R u56 Z2031 56),Z3540,Z4145⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1242 57),Z2415,Z3826⟩,⟨(R Z400 u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2753,Z3972⟩,⟨(R Z718 u80 80),(R u101 Z1891 101),(R (R Z3311 u120 120) u127 127),(R Z4063 u62 62)⟩,⟨Z1034,Z2126,Z3606,Z1034⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z1366 u11 11) u59 59),(R (R Z2483 u80 80) u108 108),Z3875⟩,⟨Z479,Z1726,(R u56 Z2863 56),Z3997⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),Z3405,(R Z4100 u62 62)⟩,⟨Z1076,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3658,Z1076⟩⟩,⟨⟨(R u76 Z175 76),Z1500,Z2610,Z3907⟩,⟨(R u76 (R u75 Z542 75) 76),Z1771,(R u122 (R u121 Z2977 121) 122),Z4023⟩,⟨Z924,(R u101 Z1986 101),Z3500,(R Z4122 u62 62)⟩,⟨Z1129,Z2347,Z3719,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1189 56),Z2389,Z3778⟩,⟨(R Z296 u69 69),(R u63 Z1572 63),Z2693,Z3958⟩,⟨(R Z666 u69 69),(R (R Z1843 u44 44) u52 52),(R u63 Z3225 63),(R Z4048 u62 62)⟩,⟨Z980,Z2052,Z3564,(R Z4152 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),Z1288,(R Z2434 u127 127),Z3833⟩,⟨Z406,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2778 u62 62),Z3976⟩,⟨Z734,(R u101 Z1896 101),Z3321,Z4083⟩,⟨(R Z1040 u92 92),(R (R Z2141 u44 44) u58 58),Z3635,(R Z1040 u92 92)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1398,(R (R Z2487 u80 80) u108 108),Z3883⟩,⟨(R u76 Z488 76),Z1734,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4002⟩,⟨Z883,(R u101 Z1941 101),Z3449,Z4107⟩,⟨(R u21 Z1081 21),(R u37 Z2290 37),Z3666,(R u21 Z1081 21)⟩⟩,⟨⟨Z180,(R u96 Z1527 96),(R Z2620 u59 59),(R Z3916 u62 62)⟩,⟨(R u76 (R u75 Z546 75) 76),Z1782,(R u122 (R u121 Z2981 121) 122),Z4028⟩,⟨Z931,(R u101 Z1996 101),Z3508,Z4127⟩,⟨(R u21 Z1140 21),Z2359,Z3742,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1203 u32 32),(R u63 Z2394 63),Z3784⟩,⟨Z308,(R u96 Z1582 96),(R Z2699 u120 120),Z3963⟩,⟨Z681,(R Z1866 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4054⟩,⟨Z989,(R u57 Z2067 57),Z3572,(R Z4159 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1312 u58 58),Z2450,Z3859⟩,⟨(R u75 (R u65 Z443 65) 75),(R u37 (R u1 Z1677 1) 37),(R u56 Z2812 56),Z3983⟩,⟨(R u75 Z762 75),Z1905,Z3328,Z4087⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2165 u105 105) u108 108),Z3644,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z151,(R u21 Z1449 21),Z2548,Z3897⟩,⟨(R u76 Z497 76),Z1751,(R u57 Z2926 57),Z4012⟩,⟨Z898,(R u37 Z1961 37),Z3463,(R Z4112 u62 62)⟩,⟨Z1102,(R (R Z2325 u105 105) u125 125),Z3680,Z1102⟩⟩,⟨⟨(R u76 Z184 76),(R u96 Z1538 96),(R Z2643 u113 113),Z3943⟩,⟨(R u75 Z556 75),Z1791,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4034⟩,⟨Z941,(R u56 Z2017 56),Z3515,Z4134⟩,⟨(R u21 Z1144 21),Z2368,Z3758,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1222 96),(R u63 Z2402 63),Z3792⟩,⟨Z334,(R Z1605 u127 127),(R u37 (R u21 Z2719 21) 37),Z3968⟩,⟨Z690,(R u37 Z1878 37),(R u63 (R Z3237 u59 59) 63),Z4058⟩,⟨(R Z1013 u52 52),(R u57 Z2080 57),Z3578,(R Z1013 u52 52)⟩⟩,⟨⟨(R u1 Z91 1),Z1341,(R Z2459 u64 64),Z3863⟩,⟨Z469,Z1712,(R u63 Z2824 63),Z3991⟩,⟨Z792,(R u37 Z1911 37),Z3339,Z4094⟩,⟨(R u85 Z1066 85),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3652,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1475 85),(R (R Z2565 u52 52) u58 58),Z3902⟩,⟨Z503,Z1758,(R u122 (R u121 Z2973 121) 122),Z4018⟩,⟨Z908,(R u37 Z1972 37),Z3471,Z4117⟩,⟨(R u85 Z1107 85),Z2336,Z3713,(R u85 Z1107 85)⟩⟩,⟨⟨Z190,(R u96 Z1542 96),Z2676,Z3948⟩,⟨Z618,Z1801,(R u122 Z3089 122),Z4039⟩,⟨Z946,(R u56 Z2025 56),Z3522,(R Z4139 u62 62)⟩,⟨(R u85 Z1159 85),Z2374,Z3762,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
