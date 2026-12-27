import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2613732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (lf 7315365933) (lf 1695949) (lf 1117024664419893416)) (node (node (lf 92918464454789) (lf 123158724870216) (lf 92918464454789) (lf 92918464454789)) (lf 3959857203) (lf 123709085556937) (lf 1859795)) (node (lf 47832447000599) (lf 4362575925) (lf 136903762026649) (lf 141304224686305)) (node (lf 29140078370853) (lf 869299194305052832) (lf 140202699579599) (lf 3309887))) (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 15906480325) (lf 1135039063399170220)) (node (node (lf 112161729912964) (lf 136353804124246) (lf 112161729912964) (lf 112161729912964)) (lf 103915996995749) (lf 5839151123) (lf 17114816731)) (node (lf 1253401) (lf 864795044787683500) (lf 14832853147) (lf 3227907)) (node (lf 30239724216359) (lf 14295834821) (lf 141302345490649) (lf 3293515))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 4058707078566841466894) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 139654620758136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551759894) (lf 990909030104334484) (lf 1139548160517701820)) (node (lf 972861642219094152) (lf 11732696719070832541742) (lf 6510321741) (lf 3277079)) (node (lf 127005338427527) (lf 12027664488512367419398) (lf 1892579) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 123157516910646) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783081) (lf 62127843434513) (lf 508967238280806448)) (node (lf 117108257235091) (lf 12819341499) (lf 999917878962077846) (lf 1153061709118554302)) (node (lf 4362346513) (lf 292768064666468384) (lf 53332690034775) (lf 3326247)) (node (lf 792726454291169416) (lf 44535120453701) (lf 131407143297191) (lf 98965710602256)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 1679437) (lf 62129722466349)) (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 11289668611578937106450) (lf 132506252353737) (lf 2039929)) (node (lf 10256777027746147745798) (lf 8389140541) (lf 136903761928345) (lf 141303956250817)) (node (lf 1315079681447600132) (lf 1153027620231053472) (lf 1843297) (lf 3227973))) (node (node (node (lf 11074183301) (lf 2031736) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 15906480269) (lf 62129856897071)) (node (node (lf 113261375774854) (lf 131956428636256) (lf 113261375774854) (lf 113261375774854)) (lf 103366241173668) (lf 14698602707) (lf 68727731888189)) (node (lf 1677901832) (lf 35738356244535) (lf 9224371956933029675162) (lf 3318163)) (node (lf 56628540153895) (lf 117111747289221) (lf 123709890961569) (lf 3293521))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 14027448463) (lf 131407143362735)) (node (lf 5570224147) (lf 104465887019174) (lf 52232641470487) (lf 69827243532351)) (node (lf 120409073868947) (lf 140200686117047) (lf 8389369941) (lf 3277083)) (node (lf 1035927981531652230) (lf 113812943986823) (lf 15906414757) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 139650191573046) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849681) (lf 62128917192777) (lf 17248952497)) (node (lf 117110136316053) (lf 16845889723) (lf 136903762043093) (lf 141304359002361)) (node (lf 53328528744465) (lf 35738289045536) (lf 69825498701903) (lf 3260715)) (node (lf 163831125229612) (lf 43985364631620) (lf 1892553) (lf 116557896908816)))) (node (node (node (node (lf 872488965) (lf 138548666662936) (lf 872488965) (lf 872488965)) (lf 15906349229) (lf 6241755205) (lf 16175177933)) (node (node (lf 6198790635083801870468) (lf 126458065109076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550856883) (lf 8855446076609906966672) (lf 8389615707)) (node (lf 100615582834823) (lf 8389107757) (lf 6376104027) (lf 9482770506747171700928)) (node (lf 99517145063557) (lf 42336097181701) (lf 53332555735073) (lf 3211591))) (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 6376005711) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 131956831289446) (lf 44533509398537) (lf 44533509398537)) (lf 103366241058964) (lf 6174711890) (lf 68727664771132)) (node (lf 88520954929289) (lf 69823350956079) (lf 6510321755) (lf 3211529)) (node (lf 10846928735012546469894) (lf 1630279) (lf 9445746397716005191888) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446957) (lf 16040845519) (lf 1144046262788145326)) (node (lf 12013707411) (lf 855784546461073558) (lf 47834259308566) (lf 69827176415294)) (node (lf 4093911067) (lf 864796144299327662) (lf 139103053766869) (lf 3227941)) (node (lf 26940786647049) (lf 118211393151111) (lf 56631493189671) (lf 3162491))) (node (node (node (lf 79791760605864921497911300) (lf 123158187999296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607917) (lf 101553310987325458780586000) (lf 1007667)) (node (lf 954862087250813074) (lf 1548349) (lf 123709622509721) (lf 141304358969569)) (node (lf 106113677861009) (lf 141300197744829) (lf 12913288357932669026382) (lf 3211569)) (node (lf 12483674284) (lf 43985364615176) (lf 15503794345) (lf 131951059927056)))) (node (node (node (node (lf 4630814725) (lf 1490998) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 14832771277) (lf 16980484301)) (node (node (lf 112709673787525) (lf 139652204838996) (lf 112709673787525) (lf 112709673787525)) (lf 4026966066) (lf 5839167571) (lf 13946306041455445753914)) (node (lf 118209782145159) (lf 106115557138605) (lf 8255168603) (lf 3162371)) (node (lf 11611185285) (lf 1459212463857246212) (lf 53332622835744) (lf 3162443))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 5302181903) (lf 13503584176538181550126)) (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307581975) (lf 121510330671253) (lf 139104127525053)) (node (lf 119307817394313) (lf 96114251527134608856891438) (lf 53332555767885) (lf 3211535)) (node (lf 96218610196615) (lf 47833655336967) (lf 9445746397715736690848) (lf 3342691))) (node (node (node (lf 40134925950983) (lf 105565330604086) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446929) (lf 1712209) (lf 62129856716849)) (node (lf 14161207443) (lf 8254890043) (lf 122609976631495) (lf 140204578824415)) (node (lf 1318945) (lf 35738356260913) (lf 139103053717709) (lf 3211559)) (node (lf 26391030824968) (lf 1035941177416278150) (lf 56631426072614) (lf 3309947))) (node (node (node (lf 92919001325703) (lf 138551351017536) (lf 92919001325703) (lf 92919001325703)) (lf 8855301943827497320616) (lf 114912858284177) (lf 67076786634802)) (node (lf 30238247673875) (lf 4094124085) (lf 136904298930389) (lf 141304358772929)) (node (lf 123156108083344) (lf 106115557105825) (lf 123710025162959) (lf 3309875)) (node (lf 7315267629) (lf 647245) (lf 2040009) (lf 1245208))))) (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (lf 11879686309) (lf 1794253) (lf 1941613)) (node (node (lf 110510650499205) (lf 126457259802696) (lf 110510650499205) (lf 110510650499205)) (lf 3557187603) (lf 114912724066449) (lf 1859763)) (node (lf 47832446984211) (lf 68723839311925) (lf 136904298930377) (lf 141304224686273)) (node (lf 24741763391493) (lf 1153027620231151792) (lf 1008928926708973774) (lf 3326271))) (node (node (node (lf 10000375941) (lf 1835104) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 13758931085) (lf 1957999)) (node (node (lf 1216014783430647814) (lf 138552827412566) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103915996995733) (lf 14430150867) (lf 17114816699)) (node (lf 18143619768329) (lf 1135012671898730668) (lf 14967070931) (lf 3252619)) (node (lf 25841275035655) (lf 117111478853765) (lf 123710025179297) (lf 3342667))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 14027448519) (lf 132507191861423)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 105015642841239) (lf 990910679573102740) (lf 1153060608667254972)) (node (lf 972865490711134344) (lf 106115691405495) (lf 8389402717) (lf 3293463)) (node (lf 127005875298439) (lf 12027736546106405347334) (lf 1941701) (lf 3342701))) (node (node (node (lf 40134925950981) (lf 126456051843126) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 53331750395977) (lf 62129789599792)) (node (lf 117110136283283) (lf 12685107355) (lf 999917328870719638) (lf 1153061709118423230)) (node (lf 6509830161) (lf 35738289143856) (lf 69825498701915) (lf 3162411)) (node (lf 385069) (lf 40136939708425) (lf 1071983720075411622) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 5436448837) (lf 1639371844329504812)) (node (node (lf 92919001391241) (lf 139651399532616) (lf 92919001391241) (lf 92919001391241)) (lf 12282405043) (lf 132506252353681) (lf 17181909208)) (node (lf 10256777044238822162438) (lf 4094074925) (lf 9150593986187843240136) (lf 141303956119745)) (node (lf 99517413531813) (lf 1153027620096835744) (lf 53332690051153) (lf 3293509))) (node (node (node (lf 13221666949) (lf 2064508) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 103366241173652) (lf 14430134419) (lf 68726792364093)) (node (lf 17593863946248) (lf 69823350956091) (lf 1810525) (lf 3326211)) (node (lf 56627600613383) (lf 13758931077) (lf 141302345474257) (lf 3211615))) (node (node (node (lf 11208417415) (lf 109963242962996) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 14966972615) (lf 140203773255855)) (node (lf 369322658980085779) (lf 104465887019158) (lf 52232641372183) (lf 69826438225983)) (node (lf 12483518610) (lf 140200686117039) (lf 8389369933) (lf 3211553)) (node (lf 1384489) (lf 127008023060679) (lf 129757540286628) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 109964048269376) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 53331750363153) (lf 9445818464107209818288)) (node (lf 117110136283269) (lf 12550824091) (lf 119311441764505) (lf 141304359002353)) (node (lf 53330676293657) (lf 35738154827808) (lf 69825364451415) (lf 3309867)) (node (lf 1433773) (lf 360328107062231048) (lf 1892521) (lf 117657408552976)))) (node (node (node (node (lf 2483101701) (lf 139648178307096) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 7315497029) (lf 139104396091597)) (node (node (lf 7379454313395251101828) (lf 131955623329876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388627) (lf 8855446076609906933904) (lf 8389615675)) (node (lf 118207768879239) (lf 106115557187765) (lf 6241869907) (lf 9482770506746634698944)) (node (lf 12148088997) (lf 46734143692805) (lf 53332622934096) (lf 3227975))) (node (node (node (lf 1543577607) (lf 105564391079976) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 7449747535) (lf 69826438291503)) (node (node (lf 44533509529617) (lf 136354877866086) (lf 44533509529617) (lf 44533509529617)) (lf 1499191) (lf 5704925252) (lf 68726725247036)) (node (lf 119307280507017) (lf 69823216705591) (lf 68725718605909) (lf 3326217)) (node (lf 10847144907794660253702) (lf 47834058006599) (lf 8302034753247350751392) (lf 3162467))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 14966972559) (lf 1974385)) (node (lf 14161191059) (lf 1531963) (lf 51682885550102) (lf 69826371108926)) (node (lf 6241624091) (lf 1144019871287689390) (lf 123709890928845) (lf 3309861)) (node (lf 26391030841380) (lf 127007486173319) (lf 61029808136231) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 126456722931776) (lf 84122371432583) (lf 84122371432583)) (lf 106114751733905) (lf 101553901283135817486237712) (lf 811091)) (node (lf 954862087049461892) (lf 35738222026805) (lf 119311441666201) (lf 141304358969537)) (node (lf 123705863905425) (lf 106115691323553) (lf 12913288357382577635406) (lf 3244337)) (node (lf 1417261) (lf 13490495625) (lf 2040049) (lf 136349106503696)))) (node (node (node (node (lf 9463472261) (lf 1572928) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 15906513101) (lf 16980484269)) (node (node (lf 112711552868493) (lf 123159664394326) (lf 112711552868493) (lf 112711552868493)) (lf 3557179428) (lf 6107603027) (lf 17114833147)) (node (lf 819738705199775878) (lf 139101174472885) (lf 4501428942933745877018) (lf 3187075)) (node (lf 12148056197) (lf 117111747322053) (lf 53332488618016) (lf 3195211))) (node (node (node (lf 4764917767) (lf 123156577386536) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 7449862223) (lf 140203907735783)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34088551858214) (lf 990910679573217476) (lf 1153060609606910172)) (node (lf 720660063086346376) (lf 11732696719620923932726) (lf 68725987057749) (lf 3162391)) (node (lf 100616656707719) (lf 56629748359175) (lf 9445746396616225063072) (lf 3178861))) (node (node (node (lf 13745036271621) (lf 109963377180726) (lf 13745036271621) (lf 13745036271621)) (lf 91880723694654925561987088) (lf 53331750412361) (lf 62129722499121)) (node (lf 12013756563) (lf 4228341811) (lf 999917878962176198) (lf 140204578824383)) (node (lf 2214797329) (lf 35738356260897) (lf 1008927827197329612) (lf 3227943)) (node (lf 11342766245) (lf 1035945575462789254) (lf 60480052314150) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 139650862661696) (lf 110511187370119) (lf 110511187370119)) (lf 8855234388183685070992) (lf 132506252353743) (lf 2056419)) (node (lf 47830433718291) (lf 68723570860085) (lf 123709622493337) (lf 141304224751857)) (node (lf 123158188531864) (lf 141300197728433) (lf 140202833862871) (lf 3162431)) (node (lf 4094009381) (lf 745549) (lf 2039977) (lf 92369177608216))))) (node (node (node (node (node (lf 155655) (lf 116558433779736) (lf 155655) (lf 155655)) (lf 12685025453) (lf 1794255) (lf 68727060930637)) (node (node (lf 92919001325701) (lf 131954818023496) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 132506252353741) (lf 1728691)) (node (lf 47832446984199) (lf 4362575917) (lf 123709622395033) (lf 141304224555201)) (node (lf 29139809902597) (lf 1153027620231151776) (lf 1144037465621479630) (lf 3350935))) (node (node (node (lf 11074117765) (lf 1884262) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 15906611405) (lf 69826572574823)) (node (node (lf 96216999387271) (lf 139652339056726) (lf 96216999387271) (lf 96216999387271)) (lf 99517816152213) (lf 14698586323) (lf 1144052860663316666)) (node (lf 17593863946248) (lf 1135011022429913260) (lf 16846151899) (lf 3260675)) (node (lf 56628003282983) (lf 13490495621) (lf 141302345490593) (lf 3178833))) (node (node (node (lf 10134610055) (lf 139649252048936) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 14966989007) (lf 140203773452495)) (node (lf 1812127763) (lf 100617327796375) (lf 1761367) (lf 2089087)) (node (lf 972865490711117960) (lf 140200686117051) (lf 68725718556749) (lf 3326231)) (node (lf 819750800968704134) (lf 12027736550504854511622) (lf 1941669) (lf 3162479))) (node (node (node (lf 22541666230281) (lf 131953610063926) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783057) (lf 62127843418185) (lf 62129655382064)) (node (lf 99516071190661) (lf 16845873339) (lf 123709622509781) (lf 1153061708313116862)) (node (lf 6510092321) (lf 35738289143840) (lf 53332690001999) (lf 3195179)) (node (lf 483373) (lf 44535120453641) (lf 1974503) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 6241787981) (lf 1639378441399271468)) (node (node (lf 110511187435657) (lf 117661971955796) (lf 110511187435657) (lf 110511187435657)) (lf 12550840499) (lf 8265082710607389065360) (lf 2056315)) (node (lf 100615582834835) (lf 68723570810925) (lf 8265118743802991411352) (lf 141303419248833)) (node (lf 95119098552453) (lf 1613893) (lf 53332690051105) (lf 3342661))) (node (node (node (lf 13221798021) (lf 2080894) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 1695823) (lf 69826572574767)) (node (node (lf 26940249612297) (lf 138553498501216) (lf 26940249612297) (lf 26940249612297)) (lf 99517749035156) (lf 1744981) (lf 68727664902236)) (node (lf 2147688456) (lf 35738356211759) (lf 53332555817045) (lf 3350935)) (node (lf 56628540203047) (lf 14295801989) (lf 123709890896033) (lf 3277151))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 16040714439) (lf 1144046262788341966)) (node (lf 10134659219) (lf 100617260679318) (lf 51682885648454) (lf 69827176546398)) (node (lf 14631002258) (lf 140200551866551) (lf 123709890978005) (lf 3178789)) (node (lf 22542605918217) (lf 118210990497927) (lf 1892455) (lf 3342703))) (node (node (node (lf 79790579942186610048679940) (lf 116561118134336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318390276241) (lf 62127843385361) (lf 1007715)) (node (lf 810731505810817156) (lf 16845856923) (lf 123709622509769) (lf 141304359002337)) (node (lf 53330676293649) (lf 106115691421873) (lf 69825364418639) (lf 3326251)) (node (lf 1532077) (lf 40136872591368) (lf 16175128777) (lf 123154966773776)))) (node (node (node (node (lf 4630585349) (lf 1376296) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488437388) (lf 7315628109) (lf 139104396091565)) (node (node (lf 9887797121270329483268) (lf 136353669906516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 8855446076609772716176) (lf 8523833435)) (node (lf 118209782161559) (lf 139101174472891) (lf 8255152219) (lf 9482770504547611443392)) (node (lf 99517413499013) (lf 46734412128261) (lf 53332622934048) (lf 3293511))) (node (node (node (lf 2617319431) (lf 109962437656616) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 6375989319) (lf 13503521126143398363182)) (node (node (lf 2951623176328392572936) (lf 138553901154406) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 34638307680295) (lf 6174711876) (lf 139105067180253)) (node (lf 119307817394325) (lf 69823216672815) (lf 6241869909) (lf 3178765)) (node (lf 10847144912193109417990) (lf 56630151028807) (lf 9445746397716005191840) (lf 3228003))) (node (node (node (lf 22541666164743) (lf 138550545711156) (lf 22541666164743) (lf 22541666164743)) (lf 62126769446953) (lf 16040714383) (lf 62129856946257)) (node (lf 10403111059) (lf 4228358203) (lf 119311441748167) (lf 141304358887647)) (node (lf 6241624097) (lf 1144019321196298414) (lf 139103322218709) (lf 3326245)) (node (lf 22542538801160) (lf 127008023044231) (lf 60480052543558) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 131954281152576) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607913) (lf 101553901350691461298487312) (lf 811059)) (node (lf 954862087250813060) (lf 4362575931) (lf 136903762043033) (lf 141304358904033)) (node (lf 123708011454617) (lf 141300197744817) (lf 123710025195735) (lf 3309873)) (node (lf 3288703013) (lf 14564335817) (lf 1974473) (lf 138548129792016)))) (node (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 14027432077) (lf 15906480301)) (node (node (lf 112711552835717) (lf 126458199326806) (lf 112711552835717) (lf 112711552835717)) (lf 32988906012708) (lf 5704933395) (lf 16980599003)) (node (lf 963853893275631750) (lf 139101174472877) (lf 14967087323) (lf 3195139)) (node (lf 810742502202318980) (lf 13758963909) (lf 123710025212121) (lf 3244363))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 6375989263) (lf 132507192058063)) (node (node (lf 7674638256168252850316) (lf 139654083887216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34088551858198) (lf 990910679573217428) (lf 1153060609606910140)) (node (lf 7969714099905612644488) (lf 11732696719620923932718) (lf 6510321749) (lf 3211543)) (node (lf 127005875314855) (lf 56630687948871) (lf 1859683) (lf 3195245))) (node (node (node (lf 40133315338245) (lf 116560447045686) (lf 40133315338245) (lf 40133315338245)) (lf 91882494582086001678942224) (lf 62127843434569) (lf 62129789829200)) (node (lf 7748434236364146507923) (lf 4228341787) (lf 999917878962176150) (lf 140203773386943)) (node (lf 4362346521) (lf 35738356162593) (lf 1135030266232520908) (lf 3260711)) (node (lf 11342766217) (lf 1035945575865442438) (lf 16040911047) (lf 1179664))) (node (node (node (lf 110512261111943) (lf 116561655005256) (lf 110512261111943) (lf 110512261111943)) (lf 1466419) (lf 123709085573265) (lf 2056403)) (node (lf 30238247673863) (lf 8389107771) (lf 136903762026697) (lf 141304224751841)) (node (lf 123158188531856) (lf 141300197728417) (lf 140202833862863) (lf 3211583)) (node (lf 3020201997) (lf 745551) (lf 1646761) (lf 98966247473176))))) (node (node (node (node (node (lf 141838207991812) (lf 117657945423896) (lf 141838207991812) (lf 141838207991812)) (lf 15906250925) (lf 14631420108) (lf 68727060930605)) (node (node (lf 110511187370117) (lf 136352864600136) (lf 110511187370117) (lf 110511187370117)) (lf 3691405331) (lf 123709085556881) (lf 137454121795762)) (node (lf 10256632912558071889926) (lf 68723839311917) (lf 136904298930329) (lf 141303956250849)) (node (lf 1315075283132653572) (lf 9445602264933595480224) (lf 1144036915530088654) (lf 3178821))) (node (node (node (lf 13221601413) (lf 1966192) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 14832738445) (lf 62129856897103)) (node (node (lf 113811198713999) (lf 126458870415456) (lf 113811198713999) (lf 113811198713999)) (lf 103915996881045) (lf 14295916691) (lf 2072701)) (node (lf 2147688470) (lf 1564735) (lf 16846119067) (lf 3293443)) (node (lf 30239321546759) (lf 14295867589) (lf 141302345474265) (lf 3211601))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 16040730831) (lf 140203773452463)) (node (lf 3422740499) (lf 105015642742935) (lf 52232641470535) (lf 69827243663455)) (node (lf 1270064576834265106) (lf 106115691372719) (lf 6241820749) (lf 3244315)) (node (lf 1035923583082487942) (lf 118211393167559) (lf 1613989) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 138550679928886) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607919) (lf 62128917192781) (lf 17248952559)) (node (lf 117108257235077) (lf 12819325083) (lf 119311441764553) (lf 1148555359906676926)) (node (lf 35736342700049) (lf 292768064666468384) (lf 69825498701911) (lf 3244331)) (node (lf 483375) (lf 44535120437257) (lf 2040039) (lf 109960827043856)))) (node (node (node (node (lf 9798992004) (lf 136349643374616) (lf 9798992004) (lf 9798992004)) (lf 12684992653) (lf 7315529805) (lf 16980517101)) (node (node (lf 110512261243017) (lf 123159530176596) (lf 110512261243017) (lf 110512261243017)) (lf 12148170899) (lf 8855378520966094717072) (lf 8523849851)) (node (lf 118207768879251) (lf 8389107765) (lf 9150593986187708924056) (lf 9482770506747171700960)) (node (lf 11611218085) (lf 46734412161093) (lf 53332689952801) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 98967321215016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 5436465223) (lf 62129856700463)) (node (node (lf 44532435656713) (lf 139653010145376) (lf 44532435656713) (lf 44532435656713)) (lf 846776247694688404) (lf 50583239802948) (lf 68727664902204)) (node (lf 88520954929301) (lf 69823350956087) (lf 68725987057755) (lf 3178761)) (node (lf 56628540137479) (lf 954875284611965060) (lf 123709622460577) (lf 3293535))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 13893165199) (lf 1080995317645164718)) (node (lf 10403094675) (lf 104465886920854) (lf 51682885648406) (lf 69827176546366)) (node (lf 14631256219) (lf 140200551833775) (lf 139103322218715) (lf 3195173)) (node (lf 26940786663433) (lf 127008023109831) (lf 61029808365639) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 117660629778496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751766673) (lf 62128917192721) (lf 1007699)) (node (lf 954846693886673028) (lf 9224227824150620029082) (lf 136904298930391) (lf 141304359002305)) (node (lf 10625756967207516176400) (lf 106115691421857) (lf 12913153249393756520526) (lf 3178801)) (node (lf 1532079) (lf 43985364631560) (lf 16175128745) (lf 126453501706256)))) (node (node (node (node (lf 4630618117) (lf 1474612) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 14027432133) (lf 132507057627309)) (node (node (lf 95117487743109) (lf 138552693194836) (lf 95117487743109) (lf 95117487743109)) (lf 32988906012708) (lf 1728595) (lf 8523833403)) (node (lf 118209782145171) (lf 139100906021045) (lf 6376087635) (lf 9482761497348356702400)) (node (lf 12148121765) (lf 1459208065542299652) (lf 436900847076114464) (lf 3342663))) (node (node (node (lf 4764803079) (lf 116559507521576) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 7449731143) (lf 13503584177088541343790)) (node (node (lf 6493974569610265067656) (lf 139653412798566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 121510330785941) (lf 141304224522429)) (node (lf 119307280490633) (lf 11732417495893935570990) (lf 8389369947) (lf 3244301)) (node (lf 100617059377319) (lf 56630687899719) (lf 9445746397716005126304) (lf 3309923))) (node (node (node (lf 40133852209159) (lf 139650057355316) (lf 40133852209159) (lf 40133852209159)) (lf 62125695639569) (lf 8781650092566125265038) (lf 62129856946225)) (node (lf 12013723795) (lf 4094124083) (lf 122610110881943) (lf 141304358756543)) (node (lf 32987496529932) (lf 1581121) (lf 139103322218701) (lf 3162407)) (node (lf 26391030841352) (lf 1035945575865450695) (lf 60480052543526) (lf 3277179))) (node (node (node (lf 110510650499207) (lf 136352327729216) (lf 110510650499207) (lf 110510650499207)) (lf 132504104607889) (lf 123709085573321) (lf 679987)) (node (lf 1237015) (lf 68723839311931) (lf 123709622493385) (lf 141304358904001)) (node (lf 123708011454609) (lf 141300197744801) (lf 140202833862875) (lf 3227955)) (node (lf 4094042157) (lf 7969930299079227113608) (lf 1974441) (lf 139647641436176)))) (node (node (node (node (lf 11074084997) (lf 1736788) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 14832738501) (lf 139104127393965)) (node (node (lf 112161729937549) (lf 131955757547606) (lf 112161729937549) (lf 112161729937549)) (lf 4026966052) (lf 6107619411) (lf 16980598971)) (node (lf 963870385950048390) (lf 139100905971885) (lf 16846135515) (lf 3219847)) (node (lf 1368103) (lf 112713432342661) (lf 123710025212065) (lf 3260747))) (node (node (node (lf 10134560903) (lf 131952670539816) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 7449731087) (lf 140203907735759)) (node (node (lf 7674638256168252850312) (lf 138555109113976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239925518358) (lf 972894631594852500) (lf 1153060609606779068)) (node (lf 972865490711134356) (lf 11732696719620923899950) (lf 68725987057741) (lf 3227927)) (node (lf 127005875364007) (lf 56630687883271) (lf 23757373539) (lf 3244397))) (node (node (node (lf 22541666164741) (lf 117659958689846) (lf 22541666164741) (lf 22541666164741)) (lf 91882494649641645491191824) (lf 62128917192783) (lf 62129789829168)) (node (lf 99516071190675) (lf 8254906427) (lf 972895731106496662) (lf 1153061709118554334)) (node (lf 6509830169) (lf 35738221944865) (lf 1826911) (lf 3309863)) (node (lf 11342749833) (lf 1646665) (lf 15503777959) (lf 92368640737296))) (node (node (node (lf 84122371432581) (lf 117661166649416) (lf 84122371432581) (lf 84122371432581)) (lf 3691421747) (lf 132505178595473) (lf 2056371)) (node (lf 47830433718279) (lf 35738221977645) (lf 119311307448473) (lf 141304224751809)) (node (lf 1351717) (lf 141300197630113) (lf 140202699612375) (lf 3277119)) (node (lf 7315234853) (lf 181425459019852) (lf 16174882985) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1332462c3b70999 0x3a463c3bd0aca 0xa2c16548c980fe 0x233634786d09197) (w 0x12ba467c499099d 0x7c2468c6ad0cde 0x1b42469c3450696 0x21c00748d58cde)) (q (w 0x9fc14c48d780f6 0x236e2c084da91b3 0x23762ec8675057d 0xaea46fc3b709a5) (w 0x61c0f483350342 0x1c6c391874d0ece 0x238600387190e42 0x1b3a471c101024d))) (q (q (w 0x19f436f48e58c4a 0x23a630786ba91cf 0x33c0a548eb8d3a 0x23be33882bc91db) (w 0x12f2478c677099d 0xaf2479c6bb0cfa 0x1a6c35d48f584fe 0x23e624c84b091ef)) (q (w 0x23ee06f80e5001d 0x23f62bc83c709c1 0x23fe07583a3097d 0x19dc480c3010531) (w 0x1d763e4875c9207 0x2152482c6e911ed 0x21f2483c8530c1e 0x2252484c5010a12)))) (q (q (q (w 0x2426484888709fe 0x203c40184fd1009 0x141c440490b9212 0x1414443490d8a12) (w 0x2022455c90d1156 0x22ac40788030a06 0x1a6c37786be9157 0x243e07484bc921b)) (q (w 0x21d4488c60f11ed 0x210a489c87910f6 0x245641f88451222 0x1ce448bc7d50f35) (w 0x28e00080a307fe 0x50c39cc1751045 0x246e34d86be9233 0x204c48ec31b1219))) (q (q (w 0x16d248fc8011022 0xc7c35f49218df2 0x223a491c6ed0d36 0x21f2492c88109fe) (w 0x2496492850509f6 0x249e44084f31135 0x249c278850510fd 0x24a648c8870924f)) (q (w 0x24a4495c1751035 0x18ec37049298286 0x209c34d8349125b 0x2064412882b105a) (w 0x24c62fc880e925f 0x24ce43584ff10d9 0x1b3249ac3cb09bd 0x24e626689378cde))))) (q (q (q (q (w 0x208a49dc39b0975 0x1af249ec81d0a0a 0xcbc368493f8d36 0x250e376891a9283) (w 0x4224a2c73d020d 0x9ac0f849478e7a 0x89411082ba9293 0x89624485ba8443)) (q (w 0x1b024a5c27f0535 0xd024a6c52b0c06 0x253e33882810d9a 0x254643e80e91095) (w 0x1d0a4a9c60f0d85 0x19fc35e47298e52 0x215c07488988e87 0x214c074889292ab))) (q (q (w 0x1dac3d887a092af 0xb324acc1e907fe 0xa3c155495b8376 0x38c007495d81c6) (w 0x10e421f893892bf 0x10fe13a83828873 0xb2a49cc3cd001d 0xc6c35f4961864e)) (q (w 0x7a4396876c92c7 0x259625184bc8edb 0xe0a4b3c1bb059d 0x25a618d818b11a6) (w 0xda24b5c69f03e1 0x1f3c39f496d864e 0x1d1639687448e7f 0x1b0a4b7c20303e1)))) (q (q (q (w 0xa4c00749718c26 0x25d60db82ce92e7 0x21221a6c34d03e1 0x21b24bbc84f02ea) (w 0x1afa4bcc88f02ea 0x1a54368497b8b4a 0x25fe34282cc92fb 0x16c24c0c69d0a51)) (q (w 0x19dc25949838aae 0x1dae3b581e8930b 0x3a4b9c9730599 0x26260898987821e) (w 0x262e088810d001d 0x1ac24c6c3ad001d 0x26462a1898f861e 0x101a4afc0eb12bd))) (q (q (w 0x10942034993874e 0x265e1d084be932b 0x39c4ccc0e1001d 0x267612a83689337) (w 0x50a4cfc15906d5 0xeb425f49a1811a 0x269634786b09347 0x12ea4d3c32f06d1)) (q (w 0x26ae20389a9874e 0xe024d6c32f0575 0x26924d7c2330456 0x19dc14c49b18606) (w 0x26d6066800e9367 0x1f1a4d4c5591351 0x18d44dbc3ff122e 0x26ee33889409373)))))) (q (q (q (q (q (w 0x1b7a4dec567135a 0x1a43ed49bf8d36 0x270e3e787209383 0xe624e2c0070ece) (w 0xffc3cc871b0f0e 0xc5c18f81f0938f 0x1c4e1879c9393 0x640ea49c387fe)) (q (w 0x1c7438f89449397 0x9fc14b471f800e 0x273e14582ac939b 0xaea4e8c5670999) (w 0x65c15449d384fe 0x8d611a80a893ab 0x372395c72d0e55 0x8240f8472d851e))) (q (q (w 0x1c6c3c3839693af 0x276e1ff879913b3 0x2776193868d0da1 0x13324efc29103e1) (w 0x1a3c35649e18932 0x279619789d293c7 0x1a1a4f3c6730965 0x14f425849e98d3a)) (q (w 0x27b630c840693d7 0xa6a4f7c16b0b29 0xc0c35849f18cee 0x27d6234859a93e7) (w 0xdaa4fbc6a303e1 0x75a4fcc16b0606 0x11a41f749fb84aa 0x20624ffc06b13fb)))) (q (q (q (w 0xec44ff4a018202 0x281608084d29407 0x2812503c27f057d 0x181c3574a058ace) (w 0x282e23485989413 0x4aa506c6570d5d 0x11bc2cc4a0f81ee 0x1c8c39080069423)) (q (w 0x1c8e33b84b08e43 0x284e119822b0705 0x1ac2391c7230535 0x4042684a1585e2) (w 0x1f3250cc499142f 0x3dc0934a1b8eda 0x287e20986ac943b 0x1c6c510c7bb0c15))) (q (q (w 0xb2a511c3ff0f32 0xaa2512c1bf13be 0xba43434a278516 0x6fc0f88a250522) (w 0x28ae147800e9453 0x195c1c083270d9d 0x27140f44a2d8482 0xaac0cd8a2a938b)) (q (w 0x65c5134a2b8562 0x28c6235859a945f 0xc0c519c6710531 0xc0c46c49f393e6) (w 0x28de23483e8946b 0xaea3b3c76703d1 0x19bc3564a398cea 0x1ac1f64a3b8962))))) (q (q (q (q (w 0x1e763ce83fe947b 0x1ac251fc31303e1 0x290e2578a418cde 0x672522c53d0969) (w 0xd4c1654a478412 0x292e01482aa9493 0x61a526c2090555 0x1c38c871b0e9a)) (q (w 0x29460b5881a949f 0x294e234846f0fcd 0x1f7a52ac61b0d81 0xdaa3efc06b00ce) (w 0x19c43684a578602 0x1c6c38c800694b3 0x1c6252dc0fd0e37 0x165238cc00713b2))) (q (q (w 0x57c2ca49d98a7a 0x297e2b389e094bb 0x4aa530c55f0b29 0x1bfc40d4a6381fa) (w 0x299e3be833694cb 0xbba534c6e91059 0x1a6c3704a6b8522 0x29be080882094db)) (q (w 0x101a538c0610259 0x1662539c5590aa2 0x129c0074a758ace 0x134433b82be94ef) (w 0x3a53dc10114f3 0x19c43584a7d805a 0xa62540c29914ff 0x2a1613f8a83861e)))) (q (q (q (w 0x2072543c5670b25 0x9f41654a8988d2 0x2a361d084ba9517 0x2112544ca89104d) (w 0x1a1a547c8390ace 0x1652548c4a70526 0x14f447c4a938ace 0x2a5e012819c952b)) (q (w 0x18d254cc2110c41 0x128c26e4a1b9436 0xbb417586869537 0x181c18686ae85d7) (w 0xffc48b87aa85db 0x1f722b9c573122f 0x3dc2684a9d82da 0x2a86129836a953f))) (q (q (w 0x2a8e2cd846f0fb9 0x164a552c469104d 0x159c4164aa788d2 0x28fe18c8a3e9553) (w 0xab2555c2090645 0x7bc1914aad8336 0x18b43664aaf83d6 0x14ac0ac85b69563)) (q (w 0x2ad60bf829e9567 0x197a55bc38d0985 0x128c25f4ab98c06 0x2af60ae836a9577) (w 0x152447c4abf8612 0x2b0e03581d69583 0x1344562c6730ba9 0x2b263128662958f))))))) (q (q (q (q (q (q (w 0xe241c28265147d 0x1af42e282a89597 0x2b3e06680ee959b 0x1af41c2861b11a5) (w 0x234a568c69b0636 0x2b4e1c2838b04de 0xaa256ac4ef0d15 0x81c35e867f0406)) (q (w 0x2b6623683ee95af 0x1b3256dc5490961 0x13e43454add8c4a 0x7ac0f6835295bf) (w 0xd0c1a381f095c3 0x2c004811c95c7 0x2b9e32381f095cb 0xc8a574c70b15a9))) (q (q (w 0x15e426d4aeb85c2 0xa2c5258a2695db 0x12a42ba84da9497 0x45c25584de95df) (w 0x2bce08b800e95e3 0x2bd61c582030561 0x2bde1a4857b0dc5 0x2be627185a309bd)) (q (w 0x2bee03580650fcd 0xb3257ec5f910b5 0x3a57fc04d009e 0xaac51380cd0052) (w 0x18cc4ac4b018516 0x19cc2ec4b038c62 0x2c1e11981c6960b 0x50a584c1a90bb5)))) (q (q (q (w 0x2bfc5834b0b8082 0x45426f82cd0596 0x51400f82ac960f 0x99c1c44b0d81ca) (w 0x2c4633685d4961f 0x16ea589c5490d61 0x1b3258ac5570902 0x11ec2dc4b178d1e)) (q (w 0x11ec2bc85b89633 0x2c762e384be9637 0x188c58fc3b10bc5 0x50c00e813e9643) (w 0xaac1708aaa9647 0x11b41f84aab855a 0xe22593c069164b 0x19fc1554b298456))) (q (q (w 0xd1c13881f09657 0x2cb61c2838b0686 0x2692597cb0509a1 0xd0c0f84b318a92) (w 0x2cd61a482c89667 0x2a6a59bc5a909b9 0x7c1584b3989ca 0x1be457b4b3b803a)) (q (w 0x2cf630185ca95ef 0xb1c0e2c04b0389 0x183c35e4b3f8466 0x224c31288909683) (w 0x25be116896e9687 0xe2c15582b1051a 0x2d1e07484be968b 0x14a25a4c625162d))))) (q (q (q (q (w 0x1a0c1544b4b8296 0x2d3e34182ac969b 0x1b825a8c4a3168d 0x106c2dd4b538462) (w 0x1cae395800696ab 0xfc25abc57b09c1 0x99c51f4b5980d2 0xd1c59482c896b7)) (q (w 0x2d7e0e182cc96bb 0xe245b0c347147d 0x95c3fb4b638716 0xedc2684b65917a) (w 0x2da61db85da96cf 0xd325b5c2e106a5 0x8dc164434d869e 0x1a6c1a786e116db))) (q (q (w 0x232c11982cc96df 0x1a7c0f88b718516 0x2dd62368ac896e7 0x1445bbc3b10999) (w 0x232c5b88b6a96f3 0x1846308866a96d7 0x2dee35d860f10e9 0x1372526ca4d0559)) (q (w 0x2408f4b7d8af6 0xc9c1674b7f8016 0x189432f4b81833e 0x95412987f09707) (w 0x8ae11582ce970b 0xaaa5c3c34d1195 0x2cc25b5c28b16d6 0x95c4064b3185e2)))) (q (q (q (w 0xd244654b898fb6 0x2e363128b689717 0x2e3e1458b6f1391 0x1a2a5c8c9f70dc1) (w 0x95c4494b938e16 0x95c3f34b958fd2 0x179c4054b97910a 0x3400480ee9733)) (q (w 0x2e7602582c89737 0x12f25cfc46d0fb5 0x8c44fb4ba18aaa 0xc7418a81f09747) (w 0x2e9e2e085ca974b 0xc960f581ef0649 0x2ea65d2823114d9 0x8ae1a3822b0711))) (q (q (w 0x1aea5d5c021097d 0x1a3c3674bad8b86 0x1f741848aa0975f 0xc244334aa19056) (w 0x1b8c32089f69763 0xc2445a4bb38dca 0x2ede1848888976b 0x2d6e5b18b5b1659)) (q (w 0x2d8e18c82710715 0x1aec5dcc67b0b95 0xc6c5a283849777 0xa2c147811e968b) (w 0x11e0238234977b 0x2d4211ac4ed11f9 0xc7c56b48fd89d6 0x10e62b6843895af)))))) (q (q (q (q (q (w 0x253a5a8c37b1751 0x1c9c003494f84fe 0x1c7638e80068e4f 0x7a2003c725000d) (w 0x1d940f447258ec6 0x7a63b481e88ec7 0xa223b2c7770511 0x1e641ff42898ef2)) (q (w 0x1dde3cd83fe8ed3 0xffa3bcc79f07fd 0x1e8c1ff47998f42 0x1e6e3da85be87ff) (w 0x16fa3cfc7b90b7d 0x1ecc2df47a18f6e 0x1e8e3eb86988b7f 0x1a623d9c7d90d31))) (q (q (w 0x1f4c3bd46998fa2 0x1cee3e9873a8ef7 0x1e3a3abc7d30ead 0x1f4c3e2478f8fa6) (w 0x1c963e987248f6b 0x16fa3b4c7d30ed1 0x1f4c34c45bf8fa6 0x1d3e3ea874e8d33)) (q (w 0x1c723dbc7d50f79 0x1f543b1471d8faa 0x1dde3ea87768ec7 0x1d6a3a8c7cf0ea1) (w 0x1f3c3c4475b8f9e 0x1e4e3e787928f13 0x1e6a3b2c7cf0ec9 0x1f24003479b8f9e)))) (q (q (q (w 0x7a63e481e8800f 0x1e2a3bcc7c90ef1 0x1ec43ca478b8f62 0x1ea63d887a88f2b) (w 0x1c9a3d7c7b10f5d 0x1ec43cc47278f62 0x1e0e3c287828f33 0x1d823aac7850ea9)) (q (w 0x1e1439947618f0a 0x1e1651282ce8e67 0x2b423d8c36d16a1 0x19d414d47b98dde) (w 0x1f1659e86b28f7b 0x1f2614182811389 0x1f3e14f8299030a 0x15dc3e8c57d080d))) (q (q (w 0x1f5610886be8fa7 0x1a8c52683230555 0xa3c15647d78cfe 0xd3416547d98326) (w 0x2b46073800e944b 0x2cf642583b710a1 0x26fc371823b06a1 0xee43904b518d36)) (q (w 0x2ea626784d30942 0x3a5dfc25906d1 0x6441564bc18222 0x6ec0074bc38516) (w 0x2f1e23d85b0978b 0x199253bca77121d 0x8145d14bc988da 0x1ec41a583889747))))) (q (q (q (q (w 0x9bc59947b1974a 0x2cce1c5838504ca 0x9945e5c3470711 0x13025e6cb33174a) (w 0x1ec41c24bcf871a 0x178c31186ce8f63 0x27d25e8c67b0d1a 0x8e405b4bd382d6)) (q (w 0xa41544bd5845a 0x127424d89c297af 0x2f6e23483f097b3 0xa625eec55f09c5) (w 0x81c4b54bdf930a 0x1a2a4b5c6c30d7e 0x6ac4e24be189d2 0x1a6c37149c5834a))) (q (q (w 0x9bc13281f097c7 0x2f9e07c872097cb 0x25f25f4c3270701 0x119c1ff4beb8ac6) (w 0x19f426f4bed88be 0x166c4a6866497df 0x4ac15c81d6929b 0x2fce12a836a97e3)) (q (w 0x1d025facbe50fc5 0x18325fbc10b000e 0x12d25fcc7990f82 0x126c2584bfb8826) (w 0x2ffe14382bc97fb 0x14b42574c0181f2 0x30162b185949807 0x6d40e94c078a5a)))) (q (q (q (w 0xcec0f3833e9813 0x20641a4882c8677 0x302e2bf8406867f 0x1afa606c6770579) (w 0x14c46024c0f8d3e 0x304621180a0980b 0xfda609c1a90bb1 0x109435f4c158792)) (q (w 0x30661e388da982f 0xaea49dc5591275 0x69c15f4c1b8ce2 0x307e3778be2983b) (w 0xcda610c52b0961 0x1752611c7830d2e 0x119c2cd4c258c4a 0x2f9e07e8be6984f))) (q (q (w 0x1dfa614c06b0255 0xcf619e8c2b83d2 0x1a4c3584c2d85aa 0x2bca618c2fd185f) (w 0x8743674af38232 0x8743694c338436 0x1bbc49f4c358436 0x86460d8c32986f)) (q (w 0x1c943b74c1b8436 0x1e9261dc25f1873 0x30fe2398c3d8ed2 0x136a620c3330575) (w 0xa146204c438796 0x311614582aa9883 0x311e25184e709b9 0x26fa624c6eb137d)))))))) (q (q (q (q (q (q (q (w 0x11ac4354c4b8c76 0x313e3758be2989b 0x2eca628c2371391 0xd24629c3830632) (w 0x19d42ec4c558dee 0x31660fb86b298af 0x176262dc2f7185d 0x17c0964c5d8076)) (q (w 0x318621d85d498bf 0x3172631c31b1889 0x1c843b94c5d8072 0x319619382ba8ee7) (w 0x289a633c45b0f39 0xcdc3674c698636 0xabc33f86be98d7 0x31be34b86d098db))) (q (q (w 0x1bbc43a4c718656 0x1c0c45e4c738dd6 0x230a639cc7310f6 0x31cc45d88790dee) (w 0x31d631d86e498e7 0xd9263bc4a30981 0x180c35d4c7985e2 0x31f603583ee98f7)) (q (w 0x15a42cc84330d99 0x3206195836498ff 0xb42641c06b0259 0x1545314c85837e) (w 0x322606484b0990f 0xafa62cc1f918b1 0x157c4664c8b839a 0x323e19386d0991b)))) (q (q (q (w 0x1382648c04f09c5 0x3dc649c3b10abe 0x325e34b86ce992b 0x326625f841f0ab9) (w 0x326e18f8615127d 0xb4248dc6eb1235 0x327e07b8c9d833e 0x3286205840f11a1)) (q (w 0x138a651c2011445 0x1ac2652c6e7058e 0xbdc6404ca78d22 0x90c125876a9903) (w 0x32ae3758c9a9953 0xd2462a82711765 0xd1c1c14c558dee 0x32be3bf8340995b))) (q (q (w 0x265a658caf309b9 0x46426f4cb381c6 0xd343714cb5879a 0x1a6c3758c9b196f) (w 0x32ee25184e29973 0xaf265ecc7112b1 0x234c5d949bb9376 0x234c5c84cbf8dee)) (q (w 0x2e4637b827104ce 0x310a660c1a903a9 0x1382621c4e70946 0x331607b8cc38762) (w 0x1af231ec63d080d 0x185435e4cc78d3e 0xfb2664c1f11392 0xc243584ccb871a))))) (q (q (q (q (w 0x15a42b18798999b 0x15a42b1879c999f 0x300e24d8c0299a3 0x334e25184e90979) (w 0x165266ac6e9127d 0x14ec2ca4cd78a56 0x336e2a1859499b3 0x3376138826703e1)) (q (w 0xab264dcc9b11a5 0xec42714cdf8cfe 0x219a671c0f719c3 0xf1c2034ce58a76) (w 0x23fe25188fe99cf 0x1382674c30706d5 0xcbc4dd4ceb8796 0x33b607184be9377))) (q (q (w 0x193a5ebcbd70555 0x2f8c4df8cef8476 0x305e60b8cd499e3 0x20c1cf848307ed) (w 0xe7e31288248107 0x23da241c4ab001d 0x101a679c6130ab2 0x12e41574cf5885a)) (q (w 0x28563468a148973 0xf02630c3b518c1 0x1e2c3e04cf7807a 0xaea67cc60b072e) (w 0xafa67dc32d035a 0x1c9c5f38cfd835e 0x175267fc76b0ece 0x3a680c433085e)))) (q (q (q (w 0x2f2681c0750102 0xdaa682c0bf0036 0x6dc164424f849e 0x34262bf84da9a0f) (w 0x19b437386230bad 0x1aba685c6b10d1a 0x11341ec4d0d8606 0x101a2eec5dd1a1f)) (q (w 0x1a2a688c5530a9a 0x1c945104d1389ea 0x345623585989443 0x6c0504d1782d2) (w 0x276268cc0bd017e 0xcbc1b24d1b82ca 0x347e07b82ce9a3b 0x2840604d21833e))) (q (q (w 0x11dc2dc4d23811a 0x349e37e868a9a4b 0x3a694c6f10d15 0x3940a24d2b80f6) (w 0xc6457a4d2d810e 0x2d1257ac6f911a6 0x167c4bd4d2f8e0a 0x34c638086ba92f7)) (q (w 0x130a699c5071a4d 0x340494d358aaa 0x2c8c09f814301e6 0x81e103827a9a6f) (w 0x1b0a3d8c3490f61 0x2f2a103c38b040e 0x2cb418a8ba519ba 0x34e631d8b90965b)))))) (q (q (q (q (q (w 0x137c2bc804307b1 0x141c6944d3b89ba 0x34f6379868a9a53 0x34fe16680410281) (w 0x1af26a0c11509b9 0x186c3614d438c36 0x1ec637787b09a8b 0x2cb26a3c6ef14d9)) (q (w 0x1fc0a24b2d8e06 0x352e37f868a9a93 0x353608a897f09bd 0x13746a7c44b07b1) (w 0x12ac6a9c4df1aa3 0x189c1da85d49aab 0x356631286d29aaf 0x2d8c6adc8d30709))) (q (q (w 0x1cc08981429abb 0x4fc01f81449abf 0x5141be82b09ac3 0xf0a6b1c021005a) (w 0x1a5c4ac4d65886e 0x1b4c36884370c5a 0x2c144624d67899a 0x3dc167819f1ad3)) (q (w 0x13026b5c8df064e 0x171435e4d6d8b92 0x2db611d8b6c9adf 0x137a6b8c0eb1559) (w 0xe842614d738946 0xa2c5ce88ca9aeb 0x35de02581c6973b 0x1b325f0c6ff17c1)))) (q (q (q (w 0x3fc3954d798c56 0xffc5d48d7b81f6 0x10e42204d7d8f3a 0x110631583b30873) (w 0x12ea6bfc7510f39 0x2db44fb4d818946 0x360e1a686e50dc6 0x210a4eac31913a9)) (q (w 0x1bcc3714d85923a 0x2a3627b8a8c9b0f 0x2c926c4c4f71ae9 0xd0c4b74b2580ce) (w 0x15543614d8b944e 0x2b660338ad89b1b 0x35ca5e6c1771799 0x31641b54d8f8232))) (q (q (w 0x12242dc4d91860e 0x145c258448989da 0x1c0c4a94d938a22 0x365e2e086869b2b) (w 0x366625d802b0979 0x29f26cdc15f0b35 0x367615882ab051e 0x49a6cfc15f024d)) (q (w 0x36742604da182d6 0x283650686ce9b47 0x1b926d2c5671a35 0x13ec4874da78c82) (w 0x36ae0c982b09b53 0x1b926d6c63b0dbd 0x36c631f8daf8afa 0x186c34d831d0d79))))) (q (q (q (q (w 0x36d63a881869b67 0x16e26dbc6190d81 0x112c26f4db988fa 0x5d409f4dbb89ba) (w 0x13a426e4dbd8a0e 0x370630c86c29b7f 0x1ba45f14dc38aae 0x12f420f84be9b8b)) (q (w 0x326664c84bc9b8f 0xda26e4c3cf11b5 0x1a3c4a04dcb84a6 0x90419383889b9b) (w 0x374619788e49b9f 0x13726e9c5530985 0x13826eac4db009a 0x13a46ea4dd787a2))) (q (q (w 0x12c26f4dd98946 0x23cc2e18d349bb7 0x377e033812a9bbb 0x33be36f8cef0dc5) (w 0x37324dec1a91379 0x9fc4804de18ace 0x128c273893a9bc7 0x379e17186be9bcb)) (q (w 0x1b0a6f4c67d1ba9 0x5d42da4b5596aa 0x5741b24deb8e0a 0x37be1ce83f69bdb) (w 0x35d26f8c625175d 0x12ac06e4d7581d2 0x37ce08780df051e 0x19aa663c60f198d)))) (q (q (q (w 0x44c6eb4df5845a 0x18826fbc5791baf 0x129c4cb4df98426 0x26062ba89809bf7) (w 0xd8a6fec70512c5 0x1a842944dff865e 0x111c3724e018aee 0x37540074e03888a)) (q (w 0x381e33e86ba9c0b 0x382620b841b0976 0x2822705c08707ed 0xcbc15e4e0d860e) (w 0x3752708c27f1c1f 0x9543314e138952 0x24d625589349c2b 0xfda70bc16506c9))) (q (q (w 0x44c270807b088a 0x268e07389a29c33 0x19aa70dc3d909b5 0x13fc6ba4e1d9c06) (w 0x3a427589649aeb 0x36061d08d8092cb 0x2bda70fc4a909b9 0x3846fd4e218d36)) (q (w 0x388e03d81429bf7 0x44469f4e258222 0x389e38089529a7f 0x1a6c30786eb0d75) (w 0x38ae0cf85d89c53 0x1a2a716c6e90d15 0xd241674e2f8a02 0x38ce2aa84ba9c63))))))) (q (q (q (q (q (q (w 0x38d62aa86ed11ed 0xab271bc1bd0599 0xac0a04e3981d2 0x10c6a64e3b8042) (w 0x100c2c24d4d8082 0x64c06f82ac9c7b 0x390604781429c7f 0x672721c75b0369)) (q (w 0x64c4e7420b8416 0x391e47882be9c8b 0x138426e83d50905 0x392e11886509c93) (w 0x39360c9828d0551 0x25624a4c2611291 0x275a727c333066a 0x88c0d849d78d3e))) (q (q (w 0xfa2728c5d50bb2 0x181423286ad0822 0x39560b587f89ca7 0x1cb272bc53b1485) (w 0x1832396c4a701c6 0x12a44c04e598606 0x120420349818a9e 0xd345364e5b88ee)) (q (w 0x40447882bc9cbb 0x84417081f09cbf 0x782108c6bf0d76 0x78200dc0250036) (w 0xa62730c029003a 0x12a468447c98f92 0x264634789909a13 0x1c7a731c30d0d61)))) (q (q (q (w 0xa7c13f82830032 0x13c42704e658532 0x18742e54e67822a 0x41460e81869cd3) (w 0x1dac3b387270ea2 0x39b60ff86b29cd7 0x39be11e84550c9d 0x39b61868e6d052d)) (q (w 0x41415f803d09a1 0x39ce21783c29ce3 0x341a4a2c7771289 0x14ac4d24e75868e) (w 0x256e08c895a9cef 0x399a47fc4e711fd 0x64c6344e798af6 0x6ec06a811c9cf7))) (q (q (w 0x39fe0b980be9cfb 0x4b249bc937099d 0x35340a14e8180ca 0x3a1634282ac9d07) (w 0x3a1e25184e7132d 0x36aa744c63b14d9 0xbc43604e8b81d2 0x19941b5852b0c06)) (q (w 0x964237816d0b36 0x3a3e20983e89d1b 0x188c748c55f0dc9 0x3a5633e84e29d27) (w 0x157c56e4e978dce 0x3a6e18c88d29d33 0x3a7634785670d99 0x138a74fc5430b35))))) (q (q (q (q (w 0x129c6594ea181ee 0x39361898e4c9967 0x2982751c15b0259 0x234c5874ea582b2) (w 0x2c3e6ae8b63147e 0x19725b1c0790275 0xe842604d5d8c46 0x3aa60808e469d4f)) (q (w 0x892755c78307fd 0x1c0447442258a0a 0x4ec047850a9d5b 0x14e46134eaf827e) (w 0x3ace3758b409d63 0x16ea75ac6411749 0x1a5433c4eb7888a 0x27be2b389ee9d73))) (q (q (w 0x31fc217866f13a1 0x3af61a48d469d77 0x1a0c2698b21126d 0x159c16782c901ee) (w 0x3b0604281449d7f 0x2d5249ac10f1269 0x330c2ec4b558aae 0x5cc24585b89d87)) (q (w 0x128c2728ba09d8b 0x3b2634686e29d8f 0x3b2e0a18377059d 0x36fa6fcc4291bf1) (w 0x1bbc6d94dbf8946 0x3a263758e889b67 0x37ea6c0c4e71b01 0x13cc49a4dfb89fe)))) (q (q (q (w 0x382620c8e08926b 0x1f5a475c55111d5 0x346aa47d78d36 0x305e34d8c169aab) (w 0x25a2489cc731225 0xac6b149698dde 0x2c3e37b8b0e9ac7 0x2f3264dc6f71935)) (q (w 0x7ec72c4bcd8e0a 0x11062b684409cb3 0x124e24a84010925 0x3c6078800b01e9) (w 0x305a07ac28f1c7d 0x151465044958dd2 0x32862b388c4982f 0x31a2220c45d0881))) (q (q (w 0x14e41ff4e3f8316 0x19f46b64ecd8a5a 0x31b635f86c318da 0x270657d89c11005) (w 0x19e26b6c2d50ecd 0x1540ea4ecf8f3e 0x1bb44df4ed18356 0x3b5608088ce9da7)) (q (w 0x1f6276bc4210d85 0x1ac0944ed981c6 0x134276ec1011db7 0xedc76fc4a101f6) (w 0x9763b9825c9dc3 0x1dce16a82d70575 0x86c51cca390bad 0xedc2ea4ee3843a)))))) (q (q (q (q (q (w 0xfa424b8bce9dcb 0x4040944bcf899a 0x3ba634d86869dcf 0x3bae30a831f0d85) (w 0x6c2776c6730961 0x3ec2674eef806a 0x3400480f29de3 0x3bd61de89c29de7)) (q (w 0x3bde3bb87ab0ae1 0xafa77cc4a909c5 0x12ba77dc103050e 0x62277ec545143e) (w 0x1d340c44eff83ea 0x35260728d489e03 0x3c0e08780df027d 0x3c1627d81750289))) (q (q (w 0x37e2783c23703c1 0xeb42e5802f0bee 0x6441588b4f0636 0x2082784c0e9010a) (w 0x64c0f04f0b9552 0x3d607a800e9e1b 0x6e407a4f0f80f2 0x28fc7848f0f1e1a)) (q (w 0x3d674583131292 0x178a745c1630fb9 0x11ac4424ae795ce 0x3adc2da4f0988de) (w 0x3c3637489be9d6f 0x12c425a839317b1 0x138a787c6ab0c0a 0x88c3314f118af6)))) (q (q (q (w 0x19bc6bc4f138432 0x3c5e2728e329e2b 0x197433181f917f1 0x93e0b3824e9e33) (w 0xaf415d80390211 0x12c02784e09e37 0xfc02184e09e3b 0x3c861e58aee9e3f)) (q (w 0x3c8e34a856b0d99 0xf0a792c8ef0d9d 0x15b44ac4f278f2e 0xa0414c4f298ad6) (w 0x121c23e84069e57 0x3cbe30d86ba9e5b 0x3cc62cc840d0b29 0x2282799c51d0b05))) (q (q (w 0x201a79ac80f09d6 0x3cd679a84e90a02 0x3cde44684f51009 0x3ce6393875f0365) (w 0x3cda79dc51d0b09 0x21fa79ac6891e6a 0x17e44414f3788d2 0x1cbe38d872e9e7b)) (q (w 0x3cfe3b3875b0361 0x349a7a0c56d0da5 0x11a43314f4389de 0xdac1948ca89e8b) (w 0xecc1f44f4786ca 0x59466d4f4988b6 0xafc33a85d69e97 0x234a7a7c1a91e9b))))) (q (q (q (q (w 0xcd44e94f519b66 0x45c26e4f53835a 0x107c76b4f558956 0x1b0c34e855a9daf) (w 0x3ad46a34f578d7a 0x3d6633f86ba9d6b 0x2e7e4068b9f1005 0x3d6e0ba84f10b75)) (q (w 0x3d7634281150595 0x2da7afc1151535 0x3d8603f8be5012e 0x18ac36684310cb9) (w 0x15b41d984cc9ec7 0x7ac0f783209ecb 0x7a60f48cae9ecf 0x32be2b285610f39))) (q (q (w 0x277a7b4c21d0c69 0x277e1678a25036e 0x2ab27b5c5491501 0xd343734f6d81ca) (w 0x3dc6109809e9edf 0x130a7b9c38f1385 0xe8c0738f7589fe 0x130c00e83f69eef)) (q (w 0x67c58f4f798746 0x9fc08082bc9ef7 0x3dfe0cf85e29efb 0x2d1a7c0cf0b1199) (w 0x2bfc2f14f838d0a 0x1e743c983c29f0b 0x3e263cd879c9f0f 0x5127c5c1150599)))) (q (q (q (w 0x274a7c6c143019a 0x14f42cd4f8f8352 0x166a7c9c1631f23 0x30f42384f9582c6) (w 0x330e66185da9f2f 0x3b927ccc60712b1 0x6a40eb4f9b8cea 0xb246bb82ca9f3b)) (q (w 0x3e7e36582c09aef 0x21c7d0c0e71e09 0x3e9607381449f47 0xa7a7d3c3b707d1) (w 0x3c9a7d4c9db0032 0x19dc50b4f278e56 0x128433c4fab857e 0x3ebe3cd86789f5b))) (q (q (w 0x2c2a7d8c103099d 0x3840a04b0b8096 0x4540a14fb3821e 0xac067800e9f6b) (w 0x159c08089ba819f 0x3ede21889c29377 0x285a7dcca590575 0x3c5a7ddc101181a)) (q (w 0x128c6cc4f178946 0x25fc26e4fbd8aaa 0x1d640fd87629f7f 0x3f0e26582c09f83) (w 0x27127e2c8d51189 0xda27e3c2810506 0x315c4d64fc982d6 0x1cac3cb4fcb8352))))))))) (q (q (q (q (q (q (q (q (w 0x1c744a34fcd8782 0x3f3e0c281d8928f 0x3f4619380f705a1 0x1ba6b4c3b71ad1) (w 0x414597472f8e5e 0x14cc3564b2f877e 0x315c15d4fd38d22 0x4541674c578352)) (q (w 0x3f5e2af8fb89fab 0x7627ecc1a90581 0xc9c68f4fdb80d6 0x3f2c7e18fb89a3f) (w 0x376a7e1c1a9065e 0x13c1ec4ddb809e 0x3f7e31489589fbb 0x282a7f0c68f0d5d))) (q (q (w 0xcbc6f84fe38ace 0x280e50184da9fcb 0x2a1a5c6c1a91719 0x1cc0a14a8788d2) (w 0x3fa624b84b09fcf 0x172a7f5c04907b1 0x2f9c3b34fed82fe 0x676014819c9fdf)) (q (w 0xa5a7f8c0f9024d 0x310461d4ff38502 0x15a431886cc9883 0x1cac3c683989feb) (w 0x3fe62b589c29fef 0x11d27fdc28317ed 0x10442cd4c3d987a 0x325a7fec46307e2)))) (q (q (q (w 0x3c542664fff8656 0x67c1645001885e 0x40160328470a007 0x75a803c06b07e1) (w 0x69c3905009843e 0x9541b1500b8ece 0x1ab2807c327201b 0x2fb2808c6910a22)) (q (w 0x404e2ca85990a5e 0x405634982fb0d5d 0x256280bc62d0ecd 0x9441b1501983ee) (w 0x7e432e501b860e 0x297280fc663203b 0x5439550218a86 0x408e09680fb01fe))) (q (q (w 0x166a812c2490ed5 0xd47d550278a72 0x1d627d5c101006e 0xc9c1b250298ec6) (w 0x40b61278070a057 0x1814356840d0cb9 0x40a681481b2a05f 0x40c6198832b0ed5)) (q (w 0x3bf2819cb1111c9 0x8426150358932 0x40e621b83fea06f 0x175a81dc25314ad) (w 0x189456e903d8cda 0x41060d48d68a07f 0x1d9a821c1050e41 0x6bc5974db59b6a))))) (q (q (q (q (w 0x87c11385d6965f 0x411e0738140a08b 0xfda824c3930969 0x804332504b88b2) (w 0x39062798e40a09b 0x27aa827c68509c5 0x252a828c9010cee 0x3fc0945053830e)) (q (w 0xf40eb505580aa 0x1dda82bc3c3006e 0x10c433150598a6a 0xc14818505b8876) (w 0x640ec505d86d6 0x4186082872aa0bf 0x19e2831c6ed17c5 0x10dc58b50658a2a))) (q (q (w 0x41a62b684cd20cf 0x1332835c15d0259 0x3da464b506d9ce6 0x329a837d0310ada) (w 0x232c43450718a66 0x206c18d833f121a 0x41d616d8288a0e7 0x7540ec82190369)) (q (w 0x31a401480eea0ef 0x154094507998c6 0x134407b9072a0f7 0x75283ec4350ada) (w 0x308c369507f807a 0xa22611cecd0d9a 0x19e4840c18903ca 0x1d643a9851520ee)))) (q (q (q (w 0x1e7c03583b31afa 0x35ec38c871d0e4e 0x133407f80fb0202 0x250c41150838822) (w 0x421e0ae8c5ea10b 0x420a844c3b70e32 0x133414a9089210e 0x104407f80fb0932)) (q (w 0x422634986aea10f 0x12c425990871035 0x6d2843c8cf0932 0x3bfc0c481d703c6) (w 0xd041b0508ba0ee 0x6240f281e303f6 0x1c1441143419dfe 0x423618d838b06c3))) (q (q (w 0x247441683571846 0x14f48464c238a56 0x174c1208c22a11f 0x7540ec8159034a) (w 0x1c6400a801918be 0x3ec08083b7077a 0x104426688cf01fe 0x308e24c84b10966)) (q (w 0x7640ac8241211d 0x420c00a801918be 0x12cc46782951846 0x41da611c4990962) (w 0x2b0441550838ec2 0x308e8438c23211f 0x1c6463e843107fd 0x421e26580fb1af6)))))) (q (q (q (q (q (w 0x421c62f815d1035 0x12cc6c990550822 0x424661184990962 0x424456d908d1055) (w 0x7640ac858d0482 0x421c00a801918be 0x104482a8c231b26 0x424624c84b10966)) (q (w 0x10d4035805f13b5 0x104484884d10252 0x126425884b31b26 0x174c3674c239846) (w 0xcbc36750918d2e 0x1ece3d98678a127 0x1c9c3ac87532115 0x3bfc0eb50958e3a))) (q (q (w 0x35743724eff83aa 0x541f187189abb 0x541f189daa12f 0x42662688129086a) (w 0x4262611cc231029 0x12cc20888cf1b26 0xb0284dc4990962 0xda284ecf250ba6)) (q (w 0x41766388ca920ba 0x13341d985351af9 0x3fc07d87190932 0x12c42598411119e) (w 0x55414f509f8932 0x428e1138336a143 0x41da852d0a1102d 0x10dc4ac50a78ba6)))) (q (q (q (w 0xef44ac50a9962e 0x12cc00c90a4a157 0x126484f8c5f0962 0x421c84c509f9846) (w 0x12cc2088d9320aa 0x421e84f84990962 0x205a84cc7270511 0x175483b4c239846)) (q (w 0x25643b1843b0eb2 0x7dc0ea81d90432 0xa6c14f86750502 0x6426581d91846) (w 0x364c77381290822 0x402f84b10966 0x308e24c909f210e 0xffc78c8761214d))) (q (q (w 0xecc1ff508783aa 0x3fc07d8d7b0e32 0x1b4c28a9038a13f 0x40e639390310da2) (w 0x42965aa860f091d 0x2c5c46682272151 0x308e6118814a14f 0x22f2854c7010449)) (q (w 0x17b441250ad8e02 0x70c06f800ea15f 0x42ce2f688bca163 0x31141668bd72161) (w 0x173c33c50b18516 0xff428a8f230786 0x422c0b0806ea16b 0x42d44ed83bd20ba))))) (q (q (q (q (w 0x1d5c3c787550e66 0x31c3c3878d0f16 0xec2088719072e 0x1d6c845505d899a) (w 0x42de3b4879d0e9a 0x1d8439581032115 0xf8c1db83ff0eaa 0x15dc20350b98766)) (q (w 0x19e415b8efea177 0x1d343b0908aa17b 0x19e485fc5bf0f3e 0x417406383e3076e) (w 0x133401d89410e3e 0x1c64081905ca183 0x42e4266803b0822 0xec20890c10a2a))) (q (q (w 0x1264467881b099a 0x42e614582cca0bb 0x17a443950c1833e 0x21ac86088590352) (w 0x42aa860c0f71092 0x1d9c3b281b5216a 0x1b4a3b2c7630eb2 0x1d941978fc31aca)) (q (w 0x31c41258ca90f2a 0x7640ea82192182 0xc1c980150032 0x133401d841120ba) (w 0x276a3b2c8cf0932 0x359620883bd0a6a 0x1a641a081e71811 0x1bc33c825302c2)))) (q (q (q (w 0xf0c84587a107fa 0x1e2c06384991aca 0x1dec01d87190206 0x1d543c3878f0eae) (w 0x10441cb878d0e66 0x19e428a90b680df 0xd0684a80c7217e 0x1e7c3a985152179)) (q (w 0x1cac39383ff0e67 0xf8c1db83410206 0x126440d806f0766 0x1e7a037c03b0822) (w 0x30260ea85d12106 0x41dc3af8729020d 0xec29a8945077a 0x19e43ca87a0928b))) (q (q (w 0xff61fe85150786 0x22dc6b2d0b31115 0x1bb44748826a0bb 0x42bc45d508384aa) (w 0x1a6c84150959112 0x417612a905d212a 0x417444085e9114d 0x75440d89450352)) (q (w 0xe4c00a801903b2 0x14ac467806f0006 0x1d9424c84cd0822 0x6a44e5871880df) (w 0x270a3b2d097076e 0x1ba4a2c3930766 0x126425884b31582 0x174477f406f9846))))))) (q (q (q (q (q (q (w 0x14543c686790eaa 0x1c644ed8397018e 0x219a4e5c03b0822 0xe2c18d8a3f0456) (w 0x1c1438688baa0bb 0x365282ec17520ba 0x417445688a90636 0x421c12b84709b2b)) (q (w 0x42a4429505d83b2 0x213c425885512ee 0x1e9482e8d959b2a 0x9042e98f230ed2) (w 0x272c00c81d903aa 0xec208852b01ee 0xef41db8357119e 0x3c8a3d2c499099a))) (q (q (w 0x31c28a86790b9e 0x1e9400a909713b6 0xec20883b7077a 0x14564678499099a) (w 0x1e343ab87552115 0x19723d2c3970f0e 0x10dc6ca824d0c1a 0x1edc3ca83c31ce6)) (q (w 0x41dc12087590ebe 0xd5c3d2801903b2 0xe4c1d983408f4b 0x14ac07b84990f4a) (w 0x229a1a0c03b0822 0x37f418d88612162 0x19e434688171056 0xe5c06387870b7e)))) (q (q (q (w 0xd0400a83e3212e 0x104429580f70a2a 0x233c24c84cd0076 0x3e1c21b8f408683) (w 0x75415c82b707fa 0x1d9484b87190032 0xff6208803b0206 0x251439587270e65)) (q (w 0x1d9484b84990726 0x1456208803b0206 0xff22dfc24d1acd 0x126426683410a2a) (w 0x41cc40b4341919e 0xd5c29580f71056 0xc6c382838a87fb 0x1d960ba882b0e67))) (q (q (w 0x1d94456891d115d 0x640ec8241102e 0x40c28a90970e32 0x1044295834107fa) (w 0x233c24c84cd0076 0xe2c74d83888683 0x1bc560834087fb 0x12c42598c230ff2)) (q (w 0x1cac81c406f8932 0xef40d289588683 0x1d9672187668a2b 0x41a16cc2d90cf1) (w 0x3b344ed87450006 0x417a3d2c52d0822 0xd2416547b7802a 0x12c429e806e9397))))) (q (q (q (q (w 0x2e046ac406f8932 0x27741c24d67a07e 0x323c16549dd8d7e 0x2b8c1654d958d1a) (w 0x3d0685c88669c87 0x2b9a81cc1730fb9 0x23344154ae78b82 0x10bc21b865ca0bf)) (q (w 0x133401d871ea0e7 0x1fe2841c8cf0932 0x5d439950879846 0x60417f829ea12b) (w 0x7641ac8a58a157 0x5400c829b053e 0x12cc85584110682 0x6040fb829ea15f))) (q (q (w 0x10dc34a83fea163 0x762859c6d30da2 0x3c8c4ed50b583f2 0x42de1db83bd0c4a) (w 0x420c14189011035 0x2514199897ca17b 0x252c0c0871911c2 0x133401d827f0206)) (q (w 0x12c42598411119e 0x42f685e897d8932 0x21d43ad8add20ed 0x7dc10c8e270ece) (w 0x21c4338828105e2 0xa6c14f81d903aa 0x61400a90af1296 0x12cc29590bd0006)))) (q (q (q (w 0x1264266803b0962 0x183c33550af919e 0x308c857806ea17b 0x252c0c2897ca15f) (w 0x219433f8e4292fb 0x1b0c713861b0d7e 0x1e6c6b650bf8e0a 0x1a3433c8ab10da2)) (q (w 0xbc485f90b70d7e 0xa0c14d82990302 0x133446780f72106 0x12cc208852b0e0a) (w 0x6d26b6c4990962 0x1d8c85f875915ba 0xa0417881f70432 0xa7c0ec81d50ce2))) (q (q (w 0x35b40c280150536 0x233c266803b01ee 0x1264258852b0966 0xedc83b4d6d92fa) (w 0x60447050bf87c6 0x308c6b650c184fe 0x35b6411806f215e 0x20ac29982fb214d)) (q (w 0x104426682830532 0x429e24c84b10966 0x1d6c83b85350a29 0x145610c90b10ece) (w 0xa6c0ea81d90502 0x133401d8185002a 0x12c42598411119e 0x60485350af8932)))))) (q (q (q (q (q (w 0x42bc84182830536 0x308c6b6806f12fa 0x1a5c16a86d092fb 0x25f654a897c9adb) (w 0x2446434891110c9 0x9140eb82230cc1 0x420e85f87188cc3 0x61438c85351289)) (q (w 0x1d6484150a78822 0x12c425984110e3a 0x233c24c84cd0076 0x75428a81d8a107) (w 0xa6c1409083002a 0x12c42598411214e 0x233c24c84cd0076 0xecc1db8f888a2b))) (q (q (w 0x420c3cc87b2a107 0x1e8433c47b38766 0x1e2c1de8699214f 0x1ecc1cb89db0f0e) (w 0xa6456d853505f2 0x104428a80030506 0x126426684b10966 0x1d9a28ac97d00de)) (q (w 0x183234cc24d048a 0x14cc3ce497d882a 0xbec7f950af8a8a 0x21d42fa886a9fe7) (w 0xa2c5c782aaa163 0x25143d09064a187 0x9fc25884b30822 0x1c62832c3b70932)))) (q (q (q (w 0x431625884b30822 0x4312863c1851295 0x431c393849920ca 0x1aca864c103020a) (w 0xb7c33c50cb8826 0x19c435650cd8576 0x1334864806ea19f 0x1be24c8515119e)) (q (w 0xa0c3d982d90531 0xb6624c9083128a 0x145638c90971f9d 0x219430d834d17c5) (w 0x1c6634d88e90d76 0x1ece37686eb1151 0xb627e7c2811951 0x1bac41342d98772))) (q (q (w 0x157c41587192193 0x3f3c14d50d18a56 0xc00081850a2a 0x12c216cc2d913b6) (w 0x2eea28ac49921a2 0x1c0455ac2f1156a 0x254a868c60f1c4e 0x3fb255ac60f156a)) (q (w 0xa0c360829b0cf6 0x14ac732810705e2 0xfbc1cb4fed871a 0x132c7f680010066) (w 0xb642684fed8822 0x1e6439f87891fda 0x22bc2b2858b195e 0x230c45e860f21a2))))) (q (q (q (q (w 0x14ac208838d0a2a 0x126425884b31b26 0xe3c1dc894485b3 0x1bc61182d88a2b) (w 0x251601b907e85b3 0x312e3758c4b1049 0x134401c803303a9 0x3f3c1b14945928a)) (q (w 0x1e6481883011202 0x12cc85584111f9f 0x1bc2b5856d0962 0x22f216cc49905b2) (w 0x20aa7f6c8bb0e32 0x14ac1c68fed156a 0x157c24c84b10966 0x1c0c438507f98e6))) (q (q (w 0x209c55a90d18e02 0x12cc295838d1056 0x126483f85670962 0x15c216cc06f05b2) (w 0x19943d5858b1f9e 0x42ac2088bf90eee 0x416c25884b31b26 0x941054fcf84aa)) (q (w 0x12647e740258b96 0x307a105c2d900de 0x27142eb4fcf8692 0xcfc60f882ca0ff) (w 0x307e415855f1036 0x206c3778705115d 0x1bbc3768870a1a7 0x435e377881aa1ab)))) (q (q (q (w 0x307c03750d99e16 0x1641f74c1f8416 0xa0c395851521b7 0x1b1c312879b0cf2) (w 0x24f422c83931e32 0x12644118deb0b6e 0x15ac3ce83ff0abe 0x1fe42b387390ada)) (q (w 0xc2c14f50dd9036 0xd8440d50df8302 0x12cc295841121ba 0x82c61184990962) (w 0xb6460f806f0ace 0x40c065420b9056 0x10ec2ed87a08197 0x41941ff81a10cf2))) (q (q (w 0x1cac8608e6b0f46 0x32c0038727218a 0x39c486382f902a6 0x104413f82991b26) (w 0x60424c84b10966 0x40c26842d99296 0x3e3c36585da86c3 0x1b2476747a38352)) (q (w 0xafc15e81a9183f 0x82c16c806e9cd7 0xb661a486e28417 0x3b3e1dc805907d9) (w 0x82e24c8adb0415 0x13445b383e32115 0x41961cb872b018e 0x41c2b8909109a1)))))))) (q (q (q (q (q (q (q (w 0x41dc3bb87ab0e7a 0x42460ea87990ebe 0x2d42e98f1904bd 0x163405184d106ca) (w 0xb5c84887a50b16 0x76483b81e503ce 0x5c144907503aa 0xc00c8393002a)) (q (w 0x1d7c3ba878720ca 0x1e643b483ff0ea6 0x12c425984111b26 0x1d7483b40178932) (w 0x1c7c3a08019002a 0x13442ea80c7020e 0x19d400b84350876 0x420200bc4990966))) (q (q (w 0x10c486d40a38ea6 0x1e2c3cc8397086a 0x1400089450146 0x12cc6c98411002e) (w 0x1bc61184990962 0x104477b40178416 0x23a45b988688147 0x2d638c8fed1dd6)) (q (w 0x2d43d990ad115d 0x205c41580f71c2a 0x10d4218843b09a2 0x28e295855f0146) (w 0x1aec5dd8f6713ad 0x2a7a05ac9070d86 0x2eec0bf8b73217e 0xe343078eeb11d2)))) (q (q (q (w 0x206429588270513 0xd5c1c6852b016a 0x1dd63808826816b 0x1e643af80b513b5) (w 0x40c464b40b58822 0x13441258ca90ba6 0x41c83b81d903aa 0x1d7c0018019002a)) (q (w 0x2d43ba8822920f 0x1ddc39e89070416 0x1bc2b684990f32 0x429a05ac4111846) (w 0x762363c6c70c4a 0x197c1f38bf903fe 0x1e6412a86c71c2a 0x1dd405a882a8eeb))) (q (q (w 0x1ddc39e890713b6 0x308c051856d0f32 0x1bc6c980170416 0x126425884b30822) (w 0x2d63c587528147 0xfbc77f8775872e 0x10c426880330072 0x1342483c001086a)) (q (w 0xee402c8eff0072 0x241c3cc89db0ea6 0xa2443a49078002 0xe146c5838a8513) (w 0xa2418d90790e72 0x216418d8e268513 0x21d24a2c86110ca 0xa2486888a90e0a))))) (q (q (q (q (w 0x55a144c817128a 0xcdc0f282d5012a 0x694062866d0d9e 0x3bfc26885d502de) (w 0xf9c1f0846d2116 0x30c14486c71e32 0x1d4c256872b13b6 0x1d2c3cc87810ebe)) (q (w 0x1eac2b887690e6a 0x104448383ff0eee 0x12cc6c984b10a56 0x1ce440440c58932) (w 0x19e4346908d1bfa 0x417460490b1102e 0x41c0ec84d10482 0xc00c8393002a))) (q (q (w 0x1ddc3d3873d018a 0x12c42958411120e 0x20ac24c84b31b26 0x12c420889070146) (w 0x82c00b84b31b26 0x5e24c8c2300de 0x5c40b907d1055 0x14ac20889070146)) (q (w 0x126425884b31b26 0x5e54a820b00de 0x2ab4526898b170d 0x204443388c30516) (w 0x1a6c16c40a390aa 0x31642b88471092 0x3120b7c1650b35 0x31642b88490dde)))) (q (q (q (w 0x3b4a144c6c90cf1 0x22c439ac9c90c8e 0x1d2e34d86bf11d2 0x1ecc3a588e91151) (w 0x179445e474b8d36 0x416a3a5c74b116e 0x10ec584874b04aa 0x1d2e77b855f086a)) (q (w 0x32a23d9c10317fd 0x764125825520de 0x1f2c3958019002a 0x15b4483879907fe) (w 0x1d2c1978fc30f66 0x250c39a88728e97 0x21c239ac82d123a 0x2c2439a88af123a))) (q (q (w 0x157c77b84350876 0xa1c14487b28e6b 0x1f2e4b18b7a8513 0x7541e182b709a1) (w 0x1cac00c8393002a 0x12643d082890cf2 0x540ea42b78ada 0x215677d872b0032)) (q (w 0x2034454909510e9 0x90412687cb21a2 0x3ca400c801503b2 0xa2434686970e56) (w 0x6840d487a1056e 0x1ddc1ff879110aa 0x15b424c89070f32 0x364c40b874b0e6a)))))) (q (q (q (q (q (w 0x12c425984110a56 0x2d12144c82b0932 0x204c457887b02ea 0x2bd41c242b7a1a6) (w 0x954332473582ea 0x19d463286e48e97 0x6a458485d90c46 0x241e2a784068f97)) (q (w 0xa2400b49458aae 0x5e611806f0416 0x205a037c2b710ad 0x1a9c00b420b923a) (w 0xa1486640178396 0x5e54a80168513 0x199215ac2b50cf1 0xade32e8639048a))) (q (q (w 0x35da4ebc7390ff1 0x2a7e145834916ba 0xe0257ac70d16b5 0x5c8474b738482) (w 0x2dee196876a802f 0x2eba5ffc03303ad 0x1ffa604c223043e 0x393c77b4fed98aa)) (q (w 0x1bb44918d82a0bb 0x9fc73850658516 0x9ac51f8d5a9ce3 0x234a1fec3fd04c2) (w 0x356e1c2838b04d6 0x2eca837c0171029 0xa344a45075869a 0xc6c15882ab12d2)))) (q (q (q (w 0x41f618a894892d3 0xe2221fcc9b087d 0xc7418a88d31292 0x10fa64dc6ef1ab6) (w 0x252221fc31b0dde 0x422e39990819c9a 0xe2c1c283431291 0x2e944a48bcaa11b)) (q (w 0xb225e5d08d062a 0x7c414882ef1cfa 0x31747284e7d93be 0x42463388296a11f) (w 0x1daa853c5d10365 0x1ac2856c2f305fe 0x8446ae50b1a122 0x1aec7b384590c06))) (q (q (w 0x1bb434d89430b6e 0x312e6258826a17f 0x289a866c40b17f1 0x28643fc50db8326) (w 0x20642a38ef7086a 0x286654a88f90a22 0x2d4286ec6f907f9 0x20ac3768943062e)) (q (w 0x20ca870c17516a3 0x247440d4d859b0a 0x438c86e8878a1c7 0x2d426c2c0171b0a) (w 0x208c8708d8506ae 0x23e4295855f0a92 0x208a50cca19152a 0xd346834b51952a))))) (q (q (q (q (w 0x4196832882a9b0b 0x437604785050281 0x28645a88ac120c9 0x205c47c852b0abe) (w 0x1b8c1a782109433 0x259a832c69b0dda 0x3f3c40d49678222 0x438e40c882b21c3)) (q (w 0x1f2404a824714ad 0x1d1c0a3815703fa 0xa7c00c87210e6e 0x438c180815d1e56) (w 0x10d426880ff01f6 0x12643fc84b31dee 0x2d442c485110abe 0x23e42a385491432))) (q (q (w 0x91e2f58872812b 0xe24192826b13ed 0x1be41a4908d05b2 0x21e48328858864b) (w 0x23e42a4852b0abe 0x1cde04a8b5102ea 0x17541938bbf1895 0x1bb421a843b17c6)) (q (w 0x157c4158ef72072 0x240433a81590b12 0x2545a885110e6e 0x23e42a385491432) (w 0x216464d8866812b 0x20c47e788328e6f 0xc9443c47479086 0x5c3a3873720ca)))) (q (q (q (w 0x2d4414a852b0abe 0x25447c85491432 0x1bb485f8910864b 0x20923a3c35710ce) (w 0x13442ea80f71c6e 0x1d1c77b84350876 0x240413e867520de 0x15242a38095064a)) (q (w 0x1444295855f0932 0x162450c829511f2 0x429c33c409596a2 0xc2c0658a4e864b) (w 0xa64259801902a6 0x254738827f1296 0x23e400b84991432 0x3dc4674095905a))) (q (q (w 0x9841358e7c8197 0x412a0a9c3490706 0x3b543fc474780a6 0x9d475a83829223) (w 0x113436f4a198692 0x29b42288582977f 0xd344ef4c4b97c6 0x39f600c90c493bf)) (q (w 0x209a76ac53b1055 0xfe41cb504b9c52 0x4196722884e87f3 0x20aa853c9c90d7d) (w 0x152440c89df1246 0x208c84388cf01ee 0x2a5404a88f90a56 0x248e04a8911102e))))))) (q (q (q (q (q (q (w 0x42fe37686f51175 0xedc871c5eb1049 0x2dc410888caa1cb 0x233c34d86ed01ee) (w 0x439e00b88311086 0x2062051c1210145 0x208c05186ed2186 0x28e4918a951582)) (q (w 0x2f164338bc51e81 0x6e40f0822f16f1 0xa9c4e4800f00f2 0x37c0728bc51286) (w 0x439c46780f70146 0x23e4411852b0932 0x25454a89231582 0x207429a85148147))) (q (q (w 0x133440a84b30bfa 0x126405188cf0206 0x28e47c8095002e 0x14d424c85150965) (w 0x28e05188169247 0x2de600c85152189 0xa6414f84b30506 0xa6a5e2d0710932)) (q (w 0xb2a73ec4b31cfa 0x3d0607b881b067e 0x3d04491827d1cf9 0x1264258803b01f6) (w 0x1a6c18e8152a187 0x430c40088110df2 0x3dc262881913be 0x421c04a88cf1582)))) (q (q (q (w 0x126426680a316a2 0x54e04a8911012a 0x2f1601d83031789 0x430e2be857713d9) (w 0x2092873c5eb1169 0x188c0cf81bd0bae 0x9f41a68e5d05a2 0x439473e861b0cea)) (q (w 0x421c41586ed11ee 0x13345e2803b01ee 0x3ec24c84b10a56 0x54c3fc8819119e) (w 0x244404a80a316a2 0x9ac1c44153812a 0x1ec25e2c6f90692 0x20cc418884302ea))) (q (q (w 0x12c42958f2ea1d3 0x435406589df21d7 0x5d442c88790d36 0x32e00b90e90932) (w 0x21e434d90d521d5 0x233c07b89df178a 0x126487480cb0e6e 0x7ec52740cb802e)) (q (w 0x252c14c84b30032 0x9fc73888cf0206 0x5c24c8ac10196 0x2d440518a95012a) (w 0x121c20340cb82a6 0xa0c5bc829e82a7 0xec48083010a6a 0x133424c84b30962))))) (q (q (q (q (w 0x32c24c8095119e 0x2e9204ac82d0146 0x38da051d08d0456 0x9241b440cb8516) (w 0x96452b4737865a 0x2d4610f81b293bf 0x2de629990830cf1 0x22b25e2c8e31031)) (q (w 0x2f12841c86118c6 0x5644eb882b1cf6 0x208c845882aa11b 0x41bc54a8ac1211a) (w 0xc92846c8171036 0xaf415f86c9066a 0x19e42e787a0864b 0x1e8634786cd05b6))) (q (q (w 0x2cae18d8b2b12c5 0x6e60dc807903c1 0x12ba874c9c9144d 0x1e541ca83c31246) (w 0x1d643af87770e3a 0x174c111803d0366 0x12642688f250582 0x43ae1c984b29247)) (q (w 0x12ca7b9c3931ee5 0x1d643bb871d072a 0x10dc2e982230366 0x40c3698fb90d2a) (w 0xec00b832f1282 0x2544678499099a 0x41bc7228818872b 0x15ac00b8922a1db)))) (q (q (q (w 0x25419787b30ada 0x43be08087f89247 0x1fe40ae9023024d 0x15ac47c841107fe) (w 0x25424c84b30ada 0x18b43675023a11a 0x272411681e0a1e3 0x436c03c89670376)) (q (w 0x37c415800f0326 0xcc40d850f381ca 0x189433685db11ca 0x17ac43183b71ca2) (w 0x3c01885f710ca 0x39406f801721e6 0x2e0c182860c9ca3 0x32c12c882506ce))) (q (q (w 0x56481c8827064e 0x38942ff89670222 0x208c40e893d001e 0x2b04728881904b3) (w 0x10443cc875f0f82 0x37c07288f90966 0x159c846849921da 0x41bc04a856d0ad6)) (q (w 0x3dcc2594367a046 0xcbc3d9849912cf 0x408e082908d012a 0x41bc879c5fd1039) (w 0xd9c84689232046 0xd9e04a856b0ada 0x248e24c868f16f1 0x1d625bcd06510c1)))))) (q (q (q (q (q (w 0x3d945608e5120b2 0x126425988f90822 0x41bc84690ed012a 0x391486e885a9ca3) (w 0x1e925bcc0f716f2 0x3abc0ac8599085e 0x23e42598b790b12 0x3dc34484c5095a)) (q (w 0x233c24c84cd0076 0x3944837812106ce 0x20941de87688f4b 0x206406582590f76) (w 0x3dc04a85490a6a 0x10444678499099a 0x39447c84b31b4a 0x41bc72887a501be))) (q (q (w 0x254846849906ce 0x1ffc065880a84b3 0x2de624c84b28f4b 0x35ec84c879f1d71) (w 0x2de407d83930a2a 0x31c483783b70f4a 0x1264266803b01ee 0x2548468367119e)) (q (w 0x25d44e44da584b2 0x5483587f89ca3 0xc14816906a9d5f 0x1c741a0871f0e62) (w 0xd0624c84cd0076 0x10441a082591d5d 0xd9c4678da511f2 0x2de400b8095211a)))) (q (q (q (w 0x42dc2fa880c8683 0xc07d87a51006 0x133407b906f0682 0x369412c88cf0932) (w 0x25447c841106ce 0x42341b3839516f2 0x2d9c8714259902e 0xd9e0ff82968683)) (q (w 0x40c4367865706c5 0x1a3c18186af05da 0x1b3c7b48362872b 0x1c0423d85b68e3f) (w 0xfbc32f84748f4b 0xd8c01981610d96 0x7d40fe84d102ae 0x3dcc28a814703fe))) (q (q (w 0xa7c1418281030e 0x5c24c83011202 0x1ddc3d3856704b2 0xffc3aa87790e92) (w 0x2542b6856b0822 0x1c0443c41478726 0xc047d441fd8e1a 0x28c07b834088eb)) (q (w 0x51c40d87390e0a 0x152441585670932 0x30cc1b14147812a 0x37ac23a881a8683) (w 0x15244158147127a 0x157c12c852b0822 0x2542b6856b0ace 0x159c41188f916f2))))) (q (q (q (q (w 0xa0c4914147812a 0x51c40c44758a2a 0x7fc00c8186828f 0x1d2618186af053e) (w 0x4b2491c62d0cbd 0x35ec00a80192142 0x10441ff82592136 0x1fe404a856d0ad6)) (q (w 0x23e40a3893d96f2 0xcda0a3c017102a 0x1d443be87a10e92 0x14cc85787770f32) (w 0x12cc113868f206a 0x12642668b17086e 0x5c24c88cd0962 0x1d260a38259012a))) (q (q (w 0x427c3d0c3011cc9 0xe4c01d84110a6a 0x51c4678499099a 0xd6c14f4da584b2) (w 0x425c862812d0032 0xec208849901f6 0xec48087a114b2 0x133412c80951b4a)) (q (w 0x3abe0a388cf0932 0x14d40518d7d13ad 0xedc87382470e0a 0x162420883931eca) (w 0x28e24c84cd01ee 0x91e40e85ff104d 0x1a5c533c76314cd 0x1b343698c3503f2)))) (q (q (q (w 0x10bc21b90730cc6 0x14d41238d671f0e 0x133401d8eaf0146 0x25424c88cf01ee) (w 0x2de42088749028e 0x91e0c3829a8147 0x254a3a4c079001d 0x14f44114b79974a)) (q (w 0x1b4a051c8190146 0x10bc21b86631b9e 0x28e05188f89b9f 0x369624c8da50965) (w 0x40d4259853308e9 0x81a23ac4990d1e 0x2cb41158207974a 0x11d44218bcd0e0a))) (q (q (w 0x2546d2883302ea 0x3dc418908704b2 0x28c4678499099a 0x11d62958147002e) (w 0x308c12c87a10965 0x233c24c84cd0076 0x3e1a3d0c0a3028e 0x42a441f8d671b9e)) (q (w 0x2b6c29a88430e0a 0x20cc0ba84b30822 0x14ac23a88350f42 0x3dc4189087012a) (w 0x233c24c84cd0076 0x12c40a380170146 0x7ec0c341478932 0x51c4f5883a88eb)))))))))) (q (q (q (q (q (q (w 0x28e00b80a30932 0xc9415e8761183d 0x9fc24c84cb076e 0x1e8620683e8828f) (w 0x40c3958f7307fe 0x5c0a384d121d6 0x96405184991ce2 0x51e04a856d0ad6)) (q (w 0x1e5433c85d10785 0xafc15e875f0d92 0xc962b684cb064a 0xa6c20880191385) (w 0xc9426881030966 0x5c2b5856d028e 0x25424c8e7104fe 0x42ca00bc0a304b2))) (q (q (w 0x1cac3908767066a 0xa6c6b6801903f6 0x40c25984111cca 0x48400b89e1119e) (w 0x25424c8e7104fe 0x244200bc0a304b2 0x12c40518017127a 0x390c5b540178932)) (q (w 0x28fa04ac28b149a 0x5c41440a39cea 0x96629d8a92828f 0x334004811101dd) (w 0x24462fd8146864b 0x289a051c28b0145 0x9d4629493d8316 0x122c2dd4a938dee)))) (q (q (q (w 0x190c335448b8e02 0x39344a49094983f 0x314e0ae81269847 0x3b926d2c53b0961) (w 0x85c0f84dcf8c4a 0x39c62b388cc9ccb 0x1a4473ac6051f31 0x1b3a75cc6b11d5f)) (q (w 0x3c4c79c4f658446 0x1994219865e9ed3 0x3ea63228ed29f33 0x1094811c51d0ab5) (w 0x21c42868d3ca05b 0x4d46ad5035915e 0x101a6adc31b12d2 0xcc41a050598792))) (q (q (w 0xc0c5198d0c8683 0x41be1248922a0cb 0x3dca839c0570251 0x12645b350879aae) (w 0x426600c8bdea11b 0x297a84dcaff001d 0xedc5634a5f876e 0x14cc4ac509f8c4a)) (q (w 0xbc45f450a98a8a 0x42be10f8c2c97d3 0x16ea836d06d0b25 0x43416650b3890a) (w 0x3bd61df8ef4a16f 0x43762b5869515b9 0xa6414d82ff030d 0x439e3939030a1c7))))) (q (q (q (q (w 0x101a875c45907d1 0xca45bd461f8c3e 0x43b6242840696f7 0xe0a87ac013053d) (w 0x43de13a861515c6 0x16e287ccd33114d 0x297c41250fb8a0e 0x27861db89e0a1fb)) (q (w 0x41413f84991cf9 0x3f040d94e7d8206 0x3f060c290c08367 0x12642b38e7d099d) (w 0x43fe2fc8834a183 0x6a413f8e7d057d 0x133273ec5fb21fe 0x8b44b547a38f46))) (q (q (w 0x205287fc38b070a 0x126473e83b70f46 0x179c4534e7d8bf6 0x44046998b98a203) (w 0x14b428a84cca203 0x159c08184b10966 0x44042b388cf0932 0x22ac34545159cfa)) (q (w 0x9040ec452d8d12 0x1454860852c919f 0x1624498850c8a2b 0x3dc6b3452d895a) (w 0x1a242964931899e 0xfba296c4c51a96 0xedc4e085f3173e 0x20244558503179a)))) (q (q (q (w 0x1ffc6a58b990a5a 0x2072296c6890ff6 0x2e666a588ab8a12 0x39f654a85e721f1) (w 0x43062fd85150a5a 0x17e4442893110b5 0x159c46285670be6 0x430686085150932)) (q (w 0x14b48608d331045 0x21ca28ac5150bf6 0x14244358a5f0bce 0x200469988710d16) (w 0x3d4437145158a2a 0x234c28e8be28a5b 0x12544868db30ab6 0x2a544574a5f9a66))) (q (q (w 0x157c4624a959a66 0xc744698be31b67 0x39f42568a5f0932 0x14543fc8b99152a) (w 0x1b842288be28a2b 0x145440d4a958d36 0x2e6633f8d6e8a2b 0x14326b7c5f91039)) (q (w 0x2d145958d4b0b52 0x2e641554b2b8ffa 0x32844274b998562 0x179c5cc8e7d90a2) (w 0x215a860cd330932 0x21425ccd0c11732 0x215c42785e71942 0x34cc5cc884f8636)))))) (q (q (q (q (w 0x13142568b2b0932 0xa345664b2b87be 0x2b3656b81f10d3e 0x179c5668e7d10ad) (w 0x12641c2838b045a 0x352c6998135109e 0xc6c40b484f8932 0x2cac42787f89733)) (q (w 0x297a427c5151ade 0x213c3fc8b99095a 0x147467745158a2a 0x125435f855b080a) (w 0x2c2224ac5e70d36 0xedc34d86e10c46 0x299428a881a909f 0x297e0b48e808a2b))) (q (q (w 0x299634585f90a19 0x145409084c5095a 0x391a595c5890dfe 0x1d6c34c4ca18352) (w 0x4a273ed07703b2 0x9fc15f894b039a 0x2f3457d50c18202 0x4304462885a95f7)) (q (w 0x15ac7b950f98932 0x3ec1f690f90ada 0xedc0358b6701fe 0x17e4860886310b6) (w 0x20d287cc5e70932 0x20c408085f916ce 0x179c24c90f9107a 0x2094462881ca1f3)))) (q (w 0x2bec09451018932 0x20747b983eca207 0x440c07f80fb0996 0x2bec880856d0ad6) (w 0x131425685f90a1a 0x43e434585e70242 0x57dc8150dfe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,8120885333),(13,792726454290980997),(18,8707881124070914588813),(35,13825794191),(55,628950009975867557095984758808),(65,7969916788280344584325),(74,1144014922813980820),(81,869298644213735593),(90,2662693),(98,76472749255711228795732020),(101,1040432131384615062),(103,108312298430598),(120,116560313385109),(122,959372835650085017),(163,16643711061),(169,1013429776953229457),(183,53332488618049),(206,810742502202318997),(217,252558206272996199300352745478),(220,6494042136800291659911),(226,819750800968704151),(244,4648863265240792809516),(254,1157557610485874752),(259,5192923328738372644510174840881296),(261,1148557007965921332),(264,9445872513898734149806),(272,30239925592079),(274,77380144799410671112683673),(277,9445602261084432236694),(282,1013428127551529110),(291,10773137257317372592132),(295,292766964148019217),(300,4686035998007800537120),(302,2271751207637107473949635981131780),(324,441397847418920998),(346,4501446951832817950759),(347,906210194089666827543739220009),(364,9445881521098123124919),(373,124258908332187),(374,563017031214342189),(402,954863736451145863),(413,1432213955031851062),(414,4648867771589467684908),(415,106115690905654),(416,572024227247915055),(422,140200551833772),(432,391858252256043027),(435,490925348289396781),(458,14905541237437054328885),(463,126452360945775),(508,1459209714809741316),(510,9445881489759290073248),(511,224306412503116),(540,38387453479846891496267846),(543,9408979020801700700329),(544,572019280922140745),(570,1315084628981489668),(577,118211661054084),(580,77380144799411771564171424),(581,76473450434699700238286993),(585,1080987069898621072),(586,633902378470289162918916948156),(604,66801010733996155004666020),(650,9335173945438708957208),(662,9445881522749269852353),(697,4649007398023202455628),(735,21103786578130683547801469739321401385),(750,131405062922374),(776,9445818464105330745520),(783,1139541012484047021),(798,1085498917339742412),(816,4169450593401734242312),(844,1783487578738401321),(867,122106193763040056035655730),(908,77380661434346625332805686),(909,213856219611140),(910,216055242866692),(911,7423676388582859890083266424193084),(912,218254266122244),(913,50583239565348),(914,213858904293420),(915,222652312633348),(916,3318039),(917,224851335888900),(918,959366236768223379),(919,21761550277852453192908804),(921,9335065917328211706016),(922,633902377437019264621860823188),(923,508942495712141344),(924,106113677860960),(925,3186967),(927,3252503),(929,1153060608666992819),(930,3350807),(931,7969898772232432918537),(932,761192459464155268),(933,508966136890007593),(935,3219749),(936,3252517),(938,3350821),(939,3186983),(941,3252519),(942,3285287),(944,3350823),(945,216057927548972),(946,30829748465705265861550086),(947,217707194990636),(948,213861052039244),(949,222105241501740),(950,224854020571180),(953,33539064520742),(954,1319596477093814276),(955,216060075294796),(956,220458121805900),(957,3187007),(961,3350847),(962,1040435979809554582),(964,3252549),(965,3318085),(967,3187015),(969,3252551),(970,3318087),(972,222657145061452),(973,26643054691),(974,217709342736460),(975,27381252195),(976,418877101442646084),(977,314467903028444469007130992681),(978,76473450434700800018735264),(980,3318097),(983,3318111),(984,1148557006153900192),(985,47832917008403),(986,3187055),(987,37936372719621),(988,1148557006153883808),(990,6644211748),(994,8338811117012024787004),(996,2213848004917117108228),(997,77380661294669605875671081),(999,2213848004917117394950),(1000,1148541615004664012),(1001,140202833862860),(1002,9445872513899875238061),(1003,1148555906575147156),(1004,99517144924307),(1007,756683907134595081),(1063,5192928284426431489762595086721065),(1066,123615875099843272185790470),(1109,136903761535048),(1122,463922444504809545),(1123,463924093772251215),(1124,689131017068421254),(1125,104465887043734),(1126,69827377741886),(1127,97309530816520),(1128,563009333223923780),(1129,140200686117036),(1130,69825297276990),(1131,110511187443849),(1132,4026982453),(1133,9408812373322977894598),(1134,463909248217432086),(1135,463922444504735766),(1136,2576009637332894140240437096529924),(1137,47832447057945),(1138,572024230469492798),(1139,1153061708313116883),(1140,1153060609606951132),(1141,1153060609002791125),(1142,12483518613),(1143,67624126308374),(1144,51682885394454),(1145,77380587570808037050065044),(1146,34088551882774),(1147,1153061709319864540),(1148,6174728277),(1149,99516071190662),(1150,968391031027835033),(1151,968391031363379333),(1152,4362510386),(1153,5570568245),(1154,1148557009912430812),(1155,1139534415615606988),(1156,977365239832674376),(1157,977347095474798616),(1158,1148557007965921468),(1159,8117540287063797440665),(1160,11342110805),(1161,8117432152838212812864),(1162,77379369779402714337116200),(1163,192970331111500),(1164,7969862718693315772512),(1165,1148557009375428796),(1166,1148557007965921461),(1167,66497598484775708381413400),(1168,77077323035185857238147232),(1169,572019282331172911),(1170,977365238222061640),(1171,977365238222078024),(1172,7969682573058013659200),(1173,123705863905344),(1174,9445881521099398504638),(1175,77378373466070449354752054),(1176,55313042229327396019560530),(1177,8006751703236677795904),(1178,1040449724912705683),(1179,572017632124526614),(1180,968384434159108228),(1181,9335025395928628043977),(1182,846777347407716521),(1183,1153061709319864508),(1184,572024229194113079),(1185,1148557008301686972),(1186,139103322218702),(1187,3172948079714691497988),(1188,106115355779241),(1189,3691421732),(1190,626473224678613065226743316512),(1191,96113661366432238636785710),(1192,7379386762146062336052),(1193,1153060609002799292),(1194,9371635122109512581172),(1195,8855126288044705611828),(1196,3320765255823988736044),(1197,968374537145360519),(1198,117110606307475),(1199,117110136283270),(1200,100617260548159),(1201,9445872513898734166197),(1202,990910129817165977),(1203,27203967257159742351622150),(1204,9408978994412616229012),(1205,9445872497403912134830),(1206,105007722922016),(1207,105015844151461),(1208,9445872508950931939516),(1209,824250001341333636),(1210,855784546259771542),(1211,6641553030194527731764),(1212,7822144650911939199040),(1213,9335178524913900683425),(1214,1639378441399410732),(1215,116010759012502),(1216,1139534415481462938),(1217,77380587521269540660576461),(1218,5704810547),(1219,968358042658717828),(1220,118207768879236),(1221,100615582834820),(1222,117111210000518),(1223,68727664771125),(1224,69827377766453),(1225,119861063303365),(1226,130306960736462),(1227,972894631594893460),(1228,959350843269759108),(1229,117108257235078),(1230,508942496181854240),(1231,88515048603696),(1232,7969898751338826875025),(1233,972894631594500229),(1234,69827377725500),(1235,571992890495336480),(1236,1139529467276443853),(1237,8117549295912521187534),(1238,571992890495352870),(1239,869298093920936096),(1240,572025878327337013),(1241,5570527285),(1242,83023128215684),(1243,201766424133708),(1244,33854018585810625662386222),(1245,4685909891719199383577),(1246,38387195238940657437827113),(1247,1153061709319880926),(1248,900803498021822473),(1249,3320765255821304053764),(1250,31131979875570177766735876),(1251,3320792278522472734724),(1252,139100905971886),(1253,1148524020133937302),(1254,32989040255012),(1255,100617461989524),(1256,572010484829143110),(1257,34088551882790),(1258,106115020243117),(1259,106113677393944),(1260,53332622876704),(1261,3320765255824928448516),(1262,633901772789642016568768454750),(1263,508942495577800721),(1264,463922444504834121),(1265,69827377856604),(1266,571992890495377446),(1267,6644473924),(1268,1139534965237235890),(1269,6510256210),(1270,139104127500494),(1271,4685909894469454929945),(1272,5570469924),(1273,68725651284021),(1274,508960090381426720),(1275,140204578291884),(1276,4612122903328927907865),(1277,508942494772543496),(1278,508960089106333704),(1279,4169401049959085973529),(1280,100061396803607),(1281,4503229787095153064152411465392153),(1282,4685909891719534927897),(1283,30240126844950),(1284,563017031214399533),(1285,508960090515644448),(1286,38388007008284184792236081),(1287,83015275585544),(1288,508960090515308561),(1289,1153027620096827559),(1290,138001393885276),(1291,391858252256043033),(1292,77380661434357068881911977),(1293,33854018585804027250196524),(1294,10133700633),(1295,563017029805252677),(1296,4132561606655657492524),(1297,4132561614353581309996),(1298,1148518522240204950),(1299,103366375415972),(1300,69823804956922690162450582),(1301,103366240927878),(1302,477901680581208801499799199793),(1303,103366375415981),(1304,436899746289025041),(1305,8254881845),(1306,68723839262773),(1307,508960089106333764),(1308,495452588020785190),(1309,68726725247061),(1310,328801260268757017),(1311,106115557138606),(1312,68725651431484),(1313,563000536661000252),(1314,6510256196),(1315,851279296895164548),(1316,76773873933023405013319830),(1317,103366375415941),(1318,99517749108884),(1319,1623493642813708484612),(1320,105559626096665),(1321,900799097895395409),(1322,1139548159443697837),(1323,35737685065760),(1324,69825297104947),(1325,14351814601070975533060),(1326,53332622934041),(1327,53329065615377),(1328,122602056810528),(1329,247715573369208839),(1330,9445854485206171025560),(1331,2361467000100808409132),(1332,141304224751742),(1333,9224227824150620070042),(1334,1153061709319880894),(1335,117651435364375),(1336,40134322102277),(1337,139103053717710),(1338,572010484829126688),(1339,66498890031610683836121220),(1340,391851654179504150),(1341,391851654179504153),(1342,108312969494662),(1343,68725651243059),(1344,68725651243061),(1345,8389042226),(1346,8389058613),(1347,4685981954812607651913),(1348,131954817900625),(1349,104465886789683),(1350,1013430876733325513),(1351,9371909852130196578344),(1352,1126024165952250003),(1353,77077913330981370791895209),(1354,1153061709319626942),(1355,810742502202318989),(1356,1135039063399170237),(1357,999917878962200726),(1358,79171347292193),(1359,633902377621486702610177392800),(1360,1134986275296976928),(1361,648580475258634272),(1362,131947905556553),(1363,508960090515800137),(1364,139644487065687),(1365,9298023809293577765012),(1366,99517748904069),(1367,138551351550127),(1368,572024230469419055),(1369,9445746397715198877729),(1370,9445872508950931865653),(1371,990910679572709445),(1372,130299712094256),(1373,972895731307806868),(1374,35738154827801),(1375,68723839205401),(1376,8389320789),(1377,328789163828887577),(1378,60480052420678),(1379,495452589698629654),(1380,572019281995890736),(1381,9445602264933125587089),(1382,9445872479811256328366),(1383,954846694020915332),(1384,959350843269857414),(1385,9445881489759759761553),(1386,140754200305879),(1387,1153060604975915181),(1388,508946894765105169),(1389,8389304402),(1390,572024230469492830),(1391,140754200305877),(1392,139650863194285),(1393,106115691372716),(1394,117657945956485),(1395,9408879917969928716454),(1396,136904298913985),(1397,1135012672032972972),(1398,8302007728900404797638),(1399,1013430327178879174),(1400,972895730301067411),(1401,118209782145156),(1402,8892344059559316725920),(1403,9408965501208202059959),(1404,8302003222551192674454),(1405,5132066182200306211055165564690457),(1406,136901412061238),(1407,109413689344135),(1408,846777347407536262),(1409,38387490413869084560539692),(1410,56630419439654),(1411,569517707998579924663146971289),(1412,495452588557656105),(1413,972869339471618183),(1414,7969808689242353901701),(1415,1148550409084117152),(1416,67627347927110),(1417,68727664713788),(1418,77380587521266241387438240),(1419,69827377872990),(1420,77380144799411771631329440),(1421,77380144799408473029337248),(1422,972894631594598548),(1423,1071983720075149383),(1424,1040455769877504071),(1425,972865490711134341),(1426,508946894630887441),(1427,508946894631018513),(1428,9445602264932722991264),(1429,76473745438422062892490816),(1430,1139543209829392544),(1431,56630687752199),(1432,103912372674645),(1433,9445602263833748177041),(1434,1148524020133937318),(1435,68010268703105347361185942),(1436,1013431976379195542),(1437,103366240837765),(1438,8486403092793753395252),(1439,105014636109975),(1440,1153060609606951100),(1441,8855473099851636269140),(1442,9445872482560035258516),(1443,7969952822025031950489),(1444,572025879736934494),(1445,75566055071195379099189394),(1446,124807187701924),(1447,124806717800596),(1448,10847144917140509089798),(1449,9445881521095975510191),(1450,77380587521266241387331744),(1451,9408852906269715513494),(1452,360328106927792145),(1453,9445818439364641202336),(1454,9445602261084633686176),(1455,1040432131183132807),(1456,869299744128032949),(1457,6235720156976914792583),(1458,9372026932528314458153),(1459,463918595878494230),(1460,495452589698654246),(1461,9371810781190369230996),(1462,131403921899695),(1463,9445881522744773197999),(1464,100617462079638),(1465,869299194304921649),(1466,4685981958109867147281),(1467,109407715909714),(1468,9445872508950931841198),(1469,1819489987813892140),(1470,9408852906269715611798),(1471,117659959222405),(1472,100615380787239),(1473,572019282331623472),(1474,1080943079768596521),(1475,1148518522441531542),(1476,8855121781692070961176),(1477,1148524020133961878),(1478,38387564200843729929953321),(1479,9445881522745175892149),(1480,1148550412104114353),(1481,136904298922177),(1482,8855391997672062066729),(1483,8855337954475728314409),(1484,139101174472756),(1485,116558434312327),(1486,104465887043719),(1487,8855337958878606925848),(1488,9335065929974743187604),(1489,1148555909729329329),(1490,139101174472878),(1491,129757875830948),(1492,14647138180724011745284),(1493,7969952822021810364549),(1494,1153060609606779077),(1495,69827377872958),(1496,1135007166018068534),(1497,9445881516150320775340),(1498,1135033556780195901),(1499,1135017062092513341),(1500,138004548583588),(1501,9445872506202152796324),(1502,963869838073323654),(1503,9445881521098123239623),(1504,824242854582960260),(1505,824258248953725061),(1506,100061396860953),(1507,77380144799411771899838671),(1508,508966136420106257),(1509,9445872482560169549984),(1510,1139534413736370321),(1511,544757998046121431976292982854),(1512,9261305965378909757502),(1513,4169401060404647960601),(1514,7047444454062500708488),(1515,103366241173637),(1516,3136320334185749331972),(1517,508960089106317320),(1518,968389381894357087),(1519,46733808074805),(1520,1139547609352544449),(1521,1153061709319749822),(1522,106115355779217),(1523,1787959290313760772),(1524,869291495843684413),(1525,69825498669118),(1526,1837530776884428881),(1527,1130522268155822230),(1528,19042611016973841802141704),(1529,508942496047636512),(1530,7121280982050014674960),(1531,3173083187703512612868),(1532,4575283472122610548780),(1533,59929558425677),(1534,6174761045),(1535,216195324652478471),(1536,34088551653395),(1537,53332421550148),(1538,69825498669088),(1539,572010485097603104),(1540,69827377356839),(1541,1148540514956067020),(1542,45633893752854),(1543,1153060607593251003),(1544,108313439215748),(1545,463924642386993193),(1546,65289669037080275546341511),(1547,68725181653069),(1548,9408812373322977894601),(1549,69822679752751),(1550,247725470047715335),(1551,77380144848943670346776751),(1552,14831755346),(1553,9335065917328211648665),(1554,572019281996038214),(1555,508960090381459488),(1556,328785314934104086),(1557,175375997321260),(1558,4648867771589669011500),(1559,68725651243067),(1560,8389361723),(1561,69827176046639),(1562,69825296998447),(1563,1148557009039663292),(1564,167679415926828),(1565,33852284393686771224117264),(1566,33853465129440271045066768),(1567,33853243727977340482420752),(1568,2576143337577404545406726624821264),(1569,1040453574143418569),(1570,103366375415956),(1571,999917329072070806),(1572,1148557009375576286),(1573,77380661434347724711051454),(1574,7379562373944026071057),(1575,1148557009375445182),(1576,1139542110049312935),(1577,4362280982),(1578,9408924967160811806901),(1579,463909248687333417),(1580,68725651152941),(1581,68725651284027),(1582,56631425687559),(1583,22542136057861),(1584,463924644064911433),(1585,1139516820879220884),(1586,105007051849766),(1587,14610258205025279508553),(1588,1139516820879220900),(1589,787368252881775604444546121774),(1590,77380587498746592842129556),(1591,69825297104955),(1592,69825297129531),(1593,1157494381789184064),(1594,9445881516150925017278),(1595,990910129817288852),(1596,103908211408928),(1597,1153060609606778989),(1598,360328107062009881),(1599,572024229395554336),(1600,572025876515348512),(1601,40134926139417),(1602,8523251546600273993878),(1603,247720521641435143),(1604,50583239319571),(1605,2029367050631890780169),(1606,122604070346814),(1607,105011884277854),(1608,8191322758106854899847),(1609,972895727079120967),(1610,972895723387936791),(1611,69826370846779),(1612,76170591758970140204089492),(1613,1148557006153785504),(1614,855784546460942375),(1615,855784546460033047),(1616,3800452665381587591190),(1617,4132561614353581310013),(1618,5172633490890096238072543470608551),(1619,68725651497020),(1620,1819489987478298665),(1621,1148557009375109293),(1622,9445602263833748308143),(1623,1783478785128718412),(1624,8191327264458147291268),(1625,972894630990749843),(1626,7969961829224622252167),(1627,9445881521098123042988),(1628,9408979020803646873781),(1629,999917329072046230),(1630,314465183056012789434441646124),(1631,1148550411030372524),(1632,463901000940683272),(1633,67103352950408152362049574),(1634,999917878961037335),(1635,1153060609002537147),(1636,77380587633869974691815598),(1637,108306794856456),(1638,68727664771137),(1639,1824027674583752780),(1640,1783495277937418316),(1641,1121517267924459668),(1642,1148557009912430780),(1643,121502545199136),(1644,563003286044188704),(1645,68725987065888),(1646,132504104681649),(1647,138000857333908),(1648,999917328870326343),(1649,999917328869679127),(1650,9297978721614351212598),(1651,981902929958609095),(1652,562985690770808864),(1653,8523395679932774949014),(1654,7969952822025031950483),(1655,77380661420845722727334094),(1656,77380661434356521609445582),(1657,9445881522748665798861),(1658,14631403599),(1659,12027664488512367419431),(1660,33853944681730844303654916),(1661,463906499438460975),(1662,463901001544548359),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1665,92918531629193),(1666,7674638256168252850309),(1667,855784546461147305),(1668,1148538315999994054),(1669,631416522428858306711823810598),(1670,563017030878896181),(1671,1076486768202145926),(1672,123709890928846),(1673,140754200223897),(1674,436900845800652817),(1675,436900845800595473),(1676,62871669684270893737582734),(1677,53332622876737),(1678,571992890830938144),(1679,100616454529047),(1680,104465885880343),(1681,4219246337850592347589356008120452),(1682,77379554490087314904653984),(1683,139104932864216),(1684,140204444491929),(1685,905307647540011140),(1686,7969898762884168753285),(1687,9335065917328211574932),(1688,9335178533710866424028),(1689,139104932864153),(1690,9335065929974743072916),(1691,4381525421418350378099866277691536),(1692,1148550411634352305),(1693,569520428118590078569229238409),(1694,140204444418241),(1695,7969817696441138839687),(1696,8191327264458147291289),(1697,1153060609606516909),(1698,1153060607593250989),(1699,1148557009173881022),(1700,7969808679346279424133),(1701,139104932790465),(1702,7969961814377993674887),(1703,1035950523265114246),(1704,569517707998579934010404946054),(1705,69521204589670402100478086),(1706,8486475169636828758163),(1707,508963389319012425),(1708,572019281996005438),(1709,633902378470145021889431806105),(1710,77380661294717437517594704),(1711,7969961801733610020999),(1712,972865490711117959),(1713,77681453790995008613195909),(1714,1144041307401748552),(1715,6752183940748373975134),(1716,463922444504735782),(1717,55312156700034667538595903),(1718,69825297096763),(1719,2039880),(1720,117110136520837),(1721,972895731307823254),(1722,990909029500231833),(1723,8486358058452854882472),(1724,572024230469419087),(1725,1842020078028251140),(1726,232759931426677612220204130308),(1727,161084493905996),(1728,120960709206217),(1729,9445881505702342967468),(1730,9408663734191960457385),(1731,9408965514402811355326),(1732,1013430876733251732),(1733,7121303503347090104497),(1734,9445872506202488479932),(1735,7969961830873688367239),(1736,563000535318634528),(1737,6376087637),(1738,9261089781600605954142),(1739,137454457340082),(1740,990910679573217413),(1741,53332488618009),(1742,887312492832915590),(1743,6509764630),(1744,53330676228118),(1745,66498779337639292866560134),(1746,68725986992210),(1747,9445881516150320775343),(1748,8302025742199402438809),(1749,103366241099924),(1750,9445881521099398504670),(1751,9445881514501254799550),(1752,9445881516150522241214),(1753,1004359347591594057),(1754,2140029502325107499012),(1755,1139548159443837116),(1756,77379554490087314904318097),(1757,972895731106570390),(1758,9187491964736656031892),(1759,1121518367436087446),(1760,1153060607593390268),(1761,1153060607928934588),(1762,1148557009912316094),(1763,972894631594926228),(1764,9408879927867479834831),(1765,292768063391268881),(1766,572025878461554743),(1767,4685981958111545188425),(1768,4686022496006085025847),(1769,8302007727800557535380),(1770,999917878962176135),(1771,8191327264457945718919),(1772,1121518367436087431),(1773,972895731106242695),(1774,77380587521268441148989588),(1775,328780366661992465),(1776,4686035998007800373303),(1777,4362526773),(1778,1139528917520589001),(1779,9445872513898734117019),(1780,1130525566757953671),(1781,76472860125378542650794137),(1782,35738289143833),(1783,7969930301278451712136),(1784,572025879736934462),(1785,968373436022988947),(1786,77380144857966262831538351),(1787,8302007728900203028615),(1788,138554573168781),(1789,117111478493331),(1790,9335178524913699397813),(1791,571992890830938160),(1792,9408852908469007302810),(1793,1153061706366836926),(1794,8191327264458146988164),(1795,1153060608667254995),(1796,9445872495206566863053),(1797,65289669010057028514816133),(1798,563017031214440493),(1799,571992890495352854),(1800,571992890495377430),(1801,999919528296767623),(1802,508967236401635369),(1803,53330676531260),(1804,534855084371945943980223701127),(1805,569519521424225367597751271558),(1806,633902378027517763353822347440),(1807,999919528296767638),(1808,9408979012007084171447),(1809,7969898751338826875015),(1810,7969898763983680381063),(1811,1139543211977179324),(1812,140204713058524),(1813,91816133935174),(1814,140204713124056),(1815,140754200207513),(1816,1148524020133838998),(1817,9335065929974743187652),(1818,1148557009039925461),(1819,1040432131183288470),(1820,959366238378950809),(1821,972885831676248197),(1822,1144037465621381325),(1823,9334921796642577686697),(1824,7933005268139679883414),(1825,869295345343234198),(1826,100617462030484),(1827,423386197419933718),(1828,8523395679932774531204),(1829,1144046262788145329),(1830,106115422920873),(1831,38386715538020300621275180),(1832,76471568704654251964833942),(1833,4612235519709502054470),(1834,83569393803297),(1835,563003285440069692),(1836,110016271317448633482649637),(1837,123709689569481),(1838,9445881522748464226476),(1839,423386197889835033),(1840,792726454291046533),(1841,563017029805056045),(1842,12483657775),(1843,8302034750497363517593),(1844,1017926228882333860),(1845,1010197458956893768208167018518),(1846,563000534513369133),(1847,131957436235919),(1848,572025878663061566),(1849,12027736547755672788998),(1850,37783101318059662709833774),(1851,121504558719036),(1852,9408852905718818726041),(1853,1139516820879220905),(1854,279805278626961644643747430406),(1855,68009751991575211039375496),(1856,22542136057873),(1857,65289927183388373549236359),(1858,116010624778388),(1859,118211795820692),(1860,1148557009375518910),(1861,9664471073),(1862,9335178463332792803345),(1863,490936345016475718),(1864,1153061708312854623),(1865,1153061705090981983),(1866,1130525566690705558),(1867,77077802650529023699435670),(1868,1004372544080191591),(1869,1148524020670898357),(1870,572025879535558743),(1871,68725986951200),(1872,999917328870719511),(1873,1677860872),(1874,122606351818844),(1875,990909030104375444),(1876,423386197419933721),(1877,175378145067084),(1878,1139548160853287132),(1879,37783470270965980770811950),(1880,508960089911697440),(1881,1148557009979580604),(1882,9408979020801700774077),(1883,9445746396616225054880),(1884,309519165997553764118347333678),(1885,4685909891720273322016),(1886,1148557009173881015),(1887,69822476669742844266422359),(1888,7969754636150751002757),(1889,67103352950408151892246566),(1890,77380144799411771630887057),(1891,1139534415213011092),(1892,1153061707239112827),(1893,636366469308212113727013699720),(1894,1837521980522930254),(1895,391853304319385607),(1896,463893304023654407),(1897,1148557009174143198),(1898,138544975421525),(1899,1153060606586691772),(1900,117110136447123),(1901,40134926082070),(1902,391853303446970393),(1903,47833453633555),(1904,463918595274121235),(1905,463901001477644326),(1906,495452590436966473),(1907,47832447000584),(1908,1148557008368713906),(1909,9445872508950931742893),(1910,6644531285),(1911,10846928735012546469897),(1912,423386199231766547),(1913,116560313360519),(1914,31133160660864922755940356),(1915,4649011904371877331020),(1916,999919528229519510),(1917,47832447107091),(1918,563017029335531597),(1919,10773132748769539981316),(1920,1747425245675167748),(1921,7969961813278951940243),(1922,8301994206003069091976),(1923,8818336396986193051784),(1924,1080973868241920017),(1925,139652338819167),(1926,1148557009912447198),(1927,309519165997522238921828179974),(1928,9408852905719624155286),(1929,62127776063527),(1930,572019281391935567),(1931,1139534415213011140),(1932,37480869867659605177909324),(1933,84023517582450822507331602),(1934,999917878961823879),(1935,999917878961578119),(1936,8523409192380991725769),(1937,69826371084375),(1938,572017629976780822),(1939,30830486416546749686530052),(1940,38386900045993434027507756),(1941,4027015221),(1942,123709689569425),(1943,1153060609606779053),(1944,53332622811168),(1945,1008928926910300366),(1946,1121515609998917656),(1947,7896107245602079424593),(1948,30829305680793252013326340),(1949,1144037465621504206),(1950,136904633532488),(1951,17531416839961858464342022),(1952,6752310040984895799319),(1953,139104932864215),(1954,508967237542551600),(1955,14905261978522136944672),(1956,436896997912944708),(1957,68725987065921),(1958,495452587550883862),(1959,495452587550908438),(1960,140204712665279),(1961,572013781216305199),(1962,999917878961954963),(1963,77380587570810235804811452),(1964,1153060608667254963),(1965,77379554481079565961142425),(1966,968389931113570457),(1967,8191327264458348617881),(1968,477901076598062975933941399685),(1969,572024230469533775),(1970,572024227046481959),(1971,105565801316527),(1972,279805279438555332391464910852),(1973,68725181481013),(1974,99517748945029),(1975,9408965508355497320620),(1976,130305819279501),(1977,27203967239142594794635270),(1978,8117526769666905809044),(1979,990909029500002437),(1980,66498890031625530464845957),(1981,1071983720074371111),(1982,391847256133115929),(1983,1071983720075411495),(1984,9371909829592087273534),(1985,7969952814327443906713),(1986,71939609680746622754275463),(1987,30830929165428868883472390),(1988,459421593857802316),(1989,968374537145335961),(1990,972865490711109768),(1991,463904850171043881),(1992,53332018855968),(1993,53332018855953),(1994,53332488618001),(1995,29017540449518823783596048),(1996,62129655373872),(1997,495452589698654259),(1998,463901001410486280),(1999,4685972946511357853718),(2000,8301994206003068993669),(2001,8301994210403799998597),(2002,7969952794534355206277),(2003,463918595744276548),(2004,9408979015306290381007),(2005,391843405828792327),(2006,549493036447842323),(2007,1787996129121157170),(2008,423386199232012307),(2009,7969961830870668173448),(2010,7969961814378463568008),(2011,28715308994614063085436932),(2012,572008833883758630),(2013,391851654649405465),(2014,9335065929974877429893),(2015,8191327264456335212694),(2016,314454301432251563378183651334),(2017,4685936913316963606569),(2018,4685936917166730846270),(2019,31131795439656287464644612),(2020,436884902143983641),(2021,4685936903971114770473),(2022,25994783138088232987705348),(2023,1148557008100139191),(2024,824256599484260375),(2025,68726725238869),(2026,968378385771577497),(2027,1004372540053184550),(2028,463904850170945558),(2029,328789163828871193),(2030,1035941177416278183),(2031,279808000370424894123485380652),(2032,69827377856572),(2033,4685981954812271992864),(2034,4686036006804967137335),(2035,7969714099905612619911),(2036,14160724053),(2037,1035941177416278159),(2038,631422266007399384577456128024),(2039,17531453733450004876681220),(2040,30238717452307),(2041,68723436593188),(2042,572024229798355023),(2043,3099395315889243996164),(2044,314465485176787228646323568644),(2045,25993897608793307228454916),(2046,436891499951816712),(2047,69826370871355),(2048,4685981953163004616783),(2049,104465887019047),(2050,6815127335798129937043953392230409),(2051,360328106927792153),(2052,283753167957860360),(2053,143617668984422448746939432964),(2054,508942496182009897),(2055,860249655597301801),(2056,68726725271643),(2057,15053106176229332729888),(2058,68726724976693),(2059,14610393325660497461292),(2060,27203708975711765798461486),(2061,563012080190865453),(2062,508967236401504301),(2063,62129789599789),(2064,68725987065881),(2065,1008928926910283980),(2066,14905478154053231190060),(2067,436895898468458528),(2068,30829748429675369062522886),(2069,105007723020320),(2070,1067476271956205780),(2071,563017031214809165),(2072,1819524072808636460),(2073,4685981961960171290686),(2074,5050874653132219455599430888849472),(2075,8117540287059636330629),(2076,123705863905296),(2077,292763115588943889),(2078,67627347927078),(2079,572019281996005414),(2080,3800452665382795665449),(2081,14647106637931078631428),(2082,56631426015279),(2083,7969952790685863182469),(2084,50583239729157),(2085,140204712886384),(2086,508950742452011053),(2087,999917328065257622),(2088,53332018733109),(2089,10773146266165894774788),(2090,47831507476487),(2091,98531217785703672605704233),(2092,981896882443313287),(2093,62128782958640),(2094,237713202851774116047855476780),(2095,138546988695614),(2096,15089828495700107870212),(2097,1148557008301703358),(2098,68726725025845),(2099,572025878461669447),(2100,572025877991931983),(2101,4362280968),(2102,6612318099878378303702498200322054),(2103,572019282331312175),(2104,68725584339004),(2105,40133852315655),(2106,9445881516150320717996),(2107,88859811120683203371794438),(2108,76472380379407893694447762),(2109,22541666271239),(2110,1139516821281841321),(2111,272377942098461808596523040772),(2112,106115020234921),(2113,67706967156864590407270454),(2114,1148557007965880416),(2115,2292167330482734923580456246067206),(2116,68726724984891),(2117,9335065917328211648672),(2118,463918596079820822),(2119,88859848212345678522023959),(2120,67623992074276),(2121,572024230267854903),(2122,9335065917328211706009),(2123,2804224892711754342406),(2124,382838957232398341),(2125,896316943107244164),(2126,4685936904520669257750),(2127,4685981958110806876182),(2128,51130847756321),(2129,11732629165626513375286),(2130,348491185369895898923806418571888220700816),(2131,9445872513898734067886),(2132,37782363340203724858834988),(2133,35737685041193),(2134,1819489987679658030),(2135,4648867771589668995111),(2136,563000534983155748),(2137,77380144799410672119685280),(2138,490917101146767368),(2139,824256599484997779),(2140,100617462005910),(2141,1148541615004565708),(2142,9445872508952139923632),(2143,1157565307067269232),(2144,391843407708102681),(2145,1148557009107034335),(2146,3136315827283694764036),(2147,30240126869509),(2148,141304359002224),(2149,563000536124137532),(2150,37480722203630075017469996),(2151,68726725247027),(2152,1157564208629153856),(2153,1157564200911634496),(2154,1157565308946088000),(2155,141304359002176),(2156,9482765982246688776256),(2157,103366375415977),(2158,572019281995980887),(2159,3557138473),(2160,1148557008100057152),(2161,10773191302162571132932),(2162,92914571616327),(2163,38385793133245025526792196),(2164,1139511323186806948),(2165,114903864623172),(2166,1085491219885859022),(2167,83568722632727),(2168,572024230469156911),(2169,1384520),(2170,32988905676805),(2171,633901773564603428798832500905),(2173,77380439947316950446899353),(2174,8486074284391222911049),(2175,9445872497404247769248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613732,get4 s2613732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212a286c50d1a95 0x2b3287cc8471dba 0xc6c0bb873304ca 0x2704773885a8e67) (w 0x2e344134acd8242 0x1ccc56688251032 0x14342f390f90be6 0x48426284ad0bf2)) (q (w 0x143640a8afb0dfe 0x390a532c6ff14c9 0x31a45258197159e 0x205c18d828b18c6) (w 0x2bec2868121095a 0x3dca286c5150bf6 0xb3a525c0ff01f6 0x6046164acf846e))) (q (q (w 0xaf446c894b0342 0x2bee080827f057e 0x2bea631d0df0f9d 0x1ec257dc5150a1a) (w 0x43e640c8fcf0b46 0x20b434585f9206a 0x48426284ad15f6 0x2cac28686ff0a2a)) (q (w 0x2b345b388b695f7 0x215c39985f90bce 0x1ee2399c6ff115e 0x24743458a650b52) (w 0xacc0808733102e 0x48424c84c5095a 0x2cac28686ff0a2a 0x43e4416473395f6)))) (q (q (q (w 0x12b4399868b14ca 0x1bfc28a8121098a 0x206c2fd88150a1a 0x27b449f450d828e) (w 0x1cce6638cdc8a2b 0x3d445d286471a8d 0x2f8c28e8c4a8f73 0x24fa532cf51121a)) (q (w 0x1bbc4164acda05a 0x2cae381882695f7 0x24fa535c69f14d5 0x19b456e4be38c32) (w 0x40d60ac8126a05b 0x236287cc5470961 0x318a23ac94b08ea 0x3adc2035101842e))) (q (q (w 0x23e629588f8a207 0x29b2882c5f31051 0x8bc13c51078c9e 0x3e3a884c0c10172) (w 0x117c5fc510b865e 0x443e19887cea21b 0x1b4a888cfc1052d 0x103c5fc51138abe)) (q (w 0x445e02a812aa22b 0x385288cc16b1905 0x2784412511b8c46 0x335288ec5e713c3) (w 0x446c786511f8c36 0x1434234855f1552 0x446e40a911d104e 0x842835c06b20d5))))) (q (q (q (q (w 0x8ec20084050ab6 0x157c7868dc519de 0x12b445383b7099a 0x441a786c69b0932) (w 0xb841905107952a 0x1a6c4a18f2f223b 0x27842af8dc511f2 0x23e628683571e1a)) (q (w 0x20b24f0ca952175 0x23e688d85e711f2 0x43f26e2c3930e4d 0x23e4786c8230bce) (w 0x446e835880ca1fb 0x2af2682cf2d1a09 0xfb2890c80b0602 0x1ac8468a4b9496))) (q (q (w 0x8242e5508d876e 0x15ac84687f8a247 0x95489088c50ada 0x34cc24c850d2236) (w 0x23e647c90fd0bce 0x2052846c6cb0cc5 0x1644fe48f991f2 0x446e12a8f44a1fb)) (q (w 0x29a2890c5e71049 0x23e647c86fd1e1a 0x205a534c2492159 0x23e68828d6f11f2) (w 0xa5a7efc6271fbd 0x278437151258302 0x449e02c81d693c3 0x3dc2608c0271821)))) (q (q (q (w 0x13b479044298852 0x3be62bf8ef89e43 0x3db27afc4eb1ebd 0x13947de4f6d8516) (w 0x3ece2758fb29ee3 0x1cd21b6c36d1b15 0x1c0c87b47358df2 0x3b8e0d68ee29b17)) (q (w 0x3d026cac67f1b29 0x10c48004f418566 0x2b7e37e8ade9f7b 0x3d82800c037212d) (w 0xc3c7b54f6182e2 0x3d063628f409ed7 0x349a6adc6ef1ab5 0x447c1a645038a06))) (q (q (w 0x1ba45b78d77171e 0x179c47c882d0516 0x35de0ae88e296df 0x2dbc3fc88190a1a) (w 0x425c4558e2ca12f 0x3b7440c48ab905a 0x43de0b2836aa12f 0x22c424a825505e2)) (q (w 0x202c69488a70be6 0x143628686e9095a 0x272411d8db3137d 0x162442785f3092a) (w 0x14343748499095a 0x1fe46948822892b 0x20b440c9097092a 0x179c5b788ab102a)))))) (q (q (q (q (q (w 0x15ac525449591f2 0x20941db88c516ce 0x12642f388270882 0x1fe2286c5f300d6) (w 0x1436786850d1a66 0x270a427c20d0d79 0x12d2455c46500c6 0x445433148f982aa)) (q (w 0x292e4de88249387 0x1a2a5b7c255104d 0x143440a4db38a0e 0x125648884951ade) (w 0x4b2286c9451c51 0x19fc168491180ce 0x125624a88289e1b 0x425e31586251e4d))) (q (q (w 0xfb288ac2010cbd 0x1652455c3e91156 0x272449e511f82ca 0x44a60c2829a927b) (w 0xe94895c98b0285 0x1af433d85cb07e6 0xd0c571896f0c36 0x34721f9c38b070a)) (q (w 0x6a415f512d82ca 0x1c846578594a25f 0x44ce0d48824a263 0xd4688382e106a1) (w 0x44d612882490ed9 0xb2a89bc35b1465 0x5c24a51398d06 0x272460781f0892b)))) (q (q (q (w 0x44ee33d86be981f 0xa6a89ec2f30531 0x40c41b4513f8506 0x450e07d8126a283) (w 0x13328a2c0ff024d 0x1e543cc8e730a26 0x39ce25090968a27 0x20a28a3c495103d)) (q (w 0xd2454a51498bce 0x22a456f8892a297 0x157c7e78a8ea29b 0x45463dc890ca29f) (w 0x25aa8a9c0290985 0x20b28aac38704ca 0x1564413863d137e 0x16542af881f0aa2))) (q (q (w 0x18f624a852b13de 0x7461b581d1053d 0x35944f7c5671b29 0x74417886bf0d36) (w 0x49c03580f70c7a 0x350a31ec817025a 0x3dc3c282cb0cfe 0xbc47e48127064e)) (q (w 0x18f631e825506d6 0x4b43c2c30103a1 0x23da31ec63d108e 0x20523eac69b0faa) (w 0x159c497463d8c7a 0x24be2e686a70b2a 0x3ec6b2c4672261 0x4b4093859b00be))))) (q (q (q (q (w 0x24be40d892f20aa 0x320c40e85ed104d 0x127c3958bec8bdb 0x117c79384cd1b2b) (w 0x36544e851318b32 0x159c2cc845f1e4e 0x36548a8882c9b2b 0x4b4093805f01f6)) (q (w 0x320c2e685ed20aa 0x18f4497852b1036 0x35f424f89d08bdb 0x18f6030845b07ca) (w 0x2e922f6c5ed1029 0x17b2497c2f12202 0x1e1440b45ed82be 0x2a2a880c12d1036))) (q (q (w 0x440440a4a8b864e 0x159c6b28c72a203 0x44c26b2c5950b36 0x1662898c721195e) (w 0x159c1ff91579d76 0x31cc29885410e56 0x45642a09130a2b3 0x49c02f80fb1aca)) (q (w 0x1a9c6419055025a 0x1b326b2c3570b9a 0x35b43388a592146 0x4c3c0829f0536) (w 0xcc22f8d950a26 0x49c2ca8f310b32 0x21148a18a0b025a 0x3594417914f107e)))) (q (q (q (w 0x44041ab87030dde 0x20642f685cd098a 0xa7c6b68e7c8a27 0x2f6c20883988f03) (w 0x127c5f64a87950e 0x1f3a6b2c59320da 0x199433086991ada 0x1eec6b2859112fa)) (q (w 0x1c6c39587210f22 0xb42330c5670e3a 0x1e345434d6584fa 0x6040c28d7b0cc2) (w 0x1a9c07d81230f02 0x39ca330c567092a 0x134c49b806b00be 0x3c2c3308129099e))) (q (q (w 0x415440b8827105a 0x131452887030dde 0x205428985ed0b9a 0x2b8c0df8d648a27) (w 0xbc418e8ba50532 0x19860df81f08bdb 0x21c2289c5130ff1 0x28a23c0c5550f0a)) (q (w 0x19f433f82cd0c36 0x44ec35f86c30f0b 0x1e0440d81d105e2 0x4b407b8495103e) (w 0x2a1e30d8d8c9453 0x22ba514ca291029 0x20b26b2c7010dd6 0xda23c0c781210a))))))) (q (q (q (q (q (q (w 0x1c9c17990311952 0x32a686890ab03a2 0x209c12a90e706d1 0x17a44354d95a156) (w 0x1e046548d951ce7 0x39ca3c0c495103e 0x17c3c082f103a2 0x4b407f80fb1906)) (q (w 0x29a41b441d19452 0x28a6818878186ca 0x205c28981d11029 0x1afa0e8c1271032) (w 0x15546c6913b0f0a 0xd8c12187c88f0b 0x9f40c282cb064e 0x1e141788299053e))) (q (q (w 0x43c23c2d0ab1046 0x32a63e78a69864e 0x1e1640f87851035 0x2b841488e650369) (w 0x1c7416782cd0eb2 0x7640eb8185033e 0x1bb4380882704aa 0x41da570c5cd1046)) (q (w 0x2b8440d4d95830a 0x125482a85130f0a 0x3dc0e8812301f6 0x17a440e4785902e) (w 0x3c9a732c06b15c3 0xa0c47884d1086a 0x39940944e7d8cee 0x21623c2c8150f0a)))) (q (q (q (w 0x7460e8878502ba 0x1afc4b581bf1e19 0x144c4114785870e 0x1e162f6878492d7) (w 0xd0c5d28a8703e1 0x155407b8785068e 0x15548aa47858e0a 0x17a44e04a878e0a)) (q (w 0x3c9e30d8ae29ccb 0xbc46c68e65150e 0x1ac02f8e7d0532 0x1c142e687850252) (w 0x19923c2c81720aa 0x2052543c1ff03ea 0x1943ee47858f0a 0x5640bb812d102a))) (q (q (w 0x7448a3896b0f0a 0x43fc0ac8bc48f0b 0x41542aa8705125e 0x20c4423885d10c2) (w 0x144c24a81d10f0a 0x8b40f841d18ff2 0x1e1622d8d7c8a27 0x5746298fd106c9)) (q (w 0x3996128903092d7 0xbd4182902506d1 0x574168896b064e 0x1daa4b5cc5301ee) (w 0xdaa73ec2f5060a 0x146a732c3651cca 0x146e2b5849f0d2a 0x3f4617c830b0ed5))))) (q (q (q (q (w 0x42b20e8c5eb03a1 0x28a65148e6503c6 0xc9c2f186830591 0x24dc46a83b10c46) (w 0x1332812c4cf09a6 0x1b4c46a8623163e 0x7ec16a9028963f 0x3b9c46c821f1f56)) (q (w 0x9fc4a58f7d057e 0x9fc4a58c8b0202 0x173477388170202 0x7d41b541d183a2) (w 0x1fe2645c2ff053e 0x2c5420341d183a2 0x40a678982289f57 0x41415f803d09a5))) (q (q (w 0x42162218406a0db 0xd925c2cb851029 0x3fc88b50a382d6 0x9541829140a1cf) (w 0x89c55c51019cca 0x100420185829573 0x44c61718320a22f 0x15ac89dc49f099d)) (q (w 0x198c3049016a283 0x1e7434c84650cca 0x3ec62508fb08d33 0x3cc42cc8c0518cd) (w 0x405e33b829698cf 0x451e19a81a113a5 0x16ec30184590e95 0x443c1b1514f8d76)))) (q (q (q (w 0xe34719510fa156 0x209c12a8814a2b3 0x70c168832706c6 0xa6413e800f0222) (w 0x39c2f5915b8602 0x16ca8aec1d101c2 0x178c22c899308a2 0x4f4029804307e2)) (q (w 0x130c1c681110386 0x214007515f89f6 0xc9c1b28159028a 0x45860de82c91a7e) (w 0x5640b98b8514ad 0x2e148af898c970b 0xc048b084a50986 0x13ec3428681094e))) (q (q (w 0x208c2aa84fb097a 0x20724c6d15d03a2 0x457e088800f1eee 0x4f28adc4a722b5) (w 0x45848ad8021170a 0x34d42aa81d122be 0xc045d084a70d0a 0x456e22a8050827b)) (q (w 0x2634492915d0279 0x4f641181d1092a 0x1a745e883d31325 0x70c16883271b2e) (w 0x19fc2e186c0924b 0xb42492c555124a 0x9f43388c6314d2 0xbc42f682991066)))))) (q (q (q (q (q (w 0x24960e18031124a 0x21ec2f6c5ed21fd 0x2494719498da1a6 0xf4c8ad85e2924b) (w 0x26344bf892494d3 0x39c00781c30bd6 0x24962aa84fb01c2 0x20cc4bf9159164d)) (q (w 0x24940b981750fca 0x39c00781c30bd6 0x17b2492c4fb01c2 0x21d40ba85ed8e0a) (w 0x39ca492c555124a 0x39ca2f6c5550bda 0x24940e885ed02ea 0x4f407080e71782))) (q (q (w 0x13ec69f45ed83a2 0x249471d800e924b 0x34d45d084a70d0a 0x37ac40d492589f6) (w 0x2c9e267898d8abe 0x2e8424b892501ee 0x7442aa84fb0bda 0x4f640b8823027a)) (q (w 0x40e22f6cde31031 0x24960ac882713be 0x2da4efc13d0bd9 0x1b2c7d840b7814a) (w 0x11b47e086630f66 0x20cc43582f904ae 0x43fa5e8c8750fca 0xbc45e88d978e0a)))) (q (q (q (w 0x365a5e8c94b11b2 0x24be4188859125e 0xbc486990ff10f5 0x1ec49788d917a2) (w 0xc40a1807300f2 0x155409e800f1256 0x39c07089df09f6 0x13ec09f413d83a2)) (q (w 0x7444ef813d1256 0x365c40d413d902e 0x2634478829905e2 0x3dc27d8555025e) (w 0x2e8424b8b269257 0x13ec2aa89df1256 0x205c09e80f703a2 0x39ac10f876c827b))) (q (q (w 0x40c77d87b31f62 0x7ec13f8fc10942 0x3072495c94b11b2 0x9fc495892f820a) (w 0x132439386c69257 0x35b415e87b3034e 0x24ac1998773192e 0x132613f894b030a)) (q (w 0x43b209ec13d1045 0x15542dd8eb711d6 0x2cb2363c70109f6 0x179409e492b82ea) (w 0xe2c1198ba4827b 0x129425d49df8712 0x3d4454a4b278aa2 0x2f461858c2c952b))))) (q (q (q (q (w 0x367a60ec4450cd5 0x44ba735c2b31402 0x15444864e7384fe 0x19047488d68921b) (w 0x2d042fa8ba5103a 0x20540d48f8f064e 0x206c412869b0bee 0x312c75a890c9d23)) (q (w 0x1b142c484c5067e 0x1ae470e8582921b 0x190471486e50aa2 0x2436748890c9c3b) (w 0x26fc35c82051839 0x312c31f8211069a 0x244a8acc69b080e 0x456e36286a70aa2))) (q (q (w 0xd3c30a9159127d 0x13148ad8c4b069a 0x216467986530b12 0x1332486ce91121a) (w 0x3fc6314e918ce6 0x1fdc23f866aa2b3 0x45668ac8126a2b7 0x2e944698cdd1c39)) (q (w 0x1624262831d062a 0x1f74235881c9c3b 0x85c0af9158a2bb 0x2d028afc2f1174a) (w 0xaa270ec69b1c3a 0x12e42e551618316 0x7ac0f683548973 0x2d160748b44a2c7)))) (q (q (q (w 0x3ad28b2c5011a95 0x1a1a75ac31d11a6 0x8143355167894a 0xc0442c51698c2a) (w 0x45b682a8c62a2d7 0x12ea8b7c1750d8d 0x114433551718cfa 0x13028b9c47b0f4a)) (q (w 0x2e928bac5cb033a 0x337423d866b0c86 0x337460f5177862a 0x36b260fc315174a) (w 0x5cc3634dad8aee 0x1ac03488130fee 0xedc55a838d07da 0x215c42288b71116))) (q (q (w 0x19f454685e51c52 0xaaa8bcc55511d2 0x41ac445517b81d2 0x1a9c48989151026) (w 0x389c18d8e290ca6 0x23a433e8a8d1b52 0xd2c6d749138aaa 0x377e0ad8dde8697)) (q (w 0x37aa49dc4ff1275 0x18642aa84fb2176 0x236440c50bb9c6a 0x15544a1917d85e2) (w 0x6a453d517f9f9e 0x3148a88851167a 0x1b148bf87f9105e 0x1294546857706ae)))))))) (q (q (q (q (q (q (q (w 0x247471a90bb13da 0x36a4898482f8aaa 0x15544a184a51c02 0x6a41db8a7a9c03) (w 0x3c03980b694f7 0x215c10b916c816f 0x1afc6fe82f1174a 0x5d475b51318aaa)) (q (w 0x192c1a5516d89f6 0x15544a18ba50697 0x239c6d4911ca2ff 0x13ec2d884471c06) (w 0xf4c2f1511d8afa 0x2b1a1e9c6490382 0x214459e86e50c46 0x40446c915111a6))) (q (q (w 0x3e6a428c91d0faa 0x218c37282990c46 0x31442d915111a6 0x1f54362835710a2) (w 0x2a343fc8fcf123a 0x42ec4f684a50aee 0x155471a894305e2 0x64c33f82a890a3)) (q (w 0x16c248ec31b12c6 0x42ee27b8f9b88ee 0x3806700911d080d 0x3b288ec4a51519) (w 0x99405b5181819a 0x36645d28c1101c2 0x2c9c35f8f2f097a 0x123c203869d094a)))) (q (q (q (w 0x5d48b685bb1c12 0x1fb205bc55509f6 0x45bc4394f2f80d2 0x19f471951839016) (w 0x13e42aa8ddca30b 0x1a745d68b269bbb 0x1afc2e19184975b 0x27b28c2c5551b1a)) (q (w 0x38ca8c3ce350afa 0x15544c989ed1c0e 0x461627c91849c0f 0x303a7d4c57d1f51) (w 0x2c143d14c0f9dd6 0x2e923d1c1a9076e 0xccc3b54b0584ce 0x46261938e929dd7))) (q (q (w 0x3d1a8c5c15f1015 0x15042cd4f479cfa 0xda28c7c463231b 0x3d1c19691918486) (w 0x30fc02d872a9e8f 0x4b48a1914507fe 0x159c2cc8f31180a 0x387670e881aa28b)) (q (w 0x93a8c9c15f0ff1 0x3aec61f8959060a 0x31c42cc8f31180a 0xcc48c8424f8ace) (w 0x307c1db90eaa323 0xe341d08993106a 0xc6c2f29175107a 0x19ec33e869d063a))))) (q (q (q (q (w 0x465630788e912a6 0x444270ece1d1059 0x9fc4978fb10666 0x11fc7458598a223) (w 0x237a8cbcc1f08b2 0x21cc4358d69193e 0x264c888919710b2 0x3d6455a85e50742)) (q (w 0x254c178869d0c1e 0x23a434686d1064e 0x43aa64fce1d0ace 0xe34335884b167a) (w 0x17948ba8cdd0bea 0x254c307831b063a 0x23a434f867d0cf6 0x19ac23f8992967b))) (q (q (w 0x1f9407482690982 0x43ae0af81631002 0x9a42fa8c4d0fc9 0x43ac2cc84590cd6) (w 0x327c59e8849181e 0x1a3434e86cd0c46 0x159c30788e90cfa 0x31bc7e042699c3a)) (q (w 0x3ec48888297125e 0x307c539492f84fe 0x188c399866a967b 0x2cf45a0868d0d9a) (w 0x83c68c4b3d8c1e 0x2cf440d420f817a 0x9a4295859308b2 0x9a640a8e1d0ace)))) (q (q (q (w 0x20c407b819f1e19 0x250446f8d69064e 0x2a3c41e88350da2 0x20f634684c5122a) (w 0x35a446281cd202d 0x222c1db83ed1e16 0x19aa59ec4c5116e 0x16641b584590482)) (q (w 0x11fe23f87dc989b 0x5b423f91690641 0x159c3668623189a 0xe844c9883d167a) (w 0xa542f28ab5071a 0x38a41ab86530d4e 0x1a7434f868d0c1e 0x5b64a982f111d2))) (q (q (w 0xc865dd82a70981 0xdac120825322b5 0x59419089930c86 0x1a9c48a8857181e) (w 0x19f4714860f0ca6 0x254c17888e90d3a 0x188c0b28c4c88ff 0x5b423f85670d9a)) (q (w 0x23a44a9868d05e2 0x18fc416416d8c1e 0x90422c866b080e 0x594178836b0b36) (w 0x14ac2ac85510c1e 0x24fc416447f82da 0x447a23fc60f08fe 0x5b4295847f0ace)))))) (q (q (q (q (q (w 0x34620b6c82304d2 0x1b92134cbe5014e 0xc745d288d30c96 0xc541348ba488ff) (w 0x5c48aa4269863a 0x18940af880c8983 0xfda321c1d12316 0x23424b883d96ee)) (q (w 0x1e62474c93b09fe 0xdac73286591e46 0x24ee113865e922b 0x3cc48808c050f31) (w 0x2dde0b68826967b 0x236442c88d314d9 0xbc432f86231cba 0x29b647b86030faa))) (q (q (w 0x216c0b88f771a45 0x2562607c8590fc6 0x91412682f11e56 0x166422f8f3114da) (w 0x29b640b85950a62 0x247c4718b8f10b1 0x29b418d886b1aea 0x3a48fca0b0d4e)) (q (w 0x3ddc27f81711c4a 0x204c4348a6d9bf6 0xc6c42b915f11b2 0x247c43d888b0fee) (w 0xbc42cc8a0b08de 0x1a6c65b917c923f 0x206a626c8170abe 0x1f546268c6f8636)))) (q (q (q (w 0x2ddc48f84c51e16 0x11fc203491f902a 0x16542af8c4d9036 0x156426285951e16) (w 0x247e48f852b0aa2 0x133264fc2f111b1 0x19dc47887cf0076 0x199414c90df043a)) (q (w 0x1ffa2c8c5910cba 0x11a43d88bf5181e 0x58c2c8859308b2 0x180c3ea815902be) (w 0x2fd618a82f111ee 0x157c2c7833f1ab9 0x206c47b860317ea 0x2fd647b8619193e))) (q (q (w 0x20b45fa8b991035 0x3ccc13487dc97eb 0x29cc2ac845908fe 0x58c626855f0b26) (w 0x15442958159098a 0x2fd4416881b0ab2 0x9a640a8b77123e 0x206c13484c514c9)) (q (w 0x29b43fc4269905a 0x11fe40c881d0fba 0x356456e82df066d 0x24bc8ac847e85bf) (w 0x284450585950a56 0x2e9417882170ace 0x5c41c4447f904e 0x205423f8816923f))))) (q (q (q (q (w 0x99448f447f8636 0x29960df8ebe923f 0x206448fcae3123d 0x19c46bc4a6d9d16) (w 0x14c486f829917f2 0x16462b385410b22 0x29b65d2831d14d9 0x29b43218a330d99)) (q (w 0x24bc18d82f10ace 0x31ea321c2f10ace 0x190c40b4a6d8d1a 0x9a423f831b102a) (w 0x4164007447f82da 0x23a47bb8b2707ee 0x24cc046c08d1bf6 0x190e43583a1092a))) (q (q (w 0x23a656e866f1261 0x231223fc47f1035 0x3e0a498cadd0cde 0x12ea499d17b09fe) (w 0x3c245fac3a109fe 0x1b4419384c10fe2 0x14ac35f867d0d1a 0x2212607c5950b32)) (q (w 0x4512626c80d1906 0x166475d8c4d07be 0x30fa626c80d0ace 0x303c6264cb794be) (w 0x9a423f88150ace 0x13244974c0f82da 0x13043f344c98ace 0x130635f867d17ea)))) (q (q (q (w 0x27741c18be502f1 0x1a7c36883270982 0x284429586bf0d1a 0x159c6078a0b0b2a) (w 0xb220bcc47f04d2 0x2ccc74544c18386 0x45c435f492f82b2 0x1324497881893bb)) (q (w 0xe844ee492f902a 0x5645a288169423 0xf4c203492f925e 0x6a481f4b33801e) (w 0x209c4979192968b 0x5e423f826902da 0x3aec3cc416d9036 0x40c42cc8f31180a))) (q (q (w 0x159c1b583650496 0x9a682c83f682f3 0x2361d084ff0119 0xbc40b68bf31029) (w 0x11fe0b6816516ee 0x14ac32f8e930b29 0x1a6c49f86bf0c06 0x303e11381e8925f)) (q (w 0xda4193892f1059 0x5b440a816504aa 0x2cf223fcb7708fe 0x5942b3859908be) (w 0x5b45bb847f102a 0x29b45c1416d9046 0x437c5fc447f95ba 0x2e0c7918663081e))))))) (q (q (q (q (q (q (w 0x29945d2492f8c4a 0x9445bd437186e2 0x4b2532c36b06ca 0x30d47e4463d8c7a) (w 0x18f4127c24f0662 0x2a3c536cf310b32 0x131432986eb108a 0x2ae43604a8f82ca)) (q (w 0xdac7e482f11cfa 0x440ab4ab982ca 0x119c4a64011825a 0xdac55c82f10f32) (w 0x119c8c6415782ca 0x3aec31e8cb6967b 0x57c6028f310b32 0x1bbc785463d8ace))) (q (q (w 0x4ea626c4c516ef 0x18f44064cb780e6 0x3ec4830463d98e6 0x348c478906c9a47) (w 0x164a691cfb10e56 0x49a6aec4670a82 0xffc6b4cc5f1af6 0x38760af8b3d1af3)) (q (w 0x38744004e259026 0x1a9c6398e250dde 0x46446028cbc9c3b 0x159c0bc9157060a) (w 0x159c8ab417982ca 0xc14125836a997b 0x356410f82de9c4b 0x1c0c40d42dfa07e)))) (q (q (q (w 0x18d2749c58902da 0x20f275dc6cd044e 0x12ec007849700f6 0x222c04687f6907b) (w 0x190e32187e4811b 0x1de43bf8b4505bd 0x1654298859908be 0x2f9416983369d7f)) (q (w 0x235455883270702 0xec7c342d38cde 0xb4a19bc4cd099e 0x5c4264885b06e2) (w 0x282c3f3884b1106 0x368a169c59908de 0x5c418d80e9196e 0x3dc5fa87e705a6))) (q (q (w 0x1b3432c905709a6 0x3afc19b866f092e 0x1de43bb877f0f22 0x117c32186ef011a) (w 0x11644138a0b08de 0x16542cc852b0a62 0xfa40318398811b 0x2fe2169c46913fa)) (q (w 0xedc15b863903c6 0x1ddc3c387c705a6 0xade2348f190ed2 0x1a2462690d70e29) (w 0x3872046c08d0b12 0x202a19bc5950a62 0x3afc6bc88030bd2 0x14c4234845f066e))))) (q (q (q (q (w 0x1a9c2ca85990c7a 0x158470e4337811a 0x23419b85670aca 0xcde5528598811b) (w 0x5b440a8e930119 0x131486c408d8b12 0x16240b6808d1e62 0x19dc14c8954811b)) (q (w 0xadc1d984cd179e 0x14ac6ae853102aa 0x125435384690b26 0x41dc1268e4e86e3) (w 0x18c5ed801903b2 0x24c425088d50e56 0x13263cc875f07fe 0x21540ec82b90b7d))) (q (q (w 0x348c0318bdb0032 0x110426484cf07fe 0x16460aa85908b7f 0x4ec31ec0e9102d) (w 0xe645ed80530b22 0x3dc2df81070006 0xb4c1dc84c9099e 0x1da43bc87870e82)) (q (w 0x12543538d5d0a62 0x11a42c9812102b2 0x170430042d38882 0x180c0bf84c98b96) (w 0x2d6433281d9071a 0x16461ef825700d2 0x23459582d306e1 0x16240b686ef102a)))) (q (q (q (w 0x5b426286ef1e16 0x232169c81b0b12 0x206a169c2d32326 0xdc62c4816d1656) (w 0x89c40b8fd10531 0x23543668b470f32 0x19bc24b849f1e2a 0x13fc1d08d5d0cee)) (q (w 0x3c8c75582de8b7f 0x190e3128b45118e 0x190c42ac5e91049 0x357457d881d0b7e) (w 0x5b4169881506e2 0x5b42628b770b12 0x1a042e542d38b12 0x464c169881a86e3))) (q (q (w 0x282c825408d811a 0x19cc84784d285a7 0x20b22dfc8c5076e 0x234169881502f2) (w 0xadc41342d3a31e 0x12543538e29102a 0x15842b28567231e 0x13141698f0b05a6)) (q (w 0x11a48648f0a856f 0xadc295859b0b2a 0xade2c4816d098a 0xb4e2b085310b29) (w 0x1db4321cbf91275 0x117c1b4830505ea 0x166412a8bf317da 0x1bac44548c79e62)))))) (q (q (q (q (q (w 0x3cc4463888502f2 0x207249dc2d30d4e 0x34ac1fb42b7856e 0x11647bb883c954b) (w 0xe842ca85990a56 0x1f3a41ecdfb09fe 0xc0452b8c8b0486 0x35d400788530062)) (q (w 0x5b2558cdfb1eee 0x1c5257dc5892192 0x39f2595c3570bea 0x1e641b483050c86) (w 0x190e40a825517e6 0x15945958afb167a 0x1a9c16982b7107a 0x2342c4816d0d12))) (q (q (w 0x20f6505881c856f 0x203422d8c5f1af9 0x1fea57dc885107e 0x1e1449d4a8f951e) (w 0x2a3c0bc881318be 0x16641698afb0dd6 0x17d441341799e62 0x16240b681790f0b)) (q (w 0x4aa0bcc08d056e 0x1ac62f83ff1af6 0x222c409893ba31e 0x159c16986eb151e) (w 0x24ec4064a8f8aca 0xb4c5478885107e 0x5e441385f50aca 0x23415b858902da)))) (q (q (q (w 0x446bd8c5282f3 0x39f44ac90a305ba 0x1e6455c824904a2 0x2cf416987fb17da) (w 0x166422f85950a56 0x4616986a7118e 0x1a6c00885650c85 0x5e43298b3d0e2a)) (q (w 0x5b434486a705a6 0xadc04683570b12 0x5e61d08f748023 0x4600881650119) (w 0x23638183571219 0x164c15bc15511b1 0x2fb216eca0b08d2 0x190e2cc85950a62))) (q (q (w 0xe2c1c482391749 0x9cc0458171017e 0x133401d8106918f 0x19dc14188f10e82) (w 0x55429882990ef2 0x3fd43ce41079aba 0x16fc337849f0eb6 0x1cdc73e4779918a)) (q (w 0x206a478c79914ca 0x17dc413490d82ca 0x2a3e0088a0b1277 0x209a55cc5f70021) (w 0x4407a881705ba 0x2a3c0b2881b1572 0x2a3e6d5881685bb 0x1d842df85eb1161))))) (q (q (q (q (w 0x282c22d853107fe 0x72c2cc85951e62 0x13341d981068a63 0x164c0aa82990cee) (w 0x3d440b410788d2 0x39122dfc01101eb 0x16fc42c884901d2 0x14c40b28827020e)) (q (w 0xb7409080111572 0x41e00885fd103a 0x391216ec52b0b35 0x14c6432885312ae) (w 0x2992081c1032085 0x541cc45bf9cfa 0x20623b0c3ef07d2 0x1e246574afba1c2))) (q (q (w 0xfa42088b2b8ec2 0x209c234859b21ca 0x41c00884950bee 0x59464d881a96b3) (w 0xd86250836096ef 0x2d640ac8b770021 0x1cc41b0871c96b3 0xfa41f7801500da)) (q (w 0x2aa2036c3b7165e 0x42083c10716b2 0x23c2083c10721e6 0xc041b24361967a) (w 0x1fe25acc3271553 0x41c8c9810711c6 0x313608387f896ef 0x272265bc0ed1d4d)))) (q (q (q (w 0x348e145831f1b0a 0x131e33984c70ba9 0x744413808d1035 0x1bbc4ba9106811b) (w 0x1b1407b881b067e 0x2343298bc5024e 0x7446268b770022 0x32dc425408d820e)) (q (w 0x12945058ae50526 0x214c799897516da 0x28646a391071896 0x31437783492296) (w 0x1b1404688471092 0x2ddc0088589098a 0x209a046c10703a2 0x3c8c3bb40c59572))) (q (q (w 0x20b416f86250efa 0x166479880c508be 0x20940468a1996ee 0x2312046c10703a2) (w 0x16c77a4ab99206 0xef4169812d187e 0x1664798812701f6 0x253a02dcc4d1572)) (q (w 0x92485182990f06 0x295c18086430cb2 0x240c266805b0b32 0x20940468817189a) (w 0x423a02dc10703a2 0x132c6bd80130f7a 0xffc3ad8127025a 0x2362b08565195e))))))))) (q (q (q (q (q (q (q (q (w 0x2ddc57d42d3967a 0x16c2628f0b0abe 0x72c2a0808c8cb3 0x313402d8b770022) (w 0x2c4009825c811b 0x322c10d828301fe 0xa7c14c8127025a 0x166c52b83012146)) (q (w 0x196400881cb011a 0x313402d82d3189a 0x205c00881cb16ee 0x16e08381d1104a) (w 0x31450585fd10b5 0x2e1a046c01116ee 0x3dc0468b71127a 0x3134008805b024e))) (q (q (w 0x93a058ca19011b 0x3cc45bb88690ef2 0x440e5808d0162 0xc9c72840c5989a) (w 0x93e17890a3020f 0x1a340ab425da1b6 0x2b746ac8f2306b2 0x31465e8625122a)) (q (w 0x14ac07b825d10d2 0x16642ca8f31024e 0x2ddc008808d0162 0x2062046c05b189a) (w 0x287451240b196ee 0xa2c6918a270316 0x4402d80b1018b 0x13140468f0b189a)))) (q (q (q (w 0x23473d8872811b 0x442f5801100b6 0x22c450e80ca82af 0xb4e691891a84bb) (w 0x3dc0658a6d116d 0x14ac12e82d3024e 0x27bc35f425d8b2a 0x3dc065824f116e)) (q (w 0x194c0628715024e 0xd5c2ca852b04ba 0x31342c4868902ae 0x4402d80b1011a) (w 0x2340628f0a811b 0x313400884c50162 0x46626815f00b6 0xa7c14180ff149d))) (q (q (w 0xc0414c81271916 0x23687a812c80b7 0x359202dc30100b6 0x20ec43090d11f86) (w 0x2c600888a702da 0x460c41987a310d5 0x4848b786c712ee 0x34c433e8a8d0022)) (q (w 0x1c048bc85550c1e 0x1e8c3fd40c58162 0x45e43fe88032306 0x19f454680c50e02) (w 0x2c42aa860f1a62 0x55e8ca8832818b 0x20740b6ca7b1049 0x2a340628157049f))))) (q (q (q (q (w 0x15543078d310cfa 0x45d2062c0b10e02 0xc7412ed1771326 0x3634062885905a7) (w 0x19f434e867b0e02 0x2c42aa860f1a62 0x21ac53d8800818b 0x36a4419885910e6)) (q (w 0x1c046c680c50636 0x183c698867d151a 0x16da062c0b10aaa 0x9042af917321da) (w 0xd940ac8dff1282 0x1c046c682f1065e 0x183c698869d0d1a 0xe3451e46598aaa))) (q (q (w 0x45e432c88188ef3 0x196606280b10e02 0xd94120815922e5 0x1e0e380832f1bfe) (w 0x1ffc3d1c3b71479 0x1e0c418886310b6 0x36a4190838d1326 0x2a3406286591226)) (q (w 0x34c4178867d0d3a 0x2c42aa87011b1a 0x4441140b18c1e 0x1a7c0978a48818b) (w 0x38a47ac88f31ece 0x1b1c3078e271d5a 0x15548b7865989f6 0x1a7412e47838e02)))) (q (q (q (w 0x3ab418e867b0cfa 0x1554400860f1c4e 0x15540ab425d8e02 0x1c0416947bd8e02) (w 0x19f433d8e270c1e 0xb4e2aa8ead0d3a 0xedc0358ccb1569 0x1ef4169886b1092)) (q (w 0x1554058878304ba 0x23ca12ec0c50e02 0x13ec71c8d350b92 0xa2c380855501d2) (w 0xc841db87788f07 0xc6c33e886b1002 0x183c7138ead02ae 0x1554058825d0f06))) (q (q (w 0x21ca0abc0c50e02 0x976062815705a6 0x99c12e831b1959 0x2c40ab887316f2) (w 0x55e06287010aaa 0xd5c38085550cb1 0xe343d1881c84bb 0x1966891917485a7)) (q (w 0x1fe432c82d31049 0x3ab433d867d102a 0x2c412e860f1c4e 0x9760ab80c50aaa) (w 0x1fe4169906b1105 0x3ab433e8321102a 0x9743c1860f1c4e 0x1c042aa80b102ae)))))) (q (q (q (q (q (w 0x38ca058c5f5018a 0xfa4462838d092e 0x16ec2da84590abe 0xedc2aa817509f6) (w 0x9768bf882e82af 0x69434b824d1855 0x40fc56e847f05be 0x1f5430c8e0085a7)) (q (w 0xb7e2aa8e351286 0x1802190c98d1261 0x206a23fc6890162 0x5cc2d946598e0a) (w 0xdac05781d88d2f 0x1e9c10081ff08e2 0x103c7de877717f2 0x9547918b831c2a))) (q (q (w 0xe345dd40af8c4a 0x15b48168d0088e3 0x1de6312892f0cc6 0x7623c1c6752089) (w 0x1ddc0ff87a7200a 0x198c2078fbd17f2 0x1e9e3128f231706 0x97416fc2df1001)) (q (w 0x204c8b6840684bb 0x2d1416947bd90f6 0x197422c85b10abe 0x9743de82d38c4a) (w 0x2c9c35d86030c32 0x2a3433e84f70742 0x1f923dec8270aaa 0x90412b80491cfe)))) (q (q (q (w 0x1ec72d877907ee 0x3ddc6ba800f1092 0x1ef438290d31002 0x2c9c00886a7104e) (w 0x2a3425384f70742 0x42ec20347bd8aaa 0x13dc1d08b27230e 0x2a3433e86bb0c32)) (q (w 0x44c443d47d58aaa 0x180c41387d505a6 0x2a3433e84f70d76 0xb4e32c87bd0aaa) (w 0x209c12a899f229d 0x13dc1d089dd05e2 0xb4c2aa8a8d0cfa 0x2c423f8815018a))) (q (q (w 0x443c1ae8a588f7b 0x16cc2af8ab10532 0xc472d8301170a 0x255c45e8f77001e) (w 0x2a3425384f7101a 0x1e0c3e747d59b12 0xc0401883630532 0x42ac4098f77001e)) (q (w 0x1b04104819c905f 0x20bc5c186030b96 0x67612a83a1052a 0x2bc104c9551025) (w 0x125435387d5033a 0x2c9c6c483df0022 0x1a0433e84f70742 0xb4c2aa8a8d094e))))) (q (q (q (q (w 0x9543d3882c815f 0x1ef437680af104e 0x1a9c40a80c505a6 0x11fc1ef80b10022) (w 0xdbc68340af904a 0x2774058c685174a 0x3c9436482b4833b 0xb4e6068b66856b)) (q (w 0x11fe33684cb0ba9 0x404197909d1f75 0x1e9e0ae8aa88d93 0x16a3dec4a11de1) (w 0xefc563405b82ba 0x45fc42843bf81fe 0xe2216fc2df0fab 0x204c0ba8d9720fa))) (q (q (w 0x3142aa82df10f6 0x22ba417c01121a6 0x161a424c8711ea2 0x13ec8b68deb175a) (w 0x155416f887b1026 0x1314869882f1092 0x327c4a1482f8022 0x1bb470048498aaa)) (q (w 0x186c30c85551286 0x18644f048519c6a 0x23ce34d8e350dda 0x2124479834d0ffd) (w 0xd5c71a88510c36 0x2bc41780c5105a 0x2b1c15c85da905f 0x1b3c3368ee49093)))) (q (q (q (w 0x189442448f38c4a 0x17f440e83b7104e 0x240e41780af0bee 0x23a20abc70502ad) (w 0x55c43a8859131a 0x17f440e84fb0aaa 0x240c3fc80af0bee 0x2212481c0c5105e)) (q (w 0x20720abc87502ae 0x1894367866d1dca 0x2bc2fb85fd02ae 0x20bc06289030ff2) (w 0xfa41c8872682af 0x16cc22c90ad1e52 0x33ec1db8fc50abe 0xcbc3d98b2f04fe))) (q (q (w 0x11fc6ac47b385fe 0x1ecc442862511ca 0x9fc4928299227a 0x198a23fc32f1c22) (w 0x16cc79f845904a2 0x2b1c2ed855f0072 0xcac43286251262 0x176a3d9c3b70662)) (q (w 0x209c3128ac71a42 0x13ec0e583b70f66 0x50a3d9c81d064e 0x38cc24b8b6701ee) (w 0xfbc1f48053071a 0x3f142af85b308b2 0x207427d8555076e 0x155423f89250f66))))))) (q (q (q (q (q (q (w 0x55c41785fd09f6 0x55e05780c50bee 0x9443bb86091705 0x11fe0d88f3f0eb2) (w 0x110456385db0072 0xcac3128f23076e 0x55c3fc46098662 0xb7c104806e82af)) (q (w 0x1be008849521a6 0xb7e4298c2310e9 0xc844258c2310d5 0x15540ab806f05be) (w 0x17f406284fb0bee 0x64c742406f815e 0x13ec10488571742 0xcbc47988268413))) (q (q (w 0x64c7428da88643 0x23ca3d9c84b12a2 0x1ecc19085310c12 0x1bc1ab88510412) (w 0x55c0e584950bfa 0x2bc06285f70aaa 0x55e382891c80df 0x206a037c06f0ff1)) (q (w 0x4486982098faa 0x2b1a190c0c5105a 0x4047be88df0d96 0x1841f74531876e) (w 0x1d643bb871d08ca 0x19b4367821f0362 0xefc7918ee50bb6 0x14c441386250882)))) (q (q (q (w 0x72c1db8ee10642 0x17f444541b18bee 0x82600890d30412 0x24dc2e884c70569) (w 0xafc49d86251092 0x824080827f1efa 0x16d215ac0c50362 0x13dc1d08a8d033a)) (q (w 0x2064474855f103a 0x209c40d85550e0a 0x17dc0d88209056a 0x1b2c269419d818a) (w 0x6c60808fbb158e 0x155440d8157102d 0x2bc037819d018a 0x1bb4861871882af))) (q (q (w 0x6762aa88bd1c6a 0x1eb41f7875d1ddd 0x176477b857108ca 0x237c5b38673093e) (w 0x1841f64209876e 0xd9c5c142b58722 0x41ba190c25105fe 0x78e0f182491386)) (q (w 0x11fa02dc1cb00b5 0x16c05743918662 0x1c7202dc06f02ae 0x15c477b87ab056a) (w 0x2b1c269849f0876 0xedc0808b2f142e 0x189c10442b59dc2 0x8261db8ac70c52))))) (q (q (q (q (w 0x436c178810706c9 0x82407b815d1402 0x4415a819d102e 0x41e06285f70396) (w 0x43ca0c9c193102d 0x31c423f4107820e 0xef426581e3207e 0xe420cec6251e46)) (q (w 0x40b4472856d0656 0x6742ed85d50cda 0x18941df8f2318a6 0x16c08386c9104e) (w 0x2bc2fb81cb0d4e 0x16e412806f02ae 0xdaa037c33106c5 0x2be178815d16de))) (q (q (w 0x25aa083ca710e4d 0x20c4083828b0386 0x57462988e301f6 0x257c41a883f0062) (w 0x1b042e482ae81f7 0x48486a825c82af 0x16c00881d1027a 0x15546378c6c833b)) (q (w 0x31432c80c5033a 0x9761d685ca8413 0x186430d8b3303e1 0x37f4361869f0d3a) (w 0x196440d85c10636 0x155410480e301d6 0x67602d80c5033a 0x440e888510279)))) (q (q (q (w 0xf4c4e4401180b6 0xeb44c98157001e 0x19f434284a7094a 0x13ec0748da91a6a) (w 0x1fe409ec5550b82 0x16c06283570022 0x20540578157833a 0x2be0ce805b0bca)) (q (w 0x762104c19b04b9 0x20543fc806b16de 0x2bc71382b102fe 0xd5c008813d0aaa) (w 0x2be02d80c5033a 0x16c09e8d770ff1 0x3140ce83570022 0x6fc5b68f8484bb))) (q (q (w 0x205483587ff001e 0x16c2e082a31392 0xd5c00880eb01c6 0x55c83580fa8547) (w 0x2bc12e82a31c4e 0xd5c008813d0aaa 0x207402d80c5033a 0x16c2f4805b0bd6)) (q (w 0x16e0e783f08023 0x13040df89c91601 0xda419388cb0592 0x193a057c28b02ba) (w 0x8dc2f080c5889a 0x1b9433e8f0d09c6 0x13b426d40fb8dc6 0x3f74167413d8af6)))))) (q (q (q (q (q (w 0x676043904682af 0x2e3c51385c519a9 0x128c27284da839f 0xa8e27a8e2c84bb) (w 0xb3c7df83272225 0xe462558d3a856b 0xefe27180f70251 0x74a1e9c9b30961)) (q (w 0x684805447f8026 0x295a298c2bb098f 0x20b22e4c16504aa 0x18262a185e1934a) (w 0x182a32cc5f51111 0x10c474846c98826 0x8cc59447199a02 0x1d763768cf08eb3))) (q (q (w 0x1afc06a82e30295 0x1014475848e8f57 0x12942a78a8d0806 0x1a7435f47ad912a) (w 0x1f5624a88208f67 0x1f544c087ab1c3d 0x21ba3d5c54f0d3a 0x23b2417c86d0022)) (q (w 0x12945d0852905c6 0x1afc40f854f0d3a 0xb8e3d5854f0d3a 0x1eae0958ce307dd) (w 0xcc030827f1ff5 0x20fe093812d0532 0x40ea428c011103d 0x189432e485382c2)))) (q (q (q (w 0x215e409880b101a 0x59e40d81670fb9 0x52a476c04f05a1 0x7c20a5c69d1bce) (w 0x1afa479cae3190a 0x138c1ec88f3063a 0x3406a814901b6 0x26042a784050296)) (q (w 0xb8c27684a90d3a 0x1b0a06ac7050aea 0x78206dc615063a 0x1f408e41498b8a) (w 0x25d416482930292 0xdbc1bc8ba5036e 0x20e20a4c6bf0d76 0x5643f588071d02))) (q (q (w 0x3540ba814902ee 0x52634e854f0e0a 0x22520a5c49510a1 0x52424a814b223a) (w 0xb620a4c5030a9e 0x244443f42d98aee 0x56406a87eb100e 0x207a479c17502ee)) (q (w 0x244e414890395be 0x24564078adf1009 0x52c47984951225 0x20820a4c14911e6) (w 0x2dd443e40d581aa 0x140c3f4914d172a 0x224444c8bcd165a 0x140e24a8589112a))))) (q (q (q (q (w 0x1fcc45c824116e9 0x2b8c5e68b2d0712 0x13dc44388b31182 0xb64382850315be) (w 0x74435f831d0292 0x1a742a789630242 0x20a2281c0d50e0a 0x140e38285030d16)) (q (w 0x20da479cbcb1081 0x23cc69384f91796 0x12540a485030e0a 0x247c5d2450381aa) (w 0x1a2c2dd880f0f5a 0x125435f831d0292 0x1a742a7870501aa 0x45bc05b41498a06))) (q (q (w 0x2de382880f112a 0xf7c05b8d331229 0x125428181491216 0x2de06a814b01aa) (w 0xc6c0cb8ae30709 0x13e441440d598d2 0x140e2258f788293 0x20a23d6c9490705)) (q (w 0x23ce40f801115be 0x1ccc13d8a130591 0x1c140cb8ae30706 0x2f34634828b0636) (w 0x24561e384da9227 0x2a5a3d2c5790f49 0x10ac3618bbb063a 0x1c14240839d0c32)))) (q (q (q (w 0x247e2bc8f9a873b 0x3dc465885791c0d 0x2dc41084a309ca 0x23ce479881f0e0a) (w 0x38fc83c81171c85 0xd0c0a749258516 0x12ac08b82cb01ba 0x187c36143438526)) (q (w 0x13b411a84dd0b3e 0x13742d48d448c3f 0x187c57c8fdd0af2 0x187e3828bcb016e) (w 0xdbc30f867d1a85 0x38dc1658e43059a 0x2e9230fc7051796 0x1afa497c36f12ea))) (q (q (w 0x1a14497897b166e 0x1c145e5861f0cfe 0xa4416187ac8c3f 0xe0c17789488587) (w 0x2dc0a686bd1e4e 0x852161c7050586 0x1ad4007818d0036 0xe0c57182c71a8a)) (q (w 0x1c14161869f1292 0x187c05b83430232 0x113c226823e8587 0x167c2d484db080e) (w 0x106c20347ad8aae 0x24de26d85b10886 0x212a49dc2990fc1 0x24ee49d80670532)))))))) (q (q (q (q (q (q (w 0x1eb449b857913d9 0x13b449d8124926f 0x9f43d68f59126e 0x2e9405881b70592) (w 0xb0c178836f06f2 0x2494078861f01ee 0x1c145e58bcd02b2 0xb0e47984ad016e)) (q (w 0xdcc4a4837914d5 0x6c30d821486e7 0x40f4367401b831a 0x6f4405818d8c4a) (w 0xc9c571801b033e 0x3efa1bcc80d0706 0x19fc4bd86bf0b52 0x4644ad81bb125e))) (q (q (w 0x204a30fc7051796 0x1134335437986f2 0x16a42d6840709c2 0x362c36185570b3e) (w 0x3c41a1814d06e6 0x2dc47984ad124a 0xb1c1bc87051796 0x38841c18ae30036)) (q (w 0x1c145e5814d06e6 0x3c41a1861f001e 0xb0c47984ad124a 0x17ac42b401b816e) (w 0x5fc0f08089173e 0x9f430185f7053a 0x6dc3d682c91eb2 0xbc41b78ba50162)))) (q (q (q (w 0x1ff45e68e210036 0x1c145e5814d06e6 0x3c41a1861f001e 0xb0c47984ad124a) (w 0x1f54479401b816e 0x245200dc01b0113 0x2b52058c57909da 0x30cc0eb40f18e0a)) (q (w 0x56c3ee429d8346 0x178a161c857024e 0x1804163c5c10cc2 0x110c87f8315063a) (w 0x1c143d285b7088e 0x2242bc801b01e2 0x19f463d82c2862b 0x110c27084db01ee))) (q (q (w 0x15e422c85af08f6 0x2e245cf8ac88587 0x389a1a1c813101a 0x202c1a1860f183e) (w 0x20d21a1c7050ff6 0x4b41b9c7df1382 0x1c14161834306f3 0x1642161c17702b2)) (q (w 0x200c3ed880d173e 0x17941bc83438ff6 0xc540ac81770586 0x6c04480f11c42) (w 0x2f7c0bf847081e3 0x186436182f1053e 0x2dc38280f1080e 0x6c489881711e6))))) (q (q (q (q (w 0x6c489881681e3 0x75c01c8bf68587 0xc5612082b30252 0xc54238c06b1039) (w 0x127414c82f1070e 0x1c8c0c284b10cee 0x16b61858186862b 0x126c3ce82990ea2)) (q (w 0x12c41c9838f0cee 0x20d42168723096a 0x11c409445af880e 0x209230fc0f708e3) (w 0x2b8c62e861b174e 0xe3433982b317ee 0x61425a84b11912 0xc54238872302fe))) (q (q (w 0x14ac05b87050b5e 0x125400d80f10aae 0x202a18ac2c311e6 0x87440685d70bca) (w 0x3f440d181d7048a 0x2f6414c879900b2 0xe3c33b86730936 0x1c8c0c284b50962)) (q (w 0x1fec4018407085a 0x5640bb83788347 0x155c16181a3062a 0x6c05b80f10a56) (w 0x155c1ce40f191e6 0xb0e2958fe88347 0x101c276891f0162 0x2dc38289130346)))) (q (q (q (w 0x23cc07880890036 0x13b42bc8d248037 0x8ac08a88208163 0x5d438283f3174a) (w 0x3c624a801b0a0a 0x2e543bc85e91121 0x24ac5e6888d1126 0x101c41b884d0162)) (q (w 0x1ec405b86a71132 0x14140ba8705162a 0x35407885550036 0x2f2c00d81750e0a) (w 0x440c00d81750e0a 0x2dc3828505162a 0x161a078c01b02ea 0x2d545d2822b022a))) (q (q (w 0x16d475b85bb091e 0x5d43d880b70e0a 0x6c5e6892b01e2 0x1fac5e48926816f) (w 0x2d720d1c495113e 0x207c0d186031eb2 0x81c1a383890482 0x2f2c5e680b709e2)) (q (w 0x5d438285891256 0x13ec05b41a38036 0x35205bc01b0346 0x35600d81750e0a) (w 0x22427881151a6d 0x15545e58bcd01aa 0x6c0ba80f1016e 0x1d640e2401b8e0a)))))) (q (q (q (q (q (w 0x136c34085e28113 0x111c0448601016f 0x2c6c2bc85b90886 0x1c147a18d37080e) (w 0x155c27881750036 0x95c33140898a9e 0x5fc0ec40d58c4a 0x105c0348b951776)) (q (w 0x20dc3f484850836 0x3adc7ad887d080e 0x5d427885b50aea 0x105c5dd40f18e0a) (w 0xa5c0bf84070836 0x1b0a0d1c2f104fe 0x1c1475b81a3214a 0x13c42da85751eb6))) (q (q (w 0x21920d1c70502ea 0x20c43f184850b22 0x6c0d1840710b6 0x3d6c22c8eb71a26) (w 0x5d427885b50aea 0x22604488170e0a 0x3adc7ad8407090e 0x5d427885b50aea)) (q (w 0x25120d1c4ad0e0a 0xbe447041c588fa 0x8ae2bc8406840f 0x1c1427881750b72) (w 0x22218ac54f0aae 0xc540d184ad038a 0x36e404441a38346 0x1c142aa89450af2)))) (q (q (q (w 0x123a044c4f102ea 0x54c07886c71c12 0x3d6c2da8eb70aea 0x5d438281a30112) (w 0x15e46dc408989e2 0x8b413d894501e3 0x2b5c399838521fe 0x5d404490950636)) (q (w 0x282044c70509e2 0x277c5ea84871cc2 0x51418e8ba5118e 0x9cc045838b0712) (w 0x2220d1c1750e0a 0x241c7ad41c58bee 0x13c40d181c5091e 0x34ea0e2c7050112))) (q (q (w 0x43c7c684ab0bd6 0x155c7ad8e0901e6 0x1c14278908b038a 0x261a0e2c1750112) (w 0x13c40e2813f1ac2 0x398476041c582ea 0x1c141308759038a 0x71604484f102ea)) (q (w 0x2d5213dc57505c5 0x5d438284f1174a 0x1c1413d81c5080e 0x180c35e41c589e2) (w 0x216c3f188651792 0xc9c27080f711ea 0xb7c5e487e085c7 0x6c1ab82e31096))))) (q (q (q (w 0x9041c281a32116 0x180c58d80890716 0x5d42dc84430d7a 0x1c1427881c50af2) (w 0xe2c1c2894905d2 0x5d43828089174a 0x9843ac81e08347 0x68c0428ec10052)) (q (w 0x1384089810f001e 0x7142bc85b90886 0x1c1427881750112 0x13c413d8faa8113) (w 0x1c140ba80890162 0x68e13d84068113 0x1ff20e2cb150162 0x211a16fc12711b2))) (q (q (w 0x6c16f885d17be 0x1af418d82f10aaa 0x3dc1fb838d0b86 0x8d40ac8de91e3e) (w 0x101c48f80b10af2 0x224673800f1cb6 0xb7e38284ed04f6 0x13b4240803f1bdd)) (w 0x2fbc35d42e3879a 0x155c1e682e30c32 0xb7c00784ed0e0a 0x5bf)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(8,139102516093015),(11,8120885333),(13,139103321989303),(18,8707881124070914588813),(35,13825794191),(45,2951807851953010319399),(54,255041945181172799619350069264),(55,571992890830880815),(65,7969916788280344584325),(68,1139534415212847257),(70,270245116848054277),(74,1144014922813980820),(81,869298644213735593),(87,76473081310645591086596121),(88,9445746393866841956512),(90,2662693),(91,71939609662750368669941926),(98,1080995317645107374),(101,1040432131384615062),(103,108312298430598),(106,4685981958110336851985),(109,9445872508950931841197),(120,77379554463065167384281233),(122,959372834844647476),(125,633902377990552206066352316566),(129,1787976884513071108),(131,14942191480071398768646),(158,9408852905719624179910),(163,16643711061),(164,123709622493304),(165,16979533911),(169,1013429776953229457),(171,69520835587228885514117270),(179,105562780213273),(182,8485894127209840713753),(183,53332488618049),(188,990909029500002452),(198,572019281995743270),(201,11342749748),(206,7969952817074343690373),(209,77380587521266242058567884),(216,4685936913317299150873),(217,252558206272996199300352745478),(220,6494042136800291659911),(226,77380587521266242058526880),(231,9445881522749202423989),(232,1139537711398584407),(241,314474250848354249429421137967),(244,4648863265240792809516),(254,1157557610485874752),(259,21102731796260786667618108036480024580),(260,1062973771169046661),(261,1148557007965921332),(263,62871669742819887916654734),(264,9445872513898734149806),(272,30239925592079),(274,77380144799410671112683673),(277,1013432526336352460),(282,1013428127551529110),(291,10773137257317372592132),(295,8486403041664314974233),(300,4686035998007800537120),(302,1013431976379195590),(308,539807146797449369332682391687),(317,9445872500154771898583),(324,441397847418920998),(334,4686022459718040092679),(337,1148557009912258713),(346,65289927183391671882604654),(347,51130982113313),(353,14832787541),(355,8781690619463804051628),(361,3800421132488084480022),(364,77380661420837475651690679),(366,121502545084448),(367,76472860093842898354847876),(373,124258908332187),(374,563017031214342189),(400,38387564200831633959829549),(402,954863736451145863),(411,1080917243191697440),(413,1432213955031851062),(414,4648867771589467684908),(415,106115690905654),(416,572024227247915055),(417,74962256154074684069117976),(421,9445881507353221144751),(422,140200551833772),(424,5192928284428276736184850864062638),(432,34155733477830425617817632),(435,490925348289396781),(438,869299743725363377),(440,129756533653668),(441,7379454317793766481929),(444,7379454317793766539289),(456,569520428118590073068315631753),(458,14905541237437054328885),(463,126452360945775),(479,8191322758108934250504),(489,50583239622709),(508,1459209714809741316),(510,9445881489759290073248),(511,224306412503116),(532,15905980557),(540,38387453479846891496267846),(543,9408979020801700700329),(544,572019280922140745),(570,1315081331319046148),(575,216195324652363781),(577,118211661054084),(580,77380144799411771564171424),(581,76473450434699700238286993),(585,1080987069898621072),(586,16979255381),(604,584376011005927966967250436260),(608,1040435979809603719),(611,17531453724441157293981700),(612,74962256316221865793487012),(641,552187756411311228135876927621),(646,1148557009375469774),(649,105015844151468),(650,9445881522747122237628),(653,572007736318550042),(662,9445881522749269852353),(664,153522096325138618491951267844),(697,4649007398023202455628),(712,614090801233340453610114588689),(726,10773173287763390537732),(735,14905478154053029838880),(740,508960088569323561),(750,131405062922374),(752,139646366089276),(758,12214345781),(772,139646366130236),(776,9445818464105330745520),(783,109961296551961),(798,117108257234996),(801,1837530776884461600),(812,138554639351880),(843,68010268698602297355346065),(844,980486898678163469707078221865),(868,1639371844329447468),(908,463918595811434566),(909,213856219611140),(910,216055242866692),(911,7423676388582859890083266424193084),(912,218254266122244),(913,50583239565348),(914,213858904293420),(915,222652312633348),(916,3318039),(917,224851335888900),(918,959366236768223379),(919,21761550277852453192908804),(921,9445872508949119860913),(922,77077322904563873509220500),(923,508942495712141344),(924,106113677860960),(925,3186967),(927,3252503),(929,1153060608666992819),(930,3350807),(931,7969898772232432918537),(932,761192459464155268),(933,508966136890007593),(935,3219749),(936,3252517),(938,3350821),(939,3186983),(941,3252519),(942,77078356133924276428062926),(944,11953868506118054551622),(945,216057927548972),(946,30829748465705265861550086),(947,217707194990636),(948,213861052039244),(949,222105241501740),(950,224854020571180),(953,33539064520742),(954,1319596477093814276),(955,216060075294796),(957,3187007),(960,14905478154053499658272),(961,56629077106735),(962,1646704),(964,3252549),(965,3318085),(967,3187015),(969,3252551),(970,3318087),(972,222657145061452),(973,26643054691),(974,217709342736460),(975,27381252195),(976,418877101442646084),(977,3800421132488487018521),(979,35738289086489),(980,3318097),(981,549710364953505967435875033096),(983,3318111),(985,1153060607593504956),(986,3187055),(987,37936372719621),(988,1148557008704118973),(990,51682885181459),(994,8338811117012024787004),(996,2213848004917117108228),(997,77380661294669605875671081),(999,2213848004917117394950),(1000,1148541615004664012),(1001,140202833862860),(1002,16980295765),(1003,1148555906575147156),(1004,99517144924307),(1047,9335016377178527531072),(1054,900782054391398432),(1055,3173168776439746789401),(1060,4058747614811174461495),(1063,9445872513896586518693),(1064,139096341798996),(1065,35737685008401),(1066,1646694),(1109,2292135137996457148764911801876486),(1122,463922444504809545),(1124,689131017068421254),(1125,104465887043734),(1126,69827377741886),(1127,97309530816520),(1128,563009333223923780),(1129,140200686117036),(1130,69825297276990),(1131,110511187443849),(1132,4026982453),(1133,9408812373322977894598),(1134,463909248217432086),(1135,463922444504735766),(1137,47832447057945),(1138,572024230469492798),(1139,1153061708313116883),(1140,6752080350259691896919),(1141,1153060609002791125),(1142,7342659925882862485639),(1143,67624126308374),(1144,34155475169369098644021280),(1146,34088551882774),(1147,1153061709319864540),(1148,46733808082977),(1149,99516071190662),(1150,968391031027835033),(1151,968391031363379333),(1152,4362510386),(1153,139104932864084),(1154,1148557009912430812),(1156,977365239832674376),(1157,977347095474798616),(1158,12885696545),(1159,8117540287063797440665),(1160,40134322102289),(1163,192970331111500),(1164,7969862718693315772512),(1165,1148557009375428796),(1166,9445872497404247711913),(1168,77077323035185857238147232),(1169,572019282331172911),(1171,977365238222078024),(1172,7969682573058013659200),(1174,9445881521099398504638),(1176,4685981958111276752969),(1177,7859218306690127929497),(1178,1040449724912705683),(1180,968384434159108228),(1183,1153061709319864508),(1185,1148557008301686972),(1186,139103322218702),(1187,3172948079714691497988),(1188,106115355779241),(1189,3691421732),(1190,626473224678613065226743316512),(1193,1153060609002799292),(1196,3320765255823988736044),(1197,968374537145360519),(1198,117110606307475),(1199,117110136283270),(1200,100617260548159),(1201,9445872513898734166197),(1202,990910129817165977),(1203,27203967257159742351622150),(1204,9408978994412616229012),(1206,105007722922016),(1207,105015844151461),(1208,9445872508950931939516),(1209,824250001341333636),(1212,7822144650911939199040),(1214,1639378441399410732),(1215,116010759012502),(1216,1139534415481462938),(1217,77380587521269540660576461),(1218,5704810547),(1219,968358042658717828),(1220,118207768879236),(1221,100615582834820),(1223,68727664771125),(1224,69827377766453),(1225,119861063303365),(1226,130306960736462),(1227,972894631594893460),(1228,959350843269759108),(1229,117108257235078),(1230,508942496181854240),(1232,7969898751338826875025),(1233,972894631594500229),(1234,69827377725500),(1235,571992890495336480),(1236,1139529467276443853),(1237,8117549295912521187534),(1238,571992890495352870),(1239,869298093920936096),(1240,572025878327337013),(1241,5570527285),(1242,83023128215684),(1243,201766424133708),(1244,33854018585810625662386222),(1245,4685909891719199383577),(1246,38387195238940657437827113),(1247,1153061709319880926),(1248,900803498021822473),(1250,31131979875570177766735876),(1251,3320792278522472734724),(1252,139100905971886),(1253,1148524020133937302),(1254,32989040255012),(1255,100617461989524),(1256,572010484829143110),(1257,34088551882790),(1258,106115020243117),(1259,106113677393944),(1260,53332622876704),(1261,3320765255824928448516),(1265,69827377856604),(1266,571992890495377446),(1267,6644473924),(1268,1139534965237235890),(1269,6510256210),(1270,139104127500494),(1272,5570469924),(1273,68725651284021),(1274,508960090381426720),(1275,140204578291884),(1276,4612122903328927907865),(1277,508942494772543496),(1278,508960089106333704),(1279,4169401049959085973529),(1280,100061396803607),(1281,4503229787095153064152411465392153),(1282,4685909891719534927897),(1283,30240126844950),(1284,563017031214399533),(1285,508960090515644448),(1286,38388007008284184792236081),(1287,83015275585544),(1288,77380587498748243787456700),(1290,138001393885276),(1291,391858252256043033),(1293,33854018585804027250196524),(1294,10133700633),(1295,563017029805252677),(1296,4132561606655657492524),(1297,4132561614353581309996),(1298,1148518522240204950),(1299,103366375415972),(1300,14905541230836763238432),(1301,103366240927878),(1302,477901680581208801499799199793),(1303,103366375415981),(1304,436899746289025041),(1305,8254881845),(1306,68723839262773),(1307,508960089106333764),(1308,495452588020785190),(1309,68726725247061),(1310,328801260268757017),(1311,106115557138606),(1312,68725651431484),(1313,563000536661000252),(1314,6510256196),(1315,851279296895164548),(1317,69517920537732896744988713),(1318,99517749108884),(1320,105559626096665),(1321,900799097895395409),(1322,1139548159443697837),(1323,35737685065760),(1324,69825297104947),(1325,14351814601070975533060),(1326,53332622934041),(1327,53329065615377),(1328,122602056810528),(1329,247715573369208839),(1330,14905478154053365456928),(1331,2361467000100808409132),(1332,69823804943402543954854023),(1335,117651435364375),(1337,139103053717710),(1338,572010484829126688),(1339,66498890031610683836121220),(1340,391851654179504150),(1341,3800421132487614603289),(1342,108312969494662),(1343,68725651243059),(1344,68725651243061),(1345,8389042226),(1346,8389058613),(1347,62127776047141),(1348,131954817900625),(1349,100615380787251),(1350,1013430876733325513),(1351,103365435621428),(1352,1126024165952250003),(1353,77077913330981370791895209),(1354,1153061709319626945),(1356,1135039063399170237),(1357,999917878962200726),(1358,79171347292193),(1359,633902377621486702610177392800),(1360,1134986275296976928),(1361,648580475258634272),(1362,534852968530387177593373868164),(1363,508960090515800137),(1364,35738289086496),(1365,9298023809293577765012),(1366,99517748904069),(1367,138551351550127),(1369,9445746397715198877729),(1371,990910679572709445),(1373,972895731307806868),(1374,35738154827801),(1375,68723839205401),(1376,8389320789),(1377,328789163828887577),(1378,60480052420678),(1379,495452589698629654),(1381,9445602264933125587089),(1382,633902378470176563582182523068),(1383,1076464776828543126),(1384,959350843269857414),(1385,9445881489759759761553),(1386,140754200305879),(1388,508946894765105169),(1389,8389304402),(1390,572024230469492830),(1391,139104932864213),(1392,1892424),(1393,106115691372716),(1395,9408879917969928716454),(1396,136904298913985),(1397,1135012672032972972),(1398,8302007728900404797638),(1399,1013430327178879174),(1400,972895730301067411),(1401,118209782145156),(1402,8892344059559316725920),(1403,9408965501208202059959),(1406,136901412061238),(1407,109413689344135),(1409,38387490413869084560539692),(1410,1139543209829441713),(1411,569517707998579924663146971289),(1412,495452588557656105),(1413,972869339471618183),(1414,7969808689242353901701),(1415,1148550409084117152),(1416,67627347927110),(1417,68727664713788),(1419,69827377872990),(1420,77380144799411771631329440),(1421,77380144799408473029337248),(1422,972894631594598548),(1423,69823804758733514997424190),(1424,1040455769877504071),(1425,972865490711134341),(1426,508946894630887441),(1427,1139531116745236676),(1429,240189082819691435953056456774),(1430,1139543209829392544),(1432,103912372674645),(1434,1148524020133937318),(1436,1013431976379195542),(1437,103366240837765),(1438,62128917159968),(1439,105014636109975),(1440,1153060609606951100),(1441,8855473099851636269140),(1442,4685981958111276490793),(1443,7969952822025031950489),(1444,572025879736934494),(1445,75566055071195379099189394),(1446,124807187701924),(1447,124806717800596),(1448,10847144917140509089798),(1449,9445881521095975510191),(1451,9408852906269715513494),(1452,105007722962976),(1453,9445818439364641202336),(1455,1040432131183132807),(1456,869299744128032949),(1457,6235720156976914792583),(1458,9372026932528314458153),(1459,463918595878494230),(1460,495452589698654246),(1461,9371810781190369230996),(1462,131403921899695),(1464,100617462079638),(1465,869299194304921649),(1469,1819489987813892140),(1470,9408852906269715611798),(1471,117659959222405),(1472,100615380787239),(1473,572019282331623472),(1475,1148518522441531542),(1477,1148524020133961878),(1478,38387564200843729929953321),(1479,9445881522745175892149),(1480,1148550412104114353),(1481,136904298922177),(1483,8855337954475728314409),(1484,139101174472756),(1485,116558434312327),(1486,104465887043719),(1487,8855337958878606925848),(1488,9335065929974743187604),(1489,1148555909729329329),(1490,139101174472878),(1492,14647138180724011745284),(1493,7969952822021810364549),(1494,9445872497405992829141),(1495,69827377872958),(1496,1135007166018068534),(1497,9445881516150320775340),(1498,1135033556780195901),(1499,1135017062092513341),(1500,138004548583588),(1502,963869838073323654),(1503,9445881521098123239623),(1504,824242854582960260),(1505,824258248953725061),(1507,77380144799411771899838671),(1511,544757998046121431976292982854),(1512,4648867771589669068846),(1513,4169401060404647960601),(1514,7047444454062500708488),(1515,103366241173637),(1516,3136320334185749331972),(1517,508960089106317320),(1518,968389381894357087),(1519,46733808074805),(1520,1139547609352544449),(1521,1153061709319610556),(1522,106115355779217),(1523,1787959290313760772),(1524,869291495843684413),(1525,69825498669118),(1526,1837530776884428881),(1527,1130522268155822230),(1528,19042611016973841802141704),(1529,508942496047636512),(1530,990909030104375449),(1531,3173083187703512612868),(1532,4575283472122610548780),(1533,59929558425677),(1534,6174761045),(1535,216195324652478471),(1536,34088551653395),(1537,53332421550148),(1538,69825498669088),(1539,572010485097603104),(1540,69827377356839),(1541,1148540514956067020),(1543,4649079440771954163756),(1544,13221855373),(1545,463924642386993193),(1546,65289669037080275546341511),(1547,68725181653069),(1548,9408812373322977894601),(1549,69822679752751),(1550,77380144857966263838302384),(1552,14831755346),(1554,572019281996038214),(1555,508960090381459488),(1556,328785314934104086),(1557,175375997321260),(1558,4648867771589669011500),(1559,68725651243067),(1560,8389361723),(1561,69827176046639),(1562,69825296998447),(1563,1148557009039663292),(1564,167679415926828),(1565,33852284393686771224117264),(1566,33853465129440271045066768),(1568,2576143337577404545406726624821264),(1569,1040453574143418569),(1570,103366375415956),(1571,999917329072070806),(1572,1148557009375576286),(1575,1148557009375445182),(1576,1139542110049312935),(1577,4362280982),(1578,9408924967160811806901),(1579,463909248687333417),(1580,68725651152941),(1581,68725651284027),(1582,56631425687559),(1583,22542136057861),(1584,463924644064911433),(1585,270245117787709446),(1586,105007051849766),(1587,14610393316863263711264),(1588,1139516820879220900),(1589,787368252881775604444546121774),(1592,69825297129531),(1593,1157494381789184064),(1594,9445881516150925017278),(1595,990910129817288852),(1596,103908211408928),(1598,360328107062009881),(1599,572024229395554336),(1600,572025876515348512),(1601,40134926139417),(1603,247720521641435143),(1605,35737685041184),(1606,122604070346814),(1607,105011884277854),(1608,8191322758106854899847),(1609,972895727079120967),(1610,972895723387936791),(1611,69826370846779),(1612,76170591758970140204089492),(1613,1148557006153785504),(1614,855784546460942375),(1615,12684025909),(1616,3800452665381587591190),(1617,4132561614353581310013),(1618,5172633490890096238072543470608551),(1619,68725651497020),(1620,3874254707943854270215715213877254),(1621,1148557009375109293),(1625,972894630990749843),(1626,7969961829224622252167),(1628,9408979020803646873781),(1629,999917329072046230),(1631,1148550411030372524),(1632,463901000940683272),(1633,67103352950408152362049574),(1634,999917878961037335),(1635,1153060609002537147),(1636,77380587633869974691815598),(1638,68727664771137),(1639,1824027674583752780),(1640,1783495277937418316),(1641,1121517267924459668),(1643,121502545199136),(1644,563003286044188704),(1645,68725987065888),(1646,132504104681649),(1647,138000857333908),(1648,999917328870326343),(1649,999917328869679127),(1650,9297978721614351212598),(1651,981902929958609095),(1652,562985690770808864),(1653,8523395679932774949014),(1654,7969952822025031950483),(1655,77380661420845722727334094),(1656,77380661434356521609445582),(1657,9445881522748665798861),(1658,14631403599),(1659,12027664488512367419431),(1660,33853944681730844303654916),(1661,463906499438460975),(1662,463901001544548359),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1665,92918531629193),(1666,68010120926460533521105029),(1668,1148538315999994054),(1669,631416522428858306711823810598),(1670,563017030878896181),(1671,1076486768202145926),(1672,123709890928846),(1673,140754200223897),(1674,436900845800652817),(1675,436900845800595473),(1676,62871669684270893737582734),(1677,53332622876737),(1678,571992890830938144),(1679,100616454529047),(1681,9408978992213727289513),(1683,139104932864216),(1684,140204444491929),(1686,7969898762884168753285),(1687,9335065917328211574932),(1689,139104932864153),(1692,1148550411634352305),(1693,569520428118590078569229238409),(1694,140204444418241),(1695,7969817696441138839687),(1696,8191327264458147291289),(1699,1148557009173881022),(1700,7969808679346279424133),(1701,139104932790465),(1702,7969961814377993674887),(1703,1035950523265114246),(1704,569517707998579934010404946054),(1705,69521204589670402100478086),(1706,8486475169636828758163),(1707,508963389319012425),(1708,572019281996005438),(1709,77078356030321141080203417),(1711,7969961801733610020999),(1712,972865490711117959),(1713,77681453790995008613195909),(1715,6752183940748373975134),(1716,1842020079102066713),(1717,55312156700034667538595903),(1718,69825297096763),(1719,2039880),(1720,117110136520837),(1721,972895731307823254),(1722,990909029500231833),(1725,1842020078028251140),(1726,232759931426677612220204130308),(1727,161084493905996),(1728,120960709206217),(1729,9445881505702342967468),(1731,9408965514402811355326),(1732,1013430876733251732),(1735,7969961830873688367239),(1736,563000535318634528),(1737,6376087637),(1738,727939572700690847966047551493),(1740,990910679573217413),(1741,53332488618009),(1742,887312492832915590),(1743,6509764630),(1744,53330676228118),(1746,68725986992210),(1747,9445881516150320775343),(1748,8302025742199402438809),(1750,77380661420846272550281435),(1751,9445881514501254799550),(1752,9445881516150522241214),(1753,140754200305817),(1754,2140029502325107499012),(1755,1139548159443837116),(1757,972895731106570390),(1758,9187491964736656031892),(1759,1121518367436087446),(1760,1153060607593390268),(1761,1153060607928934588),(1762,14942245545809868374022),(1763,972894631594926228),(1764,9408879927867479834831),(1765,292768063391268881),(1766,572025878461554743),(1767,4685981958111545188425),(1768,4686022496006085025847),(1769,8302007727800557535380),(1770,999917878962176135),(1771,8191327264457945718919),(1772,1121518367436087431),(1773,972895731106242695),(1774,9445872513349314060436),(1775,40133852315665),(1776,4686035998007800373303),(1777,4362526773),(1778,1139528917520589001),(1780,1130525566757953671),(1782,35738289143833),(1784,572025879736934462),(1785,968373436022988947),(1786,77380144857966262831538351),(1787,8302007728900203028615),(1788,138554573168781),(1789,117111478493331),(1791,571992890830938160),(1793,1153061706366836926),(1794,8191327264458146988164),(1795,77380587521267341637361870),(1797,65289669010057028514816133),(1798,563017031214440493),(1799,571992890495352854),(1800,571992890495377430),(1801,999919528296767623),(1802,508967236401635369),(1803,53330676531260),(1804,534855084371945943980223701127),(1805,569519521424225367597751271558),(1807,999919528296767638),(1809,7969898751338826875015),(1810,35737148137504),(1811,1139543211977179324),(1812,140204713058524),(1813,91816133935174),(1814,140204713124056),(1815,140754200207513),(1816,1148524020133838998),(1820,959366238378950809),(1821,972885831676248197),(1822,1144037465621381325),(1824,7933005268139679883414),(1825,869295345343234198),(1827,423386197419933718),(1828,8523395679932774531204),(1829,1144046262788145329),(1830,106115422920873),(1831,38386715538020300621275180),(1833,4612235519709502054470),(1834,83569393803297),(1835,563003285440069692),(1836,110016271317448633482649637),(1837,123709689569481),(1838,9445881522748464226476),(1839,423386197889835033),(1841,563017029805056045),(1842,14905541230836763295776),(1843,8302034750497363517593),(1844,1017926228882333860),(1845,53332152868889),(1846,563000534513369133),(1847,131957436235919),(1848,572025878663061566),(1849,463901001746030614),(1850,37783101318059662709833774),(1851,121504558719036),(1852,9408852905718818726041),(1854,222105711386670),(1856,22542136057873),(1857,65289927183388373549236359),(1858,116010624778388),(1859,118211795820692),(1860,1148557009375518910),(1861,9664471073),(1862,9335178463332792803345),(1863,490936345016475718),(1866,1130525566690705558),(1867,77077802650529023699435670),(1868,1004372544080191591),(1869,1148524020670898357),(1870,572025879535558743),(1871,68725986951200),(1872,999917328870719511),(1873,1677860872),(1874,122606351818844),(1876,423386197419933721),(1879,37783470270965980770811950),(1880,508960089911697440),(1881,1148557009979580604),(1882,1148557009375207613),(1883,9445746396616225054880),(1884,309519165997553764118347333678),(1885,906210496653181138927253831743),(1886,1148557009173881015),(1888,7969754636150751002757),(1889,67103352950408151892246566),(1890,77380144799411771630887057),(1891,1139534415213011092),(1892,1153061707239112827),(1893,636366469308212113727013699720),(1894,1837521980522930254),(1895,391853304319385607),(1896,463893304023654407),(1897,1148557009174143198),(1898,138544975421525),(1899,1153060606586691772),(1900,117110136447123),(1901,40134926082070),(1902,391853303446970393),(1903,47833453633555),(1905,56628540219439),(1907,47832447000584),(1908,1148557008368713906),(1909,14905541203348301398060),(1910,6644531285),(1913,116560313360519),(1914,31133160660864922755940356),(1915,4649011904371877331020),(1916,1148538315932745878),(1917,47832447107091),(1918,563017029335531597),(1919,10773132748769539981316),(1920,1747425245675167748),(1921,7969961813278951940243),(1922,8301994206003069091976),(1923,8818336396986193051784),(1924,1080973868241920017),(1925,139652338819167),(1927,309519165997522238921828179974),(1928,9408852905719624155286),(1929,62127776063527),(1930,572019281391935567),(1931,1139534415213011140),(1932,37480869867659605177909324),(1933,84023517582450822507331602),(1934,999917878961823879),(1935,999917878961578119),(1936,1040455223679312073),(1937,69826371084375),(1940,38386900045993434027507756),(1941,4027015221),(1942,123709689569425),(1943,8264789916149677891593),(1945,1008928926910300366),(1946,1121515609998917656),(1947,7896107245602079424593),(1948,30829305680793252013326340),(1949,1144037465621504206),(1950,136904633532488),(1951,17531416839961858464342022),(1952,1148518522239320087),(1953,139104932864215),(1954,508967237542551600),(1955,1819489987276906528),(1956,436896997912944708),(1957,68725987065921),(1958,495452587550883862),(1959,495452587550908438),(1960,140204712665279),(1961,572013781216305199),(1962,999917878961954963),(1963,77380587570810235804811452),(1966,968389931113570457),(1967,999917329071923353),(1968,58337533764408135539343493),(1969,572024230469533775),(1970,572024227046481959),(1972,279805279438555332391464910852),(1973,8389304373),(1974,100617461899397),(1975,9408965508355497320620),(1976,1139534415213011077),(1977,27203967239142594794635270),(1979,990909029500002437),(1981,1071983720074371111),(1982,391847256133115929),(1983,1071983720075411495),(1984,9371909829592087273534),(1988,459421593857802316),(1989,968374537145335961),(1991,463904850171043881),(1992,53332018855968),(1993,53332018855953),(1994,53332488618001),(1995,29017540449518823783596048),(1996,62129655373872),(1998,463901001410486280),(1999,4685972946511357853718),(2000,8301994206003068993669),(2001,8301994210403799998597),(2002,7969952794534355206277),(2003,463918595744276548),(2004,1148557008704381135),(2006,549493036447842323),(2007,1787996129121157170),(2008,51682885427219),(2009,968391028141875336),(2010,7969961814378463568008),(2011,28715308994614063085436932),(2012,572008833883758630),(2013,391851654649405465),(2016,314454301432251563378183651334),(2017,4685936913316963606569),(2018,4685936917166730846270),(2019,31131795439656287464644612),(2020,436884902143983641),(2021,4685936903971114770473),(2022,25994783138088232987705348),(2023,1148557008100139191),(2024,222105442885678),(2025,68726725238869),(2026,968378385771577497),(2027,1004372540053184550),(2028,463904850170945558),(2029,328789163828871193),(2030,1035941177416278183),(2031,34156250045217882449068076),(2032,69827377856572),(2033,4685981954812271992864),(2034,4686036006804967137335),(2035,7969714099905612619911),(2037,1035941177416278159),(2038,631422266007399384577456128024),(2039,17531453733450004876681220),(2040,30238717452307),(2041,68723436593188),(2042,572024229798355023),(2043,3099395315889243996164),(2044,314465485176787228646323568644),(2046,436891499951816712),(2047,69826370871355),(2048,342312608973602825),(2049,104465887019047),(2051,360328106927792153),(2052,283753167957860360),(2054,508942496182009897),(2055,860249655597301801),(2056,68726725271643),(2057,15053106176229332729888),(2058,68726724976693),(2060,27203708975711765798461486),(2061,563012080190865453),(2062,508967236401504301),(2063,62129789599789),(2064,68725987065881),(2065,1008928926910283980),(2066,69822218338743175975985174),(2067,436895898468458528),(2068,34156213048131548558516238),(2069,105007723020320),(2071,563017031214809165),(2072,1819524072808636460),(2073,4685981961960171290686),(2074,10804731926),(2075,8117540287059636330629),(2076,123705863905296),(2078,67627347927078),(2080,3800452665382795665449),(2082,56631426015279),(2084,50583239729157),(2086,508950742452011053),(2087,999917328065257622),(2088,53332018733109),(2089,10773146266165894774788),(2090,47831507476487),(2093,62128782958640),(2094,237713202851774116047855476780),(2095,138546988695614),(2097,1148557008301703358),(2098,68726725025845),(2099,572025878461669447),(2100,572025877991931983),(2101,40136536825881),(2104,68725584339004),(2105,40133852315655),(2106,9445881516150320717996),(2107,88859811120683203371794438),(2109,22541666271239),(2111,272377942098461808596523040772),(2112,106115020234921),(2113,67706967156864590407270454),(2114,119860794851527),(2115,2292167330482734923580456246067206),(2116,68726724984891),(2117,9335065917328211648672),(2118,4685981953712290521136),(2120,67623992074276),(2121,572024230267854903),(2123,314470926228392185669124931588),(2124,382838957232398341),(2125,896316943107244164),(2127,4685981958110806876182),(2128,51130847756321),(2129,436884902144081945),(2131,9445872513898734067886),(2132,37782363340203724858834988),(2133,35737685041193),(2134,1819489987679658030),(2135,4648867771589668995111),(2136,563000534983155748),(2137,77380144799410672119685280),(2138,490917101146767368),(2139,824256599484997779),(2140,100617462005910),(2141,77379554490089514330611913),(2142,9445872508952139923632),(2143,1157565307067269232),(2144,391843407708102681),(2146,3136315827283694764036),(2147,30240126869509),(2149,563000536124137532),(2150,37480722203630075017469996),(2151,68726725247027),(2152,1157564208629153856),(2157,103366375415977),(2158,572019281995980887),(2159,3557138473),(2161,10773191302162571132932),(2163,391835709717291015),(2164,1139511323186806948),(2167,83568722632727),(2168,572024230469156911),(2171,53330676514864),(2172,5704925261),(2173,77380439947316950446899353),(2174,4169401049959085973511),(2178,1974392),(2179,77380661434356521609183406),(2180,4868293345967529398097962876371080),(2181,4685936901221664596009),(2182,307043285919005528165165137964),(2186,508967235126427693),(2187,123160269340877),(2188,436889300391763993),(2189,4169459609948582846505),(2192,2039910),(2194,270245118056177705),(2195,328789163828887559),(2196,29140413915141),(2197,7969817686545534091396),(2198,572010483352567863),(2199,463901001544704022),(2201,126447528517671),(2202,1842034374364053553),(2203,553978492522766369),(2204,124807321936022),(2205,51683154124822),(2207,3557064723),(2208,69825095983126),(2209,47830903496723),(2211,571987392802971689),(2212,1892472),(2213,9445881522746383933623),(2216,1148557008704340161),(2217,8117540287062857785477),(2222,109960827248721),(2224,846776247694762153),(2225,139650796011693),(2226,1139547609218162841),(2227,1126024166355148978),(2229,864791188107345973),(2230,77379554481078466382405785),(2237,959370086871089305),(2240,810731505945059460),(2242,9445872513349314060476),(2244,1153061699789250623),(2245,1035911484024823841),(2247,53331481927712),(2248,571992889958408224),(2249,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30b2171c0090235 0x161218ac3090622 0xe7627084df0a46 0xfce2b4862b0da5) (w 0x194220bc24b19d1 0x15ec83144718dba 0x1b0434d87148b0f 0xc3489245af8d86)) (q (w 0xcc00a8bd88c03 0x49c09684b50962 0xa4c08b80dc8cc3 0x1a1426d40dd8956) (w 0x1d6600b886e8d8f 0x11b42c84779905e 0x1db43e1860c8b23 0x1e962b389308c1b))) (q (q (w 0x1eb62a18c311d71 0xd8a3d8c6931d5d 0x3f7c32e47df8606 0x1fa6066811c8fc3) (w 0x1fee24f856b1189 0x1ff624a8011111d 0xa2c051916115c5 0x42040f040a39196)) (q (w 0x20c62c08c0a905f 0x20d61e087930ecd 0x2f643c882890ec5 0xa143b142898782) (w 0x18dc62e87c7057e 0x3f32144c0170512 0xb0415d8037018e 0x6a477190451f3a)))) (q (q (q (w 0x212e27885b8908f 0x1e82426c3091349 0x245c2b747a18822 0x231e2bd8ed290af) (w 0x4547af8d4f09bd 0x172a470c4eb0946 0x1a6c75948f38c32 0x113c22a8e96920f)) (q (w 0x6bc1dd85da9227 0x245e24e84b0922b 0xf6248fc3d909c5 0x347c56349258886) (w 0x12c2495c6251be2 0x19b4366492f9482 0x212a49bc5d7086a 0x96a425c6f90af6))) (q (q (w 0xccc64b493b9872 0xe3c30288d0927b 0x250608d84e291a3 0x253e2ca852b1b01) (w 0x25462eb8cf70ba9 0x1aa633886a90531 0x13724aac57b1671 0x15342da49578236)) (q (w 0x1524497496b8aea 0xcbc5068dfe92eb 0xd2437249778d1e 0x15ec1ec8957089a) (w 0x13bc26d49578df2 0x26362958a7e92f7 0x23424cfc28b1dd1 0x139425f48d18a8a))))) (q (q (q (q (w 0x277627484be9387 0x277e1c2896f0715 0x25ea4f0c53b0b25 0x2e8c1c2497b8af6) (w 0x34f24f7c6e50712 0x2db416345098a12 0x284e1878a80941b 0x286624f90110999)) (q (w 0x290623485610b25 0x3752524c5791ba9 0x5d44904a4f8aea 0x29ae33784d09243) (w 0xbaa536c28b1559 0x459a538c72d094e 0x18ac58b4a978d42 0xc443574ab1a0b6))) (q (q (w 0x12fa55ac76d1cea 0x268c0074ab981ce 0x13ac26e8dd5021e 0x2e2c0258b349347) (w 0x26144804ac98516 0x2b5e29f859a930b 0xb48a94ae588c6 0x2bee12a81d295f3)) (q (w 0x27723efc2550fbd 0xa6251802d0052 0x16e42a685532109 0x179445b402d8b6a) (w 0x1474225899293bb 0x2c062518e4909be 0x2c56226845109c1 0x1eaa594c06b1981)))) (q (q (q (w 0x2cce2af8b2f80d6 0x2be2576c3cf15d9 0x154c8594af99a22 0x2cdc4b58406966f) (w 0x7e41b5496b9636 0x15c5314b1b8402 0x2d5619388f494c7 0x33b25aec30f053d)) (q (w 0x181c3594b6f894e 0x10c42394b758622 0x28c2239c59b0b2a 0xe62518c1630a86) (w 0x5841b54b778816 0x15d470f4b798612 0xe8e1d18ab8970b 0x2ae625380e30979))) (q (q (w 0x2e260fb81f5053d 0x166a5cac3091a39 0x137a5d1c53b182e 0x10142ae4ba7821e) (w 0x3347434bbb8802 0x2f261d38dd2978b 0x3b23b9cf390ee5 0x31e435e4bcb8012)) (q (w 0x37a42ee897a979b 0x39dc2db497b8cfa 0x25ae272896a97b3 0x302606c3d51b1d) (w 0xa142634c1f82e2 0x30e670185b89847 0xa2261fc24d0cc9 0x2e943994289908e)))))) (q (q (q (q (q (w 0x1494343473384ce 0x34606680d109ba 0x147c58080d70d0d 0x128c06884bd097e) (w 0xf62068c00b0b82 0x1c8206bcd091c26 0x136a423c06100ae 0xafa580c4a309d6)) (q (w 0x312e33b849d098e 0x111c22188e711b5 0x31b63c48760989b 0x5ba637c6252065) (w 0x317467e4c7b88d2 0x1cce3818732990b 0x2a52296c6ef0a59 0xb142714c898dde))) (q (q (w 0x14ac53042c58d0a 0x360460c8a72995b 0xec42ea4caf8946 0x32c624b867309b6) (w 0x1d72477c8ef2125 0x100471e475d8af6 0x18fc2c08c48996f 0x32f675d86d09893)) (q (w 0x116c366843707d1 0xdc1e244378ad2 0x164a665c3e907e2 0x137a66ac56908b6) (w 0x45c1664ce987aa 0x39c5d54ced8526 0x33de07390369757 0x137467ec55f0b31)))) (q (q (q (w 0x37644da8dbe9a0f 0x34762a98406936b 0x14a25e5c00d1795 0xe62067c4bb019e) (w 0x7dc1b445298f12 0x319e6688c669a3f 0x33ba690c57f13d9 0xeb463b4d258d42)) (q (w 0x31d637b8c7498ef 0x26fa679c6eb19e5 0x1a6c37182110476 0x36644da8cd29a57) (w 0x34aa698c4a309d2 0xcbc0c64d358dd6 0x350e11d86509a6f 0x2e1c06f8197139d))) (q (q (w 0x9c21183ae9a8b 0x1b9c33f82c8804f 0x108e2178718875f 0x78417082050a25) (w 0x2d5c255811a85c3 0x22aa217c57b09b6 0x1802250c49f0942 0x252a289ce0d0ce2)) (q (w 0x22ae09687198026 0x38540eb86231efd 0x942154d4f84aa 0xdce1b98128804b) (w 0xb42215c6591175 0x2db40f846598476 0x18641a686a49abb 0x100e20182e90c3a))))) (q (q (q (q (w 0x27a26b2c5e5104d 0xeac47949e98952 0x3a479c19b080e 0x27a44798d7799da) (w 0xf542ef828b0b82 0xa2c1644d79879e 0x59c1bc4d858bbe 0x7488481678686)) (q (w 0xd0c57582ae8687 0x3c26c85b102f6 0x1a1c38884ab09aa 0x109420d8403069a) (w 0x17042e28df90c3a 0x17ac2f385e90516 0x36146bc83d50bca 0x66c1d585ca82f7))) (q (q (w 0x17040bd8d770687 0x8520bdc3d50bbe 0x28fc0cb861d013a 0x2b8c1b68ced2136) (w 0x36140bd828b068e 0x2a642e5409d8bbe 0x66c5568bd70056 0xa2c2e08ced2136)) (q (w 0x2af2015c5df0bca 0x274015417b84aa 0x3db46bb402b9af2 0xae2ef83d50056) (w 0xa2c57f811d0599 0x35ec24f84d0813b 0x11743c3878d0ed2 0x31f400c8b7708ca)))) (q (q (q (w 0xdb612a8a3d1fb6 0xb3457180cd1499 0xdb4436809d0592 0x22341d8828b100a) (w 0x3db44c582cc86f3 0xa2c41b887d06f2 0xac2ef85eb0bd2 0x3db485b909a86f3)) (q (w 0x3f6c43f44038516 0x135600b8839100e 0x452426cc0171041 0x21fa1bcc02b06f2) (w 0x223641c8807147a 0x224c44f80171171 0x179c2f2802b06f2 0x25745b082c88057))) (q (q (w 0x207204ec28b013a 0x17a43fc881506da 0xac25683b10bd6 0xdb62ef8d650806) (w 0x18e40fd815d1cc9 0x1d5432f81890446 0x1e343c586030f6a 0x11745bb85cb0f0e)) (q (w 0x3f6c63e817f0032 0x223412a838d1586 0xdb441c880710fe 0x17a414a85c10b9a) (w 0xac25683b10bd6 0x206c6b285df0806 0xac2ef8403013a 0x82428f8994813b))))))) (q (q (q (q (q (q (w 0x149c0a7436d98ee 0xde608b872d14e2 0x257c343836d001e 0x2741ea83cf0946) (w 0xae14585c10056 0xa2c25183790d0d 0x109454c409d8b82 0x66c10482af0d6a)) (q (w 0x1b646a1436d98ee 0x138c2f182d108a2 0xdb21bcc1190386 0x274007436d81d6) (w 0x128c343837906da 0xac2f2828b0b82 0x65c18f82ae813b 0xb1c0df865886db))) (q (q (w 0xb1e015828b03e2 0x29341898a0d147d 0xde6015828b188a 0xb94201ca0d03e1) (w 0xac145895d149a 0x147e2e08a9101c6 0x100a2efc5590d81 0x20aa201c02b0516)) (q (w 0x1fe40088255157e 0x208440a881b104e 0x452404e85eb0bca 0x210c83588888c73) (w 0x20e44fd889e8cb3 0x1b660cb8e688d6b 0xd3416881110c71 0xa2c0e185e30ca2)))) (q (q (q (w 0x7bc200802b0bca 0x17041d386d90806 0x3db431c440386f2 0x147c1bc8403001e) (w 0x19441a682c88807 0x35740e1828b03de 0x3ac00781c30bc6 0xac2f2828b0806)) (q (w 0xe9c36c84010a3e 0xd346a141ef8b82 0x2b8c51f8a2e874f 0x1b6c8b384068807) (w 0x21e45d7887b0c8a 0xc9c31188770ef2 0x101c54b8d428c73 0x95455f88c28ca3))) (q (q (w 0x229442288bd0022 0x1b6c5d786588db7 0x1d6c0da86b48cb3 0x227c34c806b03c6) (w 0x1964008883910fe 0x2ebc7ff86cf0d2a 0x95405741e38db6 0x17ac42085e51172)) (q (w 0x2ebc45f40af8bce 0x19140f188c1015e 0x100c31c8651085a 0x173415983270476) (w 0x7bc2f285eb0516 0x70c2f186230062 0x179c04e802b0b82 0x70c14582c90bd2))))) (q (q (q (q (w 0x4445af409d8ff2 0x276145809d015f 0x27400780eb14d9 0x2db4201409d8a3e) (w 0x70c2f1828b0982 0x100a0f1c02b0b82 0x28320f7c8cb16e2 0x2f5c1898a3f0632)) (q (w 0x78c0f780cd001e 0x78e015828b06f2 0xbac2938f110d49 0x2bc406e86870a1e) (w 0x2afc40340dd8956 0x5c14580dd1146 0x45c41040dd84aa 0x2daa06ec01701ba))) (q (q (w 0x170406e810d1a8a 0x27401585e70bd2 0x3a06ecd6503c6 0x2be1458f6d015e) (w 0x5fc007811909a9 0x17a414582ad155a 0x2bc2f58d6504aa 0xe9c16841ef81ba)) (q (w 0x14c0cf8a690bc6 0x65c0ec81d3001e 0xa2c2e0817f0336 0x7bc4e7802b0bca) (w 0x3766b2825501ba 0xa2c5268a2516d5 0x17ac06e881483df 0x37404e881e81bb)))) (q (q (q (w 0xd8c787882a81bb 0xb4431183270cbe 0xe40cf845d0bc6 0x1ac0948ac31a9e) (w 0x24ba175c2550516 0x20441bcc5490612 0x207c40e82eb074f 0x130606f80ae85d7)) (q (w 0xbac41b83791085 0x27401585e90b82 0x37426085eb1aca 0xe9e30f83a685d7) (w 0xe9c43e8edb1009 0x130417580f7102a 0x2742f585e901ba 0x3740f1881a81bb))) (q (q (w 0x35142608b6a81bb 0x78c7b6898b015e 0x37606e914885d7 0xaa21d3c1bf21d1) (w 0xe9c2f186491392 0x464007819b11e6 0xac14585c113d2 0x125440343a781ba)) (q (w 0x135630f84c1900a 0x135441b84951071 0x17a405783a709ab 0x2be06e809d0bd6) (w 0x2bc08b810d09a9 0x37404e85eb0bd2 0xe9e3ea881e815f 0x101c18f8ed70db1)))))) (q (q (q (q (q (w 0x1a7c2d08579058e 0x2bc434384e30a1e 0xbac1d389e90956 0x179c015809d015e) (w 0x170414580dd0bd2 0x178c6a182d0858f 0x27a4479800f0386 0xac04e80af074e)) (q (w 0x170414580dd0bca 0x169c36044d5858e 0x8c05d451f8d7a 0x9e4077801d02ce) (w 0x147c2e2861b055e 0x192422a84471392 0x138c33e82c70516 0xe9c26a857909c2))) (q (q (w 0x78c06e80af05d6 0x17a42f285e7013a 0x3a0b3c5eb0056 0x6fc0e189c917ae) (w 0x37401581670bc6 0x59e16385c10516 0x178c0df855b214d 0x1c542878bef162a)) (q (w 0x27a426a840102ce 0x78c05782eb074e 0x17942f3802b013a 0x170414580dd0bd2) (w 0x178c36e82d082cf 0x1604479800f0386 0x27405783a713d2 0x170414580dd0056)))) (q (q (q (w 0xdb20dfc167058e 0x3ea41a688f301de 0x6fc270850f0b0e 0xe9c4f482c702ce) (w 0x27406e80af05d6 0xa2c2f485e70056 0xc245f9402b8b82 0x2be7458822813b)) (q (w 0x222206ec7c30d91 0x5c40f40ef9506 0x10ec28889b882cf 0x1b44367821d0cae) (w 0x1a3c686841506c6 0x2de20dfc303134a 0x13fc0ce41e384a6 0x86c2078958833b))) (q (q (w 0x316c1b583650d66 0xd453c42799b22 0x5dc07842c7806e 0xbae33889ac81e3) (w 0x1abc38f8415136d 0x1ac4288868f134a 0x2ebc466843b0d1e 0xaf45a882be86db)) (q (w 0x120e2418d3a88ab 0x1aba26ac60d0cb9 0x147e183836303f2 0x149e3cc84410c15) (w 0x1e844f1840f1d1d 0x133424f85268b43 0x1dac3b68f290f86 0x23341138b168a4f))))) (q (q (q (q (w 0x187e377914a8b4f 0x344a1a5c6f90695 0x8ec23846398dfe 0x19260f68f6088e3) (w 0x3772328c31922c1 0x1bf48c246598dfa 0x1a960ba884a8d3f 0x244a16cc6a105b1)) (q (w 0x12a4527445388a6 0x1b6e2558ba68d6b 0x313237fc4a31385 0xd1c20147158b02) (w 0x1c7e2a88bac8807 0x3a0a0e7c6e9039d 0xc045e8472d8222 0xdce09083728ef3))) (q (q (w 0x16421edc95707b5 0x8bc05445918396 0x20aa05cc0c10172 0x1e86560878d892a) (w 0x36b2061c0c3001d 0x19e2425c6f50d42 0x7fc4e6488d9f12 0x2ad2479c30d1fc2)) (q (w 0x1ac2489c3ff0d1e 0x144435849578a76 0x118c81349958d22 0x3408b891e936f) (w 0x270e57182c8923f 0x21dc3acc75910d9 0x19542198a1a939b 0x2c5c2c98b03044e)))) (q (q (q (w 0x44c00749e9919a 0xb5c16a82bc941b 0x28be07282b085af 0x1c0c3078bb91681) (w 0x29b62bd8dd4949f 0x2242538c1611b95 0x215a53cc4950022 0x12041ec4a919b26)) (q (w 0x10042d88de909b6 0x10d483344818cfa 0x10cc2188b16952f 0x210c00888369533) (w 0x87c11385da906f 0x2ad638a85b89087 0x34da55ec64713ed 0xeb437f4aeb8352))) (q (q (w 0x23760d488dc8dff 0x2d7e252854d1519 0x32825b0c4f319d5 0x1caa5b5c1010ace) (w 0xac40b472b830a 0xb1e01982c68057 0x2db6252854d1b51 0x3a45d5801f1d09)) (q (w 0x159c6b58fc481d3 0x37c84d4b77876e 0x3dca5bcc28b01ca 0x12d4258849b093a) (w 0x44c2798e22974f 0x2eac781800e9757 0x2df25d6c4f31a5a 0x2f46278810f0956)))))))) (q (q (q (q (q (q (q (w 0xffc72787451e35 0x313633b849b093a 0x15841ff8bed15ad 0x269256bd0130aca) (w 0x14bc28d859502a2 0x159c2d341518ace 0x26860b889a08a37 0x2fb631481a50bad)) (q (w 0x27d21d4c3a90985 0x14fc3cc4c778a76 0x33ae0b28e9e9943 0x166206ec76d01b9) (w 0x27dc3734d3788b6 0x182c7e94d438c9e 0x3e826a2c7c307fe 0x1be416c4cf799ee))) (q (q (w 0x353e2a18d9a85b3 0x1a6c38b4d5d88d2 0x2136295884c9ad7 0x29ca13cc2790b35) (w 0x176a69acd351892 0xda46bcc219043a 0x103c3564d859086 0x35126c5c53f0b26)) (q (w 0x338c2ec4d8d8eda 0x19dc24b8673057e 0x366e19687249b2f 0x368e33b849d1e35) (w 0x39d26d4c607187d 0x33141604dab8ac6 0x331619781a91f96 0x41ca6d6c06107e1)))) (q (q (q (w 0x36fe5d38db981fa 0x14b2692c4051a49 0xa1c22a4dcb8af6 0x198c0fc893a9ba7) (w 0x3e7c754493b8cba 0x113c7f54ddd8202 0xc2c2198e4e889f 0x102c46c88d50d9a)) (q (w 0x27ac25a866f0936 0xaaa6f3c53d0b26 0x2826f5c28f01be 0x9945ea80bf083a) (w 0x15f458c40a183d6 0x2c3e5878816883b 0x2c662a685771241 0x227251fca3f102d))) (q (q (w 0x10d42ea4bd59d12 0x37e672688169bdf 0x1b3a50fc411143d 0xbae19781a905d6) (w 0x33fa6fec0111055 0x29242034e0181f2 0x1c8434c4a498d6a 0xc6413783869c13)) (q (w 0x388635086e29c3b 0x225a711c15f1905 0x1c044c14e338a7a 0xb9617281f09307) (w 0x10ec4ac90f11445 0x198a71ac8cd0d9e 0x3a590c3e91642 0x3dc44cc4e3799d2))))) (q (q (q (q (w 0xea24ccc4a31742 0x44c67443a98aa6 0x1f5e3eb88169c7b 0x38e2611c2871845) (w 0x1ccc1c54e398516 0x15fc692431b8636 0x391636484b49c7f 0x209a726c7d51055)) (q (w 0x8cc0e44e518be6 0x3f47e0894a8393 0x274c739833301f2 0x3b8c1144e618352) (w 0xcd41108633035a 0x8a64558be68443 0x39a600884951125 0x33e2617c2fb185d))) (q (q (w 0x6467c4e778826 0x33e64a58a3b096a 0x13cc49a83cb1549 0x39ee2bf8e1e954b) (w 0x1d1e09687470b35 0x5420580fd1f6d 0x166c096849d0936 0x27ac52289d9024e)) (q (w 0x166a522c15f0a7a 0x367455d4e7f8862 0x234c4fb82ee9d07 0x157c4ec49f783e2) (w 0xc3c2a18a7e9d1f 0x12ac5834a7f9506 0x2c8c0078293126a 0x4542798bab1c82)))) (q (q (q (w 0x39061418fac960f 0x3a46027804107ed 0xb3c01f804d07ed 0x42a42584e939d22) (w 0x3aae2bd90749d4f 0x2262756c30f1fc1 0x3ace4528eaf802e 0x207a75cc1671041)) (q (w 0x2d6c40b4ebb9ed6 0x10401f82ce96b7 0x3b865c284069d7f 0x3b9644e80171121) (w 0x207262acc55102d 0x332440b4eef8f0a 0x3bc60ff829e9993 0x27a2786c30d1fc2))) (q (q (w 0xbf40a889e31b16 0x150c34789a50622 0x27a649a81c682a3 0x26920cac195145d) (w 0x3a517c8cd17d2 0x17d440e49e993d2 0x3c9600e800e97d3 0x226a793ca791139)) (q (w 0x299c4664f318ffa 0x3d661798f2a9e73 0x208a4fcc25513f1 0xeac2034f5b89de) (w 0x3d9e2bb8e209ec3 0x1db27bacccf1451 0x13e45c94f79860e 0x38de5798e369eff)))))) (q (q (q (q (q (w 0x2b5a7c1c0f71851 0x3e0c6834ad79ad2 0x70c4bf4d6988d2 0x23220e1ce37001e) (w 0x4fc0a28d61021a 0x25fe60b89589193 0x305e14780e3055d 0x264a71bc5612275)) (q (w 0x358c40b4f838aea 0x128c27484ba9ac7 0x3e1e0ae809c9f0b 0x41608283b909a5) (w 0x308e15e8c230581 0xfaa6d7c6451b5d 0x357c00743c5878a 0x28365068e4887d7))) (q (q (w 0x16ec75b857702a5 0x3a0c40b41538b6a 0x28340878e488b6b 0x2b4c74d8aca941b) (w 0x33ae2348cea95a7 0x207a155c2ab102d 0x1ba46954d5f9582 0x3a0e12b81d89c93)) (q (w 0x215a74dc2551f91 0x16044df4f898d2a 0x3c243f84f8d8c8a 0x39f407e81068fe3) (w 0x3e6e3158e749e13 0x13f627e84e910fd 0x16ea7cfc15f13e9 0x5dc0788f2d128a)))) (q (q (q (w 0x3ea61c78e4e8b77 0xd9e18683670d5d 0x1b925dfcbbf19dd 0x13bc37886e312f6) (w 0x10347ef497b8af6 0x20aa7d5c65f0cca 0x3f9440c4fad9362 0x2bee0d48afa9f6f)) (q (w 0x12f26cdc3291b35 0x33e34e8551019e 0x3ef62f385771a49 0x3e127dfc6050ec1) (w 0x26fa7e0ca731326 0x236e2c088db089a 0x164a7e2c3ad1575 0x205a7e6c45f0aca))) (q (q (w 0x19f425f4bd797ae 0xe2458283849fd3 0x5fc1788a4e960b 0xcd44894feb871a) (w 0x2ebc49e902f0ada 0x3c8e3478f23162e 0x198a70cc3c71c31 0x278a61ac62d186a)) (q (w 0x14ec2d089571946 0x328e2b485630d1e 0x15c241bc017106d 0xcbc4774571932a) (w 0x260e242898291df 0x37d63208df50dc1 0x35a465c8cb102d 0x205a06bc4050afe))))) (q (q (q (q (w 0x14bc2ca428f851e 0xd9e33b83669ff7 0xea627d80e70751 0x16842698edf1ff1) (w 0x18b461986629ff3 0x402e17d8f2aa00b 0x1d9c39082831505 0x3fe41f290052016)) (q (w 0x110402b868f05da 0x404e84683689ff3 0x36a6e0cdc1080d 0xedc0d840db8e06) (w 0x405e0ff8b828363 0x4242813c15d1915 0x2c6c1b58d0d03ea 0x11941f84b1b85fe))) (q (q (w 0x31c268502d943e 0x1c8442184a1111a 0x1a6481783e507ce 0x1a3c31690f1200a) (w 0x128603180590882 0x278c34cc54b1225 0x128622084a11cea 0x1d9c39380c71f5d)) (q (w 0x133c1f28da90ed6 0x15ac26689310b4e 0x16434784a1093e 0x1be438a44a180c6) (w 0x3345be49318d4a 0x62c40b40d381a6 0xaa615488168317 0x205a156c2ad102d)))) (q (q (q (w 0xc6440b43138626 0xabe15788168633 0x3b2158c2b1102d 0xa5407940ed852a) (w 0x37e06f881681e7 0x205a071c0e3102d 0x3ac40b40e581ca 0x6460c8881681d7)) (q (w 0x205a145c28b102d 0xa9440b42a18542 0xa361468816854b 0x205a18bc317102d) (w 0x66c40b4197832e 0xa9e15388168337 0x205a18fc31f102d 0x289c40b490f921e))) (q (q (w 0x273e4e78816944f 0x205a5c5cb8b102d 0x2d1c40b4b3b9676 0x23f647e8816968f) (w 0x205a526ca4d102d 0x272440b4aab9556 0x2e3e5c788169393 0x205a5c3cb87102d)) (q (w 0x2c3440b4b7196e2 0x2ab65568816961b 0x205a565cacb102d 0x2d3c40b4b4d969a) (w 0x2f0e5e18816969f 0x205a53bca77102d 0x1f6440b4bbd977a 0x31a663488168fb3))))))) (q (q (q (q (q (q (w 0x205a65cccb9102d 0x311440b4cab9956 0x32ce6598816988b 0x205a628cc51102d) (w 0x2e7440b495f92be 0x35d66ba8816973b 0x205a6cecd9d102d 0x37cc40b496392c6)) (q (w 0x23ee47d88169be7 0x205a47fc8ff102d 0x3c0c40b496592ca 0x35266a488169e07) (w 0x3bca76cced9102d 0x34b440b4ef3852a 0x3db67b688169a5b 0x205a39ac735102d))) (q (q (w 0x25440b4fafa172 0x40ce8418816812b 0x205a549ca93102d 0x2a7c40b4fed9fda) (w 0x32e0658816953f 0x205a81bd0db102d 0x422c40b43fd87fa 0x34be6978816a077)) (q (w 0x205a57acaf5102d 0x10fc40b496992d2 0x356e6ad8816887f 0x205a81fd17b102d) (w 0x12e440b491d923a 0x194632888168973 0x205a691cd23102d 0x82440b49339266)))) (q (q (q (w 0x20be41788168413 0x205a051c0a3102d 0xa540e841cf839e 0x410e14a918083a3) (w 0x291a55ccab9102d 0x2dbc40b4a47852a 0x25764ae881696df 0x205a564cac9102d)) (q (w 0x100c40b499f933e 0x7be0f788168807 0x205a1a1c343102d 0xa5401246d98db2) (w 0xa5614a8bca804b 0x205a515ca2b102d 0x2db440b4bcb9ae2 0x337e66f881696db))) (q (q (w 0x205a6b8ce85102d 0x3a440b4b7996f2 0x38e671c881681d3 0x205a5d6cbad102d) (w 0x387440b431b8636 0x305e60b88169c3b 0x205a0cac195102d 0x2b4c40b4deb9bd6)) (q (w 0x205e4ea881695a7 0x5400989f10965 0x22542f3889093ab 0x3a1627880d693e3) (w 0x41ea779cef31ac1 0x10ec42b504781fa 0x412e34786cf119a 0xe044a4cdf91291))))) (q (q (q (q (w 0x2a6454b83eea0af 0x41865f38128a0b3 0x1642831d099053d 0xfba833c6530d12) (w 0xa7a7bdc1d71ef6 0x398c511506d8302 0x19c7514e6393c6 0xafc8a38feea0df)) (q (w 0x6044e9833304fe 0x1be461c4fef830a 0x406261cc57d0692 0x197c80882d51866) (w 0x2c5c5d78fe11ec6 0x71a80cc68f205e 0x50c1668b0b03ba 0x1b9c6b586e49617))) (q (q (w 0x27c424a889c9ad7 0x2a541a8893ea0e7 0x10bc78f83f70b86 0x1d7422684770af6) (w 0x231c11d86ed09da 0x14840a743518b0e 0x396c7908d24885f 0x12262bd85b90912)) (q (w 0x148627284a31355 0x38124d5c28d03e1 0x128c7b88ba1019a 0x2a5627289550af6) (w 0x2a92692c2f71ef1 0x1b9a552c3cb1c16 0x19142f880b7167e 0xf2c26d867d09c2)))) (q (q (q (w 0x131c8938726816f 0x38160ba8d2c967f 0x306625184e71831 0x1a040738a470b95) (w 0x40c2261c4bb0986 0x5943cc8e171c4a 0x439c8a18720948f 0x464462f832b0ece)) (q (w 0x382e0b28e171c4a 0x15342038bc50469 0x3c925e2cd810aa6 0xe844cb83f71e3e) (w 0x396c67385790946 0x154c2a684ed080e 0x3d324cbcbc51b02 0x24246a54bc59bba))) (q (q (w 0xddc3734909912a 0xd0c04f4d4b8dbe 0x2d3c0b883190852 0x21c1d282b1005e) (w 0x42c204fc19b1a5a 0x5c45874343861e 0x1a842bf86de874b 0x206400d881a8853)) (q (w 0x377641588231a5b 0x3772792c01b1031 0x264a6eec331066a 0x139478b8dbb170a) (w 0x1b1c1564f4d8946 0x41e63838d129ef3 0x2ad283dc11503dd 0x2fec67c4ab58af6)))))) (q (q (q (q (q (w 0x32144a34bfb9476 0x33e633b849d057e 0x248283ec1812169 0x24862bd86a50832) (w 0x12c425a84131899 0x1a242c8889e989b 0x2c163818b04a103 0x3434841c4150c15)) (q (w 0x2562845c3030d62 0x1540ec508d98fe 0x9940b88380a11f 0x424629e89f484cb) (w 0x274a67cc67319f1 0x198c84ac223044e 0x3cdc2cd5099848a 0x1ae635c86209e6f))) (q (q (w 0x42284ec1970b95 0x26b4160803b050e 0x286c39f81a918ae 0x4052852c32f0ece) (w 0x502841c1e52106 0x84c0174b7f96fe 0x2dfa017c1990b96 0x26c441b42139ede)) (q (w 0x20ce41c8833108a 0x10ac45a86751849 0x172c0bf90b1052e 0x1832215c0110c42) (w 0x2e0c198840f0642 0x269470a8fff0cea 0x18942ea8255201a 0x10ac44e889f10de)))) (q (q (q (w 0x10ae180886e8643 0x5fc180834310f1 0x10ac00886210b96 0x20cc416852b0642) (w 0x17d41ef88290a56 0x84c0bc84010762 0x266c0078681005e 0x17a422683c90896)) (q (w 0x17f41d083f70bf2 0x19f42518dfb11ae 0x44414421389fe 0x84c4108fa31776) (w 0x3c0bc85f90946 0x13fc1fb83c91336 0x84e1d08dfb11ae 0x66c10486b9055d))) (q (q (w 0x3c0bc802f0426 0x1a1420083c91336 0x13fc2fa83f70d02 0x5e61d08dfb11ae) (w 0xf74026863d0281 0xfdc2f484a302f2 0x37ec46b84ff0742 0x13fc25b81408413)) (q (w 0x17a425183dd009a 0x235c27f83a107ee 0x1aba109cdfb02f2 0xa6443383218ce2) (w 0xc3c415434391b2 0xd0e34282cd0686 0xd0a25bc5430d65 0x84c01286030c32))))) (q (q (q (q (w 0xf74748804d0412 0xfdc2f48179080e 0x1a0427f83a10bfa 0x37ec46b84a3094a) (w 0x5e62fc8828804b 0x396c104c4190ab9 0x2fb2109c4a5004a 0x437c14c87cf0cea)) (q (w 0x229c454830f0687 0x20ac53f83dd9076 0x17d42f480310abb 0x396c1098f77001e) (w 0x84e6fd84a5004a 0x29cc20d84c30bbd 0x130e252867d080e 0x198c37786251059))) (q (q (w 0x58c12b8a5710de 0x3cc441c889f0fd6 0x128c41480111e4e 0x22cc06a87f28d73) (w 0x1faa3f9c8411172 0x3c9c41c889f01aa 0x26fc41687f30022 0x199206ac4a30d72)) (q (w 0x20e444f87eb04ae 0x111406a46b98022 0x17a4261844708f2 0xe8410985f90bea) (w 0x9472d845909fe 0x82206ac5fd094a 0x17e441488210022 0x9472d80d51aea)))) (q (q (q (w 0x2292012c4a50946 0x10ac3318c370c4a 0x180c1a1825705e2 0x1ae441c889f0fd6) (w 0x12445dd80111e4e 0x3e5206ac4590832 0x22ec3fa821388de 0xf74456434394fe)) (q (w 0xfdc1e48a730686 0x356018852b01aa 0x2d7c2a98e5b04d1 0x3c03d8bf50742) (w 0x13fc01283a31bf6 0xd0e23c8c1484d3 0x3541a18a730ab9 0x35603d803109fe))) (q (q (w 0xfdc539851d0411 0x44c1e68e1909c2 0x17f406a807b09fe 0x3c13485e9168e) (w 0x2fd427f83a31bf6 0x960bc83a1004a 0x9206ace8b0b35 0x269445740258bea)) (q (w 0x2804537885e84d3 0x13602688ec8747 0xf2608081a91789 0x20821eec0250ff1) (w 0x3e04416442b8022 0x11be071800e888f 0x232a03bc0770685 0x23fc237434395e6))))))))) (q (q (q (q (q (q (q (q (w 0x1954588446f9d0e 0x133223cc6b30d62 0x159431383bd158a 0x12966bf81868923) (w 0x130e0e68fc70535 0x36c20a8c56702a1 0x320484644cd8dea 0xdac29f852f03f2)) (q (w 0x2694686816b0682 0x3f020fcc68f0606 0x7fc32f44ff91b6 0xa5e17f8251052e) (w 0xd8a2aec03d1e7d 0x946128865f0402 0x333235cc5811a41 0x42a465347f38a92))) (q (q (w 0x3f84303883392b2 0x20e623489e0906f 0x197241dc4311a89 0x117432e484188d2) (w 0x235e2788d40908b 0x23b603981130275 0xf6234bc4f10d2d 0x1ad62778aef0d6a)) (q (w 0x18948028f132079 0x26fe68f83649363 0x136c2d884812109 0xeec5d344818cfa) (w 0x15a429d8ca31403 0x19b43c8895094af 0x254664b86cf0ec6 0x29be61982192079)))) (q (q (q (w 0x2b16218901d20b5 0x1ad62f384050d69 0x35fa577c633175d 0x640c3849b071e) (w 0x2dfe39184b1096a 0x2f164e9803911e9 0x368a5fac38f0969 0x1ddc39e8a451c9e)) (q (w 0x102c3304c158936 0x121c34b4c25896a 0x153c67a8ba6890f 0x138a34bc52b0aae) (w 0x19f434e841b210a 0x14ac4b186c30b6e 0xaec07b86770962 0x6c3ff87050582))) (q (q (w 0x155c4b8441b9732 0x71627681c492e3 0x214641087d510a1 0x328e3fc8025074d) (w 0x1b0c33e859f09b5 0x275c0e2459f8d7a 0x71638285891946 0x68e38284ed0345)) (q (w 0xfda005c00b05c5 0x342fe80910b86 0x8d4078800b05be 0x18640d183c708ee) (w 0x71409087050566 0x23645cc409189da 0x2c42cf82df85e2 0x2442768705078e))))) (q (q (q (q (w 0x155c16f86c28163 0x1c1404880b10346 0x2e645084091874e 0x24427b85550e0a) (w 0x13dc5af8e068163 0x42ec28180ec8347 0x36240d184a71cb6 0x13dc0588a8d16be)) (q (w 0x71409080910aaa 0xe8c81a40918e0a 0x49a076c2b30163 0x56415985790746) (w 0x68e38285551d6e 0x3dc40e2d04309c1 0x68c2d8844301da 0x1c142aa8eb722da))) (q (q (w 0x12f425180b081db 0x15541598eb701da 0x10ac0a480b18e0a 0x712058c0b109ca) (w 0x13942d884bd0886 0x201c2bc8f710946 0x2c456f880f0022 0x2c6382855522da)) (q (w 0x3b63fc808910a1 0x2c42608f43101d 0x2241d340ed81da 0x20a2076c0b101da) (w 0x14642b74149a242 0x207a0d1c6cf0da6 0x19f475040b18162 0xbc403386bf0252)))) (q (q (q (w 0x11f422182990fba 0x36fa0e2c5790b6e 0x10b413f81c50a56 0x2c43ea870501da) (w 0x71648887dc8163 0x3b4058815902ee 0x372a058c091103a 0x1c146e140ed8d36)) (q (w 0x153c3d942df993e 0x1c1464f82df080e 0x18f440f40b18162 0x5d43ea8d2f05bf) (w 0x20a2171c0b10112 0x2e6441080110d3e 0x3a1d1c81f0162 0x139476b8ab91492))) (q (q (w 0x19f41d18f171ee2 0x1c1440f855512c6 0x12021d1c0b11732 0xf1e33e857915da) (w 0x37020e2c1c51039 0xf1c0588b990e0a 0x1c1413d80b112c6 0x1c1413d822a878f)) (q (w 0xaaa115c3c70aae 0x140e14784779732 0x12ac28180cd09b9 0x2d02066c22b0162) (w 0x2e64066800f1bd2 0x336382822b0162 0x42f2115c1910561 0x3340058b150e66)))))) (q (q (q (q (q (w 0xb8c159840708f6 0xf1c2ab870504f6 0x20342c887da8017 0x3dc09480cd9006) (w 0x14664e0844309c2 0x167e4e0812d0199 0x205428c85b902b2 0x15e457482e30122)) (q (w 0x9ec005840701e2 0x2e38283c70aae 0x40ec0ac81c50ff1 0x155c20380f10016) (w 0x2c4382827b078e 0x2472005c09105c6 0x2c4382903b0b52 0x188c22b40f18016))) (q (q (w 0x346405381f0838b 0x2cfc3b540a78802 0x115e11d8354878f 0x14ac5d381a7224d) (w 0x3c440a83a3085a 0x2e9c0d3841a8a33 0x14ac17180b11b7e 0xe8c005859d0b52)) (q (w 0xe1c19380f1102a 0x2c2d485190482 0x2c421687051732 0x153c2038091103a) (w 0x5dc2cf441b8aae 0x1a745cc8dc08a33 0x1c14058841b12c6 0x2440ac85188a9f)))) (q (q (q (w 0x3c440a8ae905c6 0x33475083728a33 0x14642db847d0886 0x19f404882e315d2) (w 0x1c14058841b12c6 0x153c2bc80f1102a 0x2c45cc841b1c4e 0x2443ea83a28123)) (q (w 0x2c61db87ca8123 0xd343258645220d 0x3d944e940cd9cba 0x340c40a40f1866a) (w 0x62c5798a2485c7 0xa2c6918a2717ae 0xe8e4e4903686e7 0x31b2170c2e10591))) (q (q (w 0x10e220dc79d187a 0x10e654c86310ada 0x2052221c5eb1029 0x14ec51d4519a06e) (w 0x155e07c8a5a8a9f 0x281c094803508a9 0x11d43a687570aae 0xcd44798eea806b)) (q (w 0x1676811852c88ab 0x38ca2cfcce510b9 0x14f442e45a98a86 0x226424a88a48b73) (w 0x217400b885e8c8b 0x1a7e1e5813c8d3b 0x263a01ac27f0069 0x2f9c63346bf8a56))))) (q (q (q (q (w 0x4b4093918f00c2 0x1ece0c988148eaf 0x1f5620084050ab5 0x2476048801b10bd) (w 0x1fa65ce87e91195 0x3c189842f1be5 0x18f447e89651b3a 0x263e0218d72885f)) (q (w 0x13ac31e81130282 0x28441d6842e9423 0x296e4108a4991fa 0xac255cc6f31a25) (w 0x1f1259fc0e50336 0x843e2c549169e 0x207c00f8b3b05e2 0x34bc27881451056))) (q (q (w 0x2084072882302ea 0x3c0c0074b4f94b6 0x2052633c4f102ea 0x37ac0074c6d8fb2) (w 0x25d2651cb4f193f 0x20ac6518ca785e2 0x3c06f828f08ee 0x20845a78c67111e)) (q (w 0x100c1a14b4f94b6 0x328e77e8d8c98cf 0x2fbc65b902312c5 0x109461b496389c2) (w 0x2182212cb990416 0x337c3704c378806 0x333634182aa8dc3 0x15244d28ae7115d)))) (q (q (q (w 0x2e6418c83131056 0x5fc4674ae785e2 0x205457382b10702 0x4ec02980790082) (w 0x33960bf82a8919f 0x205467481d90d0a 0x44c0298079026e 0x1b5482782a899d3)) (q (w 0x29a42f186691c96 0x3cba334cb4d07aa 0x67c14681d717ca 0x90444086690552) (w 0x5344fb4669902a 0x17941178e4b1df2 0x67c0288a690bc6 0xa9410181d30b82))) (q (q (w 0x3440a866902fe 0x33a42f5824107aa 0x233c1c283810482 0x44c4478bab07aa) (w 0x28fc0e08ae68407 0x70644783d50406 0xbc45cc89751055 0x2f9414682a88407)) (q (w 0x74c034817f0fda 0x8be12081a91f3a 0xe0411789491029 0x21840e088a70406) (w 0x2eac44081131196 0x1b5c8b141c1911e 0x20bc342804f09c6 0x37e40f8818b0ca2))))))) (q (q (q (q (q (q (w 0x44c03c89490716 0x151c80042038566 0x5fc5d384b303aa 0x31c13e86770552) (w 0x315c1da82c10576 0xc410188150352 0x80e1938bab1102 0x95c1c586671151)) (q (w 0x1040ec85e30482 0x4ec66687ed00a6 0x8be1ea811311da 0x14ac41585c50d81) (w 0x1a1c24b84b115b6 0x17040cb81f105d2 0x8be0bf822f054a 0x4dc2f18a6908e1))) (q (q (w 0xaec26f84e3033e 0xaa42f2827d0d0a 0x2d341ea83270226 0x80c453822f0562) (w 0x229c221888f0382 0x80e44781c10406 0x1a04666813709bd 0x44c1ea85e300a2)) (q (w 0x1e46608814845f 0x315c3d942a580a6 0x5fc15280510762 0xaec13e82a885d3) (w 0xba40dc88150352 0x8e4116822f114e 0x44c10189af0476 0x70461b81c1064e)))) (q (q (q (w 0x208452d8b4f0e72 0x234c2a482688407 0xbc45cc83191056 0x223c39c81c10406) (w 0x7065a78a5b1042 0x80e1788975103d 0x23347ce8ce9116d 0x21a403c881500a6)) (q (w 0xe2c1938241119a 0x15ec101870d070a 0x50c3968f1f0abe 0x13c44158d610226) (w 0x2e9a116c1750112 0x1f8c43482571562 0x2092117c85b10ca 0x20540298ce91f3a))) (q (q (w 0x28bc5b2423b80f2 0x1524117823b0482 0x2054101822d103e 0x1cc03c855f0af6) (w 0x35840a1872d1e3e 0x2242788bab1056 0xc408981c102ea 0x7064108a5b169e)) (q (w 0x164c51780b30fed 0x90403985430b2a 0x3c03f87f68407 0x16542c98a2f0166) (w 0x14ec40f422d8482 0x10ba116c22d045f 0x80c116823b81d2 0x1f1444c42039e06))))) (q (q (q (q (w 0x841788543134a 0x3c072801f1676 0x80c2af8f1f0476 0x28c43fb42039e06) (w 0x150c4d2822d9116 0x8ee59d807f05e2 0x22641478ca70555 0x1ed431a4257801e)) (q (w 0x75412f81a90ede 0x1c3c0bf86cf0ca6 0xe041c582b1064e 0x31644d28cd505e2) (w 0x1a9c344858906ae 0x207460d868f0482 0x24c0558257045e 0x13ac11d813700a6))) (q (q (w 0xaaa11dc8150406 0xbc42af84e30d0a 0x8b411789a5145e 0x4cc11d80730086) (w 0x90410184eb026e 0x1f74518881c8267 0x16a2099c13302e2 0x80e683859b0946)) (q (w 0x1a9c101846b0fb9 0x5c40988139103a 0xbc4497420382b2 0x10bc06f887d1456) (w 0x2e5c039807f001e 0x2f72117cb0f0a86 0x164c1d8810f0956 0x8ee23489fd001e)))) (q (q (q (w 0x19c435882f10551 0x75415d817f04fa 0x95e02982190436 0x1fc11d8c311875) (w 0x14c1ab80ab00e6 0x28c461d40ab98b2 0x97e62c83571862 0x2ac12f8a5301a9)) (q (w 0x2ae101822f04ae 0x2ac29589650b51 0x65c46940ab8d4e 0x2054055813281ab) (w 0x12ac53084dc8157 0x2eb40ac8131001e 0x1ec27980870a86 0x2ae0e088210156))) (q (q (w 0x4c606f828f0559 0x20cc40f413382fe 0x1a4c0ff8431081e 0x1ac435985950b36) (w 0xbc447e85431d16 0x8659d802100fe 0x6840108133001d 0x205402981d903ae)) (q (w 0x138c09b8d708043 0x44c2ca855f1e3e 0x1cc2a18e8b0086 0x20540ec817f0042) (w 0x70441080ab00a6 0x2ae098800e8043 0x21a44d282f10555 0x167c1d280df051e)))))) (q (q (q (q (q (w 0x1a9c2178093001e 0x4de51887e28267 0x8ec43241d980fe 0x76421781330b3e) (w 0x4ce02986a710b6 0x4540ecc4031195 0x216a099c1330407 0x1cc0208faf026e)) (q (w 0x27a2020c1330226 0x4547d788cb068e 0x104043807b1032 0x860e088210042) (w 0x27a020c3190329 0x262441084f301ca 0x2984270407b9042 0x39406f85431272))) (q (q (w 0x1ec4d081411d16 0x840e0882109e6 0x20e422d8a2280f7 0x804258849b103a) (w 0x157c2c98a3b081e 0x4545c5409f925e 0x1ec04f82de8267 0x369204fc1c10a86)) (q (w 0x44c5bc84e3092e 0xcec1229028826f 0x1dac21e843b0d92 0x1ab42c987bb0efe) (w 0x116c38d80070e4e 0xe4c337849d19aa 0xbf425a84b1174e 0xd5c018892f0622)))) (q (q (q (w 0x4dc42d81c10a86 0x4de0e0882111f6 0xec41ea8c131105 0xb5c625419589c6) (w 0xe4c00387410212 0x4840188113032a 0x12743398497096a 0x208400782010962)) (q (w 0x28ec258866f0d62 0x150c06f80e5026e 0x205404f82df0382 0x292440f400780f6) (w 0xe3430184c8813f 0xac41788a430d66 0x14ec3448b0f0336 0xc9c565822c826f))) (q (q (w 0x9f417882bd134a 0x14ec0cd8aad0562 0x1a242c486a70e1e 0x26940d489dc832b) (w 0xac413e82f1057e 0x4dc0ca819b155a 0x44c29d8815001e 0x27c09d80f7021e)) (q (w 0x65652987f0826f 0x5640b8915d0b35 0x27e04f853b026e 0x1c04f82031031) (w 0x704410802100f6 0x4d41bb8962800f 0x31145bc81151196 0x3e4c3f340219732))))) (q (q (q (q (w 0x157c29e859280f7 0x44c09d804309c6 0x1a14147819b001e 0x6545cc84770562) (w 0x58c66a87f6813f 0x1ec29e859b174e 0x37c0078031032a 0x3e4203dc1c101ca)) (q (w 0x65403d809f02b2 0x20840e080071056 0x106422b861080f7 0x254c7ab83830042) (w 0x1ccc307831b198e 0x1624410807b0e06 0x1c4158b990382 0x1c0c18d4021895a))) (q (q (w 0xaec1c7805a80f7 0x199461f86cb182a 0x16e33b85691082 0x69c2e08f731641) (w 0x189415d8825033e 0x16c5168f450d96 0x158c33b866f093a 0x209c40c84b10ad2)) (q (w 0x2a242c9882d103a 0x5c403d8b99102a 0x704003882b0042 0x16e06f85028043) (w 0x7640e0853d0041 0x208459f800f0226 0x1c415805b1732 0xd5405280a08043)))) (q (q (q (w 0x27e0b8800900e6 0x13ac050ca110b69 0x2e6440f80a58c7a 0x4de003882b1042) (w 0x209c101c53d1545 0x2eb40ac81710bea 0x20840e081370042 0x1a6c212859c8043)) (q (w 0x2e6405280210416 0x162441080071056 0x408c70f40078382 0x109409787d5080e) (w 0x25a464d8d5b0416 0x3c1c373402181ea 0x337c26b8a3f06f6 0x214760822b11a6))) (q (q (w 0x44c00780410322 0x1652052c3fd021e 0x82e2af81379d16 0x1e404287d9001d) (w 0x205a052c0a50276 0x78402784e30d0a 0x234c36b83750316 0xa9c1bd81b8809f)) (q (w 0x1e40279057147e 0x39406f800f0226 0x166a027c3fd014a 0x17f40ac80a5832a) (w 0x20ac2a1804f02e2 0x3c72010c5890042 0xdbc0e482b1026a 0x5642ca855f1526)))))))) (q (q (q (q (q (q (q (w 0x7842f78543161e 0x20ac13a81330326 0x1c4108021087e 0x1a8c496404f8382) (w 0x36ec0a783d9068a 0x2c3c09c86db1cf6 0x3c08784ab1be6 0x17f437b804f00f2)) (q (w 0x208400381c10042 0x32fc2a1820a809f 0x20ac0278041074a 0x1c4108021087e) (w 0x17dc00340218382 0x3c0898b62809f 0x4ce02d8b990456 0x21f209ac53d103d))) (q (q (w 0x3d409a414f8a7a 0x5640b880a481eb 0x6e62fe80f50327 0x27a052ce8b0149) (w 0x29413983811bf2 0x16c072800f1732 0x39400781130146 0x16c2fe81b90266)) (q (w 0x64c1c5405b81ea 0x27c17885e0813f 0x162438780f51292 0x17f402d882b0d12) (w 0x20840038021009e 0x8641480078382 0xe2c1c2828d12dd 0x16e508842e809f)))) (q (q (q (w 0xfaa04fc11516e1 0x13d40b88f031a92 0x2962d481368147 0x44c0a18f1f0abe) (w 0x3d602d8f03001e 0x165a099c28d05dd 0x7c209bc1950b52 0x4cc024823f102e)) (q (w 0x1384326814d0d0a 0x384c6ea8f1d1bd2 0x17e409b855f1bae 0x16c05186390bce) (w 0xddc1bf84f502b2 0x1c246f5800f0226 0x13d407a8d1306fa 0x1b1a024c0a30c72))) (q (q (w 0x18842008cb707b2 0x2c3434182a10b96 0x358c59f837d175a 0x1c2402480090082) (w 0x179c27a86391a26 0x7042c488210042 0x10668786e68043 0x20840108ab91051)) (q (w 0x5c47f34007800e 0x12633f82aa8043 0x234c0f88b530705 0x20a4379805b832e) (w 0xac402482ab051a 0x12437b805a8147 0x16e155828d0562 0x1a444083a11265))))) (q (q (q (q (w 0x5fc00b8e83111e 0x29444740f5800e 0x9440e40a58d4e 0x2947458a0b0267) (w 0x3d43f64137802e 0x7c4132813701eb 0x1c39a819711a6 0xac405182ab051a)) (q (w 0x157c4138a8f102a 0x1240cb88d30dce 0x351a0a6c05b0562 0x53441541939ea2) (w 0x3a0c3f7414d8326 0xafa0c9c053054a 0x64c02880f72266 0x131401283d71032))) (q (q (w 0x207c515817f102a 0x192c5478017104e 0x9943238237047a 0x9f400382b103e2) (w 0x28c155828b051a 0xac40cb814d00b6 0x1a028c2b101aa 0x1e94484405b8296)) (q (w 0x28e00389f1111e 0x16c05191651051 0x1c3c68051105a 0x459444940a39056) (w 0x1e3402d80a31172 0x52202dc0071056 0x20a2051c0070f4a 0x2052051c0a31ade)))) (q (q (q (w 0x28c41140d58bf6 0x28e0288827105a 0x20b407a8567026d 0x205414689df02e2) (w 0x1c3c4138a8f0556 0x16c35380a30d12 0x16e02882b1000e 0x1c051c1671051)) (q (w 0x4fc5de82aa81eb 0x5d400384c51ac2 0x141c07a413780b6 0x16e02d813709f6) (w 0xc9c41184c51f01 0x20b41468cdd0702 0x131409bc50b207e 0x16c03d882b00a2))) (q (q (w 0x358464f4149800e 0x526158801f0292 0x13e1558709009d 0x13c0a481370289) (w 0x1c262807b1056 0x13e02d80510562 0x13144118f0b19b5 0x144027815900f7)) (q (w 0x1c0c5a0404f800e 0x12402781379056 0x56466c404f80b6 0x53613b8e8a8293) (w 0x9640a68c8f0701 0x52634780070292 0x3c2c0a48025103d 0x14402d804f1046)))))) (q (q (q (q (q (w 0x1444168007098a 0x13e02d8049026e 0x1c344ef828d0555 0xac402d804f02ea) (w 0x3c65980f4809f 0x14140ba8d611c0a 0x2092028c5051726 0x22c202dc5e7213e)) (q (w 0x1264416805b16ce 0x3dc2f9881f0bce 0x207469e870b1c5e 0x14400385071b7a) (w 0x264c23e820e80b7 0x28c5b684bf1b8e 0x28fc5f28acb0472 0x1c262811f01b2))) (q (q (w 0x358402d804f0626 0x3d206cc175027e 0x36602d80d909f6 0x1c02d81671129) (w 0x3a46b0809281eb 0x4de0ba8f0509f6 0x1c02d814701e9 0x14406c80f5826e)) (q (w 0x14602880f481b3 0x2f242d580a7080d 0x2db403f807314ee 0x51c40f8f0509f6) (w 0x16c06c837b00a2 0x13c1898319000e 0x3a43a4405182ea 0x28c78284fb1db2)))) (q (q (q (w 0x16e02880070e16 0x131408f8ed90145 0x5d46b0813f000e 0x146028805b1b66) (w 0x1c02884fb0145 0x1a028c05b1b66 0x278202dc829002e 0x1b942af8823032a)) (q (w 0xc4c1338be50462 0x29e18c88d3147e 0x150c06cc9f5104d 0x5645cc882b1046) (w 0x29c1c485f3103a 0x234c0288b991056 0x16e027831900b6 0x16c0038509028d))) (q (q (w 0xfd448780a480b7 0x3ccc2c1848d0a46 0x29688b855f1c06 0x29433585c50dc1) (w 0x234c1d286411b4e 0xc6400384c5147e 0x1440278b991056 0x13c1898cdd00b6)) (q (w 0x29666d882280b7 0x208c3ee85430425 0x5c45cc882b104e 0x16c18c88d30712) (w 0x29202dc051009e 0x1445cc882b015e 0x1b942af831317ca 0x234c51f805b0462))))) (q (q (q (q (w 0x1eb202dc04f0632 0x2962a186b31f9a 0x111a053c0511045 0x13145658823064e) (w 0x13c5cc882b000e 0x3a60b8805b00a2 0x2e64415807b000d 0x14407480af00b6)) (q (w 0x2944134051809e 0x29c5cc882b05e2 0x1bdc51f8217000e 0x29c304804f00a2) (w 0x13c5cc882b05e2 0x15b454c8bce80a3 0x4347b6800e80b7 0xc6457188cb173a))) (q (q (w 0x2a7a027c051009e 0x13a028c6f907fa 0x1e00387a105be 0x2052027c0171181) (w 0x3dac003407980f2 0x1bcc4f78d8680f7 0x29e591800e814b 0x192406084490151)) (q (w 0x1fc0b881eb04de 0x179c0878d548153 0x18e441540e989ea 0x3d603d878d1042) (w 0x218a08fc7a51039 0x459441541378f4a 0x207a0a4c0f5103e 0x3dfc41140f581ea)))) (q (q (q (w 0x5220c9c0f5029b 0x52600381931322 0x12da0c9c02510b5 0x52441641b9861e) (w 0x3d607a85011a7a 0x2b8c45e80db1185 0xb3c79d8a0b1462 0x376c6dd855f1116)) (q (w 0x1fdc4578f5f196a 0x526089802110d2 0x28c44328cf310cd 0x21843f1885b1416) (w 0x101c2af8e311272 0x13746ed8d731b76 0x70600781131cf6 0xc9c1a3821120bd))) (q (q (w 0x149440c8ecb059e 0x36ec2af85851e76 0x7040a48dd51bb6 0x50c0ac81750042) (w 0x5267d9800f0226 0x170c35d837d0d81 0x726542882a8383 0x50c6f480070382)) (q (w 0x70625d81490226 0x157c40e8d150fb9 0x44c0a181590042 0x44c48c40218382) (w 0x82c66b80208417 0x44c0a181590abe 0x70453981c88043 0x52400380211bae))))))) (q (q (q (q (q (q (w 0xb5464b4021804a 0x37940678ce68383 0x852067c3cd0946 0x13c4498420b84e2) (w 0x84621d8a1a841f 0x1832115cddd21e1 0x86c3e4422d881e 0xdac0198365204e)) (q (w 0x86e180812d024e 0x744e481b705c1 0x6441458bc317ae 0x8c60b087dc845f) (w 0x1fe2051c0a31041 0x3954411423982ba 0x141c27880a28477 0x1fc3ee40a389f6))) (q (q (w 0x514086800f02c2 0x1fe0ac813f1ac2 0xc940a180730461 0x28c03f863d11f6) (w 0x2a74411407f82b2 0x59403f88228147 0xecc02d407f8472 0x278c32a8bae80b7)) (q (w 0x16dc5ec852b06b6 0x15ba118c15908b2 0x834513423d9b26 0x161c1a68b8f127e) (w 0x32c40a420d8dda 0x6341b4882504aa 0x3ebc465819f064e 0x834416807f143a)))) (q (q (q (w 0xc9c0c640cb9056 0x2bcc7d788cb033e 0x8fe1b9822f105a 0x3f245eb83270685) (w 0x20545f9825505e2 0xa2c0158825047e 0x20ac065882300fe 0x208c7f18d6e8197)) (q (w 0x20a40e78adf105a 0x32c41083a70296 0x2fa2065c82b00fe 0x209c40a807f1906) (w 0x3a043ee423f8196 0x45c5b883a284af 0x8fc4ad822f001e 0x17cc414814b1042))) (q (q (w 0xa2c41580cb104e 0x33c7b888808197 0x128c6ea84db001e 0x8be641888a819f) (w 0x3fe211fc70112e1 0x3174094425980c2 0xe3c3ce8ba7108e 0x12d46c98d57093a)) (q (w 0x135212fceed0962 0xbcc82d843b0492 0x322c41f8f750ae6 0x5c234816b0b32) (w 0x99e5dc86c084cb 0x3fea134cbc5174d 0x17fc40a4277932a 0xa9600387f88543))))) (q (q (q (q (w 0x41ca153c6f11f79 0x160405b42ab9e4e 0xb7e2768488816f 0x33ba170c4f11241) (w 0x1c7f642e98bce 0xc4e34d852c85df 0x247a18dc28b1385 0x1bd475543258956)) (q (w 0xd1e27d8998868b 0x41ea1aac4f31549 0x240544373800e 0xdd613d85ba8153) (w 0x35aa1bdc21d14dd 0x18b47cd437d8bce 0xe164698e2086ff 0xd020e1caf30385))) (q (q (w 0xef421c43418d1e 0x293417280488747 0x9ac40a40498cfe 0x9b6136881484d7) (w 0x20520c5c18b1029 0x9cc40a426184c2 0x9d613a881484e7 0x2052172c5f71029)) (q (w 0x17c440a43a58bfa 0x98e1318814877b 0x2052045c08b1029 0x21440a408f811e) (w 0x2060408814810b 0x205203ac0751029 0x64440a407d80fa 0x7760ee88148323)))) (q (q (q (w 0x20520dbc1b71029 0x63c40a41bd837a 0x77e0ef8814831f 0x20520edc1db1029) (w 0x78440a41bb8376 0x71e0e581c683c3 0x1642049c1cb0125 0xa1485241cb8ca6)) (q (w 0xc3483e8fe087af 0x21ac012886c87d7 0xff60dd800e87eb 0x972200c28b207d) (w 0x265c251857b07b6 0x3c3453343db89ca 0x10c44ca8278885f 0x93465e44398b36))) (q (q (w 0x393c5a881831fb6 0x397c5d4866f076e 0x133c0828e4709a6 0x1ddc3e3879d0eb6) (w 0xa6a082c1012282 0x35da0c1c1290026 0xa0c871424d810a 0x245a21ec74f0e3a)) (q (w 0x1c6c093843f82aa 0x302223cdb90aae 0x20604b826d0102 0x236180808d0435) (w 0x245c393421b82ba 0x115e80289588893 0x1a3c29f85690b16 0x202c07a887288e3)))))) (q (q (q (q (w 0xc0c344778bce 0x1ca439281090e9a 0xa6c85682f305fe 0xaec15e81af0532) (w 0x7744b942bd84fe 0x16ba0eec08500f2 0x189c42242ff8c32 0x1b9455e86e288fb)) (q (w 0x285c2e88a068913 0x20b2246c6730202 0x14dc73a44998df2 0x269429b8698896f) (w 0x386070813e897f 0x3afa264c0851f41 0x134e01880791952 0x3a070c10d01c1))) (q (q (w 0x38467b912b09a6 0x3a269c17509f6 0xa6226ad12b1d7e 0x40bc293867505f6) (w 0xedc6e782ed2032 0x209c40e868f0c4a 0xe7c41344d79056 0xedc4214503975e)) (q (w 0x1c3426b8baf103a 0x189441085058e0a 0x209438284991056 0x135c31985048a0f) (w 0x20ac283889f1162 0x126624c87050e1a 0x169c466900b14cd 0x96226bc68f05da)))) (q (q (w 0x1a3c2d0902d0996 0xbb48058f2884b3 0x52c41582590d1e 0x1262282c81d0ff2) (w 0x5dc13983890886 0x87c2368ac30fba 0x30cc8789005064e 0x1e641ca881b0a0a)) (w 0x15ac78582591046 0x1a3c3fc86c5098a 0x2074220814b1056 0x4b3)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,12953264180),(5,9335065929974877265975),(8,139102516093015),(11,8120885333),(13,139103321989303),(16,4381532852988701921359624315920516),(18,14295834777),(19,116561655931021),(20,1121514519010779269),(21,15503646772),(22,77379554490087315307290784),(23,8338811121961370976389),(26,3763383518155996602372),(32,631424986385772037510161481862),(35,13825794191),(36,138000387440692),(38,896320791733747847),(39,1144050653250379861),(40,77077507516122547593936948),(45,544757998046270071655186948169),(54,255041945181172799619350069264),(55,571992890830880815),(58,79723788034088),(59,7969925795479465107591),(60,84121834545192),(61,106113140760661),(62,110510113611816),(63,100609676443681),(64,7674624745369370665000),(65,7969916788280344584325),(66,84121834528808),(68,1139534415212847257),(69,84122371432488),(70,35737684934681),(71,110511187370024),(72,139103321989175),(73,7379346223155702169641),(74,1144014920733589556),(78,563012080190693408),(79,968374536943902772),(80,65289927318511755533123636),(81,123154966519841),(82,9408960995957830828192),(83,7969714099905612628102),(84,7121222419309793476741),(85,738674460521955380),(87,15033565217),(88,633902377325933420680554405929),(90,2662693),(91,9408879927867479810249),(92,62871743399174749788635270),(97,8993669139),(98,1080995317645107374),(101,824226905892225049),(102,77380661434356520065622188),(103,626464763231352861888351043656),(104,8523382169133892935827),(105,9408852906269715112083),(106,2039848),(107,9408875425917187055816),(108,1080917243057479712),(109,1139543211641413805),(110,4132561602807366795308),(111,84122639949876),(112,7969952807179208827027),(113,117107988783156),(114,84122639835188),(116,1121514518138265747),(117,117107988668468),(118,1148557008301646017),(119,1135017062092415026),(120,572024226576769071),(121,954845044417790005),(122,16711688345),(125,633902377990552206066352316566),(129,1787976884513071108),(130,314465182945332324992721281049),(131,14942191480071398768646),(143,7379269648765816676439),(152,90170222338100),(153,14295441480),(154,14227873885),(155,569507428882049346893318266934),(158,9408852905719624179910),(163,16643711061),(164,4381532852988701921359624315895862),(165,16979533911),(166,136903493427296),(167,954873078675644488),(168,69827377766487),(169,77380661308244735986761873),(171,69520835587228885514117270),(179,14228070487),(182,8485894127209840713753),(183,53332488618049),(188,1646712),(189,508942496047636505),(193,238718269719232517),(197,95118829191208),(198,572019281995743270),(199,11611185192),(200,90718635196456),(201,959366786456289334),(202,1080973871396167761),(203,11611185204),(205,11074052148),(206,959377231817392261),(209,105785695184723516353790014),(216,4685936913317500477465),(217,252558206272996199300352745478),(219,100617059360808),(220,68726725287989),(221,100616522227752),(222,127005875298344),(223,4686036000755103023157),(224,69826370838587),(225,8523368657783106977924),(226,8191291231262276173935),(227,1035923583015108649),(228,16911884341),(229,1116954834894135313),(231,1148557009911996468),(232,1139537709519003701),(236,106115154231348),(237,11208532008),(238,824242854515777576),(239,11074084904),(240,792724804889280552),(241,68723839148049),(244,4648863265240792809516),(247,864791743836618804),(252,4686035998006323879961),(254,1157557610485874752),(257,648580475258576928),(259,21102731796260786667618108036480024580),(260,1135030266232520913),(261,72846488364282292471103628),(262,9408979012007084089396),(263,9408852905719422787737),(264,33854018585813373099032620),(265,62128917282833),(269,4362510361),(272,572013781216280623),(274,77380144799410671112683673),(276,14646962521644095184919),(277,4686031508153813434415),(278,4575283467173465800748),(279,9371846778641910595609),(280,5192853998652575074272923622055969),(282,1013428127551529110),(284,10201079841),(285,123155503390753),(286,12913153249393488076878),(287,1139543211977056444),(291,10773137257317372592132),(294,64986515060298955814387752),(295,8486403041664314974233),(296,508967235394977837),(299,79167588925465),(300,495221959581315458274209488949),(302,1013431976379195590),(303,34155954861285006193008665),(304,106114751782952),(305,97318524297256),(306,168800160858374197514638827182708870258713),(307,9335115471768526487716),(308,27808430148949908912529461),(309,106114751766568),(310,97318390079528),(313,106114751537192),(314,132504104607784),(315,563003285842657312),(316,309514329667076999896604573728),(317,9445872500154771898583),(324,51839470476738916413341564617579412852138670348305148503709237252),(325,12282388532),(326,12550823988),(327,12013690932),(330,83572884037685),(331,4169459592355054501933),(334,4686022459718040092679),(336,16174882856),(337,1148557009912258713),(338,12952436760),(339,1148554810285105371),(340,103366039732276),(341,1139537163924963430),(342,97867541938228),(343,846774597487591476),(344,103365100077108),(346,65289927183391671882604654),(347,51130982113313),(350,2089301134510211351803833256050712),(353,14832787541),(354,8191322751510859112615),(355,47832446869511),(361,3800421132488084480022),(363,33539064520726),(364,1148541614736023735),(366,121502545084448),(367,9445881507353758081184),(368,9408852905719288570009),(369,80274080735272),(370,1974312),(372,77380661420850671200747726),(373,4685968447310448222249),(374,563017031214342189),(375,77077913330981361664032792),(383,626472622134664608764942352572),(393,140204712902849),(394,567522276753776686),(395,139100906020916),(396,106115557072948),(397,869295344940531764),(399,139100905906228),(400,68726724984883),(402,69521425950597087592112275),(411,1080917243191697440),(413,1432213955031851062),(414,4648867771589467684908),(415,106115690905654),(416,572025876515356719),(417,968378385771298868),(418,9408924968811555643564),(419,9335065929424986906758),(421,1148541613930717359),(422,140200551833772),(424,5172640919135090053105432059625624),(426,8523364150336397279385),(432,34155733477830425617817632),(435,563017029201076269),(438,38388006963242141405921340),(440,129756533653668),(441,968374535467466804),(442,77380587521266242058461329),(444,8389304385),(445,69825900978223),(446,631421964366411451708906930366),(447,38388006967750691788636218),(450,9445881505704759009452),(456,569520428118590073068315631753),(462,76775054659769705311027350),(463,126452360945775),(465,572025879065714767),(466,1646632),(467,16980295892),(468,1013427027905290373),(471,9408911456361728368806),(478,15503794216),(479,8191322758108934250504),(482,6612318096553315727870111797805062),(483,1480759518735630159382039777918980),(484,4685936913316292403225),(489,50583239622709),(491,1416249785051858071799064684793700401908359192),(493,5172583969359257645680422563233926),(494,14295834648),(501,4686035973815725793288),(505,572019281593229374),(506,864775246732394560),(508,1459209714809741316),(510,824250550828695592),(511,224306412503116),(512,959370087005102132),(513,106115691372596),(523,562985690569449504),(525,2271867587300460226150969687719952),(526,77380661380305078804144288),(529,56630687965263),(530,1148557006959288372),(532,1153061708313092311),(533,139102583955577),(535,314474551271816547086895587374),(539,4686022487208381456452),(540,37782510959200007860224032),(542,14499433605051229192196),(543,46733338091539),(544,572019280922140745),(545,1892392),(547,117571172232811529457836036),(548,1824008432324231172),(551,126457260597391),(553,9408807865323961368719),(554,14905541237433698803765),(555,2576168111188822955005774448246828),(567,968391031362994228),(568,2576175538829316989266697464004652),(569,831929559901807477600748306448),(570,1315081331319046148),(571,136896043286552),(572,37783101291039164658663484),(574,508966138433626185),(575,216195324652363781),(576,5192918373956085552022920720220375),(577,4665511347147489878575640984207492),(579,68010268698601747398205585),(580,9445881510652762636460),(581,76473450434699700238286993),(582,3800475183379724541977),(584,508963389251969103),(585,1080987069898621072),(586,16979255381),(592,314474553079705560948094083081),(594,27203708975702418741567492),(603,37783101318061311977275438),(604,584376011005927966967048994868),(607,38388006967732546558181422),(608,1139528367697231896),(609,31131795408129440671145988),(611,17531453724441157293981700),(612,8301994206003068969000),(614,1148550411231813822),(617,2509133318712195875229806440855101607122477100),(618,65289004846184688071622788),(619,38388006967741342919606325),(620,14362288213),(638,1121515618521759816),(639,5192928284428608723548177992163538),(641,1080990362929963070),(646,1148557009375469774),(649,4612194960922965811241),(650,9445881522747122237628),(652,103366374359080),(653,572025878663061551),(655,563017027993190445),(656,8302025744948517314766),(659,2576135916889267167259876921819180),(660,1787975236655292420),(664,153522096325138618491951267844),(679,68726725288021),(683,1751930493294796804),(686,21460573363691889757585447),(696,105785658358789363949223996),(697,4649007398023202455628),(707,1148557008301646014),(720,572025877320769606),(723,69827377741871),(726,10773173287763390537732),(727,626472622134718654160500687036),(732,954863183070994486),(735,14905478154053029838880),(740,508960088569323561),(750,131405062922374),(751,9335178530960543686844),(758,12214345781),(768,562979093835259945),(774,4575283464424686731308),(783,1148557007093506231),(798,117108257234996),(801,1837530776884461600),(802,1144053407936053374),(812,1139547610023633044),(816,3394583758416938008601),(843,9335065932714931200006),(846,963886880704634934),(847,9408879932815282159817),(850,9408852905719489896601),(852,68727731888181),(858,1121520016971981000),(860,1148557009107017943),(863,121504424476725),(868,1639371844329447468),(876,1017926228882333748),(877,972895730300821651),(895,1013428127953748101),(906,9445881502405955821775),(908,30240126607365),(910,216055242866692),(911,1153060607526371541),(912,218254266122244),(913,50583239565348),(914,213858904293420),(915,222652312633348),(916,3318039),(917,15089675365617135403014),(918,7969961814378463568007),(919,21761550277852453192908804),(921,139104395731121),(923,508942495712141344),(924,106113677860960),(925,3186967),(927,3252503),(929,1153060608666992819),(930,3350807),(931,534850852799513325920885932057),(933,508966136890007593),(935,3219749),(936,3252517),(938,3350821),(939,4685909884021946712089),(940,963886881375723584),(941,3252519),(942,77078356133924276428005582),(944,11953868506118054551622),(945,216057927548972),(946,30829748465705265861550086),(947,217707194990636),(948,213861052039244),(949,222105241501740),(950,224854020571180),(953,2068956826090948387987620001529860),(954,1319596477093814276),(955,216060075294796),(956,567488191759032366),(957,3187007),(960,14905478154053499658272),(961,56629077106735),(962,1646704),(964,3252549),(965,3318085),(966,8322211925),(967,3187015),(969,3252551),(970,3318087),(972,222657145061452),(973,26643054691),(974,217709342736460),(975,27381252195),(976,712789),(977,3800421132488487018521),(978,4685981958111478079561),(979,35738289086489),(980,3318097),(981,549710364953505967435875033096),(983,3318111),(984,4612240023311276949550),(985,11073388584),(987,37936372719621),(988,1148557008704118973),(990,51682885181459),(996,2213848004917117108228),(997,77380661294669605875671081),(999,2213848004917117394950),(1000,1148541615004664012),(1001,140202833862860),(1002,123160135106767),(1003,1148555906574876724),(1007,4612194960923569856553),(1008,279807093676060184251115978796),(1012,7896062248092404195380),(1017,68727664713793),(1021,572013783632502857),(1022,1139533859148005463),(1035,106114818875444),(1048,140202699579596),(1050,212949263467218826628199448582),(1051,2576175538828874190838386907365422),(1052,4612194978517903646793),(1053,1010196855121231822689615314988),(1054,900782054391398432),(1055,3173168776439746789401),(1056,508967238280945737),(1057,56629546967087),(1059,1787969185918369801),(1060,4058747614811174461495),(1061,1148550411634614491),(1062,121504558719041),(1063,9445872513896586518693),(1064,16980295801),(1065,35737685008401),(1066,1646694),(1067,3542202753600629358668),(1094,36876001039406278252265522),(1109,247727118711201797),(1122,463922444504809545),(1123,1148557009174143191),(1124,7969817686545534189713),(1125,104465886789684),(1126,69827377741886),(1128,563012081533165641),(1129,140200686117036),(1130,69825297276990),(1131,8302034750498168823961),(1132,4026982453),(1133,77380661434343326463181007),(1134,463909248217456662),(1135,463922444504735766),(1136,69521167687169556727668870),(1137,47832447057945),(1138,572024230469492798),(1139,1153061708313116883),(1140,6752080350259691896919),(1141,1153060609002791125),(1143,572017630178107414),(1144,34155475169369098644021280),(1145,572025875844210733),(1146,34088551882774),(1147,1153061709319864540),(1148,46733808082977),(1150,968391031027605556),(1151,968391031362986036),(1152,4362510386),(1153,139104932864084),(1154,1148557009912430812),(1155,140204713058492),(1157,977347095474798616),(1158,12885696545),(1160,40134322102289),(1161,314474553079719074496963362862),(1162,495452588758982663),(1163,6174711827),(1165,1148557009375428796),(1166,1139534415145738326),(1169,572019282331172911),(1170,1035942826683719814),(1171,977365238222078024),(1172,7969682573058013659200),(1173,453136229485999194528797089862),(1174,9445881521099398504638),(1175,68725651447868),(1178,1040449724912705683),(1179,4685968447311387877414),(1180,968384434159108228),(1181,279807697290302658488111005712),(1182,69826370822199),(1184,549710364954037452123342520454),(1185,1148557008301686972),(1186,139103322218702),(1187,3172948079714691497988),(1189,3691421732),(1190,626473224678613065226743316512),(1191,7933059328923166031904),(1192,2576138397605417973879515526840364),(1194,1148541614467752086),(1195,563017030140862524),(1196,3320765255823988736044),(1198,117110606028852),(1199,117107988676660),(1200,100617260548159),(1202,990910129816936500),(1203,27203967257159742351622150),(1205,9445818456958974992544),(1206,105007722922016),(1210,8389304380),(1211,4686036006802416959543),(1212,7822144650911939199040),(1213,9408960997608574746814),(1214,1639378441399410732),(1215,309512213788597724866498904108),(1216,1139534415481462938),(1217,9335137992517187469517),(1218,46733808115765),(1219,968358042658717828),(1220,118207768879236),(1221,100615582834820),(1222,121504423968819),(1223,7969961830870466764935),(1224,69827377766453),(1225,119861063303365),(1226,68725852823612),(1227,123709488275657),(1229,117108257235078),(1230,508942496181854240),(1231,9408979012556504358964),(1232,7969898769480768733329),(1233,999917329072144537),(1234,69827377725500),(1235,571992890495336480),(1236,1139529467276443853),(1237,98417969037364),(1238,571992890495352870),(1240,572019281995890735),(1241,5570527285),(1242,9187478466036428349572),(1243,436895898267099168),(1244,33854018585810625662386222),(1245,4685909891719199383577),(1246,38387195238940657437827113),(1247,35738289020960),(1248,900803498021822473),(1250,31131979875570177766735876),(1251,3320792278522472734724),(1252,139100905914420),(1253,1148524020133937302),(1254,1117010369560707136),(1255,100616321007668),(1256,572010484829143110),(1257,34088551882790),(1258,46732801024005),(1259,106113677393944),(1260,53332622876704),(1261,3320765255824928448516),(1265,69827377856604),(1266,571992890495377446),(1267,6644473924),(1269,6510256210),(1270,139104127500494),(1273,68725651284021),(1274,508960090381426720),(1276,37783101264002721608179737),(1277,508942494772543496),(1279,4169401049959085973529),(1280,3800443657084364988487),(1281,4503229787095153064152411465392153),(1282,4685909891719534927897),(1283,30240126844950),(1284,563017031214399533),(1285,508960090515644448),(1286,8523395679932774555780),(1287,83015275585544),(1289,8389361717),(1290,138001393885276),(1292,563009333156831302),(1293,33854018585804027250196524),(1294,10133700633),(1295,68727664648261),(1296,4132561606655657492524),(1297,4132561614353581309996),(1298,1148518522240204950),(1299,103366375276596),(1300,14905541230836763238432),(1305,8254881845),(1306,68723839262773),(1307,508960089106333764),(1308,495452588020785190),(1309,68726725247061),(1310,328801260268757017),(1311,106115557081140),(1312,4169401060405856100425),(1314,53332018651161),(1315,314466089750377500406322790441),(1317,69517920537732896744988713),(1318,97868145918004),(1319,9335137976572322480292),(1320,105559626096665),(1322,1139548159443697837),(1323,314474553042884143591335829577),(1324,69825297104947),(1326,53332622934041),(1327,53329065615377),(1329,328793011515498503),(1330,14905478154053365456928),(1331,2361467000100808409132),(1333,67625804152854),(1334,9408852906269715611783),(1336,35738288988177),(1337,139103053717710),(1338,572010484829126688),(1340,1139537157682937943),(1341,3800421132487614603289),(1342,108312969494662),(1343,8389402677),(1344,68725651243061),(1345,8389042226),(1346,8389058613),(1347,62127776047141),(1348,131954817900625),(1349,100615380787251),(1350,1013430876733325513),(1352,3542202751401538994252),(1354,1148557008301646037),(1355,69827377619015),(1357,999917878962200726),(1360,1134986275296976928),(1363,508960090515800137),(1364,35738289086496),(1365,9298023809293376192564),(1366,97866468073524),(1367,138551351550127),(1368,572025879736737840),(1369,9445746397715198877729),(1370,77380661308242536896782496),(1371,990910679572709445),(1373,972895731307806868),(1375,68723839205401),(1376,8389320789),(1377,328789163828887577),(1378,508967237408383021),(1379,495452589698629654),(1380,1148524020133584948),(1382,633902378470176563582182523068),(1383,1076464776828543126),(1384,959350843269857414),(1385,9445881489757880590388),(1386,140754200305879),(1387,37783101264014815430705177),(1388,508946894765105169),(1389,8389304402),(1390,572024230469492830),(1391,139104932864213),(1392,1892424),(1393,106115691372716),(1394,563003284903239712),(1396,136904298913985),(1397,4685981958109330333737),(1398,8523409190731657134287),(1399,572025879065509935),(1400,972895730301067411),(1401,118209782145156),(1402,8892344059559316553780),(1403,9408965501208202059959),(1404,8302007727800624390277),(1405,4169428067157797052452),(1406,136901412061238),(1407,109413689344135),(1408,999917329072046233),(1409,38387490413869084560539692),(1410,1139543209829449888),(1411,968384433085481113),(1412,495452588557656105),(1413,569517706817844183808649404566),(1414,7969795168547397214260),(1416,67627347927110),(1417,68727664713788),(1418,1076479072627450006),(1419,69827377872990),(1420,77077323021672859131453593),(1421,562985691106353184),(1422,972894631594598548),(1423,69823804758733514997424190),(1425,972865490711134341),(1426,508946894630887441),(1427,1139531116745236676),(1428,3800358072196287201305),(1429,240189082819691435953056456774),(1430,1139543209829392544),(1431,549710364953505967436479070233),(1432,103912372674645),(1433,532377689003484988348226076697),(1434,1148524020133937318),(1435,77380144799408472895103136),(1436,1013431976379195542),(1438,62128917159968),(1440,1153060609606951100),(1441,8855473099851636269140),(1442,4685981958111276490793),(1443,7969952822025031721012),(1444,572025879736934494),(1445,75566055071195379099189394),(1450,105007051874326),(1451,9408852906269715513494),(1452,105007722962976),(1453,9445818439364641030196),(1454,8389042212),(1455,123709756711113),(1456,8523395679382079217814),(1459,463918595878494230),(1460,495452589698654246),(1461,38387195238940656766623769),(1462,1013430326977044532),(1463,972894630654926900),(1464,100617059221556),(1465,869299194304921649),(1466,68727060791341),(1467,6752080344761731047497),(1468,896316941429547060),(1469,1819489987813892140),(1470,9408852906269715611798),(1471,27808430148949908308459560),(1472,100615380787239),(1473,572019282331623472),(1474,1013430327178879126),(1475,1148518521837371444),(1476,3557171245),(1478,38387564200843729929953321),(1479,9445881522745175892020),(1480,1148550412104114353),(1481,136904298922177),(1482,572025876515315744),(1484,139101174472756),(1485,116558434312327),(1487,8855337958878606925848),(1488,9335065929974743187604),(1489,563003285440143392),(1490,139101174472878),(1491,414377900197355526),(1495,69827377872958),(1496,1135007166018068534),(1497,9445881516150320775340),(1498,1135033556780195901),(1499,1135017062092513341),(1500,138004548583588),(1501,138553499295951),(1503,77380661420845722727334087),(1504,824242854582960260),(1506,34088551882759),(1507,77380144799411771899838671),(1508,1013428677710028948),(1509,117109934825524),(1510,77380587633867217791598624),(1511,544757998046121431976292982854),(1512,1148541614467260563),(1513,4169401060404647960601),(1514,77078356138419077612617814),(1515,103366039478324),(1517,508960089106317320),(1519,46733808074805),(1520,1139547609352544449),(1521,1153061709319610556),(1522,106115355779217),(1523,1787959290313760772),(1524,1974344),(1525,69825498669118),(1526,508963389318750249),(1527,1130522268155822230),(1528,19042611016973841802141704),(1529,508942496047636512),(1530,50583239761993),(1531,3173083187703512612868),(1532,4575283472122610548780),(1533,309518863138878033458666840108),(1534,6174761045),(1535,216195324652478471),(1536,34088551653395),(1537,53332421550148),(1538,69825498669088),(1539,572010485097603104),(1540,69827377356839),(1541,1148540514956067020),(1542,8523368657785120546951),(1543,4649079440771954163756),(1544,13221855373),(1545,463924642386993193),(1546,2576106206026424949663344349339692),(1547,959370085729984564),(1548,1148536116775346377),(1549,69822679752751),(1550,77380144857966263838302384),(1551,62871263855890825760309384),(1552,14831755346),(1553,2287643987311497232388),(1554,3394583760066339667993),(1555,508960090381459488),(1556,328785314934104086),(1557,175375997321260),(1558,4648867771589669011500),(1559,68725651234869),(1560,8389361723),(1561,69827176046639),(1562,572019281391910959),(1564,77077323008157111104757920),(1565,33852284393686771224117264),(1566,33853465129440271045066768),(1568,2576143337577404545406726624821264),(1569,1040453574143418569),(1571,999917329072070806),(1572,1148557009375387855),(1574,2576135918400793430707230954848280),(1575,1148557009375445182),(1576,1139542110049198132),(1577,4362280982),(1578,9408924967160811806772),(1579,463909248687333417),(1580,68725651152941),(1581,68725651284027),(1582,56631425687559),(1583,22542136057861),(1584,463924644064911433),(1585,270245117787709446),(1586,105007051849766),(1587,968380035038740532),(1588,1139516820879081524),(1589,787368252881775604444546121774),(1590,81373725884456),(1591,572019281995808830),(1592,69825297129531),(1593,1157494381789184064),(1594,9408924972110560370878),(1595,4612194978517299568672),(1596,103908211408928),(1597,508960090381426753),(1598,360328107062009881),(1599,572024229395554336),(1600,572025876515348512),(1601,40134926139417),(1602,463924641380319239),(1603,247720521641435143),(1604,140204712779969),(1605,35737685041184),(1606,122604070346814),(1608,8191322758106854899847),(1609,972895727079120967),(1610,972895723387936791),(1612,76170591758970140204089492),(1614,855784546460942375),(1616,14942425702990713929806),(1617,2535603291679103700820683603165228),(1618,5172633490890096238072543470608551),(1619,12684599381),(1621,1148557009375043636),(1622,122610378350624),(1623,9408979007059282010313),(1624,8191327264451435749459),(1626,7969961829224622252167),(1628,9408979020803646873652),(1629,999917329072046230),(1631,1148550411030372524),(1633,67103352950408152362049574),(1634,549710667369639997507639894057),(1635,1153060609002537147),(1636,77380587633869974691758132),(1637,98531217821736868141146180),(1639,1824027674583752780),(1640,1783495277937418316),(1641,1121517267924459668),(1642,572010485164662857),(1644,563003286044188704),(1646,132504104681649),(1647,137999716352052),(1648,999917328870326343),(1649,999917328869679127),(1650,103366038814757),(1653,563012082338439233),(1654,118209782268051),(1656,77380661434356521609445582),(1657,1148557009375371469),(1660,255041643134230372695291396100),(1661,463906499438460975),(1662,122602056712224),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1666,68010120926460533521105029),(1668,1148538315999994054),(1669,631416522428858306711823810598),(1670,563017030878896181),(1671,1076486768202145926),(1672,123709890928846),(1673,140754200223897),(1675,436900845800595473),(1677,53332622876737),(1678,1013431426824708302),(1682,1842040971433844782),(1683,139104932864216),(1684,140204444491929),(1685,1153061709319749852),(1686,139103320932406),(1688,1121518367771648213),(1689,139104932864153),(1690,9408979020803647135957),(1691,436900846203641888),(1692,1148550411634352305),(1693,569520428118590078569229238409),(1695,7969817696441138839687),(1696,8191327264458147291289),(1697,631421964071223004235155488940),(1698,123315045791160495952724012),(1699,1148557009173881022),(1701,9408965508355497402529),(1702,7969961814377993674887),(1703,68725986951193),(1704,569517707998579934010404946054),(1705,69521204589670402100478086),(1707,508963389319012425),(1708,572019281996005438),(1710,563012082338439193),(1711,14228103255),(1714,1892464),(1715,6752183940748373975134),(1716,4381532852078428455908801713012761),(1718,69825297096763),(1719,2039880),(1720,116009483796532),(1721,972895731307823254),(1724,56629546852399),(1725,1842020078028251140),(1726,232759931426677612220204130308),(1728,120960709206217),(1729,9445881505702342967468),(1730,463909248888594464),(1733,563017030140936269),(1735,7969961830873688367239),(1736,563000535318634528),(1737,6376087637),(1738,727939572700690847966047551493),(1739,8191322699277344890918),(1740,990910679573217413),(1741,1751935993403334700),(1743,6509764630),(1744,53330676228118),(1746,68725986992210),(1748,563012081197359145),(1749,2576175538829759720132764454305838),(1750,360328106927661061),(1751,9445881510652964102334),(1754,2140029502325107499012),(1755,1139548159443837116),(1756,40135865606151),(1757,972895731106570390),(1762,14942245545809868374022),(1763,972894631594926228),(1764,9408879927867479834831),(1766,572025878461554743),(1768,4686022496006085025847),(1769,88859811125186252303917062),(1770,999917878962176135),(1772,1121518367436087431),(1773,972895731106242695),(1774,572025328839942191),(1775,40133852315665),(1776,4686035998007800373303),(1777,4362526773),(1778,1139528917520589001),(1779,4685909895568832258101),(1780,1130525566757953671),(1782,35738289143833),(1783,495452590437032015),(1784,572025879736934462),(1786,77380661420846272885686447),(1787,8302007728900203028615),(1790,117106310848599),(1791,571992890830938160),(1792,2089231806845254059076751081005060),(1795,77380587521267341637361870),(1796,21103786568223535939442643953273323524),(1797,38386973832963681685938201),(1798,563017031214440493),(1799,571992890495352854),(1800,571992890495377430),(1801,999919528296767623),(1802,508967236401635369),(1803,53330676531260),(1805,569519521424225367597751271558),(1806,77378373754327766762922036),(1809,53331213230105),(1810,35737148137504),(1812,140204713058524),(1813,91816133935174),(1814,140204713124056),(1815,140754200207513),(1816,1148524020133838998),(1818,2576175541549842782730036271595564),(1819,53332421566486),(1820,959367336950964276),(1821,972885831676248197),(1822,8523368657784918974599),(1823,9445881515601102069975),(1824,549493036447866899),(1825,869295345343234198),(1826,13429734148748377497644),(1828,1148557009912316124),(1830,14362312789),(1831,38386715538020300621275180),(1832,2039920),(1833,4612235519709502054470),(1834,83569393803297),(1835,563003285440069692),(1836,110016271317448633482649637),(1837,123709689569481),(1840,4685936895723972141081),(1841,2576175541549953472209375438929973),(1842,14905541230836763295776),(1843,8302034750497363517593),(1844,1139542655241158743),(1845,53332152868889),(1846,563000534513369133),(1847,131957436235919),(1848,572025878663061566),(1849,463901001746030614),(1850,37783101318059662709833774),(1851,4132561604457372418052),(1852,9408852905718818726041),(1854,222105711386670),(1855,436901396831920160),(1856,22542136057873),(1858,77077507516136843392909465),(1860,1148557009375518910),(1861,9664471073),(1862,9335178463332792803345),(1863,122602056753184),(1865,65289669010055928600780935),(1866,1130525566690705558),(1867,77077802650529023699435670),(1868,1004372544080191591),(1869,4169401045560502591513),(1870,572025879535558743),(1871,68725986951200),(1873,1677860872),(1874,122606351818844),(1875,37782068178787746623897644),(1876,423386197419933721),(1878,69827377856565),(1879,1144030862041358423),(1880,508960089911697440),(1881,1144031967324389497),(1882,1148557009375207613),(1883,9445746396616225054880),(1884,14363033721),(1885,14228103221),(1886,1148557009173881015),(1889,67103352950408151892246566),(1890,77380144799411771630887057),(1891,1139534415213011092),(1892,1153061707239112827),(1894,1837521980522930254),(1895,391853304319385607),(1896,463893304023654407),(1897,1148557009174143198),(1898,138544975421525),(1899,1153060606586691772),(1901,40134926082070),(1902,391853303446970393),(1903,47833453633555),(1904,8302007728900136337558),(1905,56628540219439),(1906,1035945576267456614),(1907,47832447000584),(1908,1148557008368713906),(1910,6644531285),(1911,917576),(1912,59927410679853),(1913,7969948290934727827509),(1914,31133160660864922755940356),(1915,4649011904371877331020),(1916,1148538315932745878),(1917,47832447107091),(1918,563017029335531597),(1919,10773132748769539981316),(1920,1747425245675167748),(1924,1480776851709827138538265917972498),(1925,139652338819167),(1926,69827377405997),(1927,309519165997522238921828179974),(1928,9408852905719624155286),(1930,572019281391935567),(1931,1139534415213011140),(1932,37480869867659605177909324),(1933,84023517582450822507331602),(1934,999917878961823879),(1936,1040455223679312073),(1937,4686036006805437079607),(1938,139103321989174),(1940,38386900045993434027507756),(1941,4027015221),(1942,123709689569425),(1944,1139533865389334624),(1946,1121515609998917656),(1947,64684910555972235048960032),(1948,314474552378625695109095997484),(1949,1144037465621504206),(1950,136904633532488),(1951,17531416839961858464342022),(1952,1148518522239320087),(1953,139104932864215),(1954,508967237542551600),(1955,1819489987276906528),(1956,436896997912944708),(1957,68725987065921),(1958,1139534415213011094),(1959,495452587550908438),(1961,572013781216305199),(1962,999917878961954963),(1963,77380587570810235804811452),(1964,4362559541),(1965,136903762042976),(1966,968389931113570457),(1967,999917329071923353),(1968,119860593467525),(1969,572024230469533775),(1971,1153061707440677054),(1972,279805279438555332391464910852),(1973,8389304373),(1974,100615582687284),(1975,9408965508355497320620),(1976,1139534415213011077),(1977,27203967239142594794635270),(1978,314470925711986937148620578848),(1980,67103352950434544265363508),(1981,589329282504212405109125357576),(1982,391847256133115929),(1983,136904298897601),(1985,8302039254097997709509),(1986,1121517267924459716),(1987,563012080190693401),(1988,38387933104204405648506956),(1989,968374537145335961),(1990,9445881522747994726607),(1991,463904850171043881),(1992,53332018855968),(1995,29017540449518823783596048),(1996,62129655373872),(1998,463901001410486280),(1999,508960090381426713),(2002,7969952794534355206277),(2003,463918595744276548),(2004,2576088874563385199977861585756204),(2005,279807093676073700546348187692),(2006,1134976931260276789),(2007,100616455241780),(2008,51682885427219),(2009,968391028141875336),(2010,7969961814378463568008),(2011,6715186868710013722689),(2012,572008833883758630),(2013,391851654649405465),(2015,802222928558244474498941788230),(2017,4685936913316963606569),(2018,972895731307413637),(2020,436884902143983641),(2021,4685936903971114770473),(2022,508960090381541455),(2023,1148557008100139191),(2024,222105442885678),(2025,68726725238869),(2026,968378385771577497),(2027,1004372540053184550),(2028,463904850170945558),(2029,328789163828871193),(2030,1035941177416278183),(2031,34156250045217882449068076),(2032,69827377856572),(2034,4686036006804967137335),(2036,1130522268021588116),(2037,9335137974914732498981),(2039,38385424153325907137044505),(2040,30238717452307),(2041,68723436593188),(2042,572024229798355023),(2043,3099395315889243996164),(2046,436891499951816712),(2047,69826370871355),(2049,104465887019047),(2050,572024230469304367),(2051,360328106927792153),(2052,283753167957860360),(2053,8389091381),(2054,508942496182009897),(2055,860249655597301801),(2056,68726725271643),(2057,38387564164811084083363872),(2058,68726724976693),(2059,4685981958108189401125),(2060,572025879736991852),(2061,563012080190865453),(2063,62129789599789),(2064,68725987065881),(2066,69822218338743175975985174),(2069,105007723020320),(2070,4612235519709502054408),(2071,563017031214809165),(2072,1819524072808636460),(2073,67706967008232606685118516),(2076,123705863905296),(2078,67627347927078),(2080,3800452665382795665449),(2081,684630166488514613),(2082,56631426015279),(2083,30239321432071),(2084,50583239729157),(2085,38388006891177951707627582),(2086,508950742452011053),(2088,53332018733109),(2089,10773146266165894774788),(2090,47831507476487),(2092,572025877454987272),(2093,62128782958640),(2094,237713202851774116047855476780),(2096,1787959290313637892),(2097,46733271146501),(2098,68726725025845),(2099,544997682218082321),(2100,572025877991931983),(2101,40136536825881),(2102,32988905971753),(2103,4899151889),(2104,68725584339004),(2106,9445881516150320717996),(2107,88859811120683203371794438),(2108,1121528813467656345),(2111,272377942098461808596523040772),(2112,72543444928324136981569553),(2113,13429792697192867651637),(2115,2292167330482734923580456246067206),(2116,68726724984891),(2117,110016861820450413839032364),(2119,216195324518277127),(2120,508960089911664672),(2121,572024230267854903),(2122,61026586763311),(2123,314470926228392185669124931588),(2124,4169324478868675223593),(2125,896316943107244164),(2126,1062973770028130356),(2128,51130847756321),(2129,436884902144081945),(2130,1416249785051858071799064795492179242675150872),(2132,37782363340203724858834988),(2133,35737685041193),(2134,1819489987679658030),(2135,4648867771589668995111),(2143,1157565307067269232),(2144,391843407708102681),(2146,3136315827283694764036),(2147,30240126869509),(2149,563000536124137532),(2150,37480722203630075017469996),(2151,68726725247027),(2152,1157564208629153856),(2158,572019281995980887),(2159,3557138473),(2167,83568722632727),(2168,572024230469156911),(2171,53330676514864),(2172,5704925261),(2173,77380439947316950446899353),(2174,4169401049959085973511),(2178,1974392),(2179,77380661434356521609183406),(2181,4685936901221664596009),(2182,307043285919005528165165137964),(2186,508967235126427693),(2188,436889300391763993),(2189,4169459609948582846505),(2192,2039910),(2195,328789163828887559),(2196,29140413915141),(2197,7969817686545534091396),(2198,572010483352567863),(2199,463901001544704022),(2202,1842034374364053553),(2203,553978492522766369),(2204,124807321936022),(2207,3557064723),(2208,69825095983126),(2211,571987392802971689),(2212,1892472),(2216,1148557008704340161),(2225,139650796011693),(2229,864791188107345973),(2244,1153061699789250623),(2245,1035911484024823841),(2247,53331481927712),(2248,571992889958408224),(2249,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c176900b12b1 0xe543028eac872b 0xfc21cac5a70882 0x343414f86550032) (w 0x299c42387210606 0x135a1f8c2ed0ece 0x41407f83f118e2 0x1ef41ca83fb2282)) (q (w 0x96458b85a7119a 0x20ac40e868f0882 0xaaa07fc14b0ff2 0x41626281d10022) (w 0xb341938683163d 0x6f481280f7059e 0x44ac03c800e83a3 0x38626480e104b3))) (q (q (w 0x12fa1cac4fb0e72 0xc0c0df83410656 0x207c41183951036 0x744785814b1056) (w 0xe5622084c50d8a 0x12840eb83b90ec9 0xcac12a86050a4e 0x6fc68683410a26)) (q (w 0x20ac40d868f0606 0x264441141bf8296 0xbb44d2852b09a6 0x207c187882b0d1e) (w 0xe540df814b1056 0x72440c41bf8566 0x5c07f81bf0296 0x2e0207fc825103a)))) (q (q (q (w 0x2b1c2ed850301ee 0x52c415881d076e 0x3fc31285cd0ca6 0x20ac7918818837f) (w 0x6fc07f86250296 0x3d746ed8d5281ff 0x25e20dfc115059e 0x214591814101ce)) (q (w 0x1e40104395822a 0x6ec08c82ce8773 0x35cc6dd815687e3 0x120c89541578946) (w 0x217408a83950e5a 0xfee402888f12f2 0x1ffa220c08b0285 0xec09444838036))) (q (q (w 0x1b5c345403b806e 0x350426f8fdd059e 0x12666dd85e7022a 0xd3c36b8f1d038d) (w 0x1a2c16682cb01aa 0x55a25fc5e7022a 0x34fc0074157822a 0x13fa253c685094e)) (q (w 0x71c16444c98946 0x100469f8aab155e 0x134e31e80070516 0x188c33a8c650dcd) (w 0x135e0d48b091826 0x38c227fc3ad11f9 0x35ca281c1110376 0xe540a445059aa2))))) (q (q (q (q (w 0x128c256887110c2 0xd0e1a48342872b 0xad42af819f1985 0x8215ac6251ace) (w 0x8625180091a9a 0x3752283cf3b0979 0x114460e45098946 0x183c39985090b0a)) (q (w 0x2425183b888a3 0x35646498c6e8013 0x14267eb8cc48773 0x44aa291c0e51559) (w 0x119430645259f4a 0x112e2258fdc8a4f 0x18f471c84a71639 0x426c6c7800e894f))) (q (q (w 0x3ac01489ce8a5b 0x128c65a846e8053 0x141625185048b07 0x71a2c2c03f131d) (w 0x45c67682cb0466 0x3db425342338526 0x50c03c899a894f 0x6dc0f8413f827e)) (q (w 0x28941a68291059e 0x10362068ef68b23 0x2a22cbc7b3139d 0xa4c4e54097812e) (w 0x167600c894a8153 0x13462688435099d 0x18147f9872b07fd 0x14a4767459f9cea)))) (q (q (q (w 0x18142cf879d0002 0x2a608680a88a53 0x1e404281df0155 0x27603f809c8157) (w 0x1f220efc33115dd 0x17944534005800a 0x23847ab459f9152 0x109c16681bb037a)) (q (w 0x36c30a820b0e86 0x45413a838315c6 0x28fc0db831a81b7 0x10646fa431b8632) (w 0x184c5f186bb1392 0x190421444198d36 0x312420c89c9080e 0x16a61e9886c884f))) (q (q (w 0x38a4178852b0aa2 0x154648384271d6a 0x15442038cf30b51 0x312471482f10a56) (w 0x109e48384271d6a 0xf64287810f1df1 0xd241f8455181ae 0x1a842a88b4a87e3)) (q (w 0x12a620284a90afe 0xc7618e91630705 0x112e578844b1ea9 0x21409c824d001e) (w 0x76c06d413980f2 0x213a06dc1b7174a 0x78433f8ae306de 0x4e406d82cd1faa)))))) (q (q (q (q (q (w 0x3bbc596811507be 0x3b5c52740db84ea 0x1c8c178817f1eae 0x12b429e860f07a6) (w 0xb362fa888a83b7 0x29cc2bf89ed11ed 0x2e9a2a8cc890626 0x16a6695852b122a)) (q (w 0x14322d5c1a91471 0x94c7ce450d9892 0x15e45e345b580d2 0xdce5bc83728b77) (w 0x3b6c2e1c67318b9 0xc2c5bf84b1174e 0x6c42d45c587a6 0x6c42e45d18122))) (q (q (w 0x34aa2f0c86d0122 0x178e2bd8f8d128a 0x170e25885c3174d 0x17ae2bd8a6d1c35) (w 0x17be71f82e1080d 0xe122f8c17715a5 0x2834203848f012e 0x83c27886a505c2)) (q (w 0x5dc70e40978af6 0x6641d58bb8870b 0x83c2f741998c3a 0xd2c0248d4a8757) (w 0x29b4226895f005a 0x128c272825d0bd6 0x11342f5402d8af6 0x128c272825d0dca)))) (q (q (q (w 0xea420340498af6 0x5d40548c3909aa 0xd2e16c834909f6 0xb841078e85080d) (w 0xea654288b485c3 0x188c07b88e71e21 0x1f2c2d582c10762 0x101a247c57b0352)) (q (w 0x13ec0ba8b371632 0x15342bb85b689ab 0x16de30b866a8aef 0x108425d85a30711) (w 0x33742a984850cd6 0x36bc33e86a3080e 0x18ec4258c75125a 0x20447b588048713))) (q (q (w 0x4640268f108b47 0x19fc1a28199001e 0x15ec57b83250cfa 0xb641a484cd080e) (w 0x13ec0ba80e085b3 0x127c8948d7c81c3 0x1462192c8c50cee 0x2f2c57943458636)) (q (w 0x1ffc74087e28bef 0xa6454583648bf7 0x14ac36082f10bfb 0x65405185ff8b36) (w 0x12ac2c08ca48147 0x3c0238e6f089e 0x6ec1368081017e 0x11640b285fe8103))))) (q (q (q (q (w 0x28c13681e10102 0x208c40d85910d36 0x16440ee861b031e 0x1a2438b8819022a) (w 0x21942dc8c7a8103 0x28e430885910b6 0x45428c8b711391 0x1a2438b80810146)) (q (w 0x138c1d885d88103 0x44e47c586d7033e 0x45434186810b7a 0xa4c2558ee8817f) (w 0x1e4042800e832b 0xb1449280ba810b 0x3d84165858108a6 0x3c1b284a9064e))) (q (q (w 0x8540dd82f10d6e 0x7b40be826d03c2 0x1c5c30d813902b2 0x4542c8818f0d12) (w 0x424443a40bb804e 0x56405d886d10d6 0x223c4c288708177 0x6542e5838d0176)) (q (w 0x1a2438b861b031e 0x209405f81150b22 0x1c5c1d388190102 0x62c51340818d12) (w 0x2dc45c389c90177 0x37c0f740bf822a 0x2c3412c40df821a 0x3941fe41398516)))) (q (q (q (w 0x39606f81ef1f5e 0x4bc00781910559 0x37c09c80e50222 0x28c14580bf0a16) (w 0x20634487170102 0x1d60dd807503c1 0x1fe205fc7270f01 0x992088ce55024e)) (q (w 0x26dc4138a0b1b26 0x221474680708273 0xcc21e87310272 0x4443fc812d13aa) (w 0x207c72a869b0d4e 0x1c5c41180719036 0x3eba040c0810d12 0x2ea088c1bb0232))) (q (q (w 0x272428c4119863e 0x4641a682c9036e 0x1c5c40c80810516 0x59455440818d12) (w 0x7ac88383271036 0x20440c81150b22 0x166a09cc3a71046 0x207441384691daa)) (q (w 0x63e29d89f28317 0x4e440d881f1056 0x2e3c28c41399046 0x4e404080a3032b) (w 0x39608a80e48147 0x227a0eec1391032 0x207c00b853b1e6e 0x1d6434e807f1046))))))) (q (q (q (q (q (q (w 0x4e4051882b03ba 0x207c72a818a8147 0x28c41180711036 0x360c17880ba80e3) (w 0x14ec2ca855f0872 0x28e03f828b1056 0x207a05dd13507fd 0x28e40d81950146)) (q (w 0x223c4568ca70a31 0x206403881950146 0x33ec15e40718102 0x7dc826408184fe) (w 0x4e63d981e08147 0x18342d7832918f1 0x10ec562865d0c06 0x166c288852b0ae6))) (q (q (w 0x1a244db8a0b0e6e 0x62e0b28469002e 0x209c41581dd8d8a 0x7be66f86de83db) (w 0x7b4413853b18f5 0x206c038881f103a 0x300405f40719046 0x11d4223874c817f)) (q (w 0x407c20a860c83db 0xcb437386230cba 0x8562af83270652 0x19f46f48d0f09b5) (w 0x1c212cc6e30dca 0x322c700407185ca 0x5ac03f87fe84cb 0xd9408a916a84db)))) (q (q (q (w 0x2ad41938b1502b2 0x1bb43ae8587118e 0x5645ac42bd89e2 0x1a140a182cb074f) (w 0x15ec43388d7022a 0xaf45e8808509e2 0x1c400b8821057b 0xb0c46d43fd9bc6)) (q (w 0x13c4376875d1a56 0xff44e688790af6 0xb0e7b580710d12 0x1ffc2c383270f4d) (w 0x186c5e643fd90ce 0x161c06683270472 0x336376869b0eba 0x33421ec21b1021))) (q (q (w 0x378c03882c307fa 0x33410d8806819b 0x422a066c2c3002e 0x1d543b487c31aae) (w 0x7fc33a81870e9a 0x1aa414c829f0a8a 0x41c483189f320ca 0x18bc33143fd8606)) (q (w 0x1da4392845d0492 0xa7c0ff81870e9a 0x22c44688f5920ca 0x418c1fe830320e2) (w 0x34aa066c0cd0606 0x1d7421685c50a56 0x7fe439857b0dda 0x19d41768d570949))))) (q (q (q (q (w 0x41c414c829f0ce2 0xce21fec8d120c6 0x1aac77643399856 0x175a223cd5708fa) (w 0x8646bc83e113ce 0x42a47ef8fab0cba 0x111c5bf85330d56 0x234480583fd061a)) (q (w 0x21d440081ff10f2 0xb0c06689cd10e6 0xaf2066c0710d12 0x5c43f886b1bc6) (w 0x7fc3d3880283ff 0x22242c3832710d6 0x3347b5801710fe 0x4bc7bc40cd80e2))) (q (q (w 0x2ad42268b150f66 0x20ac376875d118e 0x1ffa097c57b09e2 0x65421686230b52) (w 0x2044376875d118e 0xc9c6f641ff8af6 0x8660ff882b0b0e 0x180c0ae8c250cb9)) (q (w 0x10b431186bd0a56 0x1a6c3ae88c71286 0x146443342bd8dda 0x245434b42bd857a) (w 0xb0e46389430c46 0xbc40ff82bd1056 0x21920ffc12f0432 0x42fc45d81950586)))) (q (q (q (w 0x4bc10c82f103fe 0x1c400b8821104a 0x2e9a038c379019a 0x3362a48db9088e) (w 0x1c640e80711035 0x207a097d02b0595 0x67c5b4407180e2 0x18544a286c2832b)) (q (w 0x26020ffc6f51892 0x190420381f105ce 0x231c624823f03fe 0x7c6178882b0b0e) (w 0x3f52038c2e500e1 0x3af41a4864f046e 0x1c441588190c3e 0x12d4642908683ff))) (q (q (w 0x14f4339849d0936 0x9fc411882713d6 0x1c40ff881d000e 0x1ee038807b104a) (w 0x20ac7e7815f1d1d 0x206441181ff8ff2 0x208a10cc07b00e2 0x1ec10c87f9148a)) (q (w 0x14ec12f88388433 0x1fe4411881d104e 0x1ee10c807b104a 0x20aa066c0cd12e9) (w 0xb9403d4219884e 0x8fe241881080f7 0x20aa076c0ed10cd 0x1b1419f825f8b0e)))))) (q (q (q (q (q (w 0xd1407642bd9ed6 0x49422385c281db 0x19c4ba854902b6 0x218c3ff88650fc6) (w 0xaf42f880ed068a 0x2362076c6f90756 0xadc25a412583da 0xaf6048882a83db)) (q (w 0x1b7c08d85dd1e21 0x19fc342828f1736 0xb0e2bd82a90562 0xc6435888d31d91) (w 0x1ecc16182e785e2 0xaf454282b30a92 0x15ec37c83ab01da 0xb9440e807100f6))) (q (q (w 0x188c3734071903e 0x167438c8bda80f7 0x14fc35587e081db 0x1c426c42bd8a5e) (w 0x1b6c0074071903e 0x9fc7368bfa8587 0xf8663984268757 0x49a1fec16b0119)) (q (w 0x3dac40842298452 0x1c61d28070884f 0x111e8058a2120c9 0x402c14c878303d1) (w 0x2f5c0db89c8889f 0x28941a68af30592 0x39e208cc28b0232 0x25fc332437386e6)))) (q (q (q (w 0x3f7a229cfd31f32 0x32c46188b75143e 0x152425a866f0936 0x38fc28a447595b6) (w 0x120e5cc86ef1912 0x252c805830d1b69 0x57c59e44a591b2 0x1c622180708953)) (q (w 0x1d9a26dc6ed0bc5 0x11a47b442298452 0x15fc2ad450b81da 0x1ee4189915117c6) (w 0x7b445545158dde 0x252c44481250032 0xac40c41259022 0x1064214840683db))) (q (q (w 0x23c2214cc490dd6 0x3ac429e8d1b1cfe 0xd3c5678f6e8ab7 0x31416241eb83d6) (w 0x31616782cb0dce 0x449a162c5270cbd 0x7ac06242cf8356 0x7ae8288822818b)) (q (w 0x3dc1d88e950dc5 0x3e3c73987cb064e 0x149e1dd90fc869f 0x441c11b8fd503fd) (w 0x2064377833f1d7a 0x1a9c0f586c51036 0x16a60f5881a83ff 0x188c2eb867313d5))))) (q (q (q (q (w 0x6a47c783271a8e 0x20840ff85a9104a 0x20720ffc071092a 0x12562af882b1072) (w 0x20aa062c67f0189 0x135a0ffc1ff1ed6 0x1374270867d0762 0x7fe0ff88228b53)) (q (w 0x188c6958cb11841 0x13c42bd86ed1da6 0x71a2e1c1ff1056 0x13437382d1046e) (w 0x206c19387de809b 0x45433e8685009a 0x15ec40c8e7911ae 0x8de03885c303fe))) (q (q (w 0x8dc10786f90bdd 0x8e41b4420f83fe 0x9544158587064e 0x83c0ff881b00e2) (w 0x144c22787de846f 0x8dc40d86c50606 0x419c3ed423780e2 0xb464e081291006)) (q (w 0x113e0bb8be51a09 0x396c6588c210b61 0x39bc22782d109da 0x1b9407b8af30c46) (w 0x2bdc1a486a301f6 0x7fc37c8e3f0af6 0x2064038820f046e 0x20ac51a881a81f7)))) (q (q (q (w 0x3ec1a786ed0df2 0x3ee03881ff0af6 0x39cc0ffc0f70b51 0x209407d8826841f) (w 0x2ad43ae40fb89b2 0x3d1441142378dda 0x4034193837d0c46 0x3f3c07d830104aa)) (q (w 0x206c40e80711032 0x3ec5b088191f9e 0x2f8a168c819022a 0x7ac40d87b90dde) (w 0xb442c0857f080e 0xb467b5882b01f6 0x145440d444f9bc6 0x274a28ac0fb0a27))) (q (q (w 0x11a426390990ef2 0x113c28a45c385f2 0x17160518c2c8a2b 0x255a28ac5151055) (w 0xbee17d85cb8d26 0xcf44a3824517fd 0xbec26389d3140e 0x1454300853b122e)) (q (w 0x9fc09084c50d8a 0x1c416890c7089e 0x144c41542d19046 0x145611d8a0a889f) (w 0x113e07d9051089d 0x143c24a8a031039 0x1fe46d284970bd2 0x3ec22786a70d12)))))))) (q (q (q (q (q (q (q (w 0xb4641182d100e2 0x31f451e845d1ee5 0x3b6c07c84c6889f 0xb4441344959586) (w 0x5d416f809685a3 0x136c07d40978df2 0x20847b5882b05a2 0x25b416540fb802e)) (q (w 0xb46145807f022a 0x1c362818b1039 0x1c412a82d11032 0x1cba0c5c0fb1056) (w 0x3dc01b82bf050e 0xde0d485a909ae 0xdc287c55f1a35 0x209457d8f9d0026))) (q (q (w 0x13cc1ef82550d36 0xb4440c81210316 0x1a6c0388e8d04aa 0xde41180fb1056) (w 0x1c412a82d11031 0x1c0ee418b81f6 0x143c50641dd9056 0x2dc68484070106)) (q (w 0x77440e83cb09e6 0x20ac34d8e8d0fba 0xde07d80370316 0x245c33b83930a61) (w 0xc140aa84b1096a 0x208a041d00d05ea 0xc9c03d4037806e 0x1ee0d482c11e9e)))) (q (q (q (w 0x3ec00380371035 0x193c10b860c806f 0x197c30186c10faa 0xbd419386e70c46) (w 0x2fcc712836905e2 0x1c412a8165167a 0x365c5fb418b8d36 0x14ac48b84b1138a)) (q (w 0x188c32f86030d82 0xbd419380550dce 0x38941b4812d05e2 0x5746298c5f17e6) (w 0x13140c588a71012 0x1a6c0388255006e 0x165429582fe8317 0xbc41ab868903bb))) (q (q (w 0x20c411d882317e6 0x1c401b818b0abe 0x120c40d418b9056 0x62e415818b01f6) (w 0x165410bcd930ae5 0x197c30186c10a56 0x25341be845f0c46 0x3ac41b482f1064e)) (q (w 0x62c26286c517e6 0x1a6c038825506ae 0x62c28980370476 0x2fcc17881dc8317) (w 0x109440d86890476 0x1c40c5855f1062 0x20ac411803701f6 0x166c2188216806f))))) (q (q (q (q (w 0x13143628ba30b2a 0x62e01b81650a76 0x3ec0eec0071035 0x19843fc418b8316) (w 0x14ec2cd846708be 0xde01b818b2326 0x208a0c5c07f1031 0x1aac2244037806e)) (q (w 0xc1c17b8b7b08a6 0x95439b8bf306d2 0x8da10bcc5f190e 0x19f409e423789b6) (w 0x15ec46e807b0762 0x4f62bd85a901ee 0x20ac168c3791035 0xdc2788007046e))) (q (q (w 0xc9c2c3423781f6 0x40e440d8a711542 0x1c11b815902e6 0x8de038803701f6) (w 0x21ca17fc8d30911 0xde4065437d88ea 0x3ec028881b0ff2 0x7b440c8237006e)) (q (w 0x8dc3fc41ed81f6 0x22240358f9c884b 0xc9c247445f916a 0xde441586ed0b0e) (w 0x2672233c80b1002 0x123c44188730106 0x20e3768587064e 0x117e12a837908bd)))) (q (q (q (w 0x21e443980cd10d5 0x20e233808308be 0x3360d48d9715b5 0x24441588250af6) (w 0xdc0f682370106 0xde4439408380e2 0xd4437c813d116a 0x8dc04184ed05be)) (q (w 0x1c401b81ed0566 0xb4483588788107 0xdc04187f909b6 0x21aa168c071046e) (w 0x136c168888906f2 0x113a168c0370106 0x125c24d80f719c2 0x2b6c8238129122e))) (q (q (w 0x15ec035882b0a92 0xe342e0909c85bf 0x152451d84b50c06 0x1be417f82df1112) (w 0x8dc2bd87f905a2 0x20c26d807103da 0x35c20f6c0fb006e 0xfc007801d003e)) (q (w 0x101c2d9841f07ee 0x2dc27084ab1cb6 0x13b41e5869f1e42 0x15ec07d808303da) (w 0x320c40e401d806e 0x8dc00e87f902b2 0x19f4026401f80e2 0x3dc2bd8b7d16ae)))))) (q (q (q (q (q (w 0x161c433828b18a6 0x13612a8369064e 0x13443c820d10b1 0x7c21284ed02b2) (w 0x1c407d8037003a 0x1341bc837c809b 0xdc00f84ed0af6 0xf2c50e84e0809b)) (q (w 0x740ac857b009a 0xdc212801f09da 0x21cc10b88b4809b 0x740ac823706a2) (w 0x109400f84ed027a 0x1341598071006e 0x109200fc01f0bd2 0x56400f817704ae))) (q (q (w 0x209c0388037003a 0x7e0ff807a803b 0x7640f801d09b1 0x2fca01bc53f184d) (w 0xcf2026c30302ca 0x1ee16082bf050a 0x3e64359840d099d 0x181c33786910e96)) (q (w 0x20e12a83071c1a 0x15c205bc47f03ad 0x17c77340fba0b6 0xd6c0358bf0827b) (w 0x3b7c82d80fb0786 0x6a40d384c71f62 0x1ebc3ca832904aa 0x3ee080808316f6)))) (q (q (q (w 0x3bec0eb82c70e4d 0x4040418b7b01f6 0x4f46118255027a 0xda2041c1010106) (w 0x12ca07dc7df00fe 0x14e41cb41a7872e 0xc24e89170966 0x7fe5ea882a83db)) (q (w 0x246a106cc4f0039 0x8341b582f1159a 0x208c41581650dd6 0x862106c327003a) (w 0x208410bc6c518e6 0x86600e878d0ca6 0x208c0c7820d841a 0x4c1f38e76831f))) (q (q (w 0x74c0eb8c031fa6 0x7a4218821f0ae6 0x166c6c88ba30b2a 0x1b1462d881900fe) (w 0x14ec038801d0ca6 0x1364106818f098a 0x28541c3418f9046 0x1ffa11bcd39125a)) (q (w 0x2d6a12bc859000e 0x7437b8c551d4a 0xb4608a88ca858f 0x206a16fcf6b0419) (w 0xb7c17fc819058e 0x208c106853b031e 0x166421d8b08831f 0x12cc76683e707c6))))) (q (q (q (q (w 0x127448b835b03da 0x1db44a387c90f0e 0xcc0e981811b36 0xca47ce8e730352) (w 0x20aa0f6d0c7065a 0x7b4106c8251d12 0x63c193801d00e2 0x42ac11442df898a)) (q (w 0xca403882df02d6 0x302a114c18f065a 0x1bac6278c490832 0x8a41a8c82b05bf) (w 0x3c02114c327003a 0x1b24359437d9b36 0x166a1cbc53b1cae 0xd6c5d185951076))) (q (q (w 0x366c3b687bb072e 0xf0e29d832d0652 0x36421f1c5e51049 0xf0e29d83c302ca) (w 0x63c00e86530452 0x7b40c08e008453 0xcb4194827f1ce6 0x3e740d481d30026)) (q (w 0xdf40fd90f683db 0x6a40e9801303da 0x743c681ff1f3a 0x8a40c78071064e) (w 0x63c00e86530786 0xeaa0ffc21903db 0x431c019894700d6 0x131c50381d7122e)))) (q (q (q (w 0x9fc17d89170c02 0x24ba114c53b218e 0x39142a7437d8a76 0x6243aa87c30a76) (w 0xeae1be90af03a6 0xeaa1e1c7b70969 0x8a629d83c30452 0x1314114831106f9)) (q (w 0x1c400e86530d8a 0x13640ff81ed031e 0x1abc2a28a20831f 0x63c41141ed8d62) (w 0x2bcc64e8ac2831f 0x19fc2fa81991112 0x1a8446b84071022 0x1b8c43390750cfa))) (q (q (w 0x1c437a85870af6 0x63c193801d099a 0x1ac20ccc0171042 0x74a0ffc36b1566) (w 0xbdc0f4821f19ca 0x1b140ff82f10606 0x1a3433f819900e2 0x1b8c3508407090a)) (q (w 0xc9c26686f50af6 0x66626c801d031e 0x21e477783df05b1 0x8a600e865310ce) (w 0x182c3dd877b0675 0xb6620486530d5e 0x2ee4013c0270415 0x82e30b88590bea))))))) (q (q (q (q (q (q (w 0x7440085a305dd 0xbbc0358eee85df 0x75c0bf820b11ae 0xb5419c821f03a6) (w 0x19f436282d905e2 0x1b8c35084070d1a 0x1b9431d8229099a 0x161c37a857b1766)) (q (w 0x743298821064e 0x1c40c78199002e 0x82e0cb82a88333 0x12140ff82f10606) (w 0x1a3435084071056 0x15ec5d986e30cfe 0x7426686f50b0e 0x82a0ffc3271042))) (q (q (w 0x9a105c873069e 0x17d430b86d9032e 0x82c1388382804f 0x19fc0388b1305e2) (w 0x1b8c372863b0d1a 0x5c410857b1766 0x20ac105c01d0dea 0x6640ff88210b0e)) (q (w 0x666193818f002e 0x7fe37a857b1765 0x5c0cc81f31042 0x63e00e8327031e) (w 0x208c0ccc16506d1 0x62e181818a85b3 0x206c16cc18f05b1 0x3dac163881885df)))) (q (q (q (w 0x86417788230a76 0x3e3c41242c785b2 0x744158e8905be 0xd8c1848071031e) (w 0x3a5a16fc2c7031e 0xb0431183b101ee 0xbbe0d485ab18ae 0x740388f8f0419)) (q (w 0x131a106c01d06a2 0x14ec4e982fb122e 0x1a84013840685f7 0x1b94371863f0cf6) (w 0x21cc37b8cbf05ce 0xf0c17d85e5003a 0x194c177859f0a76 0xb7c1068071003a))) (q (q (w 0xa22013c18f058e 0x315c21985cf07ca 0x5c7ce81a90b56 0x206c37b82368513) (w 0x164c0ac8289104a 0x1b1429d83c30b2a 0x1c40c7801d0ca6 0x160420384090abe)) (q (w 0x83401388230afe 0x9e0c782c705be 0x72106c34d1031 0x63c1b182f1120e) (w 0xd2443c42379056 0x1b141f0428990ce 0x8dc00e82890ca6 0x62c1b14237804e))))) (q (q (q (q (w 0xcfc40d418b86d2 0x63c11b818b0d8a 0x194c10b418b804e 0x3341f14217803a) (w 0x3360388217003a 0x234c5c884590b6d 0x1b7440d8593080e 0x157c36b85810afe)) (q (w 0x7410b853b019a 0x208c16c818b004e 0x1802013c0171042 0x80435640cd84fe) (w 0xf8c00e418b8d62 0x62c33882bb0352 0x9c0c782190a76 0x208c163807105b2))) (q (q (w 0x740f88362804f 0xd8c1848027031e 0x8a20f8c4d9031e 0x1bd462786e50c76) (w 0x1434144857b003a 0x85e7b58201803a 0x8a6090837304ad 0xf0c48b867320fd)) (q (w 0x21cc2a48adb1862 0x188c0ff81f30402 0x15ec37a86e50c76 0x1c400e80171042) (w 0x17ea0f9c02703e2 0xc641c2838702b2 0x8a40f98c5504e2 0x1bd40ff8071042e)))) (q (q (q (w 0x5c0f888210af6 0x206a0f9c01d004e 0x7cc362833f03e2 0x1c424783e283e3) (w 0x5c410818f03e2 0x9e00e80270dea 0x63e8678efd1441 0x7c66278cad1c51)) (q (w 0x7ce00e81eb06a1 0x219c48382f11c2d 0xd34655882a83ff 0x208c0f9832703fe) (w 0x35120f5c1eb003a 0x2e8c2cd847308b6 0x1ea43dd839706be 0x316c3b587250eda))) (q (q (w 0x92c41181f38a76 0x94c00e86530486 0x7ae0f5802700e2 0x86429d8f6b05fd) (w 0x5c410882303d6 0xd740f8882a83d7 0x9c00e8f8f064e 0x27220f8c82500e2)) (q (w 0x7fe48384290c82 0x136400e81f11056 0x7c610c81eb1046 0x3164129824303e5) (w 0x7432980270a76 0xa140c741f380e2 0x172a0c7c6710cee 0x63c15d833d185a)))))) (q (q (q (q (q (w 0x14ec62c81a91dc6 0x194c36281f3104a 0x208c0388027003a 0x72013c1eb03e2) (w 0x9e013818f8bca 0x720f5d0610ecd 0x208441580270a1a 0x7ce1bc81f1802e)) (q (w 0x15ec40c8c551035 0x7cc00b8821042e 0x82a100c01d004e 0x7c437a848f064e) (w 0x5c00e81f31042 0x8044128071004e 0x282013c81f031e 0x13ac4b2863d0d6e))) (q (q (w 0x37546cc898680e3 0x166c2af852b09ba 0x216c0b284691416 0x128c432886110b2) (w 0x375402040a189d6 0x10627584a31602 0x108446c82f10bbd 0x2d520c7c5590976)) (q (w 0x137402081f181ee 0x13ac251818f1062 0x1c40c7c69b004e 0x9c34487170142) (w 0x9640f884dc80e3 0x282a050c0270946 0x157c41381f182ca 0x208c01384eb0142)))) (q (q (q (w 0x2064038881b103a 0x113453e81ee83e7 0x20c42038b011baa 0x259431e841f18da) (w 0x35c03881f311fa 0x9401384eb0946 0xff43ff4071804e 0x2fa0f7c86110b2)) (q (w 0x282c5e98a63042a 0x209c3fc80ed08d2 0x7ce34d86a71caa 0x9fc67d82651b41) (w 0x7cc411420182d6 0xbcc455820083e7 0x200c100c8d902d6 0x206c0f988811106))) (q (q (w 0x4e20f9c07103de 0x90430185af18a2 0x1a243118f450cba 0x2952105c52b08d2) (w 0x82c373820d063e 0x14ac2af87ab00a6 0x11a41368bd31416 0x218442c885b0ffe)) (q (w 0x1a6c03884a310ca 0xd820f9c1f3004e 0xbc42d7860308fa 0x14ac288821506ca) (w 0x1a9c3448a0b0b36 0x8ec105c4690d36 0x374a106c80d1016 0x1d9c393875b17ce))))) (q (q (q (q (w 0x1b9c311901f16f6 0x8561938329065a 0x1c9c12487730ed5 0x30048518fc9137e) (w 0x1eac02b8061042a 0x9c25184690416 0x32ea105c16b0d36 0x8561d883e5141e)) (q (w 0x7cc106820b104d 0x207403886890e2e 0x8ec544859883e7 0x208c03881f30abe) (w 0x1c43fc41f39036 0x2dec002872680e3 0x188c7a2829706b2 0x2fc39b83270dca))) (q (q (w 0x5ac505855f04fe 0x1e2c1da8760800b 0x407c20a8b7b0ae6 0xc9c37286230cba) (w 0x8362af85110d8a 0x3f2439382490b7d 0x18402b816b1802 0x10d43c58760842f)) (q (w 0x2b94706857316f6 0x83437188b50d1a 0x20641058217064e 0x282c288855f0f56) (w 0x12b43628bd308d2 0x7cc01384a3098a 0x39f2038c07102d6 0x1c441341f39dc6)))) (q (q (q (w 0x1c640d8823103a 0x20aa105c4e7195d 0x1f41fb420d946a 0x2dbc1048939001e) (w 0x139c25188ff0976 0x206203ec4070736 0x9c1058209841a 0x1c5c71f807d1036)) (q (w 0x1a240388c190416 0x3d7c3fc4071804e 0x55a10bc027041b 0x1454401415789d6) (w 0x85c0384219901a 0x16141d381428453 0x13ac08a815701ca 0x864072c02711c2))) (q (q (w 0x202403882290abe 0x462072c07101ca 0x466072807107fa 0x13144158303107d) (w 0x293210cc81d02d6 0xa2c0888d8312be 0x46438b80270432 0x46607280710d12)) (q (w 0x209c0b5855f1079 0x206c41180e50232 0x137c7d9893881cb 0x128c08a808f033a) (w 0x29fc21e411989ce 0x38fc03e881b0232 0x82c60c86890e2e 0x208c013807101ca))))))))) (q (q (q (q (q (q (q (q (w 0x3d2c2a1843880e3 0xeb47f4407d8612 0x3f7402584e281cb 0x266c37f800e8433) (w 0x128c53687ff17a2 0xc0c46c822989ca 0x1134769882b004e 0x9c106802704ba)) (q (w 0xc9c07286e6846f 0x266c007885911ea 0x8dc40088e117a2 0x11344aa80f714da) (w 0x97427284a30bd6 0xbc423c40e5804e 0x3c5e88c17101a 0x14ac55d87b3075a))) (q (q (w 0x1394536895f097a 0x2f4440142378946 0xeb411b800f07d2 0x29b44af8abb071a) (w 0x209401384a309ca 0x13fc00742379056 0x3b4c072823684a7 0x17ac12e844d0762)) (q (w 0x9c251807109ca 0x8de3778cf081cb 0x13ac580800907b1 0x99611b881104af) (w 0x219c27586ef11b5 0x2ada138c4a30ffe 0xec44cd8a371776 0x20442758b010012)))) (q (q (q (w 0x322445688bb1112 0x996072802704ca 0xa2646c900b0579 0x39401382570ff1) (w 0x244cd8c9884af 0x101401384a309d6 0x99435382570ff2 0x2843ff425781ca)) (q (w 0x95c27286f905c2 0x9c10680e5004e 0x9844698d42841b 0x10c09c425784d6) (w 0x4e2021c3d91fba 0x10c2718219007e 0x3d1424981c48433 0xfc09c824104e6))) (q (q (w 0xf44271804b008a 0xa9201fc0270946 0xb2022c0e5041a 0x314c40d402d8df2) (w 0x9c4aa804501ee 0x8dc415407180e2 0x2a1440c40e580e2 0x71653f88608273)) (q (w 0x9fc23485c50531 0x392106ca07043e 0x322441540e58272 0x27d2072c07101ca) (w 0x19940918b890512 0x1e1c1d88fbf07de 0x12b407b855709c6 0x3b423480270946))))) (q (q (q (q (w 0x48c10688f48247 0x1141ab86c5104a 0x39440c882300e2 0xcfa072c81d104e) (w 0x139437c82590142 0x1c401386c501ca 0x3967e7882a8143 0x39409cca7f1045)) (q (w 0xb2a106c0710142 0xf6c10640c5818a 0xd241f880c5022e 0x11409080270142) (w 0x38c63640a180e2 0x10c10c8940818b 0x10e01384a304ae 0x113418c88d30dcd))) (q (q (w 0x64427182b119be 0xfc007811b01d6 0x48425180c50086 0x1c4050802d008a) (w 0x2840168823004e 0xd14413802700e2 0xb640e80710142 0xb201fcd9f1021)) (q (w 0x29cc6cc402d874a 0x128c2758a0d1b92 0xb6221802c8087 0x12022c16500f9) (w 0x16076816b14c6 0x30044e98bc50a15 0x1f642383ec80e3 0x286120805303c1)))) (q (q (q (w 0x206a021c0430ff1 0x3fc408340c5808a 0x64669a882a820f 0x8360f28a232029) (w 0xb201fc03f1159 0x403c42c402d85ca 0x63c020916b10ca 0xb4013882b0d36)) (q (w 0x9c473988b48083 0x3dc09080411912 0x2c041ec802d09ba 0x9c25184eb1baa) (w 0x3c0738c988083 0x375406b84dd021e 0x1a9c01384a309d6 0x10601380250082))) (q (q (w 0x63e7398ce309ad 0x22c4441911b10e5 0x7bc3738623031e 0xb401384a30d36) (w 0x1c5c00242198082 0x219c45d888910f2 0x202a12bc6891022 0xc9c45888731d36)) (q (w 0x1a6c0f78219031e 0x10401384a304ae 0x1a6c0c741ef805a 0x63e4568861114e) (w 0x27fa10ccc89046d 0x22ec4448e7319c6 0x8644088867116a 0x9c251818f03de)))))) (q (q (q (q (q (w 0x20020c7c02d0082 0x2162026c80d009a 0x21ca0f7c86513f2 0xd3c4588883000a) (w 0x16016804d03de 0x14430834f114d 0xb402086890e2e 0xefa002c18f0d4e)) (q (w 0x1364ff806b0762 0x128c432885b0ffe 0x42642e287ce83df 0x200c7c7852708d2) (w 0x866066880d1016 0xb473981231039 0x48c02688828247 0x48e01680270946))) (q (q (w 0x33fc3df9083185d 0x75c07c8be71dc6 0x22140d48e7300d6 0x86489481231162) (w 0x1b140f7827f019a 0x208c1ab802d004e 0x16020818f000a 0xfc0e2820f0751)) (q (w 0x139c1058c4701ee 0xb40138041000a 0x1060738fc4800b 0x1401384eb141a) (w 0x9c251804d0ff2 0x9c621881d005a 0x164118827000a 0x1b9c193823b06d1)))) (q (q (q (w 0x11a412a8e150c46 0x204440188010d36 0x33601680271ebe 0x39e2348a51165d) (w 0x1425180cd103a 0x14072802d004e 0x3f3c88c8874819b 0x3d7c45d8885101a)) (q (w 0x14066802d004e 0x311c07b803e819b 0x9c0028f5f0416 0x21c411d8c82807f) (w 0x220445688091f9e 0x3d7c016803f019a 0x208c53f8027000a 0x3a002c0270322))) (q (q (w 0x268a01fc10f0082 0x12020c0270946 0x22c2002c82314fe 0xe3451b8865003e) (w 0x13ac58088fd0762 0x1a6c3fc802d004e 0xb200fc0051056 0x7e00f815f1906)) (q (w 0x10e01380431055 0x21d2066d1190059 0x7c02180cd009a 0x64401680270946) (w 0x320a00fc81d004e 0x39c43a804380fe 0x9c7af84a30ff2 0x1360138191005a))))) (q (q (q (q (w 0x2fb416a8e2503d1 0x220c5f982551f92 0xac03f88850b7a 0x21ac4018cb9133e) (w 0xacc7af804d1112 0x9c25186c5003e 0x20aa00fc005005a 0x11ba00fc01f0626)) (q (w 0x7c026c4e71baa 0x7e00280270946 0x3e451e8c5f1fed 0x30a47fe8c87042a) (w 0x9c25184ad165e 0x7a066c02d00d6 0x39600282a5018a 0x39440c815f0199))) (q (q (w 0x37540878252819b 0x9c25184eb09ba 0x336066881c81cb 0xd0a026c4a30099) (w 0x33414580c51796 0x14013801f009a 0x298c08340059046 0x1362738582803f)) (q (w 0x29b443383470ffd 0x97a066c4e50946 0x3dc06688f5064e 0x336013800512aa) (w 0x25c6e380d30235 0x8a40024097880e 0x28d440040d3804e 0xe2404b40418082)))) (q (q (q (w 0x1be40248f671b5e 0x34c47a83270082 0x128c5368997019a 0x144aa80f709ca) (w 0x3dc0168edb004e 0x106013800512aa 0x39440587d709ad 0xe3451e8aed0452)) (q (w 0x371c20383b11576 0x29b44af84bd0a9a 0x10425184e504ba 0x25e013802d000a) (w 0x1be400387cb1015 0x2bb451e8229012e 0x2aec2a68407071a 0x1044af84bd1b8e))) (q (q (w 0x13942518a6d005a 0x9c002825d0762 0x2bb446e88828083 0x2a144af84bd1a22) (w 0xb4020885b1112 0x13942518a6d132e 0x9741d8895501ee 0x85c0138005152a)) (q (w 0x255407b802d1db6 0x265c40e8005004e 0x1fe2002c027000a 0x9a016c02709d6) (w 0x9c251882b1352 0x142c0857f080e 0x25e37785508083 0x3367d98ad10289))))))) (q (q (q (q (q (q (w 0x10204bc0971055 0x8ec19b402d805a 0x157c40d81211046 0x20aa020c0050af6) (w 0x101c02080d399e6 0x1401685810afe 0xb60138097004e 0x142bd80451045)) (q (w 0x332016c02d1036 0x13ac0ac8e8b0116 0x244cd8dc68083 0x101c01384a309d6) (w 0x1fe400285810afe 0x18f46e3402d805a 0x1fe4066c4a309d6 0x209c0af8a0a81cb))) (q (q (w 0xb94002855f005a 0xb6002857b1046 0x142af890d066d 0x39c04b802681cf) (w 0x150c5538826812f 0x34c002855f012e 0x142c0857f080e 0x9c0728a7f004e)) (q (w 0x142c0857f080e 0x15ec411802d1c46 0xf7440e402d800a 0x207204bc02d004e) (w 0x157c4a7402d805a 0x57c0138005005a 0x142bd8823012e 0xb66678a0a800b)))) (q (q (q (w 0x226204bc0051059 0x2262069c87b20a2 0x45409d40e58a7a 0x1c8c2d683d281cf) (w 0x46e4c8882a821f 0x158c2b4868f1cc5 0x2e9c000810e8247 0x1e643a98f910b16)) (q (w 0x25c2b18569136e 0x43e40e881f13b2 0x20484a81b311b1 0x279419780390da6) (w 0x31c413f8e0f1296 0x4ee5b986628103 0x393c056838f17b5 0xcd480f86631276))) (q (q (w 0x1e5466540ad8666 0x48c22a8a57071e 0x1b2c09d412399aa 0x167438e413b864e) (w 0x2f1478d873d096a 0x3caa0a2c91704fe 0x1894038418f9ada 0x2e920c8c93d0666)) (q (w 0x9cc7ea8381036e 0x204c43d87f7067e 0x57c0b281631186 0x56400288691ed6) (w 0x1b3489b86d28367 0x3c64221839e836f 0x2cb425a8827071e 0x56408d881b1ed6))))) (q (q (q (q (w 0x163c40c85630ad2 0x43c0d981650b1a 0xa4c4b0411b903a 0x8c25880f311aa) (w 0x45404580e70182 0x109c596880c8047 0x3a2c48682730046 0x11a42c9845902b2)) (q (w 0x46c40c853d0b26 0x8a060c10f0366 0x21ac0b187e704e6 0x164c22c80c11006) (w 0x56408d88190a7a 0x57c08781650366 0x16340a24023821e 0x5ac069832f0102))) (q (q (w 0x43c00284c506ae 0x9cc1c040818046 0x5143fb82f1064e 0x394069816311b2) (w 0x3060ac8005098a 0x39e08782b70045 0x12d424d830b1f51 0x33544f588d904d2)) (q (w 0x2c1441340f390d6 0xe3c60a411b9056 0x2b4091811a8367 0x15a42c78159098a) (w 0x207436583270ac6 0x30407380f3028a 0x131408780230102 0x43c01180c11bce)))) (q (q (q (w 0x8e40f810f02be 0x20670a8c0f0fbd 0x126c5fa82f908ad 0x27ac66a83d30cde) (w 0x20b4234853d21be 0x207441380050046 0x18c41da8b10815b 0x31cc0ed40c19fea)) (q (w 0x34c7b590511186 0x2562069c6530b12 0xe3c17c8059053a 0x12d41e98ba70cde) (w 0x1662b190df13d6 0xbe4366822714cd 0x27ac1e9866f11aa 0x414466a805921be))) (q (q (w 0x8c05680d30a7a 0x3fac4354059800a 0x12d439183d31112 0x1640a78f6b20a2) (w 0x170c45e4059815a 0x431c06990df11b2 0x27ac0d984b4815b 0x245c0568cd521be)) (q (w 0x16400284c50a7a 0x197444240ad8046 0xe34626840b149e 0x15a43658ccf02fe) (w 0x12d4435814505e2 0x23646f38fd11296 0x451c86f8de3148a 0x2b4445814f01de)))))) (q (q (q (q (q (w 0x14262805904fe 0xe6421b40598046 0x1f040c28a230f16 0x79480a90831fe6) (w 0x2b6297853f0d1e 0x286a069c1150ff1 0x1ae472440e7843a 0x360428240ef920a)) (q (w 0x20a2079d043052a 0x1724413410f81aa 0x1a1424c411b821e 0x13d42fc8115097e) (w 0x20a42f9811a8247 0x334c6cc80f28237 0x5162f384a309d2 0x34c441185791f05))) (q (q (w 0x1204174414f9f0a 0xa9c2bd85b10e2a 0x53c40f41b38de2 0x208a0a7c11b0a56) (w 0x76e7a181c58236 0x362f3800d0465 0x2d240f2d05b10ad 0x1314412882704aa)) (q (w 0x179c0d941ef8bce 0x17cc0f7882d09de 0x20ac2a285330a56 0x7140a7811b03b6) (w 0x45415a411b81aa 0x20a20a7d10b10c2 0x16ec203411b8236 0x6ce380898304f6)))) (q (q (q (w 0x5120e2c1730881 0x4d641181350a56 0x41b20edcd591049 0x4d441441ef861a) (w 0x82e00c8398826b 0x83e2ba85790a41 0x85667681bd1a75 0x15ba10bc3931b59)) (q (w 0x152440f4219876a 0x6c0488818843b 0x8a62a48804844f 0x89c41581450439) (w 0x206c09a88290a56 0x1c344b541358236 0x89e07a881a828b 0x46e09a88290236))) (q (q (w 0xcbc70880fd017d 0xb8c08b8214817f 0x3b8209ac4e50946 0x6ca10ac4ed046a) (w 0x6ce2728555041e 0xe7471d844506a9 0x13cc08a81c316c2 0x37da11bc9350796)) (q (w 0x3e7c3fc425389e2 0xdec0eb4257903a 0x95c413425d834a 0x95e414811b1eb6) (w 0x132212fd047174d 0x1fe206bc0d70dd2 0x99640e810f1c46 0x3dc42aa820f1369))))) (q (q (q (q (w 0x15e468e820e84d3 0x994693882284e3 0x206a13dc82904ae 0x9ec4158b9313e6) (w 0x99412b811b1046 0x44c6dd42579052 0x442c4164265801e 0x89a13dc2272242)) (q (w 0x22ba144c46902de 0xa244538871029e 0x53e2f380f509ea 0x20a412b827b021d) (w 0xa266998fac84f7 0x2fca14ac2711ebd 0xa76181829782b2 0xa5414e8ef3014d))) (q (q (w 0x21a408a8d331056 0x3a427a827b0512 0x43c0a782270d6a 0x209c08d882904ae) (w 0x89c63d8822814f 0x53c3788d12829f 0x95c08d80a7104e 0x20a42fc881d1052)) (q (w 0x46e07e83c0814f 0x29a0a7c9971045 0x3942053c8290be6 0x65449542578ca6) (w 0x1f20cac3b70c4a 0x2a0c5ae82830416 0x1f62a5879d0f12 0x3b6c6bd818516b9)))) (q (q (q (w 0x14dc2a583ff04f7 0x23342d38a668513 0x390467f429d8ad6 0xaf62658b2a856f) (w 0x212081c1031845 0x1f4c762410d821a 0x5cc37a84fb166e 0x448408f8826858f)) (q (w 0x29c4108823105a 0x1e94435411f9052 0x209a16ac87510e6 0x392216cd1210f4a) (w 0x11a467e846905ba 0x464c413811f1052 0x89c41442df903a 0xba471787d4844f))) (q (q (w 0xb8634d86e91c92 0x89c170855f03e1 0x209c41482df023e 0x20820f8c823103a) (w 0x39ac4054227814e 0x2a9c30282bc85bf 0x3548978ac10d66 0x238c408830f0a86)) (q (w 0x179c16f846904fe 0x3d474f8878857b 0x33ac41542df88d2 0x20a415e882905be) (w 0x1fe407a890c857b 0x7c411382bd02be 0x2a1445d42bd9052 0x216215ec1f1057a)))))))) (q (q (q (q (q (q (w 0x35743ff80f502de 0x219443384690a86 0xaf60f88829057a 0x204216fcc8301a9) (w 0xb8623482df1d3e 0xd24553855f0149 0x59440888010a86 0x296170815902be)) (q (w 0x47c0528a7f1175 0x2960f882bd1052 0x11a474f81f11055 0x20a405280f5121a) (w 0x296411881d104e 0x29208fc1930ffd 0x91449140a582f2 0x3d43fc41f197f2))) (q (q (w 0xaf656f85e081eb 0x20aa170c09110e9 0x357a15ec78d057a 0x89c40d82bd1efe) (w 0x206a113c0a51052 0x2fcc06a40f581ea 0xaf6414815d0602 0x57415e82df1109)) (q (w 0x240a15ec2271052 0x2084414882b0f1a 0x34a441642df814e 0xba63d0881e85cf) (w 0x3cb42a987d121f5 0x1bc427c817302a6 0x54c0f187e282a7 0x378c3ff8869054e)))) (q (q (q (w 0x35417491211f6e 0x89c052882905be 0x54e05382bd1042 0x1c7c70382971d6d) (w 0x207c06a84f90aaa 0xc04415878d0dfa 0xa5e41480a71042 0x7bc2a58f291691)) (q (w 0x37c419583311502 0x8e45f941ef8602 0x1cc4cd42a78602 0x5cc29288c900e7) (w 0xa9c69481e30fee 0x207c27c912103de 0x20a405388210f42 0x2940a98297021e))) (q (q (w 0x2960bc8827044e 0x1de5938077080d 0x29e234816b14e9 0x28140c18e371de9) (w 0x159c3de827f0202 0x20a412b80a482a7 0x5ce7288828814b 0x382a0bcc3410f9d)) (q (w 0xcd46da41e38602 0x209c03880ed0322 0x7be0af875680e3 0x9fc14d81fb00e1) (w 0xb2038c823105a 0x1c43fc402da31e 0x41bc49d407191b2 0x88423481910c4a))))) (q (q (q (q (w 0x3d120c8c82704fe 0x20b2113d0951dc6 0xb120c8c2010322 0x1dbc837893b04b6) (w 0x24f413f82210e4a 0x4452100ca850c4a 0x378c10041f783ee 0x22bc31288d903ee)) (q (w 0x64603881911152 0x1d9c3a880ed20a5 0x89c49e8469203e 0x203440488130c4a) (w 0x42a038c0710322 0x159c09483ef0076 0xa641418a59108e 0x1d9c533873f08d2))) (q (q (w 0x219c0e888b481db 0x41605281050ace 0x1b32076cf2b01d9 0x40120c8c62b0ad2) (w 0x74623480ed1466 0x11a40e88a87053d 0x1dac0af802c83a3 0x18400c8bda805b)) (q (w 0x15c01d83ee844f 0x28c17c802c84af 0xa5e316846903a2 0x104c3a6878f1995) (w 0xa6c1138bf9030e 0x40142b185690ce2 0x28c082802d186a 0x4160e0884108d2)))) (q (q (q (w 0x1a3c5d7900514cd 0x28c14b81c1020a 0x1c4413846903a2 0x1e542088cca8147) (w 0x282c5148f750ad2 0x5ac2348bd3014e 0x345c2af87aa814f 0x28c0538826820b)) (q (w 0x26c407640a3905a 0x29e2348625203e 0x407c05381c10059 0x209c23486251362) (w 0x210420a8f74805b 0x5ac3128bd31416 0x28c416802d104e 0xb63fc882300e2))) (q (q (w 0x1c62348b331415 0xb202cc059103d 0x44a4103402d9c46 0x23644a580f901fa) (w 0x2fda051d0df04fe 0x30d410b87cf087e 0x4a405190df04ae 0x23e45ef40a780d6)) (q (w 0xb6016882281db 0x38d453382452011 0x3ab4805817b0a6e 0xbb41878a851426) (w 0x3e6035868f205a 0x3f6122900921e1 0x10aa016c02d0ff1 0x20ac052801d000a)))))) (q (q (q (q (w 0x14410402d805a 0x208c53f802c82f7 0xecc22e8c7c805b 0x81e1448a1283a3) (w 0x1f6509853700f9 0x271a10bc52f1481 0x89e1f78015802a 0x2e272800b1055)) (q (w 0x95e2728a1d1ae5 0x33b40e18af903c1 0x1fd457681bd04e6 0xe3478b88b510ce) (w 0x2b641f783e900a6 0x139400582570762 0xdd43f142898946 0xa5e27287050036))) (q (q (w 0x2e467680990385 0xf540de8177026a 0xa5c45a88670fea 0x3dc5c28dbb080e) (w 0x11b40058257024e 0x13941ef828908b2 0x2fc41640998946 0x30a05cc81b1156)) (q (w 0x1844128bf707aa 0x3dc4096812700ae 0x26405c82571056 0x2e005881a80c3) (w 0x3c5c14b838d1649 0x2e622188b48133 0x8e440d800b0132 0x2e0168061005a)))) (q (q (q (w 0xb2030c8ab0069 0x18440d80b91e4a 0x16740764061811a 0x225a01ac5e1006a) (w 0xb41ef8035024a 0x6c2218862806b 0xb401a881b0172 0x2084005806102ba)) (q (w 0x244051887a8017 0xd60168d2d1db6 0x2a030c91d10dd 0xec46b94035806a) (w 0xe340948a3d01ee 0x28e03584e51e2e 0x180c178838d04cd 0x127432f900d0966))) (q (q (w 0x1d945fb8223043e 0x3d6401c84950d2e 0x5fc561881f1db6 0x9547ed81850302) (w 0xe405188208073 0x2e016800b006a 0x31f405384351521 0xd664180ed071e)) (w 0x2ff201cc1f112b1 0x2a440c780390a6a 0x3b41c7803508ba 0x1acc8321be)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114521721),(3,12953264180),(4,65289927318514504312086568),(5,345768926495194852972482673028476176867353),(6,1121514516997365801),(8,139102516093015),(10,3320792278522472734729),(11,8120885333),(13,139103321989303),(14,140203840405625),(15,1823997984950714393),(16,65289927318514506325500039),(17,64987585124560023427915816),(18,14295834777),(19,17114497145),(20,9187446939737511731252),(21,15503646772),(22,1080987066072375349),(23,8338811121961370976389),(26,21104009731679858560870026550605848601),(27,563012082338471968),(29,4764934151),(31,7969961830870668206214),(32,64987621806386135186079777),(33,6751837129488111837209),(34,8389402689),(35,13825794191),(36,633902377621630835392587038910),(38,968391031363395636),(39,1144050653250379861),(40,77077507516122547593936948),(44,7933054824775393484853),(45,544757998046270071655186948169),(48,1139534415144861760),(54,255041945181172799619350069264),(55,571992890830880815),(56,532377689667644336195435233305),(57,959350843269849225),(58,6752301054681798467624),(59,626462949731893429312716677255),(60,84121834545192),(61,38083524748825525051768854),(62,37782031267282452721606681),(63,100609676443681),(64,20937876514611511250264157367522656297),(65,2555893129225628389310410262913049),(66,84122438541352),(68,1139534415212847257),(69,84122371432488),(70,35737684934681),(71,110511187370024),(72,139103321989175),(73,7379346223155702169641),(74,1144014920733589556),(75,14429438073),(76,5132006767729173024900932979572761),(78,6752071343057886674985),(79,968374536943902772),(80,747687701385641993),(81,76472860093849487370690585),(82,983093),(84,1148524020133732499),(85,84121833865256),(86,21104030011613884623674507038061666345),(87,15033565217),(88,633902377325933420680554405929),(90,2662693),(91,26391030841349),(93,34155475169369098644045873),(96,572013784035090505),(98,12885925985),(101,824226905892225049),(102,968391031631585332),(103,626464763231352861888351043656),(104,8523382169133892935827),(105,118209782145048),(106,2039848),(107,631425893781149060877191389384),(108,1080917243057479712),(109,348491185451037919156878895672425727262760),(110,4132561602807366795308),(111,864791744037937204),(112,8301994206005082398760),(113,117107988783156),(114,1144030862041161821),(115,33854018585804027250221100),(116,1121514518138265747),(117,117107988668468),(118,46733808017441),(119,1148557009912299735),(120,572024226576769071),(121,4665498967747097083320787465699381),(122,16710631448),(124,38388006967729797309210649),(125,55312968442330208312623145),(126,4686022496002326732808),(127,7379269653164534194229),(129,119989097609474187471429636),(130,4361238028921011934351034335502344),(131,14942191492716252307462),(134,824242854582886440),(135,983080),(136,968374534258720808),(140,7933059328928937877544),(141,807162900397206027469699883031),(143,959366781020323864),(145,1148554808607039641),(151,6752310054179102490656),(152,90170222338100),(153,14295441480),(155,569507428882049346893318266934),(156,15033409589),(157,477901680581208796550788677695),(158,391843406902665221),(159,7969952794534355320872),(162,8892344071655957995680),(163,16643711061),(164,4381532852988701921359624315895862),(165,16979533911),(166,136903493427296),(167,118211795820640),(168,69827377766487),(169,314467903397401871777993760793),(171,69521167687169557197676697),(179,14228070487),(182,8485894127209840713753),(183,53332488618049),(185,983152),(188,314474551308696521685982322694),(189,17113751638),(193,238718269719232517),(197,68727664771117),(198,572019281995743270),(200,572024230469443663),(201,959366786456289334),(202,55313042283376089710125129),(203,11611185204),(204,53330676531248),(205,11074052148),(206,959377231817392261),(209,105785695184723516353790014),(211,11953873010817193541636),(216,4685936913317500477465),(217,1139543211977138389),(219,4685968442362645880865),(220,68726725287989),(221,100616522227752),(223,69521204589664903871520921),(224,69826370838587),(226,8302007694811517296680),(227,1035923583015108649),(228,16911884341),(229,1116954834894135313),(231,1148557009911996468),(232,4169356017261548478489),(236,106115154231348),(237,1035897740867649598),(238,10268180532),(239,572025879065534511),(240,792724804889280552),(241,38386973832963681216176153),(242,34155696606866874814791728),(244,4648863265240792809516),(245,17531453733450004876558340),(246,309521886191296826383117172780),(247,572010483889397785),(249,14905433118057158860849),(251,62129789444141),(252,4686035998006323879961),(254,1157557610485874752),(255,1148557009375387700),(256,21103786600408465471533115287343005721),(257,648580475258576928),(259,37782141947746893837967385),(260,138550679445557),(261,1459212463857246245),(262,37783064338996525166714933),(263,1013432526470570197),(264,33854018585813373099032620),(265,62128917282833),(266,1013428127350202518),(267,4612194978517702336585),(268,866589160881824022731264958535),(269,4362510361),(270,14228103261),(272,572013781216280623),(274,77380144799410671112683673),(275,222854597465410731045315723333),(276,954846692275626008),(277,4686031508153813434415),(278,4575283467173465800748),(279,9371846778641910595609),(280,5192853998652575074272923622055969),(281,8486470648441458442281),(282,1013428127551529110),(283,76775312950215533928046745),(284,10201079841),(285,123155503390753),(286,12913153249393488076878),(287,8301904111468586385432),(291,10773137257317372592132),(294,64986515060298955814387752),(295,8486403041664314974233),(296,508967235394977837),(297,1013428127551135879),(300,633902377621617325143594959038),(302,572013780679335944),(303,27808430148949908442652697),(304,106114751782952),(305,97318524297256),(306,65289927305011402011459716),(308,9335174021313736646805),(309,106114751766568),(310,5608247083309310836769),(312,1013432526336352469),(313,106114751537192),(314,132504104607784),(315,563003285842657312),(316,309514329667076999896604573728),(317,123617277133467563814363161),(325,12282388532),(326,12550823988),(327,12013690932),(330,8302016736099860668569),(334,314474552268048816757071593516),(336,16174882856),(337,1148557009912258713),(338,12952436760),(340,103366039732276),(341,1139537163924963430),(342,97867541938228),(343,846774597487591476),(344,103365100077108),(346,65289927183382874245963879),(347,1360485669730347099899032106072221965416079364),(353,7969961822624330858628),(355,9408924968811421180049),(358,139654150996040),(359,463910897015136263),(360,968378385771470900),(361,3800421132488084480022),(362,594280739471172763566899650624),(363,33539064520726),(364,9187559482443424260169),(366,121502545084448),(368,9335133488910176878647),(369,80274080735272),(370,1974312),(371,136904298406014),(373,4685968447310448222249),(374,563017031214342189),(394,567522276753776686),(395,139100906020916),(397,869298644212678696),(398,77380624540842532445487277),(400,68726724984883),(402,2089320948200522316165638569402393),(416,572025876515356719),(418,106115153428520),(421,9408852904618971553945),(435,563017029201076269),(438,38388006963242141405921340),(440,129756533653668),(444,8389304385),(445,69825900978223),(447,38388006967750691788636218),(456,569520428118590073068315631753),(458,37222765414830631040042396389602672680),(465,572025879065714767),(466,1646632),(471,9408911456361728368806),(476,65289927034751441219412030),(478,15503794216),(482,6612318096553315727870111797805062),(483,1480759518735630159382039777918980),(484,4685936913316292403225),(489,50583239622709),(491,1416249785051858071799064684793700401908359192),(497,1974374),(501,4686035973815725793288),(505,572019281593229374),(506,864775246732394560),(508,1459209714809741316),(509,313095671084392590926472317944238243643416),(511,224306412503116),(512,959370087005102132),(513,106115691372596),(523,562985690569449504),(525,2271867587300460226150969687719952),(526,77380661380305078804144288),(529,56630687965263),(533,139102583955577),(535,314474551271816547086895587374),(545,1892392),(547,37783064275938982014337068),(548,1824008432324231172),(549,69521204589664903401627795),(552,348491351847953542196158116166552958541959),(553,309519165960628739777614954540),(554,14905541237433698803765),(567,968391031362994228),(568,2576175538829316989266697464004652),(571,136896043286552),(579,68010268698601747398205585),(581,76473450434699700238286993),(582,3800475183379724541977),(584,508963389251969103),(592,314474553079705560948094083081),(594,4611933745547038752772),(595,972894629782560820),(596,62128917159961),(603,37783101318061311977275438),(604,584376011005927966967048994868),(608,1139528367697231896),(609,31131795408129440671145988),(616,47834259382294),(617,623991301004412306905442451497),(618,633902378027459203914215727257),(638,1121515618521759816),(639,968391028141760564),(641,9408708772935536533544),(642,69521204589672051367919750),(643,628941248031092350388593606804),(644,4381532826992848619902537696616486),(652,103366374359080),(653,572025878663061551),(655,563017027993190445),(657,97866803617844),(658,7969952807179208827016),(660,1393950400650569285392232411904550659040813074),(662,65289927318509008431759492),(685,34155733477834273908514848),(686,21460573363691889757585447),(699,77380661308244186030014624),(712,1148518521837371432),(715,100615246479400),(718,37936842579973),(720,572025877320769606),(723,69827377741871),(730,3800358077694784905233),(732,954863183070994486),(744,1139534414206214216),(752,1139534415010627648),(758,12214345781),(760,9445881507352281227316),(763,7933059319032997666868),(766,6752183906659956334624),(768,562979093835259945),(774,4575283464424686731308),(798,117108257234996),(801,1837530776884461600),(802,1144053407936053374),(812,1139547610023633044),(846,963886880704634934),(858,1121520016971981000),(863,121504424476725),(868,1639371844329447468),(910,216055242866692),(912,218254266122244),(913,50583239565348),(914,213858904293420),(915,222652312633348),(916,3318039),(918,7969961814378463568007),(921,139104395731121),(925,3186967),(929,1153060608666992819),(930,3350807),(931,534850852799513325920885932057),(933,508966136890007593),(935,3219749),(936,3252517),(938,3350821),(940,963886881375723584),(941,3252519),(945,216057927548972),(947,217707194990636),(948,213861052039244),(949,222105241501740),(950,224854020571180),(954,1319596477093814276),(955,216060075294796),(962,1646704),(964,3252549),(965,3318085),(966,8322211925),(969,3252551),(970,3318087),(972,222657145061452),(973,26643054691),(974,217709342736460),(975,27381252195),(976,712789),(977,3800421132488487018521),(978,4685981958111478079561),(983,3318111),(984,4612240023311276949550),(985,11073388584),(987,37936372719621),(999,2213848004917117394950),(1007,4612194960923569856553),(1012,7896062248092404195380),(1017,68727664713793),(1021,572013783632502857),(1022,1139533859148005463),(1035,106114818875444),(1048,140202699579596),(1050,212949263467218826628199448582),(1051,2576175538828874190838386907365422),(1055,3173168776439746789401),(1057,56629546967087),(1060,4058747614811174461495),(1062,121504558719041),(1064,16980295801),(1065,35737685008401),(1066,1646694),(1067,3542202753600629358668),(1094,36876001039406278252265522),(1109,247727118711201797),(1122,463922444504809545),(1124,7969817686545534189713),(1125,104465886789684),(1126,69827377741886),(1128,563012081533165641),(1132,4026982453),(1134,463909248217456662),(1135,463922444504735766),(1136,69521167687169556727668870),(1137,47832447057945),(1138,572024230469492798),(1140,6752080350259691896919),(1141,1153060609002791125),(1143,572017630178107414),(1144,34155475169369098644021280),(1145,572025875844210733),(1148,46733808082977),(1150,968391031027605556),(1152,4362510386),(1157,977347095474798616),(1158,12885696545),(1160,40134322102289),(1161,314474553079719074496963362862),(1162,495452588758982663),(1163,6174711827),(1169,572019282331172911),(1171,977365238222078024),(1172,7969682573058013659200),(1178,1040449724912705683),(1179,4685968447311387877414),(1181,279807697290302658488111005712),(1182,69826370822199),(1186,139103322218702),(1189,3691421732),(1192,2576138397605417973879515526840364),(1196,3320765255823988736044),(1198,117110606028852),(1199,117107988676660),(1202,990910129816936500),(1203,27203967257159742351622150),(1211,4686036006802416959543),(1213,9408960997608574746814),(1214,1639378441399410732),(1220,118207768879236),(1221,100615582834820),(1222,121504423968819),(1224,69827377766453),(1225,119861063303365),(1226,68725852823612),(1227,123709488275657),(1229,117108257235078),(1230,508942496181854240),(1232,7969898769480768733329),(1234,69827377725500),(1235,571992890495336480),(1237,98417969037364),(1238,571992890495352870),(1240,572019281995890735),(1241,5570527285),(1244,33854018585810625662386222),(1245,4685909891719199383577),(1246,38387195238940657437827113),(1251,3320792278522472734724),(1252,139100905914420),(1254,1117010369560707136),(1255,100616321007668),(1256,572010484829143110),(1258,46732801024005),(1259,106113677393944),(1260,53332622876704),(1261,3320765255824928448516),(1265,69827377856604),(1269,6510256210),(1273,68725651284021),(1274,508960090381426720),(1277,508942494772543496),(1279,4169401049959085973529),(1280,3800443657084364988487),(1284,563017031214399533),(1285,508960090515644448),(1289,8389361717),(1292,563009333156831302),(1293,33854018585804027250196524),(1295,68727664648261),(1297,4132561614353581309996),(1298,1148518522240204950),(1299,103366375276596),(1307,508960089106333764),(1309,68726725247061),(1310,328801260268757017),(1314,53332018651161),(1315,314466089750377500406322790441),(1317,69517920537732896744988713),(1326,53332622934041),(1327,53329065615377),(1330,14905478154053365456928),(1331,2361467000100808409132),(1333,67625804152854),(1337,139103053717710),(1340,1139537157682937943),(1341,3800421132487614603289),(1343,8389402677),(1345,8389042226),(1346,8389058613),(1350,1013430876733325513),(1352,3542202751401538994252),(1355,69827377619015),(1357,999917878962200726),(1368,572025879736737840),(1373,972895731307806868),(1375,68723839205401),(1376,8389320789),(1377,328789163828887577),(1379,495452589698629654),(1380,1148524020133584948),(1386,140754200305879),(1387,37783101264014815430705177),(1389,8389304402),(1390,572024230469492830),(1391,139104932864213),(1392,1892424),(1396,136904298913985),(1397,4685981958109330333737),(1400,972895730301067411),(1401,118209782145156),(1402,8892344059559316553780),(1406,136901412061238),(1407,109413689344135),(1409,38387490413869084560539692),(1411,968384433085481113),(1412,495452588557656105),(1413,569517706817844183808649404566),(1419,69827377872990),(1421,562985691106353184),(1425,972865490711134341),(1428,3800358072196287201305),(1432,103912372674645),(1434,1148524020133937318),(1435,77380144799408472895103136),(1436,1013431976379195542),(1438,62128917159968),(1440,1153060609606951100),(1441,8855473099851636269140),(1442,4685981958111276490793),(1443,7969952822025031721012),(1444,572025879736934494),(1454,8389042212),(1455,123709756711113),(1459,463918595878494230),(1460,495452589698654246),(1461,38387195238940656766623769),(1462,1013430326977044532),(1463,972894630654926900),(1464,100617059221556),(1466,68727060791341),(1467,6752080344761731047497),(1469,1819489987813892140),(1470,9408852906269715611798),(1471,27808430148949908308459560),(1473,572019282331623472),(1474,1013430327178879126),(1476,3557171245),(1478,38387564200843729929953321),(1482,572025876515315744),(1484,139101174472756),(1487,8855337958878606925848),(1488,9335065929974743187604),(1489,563003285440143392),(1495,69827377872958),(1496,1135007166018068534),(1498,1135033556780195901),(1499,1135017062092513341),(1503,77380661420845722727334087),(1504,824242854582960260),(1508,1013428677710028948),(1509,117109934825524),(1511,544757998046121431976292982854),(1515,103366039478324),(1517,508960089106317320),(1519,46733808074805),(1520,1139547609352544449),(1524,1974344),(1525,69825498669118),(1527,1130522268155822230),(1529,508942496047636512),(1531,3173083187703512612868),(1536,34088551653395),(1538,69825498669088),(1539,572010485097603104),(1540,69827377356839),(1542,8523368657785120546951),(1544,13221855373),(1547,959370085729984564),(1549,69822679752751),(1551,62871263855890825760309384),(1556,328785314934104086),(1559,68725651234869),(1560,8389361723),(1561,69827176046639),(1564,77077323008157111104757920),(1565,33852284393686771224117264),(1566,33853465129440271045066768),(1568,2576143337577404545406726624821264),(1579,463909248687333417),(1582,56631425687559),(1583,22542136057861),(1584,463924644064911433),(1585,270245117787709446),(1587,968380035038740532),(1588,1139516820879081524),(1589,787368252881775604444546121774),(1590,81373725884456),(1591,572019281995808830),(1595,4612194978517299568672),(1597,508960090381426753),(1598,360328107062009881),(1599,572024229395554336),(1600,572025876515348512),(1601,40134926139417),(1602,463924641380319239),(1603,247720521641435143),(1606,122604070346814),(1608,8191322758106854899847),(1610,972895723387936791),(1616,14942425702990713929806),(1617,2535603291679103700820683603165228),(1634,549710667369639997507639894057),(1635,1153060609002537147),(1636,77380587633869974691758132),(1637,98531217821736868141146180),(1639,1824027674583752780),(1640,1783495277937418316),(1642,572010485164662857),(1644,563003286044188704),(1653,563012082338439233),(1654,118209782268051),(1660,255041643134230372695291396100),(1663,2089231806845254059076751080964100),(1664,56631426162767),(1669,631416522428858306711823810598),(1673,140754200223897),(1682,1842040971433844782),(1684,140204444491929),(1688,1121518367771648213),(1691,436900846203641888),(1696,8191327264458147291289),(1702,7969961814377993674887),(1703,68725986951193),(1707,508963389319012425),(1708,572019281996005438),(1710,563012082338439193),(1714,1892464),(1716,4381532852078428455908801713012761),(1719,2039880),(1720,116009483796532),(1721,972895731307823254),(1728,120960709206217),(1730,463909248888594464),(1733,563017030140936269),(1737,6376087637),(1738,727939572700690847966047551493),(1748,563012081197359145),(1749,2576175538829759720132764454305838),(1754,2140029502325107499012),(1755,1139548159443837116),(1757,972895731106570390),(1762,14942245545809868374022),(1766,572025878461554743),(1768,4686022496006085025847),(1770,999917878962176135),(1772,1121518367436087431),(1774,572025328839942191),(1775,40133852315665),(1776,4686035998007800373303),(1777,4362526773),(1778,1139528917520589001),(1783,495452590437032015),(1784,572025879736934462),(1790,117106310848599),(1791,571992890830938160),(1796,21103786568223535939442643953273323524),(1801,999919528296767623),(1802,508967236401635369),(1803,53330676531260),(1809,53331213230105),(1813,91816133935174),(1814,140204713124056),(1815,140754200207513),(1818,2576175541549842782730036271595564),(1820,959367336950964276),(1822,8523368657784918974599),(1824,549493036447866899),(1825,869295345343234198),(1830,14362312789),(1831,38386715538020300621275180),(1832,2039920),(1833,4612235519709502054470),(1836,110016271317448633482649637),(1837,123709689569481),(1840,4685936895723972141081),(1842,14905541230836763295776),(1843,8302034750497363517593),(1844,1139542655241158743),(1845,53332152868889),(1848,572025878663061566),(1849,463901001746030614),(1850,37783101318059662709833774),(1854,222105711386670),(1856,22542136057873),(1861,9664471073),(1865,65289669010055928600780935),(1868,1004372544080191591),(1870,572025879535558743),(1873,1677860872),(1875,37782068178787746623897644),(1876,423386197419933721),(1878,69827377856565),(1879,1144030862041358423),(1881,1144031967324389497),(1884,14363033721),(1885,14228103221),(1889,67103352950408151892246566),(1891,1139534415213011092),(1896,463893304023654407),(1902,391853303446970393),(1906,1035945576267456614),(1911,917576),(1912,59927410679853),(1915,4649011904371877331020),(1918,563017029335531597),(1919,10773132748769539981316),(1924,1480776851709827138538265917972498),(1926,69827377405997),(1927,309519165997522238921828179974),(1930,572019281391935567),(1932,37480869867659605177909324),(1934,999917878961823879),(1940,38386900045993434027507756),(1941,4027015221),(1942,123709689569425),(1944,1139533865389334624),(1946,1121515609998917656),(1948,314474552378625695109095997484),(1949,1144037465621504206),(1950,136904633532488),(1951,17531416839961858464342022),(1952,1148518522239320087),(1954,508967237542551600),(1955,1819489987276906528),(1956,436896997912944708),(1957,68725987065921),(1958,1139534415213011094),(1959,495452587550908438),(1961,572013781216305199),(1964,4362559541),(1967,999917329071923353),(1969,572024230469533775),(1973,8389304373),(1974,100615582687284),(1976,1139534415213011077),(1981,589329282504212405109125357576),(1982,391847256133115929),(1987,563012080190693401),(1988,38387933104204405648506956),(1995,29017540449518823783596048),(1998,463901001410486280),(2003,463918595744276548),(2007,100616455241780),(2010,7969961814378463568008),(2012,572008833883758630),(2013,391851654649405465),(2017,4685936913316963606569),(2018,972895731307413637),(2021,4685936903971114770473),(2022,508960090381541455),(2024,222105442885678),(2028,463904850170945558),(2029,328789163828871193),(2032,69827377856572),(2034,4686036006804967137335),(2039,38385424153325907137044505),(2047,69826370871355),(2049,104465887019047),(2050,572024230469304367),(2051,360328106927792153),(2053,8389091381),(2054,508942496182009897),(2056,68726725271643),(2057,38387564164811084083363872),(2059,4685981958108189401125),(2060,572025879736991852),(2061,563012080190865453),(2063,62129789599789),(2064,68725987065881),(2070,4612235519709502054408),(2071,563017031214809165),(2072,1819524072808636460),(2073,67706967008232606685118516),(2076,123705863905296),(2078,67627347927078),(2080,3800452665382795665449),(2082,56631426015279),(2083,30239321432071),(2084,50583239729157),(2085,38388006891177951707627582),(2088,53332018733109),(2090,47831507476487),(2092,572025877454987272),(2093,62128782958640),(2094,237713202851774116047855476780),(2097,46733271146501),(2100,572025877991931983),(2101,40136536825881),(2103,4899151889),(2107,88859811120683203371794438),(2108,1121528813467656345),(2112,72543444928324136981569553),(2116,68726724984891),(2119,216195324518277127),(2120,508960089911664672),(2121,572024230267854903),(2123,314470926228392185669124931588),(2125,896316943107244164),(2128,51130847756321),(2130,1416249785051858071799064795492179242675150872),(2132,37782363340203724858834988),(2133,35737685041193),(2134,1819489987679658030),(2144,391843407708102681),(2146,3136315827283694764036),(2147,30240126869509),(2149,563000536124137532),(2150,37480722203630075017469996),(2152,1157564208629153856),(2158,572019281995980887),(2159,3557138473),(2167,83568722632727),(2172,5704925261),(2178,1974392),(2182,307043285919005528165165137964),(2188,436889300391763993),(2192,2039910),(2195,328789163828887559),(2198,572010483352567863),(2204,124807321936022),(2207,3557064723),(2208,69825095983126),(2211,571987392802971689),(2212,1892472),(2244,1153061699789250623),(2245,1035911484024823841),(2247,53331481927712),(2248,571992889958408224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fa005c00b1055 0x30cc0f24039861e 0x412c1bf8a67162e 0x284c80586050a6e) (w 0xbb4053c68f1d5a 0x20b42c48a850d1e 0x2c016803902ba 0xe680581ea8017)) (q (w 0x11742328f891ab1 0x2e64d88ddd0456 0x24ec79f83e50bb5 0xbe47e8808d020e) (w 0x15c41f89110c4a 0x2e441f81f7025a 0xa7a02bc6250b12 0x18940fb8b89202e))) (q (q (w 0x2c02b802c811b 0x15547b880f280af 0x1394251882b1742 0x30e2f08896817f) (w 0x3ce7958db5053d 0x7045bf845d1275 0x3b41c980f302aa 0x41bc0ae80bf0186)) (q (w 0x162405c86250b9a 0x31bc34a821881e7 0x496312832f2126 0x4d62ea855d0bad) (w 0x19b414c835b11c9 0x49609281350cea 0x6da079c08d01e5 0x3ffc3b587af024a)))) (q (q (q (w 0x3cc41041258c4a 0x15e02b800b005a 0x21a2030c0611145 0x20b2079c0910036) (w 0xf94421405780ae 0xc0c1008a671362 0x37c4805812d107e 0x29a09ac68f05da)) (q (w 0x29e34782ed0402 0x1a3c17681df0249 0x162441680a7026a 0x15e005802d00ae) (w 0x29e1dd81ab0bb5 0x162405f80350185 0x396201ac5cd00c2 0x95470a8b8308ca))) (q (q (w 0x1f0c085913f006a 0x7043b5876d0e52 0x1ac094808d0f9e 0x2e431280a71cc2) (w 0x2c016882d0b12 0x3e4416400b80ae 0x2940bd80570016 0x1d6c6ca87208017)) (q (w 0x29407f882c805b 0x744103403587be 0x3c344218a6680af 0x2a053d00b1be2) (w 0x37f400e4035806a 0xd6052800b006a 0x209205cc3210531 0x2c02b80bf8886))))) (q (q (q (q (w 0x355c03e4057806a 0xedc00b8a830cea 0x15c01a800b014a 0x24400d88648017) (w 0x2e00588268037 0x299c4668211175d 0x25644218bae806b 0x1fec2d08f0d1606)) (q (w 0x15e80583b70746 0x1f611f80911021 0x3d32005c00b0ff1 0x3ce207ccf7115e6) (w 0x128481680fd1e52 0x41207fc68f05da 0x2a082c16908d6 0x25c052412587c6))) (q (q (w 0x5a604b8820826b 0x5de42f800510d1 0x22720bdc0231045 0x228a0c7c8b7000a) (w 0x75a0d5c8c3000a 0x6f63478c331812 0xd6786900b0069 0x21ba0e0c1f91045)) (q (w 0x4120e1c87b000a 0x14457406780ce 0xb9400541059136 0x1ebc318823c83cb) (w 0x299c3b58baf119a 0x7c63fe88ac83d7 0x8061868ef10171 0x6060c08b891fb5)))) (q (q (q (w 0x68a103c6950add 0x299c3d781d70ba6 0x41bc17c8fd11876 0xeec3e783b51c46) (w 0x3984035825d0302 0x6dc10386ce8347 0xd7c3d78ac30ba6 0x1f3c0d190ad06b6)) (q (w 0x60464183bb076a 0x68e711806b04ba 0x1f3c14c867518b9 0x1edc224820a836f) (w 0x30ec3c58fdb059e 0x41bc17c8fd102aa 0x4a40c081b71906 0x28f463e840b00d6))) (q (q (w 0x86c0d1806b04ba 0x2c052865302d2 0x30f20d1c1e5024a 0x194c3fd85671d46) (w 0x1e8c205832500d6 0x6de1db8c7d0846 0x75e0f88dfd0185 0x2864364827b0f85)) (q (w 0x29400b865303ae 0x163c77b821b0302 0x1e8c20583251906 0x6dc1db8c7d0846) (w 0x2c09281e50346 0x333c69b87988017 0x252a092d18f180a 0x1fe20c0c8d903f6)))))) (q (q (q (q (q (w 0x594092400b8016 0x45c1498e428347 0x14fc86583e8822f 0xd9c4e841b788c6) (w 0x2b461741d78d1e 0x29400b851b0ed6 0x1a412e8958815b 0x2b42d0841b041a)) (q (w 0x1fec1d185a10f32 0x2b61db80a5002e 0xfac0eb80690835 0x1fec1d185a1015a) (w 0x2b61db80a5002e 0x4009810b0251 0xa7c14c81870506 0x256434a8c6a8027))) (q (q (w 0x197432f825b08c2 0x1d8c3be87710c1a 0x42e085818283af 0x79614082f90531) (w 0x1db43b58ccf0c85 0x7c60af84a903ca 0x81e09380330259 0x223a030c0611135)) (q (w 0x3cc457420d8186 0x3ce0d58061000a 0x2072001c0030215 0x2c777410b932e) (w 0x227c00288bc8433 0x22144cb88928447 0x167447c88aa847b 0x12cc2a38774847f)))) (q (q (q (w 0x44fc0648917030e 0x4b401989d517ee 0x2c40e4033824e 0x95c1de882484af) (w 0x20942f4825684cf 0xdec886892284af 0x301404681f11362 0x3bbc12b815f167a)) (q (w 0x52c05281690016 0x9c322414b814a 0x21ac2e8888083e3 0x8fc0c3414f829e) (w 0x23640f287670ea2 0x9fc0c082211296 0xca11fc14f041a 0xa0c89f829903f6))) (q (q (w 0x2754103812717ee 0x5543914033825a 0x24ea0fdd0630032 0x189404681d70816) (w 0x1a5468090cc83af 0x8ac4d889230cda 0x3bbc04681d706f6 0x131401980ed02b6)) (q (w 0x53c10681e5047e 0x5c00880c28067 0xcc030cf3100c2 0x24dc2ed4033814a) (w 0x14d42a38b0313b6 0x23606489170966 0x19cc3b586330bad 0x130c04690c50e4e))))) (q (q (q (q (w 0x49c096820718be 0x2542046c1e521be 0x1dac533878b07f2 0x69481e822a83af) (w 0x3bbc0fd862503ae 0x3984262808d01da 0x53c10681e521be 0xce052803300c2)) (q (w 0xcc046c0f30385 0xce0528061098a 0x2544369866d1bdd 0xca030c32f2126) (w 0x95c005814b0436 0x22bc4cb88988067 0x20aa076c0051116 0x11c44f140338066))) (q (q (w 0x2ebc4668beb06fe 0x52e805842e81e7 0x53e43f80051115 0x22620d2ca7f0065) (w 0x54c0a541d7804e 0x159c0fc88cd1b16 0x16620a9c68f0a36 0x20720f2c5650846)) (q (w 0x4a0fcc825077a 0x1eec3e1873b0eaa 0x2a5c1e040138c16 0x60c3ca82b90bb6) (w 0x88425284550002 0xc0c341fb84fe 0x1e5c14d874f0e8a 0x41141e086750f22)))) (q (q (q (w 0x29c0a58a970076 0x18946f8820103f6 0x4a001c0a502d2 0x2a144d28fe10a96) (w 0x5a40018201061e 0x99c0058033014a 0xccc0c182b68007 0x4042468f5311e6)) (q (w 0x4e347827f1efa 0x132c33a8183048d 0x1d443b680a7208a 0x40bc3ce83ff2016) (w 0x43743128b4905da 0x4c1d1868f1be2 0x3bdc26740139dde 0x14dc2a58f4109a2))) (q (q (w 0x2a0c509827d0cee 0x2a141d2888b10b6 0x2c00182670026 0xe10d81a50066) (w 0x20b2009c9971041 0x4c40e403b804e 0x95455840138016 0x3d641a084472152)) (q (w 0xc0c4f985450402 0x416a0c3c81f0307 0x7ac8178a91048a 0x80434786251692) (w 0x162410c88552016 0xc009881f030e 0x7347f741878066 0x3c401cc94b0072))))))) (q (q (q (q (q (q (w 0x1a3c1008187218e 0x15ba078c0330006 0x2ebc3d78d930c56 0x61e533876b119a) (w 0x2ac458b902f1521 0x3bbc0c382450c5a 0x61e80582010d1e 0x80486391470071)) (q (w 0x21f40c181870073 0x2c2c4801301e2 0x2232009c0330006 0xf0414180c9014e) (w 0x163c3c98721024e 0x2c5c817856319a2 0x18b4802805f00aa 0x8040798a67037a))) (q (q (w 0x208c34781912016 0xc01c81c10f0a 0x207400980330016 0xc0c0bc40138016) (w 0x29e100844680ab 0x3904393805f0059 0x1db43b38df10f3e 0x154805814b0ed6)) (q (w 0xb634782ed20aa 0x15b4032902f1f2d 0x169c07e862d200a 0x402c02a829d005a) (w 0xb634782ed20aa 0x17e86085890f0a 0x15682a820100a9 0x1962b68f1520d1)))) (q (q (q (w 0x2072016d0c10059 0xcc001801300be 0x54c01a405f8016 0x430402a88230a36) (w 0x52c738402d805a 0xb428d81e30072 0xcc005801300be 0x2940b480038006)) (q (w 0x180433882ec8027 0x180c1b88a8c805b 0x284c05c817f0a56 0x5c0eb83a116ba) (w 0x4c019830f014a 0x4e4005881d0006 0x2c22001c7f90066 0x2e5a28e73192a))) (q (q (w 0x8aa009c1750289 0x4fc00140338cde 0xe62758a9a806b 0x36202ac0250005) (w 0x17e40e84bd0a56 0x208405280110391 0x149408680348173 0xb6c14c40c98006)) (q (w 0x2c6c1b28d8503d2 0xedc40c80c902b2 0x207400184fb0606 0x206c05f80c51046) (w 0x294008882b0172 0x2062062c003004a 0x38ac1d740b98172 0x2b1c2af86730c46))))) (q (q (q (q (w 0x20741db88df16ce 0x32605f834901ee 0x164489c83ad005d 0x266c042800f0192) (w 0xc28180a90692 0x89c30281b8805f 0x85c2348491146e 0x22dc44588bd076e)) (q (w 0x12b422182e5005e 0x31405c80e11046 0x294008882b0006 0xbe4108003004a) (w 0xbc05f80571039 0x444158003004a 0x58c092402f814a 0xbe01788208153))) (q (q (w 0x59a027c04f1131 0xbe41080a5005e 0x206a05cc0251115 0x1c82062c8191bc6) (w 0x12d43b38c850b3a 0x60417c89170ce6 0x207c46c853d13d6 0x209413f822100aa)) (q (w 0x22c60f40c98886 0x11642358c110fba 0x9d4381859b063a 0x2aec020805f0a56) (w 0x266c415881d097a 0x8c27584a30012 0x31401780050192 0x25c4c880a50006)))) (q (q (q (w 0xe2a020c0a5005e 0x22ec0ba81fd04ea 0x208a02fc357115a 0x22e001882b0112) (w 0x13c441140c9805e 0x10454280c881b3 0x224a020c819018a 0x4542218891056a)) (q (w 0xbc020811909e6 0x125c4f540c98006 0x3244ec855f1a82 0x23c7da81590542) (w 0xc017804109e6 0x24a418085fc8193 0x23c7da81590192 0xc020811509e6))) (q (q (w 0x171c03a40c9805e 0x12ec1a9817d04c6 0x36ec57f8f3b0522 0x23840ab8f5f1ae6) (w 0x8c27584a3006a 0x29400284430b12 0xbc0018041022a 0x110c1c88084806b)) (q (w 0xbc0018041022a 0x3ed40ac85fc80eb 0xbc0018041022a 0x32401a882281c3) (w 0x24a418080e081e3 0x10408a80f100ea 0x32401a802f0006 0xc064803501b2)))))) (q (q (q (q (q (w 0x9f44804035805e 0x1fdc27881c48193 0xd9470b8161020a 0xc0406482cb064e) (w 0x1426280350386 0xc0208115014a 0x80c40f4035805e 0x268474582a1104e)) (q (w 0x10400181150232 0x2382064c035005e 0x2606480230012 0xbc2218003014a) (w 0x17a011c0350082 0xdbc1fd80db1ed6 0x4847da839506ee 0xa840df83570566))) (q (q (w 0xbc00184431152 0x93202fc0350082 0x17c6a680850896 0x2fc15a88a90542) (w 0x10408a84430046 0x1d2011c02f0006 0xc0ba8fb5011e 0x17e01a8041005e)) (q (w 0x17c0118009115d 0xbc00284430006 0x2601a8041014a 0x29427584f302f5) (w 0xc017800909e2 0x46441808c628013 0x13cc02c40238012 0x594011402f89d6)))) (q (q (q (w 0xc08a85050062 0x266c283402380aa 0x140118c0d0063 0x128c6dd8f5f014a) (w 0x206c0628003022a 0x8c828881e8047 0x1ba011c8231036 0x4d201ac0090486)) (q (w 0xbc00140238046 0x8e41180a50046 0x207c08a8b850529 0x13c4104882b1ed6) (w 0x22017c0030046 0x3a64413404190a6 0x17d44a28487104a 0xc11a82150bd2))) (q (q (w 0x25647b1882680ab 0x14ac29a897d0916 0x20745ef83d3071e 0x3e43dd881f00aa) (w 0x42ac48087250ce2 0x10481c87dd1eb2 0x17b408a8301006a 0x13c4004802f0d4e)) (q (w 0x13140b480030046 0x8ca011c81b014a 0xc043800f126a 0x33e44f5402f8012) (w 0x4840d4881f218e 0x9440c80090006 0x2201ac4c50006 0x2092005c6250016))))) (q (q (q (q (w 0xd62f48823006a 0x5d438686bf0449 0x1560018023006a 0x209c279800b1049) (w 0x224415868f00aa 0x20640118003006a 0x17a405284c502d2 0x6740178148806b)) (q (w 0xacc27984a30042 0xbe00181150046 0xf7c77782b51049 0xd4001811509e6) (w 0xc0ba8b0680ab 0x84c777405f8046 0x15445780e50fee 0x26841ef80a5000a))) (q (q (w 0xc08a802309e6 0x8dc01a805f005e 0x14001803500be 0x1144282402f814a) (w 0x140048e7301ee 0x23ac0018089014a 0x209401780230e06 0xbc02c80a4806b)) (q (w 0x154275803480ab 0xc41580891046 0x4c41140358046 0xd401180031322) (w 0x4c75d80348027 0x4e05284c502d2 0x4c412800b104d 0x13c402a88228017)))) (q (q (q (w 0x5a4001800b09d6 0x2e40c80a5098a 0x266c6dd85070071 0x4e27584a31c7a) (w 0xd600184eb007d 0x2c05280050025 0x128c71e80350006 0x162400184eb0016)) (q (w 0xd65c282708027 0xc27580391046 0x128c71e803f0026 0x2e00184eb0016) (w 0x3aec011808b00aa 0x36ec018400b8016 0x13ac2518f5f0042 0xc2c48059022a))) (q (q (w 0xbc01180a5000a 0x2f2009c8230016 0x9bc02384070136 0x8cc08b8ced079e) (w 0x24c0078f2d15e2 0x2e1459181430e5a 0x24009817509e2 0x2c08a8023005e)) (q (w 0x37f4410400b8006 0x8600580a50027 0xa005c00b1041 0x2a1401040238266) (w 0x59c005402f9032 0x2322017c0a5005e 0x15dc203403182e2 0xe637a841d166e)))))))) (q (q (q (q (q (q (q (w 0x8201fcc3909a9 0x29a023c82314fe 0xc3c4d283410a96 0x2ac419584b680ab) (w 0xc3c75689a50682 0x16600482550fbe 0x15601080551059 0x15416380410fb9)) (q (w 0xf8a020c003008e 0x240108023015a 0x26cc46240558016 0x17e187800b0046) (w 0x16c202ac0551059 0x11642af8299131a 0xedc03483ef00be 0x13ec00488730fca))) (q (q (w 0x2c0118003008e 0x5d401f405f861e 0xfe37a800309f6 0xb1c01f85e500bd) (w 0xbc02080550dea 0x209c0108003008e 0x1065098020807f 0x87c3ce91270e41)) (q (w 0x2040f4828308ba 0x42840c28f591202 0x16402085370a96 0xacc3ef825517e6) (w 0xfc0168023005e 0xb60048021061e 0x5d401880730a49 0xc627d887b0fee)))) (q (q (q (w 0x1e6c0f38e410a51 0x181429b879d01fe 0x3ab44d2806500ae 0x5c01782b30d1e) (w 0x84187803f0046 0xb4052800b0012 0xc41a5881a8043 0x29434481cb0042)) (q (w 0xc01680230012 0x207c023802f007e 0xe052800b002e 0x2619781a90a11) (w 0x992005ce7d148d 0x128c275863d18da 0xb0a010c00309fe 0x252011ce3d079e))) (q (q (w 0x26246dd402d822a 0x128c4b284ff14e6 0xbe001882b09d6 0x1cf412580b70e39) (w 0xa140638109214a 0x18cc4d682c10776 0xbac31881a91f96 0xbc0094031865e)) (q (w 0x20a437d8e2e807f 0x1e948a488b28083 0x10401288871172 0xc28084a6808f) (w 0x64c09b886480ab 0x11c2f38a4b00aa 0x20b2020c10f0082 0x10441485011c5a))))) (q (q (q (q (w 0x196441440419042 0xc31e80411046 0x20ac017803f1036 0x3c22017c003000e) (w 0x269c60d81271802 0xfe197815d06ca 0xb5c01e8e09212d 0x3eec60082c10c56)) (q (w 0xcbc4778dff2282 0xf612a813d0202 0xda2020c5f703b1 0x11e0d1912d03e6) (w 0xcbc47780f70771 0x463c47840578c4a 0x20241f98beb0476 0x204c400832f101a))) (q (q (w 0x1660088807000a 0x13944af820f1ba9 0x16402fcec70aaa 0xc00888070946) (w 0x1dac054893a80b3 0x18944d8893d203e 0x110c405406588d2 0xd5c03e880900ca)) (q (w 0x204c172880d00b2 0x201c1d28803000a 0x166017882b0022 0x196088895f0b2d) (w 0xbc40380590ffe 0x166001882b0022 0x5a2034c3a51039 0x1a44158011007e)))) (q (q (q (w 0x24440d406f80b2 0x7bc03ac82300e7 0x1bc02c80691056 0x3dc64881e08103) (w 0x49c13982e30abe 0x57c3fb800f1416 0x305c158806701d6 0x70c111808d1732)) (q (w 0x1a4172806f0102 0x1643d9882b0022 0x16600180050946 0x3992032c00300c9) (w 0x404c12481a31cfa 0x2194234826d0b32 0x17c43040678006 0x440bb84a300ce))) (q (q (w 0x19440c405f8006 0x166415842b00b2 0x1f72033c02f0ff1 0x11bc273807714be) (w 0x20740018de50742 0x1fb40578e8080df 0xe8423784e700ee 0x1de00189971bca)) (q (w 0x1394071820f019d 0x1dc4408ec70aaa 0x164415806700de 0x3ac633406f8006) (w 0x164711806680ef 0x57c038408180de 0x1b0c33d84b880e3 0x43445cc8b410e86)))))) (q (q (q (q (q (w 0x2ca40bf803f10e2 0x10a042c0030c1e 0x100c1c140878006 0x21c486887331732) (w 0x229c0428861010e 0x2040d985e5115e 0x1402c806f00ce 0x1d2042c0031056)) (q (w 0x1bc033882b007e 0x10c02f403f8102 0x3e443840438006 0x40ca021c04310b2) (w 0x17e001886100ee 0x10c02f80990035 0x19c040802f007e 0x214415805900de))) (q (q (w 0x6c05181048037 0x4403780670102 0x4600980591056 0xa4009c00d0a59) (w 0x3ac7e2401b8516 0xfe008810e8053 0x10e2fc85e701ad 0x20a202cc2691d8d)) (q (w 0x6a44fd40118022 0x320c6b7405f80d6 0x6c430406f82be 0x8ec4548255134e) (w 0x1bc02c88af10e2 0x4427485f30086 0xfc415802f00ce 0x66c633401b8006)))) (q (q (q (w 0x42017c00318d2 0x6e415801b17c2 0x10e44089bb10b5 0x1660018317198d) (w 0x2bf42fc88e91109 0x179c79e856716d6 0x1bc2fc888080df 0xb64411406f95be)) (q (w 0x19c01f85f300de 0x4456f801b1042 0x29ec06a403f9056 0x20b40e7881880df) (w 0x19c01f8d6f00de 0x4400d88211056 0x442f388250006 0x3c28e8e128023))) (q (q (w 0x6e27f8131080e 0xfe01084eb12ca 0x13ac4b280cd0035 0xc3d987f90042) (w 0xc3d9803e8037 0x2082010c003019a 0x110c16a401b8036 0x4401282e51bc2)) (q (w 0xfc6f08800807f 0x50200dc01b0022 0x3c03c81e10096 0xa3419183ad040a) (w 0x35c41568131168e 0x1a9c31e84fb0562 0xfe00187b30022 0x6e00d88230ff2))))) (q (q (q (q (w 0x6c025c0030549 0x157c6628bb48037 0xcbc35388cd134a 0x344011899280cf) (w 0x13ac2518e3d001e 0x19c00184ff11fa 0x4427589650a56 0x206c00d88210006)) (q (w 0x19e0a880108047 0x74c13e817f055d 0x39c50d81a1135a 0xdb428f82f105ee) (w 0xcbc3478baf1f86 0x10b4329806f8006 0x18f45e48b6d080e 0x1d6001801109f6))) (q (q (w 0x8c417b8e750cc9 0x18b412a83691bfe 0x2ebc037855f0ad6 0x1a9c03a8711119a) (w 0x2db4203842d0d8a 0x208c27d863d1792 0xc197801100ce 0x1fe400d80231036)) (q (w 0x8e02d89b88037 0x209a00dc04b0035 0x1744e3404b85ca 0x3e9c03681b707de) (w 0x209423483b70922 0x12b4099804b042e 0xfc41182f11042 0x4400384430042)))) (q (q (q (w 0xc31e87b30562 0x1acc19687b080b7 0x1ddc69281b680bb 0xcb431b87c70f9a) (w 0x2da42b2856118ae 0xf8c0d49041076e 0x19e329801102d2 0x1f1c3bb8315036d)) (q (w 0x158462b88430c6e 0x41041db8b690aca 0x1794439406d8352 0x1c329806700da) (w 0x19e001801102d2 0x1e640318b7b0205 0x1b67a48bdb0f3a 0x3f341d9852b179d))) (q (q (w 0x1b43db89c70aca 0x85c6d4874b0c0a 0x12b4413825508d2 0x5a409980670c7a) (w 0xc008801b00b6 0x1b600181dc80cf 0xe4416406780ce 0x11ec27d85b52072)) (q (w 0x13ec5e4840707c6 0xe60018b6d0c7a 0x179437a80b110e5 0x1c01c887b0afa) (w 0x18f427d8bc9080e 0x1ac201cc00316da 0x14ac184900d00ba 0x40e43ee8f2d0b66))))))) (q (q (q (q (q (q (w 0x20b42be88270396 0x13ec5e48407085a 0xe40088b6d0c7a 0x5a403388230266) (w 0x206c001801b00b6 0x1fe44148003000e 0xe637c85f08037 0xe94442405b8006)) (q (w 0x6446d5405d97d2 0xe9434788812032 0x18945a48333066a 0x1740fc80111be2) (w 0x38c156405d82d2 0x35740084067851e 0x6c025805d1046 0x176411801b1cd6))) (q (q (w 0xa2037c23d113d 0x110c5da40298006 0x1a9c19789771be2 0x7c53240758022) (w 0x1d603a8168803f 0xaa4130826b1355 0x41744ca82f10702 0x5640ad825b1562)) (q (w 0x1dac3b181070ee2 0xccc19390190c0e 0xc347902f066a 0x2d2448a881b00ef) (w 0x443d98df10c4a 0xc03a80690b12 0x7a03ac169017e 0xe9440e830902ba)))) (q (q (q (w 0x6c405f401f8022 0x238a034c07500d2 0x1be42f887e702b6 0x1e6001888b10d6) (w 0x394c24f86271ded 0xb4c5b3884914d6 0x20608083b711be 0x22dc43980390fdd)) (q (w 0x1e42218ddf0102 0x1d4080801f00d2 0x1742c4804b074a 0x20a4001801b0022) (w 0xe60018066803f 0x46446408a971069 0x320c0a788831f96 0x17d42f28c87082e))) (q (q (w 0x2e54111404b8022 0x3e1c0ae80110096 0x12e00d801f0022 0x209c01ec03d0105) (w 0x238c0b5801117d2 0x1742f2816c80bb 0x238c0b5803d104e 0x7c00d80110096)) (q (w 0x9740fa8c40807b 0x1ac0d48b291f3a 0x3bfc05a83988097 0x2cc8038019143e) (w 0x6a45948f9d0096 0x66001868f00d6 0x208a025cc831ddd 0x57c410881b028a))))) (q (q (q (q (w 0x320a025c04b02b2 0x12c41340198032 0x30c47278e348097 0x150c60289e30316) (w 0x443478c7f006e 0x42c41140378096 0x46a01bc03700bb 0x19d43b182bf0f22)) (q (w 0x176c2eb8607152e 0x189419983352032 0x19e44e81a91be2 0xde01b815f00b9) (w 0x176008804b00ce 0x139c29583cd0e8d 0x12b40768d8108de 0x5a2033c0030742))) (q (q (w 0xdc410405d80ba 0xde00d801f007a 0x17401b85e9029d 0xde00f801b007a) (w 0xd627280351671 0x1c409480f71046 0x2084025806b0946 0x6c00f803d006e)) (q (w 0x103c50f9006806f 0x1a3c4f1818b1446 0x17657088248097 0x152c4f140698792) (w 0x3b7403440718c0a 0x1a600d8037003e 0x3f647a791891d51 0x179437b88830352)))) (q (q (q (w 0x209c2fa82cd10d6 0x57c09540758202 0x3594412407980d6 0xf400f807514f6) (w 0x1d6034801b006e 0x19c418a8a0900f5 0x3d3c16082bf0c52 0xf402e81010352)) (q (w 0x1a4008801b006e 0x208a02ec01f00ea 0x6e00d80371cd6 0x206c416805b0fb9) (w 0x1740e580690036 0x20a400f803d00ea 0x7e32d90068037 0x8603280210ffd))) (q (q (w 0x47c71c83a51005 0x5201bc0030f66 0xedc1f78fa7036e 0x218c2348491042e) (w 0xbc4172844310ca 0xfc71c82b11046 0x44256863d000e 0xdc3fc80030f66)) (q (w 0xb200ac0211042 0x20643fc80030c7a 0x1600d8821000a 0x9e2010c01b1031) (w 0xd9405c90311942 0xbc420b81e504ee 0x220c0cb807f144a 0xfd47b6898b0802)))))) (q (q (q (q (q (w 0x12b400380251c72 0xc008828b0056 0x8a012c0150ff2 0x21cc295852f013a) (w 0x159c5bb89a51b16 0x18f43478e9d0a36 0xc20082f1000e 0x289406f8bc08047)) (q (w 0x3db40cb8023105a 0xac00880071c72 0x943fc80030516 0x6c01080151046) (w 0x13ec2694005800a 0x143fc80030d4e 0x5400880210056 0x12a002c0030036))) (q (q (w 0x1ac82c8a5d0ac6 0x8e0af8ad6802b 0x181c29b8c3114cd 0x189456e901910ae) (w 0x96038868f1be2 0x41dc561820b003d 0xbf48449055036a 0x1da4489875f0f0e)) (q (w 0x3f403881d10f32 0x4b200fc06b0d1e 0xc03f8abf0142 0xb41a2881a805b) (w 0xe400780110376 0xc3d9828b1796 0xa4633886a805b 0x3e1c4108003132e)))) (q (q (q (w 0xde256806f0022 0xc442804d113d 0x289a01cc0111f0e 0x299c10f81d302fe) (w 0xbc432a865b175e 0x2dd461889a513c6 0xf600180110a86 0x67c4ae82f11a15)) (q (w 0x28945648b35023a 0x19c2018817114a 0x48401e818f0386 0x150c016828b0056) (w 0x40842af8d4f02be 0x209c40e80030022 0xe65f4802d0072 0xda01ec0030099))) (q (q (w 0xf601e889b09ee 0x21fc44084e5006d 0xb45f48039007a 0x3dc0ec81c2806f) (w 0x150c0af8c29002a 0xa457940158006 0x21c201ac4e5006a 0xc14580350082)) (q (w 0x194c00a8821006b 0x357400a40398022 0x416412e8024802b 0x21bc3f5805b114a) (w 0x227444f90811136 0x21c01c8015006a 0xac008803700d6 0x6c0028021005a))))) (q (q (q (q (w 0x3e1c77740158006 0xb2012c011005a 0x2fa441380110046 0x1401080151046) (w 0x2f2c749800e8047 0xe845b7828b0806 0x2d7c72d881b0006 0x14010802509ee)) (q (w 0x388c011c81d0046 0x960028021005a 0xc57a81591905 0xd641388231036) (w 0xa7201bc0251045 0x7c29b8c3116ea 0x21c0128035032a 0xb400a8023095a))) (q (q (w 0x4400280210036 0x564028882c802b 0x206c001802b1906 0x8c0438037002a) (w 0x20a40028021005a 0x20c46ec800e800b 0x1a2a00ac0e9019a 0xc00a401b8e26)) (q (w 0x1401485f90ff2 0x7e07a8004802b 0x6a010c5f30009 0xd5c00886a7002a) (w 0x5600285f3003e 0x376400780e90ff1 0x17e400a86b504e2 0x12b479a88210052)))) (q (q (q (w 0x44644114015800a 0x3542fc801b903a 0x21346984023800a 0x4401186b504e2) (w 0x209a011c0050bf2 0x35a2012c81d00be 0x220c45888a702d6 0x21941368d688053)) (q (w 0xa4012885b10c2 0x179c27484a30242 0x1bc402440258006 0x209c4ce8327105a) (w 0x9409082390bce 0x17e406a80230042 0x3540024023800a 0x540118820804b))) (q (q (w 0x209c0af8d688047 0x17e4274881d0946 0x206a014c823000a 0x54002802915d2) (w 0x208401180250042 0x8e675880c802b 0x1a2a014c5671e95 0x546f088230e0e)) (q (w 0x208a016c0050022 0x229a01ac80b137a 0xd4738804314f6 0x17d4016850109f2) (w 0x5400285e70022 0x209a016c32f004a 0xb4008868f1ba2 0xb600285e7104a))))))))) (q (q (q (q (q (q (q (w 0x200a01ac5f90009 0xedc46e40378266 0x209c02989fa8073 0xc0d4863d0282) (w 0xdc01c80f70046 0x9400a8011006a 0xb9c00240238042 0xb401188230ff2)) (q (w 0x8e00285e7104a 0x202c016d0ef0071 0x12b401185011216 0x142f380150d12) (w 0xd440e4023804a 0x8c01cca7b006f 0x179c4128025002a 0xe400f8819000a))) (q (q (w 0x148908025002a 0x1543fc40159032 0x4c06a401f800a 0x2f2c2568f351042) (w 0x8e00180050516 0xa2c27e801310fd 0xa2c00940398006 0x446401c40138006)) (q (w 0x141458bcb006a 0xc00a8023004a 0x76407b8078807b 0xe4011801310de) (w 0xa2c5e58025006a 0xc01e8005002a 0x13a46ae889e8027 0x4401180390026)))) (q (q (q (w 0xd4012828b1796 0xc00280150042 0xdc67588268027 0x752011c0210022) (w 0xb244e7819f02fe 0x1ac40d84030fd2 0x13140118037003e 0x1414580550026)) (q (w 0x4e0018015004a 0x844138f870ff1 0x94008800500aa 0x4c0a6881b002a) (w 0xbd405d4005800a 0x3d141b285630a82 0x59436983f30b36 0x21745a18469065e))) (q (q (w 0x156a008c87d1126 0x56442801382ca 0xcbc4588165008d 0x2fac00a8013003f) (w 0x11a478c4013865e 0x18940b28c05231e 0x218c42d886519aa 0x1400880130b72)) (q (w 0x22f40728c7a8027 0x4e0028013029e 0x221c234853d02dd 0x110c00988951172) (w 0x4e1728005074a 0x2ed45db8dd1003d 0x1a9c34789a51762 0x7c1bc8898803f))))) (q (q (q (q (w 0x4c22180050a86 0x20a2009c2e5074a 0xb940098005003a 0x76022882a8027) (w 0x1e5a00fc0091049 0x31741e081090e8a 0xb0431885cf050e 0xbac0188fcb135a)) (q (w 0x3d1a010c32f0352 0x2a011c1650346 0x68c8c78c052322 0x9c414400b82ca) (w 0x194c0108168804b 0x63c01188828043 0x862fa85e50042 0x2062005c0c10015))) (q (q (w 0x8600988290042 0x5a427985e9003d 0x7e41080130ff2 0x5201ac005103d) (w 0xcbc5f580350046 0x5a40108013003e 0x1fe403688291032 0x203c00388768027)) (q (w 0x26f42f28a78802b 0x1434e8de11056 0x7c400e401f898a 0x1426282e5003e) (w 0xe94008401d8026 0xa4002878d0886 0x4600280271d5e 0x20ac73482550331)))) (q (q (q (w 0x217200fcde1065e 0x7c7574021802e 0x4c00e80110042 0x464148005004e) (w 0x1426280070eb1 0x4400987f90006 0x460018011002a 0xd2009c0050075)) (q (w 0x4640c8011148a 0x1e3445f81ff1141 0x560018005112a 0x7641385f30021) (w 0x35200fc5f90021 0x4400e832f133a 0x11a416e80ee8043 0x8e2fc88031026))) (q (q (w 0x8401182a31059 0x44415878d1042 0xdaa010c01d006a 0x31dc40e40238612) (w 0xd400e8021003e 0x7c1ab890c803f 0x3c13e8522803f 0xc07b8113057e)) (q (w 0x7c07a80108043 0x354008401f9032 0x27fc1da8a008053 0xd42fc853d103a) (w 0x220c8c59090806f 0xd409085e7006e 0x7400880290bf2 0xc1454011803e)))))) (q (q (q (q (q (w 0x7e0018188803b 0x2722014c0031195 0xc5b840378006 0xee0018cc88073) (w 0x3db201ec00317ad 0xc0e7403f8006 0xae001802a8083 0x1eca021c0031f5d)) (q (w 0xc00340458006 0x11e00180ca800f 0x27a024c00300fd 0xc098404b8006) (w 0x14600180aa809b 0x319a029c0030a31 0xc06f40558006 0x176001811080b7))) (q (q (w 0x7fa02fc0030635 0xc16840658006 0x37fc0aa83688007 0x31744b34067865e) (w 0x19d433b828718c2 0x67c16082bb1f72 0x14d4033824103c2 0x371425a4069865e)) (q (w 0x9046ff8e7d122e 0x67c0d681af03c2 0x19d42af8ec280df 0x1bc15d8fb90042) (w 0x114026832f00d2 0xe94442805105c2 0xb94454880d09e2 0x1e3441580111042)))) (q (q (q (w 0x13cc0044021806a 0x1a6018888080a3 0x14403484f10011 0x4401a878d1042) (w 0x146003881b0042 0x2427680311005 0x2024260807d1002 0x20ac008800500a2)) (q (w 0x8601080350f1a 0x17cc03281691181 0xd4415878d1042 0x34a445c40318042) (w 0x22a4111880d117a 0x443c680210062 0x444114021806a 0x13c400480968063))) (q (q (w 0x2683c882900da 0x18c44d6851f07ad 0x1a3c19782eb0c66 0x9c00b8eb3139a) (w 0x1c88281a90d12 0xb940188009000a 0x328a004c0350042 0x2a5c28f8677050a)) (q (w 0x3f2c19789ad03be 0x1fe200bc68f0352 0x842004c8270012 0x23345d782f7060e) (w 0x241f1402186da 0x101c3468db68013 0x25142af85750da2 0x26004882680a3))))) (q (q (q (q (w 0x3a9a034d0f91521 0x1be15d8677050a 0x26b433b8069103d 0x1417586311f72) (w 0x6a419784c50022 0x41ac0a7406987c6 0x5446040718bea 0x17cc262806900e2)) (q (w 0x179400b8824802b 0xb9400a8005103e 0x17cc41480970012 0x6a40ef806e802b) (w 0x373421d868f0a3e 0x2a4200bc32f175e 0x179477240699dfa 0x20ac40f82e5002e))) (q (q (w 0x140138eb310a2 0x17944594017802a 0x1be450888714f6 0x179c038c24f1041) (w 0x5c17285f500de 0x20aa00ac009002a 0x62c06e401780e6 0x5c018406f896a)) (q (w 0x21f203ac01500e7 0x1a200cc0050032 0x233415d86310cee 0x1a60d4868f175e) (w 0xcd42a4806f13c5 0x4400c80690666 0xb942fa84c5002a 0x5603a868f0012)))) (q (q (q (w 0x1ac82c854904bd 0x5401a85e51106 0x2417285f500ea 0x17cc41484c502d2) (w 0x560028eb88013 0x2064413800902e6 0x19cc87c88568013 0x2c242eb8d93086a)) (q (w 0x660d48625168a 0x152451d90471e1d 0x12741c98cfe80d3 0x2b6c25a8b750cee) (w 0x15c448406f8a92 0x14004803109e2 0x2014061844300eb 0x15a03cc031000a))) (q (q (w 0x1314401886b124e 0x19744be84ae80af 0x1c94232838f0f76 0x1a541da81ad12b2) (w 0x2394637818d0cde 0x189449e832f04a2 0x24402b801700f7 0x2441583a50062)) (q (w 0x110c412801100f2 0x1a3c3f9807480af 0x2e7a03ac0071036 0xbc41c0813b04e6) (w 0xc9c4eb8229134a 0x3f9458b88011be2 0x1403a880b0c4a 0x2402b86530022))))))) (q (q (q (q (q (q (w 0x18202bc443074a 0x94440f81ad00f6 0x141978fe5031a 0x1cc030c0090c4a) (w 0x245403b4075898a 0x114008886d10fa 0x146f88625162e 0x1bc40e40778012)) (q (w 0x37c419a8625127a 0x1314030807500ee 0x209402b83a50012 0xcc1e340578886) (w 0xce82489170962 0x15c0048aeb1049 0x5e018801700c3 0x19c17a83050065))) (q (q (w 0x44002881f201a 0x15c0048255065e 0x5e039801715c2 0xf12019cae11769) (w 0xf1c00080630f6e 0x145c33c82870066 0x1e5c3cf874b06fe 0xda417b8d250462)) (q (w 0x18b42af900d2036 0x2ebc38888cd1562 0x131436286530d12 0xcbc1ab86a70062) (w 0x1a3c02b8dd104aa 0x182000c009002e 0x2092000c0012292 0x44002881f0032)))) (q (q (q (w 0x660048057098a 0x62019c069106d 0x195c7bd406195c2 0x412c31190110caa) (w 0x1a3c8168baf119a 0x196c1058cca80c7 0x2b0c0ea878b0f2a 0x1ab45ba82b90ed6)) (q (w 0xccc48985370252 0x3f4816905900c6 0x21b4003880500d6 0x1a3c2628011000a) (w 0x173402b80170002 0x18400480190b82 0x19e03687f8800f 0x1a3c07e88d10065))) (q (q (w 0x18c199806b20b2 0x184003806700d6 0x131400880190b82 0x4004801700ae) (w 0x1e41480150003 0x4484003401581aa 0x1a00bc68f1ba2 0xaaa00cc81d0bf2)) (q (w 0x20ac3c680c315d6 0x5400388210bce 0x1400480310002 0xcc00b80088067) (w 0x5c5c68476802f 0x6400a80071042 0x20840b680090002 0x400a80070bce))))) (q (q (q (q (w 0x20a400980018032 0x204a00ac0d5000f 0x20b200bc80f004e 0x8e44ce40018002) (w 0x179c12c8019864e 0x17e457488010af6 0x2400a84ef0de2 0x1c01880011a52)) (q (w 0x17e400c897a8067 0x5400380310002 0x6601981210012 0x2df4270867d177d) (w 0x21cc0d482c101ee 0x17e44bd83270032 0x2ba400086f10af6 0x24329803109de))) (q (q (w 0x2600385e7002a 0x17e4405802d1039 0x208c41080011a52 0x1c2f380150022) (w 0x2403840018012 0x179c00a85f90002 0x4ba000c819000e 0xbc400e812701ee)) (q (w 0x1e000804900a6 0x11401f804d001d 0x402e87f90002 0x4656088208013) (w 0x4029805f1035 0x1e0038008802b 0x42004c0351c9a 0x540048035000e)))) (q (q (q (w 0x426c5f7803a800f 0x262c02d84f10096 0x164000801d007e 0x7dc11640098e02) (w 0x46447ff86631706 0x412a804917e6 0x2072008c625000e 0x1e1400388230016)) (q (w 0x2e000802b104a 0x19446040158026 0x5400cc8b9117e 0x243fc400b8016) (w 0x4415804706ae 0x399c1298050802b 0x426c193800f006e 0xfc001805b0096))) (q (q (w 0x3e0008357003a 0x22ec00780471019 0x3e0058001002a 0x242fa822f002d) (w 0x1401382230356 0x1314000804906ae 0x6400780070016 0x444124009801e)) (q (w 0x4c00480010056 0xc240f640099052 0x464464084170d1e 0x1c0008049006a) (w 0xc60388088017 0x2ac422983271cea 0x105c005825501f6 0x12401a91911902)))))) (q (q (q (q (w 0x69a005c0070002 0x1124641849d0a8a 0x229c768800f8e4e 0x4600380010056) (w 0x445d18ccf19b1 0x1e240058c5f003e 0x46443b3876b0ea2 0xd402484171902)) (q (w 0x399a005c0070002 0x400e803f2136 0x16c1938c8d0023 0xd5c3fc80010006) (w 0x3c00340038016 0x423c1ac80208017 0x1e243b5800b1da2 0x317c3b38751003e))) (q (q (w 0x320420b868f03da 0x12401a80032322 0x2a007c0070002 0x7c0078255211e) (w 0x1d9c3b587510f12 0x105c640919118be 0x401a80490006 0x20a40048013000e)) (q (w 0x2c2a004ce510007 0x262c02580110b4a 0x4015801d007e 0x27d429e88ae8017) (w 0xd4024888b115e 0x2400080410bf2 0x1c4c2af81db0006 0x48c27a8d131e3a)))) (q (q (q (w 0xe419381c70ff2 0xd5c06980290086 0xac00380090ca6 0x1c00d80010006) (w 0x2b0a007c0030bf2 0x20741b483272006 0x13bc56a800b0ff2 0x340048255001e)) (q (w 0x1c00e80030bf2 0x13a001c0010092 0xc4104009800a 0x2601280088007) (w 0xc005c1470069 0x8a006c8270be6 0xd43c682550092 0xc0008007001a))) (q (q (w 0x1e3fc806d0007 0x20aa001c0031035 0xbc02a803d1662 0x400e88210006) (w 0x20a2005c00b006a 0x2c004800b02d2 0x2e7288009800a 0xc410802f1055)) (q (w 0x27d440e40018002 0x208c10e85f902be 0x1400580070002 0x2ba441040018012) (w 0x600180090002 0x87a10069 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h58 h59 h64 h79 h92 h114 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3925,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R u116 Z2698 116)⟩,⟨⟨Z179,Z4105,Z179,Z179⟩,(R u57 Z1242 57),Z2048,(R u121 Z2942 121)⟩,⟨Z522,(R u14 Z1512 14),Z2265,Z3304⟩,⟨Z894,(R Z1653 u92 92),Z2425,Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3971 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R Z2803 u117 117)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4130,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1319,(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨Z565,(R Z1547 u78 78),(R u101 Z2311 101),Z3321⟩,⟨Z941,(R u114 Z1752 114),Z2467,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R Z1983 u167 167),Z2841⟩,⟨⟨Z405,Z4166,Z405,Z405⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2168 u122 122),(R Z3209 u122 122)⟩,⟨(R Z615 u92 92),(R Z1579 u15 15),(R u14 Z2344 14),Z3427⟩,⟨Z981,(R Z1787 u33 33),(R u121 (R u114 Z2516 114) 121),Z3816⟩⟩,⟨⟨⟨Z156,Z4056,Z156,Z156⟩,Z1213,Z2021,(R (R Z2882 u52 52) u184 184)⟩,⟨Z489,(R u85 Z1475 85),(R Z2221 u123 123),(R Z3259 u123 123)⟩,⟨(R u14 Z791 14),(R (R Z1627 u28 28) u160 160),Z2383,Z3506⟩,⟨(R Z1036 u92 92),Z1819,Z2639,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),Z1905,Z2769⟩,⟨⟨Z183,Z4112,Z183,Z183⟩,(R Z1256 u17 17),Z2054,Z3052⟩,⟨(R Z534 u15 15),(R u14 Z1516 14),Z2269,Z3308⟩,⟨(R (R Z908 u17 17) u50 50),(R Z1657 u92 92),Z2435,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3978 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R u101 Z1941 101),Z2813⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4137,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2102 121),Z3168⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1554,Z2325,Z3326⟩,⟨Z945,Z1756,Z2474,Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,(R u101 Z1988 101),Z2851⟩,⟨(R u1 Z421 1),(R (R Z1389 u92 92) u123 123),Z2183,Z3227⟩,⟨Z663,Z1586,(R u14 Z2348 14),Z3446⟩,⟨(R Z988 u81 81),Z1798,(R u114 Z2586 114),Z3823⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,Z1218,Z2028,(R u116 Z2903 116)⟩,⟨Z501,(R u85 Z1488 85),Z2252,Z3291⟩,⟨Z795,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2390,Z3522⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u116 (R u114 Z2676 114) 116),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3938,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1111 85),(R u37 Z1910 37),(R u114 Z2791 114)⟩,⟨⟨Z188,Z4117,Z188,Z188⟩,(R u121 Z1274 121),Z2061,(R u57 Z3111 57)⟩,⟨Z546,(R u14 Z1520 14),(R u37 Z2278 37),Z3312⟩,⟨Z923,Z1725,Z2450,Z3644⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u85 Z1159 85),(R u37 Z1960 37),Z2823⟩,⟨⟨Z372,Z4150,Z372,Z372⟩,(R (R Z1340 u92 92) u122 122),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z596,Z1562,(R u14 Z2333 14),Z3352⟩,⟨(R Z957 u17 17),Z1765,Z2482,Z3756⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,Z1197,(R u101 Z1998 101),(R Z2856 u117 117)⟩,⟨(R u65 Z440 65),(R Z1393 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z674 14),(R Z1600 u79 79),Z2361,Z3491⟩,⟨Z1001,Z1809,Z2610,Z3865⟩⟩,⟨⟨⟨Z164,Z4070,Z164,Z164⟩,Z1223,Z2033,(R u57 Z2925 57)⟩,⟨(R Z508 u78 78),Z1500,Z2256,Z3296⟩,⟨Z820,Z1636,(R Z2406 u15 15),Z3546⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 Z2683 116),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3965 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R u114 Z2796 114)⟩,⟨⟨Z286,Z4123,Z286,Z286⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2067 57),(R Z3129 u53 53)⟩,⟨Z558,Z1537,(R u37 Z2290 37),Z3317⟩,⟨(R u114 Z928 114),(R (R Z1737 u33 33) u50 50),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4024,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u37 Z1971 37),(R Z2832 u53 53)⟩,⟨⟨Z401,Z4162,Z401,Z401⟩,Z1358,Z2161,Z3204⟩,⟨Z609,Z1575,Z2340,Z3384⟩,⟨Z968,Z1774,Z2486,Z3774⟩⟩,⟨⟨⟨Z151,Z4050,Z151,Z151⟩,Z1202,Z2011,Z2869⟩,⟨(R u65 Z447 65),(R u21 Z1456 21),Z2207,Z3251⟩,⟨Z777,Z1608,Z2372,Z3500⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1814 u97 97),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3871⟩⟩,⟨⟨⟨Z175,Z4077,Z175,Z175⟩,Z1230,Z2044,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z515,(R u14 Z1506 14),Z2261,Z3300⟩,⟨(R (R Z825 u78 78) u79 79),Z1646,Z2413,Z3560⟩,⟨(R u21 Z1080 21),(R u37 Z1873 37),(R u116 (R u114 Z2687 114) 116),(R (R Z3919 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3928,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),(R u101 Z1891 101),Z2753⟩,⟨⟨Z180,Z4107,Z180,Z180⟩,(R u57 Z1245 57),Z2050,(R u121 Z2943 121)⟩,⟨Z528,Z1513,Z2266,Z3305⟩,⟨Z895,(R Z1654 u92 92),(R Z2430 u79 79),Z3612⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3972 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z2806⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4131,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1320,(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨Z570,(R Z1550 u78 78),(R u101 Z2313 101),Z3322⟩,⟨Z942,Z1753,Z2468,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,(R u101 Z1985 101),Z2842⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,Z1379,(R Z2169 u122 122),(R Z3210 u122 122)⟩,⟨(R Z616 u92 92),Z1580,(R u14 Z2345 14),Z3428⟩,⟨Z982,(R Z1788 u33 33),(R u116 (R u114 Z2579 114) 116),Z3817⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,Z1214,Z2022,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z495,(R u85 Z1481 85),(R Z2222 u123 123),(R Z3260 u123 123)⟩,⟨(R u14 Z792 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2385,Z3517⟩,⟨(R u21 Z1044 21),Z1822,(R Z2646 u123 123),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u37 Z1906 37),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z184,Z4113,Z184,Z184⟩,(R u121 Z1265 121),Z2057,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R Z538 u15 15),(R u14 Z1517 14),Z2270,Z3309⟩,⟨Z920,(R Z1658 u92 92),Z2437,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3979 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z1957,Z2814⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2106 121),Z3178⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1557,Z2329,Z3327⟩,⟨Z946,(R u114 Z1757 114),Z2475,Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R u101 Z1995 101),Z2852⟩,⟨(R (R Z429 u10 10) u137 137),(R (R Z1390 u92 92) u123 123),Z2188,Z3231⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1588,(R u14 Z2349 14),Z3470⟩,⟨Z989,Z1799,(R (R u114 Z2592 114) u122 122),Z3824⟩⟩,⟨⟨⟨Z161,Z4067,Z161,Z161⟩,Z1219,Z2029,Z2909⟩,⟨Z505,(R u85 Z1490 85),Z2253,Z3292⟩,⟨Z796,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2394,Z3524⟩,⟨(R u85 Z1060 85),(R (R Z1841 u52 52) u164 164),(R u116 (R u114 Z2677 114) 116),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3939,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u37 Z1911 37),Z2793⟩,⟨⟨Z190,Z4120,Z190,Z190⟩,(R u121 Z1277 121),Z2062,(R u57 Z3112 57)⟩,⟨Z547,Z1527,(R u37 Z2281 37),Z3314⟩,⟨(R u114 Z924 114),Z1727,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4019,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u37 Z1961 37),Z2824⟩,⟨⟨Z373,Z4151,Z373,Z373⟩,Z1341,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z600,Z1566,Z2335,Z3359⟩,⟨(R Z959 u17 17),Z1770,Z2483,Z3765⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,Z1199,(R u101 Z1999 101),Z2859⟩,⟨(R u65 Z441 65),Z1447,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z681 14),(R Z1603 u79 79),Z2366,Z3495⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1810,Z2613,Z3866⟩⟩,⟨⟨⟨Z172,Z4072,Z172,Z172⟩,Z1225,Z2034,(R u57 Z2926 57)⟩,⟨(R Z510 u78 78),Z1501,Z2258,Z3297⟩,⟨Z821,Z1640,(R Z2408 u15 15),Z3547⟩,⟨Z1076,(R u116 Z1860 116),(R u116 (R u114 Z2684 114) 116),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3966 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u114 Z2797 114)⟩,⟨⟨Z289,Z4124,Z289,Z289⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨(R Z559 u79 79),Z1539,(R Z2299 u173 173),Z3318⟩,⟨(R u114 Z929 114),Z1749,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4025,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u37 Z1972 37),Z2837⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2164 u122 122),(R Z3205 u122 122)⟩,⟨(R Z612 u92 92),(R Z1576 u15 15),Z2341,Z3422⟩,⟨Z970,Z1775,Z2487,Z3810⟩⟩,⟨⟨⟨Z152,Z4053,Z152,Z152⟩,Z1203,Z2016,Z2875⟩,⟨(R u65 Z449 65),(R u21 Z1458 21),(R Z2217 u123 123),Z3252⟩,⟨(R u14 Z788 14),Z1609,(R Z2377 u78 78),Z3501⟩,⟨(R u116 Z1019 116),(R Z1815 u97 97),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨Z176,Z4078,Z176,Z176⟩,Z1231,Z2045,(R u121 Z2939 121)⟩,⟨Z516,Z1507,Z2262,Z3301⟩,⟨(R (R Z826 u78 78) u79 79),Z1647,Z2414,Z3606⟩,⟨(R u21 Z1081 21),(R u37 Z1875 37),(R u116 (R u114 Z2688 114) 116),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3929,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R u101 Z1895 101),Z2767⟩,⟨⟨Z181,Z4110,Z181,Z181⟩,(R u57 Z1248 57),Z2051,(R u121 Z2944 121)⟩,⟨Z532,(R u14 Z1514 14),Z2267,Z3306⟩,⟨Z897,(R Z1655 u92 92),(R Z2432 u79 79),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3974 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u101 Z1939 101),Z2811⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,Z1322,(R u121 Z2096 121),(R Z3155 u117 117)⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1551 u78 78),(R u101 Z2316 101),Z3323⟩,⟨Z943,(R u114 Z1754 114),Z2471,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,(R u101 Z1986 101),Z2849⟩,⟨(R u1 Z417 1),Z1381,Z2170,Z3211⟩,⟨(R Z617 u92 92),Z1583,Z2346,Z3430⟩,⟨(R Z983 u81 81),(R Z1791 u33 33),(R u116 (R u114 Z2580 114) 116),Z3818⟩⟩,⟨⟨⟨Z158,Z4061,Z158,Z158⟩,Z1216,Z2023,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z499,(R u85 Z1482 85),Z2250,(R Z3262 u123 123)⟩,⟨(R u14 Z793 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2387,Z3519⟩,⟨(R u21 Z1046 21),Z1825,(R u116 (R u114 Z2674 114) 116),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u37 Z1907 37),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z185,Z4114,Z185,Z185⟩,(R u121 Z1268 121),Z2059,Z3105⟩,⟨Z541,Z1518,Z2271,Z3310⟩,⟨Z921,Z1712,Z2439,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3980 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z1958,Z2815⟩,⟨⟨Z370,Z4139,Z370,Z370⟩,(R (R Z1338 u92 92) u122 122),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1558,Z2330,Z3328⟩,⟨Z954,(R u114 Z1758 114),Z2476,Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,(R u101 Z1996 101),(R Z2853 u117 117)⟩,⟨(R u65 Z434 65),(R (R Z1391 u92 92) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1592,Z2356,Z3488⟩,⟨Z992,Z1800,Z2594,Z3825⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,Z1220,Z2030,(R u57 Z2923 57)⟩,⟨(R Z506 u78 78),(R u85 Z1493 85),Z2254,Z3293⟩,⟨Z797,Z1634,Z2399,Z3525⟩,⟨(R u85 Z1062 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2679 116),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3963 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1128,(R u37 Z1913 37),Z2794⟩,⟨⟨(R Z270 u5 5),Z4121,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,Z2063,(R u57 Z3117 57)⟩,⟨Z548,Z1530,(R u37 Z2284 37),Z3315⟩,⟨Z926,Z1730,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4022,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R Z2829 u53 53)⟩,⟨⟨(R Z375 u136 136),Z4152,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1352,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3192⟩,⟨Z604,Z1571,(R u14 Z2336 14),Z3372⟩,⟨(R Z962 u17 17),Z1771,Z2484,Z3769⟩⟩,⟨⟨⟨Z149,Z4048,Z149,Z149⟩,Z1200,(R u101 Z2000 101),Z2862⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),Z2198,Z3245⟩,⟨(R u14 Z687 14),(R Z1605 u79 79),Z2367,Z3496⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1811,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨Z173,Z4075,Z173,Z173⟩,Z1226,Z2035,(R u57 Z2927 57)⟩,⟨(R Z511 u78 78),(R u14 Z1503 14),Z2259,Z3298⟩,⟨Z822,Z1641,Z2409,Z3550⟩,⟨(R u21 Z1077 21),(R u116 Z1861 116),(R u116 (R u114 Z2685 114) 116),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3969 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u101 Z1935 101),(R u114 Z2798 114)⟩,⟨⟨Z292,Z4126,Z292,Z292⟩,(R (R (R Z1313 u10 10) u58 58) u154 154),(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨(R Z560 u79 79),Z1541,(R u101 Z2304 101),Z3319⟩,⟨(R Z930 u81 81),(R u114 Z1750 114),Z2462,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u37 Z1973 37),Z2838⟩,⟨⟨Z403,Z4164,Z403,Z403⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2166 u122 122),(R Z3206 u122 122)⟩,⟨Z613,(R Z1577 u15 15),(R u14 Z2342 14),Z3424⟩,⟨Z971,Z1782,Z2488,Z3811⟩⟩,⟨⟨⟨Z154,Z4054,Z154,Z154⟩,Z1205,Z2017,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z455,(R u21 Z1461 21),(R Z2219 u123 123),Z3257⟩,⟨(R u14 Z789 14),Z1614,(R Z2379 u78 78),Z3503⟩,⟨(R u116 Z1025 116),(R Z1817 u97 97),(R u116 Z2626 116),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z177,Z4103,Z177,Z177⟩,Z1235,Z2046,(R u121 Z2940 121)⟩,⟨Z520,(R u14 Z1510 14),Z2263,Z3302⟩,⟨(R (R Z827 u78 78) u79 79),Z1648,Z2416,Z3608⟩,⟨(R u21 Z1082 21),(R u37 Z1879 37),(R u116 (R u114 Z2689 114) 116),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3930,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1106 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2768⟩,⟨⟨Z182,Z4111,Z182,Z182⟩,(R u57 Z1251 57),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z533 u15 15),Z1515,Z2268,Z3307⟩,⟨(R (R Z906 u17 17) u50 50),Z1656,(R Z2434 u79 79),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3977 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u101 Z1940 101),Z2812⟩,⟨⟨Z336,Z4134,Z336,Z336⟩,Z1331,(R u121 Z2100 121),Z3158⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1553,(R u101 Z2322 101),Z3325⟩,⟨Z944,(R u114 Z1755 114),Z2473,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,(R u101 Z1987 101),Z2850⟩,⟨(R u1 Z420 1),Z1384,Z2181,Z3225⟩,⟨(R (R Z644 u5 5) u15 15),Z1584,(R u14 Z2347 14),Z3445⟩,⟨(R Z985 u81 81),Z1796,(R u116 (R u114 Z2583 114) 116),Z3820⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,Z1217,Z2025,(R u116 Z2890 116)⟩,⟨Z500,(R u85 Z1487 85),Z2251,(R Z3263 u123 123)⟩,⟨Z794,(R (R Z1630 u64 64) u160 160),Z2388,Z3521⟩,⟨(R u21 Z1050 21),Z1831,(R u116 (R u114 Z2675 114) 116),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3937,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1110 85),(R u37 Z1908 37),(R u114 Z2790 114)⟩,⟨⟨Z187,Z4115,Z187,Z187⟩,(R u121 Z1271 121),Z2060,(R u57 Z3106 57)⟩,⟨Z542,(R u14 Z1519 14),Z2275,Z3311⟩,⟨(R u114 Z922 114),Z1723,Z2444,Z3642⟩⟩,⟨⟨⟨Z87,Z4017,Z87,Z87⟩,(R u85 Z1158 85),(R u37 Z1959 37),Z2816⟩,⟨⟨Z371,Z4140,Z371,Z371⟩,(R Z1339 u122 122),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z592,Z1560,Z2332,Z3351⟩,⟨Z956,(R Z1760 u97 97),Z2479,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R u101 Z1997 101),(R Z2855 u117 117)⟩,⟨(R u65 Z437 65),(R (R Z1392 u92 92) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1597,Z2358,Z3489⟩,⟨Z995,Z1808,Z2606,Z3854⟩⟩,⟨⟨⟨Z163,Z4069,Z163,Z163⟩,Z1222,Z2031,(R u57 Z2924 57)⟩,⟨(R Z507 u78 78),Z1496,Z2255,Z3294⟩,⟨(R Z802 u15 15),Z1635,(R Z2404 u15 15),Z3545⟩,⟨(R u85 Z1066 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 Z2680 116),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3964 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u101 Z1932 101),Z2795⟩,⟨⟨Z285,Z4122,Z285,Z285⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2064,(R u57 Z3118 57)⟩,⟨Z554,Z1533,(R u37 Z2287 37),Z3316⟩,⟨(R u114 Z927 114),(R (R Z1735 u33 33) u50 50),(R (R Z2459 u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4023,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R Z2830 u53 53)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1355,Z2150,Z3200⟩,⟨Z606,(R Z1574 u15 15),(R u14 Z2339 14),Z3375⟩,⟨Z967,Z1773,Z2485,Z3773⟩⟩,⟨⟨⟨Z150,Z4049,Z150,Z150⟩,Z1201,Z2009,Z2863⟩,⟨(R u65 Z446 65),(R u21 Z1452 21),Z2203,Z3247⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1606,Z2369,Z3498⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1812 u97 97),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3870⟩⟩,⟨⟨⟨Z174,Z4076,Z174,Z174⟩,Z1228,Z2042,(R u57 Z2928 57)⟩,⟨Z512,Z1504,Z2260,Z3299⟩,⟨Z823,Z1642,Z2411,Z3557⟩,⟨(R u21 Z1078 21),Z1866,(R u116 (R u114 Z2686 114) 116),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3970 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z2799⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4129,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨(R Z564 u79 79),Z1544,(R u101 Z2310 101),Z3320⟩,⟨Z936,Z1751,Z2465,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R u37 Z1974 37),Z2840⟩,⟨⟨Z404,Z4165,Z404,Z404⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2167 u122 122),(R Z3207 u122 122)⟩,⟨(R Z614 u92 92),(R Z1578 u15 15),Z2343,Z3425⟩,⟨Z980,Z1785,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3813⟩⟩,⟨⟨⟨Z155,Z4055,Z155,Z155⟩,Z1206,Z2019,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z488,(R u21 Z1462 21),(R Z2220 u123 123),(R Z3258 u123 123)⟩,⟨(R u14 Z790 14),Z1620,Z2382,Z3505⟩,⟨(R u116 Z1031 116),Z1818,(R u116 Z2630 116),Z3900⟩⟩,⟨⟨⟨Z178,Z4104,Z178,Z178⟩,(R u57 Z1239 57),Z2047,(R u121 Z2941 121)⟩,⟨Z521,Z1511,Z2264,Z3303⟩,⟨Z883,Z1652,Z2420,Z3610⟩,⟨(R u21 Z1083 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u116 Z2692 116),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
