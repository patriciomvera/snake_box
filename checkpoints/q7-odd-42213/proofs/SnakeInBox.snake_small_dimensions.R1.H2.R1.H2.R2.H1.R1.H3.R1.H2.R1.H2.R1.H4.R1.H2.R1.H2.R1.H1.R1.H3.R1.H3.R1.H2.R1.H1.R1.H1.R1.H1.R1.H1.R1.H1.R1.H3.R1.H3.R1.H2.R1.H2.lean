import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2608124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (lf 4094009357) (lf 15906513101) (lf 62129453998121)) (node (node (lf 92919001391241) (lf 1966192) (lf 92919001391241) (lf 92919001391241)) (lf 12550856883) (lf 14430150867) (lf 1153054011731837104)) (node (node (lf 10256777044238822162438) (lf 136355548954736) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 4094124061) (lf 6241869907) (lf 140204578824383)) (node (lf 11342749829) (lf 954875284611965060) (lf 140202833862875) (lf 3195179))) (node (node (node (lf 10000343173) (lf 85771570872336) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 6375989263) (lf 16980484301)) (node (node (lf 113261375774854) (lf 109963242962996) (lf 113261375774854) (lf 113261375774854)) (lf 103915996881045) (lf 117112149942421) (lf 1859763)) (node (lf 1253513) (lf 139100906021045) (lf 68725718605909) (lf 141303956250849)) (node (lf 10847144907794660253702) (lf 127008023060679) (lf 53332622835744) (lf 3211583))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 53331750395977) (lf 13503584177088541343790)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 12282405033) (lf 14967038151) (lf 17114816699)) (node (lf 103914386137229) (lf 69823216705591) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 22542605918217) (lf 44535120453641) (lf 15906414757) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 116558702215196) (lf 13745036271621) (lf 13745036271621)) (lf 132503030849681) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 99516339626117) (lf 139652204838996) (lf 99516339626117) (lf 99516339626117)) (lf 4094124083) (lf 15101239449) (lf 139104127525053)) (node (lf 6509830169) (lf 4161142816) (lf 139103053652125) (lf 3326235)) (node (lf 792726454291169416) (lf 745551) (lf 495453140528185382) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 15906611405) (lf 68727060930637)) (node (node (lf 7379454317793297612932) (lf 98967321215016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1482805) (lf 14430134419) (lf 1153054011597390000)) (node (node (lf 819738705199775878) (lf 139654620758136) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094074925) (lf 14967087323) (lf 1153061709118423230)) (node (lf 810742502202318980) (lf 56630687899719) (lf 140202699612375) (lf 3326251))) (node (node (node (lf 11074117765) (lf 100065222246416) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 14966989007) (lf 1135039063399170220)) (node (node (lf 114910844559501) (lf 126455917625396) (lf 114910844559501) (lf 114910844559501)) (lf 34638307680279) (lf 121510330671253) (lf 2105593)) (node (lf 1270064576834273307) (lf 139100905971869) (lf 68725987057749) (lf 1157564758855909600)) (node (lf 127005338443943) (lf 118211393151111) (lf 17248821471) (lf 3350935))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 3288719377) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (lf 16711606441) (lf 15101255893) (lf 68727731888189)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 123709890977949) (lf 3293449)) (node (lf 216195324652584968) (lf 468418346611163204) (lf 129757540286628) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 131951865233436) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 132506252353737) (lf 508967238281003088)) (node (node (lf 7822230218758660702340) (lf 136353804124246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4501284810151336230938) (lf 16711950537) (lf 1139548160517701820)) (node (lf 123705863938201) (lf 42336097181701) (lf 1826911) (lf 3178789)) (node (lf 163831125229612) (lf 1794255) (lf 130857387704486) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 1695823) (lf 1639371844329504812)) (node (node (lf 112710479126669) (lf 117659019165736) (lf 112710479126669) (lf 112710479126669)) (lf 3557179428) (lf 51132995625029) (lf 811091)) (node (lf 17593863946248) (lf 8389107757) (lf 14967070875) (lf 141304359002353)) (node (lf 56628003282983) (lf 56630151012359) (lf 1144037465621446862) (lf 3309873))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 13893165199) (lf 62129856897071)) (node (node (lf 7674638256168252850316) (lf 139650057355316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34088551858198) (lf 47834326425623) (lf 8389615675)) (node (lf 119859250946194) (lf 1135011022429913244) (lf 68725987057693) (lf 3195139)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 15101304993) (lf 3260741))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 3288702993) (lf 101553310987325458780586000) (lf 140203773452495)) (node (node (lf 86321931657363) (lf 138551887888456) (lf 86321931657363) (lf 86321931657363)) (lf 16711590041) (lf 15101255881) (lf 68727664771132)) (node (lf 1318945) (lf 139650796011694) (lf 139103322218709) (lf 3227927)) (node (lf 468400752277356552) (lf 468418346611146760) (lf 57731273252903) (lf 3293521))) (node (node (node (lf 79790579942186610048679940) (lf 1376296) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959857203) (lf 8855446076609906966728) (lf 508967238012370992)) (node (node (lf 30238247673863) (lf 131956428636256) (lf 30238247673863) (lf 30238247673863)) (lf 12819325107) (lf 1117015867253227720) (lf 69826438225983)) (node (lf 29140078370853) (lf 1459208065542299652) (lf 69825498701911) (lf 3326245)) (node (lf 12483674284) (lf 6241787981) (lf 66528037642343) (lf 3228003)))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488437388) (lf 6375989319) (lf 16175177901)) (node (node (lf 918828892453707908) (lf 136350717116456) (lf 918828892453707908) (lf 918828892453707908)) (lf 99517816152213) (lf 6174711876) (lf 2056419)) (node (lf 2147688456) (lf 68723570810909) (lf 1810525) (lf 141304358904033)) (node (lf 56628540203047) (lf 12027736550504854511622) (lf 53332689952801) (lf 3309875))) (node (node (node (lf 2617319431) (lf 139647641436176) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 1712209) (lf 69826438291535)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 12282388647) (lf 47834259308566) (lf 17114833147)) (node (lf 270233571774644236) (lf 8523341883) (lf 68725718491165) (lf 3260675)) (node (lf 1035923583082487942) (lf 44535120453701) (lf 1859683) (lf 3211591))) (node (node (node (lf 13745036271623) (lf 92369446043676) (lf 13745036271623) (lf 13745036271623)) (lf 7583703057) (lf 132505178595529) (lf 1080995317645164718)) (node (node (lf 86321931657349) (lf 126458065109076) (lf 86321931657349) (lf 86321931657349)) (lf 136351657132184) (lf 14430052505) (lf 139105067180221)) (node (lf 53328528777233) (lf 4094042145) (lf 139103322218653) (lf 3162395)) (node (lf 11342766217) (lf 14027399365) (lf 61029808136231) (lf 3244381))) (node (node (node (lf 110510650499207) (lf 1736788) (lf 110510650499207) (lf 110510650499207)) (lf 11289668611578937106450) (lf 5704933395) (lf 132507192107185)) (node (node (lf 47832446984199) (lf 131956831289446) (lf 47832446984199) (lf 47832446984199)) (lf 16845856923) (lf 1117015867253129368) (lf 69826371108926)) (node (lf 1315079681447600132) (lf 13490495621) (lf 12913153249393756520526) (lf 3260711)) (node (lf 7315267629) (lf 7315628109) (lf 66527500754985) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (lf 7315365933) (lf 14832738501) (lf 66527500509225)) (node (node (lf 110511187435657) (lf 2031736) (lf 110511187435657) (lf 110511187435657)) (lf 12282388627) (lf 14698586323) (lf 1085498367919390896)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 8389107771) (lf 8255152219) (lf 140203773386943)) (node (lf 12148121765) (lf 1630279) (lf 123710025162959) (lf 3244331))) (node (node (node (lf 11074084997) (lf 1179664) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 7449731087) (lf 16980484269)) (node (node (lf 44532435656713) (lf 116560312827956) (lf 44532435656713) (lf 44532435656713)) (lf 846776247694688404) (lf 14832804037) (lf 1728691)) (node (lf 1269787) (lf 139100906021021) (lf 51133398294557) (lf 1157564759124410608)) (node (lf 10847144912192706764806) (lf 118210990497927) (lf 53332488618016) (lf 3277119))) (node (node (node (lf 9597689991) (lf 100065759117336) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 62127843418185) (lf 13503584176538181550126)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (lf 12282405017) (lf 14430036119) (lf 16846119099)) (node (lf 121506572181645) (lf 69823216672815) (lf 105181121517887267174711324) (lf 3178761)) (node (lf 57727112241189) (lf 57729796874309) (lf 15839543492) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 97318390276241) (lf 114912724066449) (lf 62129856946225)) (node (node (lf 117108525670533) (lf 123159664394326) (lf 117108525670533) (lf 117108525670533)) (lf 8254890043) (lf 16711852233) (lf 1153060609606910172)) (node (lf 6509830161) (lf 4026925088) (lf 9298167940976811344076) (lf 3211553)) (node (lf 385069) (lf 181425459019852) (lf 127008828350631) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 11879686285) (lf 14832738445) (lf 68727060930605)) (node (node (lf 9887797121270329483268) (lf 100066832859176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834789) (lf 14698569875) (lf 1007715)) (node (node (lf 963853893275631750) (lf 139654889193596) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094074909) (lf 14832853203) (lf 1153061708313116862)) (node (lf 1368103) (lf 47833655336967) (lf 140202699579599) (lf 3178801))) (node (node (node (lf 13221601413) (lf 109960827043856) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 16040730831) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 131953475846196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 990909030104334484) (lf 2056315)) (node (lf 1270064576834265106) (lf 139100905906333) (lf 53332555767837) (lf 1157563659344281824)) (node (lf 127005875314855) (lf 127007486173319) (lf 15101321377) (lf 3178821))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 7583703087) (lf 53331750363153) (lf 140203907735759)) (node (node (lf 12013756563) (lf 126457259802696) (lf 12013756563) (lf 12013756563)) (lf 16711606425) (lf 14430150857) (lf 68726792364093)) (node (lf 8117414157133615939724) (lf 105015844192430) (lf 139103053766869) (lf 3326217)) (node (lf 468400752277372964) (lf 3837283095438648967176) (lf 15839297700) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (lf 1080961229026328744) (lf 123709085524113) (lf 508967238281003056)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 15101141145) (lf 1153060608667254972)) (node (lf 123705863938193) (lf 46734143692805) (lf 53332690034775) (lf 3195173)) (node (lf 1433773) (lf 14631420108) (lf 127008761233574) (lf 3342687)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (lf 15906218149) (lf 5436465223) (lf 1639378441399271468)) (node (node (lf 112710479093893) (lf 123156577386536) (lf 112710479093893) (lf 112710479093893)) (lf 4026966052) (lf 50583239802948) (lf 811059)) (node (lf 2147688470) (lf 8389107741) (lf 14698569883) (lf 141304359002337)) (node (lf 30239321546759) (lf 56630687883271) (lf 1843297) (lf 3326257))) (node (node (node (lf 7231862348606289805445) (lf 126453501706256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 16040845519) (lf 69826572574799)) (node (node (lf 7674638256168252850312) (lf 109963377180726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239925518358) (lf 52232641372183) (lf 8523833435)) (node (lf 1286173) (lf 1135011022027194524) (lf 68725718556749) (lf 3219847)) (node (lf 127005338427527) (lf 1035945575462789254) (lf 17248821457) (lf 3293509))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 7583703085) (lf 101553901283135817486237712) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 139651399532616) (lf 99516339626131) (lf 99516339626131)) (lf 16711491737) (lf 16711950551) (lf 68726725247036)) (node (lf 2214830105) (lf 4228358193) (lf 123709890928797) (lf 3277079)) (node (lf 97318121824421) (lf 114912455614661) (lf 61029808365639) (lf 3277139))) (node (node (node (lf 79791760533807327459983364) (lf 1474612) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3557187603) (lf 1728595) (lf 508966138500743216)) (node (node (lf 47830433718279) (lf 136354475212896) (lf 47830433718279) (lf 47830433718279)) (lf 12819325083) (lf 1008923978503880856) (lf 69827176546398)) (node (lf 29139809902597) (lf 1459212463857246212) (lf 69825498701903) (lf 3162407)) (node (lf 1417261) (lf 7315529805) (lf 62129454243913) (lf 3309923)))) (node (node (node (node (lf 4630814725) (lf 3277179) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 7449731143) (lf 139104396091597)) (node (node (lf 96216999387271) (lf 138549740404776) (lf 96216999387271) (lf 96216999387271)) (lf 12685058213) (lf 14832804051) (lf 2056403)) (node (lf 1253527) (lf 68723570745373) (lf 53332555817045) (lf 141304224751857)) (node (lf 56628003266567) (lf 118211393167559) (lf 53332555735073) (lf 3326259))) (node (node (node (lf 4764803079) (lf 85772107743256) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 53331750412361) (lf 69826438291503)) (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 12819292327) (lf 51682885550102) (lf 16980599003)) (node (lf 414364153013288972) (lf 4228309039) (lf 105181121531399715726983244) (lf 3293443)) (node (lf 1035927981531652230) (lf 57729259987013) (lf 23757373539) (lf 3227975))) (node (node (node (lf 22541666164743) (lf 98966515908636) (lf 22541666164743) (lf 22541666164743)) (lf 91882494582086001678942224) (lf 132506252353743) (lf 1144046262788145326)) (node (node (lf 99516339658901) (lf 131955623329876) (lf 99516339658901) (lf 99516339658901)) (lf 136351657033880) (lf 16711868569) (lf 141304224653533)) (node (lf 6509830173) (lf 34088887386144) (lf 139103053717709) (lf 3244315)) (node (lf 11879653541) (lf 936859236700815496) (lf 495453140528414790) (lf 3277149))) (node (node (node (lf 110512261111943) (lf 1753174) (lf 110512261111943) (lf 110512261111943)) (lf 12282405043) (lf 6107619411) (lf 132507191877809)) (node (node (lf 10256632912558071889926) (lf 136354877866086) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 9224227824150620029082) (lf 1117015867118911640) (lf 141304358887647)) (node (lf 99517413531813) (lf 14295867589) (lf 12913288357932669026382) (lf 3309863)) (node (lf 4094009381) (lf 3984911095072614285324) (lf 57731273269289) (lf 3228009))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (lf 7315234829) (lf 15906480325) (lf 13282160193960348811304)) (node (node (lf 110512261177481) (lf 2064508) (lf 110512261177481) (lf 110512261177481)) (lf 12550824083) (lf 14295916691) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 139654083887216) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504349) (lf 6376087635) (lf 1153061709118554334)) (node (lf 11611185285) (lf 47834058006599) (lf 140202833862871) (lf 3260715))) (node (node (node (lf 13221568645) (lf 92368640737296) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 4058707078566841466894) (lf 15906480301)) (node (node (lf 44533509398537) (lf 117659824472116) (lf 44533509398537) (lf 44533509398537)) (lf 1499191) (lf 14832803989) (lf 137454121795762)) (node (lf 1270046982634954770) (lf 103915996946589) (lf 68725718605853) (lf 1157564759124410592)) (node (lf 10847144912193109417990) (lf 127007083520135) (lf 15101321437) (lf 3309887))) (node (node (node (lf 10134560903) (lf 109961363914776) (lf 10134560903) (lf 10134560903)) (lf 3288719401) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 16711606453) (lf 118211661586583) (lf 1144052860663316666)) (node (lf 6936696433977169445004) (lf 11732696719070832541742) (lf 105181121531399715324264476) (lf 3211529)) (node (lf 26940786663433) (lf 44535120437257) (lf 15839543460) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 123155772080156) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833321) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 117110136348821) (lf 126458199326806) (lf 117110136348821) (lf 117110136348821)) (lf 4228341811) (lf 14295834777) (lf 1153060609606910140)) (node (lf 10625756950164750401552) (lf 1613893) (lf 8265136760400524181660) (lf 3293473)) (node (lf 483373) (lf 1695949) (lf 131407143297191) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 15906480269) (lf 62129722466349)) (node (node (lf 86321394720901) (lf 109962437656616) (lf 86321394720901) (lf 86321394720901)) (lf 32988906012708) (lf 981902380739747986) (lf 1007699)) (node (lf 1253401) (lf 8389107765) (lf 14832853147) (lf 1148555359906676926)) (node (lf 30239724216359) (lf 56629748359175) (lf 1008928926708973774) (lf 3211569))) (node (node (node (lf 11074183301) (lf 116557896908816) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 14966972615) (lf 69826572574823)) (node (node (lf 7674566190327676371080) (lf 136351522422836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307581975) (lf 1761367) (lf 8523849851)) (node (lf 120407060603027) (lf 851282596235411612) (lf 68725987057741) (lf 3162371)) (node (lf 127004935774343) (lf 127008023044231) (lf 15101305041) (lf 3195205))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 3288703017) (lf 62127843385361) (lf 140203907735727)) (node (node (lf 14161240211) (lf 131954818023496) (lf 14161240211) (lf 14161240211)) (lf 12148088985) (lf 16711868629) (lf 68727664902236)) (node (lf 8117414155484147122316) (lf 139650796044470) (lf 121510733455517) (lf 3244301)) (node (lf 468396903785332744) (lf 468414498119122952) (lf 1892455) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 138548935098396) (lf 40134926016521) (lf 40134926016521)) (lf 1466419) (lf 132505178546321) (lf 4169459615997977296944)) (node (node (lf 30238247673875) (lf 139652339056726) (lf 30238247673875) (lf 30238247673875)) (lf 12685107355) (lf 16711950489) (lf 2089087)) (node (lf 123705863905425) (lf 46734412128261) (lf 69825498701915) (lf 3227941)) (node (lf 1532077) (lf 1679437) (lf 130857387475110) (lf 3162467)))) (node (node (node (node (lf 2483101701) (lf 3162491) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 6376005711) (lf 16980517101)) (node (node (lf 112711552966797) (lf 126455112319016) (lf 112711552966797) (lf 112711552966797)) (lf 12685058227) (lf 6174711890) (lf 679987)) (node (lf 1677901832) (lf 33538661785629) (lf 16846119067) (lf 141304358969585)) (node (lf 56628540153895) (lf 12027664488512367419398) (lf 53332690051153) (lf 3227955))) (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 16040714383) (lf 69826572574767)) (node (node (lf 7674638256168252833928) (lf 116560447045686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551759894) (lf 51682885648454) (lf 8523833403)) (node (lf 51131384569883) (lf 1564735) (lf 51132995575837) (lf 3227907)) (node (lf 127005875298439) (lf 1035945575865442438) (lf 15101206689) (lf 3342661))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 101553901350691461298487312) (lf 131407143362735)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 100067639099544) (lf 15101255833) (lf 141304224768237)) (node (lf 53328528777241) (lf 4228358177) (lf 139103322218701) (lf 3293463)) (node (lf 11342766245) (lf 13490512069) (lf 61029808365607) (lf 3178845))) (node (node (node (lf 79791760605864921497911300) (lf 1490998) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959873587) (lf 5839167571) (lf 141303419363565)) (node (node (lf 47832447000599) (lf 138553498501216) (lf 47832447000599) (lf 47832447000599)) (lf 16845889723) (lf 1117015867253227672) (lf 69827176546366)) (node (lf 29140078338053) (lf 13758963909) (lf 69825364451415) (lf 3211559)) (node (lf 3288703013) (lf 6241755205) (lf 62129454243881) (lf 3342691)))) (node (node (node (node (lf 306264566675865605) (lf 3309947) (lf 306264566675865605) (lf 306264566675865605)) (lf 3288719399) (lf 5302181903) (lf 139104396091565)) (node (node (lf 113809185431687) (lf 139649252048936) (lf 113809185431687) (lf 113809185431687)) (lf 12685058197) (lf 14295916741) (lf 2056371)) (node (lf 1253525) (lf 95509714816837451367415836) (lf 68725987057755) (lf 141304224751841)) (node (lf 56628540137479) (lf 127007486189767) (lf 53332622934096) (lf 3277117))) (node (node (node (lf 2617434119) (lf 1245208) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 62127843434569) (lf 69826438094895)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 12282290327) (lf 14967038163) (lf 16980598971)) (node (lf 86322065875085) (lf 8523341879) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 1384489) (lf 40136939708425) (lf 1892579) (lf 3293511))) (node (node (node (lf 40133852209159) (lf 100066027552796) (lf 40133852209159) (lf 40133852209159)) (lf 97318524493969) (lf 123709085573265) (lf 1144045712428351662)) (node (node (lf 117108525703317) (lf 136353669906516) (lf 117108525703317) (lf 117108525703317)) (lf 136351522816152) (lf 15101239497) (lf 141304224653501)) (node (lf 2214797329) (lf 4161241136) (lf 121510330736797) (lf 3277083)) (node (lf 97318121808009) (lf 647245) (lf 495453140528414758) (lf 3293533))) (node (node (node (lf 84122371432581) (lf 1835104) (lf 84122371432581) (lf 84122371432581)) (lf 12550840499) (lf 5839151123) (lf 141303419347153)) (node (node (lf 10256777027746147745798) (lf 138553901154406) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1548349) (lf 1794139) (lf 141304358887615)) (node (lf 11611218085) (lf 13758931077) (lf 12913288357382577635406) (lf 3326247)) (node (lf 3020201997) (lf 14027432133) (lf 66528037642313) (lf 3178861))))) (node (node (node (node (node (lf 141838207991812) (lf 3342701) (lf 141838207991812) (lf 141838207991812)) (lf 11879686309) (lf 13758931085) (lf 1941613)) (node (node (lf 110512261243017) (lf 2080894) (lf 110512261243017) (lf 110512261243017)) (lf 837769598330101906) (lf 14698602707) (lf 1153054011731607728)) (node (node (lf 118209782145159) (lf 138555109113976) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860085) (lf 4501428942933745877018) (lf 1153061709118554302)) (node (lf 12148056197) (lf 56630151028807) (lf 140202833862863) (lf 3309867))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 14027448519) (lf 139104127393965)) (node (node (lf 2951695242168969052168) (lf 123157382692916) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 34638307680295) (lf 14295802005) (lf 2039929)) (node (lf 1270064574820999186) (lf 139100905971885) (lf 53332555767885) (lf 1157564759124345056)) (node (lf 100617059377319) (lf 127008023109831) (lf 15101321425) (lf 3326271))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 53331750395921) (lf 132507192058063)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 12282306713) (lf 999917328870719638) (lf 2072701)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 139103322218715) (lf 3227913)) (node (lf 26940786647049) (lf 57729259970569) (lf 15168209060) (lf 3260747))) (node (node (node (lf 40134925950981) (lf 126454307012636) (lf 40134925950981) (lf 40134925950981)) (lf 132503030833297) (lf 123709085556881) (lf 62129722499121)) (node (node (lf 117110136283269) (lf 131955757547606) (lf 117110136283269) (lf 117110136283269)) (lf 4228341787) (lf 16711852185) (lf 1153060609606779068)) (node (lf 88521223381137) (lf 46734412161093) (lf 9298154428528259072156) (lf 3326241)) (node (lf 483375) (lf 1794253) (lf 130857387704518) (lf 3293535)))) (node (node (node (node (lf 9798992004) (lf 3309935) (lf 9798992004) (lf 9798992004)) (lf 12684992677) (lf 8707854109071898083468) (lf 1639378441600868396)) (node (node (lf 95118293082253) (lf 116559507521576) (lf 95118293082253) (lf 95118293082253)) (lf 4026966066) (lf 1744981) (lf 1007667)) (node (lf 18143619768329) (lf 4094009373) (lf 14967070931) (lf 141304359002361)) (node (lf 25841275035655) (lf 56630687948871) (lf 1144037465621479638) (lf 3244337))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 16040714439) (lf 62129856897103)) (node (node (lf 7674638247921714299016) (lf 138550545711156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34088551858214) (lf 52232641470535) (lf 8389615707)) (node (lf 120409073885339) (lf 1135011022429913260) (lf 53332555702301) (lf 3187075)) (node (lf 100617059360903) (lf 963883583378350214) (lf 17248821469) (lf 3227973))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 62125695672361) (lf 62128917192721) (lf 132507191861423)) (node (node (lf 7748434236364146507923) (lf 136352864600136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711590057) (lf 14430150809) (lf 68727664902204)) (node (lf 8117414157133615890572) (lf 139650796044462) (lf 139103053766813) (lf 3211543)) (node (lf 468400752277372936) (lf 468418346611163144) (lf 61029942616135) (lf 3211601))) (node (node (node (lf 40134926082057) (lf 139648446742556) (lf 40134926082057) (lf 40134926082057)) (lf 3691421747) (lf 132506252353681) (lf 508967238280806448)) (node (node (lf 47830433718291) (lf 126458870415456) (lf 47830433718291) (lf 47830433718291)) (lf 16845873339) (lf 16711753881) (lf 69827243532351)) (node (lf 1351717) (lf 1459212463857270853) (lf 53332690001999) (lf 3309861)) (node (lf 1532079) (lf 5436448837) (lf 1071983720075411622) (lf 3195235)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 7449747535) (lf 16175177933)) (node (node (lf 918828891648401540) (lf 131952670539816) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170917) (lf 5704925252) (lf 67076786634802)) (node (lf 17593863946248) (lf 68723570810925) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 56627600613383) (lf 12027736546106405347334) (lf 53332690051105) (lf 3277107))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 8781650092566125265038) (lf 62129856700463)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 12819292339) (lf 51682885648406) (lf 13946306041455445753914)) (node (lf 51131384602653) (lf 4228341815) (lf 68725718556701) (lf 3252619)) (node (lf 819750800968704134) (lf 1646665) (lf 9445746397716005126304) (lf 3162439))) (node (node (node (lf 1122313) (lf 1277980) (lf 1122313) (lf 1122313)) (lf 7583703081) (lf 101553901350691461298454544) (lf 140203773255855)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (lf 136351657132200) (lf 16711868617) (lf 139105067180253)) (node (lf 2214830097) (lf 4228259873) (lf 123709890863261) (lf 3326231)) (node (lf 11879653543) (lf 14027399367) (lf 56631493189671) (lf 3195229))) (node (node (node (lf 92918464454791) (lf 1638472) (lf 92918464454791) (lf 92918464454791)) (lf 3691405331) (lf 6107603027) (lf 132507192107217)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 12550824091) (lf 1117010369560772760) (lf 69827176415294)) (node (lf 1315075283132653572) (lf 14295834821) (lf 69825364418639) (lf 3227943)) (node (lf 4094042157) (lf 7315497029) (lf 66527500755017) (lf 3178857)))) (node (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 7449862223) (lf 132507057627309)) (node (node (lf 113811198713999) (lf 100067638165556) (lf 113811198713999) (lf 113811198713999)) (lf 12148056213) (lf 14295916693) (lf 1859795)) (node (lf 1319065) (lf 103916399665309) (lf 53332555816989) (lf 141304224686305)) (node (lf 10846928735012546469894) (lf 113812943986823) (lf 53332622934048) (lf 3162431))) (node (node (node (lf 4764917767) (lf 92369177608216) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 62128917192783) (lf 13503521126143398363182)) (node (node (lf 369322658980085779) (lf 136351656640566) (lf 369322658980085779) (lf 369322658980085779)) (lf 855784546461073558) (lf 14430134471) (lf 17114816731)) (node (lf 103914654638221) (lf 8523341871) (lf 105181121531399715726983196) (lf 3326211)) (node (lf 26940786663461) (lf 57729796874311) (lf 15906660517) (lf 3342663))) (node (node (node (lf 40134925950983) (lf 109961632350236) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849705) (lf 132505178595473) (lf 1974385)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (lf 4228358203) (lf 16711950549) (lf 141304224522429)) (node (lf 53328528744465) (lf 4161241120) (lf 139103053717661) (lf 3293467)) (node (lf 11342749833) (lf 745549) (lf 468430992672604198) (lf 3342685))) (node (node (node (lf 110512261111941) (lf 1884262) (lf 110512261111941) (lf 110512261111941)) (lf 12148170899) (lf 12470404365078758055954) (lf 1153054011731837136)) (node (node (lf 10256777044238889312262) (lf 139653412798566) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 4094124085) (lf 6376104027) (lf 140204578824415)) (node (lf 12148088997) (lf 14295801989) (lf 123710025195735) (lf 3162411)) (node (lf 7315234853) (lf 14832771277) (lf 66528037642281) (lf 3195245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12d2486c3890969 0x22f2487c38f0ade 0x1bda488c8bb0be2 0x11d425b49138d5a) (w 0x1b343468492922b 0x246634686f6922f 0xaca48dc26f051d 0x12ea48ec5df0d26)) (q (w 0x18c003491f8712 0x634157492180b6 0x1e0c0bb81e90686 0x1cd439787370ed2) (w 0x17a2491c0070e5a 0x3d408949258d42 0x24a631686f4924f 0x1a8c250817f0545))) (q (q (w 0x24b634d87049257 0x1aec497c6150dc5 0x53c17681309263 0x1a3c1584933828e) (w 0x24de34a84b6926b 0x1b8a49cc26f0561 0x11d424a493b8d72 0x24fe185828e927b)) (q (w 0xaec0dd49418d2a 0x20343bc4943846e 0x2516387893a8ef3 0x251e4558615115d) (w 0x22b445084e31145 0x139c27788c49293 0x233c27288dc9297 0x138c423494b9296)))) (q (q (q (w 0x252e4a58851108a 0x226c4a6c6151275 0x1f0a4a7c897113a 0x203440149519032) (w 0x254e35c86e69007 0x238a4aac5f10ce1 0x231a4abc8c909b2 0x255e4ab84d509d6)) (q (w 0x12d44acc68d0de5 0x234c27588f692b7 0x257e35c86e492bb 0x254a4b0c33d0ded) (w 0x1d3c07d49638e26 0x36e06d887292cb 0xaba4b3c74f01f9 0xa42112c229044a))) (q (q (w 0x181c374496984de 0x1bcc1a2496b8a32 0x1baa4b6c68f04e2 0x1cf43aa496f8c2a) (w 0x22c406f88e08e7b 0x1e1c3f487c88eab 0x3a4b8c1e907c6 0x19340f840c38186)) (q (w 0x25d606b800e92e7 0x107620e842312b5 0x108e28c82fd0dcd 0x1e260f487410f11) (w 0x1b9a4adc9190969 0x1af40f849778652 0x25ee19a836092f3 0x227a3a8c8130ea1))))) (q (q (q (q (w 0x222a4bec889058e 0x25f4166897f8586 0x1d5e3a0875692fb 0x81c0f8498181f6) (w 0x158430d86ea9307 0x261e141800e930b 0x214a4c4c34703e1 0x181c375498b8a52)) (q (w 0x263e23a8496931b 0x19fa4c8c6b30ded 0x1aec28b49938c2a 0x265e30a8680932b) (w 0x125a4ccc54f07d5 0x1e1c0f4499b8d2a 0x26762ac89768f0f 0x145a32ec42f0cb9))) (q (q (w 0x1a224cfc48b025a 0x12da4d0c61d04ca 0xe7446349a39232 0xc6436849a5874e) (w 0x39c4ba49a78a62 0x25d61bd83ea81cf 0xcf44d4c25706c1 0x26b630385c49357)) (q (w 0x170a4d7c6ad0da1 0x100623883fd0802 0x26c642082c51085 0x26c416582d1113d) (w 0x26ce19e83609363 0x3a4dac33d055d 0x26ba068c0d901a2 0xddc2e349b7861a)))) (q (q (q (w 0x26ee24183ea9373 0xa3a4dec6c30d49 0xae416a49bf8d2a 0x270e0f786c49383) (w 0x27161f189511011 0x272619f89c78c7e 0x26d44e5c68f12c1 0x1c124e7c571139b)) (q (w 0x1b440f49d18d72 0x2756409873493a7 0x170a4ebc0070f06 0x1eac1b949d986ca) (w 0x276e1f187c10e5e 0x170c2e382130c51 0xc8419381f093bb 0x1c4ea87c493bf))) (q (q (w 0x6c0e649d587c6 0x1cc4399896493c3 0x9bc1464733800e 0x27962b884b493c7) (w 0x170a4f3c6070b85 0x18842e249e98c42 0xa1435e86a493d7 0x5f400781f113db)) (q (w 0x18842e185c506fa 0x27c613782ae93df 0x7c24f9c0910159 0x2662191c3230656) (w 0x8e405049998ac2 0x1cfe3a0873e93eb 0x1a923a0c27f019d 0x7b439382870d7e)))))) (q (q (q (q (q (w 0x121c1c0800b0c52 0x1c9e16783eb13ba 0x3a4d6c9ad0d99 0x26c24fbc0e101a6) (w 0x1a924d8c2a5061a 0x276424949f98502 0x1cbc3d5837093b3 0x27f61f187c113f7)) (q (w 0x12d24e0c2971381 0x1ab436649ff88ea 0x280e19e89f09403 0x1252502c6bb0d49) (w 0x189c0f84a078a56 0x1b9c35d86bd07d6 0x28264cc83230dd6 0x171a4f3c9e70d99))) (q (q (w 0x18841f54a0b86ca 0x283e0b0859e941b 0x284624a86950521 0x14a441e8569141d) (w 0x285618686d09427 0x26b250bc4490b45 0x187c1f54a198a52 0x286e3438681084e)) (q (w 0x8dc0db81d51431 0x284c382870b0d56 0x284e2f185e500aa 0x13cc1ea852913cd) (w 0x1c2c38386ab0982 0x286624785930576 0x2876343820d0cfd 0x178c2f28a191425)))) (q (q (q (w 0x8dc15d834a9427 0x10b4382870b0d82 0x15446a84e3075e 0x287e26087049433) (w 0x21e2510c4c10e15 0xc341af4a23899a 0x28665118a18944b 0x289444f80f50569)) (q (w 0x10b435f858c944f 0x1632514c70b0e0e 0x1c14352842d0a1e 0xaec1a582f505e2) (w 0x28642568a29046e 0x143e2f185e50b26 0x138c1eb868711b5 0x8bc0eb81b69433))) (q (q (w 0x143e509850e9453 0xd8a509c6c103e1 0x28b60b08a2b861a 0x75c0db82c5114a) (w 0x2292517c6870486 0x22dc0db82cf1406 0x95c0e74a318316 0x28d60378a338c02)) (q (w 0x239c51881ab1122 0xf3a517c18b145e 0x1bc518c6010892 0x1a1c44888e7146f) (w 0x109c517822f0352 0x235427183af118e 0x179402a838311da 0x28e607a8874945f))))) (q (q (q (q (w 0x12ea51dc383146d 0x138c4594a3d81ea 0x28ee4458a3b116a 0x28f251fc26f0565) (w 0x273c45e4a418ae2 0x28641d784270d0e 0x290c4e78a3a9487 0x1540c581b7045e)) (q (w 0x223c271888c9477 0x2524186836304ae 0x182c3674a458d4e 0x292622485a0948f) (w 0x29162b88161148a 0x1a1c525c24306c5 0x1794213839d119a 0xebc5258a18949b))) (q (q (w 0x1a9c4a4830d149a 0x22024a4c5e500aa 0x28b41218a4b8d0e 0xedc1d7842710e6) (w 0xb1452281611292 0x179451780551476 0x291630081ce9293 0x24124a4c949110d)) (q (w 0x109c3438a439486 0x1b3a526ca19075e 0x29244594a4f8cc6 0x29462b88161139e) (w 0x273c52884e31169 0x6ac0eb8a4d110e 0x1540c58a2f1292 0x143c41e8a230bca)))) (q (q (q (w 0x28be21c85a29293 0x26b2526c6070d99 0x178c45886ad03aa 0x1ab44d64a518a52) (w 0x2956186891a94a7 0x230a528c2cf14a2 0x178c0ea8a5114a6 0x1a528c1ab0a52)) (q (w 0x26b2529c7370e6a 0xa3c149868f02de 0x25242f18529061a 0x33e28a80ce935b) (w 0x61c352800f0d8a 0x295e0f78297053e 0x296636381b710e6 0x126252dc1610231))) (q (q (w 0x297e2e38a5d86ca 0x6241f381ed0d89 0xae416283810d4a 0x17142e18a590062) (w 0x1b1c35686cd0c0e 0x181c1b2891694b3 0x295c530c5c50b8e 0x296445882c5036e)) (q (w 0x295e294848f0d8e 0x295a531c2c510e5 0x164c27984bf0986 0x26b41db848f0bc6) (w 0x154287894914a2 0x29960b089aa94af 0x11d4533c0f50971 0xe8446188ed14d3))))))) (q (q (q (q (q (q (w 0xe0c45888d3058a 0x29b62b8887a94d7 0x164c27983d513cd 0x29be3568529091e) (w 0xe8426184bf14b1 0x26b452b8a6b14de 0x2524247852914a2 0x20f42f180550a1e)) (q (w 0x25261fe83808a1f 0x121c4de49ad8062 0x295e018818894a3 0x44a52cc7891021) (w 0xfdc3664a6b81d6 0x29c63fe861094df 0x29ce1f187c10e5e 0x1bd253ac1a903e1))) (q (q (w 0x1ab44f34a77866a 0x14a424c49e78a52 0x279c53dc36514f3 0x275e4eb81e893cf) (w 0xe024f3c5e313cd 0xb140db4a7d880a 0xf9c35286c503de 0x3c1c0848904fe)) (q (w 0x1542e185c50062 0x20d412a81c894ff 0x722540c06f1466 0x2334415825700d2) (w 0x285c44b4a819502 0x584540888d1507 0x7c411c822f015e 0x1a9453f86c10e2a)))) (q (q (q (w 0x122413f83fd080e 0x60c00783810112 0x1714018816f02fe 0x29fe02a818b0b86) (w 0x9fc35286ab0d99 0x1540c3800f0912 0x112c2d14a818c0e 0x2bc0b08839150b)) (q (w 0x18a438a867d11a6 0x6dc0f58239045e 0xe04012802b058a 0xb3c54085c7080a) (w 0x29fe363805514fe 0xc34540c68f051d 0x2a262948a87942a 0x58438a8a171155))) (q (q (w 0x14a454488a11162 0x20f42f189e714fe 0x143c29483a1091e 0x29fe3c181e893cf) (w 0x1b32545c693055d 0x22ca546c4950d1a 0xf32547c88d0356 0x1f141f14a9180de)) (q (w 0xc9418f81f08f8b 0x2a5634686d09527 0x1c544814a978926 0x1c6c4824a998e1e) (w 0x287a54cca991216 0x234c4688a1f8d72 0x6dc35e89f89537 0x287411781d703e2))))) (q (q (q (q (w 0x18942e24a9d8d0e 0x1b040ea83eb03e2 0xaec38281b70d7e 0x15451084c1046e) (w 0x171c2028726953f 0x226c0d581d50b8a 0x2a7c54c8715146a 0x62c2c988d11216)) (q (w 0xe9c1d085e30bca 0x7c424489ec8e4f 0x2a860c0817d001e 0x21bc551c52b0931) (w 0xac35282f7029a 0xfac1c08487005e 0x188c310836503e2 0x171c36e86db0daa))) (q (q (w 0x22740d48aa10b8a 0x2a6438788d3146a 0xe842f180550316 0x1b762478727074e) (w 0x171c43783651545 0x2a660d481d51412 0x171430a8a351209 0xc41c04aa18316)) (q (w 0x18544d685c2954b 0x2a8451a8905153a 0x287c25f8a99113a 0x62c39386dd1536) (w 0x123c2f185e500aa 0x62236ec3a70742 0x1bac14d8727841e 0x170c01883810806)))) (q (q (q (w 0x27060ea89c0935b 0x26b60ea848f1359 0xfac35d89c10d49 0x178c25f89ad0c42) (w 0xa424d6c3a70742 0x1aa44d649c19336 0x2a6651a8870935b 0x2a6e38d81d7132d)) (q (w 0x1cbc550c76902ed 0x22f2553c0070e5a 0x6ac0c58a031536 0x179441e89e70dba) (w 0x2aa454d88aa9553 0xa1a54dc2cf0bca 0xbdc0f840cb8196 0x1b5431185170d4a))) (q (q (w 0x27bc2e283eb0db6 0x27be4f583ea8dab 0x15436a8aa9890e 0x1b560d483a70bc6) (w 0x20aa555c1610b41 0x2aac556c449089e 0xac23880a1015e 0x15a42e389eb0702)) (q (w 0x164c0eb81d90daa 0xe8424785e300aa 0x197c0d489ad074e 0x216a36ac83d1536) (w 0x282e5018a0b1546 0x282c42e852b14bd 0x6a436a82cf1412 0xe9c2f1818b0356)))))) (q (q (q (q (q (w 0x26b441e89e70dba 0x1b7631186e88dab 0x282e037806b1049 0x20f41c18a3710e1) (w 0x1aec4f74a5f8daa 0x2a6e31185c493df 0x125a555c30b06c5 0x297c43b4aaf86ca)) (q (w 0x9b44da4a5f8742 0x286c10486ea9563 0x189c02a8a9d07fe 0xae44f786a49567) (w 0x178c55483a70bc6 0x265c44049ef874e 0x6dc11785e50d52 0x1b5452f89ef00aa))) (q (q (w 0x1a3c37b46d5935a 0x26b62938492932f 0x1cbe397872d000d 0x1b5444249ef81e2) (w 0x27ec39646d593ce 0x14ac2cf472d800e 0x27ee2b889fe93cf 0x24f252fc0eb0975)) (q (w 0xd942494aa98a52 0x2ade2b4859e956b 0x1b544428aa910f5 0x2aee07881169573) (w 0x279455ec70f110d 0xbea55fc38308ea 0x2afc43d4ac18502 0x2b0e4e78874957f)))) (q (q (q (w 0x2afe36a8abf1571 0x1c1a562c4750971 0x3d443d4ac78d72 0x2b2e41e86d51593) (w 0x8dc5048a0710b9 0x279446186b90e0e 0xe0c56588b708ea 0x2afc279839d0bca)) (q (w 0x164c24786d51572 0x239c4fd89049597 0x95c5558862959b 0x2b3e0b088911412) (w 0x27ec5048a0710dd 0x2b344398acf08ea 0xaec56389930706 0x2b2c0d581b1058a))) (q (q (w 0x13cc1ce83d70bca 0x123c36a8ab9157e 0x44a36ac83d0b26 0x1b540894a0982c2) (w 0x217236ac83d02c2 0x138c1d74ab98a56 0x28d44734abf91aa 0xe9c4d286871122)) (q (w 0x2ac45024acb884e 0x236c340861b07d6 0x238444788b5146a 0xe8426684bf118a) (w 0x1540c58acb157e 0x20f436a85e30bca 0x138c51d88e09563 0x28d44694acb895a))))) (q (q (q (q (w 0x62c51d889d159b 0x109c3438a43095a 0x2ac42568acb075e 0x8bc0d481b1158e) (w 0x179402a818b046e 0x296251dc6d5107a 0x1bdc115863f0672 0x109c5254a438de6)) (q (w 0x12b436a8a19075e 0x21da50cc5e500aa 0x189c2e14a4b873a 0x1aec1d783eb07aa) (w 0x462558c6bd03e2 0x1e0c39b87351242 0x46239ac16103d2 0x2924446473780ca))) (q (q (w 0x7cc558839d0e6a 0xce419f86bd03e2 0x11cc23e89190d4a 0x178c1c18571096a) (w 0x1540db82b9095a 0x2b3239ac83d02c2 0x1cd4470889d09c6 0x1b5441e818b1432)) (q (w 0x28ec0db82bb158e 0x2a6a39ac5e500aa 0x197c3c1c26b040e 0x248639a8a3b0bc6) (w 0xebc21389930f05 0x27923c1c055095a 0x238446d8a9d08e6 0xe0c3c184e307ae)))) (q (q (q (w 0xaec56386d50bc6 0x179402a8a3b036e 0x221a39ac9210e6a 0xebc21689d11586) (w 0x27444704783895a 0x22d451e89cf0ad2 0x1cd40d5878309c6 0x179402a818b0706)) (q (w 0x235239ac6d5107a 0x23823c1c3a109c6 0x228c50f826f136a 0x62c2c988b509e6) (w 0x1b5439a87830bca 0x21ea490c2cf0356 0x248639a8921099a 0x1af41f58ab303e1))) (q (q (w 0x28d435288db0d76 0x13cc46283a7097e 0x17940c58593111e 0x1540db82b90bc6) (w 0x28d44c988e6939f 0x224455f88c7084e 0x1e0c49089cf099a 0x1540c58a3b0e6a)) (q (w 0x1cd636a883d0bca 0xfaa36ac6d510f1 0x24862ad87838a96 0x292a4c9c4cd14d9) (w 0xebc0d5818b1532 0x1334271888100aa 0x20f439a86d50e36 0x264c4e68874939f)))))))) (q (q (q (q (q (q (q (w 0x2af44e786d50316 0x15c42d046d58e6a 0x264e0c3800e8e6b 0x273e25c86950565) (w 0x3c50cc37f0b8d 0x28d634a84b8943f 0x3a4e7c0f5139d 0x1a3c3684a3b8062)) (q (w 0x1d62536c28f1497 0x295443a4759902e 0x2a7618c828e9533 0x2c2558c44910ed) (w 0x53442b4ab384ce 0x2b2e0378870957f 0x2272566cab11101 0x1a92567c8910ae2))) (q (q (w 0x167a568c4850506 0x143c4424ad38ae2 0x11c2287c6d50d52 0x59c05580b30122) (w 0x2b560368a328dab 0x170a56bc2cb0a1d 0x136c2874ad994ae 0x21ec0c58ac295b7)) (q (w 0x1a1a561cadb15ae 0x2b5441c4add8e36 0x227456e80b3120a 0x28a4469811f0242) (w 0x2b0c55e89d105a6 0xebc21684270862 0x179402a818b15b6 0x143c2778ad70a1e)))) (q (q (q (w 0x2b0e10a86288243 0x21ea090c1211109 0x14a44db4ad589b6 0x2b5e52c863e936f) (w 0x1a9256dc4ef075d 0x1b3a56fc2f905ee 0x1f82570c60b062e 0x15f44a8c3e312a2)) (q (w 0xbb6176832e95c7 0x6da197c1631045 0xd8a572c2d30596 0xb2c43a4ae784aa) (w 0x2bae186891b15d3 0x143a576c4491101 0x21ca090c12115d6 0x4842878aeb85a2))) (q (q (w 0x143e2b888868243 0xcca577c6070da5 0x1712198c33103da 0x10b456d4333954a) (w 0x23da56dca210e16 0x10b41d74af189da 0x2b6c11b8ae495e7 0x238a56dc05515e2)) (q (w 0x2b9642588b9139e 0x1c2c21683af09d2 0x62c0db82371442 0x209a578c0550706) (w 0x16dc0598519142a 0x2856513815102ba 0x289e50a89f11081 0x2bd628c81510b6d))))) (q (q (q (q (w 0x289e51389f11149 0x289c4218a15116d 0x109c218870b066a 0x2b9427483af085a) (w 0x11d446f4a158706 0x230447584df14ce 0x1ae450a885311ea 0x1541c1818b0d56)) (q (w 0x289e27483ae942b 0x76450a8705085a 0x4845148af1059e 0x238a572c0550bca) (w 0x2b9442588b9147a 0xe0c50a87050ad2 0x76416780551452 0x28562f2812115e2))) (q (q (w 0x178c50a83a7153d 0x18942e14a158bca 0xfac1d783d5147b 0x1c2c35f8a13085a) (w 0x6c415d8a210e0e 0x17942f18055142a 0x23b453488e0942b 0x230c1c184d309be)) (q (w 0x2b6c50a885511ee 0xa4a510c5e50242 0x2b962e38a9f82de 0x1854485830d155e) (w 0x2412578c8e10cfe 0x109c0378af11466 0xebc47088d308ea 0x134c26f84e911da)))) (q (q (q (w 0x6ac44e82c51162 0x285442a88f71442 0x178c02a818b15b6 0x6222f1c1210bca) (w 0x10142e24a158c4a 0x277452b85c49443 0x181c3354adb8c52 0x1c5c090887c95e3)) (q (w 0xd8a2f1c5e3110e 0x14dc49e4af782a6 0x29160378a4495f3 0x2bee1d3839d09e5) (w 0x176a57ec06f039d 0x2c0625c8aff8d22 0x1bca581c5370929 0x16f42f54b058c5a))) (q (q (w 0x2c004810a960f 0x2c2e082800e9613 0x2c3603780691055 0x196a3d6c8190f59) (w 0x18ec4b84b0f885e 0x1a442ef4b118c72 0x2c562de85e89627 0x176a58bc1950bc1)) (q (w 0x1ab43794b198d16 0x2c761c185ee9637 0x11341e84b1f8c56 0x2c4c25c4b2180da) (w 0x180c2fc88ca9647 0x2c9e30a86e4964b 0x17aa4c1c2311305 0x18b458d4b298092)))))) (q (q (q (q (q (w 0x2cb634c87069657 0x1a597c40d0131 0xe2425c473f8e7e 0x11ae23580b29663) (w 0x1a22599c3890bc1 0xd244c44b3588d2 0x2cde316866a9313 0x20d259cc62b0e19)) (q (w 0x1ba241ac25704aa 0x81c1354b3b8d56 0x11c02680aa967b 0x2d0635586a4967f) (w 0x2d0e30b83750b85 0x1bd25a2c5bd0bcd 0xc4c42e4b478d5a 0x19345094b499182))) (q (q (w 0x219a5a5c70b0e12 0x27f25a6c8fd0626 0x17fc4664b4f8c12 0x1a642e44b518c06) (w 0x27d25aac6e316a7 0xbdc06549f5809a 0xbde2bb841c8197 0x1a20ec26f12d9)) (q (w 0x1cc4003473b8e76 0x1e39c80068e63 0x7a239cc77f03d1 0x1e140f4477f8f02) (w 0x1e063ca827883d3 0x9e23c2c79704f1 0x1e6c13c47958f32 0x1e5e3e083e284f3)))) (q (q (q (w 0xf8a3ccc7c307c5 0x1f241f1479b8f8e 0xf8e3e583e28f83 0x16ea23fc7d308fd) (w 0x1fd42dd47c38fe2 0x1f263f785ba8f8f 0x16ea3e5c7f30b75 0x206c35b45bb8fda)) (q (w 0x1fb640e86b68fa7 0x1e7a35bc8150d6d 0x205c3b9479f902e 0x1ede40b87b68ee7) (w 0x1e5a39cc8170e71 0x205c2dd4797902e 0x1ade40b86b68b77 0x1f5a3b5c8190ed5))) (q (q (w 0x20643ff47d79032 0x1cc640c87308fdf 0x1e623bfc8190efd 0x20643e447999032) (w 0x1d1e40987468f93 0x1dda3b6c8130ed9 0x204c3d747779026 0x1eee40987ba8f5f)) (q (w 0x1e023f8c8130ff5 0x204c3e147819026 0x1ec640687b08f87 0x7a2003c80d000d) (w 0x20343cd41e9901a 0x1d263f487488f37 0x1d923afc7e90ebd 0x1fa43d947658fd2))))) (q (q (q (q (w 0x1ef63f487bc8f67 0x1f723e8c7e90fa1 0x1fa43f347dd8fd2 0x1cee3f4873a8fcf) (w 0x1e9a3e0c7e90f81 0x1ea43b847a78f52 0x1d863d487608ee3 0x1d2a3bec7a90ef9)) (q (w 0x1ea43b3474b8f52 0x1e4e3d487928ecf 0x2c8213cc7a904f1 0x1a4c14847a98c02) (w 0xc2c186886c8fd3 0x9cc13889d68fe7 0xa4c14781730feb 0x1ffe0d585ea8ff7))) (q (q (w 0x203630b84650cfd 0x1604409c58707d5 0x205e10a86e6902b 0x206645083891151) (w 0x294a40dc6450d01 0x12dc25d847d0716 0x25b612c8360903b 0x1914590c1ab0bd1)) (q (w 0x157c3754b578b7a 0x2d6e1b284aa96b3 0x1aac2f7862b0de9 0x58450b4b5d8d32) (w 0x11e423b89d496bf 0x2d8e22483d096c3 0x275a4cdc99b051d 0x1c225b2c191032e)))) (q (q (q (w 0x3b45294b678d72 0x2dae2b6899096d3 0x2db621f844507c5 0x19ca5b7c0b9024d) (w 0x1c124b5c5a312d6 0xd8a5b8c62b0ad2 0x1c3a94b7384ae 0x20143094b758202)) (q (w 0x9dc1584b778f82 0x124a5bdc0ed16f3 0x15b42cf4b7d8a36 0x72a5c0c51b16ff) (w 0x16241f54b83834a 0x2e1e0988144970b 0x7425c4c6950561 0x1af43734b8b80ae))) (q (q (w 0xc740f4879c971b 0x1e7628f8b7e863b 0xaba5bfc4090dcd 0x64c1594b8f8d1e) (w 0x2e4e22285a29723 0x45a5b4c0f116d1 0x14a42d14b9580de 0x2e6635886d0972f)) (q (w 0x1bd2585c1071615 0x1be25cdc21f0442 0xb6a5cec21f0442 0x2e6a5cfc2a304f6) (w 0x2e3e10f821d171e 0x1f325d0c7390f15 0x2e8e22987cd8f2e 0x27425d2c71113a1))))))) (q (q (q (q (q (q (w 0x1c445b34ba78c8a 0x2eae11d89de9753 0xf8a5d6c6930bbd 0x87415a47938f26) (w 0x7dc3694baf843e 0x2e661818b989763 0x4625d9c03f0bbd 0x107c2ed4bb580c6)) (q (w 0x2eca5dcc419176f 0x294c3c74bb3807a 0x2eee19a82ae8f1f 0x114a5dec6450d0d) (w 0x1b9a5dfc3e107be 0x1bda5e0c2a30d3a 0x2f1619c8bc38d6a 0x19145e3c3a10bcd))) (q (q (w 0x2f2e17e835e9793 0x1bca5e6c06f079d 0x2f3e2b985a1082e 0x4625e8c33906bd) (w 0x16c55d4bd380de 0x2ec60fc8bb097ab 0x1c2438686450e55 0x2f660e082b297af)) (q (w 0x2f6e24080e50955 0x18fa5eec3350ded 0x15cc37b4bdf9016 0x2f8e35a86f497c3) (w 0x27425f2c55f10ad 0x18744af4be78c96 0x157c41b4be9864e 0x1c444a94beb9042)))) (q (q (q (w 0x2fbe0c582be97db 0x2fc61f783f3122d 0x1b425f9c8110c7d 0xc0c5e84bf58d5e) (w 0x914126878697a3 0x2fe619f836097ef 0x2fee32481b10bd1 0xd125f4c71117d1)) (q (w 0x1a643864bfd8f46 0x300624084c697ff 0x1ba2601cbc512e1 0x272c1584c058d7a) (w 0x301e35d83ea9397 0x1bca604c4730925 0x1af43724c0b8c56 0x303e0c781ce981b))) (q (q (w 0x30462b9856d0f81 0x304e2b9856d0f89 0x2df22bec4ff0af9 0x18ac37c4b7d88ee) (w 0x305e387895e982b 0x1c3260cc5190b3d 0x14a42cf4c1b885e 0x111e22385a2983b)) (q (w 0x131a60fc5310b3d 0x17aa610c0eb0706 0x2302611c4c70d3e 0xe6c1f54c258a52) (w 0x309e18883628737 0x6da4e5c33d1395 0x30a62f585e70476 0x2744615c23d0cb1))))) (q (q (q (q (w 0x2dfc60b4c2d96ce 0x30be048814e96ff 0x30c630d855b1275 0x196a619c41107d5) (w 0x1e4c12d4c358856 0xf2420c85a08f27 0x17408b4c378876 0x2ede1c38bb69873)) (q (w 0x168261dc5050d2d 0x1041ca4bb99772 0xdc43d98804987b 0x15c0f04c3f8c22) (w 0xcec0cc82ae9883 0x2da40ce82b29887 0x31163c38a7f0e76 0x311e20b84130bb5))) (q (q (w 0x7c0584bb99772 0x9441b1401f8166 0x1c3431585dc84a3 0x312636886ab0d16) (w 0x178e2f385e30bd1 0xc343674c4b8dda 0x29c639c8a70989b 0x57c627c44b0b41)) (q (w 0x314e07c81a098a3 0xd7a62ac15b13cd 0x7bc1a84c57867a 0x50c04c434d869a) (w 0x2cc10580270816 0x10b41da4027815a 0xd4638f86e28287 0x1a22205c0471651)))) (q (q (q (w 0xe1c2ed4b298c2e 0x18b437c4c598c5e 0x22342fb889498b7 0x317e20d839698bb) (w 0x2432630c4830955 0x60c2e24b139626 0x17f444b4c638c32 0x319e2e084aa98cb)) (q (w 0x31a62f381210bd1 0x170a635c5bd0b89 0x6d45834c6d8b7a 0x31c62de8c6898df) (w 0x1cfa639c6330de5 0x207463ac0ef01e6 0x109263bc7c507c6 0xbde319838505ee))) (q (q (w 0x1baa212c22f0371 0x15ac2cf4c798aa2 0x14b450b4c7b8a3a 0xc445d8836298fb) (w 0x13fc282849498ff 0x320e2de86a49903 0x168a642c1550231 0x5540894c8782aa)) (q (w 0x293e52786f49913 0x16da645c57118a9 0x323e38f8c8d88de 0x1944648c39d0bcd) (w 0x325632287049927 0x1c2a049c0931265 0x32663258c978b0e 0x1ba264dc2130311)))))) (q (q (q (q (q (w 0x1db40bb4c9d8abe 0x328635c899c993f 0x172a651c5bd1371 0x18843744ca586ee) (w 0x32a638e899c994f 0xd82655c70f16cd 0x18ac2ed4cad84aa 0xbe41798708995f)) (q (w 0x32c6356896085f3 0x24a2659c26f0d2d 0x18542e24cb5867a 0x32e614d85c4996f) (w 0x1c2265dc06b022d 0x32c2615c7051856 0x9bc49f4cbd8ae2 0x16f40d685ea997f))) (q (q (w 0x54c1af4cc1874a 0x33163168b469987 0x1a12606c6151819 0x85c3144cc78462) (w 0x332e2de85c69993 0xd72666c57f1329 0x1afc28b4ccf867a 0xc445234cd18b02)) (q (w 0x334e19e82b0948f 0x335e07a8cd584de 0x336612c844d0ce1 0x25ba66dc2570ce1) (w 0xca45934cdd8652 0x11643434cdf8d72 0x338e327868099c3 0x1a1a672c15b06bd)))) (q (q (q (w 0x326c2e14ce78c96 0x19ca674c69f0b8e 0x33b63748ceb8c0e 0x1b8a677c71f12dd) (w 0x33c635c86150e22 0x33ce2a887131275 0x1ba267ac26d051d 0x161c5f34cf78a32)) (q (w 0x33e63bb81a497cf 0x2f2267dc2110311 0x24dc1594bc98b7a 0x155c048814699fb) (w 0x340611a865a99ff 0x340e1fc84ff07c5 0x25c2682c6450bd9 0x295a683c3410686))) (q (q (w 0x171452bc5c3041e 0x18544b786e30d32 0x89c0cf4d098e36 0x1ffa685c5db0bbe) (w 0x17cc62c4d0d8b7a 0x343e0b0883c98b3 0x30160f883231809 0x184a54bc529152d)) (q (w 0x121c6664d11861a 0x17f447c4ccd8a8e 0x26245634d138bee 0x3d449b82b09a2b) (w 0x85417581f09a2f 0xa3a68cc6e70dc6 0x6c39947f58fea 0xa3c149826f04e6))))) (q (q (q (q (w 0x34761d08b069a37 0x1db407c8b9102ed 0x347e3c38a7f0e76 0x348611f84350cb1) (w 0x3e415980410971 0x349620983969a47 0x268e19e85711345 0x26ba4b2c79912c9)) (q (w 0x6c458a4d278a32 0x202e3dd880a962b 0x2a6a4acc959096d 0x19145634d298306) (w 0x34b63a580729a57 0x146430382fd0dd1 0x58c2d1867306c6 0x2f1a697c259089e))) (q (q (w 0xfdc1e44bc78b7a 0x18ac2b4870a9a63 0x34d634d84c69a67 0x15c43794d378e1a) (w 0x14c42d14d398d5a 0x34f630886ce9a77 0xeba69fc3b90b39 0x350e2f48d41885e)) (q (w 0x12aa6a2c62b0cd1 0x350c3ff4d4786ee 0x33863258ce09a87 0x2ad26a4c6451895) (w 0x1c7c4974ab58a32 0x35362938b929a97 0x1b9a6a7c711164d 0x128c6364d518ab2)))) (q (q (q (w 0x35561f885429aa7 0x27926abc571141d 0x35665e784130d1a 0x356e30d84650d11) (w 0x34aa664c40d1991 0x1c4466f4d2b8e22 0x33fe0b58cfe99bf 0x2dfa6aec54b1261)) (q (w 0x7ec6884b7f8d72 0x357e1298c269a23 0x164217bc57705ed 0x2dfa2c7c58f07d2) (w 0x14cc5f845918e1e 0x2fc62b8890c96ff 0xf8a17bc43d05ed 0x33726b0c51b0a4e))) (q (q (w 0x1a6c6334cdd8ab2 0x157c37386eb1782 0x31725e0c0e50652 0x274c4224c5d964a) (w 0x1f1c34b49d3961a 0x3dc154873f161b 0x12dc489838b0712 0x16c0e642a9896a)) (q (w 0x1c4c4e84c67832e 0x323638c8c8c9ac7 0x25da6b2c0f51229 0x20126b3c6bb0a9e) (w 0x10143754d698fa2 0x35b603781149ad7 0x100c5524d6f81ea 0x12e26b9c5c51ae3))))))))) (q (q (q (q (q (q (q (q (w 0xe246bac47d01de 0x1e3e3c7825a9aef 0x35e616f82e1055d 0x87c545ca8b0bb9) (w 0xe242ed4d7b8442 0xf242398b5a9afb 0x3d408a4b5b896a 0x360611a8c349aff)) (q (w 0x1baa6c1c6b90d49 0x12526c2c61d064e 0xe40cf4d878d22 0x362e07784b69b13) (w 0x15ea6c6c38f13a9 0x131a6c7c7990fc2 0x9dc1594d91890e 0x29bc2494d9381ee))) (q (q (w 0x89c3214d958a66 0x27fc20a83ce9b2f 0x7d40bc4d99870a 0x36763b481789b37) (w 0x215a6cfc50f10f5 0x27426d0c82302b2 0xdac5b04da38e1e 0x1b2c30484950932)) (q (w 0x369e2c284c69b4b 0x36a623285570b6d 0x36ae10e82270ce1 0x2dda639c68d18e5) (w 0x36b6334867103f2 0x1b4223fc50508fd 0x5741284daf8622 0xabc01e80fc84a3)))) (q (q (q (w 0x15d43794db18562 0x24d437a4db38d66 0x15d42bb8970926b 0x36de138828e9b6b) (w 0x36e6233845d07d5 0x12aa6ddc6230dc5 0xfc42cf4dbd8d3e 0x18543414dbf8b42)) (q (w 0x237c38d88da9b83 0x18cc31c88f89b87 0x1cec3bd81a09b8b 0x37263cd87da9b8f) (w 0x328c4724dcb9aaa 0xe342ef4dcd918e 0x2c862de8b209b9f 0x374610982070d05))) (q (q (w 0x1d0e03a872f0e85 0x374e53f8777033d 0x19c26eac5770df1 0x146c2cf4dd78892) (w 0x15c437c4dd98ad6 0x377634b87d31bb7 0x377e30d84610cfd 0xd7c1b1833717ed)) (q (w 0x10ec1c283c89bc3 0x37960ad8c1e9bc7 0x35aa6f3c6150d11 0x1fc0074d6b8806) (w 0x1e5c3ea853c80ff 0x1bcc20a86689bd3 0xe1425a4deb8c66 0x7bc1964ded8aee))))) (q (q (q (q (w 0x7a45fe4def83d6 0x37c61d685ea97fb 0x15ac3e24df3835a 0x88431f4df58ade) (w 0x37e629b8a6c9bef 0x27526fdc9890e19 0x62c58e4dfd86ce 0x9bc07a82b0963b)) (q (w 0x38066cf89129bff 0x179a701c049075d 0xe5a702c5e900aa 0x1f12703c7c50f76) (w 0x6544f84e098f86 0x383630589709c17 0x73a707c6931af9 0xe0c2f64e11832a))) (q (q (w 0xafc1c18a5e9c27 0xe0270ac5ef14bf 0x1a545334e17805e 0x2b642e24e198566) (w 0x386e3e1869695b3 0x272a70ec0f7096d 0xd8a4e5c57101ea 0x10544ea4e1f85fa)) (q (w 0x388e2a985b69c43 0x299a712c997055d 0x289a5c4c0f51712 0x7ec3bf4a2789a6) (w 0x14642494e278eea 0x2ad655a86e89c53 0x1e22715c4b30569 0xd82716c2ff0612)))) (q (q (q (w 0x2eb44da4e2f82c2 0x1cc44b34e31832a 0x38ce0b981d092cf 0x38d619a80eb057d) (w 0x2c8a589c3891625 0x29fa591c39301f2 0x14843664e378eda 0x2eb41574e398d5e)) (q (w 0x65415a4bad832a 0x38f603781d09c77 0xcf47188e2b1c49 0x1541d84e2b832a) (w 0x390631889709c7f 0x1be2721c6ad0d9d 0xcf46624e45867a 0x392628e8b109c8f))) (q (q (w 0x2da2725c4730929 0x5bc2e44e4d80ca 0x39465b48a7e9c9f 0x44a729c02d0311) (w 0x9d41574e5581da 0x15cc31c86f29caf 0x1cfc3da83729cb3 0x39762ba89d49cb7)) (q (w 0x73272fc27316e9 0x1cec5fb4e618bb2 0x1f363e684549cc7 0x12d2732c33917c5) (w 0x36da639c41318e6 0x88c0e74e67860e 0x29fc0c98a529cd3 0x39b612b835c9cd7)))))) (q (q (q (q (q (w 0x39be35784ff0d99 0x167c2d0851d16d9 0x1ac418386ce9ce3 0x39d61f986129ce7) (w 0x25c273bc63514fd 0x94c1ae4e7983ee 0x7e43344e7b8622 0x263a73fc6711cfb)) (q (w 0x1d1c53f4e8186ca 0x28960b08a248e8f 0x168a741c24b0f0d 0xe470c4e858a4e) (w 0x4a2743c0f50076 0x1dfc3ba4e8985ce 0x3a361f886729d17 0x19a2747c33506bd))) (q (q (w 0x3a4630486cd07e2 0xd9420a84190791 0x3a2e74581a09d27 0x3a5619f83390f0d) (w 0x365258ccb191251 0x1ad44944e9788ea 0x3a6e20d83e29d33 0x177274ec18b0569)) (q (w 0x1b41e74e9f8d16 0x3a8e0ca8b129d43 0x294a223c52d088d 0x327c53f4ea581f2) (w 0x3a9e0ce8b22993f 0x3aa6111822b0bb9 0xa326e7c1971b9d 0x3aae1ae89f1037e)))) (q (q (q (w 0x32b2756c2030ce5 0x1a545034cad82c6 0x3cc08a4eaf927e 0x10543384eb180b6) (w 0x5744b64eb3883e 0xd8c1878e949d6b 0x3ae600d81d09d6f 0x375275dc71316cd)) (q (w 0x27f43d98ebd9d2a 0x140c34b4ebf86e2 0x12d420d8b1a9d83 0x1f6c2a04ec38aee) (w 0x1f7c2a04ec58f36 0x12e425a8c751902 0x11d424a849707ea 0x3b261f085409d8f))) (q (q (w 0x3a542bb8df717c5 0x3b362908bf49d97 0x692172c2e50f29 0x3b3e0e681d1043a) (w 0x3b462a4855707d5 0x3b1c3ea84190f2d 0x125c1fa8c810a82 0x3582763c475092a)) (q (w 0x165c2b7811318ea 0x452769c475092a 0x3b5663a873f00b6 0x1e5276bc7d50a81) (w 0x3b3c34b817903ca 0x31dc3ba876f0a06 0x1cec3e3806f070a 0x3d463a872d0e62))))) (q (q (q (q (w 0xfd425a80f301de 0x1ba435586f28f2b 0x337638f8cdc9db3 0x21f276dc8f7120a) (w 0x3b6e42b8edb12c6 0x217445e8cdf1185 0x3b7e19488569dbb 0x95c1ab86f91db6)) (q (w 0x7440b081530bb2 0x5c00d8bb5039a 0x1502770c3890e5a 0x1ef41cb83e102a6) (w 0x5843ba877b0fae 0x5c00d8bb51d9e 0x1b1c770879506d6 0x3d423a84b50512))) (q (q (w 0xfd428c80f301de 0x34f63588d3c9dc3 0x1e5c4b88ee38ffa 0x9344428ee58a42) (w 0x7441ac819104ae 0x5c00d8bb5039a 0xfd41c4838f0e5a 0x3ba635886ce9dcf)) (q (w 0xe5c3bf83e10a82 0x1f5c3f787bd0c22 0x1dd43bd8257049a 0x5840a98359043a) (w 0x2ed40e68ecf03a2 0x1e541b580170036 0x125c1fa8ee11dce 0x11d425a8289092a)))) (q (q (q (w 0x245407980ef01ea 0x73c0f181a49dc3 0x3b9e7678d9b02f2 0x78c0fd834506b5) (w 0xd6e6cd817903ca 0xca476d855910f9 0xe243964edb90ae 0x12d407980ef0f2a)) (q (w 0x10541f1479587ea 0x3bc63a872d179a 0x15dc3cb4eeb8966 0x15043ea82571db6) (w 0x3b5a776c5970d8e 0xba276bc7971dca 0x1ff43ac873916de 0x1a4c34586cf0c22))) (q (q (w 0x3b5c20f85db110a 0xd6412b824d06ae 0x8742cb84b31dda 0x6c0e881cd02a6) (w 0xfd47758bb5002e 0x125424b8c811d62 0x22125b7cee108ea 0x1dfc77481531db6)) (q (w 0xd6412b824d0c22 0x1dd43f787990aee 0x165c07a8b6f1d9e 0x7440e6821d176a) (w 0xfd477580170036 0x3b846408eb1092a 0x27f25b7c475092e 0x45420c806f00c6))))))) (q (q (q (q (q (q (w 0x32041fa8b6f0972 0x3b8423a8495092e 0x34f61818d3c96df 0x21ba76dc33d0de9) (w 0x25bc49783290d72 0x3bb63f686969dc3 0x1cec3ba876f1dcd 0x366c0e74eef8e62)) (q (w 0x35143854d9b839a 0x3bc60fd81d09a8b 0x3bce00b83bd0e59 0x106400b83bd13f9) (w 0x46277ac4b9022a 0x3b4c2cb8ef7802e 0x3b4e23a8497092a 0x3bd25b7cb6f10e1))) (q (q (w 0x125c1fa89151902 0xad277cc475092a 0x19ca77dc9350bb2 0x88c1ae4efd84b2) (w 0xa2c3c38bf715fa 0x1504281869704e2 0x1f2c0998ed50fbe 0xe2476781710e76)) (q (w 0x3bcc39887750e5a 0xfd425a80f301de 0x125c24a879501ea 0x31da3cac475122a) (w 0x1cb41c287950a42 0x12d448a80f301de 0x11d424a849707ea 0x2fdc75b83608f2b)))) (q (q (q (w 0xc2c1494eb7978a 0xe142918c769dab 0x1cb442b8475096a 0x245407980ef0f2a) (w 0x11d424a849707ea 0xd6414988728f2b 0x4de09b82929dff 0x6c5da8eff03a1)) (q (w 0x11d424b8795002e 0x106c4b8479596de 0xe3c4b84eff9636 0x3ac47758ef49e03) (w 0x125424b83f51902 0xf8a775c79508ea 0x15d42bb86ad1d2e 0x2dbe5b788729deb))) (q (q (w 0x107c3ba85db1d9d 0x74410e89710efe 0x1a4c13881f7039a 0x7445b782910526) (w 0x4541fa801b0966 0x125424b8c811afe 0x1e54775800100c6 0xe141f1479588ea)) (q (w 0x3cc0778c750e5a 0x149c7798a5a96df 0x3bc0798495092e 0x11d448a8eeb896a) (w 0x3a6a3cac7951da6 0x3a5437b86f90a06 0x8ac77f4e9b8e76 0x21c277fcb1b1226))))) (q (q (q (q (w 0x1c4c6504f038f2a 0x212c42a883b10a6 0xb0c42e4ca19082 0x221c38986b9133a) (w 0x3c1e27588769e0b 0x36cc1cb85d30d2d 0x1ca784c3e10a06 0xe3c75b8ee702ae)) (q (w 0x1f6478489fd0a82 0x1dcc3db87710e96 0x1eac3da87b30f5e 0xfd439683710176) (w 0x1f1a75bc4b5007e 0x1ddc7734f0b8ee2 0x3c363cb87c50ed2 0x1df439f80f71dcd))) (q (q (w 0xef41c483e30ee2 0x16041f54f0f870a 0xe241548ee69e23 0x1dc435689fd077a) (w 0x381a154c3e30efa 0xdac00b801b1cc2 0x148458d841b0552 0x1a5c1558d9a8553)) (q (w 0x1da43be8ee69cc3 0x1a5c789c5bb0f8e 0x3adc05d83bd0712 0x12d401f89610e66) (w 0x1cb407b8eb69e2b 0x3c3c25a803f07ea 0xfc1fa8f150a06 0x3ade23a8915096a)))) (q (q (q (w 0x3c0260acc150bd9 0x29fc3c081a51e12 0x1be23c0c77f0eea 0x1e0419e8e2b18be) (w 0x2f141268bf70f7a 0x6c0e881cd043a 0x3adc001836b002e 0x11d425a803f07ea)) (q (w 0xfc1fa82a9122a 0xaa648a8475096a 0x148c4438edf12c5 0xfd428c838f13fa) (w 0xd6c0f38b828f03 0x3c1412a81570d6e 0x1f2c1f080730d2e 0x11d43c083971dce))) (q (q (w 0x221443987b30176 0x1e7c01f872d01ee 0x1dc43d587b70ee6 0xfd41b887b50e96) (w 0x140c78641e790fa 0x3bbc05d8f130d2e 0x1dbc2818e6086b7 0x1cec1f186b78f8e)) (q (w 0xe241ad80f70e7e 0x11d40f38385077a 0x23020f3c03f07ea 0x25323a5c2c31dba) (w 0x22bc45888ab0e26 0x317e291874a8f03 0x3ea3c0c781114d 0x3b3c3bd8e618e7a)))))) (q (q (q (q (q (w 0xfc62f8965071e 0x1f2a4b2c1d104ae 0x140c1cb86970f7a 0x24bc4404c5f87c2) (w 0x234275bc2570e26 0x1ae475b4edf89d6 0x23c24aec95d1dbe 0x3ade47b88ef1a0a)) (q (w 0x1e044b2819512ba 0x7440e6818b04ae 0xc1b580170036 0xfd428c891503ce) (w 0xaa423a84b50706 0x88c0bc81ca83cf 0x2fdc1ae834503c6 0x1dc434b86b10d92))) (q (q (w 0x1ed43d9879f0b76 0xdc41c780bb0f56 0xfc1fa89fd0e5a 0x25c41818ed68f3f) (w 0xc0c774495d8a42 0x1fbc69e877e92cb 0xe3c76787751a7b 0x874126825712ba)) (q (w 0x5c00d81d1039a 0xe241ad495d87ea 0x25743cf8385077a 0x148401f83f508ea) (w 0x6544f0872c8f3f 0x27524f0cef30712 0x3ada76bc36b070a 0x7340c58cdb1e0e)))) (q (q (q (w 0x381c00d84130836 0x3bcc4f08ed70e5a 0x2be4290879f01ee 0x125c1fa82a903ce) (w 0x12d401f8383092a 0x3c0c41e891508ea 0x1dcc3b88ee683cf 0xaa61b887ab0f6a)) (q (w 0x3b5c39f873b0d6d 0x2784779847506d6 0x1ade1fa803f01ee 0x37523cfc73f1d35) (w 0x104c20d85a106ae 0x3a6e5e2824512e2 0x3a6a67cccf914fd 0xb8c34b4e9b849a))) (q (q (w 0x1d5c00180fa9d6f 0xd6a76fcd6113fa 0xdac1c283bd0d6e 0xfc1fa8475121a) (w 0x123c35384f486b7 0x375227ac593095a 0x6c20d81cd055a 0x2784779872d1c0e)) (q (w 0x3b7a35bc03f01ee 0x1ed26eac51b07ea 0xaa61b882a91a5a 0xaa4696c0171d71) (w 0x243c20985a102c6 0x1adc01f8e9b1baa 0x12d41fa851b06b6 0x1d2a154c91508ea))))) (q (q (q (q (w 0x3754209841b19b6 0x1ade2958529007e 0x2414041846d07b5 0x23e2041c8d31072) (w 0x341447e474b960e 0x62c041874b19e2 0x7440e68cdb04aa 0x381c00d84130836)) (q (w 0x3dc4f08ef30e5a 0xfd41b285190d6e 0x14a428d803f0706 0x16f44a385c28107) (w 0x104c20d88a919b6 0xc4f046b7921e 0x1adc4fe8e071baa 0xd6c27a82a90106))) (q (q (w 0xfc1fa83651e06 0x146c48a8475096a 0x125424b81e70a52 0x6d42f5408388ea) (w 0xaa67308bf683cf 0x22e442e87131339 0x5b4411435b8d72 0x213c388897682db)) (q (w 0x1cca35bc6b91076 0x11d425a874b807e 0x3c0c41e4947922a 0x5c4184829293c3) (w 0x7441a989969a0b 0x5c00d82910526 0x125c68283f50f3e 0x106c35983e29cc3)))) (q (q (q (w 0x1e2474dc6f90dee 0x3b1275cc24506a6 0x1bdc37c86b30836 0xe240d281ce9dbf) (w 0x1ecc3bb8371077a 0x3b7c19f8e9514fe 0x3ae65e2893f1d72 0x248c76b83411321)) (q (w 0x3dc4b481710e5a 0x245425a803f04de 0x11d424a849707ea 0x1be24c8c96902e6) (w 0xd045e14ee98c6a 0x9bc0b889229787 0x3bbe35586e69247 0x245425a803f1d71))) (q (q (w 0x11d424a849707ea 0xc1c77f4eb9851e 0x9cc1478eb90a42 0x12d40b98171128e) (w 0x11d424a849707ea 0xa441398e609d73 0x12d401f8eb91cc3 0x264423a8495122a)) (q (w 0x27f275ccf030106 0x1bda77fc90f121a 0x1be2780c6b505be 0x2e740e78e95044e) (w 0x381c3e08971077a 0x3c1678085270a36 0x3c1420d83851d7d 0x251c139828f1dfe)))))))) (q (q (q (q (q (q (q (w 0x12d401f817302e2 0x149c28d8497122a 0x12547308475092a 0x245423a84b5007e) (w 0x3ae478180831322 0x230c4a688bc928f 0x26464b188f0929b 0x185448288690646)) (q (w 0x2d12730c36516aa 0x5cc3994eb98c8a 0xaa40e84ebf807e 0xa44138874b002e) (w 0x125c154c03f1d7e 0x3afe48a8475096a 0x3984482871311e1 0x2412730c3b90ce6))) (q (q (w 0x317c2e9866b1322 0x172430386151cc2 0x1a5c2dc83650a32 0x5bc44284750a06) (w 0x91410d830d05fa 0x1ec41c283709323 0x15043ea87db0f2e 0xe241b84c5f87ea)) (q (w 0x1a5c53f87c30f5e 0xc3462f85031322 0xfd423a893f05fe 0xe24704499182e2) (w 0x1f047764e61870a 0xa3a776c3851cc2 0xc13982911322 0xfc24a84971d7e)))) (q (q (q (w 0x20c48a8475096a 0x29fa4c8c9471e06 0x184a75fc24f048e 0x14843e24eff87f2) (w 0x156442f4f058a66 0x18542e54f079192 0x3b261ee8ec89e13 0x3b02786c30106bd)) (q (w 0x125c1fa8ed70f96 0xe2423a826f092a 0x125c1fa872c9e1f 0x1b842e44f15892a) (w 0x22142ac88569e2f 0x3c6e0b989689e33 0x1cec23a8f0f1e29 0xfdc3694f1d9e36))) (q (q (w 0x3e407b8f1c9e3f 0x3c8634786cc9e3b 0x245425a8f1d0105 0x124a4c8c4751322) (w 0x3adc1474d3f9a7e 0x398476b82731dda 0x149c24b8eed88ea 0x34fc791c4750a36)) (q (w 0x11d448a84b5007e 0x3c942948d3e9e4b 0x377269fc475096a 0x1ec417f83550b76) (w 0xdc414785a10f56 0x9cc48784130836 0xfc1548dd50006 0x146c48a8475096a))))) (q (q (q (q (w 0x12d448a8f1d0a4e 0x38ca154cd3f08ea 0x125a3d8c72d1de6 0x11d424a84750552) (w 0xaa678189471322 0xaa44a3c5290929 0x22aa154c99108ea 0x264645888af19e2)) (q (w 0x2d9a041c2a90105 0x1b8c45e86231312 0x23c2154c6b9125e 0x2fda69fc7130e22) (w 0xe2c7764ddd84e2 0x3bb638888809c67 0x14642b488850552 0x1ec46ee82909e3b))) (q (q (w 0x27f4001800102e6 0x3c7424a47b19c66 0x2a7c5aa4f1d88ea 0x33bc38f8f2585fa) (w 0x3c944b74f278c2a 0x1a647274f258c2a 0xbf413986e90522 0xd9428c8d1b01f6)) (q (w 0xdc1e783709e53 0xfd42598f290002 0x3ca43d884b89e53 0x37d43e087510f5e) (w 0x3c9c47b856f0b2a 0x3c7448589050c2a 0x320428c83f506ca 0x1ec623a8495092e)))) (q (q (q (w 0x3b5e1b3838b1dad 0x2d2c4e882eb12e5 0x1ae45938f09041e 0x20c78187b09e3b) (w 0x1c445d3887e8f63 0x24fc6ee835c974f 0x3a543ed85410616 0xfd46eec7c10f36)) (q (w 0x3ca624a84971a0a 0x3ca2795c16910ad 0x20c2b885750aee 0x15ea3d8c4750f62) (w 0x19cc3f085951bba 0x34141fa8b770f32 0x3acc24a84971902 0xfe47464ddd84ae))) (q (q (w 0xa467d4e8d9d8a 0x3acc27f8e8c8053 0x20c23a8ddc99f7 0x3dc39747b18f62) (w 0x150462f87d50972 0x3dc05f4ddd87ea 0x107c2f087ca9d1b 0x3c3c1f1818d0d2e)) (q (w 0x1cfc4918d1f0fa6 0x3a34003873b1e2a 0x348c78d8305026a 0xfd4137828f1902) (w 0x5c423a8495092e 0x3dc25c47d392d2 0x27f45298e331a3f 0x37742b785711bea)))))) (q (q (q (q (q (w 0x125c64083f50fa6 0x9bc6918f1b092a 0x1bc42f047d388ea 0x2c326eec1951c16) (w 0x19143834e338dde 0x1ec43e980829e1f 0xf8c75986108f63 0x1cbc39f82450ffa)) (q (w 0xa4c0b98d050ff6 0x303a3e9c28f04e6 0x1f044b8805f17ee 0x91439c4c0f93fa) (w 0xf430881cf0ffa 0x107c25c8cdb006e 0x1f4c6078419082a 0x5cc34782710d9e))) (q (q (w 0xc346828293051e 0x15ec58885e08fa7 0x25c43e187e10322 0x1782607c7c50f32) (w 0x14cc3e94f298322 0x11d424b8c81092a 0x16f432285e88fa7 0xe2c02f83cc9e5b)) (q (w 0x91412b8ee49e5f 0x3a542bd4ee58a66 0x1e643f08ee506ba 0x14cc27f85290f82) (w 0x5941a2835e9dcb 0x1e1c0f487650f46 0x18443e188009e63 0x20a799c6970d9e)))) (q (q (q (w 0x3b9a3d8c7b10fa6 0x2ec25c8b31077a 0x1dba3e9c3710e7e 0x3cd61b88ee78f66) (w 0xdc01e83cf1b36 0x420c84150972 0x366c01e84b89e6f 0x27f43b7838b00be)) (q (w 0x3cde0008f370f82 0x151c2aa8be707d5 0x22c438987811156 0x1a642e14781914e) (w 0x21d4161883c9e73 0x3cee3d88f0310e6 0x358a79ec6ef0d2d 0x23e44ef8f3f8ca6))) (q (q (w 0x3d0635c86e7125e 0x34fc7a0892f11e1 0x18542e14d3f8d72 0x34fc47f89050b7a) (w 0x34fc12b8eb29a7f 0x15a420c841f162e 0x3dc5bc4d3f9b1e 0x95c7658bf696f3)) (q (w 0x6c00b81d1049a 0x1f041f1880f0e7e 0x38ac5bc85771e6e 0x34fe1b28d3f067a) (w 0x3b2e13b8f3d16f1 0x7341cb82ab0971 0x1cfc00d836b002e 0x11d43e58ecb0d2e))))) (q (q (q (q (w 0x5c0e64ecb8aee 0x3cf66c9873f0036 0x14646408d3f10e5 0x11d424a849707ea) (w 0x3cb44814d3f910a 0x12e401d8d9a9e83 0x1dac39880f90326 0x3d0e31181889b37)) (q (w 0x393a7a2c2570ce5 0x2eec3854e4f8c0e 0x2c5c2ef862b0d26 0x151c1f54bbb832a) (w 0x34fc79d4f478aaa 0xfaa69fc0830f62 0x9d434b4f498aaa 0x6f43638d3e9e97))) (q (q (w 0x3ade13a8eb69e9b 0x1fb41b082a70d2d 0x378479e8eb717ee 0x35843e08f370f96) (w 0x125424b85970a4e 0x1b1c79d87b108ea 0x20c2b585710ade 0xf8a153cf4d037a)) (q (w 0x125424b85271e7a 0x15ac15381951646 0x11d479d8f4d0ade 0x2e0a153c1bd0106) (w 0x91c33947ed83f6 0x3d2a591c6690c86 0x6547654b838d62 0x1f0479b8f3d0f76)))) (q (q (q (w 0x1ec423a8ef51e0a 0x6f404185770aea 0x1d3a765c5330d5a 0x72a69ec0fb1a7a) (w 0x386c53f4f4b855a 0x3d3e18186c91e9b 0x1ac40b2876517ed 0xab47a78f3306be)) (q (w 0x5941b042ab8556 0x72c03682231ea3 0x1d9c3d9817906e2 0x1f1c3e582450ee2) (w 0x1a5c1888f131e9e 0x7147a84f138d92 0xdc41a283cf00da 0x7a43da87650f46))) (q (q (w 0x17840c887890f0e 0x12e439980bb1e26 0x363c20c8415083e 0x1e8e18883031e6e) (w 0x3c4e12282551e61 0x1ecc0b2806d06e1 0x73c0bc876f0eca 0x88c67c4f318396)) (q (w 0x3c4c1ae83631e62 0xd8a789cf330d62 0xf3c03681c502ca 0x20143b387b306e2) (w 0x1a2c3678611100e 0x201678985db0bc2 0x1d941b88ea102c9 0xd143d087a50f5a))))))) (q (q (q (q (q (q (w 0x78c126835d06c6 0x1ccc05d880503ca 0x105420f84b919b6 0x1e8c79b8d8f0832) (w 0x320424b87950f62 0x14cc57c8aa90106 0x1d960de8475092a 0x91412682571a79)) (q (w 0x5c4ae81d10972 0x2be455480030036 0x125429984971e6e 0x1e5404187b11902) (w 0x303a3d1c475037a 0x5923d2c3030622 0x7fc1b181d100da 0x1e9477286cf049a))) (q (q (w 0x1ebc3e986971cc2 0x27f43b8877d0ece 0x15dc3568ef50f8a 0x1ec479b87a30eca) (w 0x20c64084970f2a 0x12542998af91552 0x1e1a3b2c1bd08ea 0xd8418887a38676)) (q (w 0x2e0c0b28bf71bc2 0x36643b187cb00da 0x2be478a8d9b0e76 0x107c58b87b11e6e) (w 0x363c20c84b901ee 0x2aa464084971d96 0x20c3ca84950a66 0x1d8e3b28475037a)))) (q (q (q (w 0x91412682550555 0x6c00b81d1039a 0x12e458b8cdb0ec6 0x363c20c8415083e) (w 0x2aa464084971d96 0x11d424a853315f2 0x6f43ca80830eca 0x23f46d68f408557)) (q (w 0x242c0c581951b2e 0x3cf23b1c7c1101e 0x35843b184971e6e 0x15ac49e85950a4e) (w 0x3cec69f856f0ae2 0x20c23a82a70556 0x348a041c1bd0f62 0x20c43842a784de))) (q (q (w 0x5f430c85ca8557 0x1d964c48b4a8ec7 0x1c323cac5d51d6d 0x1e9634e827d12e6) (w 0xca3d8cbb31a15 0xc343694033811a 0x2016347828c8fa7 0x257616182c113c1)) (q (w 0x682554c2cd0555 0xc243c34b838bae 0x3d2468c4c0f85fe 0x358c5b386530ca2) (w 0x2082691c7130d72 0xe2c25c4d3d82ba 0x36663888f1c9a7f 0x10e43038d191a89))))) (q (q (q (q (w 0x258c2db86e31bde 0x34fa6a2c7130d72 0x2e9c4404d3f81f2 0x366e1638870974f) (w 0x25c2730c32312a5 0xb344384ea18612 0x3b2e76988529d6f 0x190c1af8795055d)) (q (w 0x1e243348275066e 0x1ba412582530c0e 0x20ec35b832912d6 0x3b2c35c8ed31086) (w 0x14ac294851908ea 0x203c6b085970b2a 0x149c27f856f0f82 0x25740418eb7127a))) (q (q (w 0x20f453488748d6f 0x14cc27f8d8f0832 0x125a3cac885127a 0x10647628eb787ea) (w 0x11d40998ca114d2 0x1b1c35b893d09fe 0x1064534883c9943 0x328442b85351b1e)) (q (w 0x1e5449e84ff10ea 0xd7a35bcaa90d6e 0x5fc66547958606 0x21cc4ae86b69943) (w 0x39863898e608d6f 0x7c2765cd0d11dd 0x3a32772c25f04ca 0x6c5298b791d12)))) (q (q (q (w 0xa9c1378291092e 0x20f2744c76108ea 0x3d477c4ed39da6 0x3b4e769887c9e27) (w 0x149c3e28e8910e9 0x13fc295856f1ac2 0x366a78ec6b7127a 0x3b4c78e8f318106)) (q (w 0x3adc6c74ed390fa 0x3a243ec4eb789fe 0x13fc75b8ec90fbe 0x7fc5504e8988ea) (w 0x1a3c00d86cf0e5e 0x3bc4cd828f0526 0x2b1441e808301e6 0x13fc6c78419061a))) (q (q (w 0x14cc76985930d6e 0x68c1164aa1927a 0xd5418487730e72 0x1f5413885db06b2) (w 0xa4c20c8421083e 0x150408c82910fd2 0x5c00d80011d8a 0x20f424b8ec707ea)) (q (w 0x13fc04184751542 0x3b4c2c986b7127a 0x1086686884c8347 0x1fd404582491555) (w 0x1d6c095813903fa 0xa4c00d8a530e9a 0x3bc18581531b6e 0x363c20c84b901e6)))))) (q (q (q (q (q (w 0x13fc23a883d092e 0x14d435b8ed30b26 0x172a045c93d0346 0x1a3c0b786cf0c0e) (w 0x125c147829306ca 0x1adc095c30d08ea 0x200c77f86688347 0x33ec3ed841f04a6)) (q (w 0xfd44a685411d8a 0x7f646084ff0a32 0xe247308f3f1175 0x10e445981fd0792) (w 0x230438985b709d6 0x164c28c85690346 0x24f4769808b1e56 0x7f4798808a83fb))) (q (q (w 0x25b45d341fd90ae 0x107c5b385db066a 0x363c0b687130832 0x5442c98569110a) (w 0x3b4c27f893f0d26 0x14d429b86b70116 0x25320b6c93d03fa 0xb1c46087131a8a)) (q (w 0x4cc29b816d0556 0x14642b4808b03fa 0x3b4c35b8289127a 0x5b65c186968117) (w 0x164c49e81a31d11 0x68e35b808b1da6 0x4d418a8e8d154d 0x25a414784970036)))) (q (q (q (w 0x22c153826f0346 0x24f404184750d6e 0x359441e408b910e 0x2b1c219858c826b) (w 0x187449d41a396ce 0xc5600d8f1483fb 0x277a29ac969092e 0x1b94344858d846a)) (q (w 0x1ade30d84611bbe 0x7f23a6c5291e45 0xb3443941fd8e22 0x13d44a6c8710eb7) (w 0x14a44424aa18106 0xf6a5d3c93d1707 0x12d41c185a10872 0x351623a849706ca))) (q (q (w 0x14646efccf11101 0x3a365d3893d1d13 0xd64338841b1ba9 0x125c01f859b1a36) (w 0x35160438d449bab 0x37546a282c71165 0x12d448a803f0e9a 0x43449e8aa108ea)) (q (w 0x22c74682ab09ea 0x13d407b853489eb 0x12d448a803f0e9a 0x22c49e8aa108ea) (w 0x14d610786ea89eb 0x141a3a6c9df0dcd 0x257443a4aa18d5e 0x22c09a887312bb))))) (q (q (q (q (w 0x1c4c38c89029a8b 0x21cc5548d449bab 0x11d476b84969553 0x13d443e4d458a46) (w 0x6c76b8f1489eb 0xa3c149849704e6 0xfc1868ecd08ea 0x125c18a82909d1b)) (q (w 0x161c2c08a0c9d6f 0x6ac2ee887e941b 0x345415f862b0316 0x188c349826d1312) (w 0x343443f4ec79d6e 0x24ec7638ed38712 0x3ac4f088850e26 0x12d4746803f0706))) (q (q (w 0x3bc23a84950a32 0x13d441e8875122a 0x22c09a808b1552 0x1914132868089eb) (w 0xc5618a82929d8f 0xaac78ec2c710e9 0xc2455344f589ea 0x3dc4b4828f0036)) (q (w 0xfc24b84f504de 0x11d45548915096a 0x22e443808b0106 0x19c227ac52b10dd) (w 0x92c1b04aa98c62 0x88c0d04f238676 0x1bbc1a1816c9e57 0x33ea0b6c2b10566)))) (q (q (q (w 0x18fc2498d4504a6 0x204477a836d072e 0x1e64398877f0f7a 0x6843ba877b0efa) (w 0x176411382750082 0x12e449a82b1056a 0xdac24b4d4588ea 0x37f61b58dfc9e63)) (q (w 0x1e64398836d092d 0x176411381a10eea 0x1be471286b30836 0x20c19e896101ee) (w 0x245423a84b5007e 0x20c6a2436d8116 0x2de42bb85750ae2 0x20f26a2c08b067a))) (q (q (w 0x25746a28f3381ea 0x3cde31a86f49a8b 0xaae15582cd1a89 0x21cc155836d12b9) (w 0x34345878b208557 0x257623a8eea86db 0xd726a2c1ff0519 0x2b8474a86f50cc6)) (q (w 0x3bae356830d0d9e 0xd7279dce95168d 0x16da79ec6f51bee 0xd727a0c71f08b6) (w 0x6c0bb4f499736 0xc34367829303fe 0x3d4631a866a9e9f 0x1dc415580831e9d)))))))))) (q (q (w 0x263c04586ad1dea 0x3d4e00d83709deb 0x5c00d81370231 0xf8c1558ef918ea) (w 0x22c2bb857507ea 0x15c41fa8ec5107a 0x263c04585770aea 0x21c449e8ef51e3a)) (w 0x1378106 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,7674638256168252850309),(19,66800826099900788803485832),(20,98967322140813),(25,59243416400319521383055493),(63,905316443633033350),(65,544992735355641897),(69,567520080482197589),(73,544759511306622050728527675525),(97,98416291004548),(101,100067639189659),(103,75868175800576053846638739),(104,86321931657350),(109,86321931657268),(115,117110136283270),(144,1121523314164293729),(149,68725315903541),(154,684598826245988407),(155,4464580492431599509558),(161,1035950524204638342),(182,48851704946348715154568486831868002310),(209,77380661434347724711051454),(243,1040455772025577607),(244,220455974060076),(254,1148557009375428781),(274,30239925592079),(296,32988368936977),(316,15089697890763104739346),(339,391858251249393671),(340,77380661434346625332805686),(341,544992735355641908),(370,14905252968024146075666),(374,1135011022027194523),(379,572019280922140745),(380,1153061707239088283),(394,210474592314458674608302342150),(398,37478951172067865758367772),(401,139100905914525),(407,9664471073),(408,138551150149788),(409,8707881132868618485957),(422,17047216310),(424,9335178533710866424028),(429,77078355872688551347273756),(438,9372026980360896495785),(461,981902929958609095),(497,224306412503116),(512,8855455092055700259016),(517,127008760733831),(526,96113661366432238636785710),(528,7305734904839725170712),(529,1153060609605738557),(530,1035925232349929606),(547,563003284902903825),(565,68009493737162027396350088),(575,14757823148216879308818),(634,9371648620262064889941),(647,139644487065687),(666,9445872506202152607909),(702,12913288357382778961998),(710,1139542110049312945),(711,139653010940118),(712,1148557009912176828),(733,26106183779),(753,1121527164602957950),(814,1144045712428294318),(859,77380587633869975967047861),(874,39881383643390443131807643919503704200),(878,1139548159443697837),(915,851279296895164548),(918,2804229396311381688324),(919,213856219611140),(920,216055242866692),(921,1992356458997280194564),(922,572010484829126688),(923,40134322102277),(924,213858904293420),(925,222652312633348),(926,3318039),(927,224851335888900),(928,7748447747163028619411),(929,21762140573662811898560516),(931,145689183371308),(932,3318025),(933,2619680866042317520900),(934,9445872513898734067886),(936,3252503),(938,9371635122109512581172),(939,3350807),(940,3186971),(941,11342651444),(943,3318043),(944,3350811),(945,132504305901737),(946,9445881516150320717996),(947,3350817),(949,3219749),(950,3252517),(952,3350821),(953,3186983),(955,3252519),(956,3285287),(958,3350823),(959,216057927548972),(960,76471199486013561025331252),(961,1139532216055480524),(962,14757656497436332810258),(963,222105241501740),(964,224854020571180),(967,2271751207637107473949635981131780),(969,2271852728392916064217720206721040),(970,68723637968928),(971,213861052039244),(972,216060075294796),(973,220458121805900),(974,572010485097168925),(975,2576098780501477326252078119567364),(977,1819488887966720044),(978,77077913330979720920457388),(979,3350847),(980,508946894631018513),(982,3219781),(983,3252549),(984,727940178971584252433408524311),(985,3318085),(987,3187015),(989,3252551),(990,3318087),(992,222657145061452),(993,26643054691),(994,217709342736460),(995,27381252195),(996,26374619235),(997,27112816739),(998,33853465129440271045066768),(1000,3318097),(1001,68726725247029),(1003,3219805),(1006,3318109),(1011,3318111),(1012,6644211748),(1014,48851238468252644228370257188305051654),(1015,3219821),(1016,3252585),(1017,138548934582325),(1018,2213848004917117108228),(1021,2213848004917117394950),(1023,1040455772025577641),(1025,3285357),(1026,67623992074276),(1029,3006791),(1030,1153054011731747021),(1033,1148541615004664012),(1034,140202833862860),(1035,9445872513899875238061),(1036,8486403092793753395252),(1037,9445881516151260635312),(1038,14647138180724011745284),(1050,131951059410985),(1158,463922444504809545),(1159,463924093772251215),(1160,8855473083358559150134),(1161,69827377741886),(1162,51682885672982),(1163,563009333223923780),(1164,69825297276990),(1165,4026982453),(1166,3837386676579804168214),(1167,463922444504735766),(1168,139103053717710),(1169,2576009637333004807194080471728132),(1170,130857387319462),(1171,47832447057945),(1172,572024230469492798),(1173,7859263343236157448361),(1174,1153061708313116883),(1175,1153060609606951132),(1176,1153060609002799323),(1177,66498963579883003948712076),(1178,572017629976780822),(1179,51682885394454),(1180,34088551882774),(1181,1153061709319864540),(1182,6174728277),(1183,3557179421),(1184,5570469917),(1185,126456656355462),(1186,1148557009912430812),(1187,68725986992210),(1188,954878033391034500),(1189,65976335400984),(1190,10268082216),(1191,77379369779402714337116200),(1192,192970331111500),(1193,1153061709319733436),(1194,4464621033075656753200),(1195,84119082680392),(1196,572017632124526614),(1197,572008835561603134),(1198,3579091736499086106647),(1199,1153061709319864508),(1200,69827176415287),(1201,1148557008301686972),(1202,8389492795),(1203,3172948079714691497988),(1204,3691421732),(1205,5132068656567198261872026636910624),(1206,62126567981073),(1207,1153060609002799292),(1208,3320765255823988736044),(1209,1148550412171165868),(1210,119861063303365),(1211,9445872513898734067869),(1212,139105066664108),(1213,12818186272),(1214,84116263829544),(1215,815243901798891560),(1216,15089679859869974413318),(1217,105015844151461),(1218,9445872508949925167261),(1219,100617327526020),(1220,140200551833772),(1221,9297843613625530097688),(1222,1153060607593250925),(1223,5839167556),(1224,8117378109642684366900),(1225,99516876472454),(1226,9335052421375286984858),(1227,69825297104947),(1228,139103053660317),(1229,46733808074805),(1230,9445872513899069612189),(1231,9224371956933029240979),(1232,9445872508950126370985),(1233,572010484828921878),(1234,1040445326731427912),(1235,563017030140600349),(1236,62126568054816),(1237,572019278774345760),(1238,436895898602676292),(1239,69827377725500),(1240,1121496920918302744),(1241,69822679744544),(1242,69822679760934),(1243,572025878663045173),(1244,124259109773476),(1245,117112150016204),(1246,1017933926403367090),(1247,5570527285),(1248,46733808017444),(1249,1144052860663316655),(1250,201766424133708),(1251,33854018585810625662386222),(1252,314470623997072400450039939135),(1253,572010484828921881),(1254,69825297047590),(1255,391851654179504153),(1256,1153061709319880926),(1257,900803498021822473),(1258,3320765255821304053764),(1259,2140029502323630850052),(1260,1062973763048087634),(1261,3320792278522472734724),(1262,1135039062660972740),(1263,139100905971886),(1264,756688307261988949),(1265,32989040255012),(1266,572010484829143110),(1267,436900846605959197),(1268,139103389196484),(1269,139103389196452),(1270,1139534964633067667),(1271,14351814601070975533060),(1272,34088551882790),(1273,62871706505693199774892168),(1274,13825794191),(1275,99516339626118),(1276,1126024165750956215),(1277,572010484829167686),(1278,3320765255824928448516),(1279,51682885673030),(1280,69827377856604),(1281,69822679785510),(1282,1139534965237235890),(1283,53332018872349),(1284,6509764630),(1285,756683907134595081),(1286,1148557009107034335),(1287,53332622934041),(1288,50583239565348),(1289,140204578291884),(1290,8744680027829260558468),(1291,508960090381426720),(1292,124259109470341),(1293,77380144857956366622785709),(1294,1153054011731607725),(1295,1017930624781140102),(1296,124258572869796),(1297,16711868500),(1298,563003283896442905),(1299,1121520016099434630),(1300,100067437764742),(1301,68723033899040),(1302,563003283292422169),(1303,114905475416096),(1304,4169401049959085973512),(1305,508946892819054600),(1306,47833453846550),(1307,4169401049959085973529),(1308,100061396803607),(1309,108312969494662),(1310,124258572861613),(1311,30240126844950),(1312,4685909891719534927897),(1313,38387896282777701094899756),(1314,4169292949822187552793),(1315,68727664943149),(1316,508960090515644448),(1317,68725651243059),(1318,130300517498972),(1319,38388007008284184792236081),(1320,1017933926738911410),(1321,218254266122244),(1322,8389058613),(1323,8707881120222623891621),(1324,201764276387884),(1325,6509764616),(1326,13221199957),(1327,60151070112832410555760727),(1328,1017903684128571477),(1329,16711606324),(1330,4685981954810124247065),(1331,391858252256043033),(1332,391859901523484697),(1333,10133700633),(1334,68725651243061),(1335,563017029805252677),(1336,4132561606655657492524),(1337,4132561614353581309996),(1338,1040433780048076967),(1339,105011884277870),(1340,68725986992196),(1341,108310284738645),(1342,1067469673342738564),(1343,217707194990636),(1344,8254881845),(1345,72541747719786263180804128),(1346,436899746289025041),(1347,8389361717),(1348,68725986992181),(1349,4058752127206357917734),(1350,68726725247061),(1351,8523296573793340145704),(1352,3837251568591855493145),(1353,103915996954781),(1354,68725651431484),(1355,563003285440069692),(1356,12214837301),(1357,139103388934308),(1358,68723033915421),(1359,11073454133),(1360,4612109407376003186714),(1361,53332018757661),(1362,954875284611965093),(1363,1623493642813708484612),(1364,4169432591649823129647),(1365,29140279623709),(1366,900799097895395409),(1367,13221142610),(1368,109958746873937),(1369,72845455256526777146785932),(1370,76473782525619976647909458),(1371,122602056810528),(1372,6715317457704702353462),(1373,247715573369208839),(1374,141304224751742),(1375,8117414153834476961820),(1376,9224227824150620070042),(1377,1135039063399170237),(1378,47834460635158),(1379,1153061709319880894),(1380,117651435364375),(1381,92363875885065),(1382,131954817900625),(1383,9371909852130196578344),(1384,1126024165952250003),(1385,572010485164728352),(1386,16711360598),(1387,33854018585804027250196524),(1388,1062973768954380456),(1389,76171182090802696644034728),(1390,9335174030111373131952),(1391,124258908332187),(1392,563017031214342189),(1393,4649007398023202455628),(1394,124257967767605),(1395,32988100558865),(1396,16711360566),(1397,16711360564),(1398,131947905556553),(1399,130300517253180),(1400,1067415241476603952),(1401,1004420378071195782),(1402,9445746397715198877729),(1403,32988570296345),(1404,68725315903517),(1405,8523404684932469547160),(1406,3837251556495415623705),(1407,495453140528291910),(1408,4058752127208035762198),(1409,68725181661213),(1410,572024230469492830),(1411,15503769766),(1412,117657945956485),(1413,118209782145156),(1414,1837535725022232626),(1415,1144046262788087982),(1416,38387490413869084560539692),(1417,3837386689776091471910),(1418,130857387352239),(1419,4058752127206894788649),(1420,38387564232378275183771710),(1421,69827377872990),(1422,1071983720074371111),(1423,1040455769877504071),(1424,130857387352233),(1425,7423673909982550660257605707481129),(1426,1035937873579024425),(1427,1153060609606951100),(1428,1153054009718317232),(1429,572025879736934494),(1430,1153061708313157822),(1431,1067447680156934276),(1432,463918595878494230),(1433,4058752127208035786790),(1434,9445818463006959935664),(1435,4685981960860727042096),(1436,1148555358832672879),(1437,1139540462862303355),(1438,1080961229026295973),(1439,6494006103054195196039),(1440,124258908258427),(1441,132506319429833),(1442,15973802182),(1443,69827377872958),(1444,1135007172124975158),(1445,9445881516150320775340),(1446,1135033560404377661),(1447,309519165997544756919897989124),(1448,1080973869852729385),(1449,138004548583588),(1450,9445872506202152796324),(1451,1148550411634270377),(1452,9445872506201682968733),(1453,4462657519994195737160312458649670),(1454,9261305965378909757502),(1455,508960090381426713),(1456,3136320334185749331972),(1457,4169432588350818648072),(1458,31131979875570177766735876),(1459,1153061709319749822),(1460,1787959290313760772),(1461,69825498669118),(1462,1837530776884428881),(1463,222855504012169960378616438788),(1464,1153061709117513823),(1465,62126433837088),(1466,3173083187703512612868),(1467,4575283472122610548780),(1468,47832917008403),(1469,34088551653395),(1470,53332421550148),(1471,68725181653069),(1472,572010485097603104),(1473,138544975421525),(1474,1148540514956067020),(1475,539798683504857145109157920908),(1476,391851654649405465),(1477,617050326775963684),(1478,1153060607593251003),(1479,69822679752751),(1480,247725470047715335),(1481,508960090381459488),(1482,328785314934104086),(1483,563003285440167968),(1484,8389361723),(1485,69827176046639),(1486,69825296998447),(1487,74960337607122626161082516),(1488,167679415926828),(1489,33853243727977340482420752),(1490,1148557009375576286),(1491,138544975372373),(1492,1148557009375445182),(1493,1139542110049312935),(1494,3837386676580274069545),(1495,30239858483222),(1496,68725651152941),(1497,468430992672219143),(1498,22542136057861),(1499,3837386691975651647561),(1500,3837386691975785865248),(1501,633902377325937933076073472041),(1502,9445881516150924902576),(1503,12396716470724299653136),(1504,1153060607123431581),(1505,69825297080375),(1506,8523595835),(1507,130857387614409),(1508,1148550411634532553),(1509,12684083232),(1510,3837283095438648746009),(1511,572024229395554336),(1512,69827377455136),(1513,40134926139417),(1514,247720521641435143),(1515,631425591586668718407550746814),(1516,2029367050631890780169),(1517,8117535783463230546077),(1518,105011884277854),(1519,14610325770565971460142),(1520,572024229395554366),(1521,69826370846779),(1522,139103053717532),(1523,9445881522748665897167),(1524,1148557009375109293),(1525,8154420226473410658320),(1526,1148557009375428796),(1527,855784546460942375),(1528,4685936918815998361673),(1529,15053047628335000698926),(1530,68725651497020),(1531,222105241526313),(1532,69822209974304),(1533,1085494518957400239),(1534,4648863265240792809516),(1535,1148548762098712766),(1536,999917329072046230),(1537,38386863166017186210103340),(1538,9335115471767049961629),(1539,139105066926284),(1540,116004651442244),(1541,131400163344478),(1542,1153060609002537147),(1543,222105442885678),(1544,1824027674583752780),(1545,1783495277937418316),(1546,8523287566048020906046),(1547,1148557009912430780),(1548,121502545199136),(1549,9408965499558397796542),(1550,563003286044188704),(1551,563003286043754525),(1552,999917328869679127),(1553,8523395679381877997718),(1554,9297978721614351212598),(1555,68722698330144),(1556,8523413684433464918150),(1557,77380661420845722727334094),(1558,77380661434356521609445582),(1559,66498484090639526938181777),(1560,9445881522748665798861),(1561,14631403599),(1562,1144046262788169902),(1563,3837359659931050475552),(1564,328780366661992455),(1565,549493036985049138),(1566,12027664488512367419431),(1567,33853944681730844303654916),(1568,792726454291169289),(1569,56628540227631),(1570,2089231806845254059076751080964100),(1571,468430992672694351),(1572,5172564151737207253092909745405990),(1573,1148554810150936802),(1574,68727664902197),(1575,436900845800652817),(1576,436900845800595473),(1577,727939573918184966781059522583),(1578,53332622876701),(1579,69823015346208),(1580,508963389319012425),(1581,572019281996005438),(1582,1035937876733272169),(1583,2515256503451196037407840697286660),(1584,990912328840544404),(1585,132506319233197),(1586,8855193826645483528232),(1587,3837386660635610390535),(1588,1121527164602957921),(1589,15839584420),(1590,15839584452),(1591,127006882062471),(1592,136905171460193),(1593,4685981953163004616783),(1594,1842020078028251140),(1595,232759931426677612220204130308),(1596,9445872506202488479932),(1597,563003285842878496),(1598,4612194978516762697760),(1599,68725651120160),(1600,6376087637),(1601,137454457340082),(1602,53328260309000),(1603,436899746758762521),(1604,53328260309014),(1605,572010484829167645),(1606,77077913344508114605703313),(1607,76473450434700800018350225),(1608,1071983720075485385),(1609,1148544913740783817),(1610,9445881521099398504670),(1611,9445881514501254799550),(1612,9445881516150522241214),(1613,1067452079008948356),(1614,9335178530960543547549),(1615,2140029502325107499012),(1616,127006747828393),(1617,127007888842916),(1618,129756667912356),(1619,1139548159443837116),(1620,9335178538108174377117),(1621,1148557009912316094),(1622,53330475032593),(1623,1076417492459208774),(1624,69827377741879),(1625,549493036112338997),(1626,572024230469492791),(1627,139104396001444),(1628,129757540229301),(1629,328780366661992465),(1630,572025878663061559),(1631,3691421725),(1632,127007083274375),(1633,34088887230489),(1634,572025879736934462),(1635,77380144857966262831538351),(1636,138554573168781),(1637,15503753380),(1638,1139534415481462938),(1639,69823015346224),(1640,9408852908469007302810),(1641,69822679760918),(1642,69822679785494),(1643,572004985123282969),(1644,508967238012313617),(1645,508967238012370985),(1646,1139543211976859805),(1647,1148557009375109277),(1648,9445881516149314232496),(1649,9445818463005751771311),(1650,53330475188253),(1651,9445881516149381390512),(1652,950367285595668612),(1653,1067415241073754160),(1654,626473225859542464713911304240),(1655,1139543211977179324),(1656,140204713058524),(1657,1148557009039925461),(1658,12012978229),(1659,1139548160517439581),(1660,30829748465705265861550086),(1661,307043285734533586578026397724),(1662,423386197419933718),(1663,8301958157414907936913),(1664,1144046262788145329),(1665,1837528577726980174),(1666,3557138473),(1667,38386715538020300621275180),(1668,9335174030110164943016),(1669,727940178971584252433408524294),(1670,127006882062505),(1671,10201341985),(1672,13429720619805472890917),(1673,1080990362527146057),(1674,9445881522748464226476),(1675,423386197889835033),(1676,9445872513898734149806),(1677,2545920927288229289990),(1678,127008023060646),(1679,391858252256043027),(1680,131957436235919),(1681,9408979015306290381018),(1682,12027736547755672788998),(1683,121504558719036),(1684,139103388999853),(1685,1148557009375518910),(1686,468412297619251205),(1687,9335178463333262827537),(1688,4021858626415561875526),(1689,1153061705090981983),(1690,1130525566690705558),(1691,77077802650529023699435670),(1692,572025879535558743),(1693,563003285104230429),(1694,702640708921819161),(1695,391858252457369607),(1696,1076477972109123718),(1697,571996610354761197641585180806),(1698,490925348289396781),(1699,990909030104375444),(1700,1148554810352263394),(1701,1139548160853287132),(1702,508960089911697440),(1703,1148557009979580604),(1704,9445872513899069669533),(1705,129757876035797),(1706,105181121517887267174752284),(1707,572010485164728345),(1708,4685909891720273322016),(1709,9445872508951267483824),(1710,1153060609002791125),(1711,68727060406304),(1712,1837521980522930254),(1713,1148557009174143198),(1714,423386199433338905),(1715,1153060607526084765),(1716,2990417),(1717,1153060606586691772),(1718,40134926082070),(1719,391853303446970393),(1720,995412079304810661),(1721,8707881137816957681861),(1722,47833453633555),(1723,463918595274121235),(1724,33539064520742),(1725,3837386668333064380454),(1726,4058752127208774099017),(1727,47832447000584),(1728,1144046262788169905),(1729,1148557008368713906),(1730,9445872508950931742893),(1731,6644531285),(1732,10846928735012546469897),(1733,423386199231766547),(1734,255042852133805447216663412740),(1735,4649011904371877331020),(1736,999919528229519510),(1737,47832447107091),(1738,563017029335531597),(1739,13503584176538181550119),(1740,1148557009375445188),(1741,12282175528),(1742,1747425245675167748),(1743,139652338819167),(1744,85771571437601),(1745,1148557009912447198),(1746,309519165997522238921828179974),(1747,9408852905719624155286),(1748,77380144799411770892746909),(1749,508963937866604583),(1750,307043285955930541509908742220),(1751,68727664771117),(1752,84023517582450822507331602),(1753,69826371084375),(1754,38386900045993434027507756),(1755,4027015221),(1756,123709689569425),(1757,1153060609606779053),(1758,1022438075987951764),(1759,53332622811168),(1760,1139543212849496240),(1761,9482747966750479745108),(1762,1080990362929848399),(1763,30829305680793252013326340),(1764,191870819483724),(1765,307037240588872628475169177628),(1766,7896165820435117293640),(1767,3837386691974174941191),(1768,1085498366040055973),(1769,17531416839961858464342022),(1770,1157565307067269232),(1771,4169459613798484222000),(1772,436899197473169440),(1773,572017632325853246),(1774,314468205850253729818286137385),(1775,140204712886384),(1776,1819487238497837088),(1777,3837359664329499680836),(1778,68725987065885),(1779,1153060609002700976),(1780,29017651170518961356374044),(1781,4686022496006420889679),(1782,572004986935435337),(1783,103915929854108),(1784,1040455773166289031),(1785,1040455773166313607),(1786,1783478785128718412),(1787,13503521126143398363185),(1788,562996686692458525),(1789,9408965508355497320620),(1790,27203967239142594794635270),(1791,391847256133115929),(1792,9371909829592087273534),(1793,963883583378350217),(1794,130857387704455),(1795,30830929165428868883472390),(1796,459421593857802316),(1797,463904850171043881),(1798,309519165997544756920166334510),(1799,4058752127208035786803),(1800,3837386668332997222408),(1801,130857387212871),(1802,4827785482278566801817606686490711),(1803,954875284611965077),(1804,3210048751038498021398),(1805,1787996129121157170),(1806,423386199232012307),(1807,12683968544),(1808,28715308994614063085436932),(1809,77379554490085665703985309),(1810,572008833883758630),(1811,1328595429071634469),(1812,121501739794500),(1813,4685941425714160394281),(1814,224854221955118),(1815,53330475089945),(1816,4685941425713019543593),(1817,123315119533106292343693362),(1818,824256599484260375),(1819,161082346160172),(1820,68726725238869),(1821,463904850170945558),(1822,3837251556495415607321),(1823,1035941177416278183),(1824,279808000370424894123485380652),(1825,69827377856572),(1826,69826371108919),(1827,572025879736934455),(1828,2576175538225075449395465706487852),(1829,14160724053),(1830,14647043587536429703177),(1831,124257968168997),(1832,17531453733450004876681220),(1833,810742502202318997),(1834,30238717452307),(1835,34088820334630),(1836,572024229798355023),(1837,3099395315889243996164),(1838,314465485176787228646323568644),(1839,25993897608793307228454916),(1840,9408979012007419560093),(1841,2140043011473245519876),(1842,8523726907),(1843,8389091381),(1844,3837206520499544596488),(1845,143617668984422448746939432964),(1846,62126568210473),(1847,68726725271643),(1848,15053106176229332729888),(1849,68726724976693),(1850,1639378441399312428),(1851,14610393325660497461292),(1852,27203708975711765798461486),(1853,68727060545581),(1854,4169459613797343174701),(1855,508967238012370989),(1856,13221158997),(1857,1819516375757365292),(1858,436895898468458528),(1859,391843405828792327),(1860,140204712001629),(1861,30829748429675369062522886),(1862,4612077878328978481175),(1863,12818284576),(1864,4612235519711716900941),(1865,887266307572621385),(1866,222109872152620),(1867,563017029469773901),(1868,572019281995743291),(1869,15053115172981817532478),(1870,91813382119446),(1871,554003234286264358),(1872,27203708975711765798494254),(1873,31435871762645741338026025),(1874,14647106637931078631428),(1875,468430991934283783),(1876,468430992672546863),(1877,2287666511357753573417),(1878,4169432579004164341805),(1879,53332018634781),(1880,47831507476487),(1881,508963938873499696),(1882,62126567923729),(1883,25692699257127271913373702),(1884,140203907670214),(1885,1148557008301703358),(1886,14905541229188972404780),(1887,1783487578738401321),(1888,441403896880578610),(1889,572025877991931983),(1890,37480242601799905253621788),(1891,77380661380311127124451497),(1892,12839492374438441771036),(1893,8265033158364754657376),(1894,68725584339004),(1895,727940178934492589958258294790),(1896,123709890871453),(1897,7305734904835362857031),(1898,3557064733),(1899,27204041057644087159070738),(1900,76473265944723366846775390),(1901,69827176546359),(1902,76471273520688934880198684),(1903,2576173057811192995662985037332508),(1904,77380587593326032837394460),(1905,117270416693082401068769324),(1906,132503634845865),(1907,2662693),(1908,572019281391763503),(1909,1819524076835577909),(1910,141304359002224),(1911,1153060607593250939),(1912,3837197513300155637768),(1913,2804224892711754342406),(1915,37935298846725),(1916,47834460266518),(1917,4685936904520669257750),(1918,508966138500743185),(1919,1639378441399410732),(1920,69825297096763),(1921,756661917842055193),(1922,1783494178157273166),(1923,9335047906772287815708),(1924,139104395755684),(1925,19663732835),(1926,34088820146205),(1927,9445881521099398504638),(1928,1148541615004565708),(1929,47834460512281),(1930,3136315827283694764036),(1931,9335070436322008604836),(1932,123709890199580),(1933,30240126869509),(1934,11342651446),(1935,563000536124137532),(1936,68726725247027),(1937,62126098341920),(1938,9445872508950931865653),(1939,9335137992517053087797),(1940,4058752127206894723113),(1941,10847144917140509089798),(1942,140203907670182),(1943,3837314620635906121735),(1944,46734747705349),(1945,83568722632727),(1946,1319596477093814276),(1947,572024230469156911),(1948,16846258372),(1949,1819524076835553324),(1950,906210496653181138926179958844),(1951,9408979015306290380975),(1952,76473450434700800018735264),(1953,9335119953376042066052),(1954,508966138500743209),(1955,139103322218702),(1956,572024227046588463),(1957,31434395847458016482066455),(1958,36876001003364285214474284),(1959,10773461556074639695912),(1960,4685981960860726591535),(1961,1459208065542299685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab4782876d1e9d 0x12d458d841b092e 0x20c23a849508ea 0x3bd609b82ab0116) (w 0x1ccc18482731e99 0x317c19f86b31a36 0xfc1fa84751dbe 0x3d361c4836b178a)) (q (w 0x3ce27a7c30b1a35 0x36ca7aac92f0c2a 0x317c19f8c7517e6 0xdac1fa8edf1e9a) (w 0x2dbc7a74bf38712 0xdac01f83f50a46 0xa4c0ff86728a47 0x4643cf835506ae))) (q (q (w 0x3b7c7a68bf301de 0xee46f683bd0a46 0xfc1fa808b06d6 0x4dc48a8475096a) (w 0xd5414945238556 0x3bcc78a81190036 0xfc1fa847501de 0xfd476f883d0f3f)) (q (w 0x1e7c4cb4b6f8b26 0x2fce01f893f1e9e 0xaac045852316de 0x245423a84b50b26) (w 0xb1c4c78ef5026e 0x9cc0bb829096df 0x1ccc3b88c5f8612 0x20c2918d611a36)))) (q (q (q (w 0xdac48a803f0556 0x11d425a808b1bda 0x2c4437c4523826e 0xc2468d47339d2a) (w 0xe3c1fa87c10e66 0x31dc2104733807e 0xe0c1c48ecb0a36 0xdac23a84b51bda)) (q (w 0x1e7c76f442187ea 0x346a3cfc3f51096 0x106c2d086f906aa 0x1cce3998e070826) (w 0x2fcc3cf851b12ba 0x12d401f83f5178a 0x108477a891508ea 0x263c5b782c70556))) (q (q (w 0x108643a808b026e 0x1cca3cfc7770f89 0xfc28d83f5178a 0x1086210893c8e67) (w 0xaac7468523092d 0x245423a84b51e06 0x2782291c1370842 0x20c291888d09d6)) (q (w 0x148e23a84950842 0xa3c4aec1fb02ed 0x9cc3b889e18522 0x37b41b58ed71ac2) (w 0x263c399851b08ea 0x245425a8f030116 0x11d42918893026e 0x125404184210556))))) (q (q (q (q (w 0x1df4719413788ea 0x12cc1c4816d0562 0xf22210c26f08ea 0x37f41f1852387e2) (w 0x12e479880f70e7e 0x11d415380830842 0x15dc2ba82ab026e 0x175c1cb44218116)) (q (w 0x1dec37787bd0d2e 0x12cc0b682b30562 0x6c4ea416d8aee 0x3dc24b829107ea) (w 0x15dc210816d0972 0xa9c13780830aea 0x4dc155808b08ea 0x29fc1a18e9a8107))) (q (q (w 0x6c0fd873f14a6 0xfd468d82911e02 0x27fc48a80f7092e 0xa9c137810d0106) (w 0x4dc155808b08ea 0x22c04181348117 0x20e23a8495026e 0x21ca045cb0f0bd1)) (q (w 0x206425a41358582 0x5b61fa8ec4826f 0x2ce2155c0831105 0x37f424b44218ad2) (w 0x1cce38789528baf 0x2a6a4a9c71d1aa1 0x15c448a4b3982fa 0x2fce32485e896df)))) (q (q (q (w 0x1a12542c1631509 0x277c370825f0c9e 0x354631181f09a37 0x312a719c1530225) (w 0x29f42e24e8d8ca6 0x17140178a7c9d97 0x86c0f84a7d8b8e 0x3b7e2b889129daf)) (q (w 0x2822706c6091c19 0x3d45b74ef581ea 0x3d3611386f49e07 0x220a7a7cdab1b8d) (w 0x27727abc083059e 0x8f41914f598702 0x3d5e7ab88729eb7 0xe3c7aec5770969))) (q (q (w 0x185c1ba85ca9ebf 0x3d8e2de8cb69ec3 0x102620485090ac9 0x2fca7b2c5bd1a91) (w 0x1a6435e81f114ea 0x3d2619f8f489ecf 0xc347b4ca811899 0x3d461258f509ed7)) (q (w 0x17b27b6c05d0229 0x19441d74f6f8c56 0x3dce23a8b309ee3 0x20f27bac01b1335) (w 0xb241554f7785a6 0x3dee65e88869ef3 0x27ea7bec48d1905 0x18cc4b849fb8712)))))) (q (q (q (q (q (w 0x3e06664814e9eff 0x3e0e299852112e1 0xe027c2c2d30555 0x18643424f8788ca) (w 0x246c43a4f898c96 0x3e167c2883c9f17 0x3de67bc8a991ead 0x246c6ff8355124d)) (q (w 0x3de416488c11f1b 0x3de61558f571f0a 0x3e3e137816f0521 0x275a6c6c3931b19) (w 0xe0c7b74f91833a 0x15d43598b049edf 0x3e407b84971bfa 0x3d7e23a8f5f1662))) (q (q (w 0x27f27c9c16312d9 0x12540018f958a4e 0x1da27cbceb7092e 0x5dc28d81290eb2) (w 0x3dc05f830905fe 0xa3c14884950006 0x11d4503826f1d6e 0x3e560008f948eb3)) (q (w 0x3e6624b816d0929 0x3af27cdc73b1d29 0x5b42a086330fba 0x3af6124836082db) (w 0x3e7619b833b13ad 0x39823d1c3370f45 0x18408c4f9f8ab2 0x3e8e23283ea9f43)))) (q (q (q (w 0xc544cd4fa588b6 0xdd479c86e2862b 0x541494fa78c42 0x3de438e887c9f53) (w 0x1c3c2874fab8556 0x3eb67bc82ab1f56 0x3de4155871b1101 0x3ec616488749f5f)) (q (w 0xd9466542ab8556 0x125c77b8f149f67 0x3cc7d78a4908ea 0x3e140b0811301de) (w 0x3eca78acfab1f5a 0xb2c45d4fab82de 0x3b162218ec49f5b 0x27fa4fdc9fb10fd))) (q (q (w 0x1a4c4f049ff8712 0x9bc23a8eb69f5f 0x3ece5b780f701f2 0x3e127dac3590ce5) (w 0x3ede1558f5719ae 0x34627dcc0f71d6d 0x2d9c6918f3f0a8e 0x108c1474d238d72)) (q (w 0x1a6474085c68847 0xbf44b486e702de 0x32fc43785591236 0x37fa79fcef511ee) (w 0x15a479f8b67066a 0x3edc1558f851aca 0xaae78a8f791eae 0x21da78acc0b18d1))))) (q (q (q (q (w 0x389c0d04f5789d2 0x248e0b989229c4f 0x12e26eecddd0969 0xfaa7bcc5e70706) (w 0x109c2db4f858caa 0x10cc5b34fb7885a 0x30a25b3c6b90e0e 0x62c5834d419a82)) (q (w 0x37f27dec3831f77 0xa4a7dfc5770aea 0x3bc6fe4fc185fa 0x18843714fc381e6) (w 0x3f1e07c84b69f8b 0x171a7e4c1b5001d 0x171a7a1c5c31e86 0x1bca7e5c379030e))) (q (q (w 0x2d444464eef9dde 0x22042ff88709f9b 0x2b961b28ae49f9f 0x3f4644e85ff1209) (w 0x213a7e9c6530bd1 0x3d8a7eac83f0bfe 0x10244af4fd782fe 0x22542ff88f88813)) (q (w 0xde40c08cca9fb3 0x146434c89d89fb7 0x276630a896f164e 0x17aa7eec2351629) (w 0x18844af408b8116 0x3f863458b049fbf 0x1cb27f1c4691bcd 0x1cb6077898f1dee)))) (q (q (q (w 0x257448d4fe581e6 0x1464792495d92d2 0x263c7d589689fcf 0x3b1e30e8ec69f57) (w 0x3f4e0f88a751fa5 0x1b9a4f4c37513d1 0x18740f84fe98a9e 0x1af45fd86eb1fd7)) (q (w 0x1a027f6c6e70d32 0x32427f7c61d0412 0x8bc3404c918c8e 0xcac3268d149fe3) (w 0x193c33f4ff38646 0x3fc611d8ff09feb 0xf647fbc2070d11 0x31b41eccad90b8a))) (q (q (w 0x16f46368d730b7a 0x3fe628c893c9ae7 0xf642e14ffb9a12 0x3ff60a9886487b3) (w 0x3fde56c8ff70b89 0x3ffe56c82070b89 0x1ba27fdcffb1105 0x3dba800c6bb0a9e)) (q (w 0xb2c27950038316 0x1bcc19c8b10a00b 0x2fec0f850078dee 0x2a92804c6990d7a) (w 0x1a642e185c51ad6 0x402e30a871b164e 0xc8a806cd050ff5 0x3c52807cd150ca6))))))) (q (q (q (q (q (q (w 0x2b1a78ac6990d56 0x8cc13550118cb2 0x462119c0b5015a 0x303a809c06902ba) (w 0x18d47bf50158e76 0x104410d89709eff 0x1af431183eb03e2 0x405e37386eb0d76)) (q (w 0x406617e830905fe 0x1b9a80dcfa706c6 0x406c46986b91c3e 0x376450785190a4e) (w 0x1af46a84e1f82c2 0x1b9c375821b1aa3 0x1f041b182fd181e 0x95c49e85190a4e))) (q (q (w 0x387c2b781611bb2 0x13bc41e4e1f84ae 0x21dc4408e1f2037 0x407615282d49c3f) (w 0x21dc80fc4e910f9 0x24f41378422a043 0x3fec70f90208847 0x12547ca84969c3f)) (q (w 0x2af470f4f959f2e 0x18842b086e29c3f 0x408e165883c9f2f 0x23e270fce1f10e1) (w 0x1b9c3558f15200e 0x376418a82fd0612 0x11d450785270a32 0x58408980ef01e6)))) (q (q (q (w 0x1f0474a50078ae2 0x3c5437986f71b8a 0xbf418486e70d56 0x1464293825706c6) (w 0x58450790071bb2 0xcf47054dc58ae2 0x146c7d390169e2b 0xbfc24a85190a4e)) (q (w 0x401e23a82fd0612 0x405e371869915b1 0x401e42190071235 0x401a812c5f5166d) (w 0x401e6e2902309de 0x3bc7d390190629 0x376428c852701e6 0x11d40b08a0f0226))) (q (q (w 0x13bc41f4dd98ae2 0x22ca6ecd0071bb2 0x37144228fb30596 0x3e6a6e2cdd9111a) (w 0x376612b8361176a 0x1fea7cdc0f31229 0x371480f4fa7867e 0xcf443a4dc590ee)) (q (w 0x3fec6e28e1e9f67 0x401e20e828c9b8b 0xd8c07783091bb1 0x15c40b08f9b0226) (w 0x21d4440902304ae 0x2dbc7e38fb89bb3 0x15c423a8dd904de 0xfcc5bb4dd990e2))))) (q (q (q (q (w 0x1c746ec887c9f37 0x21cc7fd8e1f1b8a 0x376602d81169b8b 0x350270fc16117a5) (w 0x18ac66d4fb98012 0x11243008c711f8f 0x27fe4ff887ea033 0x368a811c8812032)) (q (w 0x17c6fe4fc79f8e 0x15a47e3850ea04f 0x408c44084490c02 0xfac1918fe89f8f) (w 0x3f1e7e388709fd3 0xfac0f886551629 0x1aec35e86210c46 0x156419186e70dd6))) (q (q (w 0x18ac303866ca047 0x16f40f58b1515b2 0x1bc0a981188cdb 0x40ae0b580b2a053) (w 0x10e42268e031072 0x19b45838655047e 0x408c0d88b151fba 0x215416a902910de)) (q (w 0x18041db84ad09da 0x22047e388f704ae 0x1ae47cb8fe88cdb 0x16f462586530ca2) (w 0x219465f88b89fd3 0xedc256848f200a 0x16947e283eaa047 0x3fa48118d230b02)))) (q (q (q (w 0x1ae42de8c4b0ca2 0x3462336c66d1f8e 0x35443754d239ff2 0x348a6a8c3230dce) (w 0x15a46d18cab047a 0x1ae44778389096a 0x8f47cf4d2388ea 0x27fc2b48da31956)) (q (w 0x159468c4d239a46 0x30ac11e83e507d2 0x12d42b48da31956 0x11d424788ef0712) (w 0x2d9c8084fc58d72 0x3fa6175832c96cf 0x3fe435c89631b76 0x3f144ff85691956))) (q (q (w 0x3f1c33688871a46 0x3ecc37c466d90e2 0x123c63890050c56 0x27ec2b883b7095a) (w 0x3d0a4fdc66d10fa 0xebc0048d238702 0x405c58386550c42 0x35440f581b1162a)) (q (w 0x12b424785bd05aa 0x13b44fd8559076e 0x40a44274dbb93f6 0x6d41d74fc590d2) (w 0x3f1e32d85e90bce 0xfa4246800b1a45 0x37bc19689f91f8e 0x1b8c37386230c42)))))) (q (q (q (q (q (w 0x14d454d4fc78b7a 0x3e1458a45358c46 0x14d480b81f10c42 0x3fe47e386bb0d7a) (w 0x36ec2de84ed05aa 0x1bb41db84ad091e 0x40326ddc9fb0cda 0x3e627c2c73b181e)) (q (w 0x27fc2bb857508ea 0x27fe09985930d8e 0x219c426830b15ed 0x3dcc7e183cc9f8f) (w 0x17227e1c38900de 0x3f0c41e5005841e 0x3f1c48685770aea 0x11d47e2860104ae))) (q (q (w 0x17ec1c48ddc9f87 0x377623a88f9117a 0x3eb64338cbf1f59 0x37747d68f5f10e9) (w 0x36ec4ff8fc30596 0x19b6438866d13f6 0x375a4fdc05f1461 0x36ee12b89ff8c02)) (q (w 0x11d45f8901910fd 0x2af638e8abd10fa 0x22025f8c4430791 0x303a336c66d157a) (w 0x19b44384abd8496 0x19b67fd8dc510e6 0x2c526e2c5591aa1 0x18bc7204ddd8ca6)))) (q (q (q (w 0x103e048840e9c83 0x18841ba856108c6 0x3d7e0b8828c88c7 0x1232288c5110261) (w 0xbec289c0cd0a26 0x73a7d6c28113f2 0x16246c84fc380be 0x2f9e3898be69b23)) (q (w 0x3f8a6adc71f1ab5 0x17c459b4fc58e3e 0x3f1e2fc8e10966f 0x22ba7f1c7111fe5) (w 0x6646bd47818f02 0x31ce20a8c729af7 0x37e2779c03b1de5 0xb143364df98632))) (q (q (w 0x3fee0a989269fe7 0x24f428c897710ca 0x25de38786b91dea 0x32a42748ffb10bd) (w 0x20f443a86b912ee 0xb443368ff3110e 0x35bc43a49778cda 0x403629588569953)) (q (w 0x32a4808c2d11079 0x19b47f9897710e2 0x185465c8b2692ef 0x3d45b7901e9953) (w 0x3fcc808887710ea 0x21d24bbc66d12ee 0x27525b7cd6f058a 0x19c24eac44300ce))))) (q (q (q (q (w 0x2dbc8084f9b9f36 0x3fce12b888096df 0x404630085fb11f1 0x19b44bb8b6f10e1) (w 0x25de4fe84968cdb 0x22c25b7cfb10cd9 0x3bd443e4f3f9e7e 0xb4c41e8b6f202f)) (q (w 0x3faa5b7cf570cda 0xc8c37386eb0d7a 0x3fae66b88729eaf 0x2f9c811cf4719e1) (w 0x3e7c7fd885aa05b 0x17cc45485bd1d1a 0x1b1c15584230f02 0x405c38e8f3f0d72))) (q (q (w 0x2dbc7bb8fb11dea 0x1ac08c42ab8cda 0x3fac7d8442382ba 0xb3c33682ab1eee) (w 0x100c37142ab8cda 0x1e0634e82be8cdb 0x220a42dc6990dd1 0x3ce437442ab8556)) (q (w 0x34a25b7c51906ca 0x303459381f10d32 0x3a3633f823513be 0x18fa79cc2030cd5) (w 0x27541e6480b9016 0x72a4eac6010792 0x29643214f3f8bea 0x3ec60b982909f3f)))) (q (q (q (w 0x3f122c6c58d0cfd 0x58441d4e8d9d1a 0x56c62b4feb82b6 0x40be0ca82b29ff7) (w 0x40c6034815d022d 0x40ce08b805707b5 0x16f47d68ddd03e1 0x8dc79650359312)) (q (w 0x8c4284870aa06f 0x185435b86810aca 0x277c3268cdf125e 0x1ade38886b9164e) (w 0x40e62de86511895 0x40ee129824b0f11 0x170a81ecf971029 0x23fc30a85bd155e))) (q (q (w 0x20c23a889d0bf2 0x2dbc24a4aaf8556 0x23ba5b7c475131e 0x2dba81fc8930bf2) (w 0x2ad2820c3290c2a 0x34a42e1829b2012 0x2ad630a85bd18d6 0x322c42c85f910cd)) (q (w 0x11d48208ab5207e 0x20c35382db05ba 0x1adc62e50418556 0x410e5f489891a56) (w 0x20c8219041155d 0xaac35382dd05b6 0x17e444b4aaf891e 0x277c81a50418be2)))))))) (q (q (q (q (q (q (q (w 0x34a47e886b91bba 0x410e8208fd90b7a 0x411644985ff11e1 0x44c01f85270e59) (w 0x41144f28d5702c2 0x12b45578fd52086 0xb740418475091e 0x1cb615586a705b6)) (q (w 0x180c62e8ab5112d 0x11d439683b70bfa 0x1a9c16d82dd0106 0x4024654472d8556) (w 0x23fa557c5bd1a52 0x3a3255ac89d0bf2 0x18545578c5d08d2 0xb6c16e80830e3e))) (q (q (w 0x1cb639682ab0d4e 0x2abe5a88c651f99 0xaac041872d1f9d 0x18747f786e48e5b) (w 0x1c4469586451312 0xd545404c658d72 0x1684540c6f30df2 0x15c44f284130836)) (q (w 0x146c7034e8d88ea 0x12dc01f893d0a4e 0x15c44f28e8d08ea 0x400c37c4fcd88ea) (w 0x3f562b889e51c4a 0x18542de8e810b85 0x410e64883ea9fdf 0x33c21e9c3d31291)))) (q (q (q (w 0x13ac81f49499ff2 0x31741db88a91f9a 0x3e527fcc2ab0106 0x173c6d986f30d1e) (w 0x11d42b889e51d1a 0x13ac4494e8d8106 0x3fe42fc897d1d1a 0xa941618949156a)) (q (w 0x3fbc62e83b70e5a 0x19fa4a4c2ab0106 0x2c9c23489df0c9a 0x185435c87110d6e) (w 0x219c1948b6e8d6f 0x25f2645cc8b0c2a 0x322c2fc85cf1c8a 0x20c23a857113ca))) (q (q (w 0x2762645c2ab0512 0x1c7c2348fc50b1a 0x1adc55a8c8b207e 0x3fbc62e894905ae) (w 0x1a9c23a848f0c2a 0x163639682ab0106 0x40d4311900107d5 0x1cb66ee86b90646)) (q (w 0x25261858ae5131d 0x16344eccfcf0105 0xcf47ea458d8556 0x16f452b8c6a95cb) (w 0x34ac763898894af 0x286c7e94c8b8e22 0xcd437c4a1b9dca 0x17b4350862b057e))))) (q (q (q (q (w 0x12dc1c180eb0bd6 0x12da722c57113ca 0x15c457289e50e96 0x3a3667888868e97) (w 0x1c4479681d31035 0x1a2240dc61518d6 0x28be1b18243145e 0xd94149816f1e11)) (q (w 0x11d45b7849705fa 0x173c25a4b6f8c2a 0x2dbe5b788729d8f 0x151c2aa8be707d5) (w 0x46477989e497cf 0x44c2cf80ef0a4e 0x15c423a8161131e 0x5fc7408f089f2b))) (q (q (w 0x7c25b7cb6f0b1a 0x1b9a5c6c9df171a 0xa9c3ac4fcf8d32 0x8f41b6475988ea) (w 0x215c15f872d06db 0x3434590842f0356 0xa447e988b08e5b 0x14ac396826d0502)) (q (w 0x170c24a816f0c42 0xd940758e451996 0x123c256898f158a 0x2ce40d58b6f08ea) (w 0x163468683830b7a 0x3be40b08fe48e5b 0x11d424a83f5109a 0x58477b4ef9931e)))) (q (q (q (w 0x17c4487884f13fa 0x1cb428d8d131df2 0x12541fa8b6f0106 0x21f4155898f08ea) (w 0x3bde5b788808e5b 0x3bdc77cc5f110fd 0x22a277bc2ab0106 0x16327f2c8ab0be2)) (q (w 0x23c2396c72d058e 0x3a7f7c8ef0be2 0x330435283eb0916 0x3f3446186b91926) (w 0x22f413685fd1166 0x17345b789690522 0x1634665818102de 0x263c1b285c30c42))) (q (q (w 0x21cc15580830b7a 0xbfc1474cc18e5a 0x3306660887c9f9b 0x3f9448887591fdd) (w 0x20c3968cc11a26 0x2dbc2c681bd0556 0x258c1b682be8e5b 0xa4c14882fd04da)) (q (w 0xd9428c8ccb02de 0x2dbc23a898f092a 0x2b1407581ab1642 0x1cb42c68d0d0706) (w 0xe5a3accef710e6 0x265c01f8e950f7a 0xf842ba8915096a 0xc244b188c302da)))))) (q (q (q (q (q (w 0x5bc149829105fa 0x14641fa8ccb0bfa 0x3eac24a8365117a 0x20c23a86c7131e) (w 0x1734396859316de 0xaac2de87591292 0x1ecc3d1416d90e6 0xc241fa8b7906e2)) (q (w 0x246c24a8eb70036 0x9bc153898f12d2 0x17c444042a788ea 0x3f9415389108e5b) (w 0x2dbc041816d1a26 0x32820b6c2ab0eb2 0x16340b682a79d02 0x5b4160858c8eb3))) (q (q (w 0x3306166884e9293 0x5b45b7858d1e26 0x3bde166884c9d03 0x244474085f11e26) (w 0x1d642c6816d1292 0x5b61558b6f0106 0xaae46685f11195 0x24643798bcf1391)) (q (w 0x1d6613982908b1b 0x44a4a4ce9506c1 0xc244a449c981de 0x3a06079811296df) (w 0x1f0469285010969 0x2af45b74d258f7a 0x223c26f889296df 0x18541ec4fab9132)))) (q (q (q (w 0x21e27f7c5bd0e36 0x40d62718ff982da 0x18546848d5309e5 0x28dc7de8a449aa7) (w 0x354c440887704ae 0x40d62568593206a 0x34246a984df1ae5 0x21f26a9c71b0c2a)) (q (w 0x40d443c8d7389be 0x26ec4fc503582da 0x295c677504583e2 0x40d444150478c2a) (w 0x12b456785a0a06b 0x1884822504982c2 0x1c3c49086e30a6a 0x412435c8ddd2072))) (q (q (w 0x22346a988970892 0x223c4458fab09c6 0x5b425690351132 0x1a1a29ac83d0b7a) (w 0x205c49d4d5388da 0x11ec4f248178d72 0x10ec1e08c771f57 0x1a9c16e503580ca)) (q (w 0x35642d045358a6a 0x412613682bea08b 0x412e30386611db1 0x413638f871111ed) (w 0x2af61af8abd06c1 0xcfc79b504f9d2a 0x414e0b98ecea0a3 0x4156310837b0b91))))) (q (q (q (q (w 0x46443880691045 0x14d41648882a0af 0x416e68081e0a0b3 0x31da118c23103e1) (w 0x416443a505d8876 0x350e0d58d42a0b3 0xa3c5e7833f1d41 0x1a54346847b1232)) (q (w 0x15c47228bc51b7e 0x21946ab886e9d43 0x3fb482fc5190abe 0x418e645830b20c3) (w 0x3fb40b085711831 0xd7a60cc8a71162 0x38d60a98e331c6a 0x418c147826d20c2))) (q (q (w 0x3fe464581ab1832 0x4641218c409833 0x58443e4c4186c6 0x3fb6149816f1882) (w 0x402449750618356 0x168428c84391342 0x22c40b085711aae 0xbf46459061114e)) (q (w 0x1bd447b49a19832 0x3ac089816106aa 0x18ac587823d0f02 0x3f3c35585e90ffe) (w 0x30660d5905f0dce 0x306435c8be50dcd 0x6ac7f68ff90616 0x306417e8fec9833)))) (q (q (q (w 0x94c74a4c198356 0x268460c88729917 0x58475088869343 0x2a7c6204c198356) (w 0x306660c887c953f 0x3a861858cf51c69 0x163260cc7111831 0x36fc722868d08f6)) (q (w 0x229c45881610ae2 0x173432f87111832 0x2484374458d8356 0x19440b781e1041a) (w 0xa0449282911fa6 0x1ae40d5826d0d42 0x84c10681e0914f 0xafc42b8989193a))) (q (q (w 0x229e35c81ab114e 0x21e445382fd153d 0x44c08c80eb00ae 0x21f40d58ea102c2) (w 0x60450c48a782da 0x229c4394c198b7a 0x2684353858d0e52 0x297a2c6c53520b2)) (q (w 0xcd431585ed124a 0x391434689190de6 0x156443048a78ae2 0x8f41a749a18aa2) (w 0x3f3c35e87810bd2 0x297e4d081ab0dce 0x1ffc0b7842f20b5 0x9b435089250522))))))) (q (q (q (q (q (q (w 0x14fc1fd4e458356 0x5c00986650cc6 0x1cec37a8db50aea 0x92c34789970fba) (w 0x22044438291209e 0xd8412181e102de 0x1c7c72282bf066a 0xbf418482ff14be)) (q (w 0x3bc0798057153e 0x1b1c089811901d6 0x6ac750859302da 0x15a41eb85b6953f) (w 0xe0c02984bb1a86 0x297c7e780eb0ffe 0xf5e0b689a1095a 0x16dc2f6867b1b01))) (q (q (w 0x15c2b4838303c2 0x1a5408a89370972 0xd3c11e8b208cf7 0x19ec07582bf05d6) (w 0xa3c149826d02de 0x3a844d083d705fa 0x350a1a7c16d0356 0xa0c722840b00fe)) (q (w 0xdb4590407f8d42 0x14c26e83ae86db 0xafc6868b21085e 0x1c7c03f887906da) (w 0x12b454f8151069e 0x403a03fc16d0356 0x1c4c3718857042a 0x268403f89630d72)))) (q (q (q (w 0x21cc0d5816d1d42 0xd8203fc58d0a6a 0xcd4180830f1d06 0x3ac0a982bf1c6a) (w 0xc3c3c3434f9c66 0x322c1b1436d8602 0x1acc28343d786be 0x2fa29ac57508f6)) (q (w 0x78c607458d84e6 0x349233dd04f07ae 0x1ffe2b8867b087e 0x1fe41e807f10e9) (w 0x297e4c48281057d 0x2a7e17e835919d9 0x24d43158e131711 0x322e07a8e9d01ea))) (q (q (w 0x3a1c0fd82df1d15 0xacc6bf891b0446 0x3d413789691bfe 0x33f4801895899db) (w 0x2f646764a419482 0x21cc07a826f12d2 0x1fe03f85cd1afe 0xc2414981f506c5)) (q (w 0x15c407a8a4097b3 0x33f6184891a9483 0x3f5203fc07f1079 0x280a6bfc5711232) (w 0x294a6c0ccd518a6 0x17f43344e1380ce 0x17a421783ea9c6b 0x12ac53a837b0bd6))))) (q (q (q (q (w 0x16f434d86bd0d76 0x1aac6058e149c8b 0x1aac5ee86990d3a 0x302e41a887097bb) (w 0x3542647c16b191d 0x5841af4e158362 0x207420d8bde9d07 0x37625efc4bb12b2)) (q (w 0x3cc61c4dd981e6 0x12dc11589189873 0x35fa4accbdf12b2 0x57465d4e87867a) (w 0x95c18789489977 0xce45fb43d787ae 0x2bc24a4c36306be 0x267c1f54af18456))) (q (q (w 0x3a867f189849d3b 0x3f5601580250159 0x3fb62ba847b096d 0x360653f87771b01) (w 0x19cc338860d1ced 0x39de3e28ebf0886 0xa3270ec47d1c39 0xf45194ff98d2a)) (q (w 0x28ce1c5805f0976 0x1be40c58f6f13c9 0xcf42b889b51232 0xd0c0c689f0a007) (w 0x34147d3835ca013 0x403e12b88709f4f 0x209612b82591049 0x1fc827c4e110f9)))) (q (q (q (w 0x2e4607c8b90a0b3 0x157c3738e1517b9 0x22f25eec57110ae 0x35740d14e159d0e) (w 0xa9451c8c888347 0x3576137902e9913 0x12d2817c61514ad 0x117c342505b8d22)) (q (w 0x157c67848399072 0x418e24186a4a0c3 0x419630e82090d09 0x7b41a550678852) (w 0x1a544f2506983d6 0x41b634c8b26a0d7 0x25d2837c4a30b85 0x3d564978f550d76))) (q (q (w 0x191c251893112e9 0x24c630a8c7118da 0x116c7a084330d09 0x172472984aa9e83) (w 0x345483389d09ca7 0x160464a50678c96 0x41ce2708854a0e3 0x3c941b283cd00de)) (q (w 0x227447f88d30712 0x411c62e8cf11162 0x234a823c55109ba 0x3b844a788552052) (w 0x1384678865f0d8e 0x7c283ac55109ba 0x1af459c8ee519c6 0x24bc7aa86150d32)))))) (q (q (q (q (q (w 0x6544e74ce38aa2 0x6541c489ce9eab 0xa3c3158e0e939f 0xaae68982aa9c1f) (w 0x25bc68486991971 0x232a65cc615125e 0x404680888cd0bea 0xfaa6c2cd851719)) (q (w 0x28744c450778c36 0x41ee1a08786a0f3 0x247c48682ad1231 0xdb46f042ad9626) (w 0x41fe29785a2a0fb 0x9141b050818882 0x41f683e833b2107 0x11ec359890d1485))) (q (q (w 0x3c3619c8f0ca10b 0xf8c5d180610e7d 0x1e7408c89c91d02 0x1cfe2b885a11b7e) (w 0x32b41b18ea906d9 0x56c3e08ba304aa 0x106c40583969d03 0xabc4f285d9044e)) (q (w 0x3e448c86f9132e 0x202e2b889a3067a 0x2e8c4b8830f04a1 0x36fc3ce8d5904a3) (w 0x421e2b88bc50b42 0x1e02841c33f2105 0xcd444580eb0316 0x1bdc4b0891f1626)))) (q (q (q (w 0x253c5678895111a 0x1e0662e86ab095a 0x2c4c48681c11ff1 0x234c1c483cd1b3e) (w 0x1a12589c4ad11fe 0x16841b184390486 0x422622f88229ff3 0xcb46a882611045)) (q (w 0x58c84490650d0a 0x15c4379862b1ff2 0x25d462e87811626 0x40bc792836506ee) (w 0x33c432f86c70512 0x1aec35e86ab0c2a 0x9864b782fd125e 0xcb65aa82a10955))) (q (q (w 0xd8c12182551071 0x56c19689750c9e 0x253c4588d851dc2 0x33c430a865f0d8e) (w 0xbf449786bb0d36 0x984439464f92de 0x20e60ad88568f03 0x15c4379862b1ff2)) (q (w 0x98432787811782 0x24bc4b786ab05fa 0x192c44342618c2a 0x90c21c868507d6) (w 0x56c17e83630b46 0x156c2a5861517ca 0x221a2a5c2610a32 0x152e30a854b12be))))) (q (q (q (q (w 0x152c2b888390b3d 0x21f4130855f0a32 0x20ec0ac881e84c3 0x152e115866a82b3) (w 0x1f02327cb7712e2 0xf5e6df83d70f3a 0x349418e877b0fd9 0x22023c0c03f0ffe)) (q (w 0x36dc4b847ed84c2 0x253e17e891a8fff 0x2c4e582868d1219 0x1f443e0908508a5) (w 0x16846df8e951ab2 0xd8c126825506be 0x35643e04b558ae2 0x3a542d08dbf0f3a))) (q (q (w 0x15c41b1835f049a 0xbf45b988709a4b 0x18ac5634d518fda 0x221c49d86070cd6) (w 0xd7419a8be504ae 0xbf40ad82570bfe 0x35665e088569277 0x18b459b8e750ce1)) (q (w 0x95c5198fa69b0b 0x328c43b4a338ae2 0x201c6c28a3310fe 0xa4c0b781710f12) (w 0xcfc2b88bc50d8e 0x95c2ff835d1276 0xbf43f68d5110e2 0x35440ad8d5910e6)))) (q (q (q (w 0x19ac699859e9277 0x257c37386070a32 0x8ac5fe4a338d72 0xcd451988869a67) (w 0x221a519c25706c2 0x56c5f286e70d72 0x1fb449d88711466 0x16f464989209467)) (q (w 0x2abc35c8fd90dce 0x9845198fd12082 0x1e0425a42619276 0x372c59b847b096e) (w 0x146421f904b07ae 0x167c6df85a1067a 0x2dcc8418a4906c2 0x2f1412b816d0d8e))) (q (q (w 0x21fa1ebc5710bfe 0x18b44b0887517ba 0x15c43738eef0d56 0x56c5f283d702b6) (w 0x1fb4130887107ae 0x1e8a130c87d1276 0xf5e1b1835f04a6 0x38ba3c0d0350231)) (q (w 0x1e04843833f173a 0x22745678dbf0b42 0x56c256865f0e22 0xdb457886e88f03) (w 0x56c1b18e2f05fa 0x46400981388fdb 0x4e6222907e8027 0x1cec4868fa1177d))))))))) (q (q (q (q (q (q (q (q (w 0xc246078a430fa2 0x2dac19f86b302c2 0x24ee23d84b701de 0x44a519cdc90a85) (w 0xf8c567cbb518ea 0x420c3ce8c0295e3 0x15c46929045061e 0xcfc1284bbf82b6)) (q (w 0x2e8c12a83610672 0x5842b8879d0b42 0x2f762b8904484a3 0x2f96187824d06c5) (w 0x34962b8815b1b7d 0x3ffc76c862b0d05 0x354630a85bd205e 0x3566379822b0c7d))) (q (q (w 0x381a6e4c68d1232 0x381e25a84b7007e 0x28c41e4806706e5 0x78c5bb4a318892) (w 0x28c41c48b230c86 0x1e5c3cc87ab1012 0x1682518c4491b5a 0x2e2c1ed4aed95da)) (q (w 0x2c8e1bb8ca302de 0x372206fc0df10e5 0x2f7a5c5c7c1101e 0x2d6c03383890962) (w 0x1a34379822b07a2 0x11cc25583651232 0x39d60aa883c97bf 0x190276cc4e511a5)))) (q (q (q (w 0x5bc6354ee18322 0x377e5248dde9ddf 0xe2434887b10975 0x2efc4434f25921a) (w 0x377e8408ddf10e2 0x33c44388a311101 0x15c4840816d0d8e 0x367c6ef856b0ade)) (q (w 0x367a518c4ad1bbe 0x168c2cf84491dda 0x9842568a310a32 0x147c2cf4a318b26) (w 0x2ddc2a54ddf8ad6 0xc3c18087890a97 0x2dcc5b6843f06c2 0x3e866df85a104ae))) (q (q (w 0x23345df871111a5 0x377c3638dbf1f42 0x28c651888769f4f 0x3bb62c98eed04c1) (w 0xd84187854b06d9 0x21c412b8b730f82 0x28c62728a308a97 0x22544b0897f1aa1)) (q (w 0x3bc41b14895913a 0x22544438a43049a 0x140c25a890d0782 0x1b1c21d8dcb08f6) (w 0x1a9c3948a3102da 0x14646df859304c2 0x22562d084390b3e 0x174c0e5828b0d2d))))) (q (q (q (q (w 0x2d5446583530bb2 0xb0c25a88a11aa2 0x11ec2818b6b1b66 0x2f744058dcb1166) (w 0x10e444a888d1db2 0x167c2d08dbf0a32 0x1ca4518816d0d8e 0x164c13086a71dda)) (q (w 0xa2e2568eed1b3e 0xa2c44aca4910ed 0xfe47a2887092ff 0x1b1c22485a31466) (w 0x15bc2b5887702da 0x1394518828b12fe 0x10ec5da8c768517 0x25fe4668897109e))) (q (q (w 0x3e9a518c781107d 0x2efc42a8bb520ba 0x377c4bf87111462 0x3a024bfcdbf0b42) (w 0x16e42de88ff1772 0x185451885c3177e 0xedc1bb88810e22 0x9842d08dbf12fe)) (q (w 0x25fe6ef828b0b26 0x2ed41f18c75022d 0x21545aad08100de 0x377c3888a3111a6) (w 0x213a5dfc56f0ae2 0x2efc466889716aa 0x2bc25aac56f1bbe 0x12cc8194af18ade)))) (q (q (q (w 0x3b842ef4bbf8706 0x2b3c4088bbf0bb6 0x2bc429785a30872 0x170c2dc85bd11fe) (w 0x1c4430a8a3110aa 0x2d542b785711bbe 0x25fc5aa83771102 0x25fe145859304c2)) (q (w 0xb9c0098c751c65 0x94c1b689711d06 0x2db43e087ed0496 0x146409c8ddf107e) (w 0x3e842d0843f0b3e 0x152a009cddf0d8e 0x1ca435c80130ade 0x377c4bf865f0272))) (q (q (w 0x164c13086a70d8e 0x18c76740138516 0x3d463a816f1772 0xddc784869101e6) (w 0x215446984b50976 0x411421d84130ee6 0x355451987d50fbe 0x36fc2d0816d0d8e)) (q (w 0x1a9c25684f88a97 0x21024bfc5930fdb 0xbf415081190526 0x1a646de80570dd2) (w 0x3c242e183db02de 0x12d41c1897f06ee 0x1c4430a854b08f6 0x168421c859f0a32)))))) (q (q (q (q (q (w 0x164c13088711102 0x1ca2a5c0130516 0x72c00a81fb0e8e 0x2c8c42685d9039e) (w 0x72039c383108a 0xdbc10081fb00c6 0x1e843d6877f0e62 0x1cc07780f5068a)) (q (w 0x181c01f866b0456 0x11ec37484b7096a 0xd846e582fd05be 0x1ae4438825716e6) (w 0x113c21f87290dda 0x10e42a5865f1492 0x167c2d08dbf0a32 0x984353816d0d8e))) (q (q (w 0x76009828b0b26 0x15c442a8bd311a5 0xbf4149899080e7 0x1a646de8c9d01ca) (w 0xddc78485c302de 0x1854437855f00e6 0x22042b886c70e22 0x19ac0ca8d9680e7)) (q (w 0x1e9c40783450396 0x1f040f181fb0406 0x111416f864f16da 0xd8417e86b912d6) (w 0x197c12b8b730e52 0x15bc2b5887100e6 0xa2c009801d0ae2 0x164c13086a70d8e)))) (q (q (q (w 0x11f402f872e8027 0x1f5425a83cf002e 0x28cc2a183851bc6 0x2dc7e488a6803b) (w 0x170c3a5885d06fe 0x25642de84b115ca 0x1ce1c4886f10ce 0x3743888bdf110d)) (q (w 0x28ec0da88a68403 0x2b942e180b710ea 0x21fc2de8c6b0e96 0x19c0398201110e) (w 0xfd41e483d10712 0x5b4363859d003a 0x21c4009816102b6 0x164c13087110c2a))) (q (q (w 0x219c77781d080e7 0x3ea100c3890782 0x11f46e489611766 0x12d425d868d0d22) (w 0x21bc5e28bf70402 0x31ac43f4201901e 0x2f145fb81d102de 0x18541c483c1110e)) (q (w 0x3cbc70983cc8517 0x11cc23e84ab06ca 0x80406e828b096a 0x1f043cd87c50ea6) (w 0x56c039843b0882 0x1854438801302c2 0x1ce2c982610e22 0x31ac45d82c31031))))) (q (q (q (q (w 0x1df40d281cb02de 0xd5c31f8d051022 0x1bcc4b08a43067e 0x24341f086150dee) (w 0x11ec25a84b7007e 0x1cc44380dd8d66 0x98438888710026 0x1d4c10040738b26)) (q (w 0x110406e87c10f36 0x24842ce886f0822 0x56c03985190abe 0x1854438801302c2) (w 0x21dc2c982610e22 0xd12039c88109ca 0x3bfc0f281ff1e96 0x202440887ef0f4e))) (q (q (w 0x8ac25b890d0c86 0x741ae83e108f6 0x3d1428c83f9153e 0x1b1c2248dd70b3a) (w 0x7612b815b02da 0x7406ec4e510ed 0x197c39486ed0d72 0x1cc2c982610d4e)) (q (w 0x4c687801310e2 0x12b43888d9e803b 0x18ac19a870c80e7 0x95c66d8a9f06ba) (w 0x215c2af88711102 0x1cc39486b90ad2 0x4c0ad801d0b32 0x4e2c982610d4e)))) (q (q (q (w 0x21c400ec60310ed 0x2162039c01309ca 0x984039883f0f02 0x2f7412841a58b26) (w 0x217c46981e59a4a 0x7944334201908a 0x170c2de8ab5109a 0x180c2fc820106ee)) (q (w 0x1cc00981a51fd6 0x164c13087110cbe 0xcac0c441a58c2a 0x36f464e80e301ca) (w 0xddc78485c30d32 0x18540d2855f0fda 0x351a071c0730b26 0x1b6c4dd86a50532))) (q (q (w 0x1fc4f485c31926 0xddc35c85bd1946 0x410455787291fb2 0x984353807301c6) (w 0x2db2009c0130b26 0x1ce2d0859f0a3e 0x1b1c51986b312c1 0x89c6c040e382da)) (q (w 0x280c19e83090df2 0x2e2a0d2cbc51236 0x1f5c6aa41e588f6 0x2434792847b0eea) (w 0x68e0d188868403 0x215c1a4855f1ead 0x68e38888750346 0x1f041eb8f2306d9))))))) (q (q (q (q (q (q (w 0xb3465f887284a3 0x38c443428b8026 0x10ec6df828b19e2 0x22042cf85190b42) (w 0xab40d240e39492 0x9a438886868533 0x2fac437845f0c96 0x1b1c746855f1242)) (q (w 0x35fc48c8136855b 0x58c156833d0532 0xedc00981bd059a 0x1baa09bc0e30516) (w 0x19cc35c86070e52 0x146417e8359153e 0x2204224859d1236 0x38c09b85930d4e))) (q (q (w 0x4a071c0130eb6 0x38e07181379e3a 0x21da145c4e51199 0x234a071c4e501c6) (w 0x139432f8cf11016 0xab6272885e8533 0x22ca1a2c5190b45 0x3a921b7c8a10582)) (q (w 0xdb41eb444581ee 0x146417e8a2e889f 0x1ae46788711164e 0x12b46cf84ab8c2a) (w 0x5c1b944b181c6 0xaca28fc3cf0792 0x147c25983891b2e 0x1e643d788091b5a)))) (q (q (q (w 0x15ac2b785711bea 0x3eec43f454b8892 0xe0c25983890566 0x11242d183f50792) (w 0x5b436388810a96 0x1d6c071826f0962 0x1ebc6fa44b18026 0x152e1e483f50a3e)) (q (w 0x168c2a583831da5 0x21d425588810892 0x12c4071801302da 0x152e2a585a28963) (w 0x12c607184b10a1d 0x246a31fc47d1a3d 0x157c6788881153e 0x12c42cc815b10ae))) (q (q (w 0x1cc2258c6b901c6 0x5c03887450c7e 0xe2475383c9079e 0x4c258875a80e3) (w 0x37409b80e30a1e 0x1f0460783d681c7 0x12c609c8250826f 0x28ca31fc30b06bd)) (q (w 0x152a327c66907f2 0x38c41e454b8712 0x152e224854a8db7 0x168a3a3cef50db5) (w 0xddc1ed464f8c9e 0x24344a082008e97 0x2e8c0308d8c8403 0x1d4e1c78ddf0232))))) (q (q (q (q (w 0x11ec4a08bb91b95 0x3a242cf475b8d22 0x11ec4a08dca8f03 0x2143a547a1896a) (w 0x10e443b88230faf 0x1ae469780130706 0x80421f8dbf0f42 0x6f43a385a10b3e)) (q (w 0x1e04363816d0026 0x11ec3cf87b08f03 0x1d2c1c184b50d22 0x209c45080850226) (w 0x22ac6978a49087e 0x6f435c878119e2 0x10e46df87470026 0x1b6c2cf85190b42))) (q (q (w 0xd8c1218dc08f03 0x234c6d9893b0c56 0x1d4c6e580f30872 0x16846df811301de) (w 0x167c363816d071e 0x1d2c0ef85ca8ea7 0x10e43a9861506ee 0x6f43a382010706)) (q (w 0x1b6c2cf85a10026 0x77e44086c702da 0x3a0c14787a70839 0xc2c03986650496) (w 0x221a039c5a11556 0x1cc6e58503160a 0x1d6c48784b503be 0x16846df816d0d8e)))) (q (q (q (w 0x1e0443986db0b3e 0x1ce071807f10fe 0x31d400a87e90f61 0x77e08981190966) (w 0x15bc6fa83e30eee 0x193c09c82018ad6 0x77a20ec56b0ade 0x2db420e41df8efa)) (q (w 0x22020efc1df0ad6 0x80429781a38346 0x4c0de8593095a 0x1b6c03985710e8e) (w 0x29400a878e8403 0x2f6410f827301e6 0xa4c14781130232 0x68c555830b1d06))) (q (q (w 0x164c25682010b46 0x15c43a38013037a 0x12b46cf86db00e6 0x188c2e540a580e6) (w 0x21dc6fd837702fa 0x152c2b486b910ea 0x1cc05281df0c56 0x4c0de87470db6)) (q (w 0x1cc28786c702da 0x38c03f887f10e6 0xb043a3887480e7 0x1b6c0b0801300e6) (w 0x17c4145884e80e7 0x1fc42640a58bee 0x68e2fe88d281c7 0x77e45d8ced1151)))))) (q (q (q (q (q (w 0x1cc2f884ab1101 0x1cc27282aa8403 0x22f42fe88b28517 0x140e2fe8876883b) (w 0x143e272888100e6 0x22ac27285fd1141 0x38c255850e8a5f 0xa6445942018402)) (q (w 0xa662cf851909ca 0x17dc14c85711db1 0x202c42a429980e6 0xa64052450f9086) (w 0x1cc2f885f70a1e 0xefc4ad40a58402 0x15c4405833d0b42 0x12d214cc8bb11fe))) (q (q (w 0x16846df83bf03ca 0x230c459857117ba 0x1394635816f12d2 0x80403986150532) (w 0x79632f80a501c6 0x227c4588e871151 0x796052820103ca 0x3b6214cce151209)) (q (w 0x22ca2a5c26f2006 0xa642fe854b09ca 0x794145820100e6 0x79429780a501c6) (w 0x29603980a501c6 0x11ec6d985cf13c9 0x355c6df873f1466 0x3bd4461857117ba)))) (q (q (q (w 0x197c052816d0d8e 0x38e25580730bee 0x17c40718ef51179 0x294086807f03be) (w 0x2960398013037a 0x2114071c3771e11 0x17dc00982cd02fe 0x10a44e841df80e6)) (q (w 0x2c9c4908d1b0c96 0x4c38886b919e2 0xddc4d188d283cb 0x4c07a817f1e12) (w 0x7940ef80730bee 0x5fc0714201814a 0x4c2fb82011166 0x3bda071c0a500e6))) (q (q (w 0x38c05280131fae 0x7944d188fe8403 0x7960098fd701ea 0x8040f28fd71175) (w 0x38e052801301c6 0x79642685f1109d 0x80643f872d00e5 0x33042fe82cd1089)) (q (w 0x9f449586a48517 0xa6635c8fd30642 0xa6446942cd920a 0xa2c52082cd0bfa) (w 0x32842de8ca31a52 0x1cc009817f0402 0x17f41bb88b2859b 0xb3448888bd1942))))) (q (q (q (q (w 0x1cc00980a501c6 0x38e2fb8876814b 0x157c678880b1db1 0x692156c65f055a) (w 0x157c67888ff0ae2 0x4c0de88671152 0x20ec830850e834b 0x197c0d285f7055a)) (q (w 0x1cc052816102b6 0x58478e8842834b 0x6940ef8ef6855b 0x2940b08013055a) (w 0x25a474388b0834b 0x206c30a8c6b02de 0x3f5c0d288750026 0x24120d2c013034a))) (q (q (w 0x140c44041a38346 0x217c2fe886883bf 0xb3627281de855b 0x10a615584e503c9) (w 0xb3603981a50599 0x1fc0bf8ca30515 0x6940b08429059a 0x2960398013014a)) (q (w 0x69623d8ec71b65 0x3f5c166c2c700fd 0x257c83389208853 0x143e30a871119e2) (w 0x14be47f85f711a5 0x36fc1df8fab1b95 0x15c45ee859f0b42 0x4c1528f1c877f)))) (q (q (q (w 0x17dc450454b814a 0x18ac803464f9152 0x3a543d3868303ea 0x1f0421c8243173a) (w 0x36fc1b1835f07c6 0xc2c6ef8bdd0b42 0x232a332c57102b6 0x36fc1df8dcb034a)) (q (w 0x15c45ee859f0b42 0x21342fb8844834b 0x19940d28161077f 0x193c2a5850f0a5e) (w 0x294039816d0d8e 0x3b5445840738c2a 0x1a840ea82be834b 0x69433288728a97))) (q (q (w 0x3f0437441a582de 0x417c41d46658d32 0x21cc2c986650abe 0x170c0b7850f034a) (w 0x1cc1bb84e51e12 0x4c1608615014a 0x2940098429014a 0x9cc0798aa680e7)) (q (w 0xa3c0898bd90526 0x3ea408c41a58616 0x69618581a50853 0xb32039c0730401) (w 0x4c05280730582 0x22e4715904c8027 0x23bc1308893207e 0x273c43f40738026)))))))) (q (q (q (q (q (q (q (w 0x3e8c2db40a590ee 0x258412185691e82 0xcf41af8151199e 0x1aac38f8c7905fa) (w 0x154430a83510d76 0x1cc38f904710ea 0x90c0a88f408403 0x1c7c19e8ccf06be)) (q (w 0xb361c48a9084c3 0x222c45d88b31086 0xcb41b2897504c2 0x3174100907509c2) (w 0xbf434d86bb09ba 0x154438f8c7906a2 0x21f2039c61500e6 0xb3443b42018026))) (q (q (w 0x4014729426186ca 0xd44130887e86a3 0x1a6434d8871107a 0x138430a8cef1a96) (w 0xd4662e82010aa2 0x984465902910cd 0x1a6c1968871107a 0xb0c30a8cef1a96)) (q (w 0x1cc62e83511782 0x1374100871f0aa2 0x138441e40738402 0x65c0b98e5a84c3) (w 0x95c52281d110e6 0xb345e683ef1102 0xe246bb887100de 0x2abc100826102da)))) (q (q (q (w 0x1ed2196c87700e6 0x2ed408b837318ea 0x2f341f7885702a6 0x984438806f059a) (w 0x21dc5e0816d0712 0x8040398aaf065a 0x19c41f9879884c3 0x67c1298775166e)) (q (w 0xce419f833d1ba6 0x36cc345803d1252 0x18b46be8b010bc2 0xe2444b889d05ee) (w 0x65c00d8e5a865b 0x2f3452281d10886 0xe246bb806f059a 0x241412b907306a3))) (q (q (w 0x4ec0b2450f82da 0x3ec29d83630172 0x1d9c3ed8203040a 0xf8c3cd8b770eae) (w 0x36cc66d83f3032e 0xd4466c8b010bc2 0x95c17b862d166e 0xcb42878e2b1102)) (q (w 0x4c0b686c70712 0x74205cc713155e 0x7fc22883630146 0x1e645bb87cf0406) (w 0x2cdc66d83f318e6 0x234c31682571b66 0x1c4c05c888d119a 0x2abc00986c704c2))))) (q (q (q (q (w 0x1ce43f820100e6 0x802051c6931d51 0x1ce03980b989ba 0x2e2207dc75510a9) (w 0x4ee07a833d1df6 0x362a0b2c1530c7d 0x54c0d2420588fa 0x3cc1c98b00834b)) (q (w 0x1bd43458d7c84c3 0x1c7c671432d8c5a 0xe4e270820086a3 0x94c3cc860d166d) (w 0x67e0cf8dd30eea 0xbdc58085e1007a 0xce43168db30712 0xe4c41e4451867e))) (q (q (w 0xcb6228832c8727 0x2e2458086f10975 0x2834154445181ea 0x15444828cf30e26) (w 0x21d47078d148553 0x1c4c4b1881705fa 0x9c47e6450f8aa2 0xf3c3bc8d888a77)) (q (w 0x363c2bd84430fca 0x2cc4348847b0bbe 0x221a306c389123e 0x143e1008f8d0a1e) (w 0x143c31fc4dd10ed 0xf32287c3930402 0x36121b4c36900ca 0x1ce414787fd06a6)))) (q (q (q (w 0x351459b46db8a76 0x24a436d82530612 0x67c2ee86930d16 0x3d4236dc62d0a76) (w 0x1b6c0f1824b1f36 0x78e3168db3071e 0x24a42bb833f033d 0x17842ed868b1fc2)) (q (w 0x9846d9853b03c6 0x143c66b88810c5a 0x8041a881bd0d8e 0x1cc20cfc39300e6) (w 0x15ec6c787e106d2 0x2c0425d847b083e 0xe2407a8ea714ce 0x18bc30641e39aee))) (q (q (w 0x9861c48b010c62 0x21cc13082c11471 0x6f400981e30552 0x21ca130c20106a2) (w 0x13741b742a982fe 0x804130863e86d3 0x2204196836884c3 0x6f40cf82610276)) (q (w 0xe4c039820106a2 0x4ec26e82aa8277 0x1ce039820106a2 0x314c158413b90fe) (w 0xcf4645419f936a 0x54c7f9836284c3 0x1cea196c2fd10ae 0x6d41a743698e6e)))))) (q (q (q (q (q (w 0x3bc445836904f6 0xd40a98e33124e 0x39c446889710b2 0xcf40cf434f81ca) (w 0x3d4719886e833f 0xdb4077836886df 0xda43c3450f9c66 0xc3c12582c11166)) (q (w 0xd7c1b080f301de 0x15ee0a98e331e1a 0x170637485c10545 0x4e09d801320b1) (w 0x16f430a8ff117e5 0x21c419683928c1b 0x277c194813b0c1a 0xcb441e460d8026))) (q (q (w 0xca4306871f10e2 0xcb6100801309c2 0x20f40378ff303a1 0x2e7c557816f10e2) (w 0x1544353832d19de 0xcb6100801309c2 0x215a14ec29d0025 0xd3c5e9860d82a6)) (q (w 0x39414e8cef0726 0x8040098551065a 0x78214ec8770276 0x7c42058925046a) (w 0x9fc13e800f14ea 0xd3e130836e865b 0x31021b7c329107a 0xdbc421885d02a6)))) (q (q (q (w 0xbf4190832914ea 0x17040bf85bd1672 0x13842a882c11c8a 0x328419682010532) (w 0x306459c801302fe 0xcb609d85bd053a 0x90c40f807703c1 0x55e1af835d02ae)) (q (w 0xad42598bf11b69 0x1dd40cf81a1132e 0x55c18783010efe 0x3ec41d833d1ea2) (w 0x6f40b6828b1982 0xd3c01a817f0512 0x6b465083650b9a 0xcfc2878c4081f7))) (q (q (w 0x22f446181530af6 0xb0407d884310ba 0x3940078035035a 0xd4414c832d01ae) (w 0x181c6508b391832 0x13842de817f0b8a 0x4ec100829d0026 0x96a009c0b910ee)) (q (w 0x5ac2db40b99742 0x4ee3238b4481f7 0x24c20abc9bf0929 0x540e5419f8e36) (w 0xa2e0c68e6a8403 0x2aaa14cc6071899 0xfdc308429d84ae 0x311c20a905a865b))))) (q (q (q (q (w 0xd460b185a0869f 0x17a42f38055036d 0xe4e3898c2c86df 0xf3a287c16d10f5) (w 0x397a2a8c1171842 0xa3c01b806504de 0x21e22bdc1130232 0x9cc18a45c18026)) (q (w 0x57441143158d2a 0x1bc602a82be8db7 0x1bd239bc16d0b81 0x2b6239fc62d1d3e) (w 0x7423a3c5c50422 0x24084475382de 0x15cc31986f88eab 0xece26183b28eb7))) (q (q (w 0x130e32883a70bcd 0x1c6475c8af30e15 0x2c6c7b784b48ecf 0x1e061268c268ef3) (w 0x1e3e18883031b69 0x345c2b7844707c5 0xc4418182490f12 0x1e7e63d835f06c2)) (q (w 0x1e8663f8b9914fd 0x1ca23d3c5851d75 0x1ec637586e90d72 0x1ed675c80551e59) (w 0xf8a3e7c3171ebd 0x5c5b047e58a3a 0x46424c8495006e 0x2ebc1b047e98226)))) (q (q (q (w 0x22dc0b688b48fdb 0x1e2440386128fdf 0x202e2b88b128c27 0x12ea40bc30d06b9) (w 0x42a40ccb0116e2 0x15d4486410b8182 0xa642e5481b88f6 0xa4c147816f0d1e)) (q (w 0x4c46b4299861a 0xc34146481f82da 0x22862c58b84904f 0x229e23d84ff0969) (w 0x37a2291c3f50a45 0x25442bc48a987f2 0x247e2c28d629157 0x329a492c6b91a9d))) (q (q (w 0xe342f0492b8ac2 0x11e424a4931833a 0x250654a84949277 0x2f8a4a8cc111d29) (w 0x182448b49598682 0x424263491786ce 0x177461e85da8213 0x1a3c364828e92b7)) (q (w 0x257e3038a008d93 0x25fe29b8a951605 0x264612c815d06c5 0x1ab419e8a4f199d) (w 0x268e7db83ae932f 0x245a506c0390229 0x8ec32d49178a66 0x1672517c5eb0bce))))))) (q (q (w 0x9ec3524a318a52 0x29b618c8a6c949f 0x2a46224856b0b39 0x1afc3608a1b0bcd) (w 0x1c6464a86450d32 0x2a5635f90629437 0x124a553c6011201 0x18cc58d4ab588ea)) (q (w 0xc6c3674ae59d66 0x2b9a18dc7891c1a 0x14a44854ae782c6 0x2bce29685a295e3) (w 0xb018882 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(9,139102516093015),(14,109959283810345),(15,7674638256168252850309),(19,66800826099900788803485832),(20,98967322140813),(25,59243416400319521383055493),(56,2109625640724954896890133483814928),(57,9335088446317437706327),(63,1139537711398584407),(65,66527433515093),(69,9372026980363782176934),(73,544759511306622050728527675525),(81,468430990323638319),(82,8486403041664314974233),(92,33852062992223840661471248),(97,98416291004548),(101,100067639189659),(103,75868175800576053846638739),(104,86321931657350),(109,86321931657268),(110,14295441480),(111,117108257234996),(113,109959283810407),(115,117110136283270),(125,77379554490089513994657937),(132,549710364954037452123342520454),(133,963853893275656326),(144,1121523314164293729),(149,68725315903541),(154,12282306612),(155,279801652587471650594130083872),(156,508960089374457885),(157,132506654990534),(161,1035950524204638342),(171,50583239622709),(172,5756068777312087449624),(178,34088417468441),(182,16979255381),(207,9335174030110903410785),(209,9372026963314640625769),(210,391842307323961369),(239,131954818097257),(241,311992325771687482215172071449),(242,8855473066865884733464),(243,1040455772025577607),(244,220455974060076),(254,1148557009375428781),(256,3837138962656239099909),(258,51682885181459),(274,30239925592079),(280,105015844151468),(281,594274089346039146732810502280),(296,34155475169369097972744221),(304,1040401338749870105),(316,15089697890763104739346),(325,17531453724441157293981700),(332,13154361397),(334,508935897702727709),(339,1040431031067009109),(340,11342749748),(341,1080990367828877417),(342,8855337961076086874140),(358,31435871731112847029379097),(370,14905252968024146075666),(374,1135011022027194523),(379,572019280922140745),(380,1153061707239088283),(394,3136270784692700471302),(397,8295815049779761416236850053759005),(398,37478951172067865758367772),(401,139100905914525),(406,1639371844329447468),(407,9664471073),(408,138551150149788),(409,8707881132868618485957),(418,121502545084448),(422,17047216310),(423,3837386685927398170694),(424,53332622835729),(429,77078355872688551347273756),(436,14942191480071398768646),(438,222105442828317),(439,8781690634856698331304),(457,77078356133924276428062926),(461,981902929958609095),(473,1035937878813892742),(479,8486403077402872586264),(489,954878033323925636),(491,1819516375891632160),(492,77380144848953565548806312),(497,224306412503116),(512,8855455092055700259016),(516,5192928284427686408865239228973212),(517,127008760733831),(519,71334740861516989099909265),(526,8855337975369738035254),(528,1148555356684542047),(529,4899151889),(530,1035925232349929606),(532,270245116848054277),(546,1787976884513071108),(547,563003284902903825),(551,14905478148554867605533),(552,38387232159450402956697625),(561,1139523419156750481),(565,68009493737162027396350088),(575,14757823148216879308818),(597,1148557009374421024),(600,34155733477830424946540573),(609,1148544913740849359),(634,9371648620262064889941),(641,109959283875945),(647,16980295765),(648,122608030015634),(649,117661972979867),(655,97926828689898649003040838),(657,468425493705203782),(663,9371981927318366920809),(666,572007736318550042),(669,483381),(677,8375677594009993519254),(680,4503227309700006360497964179464200),(701,3173168776439746789401),(702,12913288357382778961998),(710,369324308247527443),(711,139653010940118),(712,1148557009912176828),(733,26106183779),(736,139096341798996),(747,27203967257159742351622150),(753,1121527164602957950),(774,10469253145),(777,4575283464424686731308),(799,15101239368),(807,8486403092796035375156),(814,1144045712428294318),(818,9335115475618426691620),(822,9445872513899808006341),(829,1819524076029780000),(859,9408979020802975932597),(868,68727731888181),(874,39881383643390443131807643919503704200),(877,9663946777),(878,1139548159443697837),(888,7342659925882862485639),(915,851279296895164548),(918,131949516365927),(919,213856219611140),(920,216055242866692),(921,1148557009912299708),(922,572010484829126688),(923,16979533911),(924,213858904293420),(925,222652312633348),(926,3318039),(927,4685981958661636341798),(928,7748447747163028619411),(929,21762140573662811898560516),(931,1062973768954347661),(932,3318025),(933,959381083329708168),(934,9445872513898734067886),(936,3252503),(937,743151116342337544),(938,819738705199775877),(939,3350807),(940,3557064723),(941,572019281593229374),(943,3318043),(944,3350811),(945,132504305901737),(946,9445881516150320717996),(947,5172611207969721187659117489537158),(949,3219749),(950,3252517),(952,3350821),(953,3186983),(955,3252519),(956,69821590973803184872153170),(958,3350823),(959,216057927548972),(960,68722496970784),(961,1139532216055480524),(962,14757656497436332810258),(963,222105241501740),(964,224854020571180),(967,38388006886672702141603886),(969,2271852728392916064217720206721040),(970,68723637968928),(971,213861052039244),(972,216060075294796),(973,220458121805900),(974,572010485097168925),(975,309514329482483445723344085009),(976,1783494178089844768),(977,222105577119788),(978,77077913330979720920457388),(979,1148557008301646014),(980,508946894631018513),(982,3219781),(983,3252549),(984,76473708756679523212951740),(985,3318085),(986,140203907670151),(987,3187015),(989,3252551),(990,3318087),(992,222657145061452),(993,26643054691),(994,217709342736460),(995,27381252195),(996,26374619235),(997,27112816739),(998,33853465129440271045066768),(999,562979093835259945),(1000,3318097),(1001,68726725247029),(1003,7859249834636969582737),(1006,3318109),(1010,15053106167432971141196),(1011,3318111),(1012,3394583758416938008601),(1014,279253416621113366),(1015,1139528367697477686),(1016,3252585),(1017,138548934582325),(1018,2213848004917117108228),(1021,2213848004917117394950),(1023,27203708975711215707078700),(1025,3285357),(1026,67623992074276),(1029,4685981958111478079561),(1030,1153054011731747021),(1033,1148541615004664012),(1034,140202833862860),(1035,68723637919792),(1036,633902378358955601204949336086),(1037,572013783632502857),(1038,14647138180724011745284),(1039,1139533859148005463),(1042,92368641335345),(1043,68723033915428),(1050,131951059410985),(1052,10469777441),(1069,1139540463332327612),(1098,900782054391398432),(1104,140202699579596),(1107,51133398310982),(1108,32946770778245046251143196),(1109,3542202753600629358668),(1158,463922444504809545),(1159,463924093772251215),(1160,8855473083358559150134),(1161,69827377741886),(1162,51682885672982),(1163,563012081533165641),(1164,69825297276990),(1165,4026982453),(1166,3837386676579804168214),(1167,1148557009174143191),(1168,139103053717710),(1169,314454301432251563378183651334),(1170,140204713058492),(1171,47832447057945),(1172,572024230469492798),(1173,1139548158437064861),(1174,1153061708313116883),(1175,1153060609606951132),(1176,4058752127207096115207),(1177,66498963579883003948712076),(1178,572017629976780822),(1179,51682885394454),(1180,34088551882774),(1181,6174711827),(1182,6174728277),(1183,3557179421),(1184,68725651447868),(1185,126456656355462),(1186,1148557009912430812),(1187,68725986992210),(1188,1819524072472911904),(1189,65976335400984),(1190,10268082216),(1191,12684025909),(1192,4685909896117984157740),(1193,9335178538108174434461),(1194,4464621033075656753200),(1195,84119082680392),(1196,69826370822199),(1197,807170154911494033511581073480),(1198,1315081331319046148),(1199,130300651741276),(1200,69827176415287),(1201,1148557008301686972),(1202,8389492795),(1203,3172948079714691497988),(1204,3691421732),(1205,5132068656567198261872026636910624),(1206,62126567981073),(1207,1153060609002799292),(1208,3320765255823988736044),(1209,1148550412171165868),(1210,119861063303365),(1211,27203967257159742553391108),(1212,139105066664108),(1213,12818186272),(1214,84116263829544),(1215,68725181480989),(1216,15089679859869974413318),(1217,105015844151461),(1218,9445872508949925167261),(1219,100617327526020),(1220,140200551833772),(1221,9297843613625530097688),(1222,1153060607593250925),(1223,5839167556),(1224,62126433706001),(1225,99516876472454),(1226,9335052421375286984858),(1227,572025879736582199),(1228,139103053660317),(1229,46733808074805),(1230,9445872513899069612189),(1231,9224371956933029240979),(1232,1139534415614607388),(1233,633893310308999296356407574662),(1234,1040445326731427912),(1235,563017030140600349),(1236,62126568054816),(1237,572019278774345760),(1238,436895898602676292),(1239,69827377725500),(1240,1121496920918302744),(1241,69822679744544),(1242,69822679760934),(1243,572025878663045173),(1244,124259109773476),(1245,117112150016204),(1246,1017933926403367090),(1247,5570527285),(1248,46733808017444),(1249,1144052860663316655),(1250,201766424133708),(1251,33854018585810625662386222),(1252,47830903496723),(1253,572010484828921881),(1254,69825297047590),(1255,3800421132487614603289),(1256,1153061709319880926),(1257,900803498021822473),(1258,2292135137996457148764911801876486),(1259,2140029502323630850052),(1260,1080956277666537557),(1261,3320792278522472734724),(1262,1135039062660972740),(1263,139100905971886),(1264,1315080231606091780),(1265,32989040255012),(1266,572010484829143110),(1267,436900846605959197),(1268,139103389196489),(1269,139103389196452),(1270,1139534964633067667),(1271,14351814601070975533060),(1272,34088551882790),(1273,62871706505693199774892168),(1274,13825794191),(1275,99516339626118),(1276,1126024165750956215),(1277,4169401049959085973511),(1278,3320765255824928448516),(1279,4169459609948582707241),(1280,69827377856604),(1281,69822679785510),(1282,1139534965237235890),(1283,53332018872349),(1284,6509764630),(1285,756683907134595081),(1286,21442154643463),(1287,53332622934041),(1288,50583239565348),(1289,140204578291884),(1290,8744680027829260558468),(1291,508960090381426720),(1292,124259109470341),(1293,9408924972110761935017),(1294,1153054011731607725),(1295,1017930624781140102),(1296,124258572869796),(1297,16711868500),(1298,563003283896442905),(1299,1121520016099434630),(1300,100067437764742),(1301,68723033899040),(1302,563003283292422169),(1303,9372026980363782439110),(1304,563003286044188752),(1305,37480131907821365579317276),(1306,47833453846550),(1307,4169401049959085973529),(1308,100061396803607),(1309,108312969494662),(1310,124258572861613),(1311,30240126844950),(1312,8522967772538641768473),(1313,38387896282777701094899756),(1314,4169292949822187552793),(1315,68727664943149),(1316,508960090515644448),(1317,68725651243059),(1318,130300517498972),(1319,1126024165750923445),(1320,1017933926738911410),(1321,218254266122244),(1322,8389058613),(1323,1062976518337495208),(1324,201764276387884),(1325,6509764616),(1326,13221199957),(1327,9408681751339047633046),(1328,1017903684128571477),(1329,16711606324),(1330,4685981954810124247065),(1331,391858252256043033),(1332,391859901523484697),(1333,10133700633),(1334,68725651185693),(1335,563017029805252677),(1336,4132561606655657492524),(1337,4132561614353581309996),(1338,1040433780048076967),(1339,105011884277870),(1340,68725986992196),(1341,108310284738645),(1342,1017930077441392789),(1343,217707194990636),(1344,572017632124248097),(1345,72541747719786263180804128),(1346,53332488560657),(1347,8389361717),(1348,68725986992181),(1349,4058752127206357917734),(1350,68726725247061),(1351,8523296573793340145704),(1352,4169401060405856100425),(1353,103915996954781),(1354,1148542164492001458),(1355,563003285440069692),(1356,12214837301),(1357,139103388934308),(1358,68723033915421),(1359,626473225859204689792445423649),(1360,4612109407376003186714),(1361,53332018757661),(1362,954875284611965093),(1363,9150665990448251215913),(1364,4169432591649823129647),(1365,29140279623709),(1366,900799097895395409),(1367,1080973873006977129),(1368,109958746873937),(1369,72845455256526777146785932),(1370,50583374045252),(1371,122602056810528),(1372,6715317457704702353462),(1373,247715573369208839),(1374,1819516376025833504),(1375,8117414153834476961820),(1376,9224227824150620070042),(1377,1135039063399170237),(1378,47834460635158),(1379,1153061709319880894),(1380,117651435364375),(1381,92363875885065),(1382,131954817900625),(1383,1842020079102066713),(1384,1126024165952250003),(1385,572010485164728352),(1386,16711360598),(1387,33854018585804027250196524),(1388,1062973768954380456),(1389,76171182090802696644034728),(1390,9335174030111373131952),(1391,124258908332187),(1392,563017031214342189),(1393,4649007398023202455628),(1394,4686036006805034360880),(1395,53330340814865),(1396,16711360566),(1397,16711360564),(1398,1080917243191697440),(1399,130300517253180),(1400,9372080965826292457557),(1401,563003285104599072),(1402,9445746397715198877729),(1403,32988570296345),(1404,68725315903517),(1405,8523404684932469547160),(1406,3837251556495415623705),(1407,495453140528291910),(1408,563003284903239712),(1409,68725181661213),(1411,15503769766),(1412,117657945956485),(1413,118209782145156),(1414,1837535725022232626),(1415,1144046262788087982),(1416,38387490413869084560539692),(1417,4685981958111276752969),(1418,130857387352239),(1419,4058752127206894788649),(1420,38387564232378275183771710),(1421,69827377872990),(1422,1071983720074371111),(1423,1040455769877504071),(1424,130857387352233),(1426,1035937873579024425),(1428,1153054009718317232),(1429,572025879736934494),(1430,1153061708313157822),(1431,1067447680156934276),(1432,463918595878494230),(1433,4058752127208035786790),(1434,9445818463006959935664),(1435,4686017992406793510960),(1436,139103388934313),(1437,1139540462862303355),(1438,1080961229026295973),(1439,6494006103054195196039),(1440,124258908258427),(1441,132506319429833),(1442,15973802182),(1443,69827377872958),(1444,1135007172124975158),(1445,9445881516150320775340),(1446,1135033560404377661),(1447,309519165997544756919897989124),(1448,1080973869852729385),(1449,138004548583588),(1451,1148550411634270377),(1452,9445872506201682968733),(1453,4462657519994195737160312458649670),(1454,9261305965378909757502),(1455,508960090381426713),(1456,3136320334185749331972),(1457,4169432588350818648072),(1458,31131979875570177766735876),(1459,77380661434356521609183406),(1460,1787959290313760772),(1461,69825498669118),(1462,1837530776884428881),(1463,14905541230836494802976),(1465,62126433837088),(1466,3173083187703512612868),(1467,4575283472122610548780),(1468,47832917008403),(1469,34088551653395),(1470,53332421550148),(1471,68725181653069),(1472,572010485097603104),(1473,138544975421525),(1474,1148540514956067020),(1475,539798683504857145109157920908),(1478,9445872497403442348204),(1479,69822679752751),(1480,391843407506776071),(1481,508960090381459488),(1482,328785314934104086),(1483,563003285440167968),(1484,8389361723),(1485,69827176046639),(1486,69825296998447),(1487,74960337607122626161082516),(1490,1148557009375576286),(1491,138544975372373),(1492,1148557009375445182),(1493,1139542110049312935),(1494,3837386676580274069545),(1496,68725651152941),(1497,468430992672219143),(1498,22542136057861),(1499,3837386691975651647561),(1500,3837386691975785865248),(1501,633902377325937933076073472041),(1502,9445881516150924902576),(1503,515043812096705396166329892889),(1504,1153060607123431581),(1505,69825297080375),(1506,8523595835),(1507,130857387614409),(1508,1148550411634532553),(1509,12684083232),(1510,3837283095438648746009),(1511,572024229395554336),(1512,69827377455136),(1513,40134926139417),(1514,247720521641435143),(1515,631425591586668718407550746814),(1516,3557138464),(1517,8117535783463230546077),(1520,572024229395554366),(1521,69826370846779),(1522,24741763350557),(1523,1148557009375469789),(1524,1148557009375109293),(1526,1148557009375428796),(1527,855784546460942375),(1529,1085494518957334694),(1530,68725651497020),(1531,222105241526313),(1532,69822209974304),(1533,1085494518957400239),(1534,4648863265240792809516),(1535,1148548762098712766),(1536,999917329072046230),(1537,38386863166017186210103340),(1538,9335115471767049961629),(1539,139105066926284),(1540,116004651442244),(1541,131952670801969),(1542,1153060609002537147),(1543,222105442885678),(1544,1824027674583752780),(1545,1783495277937418316),(1546,8523287566048020906046),(1547,1148557009912430780),(1549,9408965499558397796542),(1550,563003286044188704),(1551,563003286043754525),(1552,999917328869679127),(1553,8523395679381877997718),(1554,9297978721614351212598),(1556,8523413684433464918150),(1557,77380661420845722727334094),(1559,66498484090639526938181777),(1560,9445881522748665798861),(1561,14631403599),(1562,1144046262788169902),(1563,3837359659931050475552),(1564,391853301903335431),(1565,549493036985049138),(1567,33853944681730844303654916),(1569,56628540227631),(1570,2089231806845254059076751080964100),(1572,5172564151737207253092909745405990),(1573,1148554810150936802),(1574,68727664902197),(1575,436900845800652817),(1576,436900845800595473),(1578,53332622876701),(1579,69823015346208),(1580,508963389319012425),(1581,572019281996005438),(1582,1035937876733272169),(1583,10773173287763390390276),(1584,990912328840544404),(1585,132506319233197),(1586,1148557009375518903),(1587,3837386660635610390535),(1588,1121527164602957921),(1589,15839584420),(1590,15839584452),(1591,127006882062471),(1592,136905171460193),(1594,1842020078028251140),(1595,232759931426677612220204130308),(1597,563003285842878496),(1598,4612194978516762697760),(1599,68725651120160),(1600,6376087637),(1601,137454457340082),(1602,53328260309000),(1603,436899746758762521),(1604,436896996301971481),(1606,77077913344508114605703313),(1607,76473450434700800018325649),(1608,1085494518957596873),(1609,1148544913740783817),(1610,9445881521099398504670),(1611,9445881514501254799550),(1612,9445881516150522241214),(1613,1067452079008948356),(1614,9335178530960543547549),(1615,2140029502325107499012),(1616,127006747828393),(1618,129756667912356),(1620,9445872513900143722677),(1621,1148557009912316094),(1622,53330475032593),(1623,1076417492459208774),(1624,69827377741879),(1625,549493036112338997),(1626,572024230469492791),(1627,139104396001444),(1628,9445872513350387859624),(1629,40133852315665),(1630,572025878663061559),(1631,3691421725),(1633,34088887230489),(1634,572025879736934462),(1635,77380144857966262831538351),(1636,138554573168781),(1637,15503753380),(1638,1139534415481462938),(1639,69823015346224),(1640,9408852908469007302810),(1641,69822679760918),(1642,69822679785494),(1644,508967238012313617),(1645,508967238012370985),(1646,1139543211976859805),(1647,1148557009375109277),(1648,9445881516149314232496),(1650,53330475188253),(1651,9445881516149381390512),(1652,950367285595668612),(1653,1067415241073754160),(1654,3763527634444456624153),(1656,140204713058524),(1658,12012978229),(1659,1139548160517439581),(1660,30829748465705265861550086),(1661,307043285734533586578026397724),(1662,3691421741),(1663,8301958157414907936913),(1664,1144046262788145329),(1665,1837528577726980174),(1666,3557138473),(1667,38386715538020300621275180),(1668,9335174030110164943016),(1669,727940178971584252433408524294),(1670,127006882062505),(1671,10201341985),(1672,13429720619805472890917),(1673,1080990362527146057),(1674,9445881522748464226476),(1676,9445872513898734149806),(1678,127008023060646),(1680,131957436235919),(1681,626465972009548977187404972164),(1683,121504558719036),(1684,139103388999853),(1685,1148557009375518910),(1686,468412297619251205),(1687,9335178463333262827537),(1688,4021858626415561875526),(1689,4649079440771954163756),(1690,1130525566690705558),(1691,77077802650529023699435670),(1692,572025879535558743),(1693,563003285104230429),(1694,702640708921819161),(1695,391858252457369607),(1696,591805162583386717836973244550),(1697,69823804974946435258982534),(1699,990909030104375444),(1700,1148554810352263394),(1702,508960089911697440),(1705,9445818464104860745873),(1706,105181121517887267174752284),(1708,906210496653181138927253831743),(1709,1139543211977056432),(1710,463901001746030614),(1711,68727060406304),(1712,1837521980522930254),(1713,1148557009174143198),(1714,423386199433338905),(1715,1153060607526084765),(1716,2990417),(1717,1153060606586691772),(1718,40134926082070),(1719,391853303446970393),(1720,995412079304810661),(1721,16711852128),(1722,47833453633555),(1723,463918595274121235),(1724,33539064520742),(1725,468430989786751023),(1726,4058752127208774099017),(1727,8522967772538641825847),(1729,1148557008368713906),(1731,6644531285),(1735,4649011904371877331020),(1736,1148538315932745878),(1737,47832447107091),(1738,563017029335531597),(1740,1148557009375445188),(1741,12282175528),(1742,1747425245675167748),(1743,139652338819167),(1744,85771571437601),(1745,1148557009912447198),(1746,309519165997522238921828179974),(1747,9408852905719624155286),(1748,77380144799411770892746909),(1749,508963937866604583),(1750,307043285955930541509908742220),(1751,68727664771117),(1752,84023517582450822507331602),(1753,69826371084375),(1754,38386900045993434027507756),(1755,4027015221),(1756,123709689569425),(1757,508967237542551593),(1758,1022438075987951764),(1759,53332622811168),(1761,9482747966750479745108),(1762,1153060607928680605),(1763,30829305680793252013326340),(1764,110621398472192531379150926),(1766,7896165820435117293640),(1767,3837386691974174941191),(1768,1085498366040055973),(1769,17531416839961858464342022),(1770,1157565307067269232),(1771,4169459613798484222000),(1772,391835709717291015),(1773,572017632325853246),(1774,140203236188335),(1775,436899197472735261),(1776,1819487238497837088),(1777,3837359664329499680836),(1778,68725987065885),(1779,1153060609002700976),(1780,29017651170518961356374044),(1781,4686022496006420889679),(1782,572004986935435337),(1783,103915929854108),(1784,1040455773166289031),(1785,1040455773166313607),(1786,1783478785128718412),(1787,13503521126143398363185),(1788,68725181423645),(1789,9408965508355497320620),(1790,27203967239142594794635270),(1791,391847256133115929),(1792,9371909829592087273534),(1793,963883583378350217),(1794,130857387704455),(1795,252568181091784311385539313736),(1796,459421593857802316),(1797,463904850171043881),(1798,37783101318059662709833774),(1800,3837386668332997222408),(1803,954875284611965077),(1804,3210048751038498021398),(1805,1787996129121157170),(1806,51682885427219),(1807,53331213230105),(1808,28715308994614063085436932),(1809,77379554490085665703985309),(1810,572008833883758630),(1811,252558206272996199300352745478),(1812,121501739794500),(1813,4685941425714160394281),(1814,224854221955118),(1815,53330475089945),(1816,4685941425713019543593),(1817,1946361878),(1818,4464621033075992297545),(1819,161082346160172),(1820,68726725238869),(1821,463904850170945558),(1822,3837251556495415607321),(1823,1035941177416278183),(1824,34156250045217882449068076),(1825,69827377856572),(1827,572025879736934455),(1828,2576175538225075449395465706487852),(1829,14160724053),(1830,14647043587536429703177),(1831,124257968168997),(1832,17531453733450004876681220),(1834,30238717452307),(1835,34088820334630),(1836,572024229798355023),(1838,314465485176787228646323568644),(1840,9408979012007419560093),(1841,2140043011473245519876),(1842,8523726907),(1843,8389091381),(1844,3837206520499544596488),(1846,62126568210473),(1847,68726725271643),(1848,15053106176229332729888),(1849,68726724976693),(1850,83569393541149),(1851,8032148673972031706720393975250985),(1852,27203708975711765798461486),(1853,68727060545581),(1854,4169459613797343174701),(1855,508967238012370989),(1857,53330475188249),(1858,436895898468458528),(1861,30829748429675369062522886),(1863,12818284576),(1864,4612235519711716900941),(1865,887266307572621385),(1866,222109872152620),(1867,563017029469773901),(1868,572019281995743291),(1869,15053115172981817532478),(1870,75566055071188231870718099),(1871,554003234286264358),(1872,77380661434357069687218333),(1873,31435871762645741338026025),(1876,468430992672546863),(1877,2287666511357753573417),(1878,4169432579004164341805),(1879,53332018634781),(1880,47831507476487),(1881,508963938873499696),(1882,62126567923729),(1883,25692699257127271913373702),(1884,140203907670214),(1886,34088014839825),(1887,1783487578738401321),(1888,441403896880578610),(1889,572025877991931983),(1890,2515298594319336799028898450448412),(1891,4095650118955552137298),(1892,12839492374438441771036),(1893,8338883194402104443012),(1894,68725584339004),(1896,123709890871453),(1899,12483657775),(1901,69827176546359),(1902,76471273520688934880198684),(1903,572025878663061566),(1905,117270416693082401068769324),(1906,132503634845865),(1907,2662693),(1908,572019281391763503),(1909,1819524076835577909),(1913,342312608973602825),(1914,53332152868889),(1916,126451958292585),(1918,508966138500743185),(1919,1639378441399410732),(1920,69825297096763),(1921,4685909891720541560857),(1922,1783494178157273166),(1923,9335047906772287815708),(1924,139104395755684),(1925,19663732835),(1927,9445881521099398504638),(1928,1148541615004565708),(1929,47834460512281),(1930,572013781216305193),(1931,9335070436322008604836),(1932,123709890199580),(1933,30240126869509),(1935,563000536124137532),(1936,68726725247027),(1937,62126098341920),(1939,9335137992517053087797),(1940,4058752127206894723113),(1941,10847144917140509089798),(1942,140203907670182),(1944,46734747705349),(1945,83568722632727),(1946,1319596477093814276),(1947,572024230469156911),(1948,4169459613796068098093),(1949,1819524076835553324),(1950,906210496653181138926179958844),(1951,4169428057811008667684),(1953,9335070422577039343748),(1954,508966138500743209),(1955,139103322218702),(1956,69827176136751),(1958,572024227046481959),(1959,2292169807571370176393482675994628),(1960,572019282331631663),(1961,1459208065542299685),(1962,3800421130838347161625),(1963,9445872508950931685533),(1964,76171182090807096301387908),(1965,1139542110183596189),(1966,572004986935435334),(1968,132504910110884),(1969,139104396042404),(1970,140204444623079),(1971,9335183037310157815977),(1972,68726724984885),(1973,8389492789),(1974,40133852315655),(1976,77077839584549018143350918),(1977,463918596079820822),(1978,382838957232398341),(1979,16711491608),(1980,8781690634850322235414),(1981,1143983031339114551),(1982,75566387103578757971460242),(1983,38387564236874176417710124),(1984,623994324093756122520821670036),(1985,37782363340203724858834988),(1986,1955562059937267892228),(1987,72846082621492610465308804),(1988,77380661380295732351074477),(1989,12214304821),(1991,11073413173),(1992,255033179546521786635035754500),(1993,62128917037073),(1994,572010484829167641),(1995,1153060609606656157),(1996,37480242588286357860892700),(1998,2324537475457372700676),(1999,38085258954455229361668140),(2002,132506252427473),(2006,619038331847659695132846284983),(2007,1315105520574857220),(2008,29140413915141),(2009,12214853695),(2010,4169450606598088532001),(2012,591805162583386717836973244549),(2014,15502729255),(2015,314465485176818752197870370822),(2017,3837251556495415623687),(2018,1139543211977023664),(2019,4464575966839121977352),(2021,124258304303237),(2023,1153060608063275196),(2025,9408879933363091505321),(2026,7674732831760427630725),(2029,127007083274373),(2030,127005875380399),(2031,1153061709319610556),(2033,9408979020801432281245),(2034,8855473082259047522356),(2035,9445872508949320409141),(2036,860291444757594268),(2037,85772108308513),(2038,69825095983126),(2039,76473745654668519936524456),(2042,9445818463005819134127),(2043,77380144848953566018568360),(2045,572010483016982557),(2046,1008892084880678937),(2047,1062973768954421416),(2048,1139540462795194525),(2052,571987392802971689),(2053,9335174030109628235964),(2054,85768417288277),(2055,11275214897),(2056,1080990367828746281),(2057,2751668241),(2058,2250741493062791380996),(2059,123151141232665),(2060,9187518942350196416553),(2061,16711753752),(2062,98967322034231),(2063,16711753824),(2064,16710893640),(2065,1148557009375469774),(2066,4685981960860659482665),(2067,222854899623056136559195734025),(2069,68009751991577410062631048),(2070,140204713058529),(2071,9335137995813507465384),(2072,22541666271249),(2075,1148550411634335919),(2076,140204444541135),(2077,224857711657009),(2078,77380661434362018832048285),(2081,8892371099301371805897),(2084,855784545655636019),(2087,14295441504),(2088,69827176570927),(2089,5963285945831363350983996258435077),(2090,1139534964834541732),(2091,92368640671769),(2100,12819284141),(2101,572010484829044787),(2102,1153060609002856636),(2103,129757540491477),(2104,77380661420846272550281435),(2107,1139543212782469326),(2108,77380661380312225092722871),(2109,14905541203348301398060),(2110,1819484488779169821),(2112,436891499951816733),(2113,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170a582c3a70275 0x95c79f4b238c2e 0x2d5612b8816964f 0xd8a5b8c1eb0cb5) (w 0x2aea5c4c20303f2 0x31c0a24abb80ba 0xc641494b8b8182 0x2e8e28681309743)) (q (w 0x209a5d7c3070515 0x88c5fe482784de 0x2f7e3018e3c97bb 0x168c2cf841508a5) (w 0x51c176814e97d7 0x2fc61f7837285db 0x3f9a60cc43d1d89 0x309e24b849506ca))) (q (q (w 0xa4a616c3650531 0x178a61ec1f703ea 0xb406145e38b7a 0x2ef638c8bbc8187) (w 0x2dfe2948b7f0b45 0x24e1f385570125 0x3212620c23f0141 0xbf48054c4780de)) (q (w 0x31ce6e38d7898a7 0x31e637c859706c1 0x16da642cbcb0dc9 0x2cb46344c8b9a4e) (w 0x329e2898ade9947 0x19ca660c2750515 0x268a127c601049e 0x16f45a285e900aa)))) (q (q (q (w 0x1545144cd789d2 0x2ca202ac5e70bd2 0x185c6364a2988c2 0x310621a8c409653) (w 0x338e032805d14a5 0x138445280831145 0x1ed41d748a389aa 0x5843cf4cef9d72)) (q (w 0x2c663168b188f3f 0xe4a55bc519156d 0x101433643938b0a 0x192c2c58ba48cdb) (w 0x26b61b389ac974b 0xe62679cd590ded 0x345e1e483d10076 0x346e2b9843b0b39))) (q (q (w 0x315a68fc5bd1be5 0xe7c3a54d2582c2 0x15a42d0474b80f6 0x3c0418889709a4f) (w 0x1ab437b8b1b0456 0x352e0fb83609a8b 0x2fc61e78bf10799 0x30c2615c6bf1855)) (q (w 0x8f44e84c318e22 0x346635c87091a32 0x25cc6fd4d4f8e22 0x354619e873e92e7) (w 0x2bc05981670131 0x356611e865a9aaf 0xe0259cc5bd1671 0x3b926c0c02b080e))))) (q (q (q (q (w 0x361634387050d82 0x8c21a7c413069d 0x2752104c2eb0412 0x1f3a118c47b08fa) (w 0x25a223eca470d1e 0x362608c89d5802a 0x183e39c87fd0c1d 0x306e1d7842d1835)) (q (w 0x14fe2a283df0a7d 0x26f22a2c3a503cd 0x35642f449bd8916 0x362e7d682bb1312) (w 0xafa3a0c2bd0e81 0x36360d88b15047a 0xfac1d78b431b15 0x17ac15f842f05d6))) (q (q (w 0x7b4006827b0b7a 0x32424484850d36 0x410c3144d8b8916 0x171420283811b2f) (w 0x3eb4190829b0b8e 0x1a6c0f6800b0b7a 0x37062458489090a 0x370415d8d8b0bd1)) (q (w 0x2d0c1d74d8b8b7a 0x10bc587810507d6 0x342f585e9057e 0x1a9450982f50d86) (w 0x7bc2de827b1b16 0x10146cb4dc183da 0xa7c53e85c70b8a 0x1b0c6e0874101ae)))) (q (q (q (w 0x362c3528adf0d7a 0x1d0613d85bd03da 0x362e1f48c930d89 0xfac35f83d5145d) (w 0x31453e86a51b16 0x85430c82a301ae 0x34a42e385c5080a 0x16f40d881f10306)) (q (w 0x35626c5c74104f6 0xa7c38085c50c32 0x363415f86a503e2 0x1d0413d80c1018a) (w 0x362c2f485eb085e 0x854151429f8b7a 0x301a6acc1830b8a 0x367c58d4d9793d2))) (q (q (w 0xf561ea89dc9b83 0x1a946cb86c507ce 0x363408280c9075e 0x35640f88ddd17e6) (w 0x17ac2f4842f053e 0x16f400687411b16 0x1514007429f84f6 0x35642e3802f14fa)) (q (w 0xa7c13d85bd0306 0xb1416184f68e83 0xa7c00785bd0a8a 0x3f2c16284f69b17) (w 0xb162de8d8b0586 0x120c4ba8b2307d5 0x14c15f82f50d4a 0x7c413d85e5075e)))))) (q (q (q (q (q (w 0xb142de8bfb18c6 0x264c50f42f58c8e 0x17ac6c5c1b5143f 0xb142de829f05ea) (w 0x16f46c585e885eb 0x171a6c5c2c5053e 0x1a940c18d590942 0xafc58787011312)) (q (w 0x6d42f580531b1a 0xa7c13d85bd143e 0x3a162cd8b058a 0xb1417a85451f96) (w 0xb1614f85bd1b16 0xbd62de829f143d 0x128603786030799 0x18a20f3c3ad03cd))) (q (q (w 0x17141f583210c8e 0xbc51d837d0546 0x171a017c5bd001e 0x7c4528802f1326) (w 0x17ac2f381b10e82 0x79c17a829f04f6 0x18a2017c5bd058a 0x1a940d88bf30db2)) (q (w 0xfac528848703e2 0x171453e837d0546 0x1d0400781870b8e 0x79c17a829f04f6) (w 0xbc1d383a10b7a 0x121c502402f858a 0xb16233902a853f 0x1ba217ac08310f5)))) (q (q (q (w 0x2a541f5455b8ab6 0xc4c4a047418ca2 0x5b442445378a6e 0x5b44484993908e) (w 0x143c43c4a05911e 0x1b942d786e8952b 0x100c3938f169b17 0x1c0c37e8d190dca)) (q (w 0x156a37ec6210d72 0xeb424690550e4e 0x262459c86fd0bde 0xbc2de8d83057e) (w 0x17be31086b9036a 0x156e6c5855b09e1 0x156a37ec62118d5 0x3f4a2adc6b90b22))) (q (q (w 0x1bf42ad8727041e 0xbc2de83ad074a 0x17bc14085eb0c42 0x156e1f581b50b7a) (w 0x16f42ad80530bd5 0x1fcc146455b836a 0x1a9438082be8bdf 0x1c0e637800e8dfb)) (q (w 0x239c4488b5511d5 0x360e29489408fe7 0x7c26c5c9750b85 0x332c6ee817d14be) (w 0xbc27b897505ba 0x6d41d683a500a6 0x23ac54e886294bf 0x263c43c48a5914a))))) (q (q (q (q (w 0x24cc1b288a51b2f 0x16ac2d285c30e8e 0xadc0f887090c4a 0x1bf4136869d0502) (w 0x312c24680e91bba 0x297c26f87170592 0xfac0da802f0b7a 0x1c0c02983ad0ab6)) (q (w 0x326c63642b7801e 0x13cc16489751996 0xeb401782b709f2 0xade0078703074a) (w 0xbc2de8a3d0311 0x25d42e3897507d6 0x2a9c46748a58b7a 0x21aa44ccaaf1132))) (q (q (w 0x22b64568907153a 0x53c45685ef1145 0x1d1c201816f0e4e 0x7c431285c30b8a) (w 0xbc2de826d0502 0x22b604188788e4f 0x24ca3f9c8a30fe6 0x2be44358ed1012a)) (q (w 0x1fcc46e890711d2 0x1c9c15f83351312 0xbc6ee811f023a 0x14c2ad83eb036a) (w 0x22641d688a509e2 0x1c0c1d282b70596 0x47615b82c7001e 0x23a215bc30d0525)))) (q (q (q (w 0x332a1d2c8dd02da 0x16f44ba8d8b142a 0x10342038c6c89e3 0x10364e18b0e880f) (w 0x156e23b85211541 0x173c42681ab0ef1 0x20c23a84b51636 0x107c27f89c68b9f)) (q (w 0x1bdc37a82210cc6 0x1ab462683f906ba 0x25c2381c30d135e 0xd7c369821f07e6) (w 0x1c9e63f8b9906c6 0x18546368d711ec5 0x21ae34789b48fe7 0x1b3c79e83f91389))) (q (q (w 0x1b4427f86ad135e 0x2d1c489841f0d5a 0x3ee23780fa9133 0xaca451c16b1919) (w 0x3462452c2b11e56 0x1c324e1c5590e26 0x2716355868b195e 0x296250ac6130cd1)) (q (w 0x1b3a51ecdf7171e 0x2966188835d03f2 0x297e3e082f70c21 0x148c50083f31a61) (w 0x12d423d8a5e9543 0x1e1c3c48db5100e 0x244c1158b1a94bf 0x1ce2e68072954f))))))) (q (q (q (q (q (q (w 0x323a1d9c0530765 0x2c0494aaf8ab2 0xb362fd82cc8127 0x1d9a495c6b91255) (w 0xcec3f647678f6a 0x32363008e768fdb 0x23f2647c15b0961 0x2ef264dc8d10bee)) (q (w 0x17dc45d4caf88d2 0x3bcc5624d319166 0x11d424a83f5022a 0x1cb443f4d71931e) (w 0x362e51c8d708e5b 0x2454001841913f9 0x33b26e5cac51ae2 0x9bc15989690386))) (q (q (w 0x3c420e1c0f50106 0x5b44424df39926 0x372a709c12b1c1f 0x263c24a8c8107ea) (w 0x24561db8475122a 0x372e7f282c11221 0x3d46e5802f1471 0x21cc04189d91c26)) (q (w 0x20f248ace13122a 0x245648a89d989d6 0x210c42086ad1965 0x11d40b684eb10a6) (w 0x372e2bb87989967 0xfac2e78e9709fa 0x3434429839d0d5a 0x1f240b68cb3058e)))) (q (q (q (w 0x197c0de86050ff2 0x20c1db82a70b9a 0x286a163c9151ec2 0x13ac42a8a1b9be6) (w 0x24542de8f61058e 0x173c74b8dca858f 0x214c42a86ad1966 0x15d42e74df382da)) (q (w 0x214c42a8df31966 0x3cb22e7c16d09d6 0x173c0e9cbbd03a6 0x1fe43e48469058e) (w 0x245432f81bd0c0a 0xa9c2e683b70106 0x22c40e188c2858f 0x3a5c2ba8dca8387))) (q (q (w 0x22bc44f86ad1aca 0x2dc00745cf82da 0xb1c0d681ab1b16 0x15dc3bc48af8302) (w 0x25a44608a111e0a 0x284623a816d0b9e 0x3adc15f868f14ed 0x11d456280eb01e6)) (q (w 0x18ac14080b710e6 0x15140f88383001e 0x28445fd8d0d1642 0x18143f887f90b7a) (w 0xedc041865f037a 0x4ac48540b78b9a 0x2dc659c8b114ef 0x5f40c081d3115e))))) (q (q (q (q (w 0x2454234816d02de 0x32ca05bc2c7054e 0x70a0e9c16d16ae 0x16f42e681d31436) (w 0x2dc7b082c7054e 0x3d47bc41c3922a 0x3a5c7ae879883a7 0x23041f586ad09fa)) (q (w 0xe0c1ce85e503a6 0xf6a0e9c47502da 0x11a44c7836503b2 0x2dc7b081c303a6) (w 0x6f430287f9058e 0xedc04189150cbe 0x3d4a05bc5bd0b9a 0x2304356898f1d2e))) (q (q (w 0x173c05b8a1119da 0x1fe43d687f102da 0x245432f81bd0c0a 0xa9c2e683b70106) (w 0x1a5a05bc1c3058e 0x2b1419a80eb2092 0x74e23a86ad168e 0x2c841c1862b1c1e)) (q (w 0x70c05b8d0d0356 0x6f430287f90f92 0x245432f83b70106 0x3a5c70440b78b9a) (w 0x15dc6d986ad03a6 0x2cd20e1c475096a 0x70c44242a78c32 0x2ed44fe41c382da)))) (q (q (q (w 0x263c09588891082 0xedc2db84eb02a2 0xb72163c91508d2 0x2dc353802f09d6) (w 0x38e43038c6c873b 0x11d476185cd1c0e 0x1e240fb81c88b9f 0x17a4170821b0316)) (q (w 0x181c33a8e4306de 0x37443158f3a8393 0x7242e5818903e6 0x5c16386050d2e) (w 0x1fdc3e180110036 0x1f143e089fd0a32 0x15d424a879707c6 0x263c1b285cf0ad2))) (q (q (w 0x11a432f83b70106 0x2dc2de85cd122a 0x3b0c1ce86ad1d2e 0x2de0b6888508ea) (w 0x20f20e4c3751651 0x27f44c742c784c2 0xb8479e439d8006 0xe743c282e185ca)) (q (w 0x1f043e188090d2e 0xb1c3e2879b0f32 0x13f42e689150cbe 0xedc3568e971d86) (w 0x2452163c4eb08ea 0x72470782c72086 0x16f448a80b70512 0x11d42908494816f)))))) (q (q (q (q (q (w 0xfac6498886858f 0xdba172c0b70b7a 0x173e34185e9045e 0x72648a81c905c9) (w 0xb9638c86bf20e1 0x2dc48a81c9110e 0x363c2998494816f 0x164c6b28ac50832)) (q (w 0x3d40b6890b08ea 0x21fa0e4c8551186 0x3c4c43a46758bf2 0x35c23cdc9d90f0b) (w 0x2b1404185d11b26 0x38a42db45d181ea 0x172c1b2836102a2 0x186459a8243040e))) (q (q (w 0x160438483351312 0x9e23d6c7190d7e 0x1a5c095839d05c2 0x1e643e087c31012) (w 0x3b0c13cc3e30f8a 0x11d447f86ad1d2e 0x2dc48a865f076e 0xb863cd82a509fa)) (q (w 0x1e5c588878f1dc5 0xe763e08f3b0c76 0x4ac3c7c13510e1 0xb843cd80830bf2) (w 0x1f0e7638b1a85c3 0x1eb40b682e11109 0x245423484750f36 0x29a4413884085c3)))) (q (q (q (w 0x1e6c095889e8f37 0xdd40ee83db0706 0x1e6e7b0817f02de 0x245438c82c70391) (w 0x3c4c46141c99c1e 0x1f2667083ea8f5b 0x245451482e10f5a 0x1fdc3e488548fef)) (q (w 0x72417089151452 0x1fb478287a08f93 0x20cc302815d0fe2 0x359453385d10832) (w 0x174623a808301ea 0x161c0ae897b0e15 0x17441f588290c96 0x383c17080b70f5a))) (q (q (w 0x20f41db89150cbe 0x1f2412182690f36 0x724707891508d2 0x222c789883e8393) (w 0x29641ce41c98392 0x210c4268cb1067a 0xb1c74b8ec30f0a 0x197c23a81c90d5a)) (q (w 0x72670780b7122a 0x17e44268f131175 0x72605b80830392 0xfaa05bc0b710fd) (w 0x2cd432582071ec2 0x1d942348619143a 0x4ac16088b0840f 0x72444e8e0f073b))))) (q (q (q (q (w 0x174604180b70bf2 0x204c7b081db1451 0x24542e88871040e 0x2dc2fc81c905c2) (w 0xe7444e41db8106 0x2dc2fc81db0e32 0x72470789150106 0xb040958872816f)) (q (w 0x9e2095ce0f0392 0x3b0c3568e97058e 0x17e443841db88ea 0xa94041812b03b6) (w 0x245432f80b70392 0x2de2758e0f076e 0x1a64509822f0bd1 0xb947d28a1c8257))) (q (q (w 0x1c220e4c7190c8a 0x1afc2c081e11286 0xe0400483eb004a 0x5f4344845b08ca) (w 0x317413286190ec6 0x1d9a0e4c7190392 0x38c43f41db8c8a 0x12b44c481db040f)) (q (w 0x123c04180b70392 0x2dc071808283b7 0x12b42c38cef10fe 0x40dc50940e3816e) (w 0x1c643228c950e16 0x5b42a485ee845f 0x1afc382427984de 0x1c6422d846507d6)))) (q (q (q (w 0x2c0c42b42c181c6 0x193a1cec88505c3 0x13ae0b7817f12d2 0x8bc62e82c11b09) (w 0x2dc0e480e30e32 0xe72160c48f0106 0x3a721cec47502da 0x193c007839d04f2)) (q (w 0x31740b7817f0302 0x20c05b83eb1a62 0x217c2fb8866873b 0x5b458188848ba3) (w 0x20c2e885ef88ea 0x171c6c0814c8c0b 0x1524668869f14fa 0xfac30282eb05e6))) (q (q (w 0x7c4071822f0c96 0x123c0e482c10c9a 0x3a23b3c083016e 0x25c0a5814d02d2) (w 0x3430282791146 0x5fc0c0839d0c9e 0xbcc175876702de 0x7c40ed8d3118ba)) (q (w 0x192c1f5864d1426 0x724071822f0582 0x2d2c04180b7091e 0x123c0e480e30e32) (w 0x181204bc0b70106 0x1a9c2db84f702d2 0x25c38c8465095a 0x123c0e480e3045e)))))))) (q (q (q (q (q (q (q (w 0x172a074c0b70106 0x185c074840309d6 0x8bc62e8d31012e 0x123c0e481db01c6) (w 0x240a04bc0b70106 0x21da071c8d10bfa 0x25c44040e9816e 0x25e04180e90bfa)) (q (w 0x14d2074c5fd1101 0x382434b4125824a 0x32840bf8eca82d3 0x77c04141c98b7a) (w 0xe0c31581d283b7 0x263a0e9cd0d1642 0x15d40e988b31bfa 0x1a4c23a87791d86))) (q (q (w 0x6b401a8e0f04e6 0x8be0b68a7683a7 0x2c841c1862b0385 0x1f020e1c5cd1a1a) (w 0x37b43bc82798aea 0x1ab474b86970f96 0x74c0e188b31182 0x173423a816d045e)) (q (w 0x3b0c13c41c3835a 0x3a5c34b87cb0ef2 0x383c2e684750d5a 0x25c0e1826f035a) (w 0x21cc04b8887016e 0x2405b848f0392 0x2dc00e80828387 0x37f200ec1c310e2)))) (q (q (q (w 0x148456281690176 0x11d44c784950776 0x21d20e1c0831d2e 0x7405b84ad1a86) (w 0x20c30188710b7a 0x2dc43b84751a7e 0x3b0c35681c2803b 0x7600e85cd08ea)) (q (w 0x21dc00e8097110d 0x21fc0b68885016e 0x2dc43b80830bee 0x390c0ff89e2803b) (w 0x14f45004097862e 0xf8c3568e0d0636 0x1b4205bc7970faa 0x13fc36841c38a52))) (q (q (w 0x338c08c41c98d5e 0x3a12117cc1303a7 0x2da450442798882 0x5843e2811900ca) (w 0x53a160c5270a36 0x222175c5590652 0x171a18dc00b001a 0xeac09d439d86f2)) (q (w 0x4ee2de8b2307d6 0x173a1d5c3031f05 0x179c0c3817f07a6 0x5fe6368c6b0b7a) (w 0xeee0b6801311b1 0x9aa1e9cc811155 0x21b2275c1ed03de 0x1782039c86100e6))))) (q (q (q (q (w 0x284a29ac2230456 0x6546a845cf8ca6 0xebc51746058bea 0x2c1f3848c8c9f) (w 0x1abe34f8ce913ba 0x20da3b3c1951239 0xc2471b477982be 0xf940048f588f0b)) (q (w 0x1e6e2de8a2f1852 0x328a3d0c3af1851 0x2dda3d6c7150c8a 0xbc43947c99a0a) (w 0x1f562a68d468f97 0x125423b84791bf9 0x106c1e747ed8932 0x41f472a873a8fe3))) (q (q (w 0x323a3fbc153176a 0x464030825b0eb6 0xdb439c873b0f16 0x3b44d98b6b171e) (w 0x2824180830f01e2 0xc3e19e81611a4a 0xc3a3c5cd892029 0xc3e50480f10fee)) (q (w 0x1aec5ae89a507d5 0x168c28c85230dce 0x37dc32f8b6d0e52 0x1ef440883ed0732) (w 0x1dd43bd877d0f32 0x39945f0818b0342 0x221418e82e31af2 0xbf437686a70b26)))) (q (q (q (w 0x1e2c0fb8b6b1396 0x26cc5c78a0901e2 0x584692833d16f6 0x1b323bdc5cd061e) (w 0x28f44b88e0d0a5a 0x1ab45a3830317c2 0x2dac5c785cd0ef6 0x5844d981f7067a)) (q (w 0x36c23bdc87f1a4a 0x11e41f18d070eae 0x2bca3c5c69508ee 0x15bc2b583e316da) (w 0x15c455347f79ce2 0x167421086708ff3 0x204e0b08b968843 0x210631881910bb9))) (q (q (w 0x285a444ca350561 0x22760b0888b8a52 0x30a244fc15b1a75 0x2ad2457ce030816) (w 0x40e467748b18a52 0x247621d85a0922b 0x201c1f186111c71 0x26965c48e429287)) (q (w 0x2aca4ecc6031799 0x14c46434a11811e 0x1c6440683ea9437 0x27e2406c64505ca) (w 0x1c32514c1f11426 0x1caa2f2c4c70bca 0x1c9c2d14a358d72 0x353c5d289208e4f)))))) (q (q (q (q (q (w 0x87411085e09243 0x1b3251ec53506c2 0x299e296859d07e6 0x2c23ebc46d0fad) (w 0x30842ef4a698122 0x1a5423986910566 0x2ace19d873894ef 0x26b2127c60b049d)) (q (w 0x15b470649ad8d1a 0x85e10b8b2e956b 0x3db2562c06507a1 0x3ed43674af381e2) (w 0x30aa581c4430c12 0x9dc4524b2387d2 0x2d5e5b08496965f 0x23925aec6c305f5))) (q (q (w 0x10642ed4b979a56 0x29be1fa8a6e979b 0xcf40ca886b0de9 0x3086009888490d7) (w 0x318a614c0ed1889 0x1afc3844c2b8b7a 0x318e29588de98bb 0x19c2643c16106c5)) (q (w 0x330258fc3c9163e 0x16245914c8f84ee 0x328e19684989943 0x29c2659c50f1109) (w 0x19e47ff4cc18f9e 0x338635f83ea8cf3 0x25a2683c2370375 0xd0407680f11246)))) (q (q (q (w 0x248e0ca89f11aba 0x18ec0cc8d7b0459 0x2da2686c343044a 0x2e3c1164d319b12) (w 0x89431d8199045b 0x5b446d4d3b8686 0xfdc61f4d3f8026 0xacc1118f90987f)) (q (w 0x38826a1c26f1272 0x11dc00b83ef01e2 0x44c2d1811908f2 0x14ac5038aa313ce) (w 0x10542d149e782aa 0xc642988a4a9547 0x16143b24319953a 0x353e08a88549497))) (q (q (w 0x23826a8c01d10f1 0x21ea6b2c8ed003a 0x744304d719aa2 0x7446c4d8590c6) (w 0x2e8c0a74d8b91ca 0x7fc1494d93828a 0x372e18b8e431b67 0xfcc2298d690c21)) (q (w 0x14a4298886088a7 0x131a6f6c59f1ad3 0xeec4724df38736 0x207e40f88e29c0f) (w 0x2b62704c52d1c91 0x2bbe439830d15de 0x2ce47b387f3125d 0x38563f98cb89c27))))) (q (q (q (q (w 0x388627184d70fdd 0x3e1a714c0550d0d 0x16d47144e458062 0x17140c38ad89c93) (w 0xf944ee86290702 0x179c0f581b3075e 0x6ce2de836f0bd2 0xebe0cf8fef1c29)) (q (w 0x25268418c0f1291 0x21e46f284a3157d 0x41406080c71b3e 0x12740678ad08183) (w 0x3041c083eb094e 0x1d1c0188a3b07fa 0x17141ec868914ae 0xb2433c86471a92))) (q (q (w 0x3062de8c69005e 0x13ca067c9bd07d5 0xdfc1bc83eb14a2 0x185c0f880cf001e) (w 0x2fec2c980c10c32 0x4342de8c690c8e 0x30601788731512 0x31bc0298e8f057d)) (q (w 0x58418680c1036a 0x306354802f10e6 0x33e44386ad1899 0x35240608c6d0c0e) (w 0x30601788730b7a 0x221c0f38d3910f5 0x18642e185c51476 0x304141828103e2)))) (q (q (q (w 0x31a45fd8d490c56 0x139c41e40c18b7a 0xb2c69c885486f3 0x16f46a48c690c56) (w 0x2214060883c86ff 0x2214060837f15aa 0xdfe80c88908183 0x2204438901910ed)) (q (w 0x320a1ecc0c10592 0x622245c6bf0916 0x31b466586250592 0x40e424583eb06ea) (w 0x1f4a245c283005e 0x332410a814d1ad2 0x5346f6449d8c0e 0x12742e28747041e))) (q (q (w 0x158c6cf8d0f15b6 0x33435780c506ea 0x138c44284ef0b7a 0x21cc2c980c10592) (w 0xf9456d4375805e 0x1b1420681ed145e 0x31a401783750d4a 0x30416482830b7a)) (q (w 0xf9c1ea8a2e86eb 0x3c245837507d2 0x3042de83d90a8a 0x1bfc09084c686eb) (w 0x3d641f2865b0dfa 0xa0c2448d8d0d4a 0x13340f38b0b001e 0x16f4634837509ae))))))) (q (q (q (q (q (q (w 0x1aa438441218182 0x28a45098989097a 0x236a141c5bd1bba 0x31a21bac9031512) (w 0xf5600485bd1882 0x2ba238c42b08e1 0x16f4634847107aa 0x14a457743d58b26)) (q (w 0x12766ee8a288917 0x211c44782571459 0xdd444281850916 0x13bc2718fdb073a) (w 0x16f4060812107b2 0x21ea060c02f10e6 0x30403f812189ae 0x1fc43d4375805e))) (q (q (w 0x122e687897a87b3 0xf544128aad0cdd 0xa40118b3d07ab 0x18ac6368ccb0c0e) (w 0xb240178d2318d2 0xf52251c5bd0182 0x171454d860704d6 0x128c51d80250056)) (q (w 0x10cc2638d230912 0x28bc0d882bd07ca 0x304634862b0bd6 0x16f40f3802f0592) (w 0x2ac4807866e8057 0x2c3c0f58ad90c0e 0x16f4634862b0056 0x231a015c02f0592)))) (q (q (q (w 0x305a15eca052032 0xa0c54d8623041e 0xdd416482bd0056 0xbc060807f0b7a) (w 0x233470f88968057 0x239c42784d70592 0x304017807f0056 0xae43a82cb10ea)) (q (w 0x239c164837f118d 0x133401780c100fe 0x21d401582cb09c6 0x1c6c16483ae8057) (w 0x21d401780c10056 0xb24817900a8057 0x1ea446240c1805e 0x83e44788db105a))) (q (q (w 0xaf650589d3151d 0x6241f280090c9d 0x31b466589dd0426 0xadc44243758b7a) (w 0xbc665816f10e6 0x2bc211883086ff 0x134c42588c90802 0x7c47ee8b15047e)) (q (w 0xfac35d848713f2 0xa416585bd0c42 0x84c0c4802309ae 0xe9c665802f18da) (w 0x404c418423f86fe 0x2bc26988931096 0xa0c5178c35086a 0x17ac2f381b1167a))))) (q (q (q (q (w 0x84c0c48023047e 0x16f46368ccb0052 0x21f2014c2cb005e 0xdf41f5421389a6) (w 0x17ac0c58a44847f 0x1bc30083cd0706 0x23c442588c904ae 0x16f426984d71126)) (q (w 0xac165802906ca 0x1c74471402990ea 0xd946cb428380fe 0xbc26f84e906ea) (w 0x10bc513437590fa 0x3d641f3811c86ff 0x40e41bf800d0012 0x13a426f85bd1896))) (q (q (w 0xebe2c08c5c86ff 0xf5603786010399 0xf561ea898f1189 0x223a251c98f11b5) (w 0x2dca1eac3d5131e 0x128c1ea883f1362 0xff40b785b702a2 0x170c2e283650806)) (q (w 0x137c3848a130c4a 0x20ea1eac71709d2 0x462251c87915f2 0x51c25186db057a) (w 0x123418d80c5015a 0x16ac35280a10a26 0xf542d385a50dfe 0xaec1d783eb080e)))) (q (q (q (w 0x17ac637818b0572 0x137c274871706fe 0x40e46258ddd10fa 0x221401485bd06ea) (w 0xa443d88750056 0x4c2050c8750596 0x2c0a686bb0d7a 0x385c1c0855912a6)) (q (w 0xbf41858d6b10c6 0x23541b28d811336 0x3143a98cca818b 0x13a4463806f0c02) (w 0x2124471825709be 0x1fc14188e71122 0x21cc01480a10596 0xa643a802b005e))) (q (q (w 0x32e47f7906f0181 0xbc2de871b0c2a 0x30606788728143 0x302062c6c31f59) (w 0x35240178c6d0c0e 0x30605088850b7a 0x33e2e28e451fed 0x16b42da867719ad)) (q (w 0x312141c72109a6 0x10cc2f583eb0576 0x16dc66b89a30662 0x2401785bd05da) (w 0xbf44cd8878818b 0x90c51542b990e6 0x1b0c11f86470d0e 0x2c1a15ec02f10e6)))))) (q (q (q (q (q (w 0x123415d83e9144e 0xae415e8c8305f6 0xd9405080c502a2 0x2c1408e171b02) (w 0xa0c30b83810012 0x33c30c81f1194e 0x13a45fd802f0e42 0x320a062c5bd09a6)) (q (w 0x512141c6c30a16 0x12342b389f905de 0x329c06285b10506 0x385c1c082810016) (w 0x33c30c861703e2 0x13a426987211b02 0x2842de8bfb005e 0x35cc050888510fa))) (q (q (w 0xac43a80290182 0x19ea014c8750592 0xc443c4402b9822 0x28656787f6805f) (w 0x3524060c6451659 0x33e549814e818b 0xae632383a70bd9 0x221215dc16d174d)) (q (w 0xbb60b682bd94aa 0xa8a1bac71b1c29 0x2dca06bc27f01ae 0xa21bfc1530626) (w 0xb3c43943af9dea 0x128e19b879487ab 0x3dfa253c18b1405 0xbc465544bd8612)))) (q (q (q (w 0x320a178c589053e 0x308a142c6bd050a 0x335450180eb0316 0x38a42d68cd68a17) (w 0x144e2de8029054a 0x15161588c8f0569 0x21f22b1c651192d 0x3aaa276c83d09da)) (q (w 0xe641e5456784de 0xf2e18b8bae8733 0x8cc05a86251ffd 0x1696224889e8467) (w 0x169e66584e70701 0xa40c1882710e5 0xb440c445ab82de 0x169e7bb85a70b56))) (q (q (w 0x312a2d5ca211995 0x16b601482a51a82 0x9bc2b38b911f39 0xcbc60583628b6b) (w 0x21e423a82e08bdb 0xc342f6823302ce 0xf9c7bb887309e2 0x164c1f28401080e)) (q (w 0x169c16885bd09da 0x406c6a080090816 0x20f47bb8029054a 0x8ce2768c710b7a) (w 0x13b42de8d491ef5 0x8ce43d82330052 0x8ce11984db1079 0xb44691866d1e85))))) (q (q (q (q (w 0x221400486b90e1e 0x16f427784e70b5a 0xb8626d82331eee 0xa0e13e828307d5) (w 0x277c3a681f10b22 0x1c3c32982d51a52 0x16f463890390d72 0xa415282e110a6)) (q (w 0xb8611984ed1eee 0x21dc3158dbb09d9 0x2a6a200cf7710e2 0x20d40578d570422) (w 0x100444042118486 0x10062768c710c8e 0xb4456c8d0916e1 0xfac3108c6d0806))) (q (q (w 0xb841198f77110a 0x31c42de8401107a 0xb4641e84ef09da 0x355c108832f06c1) (w 0x28bc6808471009e 0x348c6368d290c2a 0x139c4428a050702 0x406c3d088af0012)) (q (w 0x8cc7bb8593054a 0xa41708887067a 0xb441f383e9107a 0x136c2768c710b7a) (w 0x1c3c68c4211907a 0xb462af88628467 0xb8619e8c0b06c1 0x4ee32389750275)))) (q (q (q (w 0xb82200c6ad1db5 0x1b6c170440382d6 0x2b4105809885c3 0x3ee47ac420b8166) (w 0x239a205c5bd0366 0x29944644471a032 0xa4108888d119a 0x3b411786f889db)) (q (w 0x8be0b0833d172a 0x13be31588db04f2 0x1acc45544f1a032 0x8be11788708b4f) (w 0x221c014862b0801 0x144a2d6c5bd1a92 0x16f401482a51c92 0x385444285ad0e42))) (q (q (w 0x13cc4398721059e 0x16aa289c211021a 0x10343cd45ab8b7a 0x60c14b8c830b9e) (w 0x102c1f3848d0b56 0x16f41678d41001a 0x1baa205c029054a 0x27ac31085550536)) (q (w 0x1b9c32a8c06881b 0x1b5c7be448d971a 0xa5c14d848d0a8e 0x10341c08ccb18da) (w 0x34004840b1a52 0x16f401482a51a82 0x82c170440b859e 0x84401485590b62))))))))) (q (q (q (q (q (q (q (q (w 0x2bc41a83608417 0x54419e84030132 0x2641058cd68133 0x281402a85e30112) (w 0x17a411c840d1a52 0x3814513842706de 0x102c0d98b450b7a 0x84408684f30d52)) (q (w 0x21cc01482a5059e 0x231c3d4882e8113 0x2bc107816d11ce 0x332c1b28d81004a) (w 0x8e42138089030e 0x17a402a8a05144e 0x6cc5a28e0506de 0xa9416786a90816))) (q (q (w 0x13cc2de88730052 0x407c2898211021a 0x2ed44eb40558426 0x2f448418b7b17aa) (w 0x3144434089867a 0x2660148335067a 0x316328858b13a1 0x221a02acd7300a9)) (q (w 0x2b2c08b41879482 0x45e108802901ea 0x45a0d9c6a91781 0x45e108805502c2) (w 0x2b7c5ae420b87aa 0x2a4c0f8848304fa 0x31c46a086490276 0xa9426685bd1856)))) (q (q (q (w 0x4ee02a88730052 0xa41f583ed045d 0x9f4528862b160a 0x844086813b09e6) (w 0x30ac0f883b70b26 0x154638864910e6 0x35e418e413b8b7a 0x5841608a16841f)) (q (w 0x223c44b833d0eb6 0x8bc2788c70845f 0x154014821102c2 0x13ba0d9c8730366) (w 0x11c46389019099a 0x84402a81610052 0x1334445888e845f 0x8bc448889b112e))) (q (q (w 0x15409d81b302c2 0xfaa09dc2110416 0x3141948d670b22 0x223c44e889b0e1e) (w 0x21cc4488897099a 0x22020d9c21100aa 0x82c02a81b32032 0x221c3d6813b110e)) (q (w 0x4ee1ea80550276 0x532105cc7100a9 0x320c3a0849b080e 0x3941a5827d05e6) (w 0x8f45498029054a 0x4ec38085bd10e6 0x36ec440414d8416 0x82c31583d50366))))) (q (q (q (q (w 0x4340a684f3095a 0xedc02a85930422 0xa4152813b069a 0xa941a6414d9eca) (w 0x4ee09d814d0052 0x67c443840111d5 0x406431588e7122a 0x13cc08b889118e2)) (q (w 0x164c108810d0052 0x84208bc3b700aa 0x221a0a6c0551c3e 0x18ac44d819f8802) (w 0x16f463883751a92 0x53402a83b70052 0x5845418117099a 0x4ec42c80550a56))) (q (q (w 0x13340a6888f0422 0xda208bc3d5022e 0x236a09dc36d01e2 0x6ce466814d89c6) (w 0x38bc41682431aa5 0x1eb438a83350f3e 0x15465e88870c8a 0x135c46a82110052)) (q (w 0x38ba105c117118a 0x8443228add0486 0x20b4236818700aa 0x237c6e180992062) (w 0x135c46a80f50416 0x154014888f118a 0x45c0d983d50422 0x290448a88868133)))) (q (q (q (w 0x26427184cd118e 0x6cc10880550052 0x135c4734099822e 0x19244bc4187919a) (w 0x16f46388c2b1952 0x21cc0b681870e36 0x26604c811700aa 0x31c46a4862b033d)) (q (w 0x26444280290b7a 0x26608b818700aa 0x61e02a83af0421 0x18cc70640998132) (w 0x138c26688c6833f 0x223426b88908367 0x181c52e8c6c8417 0x1b343468946845f))) (q (q (w 0x2352117c055045e 0x6ce0d988c509ae 0x61c0d98529045d 0xfaa0c3c11700aa) (w 0x7c42c881b385e2 0x221c81c865313be 0x16f46388d2909da 0x197c02a859310e6)) (q (w 0x45c0c388850132 0x8be43982cf09ae 0x5b40b089ab0415 0x26408b8187110a) (w 0x266014821100aa 0x194c5c6828303e1 0x221c69489e92072 0xb3c04c85bd18e2)))))) (q (q (q (q (q (w 0x5b411788c70d52 0x45c02a8873110a 0x138c43c4055830e 0x15608b887700aa) (w 0xf6404cc4d710ed 0x1541448211021a 0x61e14483d8822f 0x82e108810d00aa)) (q (w 0x8be2de833318d9 0x13043118a75160d 0xf9c4ca822f1a46 0x82c2668117076e) (w 0x2c06586a30b7a 0xa9402a8289050e 0x1aa437140cb8052 0x1a7406583eb0c42))) (q (q (w 0x320c3558eda8197 0x25144438a2f097e 0x32c14f83eb0c42 0x16f4638862b0052) (w 0x3c43f640cb8416 0x236a117c1610226 0x167c2b9822f16be 0x2ce47e9888702c2)) (q (w 0x14642de81170052 0x82c26682110196 0x43480e80288197 0x32c02a82890422) (w 0x1c6c7098e148197 0x82c2668117076e 0x45c065887c822f 0x196a065c20b09a6)))) (q (q (q (w 0x2b641b786210366 0x1541448029054a 0x6ce0f781ed0b7a 0x145c4cc8cbf10c9) (w 0x28bc32d84c118e2 0xa424382f115be 0x7bc2de84d300aa 0x82c08b80cb0d7a)) (q (w 0x3c244828483df 0x7bc1f585ab0302 0x82c06581b31a3e 0x129c58340cb822e) (w 0x134c57d8029110e 0x82c2668211021a 0x32e065903900aa 0x62c745821b0115))) (q (q (w 0x32c15e41178b9a 0x3902014c02900aa 0x156335867307e2 0x34f2065c02910fd) (w 0x65459341b382a6 0x82e19b8ab283df 0x1672108c235003d 0x2932117c43f0ade)) (q (w 0xa0e38286850d56 0x44a142c0650229 0x3a52143c1191c9a 0x1d2403a42c1934a) (w 0xb8619e8934859f 0x1c1a178c0e510e5 0x2472199c64d198e 0x9fc439434d8ade))))) (q (q (q (q (w 0x87c5ec87fe84ff 0x167a1b7c35f06c6 0x39406743758a3a 0x12ec6ba8e5c819f) (w 0x2e6c33840e59542 0x2a7409443af8c6a 0x15d42578273017e 0x1e1c40e8a530ebe)) (q (w 0xf041d78e6714fe 0x1743568ae101ca 0x1142072c5fd05ee 0x27921ecc3890bee) (w 0xfc66ed89190bb2 0x2f62200c1ff166d 0x7d4402440382a6 0xc245c48363189a))) (q (q (w 0x2dc224824e880f 0x110c1e840b792e2 0x2ec25c440b94de 0x294c29a823102d2) (w 0x323474883c1078a 0x180c31a8f37075e 0x19c02f82f70d5a 0x2dc2218f4482d3)) (q (w 0xbdc30181691c1a 0x1cec05d8e1a816f 0xf04127878714fe 0x12d45898aa7096e) (w 0x1ab405b847b0aea 0x21ca05bc06700be 0x5ec4394169864a 0x8c6151887282f7)))) (q (q (q (w 0x21ca070c0e110e5 0xb0c43940d381a6 0x9ee13d88728547 0x21ca14ac29510e5) (w 0x9f44394297852e 0xb0e18f887284fb 0x21ca18fc32110e5 0xa2416e41838306)) (q (w 0xb5614482d485bb 0xb5a16cc28905b1 0xa240c442d78512 0xc8614483308313) (w 0x21ca14dc29b10e5 0xca443942a18542 0xc9e1938872864b 0x21ca194ca9310e5))) (q (q (w 0x2fa4439433193be 0x10365ed88728783 0x21ca228cb9f10e5 0x39c43944719756) (w 0x12364ce887281cf 0x21ca253c9f710e5 0xa2467444af99be 0x12e666e8872896f)) (q (w 0x37ba25dcbc110e5 0x3b7443944bf8512 0xd6e1ad88728983 0x21ca276c7a510e5) (w 0x1adc43944ef9f96 0x144e1448fe889e3 0x21ca03fc28900fd 0x287c4394289949e))))))) (q (q (q (q (q (q (w 0x16ae6ac88728b23 0x21ca0bfc17f10e5 0x35c43942eb85d6 0x16b6615887281af) (w 0x2702067c0cf10e5 0x23622d8c017002a 0x16da2e7c8dd0052 0x16f41ce411f823e)) (q (w 0x244c20f88aa873b 0x2d3a2f1c6ad0dea 0x3dd414945ed9a5a 0x73c58e83ce8c03) (w 0xce06c80328c8f 0x2c8a06cc1710525 0x172a327c1310a22 0xff630b868907fa))) (q (q (w 0x39e232ace2d1a05 0x19ac73782df1736 0x2c6c5a38e431bd6 0x1c2a32dc6ad1d22) (w 0x2392336c70d146a 0x1a92337c5cf02da 0x8c233cc6c104fa 0xba342c27d0586)) (q (w 0x3f0c39d402f8606 0x152445146878516 0x272452946a98b02 0x2ed419c8a7f1bb2) (w 0x56c6728be52106 0x390c0e488a88d5f 0x162438246b7935e 0x16a426346bd8d7e)))) (q (q (q (w 0x12641fb878a8b53 0xc2474546c3892a 0x23aa362c53b051e 0xb46186830b05a2) (w 0x1b4462683f90c21 0x2f3c4b846d7861a 0x1bfe02d81d08dfb 0x2ad2380c2a90b95)) (q (w 0x824340471d875e 0x8ac4f84209958e 0x91c338822b844e 0x9dc07e46818bfe) (w 0x2eb44da82b5007e 0x2b5c3a881950bf2 0x2aa2390c33d14fe 0xc644754741848e))) (q (q (w 0x25a4460474790c6 0x3c22c874a8e93 0xddc24283eb096e 0x28e456488b6896f) (w 0x20f40af88228e97 0x120c17887d48e9b 0x56627283eb02b2 0x20841f582f118c1)) (q (w 0xddc0ac815502be 0x11b4272874c82ab 0x56482b883c82b3 0xa620acc4e508da) (w 0x564154874d86ee 0xb640aa85a08ea3 0x1c144c485690a12 0x1c1627184e50e0e))))) (q (q (q (q (w 0x20f4431892710b9 0x55417885a30a62 0x55626584e51a8e 0x55428c8a01110d) (w 0x19f43828299026a 0x1a641f586070cee 0x10e43a889b90b96 0x1d8c22c846108da)) (q (w 0x214a0aac37702b2 0x57c41746778ef2 0x19de33b80131092 0x1c042e1816f0cc9) (w 0x22141bb86151e12 0x56421c85a30a32 0x132c23681550cee 0x11644dd887d09ca))) (q (q (w 0x21f20aac4dd08c2 0x37ec16c415989ba 0x116632583db085a 0xf6c0238045057d) (w 0x1afc5a183ea88c3 0x14c37846778d32 0x18640c185ca8cfb 0x19fc21987828307)) (q (w 0x30c46cc871119e2 0x20f2219c3770c2a 0x282441e46f19592 0x132c0ac86f10e03) (w 0x120c25b46f189ca 0x25cc1908ac0896f 0x1afc2a685090a1a 0x139441e43219312)))) (q (q (q (w 0x5bc16882928a13 0x132c1bb8f090026 0x97c32e83da85a3 0x1c94344867f03ba) (w 0xade15b88c083bb 0x26242a580eb1411 0x172c0b781dd056e 0x55426e85c318da)) (q (w 0x14241bb87630de2 0x776271815905a2 0xade35586cd1109 0x9b4148450d8a32) (w 0x5bc28685bf0d4a 0xb440ee86070936 0x15a436d859e8a1b 0x116432580851bf6))) (q (q (w 0x1464271832107d6 0x367c50743218d32 0xc8628c84cb0642 0x26e419087d31181) (w 0x77430386170a1a 0xddc3b1850905a2 0x1bc40ac815509ca 0x139416e41dd8a32)) (q (w 0x37020eec1dd09c6 0x2804303867f0c56 0x1c9444388850a32 0xc86009887a85a3) (w 0x137427184cb05a2 0xa22168c15902aa 0x77424d8519056e 0x181c0aa82d10866)))))) (q (q (q (q (q (w 0xbf436988848513 0x138c14485bf08a2 0x55421984a5026a 0x139428c81dd05a2) (w 0x2efc4e242898c0e 0x21642cf85f90ad2 0xade41d8161169a 0x192c2cf856917fd)) (q (w 0x15742a683eb1a1e 0x1b4c3668313056e 0x15ac53942b78a32 0x167c63f8bb907e6) (w 0x21fc68785f90b46 0xadc28c85b910e2 0xa242e188850cbe 0xddc0c1898910f6))) (q (q (w 0x139409a84cb0f96 0xb44219815903ba 0x776378887502aa 0x2ffa144c6f110e9) (w 0xb7215bc1430c96 0x138c27283770ec6 0x10ce33e846085a3 0x1ec120804f07b5)) (q (w 0x624326825f034e 0x1a8414089b903e2 0x26240aa83770866 0xafa0d3c28905a2) (w 0x26240c481d50186 0x69c085828905a2 0xed2061c4e50996 0x76416e41d5856e)))) (q (q (q (w 0x1a8415f81d507b6 0x69c08580c31372 0x138c26584e506ee 0xa24168898902aa) (w 0x26e40ea83da8187 0x30c004802d0042 0x26240aa84cb06ee 0x1272010c28905a2)) (q (w 0xa2416880210b7a 0x307c41d4021893e 0x41ac14840c390a6 0x7563a38383034f) (w 0x15c6d081190185 0x15c40ea83db0fae 0x55427280d50e8e 0x221c30a816f0996))) (q (q (w 0x18640c481590042 0x26e401683770b86 0x30e4dc802d001e 0xe0c0d3874d11d5) (w 0x624061807b07b6 0xb444386150c32 0xddc4dc85c302de 0x132c010815902aa)) (q (w 0x10cc19a8e0080f7 0x1d1c47580d5001e 0xb4350828902aa 0x840ac88870cca) (w 0x7741bb816f0996 0x622061c07b0b7e 0xcd40758dd10a96 0x1bcc37b89370c56))))) (q (q (q (q (w 0xa4434780c30ae2 0x5bc03d828902aa 0x5640108887005a 0x3c2414c88848043) (w 0x1e22010c3770042 0xc5c1f18e091e52 0x390c2fc851d0a5a 0x23944488e731402)) (q (w 0x37ec44389e511d6 0xf6c1c18143085e 0x104464880090046 0x60430386150c32) (w 0x1a6c23989bb096e 0x351c4dc85c31686 0x132c1bb80211b7a 0xa240ee815902aa))) (q (q (w 0x226c80988368043 0x10dc3158b4710a6 0x221c2c780790086 0xe7c19a898907b6) (w 0x26ec30a800f0866 0x170c5a184ef090a 0x13946de8d47026a 0x60c0ee815509ba)) (q (w 0xa24010827b06ee 0xa8442d402d8996 0xddc30a8f090b86 0x1ee016802103ba) (w 0xcd44c48e01110d 0x30c21980e68187 0x9ec1bb818302aa 0x840ac802d0996)))) (q (q (q (w 0x8603d88850512 0xcc2016c4e31106 0x12d203dc6df1fea 0x15bc317838f15fe) (w 0x356160835e8187 0xd420a1c7191931 0x2f4437e41558896 0xd8c296851d03f2)) (q (w 0x26bc62681611e92 0xdd20c1c6ad061a 0x7fc33541a78ada 0x7561848253051a) (w 0xd720ecc0411ba5 0x776129866b0406 0x7e64b88f8317e9 0x9061868c2d1335))) (q (q (w 0x7e2129c33f1dd1 0x53a140ce430c16 0x2032144c08d01c2 0x11245184299960a) (w 0xade0fa89e28543 0x38d2160c4151285 0x10f433442d18892 0xd940b789c086a3)) (q (w 0xfaa1cfc5c30b8a 0x3a7a1dac621074e 0x10be31683af1b56 0x309a219cd4b06bd) (w 0x280222cc93f0d2a 0x1ee44ad44619946 0x2f8c37a877f0d16 0x2e6c10e8e9e890b)))))))) (q (q (q (q (q (q (w 0x105473e8eb28937 0x127e01a87ec893b 0x131a252c63b168d 0x24e2244c489020a) (w 0x126225bc9f1007a 0xfbc3f444ef86ce 0x112460c45098932 0x1e9c7ad86ea8a1b)) (q (w 0x152e2ac8713123e 0x15542a38c330fd9 0x180c7e145478a32 0x21ec28785c08aab) (w 0x2e00587548a1f 0x220a2aec9cf1189 0x253c375458f8196 0x197634387868b7f))) (q (q (w 0x1ae45b384bf0dcd 0x195c3288b66897f 0x131a332cd151312 0x3d344f8411b8236) (w 0x1cec4a4467f8686 0x36d2344cbb50d0f 0x2cac7488e65067e 0x1ab4523862d198a)) (q (w 0xbc40384608d37 0x2c8443844618d96 0x1b9e2948a8c8dbf 0xafa378c33d0e05) (w 0x1a3424b44c5898a 0x3b44f746fd9db6 0x45401c88a48e0b 0x1da43b98705147e)))) (q (q (q (w 0x25c83d403992ba 0x309445a47078686 0x35a4631886c8e4b 0x1d4655c88b48e8f) (w 0x1d4e470816d11d9 0x17ae2f48f710bd5 0xe23aaca8911c1 0x121c5a0476384de)) (q (w 0xaa615488708ee7 0xf961f283e90ac9 0xd8474a8b6f01b1 0x146c66d843f0f82) (w 0x58412b85f50a4e 0x113477e45658c5a 0xbc5cd8bf8889b 0x69c3e083e301aa))) (q (q (w 0x3563568163088e 0x217a0d3c1f910f1 0xbea3bcc8c50a56 0x22c470742fb84fa) (w 0x1e2e2ff80828f07 0x208a3cdc80b10ed 0x38623cfc877189e 0x179c2f483830316)) (q (w 0x39c11847a181ea 0x1e9616f8be281cf 0x46407680f10e85 0x9343c447a98226) (w 0x38b41af83630672 0x107c56b47ada106 0x184a3ebcedb0fab 0xd4c59b895507e6))))) (q (q (q (q (w 0xfce316873f067e 0xd7c201821f0fe9 0x4640898363006e 0x14cc2f147e98616) (w 0x26bc402c5210fff 0x21f44438885003a 0x20862338a68903b 0x20540a585150e19)) (q (w 0x119c768865907d6 0x2cfc056826708ba 0x99e0268047011e 0x50c23789f307d5) (w 0xfac2d98b22904b 0x2cc40a845d08de 0x14546fd42c5858a 0x24cc40a81eb046a))) (q (q (w 0x2a423380cf028e 0x2a61788553001a 0x8d421b8ce11bf5 0x24440a88a304d6) (w 0xb1405480ad011e 0x2e2c6c940a98aa6 0xb160f68169011e 0x183428ac2a31079)) (q (w 0x21dc02b846a8c1b 0x220412b8a45039e 0xfaa235c70b0e32 0x11ac2c085871042) (w 0x8ec53188830bf2 0x6e421283490472 0x6e643f88710316 0x742ab80cf10f1)))) (q (q (q (w 0x16042c3887b07d6 0x23c1a481510b0a 0x53a212c6db1312 0xc6c5c3414f894e) (w 0x23c0b480ad094e 0x369c2d7892c8637 0x134418d84350862 0x21e422e801d10f6)) (q (w 0x15242ab855307d6 0x5a40478425029e 0x298c4c483471106 0x4340a881b9057e) (w 0x145413d860d0db6 0x8341c085ca829f 0x9c05880791306 0xfac0a2845d013a))) (q (q (w 0x15242ab85531746 0x23c0b48009001a 0x12402780ac8013 0x20c43d8d910b66) (w 0x220438b85f51106 0x144409888a31646 0x24067814b10f2 0xd1c1a48169011e)) (q (w 0x3443f88711312 0x209413580b28013 0x16146c887090b66 0x99c0418a1310f6) (w 0x2a419485f910f2 0x11c02681af1106 0x2415f8a630cfa 0x21c436d887f029e)))))) (q (q (q (q (q (w 0x183428a815104f6 0x14540b0887d026a 0x220c26e88ac8013 0x16dc21b87170766) (w 0x161c22e809f0cae 0x52466883eb0652 0x42c06380c919fe 0x9e43d8b09001e)) (q (w 0x17e4023ca631105 0x21e400e80468093 0x14c02280a9009b 0x12443d80270096) (w 0x132013c87f10e2 0x4d401340498aa6 0x842013c87b0092 0x1afc38685b31882))) (q (q (w 0x24cc19482c30c9e 0x161414488a3028e 0x1722024c08d01c2 0x3f540568bff0046) (w 0x26242c2809f0cae 0x3104135801e8047 0x8c509870d026a 0x3b446dc81430c52)) (q (w 0xbac4c480490a92 0x38404682c50126 0x16140828107001e 0x2443e86db004e) (w 0x54428a810d02c2 0x2628a815310ae 0x215c011c1531079 0x126687887c804f)))) (q (q (q (w 0x12e7f58ffd1095 0x21f2026c7cb0011 0xf7c2bc404f865e 0x280471c87fe80a7) (w 0x28043308b4680f3 0x16dc645851906aa 0x21fa046c1510872 0x21c42fc809f8f96)) (q (w 0x298c44181350153 0x207431d84608193 0x1b1c5a38a5900f2 0x1e600e88870d5a) (w 0x2f7c067c4d110ed 0x390c2998a7103fe 0xd541ab8339135e 0x1f2c43f8079067e))) (q (q (w 0x4d4438801d10f6 0x220c02688871a1e 0x1454151804914c6 0x7fc5ef887680f3) (w 0x390c1fc8a7102b2 0xd541ab8339135e 0x1142070c879067e 0xbf41ac8bdf02de)) (q (w 0x15dc26e86b710ee 0x132443d80e11226 0x21c403c887905e2 0x9c0248d0f026a) (w 0x13428a88870046 0x1e61518a631106 0x132443d869b013d 0xa8c44380c90092))))) (q (q (q (q (w 0xa02070c04d00f2 0xcfc1aa83390c12 0x1f2c43f8cc5204a 0x95c57280e110f2) (w 0x32409a887100f2 0x33a03cc04d110e 0xcd415f818b148a 0x38612b8e6d1616)) (q (w 0x15fc2c1898507d5 0x127a082caaf0e3e 0x21dc007843d1832 0x1aec268812d153e) (w 0x3c6444284fd199a 0x13ac59f82be820f 0x34c253813105e6 0xc9413d82eb0296))) (q (q (w 0x24643598f9881a7 0xf43f68cfb0dee 0x21dc0378afd022a 0x2441f5841109a2) (w 0x3841aa810701a6 0x4144408b0b04ae 0xa2443d84c910f2 0x221478c83250e6e)) (q (w 0x145436d888700f2 0x9c01188830192 0x298c4388d0f0092 0x54402682a3026a) (w 0x2bf4067402384f6 0xcd453582bf0316 0x95c011827b06c2 0x298c44180a910e2)))) (q (q (q (w 0x10fc1ca404d826a 0x1da43a085350f6e 0x16c1f9817917fa 0x72c0e7801503f6) (w 0x17fc71782df15fa 0x29ac15f407984ae 0x38bc19a80790316 0x95c3e5887f16e6)) (q (w 0x4d453188711106 0xa94256804d10fa 0x11a026c02304f6 0x2214026887b0e6e) (w 0x1360168876808f 0xf6a03cc4731be5 0x400423183650736 0x281c42b8497064a))) (q (w 0x8423680bd10f2 0x1a443b8b751046 0x2f4c02b805b00c6 0x21ec30a81190226) (w 0x218e6e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(4,1148544361098018849),(5,100065759912069),(9,139102516093015),(14,123703179010133),(15,7674638256168252850309),(16,5132046353396393125466958073167897),(17,12281348129),(19,10470228001),(20,2040039),(21,38387564173826530413551648),(22,16174981321),(23,224858516987950),(25,59243416400322270162124933),(28,30829637780739422731575300),(35,824226909113450521),(36,15033630753),(37,123155772538913),(38,16174981192),(39,15033565217),(41,12913153249393488019533),(42,2292179711696996158189207577559084),(56,2109625640724954896890133483814928),(57,47152682302493003382161436),(60,67103426737414140121497683),(61,626470506366892813178392518708),(63,1139537709519003701),(65,66527433515093),(68,38388006706505075197739033),(69,9372026980363782176934),(70,633893310382394418246206496801),(73,8301958159064376705157),(75,572025875844210733),(76,16711868488),(79,12281757748),(80,37783101264014815430705177),(81,468430990323638319),(82,8486403041664314974233),(91,21104030033901640812728881618362900489),(92,33852062992223840661471248),(96,9445881516150925058238),(97,4169432591650964299855),(98,9445881522747994726607),(101,2039910),(103,15101255752),(104,86321931657350),(106,572025878662987793),(107,959370085729984564),(108,32988905971753),(109,86321931657268),(110,14295441480),(111,117108257234996),(113,9298239987019668201577),(114,172884214037722241537469079757871506333700),(115,7859159749997756465204),(116,131949516365897),(125,77380144799411771899355281),(132,549710364954037452123342520454),(139,5152326320370185542513675290861574),(141,999917328870719641),(142,631421964108098477983595118724),(143,9445746397716005126297),(144,16711753814),(146,698236568946338024480699547666),(149,9408970011955728621740),(154,12282306612),(155,279801652587471650594130083872),(156,508960089374457885),(157,1480766946375792021628752140361746),(161,1148550411231813822),(166,1121528262100385876),(170,53332622778385),(171,50583239622709),(178,34088417468441),(180,103915459944500),(182,16979255381),(189,95119098552372),(191,72846562344937013403631668),(193,572025878662783001),(195,1139537713680285749),(196,774711505958502453),(207,314474553079813667132507897902),(209,9372026963314640625769),(210,391842307323961369),(211,524924358466898575778549973036),(217,85771570913305),(225,563017030140862524),(228,68725852823612),(233,1787969186388189202),(234,4169459613795531243565),(236,21460573363691889757585447),(237,1080973869852581973),(238,508967238012223533),(239,131954818097257),(241,311992325771687482215172071449),(242,8855473066865884733464),(243,1040455773166428295),(244,220455974060076),(247,508963386433019940),(252,309510702373046261654355296300),(254,1148557009375428781),(256,3837138962656239099909),(258,51682885181459),(259,126457259958377),(260,77380661434357071902245053),(261,213859239911468),(263,307027567890899491850291560476),(265,16711868512),(267,130302598029444),(274,30239925592079),(277,61026586763311),(278,38387453335714109019439118),(279,508960090381541455),(280,846774597487591476),(281,1148557009912316124),(287,119860593467525),(288,8389304373),(295,4612194969170645196841),(296,34155475169369097972744221),(297,69826572435503),(304,1040401338749870105),(316,436895898267099168),(317,12282388532),(318,12550823988),(319,12013690932),(320,2576175538828874190838386907365422),(321,5192928280801425454344666702913628),(322,40133852315653),(323,1787969187931750425),(325,17531453724441157293981700),(330,12685041716),(331,12013838388),(332,1148550411634614487),(333,12684927028),(334,508935897702727709),(335,1139534965237276850),(336,4612194978517903646793),(337,12282175540),(339,9445818456958035165357),(340,11073388584),(341,1080990367828877417),(342,8855337961076086874140),(347,270246217769164845),(348,1085494518219399334),(349,6510272597),(350,16911884341),(352,1010196855121231822689615314988),(355,68725584355413),(358,3800421132488487018521),(359,122406395747280599906304004),(360,4464621033075992436809),(362,100066833662005),(363,136351657033781),(364,136351656902709),(366,136350717378613),(368,69826370789398),(370,1148550411634614491),(374,47834460512309),(376,117108525670452),(378,117655865196629),(379,572019280922140745),(380,1153061707239088283),(381,9224227824150619832372),(391,572010482681225241),(394,3136270784692700471302),(396,68725986730013),(398,37478951172067865758367772),(399,139100906020916),(400,139102583955577),(401,139100905914525),(402,139100905775156),(403,139100905906228),(404,103915527053364),(406,1639371844329447468),(407,9664471073),(408,139100905914420),(409,77380661420846272885686447),(418,121502545084448),(422,436896997912944672),(423,468430991934496847),(424,4169459615997977288777),(429,77078355872641819284504604),(436,14942191480071398768646),(438,222105442828317),(439,3320765255824123011104),(442,563003286044237856),(444,16711852056),(447,563012078579982361),(457,77078356133924276428005582),(460,54168150451399864465723891528436350982),(462,127007083233413),(463,129757539377205),(466,1139547059529613432),(469,37782363340203725060161580),(471,4686022496006152257583),(474,9335119981416944427207),(477,1139537157682937943),(479,8486403077402872586264),(480,1148557009375043636),(485,309503447969474753250602401796),(489,3542202751401538994252),(490,16711491636),(491,1819516375891632160),(492,38387859348748909282779161),(497,224306412503116),(498,1008927826794635420),(504,38387195238944507204976679),(510,1153054009516753060),(512,38387859393793699971702821),(513,29140078272537),(515,68723033874464),(516,5192928284427686408865239228973212),(517,37783433377475084505653256),(518,8117535783463230349364),(519,71334740861516989099909265),(526,8855337975369738035254),(528,5172633476378964512527236532404272),(529,4899151889),(532,270245116848054277),(535,4685981958661636489263),(537,4161118240),(546,1787976884513071108),(547,563003284902903825),(550,508966138500685841),(551,14905478148554867605533),(553,33853944704252141176717328),(556,9445872508941870997533),(561,1139523419156750481),(568,1139542110049198132),(574,563012079385419817),(575,14757823148216879308818),(578,21103725755664602350500046195415957548),(580,999917328065290387),(581,105013561794608),(582,9445872513899069415476),(589,4685968447862754123823),(590,4169459613798350053421),(592,4464440867097980248089),(593,68723436609568),(594,572025879065509935),(595,86321663098932),(597,1148557009374421024),(599,1148557009374912564),(600,34155733477830424946540573),(603,34088551882759),(604,1139543211976663092),(605,1153060607123234868),(606,314470926228473253214082777141),(607,5192928284428276736200244093747253),(608,76471273272983254901096476),(609,1148544913740849359),(610,64987548226606215304986790),(630,77077913330979720786182196),(631,50583239761993),(632,9408979020802975932468),(634,9371648620262064889941),(641,109959283875945),(644,3394583760066339667993),(645,69823657405496341939281973),(646,37480869791098411579678748),(647,16980295801),(649,860291444220592181),(655,97926828689898649003040838),(657,468425493705203782),(663,9371981927318366920809),(666,468430990793498671),(667,8389304349),(669,483381),(671,12839492374438441811996),(674,2287643987311497232388),(675,9335065932714931200006),(677,9408979018055069393053),(680,4503227309700006360497964179464200),(682,4464440855001540378631),(685,563001636575420442),(686,524947026748403106550892535833),(689,9445881510652964102334),(690,2576145825246059582091927163838489),(691,279256165937225769),(701,3173168776439746789401),(702,12913288357382778961998),(710,369324308247527443),(711,983142),(712,1017930623573082164),(722,563012082338439197),(723,38387933104204405648506956),(724,9482639882014462361750),(725,1017911383931650100),(726,132506654711860),(728,46732801024005),(730,215419702752330950350376943620),(733,26106183779),(735,9445872506202151641141),(736,139096341798996),(743,116556286443604),(744,8486403079601895841820),(747,27203967257159742351622150),(753,38388006891177951707627582),(754,5172633488774476053746941877870742),(757,77077544414125840653402246),(758,20771479616326887109168025268530839593),(759,5839167517),(768,46733271146501),(770,572019281995685929),(775,4575296993365510701100),(777,4575283464424686731308),(799,15101239368),(803,4827785482275393497908434744713224),(810,32946733884750300218564654),(813,4686036006805437251688),(814,17281444704722641977908873823422398468),(818,77380661434356520065622188),(822,77078171666487937311948990),(823,9335088446873300566118),(826,126451958226985),(827,1148555909863686345),(828,1148542163887808564),(829,1819524076029780000),(831,572024226576769071),(832,36574175367821401210085417),(834,842263300809064500),(835,38385350312301467625635844),(836,38385350312301468095496198),(845,4686036006805034557527),(852,9408924968811823866001),(855,38386973832960931631702041),(862,1153061708313092311),(865,2576135918400793430707230954848280),(866,30829563980250129988116486),(868,68727731888181),(874,39881383643390443131807643919503704200),(875,13429792702691700809772),(877,9663946777),(878,1139548159443697837),(879,130857387352104),(883,68726725288021),(888,572025878998343733),(894,572017631520391223),(895,3837138962656105013255),(896,10201341974),(897,572025878998401077),(898,1751930493294796804),(899,14905541237433698803765),(910,172884214058004657791356654391719614857274),(912,1416262035383727805107924890331453293351739416),(914,9298113876332685008950),(915,37782510945688110338900000),(918,131956831363177),(919,213856219611140),(920,216055242866692),(921,1148557009912299708),(922,572010484829126688),(923,16979533911),(924,213858904293420),(925,222652312633348),(926,3318039),(927,4685981958661636341798),(928,4169432591649823121449),(929,21762140573662811898560516),(931,1135023664799686749),(932,1135007169977425956),(933,117659958190103),(934,117111478263861),(936,7822239228153448603702),(937,1144053407936053374),(938,9371900821843076718645),(939,3350807),(940,3557064723),(941,572019281593229374),(943,3318043),(944,3350811),(945,3763383518155996602372),(946,9445881516150320717996),(947,3837386676579804192790),(949,3219749),(950,3252517),(952,3350821),(953,1017933926738837627),(955,3252519),(956,7822320292946741272648),(957,314473343821912120180496203801),(958,3350823),(959,216057927548972),(960,68722496970784),(961,53332153114692),(962,1319588229816950830),(963,222105241501740),(964,224854020571180),(965,544997683157966889),(967,12281348136),(969,2271852728392916064217720206721040),(970,68723637968928),(971,213861052039244),(972,216060075294796),(973,7379269648765816676439),(974,572010485097168925),(975,900799096821628960),(976,8781690634850322014233),(977,222105577119788),(978,69826370838587),(979,1148557008301646014),(980,21762694075073012154105860),(982,1842042070140002336),(983,3252549),(984,76473708756679523212951740),(985,3318085),(986,140203907670151),(989,3252551),(990,3318087),(992,222657145061452),(993,38388006931717495716503634),(994,217709342736460),(995,27381252195),(996,37480722203628425615679529),(997,15503646772),(998,33853465129440271045066768),(999,562979093835259945),(1000,3318097),(1001,68726725247029),(1002,33854018585813373099032620),(1003,2576168110887034289502884068704300),(1006,3318109),(1010,15053106167432971141196),(1011,3318111),(1012,238708374383042564),(1014,414377900197355526),(1015,1139528367697477686),(1016,4095645602710534299656),(1017,9335137995815655211208),(1018,2213848004917117108228),(1019,15053106176229332672544),(1020,572025878663061551),(1021,2213848004917117394950),(1025,3285357),(1026,38388006891179600975142974),(1029,4685981958111478079561),(1030,1148550411634614478),(1033,563003285440167961),(1035,68723637919792),(1036,633902378358955601204949336086),(1037,572013783632502857),(1039,1139533865389334624),(1052,10469777441),(1056,4169432591651031081001),(1069,1139540463332327612),(1077,572017632728244265),(1092,391851654649405462),(1098,900782054391398432),(1100,4686036006255144190012),(1104,140202699579596),(1105,77077913344508114605678737),(1107,51133398310982),(1108,32946770778245046251143196),(1109,3542202753600629358668),(1158,463922444504809545),(1159,463924093772251215),(1160,8855473083358559150134),(1161,69827377741886),(1163,563012081533165641),(1164,69825297276990),(1165,4026982453),(1166,436900846203641888),(1167,1148557009174143191),(1168,9408979020803647135957),(1169,4685936895723972141081),(1170,140204713058492),(1172,572024230469492798),(1173,1148557006959247517),(1174,1153061708313116883),(1175,1153060609606951132),(1176,4058752127207096115207),(1179,51682885394454),(1181,6174711827),(1182,6174728277),(1183,3557179421),(1184,68725651447868),(1185,123315045791160495952724012),(1186,1148557009912430812),(1187,68725986992210),(1188,1819524072003149856),(1189,65976335400984),(1190,10268082216),(1192,4685909896117984157740),(1195,84119082680392),(1196,69826370822199),(1197,807170154911494033511581073480),(1198,1315081331319046148),(1199,130300651741276),(1200,69827176415287),(1201,1148557008301686972),(1202,8389492795),(1203,3172948079714691497988),(1204,3691421732),(1205,5132068656567198261872026636910624),(1206,62126567981073),(1207,1153060609002799292),(1208,3320765255823988736044),(1209,77078245457959033134047404),(1210,119861063303365),(1211,27203967257159742553391108),(1214,84116263829544),(1215,68725181480989),(1216,15089679859869974413318),(1219,100617327526020),(1220,140200551833772),(1221,9297843613625530097688),(1222,1153060607593250925),(1224,62126433706001),(1225,1139528367697231896),(1227,572025879736582199),(1228,139103053660317),(1229,46733808074805),(1231,9224371956933029240979),(1232,1139534415614607388),(1235,563017030140600349),(1236,62126568054816),(1238,553996086185402441),(1239,69827377725500),(1241,69822679744544),(1242,69822679760934),(1243,572025878663045173),(1247,5570527285),(1249,1148557008301703325),(1250,77077212210552893074104390),(1251,33854018585810625662386222),(1253,572010484828921881),(1254,69825297047590),(1255,3800421132487614603289),(1257,900803498021822473),(1258,30240126607365),(1260,4464472393944773500953),(1261,3320792278522472734724),(1264,1315080231606091780),(1265,32989040255012),(1266,572010484829143110),(1267,436895896790343705),(1268,139103389196489),(1270,1139534964633067667),(1272,34088551882790),(1274,13825794191),(1277,4169401049959085973511),(1278,3320765255824928448516),(1279,4169459609948582707241),(1280,69827377856604),(1281,69822679785510),(1284,6509764630),(1286,21442154643463),(1288,72845455256526777952116878),(1289,140204578291884),(1290,2515298598550982951010975776882732),(1291,508960090381426720),(1292,124259109470341),(1293,563003285104205849),(1294,1153054011731607725),(1297,16711868500),(1298,563003283896442905),(1300,9408857406568660320428),(1301,68723033899040),(1305,37480131907821365579317276),(1307,4169401049959085973529),(1310,468430990793367584),(1311,30240126844950),(1313,38387896282777701094899756),(1314,4169292949822187552793),(1315,68727664943149),(1316,508960090515644448),(1317,77380661380305078736838828),(1320,1017933926738911410),(1321,218254266122244),(1322,8389058613),(1324,68727664525357),(1325,6509764616),(1326,13221199957),(1327,2576135916889267167259876921819180),(1328,1017903684128571477),(1329,16711606324),(1331,563017030140936269),(1333,10133700633),(1334,68725651185693),(1336,4132561606655657492524),(1337,4132561614353581309996),(1339,67103315556994605969236006),(1340,68725986992196),(1341,108310284738645),(1342,1017930077441392789),(1343,217707194990636),(1344,572017632124248097),(1346,53332488560657),(1347,8389361717),(1348,68725986992181),(1349,4058752127206357917734),(1351,8523296573793340145704),(1352,4169401060405856100425),(1354,16980295892),(1355,563003285440069692),(1356,12214837301),(1358,68723033915421),(1359,626473225859204689792445423649),(1360,4686036001855420047430),(1361,436901396831920160),(1362,954875284611965093),(1363,69827377741871),(1365,29140279623709),(1370,2576175538829759720132764454305838),(1371,122610378350624),(1373,328793011515498503),(1374,1819516376025833504),(1377,1135039063399170237),(1378,3837283095438514397189),(1382,131954817900625),(1383,1842020079102066713),(1385,572010485164728352),(1392,563017031214342189),(1393,4649007398023202455628),(1394,4686036006805034360880),(1395,53330340814865),(1396,16711360566),(1397,16711360564),(1398,1080917243191697440),(1400,9372080965826292457557),(1401,40135865606151),(1402,9445746397715198877729),(1403,32988570296345),(1406,3837251556495415623705),(1408,563003284903239712),(1409,37783433377475084505653281),(1410,132506655056079),(1411,15503769766),(1413,118209782145156),(1414,1837535725022232626),(1416,38387490413869084560539692),(1419,4058752127206894788649),(1420,4685981958661636407358),(1421,69827377872990),(1423,4685796217515883806402185171337264),(1426,1035937873579024425),(1428,132506654974148),(1429,572025879736934494),(1431,88859811125186252303917062),(1432,463918595878494230),(1433,4058752127208035786790),(1434,9445818463006959935664),(1435,4686017992406793510960),(1437,1139540462862303355),(1441,132506319429833),(1443,69827377872958),(1444,1135007172124975158),(1445,9445881516150320775340),(1446,1135033560404377661),(1447,309519165997544756919897989124),(1448,1080973869852729385),(1449,138004548583588),(1450,563012079989465129),(1451,3136297815087563980804),(1452,9445872506201682968733),(1453,4462657519994195737160312458649670),(1455,508960090381426713),(1456,3136320334185749331972),(1457,4169432588350818648072),(1458,31131979875570177766735876),(1460,1787959290313760772),(1461,69825498669118),(1462,1837530776884428881),(1465,62126433837088),(1466,3173083187703512612868),(1467,4575283472122610548780),(1468,47832917008403),(1469,34088551653395),(1470,53332421550148),(1471,563003285440143392),(1472,572010485097603104),(1473,138544975421525),(1474,1148540514956067020),(1476,7315234848),(1479,69822679752751),(1481,508960090381459488),(1482,328785314934104086),(1483,77078356138419077612617814),(1484,8389361723),(1485,69827176046639),(1486,69825296998447),(1488,68723033800733),(1490,1148557009375387855),(1492,1148557009375445182),(1494,3837386676580274069545),(1496,68725651152941),(1497,468430992672219143),(1498,22542136057861),(1499,3837386691975651647561),(1500,3837386691975785865248),(1501,633902377325937933076073472041),(1502,9408924972110761820336),(1505,69825297080375),(1506,8523595835),(1507,130857387614409),(1508,1148550411634532553),(1509,12684083232),(1510,4058752127208774164559),(1511,572024229395554336),(1512,69827377455136),(1513,40134926139417),(1514,247720521641435143),(1515,631425591586668718407550746814),(1516,3557138464),(1518,4648863265240792793127),(1519,4464440855001540362265),(1520,572024229395554366),(1521,69826370846779),(1522,24741763350557),(1523,1148557009375469789),(1525,831929559901807477600748306448),(1526,1148557009375428796),(1527,855784546460942375),(1528,97926828689894800309157892),(1529,1085494518957334694),(1531,222105241526313),(1534,4648863265240792809516),(1536,999917329072046230),(1537,38386863166017186210103340),(1538,9335115471767049961629),(1540,116004651442244),(1542,1153060609002537147),(1543,222105442885678),(1544,1824027674583752780),(1545,1783495277937418316),(1546,8523287566048020906046),(1549,77078245336349749439611014),(1550,563003286044188704),(1552,117106310848599),(1556,2089231806845254059076751081005060),(1559,66498484090639526938181777),(1560,1148557009375371469),(1563,3837359659931050475552),(1564,391853301903335431),(1565,549493036985049138),(1566,3557171245),(1567,4132561604457372418052),(1569,56628540227631),(1570,2089231806845254059076751080964100),(1571,436889298781052953),(1572,5172564151737207253092909745405990),(1574,68727664902197),(1576,436900845800595473),(1577,9335174030109628235837),(1578,53332622876701),(1579,69823015346208),(1580,508963389319012425),(1581,572019281996005438),(1582,1153061707239350462),(1583,10773173287763390390276),(1586,1148557009375518903),(1587,3837386660635610390535),(1589,15839584420),(1590,15839584452),(1593,2068956826090948387987620001529860),(1594,1842020078028251140),(1595,232759931426677612220204130308),(1596,4685968444013792444464),(1597,563003285842878496),(1598,4612194978516762697760),(1599,68725651120160),(1600,6376087637),(1601,137454457340082),(1602,9445872513899806834720),(1603,53330340872217),(1604,436896996301971481),(1609,1148544913740783817),(1610,9445881521099398504670),(1613,9298194951023394496617),(1614,9335178530960543547549),(1615,2140029502325107499012),(1616,9445881515601102069975),(1618,129756667912356),(1622,53330475032593),(1623,9408924972110761762992),(1624,69827377741879),(1625,14362312789),(1626,572024230469492791),(1627,139104396001444),(1629,40133852315665),(1630,572025878663061559),(1631,3691421725),(1632,2535578531971291479010751478612009),(1633,34088887230489),(1634,572025879736934462),(1639,69823015346224),(1640,9408852908469007302810),(1641,69822679760918),(1642,69822679785494),(1644,508967238012313617),(1645,508967238012370985),(1649,1787969185918369801),(1650,53330475188253),(1651,9445881516149381390512),(1653,1067415241073754160),(1654,3763527634444456624153),(1655,9408924972110023606472),(1656,140204713058524),(1657,110621398517234025747955790),(1658,12012978229),(1659,1139548160517439581),(1660,30829748465705265861550086),(1661,307043285734533586578026397724),(1662,3691421741),(1663,8301958157414907936913),(1666,3557138473),(1667,1035932929870848134),(1669,727940178971584252433408524294),(1670,4685941425712012869679),(1671,10201341985),(1672,13429720619805472890917),(1673,1080990362527146057),(1675,807168341448901064183173947460),(1676,1153061709319749852),(1677,572010485164662857),(1678,127008023060646),(1680,131957436235919),(1682,572010483016982553),(1683,122602056712224),(1685,1148557009375518910),(1686,468412297619251205),(1687,9335178463333262827537),(1688,14646962521644095184919),(1689,4649079440771954163756),(1690,1130525566690705558),(1691,77077802650529023699435670),(1692,572025879535558743),(1693,572013781216280623),(1695,1139542655241158743),(1697,255033179546553311831286497284),(1698,38388006882170751916015677),(1702,508960089911697440),(1703,1143997876691714056),(1704,123709286195287),(1706,105181121517887267174752284),(1709,1139543211977056432),(1710,463901001746030614),(1711,68727060406304),(1712,1837521980522930254),(1713,1148557009174143198),(1714,9371959417022582866041),(1718,40134926082070),(1719,391853303446970393),(1720,123709421158521),(1721,16711852128),(1723,463918595274121235),(1724,33539064520742),(1725,468430989786751023),(1726,4058752127208774099017),(1727,8522967772538641825847),(1729,68725986992188),(1730,8301998720048258031644),(1731,6644531285),(1732,247727118711201797),(1733,8486515701484524347494),(1735,4649011904371877331020),(1736,1148538315932745878),(1738,563017029335531597),(1741,12282175528),(1742,1747425245675167748),(1743,139652338819167),(1745,1148557009912447198),(1746,309519165997522238921828179974),(1747,9408852905719624155286),(1748,77380144799411770892746909),(1749,508963937866604583),(1750,307043285955930541509908742220),(1751,68727664771117),(1752,84023517582450822507331602),(1753,59927410679853),(1755,4027015221),(1756,123709689569425),(1757,508967237542551593),(1759,53332622811168),(1762,1153060607928680605),(1763,30829305680793252013326340),(1764,110621398472192531379150926),(1765,69827377405997),(1766,7896165820435117293640),(1767,3837386691974174941191),(1769,17531416839961858464342022),(1770,1157565307067269232),(1771,4169459613798484222000),(1772,391835709717291015),(1774,140203236188335),(1775,436899197472735261),(1776,1819487238497837088),(1777,3837359664329499680836),(1778,68725987065885),(1779,1153060609002700976),(1780,29017651170518961356374044),(1781,4686022496006420889679),(1784,1040455773166289031),(1786,1783478785128718412),(1787,13503521126143398363185),(1788,68725181423645),(1789,9408965508355497320620),(1790,27203967239142594794635270),(1791,391847256133115929),(1793,963883583378350217),(1795,1139537163924217958),(1796,314474553005990655443782287404),(1797,463904850171043881),(1798,37783101318059662709833774),(1799,8322211925),(1800,3837386668332997222408),(1805,1787996129121157170),(1806,51682885427219),(1807,53331213230105),(1808,1139547608412766262),(1809,77379554490085665703985309),(1810,572008833883758630),(1811,252558206272996199300352745478),(1813,4685941425714160394281),(1814,224854221955118),(1815,53330475089945),(1816,4685941425713019543593),(1817,1946361878),(1819,161082346160172),(1820,68726725238869),(1821,463904850170945558),(1822,3837251556495415607321),(1823,1035941177416278183),(1824,34156250045217882449068076),(1825,69827377856572),(1827,572025879736934455),(1829,14160724053),(1831,124257968168997),(1832,17531453733450004876681220),(1834,30238717452307),(1835,34088820334630),(1836,572024229798355023),(1840,9408979012007419560093),(1841,2140043011473245519876),(1842,8523726907),(1843,8389091381),(1844,3837206520499544596488),(1846,62126568210473),(1847,68726725271643),(1850,83569393541149),(1853,68727060545581),(1855,508967238012370989),(1857,53330475188249),(1861,30829748429675369062522886),(1864,4612235519711716900941),(1865,887266307572621385),(1866,222109872152620),(1868,572019281995743291),(1869,15053115172981817532478),(1870,75566055071188231870718099),(1871,554003234286264358),(1872,77380661434357069687218333),(1873,31435871762645741338026025),(1876,468430992672546863),(1878,4169432579004164341805),(1879,53332018634781),(1880,47831507476487),(1881,508963938873499696),(1882,62126567923729),(1884,140203907670214),(1886,34088014839825),(1887,1783487578738401321),(1888,441403896880578610),(1889,572025877991931983),(1892,12839492374438441771036),(1894,68725584339004),(1896,123709890871453),(1899,12483657775),(1901,69827176546359),(1903,572025878663061566),(1907,2662693),(1909,1819524076835577909),(1914,53332152868889),(1916,126451958292585),(1919,1639378441399410732),(1921,4685909891720541560857),(1922,1783494178157273166),(1923,9335047906772287815708),(1925,19663732835),(1927,9445881521099398504638),(1930,572013781216305193),(1933,30240126869509),(1935,563000536124137532),(1936,68726725247027),(1937,62126098341920),(1939,9335137992517053087797),(1942,140203907670182),(1944,46734747705349),(1945,83568722632727),(1946,1319596477093814276),(1947,572024230469156911),(1948,4169459613796068098093),(1954,508966138500743209),(1955,139103322218702),(1956,69827176136751),(1959,2292169807571370176393482675994628),(1960,572019282331631663),(1962,3800421130838347161625),(1963,9445872508950931685533),(1969,139104396042404),(1972,68726724984885),(1973,8389492789),(1977,463918596079820822),(1984,623994324093756122520821670036),(1985,37782363340203724858834988),(1986,1955562059937267892228),(1988,77380661380295732351074477),(1989,12214304821),(1991,11073413173),(1993,62128917037073),(1994,572010484829167641),(1995,1153060609606656157),(1999,38085258954455229361668140),(2007,1315105520574857220),(2008,29140413915141),(2009,12214853695),(2014,15502729255),(2015,314465485176818752197870370822),(2018,1139543211977023664),(2019,4464575966839121977352),(2023,1153060608063275196),(2031,1153061709319610556),(2033,9408979020801432281245),(2037,85772108308513),(2038,69825095983126),(2045,572010483016982557),(2048,1139540462795194525),(2052,571987392802971689),(2053,9335174030109628235964),(2054,85768417288277),(2056,1080990367828746281),(2059,123151141232665),(2064,16710893640),(2065,1148557009375469774),(2067,222854899623056136559195734025),(2070,140204713058529),(2077,224857711657009),(2078,77380661434362018832048285),(2087,14295441504),(2088,69827176570927),(2089,5963285945831363350983996258435077),(2100,12819284141),(2102,1153060609002856636),(2107,1139543212782469326),(2108,77380661380312225092722871),(2110,1819484488779169821),(2112,436891499951816733),(2113,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec08c806f019d 0x21c4010887d0e6e 0x298c4418023054a 0x4d444280471102) (w 0x22dc00987ee8043 0x18e67183ce808f 0x2852034c06501c9 0xbfc759841f0496)) (q (w 0x2f642bd802b15c6 0x20c22481610b42 0x2d4c37440a98bfa 0x34e25b87ec8193) (w 0x1ca070ce070cdd 0x1f401940739c1e 0x1f601684f08067 0x292a072c5f51081))) (q (q (w 0x17d43a041058e32 0x42e0148bd6820f 0x383a096c0291105 0x17ec7514131858e) (w 0x51e110849a826b 0x67a0a4c0290cd9 0x1ab47a4414b8c6a 0x5663888208829f)) (q (w 0x21c203dc6e100f5 0x98c438419f85a6 0x6e61328870835f 0x21c20bdc17b10e1) (w 0x9a443842098592 0x88612f88708423 0x21c212ec25d10e1 0x20443841d783ae)))) (q (q (q (w 0x21604288708103 0x21c2043c08710e1 0x6a4438407780ee 0x6b60d688708353) (w 0x21c20d5c1ab10e1 0x604438417d82fa 0x97e1ea88708303 0x6da0f0c1e110e1)) (q (w 0x6f40c441b7837a 0x98e0de82da8313 0xb52132c1bd05b9 0x6f416b4267837a) (w 0x9a613a8720837b 0x6da135c2a90b8d 0x2e6c05c4289846e 0x10540e487268173))) (q (q (w 0x336c48141c98b46 0x45400a82908587 0x8440d581e0858b 0xb260be81e0858f) (w 0x2782169c181001d 0x1dac39882d584e6 0xb6e71b89e085af 0xb7618584290fd1)) (q (w 0x24ec39d42eb82a6 0x16541d789708637 0xd1e356852d0ae6 0xd260dc822103e1) (w 0x3f43b4800302ed 0xbfc184873d0e72 0x6741478291181e 0x67613782af0562))))) (q (q (q (q (w 0x3a821cdc5290fa5 0x18843d843af8e22 0x185c1bd85ca8767 0xd46317835086f7) (w 0x10e05a80430161 0x2a8420584b300d1 0x1f0477540698d5a 0x197c0ef857500d2)) (q (w 0xbdc39b8885107a 0x399c4b8406990ee 0x313205ac6ad15c2 0x1ab417b80b50c12) (w 0x6c1e840b5954e 0xc3462682930cc2 0x2b8453f8ce314a6 0x2d47f680f3178a))) (q (q (w 0x1a458d8aa7040a 0x20f444288770d5a 0x1a632f873703be 0x2d64298013108d) (w 0x12b403f801301c1 0x73c1c58cf880ff 0x95c3048a5f016e 0x31340a7847d0672)) (q (w 0x2214356830d0e06 0xa946cd85fd0e6e 0x22143788874816f 0x76c03480b70e6e) (w 0x2312034c8770cbe 0x1a6c44240b78026 0x1a603485f10e6e 0x4520edce670efd)))) (q (q (q (w 0x286201dc03b007e 0xaa2102c5bd0302 0x3a2a17bc16f12d2 0x265c44c43d5844e) (w 0x6c4b443db867a 0xfce79688ee87bf 0x395a212ca131bf5 0x10a61268bf70f46)) (q (w 0xfce0c5819507e5 0x129221ac1ab160d 0x143fa4437867e 0xcc41ff8332800b) (w 0x1ae430d8fdf0dc6 0x16242a78d188667 0x114634c8cb687ff 0x1fb222ec1a917e5))) (q (q (w 0x118668c85191262 0x408a235c1951515 0x356c552449b974a 0x1a641a485c3196e) (w 0x18544b7892f05de 0x35b43488bb285df 0x346224fc4950fda 0x3162c280c51e8e)) (q (w 0x1ec252d06d196d 0x17dc24f44b38552 0x6260188188893f 0x13ae30a87cb02fd) (w 0x185c278c2a90b95 0x2874095451192ea 0x153e3228bbd0a2b 0x18940c2837d16a5)))))) (q (q (q (q (q (w 0xdf622d8f88830b 0x18ac075892d1b4d 0x2eec23582b50706 0x31da2c0c585032a) (w 0x243434a847b1f62 0x23c0d782188b07 0x366c43a45af82fa 0x188c0be85c48b93)) (q (w 0x183639d8abc82fb 0x22045248c810151 0x34bc03a40a984f2 0xb5c3a280a9119a) (w 0x20f408c85b1006e 0x343c35c86c70e02 0x168a03ac2ab10f2 0x21dc44084491706))) (q (q (w 0x22d404188b68153 0x21e468780a885af 0x1d62e4887d00ea 0x1e3a054d03b07c5) (w 0x246a03ac87500ea 0x1274309861b85fe 0x13fc09b862f06a2 0x9e42248a490b46)) (q (w 0x220409bc26f1886 0x1886155887710fe 0x9bc62183550339 0x188443f86259236) (w 0x672310c6c7095a 0x1882327c26f1886 0x3ab2310c879021a 0x188403a465783ee)))) (q (q (q (w 0x198654488848c43 0x1886310866d90f2 0x5423b850d07a1 0xf7c4b48499092e) (w 0x1886310887c8a1b 0x239c4638625026d 0x4340418a8911ca 0x19541b141378556)) (q (w 0x9640aa844d150a 0x310c224807102c6 0x236446d88d50186 0x9bc0868137118a) (w 0x1d4310887d0556 0x1ec419b8bca80e3 0x127433486070c26 0x13fc28c8ae3083e))) (q (q (w 0x9e45248f230b46 0x1d622480830d4e 0x14643d8832510ad 0xd5c33984210c0e) (w 0x112435c86a7066a 0x1c44a640c382b6 0x4de5bd860c80e3 0xd5438486ab0385)) (q (w 0xfe43094259866a 0x1c3431586691cfe 0x15a419a83370676 0x1a9c03884fa8843) (w 0x14a40e4859e80e3 0x2534442844d861a 0x20e2255c0710956 0x24940ac864d0646))))) (q (q (q (q (w 0x198425580710c2a 0x2f646144071929a 0x584011884282b3 0xd942dc826a8957) (w 0x114a306cc371772 0xabc7908a790786 0xcec1b08249043a 0x168c20a89430f12)) (q (w 0x2e642cf8b7f18fe 0x1c427d421d8a52 0x140476040718d4e 0x21f403888788787) (w 0x1c4c81e89c280e3 0x135443d44538d72 0x21ea280c071003a 0x114c42e4621803a))) (q (q (w 0x210c3d3833502ca 0x114c44246259182 0x156421585b68cab 0x16143898393123e) (w 0x195632a80708cdf 0xcd401386231909 0x1ae41c987a70cca 0xbac43646658e26)) (q (w 0x189432a866510a6 0x257232ac0710a02 0x143429d891b0f0a 0x32fc22989030ccb) (w 0x19f6155826f1886 0x310c33e866510d1 0x21fc1558cbf04de 0x1a9c27b80710caa)))) (q (q (q (w 0x316436b45018a02 0x1da43b88797100e 0x14cc0ff869302ee 0x3dac364828f0526) (w 0xc347668601150e 0x92c31b86708cab 0x1da43cb8739087a 0x3dac14981ff02ee)) (q (w 0x3b3447c89170a76 0xc343008655061a 0x361a280c2ab0a02 0x18de62c83510d96) (w 0x195600e84d5118d 0x217c415816b0cdd 0x195442281651d6a 0x23443d38335119a))) (q (q (w 0x176a0b2c01d118e 0x1a4c18a8e410722 0xa4c29981ff169e 0x2a1c4cd8f6b051e) (w 0x3b3446686010a76 0x59446582ab061a 0x210a0b2c0710a02 0x1e3c208862b08c2)) (q (w 0x214c3898393123e 0x7c10b43158b0a 0x6cc12186e50162 0xd7c1ae833102a2) (w 0xcd4690823d0856 0xe4c3d3891f091a 0xc5444287130d72 0x1424334401f8556))))))) (q (q (q (q (q (q (w 0x14641ad860702a6 0x1e3c208862b0dca 0x1ae41c9891f12c6 0x2302058c5930e26) (w 0x151a058c0b10f1e 0x247c4b1862b1262 0xc5405888850367 0xaac26a801f05fa)) (q (w 0x1e3c0d988bc8163 0x7c17e80b11206 0x21ec43f82ab09aa 0x7e0b28071003a) (w 0x2aa058c1651299 0x129c0a0809b00ee 0x2741f540ab8652 0x36e402180b30122))) (q (q (w 0x23c04d81f0813b 0x32842d980430166 0x422021c077013a 0x1afc24383b11d3a) (w 0x16da047c3e907ce 0x3c06380cd0b52 0xec40498cff08ce 0x1e3c43a409387d6)) (q (w 0x1b0409782fa8137 0x5ac0558043013a 0x2b2055c4a700ee 0x4f469086590856) (w 0x7c450982fb0e1a 0x2ac0d7825d0652 0x129c2c2816b00ee 0x121c66840ab9046)))) (q (q (q (w 0x1dc021809d05e6 0xf441b58006813b 0xac4093810f0eba 0x259413a82e90cce) (w 0x1e5bd8ecd0d62 0x35ec53f838700c5 0x2a421e883300c7 0x544121809d000e)) (q (w 0x39ec1af835d16f6 0x2bcc28c80ab066a 0x3b344bf84a71282 0xaac4c889170136) (w 0x2ae12e81f0813b 0xaa43428043035e 0x5ac41140439046 0x7e421e8670815b))) (q (q (w 0x31e48b8ecd1c82 0x271433585d90565 0x31c523860b0d1e 0x33619d8337066a) (w 0x208a031c43d00c5 0xd442eb41099322 0x182c07880ed0d1a 0x3b3406380cd148e)) (q (w 0x24a063c33b066e 0x2a42088ed1011e 0x3b342c2887f018e 0x42419b8917054a) (w 0x10c1558991015a 0x26c4c880ad013a 0x198c4984043907a 0x7e2003c965000e))))) (q (q (q (q (w 0x245c4bf800700c6 0x92c5bd835f1cf6 0x26c021887f06ba 0x215c44082ab107a) (w 0x1b2c249400792fe 0x19c433586910772 0x2ff43188ea9147a 0xc0c188835506a6)) (q (w 0xd541438a7e8087 0x74c53f40638676 0x15204ecf230127 0x18dc6d287ed1c72) (w 0x2dec04e835915e6 0x21fc188830300c6 0x24a04ec2ab0136 0x31e5bd83611af6))) (q (q (w 0x20f4003809d1101 0x7c0b280710162 0x21e443b80710c42 0x22145f38d18800f) (w 0x41da00fc5850e32 0x7c003409d87fe 0x7443d801f80e2 0x2302058c24100e2)) (q (w 0x3d1c17740cda05a 0x21745a4897e8213 0x49e26a8070821f 0xfac30f80950431) (w 0x2d2c384817b0d7e 0x2562c287190286 0x334432682f90695 0x1c6424385490d7a)))) (q (q (q (w 0x116c673413d8b0a 0x1c6415483fd07d6 0x5960b480948283 0x20f20b4c0b10135) (w 0x90c0a04127824e 0x2d2c19a813d06ba 0x5920b5c5850e32 0x215c0b581b920d2)) (q (w 0x1c4058800712fe 0x59600f8169054a 0xfac28c864b0505 0x11bc10888a302d7) (w 0x1c640a886db1b52 0x5ec063887e82f7 0xa942c28335027a 0x2d2c0dc8094818f))) (q (q (w 0x215c2c28719018e 0xbf418883130606 0x1c4003812702ca 0x21dc00f81690162) (w 0x1c400e887b040e 0x89c6e9400790f2 0xf7c4ea8b62803f 0x2664757885c80e3)) (q (w 0x2a244608ba519e2 0x1a04ac8b91222 0x104c4fe40b189b2 0x2ff41a98a3d0ce2) (w 0x3e4c1678abc818f 0x125c28d8e41018e 0x9cc23c893b051e 0x35342d8803716ea)))))) (q (q (q (q (q (w 0x14ec089811917b2 0x12443f883d1102 0x1c25683b70dda 0x1d92063c87d0162) (w 0xfac37585890c3a 0x3f8c3888ba51332 0x210c4298127875e 0x145c0978972827b)) (q (w 0xfac0fe8589090e 0xebc35c8ba50a32 0x2dd443a88851276 0x44c08c85b1006e) (w 0x215c22684ad027a 0x2782097ceaf0092 0x125c29381659e6a 0x2dd413984791276))) (q (q (w 0x21f20b4c5b1006e 0x31e05880c7025e 0x125c293801b02c9 0x1c4422c412f892a) (w 0x2a2409e88531076 0x49c16e8856827b 0x4f40b08a89110a 0x31c43e80950e5a)) (q (w 0x1da44ae40958162 0x5846c481130e0a 0x44a09ec83d018f 0x4f443e41659a62) (w 0x1c26880b1012a 0xdc47738176812b 0xa4c4cd853303fe 0xc345438f6b0c02)))) (q (q (q (w 0x25604a88788163 0x4f67338a711ed5 0x76c3c6825b088e 0x321c0bdc35f043e) (w 0x6ce1868161080e 0x23c44738a891c1d 0x38454488fc8373 0x6e42f888ef01c3)) (q (w 0x249444241b985ea 0x27f20e9c2fd061a 0x1e0c1cd890f07ee 0x21ec70784750262) (w 0x3840e983b70c02 0x25400381b910fa 0x16ba04ac0950c42 0x25443c40e18c46))) (q (q (w 0xa3c0518bfc812b 0x228438640a39cce 0x3840f882370476 0x1ae415481e108c6) (w 0x25404d4085810a 0x307420a85088137 0x6e604a894c8263 0xc9407080ab0109)) (q (w 0xfac2c58078810b 0x3ac00b8d91092e 0x46408987a90746 0x118c0428685094e) (w 0x208c024883d0552 0x5e35c8d2f076e 0x5c41e89e710ad 0x26c04a81b9000e))))) (q (q (q (q (w 0x25c200bc87d110a 0x357c2d184151902 0x2e647918d4d0b3e 0x21f44a680490a52) (w 0x5e04d8095002e 0x1e6442807d1101 0x204a042c94d1079 0x2140b0809b8262)) (q (w 0x5c43e80790a52 0x5e17a8095000e 0x172a03cc4d1000d 0x38630380ab94ba) (w 0x5a066c10f0199 0x3be400bc2f500f2 0x5c0dc81e4821f 0x210c024821c8263))) (q (q (w 0x5c4a6884b0f1e 0x4c403e8885021e 0x21f2098c095000e 0x21d40868049043a) (w 0x1cb403e878f110a 0x1c04a8017021e 0x5e03c80078262 0x21e400b8621000d)) (q (w 0x5e0ad8dde800f 0x1b540b789f503c1 0x2a7c19789e30102 0x1ae4224899900ea) (w 0x2a24442887710ae 0x301203cc6ed197e 0x19cc197860704ba 0x5f4224899900ea)))) (q (q (q (w 0x2a24442887710ae 0x1bb403c8243197e 0x1c43a85bd0986 0x21f40ef8881107a) (w 0x4340248d8880f3 0x173403c88750ec6 0x107416b4079800e 0x2065448cb280fb)) (q (w 0x20f203cc87d00f2 0x1e603c80959b36 0x262451486a30989 0x2c1c6ee85bd02fa) (w 0x43427d410f8356 0x31203cc0790d4e 0x295442940c58e26 0x32fc41d84530263))) (q (q (w 0x1e426a80791086 0x43412086248373 0x2344730885e83b7 0x27c4362850d0436) (w 0x362424c83550a32 0x25a465f80010036 0x9bc3b18a551236 0x22042e6850303b6)) (q (w 0x6e603c80070372 0x32fc6c284530579 0x1e60dc807900fa 0x1c08782411109) (w 0x366c27b407d80f2 0x1e603c807d0d4e 0x9b407582b31085 0xfac14f8d9109b2)))))))) (q (q (q (q (q (q (q (w 0x212c544885313d2 0x3c0c0839c80fb 0xfac0f8848713da 0x6b42de89e902fa) (w 0x4620c0cd1d0352 0x1d243b18161002a 0x60405888c111ea 0x324c0c584d900fa)) (q (w 0xedc2e685bd1a3a 0x6ac68e407d8742 0x1f6003807900fa 0x1f4040c08110f9) (w 0x2c60b28a7e80fb 0x1e403e84d10c41 0x1f63f98cf080f3 0x22140dcca8910f9))) (q (q (w 0x2f24003807900fa 0x206040800700f2 0x1e404082990c41 0x11247a74079800e) (w 0x324c0c0408180e2 0x1f2c43a41818b7a 0x79603c800703b7 0x7e62de82a914c1)) (q (w 0x1c4419986bd07d5 0x1e44a641fd974a 0x81c35384fa840f 0x31545518250840f) (w 0x81a108cd4d0a56 0x60644280070302 0x31720fcc52903f1 0x7ac0f685890696)))) (q (q (q (w 0x130c202862907d6 0x16f415485c504d6 0x1cac1528079000e 0x79435381810d8e) (w 0x19140fe88848303 0x1c0c0807903f2 0x1c0fc8cb310fa 0x22120c0c87d00f2)) (q (w 0x2c2f241e5952a 0x121c0f0897d0696 0x7ac0f6820d0d7e 0x18a41c08025047e) (w 0x17142e384c3080a 0x16142de87cb0552 0x1e40c080c509a2 0x3ac2f2400b800e))) (q (q (w 0x62c15782b3066a 0x784136869d0d46 0x8541c080250462 0x29f42028629041a) (w 0x16f415485c50b8e 0x1344062800b000e 0x60403c80070b0a 0x2c31081808017)) (q (w 0x3cb40eb81408017 0x1e4003800b05ca 0x1e22005c8790302 0x1fdc203824b1cce) (w 0x1e61868161190e 0x15520a0c4051585 0x35843f64181832e 0x604083862f1c5a))))) (q (q (q (q (w 0x21fc12b89ff0892 0x1ae438683351cda 0x75e12b89ff0c56 0x146c293862f0f91) (w 0x75c2b4859d10fe 0x95c22489ff0ce6 0x220443b8b250d8e 0x1520ebc00b10fa)) (q (w 0xbfc28d843f16ee 0x2dcc2cf85a10612 0x1562ff82570d8e 0x25da0f6c4d903ad) (w 0x15423c8eb31902 0x44c6a6805b16ea 0x20f40248bb50232 0x17fc12b816d10fe))) (q (q (w 0x75c1db800b03da 0x5b443d887d1102 0x3e7a02ac87d0cc2 0x1c220ebc61307ba) (w 0xcd407583831a6a 0x7b67058d5d1776 0x1a9c02a82a50379 0xe344fd40558016)) (q (w 0x81e26a805483f3 0xd84303854b004d 0x1e9c31583350cd6 0x95c44285851ac6) (w 0x81c02a800b0bf2 0x11f40518b54804f 0x17e401386ed061a 0x1c4c15e40278016)))) (q (q (q (w 0x1542c2802703da 0x21fc440800b0bf2 0x9c3108054804f 0x15630387b0804f) (w 0x1a9c0a4862b0cd6 0x18ac4ff887c83db 0x95c73683350292 0xe9c72584c6840f)) (q (w 0x215c3d885191332 0x1a9c2248f450c0e 0x2c08185ff004e 0x81c43e830b05fa) (w 0x21dc0058875004e 0x7b43288998841b 0x136410641ed8292 0x19ac191898c841b))) (q (q (w 0x85631586530df6 0xc8c0688167185d 0x33d415f81b1036a 0x2dcc736832f066a) (w 0x112402a8f4481a3 0x1562ff887d0d4e 0x1540dac4d910ed 0x215c4cc80d105fa)) (q (w 0x2c013887d1d5e 0x16241f588750206 0x6e4442820d0b16 0x1a040eb8f4481a3) (w 0x11244ff830905fe 0x9c2e686ed040e 0x2c2ff825701a2 0x75e43e84d910ee)))))) (q (q (q (q (q (w 0x28ac395825910f9 0x1a9c0eb86c716aa 0x184a0ebc00b04ae 0x39b4146833702e2) (w 0x1543408f4505fa 0x17fc1f6826f0892 0x1545e3887680ab 0x221442b8999042a)) (q (w 0xfac65f8257004e 0x2c2ff85890b16 0x3440eb8a5510fa 0xc1c35881c280ab) (w 0x70e245814881a3 0x70c2b480491491 0x2c12b89ff0c56 0xbf419a81ec8387))) (q (q (w 0x20f442b8c871c5e 0x8545e341d79d5e 0x21dc1f588570ac2 0x70c0eb858b0b12) (w 0x17fc7578257004e 0x2a24442800b00aa 0x3b4145405590fa 0xf2a0e1cafd1ada)) (q (w 0x75e6b68a4501da 0x135402ac0551101 0x154062802683db 0x291443b4027910a) (w 0x36dc5fe84d10446 0xc3423e8b55107a 0x9c00586ed04ae 0x9a02ac1ed00aa)))) (q (q (q (w 0x3afa013c05514aa 0x1566b681d716d2 0x1e2c43d80271101 0x1e2c43d40278016) (w 0x9e0138880818b 0x56c0ff820f1cd9 0x1d40838f450186 0x21dc0f781950892)) (q (w 0x21d42ff86ed10fe 0x9c442800b0546 0x21d2061c87d09b2 0x1fb20ebc0270546) (w 0x46a0f6c64700be 0x162c1d381ed0d3e 0x1ba41f585190822 0x181c192892b2002))) (q (q (w 0x1d47a2862b1072 0x1ae437684491bae 0x6d444285ff04ae 0x9c06181d70016) (w 0x19e40f8407590fa 0x20f401088748187 0x19ac101831d1e46 0xcd416f870d0c56)) (q (w 0x95c0248b7306c2 0x9c00580750bfe 0x86c30941d78d72 0x181c37483e50cb2) (w 0xcd4386862b0cd6 0x2f941b082fd0602 0x4cc0ad813916e6 0x2c2ff825703ae))))) (q (q (q (q (w 0x29dc5ba41398d72 0x146449d849516ca 0x18ac33586070dd2 0xc0419a805b0e1a) (w 0x2f941b0811905fa 0x54c7198bb516e6 0x4e4477884b03ae 0x17fc12b8075095a)) (q (w 0xeca02dc6b90016 0x1a9c09cc59f0a32 0x12443e8b7305fa 0x1d402d85691142) (w 0x2b8a02dc8850016 0x14642cf81d79902 0x18ac33586070dd2 0xcd44b58149087e))) (q (q (w 0x2dcc6a6836105fa 0x95c02d84ad0dda 0x12435c800b0bfe 0xbf409c405b80ea) (w 0x2284353804916e6 0x1d4005805b0ad2 0x251a02dc88510fa 0x17b203ac19514ee)) (q (w 0x14a437384990cce 0x21d209cc5ff0892 0x18240eb41498046 0x336c7a2859d083e) (w 0x11dc09c41ed8a52 0x1bb40f6843f128e 0x16c00585ff095a 0x4e626a805b90fa)))) (q (q (q (w 0x21dc1b0804316e5 0x95c43a802310fe 0x19bc44280270dda 0x1344005805b0bfe) (w 0x14dc010404380b6 0x4e4013883d10ae 0x9c0ed804310ea 0xa9409c8262804f)) (q (w 0x9e353800b004e 0x21da021c27d14a1 0x9c41e815117a6 0x16c268800b0272) (w 0x3e0c24f40279102 0x2eb4157841b04ea 0x9345e9835708d6 0x17e40ca8afd048a))) (q (q (w 0x2c01380c480b7 0xf3c20d8cda818b 0x23c209cc06f087a 0x314473801d0576) (w 0x2e4a013c879004e 0xbfc69940c58a5a 0x2860b080a083db 0x2dca0ffc201039d)) (q (w 0x80623e83110046 0x80e5aa802306c1 0xdc2103c371092d 0x11e449d84970a4e) (w 0x2e5c442420d8006 0x2c9469588d0841f 0x8560058603004e 0x215a10bcba9004d))))))) (q (q (q (q (q (q (w 0x21ec4428875024e 0x8665e4887e824f 0xd8c17e840917d9 0x56c0998711042e) (w 0x9c43e8127110a 0x232210bc3351c1e 0x2a2410b421d9792 0x2f2445d423790fa)) (q (w 0x181c0bf423b9166 0x191408586ab0d9a 0x541e28c3e847b 0x72c0e78b7d1c72) (w 0x2ff420a822315c6 0x168c63f8b7f0b3e 0x1bb45cc88750046 0x14a400580270cbe))) (q (q (w 0x85e10b8237095a 0x17e4301809f0475 0x8dc0058027042e 0x85e33a800a813f) (w 0x27c43a82f50f96 0x2c5a04fc87d046e 0xf141de85a1083e 0xd5410684971ac2)) (q (w 0x1fd43d584791276 0x5c4105878912ce 0x35740ca80370396 0x3c6c19d83371f8e) (w 0x8de6958884841b 0x9c005820d10fe 0x8fe256809f066a 0x8fc0b08d050161)))) (q (q (q (w 0x27c19d83370016 0x17e410c82148163 0x2e1210ac0270016 0x1c445d48ba50666) (w 0x2c411fc8850433 0x2c619a8027042a 0x1b4a10ac20b1b39 0x9662948a97065a)) (q (w 0x2dfc2cf82c10b45 0x1e243fe825906aa 0x14a419d83370416 0x82c1888d828417) (w 0x9c32f80b10417 0x5c461440b1813e 0xcdc1378d5d041a 0x6540e580150676))) (q (q (w 0x218a106cfc70bf2 0x7ec1b1815b095e 0x72c00a820d042a 0x22142fc8fc7032a) (w 0xcd40138e0f041e 0x82c058809f0016 0x27e04f80270cbe 0x1b44367853314e1)) (q (w 0x27e04f887c8163 0x2bf2105c3f30395 0x6144688b0b17de 0x214c34e86991686) (w 0x1d9435f84d507d6 0x1e9c2c287091182 0x9c0a1800b0e32 0x7443d809f066a))))) (q (q (q (q (w 0x2bd43684185813e 0x228c42b420d86c6 0x1464268811f13a6 0x1dc440386110d9a) (w 0x72c0e7801502f2 0xc4c1818bfd0446 0x197c376820d061a 0xfb435581850016)) (q (w 0x1c2435f83eb08ca 0xcd40a187190b0a 0x27a00ac027013e 0x1454657411f8c42) (w 0x11a438c86451e1e 0x5600a811e830b 0x1a9c08fc4d504c5 0x5443d800b054a))) (q (q (w 0x2c9200ac09f003a 0x161414c87090cee 0x9c0a187190016 0x362c0c288c6841b) (w 0x2c2fc8603041a 0x16145a54185804e 0x540f9887b0e32 0xcd404f801d030a)) (q (w 0x56c0934015804e 0x27e013887d06c2 0x27c0a4c30d0291 0x20c00a836106ba) (w 0x864705887e813f 0x5401388851a56 0x8f443f420d8016 0xa94013852900ea)))) (q (q (q (w 0xd74106830d0d8e 0x85604f80150016 0x18ac1c180eb1a6d 0x6542358bad056a) (w 0x8c406d826281d7 0x42c34e820b02de 0x85443280eb11de 0xbf415280270d4e)) (q (w 0x834189830d0d8e 0x27c00a800b06ba 0x10ec53986e681d7 0x51409181b50ab6) (w 0x20e42ce80db0122 0xc3417e81510a52 0xd84024804f06ba 0xfac43e804f87da))) (q (q (w 0x3ac2b4858b0b12 0x54013865f041a 0x262443a4091813e 0x36e4928026813f) (w 0x221400a835d05fa 0xd840a4835c81d7 0xa22085c01501d6 0x21fc091cf2d0f6a)) (q (w 0x2214152802700ea 0x2c1ae82fd01b6 0x13c1f54075802a 0x1d42b4858b0b12) (w 0x9c32f80db110a 0x541ae82fd0122 0x20c43d887d0216 0xc4406d8884809f)))))) (q (q (q (q (q (w 0x13c00a835d05fa 0x1d613787ce809f 0x1a9c1b08023023d 0x13c07588170016) (w 0x1f2a027c2f5002a 0x19d402740919512 0x1f446840db8016 0x180c01380eb9792)) (q (w 0x874048811f8016 0x17e4013823b01b6 0x246005804f0c06 0x383c544800906c1) (w 0x17e447288ef1176 0x9c0e9835c828b 0x2440a281db002a 0x246005804f002a))) (q (q (w 0x1a547908d9514e1 0x6dc157821b0d1e 0x197c79687b50316 0x35e42948311054a) (w 0x3cb4492818b110a 0x9c1ae82fd042e 0x2c027887d002a 0x48c06d40158122)) (q (w 0x740c2810b054a 0x9c005804f002a 0x2ea455b8cf0802b 0x20c0938026809f) (w 0x36e43e80919d5e 0x2c43fa868b1b9d 0x180412682451cce 0x14cc09e410b861a)))) (q (q (q (w 0x934122865f150e 0x2c00a802701b6 0x49e013823f01b7 0x249426082fd19c9) (w 0x51632f86ed1182 0x5144c483c11109 0x9c43e8127066a 0x10ec4a140db81b6)) (q (w 0xd645bf85a317d6 0x1e243e887fd04b2 0x14a45cc87870e72 0x914126887d024f) (w 0x2c12a80270cbe 0x21ec06d8145802a 0x1c446f340db8106 0x52409388fc8293))) (q (q (w 0x914126883308da 0x17e459288ef04aa 0x9c32f800b01b6 0x221206dc0150486) (w 0x382c19a8357009e 0x21fc0058015004e 0x7f43268330809f 0x3b45044149924a)) (q (w 0x52444241858e76 0x21f417a8027009e 0x914093404f81b6 0x36e2948bb104aa) (w 0x13e10b8145009d 0x1f446080910f95 0x1f602780271792 0xb5c048cc651109))))) (q (q (q (q (w 0x21f4027802700fa 0x2c091823680fb 0x1f41528027009e 0x49e091820e80fb) (w 0x2c00a80db00f9 0x1f643e80270cbe 0x9c08f8091116d 0x3ac2e681268123)) (q (w 0x9c7078091054a 0x2c03e8603009e 0x54013865f01b6 0x9a027c87d0016) (w 0x21ec442804f0936 0x22ca03ec04f003a 0x197c45d810b09a2 0x13c03e8015004e))) (q (q (w 0x3b4407d40918016 0x20ac1be885f01b7 0x9c38c80150486 0x219a075c04f0b0a) (w 0x3ac085883301b6 0x1c64121865f06fa 0x161400a8255004e 0x1f46fc800b009e)) (q (w 0x90c0488105054e 0x13c0138719002a 0x1aa42ab816a8123 0x20a423780cd01f6) (w 0x3362c286c70e32 0x241518bd31079 0x1f412a8091019a 0x13c01380150486)))) (q (q (q (w 0x14dc07540098016 0x54005825500fa 0x1c6430c8b350012 0x2c12a80cd020a) (w 0x54121804f00fa 0xa640274009804e 0x412004c009004e 0xa6445d88cb054e)) (q (w 0x2c00485f90c06 0x13c38c80150486 0x3e0c6244009804e 0xcd419b8353070e) (w 0x21340ca85811776 0x2462c2824d048a 0x1c64048805b10fd 0x2426a807d004e))) (q (q (w 0x21dc02780150016 0x9c14c804f09a2 0x13444654009809e 0x242fc86030532) (w 0x1884005804f004e 0x133c004c879009e 0xe0c5358c008017 0x3bfa00ac0090a46)) (q (w 0x1f6c5c4804f9006 0x54519854306a2 0xb74524856909fe 0x22cc4218b5f02c2) (w 0x123c45e88b91176 0x16e36382ab0012 0x2d7c55d8421026d 0x20f403884491492))))))))) (q (q (q (q (q (q (q (q (w 0x1ae43638d0f1102 0x310c0ac8a0880fb 0x1f2048c16104de 0x24203ec87d0556) (w 0x246c0b082ff1b12 0x232446588450123 0x16e005805b00fa 0x31642dc82950d49)) (q (w 0x181c1fc87b115c6 0xaac353862b0cd2 0x1f627f85190892 0x1c3404f83270db9) (w 0x292428c856900fa 0x22cc42184ab16be 0x1bb445e88b91176 0x1ae40058481095a))) (q (q (w 0x35e203ec05b0012 0x28cc18e85230bb2 0x181c1a886690962 0xd8417e824b0f62) (w 0x13fc210835f0866 0x1a9c52485a30a32 0x2435c86c7091e 0x2134024809f8892)) (q (w 0x2da459740cd909e 0x1e8c53f873b0eee 0xcec386862b1cfe 0x1e1a06dc335066e) (w 0x10cc39d824b18e6 0x36c5bd8e831c5e 0x27c2a8805d00ca 0x1ae400484810892)))) (q (q (q (w 0x334440809f82c2 0x1a9c395807d00b6 0x16e43b82ab0016 0x15a40248acd0b41) (w 0x16e43e800b00b6 0x1f661b83650819 0x1cea066c00b1079 0x7541a987a3000a)) (q (w 0xcd4385862b1bae 0x15a413781371e46 0x215a002c1611492 0x2c042988ae300fa) (w 0x13fc28c84ad110a 0x1ecc1c3851e80fb 0x39fc1fc87a315c6 0xcd4385862b0cd2))) (q (q (w 0x36e2b484ff0dda 0x15f418183dd0a85 0x1f643f18a7f089e 0x10cc671873b0496) (w 0x1bb45bd8e831c5e 0x292427f8009091e 0x3ae032805d02c2 0x1e8c20c87b30a3d)) (q (w 0x1aac5808a4715c6 0xcd406d870911fa 0x21d4002809f01d6 0x15a42a8805d00ca) (w 0x2d7c2248a4909fe 0x1204256848f0dda 0x584155805b0012 0x35ec1b64005819a))))) (q (q (q (q (w 0x21dc002888080b7 0x1600484cb10fa 0x18bc24e804f0fb5 0xb74519854306a2) (w 0x292450b84ff002a 0x24247887710fe 0x1e3c36382ab02c2 0x5606680051102)) (q (w 0x12b4442830d0af5 0x543c7887702c2 0x2252002c0cd000a 0x5644081610ad2) (w 0x132c43e80cd000a 0x4c442140058012 0x2400289210016 0x379429881c8809f))) (q (q (w 0x13c042409f8626 0x23f404888c0809f 0x248443e865f0366 0x36e02780050012) (w 0x1444289210011 0x38fc02884c681d7 0x41615481e081f7 0x13f403b8ae30f3d)) (q (w 0xdec1a483eb020a 0x1bb4154860d0d0a 0x2417888770bee 0xfac2a6808f01f6) (w 0x241bd8481095a 0x11408240778552 0x1161d484c700a2 0x2bc059813f01cd)))) (q (q (q (w 0x8e422f81eb09da 0x41441181bb1a0e 0x11408c805700d6 0xaa4342834900ee) (w 0x21dc42b8b0105e2 0x27c004810d0902 0x14075887f02c2 0x11643e80db009e)) (q (w 0x1600484c90009 0xb62027c15b013d 0x14600486a7099e 0x131c15f83ad130d) (w 0x14203bc1ab1616 0xf32047c005021e 0x23c442409f99c6 0xcd41028076811f))) (q (q (w 0x3340028481144a 0x23c43e80510012 0x2922028c0090992 0x243768b5f00fa) (w 0x12443e88771102 0x3a4c5714077821a 0x23e0d68df080fb 0x1afc641827f001e)) (q (w 0x16f426185c712ea 0x1402882050552 0x112002c0090902 0x1160048005005a) (w 0xda2028cb69147d 0xb400440af9caa 0x1449088848167 0x295442140db8012)))))) (q (q (q (q (q (w 0x1432f81b281cf 0x21f406d800b01ce 0x16b40d480c28017 0x1140058f2d0b7a) (w 0x2e00480050902 0x101c186817b06c5 0x133c002865f0092 0x1e3c43e80db0012)) (q (w 0x1600484c90016 0x12005c02317a5 0x21dc066816117a6 0x1643e80090996) (w 0x12022cabb015d 0x2bb2002c0090992 0x15a4086887d0092 0x2212057c0050b0a))) (q (q (w 0x16241f580af1862 0x2400280cd0b16 0x25604a8a99015f 0x1404a83b70029) (w 0x56002858510fa 0xdd410f843b0f25 0x3a0c1b184070b42 0xfb42c2830d0092)) (q (w 0x2bc2c5858907d6 0x314408680150cbe 0x21f404a80050ad2 0x1da00ac0050b0a) (w 0x161441e88810bfa 0x133c05786c7076e 0x14440048005002a 0x142c5858907d6)))) (q (q (q (w 0x33200ac009002a 0x161443e80151c3e 0x242658877000a 0x562658876800b) (w 0x221c43c8d4d0055 0x1de44080051492 0x238204ac005110d 0x51c71640af89ea)) (q (w 0x2f6474a835f06c2 0x1de03b88768187 0x304c3b68c5f19c5 0xf145ab40cd8b62) (w 0x39e2d0843b01b7 0x2e2066c0cd0af5 0xd8412489e10d1e 0x3a5417f8c0f06d6))) (q (q (w 0x30c5ec836f1a2e 0x1eec13c8b8107c6 0x12b46098c110eda 0x30e2b982790cbe) (w 0x1724069c33d01a5 0x30c2ca857301d7 0x1de04a8077107a 0x300c74a8b9d06c1)) (q (w 0x168421d8bd90f82 0x1dc061c2791702 0x35405c4077812a 0x1dc43c40fb97a2) (w 0x9e425680cc80ef 0x17404a80e70232 0x21e413c811900ca 0x1baa03bc87700ee))))) (q (q (q (q (w 0x33617e835919d6 0x193c1158e271235 0x280c19e803d0df2 0x2f141378cd312d2) (w 0x39e25685970b92 0x1240738d1b01d5 0x21dc03b80950b26 0x12641ef873081cf)) (q (w 0x9bc25b8db10e9e 0x58403b40eb9276 0x1df4586407781ce 0x18b404081a1017a) (w 0x36ac13786b512b2 0x1de03b88788103 0x3012073c5c91079 0x1fcc30a817d08ba))) (q (q (w 0x125c1e3812e8217 0x2dd423c80bb0eb2 0x44c08c80370b62 0x39c256807702c2) (w 0x16f4085890a81cf 0x1429781a31512 0x3f3c08b410b80ee 0x1a9c39482ab01c6)) (q (w 0x216c65b40e3800a 0x2a02087cc9b0c2a 0x2e3c11383610b2e 0x38c08785cd1d16) (w 0x5bc0fd82fd05fe 0x3ac4b485191236 0xcf44db8a03096e 0x1dc2c984ad0216)))) (q (q (q (w 0x31e07380c701ce 0x174443682f71ec5 0x38e65f89b7055a 0x42e4428f8f1ec5) (w 0x39c06380e30129 0x2d5a03bc87900ee 0xf441f6838700ce 0xc41b283810792)) (q (w 0x141a018c5c50b86 0x2f8c173856d0a36 0x184c5bb8b610d6a 0x7141e8836706d6) (w 0xc42dc8c590bba 0x27fc1688e7f0c0e 0x11240fc862d020e 0x254440807710fe))) (q (q (w 0x1c74150403190ee 0x346c44086ad0892 0x31e29480d11402 0xc604a803110ee) (w 0x34666d8d3316a9 0x3d1466d86330f91 0x1b1c224851b0a4e 0x17c12b864681c7)) (q (w 0x15b46d687ed0c56 0x16f468d859d09de 0x1b1c07180e78892 0x38e0188077012a) (w 0x39c28d85270f91 0x11241618f450c66 0xc403b80e3018e 0xc643b8881012a))))))) (q (q (q (q (q (q (w 0x320420c822912e1 0x29c17f8309079e 0x1b4225815504f2 0x58c12a8ae7195a) (w 0x165c3d68d6080db 0x341458840a78ae6 0x2f1454085270a36 0xf8a063c0a70186)) (q (w 0x15b422085990f5a 0xf2481383ce81c7 0x46c6fe8c0881cf 0x38c0738383071a) (w 0x346c49d85690ada 0x43e0c087ec820f 0x43a08dc7c117ee 0x110408d8b6b06ae))) (q (q (w 0x41c0618bc50b3a 0x208a083c0c71a36 0x2fa036c07700da 0x1a3c2aa8dfd01fe) (w 0x372468b8971044e 0x4a46828a8119e6 0x1d5c4078bf70f72 0x35843e087990ec2)) (q (w 0x166c5e285270a36 0x163205fc0a70186 0x1d7c52980ff0252 0xdac248805f0e7a) (w 0xf241e7878714fe 0x3414540841b0c7a 0x30c5e2859b017e 0xca05fc51b014e)))) (q (q (q (w 0x10400781cd02de 0xd946fe83bd006a 0x131c24484730926 0x15b407180e70706) (w 0x300a019c1030ad2 0x17c0c781d102e2 0x1f045fb87ed0aaa 0x5c40e84035978a)) (q (w 0x2df45218357078a 0x110401a86b316d6 0x346c01980c30b3a 0x41c03680bf1276) (w 0xc432f84ad00ee 0x21d408680950266 0xc470f883c8063 0x215a018c87700ee))) (q (q (w 0x16fa018c0311d5e 0x112412b86730c0e 0x14a428c89051216 0xce2c986a70e52) (w 0xd8474d859b079d 0x159c0e081bf1c5a 0xcf450180a712d2 0x149c00280332012)) (q (w 0x271c2cd87f08067 0x31c37c81c10186 0xcf450180a712d2 0xcc32f80952012) (w 0x149c28d803100ee 0x25468d80d28067 0xc643b80310066 0xce31a824713fd))))) (q (q (q (q (w 0x228201ac2091105 0x8cc38786b91f2e 0xd445f88c30083 0x17e29488850a32) (w 0x146c3ad87c10cf5 0x18d4716406d8a4e 0x358405486f906ba 0x165c293851b0eb6)) (q (w 0xd7c25e86f8814f 0x3b404940a98a76 0x39046eb81130496 0xbf4184873311fe) (w 0x584137828f0a76 0x149c02f88830052 0x20f202fc5190a36 0x17c049c883033e))) (q (q (w 0x165c5e180a680bf 0x17c7d9887500da 0x2af201ac881006a 0x584293851b0f82) (w 0xd404c888280bf 0x17c2b980a8806b 0xcf40b085270a36 0x2e9404e894480bf)) (q (w 0x2ecc080406d8e36 0x123c629828e8133 0x82443a826f09ae 0x221a01ac0351106) (w 0x314c62b406d80da 0x135c0368875091e 0x164c26d80490412 0x21dc2f9887e8093)))) (q (q (q (w 0x220c02480291102 0x220c26b8519006a 0x211201ac8831446 0x41da024c84d0be6) (w 0x2e944a282330b12 0x1b47fd88e080db 0x1d4480688610616 0x144a04ec5190412)) (q (w 0x1c3c45084bf0c4e 0xa44a282330e66 0x17c104885c814f 0x14ac434819f1076) (w 0x146404e80a7015e 0xd601a888310f2 0xd202fc06d014d 0x3e2a01ac883099a))) (q (q (w 0x2214441830d0412 0x387c43b4035806a 0x276265887880db 0x14a4053ca231105) (w 0x32dc0c485c28153 0x2be30a892f0d32 0x221a05fcf5703d6 0x10644285190082)) (q (w 0x2ba402085651079 0x10644080411e2a 0x3c5441d82cb0ea1 0x21a402f886f0aca) (w 0x123c29580410e8e 0x2a401a8519014e 0x2ba020c58f1106 0x1c6c05f405f8e36)))))) (q (q (q (q (q (w 0x20ea057c8850a32 0x1de426d852b1c3e 0x29c24780af09ae 0xd405488830082) (w 0x1061e18540806b 0x220c269803510f9 0x29e38f82ee806b 0x2a6481852911b5)) (q (w 0x362057c98b108d 0x2bc447040bf862e 0x31e00d83728187 0x15e2069c36b1589) (w 0x36ac11640d9870e 0x29ca071c343044a 0x1264366847706ce 0x132405340e7892a))) (q (q (w 0x14ec62240a78ab2 0x73a076c26f16f6 0x285a07fc191028e 0x20f40b08881006a) (w 0x40e441821310ee 0x40a083c2cb1185 0x220a081c88309b6 0x208a081c10309ae)) (q (w 0x21e2087c30d15ce 0x133480582fd02ae 0x220c08184cd0cda 0x135c4418213006a) (w 0x31c04f40359106 0x1ebc54e8ba104e6 0x296a04fc5390f8a 0x2e52063cdf519c6)))) (q (q (q (w 0x22a4367410382c2 0x398a08dc6ad135e 0x3a5475e411f8672 0x184529873b14fe) (w 0x56c524405980b2 0x4a62228544824f 0x2202097c5fb1c21 0x21f444380cb0f36)) (q (w 0x4c6441803510f6 0x349c22483450465 0x220409888830892 0x1c3c40c413f9cea) (w 0x17cc1c481458d72 0x21dc09f885682ab 0x18ac6dd819e827f 0x15a409341599b46))) (q (q (w 0x220c09f813102b2 0x21f443b88571102 0x4c601a887a824f 0x220409385a51109) (w 0x49e43e887710ae 0x220c6448e211181 0x5662728852827f 0x4fc70783b71295)) (q (w 0x53209fc131024e 0x220c104829d1c1e 0x4c4093813f1072 0x49e43e88570632) (w 0x21e209fc4df10f1 0x49c44184df0bde 0x220a093c03510f6 0x49c42b414d89d2))))) (q (q (q (q (w 0x11240b08734824f 0x32c3cd887c82c7 0x3d40aa888682d7 0xd443d80cb02d6) (w 0x1d2c0aa417b9106 0x5ac065817b1186 0x21dc01a888310f6 0x55644288830412)) (q (w 0x24c0aa84e31105 0x1ccc17e8b7282ab 0xa40b0816311fe 0x5ac27188ca82d7) (w 0x28da0b5c55f0052 0x138c43b417b8712 0x49c0b5817b0313 0x554441803510f6))) (q (q (w 0x21520b5c87d110a 0x514083c883020e 0x220c1c4880b1aba 0x383c4a541458bea) (w 0x5ee0b5803510f6 0x27fc03386311f09 0x95c07c812f01ee 0x41c675894481f3)) (q (w 0x202c224814501f2 0x157c2c785f502f6 0x95c441887b024e 0xd40b5887d02aa) (w 0x41e0ac88d081f3 0x79207cc0f91109 0x4fc44080f9006a 0x220c01a887b1c1e)))) (q (q (q (w 0x282407780c681f3 0x21dc0b080f918fa 0x138c0b088950262 0x31e440887d1106) (w 0x31e06383791105 0x46e2bb85750235 0x31c093c4df1105 0x31c15d8878818f)) (q (w 0x4be01a887b10fa 0x21d209fc0c710f1 0x4fc104814585da 0x336a09fc1311106) (w 0x3bc6fe843d0c5e 0x3ac443b8f73059a 0x32c43c8a870a42 0x404407c80c70262))) (q (q (w 0x5564418029027e 0x3cc407b80750b69 0x21dc18684751aba 0xd443d858f10f2) (w 0x1d607c80c7027e 0x1d4063cae91079 0x220c274888302aa 0xf8a03ac881025e)) (q (w 0x114449740f79602 0x21d480b813081f3 0x4bc0938878825f 0x4c2093c8830412) (w 0x220c1048127028a 0x49c0868266824f 0x44c0778686825f 0x51661c813f976a)))))))) (q (q (q (q (q (q (w 0x556098812702c2 0xa40aa84df11dd 0xb446541559106 0x220c03a802902aa) (w 0x17e195805e82ab 0x220c38d855f16b2 0xd7a0acc0750c2a 0xc2c57b8bb5023e)) (q (w 0x56426f8864823f 0x47c0b5c883024e 0x387c5ca80ef01e6 0x5aa0bdc131024e) (w 0x49c70f817b02a6 0xc344df890c82d7 0xc340a281530236 0x123c0b5811b910a))) (q (q (w 0x4c409381551c3e 0x5ae18586ae828b 0x49c271815910bd 0x18e469c417b9106) (w 0x2ed42968c7507c6 0x23445048ad306ea 0x5ea0c7c57102c2 0x4c4093816b028a)) (q (w 0x5ac016818e82d7 0x5140aa812700ea 0x137c46441558262 0x1d40a28155005a) (w 0x376409f41459106 0x4fe098812702c2 0x11d47588fbf1219 0x5561668f7301de)))) (q (q (q (w 0x220c43089a100bd 0x54c08f405f80ea 0x17c71980ef01e6 0x4c409380752016) (w 0x4fc46b8883076e 0xa446c811b028a 0x4c409f81451106 0x5542c7405f824e)) (q (w 0x17e093813100be 0x17c09f90211105 0x3de63a80f680bf 0x221208dcc47024d) (w 0x47e093885702b2 0x40c5da834d01ed 0x47a07bc16118f6 0x4c409380f70236))) (q (q (w 0xedc086803509e6 0x21e44418d730b26 0x17e02f888681ef 0x40e0a1864b20f1) (w 0xfac2ab8617081d 0x208c23786a90206 0x1c5443e88570846 0x163c166836500be)) (q (w 0x3dc7078a891bf2 0x49c09880751106 0x220c0c4805f825e 0x6e4707407590f2) (w 0x17c03a887709d2 0x20f402fc8830262 0xbb443c888309ce 0x220c063803510f6))))) (q (q (q (q (w 0x3a2c028403580be 0x8ac071405194fe 0x2aec028405f84de 0xd7c0fa821f066e) (w 0x1d66c4836313c6 0x2e3c063c4b71d15 0x58419e8a031366 0x3de0fb8f3881c7)) (q (w 0x46e31985730de5 0x47e43386df10b9 0x49e02e803b079d 0x15cc3de83f51a2d) (w 0x58c524867b0056 0x22040b0844916be 0x3a6443803501d2 0x292416883f90055))) (q (q (w 0x58401a862d16be 0x21f407488871102 0xc443c402b907a 0x91c7348f368063) (w 0x4e4186828081d3 0x1ab4074840b1cce 0x3a601a860300de 0xd401380050641)) (q (w 0x21ea097c02b110a 0x1e401a8131800a 0xae440812f0056 0xa12097ce0711f9) (w 0x21f209fc0030202 0x149404f402b8056 0xac41e409f94da 0x50e28e8a908057)))) (q (q (q (w 0x36a0a2c4c90055 0x18a06dc43d0886 0x1d409b82ff0612 0x102031cabb1b12) (w 0x1da43b785bb0fba 0x24ec24b83f502ee 0x2dd4139875908f2 0xd42fe80d3024e)) (q (w 0x17403280da8083 0x44c08c8bd90082 0x164c031887905ba 0xe2020c1450056) (w 0x54c2fe826f0a1a 0x33ec48c4039806a 0x125c24c835506b2 0x21d2031c1531336))) (q (q (w 0x181c1cf40758072 0x47c31585bd0cd2 0x10d41da839e81a7 0x267c16940db8b7a) (w 0x79c2e3857f0d76 0xd9406985bd01b6 0x34e43f80350bfa 0x151c0698063110d)) (q (w 0xd42fe8593024e 0xe603a803902a6 0x221c540862b0dbd 0x10f422183d310fe) (w 0x164c43c80750072 0xac0a28041110a 0xd94064403990f6 0x39b424b860705fa)))))) (q (q (q (w 0x89c11184790cd6 0x70c2a38cf916ea 0x21e46b6853b007a 0x5cc0b8816f15fa) (w 0xd42fe825717be 0x18e264887a8083 0x221401580390082 0x19fc73380508073)) (q (w 0x1ab45708abb1b12 0x5dc78586968083 0x2dd4139875908f2 0x44c08c805d00ca) (w 0x10443c86ad15c2 0x10601c802b00c6 0x104028c24111c1 0x106015803900c6))) (q (q (w 0xd5c19c8ae5034d 0xc343818b03029e 0x18c2fe86ad15c2 0x10401a802b0072) (w 0xac01c806300a2 0x14607488788083 0x399c78d80551235 0x1d65fe8b5480ab)) (q (w 0x2d8436482731c35 0x10f43f68b751e0a 0x29140b98dab007a 0x17f403a824717be) (w 0xd473380bf122e 0x1444708d4f00aa 0x1040378039028a 0x3990f6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114521721),(3,1148544363044741160),(4,17114497145),(5,824198867473211417),(9,139102516093015),(10,14430150728),(11,53332421566493),(14,123703179010133),(15,33549831559837081724575750),(16,100613635866649),(17,12281348129),(19,140203840405625),(20,2040039),(21,1080987066072375349),(22,16174981321),(23,224858516987950),(24,64987585124560023898038325),(25,4685981954811332255785),(26,983093),(28,5152326296489731839145566294941721),(29,4764934151),(33,1017933926738911284),(34,1823997984950714393),(35,1139528365683712054),(36,8486403077402335715352),(37,123155772538913),(38,16174981192),(39,8389402653),(41,12913153249393488019533),(44,314454301026328609367030636553),(45,122105345167749178647257117),(47,38387564205343480058650671),(49,15101239382),(52,7379269653164534194229),(54,109957672673305),(56,34155991763769905492959237),(57,5755942663878540451868),(59,64987585124560023427915816),(60,4612194978517433622553),(61,76473450416678704055296052),(62,487786460479108347909240356937),(63,9334737114967692730421),(64,11601929379991342044782063405045215765742380834822),(65,66527433515093),(66,3489988632),(67,110511187370024),(68,38388006706505075197739033),(69,9372026980363782176934),(70,633893310382394418246206496801),(71,1040455773166034984),(72,463924091624529945),(73,8053391384),(74,14429438073),(75,572025875844210733),(76,688326097714452092432729432082),(77,4612122918174482235417),(78,14430052436),(79,2535558717374950394874556049498137),(80,4612194978517433524249),(81,2555893126505803441505386650574892),(82,8486403041664314974233),(83,76473450434696950385451048),(84,9298239993615932465245),(85,129753378685013),(86,123705863938064),(87,9298113859840010592280),(88,309521886191296826383117172780),(89,140203907424377),(90,5608368711287790272536),(91,9334953287748799856712),(92,314473646348316744244521140240),(95,68723033874473),(96,9445881516150925058238),(97,9372081013107238641757),(98,563012082338471968),(99,2068959301668795535373010177687591),(101,2039910),(102,633901772789281682413721198625),(103,15101255752),(104,20937876514618765358584167353857441833),(106,572025878662987793),(107,959370085729984564),(108,866589160881824022731264958535),(109,626467483388233954602063929384),(110,14295441480),(111,117108257234996),(112,90167269097557),(113,2576118588750367557111807645909017),(114,508963389318750249),(115,309521886191328365325746511916),(117,27808467073957205939494936),(118,255034388472372927561449283588),(123,508967238012215341),(124,1153060609002799268),(125,21104030036377219028752585192215216160),(127,4685941425711475925000),(129,77380661380305078267273399),(130,792724803009544232),(131,1135024212407812120),(132,633901773564549396049872617512),(133,1085494512111247413),(135,648587072328081449),(139,5152326320370185542513675290861574),(141,572024230469443663),(142,631421964108098477983595118724),(144,16711753814),(145,9408924972108479905833),(146,698236568946338024480699547666),(148,119989097609474187471429636),(149,9408970011955728621740),(150,1892472),(151,1035945570361876582),(152,17113751638),(154,3800452665382795665449),(156,4169432578455213776921),(157,1480766946375792021628752140361746),(158,4612190463370652401708),(159,84023517631989866974724101),(160,1135039063399112893),(161,4612194978517702336585),(163,572014334193311791),(164,1148557009375387700),(165,38388006967750691788636218),(166,15101141112),(167,69827377463343),(171,50583239622709),(178,1787959292192882713),(180,1967606682933299357711169782734857),(182,16979255381),(190,139103388934184),(191,72846562344937013403631668),(192,4464575976734726627335),(193,572025878662783001),(194,14942299579106839281668),(195,1139537713680285749),(196,16711852104),(206,255041642285554043416111022104),(210,391842307323961369),(212,127005338427432),(213,127005875298344),(215,97318390079528),(217,4612190474915524444185),(218,14429659208),(219,819750800901324841),(222,136351656091689),(235,4649007395824112091212),(236,21460573363691889757585447),(238,508967238012223533),(239,131954818097257),(240,792724804889280552),(241,311992325771687482215172071449),(242,14363033724),(243,1040455773166428295),(244,220455974060076),(246,38085258778805497777004588),(247,508963386433019940),(255,468400752277372933),(256,824227458869207081),(257,6752071343057685315625),(258,127007888285736),(259,11953873010817193541636),(264,34155733477834273237237789),(272,132503030849576),(279,508960090381541455),(280,846774597487591476),(295,4612194969170645196841),(296,34155475169369097972744221),(297,69826572435503),(303,16710533160),(304,1040401338749870105),(305,136351656902697),(306,136349642825769),(308,1416262035383727805107924779632974452584947736),(309,124257967702056),(317,12282388532),(318,12550823988),(319,12013690932),(322,40133852315653),(331,12013838388),(333,12684927028),(335,1139534965237276850),(336,4612194978517903646793),(337,12282175540),(340,11073388584),(341,1080990367828877417),(347,270246217769164845),(348,1085494518219399334),(349,6510272597),(350,16911884341),(354,238718269719232517),(355,72846303851792363083071528),(356,792728653314195496),(358,3800421132488487018521),(362,1315080230934831108),(365,17531379964489209334792196),(368,69826370789398),(373,3557007385),(376,117108525670452),(391,572010482681225241),(397,1824008432324231172),(398,37478951172067865758367772),(399,139100906020916),(400,139102583955577),(402,139100905775156),(408,139100905914420),(419,21104030014091880470053096371689832492),(422,436896997912944672),(423,468430991934496847),(439,3320765255824123011104),(447,563012078579982361),(460,54168150451399864465723891528436350982),(466,1139547059529613432),(469,37782363340203725060161580),(477,1139537157682937943),(479,8486403077402872586264),(490,33551454891329966674599942),(491,1819516375891632160),(492,38387859348748909282779161),(493,572025878998384695),(495,37936842579973),(497,224306412503116),(504,38387195238944507204976679),(512,38387859393793699971702821),(513,29140078272537),(518,8117535783463230349364),(529,4899151889),(530,9408911456361258533036),(532,1819484489316114470),(535,4685981958661636489263),(537,4161118240),(538,127006882062376),(539,69827377815599),(558,1085494518957334568),(568,1139542110049198132),(574,563012079385419817),(575,14757823148216879308818),(578,21103725755664602350500046195415957548),(589,1148557009375469783),(592,4464440867097980248089),(593,68723436609568),(594,1153060609002537124),(597,684600473298567201),(601,633901773564531379452405776424),(603,34088551882759),(604,1139543211976663092),(605,1153060607123234868),(629,9335137999664616996916),(632,129755525840936),(644,3394583760066339667993),(645,69823657405496341939281973),(647,16980295801),(666,468430990793498671),(669,483381),(671,12839492374438441811996),(679,77380661425349872177651920),(686,524947026748403106550892535833),(689,9445881510652964102334),(701,3173168776439746789401),(705,2089320948200522316165638569402393),(712,1017930623573082164),(723,38387933104204405648506956),(725,1017911383931650100),(726,132506654711860),(736,139096341798996),(743,116556286443604),(753,38388006891177951707627582),(757,77077544414125840653402246),(768,46733271146501),(770,572019281995685929),(775,4575296993365510701100),(781,3959873589),(799,15101239368),(811,508963937866719277),(813,4686036006805437251688),(814,17281444704722641977908873823422398468),(816,138544975355957),(826,126451958226985),(836,38385350312301468095496198),(845,4686036006805034557527),(865,2576135918400793430707230954848280),(879,130857387352104),(888,572025878998343733),(894,572017631520391223),(895,3837138962656105013255),(897,572025878998401077),(899,14905541237433698803765),(912,1416262035383727805107924890331453293351739416),(914,9298113876332685008950),(919,213856219611140),(920,216055242866692),(924,213858904293420),(925,222652312633348),(926,3318039),(927,4685981958661636341798),(929,21762140573662811898560516),(934,117111478263861),(936,7822239228153448603702),(937,1144053407936053374),(938,9371900821843076718645),(939,3350807),(940,3557064723),(941,572019281593229374),(943,3318043),(947,3837386676579804192790),(949,3219749),(950,3252517),(953,1017933926738837627),(955,3252519),(957,314473343821912120180496203801),(959,216057927548972),(960,68722496970784),(963,222105241501740),(964,224854020571180),(965,544997683157966889),(967,12281348136),(970,68723637968928),(972,216060075294796),(974,572010485097168925),(976,8781690634850322014233),(977,222105577119788),(978,69826370838587),(982,1842042070140002336),(983,3252549),(985,3318085),(986,140203907670151),(989,3252551),(990,3318087),(992,222657145061452),(993,38388006931717495716503634),(994,217709342736460),(995,27381252195),(997,15503646772),(998,33853465129440271045066768),(1000,3318097),(1002,33854018585813373099032620),(1003,2576168110887034289502884068704300),(1006,3318109),(1010,15053106167432971141196),(1011,3318111),(1014,414377900197355526),(1017,9335137995815655211208),(1018,2213848004917117108228),(1020,572025878663061551),(1021,2213848004917117394950),(1026,38388006891179600975142974),(1030,1148550411634614478),(1035,68723637919792),(1037,572013783632502857),(1039,1139533865389334624),(1077,572017632728244265),(1092,391851654649405462),(1100,4686036006255144190012),(1107,51133398310982),(1109,3542202753600629358668),(1161,69827377741886),(1163,563012081533165641),(1164,69825297276990),(1165,4026982453),(1166,436900846203641888),(1169,4685936895723972141081),(1172,572024230469492798),(1179,51682885394454),(1181,6174711827),(1182,6174728277),(1183,3557179421),(1188,1819524072003149856),(1190,10268082216),(1192,4685909896117984157740),(1195,84119082680392),(1196,69826370822199),(1197,807170154911494033511581073480),(1199,130300651741276),(1200,69827176415287),(1202,8389492795),(1204,3691421732),(1206,62126567981073),(1208,3320765255823988736044),(1210,119861063303365),(1216,15089679859869974413318),(1224,62126433706001),(1225,1139528367697231896),(1227,572025879736582199),(1229,46733808074805),(1231,9224371956933029240979),(1235,563017030140600349),(1236,62126568054816),(1238,553996086185402441),(1239,69827377725500),(1241,69822679744544),(1242,69822679760934),(1243,572025878663045173),(1253,572010484828921881),(1254,69825297047590),(1255,3800421132487614603289),(1260,4464472393944773500953),(1261,3320792278522472734724),(1264,1315080231606091780),(1266,572010484829143110),(1267,436895896790343705),(1272,34088551882790),(1279,4169459609948582707241),(1280,69827377856604),(1281,69822679785510),(1286,21442154643463),(1288,72845455256526777952116878),(1293,563003285104205849),(1300,9408857406568660320428),(1314,4169292949822187552793),(1315,68727664943149),(1316,508960090515644448),(1321,218254266122244),(1322,8389058613),(1324,68727664525357),(1329,16711606324),(1331,563017030140936269),(1336,4132561606655657492524),(1341,108310284738645),(1342,1017930077441392789),(1343,217707194990636),(1344,572017632124248097),(1347,8389361717),(1351,8523296573793340145704),(1354,16980295892),(1358,68723033915421),(1365,29140279623709),(1370,2576175538829759720132764454305838),(1383,1842020079102066713),(1392,563017031214342189),(1394,4686036006805034360880),(1397,16711360564),(1406,3837251556495415623705),(1408,563003284903239712),(1410,132506655056079),(1420,4685981958661636407358),(1423,4685796217515883806402185171337264),(1426,1035937873579024425),(1428,132506654974148),(1429,572025879736934494),(1432,463918595878494230),(1433,4058752127208035786790),(1435,4686017992406793510960),(1437,1139540462862303355),(1443,69827377872958),(1446,1135033560404377661),(1448,1080973869852729385),(1453,4462657519994195737160312458649670),(1455,508960090381426713),(1457,4169432588350818648072),(1461,69825498669118),(1462,1837530776884428881),(1465,62126433837088),(1466,3173083187703512612868),(1467,4575283472122610548780),(1468,47832917008403),(1469,34088551653395),(1479,69822679752751),(1484,8389361723),(1494,3837386676580274069545),(1497,468430992672219143),(1498,22542136057861),(1499,3837386691975651647561),(1505,69825297080375),(1506,8523595835),(1507,130857387614409),(1510,4058752127208774164559),(1511,572024229395554336),(1512,69827377455136),(1513,40134926139417),(1514,247720521641435143),(1516,3557138464),(1518,4648863265240792793127),(1520,572024229395554366),(1528,97926828689894800309157892),(1531,222105241526313),(1534,4648863265240792809516),(1542,1153060609002537147),(1543,222105442885678),(1544,1824027674583752780),(1545,1783495277937418316),(1546,8523287566048020906046),(1549,77078245336349749439611014),(1552,117106310848599),(1565,549493036985049138),(1566,3557171245),(1570,2089231806845254059076751080964100),(1574,68727664902197),(1580,508963389319012425),(1581,572019281996005438),(1587,3837386660635610390535),(1589,15839584420),(1590,15839584452),(1596,4685968444013792444464),(1597,563003285842878496),(1600,6376087637),(1601,137454457340082),(1610,9445881521099398504670),(1614,9335178530960543547549),(1615,2140029502325107499012),(1618,129756667912356),(1624,69827377741879),(1625,14362312789),(1626,572024230469492791),(1627,139104396001444),(1629,40133852315665),(1630,572025878663061559),(1631,3691421725),(1632,2535578531971291479010751478612009),(1633,34088887230489),(1634,572025879736934462),(1639,69823015346224),(1641,69822679760918),(1642,69822679785494),(1644,508967238012313617),(1645,508967238012370985),(1649,1787969185918369801),(1654,3763527634444456624153),(1655,9408924972110023606472),(1659,1139548160517439581),(1661,307043285734533586578026397724),(1662,3691421741),(1666,3557138473),(1669,727940178971584252433408524294),(1670,4685941425712012869679),(1672,13429720619805472890917),(1673,1080990362527146057),(1677,572010485164662857),(1682,572010483016982553),(1686,468412297619251205),(1692,572025879535558743),(1693,572013781216280623),(1695,1139542655241158743),(1697,255033179546553311831286497284),(1698,38388006882170751916015677),(1704,123709286195287),(1706,105181121517887267174752284),(1714,9371959417022582866041),(1719,391853303446970393),(1720,123709421158521),(1723,463918595274121235),(1724,33539064520742),(1725,468430989786751023),(1726,4058752127208774099017),(1727,8522967772538641825847),(1730,8301998720048258031644),(1732,247727118711201797),(1735,4649011904371877331020),(1741,12282175528),(1743,139652338819167),(1750,307043285955930541509908742220),(1751,68727664771117),(1753,59927410679853),(1755,4027015221),(1759,53332622811168),(1762,1153060607928680605),(1763,30829305680793252013326340),(1765,69827377405997),(1766,7896165820435117293640),(1770,1157565307067269232),(1774,140203236188335),(1776,1819487238497837088),(1777,3837359664329499680836),(1780,29017651170518961356374044),(1781,4686022496006420889679),(1787,13503521126143398363185),(1791,391847256133115929),(1793,963883583378350217),(1796,314474553005990655443782287404),(1798,37783101318059662709833774),(1799,8322211925),(1806,51682885427219),(1807,53331213230105),(1809,77379554490085665703985309),(1810,572008833883758630),(1813,4685941425714160394281),(1814,224854221955118),(1815,53330475089945),(1816,4685941425713019543593),(1820,68726725238869),(1821,463904850170945558),(1822,3837251556495415607321),(1825,69827377856572),(1827,572025879736934455),(1831,124257968168997),(1832,17531453733450004876681220),(1836,572024229798355023),(1842,8523726907),(1843,8389091381),(1846,62126568210473),(1847,68726725271643),(1853,68727060545581),(1864,4612235519711716900941),(1866,222109872152620),(1868,572019281995743291),(1871,554003234286264358),(1880,47831507476487),(1884,140203907670214),(1887,1783487578738401321),(1889,572025877991931983),(1892,12839492374438441771036),(1899,12483657775),(1901,69827176546359),(1903,572025878663061566),(1909,1819524076835577909),(1914,53332152868889),(1919,1639378441399410732),(1921,4685909891720541560857),(1923,9335047906772287815708),(1935,563000536124137532),(1937,62126098341920),(1939,9335137992517053087797),(1942,140203907670182),(1945,83568722632727),(1947,572024230469156911),(1954,508966138500743209),(1955,139103322218702),(1960,572019282331631663),(1962,3800421130838347161625),(1969,139104396042404),(1972,68726724984885),(1973,8389492789),(1984,623994324093756122520821670036),(1994,572010484829167641),(2007,1315105520574857220),(2014,15502729255),(2018,1139543211977023664),(2037,85772108308513),(2038,69825095983126),(2045,572010483016982557),(2087,14295441504),(2088,69827176570927),(2089,5963285945831363350983996258435077),(2110,1819484488779169821),(2112,436891499951816733),(2113,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2608124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x29fc3b682d519c5 0x4642bd80650f4a 0x169c62d40418c5a 0xcfc828843d0886) (w 0x102028c5fd085e 0x164c028857b01ee 0x10631680350bfa 0x46402e80650fe9)) (q (w 0x30f4200829280ab 0xaa03ac0f7006a 0xa4a020c0390082 0x362064cdb7193e) (w 0xcf476d8b190d66 0x7642ee40d38c5a 0xd5449440d98bb6 0x364349868b051e))) (q (q (w 0x2a043c387e701a6 0x14431685fd1cca 0x17f403a80350b26 0xe4015862d006a) (w 0x1782020c8870082 0x1d2069c38d032e 0x110c68840758c5a 0x1d6412b8cdb166e)) (q (w 0x1e2439e88070202 0x1d43fd87a50f0e 0x34c491806f022a 0x164c02885fd0c5a) (w 0xe40158887006a 0x198c06c40398082 0x1a4c05188170496 0xd409880388083)))) (q (q (q (w 0x1ddc8298a528073 0x1d603f888480a3 0x12b46b280131215 0xd4034888680ff) (w 0x88c40b4069876e 0x14453f8ebf148a 0x35bc758811501de 0x1a401c40a3817e)) (q (w 0x1a4610802680d3 0x7b205fc0350072 0x264466c896d0612 0x34e01a85fd02ba) (w 0x120c51481af0591 0x1944701800d023a 0x1b7c21a85eb1bba 0x360d585bd040a))) (q (q (w 0x208a074cced10e9 0x34e3768ced01a6 0x34c074800d10fd 0x1a401384ad076e) (w 0x28a006c0350072 0x1bc01a85fd1cce 0x3605f8039001a 0x229c3498c591bd1)) (q (w 0x3dac543828f0c12 0xd41c485fd0106 0x316404f4027861a 0x17f40418a9d0d26) (w 0x164c01380350712 0x3405f80390056 0x144400400d9102 0x4541fc861101de))))) (q (q (q (q (w 0x3ac45438d051ed6 0x35bc03780350c06 0x36006883c804f 0x1a3c349905101b1) (w 0x42c43f402b8c5a 0x1dc46a4039801a 0x462028c03511ae 0x21d2034c06b02be)) (q (w 0x25401a40398072 0x21ea04fc87b00d7 0x1446140a3812a 0xb1c41140bf916e) (w 0x1945ba875902de 0x464089805700ba 0x21f40b082a500d2 0x1a601c800d10fe))) (q (q (w 0xae41db871f0211 0x1324442800d0356 0x21ec01c806910fe 0x23fc00288e48073) (w 0x242c00288ea80d3 0xd403a803881a7 0x7347de84a08073 0x3d8c636816f06ca)) (q (w 0xd403786030c2a 0x221401c800d10fe 0x53c6e58a708073 0x26bc3568c4d07f2) (w 0x60c43e40e9861a 0x1c0c19c80e881df 0x42601c800d0cbe 0x1447b411d813e)))) (q (q (q (w 0x6cc43e411f91c6 0x49e01c800d0cbe 0x302084c109110d 0x19146ff87a1066a) (w 0x30436f88748183 0x21fc08486450e32 0x9c08e800d024e 0x3432f8039023a)) (q (w 0x11540298a80804f 0xf441e683870bb2 0x1f9c0b28ce307be 0x24453f8c450fa2) (w 0x2dec0fd82ff181e 0xcf44b4891b1406 0x108c2fb826f1a1a 0xcfc7174039806a))) (q (q (w 0x9cc16d4053828e 0xe402a8b7505fe 0x19402e8bd90226 0x17dc02981610232) (w 0x3ebc5d94053806a 0x338c08a81010002 0x1563b680350bee 0x1db402a800305a9)) (q (w 0x9c3c38a7f0e7a 0x1d5c09f89e080ab 0x66c3f087eb0ed6 0x1acc74f8bb70af2) (w 0x1be437a868f0d16 0xe42fb863b067e 0x9c006865f00a6 0x197c01c8055006a)))))) (q (q (q (q (q (w 0xe6013853b001a 0xd9428c8f271109 0x132443c899b092a 0xa3c34a800d10fa) (w 0x14c01c830910f6 0xe6006865f004e 0x197c01c8e6701d1 0x230201cc09f001a)) (q (w 0x17044424053808e 0x1ecc02e8bf080ab 0x1763b4876f0e5e 0x177c598803d003d) (w 0xa4434986951afa 0xd41c485f702ee 0xa140fd8d42807b 0x35dc07a89691236))) (q (q (w 0x7c2ef409f9cce 0xa4418b86931afa 0x1941e6801b0526 0x399c1c485f70002) (w 0x36cc7b4401f806a 0x17401e8065862e 0xe24733809f003e 0xd46bb85f70106)) (q (w 0xd42fb808300aa 0x38f200fc0270072 0x15e201cc171187a 0x176454086f50d66) (w 0xd541ac87e715fa 0xe341c387fb181e 0x1bc07f803917a6 0xf670f80350bee)))) (q (q (q (w 0x1fec14786931765 0x1154764893a80ab 0x6046968a5317e2 0x29fc3d987d10fba) (w 0x108c29d8c0f06b2 0x276425083ef05d6 0x15470f8bd3007a 0x1bc08a803901fe)) (q (w 0x15418680350bee 0xe4037811501fe 0x197c05180350bee 0x7c013800d006a) (w 0x1f340ae8ace8073 0x197c40d857107c6 0xd3c16683ef0b06 0xd41c485f713b2))) (q (q (w 0x375471188de807b 0x21f403985c100fe 0x363c45382eb150e 0x20c5e981510b32) (w 0xfbc2c185690872 0x17dc4ec834f059a 0x197c01a803d0712 0x34013801f0072)) (q (w 0x304448e87c0801b 0x20f200fd0810f3a 0x56c00f400d801a 0xc2415b8cce803f) (w 0x14b478f83c8804f 0x40c09140398882 0x1c64677845b0ac6 0x91429a835c807b))))) (q (q (q (q (w 0x22ec5e388b680ab 0x371a02ec6df1166 0xa3a039c9f1096e 0x280a03fc271060a) (w 0x232204fc33d018e 0x2412060c8c50992 0x22d2063c8e7000a 0x186c07140e9886a)) (q (w 0x44c0b4811881c7 0x132c07fc87902c2 0x38e00680e310ee 0x280c25b853b022d) (w 0x444f04103867a 0x267c136876d001e 0x15fc35d829f14fe 0x22c29d80db0436))) (q (q (w 0x22cc54780c103ce 0x1432f85bd0206 0x2324175885f1e0e 0x29c466400f806a) (w 0xbac42f800f014f 0x3052007c8d11192 0x280c285818b0ad2 0x134445c40c1867a)) (q (w 0x3c1d080c1086a 0x28c006887f01c6 0x10d405f400f806a 0x1d4007887a8183) (w 0x3443b400f806a 0x36e67e800e80eb 0x32042a087af0fb1 0x18ac37983f506e2)))) (q (q (q (w 0x1a3c0ba81571336 0xa4c0b080e900ba 0xbac43f8bd9051e 0xe842658309095a) (w 0x34007887f00ea 0xe8406d80c101b6 0x21fc01a84ad00ea 0x1760c3812e801f)) (q (w 0x3e4428035001e 0x36fc2cf82071aa9 0x1a5c35986ef0b42 0x2f40e387c71c5e) (w 0xdc34482730eb2 0x2ed417581130232 0x25243ee87b30f5a 0x3e007800d02c2))) (q (q (w 0x1d400784d110f9 0x221401a805d00d6 0x3fc0068014801f 0x340078091095a) (w 0x1761908034806f 0x1ae4638e0f1189 0xde01b805d1529 0x99202ec0090ea5)) (q (w 0xd401b80758d4e 0x16404c8110806f 0xac74a80b90e7a 0xd7c347869304e6) (w 0x100c49f807f1556 0xae1858153197e 0xf8c3598c3b12c1 0x18e42ea845707f6))))))) (q (q (q (q (q (q (w 0x2f3202cca0304de 0x3b6c24286f90d16 0x5746c4407f867a 0x1fc316860f00b2) (w 0x1f741ef80190a7e 0x303c716873b0fa2 0x34345bd84b70a76 0xcf401389691236)) (q (w 0xe5200cc4ad04de 0x1a4c06c8d0b0c72 0xc0008101058a 0x1dd43c387bd0e7a) (w 0x177a001c53b0efe 0xee01d8bb3141a 0x278434982730e76 0x1e1c39c87690006))) (q (q (w 0x1d0c08a40038a76 0x9cc0ba803b16ea 0x57414782930d26 0xe0018bd90612) (w 0xdc256802b0032 0x1f8a00cc00d001e 0x10644ad85790f76 0x1be434586b30bb6)) (q (w 0xae31d833f0dea 0x125c23b85791231 0x1e1c00d86390fce 0x9c4b480ed00fe) (w 0x6e29d802b067a 0x12b401580190006 0x66007800d006e 0x207c46384dd11a9)))) (q (q (q (w 0xee01a85c1006a 0x7400d802b0005 0xd400c881f0076 0xe006800f006e) (w 0x667e282211b89 0x21f426880a710bd 0x17c4006803705d6 0x6e00780350006)) (q (w 0x1ac6c2871f0031 0x21ec00981a51a7e 0xc2f8801b103e 0x340078037006a) (w 0x3e05b88c68007 0xd435382650005 0x234c26588e08007 0x13740074019800a))) (q (q (w 0xd400c805d103e 0xd470780a2801f 0x3401b8003001e 0xd1c5004003910a) (w 0x2d1c4898b6b0296 0x660c18002801f 0x6e463800511a5 0xae437800510c5)) (q (w 0x6601a80190145 0x6ca01bc00911c1 0x66001801900f2 0x1f9201dc4cb10f5) (w 0x13444040598a5a 0x1e604e887a80bb 0x3fb425a80f3072d 0x2461f0857508f6))))) (q (q (q (q (w 0x24429e86010191 0x69430487bd0fba 0x26bc7218eeb15c2 0x26618686ad029e) (w 0xd400e874d006d 0x26604c887d10ee 0x27601a85f10d35 0x14ec0328041051d)) (q (w 0xd42f8830d1ed6 0x10652a8099013a 0x1efc3ef80910a79 0x7429d80650f12) (w 0x26bc72183f9029e 0x3bc1758035061a 0x7431f80368123 0x2cc4784037806a))) (q (q (w 0xde01b88c911ee 0x6402080350122 0x29c2048c00d0006 0xfe421b853b00ca) (w 0x10418689af1c86 0x340208091006e 0x660018019006a 0x32201bc07910ed)) (q (w 0xc343008065029e 0xc0068019006e 0xde00488868007 0x64001801b0076) (w 0x4f2001c035001a 0x354401a400d80ca 0xc03a80348033 0x11d43e14003907a)))) (q (q (q (w 0x2d2020ce0f0106 0x366c00140659c1e 0x1e62a78c9480eb 0x1e2048c4d50005) (w 0x21ea03cc45b0b0e 0x1d443a40998122 0x26604c887c80eb 0x1e638c80791019)) (q (w 0x4c4428a5500e9 0x21e404c809d806a 0xd404c887d003a 0xd404e80a28133) (w 0x1be42678d9e813b 0xa3c17f809f044e 0x2640018027136a 0xcf4376826f0b9a))) (q (q (w 0x1d5204ec09d00ea 0x21ec01a8009197a 0x42c053c09d0132 0x1c412980728167) (w 0x34fc2b88b790bfa 0x1c619e80350132 0x204293805f12e1 0x3ac2fe84490eb6)) (q (w 0x2dac038805111ce 0x9c66a89b5096e 0x22140358753067a 0xc08680b3014e) (w 0x2642c9826f0012 0x14601a809d0b9a 0x1bc401a80090ea9 0x90c1138c7880bf)))))) (q (q (q (q (q (w 0x5bc29d81e1013e 0x62c46a896901d6 0xcf401389b51afe 0x21c02f88850ea6) (w 0x264001810d00a2 0x9bc04e80090b9a 0x136403b4027806a 0x264001802700a3)) (q (w 0x1982013c035013a 0xd400488e10ea6 0x366c4db88b480bf 0x26404e80270006) (w 0x79404c809d00be 0x26404e8051013a 0xaf2013c003006a 0x14643d80350026))) (q (q (w 0x17e0138a5511f9 0x492028c05100e9 0x39647048d450ebe 0x387448d8bc30e0e) (w 0x1bdc69c805f012e 0x221a02fc5710d5a 0xd40138051000e 0x1ae37888ba800f)) (q (w 0x1ac020805f1169 0x9c2b889a714ce 0x1ab4363803500a2 0x354443e4041800e) (w 0x10601a80510082 0xcf42b883f11c49 0x17c00c881e80bf 0x22140978053006a)))) (q (q (q (w 0x14401a80270082 0x21ec0018d9b000e 0x6601a8095000f 0xc0868d3b0339) (w 0x1c256833d04de 0x6443a802710fe 0x6f2003c0031b36 0x6600380350d4e)) (q (w 0xc26784d90061 0x9e048887d006a 0x9c30181b50005 0x21ea013c035000e) (w 0x9c01a80319842 0xfc4c080588083 0x9cc49b89e51d86 0x14740a58cc10d2a))) (q (q (w 0x26bc7218a670672 0x1ab476f8d390ae2 0x1c001810d0ff2 0x9c43d403f861a) (w 0x14e06e800280a3 0x1c43e810f0081 0x15401c800c80bf 0x1c028830d0712)) (q (w 0x10c45088424801b 0x3ae422f81b1085a 0x21fc3228cef1e5a 0x13940b38027110e) (w 0x14c00688810006 0xa9443e8041007e 0x215c02f80510032 0x112429d80d0801b))))) (q (q (q (q (w 0x64152803f00a6 0x14443e800d08fa 0xc2708041000e 0x4340278106801b) (w 0x14400680130006 0xdba00cc87d006a 0xc2c0ad9081069a 0x14443e800d002e)) (q (w 0x21e400184e10032 0x3601a80510106 0xd4001860301b9 0x21e4001c00d000e) (w 0x142003c0510576 0xc003887d1aa2 0x1e4a68003806a 0x1cc2006c00315d5))) (q (q (w 0x1c843a7824d03fe 0xe3413a80bb01fa 0x38c431d89b5056a 0x180c4358639032a) (w 0x133c0184017867a 0xc1928c9c8033 0xc60068882804f 0xc201ac00314c5)) (q (w 0xc02140198032 0x25d4020c1f1007f 0x16b4582845d04d6 0xc72021c0030b7a) (w 0xc3c692877b1d32 0x4ea027c003067a 0x26cc5c7811316f6 0x14619e815306be)))) (q (q (q (w 0x7c7fd805b06c1 0x9c41d833d0096 0x212c1df884d0d32 0x132430a8043196e) (w 0x211400288550552 0xc00988490996 0x12c840825080a7 0x1d6c5b584bb1076)) (q (w 0x213c353884b0e52 0x21240028855067a 0x212426480030026 0x132c42280530026) (w 0x6444280131092 0x14c3c7884280a7 0x8c2029c0030032 0x1b6464140558952))) (q (q (w 0x1ba202dc27f01ae 0xd7a02ac00300aa 0x9c264833d0096 0x1a64350805505fa) (w 0xaa430a84f1196e 0x9e00980a30006 0x35ec25d804f10d1 0x1dec71787290866)) (q (w 0xcf4353859302c2 0x12ec432404b8006 0x12c26480030e52 0x1600286a700a2) (w 0x1642025c00300b5 0x16f4635804b011e 0xc24082a91a26 0x4c00280a28097)))))))) (q (q (q (q (q (q (q (w 0x221400c80270096 0x1e3a002c053002a 0x13f445540138006 0x4c43a40158886) (w 0x164428321000a 0x98a013c0191079 0x1401386a70042 0x2a002c0030032)) (q (w 0x393c335400b8006 0x88c31885b90396 0x97a00ccbfd01ca 0x13e441804b8006) (w 0x1334002c0051105 0xaa438f80f880a7 0xc7c60640558006 0x273c12f405b8006))) (q (q (w 0x298c43a405f8006 0x21ec013818900be 0x21fc001800500a6 0x212002c0050052) (w 0x133c43d40278006 0x413c65e800480a7 0x171a029c83d00a6 0x143638c6b0282)) (q (w 0xe202fc0030552 0x20244088799005e 0x15ac5d6833b0c82 0x4d41c48b330ade) (w 0x16201cc603032a 0x181c36786cd005e 0x1aac095821b0d06 0x10442138c1b036e)))) (q (q (q (w 0x3cb43da81230c8a 0xc2d68cef1d72 0xa9401c887f110e 0x1405184ad09ca) (w 0x1e8c09440398cbe 0x2d8c3e287c100ce 0x14645ad406b9bc6 0x276c2b7822f070a)) (q (w 0x3d14304806b1a5a 0x95c2248143049e 0xe406f848f1102 0x1c05180dd0c06) (w 0x413c001800500a6 0x2e201cc83d1106 0x58452c80d50f2a 0x14e356833d1c5e))) (q (q (w 0x1ae47384cb1199 0x46c55a4071809a 0x1ce35688c90cb6 0x1cc65286070cb5) (w 0x18b459583410686 0xc1548005198a 0x132c3bd88c880e7 0x1c415480731b9a)) (q (w 0x132c0ef40738006 0xaa403985f11b9a 0x28c00180710cbe 0xe4029800480e3) (w 0x21f400286ad1cb2 0x14c3bd803880a7 0x23bc02188f080e7 0x1ce02980730087))))) (q (q (q (q (w 0x14c039877b11c5 0x3ec71740538072 0xcf40b08a5917c2 0x10c00280738d5a) (w 0x1cc47140438bee 0x1c400280530086 0x1dea021c0a30072 0x21f42fe80051c8e)) (q (w 0x14e01c804300e2 0x146428e807d0819 0x5845af8a491602 0x112450d802b0bfa) (w 0x14c08f84f90006 0x43403883b70086 0xe477a80050072 0x1324463404390fa))) (q (q (w 0x18e031804280a7 0x222415a85d91195 0x1ab419e8edb04c2 0x1374466407181ea) (w 0xe2c1ea4075809a 0x222452c82b504ea 0xf6419e8edb19a6 0x78a03bc0f50d5a)) (q (w 0x1e443f407d8bee 0x1d403b807d110e 0x18c4408593000a 0x2d32031c0430072) (w 0x181c1188c6b05e2 0x15e434b8e6f04da 0x7a43f587c708fe 0xbf4181802f0c66)))) (q (q (q (w 0x291c6628b7b1e6e 0xcf44cb8cb11db6 0xaa4363848f0d5a 0xf5a03ac003000a) (w 0x1d40514045808a 0x1dc03840758b26 0x31ac02f8f8080e3 0xaa400286c70b7a)) (q (w 0x2b443f800305e2 0x3d465d88570aa6 0x1374038887700fa 0x164c03a80050cbe) (w 0xc4c0a9804480bf 0x1426e887700be 0x220c01c804300c6 0x2f443eb8cb08087))) (q (q (w 0x2322022c6ad2106 0xa94131405380a6 0xe601c810d0086 0x20f4021c0030545) (w 0x21d202fc03910ea 0x3144a840638072 0x12ac6628b2b0402 0x137426588e311ca)) (q (w 0x1c600187cb000a 0x80474a8e911821 0x14c662862d1656 0x1435680711196) (w 0x6a029c0030f96 0x13403580530076 0x4a01dc013021a 0xe4031803b0016)))))) (q (q (q (q (q (w 0x284440403b80be 0x4c01d8005009a 0x2202029c05f00c6 0x23c2035c87f0d36) (w 0x72a038c8cd09ba 0xc0c118816f17ba 0x95c5b9820305fa 0x14c026806b00e2)) (q (w 0x9ec3e580230f02 0xec01c80630026 0x13600182f1000a 0xc0c34d83770031) (w 0x2dcc101885f10ce 0x1e0402e825706fe 0x1400987cb0046 0xe4031804d0006))) (q (q (w 0x4c005805f0076 0x23e2005c05f00c6 0x17fc2fc8b25005a 0x18c3e580130016) (w 0x20f2005c8830006 0x66005800315d6 0xe643d84cd0015 0xee001825f0015)) (q (w 0x1d9a026c0f51c75 0x21da029cf330712 0xec00c802d139e 0x2c014887f0072) (w 0x1640178362805b 0x168c0178b6c80b3 0xcec70680590da6 0xe3c25189a918f6)))) (q (q (q (w 0x23247aa825702c2 0x273c26f84e3119a 0x6401d800b000a 0xa443f802d0072) (w 0x2a002c8750016 0x16001800514c6 0xd7a005ccf70155 0x2c17e83251fd6)) (q (w 0xc30a8cb70d32 0xb60708a008033 0xcf400c8885015e 0x210c423800910aa) (w 0xaa4002894d10a2 0x56c10840198006 0x36b201cc8cd10be 0x1d6c3168929135a))) (q (q (w 0x265c054403b8892 0x16636389af0e4a 0x2384462801711b1 0x36bc72c872080bb) (w 0x2e64356886b086e 0x221402e85290146 0x1b0a02fc0050cbe 0xf6c5008d1b0622)) (q (w 0x14a402f80691196 0x14442865f00ba 0x5fc2cb895e80bb 0x3b6c52c862b008a) (w 0x14356833d1962 0x11600185cd0cbe 0xfac14b87730d99 0x31b459485c70c0e))))) (q (q (q (q (w 0x11447080c314f6 0x221402e85bd160a 0x39a022c003000a 0x26bc68d86ad0622) (w 0x22d439280bf1166 0x221432f8005008a 0x11601384d91106 0x1efa02ecb3b1db5)) (q (w 0x2ecc1ca80fd0eae 0xad431c85d304ee 0x21ac00b8e31136a 0x41f202fc33d032a) (w 0x21fa00fc15b003e 0x17e32f8b2500be 0x3d8c315829b00b9 0x185402f87f309d6))) (q (q (w 0x21d40518003000a 0x9c022888309b2 0x140048882808b 0x11641e887b008a) (w 0x17643d84d91079 0x236c05480e71199 0x2f8452c8303001e 0x221419e86ad00b2)) (q (w 0x75a007c00516a2 0x27fc1508917083e 0x2384482801b04ae 0x140048885001e) (w 0x6e0028878801f 0xd9c6bc818b163d 0x21fc5bb831d0b7a 0x39b43ad8f450cae)))) (q (q (q (w 0x1124019803b04ae 0xcf45b588771102 0x146436140338006 0x11247a28657019a) (w 0x1b1c09980328077 0x174007801b16a2 0xd82019c027008a 0x95c736875b0076)) (q (w 0xcc01c801f10d2 0x3c2c987290036 0x1745a8833d16d6 0x1140028009004e) (w 0x3e44188750146 0x38ac00fcd7f0775 0x17e400f4033867a 0x32f4442833d0066))) (q (q (w 0x11c392893c803f 0x12b4002801f116a 0x7c15d88e0803f 0x3c00280090032) (w 0x34fc2ff80328033 0x22f200fccbd110a 0x2412019c8b50f16 0xcc00f88e10f16)) (q (w 0x240078019000e 0x32f40324019800a 0x2400c884310aa 0x3e441800f000a) (w 0x62c08280570231 0x279c039831d1af2 0xd7c1218b8f03ee 0x197c0b0833d1366))))))) (q (q (q (q (q (q (w 0x2a00cc0030036 0x185465b83250d32 0x26a005c0030552 0xac005890b0186) (w 0x2400d801913ce 0x1c9200cc161000a 0x1445a87510016 0x168c2b985088017)) (q (w 0x2fc005801f8b3e 0x5840028019116a 0x272c470400b801e 0x3c0c06140198012) (w 0x2400c816d127a 0x22d47ca88c28033 0xfaa00cc0090032 0x2f3c6fb402b8082))) (q (q (w 0x10a41718959032a 0xcf44d9835f17ee 0x28c019c80f02c2 0x5845ea8bb5030a) (w 0x1400c800b0cbe 0x96a005c875001e 0x4640d080610c5a 0x30443bb8a530f22)) (q (w 0x2f0c4ac8d791826 0x7dc2948527063a 0x2e3c078801f0006 0x44c1af8b7b13ce) (w 0x28c0b0833d1366 0x95c019401f8036 0x190a019c1611366 0x195c0fd841703de)))) (q (q (q (w 0x95c71787a301ee 0xcc4828f230bfe 0x2ed40c2880f1bc2 0x14004801f17aa) (w 0x64005887502c2 0xda005c005001e 0x2c441400f800a 0x20f40018aeb0017)) (q (w 0x21d477a81208033 0x12a00fc0190016 0x2c00c801f00da 0x7c432484ea8017) (w 0x14442871f00b6 0x12ca00cc0030b5a 0x1c7c02a8f4708b6 0xc00580071096))) (q (q (w 0xce0018230803f 0x5e201bc00304f9 0xc19840398006 0x106001831c8077) (w 0x12e2022c00308e1 0xc2d540478006 0x16600187ca80af 0x16b202dc00302fd)) (q (w 0xc03d405d8006 0x186001826a80bf 0x82031c0030551 0xc01140218006) (w 0x19600184b28047 0x213a001c0030291 0x7e442801f000e 0x135447980171191))))) (q (q (q (q (w 0x383c43d84db09b2 0x1a600f800b0036 0x214426880171089 0x1a4425899309a6) (w 0x383c442800b000a 0x240200bc01f0036 0x28c484401f801a 0x383c43d84db0006)) (q (w 0x264c24d88548007 0x2c00280031096 0xe00b801b110a 0xc063801f109d) (w 0xe00d8e0f002e 0x9a200bc00b10f9 0x18ec31c89b514b2 0x3594356833d10d6))) (q (q (w 0xc40ca8009003a 0x9c00b84d5000a 0xe41e801b0006 0x21fa00fc03f1dad) (w 0xc443ea40198032 0x22644898b470606 0xfe26a8016804f 0x5c00d801d10f6)) (q (w 0x7c4b840318062 0x38e44b283eb0a66 0x181c30b841f1402 0x18ac02d8a591962) (w 0x16f4002833d168e 0x212458286ad00ba 0x214403c801d10aa 0x64018884d0052)))) (q (q (q (w 0x220400b80030036 0x148419e85e28007 0x116c03240198a66 0x7e38f80551e8e) (w 0x3d1a018c00511be 0x1c7c02a84a500be 0x11e023888480ab 0x18c23480551109)) (q (w 0x11e023801680ab 0x1c7c25282fd1985 0x16e03188d110be 0x15402d805110d9) (w 0x12b4069833d008e 0x134c00f89070006 0x2014016401f802e 0xcf4005800510f2))) (q (q (w 0x12b4031801f005b 0x7c04a8882803f 0x98a00fc01709a6 0x5c00f810d09a6) (w 0x934044401f8006 0x2bf2023c33d06c2 0x14635686d106b2 0x7413180630059)) (q (w 0x3594287888510f2 0x43400286a70012 0x2600f8003002e 0x173c4e784e91189) (w 0x21ec1d2816d0062 0x13a00ec005110a 0x24441402d8012 0x2352018c01709d2)))))) (q (q (q (q (q (w 0x14402340558aba 0x2c46385fb0032 0x140018055032a 0x21fc19e8003009a) (w 0xb401888830052 0x5c00f8009003a 0xf447d40198006 0x23a44678909139e)) (q (w 0xb6052887a803b 0x13c0a6801d0052 0xc00f80090032 0x146b84003802e) (w 0x21d400188808013 0x6340fd80408007 0x211a00cc1cf03a2 0x5a00ec005000e))) (q (q (w 0x255c422401f89a2 0x3bfc2494031895a 0x110c1b387fd0cd2 0xe1c0cc89710e72) (w 0x2c6439f868d0d66 0x256419e81dd1252 0xaac018803d8c5a 0x74001865f003e)) (q (w 0xca018c87f0016 0x6a44da803b04da 0x1bf431585e90316 0x13440308a7d06ca) (w 0x18c00280310b7a 0x24c00e8017110a 0x1c723884c803b 0xeaa018c003003a)))) (q (q (q (w 0x390c6f581f30c6a 0x18a42fe865b1402 0x21144288607080a 0x18400385c5108e) (w 0x1ab401885bd09a2 0x197c002801d0d8e 0x5c02580630006 0x66401e807e800f)) (q (w 0x391c39f81dd10f2 0xc3168005067a 0xc32f82ab095a 0x76027887f003e) (w 0x7e0f880370065 0xf241f580151399 0x17a41c183a70316 0x12b431586330bce))) (q (q (w 0xb844ac8e50802b 0xcf47a8801503ba 0x1c00588770bfa 0xe0400883650c0e) (w 0x1403185c5080a 0x184001801709a2 0xaa003c01d0b7a 0x179c2f483a70352)) (q (w 0x1140d4801e8023 0x22c11a81e0802b 0x241c0be8011002a 0x9453e804b000e) (w 0x18c2e284050702 0x5c37684d1000a 0x16f403080030cbe 0x62c4da4007803a))))) (q (q (q (q (w 0x7ac02b808b04da 0x101400386c70c52 0x134453e85c500c2 0x14031801d0b7a) (w 0x5c37680030cbe 0xc302887e800f 0xfc41e4011800e 0x2f1467d87ec802b)) (q (w 0x291409c80190326 0x54c43c80cf00de 0x142ff8e6d06c2 0x95c19e80170016) (w 0x4b400380150006 0x34b41cc40158022 0x33c32e800100ce 0x52c282869704ee))) (q (q (w 0x2343df87c71e8a 0x39ec1b08303005e 0x2b9431a85691cda 0x17fc5a387231226) (w 0x12b4376865f0d4e 0x95c19e86c7002e 0x543568007196a 0x4b400840018006)) (q (w 0x2400b40018002 0x2644180078002 0x18142e740118096 0x32c0044005800a) (w 0x1465986ad196a 0x400380030022 0x12c000c883001e 0x42698016800b)))) (q (q (q (w 0x21dc0248052800f 0x21ec00684e9109a 0x14001800b10fa 0xe00380010052) (w 0x13a400180070059 0x40148005002e 0xe009800190ea 0x1641e80430001)) (q (w 0x81a003c0010042 0xc6c5e984790a66 0x9a004c0030e76 0x2463386ff06a6) (w 0x1db401c87af0f0e 0x1ab40588bb514fe 0x148418bd10f02 0xc00080230036))) (q (q (w 0x400180590cea 0x17fc37f80088017 0x1ebc01c800b04ae 0x2ed453f87870eda) (w 0x143c08bd12106 0xc000801b0046 0xd44418007001e 0x2)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h10 h15 h28 h32 h44 h58 h59 h64 h79 h92 h108 h114 h116 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u130 := (R Z3330 u207 207)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1084 21),(R u101 Z1934 101),Z2666⟩,⟨⟨Z184,(R (R Z3977 u15 15) u79 79),Z184,Z184⟩,(R u121 Z1274 121),(R u121 Z2093 121),(R Z2907 u116 116)⟩,⟨⟨(R Z538 u15 15),Z4162,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u32 Z1503 32),(R u37 Z2281 37),Z3252⟩,⟨(R u114 Z925 114),(R Z1760 u97 97),Z2411,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3896,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u37 Z1973 37),(R u114 Z2796 114)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4038,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1331,Z2152,(R u121 Z2943 121)⟩,⟨(R u108 (R u92 Z611 92) 108),Z1533,Z2335,Z3307⟩,⟨(R Z959 u17 17),Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3608⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1180,Z2022,(R Z2830 u53 53)⟩,⟨⟨(R u65 Z434 65),Z4063,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1422 92),(R u108 Z2201 108),(R u121 Z3144 121)⟩,⟨Z714,Z1566,Z2353,Z3328⟩,⟨Z992,Z1825,(R u114 Z2586 114),Z3661⟩⟩,⟨⟨⟨Z152,Z3950,Z152,Z152⟩,Z1218,Z2049,Z2862⟩,⟨⟨Z502,Z4123,Z502,Z502⟩,(R u21 Z1452 21),(R u108 Z2262 108),Z3204⟩,⟨(R u32 Z796 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2375,Z3449⟩,⟨(R Z1038 u116 116),(R u37 Z1879 37),(R (R Z2619 u59 59) u179 179),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),Z2767⟩,⟨⟨Z191,Z4017,Z191,Z191⟩,Z1288,(R u121 Z2106 121),(R Z2911 u116 116)⟩,⟨⟨(R Z559 u79 79),Z4166,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u32 Z1511 32),(R u101 Z2304 101),(R Z3260 u123 123)⟩,⟨(R Z930 u81 81),Z1773,Z2420,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R Z2803 u117 117)⟩,⟨⟨Z395,Z4043,Z395,Z395⟩,Z1353,Z2161,(R u108 (R u92 Z3097 92) 108)⟩,⟨(R (R Z642 u5 5) u15 15),Z1545,Z2341,(R Z3315 u96 96)⟩,⟨Z969,Z1809,(R u108 Z2467 108),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1190 32),Z2028,Z2839⟩,⟨⟨(R u65 Z447 65),Z4105,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1429 92),(R u108 Z2250 108),Z3168⟩,⟨Z720,Z1597,Z2359,Z3357⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),(R (R u114 Z2592 114) u122 122),Z3668⟩⟩,⟨⟨⟨Z158,Z3957,Z158,Z158⟩,Z1227,Z2054,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z509,Z4130,Z509,Z509⟩,(R Z1470 u157 157),(R u108 Z2266 108),(R Z3209 u122 122)⟩,⟨Z816,Z1725,Z2382,Z3488⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1895 101),(R (R Z2642 u116 116) u123 123),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R u85 Z1108 85),Z1958,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z288,Z4024,Z288,Z288⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2122,(R u57 Z2926 57)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R u32 Z1515 32),(R u101 Z2317 101),Z3292⟩,⟨Z943,Z1784,(R Z2433 u79 79),Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u101 Z1997 101),Z2813⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2185,(R u57 Z3112 57)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1549 u96 96),Z2345,Z3319⟩,⟨Z980,(R Z1814 u97 97),(R u108 Z2474 108),Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1196 32),Z2033,Z2849⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,(R u92 Z1436 92),(R u108 Z2254 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z777,(R (R Z1604 u79 79) u96 96),Z2367,Z3425⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),Z2604,Z3694⟩⟩,⟨⟨⟨Z162,(R (R Z3963 u15 15) u79 79),Z162,Z162⟩,(R u57 Z1242 57),Z2058,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z520,Z4137,Z520,Z520⟩,(R u85 Z1484 85),(R u108 Z2270 108),Z3231⟩,⟨Z894,(R (R Z1735 u33 33) u50 50),Z2388,Z3496⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1907 37),Z2652,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1128,(R u37 Z1969 37),(R u114 Z2792 114)⟩,⟨⟨(R Z298 u69 69),Z4031,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1322,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1519,Z2329,Z3298⟩,⟨Z954,(R Z1791 u33 33),Z2444,Z3560⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3917,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),Z2011,Z2823⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1369 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R (R Z692 u10 10) u142 142),(R u32 Z1557 32),Z2349,Z3323⟩,⟨(R Z985 u81 81),Z1819,Z2488,Z3644⟩⟩,⟨⟨⟨Z146,Z3943,Z146,Z146⟩,(R u32 Z1202 32),Z2043,(R Z2855 u117 117)⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,(R (R u92 Z1443 92) u96 96),(R u108 Z2258 108),Z3193⟩,⟨Z792,(R u32 Z1620 32),Z2371,Z3441⟩,⟨(R u92 Z1023 92),(R u108 Z1855 108),Z2613,Z3745⟩⟩,⟨⟨⟨Z174,(R (R Z3970 u15 15) u79 79),Z174,Z174⟩,(R Z1256 u17 17),(R u57 Z2074 57),Z2889⟩,⟨⟨Z532,Z4150,Z532,Z532⟩,(R u85 Z1493 85),(R u108 Z2274 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1754 114),(R Z2404 u15 15),Z3503⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),Z2656,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z2667⟩,⟨⟨Z185,(R (R Z3978 u15 15) u79 79),Z185,Z185⟩,(R u121 Z1277 121),(R u121 Z2096 121),(R Z2908 u116 116)⟩,⟨⟨Z548,Z4163,Z548,Z548⟩,(R u32 Z1504 32),(R u37 Z2284 37),Z3257⟩,⟨(R u114 Z927 114),Z1765,Z2413,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3897 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u114 Z2797 114)⟩,⟨⟨Z371,Z4039,Z371,Z371⟩,(R Z1339 u122 122),(R u108 Z2154 108),(R u121 Z2944 121)⟩,⟨Z618,Z1536,Z2336,(R Z3312 u96 96)⟩,⟨(R Z960 u17 17),Z1800,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3924,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,Z2023,(R Z2832 u53 53)⟩,⟨⟨(R u65 Z440 65),Z4064,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1423 92),(R u108 Z2205 108),(R u121 Z3150 121)⟩,⟨Z715,Z1571,Z2354,Z3351⟩,⟨Z993,Z1830,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3663⟩⟩,⟨⟨⟨Z155,Z3951,Z155,Z155⟩,Z1220,Z2050,Z2863⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,(R u21 Z1456 21),(R u108 Z2263 108),(R Z3205 u122 122)⟩,⟨(R u32 Z797 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2376,Z3470⟩,⟨(R u21 Z1044 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2636,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1105 85),(R u101 Z1940 101),Z2768⟩,⟨⟨(R Z270 u5 5),Z4018,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1293,(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨(R Z560 u79 79),Z4167,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u32 Z1512 32),(R u101 Z2307 101),(R Z3262 u123 123)⟩,⟨Z936,Z1774,Z2425,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3906,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z2806⟩,⟨⟨Z400,Z4046,Z400,Z400⟩,Z1355,(R Z2168 u122 122),Z3105⟩,⟨(R (R Z644 u5 5) u15 15),Z1546,Z2342,(R Z3316 u96 96)⟩,⟨Z971,Z1810,(R u108 Z2468 108),Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1191 32),Z2029,Z2840⟩,⟨⟨(R u65 Z449 65),Z4107,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1430 92),(R u108 Z2251 108),Z3178⟩,⟨Z721,(R (R Z1600 u79 79) u96 96),Z2361,Z3359⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1841 u164 164),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3670⟩⟩,⟨⟨⟨Z159,Z3958,Z159,Z159⟩,(R Z1230 u96 96),Z2055,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,(R u85 Z1475 85),(R u108 Z2267 108),(R Z3210 u122 122)⟩,⟨Z818,Z1727,Z2383,Z3489⟩,⟨(R u85 Z1060 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2644 u116 116) u123 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z291,Z4025,Z291,Z291⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u32 Z1516 32),(R u101 Z2320 101),Z3293⟩,⟨Z944,Z1785,Z2435,Z3551⟩⟩,⟨⟨⟨Z87,Z3911,Z87,Z87⟩,(R u85 Z1158 85),(R u101 Z1998 101),Z2814⟩,⟨⟨Z404,Z4053,Z404,Z404⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2188,(R u57 Z3117 57)⟩,⟨Z671,(R Z1552 u96 96),Z2346,Z3320⟩,⟨Z981,(R Z1815 u97 97),(R u108 Z2478 108),Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1197 32),Z2034,Z2850⟩,⟨⟨Z491,Z4113,Z491,Z491⟩,(R u92 Z1440 92),(R u108 Z2255 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u32 Z789 32),(R u32 Z1608 32),Z2368,Z3427⟩,⟨Z1016,Z1845,Z2606,Z3703⟩⟩,⟨⟨⟨Z163,(R (R Z3964 u15 15) u79 79),Z163,Z163⟩,(R u57 Z1245 57),Z2064,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z521,Z4138,Z521,Z521⟩,(R u85 Z1487 85),(R u108 Z2271 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z897,(R (R Z1737 u33 33) u50 50),Z2390,Z3498⟩,⟨Z1076,(R u37 Z1908 37),Z2653,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3870,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u37 Z1970 37),Z2793⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,(R u92 Z1325 92),(R u108 Z2144 108),(R u121 Z2940 121)⟩,⟨(R u108 (R u92 Z601 92) 108),Z1520,Z2330,Z3301⟩,⟨Z955,Z1796,Z2450,Z3561⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3918,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2016,Z2824⟩,⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1372 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R (R Z696 u10 10) u142 142),(R u32 Z1558 32),Z2350,Z3325⟩,⟨(R Z988 u81 81),Z1821,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3645⟩⟩,⟨⟨⟨Z149,Z3944,Z149,Z149⟩,Z1205,Z2045,(R Z2856 u117 117)⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,(R (R u92 Z1445 92) u96 96),(R u108 Z2259 108),Z3198⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2372,Z3445⟩,⟨(R u92 Z1026 92),(R Z1867 u116 116),(R (R Z2615 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z177,(R (R Z3971 u15 15) u79 79),Z177,Z177⟩,(R u121 Z1265 121),(R u57 Z2076 57),Z2895⟩,⟨⟨(R Z533 u15 15),Z4151,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1496,(R u108 Z2275 108),Z3245⟩,⟨Z920,(R u114 Z1755 114),(R Z2406 u15 15),Z3505⟩,⟨(R u21 Z1081 21),(R Z1931 u166 166),Z2657,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R Z2670 u50 50)⟩,⟨⟨Z186,(R (R Z3979 u15 15) u79 79),Z186,Z186⟩,(R u121 Z1280 121),(R u121 Z2100 121),Z2909⟩,⟨⟨Z554,Z4164,Z554,Z554⟩,Z1506,(R u37 Z2287 37),(R Z3258 u123 123)⟩,⟨(R u114 Z928 114),Z1770,Z2414,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R Z1983 u167 167),(R u114 Z2798 114)⟩,⟨⟨Z372,Z4040,Z372,Z372⟩,Z1341,(R u108 Z2156 108),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R Z639 u5 5) u15 15),Z1543,Z2339,(R Z3313 u96 96)⟩,⟨(R Z962 u17 17),Z1801,(R u108 Z2462 108),Z3611⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3928,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1187 32),Z2025,Z2837⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1424 92),Z2211,(R Z3155 u117 117)⟩,⟨Z718,(R Z1579 u15 15),Z2355,Z3352⟩,⟨Z995,Z1831,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3665⟩⟩,⟨⟨⟨Z156,Z3952,Z156,Z156⟩,Z1221,Z2051,Z2869⟩,⟨⟨Z504,Z4126,Z504,Z504⟩,(R u21 Z1458 21),(R u108 Z2264 108),(R Z3206 u122 122)⟩,⟨(R Z799 u15 15),Z1712,Z2377,Z3473⟩,⟨(R u21 Z1046 21),(R u101 Z1889 101),Z2639,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z2769⟩,⟨⟨Z284,Z4022,Z284,Z284⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2112 u97 97),(R u57 Z2924 57)⟩,⟨Z565,(R u32 Z1513 32),(R u101 Z2311 101),(R Z3263 u123 123)⟩,⟨Z941,Z1775,(R Z2430 u79 79),Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R u101 Z1995 101),Z2811⟩,⟨⟨Z401,Z4047,Z401,Z401⟩,Z1358,Z2170,(R u57 Z3106 57)⟩,⟨Z651,(R Z1547 u96 96),Z2343,Z3317⟩,⟨Z972,Z1811,(R u108 Z2472 108),Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1193 32),Z2030,Z2841⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1434 92),(R u108 Z2252 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z722,(R (R Z1602 u79 79) u96 96),Z2362,Z3375⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2594,Z3689⟩⟩,⟨⟨⟨Z160,Z3959,Z160,Z160⟩,Z1235,Z2056,(R Z2882 u184 184)⟩,⟨⟨Z515,Z4132,Z515,Z515⟩,(R u85 Z1481 85),(R u108 Z2268 108),Z3211⟩,⟨Z821,Z1730,Z2385,Z3491⟩,⟨(R u85 Z1062 85),Z1905,(R (R Z2645 u116 116) u123 123),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3865,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u114 Z2790 114)⟩,⟨⟨Z293,Z4027,Z293,Z293⟩,(R u92 Z1315 92),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1517,(R u101 Z2322 101),Z3295⟩,⟨Z945,(R Z1787 u33 33),Z2437,Z3557⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R u85 Z1159 85),(R u101 Z2000 101),Z2815⟩,⟨⟨Z405,Z4054,Z405,Z405⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z681,Z1553,Z2347,Z3321⟩,⟨Z982,(R Z1817 u97 97),(R u108 Z2479 108),Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1199 32),Z2035,Z2851⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,(R (R u92 Z1441 92) u96 96),(R u108 Z2256 108),Z3186⟩,⟨Z790,(R u32 Z1609 32),Z2369,Z3428⟩,⟨(R u92 Z1017 92),(R u108 Z1846 108),Z2607,Z3742⟩⟩,⟨⟨⟨Z164,(R (R Z3965 u15 15) u79 79),Z164,Z164⟩,(R u57 Z1248 57),(R u57 Z2067 57),Z2887⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,(R u85 Z1488 85),(R u108 Z2272 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z900,(R u114 Z1750 114),Z2394,Z3500⟩,⟨(R u21 Z1077 21),(R u37 Z1910 37),Z2654,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3871,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u21 Z1130 21),(R u37 Z1971 37),Z2794⟩,⟨⟨Z333,Z4033,Z333,Z333⟩,(R u92 Z1326 92),(R u108 Z2145 108),(R u121 Z2941 121)⟩,⟨(R u108 (R u92 Z607 92) 108),Z1525,Z2332,Z3302⟩,⟨Z956,Z1797,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3602⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3919 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),Z2017,Z2826⟩,⟨⟨(R u1 Z421 1),Z4061,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1375 92),(R u108 Z2197 108),(R u121 Z3138 121)⟩,⟨Z702,(R u32 Z1560 32),Z2351,Z3326⟩,⟨Z989,Z1822,(R u121 (R u114 Z2516 114) 121),Z3649⟩⟩,⟨⟨⟨Z150,Z3945,Z150,Z150⟩,Z1214,Z2046,(R Z2858 u117 117)⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,(R (R u92 Z1446 92) u96 96),(R u108 Z2260 108),Z3199⟩,⟨(R u32 Z794 32),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2373,Z3446⟩,⟨Z1027,(R u37 Z1873 37),(R (R Z2616 u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨Z178,(R (R Z3972 u15 15) u79 79),Z178,Z178⟩,(R u121 Z1268 121),(R u57 Z2080 57),Z2899⟩,⟨⟨(R Z534 u15 15),Z4152,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1500,Z2276,Z3246⟩,⟨(R u114 Z922 114),(R u114 Z1757 114),(R Z2408 u15 15),Z3506⟩,⟨(R u21 Z1082 21),(R u101 Z1932 101),Z2664,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3817,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1103 85),(R u101 Z1938 101),Z2753⟩,⟨⟨Z187,(R (R Z3980 u15 15) u79 79),Z187,Z187⟩,(R Z1282 u81 81),(R u121 Z2102 121),(R Z2910 u116 116)⟩,⟨⟨Z558,Z4165,Z558,Z558⟩,Z1507,(R Z2299 u173 173),(R Z3259 u123 123)⟩,⟨(R u114 Z929 114),Z1771,Z2416,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3901,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z2799⟩,⟨⟨(R Z378 u136 136),Z4041,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1352,(R u108 Z2158 108),Z3052⟩,⟨(R (R Z640 u5 5) u15 15),Z1544,Z2340,(R Z3314 u96 96)⟩,⟨Z967,Z1808,(R u108 Z2466 108),Z3612⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,Z2026,Z2838⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1428 92),(R Z2222 u123 123),Z3158⟩,⟨Z719,Z1592,Z2358,Z3353⟩,⟨Z1001,Z1834,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3666⟩⟩,⟨⟨⟨Z157,Z3954,Z157,Z157⟩,Z1224,Z2052,Z2875⟩,⟨⟨Z505,Z4129,Z505,Z505⟩,(R u21 Z1461 21),(R u108 Z2265 108),(R Z3207 u122 122)⟩,⟨Z814,Z1723,Z2380,Z3475⟩,⟨(R u21 Z1050 21),(R u101 Z1891 101),(R (R Z2641 u116 116) u123 123),Z3755⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3824,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1107 85),Z1957,(R (R Z2775 u50 50) u53 53)⟩,⟨⟨Z287,Z4023,Z287,Z287⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2117,(R u57 Z2925 57)⟩,⟨Z570,(R u32 Z1514 32),(R u101 Z2313 101),Z3291⟩,⟨Z942,Z1782,(R Z2431 u79 79),Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3908,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u101 Z1996 101),Z2812⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2181,(R u57 Z3111 57)⟩,⟨Z654,(R Z1548 u96 96),Z2344,Z3318⟩,⟨Z979,(R Z1813 u97 97),(R u108 Z2473 108),Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1195,Z2031,Z2842⟩,⟨⟨Z455,Z4111,Z455,Z455⟩,(R u92 Z1435 92),(R u108 Z2253 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z723,(R (R Z1603 u79 79) u96 96),Z2365,Z3424⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2600,Z3690⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,(R u57 Z1239 57),Z2057,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z516,Z4134,Z516,Z516⟩,(R u85 Z1482 85),(R u108 Z2269 108),Z3227⟩,⟨Z883,(R (R Z1733 u33 33) u50 50),Z2387,Z3495⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R Z2646 u123 123),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u114 Z2791 114)⟩,⟨⟨(R Z296 u69 69),Z4030,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1316 92),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1518,Z2325,Z3296⟩,⟨Z946,(R Z1788 u33 33),Z2439,Z3559⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3916,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),Z2009,Z2816⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R u92 Z1368 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨Z687,(R u32 Z1554 32),Z2348,Z3322⟩,⟨(R Z983 u81 81),Z1818,Z2485,Z3642⟩⟩,⟨⟨⟨Z141,(R (R Z3940 u15 15) u79 79),Z141,Z141⟩,(R u32 Z1200 32),Z2036,Z2852⟩,⟨⟨Z495,Z4115,Z495,Z495⟩,(R (R u92 Z1442 92) u96 96),(R u108 Z2257 108),Z3192⟩,⟨(R u32 Z791 32),(R u32 Z1614 32),Z2370,Z3430⟩,⟨(R u92 Z1020 92),(R u108 Z1849 108),Z2610,Z3743⟩⟩,⟨⟨⟨Z173,(R (R Z3969 u15 15) u79 79),Z173,Z173⟩,(R u57 Z1251 57),(R u57 Z2070 57),Z2888⟩,⟨⟨Z528,Z4140,Z528,Z528⟩,(R u85 Z1490 85),(R u108 Z2273 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1752 114),Z2399,Z3501⟩,⟨(R u21 Z1078 21),(R u37 Z1911 37),Z2655,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3895,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u37 Z1972 37),Z2795⟩,⟨⟨Z336,Z4034,Z336,Z336⟩,(R u92 Z1328 92),(R u108 Z2147 108),(R u121 Z2942 121)⟩,⟨(R u108 (R u92 Z610 92) 108),Z1532,Z2333,Z3304⟩,⟨(R Z957 u17 17),Z1798,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3606⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),Z2019,(R Z2829 u53 53)⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4062,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R Z1393 u123 123),(R u108 Z2198 108),(R u121 Z3143 121)⟩,⟨Z711,(R u32 Z1562 32),Z2352,Z3327⟩,⟨Z990,Z1824,(R u114 Z2574 114),Z3651⟩⟩,⟨⟨⟨Z151,Z3949,Z151,Z151⟩,Z1215,Z2047,Z2859⟩,⟨⟨Z501,Z4122,Z501,Z501⟩,(R u21 Z1449 21),(R u108 Z2261 108),Z3200⟩,⟨Z795,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2374,Z3447⟩,⟨(R u92 Z1029 92),(R u37 Z1875 37),(R (R Z2618 u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨Z183,(R (R Z3974 u15 15) u79 79),Z183,Z183⟩,(R u121 Z1271 121),(R Z2086 u33 33),(R Z2906 u116 116)⟩,⟨⟨(R Z537 u15 15),Z4153,(R Z537 u15 15),(R Z537 u15 15)⟩,(R u32 Z1501 32),(R u37 Z2278 37),Z3251⟩,⟨(R u114 Z924 114),(R u114 Z1758 114),Z2409,Z3517⟩,⟨(R u21 Z1083 21),(R u101 Z1933 101),Z2665,Z3811⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
