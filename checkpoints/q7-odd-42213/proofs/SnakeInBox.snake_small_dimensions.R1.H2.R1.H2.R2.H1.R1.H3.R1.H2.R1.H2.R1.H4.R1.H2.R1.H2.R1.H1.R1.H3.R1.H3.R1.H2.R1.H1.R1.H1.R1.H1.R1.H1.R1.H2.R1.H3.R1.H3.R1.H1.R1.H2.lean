import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064508) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 14832738501) (lf 62129789829200)) (node (lf 756688309946753158) (lf 11879702671) (lf 51132995510293) (lf 69827176415294)) (node (lf 99516071190661) (lf 101717107957927) (lf 139103322218715) (lf 3211559)) (node (lf 10403094669) (lf 140200551866551) (lf 1892579) (lf 3178861))) (node (node (node (lf 9463472261) (lf 131956831289446) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 4058707078566841466894) (lf 2056403)) (node (lf 13892722831) (lf 11215841098488869093392) (lf 51682885648454) (lf 141304358904033)) (node (lf 10256777027746147745798) (lf 136901614280857) (lf 53332690034775) (lf 3326257)) (node (lf 14966546583) (lf 14295801989) (lf 15503777959) (lf 83572547584016))) (node (node (lf 4765048839) (lf 483375) (lf 7583965261) (lf 8255135803)) (node (lf 1204243) (lf 11289668611578937106450) (lf 123709622493337) (lf 3293443)) (node (lf 14429642887) (lf 12819341499) (lf 140202833862863) (lf 3227973)) (node (lf 15100813465) (lf 126458200178887) (lf 16980517101) (lf 131951596797976))) (node (node (lf 1140924421) (lf 12684992653) (lf 5839167571) (lf 68726725247036)) (node (lf 29138736029701) (lf 103916265447589) (lf 16846151899) (lf 3244315)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 53332622934096) (lf 3277139)) (node (lf 12148088997) (lf 1695949) (lf 13503521126143398363182) (lf 139650057355316)))) (node (node (node (node (lf 1106053) (lf 126458065109076) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 15906480269) (lf 62129655382064)) (node (lf 11611021453) (lf 16040452263) (lf 50583239688212) (lf 140204578824415)) (node (lf 14295408773) (lf 855785096552530070) (lf 16980353243) (lf 3326247)) (node (lf 14832607387) (lf 17114325175) (lf 15906414757) (lf 3162479))) (node (node (node (lf 10000375941) (lf 139654083887216) (lf 10000375941) (lf 10000375941)) (lf 22542538801160) (lf 14027448463) (lf 1728691)) (node (lf 927837190414786694) (lf 132503030849681) (lf 999917878962176198) (lf 141303956250849)) (node (lf 100615582834835) (lf 1116994424628740248) (lf 69825498701903) (lf 3244349)) (node (lf 999903581619568782) (lf 6912860231) (lf 2040039) (lf 123154966773776))) (node (node (lf 11208351879) (lf 12483674284) (lf 6510223377) (lf 16980598971)) (node (lf 5570224147) (lf 12550856883) (lf 1117012018962530456) (lf 3178761)) (node (lf 1253401) (lf 16845889723) (lf 14967070935) (lf 3211591)) (node (lf 15100813457) (lf 4765294601) (lf 16980484269) (lf 100066832859176))) (node (node (lf 22541666230281) (lf 1433647) (lf 5839151123) (lf 141304224522429)) (node (lf 10182836929063844724740) (lf 828761849185206420) (lf 1810525) (lf 3211553)) (node (lf 155037179535378) (lf 16980091061) (lf 141302345490649) (lf 3293533)) (node (lf 12148056197) (lf 1679437) (lf 140203907735759) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 6376005711) (lf 1007715)) (node (lf 13758472325) (lf 8781505959783715618958) (lf 972894631594852500) (lf 1153061709118554302)) (node (lf 30238247673875) (lf 101717107974313) (lf 139103322218701) (lf 3260715)) (node (lf 990895282853200020) (lf 5704884293) (lf 61029808365607) (lf 3285391))) (node (node (lf 13221666949) (lf 101716705222821) (lf 16040845519) (lf 17249018041)) (node (lf 2951695233922430500872) (lf 132503030800529) (lf 999917328870719638) (lf 1157563659344281824)) (node (lf 14429659287) (lf 4228358203) (lf 12913288357932669026382) (lf 3211583)) (node (lf 53328528744465) (lf 6912794631) (lf 1974441) (lf 139647641436176))) (node (node (lf 13356032135) (lf 7315267629) (lf 132506252353743) (lf 1144052860663316666)) (node (lf 12013707411) (lf 33538661834773) (lf 6376104027) (lf 3277077)) (node (lf 18143619751945) (lf 1548349) (lf 17114587351) (lf 3162443)) (node (lf 24741763391493) (lf 43985163288584) (lf 1957999) (lf 138549740404776))) (node (node (lf 79790579942186610048679940) (lf 4228243495) (lf 14295916691) (lf 1139548160517701820)) (node (lf 99516071190675) (lf 34638307680295) (lf 53332555767885) (lf 3326241)) (node (lf 1794203) (lf 69823216705591) (lf 9445746397716005191888) (lf 3293535)) (node (lf 25841275035655) (lf 6241755205) (lf 131407143362735) (lf 138550679928886)))) (node (node (node (node (lf 4630618117) (lf 126458870415456) (lf 4630618117) (lf 4630618117)) (lf 127005875298439) (lf 5302181903) (lf 811059)) (node (lf 9731956871) (lf 62125695688721) (lf 52232641470535) (lf 141304359002361)) (node (lf 47832447000599) (lf 136901614297257) (lf 14832804045) (lf 3211569)) (node (lf 14966595735) (lf 1459212463857246212) (lf 60480052543526) (lf 3187075))) (node (node (lf 2617319431) (lf 12416524425) (lf 6510223439) (lf 8389615707)) (node (lf 7674638247921714299016) (lf 3959857203) (lf 136904298930391) (lf 3219847)) (node (lf 12282159251) (lf 4228341811) (lf 15101321435) (lf 3326271)) (node (lf 1319065) (lf 127008023109831) (lf 68727060930637) (lf 1245208))) (node (node (lf 1140924423) (lf 3984766962290204639244) (lf 123709085556881) (lf 68726792364093)) (node (lf 1220629) (lf 32988906012692) (lf 6376087635) (lf 3227927)) (node (lf 17593863929864) (lf 1423205656064114740) (lf 53332690051153) (lf 3293515)) (node (lf 1315079681447600132) (lf 647245) (lf 69826572574799) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 7449600047) (lf 981902380739747986) (lf 69827243532351)) (node (lf 117110136283283) (lf 34088551858214) (lf 12839366271999406669900) (lf 3260709)) (node (lf 14698373275) (lf 1432213954964701230) (lf 9445746397715736690848) (lf 3195235)) (node (lf 56627600613383) (lf 14027432133) (lf 1974385) (lf 1835104))))) (node (node (node (node (node (lf 155653) (lf 2080894) (lf 155653) (lf 155653)) (lf 10846928735012546469894) (lf 15906480325) (lf 62129789829168)) (node (lf 756688309946753156) (lf 16040468655) (lf 50583239802948) (lf 69826371108926)) (node (lf 117108257235077) (lf 105015777091751) (lf 15101305051) (lf 3227943)) (node (lf 12684845205) (lf 17114325179) (lf 1941701) (lf 3244397))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 26940786663433) (lf 14027448519) (lf 2056371)) (node (lf 11745222791) (lf 11216124826914795126800) (lf 51682885648406) (lf 141304224751857)) (node (lf 10256777044238889312262) (lf 136901614182553) (lf 69825498701915) (lf 3277107)) (node (lf 855771900466610318) (lf 116561924366468) (lf 131407143297191) (lf 100065222246416))) (node (node (lf 10134560903) (lf 163831125229612) (lf 5436448785) (lf 13946306041455445753914)) (node (lf 1543675923) (lf 12282405043) (lf 136903762026649) (lf 3318163)) (node (lf 14429905047) (lf 12685107355) (lf 15101321423) (lf 3293509)) (node (lf 15100813457) (lf 117661570228358) (lf 139104396091597) (lf 138548666662936))) (node (node (lf 22541666164741) (lf 15906349229) (lf 6107603027) (lf 141304224768189)) (node (lf 46730922074117) (lf 101716973625493) (lf 14967070875) (lf 3277083)) (node (lf 7969822186296669536392) (lf 16980091067) (lf 53332622934048) (lf 3178845)) (node (lf 99517413499013) (lf 1794253) (lf 13503584177088541343790) (lf 1490998)))) (node (node (node (node (lf 1204357) (lf 131955623329876) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 8707854109071898083468) (lf 17248952557)) (node (lf 13758505101) (lf 12819226767) (lf 117112149942421) (lf 140204578824383)) (node (lf 14295670933) (lf 828762948696850582) (lf 123709890928845) (lf 3162411)) (node (lf 12684894357) (lf 17114325167) (lf 129757540286628) (lf 3211631))) (node (node (node (lf 11074117765) (lf 139654620758136) (lf 11074117765) (lf 11074117765)) (lf 26391030841352) (lf 14966972615) (lf 137454121795762)) (node (lf 1187857) (lf 97318390276241) (lf 999917878962176150) (lf 1157564759124410608)) (node (lf 118207768879251) (lf 1116994424628641944) (lf 69825364451415) (lf 3309885)) (node (lf 999903581619536014) (lf 5302181895) (lf 1892521) (lf 126453501706256))) (node (node (lf 13355835527) (lf 1417261) (lf 7583965201) (lf 17114816731)) (node (lf 3025491222364862709779) (lf 12282388627) (lf 1117015867454570648) (lf 3211529)) (node (lf 18143619768341) (lf 12550824091) (lf 17114587355) (lf 3227975)) (node (lf 123705863905425) (lf 5436399625) (lf 15906480301) (lf 1376296))) (node (node (lf 1677860873) (lf 3288719399) (lf 12470404365078758055954) (lf 1153060609606910172)) (node (lf 10182981044251920580612) (lf 846776247694688404) (lf 53332555817045) (lf 3244321)) (node (lf 155037179789339) (lf 16980091053) (lf 141302345474265) (lf 3342685)) (node (lf 810742502202318980) (lf 5436448837) (lf 140203907735727) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 100617059360903) (lf 7449747535) (lf 1007699)) (node (lf 13758734477) (lf 1450033) (lf 990909030104334484) (lf 1153061709118423230)) (node (lf 47830433718291) (lf 101717107974297) (lf 15101305037) (lf 3309867)) (node (lf 990895282853150860) (lf 5167947781) (lf 56631493189671) (lf 3309935))) (node (node (lf 7231862348606289805445) (lf 101716168319113) (lf 14966972559) (lf 140754200232120)) (node (lf 2951695242168969052172) (lf 1080961229026328744) (lf 123709622509781) (lf 3162371)) (node (lf 100615582834823) (lf 4094124083) (lf 12913288357382577635406) (lf 3244351)) (node (lf 158331889188880) (lf 56630687948871) (lf 2039977) (lf 92369177608216))) (node (node (lf 7305658333200028598407) (lf 4094009381) (lf 123709085573265) (lf 2072701)) (node (lf 10403111059) (lf 29140480991253) (lf 6241869907) (lf 3326229)) (node (lf 17593863946260) (lf 68723570860085) (lf 17114587343) (lf 3195211)) (node (lf 29139809902597) (lf 4698177544) (lf 69826572574823) (lf 139649252048936))) (node (node (lf 84122371432583) (lf 3154436111) (lf 14698602707) (lf 1153060608667254972)) (node (lf 117108257235091) (lf 34638307680279) (lf 68725987057749) (lf 3178789)) (node (lf 12550627475) (lf 69823216672815) (lf 8302034753247350751392) (lf 3318163)) (node (lf 56628003282983) (lf 7315497029) (lf 140203773255855) (lf 139650191573046)))) (node (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 7449862223) (lf 679987)) (node (lf 96216999387271) (lf 26941055115281) (lf 52232641470487) (lf 141304359002353)) (node (lf 47832446984211) (lf 136901614297241) (lf 16980353237) (lf 3244337)) (node (lf 14966841505) (lf 14295867589) (lf 56631426072614) (lf 3219847))) (node (node (lf 4764803079) (lf 6789194545579406164104) (lf 7583965263) (lf 8389615675)) (node (lf 7674638256168252850316) (lf 3557187603) (lf 123709622509721) (lf 3227907)) (node (lf 14429642899) (lf 4228341787) (lf 123710025162959) (lf 3350935)) (node (lf 1319057) (lf 118211393151111) (lf 68727060930605) (lf 117657945423896))) (node (node (lf 22541666164743) (lf 12685025453) (lf 132505178579089) (lf 68727664902236)) (node (lf 29138736029715) (lf 29140413874196) (lf 8255168603) (lf 3277079)) (node (lf 119309428007063) (lf 1423205656064114732) (lf 53332690051105) (lf 3342667)) (node (lf 99517413531813) (lf 745549) (lf 69826572574767) (lf 126455917625396))) (node (node (lf 92918464454789) (lf 4058562945784431820814) (lf 1744981) (lf 69826438225983)) (node (lf 10268876933) (lf 34088551858198) (lf 12839492374438441861196) (lf 3309861)) (node (lf 10805797013) (lf 1432213954964668462) (lf 9445746396616225063072) (lf 3228003)) (node (lf 30239724199943) (lf 14832771277) (lf 62129856946257) (lf 1884262))))) (node (node (node (node (node (lf 155655) (lf 117661971955796) (lf 155655) (lf 155655)) (lf 10847144907794660253702) (lf 13758931085) (lf 508967238280806448)) (node (lf 9731940485) (lf 12819226791) (lf 50583239802900) (lf 141304358887615)) (node (lf 117110136316053) (lf 105015777091735) (lf 139103053766869) (lf 3260711)) (node (lf 12684845197) (lf 12819292335) (lf 1941669) (lf 3309933))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 14966989007) (lf 1859795)) (node (lf 13892706439) (lf 97318524493969) (lf 47834259308566) (lf 141304224751841)) (node (lf 10256777044238822162438) (lf 833265998702641304) (lf 53332690001999) (lf 3309875)) (node (lf 999887088542466190) (lf 1630279) (lf 1071983720075411622) (lf 1179664))) (node (node (lf 11208302727) (lf 1433773) (lf 62128917192781) (lf 17114833147)) (node (lf 3422724115) (lf 12550840499) (lf 136904298930329) (lf 3326211)) (node (lf 118209782145159) (lf 16845873339) (lf 17114603743) (lf 3342661)) (node (lf 10805780625) (lf 126457663250566) (lf 139104396091565) (lf 139648178307096))) (node (node (lf 1677795333) (lf 15906218125) (lf 5704933395) (lf 139105067180253)) (node (lf 46732801155093) (lf 846777897163571364) (lf 16846119067) (lf 3326235)) (node (lf 7969822190145161576584) (lf 12685058221) (lf 53332622835744) (lf 3244381)) (node (lf 12148121765) (lf 1794255) (lf 13503584176538181550126) (lf 116560447045686)))) (node (node (node (node (lf 1204359) (lf 136353669906516) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 1695823) (lf 141303419347153)) (node (lf 112711552868493) (lf 16040583343) (lf 990910679573217476) (lf 140203773386943)) (node (lf 117110136283269) (lf 855785096552431766) (lf 139103322218709) (lf 3195179)) (node (lf 846764701211852940) (lf 1144019321196298414) (lf 1892455) (lf 3244399))) (node (node (node (lf 13221601413) (lf 139654889193596) (lf 13221601413) (lf 13221601413)) (lf 26391030824968) (lf 16040714439) (lf 2039929)) (node (lf 26940249612297) (lf 132503030833321) (lf 972895731106496662) (lf 1157564759124345056)) (node (lf 10268893319) (lf 1116994424494424216) (lf 69825364418639) (lf 3326269)) (node (lf 999903581216882830) (lf 6912925767) (lf 16175128745) (lf 131951059927056))) (node (node (lf 11208417415) (lf 3288703013) (lf 62128917192721) (lf 17114816699)) (node (lf 10134659219) (lf 12550824083) (lf 1117015867454554264) (lf 3244303)) (node (lf 13745439023113) (lf 16845856923) (lf 140202699579599) (lf 3293511)) (node (lf 1351717) (lf 5436383241) (lf 139104127393965) (lf 123156577386536))) (node (node (lf 2751602697) (lf 4228259887) (lf 14430150867) (lf 1153060609606910140)) (node (lf 10182981059645083369476) (lf 846777897163456660) (lf 68725987057755) (lf 3277089)) (node (lf 1269907) (lf 1135011022429913260) (lf 141302345441489) (lf 3211615)) (node (lf 1368103) (lf 6241787981) (lf 140203773452495) (lf 131953610063926)))) (node (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 6375989319) (lf 1007667)) (node (lf 918828891648401540) (lf 26941189333009) (lf 990910679573102740) (lf 1153061708313116862)) (node (lf 30238247673863) (lf 136901614297269) (lf 16980386013) (lf 3326251)) (node (lf 10805797015) (lf 5704818693) (lf 61029808136231) (lf 3342703))) (node (node (lf 1105927) (lf 11342749833) (lf 16040714383) (lf 2056315)) (node (lf 6493974569610265067656) (lf 1466419) (lf 136903762043093) (lf 3187075)) (node (lf 118207768879239) (lf 4094124059) (lf 123710025195735) (lf 3277119)) (node (lf 158336117121048) (lf 56630687883271) (lf 136355549855912) (lf 98966247473176))) (node (node (lf 1122313) (lf 7315234853) (lf 132505178595473) (lf 68727732019261)) (node (lf 12013723795) (lf 33538661720085) (lf 8255152219) (lf 3162391)) (node (lf 13745371906056) (lf 68723570810925) (lf 9371954918371161194702) (lf 3244363)) (node (lf 29140078338053) (lf 5369282568) (lf 62129856897103) (lf 100067638165556))) (node (node (lf 92918464454791) (lf 7449468967) (lf 14430134419) (lf 2089087)) (node (lf 12147925139) (lf 30239992635415) (lf 68725987057741) (lf 3195173)) (node (lf 14698111123) (lf 1432179320012849198) (lf 9445746397716005191840) (lf 3342687)) (node (lf 30239321546759) (lf 7315628109) (lf 1080995317645164718) (lf 1736788)))) (node (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 6375989263) (lf 67076786634802)) (node (lf 113809185431687) (lf 62125695672361) (lf 47834326425623) (lf 141304359002337)) (node (lf 47832446984199) (lf 101716973658265) (lf 16980353229) (lf 3260721)) (node (lf 10403111055) (lf 117111747289221) (lf 60480052314150) (lf 3309947))) (node (node (lf 2617434119) (lf 385069) (lf 62128917192783) (lf 8523833435)) (node (lf 7674638256168252850312) (lf 3959873587) (lf 136903762043033) (lf 3252619)) (node (lf 118209782145171) (lf 8254906427) (lf 140202833862871) (lf 3178821)) (node (lf 1843361) (lf 127007486173319) (lf 1639371844329504812) (lf 123155503644696))) (node (node (lf 1677795335) (lf 12684992677) (lf 1080987069898670284) (lf 68727664902204)) (node (lf 46730922074131) (lf 32988905898004) (lf 14967087323) (lf 3293463)) (node (lf 6789122479188201341064) (lf 1423205656064065580) (lf 53332689952801) (lf 3211601)) (node (lf 95119098552453) (lf 745551) (lf 69826438291535) (lf 131953475846196))) (node (node (lf 92919001325701) (lf 11879702695) (lf 51132995625029) (lf 69827176546398)) (node (lf 12147957909) (lf 30239925518358) (lf 12839492372788973043788) (lf 3326245)) (node (lf 12684894363) (lf 11732696719070832541742) (lf 1859683) (lf 3309923)) (node (lf 56628540203047) (lf 15906513101) (lf 62129856946225) (lf 1966192))))) (node (node (node (node (node (lf 141838207991812) (lf 123159530176596) (lf 141838207991812) (lf 141838207991812)) (lf 10847144912193109417990) (lf 15906611405) (lf 62129789599792)) (node (lf 95117487743109) (lf 11745419407) (lf 46734747664404) (lf 141304358756543)) (node (lf 12147925125) (lf 855785096552530086) (lf 14832853205) (lf 3309863)) (node (lf 14832328845) (lf 140200551833775) (lf 1613989) (lf 3342701))) (node (node (node (lf 13221568645) (lf 138554572243056) (lf 13221568645) (lf 13221568645)) (lf 26391030841380) (lf 16040730831) (lf 1859763)) (node (lf 13892968591) (lf 132503030849705) (lf 51682885550102) (lf 141304224686305)) (node (lf 10268893331) (lf 1116994424628740264) (lf 69825498701911) (lf 3178813)) (node (lf 999903581619568790) (lf 5839118407) (lf 1974503) (lf 117657408552976))) (node (node (lf 13355786375) (lf 1532079) (lf 7584096337) (lf 16980599003)) (node (lf 3422740499) (lf 12148170899) (lf 1117015867454570708) (lf 3350935)) (node (lf 7896026202252887867526) (lf 12819325083) (lf 140202699612375) (lf 3162439)) (node (lf 15100813465) (lf 5436399685) (lf 16980484301) (lf 98967321215016))) (node (node (lf 2751537157) (lf 8707709976289488437388) (lf 6107619411) (lf 141304224653501)) (node (lf 46732801122309) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3178785)) (node (lf 7969822190145161560200) (lf 139100905971885) (lf 53332488618016) (lf 3277149)) (node (lf 11611185285) (lf 14631420108) (lf 140203907735783) (lf 117659958689846)))) (node (node (node (node (lf 9798992004) (lf 138552693194836) (lf 9798992004) (lf 9798992004)) (lf 127005875314855) (lf 5436465223) (lf 9445818464107209818288)) (node (lf 11610988677) (lf 16040452239) (lf 990910679573217428) (lf 1153061709118554334)) (node (lf 1237015) (lf 855784546461073558) (lf 15101305045) (lf 3244331)) (node (lf 990879889287708812) (lf 1613893) (lf 61029808365639) (lf 3260783))) (node (node (lf 11074183301) (lf 12416524455) (lf 13893165199) (lf 17249018073)) (node (lf 44533509529617) (lf 132503030833297) (lf 999917878962077846) (lf 1157564758855909600)) (node (lf 12282175639) (lf 1531963) (lf 12913153249393756520526) (lf 3162431)) (node (lf 1318945) (lf 5839052807) (lf 2040049) (lf 138548129792016))) (node (node (lf 13355901063) (lf 4094042157) (lf 101553901350691461298487312) (lf 16846119099)) (node (lf 10403094675) (lf 1482805) (lf 1794139) (lf 3178773)) (node (lf 18143619768329) (lf 9224227824150620029082) (lf 14967038159) (lf 3342663)) (node (lf 29140078370853) (lf 5369282628) (lf 1135039063399170220) (lf 131952670539816))) (node (node (lf 2751668233) (lf 7449485359) (lf 14698586323) (lf 1153060609606779068)) (node (lf 10268876947) (lf 1499191) (lf 68725718605909) (lf 3293473)) (node (lf 1532059) (lf 1564735) (lf 141302345441441) (lf 3277151)) (node (lf 30239724216359) (lf 7315529805) (lf 140203773452463) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 7449731143) (lf 811091)) (node (lf 1216014783430647814) (lf 62125695688745) (lf 1761367) (lf 1148555359906676926)) (node (lf 47830433718279) (lf 101717107875993) (lf 139103053717709) (lf 3178801)) (node (lf 12819112087) (lf 46734412128261) (lf 60480052543558) (lf 3252619))) (node (node (lf 1543577607) (lf 12416589993) (lf 1712209) (lf 8523849851)) (node (lf 7674566190327676371080) (lf 3691421747) (lf 119311441764505) (lf 3195139)) (node (lf 118209782161559) (lf 8254890043) (lf 140202833862875) (lf 3309887)) (node (lf 158336117121040) (lf 12027736550504854511622) (lf 1941613) (lf 100065759117336))) (node (node (lf 22541129293831) (lf 7315365933) (lf 132506252353741) (lf 68727731888189)) (node (lf 7748434236364146507923) (lf 32988906012708) (lf 6241869851) (lf 3211543)) (node (lf 17593863946248) (lf 1423171021246464044) (lf 1843297) (lf 3260747)) (node (lf 1315075283132653572) (lf 5369266184) (lf 62129856897071) (lf 1474612))) (node (node (lf 92919001325703) (lf 4228243471) (lf 14698569875) (lf 69827243663455)) (node (lf 14295408787) (lf 34638307581975) (lf 68725718556749) (lf 3227941)) (node (lf 14698373275) (lf 1432213954964701238) (lf 9445746397716005126304) (lf 3162467)) (node (lf 56628540153895) (lf 6241755149) (lf 1144046262788145326) (lf 1753174)))) (node (node (node (node (lf 4630814725) (lf 139653010145376) (lf 4630814725) (lf 4630814725)) (lf 26940786663461) (lf 7449731087) (lf 2056419)) (node (lf 11745239183) (lf 62125695639569) (lf 52232641372183) (lf 141304358969569)) (node (lf 10256632912558071889926) (lf 136901614280873) (lf 1826911) (lf 3309873)) (node (lf 12819062935) (lf 13758931077) (lf 16040911015) (lf 3342715))) (node (node (lf 4764917767) (lf 483373) (lf 6510223437) (lf 8523833403)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 136904298930389) (lf 3260675)) (node (lf 12282159239) (lf 4501284810151336230938) (lf 15101321431) (lf 3195205)) (node (lf 10805780625) (lf 127008023044231) (lf 1639378441399271468) (lf 126454038577176))) (node (node (lf 2751537159) (lf 11611185293) (lf 1728595) (lf 68727664771132)) (node (lf 46732801122323) (lf 103916265447603) (lf 16846135515) (lf 3326231)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 53332555735073) (lf 3162451)) (node (lf 99517145063557) (lf 181425459019852) (lf 69826438291503) (lf 138550545711156))) (node (node (lf 92919001391241) (lf 12819243183) (lf 46734814781461) (lf 69827176546366)) (node (lf 14295441557) (lf 34088551759894) (lf 123709890978005) (lf 3162407)) (node (lf 14832378011) (lf 12819325111) (lf 23757373539) (lf 3342691)) (node (lf 56628003266567) (lf 14027432077) (lf 62129856716849) (lf 2031736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1282417c3ad0941 0x19c2418c3b30a4a 0x1e400748338a36 0x20de0728152906b) (w 0x41c0f1836505d9 0x20e6161830883c7 0x20ee08381df05d9 0x128a41ec6370d01)) (q (w 0x184c241483f88c2 0x184c34048418cb6 0x211607282d89087 0x15342544847856e) (w 0x166c30c82fc9093 0x21361d684a69097 0x90c1b981ef05f1 0x1af4379870f03ae))) (q (q (w 0x1c35986bb0d6a 0x214614780a8909f 0x19fa429c11902a5 0x78417548558ba6) (w 0x1a3a245c6290916 0x170433548578c42 0x55a42dc64710b3 0x185417d485d80d6)) (q (w 0x218630d84a290bf 0x123a431c0f7001d 0x219e33588658c42 0x19aa434c2b705f5) (w 0x1184242486b8c8a 0x21be09884aa90db 0x8ce175823305cd 0x21c6093812d001d)))) (q (q (q (w 0x1f2a382c7910e09 0x1fe2191c7ff0646 0x7040b248738d4a 0x21de18e87ca90eb) (w 0x200243cc105091d 0x21f6401887b8d32 0x200c3fe85c110d5 0x1e6c3a9487f9002)) (q (w 0x220e322866e9103 0x57a442c4610941 0xd9c33748878382 0x922444c69d0c8a) (w 0x7043fc488b8716 0xc32447c165111b 0xe2418448918712 0x1f2c2d987fe9127))) (q (q (w 0x1f2c18b87e2912b 0x1f8a44cc7b9112f 0x1ee244dc8031126 0x14fc25543238646) (w 0x227e309867c913b 0x21dc3dc48a18942 0x2296322866c9147 0x47a453c69d1105)) (q (w 0x6e40d148a98dae 0x22b636b81209157 0x9ce13b827305f1 0xb6a457c1b90349) (w 0x16dc33848b1856e 0x170433948b389d2 0x1b0e36186dc916b 0x1f5a36ec6230cd9))))) (q (q (q (q (w 0x1dcc3ac48b790ee 0x22e612183df0e26 0x228245dc0f9001d 0xc2220cc419083e) (w 0x1b1c38a441f86de 0x11b424747158486 0x22f6106830c9143 0x21ba45fc3690cdd)) (q (w 0x6e40af486f8aa2 0x1b663cb86d89183 0xf9a461c51b091d 0x1b7a462c5070a32) (w 0x5b400746df8d8e 0x23261b482e6918f 0x922465c2090619 0x14fc25743818702))) (q (q (w 0x233e31e8680919b 0x15c2468c6290615 0x14241f348d38a22 0x235e30d848691ab) (w 0x1a0a389c7130485 0x145445f48d98ba6 0x137420083e691b7 0x11dc0ba84e691bb)) (q (w 0x11de16188c882eb 0x22ea464c3a1001d 0x3cc00748bb821a 0x4c40d548df8206) (w 0x124446e848e91c3 0x197a46ec4ab11be 0xe6c24648df8c6e 0x3bc00748e387ce)))) (q (q (q (w 0x59a473c0fb11cb 0x138c2aa48e981f6 0x138e0d581a30856 0xb62475c64f0c55) (w 0x22043c548ed8c36 0x1282477c5e107be 0x13a42b048f18a4e 0x23d61b782f891e7)) (q (w 0x1a3a47bc2b705f1 0x1b43d048f98c8a 0x23ee3cb86ba8f43 0xe6247ec0070e1e) (w 0xf7c3a886b50e7a 0x24061b3824891ff 0xbb431486690925 0xd84480466985d2))) (q (q (w 0x1c47d87549203 0x1ae445448fb87be 0x3a35cc0070d6e 0xadc16b48a98272) (w 0x241616182e89207 0x139a483c46111e1 0x1424273490982e2 0xdac124490b82e2)) (q (w 0x147446a490d86c6 0x6941a3838c91ab 0x1b1c36243478356 0x1b1616380d6871b) (w 0x922363c5b70cb5 0xba4173837f04ba 0x3a487c2c31072 0xb24315491181ea)))))) (q (q (q (q (q (w 0x34e06981469227 0x196a48ac2c90491 0x111c2b049178c6e 0x246e30b84869233) (w 0xf9a48ec6470c55 0x111c2b2491f8b8e 0x248e22385669243 0xf52492c64d0491)) (q (w 0x24a60378927888e 0x464253492b874a 0x24be15b82fc925b 0x55a498c5271259) (w 0x11342b24933821e 0x1af435d8006926b 0xb6c30d84848d77 0x24de0d885668d7b))) (q (q (w 0x23aa49cc16f034d 0xfcc32d48eb88e6 0x1ad43c085bc9277 0xc2249ec3df0ea2) (w 0x250610a893f922a 0x3a4a1c2c305c9 0xb9c41d8945858e 0x252607288b0928f)) (q (w 0xf5247ec8fd0485 0x7a44a2494b80de 0x7944a1494585ce 0x24de2238936929b) (w 0xb6235ec0e50d79 0x1c3c121494f856e 0x254630c82f88e1f 0x254e24286130cb5)))) (q (q (q (w 0x5624aac06f07a5 0x1d541ef4957835e 0xd941af82488eab 0x256e309865e92b3) (w 0x188c175495d8906 0x152c484495f917e 0x235c16d49618c96 0x259612e82e692c7)) (q (w 0x99a4b3c0e505b5 0x2140c949698112 0x25b618a883892d7 0x120a4b7c6150d01) (w 0x1acc003497189e2 0x46425246b38d6a 0x25ce08784a68d6b 0x13cc4bac0e510d9))) (q (q (w 0x25e623086b492ef 0x25ee23086b50fc5 0xdd24bec11502ad 0x1d4c3cd897f8e62) (w 0x1914348498187be 0x261607081589307 0xf9a4c3c4e9091d 0x262e28b89898a0a)) (q (w 0xbf24c6c1e9001d 0x263e08c84a50c36 0x1a5a4c8c61b0949 0x5b40c849938712) (w 0x265e04480ba932b 0x266616c86150cbd 0x15924cdc2af0175 0xe8424a499d8892))))) (q (q (q (q (w 0x11c4165862a933f 0x3dc0b680d69343 0x34e06981aa9347 0x1f8c4d2c20f0f95) (w 0x26a619087d6934f 0x2d405e808b08b9 0x26b6097815c9357 0xf9a4d7c079016d)) (q (w 0x5c40c849b188e6 0x26d60b681a29367 0x6aa4dbc05507a9 0x11b425549b98372) (w 0xd341a5862a9377 0x16ec1aa865c8697 0x43c02a815c869b 0xf7c440876c937b))) (q (q (w 0x26ba299c5331103 0xd0c1b649af810a 0x270614380a8937f 0x159a4e1c4f31245) (w 0x13cc2b349c5889a 0x27260f482e8938f 0x8aa4e5c1cd05b9 0xe3c24a49cd80de)) (q (w 0x27462118572939f 0xc224e9c46d0921 0x165a4eac31b025e 0x276625289d78c2e) (w 0xf524edc4b90c65 0x29c0d449dd8896 0x278604f80bc93bf 0x64a4f1c5d30cf9)))) (q (q (q (w 0x17bc12449e58112 0x27a629d84a893cf 0x27ae23985350951 0x27b609e84750959) (w 0x1cfa4f7c5450d25 0x43c44d473f8f36 0x13c028830a9137 0x27ce12f819293e3)) (q (w 0x27d62ee85df1171 0x16724fbc6170b35 0x18442cb49f983ee 0x27f631b867c93f7) (w 0x15e24ffc4510af1 0x14ec2bc4a018a7e 0xe942d24a0388a2 0x582503c5d1140b))) (q (q (w 0x1252504c1650046 0x3f41764a0b89d2 0x283e22583d6941b 0x27c1484a1180da) (w 0x285610a83069427 0xd3a50bc9f70949 0x12cc4dd4a1982de 0x28760b781909437)) (q (w 0x19b250fc5b70b15 0x174c4044a218b82 0x4142484a239016 0x289e2e989fc944b) (w 0x2892514c38f07ad 0xe340034a2588da 0x28ae03683d6871b 0x1292516c2190615))))))) (q (q (q (q (q (q (w 0xeb42ce4a2f875a 0x28ce04f81aa9463 0xc1a1c0c3870701 0xe1c3488a358512) (w 0xa141854a378c8a 0xba2142c2c31072 0x14f4255496592ca 0x7b41b7830c9473)) (q (w 0x28f62e986029477 0x1fea51fc1cb0f49 0xa1c0d54a41875a 0x20e2521c385061a) (w 0x18d43384a458702 0xa144874a478b6e 0x29261d683d2921f 0x2402525c5d31461))) (q (q (w 0x2d251bc2c3146e 0x123a526c0450092 0xa7c3fe4a4f8a1a 0x582529c7a514a3) (w 0x160c3354a55825e 0x296631b867e94af 0x18d417d836f0d25 0x4bc4494a5b8c2a)) (q (w 0x187c2c54a5d8586 0x1a4a530c66b14bf 0x298e49282490706 0x2702428c43510a1) (w 0xc4c52e49c18092 0x289625b8a2494bb 0x226a4d7c1c5135d 0x14b420c489b8232)))) (q (q (q (w 0x299600488e68833 0x1a360c6c1000d 0x1afc00346b78d6e 0x1afe3858242800f) (w 0x90a385c70d0485 0x1c8c16042438e22 0xb0639282c08e1b 0xf7a388c75107bd)) (q (w 0x1d5c1ef47238ea6 0x1d463ac83de8e4b 0x11aa1efc75b07bd 0x1d7c23547538ec2) (w 0x1d5e3bd857e88d7 0x15fa3acc77f0afd 0x1df42bf475b8ef2 0x15fe3bb857e8ebf))) (q (q (w 0x190a3b0c79f0c85 0x1e6439746438f3a 0x1b563cc86d48e5f 0x1d1a37fc7990dfd) (w 0x1e643c447478f32 0x1afe3cc86be8eef 0x11aa388c7990e21 0x1e642bf446b8f32)) (q (w 0x1bd63cd86f48aff 0x1c2a35bc79b0d6d 0x1e6c391470b8f36 0x1d6e3cd875a8e47) (w 0x1c0a37bc7970ded 0x1e5c3a047038f2e 0x1d2e3cb874a8e83 0x1be23abc7970ead))))) (q (q (q (q (w 0x1e443c746f98f22 0x1c763c8871c8ef3 0x90a003c791000d 0x1e4439242438f22) (w 0x1bbe3b986ee8e4b 0x1d323a1c7730e85 0x1dcc3b4474d8ee6 0x1dc63b987708ed3)) (q (w 0x1d42360c7730d81 0x1cec39c47518ee6 0x1bf639d86fc8e73 0x1c22372c73b0dc9) (w 0x1cec36947098e76 0x1cb639d872c8da7 0x1c82378c73b0de1 0x250418647218e76))) (q (q (w 0x1dce30c82da8e77 0x4a60998129001d 0x1dee15d82b911f9 0x1df616e82d903a6) (w 0x1dfe29b854107cd 0xc223c4c2630cdd 0xebc35d478f8702 0x128c25384690f23)) (q (w 0x1e660ef82e88f2f 0x11442b8479b8586 0x3a3cfc5410f3b 0x299e43c894188e2) (w 0x29a614f80690459 0xbea535c38f0925 0xbc1724a6d856a 0x119423188fa94df)))) (q (q (q (w 0x29ce22383d694e3 0x23f246bc8d705b1 0x1a4a47ec1f303f2 0x44435d4a758c8a) (w 0x29e629188ce94ef 0x10f621e844507bd 0x22ce2b388b30c11 0x1a3a53dc2c51431)) (q (w 0x242a53ec5d10a3e 0x242e323854908e6 0xb1c23a813b01ad 0x293253fc0f502da) (w 0x1c36d4a4d8302 0xbaa541c1251503 0x29b606c814b14da 0x2a163a887850b7d))) (q (q (w 0x444543c2bf05f5 0x2a2e27584829513 0x2a3627585230ac5 0xdea547c55114e9) (w 0xf9a1bbc3770482 0x186c17d437b8a8e 0x2a4e00386d09523 0x166a54ac1bb0f49)) (q (w 0x42c2474a9783ee 0x101c3374a998a36 0x291e523867c9537 0x121254ec1f505f9) (w 0x16dc3004a9f89d2 0x2a8e04480b49543 0x11142b34aa58132 0x2aa620d8600954f)))))) (q (q (q (q (q (w 0x55a53bc11514ed 0x174c3004aab80de 0x2abe0fa83b6955b 0x2ac635f872706ad) (w 0x90c39a4ab3866e 0x2ade1988ab586f2 0x2ace3308ab30cb5 0x12ba55cc2bd0c39)) (q (w 0x18ec32f4abb8a9e 0x2afe36086fa957b 0x5040074ac183b2 0x9bc33f4ac38276) (w 0x9bc3414ac584da 0xb0c1954ac784da 0x1c5a564c2ed05d6 0x2b361518acb8d7e))) (q (q (w 0x2b3e15e837105f1 0x23e2509c3851425 0xe2453a4ad18d36 0x2b56144890095a7) (w 0xbfa56bc6190b35 0xbe256cc26d04d6 0x93c3304adb84da 0x2b7e3a1871e95bb)) (q (w 0x200a076ca9301d9 0xfc2cd4a938aa2 0x18c071815895c3 0x2b9620d859695c7) (w 0x20b2570c03d15c1 0xcf41bc4ae78aa2 0x2bae48082ea95d3 0x1aec3b380dd09f9)))) (q (q (q (w 0x19fa576c7550e4a 0x18fc3404aef86ea 0x2bce34d87fc95e3 0x124a57ac8011006) (w 0x16dc3354af788da 0x1594209867c95f3 0x10e41ea4afb8a52 0x2bfe06180ec95fb)) (q (w 0xf5a580c06f02b1 0x16c4be4b038892 0x2c1e00d8228960b 0x1ac256ec25115b9) (w 0x2c2634986970bce 0x20f2585c22105f9 0x42c2494b0d8a3e 0xdbc3404b0f88da))) (q (q (w 0x2c4e0a1830e9623 0x19fa58ac78d0bc1 0x17144524b178c7e 0x115405d4b1986ce) (w 0x1a6c4414b1b8142 0x43c0f6830e963b 0xfac1f78840963f 0x2c8e12b893c9643)) (q (w 0x2862592c5c504cd 0x18e432f4b278c92 0x2cae1b48ac89653 0xdf258cc69b1631) (w 0xe04349437d8e6a 0x2cbe23684b0965b 0x922598c4630905 0x1924338437f86fe))))) (q (q (q (q (w 0x2cd60fb82289667 0x120a59bc64707cd 0x174433e4b3988be 0x2cf61d284ae9677) (w 0x21405d4b3f821e 0x2d0e1c783d29683 0x2d1629485230ea1 0x2d1e29485230ea9)) (q (w 0x123a545c4631515 0xf9a5a4c46d096a 0x2d362a48b4b8a9e 0x22925a7c1431125) (w 0x17943014b518d32 0x2d5631182e896a7 0x12c25abc749076d 0xb9a5acc10f074a))) (q (q (w 0xa342fa4a6f94de 0x2a6e54d8b5096b7 0x3a5a8c10705d5 0x22c0c94b5d88ea) (w 0x170c28b886a96bf 0xaa404f80ba8b87 0x2d8e1c5869096c3 0xe1450a4b658bd6)) (q (w 0x2d9e04c80b4942b 0x1592581c06b1605 0x2da621c83cf082a 0x2b925b5c10b05d5) (w 0x1d0c3c24ae58752 0x29dc10082fc96db 0x2dbe389870f0d82 0x2dc6209840f0b2d)))) (q (q (q (w 0x2fc04c8085001d 0x1ec0074b73817a 0x61405d4b7580ea 0x2de6104830696ef) (w 0x184434b85d10b31 0xf125bdc65f0c6a 0x13fc1f34b7d885a 0x12f43194b7f8a16)) (q (w 0x26760d8899c9703 0x2a25c1c10f0619 0x2a60d381a50516 0x18ca5c2c6a50c65) (w 0x13145c24b878d3e 0x2e2e28684949713 0x58a5c6c4c5170d 0x12aa5c7c30b008a))) (q (q (w 0x1e40b34b91826e 0x4dc46884ac9727 0x2e5e28f8560972b 0xf125ccc38f143d) (w 0x12b45cdc4ab0856 0x4b40b24b9d88ea 0x165a5cfc073037e 0x59a5d0c5d50752)) (q (w 0x5825d1c1610086 0x214434b4ba58262 0x27dc41748518c46 0x43c18681ed13ef) (w 0x124a5d3c84d06de 0x18a43388ba98b12 0x19b25d5c2e70c46 0xeb44834bad8b0a)))))))) (q (q (q (q (q (q (q (w 0x3ec03c815c920f 0x28d61468a34975f 0x12b25d8c10d1391 0x7b41864bb388da) (w 0x2ede0728484976b 0x2ee608981170719 0x2eee3aa83df0f2e 0xe9c20cc4190841)) (q (w 0x1bdc3aa44218bb2 0x2efe1c7848c977b 0x24925e0c3ad07a9 0xe0434a8693146a) (w 0x2f1608389c89787 0x283a5e3c4b31141 0x14343394bc980d6 0x2f3603589dc9797))) (q (q (w 0x2eca5e7c3651299 0x41c4884bd1828a 0x6640d0818e9223 0x134426c84848333) (w 0x2f4e31b861c8343 0x2f562468031091d 0x6aa5ebc5eb0d29 0x21e25ecc695051e)) (q (w 0x70c2b948798982 0x2f760f082ec97b7 0x179c3474bdf863a 0x11b425b886e97c3) (w 0x274629d89d090df 0x2f8e2f485410d29 0x2f960af805507a5 0x1a525f3c5ed0b49)))) (q (q (q (w 0x191446d4be98a8a 0x2fb61d08b8a97d7 0x1a0a5f7c5c70ce1 0x10ac25645ff8bfe) (w 0x12d42554bf18956 0x2fd619082e697e7 0x57244ec4b91139 0x12425fbc1bf00fe)) (q (w 0x12525fcc48f0802 0x13c2554bfb8a16 0xeec2574bfd8952 0x12d45fe4bff8282) (w 0x5042584c0188da 0x30160de85749807 0x2e2a603c1e105d1 0x1a4a604c8670b06))) (q (q (w 0x57a605c68f16b6 0x6c449a4c0d81fe 0xeee1dd84b0926b 0x12dc607c0ff1185) (w 0x18843374c1188da 0x6e40968c0c9827 0x30563108bfc981b 0x296260bc12d02b9)) (q (w 0xad46034c198ba6 0x306e238848e980f 0x15ca60ec2650b9d 0x143c2474c1f8a86) (w 0x14dc32584e69843 0x109421386949847 0x309e0de8578984b 0x139a2e7c2630b9d))))) (q (q (q (q (w 0x11cc5fe44e78a06 0x30ae28f86829853 0x2fa616c0ff1691 0x22d2617c45b0116) (w 0xf142544c3186d2 0x30d627984829867 0x228608284b71141 0x30de23985490955)) (q (w 0x2e3a61cc4730955 0x71c0b04b8f8266 0x30f61c4830e9877 0x19aa61fc6a71169) (w 0x310632285c10d36 0x1232621c4c30c65 0x1a744354c458a1a 0x83c1854c478a1a))) (q (q (w 0x312e08282e89893 0x3136013803102c5 0x2e52627c13710e9 0xba25cac045008e) (w 0x7aa628c1e101e2 0xc441734c5384be 0xc440f0890498ab 0x316643082fc98af)) (q (w 0x24944ac838314f5 0xabc1548a7b8492 0x12ac1df8b5c98b7 0x11842524b5d895e) (w 0xfd426883de98bb 0xdc41b988b898bf 0x318e08c883e98c3 0x165c2cd82750405)))) (q (q (q (w 0x196c1f883ce98cb 0x1592633c5b90882 0x2cca634c3d5029e 0xe32599c249121a) (w 0x2572635c0df01ce 0x3e4362495d89e6 0x1a744f74c6d88e2 0xe044c14c6f8c42)) (q (w 0x46443082fa98e3 0xd061a0824890c3 0x31ce337866b04c6 0x197400d838d18bd) (w 0x31d616b865f05b2 0x8ea63bc12f0619 0xb62010c02b0042 0x4b4460477b8ef6))) (q (q (w 0x31e61aa865e9183 0x1ae263dc4c702c1 0xb7415b82bb003e 0x12ba63ec48105b2) (w 0x162a63fc1370976 0x79c1cf8c818b96 0x79e325892507ce 0x1bdc08e8a9d03ad)) (q (w 0x320e389870f0d82 0x17d2642c2550cc1 0xb5a643c28f086a 0x1292642c355190a) (w 0x322608e82fd0082 0x1e62645c527107d 0x25945224799821a 0x323629e8c7e948b)))))) (q (q (q (q (q (w 0x323e34b851f0945 0x56244fc89f0945 0x18a4174406980d2 0x324e2f389829923) (w 0xf3a64ac3510ce1 0x18842584c9787e6 0x12aa64dc6971933 0x147c4f14c9d8c42)) (q (w 0x18dc29389e2993f 0x18dc293867c9943 0x32960dc815c9947 0x1b12653c4f310d9) (w 0x1972654c47102da 0xf1c2b04cab8b7a 0x4cc03b815c995b 0x32c63538858995f))) (q (q (w 0x2e22553c4f1154d 0x146c3374cb38636 0x24b61d6892c996b 0x124a65bc3ad1251) (w 0x191465a4cb98c42 0x32ee28d88b4996b 0x187265ec4250af5 0xfb427e4cbf8c7a)) (q (w 0x330e09f81aa9983 0x331604d83850355 0x2bec207861311e1 0x28661648a18998f) (w 0x189c2538a07113d 0x149c1868307021e 0x33262798998940f 0x293a665c51d0cd5)))) (q (q (q (w 0x57a666c46d0966 0x102460e4ccf838a 0x2fce2368bf28813 0x1e6a60ec69b1925) (w 0x1a843cf479b8622 0x314618e8c508f3f 0x216a649c317195d 0x345ce485b8a0a)) (q (w 0x2a6e3228a9a801b 0x79a43fcaf510fd 0x6ec5b941e78c3e 0x1086296842096e7) (w 0x20604080090105 0x2a6a041c2c718a1 0x13dc5904a9b8d32 0x108621d84209643))) (q (q (w 0x2e7627584f107bd 0x2ea2618c5151861 0x19bc339895f0c42 0x2ea608583690a36) (w 0x1f8a3d0c06f0f41 0x1d6430e4c518286 0x46c179838d195f 0x128c41e83af075a)) (q (w 0x120c23083950942 0x16c11442f388c2 0x1a7447c4cd183f2 0x33560fb82fc99a7) (w 0xf52201c4030ce5 0x1bc0aa4cd7886e 0x129266dc11919b3 0x33761d684690226))))) (q (q (q (q (w 0xbe266fc4c90ae9 0x1662670c3310666 0x9bc136895192a2 0x33961d6859699c7) (w 0x12841e7845f14d5 0x339e08c815494d7 0x1672674c6450c55 0xebc2e984a5007a)) (q (w 0xf7c3a8838d0ebe 0x1212675c6170842 0x29744164ced8c2e 0x33be3ef87c30fe2) (w 0x33c6391876d0a61 0xbf2679c4730961 0x33de08d8cf5857e 0x33e627b893b0905))) (q (q (w 0x3a267dc2750bc9 0x31ea67ec6b30d9e 0x10441ea4c7b863a 0x76267fc3a7110a) (w 0x3745604d01849a 0x55412680e301ca 0x2b06037822b0452 0x1a5a5c9c1011725)) (q (w 0x279c2d24d038bde 0x32f665e857493cf 0x1582682c69911f1 0x47467e4d0789e6) (w 0x19c2684c1190236 0x14f42584d0b8a2a 0x115c28985769a1b 0x134c26c85609a1f)))) (q (q (q (w 0x9ac13a86069a23 0x181c1288a849a27 0x13643a94d158c02 0x31561618c548ea7) (w 0xd024efc38b13bd 0x63c0c8828b04c2 0x482145c1a7115e 0xd0617d82f9007a)) (q (w 0x1360268051095d 0x22be0218047095d 0x345e31e852b0cf9 0x19fa68cc1c30349) (w 0xe5c2434d1b90be 0x14ac29688b8872f 0x347e15c88449a3b 0x348622c845307cd))) (q (q (w 0x19aa691c69d15a5 0x18942494d258b92 0x15941f685629a4f 0x34ae21c88b89a53) (w 0x34b63df807f0f55 0x34be3e084c31015 0x34c636087070409 0x3304699c7250ecd)) (q (w 0xc2c10482489983 0x75a69ac6230c92 0x12e45c24abf957e 0x34de2238606970b) (w 0x34e621c83a7079d 0x34ee17e86190b31 0xdcc47b4d3d83ee 0x4f42554d3f83fa))))))) (q (q (q (q (q (q (w 0x10042014d4188ea 0x100e3138a1e8803 0x64a50fc6230cd5 0xa12131c26504c6) (w 0x22bc0af42658626 0x4dc4dd4d43826a 0x1c443b184f89377 0x2afa26bc4d71a8b)) (q (w 0x351e16b82d90036 0x176433e84110c01 0x7fc2ef859c9a93 0x1d546358757075e) (w 0x12820ffc8b907be 0x1d626a5c52d074e 0x35361d683af18d6 0x250a1bec24306f9))) (q (q (w 0x30c67e49438622 0x149429087549a9f 0x354e13785e09aa3 0xc343c782091229) (w 0x40418989c8922b 0x355e1c086969aab 0x1e626acc39111f5 0x7b450247998622)) (q (w 0xadc08c82fa940b 0x3576293883c9ab7 0x300a6afc7570ea9 0xf0c2d24c03877e) (w 0x358e2c882f89ac3 0xbca6b2c1f705f1 0x3592179c6370a4e 0x3940aa4d65856e)))) (q (q (q (w 0x35a659e859c9acf 0x24ba6b5c5bb1171 0x35be08c8d6d83ee 0x1c4a6b8c1f70455) (w 0x19ec17f4d7386a6 0x35de1d683ce9aeb 0x25ca6bcc11918b1 0x25ce2d2830f074a)) (q (w 0x35ee17e861b0d69 0x18726bec4690c39 0x19e430e4d7f8eae 0x360e08d84a29b03) (w 0x1ad26c2c50f0aed 0x12aa6c3c1191522 0x94c3854d8991a2 0xc5c63b4d8b8e02))) (q (q (w 0x3636421882e98ef 0x22b26c7c38d0e9d 0xeb44fb48ad8d6e 0xed408e8a1693ef) (w 0x36460fb89f6942f 0x196a6c9c6f70e1d 0x27ba6cac63909de 0xdbc5f44d978712)) (q (w 0x7dc56b82f897d3 0x3666037822c95af 0x2e0a6cdc0df0d71 0x1c543ca4b8386de) (w 0x367e02883c49b3b 0x19726d0c5d71171 0x31a42534da38c6e 0x2482634c447075a))))) (q (q (q (q (w 0x117c2424da58a4e 0x36a61d6894a9b4f 0x3392525c1f71495 0x15826d5c82f0c2e) (w 0x36be2238dad8a4e 0x7040988a0916b9 0x12e02583c49b63 0x1582017c02f03d5)) (q (w 0x4440a94db389da 0x36de06d88fa9b6b 0xeda6dcc2b905ad 0x2b3c5664dbb8e96) (w 0x36f62ee867c959f 0x7457f4dbf8a52 0x14fc25985729b83 0x13bc5984dc38a1e))) (q (q (w 0x371e35f87809b8b 0x268a6e4c2bb1505 0x268e23882cb0272 0x159a6e5c0dd02a9) (w 0x373621f83d707e2 0x181a6e7c6ef036d 0x1bc1eb4dd18bb2 0x3756138822a9ba7)) (q (w 0x375e38781f50d75 0x376631e863f1171 0x376e31c84d10cb5 0x377631d83530cb9) (w 0xc4441c4ddf9172 0x378e12788b89bc3 0x18026f2c5bb18c1 0x37a63038de784a2)))) (q (q (q (w 0x1d9e392876709f5 0x1d9a6f5c3af07a9 0x13c42b34ded87e2 0xec01c8d7a9bdf) (w 0xcec0b54d7b8232 0x37c638587008677 0x35126f9c3ed0c11 0xfb43004df58b72)) (q (w 0x37e62dc865b1bef 0x37ee2088415079d 0x50c50d4dfd871e 0x37c66f882049bff) (w 0x344a700c46119f1 0x4244cf4e038896 0x230603988c09c0b 0xb5a703c1ed0b39))) (q (q (w 0x13a46d74e09849a 0x383630885989c17 0xd6a707c5d313c6 0x33da708c6bf0e4e) (w 0x9e43034e1383ee 0x385e08e86ba9c2b 0x166270cc201142d 0xd0270dc27104f2)) (q (w 0x1545a14a819502 0x387e279865e9c3b 0x120a710c2570c11 0x75c4584e238792) (w 0x389e07386ba9c4b 0x38a602d811702a9 0x181a715c0410455 0x353a716c41b0822)))))) (q (q (q (q (q (w 0x20fc2508e2f807e 0x15146914e3188c2 0x38ce00f822c9a47 0x129271ac4150949) (w 0x2ee41c68e37876a 0x2cc62688b309c73 0xed4115803718b9 0xa1c10d4e3b83f2)) (q (w 0x30f41c481ab0092 0x135430e4e3d837a 0x38f62a28e3c9c7f 0x13ea720c41713f9) (w 0x12845dc81a10ed6 0x121424383f1094a 0xf7427d4e4388c2 0x129402d8e2a9c8b))) (q (q (w 0x3072715cbb9071a 0x13bc5944e478712 0x392e34088029c93 0x2c743388aa10ff9) (w 0x375258ec8030c8a 0x348c4014e4d958e 0x81a727c7f90fc6 0x3946114822d04d6)) (q (w 0x144e281851307cd 0x390c3b184150e21 0x121c1f881a109f6 0x2e72721c461090a) (w 0x156c29281531772 0x552729c461090a 0x39565dc838d00b6 0x8a272bc52d1c9d)))) (q (q (q (w 0x16c2528e598082 0x345c3b34e5b822e 0x8fc1604e5d8ca6 0x1354728861d03b2) (w 0xe9c5dd87010df6 0x1adc360875900de 0x45c08981191772 0xe54160c3f10942)) (q (w 0x18d433e4e5f88c2 0xeb472f4e618ce2 0x121c250883f059e 0x30c272fc461090a) (w 0x18ec6554c318d4e 0x13bc38888b90f02 0x398e1618c3c9957 0x3972732c63b0cb9))) (q (q (w 0x16dc2e087fd1bee 0x37de2748b9d1cc2 0x764115823d040d 0xeb472ece511a02) (w 0x1adc36087010df6 0xb3c72f80e3029a 0x20fc08b81130232 0xb0272fc4610942)) (q (w 0xf7a160c4a1075a 0x127c5dc894b0822 0x1d8c72b87109ccf 0x395e2ad865309f6) (w 0xccc58b85910c39 0xa6c6558d1d0662 0xf7c37881b7053e 0x38f4401852d0c6e))))) (q (q (q (q (w 0x1f8c3fc88010586 0x1634135855b08c2 0x3452655c10f1cae 0x4646554e578ba6) (w 0x5c00f822d0452 0x6841f88e6715c6 0x397c2308485090e 0x1f8c73188029957)) (q (w 0x1c04391852d1cc7 0x4640878cab1ca2 0x5c00f822903da 0x38a424283f11cce) (w 0x11842438e5f0342 0x12041e94cab99b2 0x252734c49f029a 0x5bc0078249198a))) (q (q (w 0x644015825f02da 0x6f41b481931656 0x97e3f187f91002 0x2cae6558e691cbd) (w 0x1fe440182c31c79 0x399c6a8852b0fc6 0x39742c686bb021e 0x1adc38086c10df6)) (q (w 0x33161678119022e 0x1fe412f85151001 0x5243168531122e 0x1db408780d90a3e) (w 0x97e08c81170d6e 0x38f63f18ad31005 0xfac1f9856704bd 0x33141ec83db07d2)))) (q (q (q (w 0x397c2308b2b0906 0x5340a580dd01c6 0x340472d425f9956 0x2cae37e8e2b071a) (w 0x2cac1ef83ed1ba5 0x105416780e301ba 0x1344230825f094a 0x331665584811cbe)) (q (w 0x3972321c6430c39 0x1adc36087010df6 0x1bc1d683af1c57 0x38c06e825f094a) (w 0x396e23082cf1956 0x14ac734c39107bd 0xb9c2f789589cd7 0x18740f682b50b4a))) (q (q (w 0x1fec3ac8ac10b02 0x200c26d83ad075e 0xbbc1958e6b0a62 0x3640a4862d1cb6) (w 0x397c2528415074a 0x37412f8b2b0eea 0x120c1678cab01c6 0x39a2560c461198a)) (q (w 0x97c59584a5082a 0xb3c65580e301ba 0x14842308cc50906 0x8aa12fcac11cbe) (w 0x552560c2291a02 0x562595c4a50792 0x1214729855b002e 0x121a655c461090e))))))))) (q (q (q (q (q (q (q (q (w 0x1f2a662c4611656 0x8f41bc425f84be 0x1b04398872b06ae 0x9d41154e538d6e) (w 0x226c48682951bee 0x9a441f8801036e 0x187415a82b90e26 0x39543b584fb09aa)) (q (w 0x1d7c1d381590dd2 0xeb472881cf0d82 0x44c1e486b70e02 0x4641f884a1022e) (w 0x20fc24384850582 0x13bc5dd42c188c2 0xfc425083a70582 0xb062308485090e))) (q (q (w 0x392a44dc24f1c21 0xc34448861506de 0x7b43eb87e312ce 0xb0400b801f0452) (w 0x4640878461090e 0x3943eb42c1907e 0x97c19682c11bef 0x3942160c62d0292)) (q (w 0x105c45c4e4b8b2a 0x399c5954e5593fa 0x121424383f10342 0xf7a160c2c108c2) (w 0x14ac29686371c02 0xb0412f8df69657 0x38c1ca84868583 0x3942160c2c108c2)))) (q (q (q (w 0x1c2c20d87010b2e 0x8a4116826b1172 0x2ee41d383de9bef 0x93c1358e109cb7) (w 0xb74114822d0572 0xf2472d801f12ce 0x121c27584f109e6 0x12843eb80e5090a)) (q (w 0x1f5a72dc461107e 0x3946554e5f84be 0x97c1608e5b1cbe 0x3952160c7cb04bf) (w 0x39564fe883d04f2 0x2faa4c0c2791301 0x1ef43e287c30d3a 0x348c3db4e5b8f6a))) (q (q (w 0x17bc1c589829a47 0x397e3508cde9307 0x3972733c2bd0e25 0x1c443aa86f30e06) (w 0x3f418984769cd7 0x187417a8ac09cdb 0x1bcc3848e5c9cdf 0x39aa738c57f0eb2)) (q (w 0x31c738861d09aa 0x13547374e6b9c56 0x1b041ef87590df6 0xeb4735811b071a) (w 0xfc423083a70792 0x128441f8395007e 0xb0c5224e6b88c2 0x200c3f180fd0626))))) (q (q (q (q (w 0xe9c47d4a458fae 0x39ac2434e6f872a 0x1f8a735c461090a 0x22e2739c8011cda) (w 0x2c7273ac3b303e6 0xcdc30e4b1d86d2 0x38ce00b8e329cef 0x28ee7078a3b11b1)) (q (w 0xc22739ce730f71 0xf5a73cc6351622 0x8a411682f70bfe 0x20fc24080130036) (w 0x1184250803f1a9e 0x30c43fe45ff907e 0x1fe41608e6b0bfe 0x2c1e0098b068bff))) (q (q (w 0x39ee009801b0459 0xb042ff86531ce5 0x1c1c17b8e4a8bff 0x4c00d87510452) (w 0x27f441e8e31082e 0x17fc40084f709de 0x128401f8e6b0582 0xf5a2ffc83f08c2)) (q (w 0x392e3fc8577086e 0x1e9404c807300a5 0x3c72586a114a2 0xa2c114816d03da) (w 0x44009801b1cf6 0x200c0e085451c62 0x13a406c87f90f72 0x12841d2810f0902)))) (q (q (q (w 0x236a528c83f08c2 0x19143f48e4b8d3a 0xb042ff8a509cfb 0x16044f345ff9cd6) (w 0x6e40c8826302de 0xda40fb86710ff6 0x200c4008e730c8a 0x12841d280d90f72)) (q (w 0x17fa73fc1ed08c2 0x105c30045ff859e 0xfc35c4e81881e 0x1bec5604e838942) (w 0x20fc2308e829d0b 0x3a1e14a870e9d07 0x120c250801d1c5d 0x39ac1608461107e))) (q (q (w 0x17fe2ff82cf1c5f 0x1ee26cdc0e71b35 0x17fc3eb4e898582 0x73c12782dc9d17) (w 0x3a3e31e83de9d1b 0x3a463418681082e 0xd3c489817908f1 0xc0410a82490c92)) (q (w 0x18042e885a50606 0x162c2db85c9078e 0x5e61c783a50b02 0x1cec180c38506fd) (w 0x5e42c585c90607 0x1ff41d687fb0b02 0xe3c24b87e3187e 0xb6c16c81cd06a2)))))) (q (q (q (q (q (w 0x11ec74180c10576 0x13a441f84a1021e 0x5e62308485090e 0x213c7378371119d) (w 0xadc08d88b1039e 0xfc441f84a1007e 0xdfe2308485090e 0x5e61bf81790ff1)) (q (w 0x1c0c23cc9e31ca1 0x9ac61f870f0ffa 0x185415c8351049e 0xb7411682290ff2) (w 0x74c00b88b105b6 0x121424384e902f2 0x20fc23084a1007e 0x39bc6a68cbe82f3))) (q (q (w 0x233e06f84610722 0x13ec26a8d4d0c39 0x233c24183d707da 0x1184446815d00aa) (w 0xc9c635876b01b2 0x17fc31682ef056e 0x1184250803f021e 0x366c2ffce8b107e)) (q (w 0xb047448e8b02f2 0x20fc23084a1007e 0x7471541798ca6 0x22c40e9837e9227) (w 0xf241d68e5086ff 0x3a4e1b88af09c57 0x213e15b81cf109d 0x3a5606f80e71d05)))) (q (q (q (w 0x200427783531ca9 0x73c74182bb05b2 0x121c1f884a103a6 0x395274bc461090a) (w 0xae440084ef06aa 0x128474b82db05ba 0x1184242848707e2 0x16544fe835a9cab)) (q (w 0x1afc38187271ca2 0xae41358e8d0e1e 0xb6c16e8229045a 0x128401f81d3002e) (w 0x3a5e2308487107e 0x128401f8d9b1ca9 0x1f0a72ac83f08c2 0x5e472a837f0bfe))) (q (q (w 0x1c3a2ffc2c11d16 0x3a6641e835506e6 0x3a4c42782d70bfe 0x46c1bf80e70d76) (w 0x5e47458e55056e 0x118441f84a1007e 0x39cc3eb41798582 0x1c144188e508bff)) (q (w 0x20c636b86db0e46 0x1c3c73a87031ca1 0x20c408f4e558452 0x6c2418a8b09e2) (w 0xfc7188013003a 0x20fc06184610942 0xa743c98d529063 0x105c31f87150ea2))))) (q (q (q (q (w 0x13c434186811d22 0x2a2c56382f703ee 0x6c73d82290906 0x20c47188013003a) (w 0x128441f82c11cd6 0x1a02418c17908c2 0xd6a545c63f0662 0x2a2c2798b9d0e5a)) (q (w 0x3a0c15d82d9074e 0x121425081d3039e 0x3a5c7414e7388c2 0x366c73982db0576) (w 0x20fc23084a1007e 0xd6c12782269b37 0x13c46d74e7385ee 0x3a440f784170bc2))) (q (q (w 0x39cc6b288f70d06 0x3a4c42782d71d32 0x31ac35d87950e52 0xadc08d837f01ce) (w 0xfc16088311b36 0x5e441f84610942 0x2434453881a82f3 0xe3c53085c11052)) (q (w 0x8ac13a860486ff 0xdfc4004831852e 0x1c3c134883115ea 0x13bc30e85bf0572) (w 0x39bc1e3875f09aa 0x1b041e48787075a 0x74c0e7838d0d76 0xfc42748461039a)))) (q (q (q (w 0x1adc3808e2a86ff 0x1184250803f090e 0x13bc1ad4d9b907e 0x9ac35f8e550e4e) (w 0x5c114822d1d1a 0xb6c16e82b91b36 0x121424383f106fe 0x20fc23084a1007e)) (q (w 0x1d8c1d3871086ff 0x357a6cdc3f109f6 0x1874739c3a7075a 0xfc46cd86571ceb) (w 0x3a2e72788009d07 0x3a362308e8309de 0xe9c73987510c85 0x3a5e3af861c8c87))) (q (q (w 0xdfc15d8e8d05b1 0x11842508485090e 0x1c3a1bfc1791cd6 0x1d52746c29d052e) (w 0x3a1a74cc4f709de 0x2434510429b8536 0x3a6e28a87f89d0f 0x244a6dcc3531b71)) (q (w 0x3912489c3ad0792 0xb0474a4e4587b2 0x30c35c4e9586fe 0x1184250803f1d3b) (w 0x1c241034e9f907e 0x81e1d383ad07be 0x3a7c00e8a510905 0x11841bf81790582))))))) (q (q (q (q (q (q (w 0x1d7c71f437f9d2a 0x121424383f11cde 0x3a561d68461056e 0x3a7e47b822107ad) (w 0x1354750c3370ec1 0x338474682269d47 0x3a9e0f782269d4b 0x3aa607381d31161)) (q (w 0x3a5675486c11d29 0x1d841f6833d1d3d 0x1dac24084d509f6 0x23dc136822a9d3f) (w 0xf7c3208c8303de 0x3a7c24183c90722 0xe9c15b8461039e 0x93c1e4822c8c83))) (q (q (w 0xcdc751835b0906 0xadc230864105ae 0x3a7e73484828c83 0x18743208e990c72) (w 0x1ca423082b71a9a 0x3aa435d838d074e 0x190608d811d1d2a 0x198204bc277012d)) (q (w 0xcf430e427787e6 0x19047188e6a9d2b 0xb040bc84610942 0x196a751c37f107e) (w 0xb045284eab8c2a 0x39ac751801d0906 0x5e441f84a10c82 0x120a1bfc46106fe)))) (q (q (q (w 0x39dc16c4641995a 0x39cc73782bb0c86 0x31ac2438a5188c2 0x118427584f1173a) (w 0x128401f8641074e 0x1902656c461107e 0x11842508cad09e6 0x1f72320c37f02f2)) (q (w 0x39fc3f087df1882 0x38c4009801b0452 0xb04718801314e6 0x13a43208e6b0902) (w 0x5e60bc837f09e6 0x5e60bc86411c5d 0xdfe3eb8aeb1001 0x1fb42e4838114e9))) (q (q (w 0x190632288590cd6 0x1f7e34e869b1035 0x2fba3f0c3af14a1 0x321c2f783e7121a) (w 0x6ac34b8171086a 0x1fb41c481b9034e 0x1914320869b0f82 0xc3c024821a94a3)) (q (w 0x1a5431185eb0bce 0x4bc3f645e78d26 0x2944320869b0f82 0xd444e58a6094a3) (w 0xf524e5c5c1116a 0xebc7374a61806e 0x17ac7434aeb8722 0xf5414984370c1e))))) (q (q (q (q (w 0x1ae401e80370456 0x17ae2e08645093e 0x17ac656caeb0949 0x6aa2f5c4610d36) (w 0x71c09783890bce 0x1fa22f3c51f0d42 0xec72c4e2f95a6 0x396656987ec9c63)) (q (w 0x129401e80370451 0x19044144e319c62 0x272c4004641904e 0x121c274838f0c82) (w 0x2bd428f8461090a 0x1fc42f3881c8c83 0x1ff4727882d0f86 0x120c2f58e588bcf))) (q (q (w 0x147c2308a5109d2 0x200c2f385211002 0x2bd432080e701be 0x17ae35387f88bcf) (w 0x216422b8451166d 0x1fe43dc81c10aee 0x20043fe85eb1d36 0xb0428f85e70a4e)) (q (w 0xfcc30445e782f2 0x1d9c1fa8df28c83 0x2cde69187c494a3 0x314a691ce2f103d) (w 0x187c629c58b0056 0x29426f9c6710326 0xf7a528ce2d09a2 0x2a12320c43d0c82)))) (q (q (q (w 0x1a743fc4e2f87e6 0x264c3f14e599006 0x39fe4018e6b8c8a 0x200468a85d10a3e) (w 0x1f8a743c4f10ab2 0x14746f94ea395a6 0x243412483e70b92 0x5c40b7828f086a)) (q (w 0x4bc0dc81a70356 0x39ac34287e30f72 0x200428f88031d46 0x121424180d9071e) (w 0x3a2c29285211d0e 0xb3c0bc82c108c2 0x325416c4df38bce 0x12146f68486992b))) (q (q (w 0x14ac29684611d0f 0x3a2e6f981790a4e 0x187414b863f1a39 0xf40e782d30456) (w 0x31ac2528e3100be 0x118467583df15d6 0x37c073852d0a56 0x1cc0074ead8722)) (q (w 0x2845b98b411d5f 0xa7c1f387a508a6 0x1d9c52883e90526 0x5c40b68ead0906) (w 0x3a6c0e0812f0516 0x11843fc87e30f72 0x14b429585270a3e 0x5e41608e8b01b2)))))) (q (q (q (q (q (w 0x179e40085e71be6 0x1aca5a0c6b90949 0x366c3b184a50236 0x32a6cdc3f109f6) (w 0x46c2524df38236 0x354435d87e11d17 0x6841f88d9b0a4e 0x32247548485090e)) (q (w 0x178a3f0c461056e 0x7dc6b2859d04f2 0x136c30e8d4d0ebe 0x1e5423082b707ba) (w 0x187419e876087bb 0xadc47b859d0eb2 0xb5c750861c8ec3 0x1d840fb82210eb2))) (q (q (w 0x1054208841b07aa 0x1d863ba82b70a62 0x17e43af858d0b69 0x1d8426d83dd0c3a) (w 0xadc06f86c118d6 0x19ec2ce4d9b88c2 0x39a2750c1f71aca 0x31ac6cd852b0a5a)) (q (w 0x31ac23087609b37 0x3ab633c8cae8ec3 0x3ac617e82fb03ee 0x1d84758849f079d) (w 0x120c26884fb07da 0x31ac3b5862d1b36 0x322475481790fc2 0x13ee2f38461056e)))) (q (q (q (w 0x35445ce83910905 0x31ac35d84fb0a4a 0x3aa40bc87e101be 0x179c23082b71912) (w 0x179e71685bc89f7 0x118415d8e6f1681 0x14c44fa859c8ec3 0x22e43ab876d03e6)) (q (w 0xf523f0c7550e46 0x2d063ac859d0442 0xf54112822104f5 0x2d0439c871506ee) (w 0x104420e841b0a5a 0x195c741861d0fc2 0xb6c16c81cf06a6 0x121427b84f30ec2))) (q (q (w 0x1d8623084870342 0x8ac14b8295089d 0x17c3ae81f107aa 0x7c639188b9075e) (w 0x113e2088a610949 0xae40f8875d882a 0x7c2530ce31039e 0xb641a98e83089e)) (q (w 0x1d8471881cf14c2 0x68424284f709e6 0x37da0f8c461090e 0xae41aa826b1caa) (w 0xb74114822d0c32 0x40e9801705b6 0x121c0d084f703e2 0x12920f8c461090a))))) (q (q (q (q (w 0x1adc38086b91c56 0x39c23082d31c62 0x1ae471a444f81be 0x118471886bb1d32) (w 0x113c24180df01ce 0x113e0f8846105a6 0x2bac6a684db0c39 0x37c07386b9094a)) (q (w 0x113e0f8844f08c2 0x9dc230875d19e1 0x38c416a88df1c92 0x7c42308481089e) (w 0x1d86160817909f6 0x17c3c289270b79 0x19841f98751075e 0xb543b085250a42))) (q (q (w 0x12042278e31039e 0xb040bc84fb03e2 0x47c252444f88c2 0xf7c36d811f882a) (w 0x39c2308c6b000e 0x17c1e9476181be 0x13dc3b08a61875e 0x7c4227848309a2)) (q (w 0x118427d81790582 0x106c1c68b4083e3 0x12943f0811b0822 0xd4c32b8e830c3a) (w 0xb6427984f7039e 0x121424388b10342 0x118415b8c891d52 0x12046fd8e98889f)))) (q (q (q (w 0x322422780df0d76 0x1f867548461056e 0x39240fb82d51d49 0x136c1ee861d0eb2) (w 0x3aa406f86bb0d82 0x32242278c6b1656 0x1c4a1eec461056e 0xb541a9829b1d4e)) (q (w 0x159c64286610366 0xf7c29883eb07e6 0x198214dc775056e 0xb5c0e782250bce) (w 0x89a112c3d9056e 0x1c4c0f788f704da 0x18ec11282d506aa 0xf544fc87590c3a))) (q (q (w 0xa6c20a84110836 0x1b9c3f0848307ba 0x1b0435d87871656 0x113c06f8c6b0d66) (w 0x3aa427d81790582 0x7c423082b71912 0x28bc1e48e5c83e3 0x337c3de4225894a)) (q (w 0x207472c8d228537 0xf7628f85250a5a 0x113e33b85d31d2d 0x1bea27dc2550459) (w 0xf425245e78e86 0xebc33bc05f1582 0x43ae87510df6 0x1bec38382248fc3)))))))) (q (q (q (q (q (q (q (w 0x244c25242258186 0x1ae600e84610d72 0xe443f08751044a 0x1fb2112c461003a) (w 0x17fa489c7e90d4e 0x200a2ffc1f10582 0x1f5c3f187b914ba 0x2d062e889f894bb)) (q (w 0x337e48085ef19a5 0x191433788591042 0x366c42c881a9b37 0x20a26cdc6450fbe) (w 0x366e6cd88250b4e 0x1fea543c11b150d 0x200c453c8a719be 0x105420d89f90ff2))) (q (q (w 0x2a1a66fc51f19e2 0xe326c0c2bf1b02 0x11843af8d81072a 0x7c00b82289bef) (w 0x37da715ccf7071a 0xf7c6fbce2b03ee 0x14b423087e10ea2 0x13a40d087d719be)) (q (w 0x1184242848707e2 0x169c3ee4cdf9002 0x4c1eb47db8fb6 0x129401d8ac09cab) (w 0x1bd435b811d03ea 0x186447a86949cbb 0x7dc4fc859b0ba2 0x3a0e68484a49cdf)))) (q (q (q (w 0x1ef42638ccf0f51 0x334c2f683e6999f 0x200c3fc85110ff6 0x18123edc7db1b36) (w 0x1c3c3ed8e8d09f6 0x2b0415e81ef19f6 0x1acc3ac86f30c3a 0xf1c1e4838d0d76)) (q (w 0x14c426784db075e 0x118472e876d0f16 0xdbc53a44fb8a3e 0x7428f84fb150e) (w 0x127c51788031cb2 0x742308e8308c2 0x140428883e689f7 0x333c3eb88a70a23))) (q (q (w 0x43c67f805500da 0x103420a84a51cde 0x11ec72c880309f6 0x36428f8461092e) (w 0x1d7c1c8875089f7 0x14ac2308aeb1b02 0x18b466f84fb0a5a 0x2a1c72a8e5c8c0b)) (q (w 0xfb43b68a7506de 0x396428f8cf10a62 0x13ec24184d11006 0x18b412f817919be) (w 0x7c432984610bfe 0x337c27d8dfb043a 0x18b412f817903e2 0x13ee10e86530bfe))))) (q (q (q (q (w 0x34243edc3ed1ca9 0x337c25286530ece 0x13ec296852b03e2 0x194c2ff848302f2) (w 0x33f2453c461043a 0x14ac53087670fb6 0x118424184fb0a5a 0x7c432985ff19be)) (q (w 0x1f6e10e825f02f2 0xf5c111822104b1 0xfb4396871506b2 0x7bc1b883f707ea) (w 0x33dc54387671d62 0x7c466f87db018a 0x120c27d852d0a56 0x127c23086530bfe))) (q (q (w 0x96610e8179114e 0x96400e86051d05 0x7c42ff8cdf08c2 0x8740bc865304be) (w 0xd665838cfc84b3 0x13ee0fb8cf7142e 0x7c40bc8cdf04b2 0x87432985ff04be)) (q (w 0x182413785e484b3 0x7467e46058c02 0x1f6e10e825f03e2 0x11843ed811d1959) (w 0x96429086530bfe 0x18723edc21d02f2 0x3a5432148a795d2 0x2a1c25283911ce6)))) (q (q (q (w 0x11843ed811b018a 0x148429386530bfe 0x190e10e817904b2 0x1f6e67b8b0701d1) (w 0x7dc67d8b1d0fad 0x1e4c36787db15d3 0x156427887510e22 0x1184321848309d2)) (q (w 0x194c2ff825f03e2 0x96429085270a4a 0x38aa321c21d02f2 0x1f845ce879315d2) (w 0x13a42ac84f10ea2 0x11843218485090e 0x149432985ff03e2 0x5e412c85210a4e))) (q (q (w 0x229c5434259843a 0x38ac1c681ef018a 0x1d5c3f08739003a 0x149c29283df1aa2) (w 0x5e423083910a42 0x97c112821d03e2 0x5e4290852503e2 0x9540ec4643843a)) (q (w 0x190c61a8800914f 0x1c32321c25908c2 0x1be42bf861d0666 0x376c72488a70de6) (w 0x17fc12f822509b6 0x1d747188005003a 0x118410e817903e2 0x18741e48e708e1b)))))) (q (q (q (q (q (w 0x1ae406180c5094a 0x8740f8825f08c2 0x5e411284db003a 0x1c3410e825f03e2) (w 0x1ae474e8e348d73 0x97c00e81790e1a 0x19da35cc461043a 0x1b4438886f9082a)) (q (w 0x1400080e90d9e 0x39cc5e98cf08cef 0x33f425280c5082a 0x1b0c08f470d9d3a) (w 0x394438087070e46 0x1c3400180130036 0x2f14094411f8cee 0x1ee41618313148a))) (q (q (w 0xa5c30446778fc6 0x47a361c6010bca 0x1ae424184d109ee 0x97c0f884610bfe) (w 0x47e321821d02f2 0x1ae608e83af0949 0x169c3fe470788c2 0x197a3aec7fb0e1b)) (q (w 0x1d6439c83790662 0x229e67884db0c3a 0x237c48b825718c1 0x2a1c0f788a70a56) (w 0x1c1c67e80c519ee 0x118468484a5082a 0x87412f81f102f2 0x74240811f0c86)))) (q (q (q (w 0x3a062c2591002 0xe440624707824e 0x33c427b8800818b 0xa746a948a789a2) (w 0xbc473d8d1d0cfe 0x360430e8cfd057a 0x1d5c0fa81ef0f26 0x3a6436987db0ea2)) (q (w 0x1184595863709ee 0x5e4268825f03e2 0x5e44538801043a 0x120c3218259043a) (w 0x47e230811f018a 0x105420880c5079d 0x31610e8179023e 0x340208fc63b1571))) (q (q (w 0x1b447188e3b0df2 0x7c423080e919fa 0x2972074c21d04be 0x30d400e80e91c26) (w 0x3140f8825f08c2 0x3a610e81790a4e 0x7c407484fb0bfd 0x3a6062821d04be)) (q (w 0x7040ae80551491 0x1ee43fc8313025e 0x14b411287d70fc6 0x7c412f8a5d0a56) (w 0x31406c821d02f2 0x43c51740e981d2 0xd62178c15d044b 0x285c10e81f104be))))) (q (q (q (q (w 0x3a406281f719ee 0x1f5c12f8676818b 0x8a2074c21d03e2 0x256402a8385176a) (w 0x2414173815d039a 0x149c3fc81c101fa 0xc4c6aa812901d2 0x1ee40bc87e30586)) (q (w 0x8740f887d704be 0x47c746860681d3 0x1aec1c687590eba 0x7c424387e1072a) (w 0x46c20d89f90822 0x6846788415094a 0x31424284f309ee 0x8740bc82591002))) (q (q (w 0x37da12fc0e908c2 0x97c2968b2b0ea2 0x121c0d084f70fc2 0x118440080e9090a) (w 0x96410e81f102f2 0x4fc18640c5818a 0x5e601b822a81d3 0x2f0a0f8cc6119e1)) (q (w 0xc4c161869d1112 0x97e5db87b884b3 0xadc64443598fae 0x33c42088aa889f7) (w 0x190e27d8c6a8bff 0xd4417484030cc1 0x16602c83d48807 0x1bc46358aeb0366)))) (q (q (q (w 0x6ca33bc0df0c82 0x22e437882998532 0x2b7431d83f307be 0x248c33b865f0cc2) (w 0x22e2368c4610906 0x100c17646d3990a 0x16ac51787fa8807 0x315c3f181190f96)) (q (w 0x3143e587b901b2 0x1be6436846106b2 0x100e43b81e10805 0x1e4e09783891229) (w 0x1f6e27d8c6b1cd1 0x1f5c23087930fc6 0x1f2c06c838f0806 0x1e4c3ed88988f27))) (q (q (w 0x100c3eb814908c2 0x1e4e3e580d9071e 0xe2444986230d25 0xa6438747db825e) (w 0x22643ed42998dd6 0xa6435d84fb0fc6 0x157433b86d106a6 0x16c43fe86b11246)) (q (w 0x1f5c06f87930496 0x30d41c7801d0806 0x11842ab85250a42 0x3143e5851f0c5a) (w 0xa6606c81491002 0x31433bc5b10f95 0x21440d546d18ffa 0x4bc1c4889317ee))))))) (q (q (q (q (q (q (w 0x175c2ce47939926 0x1f6e6a6875f03fa 0x187426d86550bfd 0xd4c38784db8fb6) (w 0x321435d86c11a8e 0x1e4c3f182b709f6 0x37c00e851f0722 0xe3c20187d7111a)) (q (w 0x36436884610906 0xa6406287cb1002 0x14c22ffc6f91006 0xadc26d83d907b6) (w 0x1dd406f801d0d82 0x1c3c23084fb18d6 0x321435d8d4706a6 0x17fc44c82b709f6))) (q (q (w 0x7420187d701be 0xa643688483071e 0x3143e5846101b2 0x1be40a488031002) (w 0xda45ee429990da 0x3143e580d90807 0x1ad226dc46106b2 0xc443f1848315d6)) (q (w 0x148443680dd09b6 0xd643dc80c50f96 0x236c3fc44db88c2 0x11841ac84db1cb2) (w 0xd6614c88030c8a 0x298a26dc9c515e9 0xe2c5eb45ff96ca 0x191458c85fe8da3)))) (q (q (q (w 0x17fc4e287fc8bff 0x6bc0df87a509b6 0x8ea26dc8030ca6 0xe2c647828315aa) (w 0x1f40ef82ed1202 0x43c093812d001e 0x18b424b84db18f6 0xa0e2ab88030c8a)) (q (w 0x13ec26dcc6b1d3d 0x1f5c0dc87930fc6 0x118423d80d90506 0x21b440180c50f96) (w 0x13ec26d84848507 0x148414188b71132 0x147c06284610a4a 0xa0e1ac81490532))) (q (q (w 0x25841f383fd0cd5 0x19141c58c6f184a 0x22342bb8883121a 0x136e3fc851f1d36) (w 0x200a2ffc5c91149 0xa6472c835909b6 0x3943db42838506 0x118432142998faa)) (q (w 0x136e5708c6486b3 0xb5a321c1b90f25 0xc4474446f98c2a 0x164c10247d58626) (w 0x1ef407287d88fb7 0x1be637c865e8fc3 0x214600789591075 0xc1c09f81390412))))) (q (q (q (q (w 0x21de16183891126 0x2226480838b14e9 0x1a54453cc870355 0x24561c58bd891b7) (w 0x1f763e080e50fb9 0x1a524e2c38b1a05 0x24545314a178ba2 0x220e48688829493)) (q (w 0x2bb2321c3170c85 0x46407181571af6 0x13cc26887e30f72 0xa0c29284f10ab6) (w 0xda45ef87ca9553 0x2aa440080d91573 0x2aa614184f3018a 0x82574ccab0f71))) (q (q (w 0x277c0d482811382 0x25640c280850716 0x1f40ef883b0066 0x31ec093812d001e) (w 0x1f4418e80fd0372 0xa0607e8ab88043 0x121c1c78ae90042 0x118424b847b1552)) (q (w 0x155c28f80c50c5a 0x250a010c28309e6 0x20ee1b4831d83c2 0x277e3ea88771d11) (w 0x277c0a48e6d19dd 0xa0c279802105de 0x10544bd87b88043 0xa0c27b84d119e2)))) (q (q (q (w 0x277e73e897b9002 0x38c06e8e390bc9 0x2944243877904de 0xfc43b787750c02) (w 0x10543b3853107da 0x19c43ef89790b6e 0x11841b488bf1cb6 0x8414184d109d2)) (q (w 0x25ec4ef86450ca6 0x26f41ea476f8042 0xa0440047df894a 0x13440628cf109ee) (w 0xa063b780210506 0x6e423080fd0fbd 0x105420880c5116e 0x26f61ca83ce92f7))) (q (q (w 0xa063b7897b0501 0x7b4107859d1031 0xe2420a841b060e 0xa0c26884f719e2) (w 0x1f3414087d50586 0x20723b7c021018a 0x1f34140876f1076 0x31723b7c021018a)) (q (w 0x224c0878cf1082a 0x1f5414184f709a2 0xe045bc483b8586 0xa04010883a92f7) (w 0x1f4412c8e888043 0x1f5443b4259818a 0xa043b7802104b2 0x8614184e90a3e)))))) (q (q (q (q (q (w 0x134427984f719e1 0x9664bc84150506 0x2d2010c0210fad 0x64c0ce890d054a) (w 0x2d2140c085031e 0x1a74441476f813e 0x83e1078c868fa3 0x20ee14184f30ff1)) (q (w 0x1eda43bc1331179 0xa6616782991956 0x1aec543833b1be5 0xd6416d8487003e) (w 0x1b9423084fb056e 0x1f042e88d148677 0xe24322869b0d2e 0x394441c7c315a6))) (q (q (w 0xcec14c85590a3e 0x13c46a88525173a 0x22f6010828309a2 0x149428f8cab1105) (w 0x2e7419d8299117a 0x14942ac84f11aa2 0xa66010828309a2 0x1d9a441c1191989)) (q (w 0x121c1f884d107ba 0x1ef43f0888308c2 0x8416782830532 0x1e4c3e542999076) (w 0x9221eec8970372 0x64c0c8808902de 0xcec3f14793921a 0x14945ce84f10eaa)))) (q (q (q (w 0x22f6010828309a2 0x1f2c007838910ed 0x225c1ee80ef01f6 0x6ac107869687bb) (w 0x6e41c4869b1122 0x1914569820f825e 0xf7445e49df862e 0x13c43aa833b018a)) (q (w 0xa0c2688525173a 0xf76010851f0532 0xc5c322820f1a45 0x1f3414c851f0fd2) (w 0x20ec1ee881d018a 0x1dd46358486841f 0x1344678853107e2 0x1dac19d87648533))) (q (q (w 0x13ec26882991c8a 0xf7410788bd88c2 0x83e01082831076 0xad4449822f1879) (w 0x1ff4300865905b2 0x1344678841b0822 0x3940de8e5f0aae 0x18b424b847b0f72)) (q (w 0x83c01084e90a3e 0x1f8c14184f71d12 0x105423084a5021e 0xa0c26884f719e2) (w 0x75a1eec20f0aae 0x93c1ad483b8de6 0x1bc40db82b90162 0x56416d82dd0e5a))))) (q (q (q (q (w 0x5c00f80190ed6 0x121c208841d1c8a 0x39472180010532 0x155c010828308c2) (w 0x2cdc3e14019841e 0x6610783dd0032 0xe24321887711cd 0x2c644b87e30f96)) (q (w 0xeb41eec5ab0ff5 0x31428f80b0883b 0xec14c40198032 0x2c66fd83d7079e) (w 0x20ea14cc0c50f95 0x31f445886b306aa 0x10440588481072a 0x46c27b84d119e2))) (q (q (w 0x3146788415094a 0x118427d855709a2 0x8400c825909ee 0x1872058c20f0506) (w 0x2c445e42598fb6 0x6410785570506 0x16ac41240198042 0x6600c88028043)) (q (w 0x1f8a058c3f1090d 0xf9a107c7d70faa 0x14a141c54b0aa6 0x19c2105c20b0146) (w 0x1074250464384c6 0x5b4145476b88c2 0x643b582988fab 0x82e03b820a8033)))) (q (q (q (w 0x181a3edc0e50f71 0xb0c624483b8bae 0x243450e8248917b 0x29461388204943b) (w 0x39d2554c39507a5 0x103c1ef4ab989de 0x15945468d291772 0x2a36293814b01c6)) (q (w 0x23c4293883f0f72 0x2002574c4610032 0x1ee223bc7e308ee 0x149c6a583951776) (w 0x1214275848707e2 0x2ba600c846115d2 0x2142576cbb91655 0xd445e8a150272))) (q (q (w 0xb0c71c838d0ff6 0x1f8c59580dd01c6 0x6414c84610f72 0xe346038c8890a3) (w 0x2cac3dc80dd01c6 0xa6423080d910a2 0x4fc18548518032 0x3d4083800f041a)) (q (w 0x220c3f182c318ae 0x214614c88510f72 0x1f5a45ec0cd001d 0xebc1c6485190a2) (w 0x220c35a80dd01c6 0x31423088a31633 0x1ed258ec0191656 0x83c5958b1d1632)))))))))) (q (q (q (w 0x1ed600c846110a2 0x100e06c84031001 0xe14186813f1151 0x1e6c62a89010412) (w 0x3a610680e88f37 0x3c06680cf034d 0x29bc0ed830101d2 0x6f41b482c31286)) (q (w 0x200444187e30f36 0xa6420187f90f72 0x1f5c3da851f15d2 0x25422980bc8807) (w 0x96204ac1db0462 0xbec17e867906e6 0xbac11980948463 0xf9c0528231056a))) (w 0x1adc1ef870107d2 0x2560078035071a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,1035946675980648595),(12,69277353435221),(16,139649319157862),(23,810742502202318997),(37,126457663250575),(38,999917878961823879),(44,43985162870791),(52,184665178586120209),(64,92369178460297),(65,99517144965267),(74,3415251587445314810527243520406714136538220807621889620856555162314938685225991028740),(75,1216014784571498502),(84,67102983767830900373586054),(88,418881500093194260),(98,66526292647977),(105,4503224827778176744072825418137734),(116,855785096552456327),(118,3099287203109908037636),(143,563003834994483255),(148,100615582834820),(186,1126021967399051411),(188,216195324652478471),(204,1004423673317326988),(208,52232909922324),(241,101167217877125),(243,1148555907514613893),(248,237713202851774116047855476780),(255,172879893417916869361359180702624011091989),(259,222855504012169952133688647686),(261,7305698876042773708935),(263,6825840290661906432052),(274,83020040822866),(280,48851704946348715154568486831868002310),(289,220455974060076),(303,684597726600118325),(305,1067474069577007252),(306,824258249356419222),(313,30239925592079),(315,563000536124137532),(320,5131994374424177701526197203173509),(321,17114587340),(322,828762948898250902),(325,67103500276664964442407060),(332,92367097618517),(333,42540326452410889806135926146932146200),(352,756671263690891289),(376,455610297135174820403543203922),(377,38388006895682650913808439),(384,12819292332),(385,1040432681274671254),(398,103366375415977),(401,101712878960664),(413,123627312175762159421546549),(416,84023517582450822507331602),(419,76774980719648480066453646),(421,124258908332187),(422,563017031214342189),(428,15089828512194930057237),(443,174830805049398),(445,1148540514956067020),(446,4648863265240792809516),(447,6567824606745649446964),(448,140200551833772),(454,224851335888900),(459,382851053470777349),(477,8191322758109539254407),(494,1384550),(495,224306412503116),(512,1153060606586691772),(513,55616196057459137293492276),(516,138554573168781),(524,38387453479846891496267846),(526,11342110791),(527,828762948696719423),(528,69826572378191),(542,1837530776884428881),(551,122106193763040056035655730),(565,14351972260597132320786),(571,828761847171612726),(572,48851705013206847299626753895465811974),(581,7859263343236157448361),(619,3542193743102302847003),(621,88859848212345678522023959),(625,628941247698974383220416757902),(627,9224385468831423414426),(637,391858251249393671),(648,139103322218702),(649,15101305038),(665,4649007398023202455628),(703,26106183779),(737,9445881522748665798861),(743,1135039063399170237),(755,2662693),(757,141304224686176),(767,1153061709319471277),(770,110621361583211282659147854),(800,123314603001751481291939888),(801,76473782453557433801638036),(820,636377652609971868687901425812),(827,1974312),(857,213856219611140),(858,391858252256043033),(859,216055242866692),(860,47834259185671),(861,218254266122244),(862,414377898519330841),(863,213858904293420),(864,222652312633348),(865,906210194089666827543739220009),(866,7748447747163028619411),(867,130300517498972),(872,1153061708514443439),(873,2535529008627396288674104045092910),(874,3186967),(876,3252503),(878,1153060608666992819),(879,3350807),(882,3350811),(887,3318049),(888,3350817),(890,3219749),(891,3252517),(892,563000534983155748),(894,3350821),(895,3186983),(897,3252519),(898,3285287),(899,84122774061188),(900,3350823),(901,216057927548972),(902,1892464),(903,217707194990636),(904,213861052039244),(905,222105241501740),(906,224854020571180),(910,3285297),(912,3350833),(913,216060075294796),(914,220458121805900),(918,3350845),(919,3187007),(924,3350847),(925,8523251547150365327510),(927,3219781),(928,3252549),(929,3318085),(931,3187015),(933,3252551),(934,3318087),(936,222657145061452),(937,14757823148216879308818),(938,217709342736460),(939,26643054691),(940,27381252195),(941,26374619235),(942,917606),(943,27112816739),(944,15786408082237463954542165518253727750),(947,4575224926977527496780),(948,3318109),(949,92915041493077),(951,6494042131851214160008),(952,3318111),(953,54429382639636),(955,3187055),(956,3285359),(957,18135842856281024290144260),(958,18135842856281025699545094),(959,140202833862860),(964,9445872513899875238061),(967,9408668240540568223894),(968,1787976885586771972),(969,9335043388883304874129),(971,1787980734951243780),(972,7859137233649826865285),(973,9334881264245931319444),(974,77380144799411771899838671),(975,9408924968811891458255),(976,83572547723273),(986,45943793376362123580055604),(1000,1148557008301686958),(1002,67103500276664414485250195),(1005,83568588398613),(1006,8855247886883912065045),(1007,455610297135174793464098979910),(1008,8264952076524132671509),(1047,56631157776466),(1048,4169450593401734242312),(1049,1139548160517644476),(1050,689131017068421254),(1051,382835107532316694),(1052,855785096552554646),(1053,508963388110798895),(1054,69827377741886),(1055,51682885672982),(1056,563009333223923780),(1057,69825297276990),(1058,382838957232504857),(1059,382838957366747161),(1060,9408812373322977894598),(1061,463909248217432086),(1062,56631157776406),(1063,2576009637333004807194080471728132),(1065,391843406298685460),(1066,572024230469492798),(1067,1153061708313116883),(1068,1153060609606951132),(1069,1153060609002791125),(1070,17593863946257),(1071,67624126308374),(1072,423386197889835033),(1073,117107988676740),(1074,1130524467246309524),(1075,77380587570808037050065044),(1076,34088551882774),(1077,1153061709319864540),(1078,50583374045204),(1079,140202162692249),(1080,10268893316),(1081,141304224751712),(1082,8302007711854148894856),(1083,7010591510957722378375),(1084,8302025742199402438809),(1085,141304358969468),(1086,141303955308668),(1087,120954735788144),(1088,192970331111500),(1089,391859900516605972),(1090,51682885673030),(1091,8302007694811517321352),(1092,9445881522747390533813),(1093,140200551858348),(1094,10805780576),(1095,7969822186296669438048),(1096,1148519072331514006),(1097,1148519072331612310),(1098,983080),(1099,101715093667880),(1100,101708449775640),(1101,558479892791304238),(1102,1121520016703504534),(1103,572017632124526614),(1104,990910129817165977),(1105,101716972601368),(1106,1153061709319864508),(1107,72544367756494956485935254),(1108,100615448477828),(1109,855768601864618126),(1110,3172948079714691497988),(1111,999917878961578119),(1112,30240126828564),(1113,626473224678613065226743316512),(1114,1153060609002799292),(1115,101715093651496),(1116,3320765255823988736044),(1117,117110136283270),(1118,83023128215684),(1119,1153060609606779061),(1120,972861642084851847),(1121,1139529467276443796),(1122,14832804046),(1123,10402971780),(1124,117111210000518),(1125,7010591510958125162646),(1126,1013428677844189334),(1127,2576081446922891215255984782090246),(1128,950360688727212182),(1129,77380587521269540660576461),(1130,16980353230),(1131,382843355748802580),(1132,572019281996005438),(1133,633902377990588238711661789334),(1134,534855084593347409656545460358),(1135,69827377725500),(1136,8191322747111268884622),(1137,8117549295912521187534),(1138,84122639843460),(1139,10268876934),(1140,7969822190145161461893),(1141,1017933926738911410),(1142,45633759518740),(1143,33854018585810625662386222),(1144,572010484829143110),(1145,121502545199184),(1146,105007051849766),(1147,34088551882790),(1148,1153061709319880926),(1149,3320765255821304053764),(1150,31131979875570177766735876),(1151,3320792278522472734724),(1152,139100905971886),(1153,32989040255012),(1154,828762948898160788),(1155,572013784035156053),(1156,1126021967399051474),(1157,16980336855),(1158,16980091054),(1159,828762948898046100),(1160,12147925126),(1161,9482765964655509372982),(1162,9445881505701805949078),(1163,69827377856604),(1164,62128917299292),(1165,54431530385428),(1166,1139534965237235890),(1167,139104127500494),(1168,62128917299232),(1169,62128917282848),(1170,140204578291884),(1171,62128917102600),(1172,508960088904769561),(1173,896278454763593753),(1174,463922444504588313),(1175,30240126844950),(1176,4685909891719534927897),(1177,83015275585544),(1178,508960090515251217),(1179,508960090381033489),(1180,999903583431557270),(1181,563017029805252677),(1182,4132561614353581309996),(1183,7010591510958058078358),(1184,117112149426308),(1185,846777347407683748),(1186,6936804533563104067718),(1187,6936804533563372503174),(1188,382836208453320729),(1189,43985163067417),(1190,846777897297813677),(1191,32989040254996),(1192,495452588020785190),(1193,563009333223923732),(1194,38487470710809),(1195,88512363921416),(1196,12685058222),(1197,68725651431484),(1198,563003285440069692),(1199,77380587498732848476881044),(1200,140202498285778),(1201,382843355278901268),(1202,828761849185280148),(1203,382835108740366361),(1204,8707709976289488437393),(1205,8117414157133011886213),(1206,1121500773102297238),(1207,69825297104947),(1208,436895898602676292),(1209,4827785482278566801817606686490711),(1210,414379000178581529),(1211,4612122915425703338009),(1212,391859901523484697),(1213,77075810226508335091646633),(1214,247715573369208839),(1215,1765445692438265902),(1216,33551012259561783922475062),(1217,1153061709319823535),(1218,238708374114467845),(1219,972894631594459229),(1220,1139532216055480524),(1221,139103053717710),(1222,99516876472454),(1223,391851654179504153),(1224,47833453846550),(1225,1148555359906676919),(1226,990895282853150867),(1227,7674638263316085088398),(1228,563000534983155732),(1229,72845455256526777146785932),(1230,53332622385169),(1231,990910679572709509),(1232,1126024165952250003),(1233,14295687315),(1234,127005875298344),(1235,127004800630824),(1236,136901614051380),(1237,594278926303732231058777817224),(1238,6789226065828122886280),(1239,936832844864536709),(1240,118211661643980),(1241,990912327162527892),(1242,855771900198150286),(1243,9194569798),(1244,999903581149773966),(1245,8191327264458348617881),(1246,46734613463045),(1247,1135011022027194523),(1248,113260906021007),(1249,563012082338537504),(1250,1148555359436914863),(1251,563003285440167968),(1252,828761849185075333),(1253,77380587593326033843429396),(1254,26391030841369),(1255,990910679572709445),(1256,68010194893611054185111712),(1257,972895731307806868),(1258,1121500773102272665),(1259,60480052420678),(1260,495452589698629654),(1261,1153058408905760952),(1262,62127104729096),(1263,9408979010355669049497),(1264,7674638264415596716168),(1265,572024230469492830),(1266,8117414164280642797713),(1267,77077544414117043620905126),(1268,8302007728900404797638),(1269,1013430327178879174),(1270,972895730301067411),(1271,1153061709118447806),(1272,896317493198864519),(1273,8117414164280978440340),(1274,38387490413869084560539692),(1275,56631157776422),(1276,495452588557656105),(1277,67627347927110),(1278,69827377872990),(1279,77380144799411771631329440),(1280,9445746394417134698656),(1281,77380144799408473029337248),(1282,1071983720074371111),(1283,571985728915503451014106456151),(1284,7969822190145161576581),(1285,972894630654935133),(1286,846777897163456665),(1287,62126970511368),(1288,62126970707985),(1289,8781474434586324025489),(1290,1040432681274720431),(1291,1153061707239112815),(1292,1126004373065261239),(1293,1013431976379195542),(1294,9335043388884110278804),(1295,1153060608667254963),(1296,1153060609606951100),(1297,8855473099851636269140),(1298,968391031027835033),(1299,572025879736934494),(1300,13221101576),(1301,43985028849681),(1302,8523224525002509566087),(1303,56630687973398),(1304,60480052453414),(1305,8191210148874247389329),(1306,1076461478293684399),(1307,77380661434328480975610037),(1308,9408852906269715611798),(1309,55617339886213690410459230),(1310,572019282331623472),(1311,123705863905296),(1312,15435751495),(1313,8191183131675536392342),(1314,689133214815928372),(1315,76472675504764283819761758),(1316,9445881505701604622486),(1317,4685981958110806728745),(1318,53198897996225465208152199),(1319,9335065929974743187604),(1320,10847144917140509089798),(1321,131951059410985),(1322,7969822202790015082644),(1323,1153060609606779077),(1324,69827377872958),(1325,9445881505698315427862),(1326,69272856854552),(1327,138004548583588),(1328,47833319546887),(1329,1153061707238981804),(1330,10268876933),(1331,66498890031610683836121220),(1332,508929300297359377),(1333,66498779058364432614293574),(1334,465520164715451854924640624661),(1335,846777897163571333),(1336,3136320334185749331972),(1337,62128917086216),(1338,1153061709319749822),(1339,1787959290313760772),(1340,69825498669118),(1341,140199880671404),(1342,1153061709117513823),(1343,14429888659),(1344,212944427136656475319624056836),(1345,3173083187703512612868),(1346,4575283472122610548780),(1347,47832917008403),(1348,34088551653395),(1349,69825297096763),(1350,314466089639728558409993347093),(1351,1153061709319692478),(1352,45633893752854),(1353,14967038078),(1354,1318928),(1355,463924642386993193),(1356,1139529467276443829),(1357,1148557009912176828),(1358,247725470047715335),(1359,121501739794452),(1360,130299712094288),(1361,6494033124651959435400),(1362,6494033124651959386247),(1363,508960089911697440),(1364,46733941866501),(1365,22542136057878),(1366,572019282331623504),(1367,807167736395659412763515887655),(1368,274751466596843564),(1369,4612172457768168833068),(1370,567488191557648428),(1371,567488191758975020),(1372,2535603285936779858140488975048754),(1373,972895730905170070),(1374,68725651243067),(1375,1623493642813708484612),(1376,10773132748769539981316),(1377,14429642884),(1378,69827176046639),(1379,69825296998447),(1380,74960337607122626161082516),(1381,167679415926828),(1382,4132331908230449299472),(1383,314470621930798349222781698064),(1384,1148557009375576286),(1385,1153061709319749815),(1386,1139542110049312935),(1387,463909248687333417),(1388,30239858483222),(1389,247725470584791078),(1390,68725651152941),(1391,2662705),(1392,56631425687559),(1393,382828510462550021),(1394,56631426277455),(1395,1135029716073300092),(1396,684613670324068437),(1397,3320805793169309999122),(1398,314474552415622780889405251588),(1399,96114288681857373186736174),(1400,69825297104955),(1401,141304359002224),(1402,141295700902000),(1403,990910129817288852),(1404,1153060609606778989),(1405,572024229395554336),(1406,53331616120840),(1407,3099287204209620992004),(1408,22542136057876),(1409,53330877554705),(1410,247720521641435143),(1411,22542538678277),(1412,631425591586668718407550746814),(1413,2029367050631890780169),(1414,122604070346814),(1415,990910129817288885),(1416,105011884277854),(1417,968378385771675814),(1418,14610325770565971460142),(1419,69826370846779),(1421,8892262985418631422092),(1423,855784546460033047),(1424,68725181653069),(1425,4132561614353581310013),(1426,76473450268042321884119180),(1427,1139515171947372722),(1428,68725651497020),(1430,9445881521098123042988),(1431,999917329072046230),(1432,52232909922372),(1433,1139540462862188716),(1434,463901000940683272),(1436,116004651442244),(1437,131400163344478),(1438,999917878961684551),(1439,999917878961037335),(1440,1076416940488450089),(1441,13221019656),(1442,1824027674583752780),(1443,1783495277937418316),(1444,1121517267924459668),(1445,122610177990860),(1446,14967038156),(1447,1148536114828992690),(1448,846776247694688389),(1449,906210194089666827543604756526),(1450,1130504673687797908),(1451,14462706768234515324934),(1452,999917328869679127),(1453,1080995317645164735),(1454,8523395679932774531204),(1455,8117490733720645304465),(1456,8892267488468502978700),(1457,1153061709118554287),(1459,6493974569610130817159),(1460,53331616104480),(1461,959370086871089316),(1462,2990405),(1463,2089231806845254059076751080964100),(1464,56631426162767),(1465,936845489315389576),(1466,92918531629193),(1467,62871116281942085045723278),(1469,631416522428858306711823810598),(1470,131407076188294),(1471,123709890928846),(1472,1153058408234418329),(1473,828762947890700311),(1474,1139547610023649464),(1475,1148554809278398648),(1476,1139547610023395481),(1477,9335065929974743072916),(1478,1148554809278136473),(1479,65288783485265699161669767),(1480,8191327264458147291289),(1481,65288783476248604302254213),(1482,65289927187904617560219783),(1483,122602056810576),(1484,124255820685381),(1485,69521204589670402033369222),(1486,1837521980522930254),(1487,972878684850626695),(1488,62129319985231),(1489,7969822190145161560199),(1490,7969961814928219381908),(1491,55617339674526364237086783),(1492,140754468642997),(1493,626464158657640977000998150292),(1494,1153060609606516901),(1495,6789122479188201316485),(1496,959367887847833733),(1497,972895731307823254),(1499,414377900465627161),(1500,1842020078028251140),(1501,28413077566733106960080900),(1502,161084493905996),(1503,990910679573217349),(1504,56630687957000),(1506,101167217918085),(1507,1013430876867567764),(1508,62126970576913),(1509,9445872506202488479932),(1510,62127104794641),(1511,101167352160429),(1512,7969961830873688367239),(1514,990910679573217413),(1517,8302034753247350751377),(1519,846776247090618516),(1520,9445881521099398504670),(1521,9445881516150522241214),(1522,65287897906426778783105092),(1523,9408879933364501004454),(1524,1153061708313141311),(1525,1153061709319774389),(1526,9335065929974742679685),(1527,1139548159443837116),(1528,972895731106570390),(1529,1121518367436087446),(1530,9187325324955051303060),(1532,972894631594926228),(1533,8302007727800557535380),(1534,999917878962176135),(1535,999917878962151559),(1536,1121518367436087431),(1537,1040453574143393927),(1538,1153045214564942040),(1540,77380587521268441148989588),(1541,77380661420845722727334094),(1542,972894627769155719),(1543,1139529467276443801),(1544,139102651064473),(1545,1153060607593439420),(1546,1130525566757953671),(1547,6789122479188067025031),(1548,572025879736934462),(1549,990910679572709523),(1550,1148557009375518910),(1551,8302025743848535875744),(1552,1013428677710069908),(1553,9408852908469007302810),(1554,1153061706366836926),(1555,1153045214564909264),(1556,999919528296767623),(1557,122604070223934),(1558,1121517267924459673),(1559,8892253978219376681096),(1560,139104395993269),(1561,69521425955105635693084806),(1563,120411020517526),(1564,999919528296767638),(1565,8302007711854148894868),(1567,1139543211977179324),(1568,140204713058524),(1569,1153058408100200601),(1570,9335065929974743187652),(1571,1148557009039925461),(1573,7859141737249454194841),(1574,7969880750134456926341),(1575,68010047315137820840108168),(1576,14429642806),(1577,8707881124070914588813),(1579,100617462030484),(1580,423386197419933718),(1581,1148550408278778001),(1583,1837528577726980174),(1584,38386715538020300621275180),(1585,423386199433338905),(1587,563017031214538822),(1588,4169428084752600719385),(1589,1842018980395655174),(1590,959366236768223379),(1592,9445881522748464226476),(1593,9445872513898734149806),(1594,2535603286540910613948541442342918),(1595,855784545857093785),(1596,563017029805056045),(1599,8302034750497363517593),(1600,1017926228882333860),(1601,1764713253186827332293595865694212),(1602,563000534513369133),(1603,131957436235919),(1604,391858251249369095),(1605,572010484829167638),(1606,9408852905718818726041),(1608,950360688592978068),(1609,6752269527285920596103),(1610,76473782525632611971645460),(1611,59928753053766),(1612,1130525566690705558),(1613,77077802650529023699435670),(1614,1130525566757953686),(1615,1004372544080191591),(1616,4686036006804967399511),(1617,572025879535558743),(1618,828746454143238280),(1619,563003285574426644),(1620,959366236499771539),(1623,1837535725022232626),(1624,1139548160853287132),(1625,1139547610023387289),(1626,1153061709319676092),(1627,4169428084752130580505),(1628,1130524467044843668),(1629,1153060609002741948),(1630,9445746396616225054880),(1631,572011034853392434),(1632,37480131907821365780660300),(1633,8191210153272293834887),(1635,4685909891720273322016),(1636,4612122914324513988628),(1637,1153060609606910157),(1638,1139534415213011092),(1640,463893304023654407),(1641,1148557009174143198),(1642,463901001544704022),(1643,14026326024),(1644,22541666271252),(1645,391843406902665236),(1646,56630687506451),(1648,33539064520742),(1649,463901001477644326),(1650,60480052543575),(1651,391843405828882440),(1652,1148557008368713906),(1653,314470925785751401493373796356),(1654,54432000286740),(1656,4649011904371877331020),(1657,999919528229519510),(1658,30239120080915),(1659,47832447107091),(1660,563017029335531597),(1661,13503584176538181550119),(1662,1918569481602930360324),(1666,1148557009912447198),(1667,563003286044188752),(1669,1139548160517742780),(1670,9408852905719624155286),(1671,9445818456959444689056),(1672,53332421533776),(1673,62127776063527),(1674,37480869867659605177909324),(1675,69826371084375),(1676,8302034716959037333646),(1677,572017629976780822),(1679,382838957635182617),(1680,123709689569425),(1682,1153060609606779053),(1683,1022438075987951764),(1684,53332622811168),(1685,29319771904421380357472300),(1686,8486263457566811160592),(1687,9187559531922454118424),(1688,30829305680793252013326340),(1689,191870819483724),(1690,76473819184913245789298838),(1691,62129789739056),(1692,53332153065540),(1693,495452587550883862),(1694,495452587550908438),(1695,572013781216305199),(1696,999917878961954963),(1697,67103352950413652806238343),(1698,3542193746401240399948),(1699,18135842874295424141901830),(1700,572024230469533775),(1701,69824827506767),(1703,1918569482702643314692),(1704,1783478785128718412),(1706,824258249557745797),(1707,9408965508355497320620),(1708,27203967239140392348729348),(1709,391847256133115929),(1710,572025878663061566),(1711,459421593857802316),(1712,71939609680763667063554182),(1713,4095641109555126394930),(1714,463904850171043881),(1715,382835107062530056),(1716,67103352950408152362049574),(1717,309519165997544756920166334510),(1718,463901001746030614),(1719,3800421122591875735577),(1720,463901001410486280),(1721,14905532195049400811564),(1722,4685972946511357853718),(1723,56630687957060),(1724,423386197419933721),(1725,391843405828792327),(1726,549493036447842323),(1727,1787996129121157170),(1729,423386199232012307),(1730,9445746397715535364256),(1731,391851654649405465),(1732,67103352950426848959185046),(1733,1328595429071634469),(1734,572013783833829438),(1735,179771359150084),(1736,463922444504588329),(1737,161082346160172),(1738,68726725238869),(1739,1153061709118447799),(1740,26391030824985),(1742,201764276387884),(1743,126457663250599),(1744,279808000370424894123485380652),(1745,69827377856572),(1746,572019281593294880),(1747,116004651442196),(1748,463918595744014361),(1749,60480052510807),(1750,572010485164728400),(1751,572019281593335895),(1752,69823768117495883099472025),(1753,563003286044237904),(1754,247715573369307155),(1755,222852783928994738480156295172),(1756,68723436593188),(1757,14647174208971610841094),(1758,572024229798330447),(1759,572024229798355023),(1760,3099363781346339233798),(1761,1013428127954239648),(1762,68725584339012),(1763,200664764760108),(1764,25993897608793307228454916),(1765,382819713698390024),(1766,53331481591816),(1767,222657547345936),(1768,572019280452378672),(1769,43985028849689),(1770,283753167957860360),(1771,143617668984422448746939432964),(1772,4686026980362446815276),(1773,68726725271643),(1774,68726724976693),(1775,309517654139239919536151314476),(1776,855784546662424726),(1777,27203708975711765798461486),(1778,2576175538829759688598221079699511),(1779,508967236401504301),(1780,62129789599789),(1781,47834124582919),(1782,4575224926977527496773),(1783,436895898468458528),(1784,30829748429675369062522886),(1786,309519165997571786765207502926),(1788,563017031214809165),(1789,6375989316),(1790,13221224527),(1791,1013431976379195575),(1792,563017029469773901),(1793,62125561405457),(1794,120960776315013),(1795,91816603738182),(1796,270245118056210477),(1797,995365344221339735),(1798,67627347927078),(1799,572019281996005414),(1800,558479892791279660),(1802,508950742586228783),(1803,14647106637931078631428),(1804,56630687752199),(1805,56631426015279),(1806,13221568582),(1807,563017030140862524),(1808,508950742452011053),(1809,414377900465774601),(1810,88253614212431009995194372),(1811,14647097629632178044934),(1812,391835709247488007),(1814,62128782958640),(1815,4575283472122610491436),(1817,37936372719621),(1819,463918595878076423),(1820,123616465476733266517180420),(1822,1153060607726960694),(1823,441403896880578610),(1824,572025878461669447),(1827,1148557009375518903),(1828,68725584339004),(1829,1148557009979449525),(1830,4685896367724969664520),(1831,139096677417014),(1832,88859811120683203371794438),(1833,311979932732338774043544043524),(1835,314474250848322724232163868748),(1836,141304223744096),(1840,76473265944723366846775390),(1841,815242802086527030),(1842,68726724984891),(1843,1819484489450373164),(1845,1148557009174118454),(1847,77380661294669605875671081),(1849,445905846972022855),(1851,441397847553171506),(1852,75866884406893704238850142),(1853,26391030702085),(1855,1139541562507640886),(1856,62129655373895),(1858,14905203421280479543300),(1859,37480242588286357860892692),(1860,756688308402839637),(1861,391858252256043027),(1862,1783487578738401321),(1863,1837538475210555468),(1864,15053115172981817532478),(1865,69825297080375),(1868,1783494178157273166),(1869,16980353120),(1870,1992356458997481521156),(1872,38387195229924111663145001),(1873,1153061709319749686),(1876,382836208453361669),(1877,68726725247027),(1878,123315119533106292343693362),(1879,689131017068421252),(1880,1010197458956893768208167018518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c17d836f0355 0xbac1f38249056a 0x77c048808f028e 0x5c40b680950012) (w 0x6f40c9819102de 0x37407183691d36 0x220c3fc880101b2 0x125c451811912f2)) (q (w 0x14ac28f80c508c2 0x1f5c17780190a5a 0xa643da8403041e 0x163c3af400995d2) (w 0x18dc33e83390c3a 0x19f420b89808123 0x2baa04ac4610942 0x1d4404880950236))) (q (q (w 0x121c250867d082e 0x21b441f84f709de 0x642308637107a 0xdbc0878de08123) (w 0x36423b883d107e 0x92204acc630fc6 0x3c10480cf069e 0xc0469a80e9061a)) (q (w 0xb0c4a18a6f03b6 0xc0446540cf8f36 0x43c06783671202 0x2540488801107e) (w 0x1ee4631820f0fc6 0x1f5c00482990032 0x24603b8c168013 0xf7204ac1270fa9)))) (q (q (q (w 0x254007807d05e2 0xd4446f84e90122 0x70428f846117be 0x3f400c85270ff2) (w 0x2441b48946819f 0x6429387f90382 0xa6407e80cf1002 0x1f5c00480c5116e)) (q (w 0x812004c2990ed6 0x4c1e9409184ea 0x252067c395090e 0x35620c8c1c10a2a) (w 0x4fc007420f872a 0x374071838c8467 0xa662ed867e84b3 0xebc252803707a5))) (q (q (w 0x118431b8ab885e3 0x11de3ac8cbe8807 0xfb41eb80551359 0x121c06c87610372) (w 0x14ac004846105e2 0x1ed60a483170032 0x2423087db090d 0x1f840de829a8fab)) (q (w 0xa6e167847b01ca 0x120c3ea87b50fc5 0x36465247b588c2 0x1f6e12a82d68fab) (w 0x3943e086a70535 0x174c2d587be8537 0x11442bb47bf8c02 0x572428c6a70fc3))))) (q (q (q (q (w 0xfb41eb8055112e 0x120c06c82f10ec2 0x1f3409781c1090e 0x1ed41608e890f92) (w 0x149c00480c508c2 0x922160c0190a56 0x21da3dac3011272 0x1fec0078c1906de)) (q (w 0x1f7c2d58a6501de 0x1aac20e8577086e 0x118432985b10ffa 0x13a400c86750c5a) (w 0x20023efc3170382 0x1f7c3b348778d4e 0x14b429583f10a4e 0x1f7e28f82c10032))) (q (q (w 0xd4c30e8e0103fd 0x237c43682d106aa 0x2400c84610c6e 0x209c0c8800e83ff) (w 0x1f40e08c930b62 0x2b842d58d2c8323 0xf540c88ceb0896 0x31ac5758055094a)) (q (w 0x21b406c80df0faa 0x524004801908c2 0xe441ca8317025e 0x7fc28f839107be) (w 0x14ac29682c10fbe 0x6429387f90032 0x14b42958dec8323 0x100a0ffc0190a4e)))) (q (q (q (w 0x1f8a168caeb0576 0x2bb43dc41918322 0x14ac1ca82d1094a 0x100e23086371c02) (w 0x100a3eac5db0c05 0x6400482c10322 0x1184004819104be 0x100c0ff82c08807)) (q (w 0x15cc01b8cd683ff 0x11ec57584c9094a 0x1d843168461092e 0x6f406f82c10a56) (w 0x1ef443687c30a2a 0x7fc2018461176e 0x147c00c85270322 0xfcc3df47618012))) (q (q (w 0x145414d876107d6 0x147c316849710da 0x6429387bd0582 0x240ff8bb70f86) (w 0x646201819108c2 0xe14180890d0c85 0x7fe30f8627061e 0x64606281910f95)) (q (w 0x37c07386bb1d31 0x1d9a14dc4870906 0x6443b542c188ee 0x100e385897e8323) (w 0x190e39c82b906e9 0x380414d84ef05a1 0xa6e2308d4b0c6e 0x64606281910f95)))))) (q (q (q (q (q (w 0x3ab2168c25303ad 0xeb411882fb0e12 0x8c615b8461093e 0xf7c3b0c3ed079d) (w 0x33c08d838d041e 0x13ec0628231094a 0x14ac004819108c2 0xb02067c0190a5a)) (q (w 0x2443414231856e 0x93c704409191ee 0xdc404b870f0166 0xf5c038809106e6) (w 0x6d411883ed07ee 0x1b3437586c90e02 0xd6435d86b30d6e 0xadc062848701ce))) (q (q (w 0x6414d83ad1a96 0x46c23084fb110a 0x2460c88009107e 0xe54107838d08ed) (w 0x646a583ad0122 0x221423084fb056e 0x644004883f0236 0x13ac19d87548123)) (q (w 0x352c0488b9d09e2 0x24631801908c2 0x83a048c0cf0322 0x6404bc52b0a5a) (w 0x121406f84fb0906 0x240c884610122 0x2cc46788848167 0xadc0488483090a)))) (q (q (q (w 0x2400c846109f6 0x83c1e940098322 0x20fc54684a08033 0x95c558409188c2) (w 0x28ba062c2790167 0x243ff40cf88c2 0x6d6047818c8323 0x1212118c4e910d9)) (q (w 0x150c1f3429b89e6 0xcee2a188508583 0x2a921acc3ef079d 0xda450643f780ea) (w 0x13ee2e4824888ef 0xbb213fc27f0355 0x13cc17946c99112 0x3f44ac82ec85e7))) (q (q (w 0x1dae2d981908d9b 0x33923dfcac50fa9 0x76c12447d58ba6 0x1f7e17382ed058a) (w 0x16621fbc2ab07ed 0x16e46b5485183fa 0x221623084829107 0x34c2444c119019d)) (q (w 0xd7c17548cb9a26 0x250e1b282ea919f 0xf5a4a3c5f30d2d 0xa34639497982a2) (w 0x260628a8c0492ff 0x5524d6c06b07a9 0x321c34b4a0d80ba 0x7c46b4a658356))))) (q (q (q (q (w 0x2a963088ce4951b 0x27724f8c9f1001d 0x13bc45c49dd80aa 0x9c455b4ab989ee) (w 0x356c575c2fd15d3 0x2c666e385bc95db 0x1fea58ec4471a0d 0x2cde4178b2b8b52)) (q (w 0xc3a49cc3831271 0x9840c74b65870a 0x2ed62a28c0496f3 0x27525dbc171031d) (w 0x113430349d58712 0x2f0e22083de889b 0x1f425e9c3c90941 0xd440c947d18a2a))) (q (q (w 0x2f661298e1097af 0x11241ea4bdd8662 0x1d9e220876697bf 0x8125fbc90d0cdd) (w 0x74c4274c079b16 0x305e08e8e36909f 0xf5a61acea10941 0xeb461a4c3d887e)) (q (w 0x1dac23087cb1656 0x128c0878a3a986b 0x31562248a2a9893 0x241e3fc89071655) (w 0x30d43dc87e31966 0x31761b78d64986b 0x1914348843114e9 0xe046b287e298cb)))) (q (q (q (w 0x17243fd8c6506de 0x229433788d50b52 0x31963b587cb0c8a 0xe2c53a851f105d) (w 0x319448689830ff6 0x2a7c3374c6588c2 0x31944014a9f88c2 0x188c5d64c35986a)) (q (w 0x241a5d6c2ed17ea 0x2eb2483c3211712 0x1a425c4c32101fa 0xe2c1d686451682) (w 0x2e244808a370fc6 0x241c40185a90ff6 0x1ee43eb83210f96 0x2cda348c76b186a))) (q (q (w 0x118443e88730a4e 0x1a2348c6910ca6 0x1c0c74640698362 0x552483ce51045a) (w 0xadc17e89490442 0x3a3251bc0e50232 0x2d0611689670572 0x1f2a5c4c2890619)) (q (w 0x28de3b58691146e 0x8c25d6c9e30ff5 0x8545d6423181ca 0x1ff41808249061e) (w 0x8c433985af0b92 0x149c31186350c92 0x1f8c54f8c8b021e 0x2a7e34880e5146e))))))) (q (q (q (q (q (q (w 0x9f42aa842516ed 0x43c18781ab0346 0x24341c2809f107e 0x1ff449a87a5152a) (w 0x125c31186470b5e 0x9f629386750aae 0x28f25bbc2691219 0x16a405d87fb0526)) (q (w 0x6140b883e7084a 0x20fc08781ab0346 0x1e9454a890d013e 0x17242e389350602) (w 0x16bc33587fd0b6e 0x1f8c54f827d0462 0x8c63488527146e 0x259c381861508f1))) (q (q (w 0x10845ce427d9682 0x2f4c13e81d31772 0x45c0728485090e 0x1ff423085271916) (w 0x1a443e582310d46 0x19aa118ca370ed6 0x154c14185c711aa 0x21f440186451d46)) (q (w 0x8c63298a370462 0x2cda13ec06f1acd 0x127c00c442588c2 0x44c212852d0a56) (w 0x1f2c037827d022e 0x25fa00cc76b0d22 0x147c53a8cd31d36 0x8c43fc8873107e)))) (q (q (q (w 0x109600c88030c8a 0x6421281191c9d 0x24200cc6910462 0x8c634880918a4e) (w 0x3a6c4af85850ce5 0x643eb836901b2 0x1f2c3488cd90462 0x24044a642318ed6)) (q (w 0xc544b682850602 0xa1608781190fc6 0x643eb86910462 0x3a8c2a988d48463) (w 0x17fc531442598c6 0x11e653a838b1202 0x11e428f8425117d 0x191400c87d70d22))) (q (q (w 0x21f2118c2311006 0x8c443986531916 0x643eb8691050a 0x252416888468033) (w 0x6600c81908463 0x9220c8c5090cdd 0xaa44f042858b8a 0x11e650c8248884b)) (q (w 0x17fe32385090ce1 0x6aa348c3831115 0x4bc0af476b8602 0x21ce18d8632907f) (w 0x2b4a445c5ef18e1 0xc6c52a48bf8a3e 0x13ee32484fa926b 0x19c42e4830108f1))))) (q (q (q (q (w 0x25362e38cca88f3 0x27ba4bfc84f05ad 0x13ec33949e186de 0x2d9227dc90d0cde) (w 0x9742c549ef842a 0x28de02f89269433 0x368252ac51509f5 0x229c4c94a758baa)) (q (w 0xb5a453c389025e 0x3ec4b54a9f839e 0x2cde3118e7892d7 0x35825a0c05f0455) (w 0xa3e05380a3051e 0x1e625e9c54719e5 0x12dc4dd47998586 0x2fd61618d549377))) (q (q (w 0x36c261ac1bd1b85 0xa1c1474c638a7e 0xa2e0dc828a851f 0x2c5a632c1fd19c5) (w 0xebc1034c6f86e2 0x31c61988e52840f 0x42c176851b1755 0x6ec1fb4bab86d2)) (q (w 0x318e25d8c6287ef 0x2523cdc3110f35 0x243423c409581de 0xa060dd828088f3) (w 0x23ea63dc1e50601 0xa1247dc44100ce 0x243433786730c92 0x31f60358158850b)))) (q (q (q (w 0xc3a645c52b041d 0x95c3014c8f8c46 0xc0451987b49927 0xf3c47d83d29467) (w 0x329619a816a91f7 0x69a655cd9d0bc9 0x74c16d4cad82e2 0x154c1c589469967)) (q (w 0x1e603c815e928f 0xd1a65fc4530aed 0x24043ef427f84fe 0x1dfe4a6877e868f) (w 0x128a3efc2bb05b5 0x16a43ff4cc5822e 0x202c72388109997 0x334e2938b36999f))) (q (q (w 0x1e26322878910d5 0x200a66bcb010f95 0x8544c18385140e 0x1fd4196851b09f6) (w 0x332c3f1862d0032 0x337e00c87f4940f 0xc24122862308f1 0x1cee316832d0e76)) (q (w 0xc0c48685c50ce1 0x331c2b24cd399a6 0x1abc6698802998f 0xc0c39d82450712) (w 0x1fd428d832d0aae 0x336239dc62d0032 0xb6a39dc73b021e 0x281a669c9070572)))))) (q (q (q (q (q (w 0x1f8c3e58ccb0e76 0x281e10a82488e77 0x295239dc73b0f71 0x338e4038303048a) (w 0xc0c28d824509f5 0x338e316832d19c6 0xf4a675c1d31ca1 0x19c41c78b37093e)) (q (w 0x7342c085c90b16 0xa62677c50d021e 0x1df415a8615083e 0x334c677835105b2) (w 0x17ac18187fd0496 0x338c3fa87f91c9e 0x642c68e290e76 0xcb40878cd7029e))) (q (q (w 0x107e3eb8ccb0c5a 0x1cee04281090325 0x2da20fc41f19b1 0x6760b8819d1a42) (w 0x107e3f1841f0f95 0x150c66bc0a10355 0x171c1cd858a99b3 0x954126860899c7)) (q (w 0x107e20f87b899df 0x3c5ba81090501 0x222a140c13f0272 0x143434e87d10f12) (w 0x2140de819c8fa3 0x107e2d5841e833b 0xc1a445c2b905b1 0x17441b785a50c4e)))) (q (q (q (w 0x129c44f8843074a 0x1746034cf38946 0x339c4a7833104e2 0xadc45882fb05fa) (w 0x16343eb8c078232 0x301a67fc41f043a 0x46415b88b11616 0x2c2c66d87c69617)) (q (w 0x107c2c68cff19ce 0x1f1e07b8994883f 0x129a20fc41f0f71 0x265608e82fd0082) (w 0x260c585c51b17ed 0x33fe21183e697ef 0x188c31a8b3b12e5 0x25ce31a8b110c3e))) (q (q (w 0x29563e48a1514a9 0x6f42bb84371ba6 0x18843118493071e 0x2ddc3874b118a1a) (w 0xb4c0e7861d0c7e 0x1aec380875f1ca2 0x1bc1d786b70d82 0x18a422f8a551296)) (q (w 0x295606d80e10b1a 0x19bc52a85830925 0x10dc06c8b110cd6 0x143428f81bd0aee) (w 0x33ca52ac32d083e 0x24341818215021e 0x1f8a3e4c36b0f92 0x117c251810f0606))))) (q (q (q (q (w 0x3646e9838f0926 0x6f43e48577086e 0x2c443378d250a1a 0xf9a3e4c50d01b2) (w 0x25341f34b118736 0x2c442498b3b8c42 0x1f2428685430a72 0x107c1968a5501b2)) (q (w 0x643fa85ab0ff2 0x18a450a84788f93 0x132c28d88c30c42 0x155c06c8a55892e) (w 0xdac1814cf38fc6 0x16ac1968cf29a03 0x643fa87c9083e 0x1e5c20b8b148f93))) (q (q (w 0x125258ac4a7113e 0x55a679c5391622 0x4fc0294d0380ba 0x2041de80a50432) (w 0x23c0448b11001e 0x191c0c987c70926 0x11e44868a1d0c42 0x4fc46484928103)) (q (w 0x285452186290596 0x33ca040c1bd0102 0x36404085690a86 0x107c33a86af0a2a) (w 0x16ac3e487e3065a 0x201a040c0190fea 0x16b4196801914aa 0x2042fc86a71226)))) (q (q (q (w 0x2063e4841f01b2 0x19d42ab85ad0d5d 0x34a41b78e908b5b 0x43c0a58bb90612) (w 0x18a422f88f10946 0x36424b84cb1186 0x1f8c293855701c2 0x2042d6832d0fea)) (q (w 0x20620f80190f92 0x1bc53984cb139d 0x1f261f583d28b5b 0x1f5a464c1171a05) (w 0x8544b940818102 0x117c5a1849291e3 0x146c6bd8c890082 0xbf41b987f51a62))) (q (q (w 0xadc08c80191ab6 0x191c23789089227 0x54455549738a36 0x213c35d8e8d045a) (w 0xbf41b887fd03ea 0x46406c89131ab6 0x163406d80e1056e 0x20420f87d70b4e)) (q (w 0x244e0e78c828103 0xf9a040c5a90101 0x1f4440141918322 0x1f4604087e30ff2) (w 0x356a489c2b71225 0x200c322869d13c2 0x1f463e880810ff2 0x132434e85151769)))))))) (q (q (q (q (q (q (q (w 0x125c3e88811100e 0x2fda264c0810032 0x5d41f347d18c8a 0x1e2c62f860482eb) (w 0x1adc1c684a31246 0x34e4178814d02a2 0x125422f838f14e6 0x125c22384cb1186)) (q (w 0x155c06d80e101b2 0x13242c687fd0a36 0x643fa841f0102 0x107e040880285e3) (w 0xbc420f869b0fa1 0x218466787e48993 0x30745f0836f0a3e 0x132440886450d36))) (q (q (w 0x20400c82f10bf2 0x17b42a98d0485e3 0x107c34c87d08993 0x2a6c0c8441f85e2) (w 0x19144c184c9121a 0x6420f88110d32 0x2063eb82f10102 0x1620c8c2551509)) (q (w 0x119c25140598896 0x1ee220fc52b05e3 0x1b3c07540818102 0x6c16b40eb8d66) (w 0x11a46c144c981d6 0x1b3e0dd87928c0b 0x3ac74e84690945 0x260e06180ea9187)))) (q (q (q (w 0x273e1b981ef11ed 0x15ca4f0c0ff0101 0x169421b8b110862 0x57c02a804707ae) (w 0x12541c781330432 0x9c41f4a1d8982 0x13ec1c28c8e907f 0x10c42aa44fb8cde)) (q (w 0x22ac0d585a502e2 0x2434180828f09c6 0x7fe0ff84fb06d6 0xef42d2843500a5) (w 0x284451f8a1c80a7 0xbbc5c788970ffa 0x28443d2428f8982 0x57c44b81cb0ffa))) (q (q (w 0xa3c0078027189a 0x1894314850d05de 0xe3c527846f08e2 0x278409784c11716) (w 0x2fb20e5c7f90102 0x26405b428f8206 0x1dc0298b10816f 0x2e2c1d0800f0422)) (q (w 0x293c23784710c4a 0xc9c4f080810982 0x3fc61d40538396 0x14e04084c100a6) (w 0x49c096828f001d 0x14e04080530982 0x181475882710e29 0x11a408d8cf7150e))))) (q (q (q (q (w 0x253c12982b7109e 0x47454e412d9162 0x4b615b812d0397 0x7d424d86c1089d) (w 0x2c5c54582fb150e 0x74c096837119c2 0x113a096c2b71162 0x2c5c17d86810936)) (q (w 0x213c36083710c7e 0x1fe2108c2b70396 0x115c1f3405380a6 0x15ec65e885b051f) (w 0x70435384c10a1a 0x253a029c08100a6 0x1fe2264c2b70992 0x7fa029c5a900a6))) (q (q (w 0x11bc24641ff842a 0x1b4458544e38a0a 0x13ee32285c30506 0x12822bdc629060d) (w 0x11bc315485b8c2e 0x22ae0358bde912f 0x272e24980d91395 0xbe2c5802f0925)) (q (w 0x303a074c0e9001d 0x263a4f0c4c108de 0x32f24c7c1f7075a 0x1692508c4c1038e) (w 0x28762f88217077a 0x285e4ec836f142d 0x311251fc1191b0e 0x117c5df4a4f8c42)))) (q (q (q (w 0x12fc2868c0894ab 0x191c52b84e29537 0x19bc2c18a4e89c7 0x3112527c50d1796) (w 0x293a52bcb111676 0x3640aa4a4f897e 0x28fc28f84a6953b 0xdc43894a3f8232)) (q (w 0x3ac44d8e7a9617 0x149c4e78a8b0c0a 0x21fa44dc2b70396 0x2cee28d85f90ca6) (w 0x72c302837112fd 0x2c7c426497f856e 0x25fc3f187fb13ee 0xd442e08a1f0b4e))) (q (q (w 0x18d4340836f116a 0x22d659d852710b2 0x22d458fcba90fad 0x72c578884e916b) (w 0xadc302897f05ae 0x1f2c28d88b492ff 0xaa61548248916b 0x2840df80bd04b6)) (q (w 0x1bc03687bd0f52 0xf3c1e9843700aa 0x272c1c78b11075a 0x22d43e685a71032) (w 0x216432386490c42 0x96c5d487d884b7 0x96e65d851b116a 0x1ea63f182831659)))))) (q (q (q (q (q (w 0x35bc0fb8cf701d5 0x1fea3e6c2b70396 0x2c1c3e647d18fa2 0x1f5a3e6c1f7129e) (w 0x1f343e847d986d2 0x1f4630280ea8f9b 0x1ea41a880190f99 0x21ac2e387890c8a)) (q (w 0x1f2c28d88030fb2 0xdd23d4c803196a 0xcf646c89e3067a 0x31223e6c63515f1) (w 0xcb43fd89e30c26 0xb3c4bf87e30102 0x7fc3fd48598c5a 0x3fc2238a6b075a))) (q (q (w 0x4bc3fe84970a36 0x25fc42c87e3121a 0x6bc1a885270cea 0x1ea43e587fd1b4a) (w 0x20ba0ffc7d904b6 0x1eb242cc9e30c26 0x226c09647ad8892 0x383a096c52712fe)) (q (w 0x4b458f486b83ee 0x9243fd88f10fc6 0x172431a864913c6 0x6432986730cde) (w 0x4b670581490a4e 0x19bc04086351759 0x149c096851b1752 0x1ea40ff87cb0ffa)))) (q (q (q (w 0x414249412d84b6 0x278c3e68a3c83ff 0x4b609687f884b7 0x13f2337c5d31a79) (w 0x18c5dc47a99a66 0x226e03189848f9b 0x1fea45ac0991985 0x9c419e48f18102)) (q (w 0x1fea19ece0f11b2 0x272e417897f8b4e 0x331c00c8cc108ce 0x2bd429385650ac6) (w 0x155c09686530bf2 0x19f413c85e095e3 0xf3c033839895f3 0x2a12596c447124e))) (q (q (w 0xeb436185e5047a 0x1c8c39e878b165a 0x17962238d150e22 0x2cb6329892115e9) (w 0x18b459686750d5d 0x2bc62ab812d15e2 0x149429085e515e9 0x643298af10a4e)) (q (w 0x2bc63e58557025a 0x1e2c35b8cf71cfd 0x19c11183ad0d86 0xf646e683cf14c2) (w 0x174430483f10a3e 0x11142b383f50c02 0x194c694852715ea 0x1f2c2ab812d15e2))))) (q (q (q (q (w 0x19c3cb878c888b 0xe3c1fa8a730d86 0x119c24e84930bca 0x29ac1d683a708be) (w 0x1e5e223856109d2 0x7342c585810b69 0x1824116838f0b6e 0x28ae14f806d1456)) (q (w 0x1e2c111859b0d85 0x17c1f986b70c12 0x126449383cf00ce 0x1494293861708d2) (w 0xeb424e8b148447 0x9e41eb8a6b00ce 0xe3c42186130cfa 0x6ca421c45f0926))) (q (q (w 0x10fc578c7110dce 0xe3c69c8c551086 0x272c22f84670926 0x2bd43fe851b01fe) (w 0x11142ab812d0ca6 0x3a421c7cb0292 0x1adc4f38011042e 0x1b3c3748245048e)) (q (w 0x272e3d286050366 0x1acc2bf80c70c39 0x334a063c3990e7a 0x2914063801d003e) (w 0x1ea423884d51396 0x29cc1c783f10926 0x29ac1d783a7074a 0x1fec223856109d2)))) (q (q (q (w 0x1e5c251810f105e 0x640a4867501fe 0x32a419340c78ca6 0x43c31682ef1396) (w 0x1e5437881b289ab 0x243410a89e69397 0x16dc338836b06c6 0x13543f189cb0d86)) (q (w 0x1604063805502ba 0xe9c1d787fb021e 0x29ac41784a3074a 0x191427480ff0f2e) (w 0x1abc2b08a2b0cea 0x194c42185f9088e 0x155c096862d0032 0x1f2c0a48445035e))) (q (q (w 0x6ac11287fa818f 0xf9c1c580a7138a 0x146c07f89730d9e 0xfa41118a2b0f4a) (w 0x200c2f285f90c8a 0x1494290855d15ea 0x1f2c063851f0a4e 0x4b431680190ca6)) (q (w 0x31e22281af0aae 0xeb422f8bbf07a5 0x149c4bf8223905e 0x146c3298af50ffa) (w 0xeb408588f0844b 0x146c11289290b5a 0x132c3e587b900de 0x4b43168497018e))))))) (q (q (q (q (q (q (w 0x18942c540c78aae 0x185c26d84a6844b 0x26e21b1c82f075a 0x11541f344458142) (w 0x16b6189890e89ab 0x119c3818dbf0ea9 0xd8e41783630c26 0x29aa2f2c5b1018d)) (q (w 0x111c28d80ff083a 0x1e5e06385e50ffa 0x21fa421c11b1c2d 0x17e429386530a36) (w 0xe624b9c79710ff 0x26e61ea83cf002e 0x127c1d68cfb05f9 0x1d043c58d151372))) (q (q (w 0x14942938d510e46 0xf3a4e5c4470a42 0x159c4e583f1083a 0x6432987fd088e) (w 0x1e5c06382b712e6 0xf04438820a883b 0x27144a383a1001e 0x191436483470cd2)) (q (w 0x200c0f081050106 0x20e10e88b70fae 0x125c28f8527083a 0x3a8a105c0c70f2e) (w 0x35421a3c51f0d36 0xfc41e0c9b90e82 0x277c3f1441d879e 0x31c10587970a3e)))) (q (q (q (w 0x107620e85668417 0x20a2010c3ad0041 0x642d8841d088e 0x31c10585270042) (w 0x11a474540218f2e 0x1c603886cb0d6e 0x272c1f98609015a 0xf5400b887f0ffa)) (q (w 0x194c1d68e19079e 0x524063821d0032 0xadc3cb80210aba 0x1c2105c0c707ba) (w 0x38641e783d5002e 0x82c0414071875a 0x149c28f80c7092e 0x187c2d240838f2e))) (q (q (w 0x1f8c2d588a68417 0x1e5c28f80c7068e 0x19140418021035e 0x863cb85271006) (w 0x194c57a84fb0ff9 0xeb451f40838cea 0x28bc52a83ce883b 0x1fec08c83ad0a36)) (q (w 0x132c04184470f72 0x2042ab862d092e 0x1ea227dc021059e 0xe32334c60107ea) (w 0x30f2364c0e101b6 0x1c046738723003a 0xe9c698820500ca 0x1252102c041075a))))) (q (q (q (q (w 0x42c28d8a990916 0x13ec3ec87d70996 0x31c2ab862d092e 0x19a42b3448b8042) (w 0x19a6293880289f7 0x812365c0210f71 0x129c251827108ce 0x8744308c590c0a)) (q (w 0x19a43658119018e 0x25ec48042058916 0xc74161831106ce 0x19a61888baa8917) (w 0x126630b84990b2d 0x200a3cbc9210105 0x814063821d06c6 0x23c21b1c7971a52))) (q (q (w 0x1fb21b1c3630042 0x136a3cbcaf3117e 0x127c5dc80150ee6 0x13ea26dc15302b2) (w 0x136a3b9c5210a4a 0x36c71c44db8e12 0x1dca26dc4db01c2 0x126426d8521087a)) (q (w 0xd1c3cb8e6b0ba2 0x31c10e80190ca6 0x200c365851f040a 0xd1e1b185270fae) (w 0x1744410844709f5 0x2b4c32286970d36 0xd1c3f588250712 0x147c29385250a42)))) (q (q (q (w 0x64329808106c6 0x1f8a1a3c2050042 0x17943fe4363840a 0x3e407444999242) (w 0xc443cc879b0712 0x126429388030fc6 0x3a61a38205018e 0xd1e28d810b0d9d)) (q (w 0x20e3658c690105 0x132c44f814f0445 0x125c1048a130ba2 0x183459942238562) (w 0x3c5ba8b7307ee 0x1e4c142810901ee 0x1ff428d82b10446 0x155c31688030f4a))) (q (q (w 0x6c40d78021018e 0x20c1b186cb01d2 0xf438282028447 0x383c44f8ac70e6a) (w 0x146c2e9825b067a 0x88c2fc88030d5e 0x8742ab862d0106 0x38f2041c205018e)) (q (w 0x2992111c65315ea 0xe2428d87a50502 0x17e440181af0c8a 0x88e28f85270446) (w 0x20411180830ff5 0x6c41028021018e 0x19a41b186cb01d2 0x4b2010c0c706c6)))))) (q (q (q (q (q (w 0x2552041c0210bd6 0x286401740c7875a 0x2c440de833a805f 0x187c3108647005e) (w 0x14342e08c3f1962 0x20c3538ba90106 0x20e01087f8805f 0x171c50889e107cd)) (q (w 0x16d2074c50d188e 0x2fa2017c62d005e 0x11bc4b0412d8ba2 0x3a607487b8840b) (w 0xc3a111c13f061d 0x2a445174045808a 0xa061268a3c84b7 0x2762142c01d07a5))) (q (q (w 0x200a19dc117076a 0x8472c808301d2 0x276417b859c81d3 0x19fa1b1c5d3067b) (w 0x1ff21dac5d3154a 0xbc2d883ad06c6 0x7b463b436381d2 0x1ff43f185d30b3a)) (q (w 0x1ee401785b1075a 0xd8e074836f06c6 0xbc2d883b50ff9 0x200a074c0e906c6) (w 0x847274363947e 0xed60108e5906c6 0xfde426867b13b1 0x12661d681191ab6)))) (q (q (q (w 0x1adc220806507a9 0x9c410187010e46 0x33942ce86110cfe 0x174c210833b1a2e) (w 0x33741da84990ffa 0x80e2d8821d075a 0x122c3f183ad06c5 0x8472c87d71006)) (q (w 0xd8e01780e90406 0xed608c83f71b0d 0xed43eb86690fc5 0x3a41b18203075a) (w 0x1941e9402f805e 0x33c43b686b70726 0x129c233841b0a62 0x46470c86b513b2))) (q (q (w 0x1fea074ccdd075a 0x864111402f805e 0xbc01080528407 0x14e1958baa8043) (w 0x24041bf85890ce1 0xe8400783e7143a 0x18a4238846f0736 0x41443c8b8b0c42)) (q (w 0x14342c086530982 0x18b40294223859e 0xbc04180210446 0x2ea4010405385de) (w 0xdfe1d0858a86c7 0x285409f82e1001e 0x198c48089a113de 0xb0c01785810cce))))) (q (q (q (q (w 0x1f1c11989ee87ef 0x29a43d281c9068e 0xfdc17581cd03d2 0x1f2c3f187fd0586) (w 0x14343dc83630d4e 0xbc04180210446 0x86010810b00a6 0x82029c1e906fd)) (q (w 0x17d2010c02f0b56 0x12c414485a3085a 0x1a4c34a8621191e 0x20e6cf830c805f) (w 0x2e1a111c629169d 0x12cc25442898972 0xdbc615434788da 0x13321b1c30d1b12))) (q (q (w 0x23b4242437f88da 0x122e07086ba87ef 0x3aa24cc1ef1bad 0xc3a26dc6bb1d32) (w 0xfcc2de44fb826e 0x2dc4208885a8a1b 0x126453b82fc8a63 0x162615b80db01c2)) (q (w 0x1fda280c5011809 0x17963fa85b18042 0x17ae0ab8b5907a9 0xdc03282b71b91) (w 0x18360a9815905b2 0x8aa331c051061d 0x281c2d24667958a 0x14fc2ba46698b02)))) (q (q (q (w 0x140629a85008d97 0x1a0a382c53f1301 0x812384c5290bb2 0x24843fe42058a0e) (w 0x191435747738ff2 0x1232339c6730ce2 0x2a7a3c9cb110a16 0x1f44461479786aa)) (q (w 0x1e6e27683de8f33 0x121401b801714e1 0x1f460a981590912 0x35a3f5c10b178d) (w 0x216e23a82cb027a 0x21863f380190fc9 0x179443fc0090fed 0x230e2258a2a917f))) (q (q (w 0x23b638a87870b7d 0x220a478c52710b1 0x129a4b0c63b0c72 0x20ba4b9c9d914fa) (w 0x201a4bdc4670a56 0xdea403c0190042 0x1344250437b8a9a 0xfc43b0498188ce)) (q (w 0x2206440852e8ec3 0x26865b883a9079d 0x2fba4e5c5c70b15 0x39c54049df8a3a) (w 0x326a4f0c2b701be 0x10d60d5842f086a 0x1672503c0df1c4d 0x1212508c2010762))))))))) (q (q (q (q (q (q (q (q (w 0x285606f8a1388ca 0x12bc054842f0349 0x286621781aa8153 0x276251fc4230789) (w 0x29162e98c191706 0x3640a88a2915ed 0x295656582a09453 0x29a61c885b91081)) (q (w 0x195e30a865705b1 0x286a53ec50f0929 0xfec2ba4a818a7a 0x295c0c58cbc87f7) (w 0x2a4627f857494af 0x33123f5c50f0fd5 0x13e436084670a56 0x1da407080e501b6))) (q (q (w 0x10245eb865c953f 0x50c5194aa58b6e 0x2b4e25c84a89597 0x233625d81311199) (w 0x29a2579c5510961 0x38c3604a6989ee 0x12cc2484b1581ba 0x2cee25a8490965b)) (q (w 0x282a5a1c0890319 0x28d43344a0b81b2 0x46c107848296e3 0x14942908a2f023a) (w 0x9744f94b75905e 0x128212ec2630b16 0x1582131c4671bb6 0x29f24f9c4470a42)))) (q (q (q (w 0x14d45fe4a7d8982 0x2e1e30984a49707 0xee431584e507cd 0x169c2e74b8b8b02) (w 0x315c0f480531592 0x11c41a54ac98b02 0x36c35b447198da 0x2ea634f8bb4971f)) (q (w 0x160e24a858310cd 0x159a433c3a70ea1 0x2d25d6c43f09ea 0x129a214c0bf0852) (w 0x11b459d4bbf8a4a 0x2f1e28c848c9677 0x12b426e842b1621 0x12ba215c46d16ba))) (q (q (w 0x2cd25ebc42d0862 0x36c2454b3580de 0x147c03785ea8917 0x27a61dc89e897c3) (w 0x12624bec05d12f9 0x6e404a4be986a6 0x63c4df8192812b 0x26fe57582fa831f)) (q (w 0x1d9a5f6c3eb0731 0x14d461c47678876 0x1144354857097df 0x2fde2a48b108d53) (w 0x29f2602c507091d 0x93416e4a7d81fe 0x9c4a04c09849e 0x29f45d18167091e))))) (q (q (q (q (w 0x12b24a0c1c70a1e 0xe6c5fd4c0f8256 0xf9c28b848c97f7 0x116c5b04c1d9622) (w 0x30ae09d800e96c3 0x12a61dcac316b9 0xefc5e8404b885e 0x30f615e849897a3)) (q (w 0x30fe1b883731561 0x18225fbc54f17ed 0x5bc0c64c45853a 0x35e16680d6988f) (w 0x18aa166c79307cd 0x33406884ab09c2 0x10ac06a862a819b 0x334247849109be))) (q (q (w 0x22f2066c58108da 0x2fbc5c1848f17aa 0x11b44f482cd09fe 0x2e00580cc81a3) (w 0x12c2066c4b301a1 0x17435d40d18286 0x1c0452840d580ca 0x83a166c2fd05f6)) (q (w 0x215c424442b8752 0x302a270c4270846 0x2b42380c5a90b5e 0x121a3c9c5e90a9a) (w 0x21260ec83950036 0x1a024b8c39112e1 0x1cc05b4ad195f2 0xf5c01d83b695f3)))) (q (q (q (w 0x6ec5654c49879e 0x14a421c85609597 0x196c06289fc989b 0x18dc41e88df0662) (w 0x38c5388482818b 0x31de1df84ac98af 0x320e165813d0615 0x218a443c0ff110d)) (q (w 0x22f45f948638212 0x300443148bd9802 0x242628389089913 0x2eda654ca770ea9) (w 0x6c442e4bb78a0e 0xf545f683d290bb 0x32d604c80ba9963 0x2bda65dc64b1815))) (q (q (w 0x1a6c2e14cbd8742 0x31cc14688f88b87 0x2d22660c6450d26 0x11b425a8bd5117a) (w 0x1a6e34d8cc0917b 0x1d521ddc1410775 0xa342fb4bd581aa 0xb420283a29987)) (q (w 0x2e3e0708b8e880b 0x22c2207c40f0a61 0x14c64c280e1002a 0x2fb24c2cc530815) (w 0x7c12a850d16da 0xe947038b1296db 0x50c25584af0c52 0xa36146830e98a7)))))) (q (q (q (q (q (w 0x11d45c580f510b5 0x331616183bf001e 0x172c2e383810ca1 0x162a663c3e30692) (w 0xf9c6638c7b98f6 0xb8c42d4ccf8c8e 0x33161f18cc485c7 0xe1c49281e50b15)) (q (w 0x33141f38651198e 0xd244aa838f199e 0xc4c187862b0f82 0x3c641813d08ea) (w 0x16841d282c30b02 0x16ac3e783b9077e 0x26c431549258b4e 0xe1c1c081e70b96))) (q (q (w 0x25541c7858b1626 0x16841d282c30b02 0x2fd43e081e90772 0x79e2d585a70f9e) (w 0x16dc6d1835116a1 0x20a44aa838f0b16 0xb0c2c0882703ce 0x2fd43e081e9074a)) (q (w 0x79e2d585a70f9e 0x272a3e7c4731239 0x1f3c1cfc3e7073e 0x160449281e903ce) (w 0xe7a0f3c3b90586 0x25543dc439f83d2 0x1a045988754904f 0x209c3d987d301aa)))) (q (q (q (w 0xe3c1e983cf0876 0xdbc31a8c7b0182 0x18ac67483e90b8e 0x11d41f38313061e) (w 0xe7c0078c83027a 0x16ac16185810f9e 0xee41df85a1074a 0x7944a140c183ce)) (q (w 0x5cc328838103cf 0x3d4362830f0c56 0xb0c2c0813d08ea 0xd941808b128d8b) (w 0x7a408387b385d6 0x168416186c5001e 0x1b1606083e3077e 0xc43e9c5cf0b15))) (q (q (w 0x27c40f489c914de 0x169c16185811906 0xc43d948278b42 0xb0c2c081e90b16) (w 0xb8c2c547b38b42 0x3c1d184751716 0xefc16185810f66 0xb8e06086c5104e)) (q (w 0x10dc1e689570aed 0x1ece48882ea8747 0x1b1417185850b9e 0x3041df85a70586) (w 0xda43e940c18fea 0x14e468c42e385c2 0x21fc66546c582e2 0x30606087d38fea))))) (q (q (q (q (w 0xc04187804f1151 0x209e16181e903ca 0x4e400783a105c5 0xc3c02783c307c2) (w 0xb0c2c08385060e 0x25642d385a10182 0xb0c4138b6a85c7 0xb8e17180c10b42)) (q (w 0xf9a183c8270b15 0x32f402984df080e 0xe6c66383068787 0x4f4636830f1716) (w 0x22ec31583c3001e 0xb8c1df83b908da 0xb0c2c085a10182 0x145c2a886508183))) (q (q (w 0x1394236839b0926 0x11c425884e51696 0x18ac060813d18da 0xb8e2c082c308da) (w 0xbac33284070b9d 0xc1e65e81e900a6 0xc3c21886891985 0x51410c84b10b4a)) (q (w 0xc1e08683068787 0xc1c00780f905c5 0x1604236862b0786 0xb8e06085a70586) (w 0xc1e0f2836705d5 0x92433482150519 0x79c146c0c10586 0x160407c82c308e2)))) (q (q (q (w 0xd145b882488787 0xf0e09c83c2880f 0x79a218c64d13cd 0x2b2411941e78586) (w 0xf0c146865107c6 0x16a42c082c30c56 0x11c60f4823287c7 0xd141a482eb061e)) (q (w 0xf0c060843107c6 0xd262c082c30c56 0x19a41a2898d05d5 0x79c1a4859f0432) (w 0xb0c31583c30182 0x124a0f3c3130b02 0x17c458883e70a2e 0x192418386690492))) (q (q (w 0x18ac06081e70c8e 0xb9a0f3c5810586 0x18ac0f38965080e 0x79e06082c30b02) (w 0x132c0cc81bd1b09 0x102428c83fd092a 0xf9a0ccc6ab0b9e 0xb842c5819919c6)) (q (w 0xbaa0ccc46f1622 0x17c4189819908e2 0xa3412485ef146a 0x16a416185810cd2) (w 0xf0c17180c10b4e 0x794640419983ce 0x17dc1c0820283cf 0xb0c10c85a505c3))))))) (q (q (q (q (q (q (w 0x91c1f080c10b4e 0x16041cd81e70332 0x3c0f488ce868b 0xf0c1618199068a) (w 0xd162c0839b03ce 0x91e161824705c1 0x1694123813f0519 0xd14086800f0432)) (q (w 0xf841e180c10b4e 0x91e2c0839b03ce 0x17b4345889707cd 0x22fc4008a591006) (w 0xb0c1b785d10ffe 0x160410c85a5048e 0x80c2d482e30182 0x4cc51642e18586))) (q (q (w 0x17241b081988267 0x7a40298ac905d6 0xb84007810d17ea 0x16a41618581048e) (w 0x343432840538786 0x18ac266834b09ca 0x43623a89ed10b6 0x2fd41898133001d)) (q (w 0xd9414641338586 0x16b4086419986be 0x16a41618581027a 0x4ca086c0530182) (w 0x50c3fb413381e2 0x91e02987f50012 0xa3401a832f120d 0x7340f481e5001e)))) (q (q (q (w 0x434175858d05de 0x1fd400487f70586 0x1f2c0cc806f00a6 0x43638682470b56) (w 0x17441b78a591cc5 0xb0c17785a5061e 0x66410c89108333 0x20040608581021a)) (q (w 0x4cc487410d848e 0x4343dc83130267 0x4a4099410d848e 0x1ffa099cbf50626) (w 0x332a086c5a9021a 0x10040f34199848e 0x14ec14683e706ce 0x12c426686490ad2))) (q (q (w 0x1f3c23a89ed0c56 0x332c0cc8133117e 0x4342d480c100a6 0xc3a123c5810586) (w 0x3c10c85a51986 0x66445f87cf073e 0x4342d380c11996 0xa3612385810586)) (q (w 0xb86336856b0ce1 0x240417085c90601 0xb0c2cf85f1061e 0x14ec25784b10c42) (w 0x4340cc88bf051a 0x8aa171cccb0182 0x2e2197c7a114a6 0x1f2a05cc0a108a6))))) (q (q (q (q (w 0xa401180b9065e 0x7a42e482eb0566 0x864480800f05c2 0xb8c2d281ed042a) (w 0x14ec25884af0c42 0x332c0cc8133117e 0x4342d385ab0182 0xa3412385810586)) (q (w 0x3c0f487b28047 0x169410a82191202 0xa3401184cd17ae 0x332c0cc8133117e) (w 0x4342d480c100a6 0x8e12385810586 0x8642d2868d061d 0x1f3c2a6839f001e))) (q (q (w 0x3046658199117e 0x91c2c082c3021a 0x392c26640298046 0x8c3228029095e) (w 0x332c0cc8133117e 0x16a40608053021a 0xa643f87f48047 0x2f9a029c629178d)) (q (w 0xf9a05cc219077a 0xcc405940c18a16 0x4364a282ec8167 0x34aa099c61b0d71) (w 0x34a42b1856509da 0xbec52882fc8333 0x145434e8cc0842b 0x91e62b84888433)))) (q (q (q (w 0xd62146cbef1a41 0x1d8436089170726 0xace2ef89f50e26 0x126c15e8d63023d) (w 0x2a1c12d852b0566 0xb8670c83ad107a 0x181441784670565 0x386417083710cf6)) (q (w 0xfbc64b42b3875a 0x27f2170c761122e 0xcbe41e82e384f2 0x37fa1a2c16f0351) (w 0x7144b543498a7e 0xd660e18cd88697 0x293a1b0c6a51535 0x11cc5c143678d4a))) (q (q (w 0xef623a8c0e8727 0x13821e1c46d1659 0x130444343e38a9a 0x101e23789088803) (w 0x10d2204c50509c5 0x187c21844358aa6 0x11c60dd8a328863 0x2efa24dc64513bd)) (q (w 0x36c3ef44df874e 0xc6018883e89c3 0x1872271c21d1185 0x14ac1ef44e59abe) (w 0x1416747879515a2 0xd546d182551205 0x220c27c89168a2f 0x197a2b4c7110ec6)))))) (q (q (q (q (q (w 0x9622b5c63909a2 0x167e0ac8157022a 0x36d22e7c43f1bdd 0x19402e838d04b2) (w 0xda40c9459f8b3e 0xa43ff43698a2a 0x17de56d82268be3 0x191e199833105f5)) (q (w 0x194628784bf1751 0x2f2a332c53d17f9 0x3dc60d46698d4e 0x14fc1fd8a0081ef) (w 0x64010880887f7 0x1a2e47686008d13 0x2b4a346c1a11101 0x30ca35ccc15078a))) (q (q (w 0x1c3631083e1182a 0x27f23d0c4151c81 0x20ca209c4130822 0x9e42ce47b3921a) (w 0x6e465647cf84e2 0x18ca413c54b0fbf 0x14e454843218642 0x20fe29f88bc9067)) (q (w 0x16a438086210d71 0x1ae629e869f0972 0x30e423981951845 0x14f42b883e307ce) (w 0x1ae20cac69f0972 0xf8c61346b987c2 0x1a7c25c850307ce 0x6542ba45038a7a)))) (q (q (q (w 0x14f434f84b90a06 0x33fc50041958d72 0xd243f8450387f6 0x1c060fb884a8d73) (w 0x1eba273c17109cd 0x188c347484b8362 0x192c2a5869290b7 0x16e02d822a8a97)) (q (w 0x13fe23784ff10f1 0x1054443c4d10f51 0x149c5d38d8c912f 0x3c44f848a9875a) (w 0x83a45dc2c30202 0x1224242846308ca 0x233e161830a9187 0x12ec09584751471))) (q (q (w 0x241e28d8b0e91db 0xf7c63086df0681 0x242630d846308ca 0x1f360a987cd02b1) (w 0xf5248ec527065d 0x1e3439180d50f92 0x2bf23c6c5e30f16 0x264417d47c9874e)) (q (w 0x250e1ce8494924b 0x252a154c2af0551 0x23241c64945886e 0x245c059865e9193) (w 0x2244cd49578c6e 0x180421d871092cb 0x50c01747119b2a 0x12c42d18696805f))))) (q (q (q (q (w 0x263632286b092d7 0xf7a03cc0fb00f1 0x9bc2ce4991881e 0xfbc32d459d84d6) (w 0xf024cdc4f50ac2 0xe446e949b18ab2 0x2d642cd49c9887e 0x186c22f861705fa)) (q (w 0x277e2dd8c449397 0x2b8410749f198c2 0x28ce2918882945b 0x2832527c06507ad) (w 0x143c5ed4a0d822a 0x2a461f28cba94a3 0x1804303825114a9 0x4646ba8d7884a3))) (q (q (w 0x2a6e098815e94ab 0x1442564ca71090d 0x20e250cc1311432 0x17da41ccbf50252) (w 0x15044ff45f783de 0x1f862a087e093ff 0xcfa49dc3f11275 0x2b4631f82bd06e2)) (q (w 0x234a099c1330395 0x1fc19348d38d4e 0x1e62569c15f02c2 0x141c4d94995932a) (w 0x1a442a981a88a0f 0x2b6e49d88b89367 0x31da011c0230fad 0x1c5c1504afd826a)))) (q (q (q (w 0x2cb615f8c3c9627 0x2cc616183131895 0x2a425a5c5951261 0x3946644b518a8e) (w 0x2dc6286848896d7 0x8a25c1ca77168d 0x45442788b1029a 0x23dc6b683710222)) (q (w 0x14e42734b8b83ee 0x7f4632827a89cf 0x14e61b982730bbe 0x2af25d3c53114ed) (w 0x9c45ec4abd86a6 0x2ea617e82fb0c8e 0x68a105c20b0d2d 0x35f2219c1a70866))) (q (q (w 0x2ae42424bbf8576 0x1f146b38810978f 0x205c00488109797 0x368c12a82dc97b7) (w 0x2446534be786aa 0x1a2634488128123 0x6aa5fac4031079 0x3846db4c0f809e)) (q (w 0xb6406d8d469837 0x309e213845c9847 0x3a61cc4b90ff1 0x232239dc73b0f8e) (w 0x309a3e3c0e101b6 0xc6c3dc43ff87fe 0x50c14685729193 0x1f1c3e64c278a7e)))))))) (q (q (q (q (q (q (q (w 0x1f36085890e8f8f 0x25de00c89771001 0x3e616380f905d5 0x3aba61ec05502ad) (w 0xbc2622c15f00f2 0x12d424642f18a42 0x23144a14c4b88da 0x284551494387ce)) (q (w 0x1c1e38381609547 0x315e08e83af094d 0x377a636c5511875 0xf44f04c77869a) (w 0x2d5e35b8b5693c3 0xadc17d89e105f1 0x31ee09a800e93c3 0x320617d8b2d05fd))) (q (q (w 0x2fa263dcc7b16b9 0x320e16b8be986aa 0x2d7663d812b16b9 0x301255dc1311575) (w 0x6fc57c4c0588de 0x2e7c5c9870695f3 0x85c4f34707837e 0x221e44385649727)) (q (w 0x6a25cfc6991981 0x2d0a63dc09f0716 0x5b463d8a7b12b2 0x22453d4b4381ea) (w 0x2e4a0c6cc7b031a 0xd7e4ac836506be 0x22025c9ccdf0fed 0x110c1ef4c978c7a)))) (q (q (q (w 0x1fe425c87f68887 0x17b42a688f8994f 0xadc64182fc91f3 0x32b61d78cb09907) (w 0x197265dc4590aed 0x1fd23edc3550fb6 0x16243874cc381ca 0x162615b8797129e)) (q (w 0x29d218fc31f0fad 0xfb6301860907da 0x12aa662c50f01ed 0x2a42663c4750276) (w 0x26e229bc5a90a6e 0x14646254a918b72 0x333e5fb88bc9993 0x274a64fcc9f1179))) (q (q (w 0x18d436349d38742 0x12ba307c68f0c1e 0x2b6470a437f86fe 0x3fc25b81608d8f) (w 0x29be53787d695b3 0x1242669c55319ad 0x3840aa4cd78c42 0x228c3eb4cd980ca)) (q (w 0x14b41b985689147 0x27f452c8c6f1bf2 0x181a2b4c6371a2e 0x28fa563c5db158e) (w 0x2244cb80b5008e 0x2c8c48b4cdf8096 0x18dc27982e11c3e 0x32f2591c5290a46))))) (q (q (q (q (w 0x18ec5df4ce3918a 0x1fae3f587d699d3 0xc82085c10b0fad 0x115c4694cf38d3e) (w 0x2f5666e8bd491a7 0x33ee28c839b0929 0x1f5a60bcc17140d 0x25b43eb40fd81fa)) (q (w 0x6b40bd81aa92db 0xb1e16387d682f7 0x152a681ccdd01a9 0x2b143034d058712) (w 0xae46114d078bb6 0x18dc1a683531a13 0xed61d683b49a2f 0x277a51ec2551479))) (q (q (w 0x11041eb4d19888e 0xd943eb4d1d9276 0x76e0ed87d686cb 0x1f5a172c2e50fad) (w 0x78c3eb42e985d2 0xb9e17387d683c7 0x1f5a18ac3150fad 0xbac3eb4105820a)) (q (w 0xbb617687d685d7 0x1f5a083c1070fad 0x3c43eb40f581ea 0x40608087d681e3) (w 0x1f5a0efc1df0fad 0xc4c3eb43118622 0xb0e16187d68627 0x1f5a16fc2df0fad)))) (q (q (q (w 0x7843eb42c5858a 0x7960f287d683c3 0xcb20f4c1e90fad 0xb3c192432d859e) (w 0xca61678328864b 0x7aa193c2cf064d 0xb3c1b641eb859e 0x243e48787d686db)) (q (w 0x1f5a4acc9590fad 0x24043eb4a25944a 0x2a6654c87d69203 0x1f5a53fca7f0fad) (w 0x299c3eb4a6d94da 0x2c3e58787d694cf 0x1f5a4afc95f0fad 0x24443eb4ad595aa))) (q (q (w 0x2f3e5e787d69223 0x1f5a43cc8790fad 0x24143eb4bc5978a 0x228645087d6920b) (w 0x1f5a62dcc5b0fad 0x9943eb4c319862 0x348e6f087d684cb 0x1f5a692ce630fad)) (q (w 0xb3c3ee4a7b94f6 0xc7618e87d68fbb 0x1f5a366c6cd0fad 0x2eac3eb447788ee) (w 0x2fae5f587d69757 0x63a040c2cf0101 0x7fc3eb418f859e 0x79e0f387d683ff)))))) (q (q (q (q (q (w 0x26121cfc39f0fad 0xc1c3eb4985859e 0x43608687d6860f 0x1f5a5d8cbb10fad) (w 0xda43eb44ff89fe 0x233e46787d686d3 0x1f5a5aacb550fad 0x32443eb4907920e)) (q (w 0x22ee45d87d69923 0x1f5a41cc8390fad 0x1f343eb4b319662 0x16b62d687d68f9b) (w 0x1f5a167c2cf15a5 0xc843eb40f981f2 0x1c1e38387d68643 0x1f5a569cb430fad))) (q (q (w 0xd7c3eb418d831a 0x1f5e67987d686bf 0x54243861b12cd 0x16a44044017802e) (w 0x106c440480d901a 0x2d0e31b867f107a 0x33ce20987a107a9 0x482694ca7702a9)) (q (w 0x2a3416e41218db6 0x18b427146db81ce 0x28141ea4a8d8bf2 0x73c16e4a058456) (w 0x34b61b8884e9a57 0x378a659c0e11965 0x180c6ed8331158a 0x27f452c8da31a92)))) (q (q (q (w 0x1a52699c6371bf2 0x204a4c6c697131a 0x18aa406c80d0032 0x29ea69ac64d058a) (w 0x17d24f2c95913ca 0x11b447145f5946a 0x13044a048e38966 0x63463d89589283)) (q (w 0x267e081899e831b 0x34ea51ac1bd1a1d 0x328c2b44a5594aa 0x31ee6308a588ad3) (w 0x1792334c5c10cd1 0x1ae440a4d0f892e 0x179235cc80f103a 0x1fe43f187f50692))) (q (q (w 0x343c400480f8d72 0x64400480f901e 0x1e941ac85109a1f 0x181c21b844b0aee) (w 0xd0c5104d398ffa 0x50c0d382490c92 0xc221a1cb930a7e 0x8be3f1830f045e)) (q (w 0x287c258842f0a21 0xd0c2e2822f0c52 0x50c29f81ab1a72 0x3252117c7e31726) (w 0x383a1a1c2b50c46 0xc3c4d387fb0d1a 0x12ec3dc80e50686 0x1e941ac85110ae6))))) (q (q (q (q (w 0x10dc21d83ef0896 0x1ff430186070b6e 0x14fc687822f10ee 0x50c691821d0ff2) (w 0x1f8c23d88011726 0x309a117c7f9037a 0x70446684bb1432 0x1bc03687b90f4a)) (q (w 0x14fc11787cb0456 0x11ec4008b930ff2 0x9c413c880f0fc6 0xdbc134837304da) (w 0xd0e4a28572845f 0x1f2c0378157035e 0x43c1d28b7f0b56 0x27a429f8a1b068e))) (q (q (w 0x1aaa1acc46d0966 0x34844c285770b8e 0x144c24383e7071e 0x6bc258845f08e6) (w 0x9f43d28159021e 0x16040118a8d01ca 0xd643fa86750a7e 0x1bc2d487ff0ffa)) (q (w 0x144c205442f8f96 0x139a046c08d0b96 0x2341f384e788e6 0x43c3468b370606) (w 0x1e94072832d04fa 0x10dc21d844b0046 0xf4c4a5838f0722 0x1f2c037842f074a)))) (q (q (q (w 0x1fd40a48557092e 0x16ac2d487fd06b2 0x176c14e8dd8811b 0xdbc34189cd0d02) (w 0x2344184868d03da 0x16ac1f887cb065a 0x18a422f8485090e 0x16a40a484970962)) (q (w 0xf743e5430381ca 0xc0c087827d07bb 0x23420683b90046 0xd643fa85570b1a) (w 0x3432046c7fd0a7e 0x50c04688030446 0x5242d48023065a 0x16844484223843a))) (q (q (w 0x50c04688030446 0x5242d48023065a 0x16ac3e5408d843a 0x6da046c08d0447) (w 0xe54181c6bb0dd6 0x5541e9844b0222 0x88c037894b02b2 0x2ca4400442f941a)) (q (w 0x10ec1a887d9041e 0x1f2c195894b021a 0xefc1d284810b56 0x3642d487fd0292) (w 0xda22d0c0dd01ca 0x133c40083e70116 0x72412383df1d32 0xf3c3d2843b0882))))))) (q (q (q (q (q (q (w 0x96435d85a11792 0x38c07280d90772 0x1ff42ab842f01ba 0xd643fa87e3074a) (w 0xce414e8d9286d3 0xbf41158ac104da 0x16ac3e581f505fe 0x38c1b4811500ba)) (q (w 0xd643fa842f01ca 0x155c3fe83a50fc6 0xce609b85ac84db 0x24221b4c1310961) (w 0x10be242848907e6 0x28ca267c3f50b79 0x251c48645a19a0e 0x1914335866d11aa))) (q (q (w 0x9d413c88f68b57 0x16b614b860704f3 0x133e11f84cf1bb9 0x1f0a2e2c2971075) (w 0x6c43d345cb9096 0x172e2e580210f76 0x198a237c46f07cd 0x7dc52a4663809e)) (q (w 0x275c250466b8232 0x1e9e29285d50766 0x75a3ddc527113d 0x12cc61047c3977a) (w 0x1a845f1480f88da 0x128c08c83749077 0x23bc28284670e72 0x212e01d838c8a0b)))) (q (q (q (w 0x2c6a44fc1e505d5 0x29e2468cc5b010a 0x24f435f8b4505c6 0x16f462687810f0a) (w 0x9e433f42e38cb2 0xc4c09b87cc8b7b 0xb8e12b82e28f9b 0x2c42484c51916bd)) (q (w 0x14b44f1454d8a9a 0xd4442287d8928b 0x211633e8e610c2a 0x245c4cd833105c5) (w 0x18dc41e8e1f09e6 0x22e455c8b2885c7 0x139e32584e6930b 0x27bc2a886af143d))) (q (q (w 0x19cc1b5890d08e2 0x111c30049a78b52 0x27a621d860093af 0x5724f7c4bb1721) (w 0x2782039c073026a 0xe4c1e24a1981ca 0x27ae25c839393d6 0x174c6838d131c19)) (q (w 0xe4421f83ce943f 0x15c43868cfe9443 0x33f2386c6210952 0x4c0a886c11ae6) (w 0x33e42e783d708ca 0x230c49e8391087e 0x2c8c48b83b104ae 0x148c29484f31c3e))))) (q (q (q (q (w 0xfc4974a338c6e 0x2b141358e0c94ab 0x10446f38e2c958b 0x2c6e27885328823) (w 0x27ae2d483e513d5 0x4f623a813d0961 0x75c23183911779 0x1af42428489003e)) (q (w 0x7ec5584b2981ca 0x7ee08a864705fe 0x191e47b803d10d1 0x119401d80e71b1d) (w 0x28842448a731892 0x2ac6223839112e2 0x1f425bfca071185 0x1d9a3e8c48907d6))) (q (q (w 0x150c65f4767888e 0x2f8e1d68e6e977b 0x12c2613c0190bc9 0x16f20adc4a902b6) (w 0xbcc68745bd86e6 0x32560848ce285e7 0x28ae10e862d1455 0x104c2ee852d0831)) (q (w 0x5141098b648833 0x2d963578b1e8427 0x1f2a65fc10b199a 0x13a4307431d863a) (w 0xc1442b84aa8c1f 0x1a7c25c82890a7a 0xc145eb8b5a99c7 0x16a425c828919c6)))) (q (q (q (w 0xf3c009884a8513 0xec67e430587ae 0x212e1eb83cf0026 0x1aca4a9c4f312a5) (w 0x8525adc111022a 0x2d6c4978d670072 0xe611886f30dfe 0x8561b985171615)) (q (w 0xe2136c26d0ff1 0xfc5414039856e 0x7860f087ca8dff 0x3c607882c705d1) (w 0x34da3d6c4470f59 0x2c2e408880b1446 0xd3a671c62905c9 0x188c173434f858a))) (q (q (w 0x16ce2d987ca99ff 0x2e8c0b38025001d 0x14b42098a6a9747 0x1de03b87ca94d7) (w 0x12f42d4812b0019 0x348e2938d90801b 0x23ea4a0c0ff1281 0x24bc21d8bed093a)) (q (w 0x1acc5f485ad0e7a 0xadc0e581d31226 0x12761a9846708d2 0x7468e886707a5) (w 0x17dc075871300ce 0x13241a9849d1162 0x72c309846908ce 0x1d4224ec2b70f2e)))))) (q (q (q (q (w 0xe9c220861d0c72 0x7dc1e983d70eb2 0x13260338b07003a 0x19543a884410d85) (w 0x105465786370c72 0x210c30284a5145e 0x1c543ca84c90d76 0x240c6dc870f0e26)) (q (w 0x1e5c0e588b10bee 0x25845a944c9856e 0x1e5410f861d0c6e 0x1c3c38a8cf70eae) (w 0x19560e982b71226 0x1e642dc84d11ce5 0x377408f894f0cbe 0xadc0e583530c76))) (q (q (w 0xa5c1e5822a823f 0x47c32a85ad03de 0x127415b8797075a 0xcc458b411f83a6) (w 0x1e6611782988f2b 0x260a433c5b91559 0x260e32388fb8036 0x2da5a9c9110325)) (q (w 0x2640d140b78116 0x29ae1d38a6a995f 0x21863f3802110c1 0x2ca44618ae104f9) (w 0xfdc67682531742 0x55269cc0e50d7a 0x1d5446180d515c2 0x6845d084650722)))) (q (w 0x34ee67684850912 0x230a52fca5f0ce1 0x2b5a4f0c9e10c8e 0x1a8c58f4d47874a) (w 0x2bce0988af28d47 0x2ffa29bc69f0a6d 0x1a244064bff8a9e 0x101b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,8120885333),(5,8523382169133892935827),(6,136903627317395),(11,3136185197056112009221),(12,16979255381),(16,139102516093015),(17,15503646772),(20,14363033721),(23,77380661375799829842084023),(24,7969880749585170899077),(28,30830744594392693826854916),(34,7010587004608040738951),(37,15436669071),(38,999917878961823879),(41,972894631259308211),(44,62127104729095),(45,216195324652494855),(52,436871705521192977),(56,31133049948863736154619920),(57,64986551926765506207555719),(59,84121834545192),(60,7969714099905612619909),(64,1139537709519003701),(65,69520835582720337681768598),(70,8855477610603995389977),(72,4686035998007800537113),(74,122060555886739),(75,38386900045998382567800838),(84,549710667369788644338594611334),(88,418881500093194260),(89,490926998093725742),(91,7674768860557446545543),(92,9408879933364500881543),(96,1013431426824708302),(98,572025878461775924),(99,463918594938707993),(102,127008694264021),(103,56630687997974),(104,999917328870719671),(105,4503224827778176744072825418137734),(106,218254735982601),(107,7748474768760792842387),(116,4649043430118823223321),(117,3099161102320341663748),(118,3099287203109908037636),(120,828752501658509364),(122,10000425012),(123,120960776315027),(124,959370085729984564),(126,10268876852),(128,84122639835188),(130,117108257234996),(131,10000310324),(133,14295408692),(134,846777894948618292),(143,170159960570687326689360508631059458727960),(144,14757782581731278340102),(148,100615582834820),(150,1153061707439792191),(153,47832447131655),(158,999917328065290387),(173,8191322758108935561369),(186,9224371956932157210771),(188,216195324652478471),(189,999903580948439182),(198,77077212075461949636354100),(199,76170443977821176980406325),(200,4575283472122610548773),(202,140204444491991),(204,37782510954677715259981856),(206,8301732974134400450693),(208,52232909922324),(218,6936754982421592703109),(229,391843407506776071),(237,95119098552372),(239,92919806599220),(240,11073388584),(241,101166680678452),(242,11611185204),(243,1017926228882333748),(244,11074052148),(245,774711505958502453),(248,237713202851774116047855476780),(253,18740600954530314533937159),(255,8117526774614708133940),(257,1040435979809603719),(258,17114554581),(259,27204041017110589860069415),(261,77077802691065268636467366),(263,3320796782121629925382),(264,2576145820408806596963043438116868),(265,968374537145409671),(266,14905541237433698803765),(268,140204712927454),(273,1892392),(274,129756533653668),(279,4686031507602916499503),(280,88254721026087579625398276),(281,100615448576132),(289,220455974060076),(291,27808430148951558582378502),(296,34156213048129349400985616),(300,1842018978516606982),(301,463918594536169494),(302,8338919220998489505940),(303,684597726600118325),(305,563009333156831302),(306,824254949345116212),(310,72544072541023137801437209),(313,30239925592079),(315,563000536124137532),(316,61026586763311),(318,382835108136296470),(319,76774980719650129333895310),(320,4685981960860659458085),(321,17114587340),(322,38484316323845),(324,77078208559968937301237943),(325,8191345245317726650516),(326,8302007728900337221777),(327,1085491219885859022),(332,572024230469156911),(333,563003285440184340),(340,132503634845841),(345,38388006958739093010702380),(352,123710025187532),(353,12282388532),(354,12550823988),(355,12013690932),(358,118478493705750165850341382),(359,5030572426814613989120105539313717),(360,1315084628981489668),(367,103916265431092),(368,69827377602630),(369,4686036006254808907861),(370,846777896962129972),(371,846777896961998900),(372,828760198978109492),(373,846774597487591476),(374,846777896022474804),(376,53332421566486),(377,572010484829167671),(384,12819292332),(385,3541923490836615577604),(386,1842016232623218706),(387,1139508573870653492),(392,101717107875892),(393,101717107744820),(394,136901614297140),(398,103366374359080),(399,136901614182452),(400,1153058408301273140),(401,101712878960664),(402,833265997897203765),(403,1116994424628641845),(404,1116994424628510773),(406,1116994423688986677),(407,69827377741871),(412,968374535467466804),(413,495452589698260999),(414,4058747614811174461495),(416,84023517582450822507331602),(417,557140121178949993541145010201),(418,999903583431557262),(419,1013431976379195590),(420,123709488275639),(421,990895282383364229),(422,563017031214342189),(423,9224227824150619832372),(428,1040455223410860057),(431,77077544414117043821928500),(432,1139547610023633044),(433,534855083523314634201018392686),(434,12684992564),(435,1139547610023633084),(436,999917328870719641),(438,1135011022429847605),(443,174830805049398),(445,140202699579596),(446,4648863265240792809516),(447,614085967522769794242440265878),(448,140200551833772),(454,224851335888900),(457,8486515704233572622542),(459,382851053470777349),(463,9335070434673411792948),(465,633893310382813228819342893076),(474,572013783363805209),(477,999917328870793351),(478,972895730300821651),(480,29319956398888114740363334),(481,1013428127954141332),(494,835624),(495,224306412503116),(497,9445881502405955821775),(502,279807093676073700546348187692),(507,414377898989232148),(509,9445746394417134674080),(511,1080995317242536077),(512,1013427024415604872),(513,283758665985802284),(514,14228693133),(515,137453853434069),(516,1153060607526371541),(519,56630687965263),(520,508967237408383021),(521,69827377635407),(524,4686036001306335371334),(526,9445881440274957656089),(527,69825095983126),(528,69826572378191),(530,8892267488468502978696),(532,7637744768020833730696),(533,31133160651854974587912198),(535,21103705443539299784353635982117109780),(536,9408970008105223291046),(537,932349587209011350),(538,9408807865323961450646),(542,1837530776884428881),(545,1837518131426869265),(546,8191286718313780134033),(550,508967237542346769),(551,122106193763040056035655730),(565,14351972260597132320786),(567,117112150016204),(568,999899734134145169),(571,1139511871801598004),(572,1139548159443656878),(581,1787958190802116614),(588,17531453724441157293981700),(589,140204712763580),(590,2535581001202573302387110565978136),(612,309519165185851976233999736868),(615,13429792697192867651637),(618,1085487370991141009),(619,3542193743102302847003),(621,309513120224451282288920018948),(623,53332153065494),(624,29139474259987),(625,1117024656566853649),(626,36876001039406278252265522),(627,140202833830103),(637,7932955736241568268441),(639,1013430326977044532),(640,9445872500154771898583),(641,77379554472072916932026528),(642,1416249785052182629973454309323359543273832473),(643,986405429000274068),(646,1639371844329447468),(648,139103322218702),(649,15101305038),(651,572025875844210733),(664,247727118711201797),(665,4649007398023202455628),(667,1148554810285105371),(668,572013781216280623),(677,140754602909886),(678,9408843900169972523205),(692,38388006967750140556378167),(693,68725852823612),(701,950363987329343654),(703,26106183779),(705,9445872497405791477908),(708,309503145848709327832360493081),(718,56629546852399),(719,1842018980529963033),(720,21104030036377521703014940302641840186),(725,140754603188460),(726,4169324478868675223593),(728,139102583955577),(729,2039848),(734,572024226576769071),(737,1148557009375371469),(738,508963388110790697),(741,529902717722496021592265203745),(743,53332018831392),(754,139102583201876),(755,2662693),(757,67103316034363518663991304),(760,16644751572),(762,72544367756486159990448306),(763,247725470450524196),(767,139104060399804),(770,51682885427219),(774,3173110225794890932244),(775,5192928280801425454351815676395645),(800,123314603001751481291939888),(801,15089720408761308700718),(803,34088551882759),(808,140204444491989),(810,11419241672601058750221562253872293520290963857445),(811,563017579627978772),(817,896320791733747847),(818,9408852906269715611783),(819,4686022459718040338440),(820,1139543211977121980),(821,4685936913316292403225),(823,4685981958108659130390),(825,76473708756679523212951740),(827,1974312),(836,1139537163924217958),(837,307043285955822447420793798700),(838,29017724939481407440912404),(840,17114325164),(845,1148557009375445212),(849,1139547611097374772),(852,75264524615086170844102863),(857,213856219611140),(858,391858252256043033),(859,216055242866692),(860,9297717512285738139702),(861,218254266122244),(862,414377898519330841),(863,213858904293420),(864,222652312633348),(865,906210194089666827543739220009),(866,1013430322749120654),(867,4169324483266855952406),(868,1842001386330562566),(869,9445746396616225120416),(870,828757999954894900),(871,1139531663681945745),(872,1153061708514443439),(873,2535529008627396288674104045092910),(874,3186967),(876,3252503),(877,46733271146501),(878,1153060608666992819),(879,3350807),(882,3350811),(887,3318049),(888,3350817),(890,3219749),(891,3252517),(892,563000534983155748),(894,3350821),(895,3173159765939943784452),(896,463909248217456662),(897,3252519),(898,1153060607929024727),(899,7969822186296535294004),(900,572019281593229374),(901,216057927548972),(902,5192918373956085552022920720220375),(903,217707194990636),(904,117572648152508352908927052),(905,222105241501740),(906,224854020571180),(910,3285297),(912,3350833),(913,216060075294796),(914,220458121805900),(918,3350845),(919,3187007),(924,3350847),(925,8117526762517664243846),(927,3219781),(928,3252549),(929,3318085),(931,3187015),(933,3252551),(934,3318087),(936,222657145061452),(937,14757823148216879308818),(938,217709342736460),(939,26643054691),(940,27381252195),(941,26374619235),(942,917606),(943,27112816739),(944,6241755206),(947,558508482442772561),(948,3318109),(949,8191178622027588354190),(951,6494042131851214160008),(952,3318111),(953,131956428488736),(955,3187055),(956,3285359),(957,18135842856281024290144260),(958,18135842856281025699545094),(959,9445881522749269876959),(964,1153061709319733421),(966,2555860942179922658157415312334866),(967,9408668240540568223894),(968,1787976885586771972),(969,1148557009375387855),(970,69826370838587),(971,562979093835259945),(972,38387970114800438842490927),(973,15053106167432971141196),(974,77380144799411771899838671),(975,9408924968811891458255),(976,69827377619015),(979,508963389251969103),(980,4575211414528975290444),(982,131951059804241),(985,1139548160517644462),(986,8191178623127905370262),(989,572017632325853206),(991,572024230469533743),(993,27203708975702418741567492),(995,15089828494601804316697),(996,53332153065480),(998,968391030155190324),(999,56629546967087),(1000,27808430162463454560198676),(1001,15503900884),(1002,572019281996038231),(1003,9408960997608641470516),(1004,16980090932),(1005,563017027187785773),(1006,8855121764102300934165),(1007,999919526551429270),(1008,77380661380305079072579744),(1013,123709488275508),(1027,1139533859148005463),(1030,1139537163924963430),(1031,123709488275604),(1043,1148538314254655638),(1047,56631157776466),(1048,4169450593401734242312),(1049,9445746396066469290144),(1050,689131017068421254),(1051,382835107532316694),(1052,855785096552325172),(1053,1148550411231813822),(1054,69827377741886),(1055,1121520017039089877),(1056,563009333223923780),(1057,1787976884513071108),(1058,626468994618899092284591743001),(1059,382838957366747161),(1060,10773281390098171396133),(1061,2951785325157102559250),(1062,56631157776406),(1063,314454301432251563378183651334),(1064,495452590436704303),(1065,391843406298685460),(1066,572024230469492798),(1067,1153061708313116883),(1068,572019281996005463),(1069,1153061708313116851),(1070,53327991848977),(1071,67624126308374),(1072,1139528365683712054),(1073,14295408774),(1074,1130524467246309524),(1075,4686036006804967260237),(1076,34088551882774),(1077,4685981958111276490793),(1078,50583374045204),(1079,140202162692249),(1080,10268893316),(1081,1153058408301519001),(1082,8302007711854148894856),(1083,141303419248764),(1084,8302025742199402209332),(1085,141304358969468),(1086,141303955308668),(1087,14362288213),(1088,3542202753600629358668),(1089,37783101318059662709833774),(1090,50583374045252),(1091,307038449625372706996845379616),(1092,463918596079673369),(1093,32989308690452),(1094,10805780576),(1095,7969822186296669438048),(1096,1148519072331514006),(1097,1148519072331612310),(1098,983080),(1099,4575220423377497456711),(1100,101708449775640),(1101,238713322386694149),(1102,1121520016703504534),(1103,846774598091571252),(1104,990910129816936500),(1105,101708315557912),(1106,1153061709319864508),(1107,631424986754742959874925396121),(1108,6789226047682825166935),(1109,53331011772433),(1110,3172948079714691497988),(1111,999917878961578119),(1112,30240126828564),(1113,626473224678613065226743316512),(1114,8191210153272293859463),(1115,101715093651496),(1116,3320765255823988736044),(1117,7342632904283420532788),(1118,1121518367771648213),(1119,16980295801),(1120,972861642084851847),(1121,414377900196921350),(1122,14832804046),(1123,10402971780),(1124,136901614297112),(1125,279805279438555332391464910852),(1126,123709488152729),(1127,828762947891413044),(1128,77077913263409231419187252),(1129,9335137992517187469517),(1130,16980353230),(1131,382843355748802580),(1132,572019281996005438),(1133,633902377990588238711661789334),(1134,534855084593347409656545460358),(1135,69827377725500),(1136,8191322747111268884622),(1137,8302025744948517314766),(1138,84122639843460),(1139,10268876934),(1140,7969822190145161461893),(1141,1017933926738911410),(1142,1148541614467260563),(1143,33854018585810625662386222),(1144,572019281996030039),(1145,121502545199184),(1146,105007051849766),(1147,34088551882790),(1148,9445881522747994726607),(1149,3099219650765100589062),(1150,31131979875570177766735876),(1151,3320792278522472734724),(1152,139100905914420),(1153,32989040255012),(1154,828762947757178932),(1155,1139528917520515124),(1156,7859236316688711581841),(1157,16980336855),(1158,16980091054),(1159,828762946817654836),(1160,10000318516),(1161,1764713253186938012756388855562244),(1162,9445881505701805949078),(1163,69827377856604),(1164,62128917299292),(1165,54431530385428),(1166,572025878663061551),(1167,139104127500494),(1168,62128917299232),(1169,62128917282848),(1170,391851654649405462),(1171,62128917102600),(1172,508960088904769561),(1173,896278454763593753),(1174,463922444504588313),(1175,30240126844950),(1176,4685909891719534927897),(1177,83015275585544),(1178,9187451426842921345172),(1179,508960090381033489),(1180,1148539963320828054),(1181,68727664648261),(1182,4132561614353581309996),(1183,7010591510958058078358),(1184,123709353820313),(1185,8043753310768690528389),(1186,4686022496006085206095),(1187,140204511453359),(1188,382836208453320729),(1189,43985163067417),(1190,140754468946125),(1191,32989040254996),(1192,495452588020785190),(1193,563009333559468052),(1194,38487470710809),(1195,4686035995257410584622),(1196,12685000756),(1197,68725651431484),(1198,563003285440069692),(1199,77380587498732847335899188),(1200,4612240023311276949550),(1201,382843355278901268),(1202,8892267487368991350926),(1203,382835108740366361),(1204,8707709976289488437393),(1205,5172633488774476053746941877870742),(1206,1121500773102043188),(1207,69825297104947),(1208,53332018872397),(1209,77380661420770396583018518),(1210,414379000178581529),(1211,436896998315434009),(1212,360325355799781397),(1213,69825901322327),(1214,30238717452295),(1215,1974374),(1216,51133398310982),(1217,207992666979528472166138044437),(1218,309510702373046261654355296300),(1219,972894631594459229),(1220,1139532216055480524),(1221,139103053717710),(1222,77078171666487937311948990),(1223,463918594066292761),(1224,15053007084392475664460),(1225,1148555359906676919),(1226,232759024621528839717696741380),(1227,7674638263316085088398),(1228,563000534983155732),(1229,563017030140936269),(1230,53332622385169),(1231,990910679572750469),(1232,56631426146372),(1233,14295687315),(1234,127005875298344),(1235,42041703729380363155399135358583226513),(1236,136901614051380),(1237,594278926303732231058777817224),(1238,43985162936337),(1239,936832844864536709),(1240,29319956425911362040463430),(1241,9408771817283475685518),(1242,855771900198150286),(1243,9194569798),(1244,1459212464125739078),(1245,999917329071923353),(1246,46734613463045),(1247,4648854256392002174998),(1248,113260906021007),(1249,563012082338537504),(1250,1148555359436914863),(1251,563003285440167968),(1252,436895898266837017),(1253,8191322699277344890918),(1254,26391030841369),(1255,571987392802971689),(1256,68010194893611054185111712),(1257,972895731307413637),(1258,1148554806459515033),(1259,62129789829217),(1260,495452589698629654),(1261,1153058408905760952),(1262,75324130377745),(1263,563012081197359145),(1264,227806962269929492498805596184),(1265,572024230469492830),(1266,77077138351539348116217908),(1267,77077544414117043620905126),(1268,62129789829199),(1269,136904298946775),(1270,972895730301067411),(1271,8302034750498168823961),(1272,21104030014087648602418576122127507497),(1273,508960090381574231),(1274,38387490413869084560539692),(1275,56631157776422),(1276,495452588557656105),(1277,67627347927110),(1278,69827377872990),(1279,77380661380305078804144288),(1280,9445746394417134698656),(1281,77380144799408473029337248),(1282,71939609680689989180268552),(1283,1787975784867209222),(1284,7969822190145161576581),(1285,972894630654484501),(1286,30238247649287),(1287,62126970511368),(1288,60480052191239),(1289,50583239294995),(1290,50583239565331),(1291,633902377325933420680353144854),(1292,3173222820734921252885),(1293,1013431976379195542),(1294,1040455772629491847),(1295,572019281995890735),(1296,53332018831430),(1297,8855473099851636269140),(1298,968391031027605556),(1299,572025879736934494),(1300,66498853138067003025858581),(1301,8854982153063272620049),(1302,255045270096165677165629857810),(1303,56630687973398),(1304,60480052453414),(1305,314474553042884143591335829550),(1306,1153054010859307213),(1307,508960088904769543),(1308,9408852906269715611798),(1309,55617339886213690410459230),(1310,4685981958108189401125),(1311,126457864577158),(1312,15435751495),(1313,8191183131675536392342),(1314,3732416503301393357200823033716806),(1315,76472675504764283819761758),(1316,9445881505701604622486),(1317,4685981958110806728745),(1318,53198897996225465208152199),(1319,43985028718597),(1320,8302034751048126169233),(1321,131951059410985),(1322,319785813670150151),(1323,5192923324204900933568398884315285),(1324,69827377872958),(1325,9445881505698315427862),(1326,69272856854552),(1327,9335115471768526487716),(1328,47833319546887),(1329,1153061707238981804),(1330,631424986754742959875395158166),(1331,66498890031595289398247476),(1332,68727060734029),(1333,66498779058382577106346063),(1334,465515023017551174867240558613),(1335,846777896961876020),(1336,3136320334185749331972),(1337,62128917086216),(1338,34156250045217882449068076),(1339,1787959290313760772),(1340,69825498669118),(1341,140199410892852),(1342,123709353918617),(1343,14429610036),(1344,1148541614467752086),(1345,3173083187703512612868),(1346,4575283472122610548780),(1347,47832917008403),(1348,34088551653395),(1349,69825297096763),(1350,66528037117969),(1351,1153061709319692478),(1352,97927603583770077453484102),(1353,14967038078),(1354,1318928),(1355,463924642386993193),(1356,1139529467276443700),(1357,7969961801733610045576),(1358,81915294171144),(1359,8214690355266556165292223898001429),(1360,130299712094288),(1361,7637744775168665985160),(1362,623994324093756107126853312634),(1363,508960089911697440),(1364,46733941866501),(1365,22542136057878),(1366,572019282331623504),(1367,807167736395659412763515887655),(1368,2292164854300498689402741293948981),(1369,4612172457768168833068),(1370,567488191557648428),(1371,567488191758975020),(1372,37782363340203724858834988),(1373,972895730905170073),(1374,68725651234869),(1375,1623493642813708484612),(1376,10773132748769539981316),(1377,14429642884),(1378,572017632728195119),(1379,572019281391910959),(1380,25692551701197325070286852),(1381,999917327058567313),(1382,4132331908230449299472),(1383,314470621930798349222781698064),(1384,571990141984759834),(1385,9408839364679943987252),(1386,1139542110049198132),(1387,463909248687333417),(1388,7933059319581545537686),(1389,309521885379608566890307633196),(1390,68725651152941),(1391,2662705),(1392,56631425687559),(1393,382828510462550021),(1394,56631426277455),(1395,1135029716073300092),(1396,567488191758958631),(1397,38083487882363923601915926),(1398,2555799030065094259274660068925462),(1399,96114288681857373186736174),(1400,3320765255822310834192),(1401,1148536116573946009),(1402,141295700902000),(1403,990910129817288852),(1404,936832844864520327),(1405,572024229395554336),(1406,8523368657784918974599),(1407,3099287204209620992004),(1408,22542136057876),(1409,53330877554705),(1410,247720521641435143),(1411,22542538678277),(1412,631425591586668718407550746814),(1413,76775645018628802216624176),(1414,122604070346814),(1415,990910129817288756),(1416,119861063303365),(1417,14314894102872073764880),(1418,1824004580007124998),(1419,69826370846779),(1420,4132561606655657492524),(1421,311990209856341742286021501006),(1422,563012082338611285),(1423,140754468642868),(1424,68725181653069),(1425,38388006963239394640306246),(1426,76473450268042321884119180),(1427,1139515171947372722),(1428,27808430148938912588169241),(1429,2039910),(1430,2029371555881054167044),(1431,999917329072046230),(1432,959367336950964276),(1433,1139540462862188716),(1434,463901000940683289),(1435,9261094287949012394078),(1436,116004651442244),(1437,1121514519011033236),(1438,999917878961684551),(1439,999917878961037335),(1440,26391030841351),(1441,38388006891177951707627582),(1442,1824027674583752780),(1443,1783495277937418316),(1444,1121517267924459668),(1445,314470321470447071964445335577),(1446,14967038156),(1447,1148536114828992690),(1448,9445881515601102069975),(1449,8117414157132474925108),(1450,1130504672546816052),(1451,30830781591473526803578884),(1452,999917328869679127),(1453,1751930493294796804),(1454,8523395679932774555780),(1455,8117490733720645304465),(1456,8892253977669620867212),(1457,1153061709118554287),(1458,76776124715054913644306484),(1459,6493974569610130817159),(1460,53331616104480),(1461,4612122914324513988633),(1462,4132561611055247695909),(1463,2089231806845254059076751080964100),(1464,110016382146546708460699668),(1465,936845489315389576),(1466,31133418937806001080516663),(1467,16980090927),(1468,8117418667880270217364),(1469,631416522428858306711823810598),(1470,131407076188294),(1471,14647129172425581174790),(1472,1153058408234418329),(1473,314466089934835922396606816260),(1474,1139547610023649464),(1475,67625804152854),(1476,8818399452329718177942),(1477,4685936895723972141081),(1478,1148554809278136473),(1479,1769943792292634630),(1480,8191327264458147291289),(1481,16980295892),(1482,65289927187904617560219783),(1483,122602056810576),(1484,124255820685381),(1485,69521204589670402033369222),(1486,1837521980522930254),(1487,1148557009912316124),(1488,62129319985231),(1489,65288783404191010264350866),(1490,7969961814928219381908),(1491,14646962521644095184919),(1492,4575067280097163911190),(1493,139102516609076),(1494,68725986926624),(1495,6789122479188201316485),(1496,959367887646138420),(1497,972895731307823254),(1498,1153061707440685272),(1499,986405427121127564),(1500,1842020078028251140),(1501,28413077566733106960080900),(1502,9445746396615620690065),(1503,549493036447866899),(1504,56630687957000),(1505,1837530776414593102),(1506,101167016222772),(1507,309510702520629220342969499668),(1508,62126970576913),(1509,76774611649632621593542664),(1510,62127104794641),(1511,101167352094772),(1512,8523368657785120546951),(1513,1148538315932745878),(1514,31133160660866022603169801),(1515,1076479072627450006),(1516,558479892791279653),(1517,1144031967324389497),(1518,558480992504234021),(1519,53331011706888),(1520,64987510864683223969169433),(1521,77380661294669607016521769),(1522,65287897906426778783105092),(1523,572025875709927444),(1524,309503447969474753250602401796),(1525,1153061709319774260),(1526,1459212464192790532),(1527,1013430327178879126),(1528,972895731106570390),(1529,1121518367436087446),(1530,38388006882153158119112748),(1531,122609976647877),(1532,972894631594926228),(1533,1013428677710028948),(1534,999917878962176135),(1535,118761685901447),(1536,1121518367436087431),(1537,1040453574143393927),(1538,120411020501140),(1539,30830818381368988665061396),(1540,29140346839060),(1541,77380661420845722727334094),(1542,972894627769155719),(1543,8191250689517230866567),(1544,139102651064473),(1545,1153060607593439420),(1546,1130525566757953671),(1547,982955524242563334848609951765),(1548,572025879736934462),(1549,27203708975707365537128454),(1550,9335034404777351594190),(1551,8302025743848535875744),(1552,1013428677710069908),(1553,18135842874295424141959174),(1554,1153061706366836926),(1555,139102583201879),(1556,999919528296767623),(1557,118207634522244),(1558,1121517267924459673),(1559,8892253978219376681096),(1560,139104395993140),(1561,69521425955105635693084806),(1562,123709488275664),(1563,120411020517526),(1564,136903762042976),(1565,1040453574210543748),(1566,75318694191126),(1567,4685756755037546512428),(1568,140204713058524),(1569,1153058408100200601),(1570,65287897906426778783727761),(1571,846779545021481100),(1572,12027736550504988786756),(1573,1121517267924459716),(1574,69825498677327),(1575,68010047315137820840108168),(1576,14429642806),(1577,67103352950430147493609575),(1578,53330877685777),(1579,51682885427207),(1580,423386197419933718),(1581,1148550408010080308),(1582,860244157368016937),(1583,1837528577726980174),(1584,38386715538020300621275180),(1585,1040455223410622617),(1586,56628540219439),(1587,563017031214538822),(1588,4169428084752600719385),(1589,1842018980395655174),(1590,1148544913069760644),(1591,69826370822199),(1592,38083487882362272186679300),(1593,9445872513898734149806),(1594,2535603286540910613948541442342918),(1595,2535603291982183741980529763196974),(1596,563017029805056045),(1597,314474552969038610054706028588),(1598,17593863929873),(1599,8302034750497363517593),(1600,2287643987311497232388),(1601,309501634506904309066553769988),(1602,563000534513369133),(1603,131957436235919),(1604,1121518367436087445),(1605,314465485176818754946649440262),(1606,9408852905718818726041),(1607,1130507972356915350),(1608,950360687451996212),(1609,508967235126427693),(1610,118211795861637),(1611,38387933104204405648506956),(1612,1130525566690705558),(1613,77077802650529023699435670),(1614,1130525566757953686),(1615,616560638417257469747286384743),(1616,4686036006804967399511),(1617,572025879535558743),(1618,155037179813915),(1619,136903761068118),(1620,27203708975708465048772612),(1621,38085258954455229361668140),(1622,11953882019111395975172),(1623,7010483408622471749767),(1624,1459212463454093316),(1625,238718270792998917),(1626,7674638256168252833927),(1627,4169428084752130580505),(1628,1130524467044843668),(1629,77379554490089513793355921),(1630,990910129816895621),(1631,76776124715054913040326708),(1632,1153061709319749852),(1633,116551789518869),(1634,123709555384467),(1635,122060287959187),(1636,1121514519011107012),(1637,1892472),(1638,1139534415213011092),(1639,1121517267924459717),(1640,463893304023654407),(1641,9408771827179080302737),(1642,463901001544704022),(1643,1130522268021588116),(1644,29138736037893),(1645,391843406902665236),(1646,56630687506451),(1647,8486398587000874860689),(1648,33539064520742),(1649,950362887817560116),(1650,60480052543575),(1651,391843405828882440),(1652,4612127419023585878035),(1653,727939572700690847966047551493),(1654,54432000286740),(1655,62127776047141),(1656,4649011904371877331020),(1657,69827377618952),(1658,30239120080915),(1659,47832447107091),(1660,563017029335531597),(1661,118761551667348),(1662,1918569481602930360324),(1663,1130506872912248884),(1664,9335092936727154057366),(1665,1787985682753593353),(1666,140754602909879),(1667,572024230469304367),(1668,18136064248735107538690054),(1669,1139548160517742780),(1670,9408852905719624155286),(1671,8322211925),(1672,53332421533776),(1673,62127776063527),(1674,37480869867659605177909324),(1675,314474553079579449162203340806),(1676,563012082338209833),(1677,572017629976780822),(1678,563017031214538760),(1679,382838957635182617),(1680,123709689569425),(1681,4685936918815998140457),(1682,747680009971744820),(1683,1022438075987951764),(1684,14646962506250126950404),(1685,270245117720600596),(1686,314455812589526081664652034054),(1687,9187559531922454118424),(1688,30829305680793252013326340),(1689,572025879736991852),(1690,1148542163887808564),(1691,62129789739056),(1692,4169428082003217391641),(1693,34155954861285006192615444),(1694,495452587550908438),(1695,572013781216305199),(1696,999917878961954963),(1697,67103352950413652806238343),(1698,3542193746401240399948),(1699,896272954856759337),(1703,1918569482702643314692),(1704,1783478785128718412),(1707,9408965508355497320620),(1709,391847256133115929),(1710,572025878663061566),(1714,463904850171043881),(1716,67103352950408152362049574),(1718,463901001746030614),(1720,463901001410486280),(1723,56630687957060),(1727,1787996129121157170),(1730,9445746397715535364256),(1732,67103352950426848959185046),(1736,463922444504588329),(1738,68726725238869),(1739,1153061709118447799),(1740,26391030824985),(1743,126457663250599),(1745,69827377856572),(1747,116004651442196),(1748,463918595744014361),(1749,60480052510807),(1750,572010485164728400),(1751,572019281593335895),(1753,563003286044237904),(1756,68723436593188),(1757,14647174208971610841094),(1758,572024229798330447),(1759,572024229798355023),(1760,3099363781346339233798),(1762,68725584339012),(1765,382819713698390024),(1766,53331481591816),(1767,222657547345936),(1768,572019280452378672),(1769,43985028849689),(1770,283753167957860360),(1773,68726725271643),(1774,68726724976693),(1778,2576175538829759688598221079699511),(1780,62129789599789),(1781,47834124582919),(1784,30829748429675369062522886),(1786,309519165997571786765207502926),(1788,563017031214809165),(1789,6375989316),(1790,13221224527),(1793,62125561405457),(1794,120960776315013),(1798,67627347927078),(1800,558479892791279660),(1804,56630687752199),(1805,56631426015279),(1806,13221568582),(1807,563017030140862524),(1808,508950742452011053),(1809,414377900465774601),(1810,88253614212431009995194372),(1812,391835709247488007),(1814,62128782958640),(1815,4575283472122610491436),(1817,37936372719621),(1823,441403896880578610),(1828,68725584339004),(1830,4685896367724969664520),(1835,314474250848322724232163868748),(1836,141304223744096),(1842,68726724984891),(1843,1819484489450373164),(1847,77380661294669605875671081),(1851,441397847553171506),(1853,26391030702085),(1856,62129655373895),(1858,14905203421280479543300),(1859,37480242588286357860892692),(1862,1783487578738401321),(1864,15053115172981817532478),(1865,69825297080375),(1868,1783494178157273166),(1869,16980353120),(1876,382836208453361669),(1877,68726725247027),(1879,689131017068421252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eba03cc1c500f1 0x1a843f04baf838a 0x250e08489428fc3 0x2ef23ebc4c50fad) (w 0x16a46054bbd8386 0x22ee18988ba9a93 0x2c2241cc3131071 0x1a745f54b098b52)) (q (w 0x1cee0dd873a97d7 0x2632562c26f1589 0x714622498d8b52 0x6360dd818c988b) (w 0x10624f2c1bb13c9 0x74c48943b38766 0x2460488d0e8833 0x2a9200bc0e3002d))) (q (q (w 0xaac3e549138ca6 0xab615687ca8557 0x1f2a0eec1dd0f95 0xc643e541db83b6) (w 0xac615887ca8633 0x1f2a153c2a70f95 0x8dc3e542a5854a 0x1fe03f87ca846f)) (q (w 0x1f2a03ec07d0f95 0x1d43e5407b80f6 0x77e0ef87ca80eb 0x1f2a18bc3170f95) (w 0x8e43e543118622 0x82610487ca8473 0x1f2a11ac2350f95 0xc7c3e5420d841a)))) (q (q (q (w 0x8ee11d87ca863f 0x7aa10dc21d0435 0x87419541eb843a 0x16d610e85b48657) (w 0xc92196c21d0659 0x8741934325843a 0xc9e0048568843b 0x28aa271c5f909c5)) (q (w 0x83400745698bf2 0x2142515c7e30f97 0x2adc63a485184f2 0x184467b82790a4a) (w 0x27e46c88d650f2e 0x38641d68a9703ee 0x105c2824aa5856e 0x328c498899b1d26))) (q (q (w 0x18dc2938d5d123a 0x24c624b8c268a0b 0x2fa67bcb5b1751 0x352e04382ab00f6) (w 0x31fa6a6c4cd095d 0x168e58486970b46 0x31fe1c585ef1319 0x1a440cf83650369)) (q (w 0x1b020cbc107032e 0x2e720cfcb151426 0x6d62b385650a52 0xa9e15682a70491) (w 0x6ac310804b06d1 0x6e4098855114ca 0xda629f8804855b 0x32c26a9c0990435))))) (q (q (q (q (w 0x17544f44d558e8a 0x1d1421d89b893d3 0x17406a838d0eaa 0xac0f54d5980ca) (w 0x1ad42c9892e8057 0x1d526afc6170232 0xf5c35d84410876 0x36c24a838f14c2)) (q (w 0x3364037815501b2 0x3843be8d1694c3 0x2032000c3530002 0x20624b80810042) (w 0x203610681450619 0x11b45d98bf10105 0xf0e06c83c28107 0x5940b08b9511c9))) (q (q (w 0x1fea5caca09026e 0xfc0aa4d6186b2 0x5cc06b4d638076 0xc34343863281af) (w 0x2e4418d84ad1b3e 0x5ce5f885a9026e 0xe1c343804d0435 0x21cc18583090b66)) (q (w 0x1362d481370636 0x20a185cc5d0559 0x23d434b4083826e 0x27e454b85d10c32) (w 0xe8451244ad83ee 0x1a1e5cd8bb28c67 0xe6e5a6839b1991 0xd8c28f81ed1ad1)))) (q (q (q (w 0x6aa1b1c5d31476 0xbb2439c4af0096 0xba2080c10103be 0x11b434342e983c2) (w 0x10c0238bb28d0f 0x22dc16382e8808f 0xc341048248858f 0x8263c783810592)) (q (w 0x224c44882cb0f95 0xba60f089048593 0xc3600f801d1161 0x10621c0c49d0991) (w 0x1066458894f06a6 0x128a264c3531115 0x18023e5c4a5082a 0x7c2445c9df1956))) (q (q (w 0x3c400748f598ce 0x8d603b807d046a 0x2c62482cdfd19e1 0x1d45b34a3b87ea) (w 0x2e46155808916cf 0x2e6e3c988d51881 0x31061e28b2f1a99 0x85e10b83bf0861)) (q (w 0x364255fc395157d 0x2bda62ece6f0a3e 0x317228ccb110a32 0x7dc4a84c5d875a) (w 0x1e7629d879c92a3 0x2b8219cc8bb0671 0x144466048bb8c2e 0x230a288c53d11f2)))))) (q (q (q (q (q (w 0x55445dc4851176 0x199461948f980de 0x215c6864c338a7a 0xe942e8810f10af) (w 0x7dc737895105fe 0x280c1f34cab8a7a 0x354a1fdc3fb1066 0x12cc1fd4a03813e)) (q (w 0x119c6598bba87f7 0xb02664c82f0c36 0xffc05a42c19066 0x321c3038293017a) (w 0x243433840b58ba2 0x2b94516483389d2 0x33b42448a130342 0x1ff422388330ac2))) (q (q (w 0x229a509ce590fea 0x1f40074a2d8aa2 0x28b26a6c07715cb 0x1f8c31686b10c8a) (w 0xb2c6a64a2d8372 0xc5c097889302ca 0x28b426388610372 0x11da263c62d0d62)) (q (w 0x2992430c8b703c2 0x3102449c5510712 0x12bc314842d0cc6 0x15441c484ab1326) (w 0x18b42668645085b 0x1f8c31686b10286 0x18b435888bf098e 0x8340a288ce898f)))) (q (q (q (w 0x243f341458622 0xe2401747e58fca 0x1f8c263802f8aa2 0x120418244c78052) (w 0x93c71048cf81be 0x16dc1c58832945b 0x134429989e9055a 0x19d43b985cf0ace)) (q (w 0x111c3fd8645092e 0x284c4524d538ffa 0x28644a783510b92 0xdbc348838b10d2) (w 0x4c46a981af14ca 0x19143fa87fb1526 0x229626384970cea 0x28644f08ced1741))) (q (q (w 0x1ff427982ad06de 0x229440087f50ff6 0xab624b84c70292 0x54231876707ad) (w 0xc344588489090e 0xab43fc48a581ce 0x78411d42ad8052 0x76e0ed86cc9427)) (q (w 0x6bc0f089150d99 0x1ac440084f30ace 0x111c549813110c2 0x18b43fa87fd0052) (w 0x1fe415688b70cea 0x2d40878c3c855b 0x1bca366c69714ca 0x2294118c23119ee))))) (q (q (q (q (w 0x211c69c896709e6 0x1fd43fd87fd0f72 0x1fe426382b7055a 0x245666f869090c3) (w 0x259e2a884af14ca 0x3c15a81df05d5 0x43c0a082fb1222 0x337c25741df94fe)) (q (w 0xdbc34881df0556 0x10442df89e8987b 0x134429987870836 0x173c2cf8567138e) (w 0x111c00487fb0ee6 0x1ec561459f8ffa 0x1a5c53280b50b9f 0x1f6461e89c78ffa))) (q (q (w 0x31c45364c3d8c8a 0xf5432f83b106a2 0x374071815114b6 0x2c7469d81e10296) (w 0x30f4358880109e6 0x167c0d781b10f4a 0x1ee401484471526 0x19d43fa87fb0ffa)) (q (w 0x18b415684cd098e 0x2df425442ad90c2 0x1a4c34a8621182a 0xab615687f88953) (w 0x2f7a263c4d31c7d 0x1ac28f810f167a 0xf9a269c99d10ba 0x19dc156459f8142)))) (q (q (q (w 0x218618b8c4e855b 0x191434e877f0431 0x1a7474d8cc08433 0x18b42f888010a7a) (w 0x21823bfc2ad0aae 0x36454d48618976 0x296e6a684bb129e 0x75c53a87110de5)) (q (w 0x22c42778659061a 0x117c06c8485090e 0x353425d8a3902be 0xd4c1aa8a6911da) (w 0x1bcc5038e248e23 0x80400886bf0e1e 0x24bc434800f04e2 0xd4c388810f026a))) (q (q (w 0x1f8c0e38a5b06aa 0x1ff44768d4d10c2 0x18b43bf85f10ff6 0x2e843e14201855a) (w 0xb7430a8619069a 0x29a436d8e4905b2 0x27a432c8cec84e3 0x246c2cc47119742)) (q (w 0x1804135859d078e 0x196455c8a7507da 0xd543888b2909de 0x200453484c904e2) (w 0x1ff43dc80e50432 0x80615682010ff6 0x71c6a18ae502cd 0x23b445b84bb01fa))))))) (q (q (q (q (q (q (w 0x28c0a081a48433 0x60e4ac89110306 0x2f4045809d07cd 0x9c6690809d996a) (w 0x6ac310804b1a19 0x9221e3c53d14ca 0x32d405e80890136 0xf945a883930ada)) (q (w 0x67204dc07504e2 0x504007818d00f6 0xba20ceca7f0a7a 0xe4e0a283111222) (w 0x6f41f2c141078d 0x10ec30343ed9222 0x29a47248a75130a 0xfb40ce83c689df))) (q (q (w 0x114c6a543ed837a 0x2245a9800f0a26 0x15b4155809a8adb 0x29fc1f686910706) (w 0x8643dc409b837a 0x2c4c27742198a7a 0x37410743838d7e 0xf540aa83b10752)) (q (w 0x1e94225806b1792 0xf940878911033a 0x39241b781bd078e 0x1ff43fd8beb1002) (w 0x10ec4de43ed8432 0x1b8c39280070752 0xcfc17d8169022a 0x13be544863b057a)))) (q (q (q (w 0x1ac5e4842b07a9 0x9a44ac442b8896 0x10ac3d283830136 0x13bc5448a751422) (w 0x39241c987e307da 0x8645f5880114d2 0x217a10cc7fb0ffa 0x1a4432e83c7021e)) (q (w 0x6f410c824b0b76 0x20041c987e307da 0x338a10cc7fd17d6 0x404007866503c2) (w 0x1ee445188ed0976 0x2ba2080c21906a2 0xad422582fd145a 0x43c0ce82eb0f4a))) (q (q (w 0x6f41f283c71222 0xdbc1a887fd0cea 0xd4418e87e303c2 0x26c3d2419d8432) (w 0x16dc1128d0c8137 0xf541c78d95074a 0x112c0358bc90856 0x1a4412581fb0136)) (q (w 0x2a240de81df078e 0x78418e87e3033a 0xd440808beb1002 0x17c43fd87fd0432) (w 0x26e10082ad0c5a 0x1fd2080c1ed1461 0x152c1f3409b8136 0x1f820cec6a11076))))) (q (q (q (q (w 0xf9c22885e90c1e 0x1a840de8a3509ce 0x76c53d41df8a7a 0x19dc04d41db916e) (w 0x211c15b82308137 0x18450742019292 0x8962e886968433 0x29cc00a80131161)) (q (w 0x32744b34013861a 0xf5449d8bd4802b 0xeb422387a71aee 0x19cc2f9891e8463) (w 0x242c0bf817d08f2 0x6b432285511326 0xaac0f6823a82fb 0x5fe1b7869111ee))) (q (q (w 0xba0d6cba702a5 0x334c1f3402f8d62 0x19ca11dc1bf104e 0x13ac299841b1542) (w 0xce4646426989d2 0x29d46328602855b 0x3841aa865916de 0x22c42708db905ae)) (q (w 0x9a42b3431d856e 0x9a63168aa70aca 0x10a413383fd08b9 0x26a133c089017e) (w 0x235423c409b8446 0xe0e34e85108673 0x232a046c08d0f71 0x35321c9c013088e)))) (q (q (q (w 0x49e0b08167024e 0x2fa0b3c0230fc5 0xf960dd80890556 0x31221f6c2ab1545) (w 0x1d543a0874b0732 0x354449043fd888e 0x2e246ab442b975a 0x2d02122c245070e)) (q (w 0x3264349438783f2 0x39bc1b7810f074a 0x28da273cd651ada 0x29d434544ef8762) (w 0x18b46a984cc8a23 0xe240d785d118a6 0x31443f188931326 0x152e3fd86450aa2))) (q (q (w 0x2a345498a9514c9 0x643fb86450cea 0x35b40878d6506de 0x643fb854b0ff6) (w 0x1f8a2a5c7fd0136 0x18b43fb856d805e 0x2b9a2f9c0090a96 0x2702301c51f163a)) (q (w 0x10d40d58c8f1406 0x12b2307c1431126 0x12ac2578621074a 0x18b430184cd0cbb) (w 0x43c185809b0cea 0x17cc04d854b1ada 0x4c456430b8ff6 0x24277cd6d09de)))))) (q (q (q (q (q (w 0x13cc69c84f3142a 0x17cc18588011026 0x1ff42a5809b0012 0x1a5c5eb8c408617) (w 0x12bc31086290cc6 0xc2c3fc454b8956 0x17ce1c4860e8617 0x26c29e87e3037a)) (q (w 0x15bc1e346038616 0x139c1b7810f0cba 0x14f43018d651ada 0xc2e3fd809b0616) (w 0x1fda1e3c2870435 0xce2185c0090616 0xc2c4c98c7f0bda 0x2d7a19cc7e30c8a))) (q (q (w 0x154419c456f838a 0x18b401743399002 0x281c3bd46038ca6 0x1f8c30183388c1f) (w 0x180e2e686708673 0x5d45e983bf001d 0x5d61f3864b07ce 0x180e46a860307cd)) (q (w 0xdbc2e4883313c1 0x924301840d086a 0x31fc4858939121a 0x125c18581b90262) (w 0x180e19c86450292 0x2002332ca2d156d 0x18ec70f46038c06 0x5e234ec3530d17)))) (q (q (q (w 0x24bc55a88ad052e 0x285434e849911ee 0x19d4301879709e6 0x3aa415b8149092e) (w 0x1c3a0bcc09b0672 0xce650a86bb157a 0x5e62a881790ff1 0x180e448862912d5)) (q (w 0x1ee44948b3f04f9 0x5e404d862d099a 0xa5c69b41798aa2 0x27340888be88e23) (w 0x5e43fc477b84fa 0x168c27d41798ffa 0x168e10e8c6289f7 0x1884314838909f5))) (q (q (w 0xe0c2d1853d13de 0x26c0bc830b0c5a 0x5e41c1830a89f7 0x188c30143839002) (w 0x1f8a2d1cb4f0286 0x5e4185808d811a 0x29dc746417989f6 0x1324185c27d0ef6)) (q (w 0x1ee407288471966 0x13ec0bc8383056e 0x243fb87fd0136 0x12b44e58e2282f3) (w 0xc1a1c1cd7103ee 0xf9c1dc8af30c52 0x3f4485849b14f6 0x64224dcc7f1202))))) (q (q (q (q (w 0x89c1c1860909d6 0x25c425683a9088e 0x8920c8c1f71396 0x7dc17f8d3d06de) (w 0x26c31685b4844b 0x13ee69a82488707 0x5e4400849b0705 0x10b224dc6751526)) (q (w 0x111c134442d8286 0x5e43ec84970cea 0x10b40c887e28c07 0x26c24d862d099a) (w 0x43c11241918ff6 0x10b414987e3002a 0x6c43d284cd0322 0x19143168603035e))) (q (q (w 0x26c24d87b90ff6 0x5633a87f91526 0x20020c8c1f71399 0x13346364015802a) (w 0xcac63f8a7b03c6 0x26c316802303c7 0x154400a849b02f2 0x8966a7829a802b)) (q (w 0x10b60a4867514b9 0x126e67e8d4f19e9 0xbf46b885fd1d55 0x126c01f803b1a7a) (w 0x39bc4e5829b160e 0x1fec358842d03ee 0x26c0bc862d0292 0xee00a84f30ca6)))) (q (q (q (w 0xa7469e85fd1565 0xa6c0c8814b052e 0x1ee42b681f71396 0x13cc329862d0ff6) (w 0x5e404d803b1386 0x5201dc551002a 0x2e646ca41919386 0x2e64300442d9b8a)) (q (w 0x10b4299841b1bf6 0x2924534858103ca 0x125c33a85610262 0x1ac422384f3035e) (w 0x5432981790c5a 0xea00ac1910076 0x78a0c8c17902ce 0x644177809b0c5a))) (q (q (w 0x15440bc803b002a 0x3c2668bfc802b 0x5600a87f88077 0x31140af89dd0f45) (w 0x70409883a501fa 0x12ec15688ed119a 0x8a20c8c179002a 0xe944ee41e380be)) (q (w 0x12bc622815f0f56 0x26c0c881310cba 0x14f425d817901fa 0x19720c8c01511da) (w 0x27144ac42ad8262 0x1884314802505d6 0x350c0078a3902be 0x23b429e84bb01fa)))))))) (q (q (q (q (q (q (q (w 0x540bc81910262 0xab615687fa8323 0x64600a81c10321 0x215a216c365113d) (w 0x15b629e85ed0772 0x14f404d85f30fc5 0x64400a808d002a 0x19760c887b88c07)) (q (w 0x5d23bdc9110219 0x14f42b685131976 0x85c0f4800e82eb 0x25640c189c516aa) (w 0x34320c1ca7f06ca 0x2a741df810f19c6 0x102a10bc2ed1222 0xf9c173818108b2))) (q (q (w 0xb141a781770a26 0x17b434285850b0e 0x7b42d289e70862 0x85c0e681e50452) (w 0x23aa0bbc58100de 0x10c4f38271058a 0x8a40ba829303da 0x7340f281e91b32)) (q (w 0x60c10b877b02ee 0x1bc2c084e30f4a 0x155c195865d04da 0x26c30182ef0a7a) (w 0x18b40bc80150706 0x5600a81bd0322 0x1f640f285c912d1 0x2c1458a8b008087)))) (q (q (q (w 0x21fc00a87fc82eb 0x5de266854a802b 0x2d6c0a686f31581 0x543fa4179960e) (w 0x81c2908db2802b 0x1aca0c1c4471a26 0x1cf435f857f19d2 0x8a414b81d30732)) (q (w 0x277c0378183139a 0x60e1d783ad088e 0x37740c8c8311115 0x1f241d681830b72) (w 0x111c03789291ba6 0x72c0758418840f 0x87c48140eb856e 0x258423484e48397))) (q (q (w 0x1f240f78b2d07e6 0x277c3048e7b01da 0x1bc09989cd1ba6 0x464178844719b6) (w 0x12602483c681db 0x85e7408d450cb5 0x74c0738e3312c5 0x9c65cd880084db)) (q (w 0xb1600a8d0f0fee 0x18440e78e1b06f9 0xa6a1a7c65f0df2 0x386c113861705aa) (w 0xd3c1aa837d11fa 0x13cc50a826d0d3a 0x26c33a801512fe 0x18c0ec434f858a))))) (q (q (q (q (w 0x89c1158b7b04a6 0x8c69287fb03da 0x1f8c52e8c511526 0xd3c031c09b0cea) (w 0x19d41bb87310dea 0x21fc16284f306de 0x1434330434f8ff2 0x20021b2c4f312ba)) (q (w 0x17e433a8af5151e 0x5468787f706de 0xdc03788ac86fb 0x24bc1158a151d52) (w 0x1a7450a87970932 0xe0e2798ea9056e 0x1afc37e88490bed 0x185431d87810f0e))) (q (q (w 0x13cc32f836512b6 0x13cc5b88952875f 0x1bdc3948356877f 0xcc4574822703b2) (w 0x39ec24441d9875e 0xe0c0ec43af9c66 0x159a0ecc4f3075e 0xf1e1e6806d0366)) (q (w 0xde439b86ef033e 0x954113822d03ea 0x13cc1d7895d0cc2 0xf1a205c23d047e) (w 0x31c439b80dd0dde 0x254c42081f506f2 0x94c12b8227045a 0x8fc27983af0816)))) (q (q (q (w 0x125c1c181d9047a 0x26c00a85f90cea 0x1fe443f837d069e 0x151451a819c83b3) (w 0x76400a86a106de 0x185c1e4859a83b3 0x2dec16a84850912 0x1a7447e82270456)) (q (w 0x8b62798a1504da 0x1bec0f6805b033d 0x297462880631a4a 0x26c33a822d075e) (w 0x169c00a405b89e6 0xb143fc805b0ff6 0x272c112405b8aa2 0xebc6b881f7006e))) (q (q (w 0x43c64d403789e6 0x2b5c17f85d1074a 0x1262031c1f712a2 0x13cc47b869d142a) (w 0x54031897e833f 0x16e0ec805b0136 0x18e754819f0ff1 0x1fc202dc55100b5)) (q (w 0x9c400a419f8712 0x8b61c487e2844b 0x16a138c05f041d 0x272c14d405b845a) (w 0x35c40fb8037029a 0x26c112801512fe 0x18c1d78c811526 0x76433a822509e6)))))) (q (q (q (q (q (w 0xde3fc805b0136 0x1fda02dc38b13c9 0x1be201bc009006e 0x73c16284f306aa) (w 0x94c5bd40638136 0x1fec69281ed044e 0x19d40b38c511526 0xb1403184f30136)) (q (w 0xdc00487f70ff2 0xadc3cb4063845a 0x197c12b865a82cf 0xbe40fb897e844b) (w 0xb1427982250c2a 0x26c00a803703b2 0xf9a01bc7f900c6 0x1a8441d86930c96))) (q (q (w 0x14f43508a350a7a 0xdc00487f7002a 0x32ac4bf4063845a 0x1fdc0ec80630136) (w 0x5401b86a10012 0x3aac67c8b18806f 0x23f402b822880c7 0x39c16a8a070ff6)) (q (w 0x2b343c083bf06ca 0x542fc870f0d7e 0x2af401b8add142a 0x1fea02bc4f30136) (w 0x766279865f1c1a 0x120c16a83c90451 0x16642ce86170536 0x1fec137826b09e6)))) (q (q (q (w 0x15c135826f03b2 0x5da02bc09b006e 0x1f8c41c8a9318a2 0xb1402b86750c5a) (w 0x243fb87f9045a 0x186c15e806280af 0x2adc34540638c2a 0x319403182f9156a)) (q (w 0x1fec2798add03ee 0xdc00a85f90cea 0x15c16287f90136 0x1c3a02bc0150b4e) (w 0xa4c0ef40639a52 0x243fb82c5006e 0x2fa01bc01500ae 0xaa404c816d106a))) (q (q (w 0x11c40d3809308b6 0x4bc11d89390356 0xdc3fa40578376 0x1cea049c86f006f) (w 0x11b44a3890d0776 0x1b3204dc51b0c8a 0x2fe223836f152a 0x1d941d2876109f9)) (q (w 0x21a40878a770962 0x134403587a5017e 0x11ec3b989230bd6 0x111c329803708da) (w 0x19143fe87f90026 0x1a442e687b2817f 0x26c4e383e70716 0x6bc0d887a5040a))))) (q (q (q (q (w 0x1ee43228037017e 0x1f8c3fc87fd088e 0x26e33a8a930126 0x284c2be82df0c55) (w 0x19cc2998ad51742 0x180414985b707ea 0x111c31685d11a6e 0x2cba05fc4d109d2)) (q (w 0x5de1d283cb1266 0x22cc38d8c650541 0x2a24480824b01aa 0x1a5c1b7838b0d22) (w 0x17ac02a806b017e 0x19d449089230a3e 0xdc322846d092e 0x18b435887e30136))) (q (q (w 0x1fe43fe84470ff6 0x271a05fc0930f72 0x1e94085851b00b6 0x2fc0d781b11526) (w 0x1ff43fc87b9088e 0x18b435886450136 0x16e04980370cea 0x14cc5b4838f161d)) (q (w 0x1a441558996817f 0x1a4c34780a1084e 0x1ec00741d99816 0x5fc34a41df80ea) (w 0x2a5418e80b5039a 0xca404d8801175a 0x1f8c3fd805b0c5a 0x1e9402a892309a2)))) (q (q (q (w 0x248428f85eb00d6 0x1ff4223803708da 0x26e04987b90ff2 0x33044008bad017d) (w 0x147c26884e90136 0x125c33a89211246 0x1fe43fe805b006e 0x2d42e781aa8137)) (q (w 0x1ff42238695190e 0x21a40cb40b58ff2 0x337c597810f1586 0x2d41b786910556) (w 0x6bc0d88a930f4a 0x1fe43f187b90136 0x24c01b867500b6 0x12dc18b808280b7))) (q (q (w 0x2994025817c8107 0x19141c4814301a2 0x16c01b846d0c5a 0x154402d862d005e) (w 0x1e4c4c4869a805f 0x5dc142405b8b86 0x55c0ac85eb15fe 0x26e01b846d08f6)) (q (w 0x30cc1a384231869 0xdc01784b308da 0x12c60783c4805f 0x2fe0d88c7c816b) (w 0xe4a017c223005d 0x5de54488f70c8e 0x24bc1b781ed0415 0xee4258810f10d2))))))) (q (q (q (q (q (q (w 0x5f601b846d0bda 0xf4a0bfcd450da5 0x221c2b3419781aa 0x16e02d88008417) (w 0x3772113ca77125d 0xba116c23f127a 0x2d64256402f8cee 0x19143f187fb1ada)) (q (w 0x2004017803708da 0x1f8c27387fa8477 0x194c31686b1005e 0x133c55e423b8476) (w 0x29dc6328b6f0f06 0x40c4e942578222 0xdc25b8b5d0207 0x42457b426b8476))) (q (q (w 0xe3c46284b11586 0x111c4948dd3074a 0x1ee4017803708da 0x8ec13587e302fa) (w 0x1ee20bec7f90ffa 0x9ae01b823b9376 0x24a41d28c510961 0xbbc236826b04df)) (q (w 0x1ff4017803702fa 0xdc02d817d8ff2 0x4ac081800e80b7 0x11b425b84ab17fa) (w 0x35c2081c7b9006e 0x59c3fd8d6d04ae 0x169c3f182b71966 0x40c2fc802f00de)))) (q (q (q (w 0x86a02dc17d00b6 0x22443118051048a 0x11b462880d1169e 0xbc316832d05de) (w 0x14601b805b1376 0xcb402883890b45 0xbc01b805b1376 0x337c06840518c5a)) (q (w 0x5f61958baa80b7 0x1ee204dcb050135 0x62408640938126 0x2c3c0858141031a) (w 0xe943d2838f0962 0x1ff449484e314e6 0xcac01b846d00de 0x24c316802f0292))) (q (q (w 0x1b1c55a410d80a2 0xbc037809a8313 0x16040f384fa8137 0x12c04f8b1107ce) (w 0x11b425881ab086a 0x6ec4688c94831b 0x12c4601891483cf 0x814561800f031a)) (q (w 0x1e9462d81e714fe 0x1f8c04d81af0362 0x144049803708da 0xdc11d8093821a) (w 0x22ac54a84348137 0xe241d28663078a 0xb0c2368c510962 0x26c01b82ef0046))))) (q (q (q (q (w 0x5f2028c0510126 0x1443fc40938c5a 0xe3c1e1815480a3 0xbc081895500de) (w 0xd1c1d28a81021e 0xbe2a8803700a2 0x11b425b810517f1 0x26e28c83e680a3)) (q (w 0x1ff2081c90b1001 0x40e08187f51386 0x43648b8c791279 0x35341ea83a50279) (w 0x2c6c408413d80aa 0xbc268840d092e 0x111c72b87fa831b 0x103427984f103cf))) (q (q (w 0x111c2b3818d09a2 0x63611187f51242 0x11d409580ef01ad 0x253c1ca82d081af) (w 0x159c4678c491162 0x35e06b82488257 0x40c1f3818d0ff9 0x3540eb84e08207)) (q (w 0x2d1c37e8017145a 0x2a9c0da81590c1a 0x636490844701ca 0x317c39084d30541) (w 0x288c56289d71bd2 0x111c0178b0b1012 0x63449085291246 0xb4427041b5892e)))) (q (q (q (w 0x5c5a386f701aa 0x10e41e68ac88437 0x5c02e821b0aca 0x9a200bc1590c1a) (w 0x1fcc18b8a43121a 0x1e1c37e81d71162 0x12043008de90b7e 0x4c45b4841b072a)) (q (w 0x155c24b85330372 0x20b4275851f07d2 0xbc223856709e6 0xbc40887c51242) (w 0xfa40f3421b8206 0xe3401a88e683cf 0x113c44c82bb02ba 0xe5423e8d150256))) (q (q (w 0x35340f3858d1892 0x125c0dc8131012a 0x1bdc5a284e90a3e 0x159c2798b470e96) (w 0xfa429183df088e 0x86c3dc89210a52 0x2563fe87f50206 0x6ec4d582230095)) (q (w 0x12bc71687b10526 0x43c299805500d6 0x2044072883702b2 0xfa41f0802f092e) (w 0x18b40a484cd0206 0x248c268851f0aae 0xff2095c0951242 0x14a42c68c3b0022)))))) (q (q (q (q (q (w 0x134409581b5031a 0x125c49089230a3e 0x524266810307d2 0x4604a85570c5a) (w 0x202c41487dd002d 0x125c04a81490022 0x19dc08183e9005e 0xc5c09b815c8023)) (q (w 0x2dcc21280d6802f 0x1e9403f82b107ca 0x112421b80958372 0x22c45ec894e81af) (w 0x30bc2cf80bc8207 0x18dc08640bd8376 0x2f2086c5230a52 0x2f61588c2f09aa))) (q (q (w 0x5a095c02f1005 0xb2c6a6800f01f6 0x63618b880d0612 0x3ec4618035001d) (w 0x27b20dac0d901de 0x1ec1ea800f074a 0x1ee05e805500ea 0x253c458825306b5)) (q (w 0x1a0a0f3c72d119e 0x40c10dc37304f2 0x2cdc1c284788477 0x4c440087e3031a) (w 0x13a409581af1132 0x63627980110ab6 0x34c40038121125d 0x12041e783a90756)))) (q (q (q (w 0x86c08180df01ce 0x63474981e7173a 0x125c2af855b09e6 0x5a073c0110256) (w 0x147c2ae87e3027a 0x2543fe4017835e 0x158421b8449088e 0x4ac62681b5002e)) (q (w 0x2b41c88a72802f 0x37a4303825118c2 0x19ec3fe837106e6 0x125c2ae852313c2) (w 0x111c3fe4095989a 0x4ac00b80950ac2 0xe4423f84e4812b 0xadc63583051422))) (q (q (w 0x23c0ee8b24815b 0x29c007890d0492 0xf7c1f483e7014a 0xa9c4008103015a) (w 0xe443a68c48811f 0x313408682151466 0x5b404740a586e6 0x1f7c0d381ab02de)) (q (w 0xdcc1b880a50262 0x27841b786790cf6 0x125c28f855d0a46 0x17e46268a15035e) (w 0x23c06b8560811f 0x39c00b812b012a 0x1ada00bc7b90022 0x286436b8489061a))))) (q (q (q (q (w 0x285415b86470682 0x2565458d1e811f 0xdd4516896f05b1 0x3945ce87391172) (w 0x2b1c04a84f109d6 0x2b1c12885d9014b 0x1ec3fe40a7812a 0x200c2af855b014e)) (q (w 0x6c43d2802f035e 0x1ee62887e3186e 0x1af41fb82531651 0x200c072807b189a) (w 0x5242668011005e 0x1ee00b85570c5a 0x53c1eb83950401 0xadc2af84f31752))) (q (q (w 0x1222053c949108e 0x94c0538a15157e 0x1ec4238949141a 0x4600b80e50022) (w 0x156c2798e930475 0x4600887f4802f 0x31bc1b885d302ed 0xf9c2a78aca80f7)) (q (w 0x29e2e385c91216 0x35e31685b50021 0x18dc22385a11639 0x245c62687fd01cf) (w 0x3842086c4f30d3a 0x291c4eb41218f2a 0x1e9405389a6827b 0x2bc20c6c55709d2)))) (q (q (q (w 0x159c2b08ab10a46 0x69e223858d189a 0x63622385690319 0x9f4494803f16fd) (w 0x158455881a7168e 0x125c0a1818d189a 0x4422385690b1a 0x35e09580d70fc6)) (q (w 0x4ac06b810d1001 0x2d841f340d78ffa 0x2b2c0d1854f030a 0x24341b58385013e) (w 0x61648581bb0286 0x2844b2854f0ed5 0x6360dd814308aa 0x101412e802b14bd))) (q (q (w 0xae33881930c3e 0x12c187862902b5 0x4dc1c281ab050e 0xf3c13883d482b7) (w 0x69e1078b388327 0x32a0dacaf911cd 0x2ddc45c41e78246 0x8060e681cf14be)) (q (w 0xd2c52f824b03d5 0x80416e835106b6 0x8060e7835a83d7 0x7ac1c7896311ae) (w 0x13a45ce872d119e 0x7ae27884eb09e6 0x36fc2ee83a913f5 0x7ae2e081ea8437))))))))) (q (q (q (q (q (q (q (q (w 0x8ee02f81f90451 0xaec0658ca505b1 0x11f41d8838d0246 0x1b462a83d5072a) (w 0x233c36f86e509d6 0xe3453881e68247 0xb641368387066a 0x8fc12082b90546)) (q (w 0x20020f3c7210dbe 0x48c3d281e703d6 0x2e742788559119e 0x13cc0a485f9092e) (w 0x48e224812283cf 0xa8c36d83870c1d 0x7ae11f82411516 0xf9c015808b0369))) (q (q (w 0x17040c681851216 0x159421b88010372 0x79c09187a50366 0x13a42798b9d0de2) (w 0x1f8c0a480d7092e 0xae008812b0436 0xe941d881a70961 0x93456282a28247)) (q (w 0x1c7c5bf83870476 0x64c5a28b470892 0x147c29181231442 0xdd2091ca150436) (w 0x29e40f583b10f9e 0x1c8c397871d16fe 0x1ba437386ed0dd6 0x158c224843f0366)))) (q (q (q (w 0x86c01581230ac2 0x4ac06b85f90022 0xae3f181370292 0x48e16c820105b5) (w 0xae015897f01ad 0x1cb45ec8e4d1d21 0xaec270812305b2 0x2546b183951506)) (q (w 0x157c2ad894b1ba6 0x394037827d1602 0x48e27984f10f72 0x50c255845f04bd) (w 0x199c5ec41858a3e 0xfdc461803d0c26 0x9f435e8095090a 0xb8c3dc80e500de))) (q (q (w 0x13340918c4d030a 0x18b409587e30056 0x17e424b80110aae 0x105c542402b81ae) (w 0x87c4938d370c12 0x40c5168ce10442 0x111c2d6894f1162 0x191c53884e4812b)) (q (w 0x18fc1b88afb1aca 0x3aa415b8103002e 0x273c27884eb09e6 0x27c4da800e802f) (w 0x1cc09886cf175e 0x1ce0dc87a5043a 0x73c1c681f503c5 0x13c42758c61173a))))) (q (q (q (q (w 0x17c50386ea81af 0x10e45b483d70366 0x28642408c5501ae 0x3aa400b80e501be) (w 0x4401784971006 0xe4404a40178056 0x111c2b084890342 0x34542778ab080bf)) (q (w 0x17c0728a190cf6 0x15842918c4d142a 0x2af4073405f888e 0x17e626805f122e) (w 0x40c46181f519c1 0x2b41ef4095929e 0x1584291867b0cf2 0x17c3fe40ad989a))) (q (q (w 0x295202fc4970256 0xb8c591833917d2 0x238206bc8df0a2e 0x37e3d28b4d0142) (w 0x1cc28e850907ce 0x2b2039c7b90372 0x2b662a84490722 0xdbc05680731001)) (q (w 0x25406c80e51432 0x285417784970c5a 0x35c09589cf189a 0x4ac4e78a151d52) (w 0x4400b805f0bf2 0x5bc21940178056 0x17e2ed87108057 0x1ce16c8bdd05b5)))) (q (q (q (w 0xdea00bc0170fe9 0x2e7c34c8645129a 0x2b60dd80bc812b 0x1d2205ec6230ce1) (w 0x312a06bc3b7171e 0x24fa073c4e9199e 0xc6c5ca41238602 0x5ca0b7c137097a)) (q (w 0x12f409b804d0c52 0x5ce4f5828e809b 0x15c41f1870d1a91 0x61634f85370a7a) (w 0x64e25c86a50e09 0x11cc2a4805b1595 0x27c0bd405b8376 0x24e40c782490d22))) (q (q (w 0x18c46c4417b8376 0x50c25789d11b3e 0x14fc25c85750b52 0x12e42d48184834f) (w 0x198c1098c72830b 0x12bc3108629147e 0x14fc0a185710956 0xc9435284b90b52)) (q (w 0x5ca0dac801170a 0x14f40c285710d52 0xfea0b9c4b90d3e 0x333433486a70316) (w 0x1a8451a83e6830b 0xf9a0c5c1bd0fc2 0x1a9c46985010f3a 0x1fe4279880083c7)))))) (q (q (q (q (q (w 0x34520f5c7f503cf 0x174c32989290752 0x16a43fd85b3088e 0x1fe427884eb0ffa) (w 0x1dba100c7f50f72 0x39c100421f854a 0x18dc64f40e78b5e 0x20043fe87fb03d6)) (q (w 0x34aa100c5a909d2 0x39c100422186aa 0x25440140e78b5e 0x151c2a6420189d2) (w 0x200c0f588bd1896 0xec460d424189d2 0x80412042458752 0x7c1cc40e781ce))) (q (q (w 0x80407082da8403 0x39c3ff42418732 0x14d429d88e281cf 0x95e2e98c488497) (w 0x35b212fc395149d 0x32cc1b8870f14ee 0xadc69f8d6502ce 0x5640d781a684d3)) (q (w 0x200c03782690fc6 0x3942d487fb02e6 0x1ee4274883f0fea 0x39c3ff8895036a) (w 0x29cc3fe40e789d2 0x120425e815f00aa 0x13a461687f501b2 0x35941b980730262)))) (q (q (q (w 0x6e40b787e3056e 0x194c59580951006 0x30b40f585af09d2 0x1ffc27487f9112a) (w 0x274405a417381ce 0x35941b7853f119a 0x16cc446816f0fc6 0x12f459581730aae)) (q (w 0x13a407387ff0b52 0xd4c1aa870e816b 0x5ce566822a81cf 0x196c23183911279) (w 0x25220d3c4850912 0x9f45068111109e 0x6d6072899906a6 0x3443148049061d))) (q (q (w 0x174c69b40498096 0x2fc461b8c1c8097 0x1240d5426988da 0x3ce0798d4c8093) (w 0x12a135c3a51199 0x3bc6a6426d853e 0x922077c16502c2 0x9c610f890d188e)) (q (w 0x243415581dd04cd 0x99e042821f04e2 0x9c655e8a691171 0x15a142c3531105) (w 0x148c54240578712 0x118c6df8d14851f 0x122424283910c26 0x111c3298b2b0ba6))))) (q (q (q (q (w 0xa4e25a87f501ca 0x26646df85230509 0x200431b8a27155a 0x3941498b2b0b8a) (w 0x1ee422384b50fea 0xa6e0a180488527 0x7ce0f98ac50455 0x200c61c82930ff9)) (q (w 0xa4e3ff80b5112a 0x2a3c2d585c90d21 0x2bac54442a78d32 0x29dc3f142b18222) (w 0x2dac13e80e70be6 0x17145498801035e 0x3943fd825f02b2 0x111c33a806f0fea))) (q (q (w 0x12d415387b90ffa 0xa4c44a8ca70b52 0x3a13ec7ff092e 0x32246008cc713a6) (w 0xb165ff800e8527 0x2d244c58bf7198e 0x55406c89d30922 0x11b40378269021e)) (q (w 0x22ec3098dbe84d3 0x1fd43fd8155090a 0x39403785a91006 0x9a615382690fea) (w 0x30aa153c92b1765 0x274c2b0851f1802 0xa9c087815501b2 0x24a2153c44700de)))) (q (q (q (w 0x73c23182710752 0x394242861b05b6 0x1fd459585c51002 0x1ff4153844704d2) (w 0x1ffc05a88950f72 0x34842bc426984fa 0xa4e1cd829284e3 0x30629d80c10495)) (q (w 0xa4e3ff827d0525 0x9a43fc81930ffd 0x1f8c0da87f48327 0x50c0de8048836b) (w 0x6d460c836f06d2 0x2272024c4970ff6 0x12407281431b4e 0x1ff440185a9036a))) (q (q (w 0x2d43fc81931002 0xa4c3ff889504d2 0x9a43fc40498f72 0x276c14483248327) (w 0x16a429e869f0952 0x9f444a80490326 0x2e5c43940498ffe 0xdbc3d28131037e)) (q (w 0x1f8c0c9cd6504da 0x1fec22384bd0636 0x4d45f841b58b52 0x111c0c94135801e) (w 0x4dc1b141938ff6 0x1fec0da81930fc6 0x1fe42d484bd1006 0x14fc0e088728327))))))) (q (q (q (q (q (q (w 0x1fec6b2836f0262 0x1f8c0e3816e836b 0x5be2d484bd036a 0x6d60e085031199) (w 0x12444a816f0325 0x2d63fe80b50ffe 0x19d425e8a930559 0x1343f1416f8b52)) (q (w 0x1ffc02480b502de 0x10f44334049912a 0x1132026c523168a 0x2fca05ac7a514a6) (w 0x274c59d8ac317ee 0xe6c644416f896a 0x16bc3ff416f82de 0x14c1f340498092))) (q (q (w 0x16c157847080a7 0x404522405b8a92 0x27f2080c3ad0ba6 0x6da0c9c5d90a5a) (w 0x6dc3e3426989c6 0x253c264837484db 0xcbc41e8bbb01c2 0x100a13ec7250e6a)) (q (w 0xa26295883d065e 0xa4e31b840310a9 0x36c36480d51bd5 0x137c6a8885307be) (w 0xa9e08c84470ab6 0x315c36484df07bd 0x2bb2156c119129e 0xb2e1aa8119056e)))) (q (q (q (w 0x141c327826106d9 0x2c22130c407176e 0x229a168c9a5191e 0x35340ae42df8c46) (w 0xc16479848e82bb 0x572184ca2d1c21 0xc5c09781b91346 0xe7422e415d81fe)) (q (w 0x21c0ee84290066 0x2b2019c2ab1a96 0x210c387407f80fe 0x62c0b8828a810f) (w 0x25ec10740ad8a8a 0x31120c5c4610906 0x71c0188129198a 0xc607f8a7d0982))) (q (q (w 0x7763fe88f10ff5 0x4b44fc420f9006 0x2e34401412d9aca 0x16a410787f88517) (w 0xeb44b9431b8fee 0xc64104431d8c8a 0xc7408781190fc6 0xc8c62187b8863b)) (q (w 0x200428d8789063a 0x1fdc595831b10f6 0x343c3fa80490ffe 0x160a18dc0490fee) (w 0x36a43dc80ff0986 0x2004223887d0a36 0x16a43fc81dd0ff6 0xc6c02487ff0fee))))) (q (q (q (q (w 0x1243fb8d0f0fea 0xffc04e431b8ffa 0x1cec152821f0d2a 0x8141b68a630d22) (w 0xfe4249431d8376 0x10a45b383e710c6 0xc7404483e50556 0x8140ec86210c9a)) (q (w 0xffc14842ab8376 0x924152821f013a 0x2640dd8691068a 0x5ea04ec1bb1722) (w 0x51c24a802d0066 0x218c0dd80f7001e 0x214019818e805b 0x49e0dc812682f7))) (q (q (w 0x24d20c7c0ff0986 0x102452b41bb8372 0x12fc352851506ce 0x1fd440082a586c2) (w 0x1243fb8d0f0636 0xa144a7431b8ffe 0x219c291852918ee 0x289c31b8d3f088e)) (q (w 0x2ab43a08a90850b 0x219c2918b47048a 0xa161428a27088e 0x1ffa18ec0490fed) (w 0x2de41b643259656 0x77c431873b02da 0x764155864d00ea 0x77c04e802c80eb)))) (q (q (q (w 0x1d4317820501ee 0xc6c32985a90092 0x26ca016c7ff0292 0x2741f6869101a6) (w 0x34e17789b70142 0x2a5406988c50059 0xbf44d681ed0f4a 0x83c10283ad088e)) (q (w 0x12417782b70232 0x1ffc59581490b52 0x26b2016c31d0a3e 0x218c0bd40d3875a) (w 0x77c3f1820d1456 0x218c317848e81ef 0x1d407b857b013a 0xc6410283890b52))) (q (q (w 0x1d63f189a303be 0xd141248187043d 0x231405083ed0352 0x1e9454a81df00ea) (w 0x1f8c1c489a301a6 0x2cac32985a9041e 0xc7428f87ff0636 0xca016c447005a)) (q (w 0x43c10482c90212 0x1e944d181df094e 0x1f8c0d781b10632 0x83c1d6892d1242) (w 0xc74595802d0b52 0xb63fe87f90ffe 0x148c1a682450ef9 0xec422385c50c6e)))))) (q (q (q (q (q (w 0xc7465b83248067 0xb63fe87f9005a 0x1ffc191818f0f71 0x75c4814075805a) (w 0x3de26187b881a7 0x1ee2084c02d0ffe 0x1545e0417b805a 0xadc66a810f02be)) (q (w 0x111c0dc81bb0fc6 0x1fdc0bd80ff1656 0x1d408480490ff2 0x231c0d241098ffe) (w 0x1eb446080a100f2 0x1541f38bc10aa6 0x43c0dc815f19f6 0xadc6918cd51052))) (q (q (w 0x1fb203cc7c101fe 0x208403a80790376 0x1243fc87f70b52 0x34bc3e080ff180a) (w 0x11ec01687ff0212 0x147c0de8342805b 0xeb425f850f10b2 0x194440140759656)) (q (w 0x1243fb807500f3 0x1d63ff8895005a 0x1e65958a4b00f1 0x1f8c3dc88c91281) (w 0x225403a87f700f2 0x1ff401687ff0092 0x1fe44bb87f4805b 0x21b203ac31d005a)))) (q (q (q (w 0x275203cc461182e 0x6e403c87e305be 0xe4428f8d510f72 0x1184442882f1006) (w 0x1fd459584f311e2 0x12403a87f90fee 0xb418d87ff0b52 0xb43fa40758ffa)) (q (w 0x2cac44487e2805b 0x1e6016831d0ffe 0x1a543118c250be9 0x15146cb83890aee) (w 0x200a084c5a90d3e 0xc640de81090202 0x2cac03c897509d2 0xc6c03a802d063a))) (q (q (w 0x3ec43840798ffe 0x1ee426280ef024e 0x1ffc03a8323037a 0x2514645407980f2) (w 0x1f8a084c63710b2 0xc745958079131e 0xe2446d41278ffe 0x424401869f0a8a)) (q (w 0x43c08981bd0b52 0x39471480cf018e 0x1ffc18e8b2b024e 0x1e401680750636) (w 0x200c34f812c805b 0x2cac1d687e31496 0x23240808b2a819f 0x33c46487b90516))))) (q (q (q (q (w 0x1ffc024802d0fee 0x1ff403c80750636 0x1eec5a58c58805b 0x14b46de40498a4e) (w 0x1e65dc8d5480eb 0x2492067c2750b35 0x16bc0164101942e 0x104658402d8ffe)) (q (w 0x29dc06a82fd0213 0x49e38787410d76 0x4b63878df1044d 0x1ec2e98de916dd) (w 0x240c00d8539088e 0x5ee15b82d901b6 0x21a40b48a770dc1 0x3a4c1b8833f0a46))) (q (q (w 0x36c481801b0c7e 0x1ff20c3c2b705b2 0x1ec184417b82f6 0xadc29c8285088e) (w 0x63e1708b4480f7 0x6a653b8dcd168d 0x5ec23d807b0ff9 0x5ee008802880f7)) (q (w 0x34da03dc02d00f6 0x200a0ddc27918ca 0x954140407b80f6 0xb6400d80db16de) (w 0x40a0ecc2b71206 0x174c63782b70a72 0x2f2469d824083db 0x34cc0db8df90cb2)))) (q (q (q (w 0x6b40f68637144e 0x1bbc387874103b2 0x14e42e98c6f0e26 0x14e4387848b056e) (w 0x174c6378a11056e 0x7b61278c92835b 0x14e463781d9035a 0x1ec40d881f0ba6)) (q (w 0x289a03dc3dd056e 0x3844069404d809a 0x37a438786f70026 0x1c540268c6f088e) (w 0x6ec6f48c6f0e26 0x1ef43e284470ba6 0x1361ee807b0f82 0x5541ea8d630249))) (q (q (w 0xaec4b780d50a4e 0x1ee36c844705b2 0x6c4069c2a10c81 0x36c06a8dcd14e6) (w 0x29e4384875100f6 0x1c5435f84030e2e 0x200203dc70f0e26 0x82601681d98102)) (q (w 0x15fc30e8d1108d5 0x36c106c1d70de6 0x347c16b82d90036 0x111c03d863f0572) (w 0x1764294867c843f 0x36cc27a827c844f 0x87c2938daf0412 0x111c03d863f044e)))))))) (q (q (q (q (q (q (w 0x1747178a72843f 0x14a430a86371846 0x2b1c68389d70a46 0x87e223821f0bb6) (w 0xf7c0a887611245 0xdd41db8a7907aa 0x1adc1c687310e92 0x146c5144151888e)) (q (w 0x1fdc008880104ab 0xfc0ab827d805a 0x8240a8805d07aa 0xb7430a80e1069a) (w 0x176467784e105ae 0x87c11f823d1bd2 0x1d1c3794151888e 0x1943b081d7076e))) (q (q (w 0x111c0ac89230416 0x19400f8a72843f 0x6c40698c48847b 0x1bdc10f87470e36) (w 0x75c00286f30dfa 0x1fdc008847b041a 0x8f42ec85db088e 0xf52002c02d05b6)) (q (w 0x12069c05d1ac6 0x18fc198833314f2 0x54451682091c22 0x3122002c5db088e) (w 0x1d2c53c8d5d15b6 0x18dc1a980e70806 0x28b42ed85d9000a 0x3122002c44702a2)))) (q (q (q (w 0x75c1f986f30e8e 0x185416d823d150a 0x2b1c68385230a52 0x111c51682091c22) (w 0x100a106c79513ae 0x87e31b8a591a0e 0x28b40028795041a 0xa82002c44702a2)) (q (w 0x1ac06a86090e36 0x248c1058dcd07ea 0x28b4104827d088e 0x1406d80e5088e) (w 0x8362ec85db02a2 0x35453c8d1d1171 0x18dc1a980e70806 0x28b42ed85d9041a))) (q (q (w 0x1406d844702a2 0x1d1c1f98c48800b 0x1c9c3958529168a 0x824708835b158e) (w 0x1e5410f8447145a 0x544516800513ae 0x1602687fd088e 0x5464ce851f0bd5)) (q (w 0xf52002c0051005 0x1ea104c3b100ba 0x174c6f48a1f1a12 0x384203dc4470412) (w 0x37a403d87950526 0x1ff422385d3143e 0x1fe402680051006 0x6a449040058f72))))) (q (q (q (q (w 0x1622026c06f1556 0x2f84490407b830e 0x14a43d44187888e 0x248c6e680e50a46) (w 0x6a60378b011242 0x8360a1837f01a1 0x29e43a7864300e5 0x34c2ec87a9076e)) (q (w 0x5c23d8a29027a 0x153c48c88d507e2 0x29cc316820d0a3e 0x111c49483a500de) (w 0x2040d482ef00be 0x2a2c7084073805a 0x4f631482028103 0x13b4201800111fd))) (q (q (w 0x17c5398919107a 0x1bc68e844713be 0x649487a10c6e 0x218c545851f1805) (w 0x95457b894f0206 0x22fc00b846d0a36 0x1bc539838f1002 0x4c026844700be)) (q (w 0x1d04120404d805a 0x1ec1a980e70616 0x4c02686371a3a 0x17c0378a73056e) (w 0x31446808072809b 0x18b41968801117e 0xb43fd804d0fc6 0x147c10687f680e7)))) (q (q (q (w 0x43468e80010306 0x1343f180730c6e 0x1bc539862d0ff6 0xb40028929074a) (w 0x373407288968003 0x1bc58089211246 0x4401404d9252 0xfe01f80d68003)) (q (w 0x1ea2000c0010ff9 0x278c48c80a50c7a 0x2e2c49483a9088e 0x29cc2e989d707e6) (w 0x37a41f9828f00de 0x111c53985d313ae 0x200c49483a900de 0x100c198803280e7))) (q (q (w 0x2e2c60c8a2710ce 0x111c4ef85c51252 0x1400080731006 0x33dc4a440018ffa) (w 0x1615b8ea9108e 0x8a2000c0010ff1 0xb543a186c10212 0xce55e865f0e26)) (q (w 0x1ce14b8dd50531 0x1ee38586e9036d 0xd3407280a58992 0x35e037863700e6) (w 0x9146a284131295 0x39406d803309a2 0x18dc037889b1602 0x4262a783ba8207)))))) (q (q (q (q (w 0x36e2000c0010f71 0x1d2c3898c490402 0x2d1429384f30e82 0x2eb44908567168e) (w 0xbc2f2410d888e 0x16c20c1c47b005a 0x20040168015005e 0x88c40941a98002)) (q (w 0xa9a100c02d005e 0x248c2768921175a 0x40d482010fc6 0xb401787f68403) (w 0x4646428188841b 0x2af422382b702ee 0x83433a855b0fc6 0x5de00081a90402))) (q (q (w 0x13b427a82cb0559 0x8340bb87e31232 0x5de00081a90cea 0xb44432813f10c5) (w 0x541c487fb1612 0x18b4000802f0996 0x248428f81770ca6 0x6a4016892309d2)) (q (w 0x17b44a1800e8313 0x2634682813f0272 0x18b428f86b105a2 0x8061c48653002a) (w 0x2c2404e886310c9 0x8dc448409d840a 0x250c007813f16ce 0x27414185530116)))) (q (q (w 0x268c10287a503be 0x2694100891909d2 0x132c00a83890ff6 0x194c3168001005e) (w 0x6bc0bb802d0352 0x22e3fe81890362 0x190204ec6891045 0xbf417886650396)) (w 0x4646ad8ce70d92 0x4cc3e482b70b5a 0x29cc22388150fe2 0x17780de))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1144046261781069877),(2,117572611132889175662338073),(3,220453289377796),(4,8120885333),(5,8523382169133892935827),(6,136903627317395),(8,7933054781343073214504),(9,508960087898234885),(10,140203840405625),(11,968390476238168117),(12,16979255381),(16,139102516093015),(17,15503646772),(20,14363033721),(21,932349589020999830),(22,983093),(23,17114521721),(24,1013427026428895377),(25,1393962647991047169484940232232357051402092548),(27,17114497145),(28,30830744594392693826854916),(29,5030592245946530158944267355177092),(31,252565762797351150817646927893),(33,1139507474359001140),(34,7010587004608040738951),(35,972895731307323527),(36,38387195238940656766492694),(37,572019281996030000),(38,37480869809092466439356441),(40,968391031631585332),(41,8043753310768690921651),(43,9408924967160140472465),(44,62127104729095),(45,72846267120461842346066065),(47,572019281592967209),(49,143617668984422439949571260420),(52,436871705521192977),(56,31133049948863736154619920),(57,4686022496002326732808),(58,572024229798273103),(59,84121834545192),(60,26297235944888287109382148),(61,3542036096222341898256),(62,84121834528808),(63,1085487367232561192),(64,4686031492757160575020),(65,69521167687164059169529896),(67,26296276646654006083641348),(69,594278924311150570084929699865),(70,8855477610603995136054),(71,27808467073957205939494936),(72,572010484829167641),(73,76472417223339398754893865),(74,1148557009912299735),(75,38386900045998382567800838),(77,981902930562629780),(78,1035945570361876582),(82,309514025996577881412516085776),(83,1139541012282531985),(84,549710667369788644338594611334),(86,77077913344507010597699732),(88,418881500093194260),(89,490926998093725742),(90,8855085735856715866153),(91,7674768860557446545543),(92,9408879933364500881543),(94,1139540462862303411),(95,53327991832593),(96,1013432526336352469),(98,572025878461775924),(99,463918594938707993),(102,127008694264021),(103,499956190064197679),(104,999917328870719671),(105,43982142996487),(106,218254735982601),(107,21104030014089462175502829568833822736),(111,64987400675171622221717520),(115,1783494176009527342),(116,4649043430118823223321),(117,20770952211765379494974515999617990660),(118,170159960874955659905719694355698410659865),(119,7969822190145161576488),(120,828752501658509364),(121,959350843269783592),(122,10000425012),(123,136903762026520),(124,959370085729984564),(126,10268876852),(128,633902377325933420680353079318),(129,1416267478405912831003571231971093450200449049),(130,117108257234996),(131,10000310324),(132,118211594543239),(133,14295408692),(134,21104030014091276007066705870251720736),(143,170159960570687326689360508631059458727960),(144,4686031501553253597228),(145,828762948428464278),(147,1703866024375872321021753306529796),(148,100615582834820),(149,14429438073),(150,16948833462204113462208488191410880516),(153,47832447131655),(154,65289927305011402011459716),(158,1040447525151498375),(162,968374534258720808),(168,532377689077271942102002049032),(173,569519521387196756616023376025),(174,117110270533672),(179,562980193548214313),(183,16711868629),(185,277316099921608229407858753544),(186,14942245535912384790553),(187,41875022753528291492438418360623243289),(188,16624648665753294066606101),(189,954829647966019624),(190,76473708635052641626783785),(191,20771134768315858466097421907279626286),(193,140204712828981),(194,1139543211977138389),(195,64987510945757363110674457),(197,314467903212934435990243786758),(198,1085485721589309585),(199,14942434725583399936070),(200,20937876514619975096159613612529623048),(201,572025879736803407),(202,140204444491991),(203,1787967539536666642),(204,37782510954677715259981856),(206,1148550411231789246),(207,1148556456263385142),(208,52232909922324),(211,309521886191328365325746274324),(212,1080987066072793141),(214,314470925933352358087085096985),(218,9445746395516713492633),(221,4169428084749983195183),(236,5608368711288796930101),(237,1148513572759175208),(238,1080990362929733719),(239,80274080735272),(240,11073388584),(241,76473450434700800018809047),(242,11611185204),(243,138553498247253),(244,11074052148),(245,138553499222109),(246,62129789444141),(248,237713202851774116047855476780),(249,572013780679335944),(253,18740600954530314533937159),(255,8117526774614708133940),(257,1040435979809603719),(258,17114554581),(259,20937876514616649996771352375047036953),(260,56630217744391),(261,37480279454750158468251680),(262,17113464885),(263,1144046262183272535),(264,2576145820408806596963043438116868),(265,968374537145409671),(266,14905541237433698803765),(267,2535603291982183769008725134245959),(268,62126970511365),(269,69825901371471),(270,1116994424627699753),(272,562979093499682836),(273,1892392),(274,68727664771117),(275,572024230469443663),(278,37783064338996525166714933),(279,4686031507602916499503),(280,309521886228271399666941878297),(281,100615448576132),(282,828746453270036520),(283,12416589864),(284,12416262184),(285,56627600588807),(286,508960086690045957),(288,97926090784100854744367129),(289,220455974060076),(290,31133160611322576867893269),(291,27808430148951558582378502),(293,1013432526470570197),(296,34156213048129349400985616),(299,807175293178304811211892047940),(300,1842018978516606982),(301,463918594536169494),(302,8338919220998489505940),(303,46734613094405),(304,76170517976495792168534069),(305,563009333156831302),(306,824254949345116212),(307,5132043908648479122925895566794792),(308,10626441541293139370017),(309,123709487784007),(310,1012721998336620022627687407632),(311,549710364953654599419194318873),(312,77379554490088415019925649),(313,30239925592079),(315,563000536124137532),(316,61026586763311),(319,76774980719650129333895310),(324,38388006868658302424105004),(326,8302007728900337221777),(333,69521425950588290358050857),(338,139104932864213),(340,132503634845841),(344,38083414068363281817608211),(345,38388006958739093010702380),(352,77379554494590914934702240),(353,12282388532),(354,972895730904744068),(355,689132116713570344),(358,118478493705750165850341382),(359,5030572426814613989120105539313717),(368,69827377602630),(369,4686036006254808907861),(370,846777896962129972),(371,846777896961998900),(372,828762946682650664),(373,846774597487591476),(374,846777896022474804),(376,53332421566486),(377,572010484829167671),(384,12819292332),(385,3541923490836615577604),(386,65289853518002667821711440),(387,1139508573870653492),(389,20771479556892768090213700853664260100),(390,37936842579973),(392,101717106917416),(393,101717107744820),(394,136901614297140),(395,101717107744808),(399,136901613223976),(400,1153058408301273140),(403,38388007003780588386312247),(405,1116994424628510761),(412,309512818251381413798393987076),(413,495452589698260999),(414,4058747614811174461495),(416,84023517582450822507331602),(420,123709488275639),(422,563017031214342189),(428,1040455223410860057),(431,77077544414117043821928500),(432,1139547610023633044),(443,174830805049398),(448,2535581001202573176285220682629144),(451,56628070391815),(459,382851053470777349),(463,9335070434673411792948),(465,633893310382813228819342893076),(473,572025879065714767),(474,572013783363805209),(477,999917328870793351),(478,972895730300821651),(480,29319956398888114740363334),(483,87046238094972701852762121),(494,835624),(495,224306412503116),(512,1013427024415604872),(513,283758665985802284),(519,56630687965263),(520,508967237408383021),(521,69827377635407),(524,309511305987302251089151295506),(526,9445881440274957656089),(527,69825095983126),(528,69826572378191),(530,8892267488468502978696),(533,14610384318460303433760),(534,97868145918004),(535,21103705443539299784353635982117109780),(545,1837518131426869265),(546,8191286718313780134033),(567,117112150016204),(568,999899734134145169),(571,1139511871801598004),(572,1139548159443656878),(589,16624648652234798334525444),(590,2535581001202573302387110565978136),(611,53882311630898),(612,68723436593172),(615,13429792697192867651637),(618,1085487370991141009),(619,3542193743102302847003),(621,309513120224451282288920018948),(624,29139474259987),(625,136347025481745),(626,36876001039406278252265522),(639,1013430326977044532),(640,9445872500154771898583),(642,314474553042879639991171342361),(643,986405429000274068),(646,1639371844329447468),(648,2515298596434846257851310853701676),(649,15101305038),(651,572025875844210733),(664,247727118711201797),(693,68725852823612),(695,8117490733720175542417),(708,309503145848709327832360493081),(726,4169324478868675223593),(729,2039848),(730,136355549855785),(734,572024226576769071),(738,508963388110790697),(741,529902717722496021592265203745),(754,139102583201876),(755,2662693),(760,16644751572),(767,139104060399804),(770,51682885427219),(793,968391028141760564),(810,11419241672601058750221562253872293520290963857445),(811,563017579627978772),(817,896320791733747847),(821,4685936913316292403225),(823,4685981958108659130390),(825,76473708756679523212951740),(827,1974312),(835,8486475169637701173382),(838,29017724939481407440912404),(849,1139547611097374772),(857,213856219611140),(858,391858252256043033),(859,216055242866692),(860,9297717512285738139702),(861,218254266122244),(863,213858904293420),(864,222652312633348),(865,906210194089666827543739220009),(866,1013430322749120654),(868,1842001386330562566),(869,9445746396616225120416),(871,1139531663681945745),(872,1153061708514443439),(874,3186967),(876,3252503),(878,1153060608666992819),(887,3318049),(888,3350817),(890,3219749),(891,3252517),(895,3173159765939943784452),(896,463909248217456662),(897,3252519),(899,7969822186296535294004),(903,217707194990636),(905,222105241501740),(906,224854020571180),(912,3350833),(913,216060075294796),(925,990909028627521670),(927,3219781),(928,3252549),(929,3318085),(931,3187015),(933,3252551),(937,14757823148216879308818),(938,217709342736460),(939,26643054691),(940,27381252195),(941,26374619235),(942,917606),(943,27112816739),(944,6241755206),(947,558508482442772561),(948,3318109),(952,3318111),(955,3187055),(956,3285359),(957,103366442139700),(958,18135842856281025699545094),(966,2555860942179922658157415312334866),(967,9408668240540568223894),(968,1787976885586771972),(970,69826370838587),(971,562979093835259945),(972,38387970114800438842490927),(973,15053106167432971141196),(975,9408924968811891458255),(976,69827377619015),(979,508963389251969103),(986,8191178623127905370262),(991,572024230469533743),(995,15089828494601804316697),(997,47834259382294),(998,968391030155190324),(999,56629546967087),(1000,27808430162463454560198676),(1001,15503900884),(1002,572019281996038231),(1003,1148554809277882420),(1004,16980090932),(1005,563017027187785773),(1010,963886880704634934),(1013,123709488275508),(1027,1139533859148005463),(1031,123709488275604),(1047,56631157776466),(1054,69827377741886),(1057,1787976884513071108),(1058,626468994618899092284591743001),(1059,382838957366747161),(1061,2951785325157102559250),(1062,56631157776406),(1064,463924641380343855),(1069,1153061708313116851),(1070,53327991848977),(1073,14295408774),(1075,4686036006804967260237),(1077,4685981958111276490793),(1080,10268893316),(1081,69521425955105634350530710),(1082,8302007711854148894856),(1083,141303419248764),(1084,8302025742199402209332),(1086,141303955308668),(1088,3542202753600629358668),(1089,37783101318059662709833774),(1094,10805780576),(1095,7969822186296669438048),(1101,238713322386694149),(1104,990910129816936500),(1105,101708315557912),(1106,4575301483770797268997),(1108,6789226047682825166935),(1111,999917878961578119),(1112,30240126828564),(1114,8191210153272293859463),(1115,101715093651496),(1116,3320765255823988736044),(1119,16980295801),(1121,414377900196921350),(1122,14832804046),(1126,123709488152729),(1130,16980353230),(1132,572019281996005438),(1134,534855084593347409656545460358),(1135,69827377725500),(1138,84122639843460),(1140,7969822190145161461893),(1143,33854018585810625662386222),(1144,572019281996030039),(1146,170161456479554950114239618792342096896044),(1148,31133234438835115837825044),(1149,3099219650765100589062),(1150,31131979875570177766735876),(1151,3320792278522472734724),(1153,32989040255012),(1154,7268584671377546231884),(1155,1139528917520515124),(1156,7859236316688711581841),(1157,16980336855),(1159,828762946817654836),(1160,10000318516),(1161,72544293924448577694703738),(1163,69827377856604),(1164,62128917299292),(1166,572025878663061551),(1168,62128917299232),(1169,62128917282848),(1171,62128917102600),(1172,508960088904769561),(1175,30240126844950),(1176,16979533911),(1179,508960090381033489),(1181,68727664648261),(1182,4132561614353581309996),(1184,123709353820313),(1187,140204511453359),(1189,43985163067417),(1191,32989040254996),(1194,38487470710809),(1195,4686035995257410584622),(1196,12685000756),(1197,68725651431484),(1199,77380587498732847335899188),(1202,8892267487368991350926),(1206,1121500773102043188),(1212,360325355799781397),(1213,69825901322327),(1214,30238717452295),(1215,1974374),(1216,51133398310982),(1217,207992666979528472166138044437),(1219,972894631594459229),(1223,463918594066292761),(1224,15053007084392475664460),(1225,1148555359906676919),(1226,232759024621528839717696741380),(1228,563000534983155732),(1229,563017030140936269),(1231,990910679572750469),(1232,56631426146372),(1233,14295687315),(1236,136901614051380),(1239,936832844864536709),(1240,29319956425911362040463430),(1244,1459212464125739078),(1245,999917329071923353),(1247,4648854256392002174998),(1250,1148555359436914863),(1252,436895898266837017),(1254,26391030841369),(1255,571987392802971689),(1256,68010194893611054185111712),(1260,495452589698629654),(1263,563012081197359145),(1265,572024230469492830),(1266,9408830365177337749556),(1271,8302034750498168823961),(1272,21104030014087648602418576122127507497),(1273,508960090381574231),(1274,38387490413869084560539692),(1275,56631157776422),(1276,495452588557656105),(1278,69827377872990),(1279,77380661380305078804144288),(1280,9445746394417134698656),(1282,71939609680689989180268552),(1284,7969822190145161576581),(1285,972894630654484501),(1286,30238247649287),(1288,60480052191239),(1292,3173222820734921252885),(1293,1013431976379195542),(1294,1040455772629491847),(1295,572019281995890735),(1298,968391031027605556),(1299,572025879736934494),(1303,56630687973398),(1304,60480052453414),(1309,4132561616001506328620),(1310,4685981958108189401125),(1312,15435751495),(1317,4685981958110806728745),(1318,53198897996225465208152199),(1320,8302034751048126169233),(1321,131951059410985),(1324,69827377872958),(1328,36558151411956187476448152720309952534),(1331,66498890031595289398247476),(1332,68727060734029),(1333,66498779058382577106346063),(1335,846777896961876020),(1336,3136320334185749331972),(1337,62128917086216),(1340,69825498669118),(1341,140199410892852),(1342,123709353918617),(1343,14429610036),(1345,3173083187703512612868),(1347,47832917008403),(1348,34088551653395),(1349,69825297096763),(1350,66528037117969),(1354,1318928),(1355,463924642386993193),(1356,1139529467276443700),(1359,8214690355266556165292223898001429),(1360,130299712094288),(1362,311998672632244962616758673449),(1364,46733941866501),(1365,22542136057878),(1367,807167736395659412763515887655),(1369,4612172457768168833068),(1370,567488191557648428),(1372,37782363340203724858834988),(1373,972895730905170073),(1374,68725651234869),(1376,10773132748769539981316),(1377,14429642884),(1378,69825900978223),(1382,4132331908230449299472),(1383,314470621930798349222781698064),(1384,571990141984759834),(1385,9408839364679943987252),(1387,463909248687333417),(1388,7933059319581545537686),(1391,2662705),(1392,56631425687559),(1393,382828510462550021),(1399,96114288681857373186736174),(1400,3320765255822310834192),(1402,141295700902000),(1405,572024229395554336),(1406,8523368657784918974599),(1408,22542136057876),(1409,53330877554705),(1411,22542538678277),(1414,122604070346814),(1416,119861063303365),(1418,1824004580007124998),(1419,69826370846779),(1420,4132561606655657492524),(1422,563012082338611285),(1423,140754468642868),(1424,68725181653069),(1427,1139515171947372722),(1429,2039910),(1432,959367336950964276),(1433,1139540462862188716),(1434,463901000940683289),(1441,38388006891177951707627582),(1442,1824027674583752780),(1443,1783495277937418316),(1446,14967038156),(1450,1130504672546816052),(1451,30830781591473526803578884),(1457,1153061709118554287),(1458,76776124715054913644306484),(1462,4132561611055247695909),(1465,936845489315389576),(1466,31133418937806001080516663),(1472,1153058408234418329),(1473,314466089934835922396606816260),(1475,67625804152854),(1477,4685936895723972141081),(1479,1769943792292634630),(1481,16980295892),(1488,62129319985231),(1489,65288783404191010264350866),(1490,7969961814928219381908),(1493,139102516609076),(1494,68725986926624),(1496,959367887646138420),(1498,1153061707440685272),(1499,986405427121127564),(1500,1842020078028251140),(1502,1153045214430617745),(1503,549493036447866899),(1505,1837530776414593102),(1506,101167016222772),(1507,309510702520629220342969499668),(1508,62126970576913),(1509,76774611649632621593542664),(1510,62127104794641),(1511,101167352094772),(1512,8523368657785120546951),(1517,1144031967324389497),(1519,53331011706888),(1521,77380661294669607016521769),(1522,65287897906426778783105092),(1523,572025875709927444),(1526,1459212464192790532),(1527,1013430327178879126),(1528,972895731106570390),(1530,38388006882153158119112748),(1531,122609976647877),(1533,1013428677710028948),(1535,118761685901447),(1537,1040453574143393927),(1538,120411020501140),(1539,30830818381368988665061396),(1540,29140346839060),(1542,972894627769155719),(1544,139102651064473),(1545,1153060607593439420),(1546,1130525566757953671),(1548,572025879736934462),(1551,8302025743848535875744),(1552,1013428677710069908),(1555,139102583201879),(1556,999919528296767623),(1560,139104395993140),(1563,120411020517526),(1565,1040453574210543748),(1567,4685756755037546512428),(1570,7969682573058819375249),(1574,69825498677327),(1578,53330877685777),(1582,9445881440274957656105),(1584,38386715538020300621275180),(1586,56628540219439),(1587,563017031214538822),(1588,4169428084752600719385),(1591,69826370822199),(1594,2535603286540910613948541442342918),(1596,563017029805056045),(1597,314474552969038610054706028588),(1599,9408920468511067455663),(1601,309501634506904309066553769988),(1602,563000534513369133),(1608,950360687451996212),(1611,38387933104204405648506956),(1616,4686036006804967399511),(1617,572025879535558743),(1620,27203708975708465048772612),(1622,11953882019111395975172),(1623,7010483408622471749767),(1624,1459212463454093316),(1625,238718270792998917),(1628,1130524467044843668),(1630,990910129816895621),(1631,76776124715054913040326708),(1633,116551789518869),(1634,123709555384467),(1636,255044061059634071796221026329),(1637,1892472),(1638,1139534415213011092),(1640,463893304023654407),(1641,9408771827179080302737),(1643,1130522268021588116),(1644,29138736037893),(1645,391843406902665236),(1646,56630687506451),(1650,60480052543575),(1653,727939572700690847966047551493),(1655,62127776047141),(1656,4649011904371877331020),(1657,69827377618952),(1660,563017029335531597),(1663,1130506872912248884),(1665,1787985682753593353),(1667,572024230469304367),(1669,1139548160517742780),(1671,8322211925),(1673,62127776063527),(1675,314474553079579449162203340806),(1676,563012082338209833),(1677,572017629976780822),(1678,563017031214538760),(1680,123709689569425),(1683,1022438075987951764),(1686,314455812589526081664652034054),(1688,30829305680793252013326340),(1689,572025879736991852),(1693,34155954861285006192615444),(1696,999917878961954963),(1697,67103352950413652806238343),(1698,3542193746401240399948),(1699,896272954856759337),(1702,84122438541352),(1706,1837514832153214980),(1708,279801652808832587723102633993),(1709,391847256133115929),(1710,572025878663061566),(1711,3800475183379724541977),(1712,1013428127953371161),(1720,463901001410486280),(1723,56630687957060),(1727,1787996129121157170),(1730,9445746397715535364256),(1736,463922444504588329),(1740,26391030824985),(1745,69827377856572),(1749,60480052510807),(1750,572010485164728400),(1756,68723436593188),(1757,14647174208971610841094),(1759,572024229798355023),(1760,3099363781346339233798),(1765,382819713698390024),(1766,53331481591816),(1767,222657547345936),(1768,572019280452378672),(1769,43985028849689),(1773,68726725271643),(1774,68726724976693),(1778,2576175538829759688598221079699511),(1780,62129789599789),(1786,309519165997571786765207502926),(1788,563017031214809165),(1793,62125561405457),(1794,120960776315013),(1800,558479892791279660),(1804,56630687752199),(1805,56631426015279),(1806,13221568582),(1812,391835709247488007),(1817,37936372719621),(1842,68726724984891),(1843,1819484489450373164),(1851,441397847553171506),(1853,26391030702085),(1858,14905203421280479543300),(1859,37480242588286357860892692),(1862,1783487578738401321),(1865,69825297080375),(1868,1783494178157273166),(1876,382836208453361669),(1879,689131017068421252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3642f68cd71325 0x127c5308155118a 0x249c00a851f0a42 0xb40378a73071e) (w 0x80c66980528313 0x13a424a8863027e 0xe2410281891232 0x2740c1881502ee)) (q (w 0x19d402681af0b96 0x401784cb002a 0x1bc539838f0c5a 0x49a026c02d0116) (w 0x14e15b85890562 0x2762648a0b1579 0x277c2d6801300a5 0x81c3f34053888e))) (q (q (w 0x4f4431405380a6 0x335a093c495091a 0x17b405c899310c6 0x160409388c50aa6) (w 0xbbc10388130712 0xe3c026809d00a6 0x5423d867514e6 0x18b4000802f0996)) (q (w 0x1ff4016808b00de 0x14e0108800809b 0x53c5c3408b8fee 0x148468182310856) (w 0xeb42238c6907aa 0x49e292878c8173 0x6a43fb80b90ff9 0xb40268001005e)))) (q (q (q (w 0xc0928cd88003 0x25f45c782cc8007 0x13615b8c070232 0xc0a000c0010ff1) (w 0x336c0998cb301b6 0x10ec4a540b9856e 0xd3447a4125874e 0x21345c38ba108ce)) (q (w 0x4646ad8d5f0d6a 0x43dc4133875a 0x26fc08f89028003 0x127408d87cb094a) (w 0xadc00985ad01d6 0x27ca08fc44713be 0x16e4391413d89da 0x1b9c3bb86e90d86))) (q (q (w 0xf641d389b8829f 0x53e374873f029e 0x55c06d805d16ad 0x5620bbccd902a6) (w 0x10ec1e58177007e 0x5de6b08000807f 0x1fea0c1c0390fe9 0x22940c1408d811a)) (q (w 0x5dc000808d0fea 0x348405b83e682ef 0x5de0bb87f6816f 0x18b400286e704d1) (w 0x1fd40728b010aae 0x46b0808d005a 0x4b2002c1770fee 0x25f429885bd1a2e))))) (q (q (q (q (w 0x1b2a0bbc637069a 0x1aac25981bd0a1e 0x60e329802d0c5a 0x1bbc1868219036d) (w 0x13245068713025a 0x4b631b85bd0a2e 0x85402080591b9d 0x52c49782fb1a62)) (q (w 0x16f409680e101b6 0x1fda02cc2b70c6e 0x5dc046412d8306 0x2320bbc0050002) (w 0x3940ac80650072 0x1409681771022 0x2ae419c40398002 0x97c68380d30f42))) (q (q (w 0x18dc1a6844b179a 0x232032c0e50992 0x42ab803900b2 0xe63fb8803000a) (w 0x364072880f0fe9 0x132403140d39602 0x320c0fa8d2c80c7 0x36c0a5892f05f6)) (q (w 0x18e15b8cb300c6 0x36406d89870065 0x11ec0378cd902aa 0x144c125412d88da) (w 0x4b40878a1b17e2 0x1bc31b8073069a 0xe400084b308da 0x334412412d800a)))) (q (q (q (w 0x35a066c001025a 0x234000406580ca 0x18dc039834d00c6 0xb4c263408d80de) (w 0x32c402084f90452 0x1d043ab86bb0ed2 0x36c037870f0e26 0x1bc68e834d0066)) (q (w 0xc2c423404181b6 0x35e07284c91d52 0x29c432b82bb1afd 0x10ec4618a831d32) (w 0x27340e98d13007a 0x2a3403d82971b32 0x394264822114d2 0x20445e580d7005a))) (q (q (w 0x155c06980cd011a 0xe403780050002 0x255401f8dd2807b 0x7342db858b071e) (w 0x1042c08db91bba 0x204c44d8b0101ca 0x2940708040807f 0x31d44fe407b869a)) (q (w 0x3c3d085fb006a 0xe3c1d089551ba6 0x37740e685810b16 0x1ec1a982b91b72) (w 0x29406c80db1226 0x19440281af1346 0xfc03187e7151a 0x1bc31b834d00e6)))))) (q (q (q (q (q (w 0x2014287802d1026 0x18dc039803f00ca 0xe4037803d102e 0x1600280010aae) (w 0x10ec2208c9711b1 0xd650f822f0f32 0xe66048a3d05b9 0x1ebc287824b14a1)) (q (w 0x112c01c80d9199a 0x174c6f481ed086e 0x100c33f403d8966 0x48416c86150572) (w 0x155c01a85d3035a 0x333435c4035805a 0x3942ab81ad0fea 0xe201ac03501b2))) (q (q (w 0xd40f6803d1986 0xec465840358ba6 0x1fda01fc6c1007b 0xd60028001006a) (w 0x200a01cc1ed0071 0xf2c3e74035806a 0x5640d68403143e 0x18dc1a68c190992)) (q (w 0x104c6ac83d480c7 0x37e45138881048a 0x36c07285d30c6e 0xf2c541815680f7) (w 0x100c50f87cf0762 0x6b403d856b06a6 0x306403180e101b6 0x18e31b834d144e)))) (q (q (q (w 0x1bd436a800303ad 0x6dc16d86e90dce 0x1f3c22586190762 0x6b42018a1f1c36) (w 0x18c31b834d1832 0xec418140038992 0x100c50f87cf0896 0x36c03d856b06a6)) (q (w 0x18c0d6800301c2 0x30645138637069a 0x401a85571006 0x174c01c4003800a) (w 0x1fdc66687f48073 0x236264840280c7 0x36c03d84d10065 0x40c032808d01c2))) (q (q (w 0x174c1a680731bf2 0x30645138b8b0c6e 0xc01a880300de 0x83400280010aae) (w 0x26436280b68007 0xb40ec8002800b 0x1c0c67586ba806b 0x309c1da882c80cb)) (q (w 0x84416407b892e 0x100a046c49717b6 0xb643cc867f0f2a 0x1f5401c86190c22) (w 0xd403d808d0ba6 0xb400180010aae 0x237c6fa8da28073 0x1ee01684210012))))) (q (q (q (q (w 0x341c68e8883042d 0x18dc225806b179a 0x1cec09f8004814b 0x143c4d181df177a) (w 0x1f8c54a87a50d56 0xa2403d8351014a 0x155c316842117ce 0xb426486530012)) (q (w 0x243fa8c071006 0x380c4e64005805a 0x1bac3878e8d036e 0x38a40aa811300ca) (w 0x1ee580822119b6 0x13242ab800500de 0x2f9c3e78402800b 0xeb440184c91832))) (q (q (w 0xe42ab80050266 0x192002c0030002 0xb40048741195a 0xe603780db01c2) (w 0x2764364814d1aa9 0xd41d685d30676 0xb40018009011a 0x13201ac00501c2)) (q (w 0x1e441e9404d80b2 0x345a02cc8ff0eaa 0xd3420f8289022e 0x347402c40658c6e) (w 0x1efa052c02d0012 0x345c3aa870f0b72 0x18dc1a6805d01aa 0x18dc0268065014a)))) (q (q (q (w 0x1d7c263404d8842 0x2940208a9f0572 0x36c07080090066 0x3474039834d0842) (w 0x134016863700de 0x642026c0db01c2 0x16431d84410b72 0x4940378009014a)) (q (w 0x134401405d805a 0x1401a80010aae 0x3564052404d8006 0x18dc210897b05c2) (w 0x200c01683ad0012 0x38406d8035009a 0x52002c003000a 0xb4001800500a6))) (q (q (w 0xe2445a873a806b 0x1360e4850f0a8a 0x14e03784c900f5 0x128c30e8bb90eb1) (w 0x17431c84670ad6 0x3846cc82d505a6 0x2e40ab406581b6 0xdda03dc06f0232)) (q (w 0x135c01c833f0e66 0x10401983530572 0x2402e83db0c72 0x36c070812500de) (w 0xa7c03d8297053a 0xf74016805300ca 0x1433a80010aae 0x1e92019c0350006))))))) (q (q (q (q (q (q (w 0x351201cc3ad179a 0x319c6a240419742 0x2e1c2b5895b0baa 0x244268a2f13b2) (w 0x1e2029c02d075a 0x4cc3f1405d829a 0x26043b0804080cb 0x2416c89990c32)) (q (w 0x132020c02d075a 0x155c032804106a2 0x319c1a9817e8083 0x186c23385d50bae) (w 0x28bc4ec8b8700a6 0x13601683ad0012 0x104029c0e100b9 0xb40048557009a))) (q (q (w 0xc0008039075a 0xd40168005002a 0x2962000c7fd0066 0x2f9c4fa88b90f9e) (w 0xeb41d9897b05c2 0x340c02c40038992 0xb84001875501c2 0x33741d683b312f6)) (q (w 0x600087b88007 0x22c4264849d0ca9 0x164e7842102ce 0x11a408d841f09c9) (w 0x240c2dc81d30422 0x5631b82b71b46 0x1400a82d50701 0x11240a840058842)))) (q (q (q (w 0x25fc00040158362 0x209401788128067 0xe609587f6806b 0x1060ab86ff07a5) (w 0x200ac06b0029 0xec40c7404d8cee 0x1c4c20186c1107a 0x2eb449d897880b3)) (q (w 0x148c1224065887e 0x177c52c89fd0f9e 0x8b2035c63700ca 0x65a03ccabd09da) (w 0x13b4122875511fe 0x3840728dbf18f2 0x16431b806501b6 0x3846df806b00f2))) (q (q (w 0x16631b806501b6 0x1d0c36080d50079 0x1d0c01f40658e1e 0x1960328712807f) (w 0x2002035c8071039 0x1e3203cc02d0bca 0x185c233841b019e 0xeb44268a2f13b2)) (q (w 0x3024708407b99ba 0x366416e82b9158a 0x39da052c1d31966 0x73c0908e110b1e) (w 0xaec27080c905b2 0x2e2c0aa80a51506 0x2961d8806f03e6 0x100c115859514b1))))) (q (q (q (q (w 0x2942648221159a 0x2fc03781f31716 0x186454582d8816f 0x2e61c38ae1159a) (w 0x20605c80810ef9 0x2e60e78c091b31 0x157404084c917e9 0x2c0405f80b71296)) (q (w 0x7cc5c580b902aa 0x1864570408180de 0x8aa05bc77d05b2 0x1bc42c881b7015e) (w 0x2fb426c87450c3a 0x2a2c659868d1102 0x38442ee82b9066e 0x2dc0408b010242))) (q (q (w 0x1bc0aa80b903e6 0x2944aa894b07d6 0xf6c58c8dda814b 0x19fc3b885dd0a5e) (w 0x18dc38984030d02 0x20405b80a506a6 0x1bc0aa8b8b03e6 0x14fc14d40818172)) (q (w 0x17e40408038814b 0x1340198001005a 0x90456f82a28103 0x2a0c0208449070e) (w 0x1946e682b90416 0x2e2c03781f31556 0x23f40b940418436 0x2de3a9861c80cb)))) (q (q (q (w 0x8ac2ca85930cfa 0x2e3c00387190546 0x18fc15c80e50762 0x38406d81f300ca) (w 0xa8c1c3400780de 0x1cf43a286b30e42 0x1040d880071962 0x36c07080e500b2)) (q (w 0x1e5c5806f03e6 0x394037803f0e25 0x1fe201fc0db01c2 0x39406c86b900c6) (w 0x1e5c585f9000e 0x1e1435987430079 0x1c55e84cf0f02 0x38407285f9007e))) (q (q (w 0x1e03781f301b6 0x1854658859515dd 0x2e3c16b87450e62 0x3344114824f0d92) (w 0x1c11f81cf1b32 0x7cc5c580e101ca 0x16c04d400780de 0x1c01c403d831a)) (q (w 0xcc0008081005a 0x36143fa4007809a 0x1f1c03581af10ee 0x25ec29383df0006) (w 0x332428f84370012 0x252c20780c707d6 0x672001c02d075a 0xe8c010850b033e)))))) (q (q (q (q (q (w 0x1ac57a808d0fea 0xa54136403f8bf2 0x36642648b190de2 0x98c2868b6d0f0e) (w 0xb400485f9007e 0x157467880b907d6 0x332428f898f1602 0x252c20780c707d6)) (q (w 0x1ec0298003075a 0x1c1d680090006 0x17e40168033009a 0x94c45840018002) (w 0x43dc4003929e 0x36e44c182fa8003 0x31ea003c2b706e2 0xeb417083b30566))) (q (q (w 0x106c417403392f6 0x184430984db19ca 0x46c64287db03aa 0xadc70c80031206) (w 0x9dc1e7400386aa 0x1f6a01fc43f09ea 0xeb415b8003170e 0x26e413189908007)) (q (w 0xeb401680091632 0xf52020c7150e8a 0x10fc27a83cf078e 0xeb438986ef0082) (w 0x23ec0fc89f68083 0x2af46dc84f51362 0xeb401680090992 0x14e1dd800e809b)))) (q (q (q (w 0x11b45888cbd17ee 0x16e27a879a80b3 0xd32031c4650195 0x2a2032c7970c2a) (w 0x6d2035c16d0276 0x1f4474407b8a02 0x418b80ef0252 0x206098800080fb)) (q (w 0x592046c0ff0001 0x26e000816101e6 0x2652054c15d0001 0xb5c00d80010292) (w 0x1fa00dc2b705b2 0x1e8402d407f840a 0x11240308dad07a2 0x40a481990366))) (q (q (w 0x247438986ef0e2a 0xc342938e930a2e 0x200c17987f48173 0xdc40140c9806e) (w 0x210c42880e68197 0xfc49d89bf0c22 0x2f7c1e083cf00c2 0xadc03f87a50892)) (q (w 0x40a480031006 0x1fe23d83dd075a 0x4c0dd80870201 0x18b403f87fd0d62) (w 0x52400188030aae 0x841ee83ad0002 0x26c2009c51f005a 0x4c1a98abd007e))))) (q (q (q (q (w 0x4e23d83dd075a 0x22e4360830d1341 0x7f41a9899b0e26 0x6c309861708ce) (w 0x4c41789f70c0a 0x40a48e190006 0x84400847b07ba 0x1f3c13d4013805a)) (q (w 0x7f41398c6504f2 0xc345f2401b856e 0xbec54386c1021e 0xadc0008ab50e26) (w 0x15ac1fa890480ff 0xd4c7328abd013a 0x426081c100fe 0x5240018e19011a))) (q (q (w 0x21e1d6801b0002 0x1fc0af8e1d0139 0x21c426810f0382 0x386400183ad0036) (w 0x42608149011a 0xb4010880107ba 0xe3fb80130ff2 0xe00180a90fc5)) (q (w 0x1fec3f185170565 0xe00182231946 0x38146a6887102bd 0x130407f850f198a) (w 0x1fe400080138382 0xb401088010006 0x2002001c7f70152 0xb200dc02d1262)))) (q (q (q (w 0xc12001c0030052 0x1dc224806b0a3e 0xb3c0af87a51a9a 0x18b404681b90262) (w 0x11b400084b7005a 0x234610406b8006 0x1fe42368001096e 0xb2035c00300d6)) (q (w 0x2a8203bc06b02f6 0x1ff460a86710ba6 0x15cc0f183c5086e 0x253c274835113a2) (w 0x21cc1b78a19011e 0x233409881c10a7e 0x1f8c3fc88010976 0x88c00081490fea))) (q (q (w 0x125c03b83dd00d6 0x125c01680390006 0x1774346407f8006 0xb8452c883d1432) (w 0x14fc1d2887306de 0x12ec0e388cd0262 0x43fa87e30ff2 0x125c03b83dd00d6)) (q (w 0xe4111800300fe 0x1ae0168003092e 0x26c041819b1375 0xb41118011096e) (w 0x40358137062e 0x12ec3fc40118006 0x403581b900fa 0xb2001c0030022)))))))) (q (q (q (q (q (q (q (w 0x6e456c4011802e 0x204316821d0002 0x1fe4008802d0006 0x1a1c0238c0c8023) (w 0x2372023c001026e 0x11b45f8804717a2 0x5c0088001026e 0x5a008c7f9005a)) (q (w 0xb40088001096e 0x115c35540118ff2 0x27442ba857307ce 0x12ec016802f0c5a) (w 0x5e29f8001119a 0x58450488af11c9 0x4c425d853f10ea 0x280430587fc808f))) (q (q (w 0x9c21b844b0b16 0x3c3d283d5004a 0x57c6a18c4500aa 0x4c425d853f074a) (w 0x18944668557111a 0x56c23c8016804b 0x3ec2428c3b09d2 0x188422f802501b2)) (q (w 0xd246a089ef0fea 0x14fc5f78047043a 0x155c316888d0262 0xc00080110976) (w 0xee455d4011805a 0x11ec0088078802f 0x9e00887f6804b 0x149c30280b901d5)))) (q (q (q (w 0x40a489cf004e 0x11e012800308f6 0x11c0138aa50eb9 0x52408f80250006) (w 0xc02380270002 0x11e3f1847b004a 0x87402389410ff1 0xb4001862d0002)) (q (w 0x52400384c8808f 0x110c56640078002 0x19c73d8cf307ae 0x10640758467061a) (w 0x1c543ab8bbf0c3a 0x273c15b80070e1e 0xc0b380330c6e 0x102003c0010292))) (q (q (w 0x9d4026861b0f2e 0x2bc4086403393ee 0x149c65082271336 0x40a48637123a) (w 0x106001813d00ca 0x1ba40a787a70e45 0x246449084f50366 0x111c00180010292)) (q (w 0x22fc400404d827a 0x1a032c011005a 0x2f6c3f280270012 0x11c0088065006e) (w 0x174c0024007805a 0x9c004801b064e 0xdc3f2800717b6 0xc0008149008e))))) (q (q (q (q (w 0x307a002c011005a 0x2fec247846f08a2 0x130428780ff038e 0xc040158248800f) (w 0x6e050845512ca 0xae283890907cd 0x2141808caf001d 0x268c0b88bb70112)) (q (w 0x11c4693825c808f 0x2c42032c5551622 0x2314032406b980a 0x26bc7574047808e) (w 0x115400d80a1084a 0x4409789a3008e 0x6e00081c501fe 0x3c31480450801))) (q (q (w 0xe84662848f0252 0x453e80ff0982 0x169c52040458a1e 0xc224806d07aa) (w 0x1fe43fe87a5004e 0x20bc0198daa808f 0xc0008149109a 0xce3fe897f004e)) (q (w 0x1ff400d80570001 0x9402380330a3e 0x1e9200dc7f9000a 0xc019c62d09c6) (w 0x2c4465c4047805a 0xe242228693118a 0x18b413086b1025e 0x40e280ff005a)))) (q (q (q (w 0x104026851f1006 0x17e402380ab004a 0x8400480050036 0x2601680270ff2) (w 0x11444018b0d0ae5 0x114035836f0f3e 0x29f407f81c70982 0x1400088010a1e)) (q (w 0xb401380210012 0xc401987fc8037 0xb400280030036 0xb401480010012) (w 0x304440040018022 0x41416381348007 0x4319846d096e 0xee41de800e800b))) (q (q (w 0xc045400995fa 0x6e2ab8b648023 0x1ff43fc88f110f9 0x16bc1b083211656) (w 0x443fb87ff0986 0x408288010006 0x50c011803c8007 0x7402e40118002)) (q (w 0x31c58083ad02ae 0x10b453d402580de 0xb600187b8804f 0x32fa00dc62d0035) (w 0xc6000802f0c5a 0x6a019c8010cee 0x1fda00dc02f0002 0x8640080210066)))))) (q (q (q (q (q (w 0xbe00082ef0125 0x146c0858059120d 0xce00080f91216 0xf63378b8310d5) (w 0x3443318a7f001d 0xc0423683a117ee 0xc1c48380010586 0x408580108083)) (q (w 0x1f8c008c0150f4a 0xb4001802f08da 0x200400d88010042 0x540c287f8802b) (w 0xc440040159002 0x5f200ac08b002a 0x784019401b85de 0x20043ec88010002))) (q (q (w 0xc00d40218002 0xe00080211002 0xb0c400810b0081 0x400a80030fde) (w 0xc25a8a988007 0xe000880108da 0x2c7a00ac0150ffd 0xc7c5d5401b8d32)) (q (w 0x860008801002a 0x2eaa017c0010d45 0x16a41074031862a 0xc43f440338cea) (w 0xbc0198819131e 0x1fdc01685a90042 0x200400a82a50006 0x6c40140038002)))) (q (q (q (w 0x400a88010006 0x560ee87f88007 0xf9c00784dd1851 0x12dc450863301e2) (w 0x40f088b7000a 0x1ee4002c00100a2 0x88c0ee401b8fee 0x1ee200dc01b0cee)) (q (w 0x6e00d87f90026 0x1fec010c36f1a8d 0x6fc61d8873095e 0x315409887a5169a) (w 0x28940288633071e 0x400d87f7096e 0x2c0048b10805b 0x12dc2368afd001e))) (q (q (w 0x260008633144a 0x2e0e0802110e5 0x3043fd8131095e 0x1fe425b800909fe) (w 0x400d802d0fee 0x22e468c88ee8013 0x255c27484ed14d6 0x36441b883731336)) (q (w 0x18dc2938d5d13fa 0x8600081050006 0x15e427184530f49 0x150c00386ab0ffa) (w 0x13fc5fd83e70382 0x2401087f90982 0x19d40018653020a 0x1e3dc80010036))))) (q (q (q (q (w 0x251c58888c503fd 0x324441481db040a 0x4140f0867716aa 0x23fa004c001116e) (w 0x1c401f83d500c2 0x111c1d687a71aee 0x11ec004813d0ff6 0x4c3fc83510fee)) (q (w 0xbb40018223000a 0x445b810503c2 0x34845284005800e 0x32e42f78b628013) (w 0xac58888c512b2 0x196a009c001040a 0x1c8c27a803f0166 0x1f3c30885e30f16))) (q (q (w 0x14942908ad7152e 0x7dc6c883ad1462 0xe42fc897f0002 0x31fc4f2401b8006) (w 0x4c2b3855309d2 0x155c08281c50366 0x1fec0a780010f4a 0x317422384e3027a)) (q (w 0x6c35888030ffa 0xc329847b0aae 0x4e00380050072 0x299c3148a1d004d) (w 0xf9c2878879133e 0x13fc08284c117f6 0x1fea00dc0010b02 0x15042d386a117c6)))) (q (q (q (w 0x13045fd83e71006 0x8600084ff020a 0x1eaa013c58d0b69 0x20842a084e30012) (w 0x9c43d84009904a 0x1aac27181c10582 0x13fc00186531052 0x408284c117f6)) (q (w 0xac00d87f88057 0x2fec1f380270012 0x8427f81050982 0x1401c80130ff2) (w 0x1ee43ff8001000e 0x51c027835e800b 0x27c4e281ab19fe 0x143c56989e50716))) (q (q (w 0x40e185450216 0xbec0f78e66800f 0x19dc3fe400985fe 0x21746e080be8027) (w 0xdc412880011606 0x341c60c85d30412 0x11ec1ee8637088e 0x1400987f90006)) (q (w 0x124282401b8072 0x8600187f90232 0x213419e87cf024d 0x1fec1d68cdd04b6) (w 0x46417887fd0b4e 0x9e002801b0042 0x206c2d380e91031 0x6c0028021004e))))))) (q (q (q (q (q (q (w 0x5611180148043 0x54401841d07b9 0x1400186530d62 0x5601085f90036) (w 0x6e00087eb0fed 0x17540f88d450449 0xcf45c38c6708ce 0xeb4426825b145e)) (q (w 0x464111847b0ff6 0x542ab80130036 0x4e3ff80050006 0x1e2c3bc875b016d) (w 0x33cc52c883d0bc2 0x7dc0f780350c6e 0x30c0bc82f705ea 0x40378b0102ae))) (q (q (w 0x7cc1268ace802b 0x1bc0fb8b351ae2 0x6c4010c7fb0037 0x9e23d8003002a) (w 0x24ec56085e70731 0x6c0578dd3003e 0x1bc0fb8b351ae2 0x204a00dc0010c6e)) (q (w 0x9c3fc801b0fd6 0x423d8003002a 0xd643fc401f8072 0x7e2d3801e804f) (w 0x1ff200ac01b0029 0x8f401e401b803e 0x17e42da401f966a 0xae00280130036)))) (q (q (q (w 0x255c0fd8dbb168d 0xb600088df018a 0x156c02d8e930e29 0x111c49489df005a) (w 0x34740398cf3030e 0x11b4013806f0c6e 0x1fdc2c680030036 0xe400280130056)) (q (w 0xfbc49d8dd28037 0x18dc48b8225127a 0xae335875c804f 0xb66ae844713e1) (w 0xb40db87230dd1 0x1bc27181571a3a 0x18dc20f802b0326 0x1400d81190026))) (q (q (w 0x263c3ae402b8006 0xb6002801b0026 0x23fc27485b91565 0xe3c00e8495052e) (w 0x29cc26589df01da 0x11ec2ab82f1088e 0x1bc08c84970292 0x336c06c8125131e)) (q (w 0x6c01687f90002 0x7600180050026 0xcac40180070f49 0xbbc00e87fb0b02) (w 0x263c01584970292 0x4c00d802d09c6 0xb12002c7ff000a 0x18cc25b806b14fe))))) (q (q (q (q (w 0x1fdc3db8105144a 0x43e640078002 0x143fb80070f72 0x4e00287e2800f) (w 0x418988a90ff5 0x200c097878e8037 0x2cc418981e50036 0x1ee400082c30046)) (q (w 0x1e00380130ff2 0x1ee400083131281 0x9a003c013000e 0x1bc67980c50a46) (w 0x42c174401b8002 0x1fe200ec0010622 0x1fdc23687eb0022 0x4600380130002))) (q (q (w 0x289c3fc851f04dd 0x1fec3fe846d0fd6 0x4401c80010fee 0x4c00e80230006) (w 0xe0008005000e 0x1646f8a3b1b45 0x1574248845f105d 0xeb4063894b071e)) (q (w 0x11ec08587fb004a 0x155c26580010046 0x7400184970292 0xc3a008c0070026) (w 0xc043da81ab050e 0x20bc517851f021e 0x6bc1c7849308be 0x1fe401280c70a1e)))) (q (q (q (w 0x11ec085842d0ff6 0x4400082c30046 0x1c009801d0006 0x1e0b780038ffe) (w 0x1fda008c5b30005 0x16bc0014007800e 0x761d687008027 0x58c52980551ae1)) (q (w 0x1ee408289a90e0e 0x43c07b80011656 0x2cac0098011003a 0x1fea009c003000e) (w 0xc2d48011131e 0x1e3f180070026 0x42c4d18233121d 0xc18a82c31762))) (q (q (w 0x212a001c001000e 0x2c8467c839108ca 0x1e29181a7127a 0x1b3c2b784d50849) (w 0x43ec80fd037e 0x19cc2c2895e8023 0x4e00087d901fa 0x18842a781e900a5)) (q (w 0x1b7433688d505d6 0x3f43ec8a7f0ce6 0x89400340258002 0x7ac1718c4d122e) (w 0x200431b85570fea 0x1e92003c0010006 0x8a402a806d0022 0x169c0e687fb03ee)))))) (q (q (q (q (q (w 0x2f407e85ff05d6 0x42e084e90fb2 0x6e462a80de8023 0x235428e836f071e) (w 0x2f40fb82f90b16 0xbac3fd82b50c4e 0x3f43ec85c10b4e 0x19c24d402b8002)) (q (w 0x7dc11d82291186 0xac0e6897f0002 0x1f8c00880030fea 0x1f8c0038011189a) (w 0x1ee401c85f90cee 0x341c4ab8c18800f 0x7ac11186370ff6 0x1ff422385571002))) (q (q (w 0x228c23b80010006 0xd02008c00103c2 0x2436c80c3057a 0x148c21788b918c2) (w 0x277c6268b45168e 0x7ac5348b1d122e 0x17c22385571002 0x4a004c0390fea)) (q (w 0xc01b86af09d2 0xe4412b40138aae 0x16dc39187470c02 0x6cc01286e90dce) (w 0x1ff43fa80390fee 0x148c00180370d5e 0x4c62685671232 0x4422384e30012)))) (q (q (q (w 0xe43f185570ffa 0x1ee43fb80070006 0xc06440078ffe 0x1e3ff87e3000e) (w 0x41c1f3854f0075 0x19cc609895f0b8e 0xc53f890b0fb2 0xc3fa40098002)) (q (w 0xc2ab81ea8023 0x2bec65481528027 0x29340d1402595c6 0x1a042e8836f0522) (w 0xaa4012855b108a 0x1a405187a5152a 0x364561800f1666 0xb9c5378a7f03ca))) (q (q (w 0x19243fb832b05ca 0x1f6433880bd0c6a 0x13ac27880130b82 0x44048814909d2) (w 0x4e0008677000e 0x4c2fc801b1001 0x2352012c0070cee 0x18a405e800f0776)) (q (w 0x36417682e703d2 0x159c28f85290fa2 0xae0008a7f0ac6 0xac0d885a70041) (w 0x5243fb832b0fb2 0x1c00880910bf2 0x942e080130cee 0xc01b88030002))))) (q (q (q (q (w 0x38cc11140138fc6 0x1fec2fe82470d76 0x306452c81fb0eaa 0x89c61f8a8914f2) (w 0x245c31b85bb0b72 0x79c40087fd11be 0xc01b85571006 0x1c00880130002)) (q (w 0x2e4c35780088043 0x155c27480098006 0x78400180370292 0x99c00740258002) (w 0x77c2668bff1222 0x1e9454a88d514fe 0x2e4c3fe89370012 0xc01b81490aae))) (q (q (w 0x96012800103c2 0x7a453f8b4d0075 0x19cc0048c130b8e 0x1f640018b930d5e) (w 0xdc27480098002 0xae2ab81490006 0x4400989c90049 0x2b02016c021000e)) (q (w 0x2d1c37b874b155e 0x249c626801f04be 0xb403784471232 0x9401587fd0032) (w 0x1c00980110042 0xc01b88030002 0x16bc003c7ff0fc6 0x12f45d240138ffa)))) (q (q (q (w 0x3f40dc8ba28033 0x159a00fc00108ee 0x7c356402183d6 0x12f44d485f90aae) (w 0x1a64010401f8002 0xc5c0800d003e 0x42ab84471352 0x2e4c0f58922801b)) (q (w 0x1c2ab8003001a 0x3f400c400d8026 0x6600081af1352 0x2e4c23081eb16e9) (w 0xc00680190fee 0x1c59580110aae 0x1a006c7e30f72 0x453f40198b66))) (q (q (w 0x318458b88b8803f 0x2b42010c4eb09e2 0x1c4c370835d02d2 0x37458a86bb0e56) (w 0x158429188c301c6 0xea41d8829d0042 0x111c49485c50096 0x8600880010ba6)) (q (w 0x219c30085231bc9 0x174c2238dbf144e 0x8431b867f0c6e 0x862d487fb0ba6) (w 0x96274809503cd 0x23e458a80e31d09 0x7dc49483a90762 0x1fdc012800100de))))))))) (q (q (q (q (q (q (w 0x442ab8803131e 0x16a400c87fb0042 0x1f8c0068013000e 0x3600082e6800f) (w 0xbb2009c00105d5 0x41ab40198002 0x9600082c28043 0x1f62015c00103d1)) (q (w 0x4451402d8002 0xc6000896c805f 0x2f12019c001179d 0x461840358002) (w 0xf600082648077 0x30fa01fc00114f5 0x41cf40418002 0x11e0008306808b))) (q (q (w 0x255a011c0010045 0x407a40498002 0x13600083128097 0x1f5a027c0010629) (w 0x407e40518002 0x156000810680a7 0xc4202bc00103c1 0x411a40598002)) (q (w 0x17600082e880b7 0x1dea02fc0010289 0x402140618002 0x196000842c8087) (w 0x1ea000c00102f1 0x1fdc3fc88770976 0x446878801000e 0x1fe2033c7fd0f72)))) (q (q (q (w 0x14fc005406b800e 0x12ec2c688cd0262 0x121c58384da8017 0x46c25080970316) (w 0x1d451783ad023a 0x1fdc31b846103ee 0x27fc2898bb480db 0x71c2d7882b0d42)) (q (w 0x1942f4885a80e3 0x1b44056803f0a26 0x1a8400e810f0a8a 0x14c03884c51056) (w 0xc01487f700da 0x19c33b806b0016 0x25fc3fe87b90022 0x2c4242400b8ffa))) (q (q (w 0xdc40208004803b 0xaf40008bc6800b 0xa617c82ff0c36 0xea436080d51551) (w 0xfe55c87130e1e 0x1ac01dc03b1001 0x562c6801480a7 0x7cc12680050051)) (q (w 0x1bc59a8cf31ae2 0x19dc24b801503ee 0xe44bf80530016 0x162d787ff092e) (w 0x17c43fb898f0b65 0x2e00580050006 0x2c00ac7d30ff5 0x163fe80050006))))) (q (q (q (q (w 0x2e1ed84f7004d 0x2202002c0050fc5 0x68420a8617003a 0x174c43589f90b32) (w 0x60fb866f0002 0x12ec02d8131111d 0x1c03587b9005e 0x9e2088510803b)) (q (w 0x1dd435b8259072d 0x1054440852f0eda 0x1844309863d0b2e 0x19fc54488d9022a) (w 0x1802014c5d31a36 0x3a1c2db82591786 0x18f45d0802d1a16 0x284431a86110c26))) (q (q (w 0x2f24128402f8ba6 0x1e9201cc4410722 0x37a421b844b16e6 0x643898239046e) (w 0x9a00cc0d9162a 0x68469d868d0ece 0x125c016801f0032 0x284401789e30072)) (q (w 0x1fd401483731002 0x31bc02b806b000e 0x7400280030ba6 0x15ac27c4019892e) (w 0x1afc02080490ec6 0x31bc0038d330b76 0x174c31b8df913fa 0x9e0028c1906e6)))) (q (q (q (w 0x5ac08882bf00c5 0x2c540d08d3b007e 0x90c37187131422 0x27f46378d330b76) (w 0x9c60c83730ba6 0x1fec00e80050032 0x9ac4fc40198446 0x1ac3dc87fb0ba6)) (q (w 0x1fea00ec019000a 0xc00e87f50002 0x6424b8005000e 0x30ec61b80448003) (w 0x1604098853f002e 0x60400640178976 0x18a40d2827f0176 0x348460180990282))) (q (q (w 0x3629f890b00c2 0x1ee200ec43b1ba1 0x1ac0008801002e 0x1bbc0db8174802f) (w 0xa7414b8712804f 0x187417a81568053 0x1d54375863d036e 0x74422086bb14e2)) (q (w 0x7d40f7871319de 0xa400e8d99139a 0x372a00ec02700de 0xcac00640298222) (w 0x2a54400802d0f4a 0x5c0a48a8d0b52 0x6400286750002 0x42d487ff00d6)))))) (q (q (q (q (q (w 0x9c3af801c801b 0x17ec2fe8a04802f 0x20f45a185d11bb6 0x7631b8d1d14b2) (w 0x1e9450081310519 0x1ee425d81c10d56 0x17e433a86530c5a 0x1bc0148016804f)) (q (w 0x863958020802f 0x1bc00e8371002d 0x160400884e3004e 0x1c31680010b1a) (w 0x340358019092e 0x332c000400d800a 0xc2f84001801a 0x5e2d9800d8002))) (q (q (w 0x343fb8a4b1655 0x60028001002e 0x1ffc00080030195 0x200a006c5b3000b) (w 0x1443dc40018002 0x140ca806a802f 0x5c00040198002 0x600280070ff2)) (q (w 0x43fb898f0029 0x1f8c001800d0032 0xd4025800e8003 0x402c805d004a) (w 0x17c2002c00100be 0x1600280030b66 0x3c1098b270491 0x4a003c025003e)))) (q (q (q (w 0xc02006c02b00aa 0x13c01880010066 0x9400640138002 0xd4007400d8002) (w 0x94009813f0272 0x125c2f84013809e 0xcc09140158006 0x50c3dc803d009a)) (q (w 0x5e00080150fee 0x1e0168301000d 0x1a43d282af0085 0x34003804701b2) (w 0x140008025005a 0x7ac00d4007802e 0xc3fe80071002 0x1fe400287f7002e))) (q (q (w 0x3c3108108800f 0x24006866d11aa 0x52400f802d014e 0x263578001002e) (w 0x37e41988b450041 0x306451388df044a 0x2440081eb0c6e 0x1c2fc85d3016a)) (q (w 0x1fdc33a80030ff2 0x1400080230ff6 0x2601d87fc800f 0x33cc06c800b0d19) (w 0xc04037883d00ca 0x940de80a506de 0x242ab8005002e 0x401187f7000e))))) (q (w 0x16d400240078022 0x1c00080230bf2 0xc3ff80371006 0x8013002a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h96 h100 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4077 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,(R u101 Z1936 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z192 u100 100),(R u85 Z1158 85),Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z499,Z1369,Z2358,Z3500⟩,⟨(R u78 Z702 78),Z1592,(R u121 (R u114 Z2516 114) 121),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4150,(R u65 Z62 65),(R u65 Z62 65)⟩,Z992,(R Z1983 u167 167),(R u121 Z2940 121)⟩,⟨(R u79 Z335 79),(R Z1203 u32 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298⟩,⟨(R Z534 u15 15),Z1436,Z2383,Z3551⟩,⟨(R u79 Z763 79),(R u114 Z1758 114),(R u116 Z2630 116),Z3895⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1050 21),(R u36 Z2023 36),(R u57 Z3124 57)⟩,⟨Z406,(R Z1256 u17 17),Z2262,Z3325⟩,⟨(R u79 Z556 79),(R u85 Z1475 85),Z2416,Z3635⟩,⟨(R u79 Z810 79),(R (R Z1812 u97 97) u100 100),(R u114 Z2790 114),Z3936⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1110 85),(R u57 Z2067 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z473,Z1325,(R u101 Z2316 101),Z3445⟩,⟨Z614,Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3703⟩,⟨(R u114 Z924 114),(R u101 Z1889 101),(R Z2829 u53 53),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4117,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R u101 Z1941 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z287 78),(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3251⟩,⟨(R u78 Z503 78),(R Z1390 u123 123),(R u78 Z2365 78),Z3506⟩,⟨(R u78 Z707 78),(R u79 Z1598 79),(R u114 Z2586 114),Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4164,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨(R Z349 u69 69),Z1218,(R Z2217 u123 123),Z3307⟩,⟨Z541,(R Z1443 u96 96),Z2390,Z3601⟩,⟨(R u79 Z774 79),(R u36 Z1771 36),(R u116 (R u114 Z2675 114) 116),Z3909⟩⟩,⟨⟨(R u65 Z126 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2029 36),(R u121 Z3138 121)⟩,⟨(R u1 Z421 1),(R u121 Z1274 121),(R Z2273 u100 100),Z3351⟩,⟨Z565,(R u85 Z1488 85),(R u79 Z2421 79),Z3644⟩,⟨(R u78 Z818 78),(R u36 Z1822 36),(R u114 Z2797 114),Z4018⟩⟩,⟨⟨Z158,Z1129,(R u57 Z2080 57),Z3200⟩,⟨(R Z480 u14 14),(R Z1338 u122 122),Z2329,Z3470⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1545 78),Z2467,Z3747⟩,⟨(R u114 Z929 114),Z1905,Z2840,Z4056⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,Z972,(R u37 Z1960 37),(R u57 Z2923 57)⟩,⟨(R u78 Z291 78),Z1180,(R Z2167 u122 122),(R Z3259 u123 123)⟩,⟨Z515,Z1422,Z2369,Z3522⟩,⟨(R u78 Z720 78),(R u36 Z1723 36),Z2607,Z3823⟩⟩,⟨⟨(R u65 Z70 65),Z1026,(R u101 Z1998 101),(R u116 Z3096 116)⟩,⟨(R Z376 u136 136),Z1227,(R Z2222 u123 123),(R Z3316 u96 96)⟩,⟨(R u79 Z545 79),(R u21 Z1449 21),(R Z2406 u15 15),Z3608⟩,⟨Z795,(R u36 Z1775 36),(R u116 (R u114 Z2686 114) 116),Z3917⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1080 21),Z2045,(R Z3155 u117 117)⟩,⟨(R u65 Z440 65),Z1294,(R u37 Z2278 37),Z3417⟩,⟨Z576,Z1500,(R u79 Z2427 79),Z3661⟩,⟨Z895,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2806,Z4032⟩⟩,⟨⟨Z162,(R u21 Z1140 21),(R u121 Z2100 121),(R Z3209 u122 122)⟩,⟨Z488,Z1352,Z2340,Z3475⟩,⟨(R u79 (R u78 Z648 78) 79),Z1566,Z2482,Z3755⟩,⟨Z942,(R u37 Z1910 37),Z2851,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,(R u37 Z1971 37),(R u57 Z2927 57)⟩,⟨(R u79 Z331 79),Z1192,Z2181,Z3291⟩,⟨Z522,Z1429,(R u78 Z2373 78),Z3546⟩,⟨(R u79 Z757 79),(R (R Z1737 u33 33) u50 50),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3866⟩⟩,⟨⟨(R u1 Z91 1),(R u116 Z1035 116),(R u36 Z2016 36),(R u57 Z3111 57)⟩,⟨Z402,(R u57 Z1242 57),Z2255,Z3320⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),(R u79 Z2412 79),Z3612⟩,⟨(R u79 (R u78 Z804 78) 79),Z1808,Z2767,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z148 36),(R Z1102 u150 150),Z2052,Z3178⟩,⟨Z459,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3425⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1523 u14 14) u32 32),Z2437,Z3668⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1873 37),Z2814,Z4041⟩⟩,⟨⟨Z178,(R u21 Z1144 21),(R Z2112 u97 97),Z3227⟩,⟨Z495,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3493⟩,⟨(R u79 Z660 79),(R (R Z1577 u15 15) u32 32),Z2486,Z3767⟩,⟨Z946,(R u101 Z1932 101),Z2859,(R (R Z4070 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4078 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z957 u17 17),(R u101 Z1937 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z193 u100 100),(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z500,Z1372,(R u78 Z2359 78),Z3501⟩,⟨(R u78 Z703 78),(R u79 Z1595 79),(R u116 (R u114 Z2579 114) 116),Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,Z995,(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨(R u79 Z343 79),(R Z1206 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3301⟩,⟨(R Z537 u15 15),Z1440,Z2385,Z3559⟩,⟨(R u79 Z771 79),(R (R Z1760 u97 97) u100 100),Z2639,Z3902⟩⟩,⟨⟨(R u65 Z116 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2024 36),(R Z3129 u53 53)⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),Z2265,Z3326⟩,⟨(R u79 Z557 79),(R u85 Z1481 85),(R u79 Z2417 79),Z3639⟩,⟨(R u79 Z812 79),(R (R Z1813 u97 97) u100 100),Z2793,Z3938⟩⟩,⟨⟨Z155,(R u85 Z1111 85),(R u57 Z2070 57),Z3188⟩,⟨Z474,Z1328,(R u101 Z2317 101),Z3446⟩,⟨Z615,(R u78 Z1536 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨Z926,(R u101 Z1891 101),(R Z2830 u53 53),(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1957,(R u116 Z2896 116)⟩,⟨(R u78 Z288 78),(R u85 Z1169 85),Z2152,Z3252⟩,⟨(R u78 Z504 78),(R Z1391 u123 123),Z2366,Z3517⟩,⟨(R u78 Z709 78),(R u79 Z1599 79),(R (R u114 Z2592 114) u122 122),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4166,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z353,Z1220,(R Z2219 u123 123),(R Z3312 u96 96)⟩,⟨Z542,(R Z1445 u96 96),Z2394,Z3603⟩,⟨(R u79 Z775 79),(R u36 Z1772 36),(R u116 (R u114 Z2677 114) 116),Z3911⟩⟩,⟨⟨(R u65 Z127 65),Z1076,(R u36 Z2030 36),(R u121 Z3143 121)⟩,⟨(R Z429 u137 137),(R u121 Z1277 121),(R Z2274 u100 100),Z3352⟩,⟨Z566,(R u85 Z1490 85),(R u79 Z2424 79),Z3645⟩,⟨Z821,(R u36 Z1825 36),(R u114 Z2798 114),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1130 21),(R Z2086 u33 33),(R Z3205 u122 122)⟩,⟨(R Z481 u14 14),(R Z1339 u122 122),Z2330,Z3471⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1546 78),Z2473,Z3749⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),Z2841,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,Z979,(R u37 Z1961 37),(R u57 Z2924 57)⟩,⟨(R u78 Z293 78),Z1182,(R Z2168 u122 122),(R Z3260 u123 123)⟩,⟨Z516,Z1423,(R u78 Z2370 78),Z3524⟩,⟨(R u78 Z723 78),(R u36 Z1725 36),Z2610,Z3824⟩⟩,⟨⟨Z87,Z1029,(R u101 Z1999 101),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z377 u136 136),(R Z1230 u96 96),Z2250,Z3317⟩,⟨Z546,(R u21 Z1452 21),(R Z2408 u15 15),Z3609⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1782,(R u116 (R u114 Z2688 114) 116),Z3922⟩⟩,⟨⟨Z139,(R u21 Z1081 21),Z2046,Z3158⟩,⟨(R u65 Z443 65),Z1296,(R u37 Z2281 37),Z3420⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1507,(R u79 Z2428 79),Z3663⟩,⟨Z897,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2811,Z4033⟩⟩,⟨⟨Z172,(R u21 Z1141 21),(R u121 Z2102 121),(R Z3210 u122 122)⟩,⟨Z489,Z1353,Z2341,Z3488⟩,⟨(R u78 Z650 78),Z1571,Z2483,Z3756⟩,⟨Z943,(R u37 Z1911 37),Z2852,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4137,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u81 81),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨Z332,Z1194,Z2183,Z3292⟩,⟨Z528,Z1430,(R u78 Z2374 78),Z3547⟩,⟨(R u79 Z760 79),(R u114 Z1755 114),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3868⟩⟩,⟨⟨(R u1 Z92 1),Z1036,(R u36 Z2017 36),(R u57 Z3112 57)⟩,⟨Z403,(R u57 Z1245 57),Z2256,Z3321⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),Z2413,Z3613⟩,⟨(R u79 (R u78 Z805 78) 79),Z1809,Z2768,Z3930⟩⟩,⟨⟨Z149,(R u85 Z1104 85),Z2053,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z462,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3427⟩,⟨Z601,(R (R Z1524 u14 14) u32 32),Z2439,Z3670⟩,⟨Z920,(R u37 Z1875 37),Z2815,Z4043⟩⟩,⟨⟨Z179,(R Z1154 u151 151),Z2117,Z3231⟩,⟨(R u78 Z496 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3495⟩,⟨(R u78 Z698 78),(R (R Z1578 u15 15) u32 32),Z2487,Z3769⟩,⟨Z953,(R u101 Z1933 101),Z2862,(R (R Z4072 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z959 u17 17),(R u101 Z1938 101),(R (R Z2882 u52 52) u184 184)⟩,⟨(R u78 Z284 78),(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3246⟩,⟨Z501,Z1373,Z2361,Z3503⟩,⟨(R u78 Z705 78),(R u79 Z1596 79),(R u116 (R u114 Z2580 114) 116),Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨(R u79 Z344 79),Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3302⟩,⟨(R Z538 u15 15),(R Z1441 u96 96),Z2387,Z3560⟩,⟨(R u79 Z772 79),Z1765,(R Z2646 u123 123),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1060 85),Z2025,(R u121 Z3132 121)⟩,⟨(R u1 Z414 1),(R u121 Z1268 121),Z2268,Z3327⟩,⟨Z558,(R u85 Z1482 85),(R u79 Z2418 79),Z3641⟩,⟨(R u78 Z814 78),(R (R Z1814 u97 97) u100 100),Z2794,Z3939⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1112 85),(R u57 Z2074 57),Z3192⟩,⟨Z475,(R Z1336 u122 122),(R u101 Z2322 101),Z3449⟩,⟨Z616,(R u78 Z1543 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3745⟩,⟨(R u114 Z927 114),(R u101 Z1895 101),(R Z2832 u53 53),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1958,Z2899⟩,⟨Z289,(R u85 Z1170 85),(R Z2164 u122 122),Z3257⟩,⟨Z505,(R Z1392 u123 123),Z2367,Z3519⟩,⟨(R u78 Z718 78),(R Z1601 u96 96),Z2594,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4167,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1996 101),Z3052⟩,⟨Z370,Z1221,(R Z2220 u123 123),(R Z3314 u96 96)⟩,⟨(R u79 Z543 79),(R Z1446 u96 96),Z2399,Z3604⟩,⟨(R u79 Z776 79),(R u36 Z1773 36),(R u116 Z2680 116),Z3914⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1077 21),Z2031,(R u121 Z3144 121)⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),(R Z2275 u100 100),Z3385⟩,⟨Z567,(R u85 Z1493 85),Z2425,Z3649⟩,⟨Z883,(R u36 Z1831 36),Z2799,Z4025⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1131 21),(R u121 Z2093 121),(R Z3206 u122 122)⟩,⟨(R Z484 u14 14),(R Z1340 u122 122),Z2332,Z3472⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1548 u96 96),Z2478,Z3752⟩,⟨Z936,(R u37 Z1907 37),Z2849,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u37 Z1969 37),(R u57 Z2925 57)⟩,⟨(R Z296 u69 69),Z1188,(R Z2169 u122 122),(R Z3262 u123 123)⟩,⟨Z520,Z1424,(R u78 Z2371 78),Z3525⟩,⟨(R u79 Z751 79),(R u36 Z1727 36),Z2613,Z3825⟩⟩,⟨⟨Z88,(R u116 Z1031 116),(R u101 Z2000 101),Z3105⟩,⟨Z400,Z1235,Z2252,Z3318⟩,⟨Z547,(R u21 Z1455 21),Z2409,Z3610⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1785,(R u116 (R Z2698 u100 100) 116),Z3923⟩⟩,⟨⟨Z141,(R u21 Z1083 21),Z2047,Z3167⟩,⟨(R u65 Z446 65),Z1305,(R u37 Z2284 37),Z3422⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1518,Z2429,Z3665⟩,⟨Z900,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2812,Z4034⟩⟩,⟨⟨Z173,(R u21 Z1142 21),(R u121 Z2106 121),Z3211⟩,⟨(R u78 Z491 78),Z1355,Z2343,Z3489⟩,⟨(R u78 Z651 78),(R (R Z1574 u15 15) u32 32),Z2484,Z3757⟩,⟨Z944,(R u37 Z1913 37),(R Z2855 u117 117),(R (R Z4068 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,(R u37 Z1973 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z333,Z1195,Z2185,Z3293⟩,⟨Z532,Z1434,(R u78 Z2375 78),Z3548⟩,⟨(R u79 Z761 79),Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3871⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1044 21),Z2019,(R u57 Z3117 57)⟩,⟨Z404,(R u57 Z1248 57),Z2259,Z3322⟩,⟨Z554,(R u21 Z1462 21),Z2414,Z3632⟩,⟨(R u79 (R u78 Z807 78) 79),Z1810,(R (R Z2776 u50 50) u53 53),Z3931⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1107 85),(R Z2058 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z463,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3428⟩,⟨Z612,(R (R Z1526 u14 14) u32 32),Z2444,Z3690⟩,⟨Z921,(R u37 Z1879 37),Z2823,Z4046⟩⟩,⟨⟨Z181,(R u85 Z1156 85),Z2122,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z497 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2354 u14 14),Z3496⟩,⟨(R u78 Z700 78),(R Z1579 u15 15),Z2488,Z3773⟩,⟨Z954,(R u101 Z1934 101),Z2863,(R (R Z4075 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4115,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z962 u17 17),(R u101 Z1939 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z285,(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3247⟩,⟨(R u78 Z502 78),(R Z1389 u123 123),(R u78 Z2362 78),Z3505⟩,⟨(R u78 Z706 78),Z1597,(R u116 (R u114 Z2583 114) 116),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4163,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨(R u79 Z346 79),Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3304⟩,⟨(R u79 Z539 79),(R Z1442 u96 96),Z2388,Z3598⟩,⟨(R u79 Z773 79),(R u36 Z1770 36),(R u116 (R u114 Z2674 114) 116),Z3908⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1066 85),(R u36 Z2028 36),(R u121 Z3137 121)⟩,⟨(R u1 Z420 1),(R u121 Z1271 121),(R Z2270 u100 100),Z3328⟩,⟨Z562,(R u85 Z1487 85),Z2420,Z3642⟩,⟨(R u78 Z816 78),(R u36 Z1819 36),(R u114 Z2796 114),Z4017⟩⟩,⟨⟨(R u36 Z157 36),Z1128,(R u57 Z2076 57),Z3199⟩,⟨Z479,(R Z1337 u122 122),Z2325,Z3469⟩,⟨Z617,Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u114 Z928 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2837,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4122,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z971,(R u37 Z1959 37),Z2909⟩,⟨(R u78 Z290 78),(R u85 Z1171 85),(R Z2166 u122 122),(R Z3258 u123 123)⟩,⟨Z512,(R Z1393 u123 123),(R u78 Z2368 78),Z3521⟩,⟨(R u78 Z719 78),Z1712,Z2606,Z3822⟩⟩,⟨⟨(R u65 Z69 65),(R u116 Z1024 116),(R u101 Z1997 101),(R u116 Z3095 116)⟩,⟨Z373,Z1224,(R Z2221 u123 123),(R Z3315 u96 96)⟩,⟨(R u79 Z544 79),Z1447,(R Z2404 u15 15),Z3606⟩,⟨Z777,(R u36 Z1774 36),(R u116 (R u114 Z2684 114) 116),Z3916⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1078 21),Z2035,(R u121 Z3150 121)⟩,⟨(R u65 Z437 65),Z1288,Z2276,Z3412⟩,⟨Z570,Z1496,(R u79 Z2426 79),Z3651⟩,⟨Z894,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2803 u117 117),Z4030⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1133 21),(R u121 Z2096 121),(R Z3207 u122 122)⟩,⟨(R u78 Z486 78),Z1341,Z2335,Z3473⟩,⟨(R u79 (R u78 Z647 78) 79),Z1553,Z2480,Z3754⟩,⟨Z941,(R u37 Z1908 37),Z2850,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R u37 Z1970 37),(R u57 Z2926 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1189,Z2170,(R Z3263 u123 123)⟩,⟨Z521,Z1428,Z2372,Z3545⟩,⟨(R u79 Z756 79),Z1730,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨(R u1 Z90 1),(R u116 Z1033 116),Z2011,(R u57 Z3106 57)⟩,⟨Z401,(R u57 Z1239 57),Z2253,Z3319⟩,⟨Z548,(R u21 Z1456 21),Z2411,Z3611⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z1791 u33 33),Z2753,Z3924⟩⟩,⟨⟨Z147,(R u21 Z1085 21),Z2051,Z3168⟩,⟨Z455,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3424⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1521 u14 14) u32 32),Z2435,Z3666⟩,⟨(R (R Z906 u17 17) u50 50),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2813,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z175,(R u21 Z1143 21),(R u121 Z2109 121),Z3225⟩,⟨(R u78 Z492 78),Z1358,Z2346,Z3491⟩,⟨(R u78 Z654 78),(R (R Z1576 u15 15) u32 32),Z2485,Z3765⟩,⟨Z945,(R u37 Z1914 37),(R Z2856 u117 117),(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4140,(R u1 Z45 1),(R u1 Z45 1)⟩,Z990,(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨(R u79 Z334 79),Z1201,Z2188,Z3296⟩,⟨(R Z533 u15 15),Z1435,Z2382,Z3550⟩,⟨(R u79 Z762 79),(R u114 Z1757 114),(R u116 Z2627 116),Z3872⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1046 21),(R u36 Z2022 36),(R u57 Z3118 57)⟩,⟨Z405,(R u57 Z1251 57),Z2261,Z3323⟩,⟨(R u79 Z555 79),(R Z1470 u157 157),(R u79 Z2415 79),Z3633⟩,⟨(R u79 Z808 79),Z1811,(R (R Z2778 u50 50) u53 53),Z3933⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1108 85),Z2064,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1315,(R u101 Z2310 101),Z3430⟩,⟨Z613,(R u78 Z1532 78),Z2450,Z3697⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z4048⟩⟩,⟨⟨Z184,(R u85 Z1157 85),Z2126,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z498 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2356,Z3498⟩,⟨(R u78 Z701 78),(R u79 Z1591 79),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3774⟩,⟨Z955,(R u101 Z1935 101),Z2869,(R (R Z4076 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
