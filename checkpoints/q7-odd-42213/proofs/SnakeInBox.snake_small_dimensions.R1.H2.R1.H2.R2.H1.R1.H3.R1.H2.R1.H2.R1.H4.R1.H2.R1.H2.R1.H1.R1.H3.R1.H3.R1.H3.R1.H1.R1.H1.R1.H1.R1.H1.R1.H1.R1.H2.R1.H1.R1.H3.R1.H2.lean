import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2716604 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691421747) (lf 5704933395) (lf 1007715)) (node (lf 26940249612297) (lf 4094074925) (lf 4501428942933745877018) (lf 69827176546398)) (node (lf 14631002258) (lf 112713432342661) (lf 123710025179297) (lf 3260747)) (node (lf 1532077) (lf 6241755205) (lf 62129722662957) (lf 117659958689846))) (node (node (lf 13221568645) (lf 270245118056103956) (lf 414377900465750036) (lf 1728691)) (node (lf 12013723795) (lf 69823350956091) (lf 68725987057741) (lf 3252619)) (node (lf 12953329809) (lf 47833655336967) (lf 59930162520101) (lf 3211631)) (node (lf 15906218149) (lf 7449747535) (lf 139104127590573) (lf 138551351017536))) (node (node (lf 11208302727) (lf 34088551759894) (lf 122609976631495) (lf 2040024)) (node (lf 117110136283269) (lf 864796144299327662) (lf 1135028616763703500) (lf 3277083)) (node (lf 15369281669) (lf 963883583378350214) (lf 1892455) (lf 125353990062096)) (node (lf 12819243183) (lf 8781650092566125265038) (lf 13503584176538181550126) (lf 136353669906516))) (node (node (lf 13490004103) (lf 12819325083) (lf 16711885015) (lf 68726792364093)) (node (lf 10134659209) (lf 106115624206496) (lf 140202833862863) (lf 3211569)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 1108016365720617126) (lf 2064508)) (node (lf 12953460911) (lf 132506252353743) (lf 62129856946257) (lf 131956697071716)))) (node (node (node (lf 1106053) (lf 3691405331) (lf 14430150867) (lf 811059)) (node (lf 7674638256168252850312) (lf 106115557187765) (lf 14967070931) (lf 140204578824383)) (node (lf 6241345557) (lf 125908377247941) (lf 8302034753247350751392) (lf 3211601)) (node (lf 3288703013) (lf 14832771277) (lf 68726792429645) (lf 131953610063926))) (node (node (lf 13221666949) (lf 103366241173652) (lf 990910679573217428) (lf 16712130775)) (node (lf 5704425491) (lf 69823216705591) (lf 6241820749) (lf 3326211)) (node (lf 1351717) (lf 12027736546106405347334) (lf 59930162274341) (lf 3342703)) (node (lf 8707709976289488437388) (lf 7449862223) (lf 1135039063399170220) (lf 123158724870216))) (node (node (lf 13355901063) (lf 1107986125593821334) (lf 8191327264458147414166) (lf 8389615675)) (node (lf 47832446984199) (lf 35738356260897) (lf 53332690001999) (lf 3309861)) (node (lf 1026919682631049348) (lf 1646665) (lf 61029808365607) (lf 139647641436176)) (node (lf 11745419407) (lf 62128917192783) (lf 140203907735759) (lf 125358687682646))) (node (node (lf 13490004101) (lf 35738222026805) (lf 14564368585) (lf 68726725247036)) (node (lf 14563860617) (lf 55530505183301) (lf 1144037465621479630) (lf 3309887)) (node (lf 11879637157) (lf 972891882211803272) (lf 57731273498697) (lf 109963242962996)) (node (lf 132504104607919) (lf 114912724066449) (lf 62129722499121) (lf 131956831289446)))) (node (node (node (lf 1409359877) (lf 12550856883) (lf 14430134419) (lf 2023651)) (node (lf 5570207763) (lf 139101174472885) (lf 68725987057755) (lf 1148555360443547838)) (node (lf 6241624097) (lf 954875284611965060) (lf 1013430876934635680) (lf 3318163)) (node (lf 3020201997) (lf 15906480325) (lf 13429788191944442740780) (lf 109964048269376))) (node (node (lf 1543577607) (lf 1499191) (lf 1761367) (lf 17114783927)) (node (lf 5704687637) (lf 11732696719070832541742) (lf 139103322218715) (lf 3293449)) (node (lf 55528894275589) (lf 113812943986823) (lf 486444291670442020) (lf 3342715)) (node (lf 7449485359) (lf 14966989007) (lf 62129856897103) (lf 136352864600136))) (node (node (lf 40133315338247) (lf 4228358203) (lf 9076798001593970114710) (lf 17114833147)) (node (lf 14429642899) (lf 35738289045536) (lf 69825364418639) (lf 3309863)) (node (lf 1324087980348203014) (lf 360328107062231048) (lf 495453140528414758) (lf 1638472)) (node (lf 1450033) (lf 62128917192777) (lf 140203773452463) (lf 139652339056726))) (node (node (lf 1646729) (lf 68723570860085) (lf 16711950553) (lf 139104999932092)) (node (lf 87970997764232) (lf 55530236715013) (lf 53332690051105) (lf 3293509)) (node (lf 11812520100) (lf 1695949) (lf 66528037642341) (lf 126455917625396)) (node (lf 106114751766673) (lf 132505178546321) (lf 508966138500743216) (lf 136355548954736)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 51132995510293) (lf 2056403)) (node (lf 10134659219) (lf 1135012671898730668) (lf 8389369947) (lf 3162371)) (node (lf 4362346513) (lf 47834058006599) (lf 15504023779) (lf 3342697)) (node (lf 12685025453) (lf 15906480269) (lf 139104396091597) (lf 125357211287616))) (node (node (lf 4764917767) (lf 34638307581975) (lf 51682885648454) (lf 2039929)) (node (lf 117110136283283) (lf 140200686117047) (lf 139103322218701) (lf 3227927)) (node (lf 11611185285) (lf 127008023109831) (lf 129757741858980) (lf 105562780467216)) (node (lf 4228243471) (lf 16040714439) (lf 69826438291535) (lf 123159530176596))) (node (node (lf 9731907719) (lf 12819341499) (lf 123709622509769) (lf 17114816699)) (node (lf 118209782145171) (lf 106115557105825) (lf 123710025195735) (lf 3244331)) (node (lf 15503581351) (lf 119310502125765) (lf 1108016365720846534) (lf 1867876)) (node (lf 62126769446957) (lf 101553901283135817486237712) (lf 1080995317645164718) (lf 136354475212896))) (node (node (lf 96216999387271) (lf 68723839311925) (lf 6241869907) (lf 69827243663455)) (node (lf 118757994446984) (lf 11953940561512800755716) (lf 436900847076114464) (lf 3342663)) (node (lf 11812503688) (lf 1679437) (lf 13282160193960349040712) (lf 139650057355316)) (node (lf 16174686353) (lf 8855446076609906966672) (lf 132507124990128) (lf 139654620758136))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 6107619411) (lf 1007699)) (node (lf 114910844690577) (lf 68723570810925) (lf 14967087323) (lf 69827176546366)) (node (lf 14631256219) (lf 125908377215173) (lf 123709890961617) (lf 3293515)) (node (lf 1532079) (lf 7315497029) (lf 68727060930637) (lf 123157516910646))) (node (node (lf 10000375941) (lf 32988905898004) (lf 50583239688212) (lf 1126035161941164210)) (node (lf 7748434236364146507923) (lf 35738356211759) (lf 6510321741) (lf 3260675)) (node (lf 15100813457) (lf 56629748359175) (lf 55531981545509) (lf 3244399)) (node (lf 12684992653) (lf 6375989319) (lf 130307497500845) (lf 139650862661696))) (node (node (lf 13355786375) (lf 855784546461073558) (lf 122609976631447) (lf 2056315)) (node (lf 954862087049461892) (lf 1144019871287689390) (lf 1826911) (lf 3178789)) (node (lf 99517413499013) (lf 1035941177416278150) (lf 61029942616135) (lf 126453501706256)) (node (lf 11879702671) (lf 1712209) (lf 140203907735783) (lf 138552693194836))) (node (node (lf 9731907717) (lf 16845889723) (lf 123709622493385) (lf 68727664902236)) (node (lf 14563860629) (lf 106115489988768) (lf 140202699612375) (lf 3244337)) (node (lf 127005338427527) (lf 936859236700815496) (lf 9076870067985174806694) (lf 2080894)) (node (lf 11879702673) (lf 132505178595473) (lf 62129856946225) (lf 136354743648356)))) (node (node (node (lf 1204357) (lf 12282405043) (lf 14698586323) (lf 679987)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 9224371956933029675162) (lf 140203773386943)) (node (lf 6241624091) (lf 117111747289221) (lf 1013431976714764448) (lf 3227987)) (node (lf 4094042157) (lf 15906513101) (lf 68726792429613) (lf 136351656640566))) (node (node (lf 13221798021) (lf 99517749035156) (lf 972894631594852500) (lf 16712130743)) (node (lf 46732801122323) (lf 69823216672815) (lf 8389369941) (lf 3350935)) (node (lf 29140078338053) (lf 12027736550504854511622) (lf 486445941139456068) (lf 3252619)) (node (lf 1433647) (lf 7449731087) (lf 1135037413527748780) (lf 125357748158536))) (node (node (lf 13356032135) (lf 1107989974220062870) (lf 9076798002144061571222) (lf 8523833435)) (node (lf 1252030384766599174) (lf 35738289143856) (lf 69825498701911) (lf 3326245)) (node (lf 1368103) (lf 57729259987013) (lf 56631493189671) (lf 1474612)) (node (lf 16040452263) (lf 53331750395977) (lf 140203907735727) (lf 126458199326806))) (node (node (lf 1187977) (lf 4362575931) (lf 16711885013) (lf 139104127525053)) (node (lf 10805747849) (lf 42336097181701) (lf 1144036915530088654) (lf 3350935)) (node (lf 11208532105) (lf 745549) (lf 66528037642343) (lf 116560312827956)) (node (lf 12953460909) (lf 132506252353741) (lf 508967238281003088) (lf 136354877866086)))) (node (node (node (lf 2483101701) (lf 12282388627) (lf 14698569875) (lf 2023635)) (node (lf 3422740499) (lf 139101174472877) (lf 6510321755) (lf 1148555359906676926)) (node (lf 6241624085) (lf 1026932878649892996) (lf 1859683) (lf 3228003)) (node (lf 7315234853) (lf 13758931085) (lf 139104396091621) (lf 116561118134336))) (node (node (lf 2617319431) (lf 34638307680295) (lf 52232641470487) (lf 16577781975)) (node (lf 46732801122309) (lf 106115691405495) (lf 139103053766869) (lf 3293455)) (node (lf 1315079681447600132) (lf 127008023060679) (lf 486445941139210276) (lf 1179664)) (node (lf 4228243495) (lf 16040730831) (lf 62129856897071) (lf 138551887888456))) (node (node (lf 40133315338245) (lf 8254890043) (lf 123709622509781) (lf 16980599003)) (node (lf 12282159239) (lf 35738154827808) (lf 12913153249393756520526) (lf 3326247)) (node (lf 1324114368627269638) (lf 468414498119122952) (lf 468430992672604198) (lf 1736788)) (node (lf 35737416622097) (lf 53331750363153) (lf 131407143362735) (lf 125359358771296))) (node (node (lf 95117487743109) (lf 8389107771) (lf 16711885001) (lf 1139548160517701820)) (node (lf 972865490509791368) (lf 55531042086981) (lf 53332689952801) (lf 3211591)) (node (lf 96768164659336) (lf 1794253) (lf 62129454227529) (lf 131953475846196)) (node (lf 132504104607917) (lf 132506252353681) (lf 132507192107185) (lf 138554572243056)))) (node (node (node (lf 4630814725) (lf 32988906012708) (lf 50583239802948) (lf 2056371)) (node (lf 10403094675) (lf 1135011022429913260) (lf 53332555767885) (lf 3187075)) (node (lf 6509830161) (lf 56630151028807) (lf 15436906723) (lf 3178861)) (node (lf 15906250925) (lf 1695823) (lf 139104396091565) (lf 126456722931776))) (node (node (lf 4765048839) (lf 34088551858214) (lf 51682885648406) (lf 2040054)) (node (lf 12147925125) (lf 140200686117039) (lf 139103053717709) (lf 3277079)) (node (lf 15369347237) (lf 118211393151111) (lf 125909249589412) (lf 109960827043856)) (node (lf 7449600047) (lf 16040845519) (lf 69826438291503) (lf 125358553464916))) (node (node (lf 110510650499207) (lf 12685107379) (lf 136904298930391) (lf 16846119099)) (node (lf 118209782145159) (lf 869299194305052832) (lf 140202833862875) (lf 3260715)) (node (lf 12282290311) (lf 114912455614601) (lf 1108016365720846502) (lf 1884262)) (node (lf 62126769446929) (lf 101553901350691461298487312) (lf 1144046262788145326) (lf 138553498501216))) (node (node (lf 95667176464518) (lf 4362575917) (lf 8255152219) (lf 69827243663423)) (node (lf 118757994430600) (lf 11953940565911115702276) (lf 53332622835744) (lf 3162443)) (node (lf 483373) (lf 5436448837) (lf 1941613) (lf 105565330604086)) (node (lf 132504104607889) (lf 1728595) (lf 1085498367919390896) (lf 139654889193596))))) (node (node (node (node (lf 155655) (lf 3557187603) (lf 5839151123) (lf 1007667)) (node (lf 6493974569610265067656) (lf 8389107765) (lf 16846135515) (lf 69827176415294)) (node (lf 2214813717) (lf 117111478853765) (lf 123709890896033) (lf 3342667)) (node (lf 12483674284) (lf 7315628109) (lf 68727060930605) (lf 125356540198966))) (node (node (lf 13221601413) (lf 103915996881045) (lf 121510330671253) (lf 17114800375)) (node (lf 1220629) (lf 69823350956087) (lf 8389402717) (lf 3293443)) (node (lf 15101075617) (lf 56630687948871) (lf 59930430971973) (lf 3285391)) (node (lf 15906349229) (lf 7449731143) (lf 139104127393965) (lf 116561655005256))) (node (node (lf 11208351879) (lf 1107989974220161190) (lf 122609976533143) (lf 8523849851)) (node (lf 1237015) (lf 1144019321196298414) (lf 53332690034775) (lf 3195173)) (node (lf 125906229502117) (lf 1035945575462789254) (lf 57731273252903) (lf 131951059927056)) (node (lf 16040468655) (lf 53331750412361) (lf 132507192058063) (lf 139652204838996))) (node (node (lf 1122437) (lf 9224227824150620029082) (lf 136904298930389) (lf 68727664902204)) (node (lf 10805764233) (lf 1613893) (lf 140202699579599) (lf 3211583)) (node (lf 127005875298439) (lf 972888033719779464) (lf 62129454243941) (lf 100067638165556)) (node (lf 16174686383) (lf 123709085556937) (lf 62129856716849) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 14295916691) (lf 67076786634802)) (node (lf 1204243) (lf 139100906021045) (lf 1810525) (lf 1148555360443678942)) (node (lf 4093911061) (lf 125907840311429) (lf 1013431976714698912) (lf 3277139)) (node (lf 7315267629) (lf 14027432077) (lf 13429734148748914294828) (lf 138550679928886))) (node (node (lf 7231862348606289805445) (lf 846776247694688404) (lf 990909030104334484) (lf 17114783975)) (node (lf 3556941829) (lf 11732417495893935570990) (lf 8389369933) (lf 3178761)) (node (lf 55528894341157) (lf 118211393167559) (lf 486445941139456036) (lf 3187075)) (node (lf 3288719399) (lf 4058707078566841466894) (lf 1957999) (lf 126457259802696))) (node (node (lf 7305658333200028598407) (lf 9076653868811560468630) (lf 9076770979996205891734) (lf 8523833403)) (node (lf 1252047976952643590) (lf 35738289143840) (lf 69825498701903) (lf 3211559)) (node (lf 56628540203047) (lf 57729796874311) (lf 61029808136231) (lf 1490998)) (node (lf 12819226767) (lf 62127843418185) (lf 132507191861423) (lf 131955757547606))) (node (node (lf 13490069641) (lf 68723839311931) (lf 136904298930377) (lf 139105000063196)) (node (lf 14563942549) (lf 55531042054213) (lf 1843297) (lf 3178821)) (node (lf 11879620745) (lf 745551) (lf 62129454243913) (lf 123157382692916)) (node (lf 11879686289) (lf 123709085556881) (lf 508967238281003056) (lf 138553901154406)))) (node (node (node (lf 4630585349) (lf 12550824083) (lf 1744981) (lf 2023603)) (node (lf 5570224147) (lf 139100905971885) (lf 68725718605909) (lf 1148553160883421374)) (node (lf 270233571573268492) (lf 1026937276964839556) (lf 6913040483) (lf 3309923)) (node (lf 7315365933) (lf 15906611405) (lf 132507057823949) (lf 117660629778496))) (node (node (lf 4764803079) (lf 34638307680279) (lf 47834326425623) (lf 16577781943)) (node (lf 12147925139) (lf 140200686117051) (lf 123709890928845) (lf 3162391)) (node (lf 1315106069726666756) (lf 118210990497927) (lf 130307497435301) (lf 98965710602256)) (node (lf 3154436111) (lf 14027448463) (lf 69826572574799) (lf 139651399532616))) (node (node (lf 1188959098322862084) (lf 4228341811) (lf 119311441764553) (lf 16980598971)) (node (lf 14429642887) (lf 106115691421857) (lf 12913288357932669026382) (lf 3162411)) (node (lf 12282355879) (lf 468418346611163144) (lf 495453140528185382) (lf 1753174)) (node (lf 62126769446959) (lf 62127843385361) (lf 140203773255855) (lf 126458870415456))) (node (node (lf 112161729912964) (lf 35738221977645) (lf 9150593986187843240136) (lf 139104060407996)) (node (lf 118757994446996) (lf 46734412128261) (lf 53332622934096) (lf 3227975)) (node (lf 11141415048) (lf 1794255) (lf 66527500738633) (lf 136351522422836)) (node (lf 12953460881) (lf 8265082710607389065360) (lf 132507057660081) (lf 139654083887216)))) (node (node (node (lf 10000343173) (lf 32988906012692) (lf 50583239802900) (lf 1859795)) (node (lf 12013707411) (lf 1564735) (lf 68725987057749) (lf 3195139)) (node (lf 6510092321) (lf 43435608825863) (lf 1876069) (lf 3309933)) (node (lf 12684992677) (lf 5436465223) (lf 132507057627309) (lf 131954281152576))) (node (node (lf 2582715319200744800263) (lf 34088551858198) (lf 47834259308566) (lf 16712122584)) (node (lf 14295408773) (lf 140200551866551) (lf 1008927827197329612) (lf 3293463)) (node (lf 12148056197) (lf 127007486173319) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 4058562945784431820814) (lf 14966972559) (lf 13503521126143398363182) (lf 126458065109076))) (node (node (lf 1122439) (lf 12685107355) (lf 15101272279) (lf 2072701)) (node (lf 963870385950048390) (lf 106115624304816) (lf 123710025162959) (lf 3309867)) (node (lf 15503646887) (lf 119310502125705) (lf 1071983720075411622) (lf 1966192)) (node (lf 11215908654132681342992) (lf 123709085573321) (lf 1144045712428351662) (lf 139653010145376))) (node (node (lf 113261375783055) (lf 68723839311917) (lf 6376087635) (lf 69827243532351)) (node (lf 1270064576834265106) (lf 117111747322053) (lf 53332488618016) (lf 3195211)) (node (lf 163831125229612) (lf 6241787981) (lf 68727060930661) (lf 109963377180726)) (node (lf 8855301943827497320592) (lf 5839167571) (lf 132507124760752) (lf 8855301943827497320592))))) (node (node (node (node (lf 141838207991812) (lf 3959873587) (lf 12470404365078758055954) (lf 811091)) (node (lf 7674638247921714299016) (lf 8389107757) (lf 14832853147) (lf 69826371108926)) (node (lf 4093911067) (lf 125907571875973) (lf 1013431976714764496) (lf 3178833)) (node (lf 1417261) (lf 14027432133) (lf 62129722466349) (lf 126456051843126))) (node (node (lf 11074183301) (lf 103366241173668) (lf 990910679573217476) (lf 16712130791)) (node (lf 3556941843) (lf 69823350956079) (lf 68725718556749) (lf 3318163)) (node (lf 123158188531856) (lf 56630687883271) (lf 57731139018789) (lf 3309935)) (node (lf 15906218125) (lf 5302181903) (lf 1080994217999302828) (lf 117661166649416))) (node (node (lf 11208417415) (lf 1107989974220161174) (lf 9076798002144061571270) (lf 8389615707)) (node (lf 47832446984211) (lf 1581121) (lf 69825498701915) (lf 3227941)) (node (lf 125906229436549) (lf 1035945575865442438) (lf 61029808365639) (lf 136349106503696)) (node (lf 12819226791) (lf 62127843434569) (lf 132507192058031) (lf 123159664394326))) (node (node (lf 13490004101) (lf 1548349) (lf 15101272277) (lf 68727664771132)) (node (lf 14563942551) (lf 46734412161093) (lf 1008928926708973774) (lf 3277119)) (node (lf 1035927981531652230) (lf 972891882211819656) (lf 66527500755045) (lf 105565196386356)) (node (lf 106114751783057) (lf 132505178579145) (lf 62129722695729) (lf 139653278580836)))) (node (node (node (lf 9798992004) (lf 12148170899) (lf 14698602707) (lf 2056439)) (node (lf 1543675923) (lf 106115557138605) (lf 53332555817045) (lf 1148555360443678910)) (node (lf 6241394709) (lf 125908377182341) (lf 1013431976446263456) (lf 3211615)) (node (lf 4094009381) (lf 14832738501) (lf 13429788193594314162220) (lf 139650191573046))) (node (node (lf 1105927) (lf 103366241058964) (lf 990910679573102740) (lf 17114783959)) (node (lf 5704425477) (lf 11732696719620923932718) (lf 123709890978005) (lf 3211529)) (node (lf 55528357404677) (lf 127007486189767) (lf 468429893160960036) (lf 3219847)) (node (lf 4228259887) (lf 14027448519) (lf 69826572574823) (lf 131954818023496))) (node (node (lf 1122313) (lf 1531963) (lf 9076798002144061472918) (lf 13946306041455445753914)) (node (lf 12282159251) (lf 292768064666468384) (lf 69825364451415) (lf 3227943)) (node (lf 56628540137479) (lf 468418346611163204) (lf 495453140528414790) (lf 1572928)) (node (lf 16040583343) (lf 62128917192781) (lf 140203773452495) (lf 136353804124246))) (node (node (lf 13490069641) (lf 4094124085) (lf 15101272265) (lf 139105000063164)) (node (lf 14563942537) (lf 46734143692805) (lf 53332690051153) (lf 3227973)) (node (lf 96768164659336) (lf 181425459019852) (lf 66527500755017) (lf 125356405981236)) (node (lf 16174686381) (lf 132506252353737) (lf 508967238012370992) (lf 139653412798566)))) (node (node (node (lf 2483200005) (lf 1482805) (lf 51132995624981) (lf 2056419)) (node (lf 3025491222364862709779) (lf 864795044787683500) (lf 6241869909) (lf 9408965512754617893054)) (node (lf 1318945) (lf 1630279) (lf 194620404039779) (lf 3342691)) (node (lf 11879686309) (lf 14832738445) (lf 132507057823917) (lf 123158187999296))) (node (node (lf 2617434119) (lf 30239992635415) (lf 52232641372183) (lf 16577650871)) (node (lf 14295408787) (lf 106115691372719) (lf 139103322218709) (lf 3211543)) (node (lf 12148121765) (lf 127007083520135) (lf 129757741859012) (lf 100065222246416)) (node (lf 7449468967) (lf 14966972615) (lf 69826572574767) (lf 117661971955796))) (node (node (lf 1188989885118226436) (lf 4501284810151336230938) (lf 14564384981) (lf 17114816731)) (node (lf 14429905047) (lf 106115691323553) (lf 12913288357382577635406) (lf 3195179)) (node (lf 11745419399) (lf 468418346611146760) (lf 131407143297191) (lf 1835104)) (node (lf 35737416605713) (lf 62128917192721) (lf 1144046262788341966) (lf 131956428636256))) (node (node (lf 1216014783430656015) (lf 4362575925) (lf 6376104027) (lf 2089087)) (node (lf 118757323341960) (lf 55531042021381) (lf 53332622934048) (lf 3293511)) (node (lf 11812520072) (lf 14631420108) (lf 66528037642313) (lf 138550545711156)) (node (lf 16174817457) (lf 8855378520966094717072) (lf 132507124990160) (lf 138555109113976)))) (node (node (node (lf 11074084997) (lf 29140413874196) (lf 46734747664404) (lf 1859763)) (node (lf 10403111059) (lf 35738356244535) (lf 6510321749) (lf 3227907)) (node (lf 53330676293649) (lf 56630687899719) (lf 59930162520133) (lf 3342701)) (node (lf 11611185293) (lf 6376005711) (lf 139104127590605) (lf 136352327729216))) (node (node (lf 10134560903) (lf 30239925518358) (lf 51682885550102) (lf 16712122584)) (node (lf 14295670933) (lf 140200551833775) (lf 1135030266232520908) (lf 3326231)) (node (lf 15369412773) (lf 127008023044231) (lf 129757741613220) (lf 117657408552976)) (node (lf 11879702695) (lf 16040714383) (lf 13503584177088541343790) (lf 131955623329876))) (node (node (lf 13490004103) (lf 16845873339) (lf 14564384969) (lf 68727732019293)) (node (lf 10805764245) (lf 106115624304800) (lf 140202833862871) (lf 3326251)) (node (lf 15503515783) (lf 972891882211819716) (lf 1108012517094375590) (lf 2031736)) (node (lf 11216124826914795126800) (lf 132505178595529) (lf 1974385) (lf 126459138850916))) (node (node (lf 113261375774854) (lf 8389140541) (lf 8255168603) (lf 69826438225983)) (node (lf 12483518610) (lf 125907840344261) (lf 123710025212065) (lf 3244363)) (node (lf 1433773) (lf 7315529805) (lf 62129722662989) (lf 116560447045686)) (node (lf 1466419) (lf 6107603027) (lf 132506990543024) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e23fec31f0871 0x1e223ffc3250992 0x92a400c7870ad6 0x91a121c2430c2a) (w 0x1914342424b8416 0x20161fe843a9007 0x201e33186030835 0x202615a82bb0309)) (q (w 0x111a405c6030d09 0x4d2406c62f09ca 0x1a6434d880f8d86 0x187c2ad4811800e) (w 0x1a0a40ac6151027 0x186434648178b5e 0xa418948198c26 0x19b421384290b26))) (q (q (w 0x3fa40dc40b0ca6 0x181411e481d8136 0x2086305843a903f 0x208e33686190851) (w 0x19b2412c2010479 0xff420e48278ca2 0x20ae317844a9053 0x20b605a80bb001d)) (q (w 0x11262248613089d 0x10aa227c4dd065a 0x20c6060882f860a 0x1dcc3bb85930edd) (w 0x20d6307866c9067 0x1e9241bc5150a9d 0x1f0241cc46b08e6 0x20e641c87b108d2)))) (q (q (q (w 0x20ee23984710f51 0x20ec3ec846f0f61 0x1da4234876a8fb3 0x20ee32886708ed7) (w 0x209a41ec0bf0851 0x1e743cc883f8b26 0x1bf2420c7a10f46 0x4943ab48438e5e)) (q (w 0x20ea423c0f9108b 0xa5433848498522 0x117c3e3484b8ca2 0x11bc3d3484d8f52) (w 0x1e5a426c84d08ba 0x4943a7484f908e 0x213e07c884f10a3 0x10e2429c3350099))) (q (q (w 0x181c29748558c0e 0x1e44234879290af 0x18cc0ae855e90b3 0x1e443cd877b0666) (w 0xccc2af485b8f2a 0x217e199844c90bb 0x1a02430c6450d01 0x219621c88638c06)) (q (w 0x107a433c2fd084d 0x11bc3cb486987fa 0x11bc3ee486b8f22 0x11bc3ab486d8f6a) (w 0x1914341486f8ea2 0x21ce328866e90e3 0x1a1243ac3350891 0x21e63228877854a))))) (q (q (q (q (w 0x61243dc5670fa5 0x7ac0c2487d826e 0x2206100821e90ff 0x6d60dc81b50475) (w 0xb8a0dcc2fd085d 0xa74168488383ee 0x1e9405f8768910b 0x2226315863e910f)) (q (w 0x222e3ba80bf0f81 0x1af2446c5930ce9 0x186c33746a78d4e 0x1de405f87c48d7b) (w 0x1dcc05f87be911f 0x1b7438887029123 0x18f2449c17d06de 0x56c12448958c52))) (q (q (w 0x226605c800e912f 0xe9e1d383ab10c9 0x3a1d5c1f705b9 0xa44338489b866a) (w 0x5f435586de913b 0x227e20484288dbf 0xae4450c631048d 0x229602581749147)) (q (w 0x90a453c80b0871 0x202416e48a982b6 0x22b614881371157 0x612457c213048d) (w 0x1cac35c48b18caa 0x22ce2d786868d73 0xd9a45ac20b0451 0x1afa45bc365070e)))) (q (q (q (w 0x65c0c246bf8d56 0x22ee2cc86749173 0x90a45ec213001d 0xaf40c248bf82aa) (w 0x230e312863a9183 0x23163b681250ecd 0x231e3dc81250f25 0x21d2464c1f702f1)) (q (w 0x192c342487589b2 0x184c31082489197 0x233e329848a919b 0x922468c4b90a0d) (w 0x182c20f48d38c62 0x1b7636e817c91ab 0xb1231ec6250c79 0x5da46bc259038e))) (q (q (w 0xee42ee48d982be 0x23760cb81fc91b7 0x18d419b88bd0491 0xe3c1bb48bd82ba) (w 0x14441db848311bf 0xafc46e48e18a1e 0x2376121817702ea 0x5e2471c5ad0d0d)) (q (w 0x4dc0bc48e583de 0x7bc2ff48e783d6 0x10ea475c59b11d3 0x34400748ed9016) (w 0x5da478c0d511df 0x3740c2804703c2 0x28647380a1041a 0x922479c8f10ea9)))))) (q (q (q (q (q (w 0x33c00748f58c6e 0x5da47cc0d311ef 0x23e43c748fb83ee 0x1294142866691fb) (w 0x2266060889891ff 0x188a480c57d0cd1 0x46c27c4485890a 0x240e03680f889f3)) (q (w 0x199a482c30f0855 0xa9411d49078c8a 0x31405280f69213 0x2436181853a9217) (w 0x87232dc65b0c45 0x210c390490f8c16 0x244e2de891186de 0x1a3248ac60510ed))) (q (q (w 0x1cac34f49178ca2 0x14ec0d085a89233 0x6840bc491b8a6e 0x247e2d4891d8336) (w 0x248614682950309 0xdbc00389190dfd 0x248e100821a9233 0x14b2492c72b0dfd)) (q (w 0x82c11549278c02 0x24ae26584389253 0x14e2496c59f0a6d 0x182411d492f8b3e) (w 0x24ce100823a9263 0x1aa249ac1c900fd 0x83c05146a98d56 0x24de05284228d57)))) (q (q (q (w 0x106c49cc6070a55 0x24f610886229277 0x10e249fc2110309 0x1914331494187fa) (w 0x251615289329287 0x10724a3c6530c45 0x252e24f89498162 0x1e424a6c6270c75)) (q (w 0x1e224a7c79905da 0x13f24a8c7850afa 0x16741bb495387a2 0x25562fe85f9075e) (w 0x255e2fe819b0bed 0x6124acc5f70b56 0x1614332495b8cb2 0x257e176841a92bb))) (q (q (w 0x199a4b0c3c309f9 0x258e322849d04f2 0x1a8436cc6d902f9 0x1a4b2c0070d3e) (w 0x107234fc6a10d3e 0x1274350c6630c06 0x25a61eb84fc92cf 0x25ae0e381bf05b9)) (q (w 0x25b610f860b0839 0x17e42fe838b0b55 0x25c6207865a92df 0x25ce3b482ed0edd) (w 0x1df24bac6df0e51 0x198a4bbc78505da 0x24fc12349798706 0x82c113497b82c2))))) (q (q (q (q (w 0x25fe0ac818492fb 0xb6a4c0c57d0cc5 0xe44188498383ea 0x4a4172853a930b) (w 0x2626302821c930f 0x9e44c5c2010439 0x263e1728422931b 0xd3a4c8c2ed0845)) (q (w 0x1804295499387a2 0x1bfe37f836e932b 0x199a4cbc2890309 0x266e20d89998c06) (w 0x26761768573069d 0x14e24cfc1810581 0x67411445a38b46 0x268e24f89529343))) (q (q (w 0x26961e883d70e75 0x107a4d3c5a10a71 0x181434249a985ca 0x1a6c34c80069357) (w 0x1a6e24f841c8d33 0x25024d6c49f09ed 0x31421f49af8996 0x26ce32289809363)) (q (w 0x13da4dac27f0cd1 0x194434749b78986 0x16f415089749373 0x26ee34086850376) (w 0x13da4dec201047d 0x123421449bf8226 0x12cc1bb49c1814a 0x103400749c38976)))) (q (q (q (w 0x10f4305823e938b 0x2726187853a938f 0x8744e5c6050ccd 0x273e142821c939b) (w 0x10ba4e8c1ff048d 0x132c27b49d3861e 0x275e0ae877a93ab 0x20a24d1c11d1345)) (q (w 0x276e05889d9893e 0x18fa4eec46b0c7d 0x11cc31f446188c2 0x2786239864093bf) (w 0x1d8a4f1c0b10439 0x25d42de49e5920e 0x27a6204844a93cf 0x27ae2c282830cc9))) (q (q (w 0x210e1b788430e1d 0x19400744d789ae 0x27be03880fa93db 0x1cda4f8c0c50879) (w 0x180c21c49f383b6 0x27de2be875893eb 0x1d8a4fcc3d10eb9 0xa3c4cb49fb8996)) (q (w 0x27f60ce8298932f 0x13da4ffc49d120d 0x1902500c4a50236 0x11c431f4a0388e2) (w 0x281e172842e940b 0x10aa504c27905a5 0x12ac4144a0b8812 0x17e2507c0b1141b))))))) (q (q (q (q (q (q (w 0x153a508c5fd0716 0x285621e8a138c0e 0xb8416f81e7132d 0x116e22d8894942f) (w 0x19bc30d8197044d 0x16bc34048958336 0x286e255841c9433 0x28760bf81810585)) (q (w 0x111a50fc5d10309 0x13642234a2189ba 0x10442264a23881e 0x107a512c63701b2) (w 0x3a513c2ed10ae 0x65c1174a2981b2 0x14042264a2b85c6 0x253c20f450188a2))) (q (q (w 0x28be28a8550945b 0x1914518c4ab0ccd 0x12402582489467 0x28de094822e946b) (w 0x176a51cc4c10a0d 0x16ec4494a3b8772 0x181c2a94a3d8b72 0x29062468506947f)) (q (w 0x3e2521c5190ab5 0x7c1154a458082 0xb82523c0bb01f6 0x18042a74a4983d2) (w 0x29361f285109497 0x15ec3374a4f8972 0x294e1f0850e94a3 0x29561f084dd0a1d)))) (q (q (q (w 0x158a52bc57d0cc9 0xa744014a59862e 0x29762be853294b7 0x297e07c801d01e9) (w 0x8ac114825913f9 0x29860df82e093fb 0x612531c61b0451 0xb8c15982b703e6)) (q (w 0x28fc21e4a6585be 0x29a618f843e94cf 0x29ae31882b90489 0x28da536c45313d1) (w 0x164c3374a6f814a 0x1efc2d787bc94e3 0x29d618f843c94e7 0x157a45cc1c11171))) (q (q (w 0x83445c4a778086 0x29e61718229045e 0x89a53dc0bf0855 0x18b42af4a7d8c3e) (w 0x2a061ea835694ff 0x29ea541c61f0455 0x7143474a858812 0x2a261c58510950f)) (q (w 0x1a545c3ef0bf9 0x136422446a98d52 0x2a3e26f8448951b 0x2a46133829d05bd) (w 0xb0a549c1650491 0xafc46042c384b2 0x2a560c182989183 0x8aa54bc4ab0cd1))))) (q (q (q (q (w 0x72c1224147828e 0x194415f868f1533 0x71c1244a9b8c62 0xb0c54ec20b0496) (w 0xcdc1b34a9f8496 0x26864d0822a9543 0x372551c4df1055 0x90a552c00b0012)) (q (w 0x17b2553c14b053a 0x99c51b4aa98b5e 0x2aae2d68696946f 0x17c2556c1bf0485) (w 0x23041254aaf87aa 0x2ace28a85529563 0x2a7c1144ab5863e 0x18c45584a9f8416))) (q (q (w 0x82c54d89209563 0x2ade4ad868e9537 0x10a255cc3ef06cd 0x130c2854abb896e) (w 0xa4c1458184957b 0x286e0588a1a957f 0x2b060bf81830535 0xb82561c5190ab1)) (q (w 0x10aa556c2b7155a 0x11b43204ac58042 0x2b1e19b8ab888db 0x256a564c27f0f19) (w 0x2b2e34a86910b96 0x1eca566c27f0fd9 0x24943774acf84fe 0x2b4617c892586de)))) (q (q (q (w 0xb8a569c57d0b06 0x14f256ac28f03e6 0x29e416f4ad78c2e 0x183c34a4a798522) (w 0xbb43f246938d26 0x83c06e46958f66 0x11449a4ad98416 0x113e22c844e926b)) (q (w 0x2a1256dc62b0c75 0x18541144a8588ae 0x236603088d895bb 0x225255ac5691569) (w 0x18d44bd4895852a 0xe9e26883a692f7 0x1a352c6a5000d 0x1a8c003469d8d3a))) (q (q (w 0x1a8e36a817c800f 0x5f236ac6d702f9 0x1bec1b7417d8db6 0x1b6e37e836e8daf) (w 0xdba37dc70106dd 0x1c141b746fd8e06 0x1c06385840686df 0x145a203c70d080d)) (q (w 0x1c5c28b47038e26 0x145e38a85168e0b 0x1ad2327c7310c9d 0x1cb435146b58e5a) (w 0x1b5e39686d68d47 0x1a72362c72f0d89 0x1cbc36a469d8e5e 0x1b6e39786da8dab)))))) (q (q (q (q (q (w 0x1b3a363c72b0d8d 0x1cac37746cf8e56 0x1bd639586f48ddf 0x1c0a380c72b0e01) (w 0x1c9400347038e56 0x5f6392817c800f 0x1ac237dc7250df5 0x1c4435946b18e22)) (q (w 0x1bc638886f08d67 0x1a9237bc7110ded 0x1c4437e46a58e22 0x1b2e37586ca8dfb) (w 0x90a369c6eb0da5 0xdcc40d46eb92f6 0x28610580a08e17 0x1c3640c85c906ed))) (q (q (w 0x14f6334857b0a79 0x10bc215848d0c3a 0x1c4e27083768e23 0x208c20585990e1a) (w 0x3a386c4b70852 0x10bc2068715860a 0x259238bc4b70852 0xda2392c2050406)) (q (w 0x157a395c3ef060e 0x1cbe0ae872d8c6a 0x17fc32a81ef052d 0x1cc62c986750cda) (w 0x14e410685970531 0x4fc541822f0456 0x16541f585f69037 0x1c4e26d871292f7)))) (q (q (q (w 0x169c56fc1a50ce1 0x2b8e0e081fc95c3 0x23640ba81970291 0xa641144ae582be) (w 0x2b9e30d86591342 0x2ba609f820f0455 0xb4a575c8c11141 0x2c420f4aed84ee)) (q (w 0x76c2be8aae95df 0x6341c1889295e3 0x17e2579c52d0a5e 0x73c1604af58b86) (w 0x2bde32889170d22 0x2be63b985af0ee1 0x2bee3f382ed0f69 0x3a57ec1db05a1))) (q (q (w 0x4f41154aff81a6 0x1dba581c20b1603 0x1fd2582c7730ae2 0x1e22583c7e70ae2) (w 0x1f9a584c7850ae2 0x1d42585c7b50aea 0x1eaa586c7590aea 0x1df2587c5710aee)) (q (w 0x1fca588c7850aea 0x1fa2589c7e50ae2 0x3a58ac5670ae2 0x2c664668b1782b6) (w 0x141a570cae10cd9 0x271441e4b1b87c2 0x109c1c88ae0938b 0x12dc4138651163b))))) (q (q (q (q (w 0x91415e88b8963f 0x170c40a817702ea 0x2aba15ec15d0c62 0x5742ad4aaf8aee) (w 0x2c8e15b82e09643 0x2c960e081cd0109 0x198a593c027044d 0xd5a594c52d0c02)) (q (w 0x4a42974b2b87a2 0x106c0528607045e 0x6842d34b2d8846 0x2cc646a821c965f) (w 0x19d4338819b1161 0x2cce32886909163 0x2cd60f881e70309 0xdba465c4c71195))) (q (q (w 0x113259bc3c9079e 0x1c35d4b398c32 0x1bf438e85909677 0x2cfe1c18422967b) (w 0x106a5a0c2090479 0x131c27b4b43891e 0x2d1e3178b32968b 0x2d263a682b90ec5)) (q (w 0xdda5a5c3950b4d 0x182c11e4b4d89c6 0x147e28f860c969f 0x2d125a8c6550ce1) (w 0xe4c03a4b458926 0x2d56198836096a7 0x20325abc3950ce1 0x12ec4334b59865a)))) (q (q (q (w 0x14542d7854e96b7 0x2d7e302823a96bb 0x295a5b0c3cf09f9 0x12745944b638c8a) (w 0x5f43734b658afa 0x29421442af855e 0x2da6324866696cf 0x18bc34b4b6b84e6)) (q (w 0x2dbe06d8a2896db 0x2dc60d781b10d05 0x2dce36b871b0b1d 0x2dc25bac18d06fe) (w 0x2d7e0d781ad16be 0xf661ec86d70e0d 0x1c1e3198333088d 0x2dde20484550895))) (q (q (w 0x9025bcc5c3122d 0x19a25bdc1af035a 0xbcc49d4b7d8316 0x9b45b44b7f8b12) (w 0xdec4ca86629703 0xe42a94b838b12 0x6c40d68a2e970b 0x2e2614888b4970f)) (q (w 0x17f25c2c0371709 0x14542954b8b8b86 0x2e3e1e286fe971b 0x2e461c083850a65) (w 0x1a125c9c6df0e3d 0x14aa5cac2a10c9a 0xccc2ac4b97870a 0xb325cdc5c31733)))))))) (q (q (q (q (q (q (q (w 0xe843404b9d84ce 0x19925cfc4cd09f6 0x18325d0c58b0316 0x1992290c65f0a42) (w 0xac0074ba3932a 0x162c4938ba0974b 0x2df60c68b7c9743 0x2e9e204845510bd)) (q (w 0x11225d4c6370495 0x1a0a5d5c3170986 0xe3c25f4bad8c9a 0x245a5d8c42b175f) (w 0x166c4394bb38b92 0x1c742c64bb5852a 0x2ee60ca8bb78dfa 0x156a5ddc5c30ab5))) (q (q (w 0xac25dec5c702c2 0x185c34b42b18dce 0x2efe46086908dcf 0x106a5e0c651176a) (w 0x245411e4bc387fe 0x2f164048aca922b 0x7cc0f48809156d 0x11542048706956f)) (q (w 0x2f1e18b84488e0f 0xdda5e4c33306cd 0xc4a5e5c3df07ce 0x2f36214842b071e) (w 0x19ba5e7c00b0172 0x171c2b04bd18caa 0x24842cd866e97a7 0xb941a94bd5830a)))) (q (q (q (w 0x10a446f842a97af 0x2f6630b855a91bf 0x2f6e26684c70df9 0x2f7626684c70dfd) (w 0x17c25a1c3ff1685 0x123427b4bdf8afa 0x2f8e24e84f697c3 0x6125f2c4a509ed)) (q (w 0x20225f3c1f303d2 0x186c1154be9976a 0x31418b845097d7 0x114430e855e97db) (w 0x2fc624e878c97df 0x2cb659682671335 0x2fce24e857d1275 0x20c25fac32d06ed))) (q (q (w 0x191c3314bf78812 0x2fee18a836497f3 0xa9448a4bfd916e 0x16c1f88366922b) (w 0xd9c45b83f880b7 0xd9c010835e97ff 0x300e18a835e9803 0x8a2602c0b90855)) (q (w 0x73c2ec4b27964e 0x30265a38917180f 0x28ba5abcb5710e5 0x16bc3ad4c0b8b5a) (w 0xcd406d8448981b 0x3046208800e981f 0x209a609c5c912b1 0x176a60ac5990976))))) (q (q (q (q (w 0xe8c27d4c178766 0x14aa60cc3c5069e 0xc4a60dc2e90b12 0x4a40b94c1d8722) (w 0xbe4378871c983f 0x65400c8c218b1a 0xbcc4034c23883a 0x13c0b94c258b12)) (q (w 0x30a60b38172984f 0x30ae151814d0475 0x153a616c14f047d 0x16fa617c3a1073a) (w 0x5541224c318e42 0x30d62bd86689867 0x4ca61bc4e3088d 0x18bc5cd4c398326))) (q (q (w 0x30ee13c86649737 0xdda61ec3b90685 0x310625a8c3f895e 0x11141a04c43884e) (w 0x1182622c049076e 0x1aec06544618c52 0xf4c27d4c47800e 0x312e08e89ac9893)) (q (w 0x90a626c2a50599 0x143a627c14b018a 0xedc1a34c5187ba 0x315655280c298a7) (w 0x315e03380bb01f5 0x28ae404828f1455 0x19c262cc6311371 0x12dc21744ff89fe)))) (q (q (q (w 0x31762c9866c98b7 0xa2c55f8be71645 0xbb45964a6594ca 0x2a4e31a8a92965b) (w 0x2ade31685c3156d 0xd0a62fc2ed06a5 0x112c22684dd0086 0x29de0208a7698c3)) (q (w 0x3da631c5950bfd 0x14aa632c2490082 0x35c2254c678af6 0xb742f9887298d3) (w 0x31ae4dc85cb157e 0x1132636c3d109f5 0x3a637c0d7119a 0xedc1a14c7180be))) (q (q (w 0x31d6226844b18e7 0x31de2d8831b0a9d 0xb7a63cc0c501ed 0x31f656a8c7b9012) (w 0x31fe07a803f01f5 0xbe2640ca830a75 0x1ff2641c6990dda 0x90c0a58a3f947e)) (q (w 0x3216534829d018a 0x321e18f856f1006 0x5162cb81450a71 0x2cb2644c5190a71) (w 0xff43fe4b2d8aea 0x323628c85369917 0x113254cc1cf1531 0x64c5b94c8f8812)))))) (q (q (q (q (q (w 0xe9e1d383ac96e7 0x18ea1d6c5b50632 0x109a648c593106a 0x2a644ad4c938812) (w 0x325646086930d22 0x109a64bc2ed0a5d 0x19d264cc4630606 0xfbc2ff4c9b896e)) (q (w 0x327e06d8c8e993b 0x2df613e8b7d05a5 0x328623b847d0839 0x10a2651c5190c45) (w 0x2e92652c4270052 0x329e1178229041e 0x12ac654c27f120d 0x32b62658c4a9957))) (q (q (w 0x141a657c4671079 0x1562658c3ef08b2 0x32ce31685cf065e 0x1a3265ac13f045d) (w 0x32e63168cb78b86 0x1a4a65dc6331731 0x32fe2e48cbd89c2 0x1132660c30706c1)) (q (w 0x1c407b4cc38c66 0x217e319885e998b 0x300a663c3030855 0x11642cc8c039802) (w 0x19ba64ecc9d07de 0x33262d086510526 0x1132665c6c70269 0x13a2666c44b076e)))) (q (q (q (w 0x333e225844d076e 0x3346214838f0855 0x5ca5d8cbb10851 0x33560948cd383a2) (w 0xb3266bc3391019 0x16b42a74cd984f2 0x337625a842e99b7 0x337e22380490895)) (q (w 0x14e219dc33b0891 0xc4429d4ce18b26 0x3396023844c99c7 0x339e2c985990625) (w 0x301e3468c070d21 0x1c4243cc4cb10f1 0x86c10e8129014a 0x33a6052821c8e23))) (q (q (w 0x872675c05d02ed 0x11545ad4ced84ee 0xf7c1b44cef8812 0x33ce30c867099e3) (w 0x33d6307861919bd 0x142a544ca890ce9 0x8044e74cf7824a 0xf9417f8360939f)) (q (w 0x33ee2d7887099f3 0x28a67ec1f70bfd 0x34405a820f0822 0x113c43a83768147) (w 0x5c40e382e090eb 0x340608c82d299ff 0x17ea5e8c59317a1 0x35419d4d038382))))) (q (q (q (q (w 0x1caa682c4dd0677 0x33e443a472b80ce 0x21d602f80d5066a 0x331a0d3c1a70b51) (w 0x146429d4cf9881a 0x233e26c88ce9a0f 0x122a684c2a50595 0x1a4a685c4db0cae)) (q (w 0xd9a686c3b10766 0x18643364d0f80e2 0xe1c1c584271a23 0x18cc19985609a27) (w 0x345e092850e9a2b 0x8f24aec27d12b9 0x17ba68cc201054a 0x16a21eac1db07aa))) (q (q (w 0x103c66f4d1b834a 0x347e208885e9a3b 0x17e2690c3df0bf9 0x4a429f4d238766) (w 0x349e2e685f89a4b 0xb32694c32f06cd 0x2f44824d2b823a 0x34b61a18446920b)) (q (w 0x334425f83750906 0x34c668685fa9a5f 0x106a699c15f02e9 0x115c44f4d35893a) (w 0xc0c649489f817e 0x34de207844a9927 0x187429b4d398986 0x34f61f783689a77)))) (q (q (q (w 0x33e269fc15d02e9 0x17c07c4cf9816e 0x34c6324d4181a6 0x350e0db85be98cb) (w 0x90a6a2c14b0aa5 0x1c41b44d478572 0x352e25b84269a93 0x9226a6c4b7104d)) (q (w 0x2fc1154d4f82ba 0x8401480f69aa3 0x1040218c6e9aa7 0xdcc2744d558c6e) (w 0x356631589dc9aaf 0x8724f4c63713d1 0x2d41154d5b83fe 0x1c407c4d5d827e))) (q (q (w 0x5e26b0c46f1abf 0x13845d94d638332 0x24a609f89289767 0x304e1b883e11825) (w 0x30426b2c821047d 0x18cc224844b067e 0xa7c04789649acf 0x35a611d8c2b047e)) (q (w 0x89a6b5c1c50bb5 0x21fa6b6c13f041a 0x7940bb487f83c2 0x18d41224d6f82b2) (w 0x35ce31389de9ae3 0xc526bac3fd0879 0x15626bbc029084a 0x18cc1a04d798c5a))))))) (q (q (q (q (q (q (w 0xdba6bdc55b0aba 0x2e9a6bec38508ee 0x18d449e4ba78c66 0xaa41558892927b) (w 0x154c0db81509aff 0x14643974d818a9e 0x36162be852a9b07 0x1cca63bc56d18ed)) (q (w 0x2cc3544d87823e 0x12744cd4d898156 0x103405c86aa9b17 0x12c420788ce8d57) (w 0xf741f28376919f 0x15bc2bb87e89b1b 0x31664608c589b1f 0x6126c8c8210479))) (q (q (w 0x19c433681a504b2 0x9c00e816e9b27 0x1c96392821c9b2b 0x30de317840f186d) (w 0x199a6cbc64511fd 0x11a407d4d998506 0x6c6234d9b80e2 0x8741118201040a)) (q (w 0x11742244d9d8832 0x332c36c4d9f81ae 0x86c0c986689997 0xec21e4da18506) (w 0xca26d1c0c9047e 0x132c4764da5873a 0xadc6194da7854a 0x36a624689069867)))) (q (q (q (w 0x225a580c0c11601 0x11545fb489781b6 0x36ae26f8d9e97ef 0xb326d6c0bb1605) (w 0x15f45944daf84fe 0x36ce15b88be9b63 0x290a418c4691061 0x1bd43914a4382c2)) (q (w 0x218e431843a9b6b 0x227a6dbcd5501f1 0x18841154db9896e 0x12e42d3866e9b77) (w 0x102422a8cc69b7b 0x370631689b89b7f 0x99c3394dc38b86 0xb4c246857b1b8b))) (q (q (w 0xf5c08f84fd0be2 0x14645cc4dc783b6 0x37261c1834e9733 0x372e2d684c30d25) (w 0x35426e6c12505c1 0x1a026e7c9dd0c2a 0x13f26e8c6450996 0x5645e94dd387a6)) (q (w 0x3756062845097a7 0x35b26ebc5c312dd 0x20245244dd98512 0x292663e8ad5132e) (w 0xd022dfc9110b7d 0x3c256ac55b0772 0x2b543974c7d80ba 0x119623286409bb7))))) (q (q (q (q (w 0x157a690c5c91a41 0x5e26eec15f066e 0xe2c29b4ddf8272 0x378e10882449bc3) (w 0x11d24f7c46f13dd 0x379607a80f100e2 0x24aa5b0c49b16c1 0x4841704de7862e)) (q (w 0x37ae2e58abe9bd3 0x2aea079c07101e5 0x33ce23384b719e6 0x24aa6f6c3b10a21) (w 0x2e7e5cf839d0c06 0x13ea521c6351485 0xae44dc4def8786 0x19407d4df18c62))) (q (q (w 0x347e0688d1e9be7 0x17e42ff83b30bb9 0x37de01583109beb 0x37e62cc83eb0bfd) (w 0x2a2242fc45f10bd 0xfcc2874a898972 0x114c55d4dfb8246 0xe640d34dfd8812)) (q (w 0xe661c78d76834f 0x33e2649c4551925 0x117c68f4cf988d2 0x2ace2b38ab29a3f) (w 0x344a6bbc567145d 0x18dc64f4d138712 0x1cae237872a993f 0x1c2a44bc637112d)))) (q (q (q (w 0x118c38b470b8966 0x2d762b28b5c8e2f 0x2b9a578c57315e1 0x129c6124ae78ca2) (w 0x31be31b8c6e984b 0x21d25abc65116ad 0x24572487588be 0x2f063188bc095cb)) (q (w 0x33fa604c62f1811 0x15c46c24cff83c2 0x2e860c48ba09b0b 0x32521d6c4d10759) (w 0x18b43484c958c62 0x157430885609bff 0x15861078d5c8abb 0x2b925e7c40d179d))) (q (q (w 0x129c5bf4ae580c2 0x2e0e1be8b8296ff 0x2ff21d6c3c70759 0x1d0a6aec3650052) (w 0xdba700c7410ace 0x1832701c48f0936 0x31c11a86a90e0a 0x10ec4018321063e)) (q (w 0xff417682ef0872 0x87a702c3fd0836 0xe4433a4e078262 0x382e1c78df69c13) (w 0x164c64885370a72 0x6bc49885509923 0x17400749318362 0x383e18f854e9c1b)))))) (q (q (q (q (q (w 0xa5433a4e118a2a 0x12e41bb4e138b36 0x141a70bc4b11c2b 0x54270cc3ef08c6) (w 0x56c0ba4e1b8066 0x240614e1d80ba 0x1c3c26a4e1f801a 0x15fc29544d58db6)) (q (w 0x10a2387c60705d2 0xd6644c842d06b2 0x3886317840f08a1 0x8260638209047d) (w 0x25e625389790835 0xd52711c1b70b81 0x389618c8941073e 0x389e06880b501e9))) (q (q (w 0x38a6233812501f5 0x5bc4cb81591a5d 0x329407b82d9154a 0x1854032800901f6) (w 0x4f411782910416 0x2c043108831017e 0x34be18f834e9063 0x8bc03282d902f1)) (q (w 0x13f2715c0bf027a 0x12941e98e2d8236 0x38c60e5816e9c5f 0x3c4580820b1549) (w 0x19441884571c56 0x11c0ba4831817e 0x38ae115820f001e 0x1d52719c3130859)))) (q (q (q (w 0x12943344e3593f6 0x1d742528db09c6f 0x15d43d74db18eb2 0x36c471ccb0f0fc2) (w 0x27926d8c75f0ec2 0x1d8413384a51492 0x2fc71581291b62 0xa4423584691062)) (q (w 0x5ba6d8c0e901ce 0x4fc007804710fe 0x20c40748db10ac2 0x55c4cb40e98512) (w 0x17407882d902de 0x2fc2b0813f001e 0x33aa6d8c0e91062 0x1d72715c00f02ae))) (q (q (w 0x38ac4cb4e3b98da 0x38ae144883110fe 0x40c1b984871c65 0x2fc715840d0d56) (w 0x3a414484691062 0x33ac00740e99b62 0x2fc114820f090f 0x55c0074ceb83c2)) (q (w 0x33ac05f8229041e 0x8340c280e91062 0x3a411781370452 0x5ba074c757017e) (w 0x249c52b4ceb82ae 0x121e4188486924f 0x36c616c816d01f5 0x5dc2438071179d))))) (q (q (q (q (w 0x2fc0748db1027e 0xdd41a38bfe890f 0x72c0ac8bb112de 0x6142068bcf01a2) (w 0x33ac0c24db1801e 0x83c007805d10fe 0x8bc115828f0512 0x36c2675c831017e)) (q (w 0x4fc41882910512 0x3ec0908169026e 0x33ac0b580f7008e 0x2b626d8c0e9017e) (w 0x36c41148ca7150a 0x2fc0b580f7008e 0x28256ccceb01d2 0x3c02e80f701aa))) (q (q (w 0x20c4114820f01d2 0x1a4471a40a1817e 0x3a630c86130986 0x33ac56c84870141) (w 0x121e08d87328143 0x20c61eb83d30f5d 0x17ba56ccded0a15 0x352a653c1ad036e)) (q (w 0x136c1bb4ceb88a6 0x29ae0ae8a6a9b63 0x17ac2f7818d1679 0x101e23e8406967b) (w 0x8f411d80370199 0x2e45748bce819b 0x11c025844888fb 0xfc02184489bdb)))) (q (q (q (w 0x18cc1998a229c57 0x192c26786809447 0x38f640f86829c67 0x224a71fc6f90651) (w 0x19b2720c4cf09a2 0xdf427b45a18b42 0x56c0bb4e4389f6 0x16e43f44e4580ba)) (q (w 0x31421d4e478b6a 0x1a9436881529c93 0x1e142b387869c97 0x393e24184e89c9b) (w 0xf661ec81d71125 0x1e9a728c4fb1c86 0x14645904e5387a2 0x395603881789643))) (q (q (w 0x54272bc06b01f1 0x1a1a72cc6d90d9e 0xf442f74e5b89a2 0x397e26586869cbb) (w 0x3c730c05d01f1 0x145464b4e6391f2 0x189431387ee9ccb 0x16641f385f69ccf)) (q (w 0x39ae08e8be49cd3 0x2fa61488be90755 0x2b42736c48306ed 0x3642254e6f87a2) (w 0x3822738c4110c6e 0x194c25e4e09871e 0x26e2739c66f0cea 0x1a40074deb9bd6))))))))) (q (q (q (q (q (q (q (q (w 0x5dc00f81709ceb 0x39e630d866c9cef 0x39ee092845d0a21 0x214a73ec97f0ab9) (w 0x39fe06a8ded1c56 0x188430980d7048d 0x27a606b89e89d03 0x86c10e80171021)) (q (w 0x2cd403980849d07 0xe7c2f54e8580c6 0x14ca743c5b50d02 0xbb42ba841f0432) (w 0x134418c84389d13 0x5fc0c182969d17 0x3a3e096821a9d1b 0x3a4626484c50dfd))) (q (q (w 0x24fa749c1b10b79 0x3a561218aeb02aa 0x3a5e25580b11399 0x278a74cc8c10d2d) (w 0xb9c48c4e9b84ee 0x106c05780a91d3b 0xc8418c83fd141a 0x353e31a8d4e9d3f)) (q (w 0xc1405e8469085d 0x185c30f82649d43 0x3a8e0ae856284cb 0x200a752c6351641) (w 0x10c1a04ea79c6a 0x1bfc37a83289d53 0x3aae06b82488deb 0x381632284cb1c09)))) (q (q (q (w 0x26607c809901f5 0x224a5e3cbc70aa9 0x2f47144ead8b0a 0x3ac605e80fa9d5f) (w 0x1a3a759c0bf13dd 0x1aa471f4eb58c5a 0x93418b89b09c7f 0x3ade063843a9363)) (q (w 0x3a75cc48d09f9 0x11c5224ebb816e 0x34405b80f6948b 0x3afe06b80f89d7b) (w 0x26e014809b001d 0x33aa760c9ab0475 0x10246524ceb8812 0x23342254ec3896e))) (q (q (w 0x3b1e02483469d8b 0x14b2764c0170265 0x90a765c18f032a 0x9d436f4ecd81ae) (w 0x202c3fe4ecf84d2 0x28fe18f8a3e9da3 0x299e19380c914cd 0x3b4e32384950cc5)) (q (w 0x339276ac615044d 0x12c1a14ce58096 0x3b662d988929daf 0x21a276dc6450cc9) (w 0xa9467d4edd85da 0x1ff43038e0e99f7 0xf4426584f49dbf 0x188458083129dc3))))) (q (q (q (q (w 0x3b9602c80f89dc7 0x2cb2773c2ed083d 0x132c6434ee9893a 0x35de0a58d76990f) (w 0x30e62978c390a55 0x2f0a775c2030435 0x10e2776c2ed092a 0x3bbe18f8403099e)) (q (w 0xf2c1748b9709f9 0x3bc61508bac972f 0x198a779c1b70dbd 0x199277ac64708ee) (w 0x224a77bc64904e2 0x1241a0418b8316 0x3bee0ec82ca9df3 0x17bc77ec18d0bd5))) (q (q (w 0x3c0617288689dff 0x1b32781c49b09f9 0xa741664f058daa 0x198c1be85ea9e0f) (w 0xe8c1a74f098b06 0x3c140a94f0b873e 0xa9c15086dc9e0b 0x292e52588169e1b)) (q (w 0x1542787c3fd12f1 0x16bc50c8f118c02 0x3c56064869e9e27 0x3da533c14f14cd) (w 0x2cec0664f17817a 0x2f5e0278bd69677 0xd8278cc45f1989 0x117c6af4f1b8786)))) (q (q (q (w 0x215e17688569e3b 0x3c7e74d860b1295 0x1b6a790c0b30d3d 0xe7c2f74f23892e) (w 0x4341654f258752 0x9fc5184f2785a2 0x3ca606486a89463 0x2182795c47b0c19)) (q (w 0x134421c8f2d874a 0x2de631a8b789e5f 0x199a798cda50871 0x1bfa799c4950c8e) (w 0x390c27b839d091e 0x3cd61fe84fb0872 0x1a0a79bc6490cc9 0x6ec1564f39854a))) (q (q (w 0x9d409682229e77 0x3cfe1f7835e9e7b 0x15727a0c5930bfd 0x9b479b48e391c6) (w 0xbbc18c89189e87 0x3d1e14882e29e8b 0x2b4435f80030195 0x1afe24783811c06)) (q (w 0x380e7898aa71165 0x6120b2c1650abd 0x91c7a4c2b3056e 0x125c25489189e97) (w 0x82c4694f4d815e 0x3d463c687fb1e9f 0x17aa7a9c1230e65 0xdba7aac39d074a)))))) (q (q (q (q (q (w 0x4947a34f5785ce 0xe94325836e9eb3 0x1a1a7adc6870d0a 0x2bc6234f5d8b6e) (w 0x1a127b0c08f1ebf 0x1e227b1c64d04a2 0x3d963c78977107e 0x3d9e2e185191af1)) (q (w 0x1bfa7b4c6fd0a2d 0x14fa7b5c4a7092a 0x9c47754f6d8b26 0x107c1c08c829edf) (w 0x94c3274f71883a 0x3d5c20d425388f6 0x3d5e1c1866888f7 0x3dce3b0883f0eb9))) (q (q (w 0x1dca74fc6471d3d 0x1de43b78777107e 0xbe61aa82f89eeb 0x3dde17383211e89) (w 0x2de63a68b790eb5 0x3de631882b91665 0x25a6e2cdc50439 0x31c21e4097818e)) (q (w 0x3ad62e18eb49ef7 0x2eee31685191775 0x3df631882b90d21 0x1aec1d180cb0879) (w 0xff46c4800706de 0x2ac2003c0ab0166 0x82c0a389a111f2 0x1ddc3f2878d0ff6)))) (q (q (q (w 0x3e0630b85369eff 0x2d027a6c0a91e99 0x441ab4b41818e 0x1e8c0928a789f07) (w 0x28ac16f4a798fba 0x43c1664f85824a 0x29e43bc4f878226 0x3e26103860c94f3)) (q (w 0x4741b7837b09f9 0x311a7c5c0190d52 0x7144cb4f8d811e 0x3e160928f8505c2) (w 0x1a4a7c4c6491f11 0x29d2515ca2b1f0a 0xa8c36e4f85818a 0x2ca451b86689f1f))) (q (q (w 0x147e32f851e946f 0x135232fca991d31 0x3d3420f4a999afe 0xfbc1f285a69653) (w 0x194442585070cda 0x212c3188bbe9d33 0x63c099484b8ca2 0x2d962be8b650cd2)) (q (w 0x2bc05483270d3d 0x2dfc20e86ff087a 0x302c3ad4b7f87fa 0x239c6eb814b12de) (w 0x7dc3a8807111f6 0x1d8428e8ee90eba 0x1b1c5b28760977f 0x106c17b82f31d22))))) (q (q (q (q (w 0x2d9610b83fd177e 0x2efe4228a490eb9 0x1d8451bc57d146d 0x2944144bbf977e) (w 0x2d965b28bbf1817 0x1d2a5dfc2011b45 0x20a45b28dd78162 0x2efc6c44b658e9e)) (q (w 0x2d965b287629f23 0xb84171828f1011 0x7ac4cb8c7a9f27 0x34f27c9cf9303c2) (w 0xc5c4f84f9580e2 0x11bc0388ab901ee 0x13f45b08e6e93e3 0x320609f8c809cdf))) (q (q (w 0x3e5e69a82e50eb2 0x8ac14786151789 0x20227ccc13f196a 0x3e6e16f82e303d6) (w 0x3e7609d85970a71 0x3e5e1fe8f970ec1 0x29240928f990fa5 0x39bc08b8f929f33)) (q (w 0x1324262841b0032 0x4945154e6f87fa 0x106c172853c9457 0x4fc65a8a8304ce) (w 0xff473787d30fb6 0x28ae26180a51456 0x28ac3ae8f971f31 0x2d946eb80a50986)))) (q (q (q (w 0x4ec2cb853e9457 0x2a0c133853c96cb 0xd5229ec13f196a 0x28ac3b14e6f8062) (w 0x23045654a2b9052 0x28ac3a74f978c62 0x22b4106887e9457 0x22b6148822f0452)) (q (w 0xb827ccc28b10fd 0xa4c145880910fe 0x239c2d34f9f9f36 0x3e6c1ca80eb17d2) (w 0xa4442488ad10e6 0x239e4628f9e8b4f 0x20a27d0cc0b1159 0x3e843a58fa38162))) (q (q (w 0x21fc4554fa19456 0xa442d38dd91992 0x22ae09d81788b4f 0x3e9605280b114f1) (w 0x22c46ec86551b79 0x220c0f0889510fe 0x21fa6dec2911e8e 0x3d1e17182df0566)) (q (w 0xa2c55f887f1645 0x3e9420e4b239e8e 0x28ac1fe8fa113f6 0x2a6c45a4a2b8e9e) (w 0x18541068af69f43 0x3e9e7d082291f4b 0x2dea7c8c3fd1f21 0x2d04168869f0192))))))) (q (q (q (q (q (q (w 0x2df436e4b7b8546 0x3eae5bd8fa99702 0x4d27d6cb851b01 0x36843638faf8a52) (w 0xe0c3028e910436 0x3ec613c86690cce 0x3ea416981af0599 0x3ece13c86689f53)) (q (w 0x207a7dac7650f1a 0x3ede78786690592 0x106c00c8fab0ec1 0x1d3408e882907fa) (w 0x13142648e910dfa 0x14f43c24fab9456 0xe0c7db453d8f1a 0x1f927dbc3fd0836))) (q (q (w 0x14f47db8fb99902 0x13f408b8de5018a 0x10547d582f306f6 0x29427686390862) (w 0x28ac20d82e51052 0x4dc4724fab87fa 0x1d443ae8071192a 0x1d843ac895f146e)) (q (w 0xff47d5820b1252 0x325641480a50986 0x1d827d5c6050435 0x6464a874b1f62) (w 0x28ac41483fd0836 0x1e2264ac4311c6a 0x147451b897713e2 0x20a405287830a7a)))) (q (q (q (w 0x14f61fe841b05ca 0x38944f7806b0e75 0x45c02a8de501e2 0x1a943568fa90232) (w 0x23c064827f0d32 0x10541d1843d018a 0x6405286390862 0x1ab641483fd0836)) (q (w 0x1ab426a827f1e65 0x1d8464a8a2b0a7a 0x106c1c189b48a7b 0xb940528fb907fa) (w 0x14f41fe841b05e6 0x1e1229ec8291456 0x86c09485290a7e 0x9e42bd86670c0a))) (q (q (w 0x106c17287651f6a 0x1ab61fe8a2b0a7a 0x368410d85291d05 0x2efc1008fb304f2) (w 0xff420d841d0156 0x28ac29e86ad0e96 0x1cee23780f28d5b 0x86c74181890595)) (q (w 0x3ea62a58152936b 0x3ec613482750db9 0x107435680b10eed 0x1f5229ec3fd0a7a) (w 0x1f5c03882bd16fe 0x1ab61fe895f0f52 0x11bc7dac07106c9 0xff420d82e51f6f))))) (q (q (q (q (w 0x2b9c65b87ac9f73 0x1ab47dc87af16fe 0x130c18b83a3086e 0xff44af8c95058e) (w 0x28ac41480a5146e 0x1fa2356c53d0c62 0x2acc3ea87ad13e2 0x3146a788d30296)) (q (w 0x82c64a86ad087a 0x14f451b83fd12be 0x1fd2356c829014a 0x1ab43ee87b513e2) (w 0x32541fe895f146e 0x24a43ac8829014a 0x1ab629e8829014a 0x11fc33382670451))) (q (q (w 0x29429e820b0d5a 0x3eac333447f9052 0x9e4469c5290d5b 0x9fc4804ae79f66) (w 0x1db44b989f10ee6 0x2406573851d07fa 0xbe24b9c47f0e95 0x10f436480310de2)) (q (w 0x86c1d1839f026a 0x1c30284d51b42 0x9e41c186671e66 0x11fc48089731f66) (w 0x20a4052841b0032 0x8c464a8a2b07fa 0x2ae2003c7610a7a 0xdda17cc46f00e2)))) (q (q (q (w 0x2bcc169447f8b3e 0x8a411582670252 0x368c0ff8609040e 0x4740548b7b1f16) (w 0x13244148019014a 0x106c1798e91098a 0x14f63a683fd1456 0x2b44378c3210879)) (q (w 0x13f47c5837b0192 0x1e12480c11d0152 0x14f448082e51902 0x20a4052841b0032) (w 0x28ac1fe84c9098a 0x27bc28283608a7b 0x21bc3a88e9900e2 0xc5c052851d0eae))) (q (q (w 0x21bc66287509203 0x24044b9c43d018a 0x130c3b180a507fa 0xbb4172853d000e) (w 0x24062378f948a7b 0x14ba29ec53d1051 0x14f420d49f18a2a 0x3e94115453d87fa)) (q (w 0x55c0ba4ae7827e 0xb1c573875895e7 0x107405284c30ec6 0x1c51583fd0a7a) (w 0x1944318865e8a7b 0x26844908e350cbf 0x10c441480a50452 0x3e82515c20b0986)))))) (q (q (q (q (q (w 0x21b46624ae79816 0x1f9c20d895f15f6 0x23f460583fd1252 0x8c45158dad15ce) (w 0x1d62003c0070a7a 0x375c20e453d85e6 0x1a4a003c3fd000e 0x15ec6c985eb0b5a)) (q (w 0x14343368e8d0786 0x1bc2515c6511076 0x2de43ae46f18192 0x2bee424874e95cf) (w 0x1d425bcc49f000d 0x27bc078804f1c4a 0x8e457e8f7296f7 0x1d6c41b85550eb2))) (q (q (w 0xa3457b862d087a 0x3d4c3b0874f1076 0x2dfe1fe8117024a 0x2bee57d8f930f41) (w 0xe8c21e80c516f5 0x184c6854b7b87fa 0xa3407f8af706ee 0x19b4338850d0716)) (q (w 0x2dec05a87610ca2 0x1d5c5bf8afb058e 0x13541cd83a30752 0x130c3a684ab0952) (w 0x2de40038477091a 0x2dee0fc817695f7 0x341a5bfc26d0599 0x2de43ab4c0b827e)))) (q (q (q (w 0x52c2aa875a992b 0x35d406282491a9e 0x11dc26a83a30752 0x82c3188007094e) (w 0x375e0628d74996f 0x2de657d8b79196d 0x3da425c84b0ec1 0x212a65bc07108de)) (q (w 0x130c003848d16f2 0x364a425c74b15f6 0x34c45442bf857e 0x7940f781849153) (w 0x1d3c7be874c95f7 0x38963b08b798ca2 0x357e4358d5f0f21 0x1c25584c31c49))) (q (q (w 0xa7457e8ae69c4b 0xe8c1d48b330a9e 0x1d8426a8f530c62 0x45c27684c30e9a) (w 0x11dc7128e9b0c12 0x12a4255884b192a 0x3e7c3c64ae7800e 0x28ac7b24e998ef6)) (q (w 0xb1c3c6850b08de 0x3146a7875a9457 0xe8c1d4843d0a9e 0x7fc3048a2b09aa) (w 0x2b9c7128aef1d36 0x130c1fe84ab0952 0x85c0038477091a 0x28ae64a84ed1096))))) (q (q (q (q (w 0x4d2573cfa90c19 0x193c361860d0a46 0xa0404b86a90d32 0x107c00d826f0216) (w 0x2c42558881043a 0x212c5158bbf0402 0x1e003847707fa 0x1d8a04bc13f12f9)) (q (w 0x73403e4007800e 0x42e1b0804d07ba 0x1d3a327c0c51009 0x2cc7c6484b9f3e) (w 0xedc1dc868c9457 0x45c6f24c95868e 0x105441480a509ee 0x389627686390862))) (q (q (w 0x2ccc4dc83bb09cd 0x3a564608e949ecb 0x127c40280c51c49 0x148c129860c9c4b) (w 0x1c71242538d52 0x17fc0e289209ee7 0x16641f38e690cde 0x2bec2e585fa9cd3)) (q (w 0x94a7bec28d1242 0x107c10f821d1c0e 0x3e2e24e876084a7 0x10e47c6c0391455) (w 0x1db449487d29f2b 0x1d3c4228f929f53 0x3a7c3b44fb99ee6 0x2944f786670872)))) (q (q (q (w 0x99c25583fd1052 0x1db447387771f36 0x1c7dc88c50ece 0x3d8420e48c59ee6) (w 0x6b411d48e787fa 0x1b6447382a31e4e 0x191c7a28c830b16 0x19a433383830c0a)) (q (w 0x23c057827f0d3e 0xe420e841b1702 0x239e40283fd0872 0x239a442c1d11109) (w 0x257c3ac48e78956 0xff46408e9f8ea2 0x106c05282e5196e 0x1d5c40280c5083a))) (q (q (w 0x1d2c0038f7307fa 0x57455a87ec9e4f 0x3dfc7a887b30296 0x3e843a64f618f1a) (w 0x20140628cb71ec2 0x3dcc46288e70eae 0x2c5c7a84f61800e 0xc5c21c4f518f1a)) (q (w 0x5bc0e1804d1eff 0x2484007805d02ae 0x2ec7a8883b044a 0x20140628f61016a) (w 0x239c793848d07fa 0x2ca2026c007118a 0x12a424b83191e8a 0x70e1fe8cb70ea2)))))))) (q (q (q (q (q (q (q (w 0x8963a884971eed 0x892462ccd30be1 0x29420f82e51f6e 0x32421c83170386) (w 0x13440280c5018e 0x1c7b983fd0eae 0x3ddc594404d9e4e 0x70e24b83fd0632)) (q (w 0x1d5a026c04d0e95 0x9d474742259ee6 0x2ca6507804c91cf 0x1a5634a8d830fd9) (w 0x132669c2131a9d 0x7ac1704f278162 0x26a41b24f458572 0x23727a8c46f00e2))) (q (q (w 0x3d4464a89d7057a 0x10540388cb71c3e 0x18c409183fd0862 0x237632881250ef6) (w 0x1074516848d0b41 0x193c74a88dd0b43 0x4943bd87a10ca2 0xd242d048dd87fa)) (q (w 0x3d143d08d5f0ca2 0x3a6440280c51d2a 0x20422d0c3fd11ba 0x107c00d818f04a6) (w 0x31c440821d083a 0x16841008bbf100a 0x1c1fe8f271652 0x89402682171ee6)))) (q (q (q (w 0x170c0f785f8844b 0xe413b8d9c84a7 0xff420f841d0b43 0x23766b087b29023) (w 0x10e234ac6950f19 0x3c9c00388051022 0x1d8c026822507fa 0x3d1c5568abe800f)) (q (w 0x8961058d4e809b 0x204615181d505a1 0x28b66a7861f0e5d 0x54a556c1db15d9) (w 0x8245a08b298366 0x32566de87608413 0xaac5734e998eae 0x2b9e11e823f0cfa))) (q (q (w 0x147c30685470a2d 0x1a047b18f3704aa 0x151c37a451f8c8a 0x3cea2a3cf770c1a) (w 0x1a041d286fd0dd2 0x151a793c3fd0872 0x147c79380c7046a 0x1a0401c83a50dfa)) (q (w 0x129c24a841f0872 0x19144018829100a 0x3c4a11ac00707fa 0x298c44e45478296) (w 0x2bec0bb4a638522 0x27bc2558e9e9e27 0x21141fe8cb50eae 0x3c9e1338a329d3f))))) (q (q (q (q (w 0x3a7e00384cb1d3e 0x1c26588451d31 0x1aa423d4e999d3e 0x29474c447b9e9a) (w 0x21fc0bc4e99941a 0x1d5a74fc13f1bb2 0x325279bc0070996 0x3a6400384cb108a)) (q (w 0x2a423d4e999e6e 0x3a643a7447b815e 0x38944224e998e96 0x3cee0ad88fa9e6f) (w 0xb6a79bce991e6d 0x3c4793822f02da 0x200c402829d018a 0x5b674c8f37000e))) (q (q (w 0x10c420a864f1bc9 0x3cdc0b68c950c72 0x38943ab416d9d32 0xc7c06386948c9f) (w 0x3e423787b31eee 0x314007849700ba 0x20a420f8439062e 0x193c6de83fd100a)) (q (w 0x55c02e816e8c9f 0x2ec11a864e992b 0x3cdc0b680a5016a 0x5b63a5874f1d32) (w 0x106a11ac46f1a81 0x1bdc17a83290386 0x1b3436886db0d3a 0x15340db803b02a6)))) (q (q (q (w 0xff421e8e3d0482 0x107c00883528387 0xbbc74e424185de 0x107c1e68f828c9f) (w 0x1ca417a83290b7a 0x1b4c36d869d0dee 0x6dc0a986cd0da2 0x3b0432583a50a9a)) (q (w 0xa9443b80c70d0e 0x20141fe84390072 0x24a43ac42f5800e 0x134426781c290ef) (w 0x70e00382a51682 0x1a0a712c0a51419 0x23dc1124e998b6e 0xc41a948f78eb6))) (q (q (w 0x23da74ec321087a 0x2c0c4b9802f064e 0x3d3474e874d064f 0x134426583fd0832) (w 0x21dc3a648f7800e 0x23dc20d887785da 0x14f41b7497387fa 0xff449483270d52)) (q (w 0x6405489730e9a 0x132c1fe88f70836 0xc9e00384d1099e 0x1d5c3a888f9196d) (w 0x21dc3a6853d9606 0x132c1fe8327083e 0x7040b74327800e 0x174454815b1242)))))) (q (q (q (q (q (w 0x1d64007813f012e 0x23de05d80b50ec2 0x155440b82a702a1 0xc7c6c085af0c02) (w 0x3db43c48d330f0e 0x3c09f802f00ba 0xbb447b89770f1a 0xb9405d80b50692)) (q (w 0x23de1fe80a5083e 0x2aa45ae827b0b21 0x76c3ad8317059e 0x1d7414e82250216) (w 0x34c08b81231ea6 0x350448088a902b6 0x1d44437800f00e2 0x23dc3a6810b8eae))) (q (q (w 0x1bf4368871d141a 0x20a420f82e50702 0xc9c05280b50176 0x133c265816d07fa) (w 0x107a193c00709a2 0x2d041fe864f08f6 0x3240b68007054a 0x1eac65b87d288f7)) (q (w 0xbcc640cc8112e7 0xdbc7a6841b05ca 0x3141fe80af0d52 0xbdc6404d818192) (w 0xb941c0836f0d52 0xff46c08829083e 0x3141528b410996 0x5b40e1847b0192)))) (q (q (q (w 0x1c26784d1064e 0x45c57e8f5285ef 0x1c407c8c818eba 0x1d5c3a8886f1202) (w 0xbdc052841f05ca 0xa940e180c508f6 0x132c26784d1064e 0x70e003816d07fa)) (q (w 0x23c21c80391ebd 0xbde0e183fd100a 0x107a193cfa90f05 0x11ee1fe82f710ee) (w 0x283447b8f230d99 0x107c41483811d16 0x11ec00383fd014a 0x32dc3be447b82da))) (q (q (w 0xc9e4b983271252 0x14f43c18cb712ed 0xc9e06283270a3a 0x28f47288ecb059d) (w 0xb3e28a86870b76 0xa9c33d8151145d 0x14f445982ce8a7b 0x1afc04985150c1a)) (q (w 0x1bd424783810196 0x3cd41ce86b90d9e 0x123c6f2811709f6 0x107c1c0832709da) (w 0x10c420a82f71052 0xe40628b950c72 0x70c40283fd0872 0xb3e23d800702da))))) (q (q (q (q (w 0x1c6c3ad83250dad 0x125c3a682250216 0x10e406280070956 0xe04172880507fa) (w 0x2ec414841f195a 0x11ec16780a5016a 0x1c0b683fd0386 0x1d2c0b681c305ea)) (q (w 0x360c51d8b208217 0xff4577416d8c6a 0x84478941c38216 0x28b46a7835d059f) (w 0x64c10d42f582ba 0x1a0c74982ca85ef 0xd542f683da864f 0xb2c01881190cfe))) (q (q (w 0x6240c8843d022a 0x193c7bb80fd0326 0x88c1028203026a 0x42c1fe82771d36) (w 0x1b6c38484190996 0xdbc36586fb0d82 0x1c26884cf0702 0x1d6a07ec2ed05de)) (q (w 0x29d418b81159b06 0x211402680c5087a 0xbb407e87590e9e 0x12ac3b084cb07fa) (w 0x2dc416540fd800e 0x3cf47868e410323 0x1814101801b15a2 0x1d3c13b8e9b0446)))) (q (q (q (w 0x1bf407e886f19ee 0x42c24684190702 0x134426784cb0986 0x42c7d181c3000e) (w 0x1d3400384cb0eae 0x64c00d8fae81fb 0x70e13c86650446 0x3daa1aec5b70bd9)) (q (w 0x106c05580b30d3e 0x70c15643db883e 0x1bf436386e50a3e 0x106424a8f6b0db6) (w 0xf6c0dd86451e1e 0x10e401c8861074a 0x2cc4b241c387fa 0x10746cc8f630156))) (q (q (w 0xe40dd81c3120e 0x200c402843910c2 0x42c00383fd0c8a 0x2f4c6c941c381fa) (w 0x11ee092804c87b7 0x13b446e804d1abd 0x147e01c8c46809b 0xff44028f95083d)) (q (w 0x10e229ec0fd0216 0x1d3a2d0c3fd0b42 0xd2418f869508f6 0x3ed223dc317018a) (w 0x134092879110d6 0x10e418b85a108f6 0x42c1fe8805018a 0x14f417281c301fa))))))) (q (q (q (q (q (q (w 0x164c7c0404d89da 0x22f451641c398ba 0x13424f875688f7 0x3e54402404d8e9a) (w 0x1341fe841d01fa 0xf7c2ee404d8216 0x1c147448e8e81fb 0xaa436a8d7d0c1a)) (q (w 0x1b3436981b30cfa 0xc7c573823f047a 0x134410083fd086e 0xdf61be834e8a7b) (w 0x31c354864f06de 0x2efc29e843d0482 0x133c085804d07fa 0xca2120c00709a2))) (q (q (w 0x19f437b860d0a96 0x2b9c11f823d0da2 0x3a6a29ec4d1086e 0x6c48c454b8402) (w 0x2c420f821f0702 0x90429e843d018e 0x2efc10084cf09a2 0x134085800707fa)) (q (w 0x1b641558f5a8483 0x6c0c786a90d3e 0xe046ce821f1ec6 0x20140638aef0832) (w 0x2efc10082411282 0x134085800707fa 0x1e08583fd1292 0x156a026cad50abd)))) (q (q (q (w 0x25343ad410b9476 0x69e0d3802c8483 0x28ea29ec0070ebd 0x353c40a8243039e) (w 0x2a7a2d0c15d145a 0x19ee10589a11e96 0x2aaa33ecc33132d 0x12744ea46958986)) (q (w 0x1b06327841e8d73 0x1b96114892113f9 0x5da33ec20b0cf9 0x7bc17a87099d52) (w 0x73c51d83b9030a 0x90c40a872f0c7e 0x18ac12482110c3e 0x18fe24e841c85eb))) (q (q (w 0x2dea414c13b134d 0x171c2ad486b80de 0x22f608f8dd290ef 0x5da46ec1e502f1) (w 0x17ea47bc1e502ae 0x248433581e50b9a 0x25ce1bf834e9233 0xbe24d3c9a70309)) (q (w 0x36f2452c071114a 0xcdc6ae49fd824a 0x35b453e89a6945f 0x5d40bc81bf1242) (w 0x28ee09f8071134f 0x1d441fe84ab12bd 0x26544c04aab8ec2 0x2b5624e8e049303))))) (q (q (q (q (w 0x18ea573c0651c19 0x4fc577c22b0c2a 0x14e2619c7591643 0x38946194c47930a) (w 0x1f6a619c53d1556 0x2c840528a030d36 0xff45558c330fca 0xc541b44aab8a7a)) (q (w 0x35740258166862b 0x39540ba822b037e 0x189c30a847300e2 0xebc18a4b2193be) (w 0x2aaa18acbfd06e2 0x22ca555c53d13c2 0xa4457b4c33854a 0x8ac30a822f051a))) (q (q (w 0xe2c27585069abf 0x2b84336837106e6 0xc7c5ae875c9b03 0x3b743a84d9d8ea2) (w 0x37965778dd3814a 0x1f82702c11d12a5 0x34cc3ef49a39346 0x189449587e69c4b)) (q (w 0x1f4c712831f0c76 0x2ec007805d1406 0x37943d58aef016a 0x18ec29e462587fa) (w 0x280c65687d495df 0x4a47328e670f36 0x2b74148853d0c4e 0x189457787511556)))) (q (q (q (w 0x18963ac8dd30a7a 0x2b9c313c13f134d 0x2aac31289a78ac2 0x3742312c53d13c2) (w 0x2dc41ae4aab8b5e 0x374646187b495df 0x14ec29c80291309 0x374e017800e930b)) (q (w 0x184430a89850455 0x389609f863b1bcb 0x21f2699c0611a65 0x21f6114822f041a) (w 0x394629c82ff1a35 0x3ab22a8c14d0aa1 0x18943a54e558b06 0x39962d68b3c8c4b))) (q (q (w 0x392a744c1b70d05 0x280c3c14e8f994e 0xf8448c4e9395b6 0x2a965528d529d3b) (w 0x1a4a756c51919c1 0x2bec2e58177038e 0x3b2e7d3828d1242 0x3e6a789c4830979)) (q (w 0x3c8e14888ad01da 0x1c22793c5cb12dd 0x84440a83b915f6 0x28b60ae8d4f145a) (w 0x295a0c8c2a70321 0x26562be82ed132a 0x3cd613c89891875 0x2d8a1aec1d506b9)))))) (q (q (q (q (q (w 0xebc1a34f3784f2 0x15727a2c36506d2 0x57417a4f4d8b5a 0x31de63b864e85eb) (w 0x14fa7a8c5cf0681 0x69c7adc141060e 0x1320d3c141060e 0x136315851902ba)) (q (w 0x14ea315c01b1661 0x369427a4b318c22 0x3a4a0ce911282 0x6fc0b34a35946a) (w 0x26ba7afc17902ea 0x31c3604f61863e 0x129c24a88928d83 0x28ce1428a329ed7))) (q (q (w 0x24025c9cb930b19 0x23861f782f911c2 0x1442798cf3109e9 0xf9c2ff4f7387d6) (w 0x3e404c8afe9eef 0x3e5676e87589f07 0x1d427cdcee70eb1 0x1f643204fa193c2)) (q (w 0x3e8e3678e908fb3 0x1d5a7d3ca030fa5 0x1ac0bc4fa99406 0x3ede46187629f5f) (w 0x3d327dcc14f12c9 0x6c20f4f4d862e 0x20527b8c21f1ee2 0x287e6b88211143e)))) (q (q (q (w 0xc7ddc49b15a1 0xe7b8841f083a 0x87410f82750269 0x3eee0008fba9ee3) (w 0xdda7dec6c50d5d 0xa7c7c74fbf8766 0x317430b8ce09f1f 0x3f0e1f583769f83)) (q (w 0x1cc43298fc587c2 0x3e043364fc798ba 0xb727e4c59f05fe 0x3f2e0fb859b1e92) (w 0x253432084710fa9 0x3f3e05886249f9b 0x133c68c80c90d81 0x3f3c31283fd09a2))) (q (q (w 0x1b046458fcc8d83 0x14f40038e930fb2 0x27843d646c1995a 0x25343c34e93929a) (w 0x385c6c94adb95b6 0x230c36087629f9f 0x3d847db46c18a7a 0x39d27b0c94d0eb6)) (q (w 0x3d847d04e7580c2 0x7044584f619f52 0x10ec0628e029fa3 0x332666488089fa7) (w 0xeec5994fd58d22 0x15727ebc6510d1e 0x166c4044fd98b8a 0x3f762e285f69fb7))))) (q (q (q (q (w 0x14f2736c3951cd9 0x3d843af453d9ec2 0x370c7ed85f89ec3 0xc427efcab70b86) (w 0x362437c4fe19c12 0x3cc61fe841d1e62 0xe9434086430ce1 0x123424d848f0dea)) (q (w 0x24ac40280391e62 0x17fa7f1c3fd0996 0x2f9c17f837707be 0x28b27f2c5370ca6) (w 0x5740bb807101ca 0x3f9e1088d7081cb 0x213c4f7809918a9 0x3d1c038875710de))) (q (q (w 0x211410b8431082a 0x5da437cfe30ea2 0x1c43a84fe390fe 0xa4c145897f1fc6) (w 0x185c7f2486f90de 0x3f962c98a7117a2 0x3702437c86f0eb5 0x3f7c3b14fe98ba2)) (q (w 0x3fb62b887589fd7 0x15c43e94fef8eba 0x120c7b24ff18fae 0x18b4664883b1666) (w 0x10c427687631fe7 0x2647a38c549feb 0x21b409289ef1ac2 0x3fca436c0710fba)))) (q (q (q (w 0x1ed262acf9f024a 0x3fbc7fa8c5510da 0x3fac10b8431082a 0x35862e8855a90db) (w 0x1c428c87b50c5a 0x39dc0b881770292 0xa2c55f887f12fe 0x1d6c10b886d0526)) (q (w 0x21b67b0853d10de 0x45c437c49f13a9 0x3fce05a82289e8f 0xb1409e820d001e) (w 0x1c446c8d6f02f2 0x3d640728f470f52 0x10c43a5888305ba 0x3d1e0fb867710da))) (q (q (w 0x5c27acc13f1d59 0x4fc414887f12fe 0x3fbc7fac5191bb2 0x21b47b08f470e96) (w 0x1c47f14f478a7a 0xa2c148897f0ed2 0x21b47a38ff78526 0x31545824f478eb6)) (q (w 0x169c5834c558ef2 0x10c47f58c551fea 0x2fa458a87de8b4f 0x1fbc3d687711476) (w 0x2fa47fb85a697d3 0x3d8429e886d1e8e 0x5047f085368b4f 0x2c3428c8ce10b26)))))))))) (q (q (q (q (q (q (w 0xfd2436c75d082a 0x49409083890766 0x223417185ff0bf2 0x363c3ef81f70b26) (w 0xd242bb857510da 0x39f41d7870890db 0x7dc55f85c70bfa 0x2fa6145829312fe)) (q (w 0x21b43ad84310eba 0x14f42d383490aee 0x504683453d9ec2 0x25fc7f145a7860e) (w 0x7142ec486d80e2 0x1d447f2875898ab 0x15ac2b3875d1cfb 0x3d1e29e8f61000e))) (q (q (w 0x3f867f181cb0bf1 0x2a2c2fc85930fa5 0x1d440388fe30396 0x2afc3ae8be713b6) (w 0x159c2b58f470516 0x3fae29e8f61000e 0x1c455f887f1fc1 0x3fac3b487731066)) (q (w 0x3d1c148828b0cba 0x3d8400385670ad6 0x15bc00348338a7a 0x14f629e88331ec2) (w 0x157a0e2c1c51485 0x20247f4410b8216 0x3d02419cabf0526 0xf841bb4f4187de)))) (q (q (q (w 0x3d867eb8e6c9e8f 0x1c440852710d1 0x3f8634d87dc8a4f 0x3fa600385710eb9) (w 0xcdc00782130489 0x360c31a815d056e 0x1f7a7f5c5a702da 0x2afa7fac7e10ad6)) (q (w 0x1c227fbc5f90b8e 0x3a940ae81c50ba6 0x2f9a0e2c72f02da 0x14f43a7470997a2) (w 0x1cbe1978fd88a7b 0x2bec12d82591ae1 0x94e2cd825297a3 0x18b40c2897f1ac1))) (q (q (w 0x24b617f892c9ac3 0x28be0078061145d 0x19d47ecc59b0309 0x19c430b8655177a) (w 0x3fe60df85f8977b 0xdda7fdc59906ed 0x72c7fc4ffd87be 0x3ffe0a58f4c9ff3)) (q (w 0x1a1434082a11479 0x26e62ec89b8a003 0x107a801c6a51f61 0xe001841d1f76) (w 0x2b827ddc2031125 0x3f5c4dc50058716 0x401e12c82969373 0x3b62802d0050cd9))))) (q (q (q (q (w 0xcf42af4ed98b62 0x960128b52a013 0x3882511c4591445 0x82c5804b5389c6) (w 0x2e663198b989603 0x3b0a4f4c45713d1 0x15cc3874e2188a6 0x39fe22f8e7e8e1f)) (q (w 0x2aa275ec4571d79 0x18cc5f74aa98ad6 0x3b0e31b8ec497df 0x3e92470c46f11c1) (w 0x5fc32f4ec58416 0x32767a08c9c8cbf 0x822498c14d1261 0xaa45d64209800a))) (q (q (w 0x38462b48e10975b 0x3a5a742c1211d09 0x15c451b4e97850a 0x3d064d3881a946f) (w 0x32427d2c49f09f9 0x2af2648c63b0c22 0xebc2ac4abd822e 0x40360d0866ea017)) (q (w 0x19c433a86551fb1 0x403e2e685fc9fb3 0x1ed2808ccad0a79 0x3382809c8c313c2) (w 0x40443ec5015827e 0x34c02647d9a026 0x32443ae404d85ea 0x1d6a17ac4150692)))) (q (q (q (w 0x10c41a48677009a 0x3b743ac82f50ada 0x13629e86c10e9a 0x1d744a68c910fbd) (w 0x3e9a17ac349082a 0x324620a8c91135e 0xc7c64889af0fad 0xbd676e834905ea)) (q (w 0x3dc24d4c9a91a0d 0x107c17786990d86 0x80440280c9018e 0x1a663a584cb07fa) (w 0x8044d48129043d 0x1a643e9876d0faa 0x1341fe82f50ada 0x1f647db8edd0a7a))) (q (q (w 0x136501853d0d82 0x1b042b48e670c75 0x3e5217ac7e70a7a 0x13420a83491c4a) (w 0x12c46c0404d8fb2 0x1343af46998ca6 0x28b41dc8ef8809b 0x3a52360cea51b06)) (q (w 0x3e0433947d98092 0xd9a4d4c48d05ca 0x16bc71f4c9180be 0x36d42de4d078b6a) (w 0x70424186929b03 0x164c73485f9097a 0x29c449085cb18ba 0x9641604db58ca2)))))) (q (q (q (q (q (w 0x132733ce8d1372 0x2ff2734c74b0162 0x2c8409e83151d8e 0x1c451d888901ee) (w 0x374218ac4731ae6 0x10c418a87a9195a 0x39a402680a5082a 0x15a4312404d8a7a)) (q (w 0x85c6568fcd0fa6 0xbd420a83491c4a 0x230c20a83491c4a 0x280c734804d0a7a) (w 0x5540bb404d8ebe 0x22d4146892115f6 0xc56490887c85eb 0xff443489a90839))) (q (q (w 0x28ac16489888c4b 0xe9427d86810d0e 0x10ec4958039073a 0x1bd2164c3fd0996) (w 0xe4798849b091e 0x24ac16483fd0876 0x1a1a247c3fd0996 0x132c4958ec11ffe)) (q (w 0x1814515800290fb 0xe42a18e330d02 0x132c49582c9100a 0x3df2001c00707fa) (w 0x19446da8a7107de 0x261c11148898b26 0x22d6058827710d2 0x26a62618f7f1af1)))) (q (q (q (w 0x91a51dc2a510f9 0x123a590c6110c3e 0x1baa247c3fd1476 0x157c0e783171bae) (w 0x146431a81611486 0x1bae19b800e82c3 0x94e6e182531181 0x255657d89551ac1)) (q (w 0x19442e189a91971 0x38fa4d4c3fd0ec6 0x23c1a580190736 0x120c20e841b09ce) (w 0xe45e98d93091a 0x130c21d8439062e 0x185c3b18dc31972 0xff421889a90c22))) (q (q (w 0x26a60268541000e 0x10e418b8bd31f9d 0x32e43168bb30986 0x26a43b186511b86) (w 0x159c3f749a987fa 0x159c3b84a438fce 0x159c3ad4d618ede 0x26a43ac8d73800e)) (q (w 0x21ec3ea49a9809a 0x93414e868690f7 0x157c2ae861f0b5a 0x24ac21d8317018a) (w 0x1f4c6dac4cb0c6a 0x106c6be85309ba3 0x8641b7860105e6 0x38cc3438e5b0d06))))) (q (q (w 0x392c5af81b71a12 0x2efc5a080b31b12 0x1e0c15289450a4e 0x15d42a083fd091e) (w 0x28ec3b64527800e 0x28ec3c245318eca 0xff429885270fa6 0x150424787568a4f)) (w 0x1d2c6e880070aea 0x26a41fe852702ba 0x247c04d0a7a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,172883549058608792795612342347809755152437),(3,66527433515093),(18,13221855373),(38,139096274690133),(45,8892303531561723240583),(75,125906699346101),(76,118757994422408),(77,108312298430598),(80,123159598080181),(81,118209647952019),(102,10256777048639016419346),(114,8892371092701952999585),(116,963886331485495391),(121,972888031169265812),(126,76775681952659249403863214),(133,76775866424604137023193254),(138,125907370434662),(162,1085493419445756077),(163,1031423832416747653),(176,69823915515785544433590357),(178,9076838540037124972679),(182,9372026980363983577262),(190,220455974060076),(197,27203708975711765798461486),(200,572024227247915055),(211,76171182104311844110925957),(218,30239925592079),(220,8117540287063462060180),(225,1139543212245614788),(226,628946084029577268026895040695),(260,1324114371378864147),(274,127005875413142),(282,1013420429359186055),(288,2039910),(289,104465886920854),(293,1107989974220185750),(297,1148557009375518903),(306,1022421581635739802),(343,4648867771589467684908),(344,14757962747159199006766),(350,1148550411634270344),(351,9408979025751315046583),(353,1144019871287713966),(356,314466089639728562810724466741),(359,1085468127524077704),(378,9335137969424691265672),(379,490925348289396781),(380,132506252288198),(394,139100369043604),(403,7423676388582859890083266424193084),(413,999917878962151559),(428,66498779337646440900370566),(430,4685981960860726730799),(439,224306412503116),(446,3837341644433029382212),(460,125359158239381),(467,38387453479846891496267846),(469,132504104714428),(470,572019280922140745),(490,4169459613796873543697),(492,18611017558423014092934938014148599854),(493,626473226819011912206030258367),(515,14757823148216879308818),(548,999917878962077846),(551,1013428127551529110),(557,16711950551),(560,2040023),(562,16711950549),(566,16711950537),(573,1040442027123327108),(574,972894630923640979),(575,1139541013222342862),(578,9076816019291618558130),(579,9664471073),(583,626470506182456906432968843349),(618,4649011904371877331020),(619,4649007398023202455628),(636,436900847076114449),(639,9335178524913900683425),(640,74357239909522245437104278),(651,222108194734179),(655,319785261900906500),(656,37782953708079925550268453),(670,139094060081216),(675,6161784539901053427806),(677,46733606707253),(680,4058752127208773836847),(686,130857387475110),(688,15369412755),(720,1144046262251085974),(721,1031448573240516772),(723,127008962584709),(735,38085295888482371839295534),(786,76473265985255760808550420),(787,139103590326408),(789,3136216737647807332357),(798,17114800344),(799,563003285440184340),(807,27203967239142594794635270),(813,9076816018191502762162),(815,9408979010355669123247),(829,9372053975570247237780),(830,1107991623890297013),(841,140203706269886),(842,9408965512751395758175),(844,628950013370527904749437255894),(845,53332018872340),(846,216055242866692),(847,218254266122244),(848,563009333223923732),(849,213858904293420),(850,222652312633348),(851,3318039),(852,224851335888900),(853,959366236768223379),(854,563000534983155748),(856,3318025),(857,3318031),(858,3186967),(860,4686035998007800537120),(862,139104060145843),(863,16617317571325542482092625746714615814),(864,8892371100950370779319),(866,3219749),(867,3252517),(869,3350821),(871,3252519),(873,3350823),(874,216057927548972),(875,213861052039244),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,224854020571180),(882,7084410011351044702356),(883,9408947493957323702462),(885,1040442028197036164),(887,3252549),(888,391858252457369607),(890,30830929165428868883472390),(891,3318087),(893,220458121805900),(894,222657145061452),(895,217709342736460),(896,14647120165776485146642),(897,218259904036963),(898,224307217989731),(899,1040453574143418569),(900,9335137994714264338609),(901,9335137989218249908424),(902,77078356138425126672310420),(903,508962288800735305),(904,567041827846159105529970335794),(905,140202833862860),(906,959377234770149510),(907,9335065928324669931654),(914,18135842856281024290144260),(917,1085493419378811013),(918,1040455772025577638),(919,1085494517682479270),(920,76473450452714098211160244),(925,1013420427815600276),(949,977380080823631924),(1004,1148527318668771463),(1022,463922444504809545),(1023,463924093772251215),(1024,8855473083358559150134),(1025,69827377741886),(1026,51682885672982),(1027,563009333223923780),(1028,140200686117036),(1029,69825297276990),(1030,9408812373322977894598),(1031,1747451633954234372),(1032,508942495712141344),(1033,1108016365720461478),(1034,130857387319462),(1035,572024230469492798),(1036,140203706269907),(1037,9298244506566778069140),(1038,12483518613),(1039,67624126308374),(1040,51682885394454),(1041,9335115471769868869780),(1042,34088551882774),(1043,140204713017564),(1044,139103590695085),(1045,9408839395470833500310),(1046,12147925126),(1047,7969952822025367224453),(1048,1080973868241920017),(1049,1148557008704118973),(1050,139104798736604),(1051,495453140528439366),(1052,119305065365576),(1053,140204712886460),(1054,990910679573217461),(1055,1148557009375502556),(1056,66498004196050639363276864),(1057,192970331111500),(1058,12953329760),(1059,972883632451551328),(1060,1148557007965921461),(1061,140204712394816),(1062,119303454769224),(1063,972859992011702336),(1064,15100813376),(1065,64987179143083960426365063),(1066,54432134520902),(1067,3837377677628765970468),(1068,977386677893398592),(1069,68311392817365298662866998),(1070,9076838540038265970854),(1071,1040449725517078678),(1072,69827377872990),(1073,572017632124526614),(1074,572017632124526662),(1075,8117540287063797637321),(1076,47834460618772),(1077,132504641388689),(1078,1040442027794710700),(1079,572010484829167648),(1080,69827377872958),(1081,140204713017532),(1082,1031448024156020871),(1083,9076883578784056729766),(1084,4686035998007800373303),(1085,8486529217774857560160),(1086,69820151992636555179573303),(1087,12953534641),(1088,30240126828564),(1089,132504104698016),(1090,105015239254048),(1091,900801844728102964),(1092,77078356138427325427032245),(1093,1116974629257904180),(1094,1139543212245614780),(1095,1143996227424780340),(1096,1080945831702069300),(1097,3320765255823988736044),(1098,139100369068205),(1099,118209782366343),(1100,117110136283270),(1101,968384434159108228),(1102,1139548159443738805),(1103,120960709206197),(1104,1148522370866495638),(1105,1148524020133937302),(1106,1085491218744639623),(1107,572008835561603134),(1108,12752183431),(1109,125905893957768),(1110,1148557006153883796),(1111,1107989974219931795),(1112,1139531664621707438),(1113,572019281996005438),(1114,8449626647109220966453),(1115,972890232944377992),(1116,105015844151461),(1117,1139543211641512124),(1118,436899746289295377),(1119,104465886994582),(1120,140200551833772),(1121,2089209),(1122,50176472658614966461202512),(1123,954851638131720256),(1124,132504104501384),(1125,69825498669118),(1126,116010759012502),(1127,1139534415481462938),(1128,9335065933273479381197),(1129,37782953708079374922121269),(1130,46733808001044),(1131,1144019321397624999),(1132,127007083331719),(1133,1144045712428294318),(1134,132502896541832),(1135,8043753310768959438996),(1136,132506252288160),(1137,8523287566048020906046),(1138,132502762324104),(1139,454899300049502253),(1140,132506990543021),(1141,139104395853997),(1142,572008835561537558),(1143,118207634522244),(1144,14429642884),(1145,10134519894),(1146,968374537145335958),(1147,132502896312455),(1148,12282159236),(1149,132504104517768),(1150,1143997327339405366),(1151,68727664812085),(1152,132506252288196),(1153,972888031169265809),(1154,1031443076219551877),(1155,69827377725500),(1156,571992890495352870),(1157,118756382793749),(1158,1031448573777617060),(1159,45633759518740),(1160,201766424133708),(1161,33854018585810625662386222),(1162,572008834085085206),(1163,1148557009711120606),(1164,76473450416678704055296181),(1165,9298240002969432588484),(1166,15906218120),(1167,1135039063399170184),(1168,139100905971886),(1169,32989040255012),(1170,178676679950412),(1171,37783101313563761207377956),(1172,125906363785364),(1173,572010484829143110),(1174,1139536614974398665),(1175,1139536614974398628),(1176,468430989786751023),(1177,34088551882790),(1178,13825794191),(1179,81919790981188),(1180,486445941139333188),(1181,3984965149814021595204),(1182,9224412492627606724791),(1183,100617327853740),(1184,65803398109453214013232656589188038662),(1185,69827377856604),(1186,571992890495377446),(1187,9335160511064878760114),(1188,50583239802933),(1189,53332018872373),(1190,2040039),(1191,8412616123095850721344),(1192,8855464076159572877366),(1193,508960090381426720),(1194,631422266597866356465443856570),(1195,132507124760749),(1196,9298244511516996534476),(1197,140204578291884),(1198,563017031214440493),(1199,454914145604223049),(1200,114905475416096),(1201,4686035998007666155573),(1202,2140029502323630850052),(1203,563009333559468052),(1204,508960090381090833),(1205,106115489980583),(1206,414377898519330836),(1207,9298244511516996272300),(1208,9076816018191838306482),(1209,4021858624766025973828),(1210,201764276387884),(1211,8412616117598292582454),(1212,563017029335531597),(1213,1085498367449768141),(1214,103366375415972),(1215,127006076666023),(1216,37783101313563761207640132),(1217,869299194304921745),(1218,8449626715836416032917),(1219,125909248548901),(1220,67623992074260),(1221,32989040254996),(1222,562985691240636436),(1223,108308070047764),(1224,454914145604149268),(1225,4169432588350818664516),(1226,37783101295547712356819004),(1227,106115557138606),(1228,68725651431484),(1229,563000536661000252),(1230,4169419070955336572998),(1231,864796144030826669),(1232,99517749108884),(1233,72543961342588656793755713),(1234,900799097895395409),(1235,16980418741),(1236,9335137994160011403349),(1237,69825297104947),(1238,53332622876704),(1239,572010484829167686),(1240,609126650398519927660924878935),(1241,572025879736918108),(1242,247607655189311302961954177030),(1243,122602056810528),(1244,77078356160951372085706926),(1245,314473646348514927369418973228),(1246,30240126844950),(1247,436900844995346453),(1248,972894631594008597),(1249,139103053717710),(1250,8117540287061850898564),(1251,391851654179504150),(1252,1031448573777313925),(1253,68725651243059),(1254,563000534983155732),(1255,68723168157716),(1256,1107989974219931699),(1257,8449599696438547349637),(1258,572010485164728352),(1259,1040437078246555702),(1260,53332153114644),(1261,53332153114677),(1262,16712122581),(1263,16712122569),(1264,2040009),(1265,46733271146546),(1266,139646366089276),(1267,33854018585804027250196524),(1268,122060220833975),(1269,563017031214342189),(1270,9799016582),(1271,123708548317332),(1272,468430992873914404),(1273,6715263423303387627569),(1274,67626274054214),(1275,125352715100269),(1276,131947905556553),(1277,139644487065687),(1278,139103321989301),(1279,572025878663045180),(1280,68725987065873),(1281,2040033),(1282,16712122593),(1283,990910679572709445),(1284,562985691106377760),(1285,972895731307806868),(1286,68725315903508),(1287,68725315903541),(1288,132507124736176),(1289,495453140528291910),(1290,4058752127208035762198),(1291,869299193835159697),(1292,572024230469492830),(1293,68725181661237),(1294,139650863194285),(1295,9408879913571680878758),(1296,74357239914028594649227462),(1297,1040455223679312073),(1298,972895730301067411),(1299,3837377677628094578708),(1300,968374535333134468),(1301,3136189716049103593478),(1302,8892371092703093907606),(1303,571997214891512034340801495172),(1304,68727664713793),(1305,69827377668149),(1306,9076694401208206639236),(1307,54709354136824269641654364),(1308,623989790068521253647528100044),(1309,69820151992636555179597879),(1310,38387490413869084560539692),(1311,3837386689776091471910),(1312,1013431976446263389),(1313,9371981942711529709673),(1314,118758464290951),(1315,972877037261029509),(1316,1148550409084117152),(1317,38387564232378275183771710),(1318,8302025743848334500000),(1319,9335065929974206242976),(1320,139104999669869),(1321,8892344075504450134176),(1322,8892344072205848141984),(1323,563017031214735420),(1324,9076870067985174544455),(1325,105011884302430),(1326,4612194982366663966756),(1327,118757994446981),(1328,869299193432563872),(1329,1139531664957284500),(1330,1139543209829392544),(1331,468430991934283783),(1332,463922444504735766),(1333,1148544911525994674),(1334,9076811516241478590614),(1335,103366240018453),(1336,1139548160853319868),(1337,8855473099851636269140),(1338,463918595878494230),(1339,1108012517093875847),(1340,76776124264632270153318452),(1341,972894631594852533),(1342,124807187701924),(1343,1148544913740710054),(1344,4169432575156343152648),(1345,124806717800596),(1346,118211795779765),(1347,9408965512751396298927),(1348,9335065929974206136480),(1349,1085498367181136048),(1350,8302021240249378193558),(1351,9408852906269715513494),(1352,106113610014781),(1353,1040432131183132807),(1354,1135012671898640556),(1355,68726725189692),(1356,237713202851774116047855476780),(1357,1148557005885464757),(1358,1107986125795221654),(1359,76775866208404963610247316),(1360,8523368653936024158343),(1361,9408852906269715611798),(1362,972895180478136453),(1363,100615380787239),(1364,4686017992406793510960),(1365,4686036006804967399511),(1366,508942495577800721),(1367,4464621031974131597329),(1368,1148518522441531542),(1369,544992186539229222),(1370,463926292795432998),(1371,1148550411634352305),(1372,8892344072204908544136),(1373,9335065929974743187604),(1374,1013430876933709857),(1375,139101174472878),(1376,138551150149807),(1377,1108016365720871110),(1378,7969952822021810364549),(1379,72846304040972138493051015),(1380,1135007166018068534),(1381,9408947495606255337644),(1382,1135033556780195901),(1383,1135017062092513341),(1384,30226466255621554296102916),(1385,309519165997544756919897989124),(1386,38388006895679902000422967),(1387,1130533264211607716),(1388,1013430876934627488),(1389,16710942774),(1390,135802303979668),(1391,1139548160584810669),(1392,9335178533160573698252),(1393,8855301951524280041616),(1394,1040456871738507399),(1395,1196169),(1396,125906229297299),(1397,1148518522240204950),(1398,35737685065760),(1399,4686022496006420889647),(1400,4612194980715517452305),(1401,96218274398343),(1402,1148550411970207920),(1403,77078356160941473930887350),(1404,8855473082259450224692),(1405,16174760113),(1406,508942496181780497),(1407,100615448576132),(1408,117110270763141),(1409,100617461858437),(1410,8855464075059792781364),(1411,9372026978707803414633),(1412,8855464076159304409142),(1413,9371972920119112179817),(1414,125357748330601),(1415,1026930674324349033),(1416,8412616117600708796470),(1417,9298240002412830990441),(1418,1080990362527146085),(1419,100616522317956),(1420,950360136756641924),(1421,8892344075504718643407),(1422,5132068672287809267906468764098770),(1423,631425893449098665299034153170),(1424,124807321936022),(1425,139101174423712),(1426,7047444454062500708488),(1427,103366241173637),(1428,1324114369768120326),(1429,4169432588350818648072),(1430,54708505568571483967103049),(1431,1080994217999302821),(1432,135805055565988),(1433,1148557009710989502),(1434,106115355779217),(1435,1837530776884428881),(1436,9261373529272213880982),(1437,25994192765705135744663556),(1438,2515298598550983041090666382344268),(1439,490942942623146004),(1440,47832917008403),(1441,53332421550148),(1442,69825498669088),(1443,1148557008100319422),(1444,106115690905654),(1445,1080994217999442092),(1446,1148540514956067020),(1447,45633893752854),(1448,139102986404027),(1449,1148538315932745878),(1450,65289669037080275546341511),(1451,140204712763580),(1452,9408812373322977894601),(1453,9335025395928628043977),(1454,572019281996062790),(1455,69822679752751),(1456,508960089911697440),(1457,572025879736918076),(1458,132506520682669),(1459,990910679573217301),(1460,68725651243067),(1461,8389361723),(1462,9408965508355497582782),(1463,118209782145156),(1464,69827176046639),(1465,37480832969667857997201445),(1466,37480832969667858198544433),(1467,9076798001594171465878),(1468,1148557008099082294),(1469,132502292406408),(1470,563000535318634528),(1471,562985691710447648),(1472,68725651284027),(1473,563007134804615245),(1474,468430992672219143),(1475,468430992873758767),(1476,1139516820879220884),(1477,1148550411634475184),(1478,486445941273698372),(1479,14610258205025279508553),(1480,468429892825489444),(1481,33853944789819433645621292),(1482,69825297129531),(1483,31435797993689342836023328),(1484,1071983720276877513),(1485,9408924972110828986569),(1486,103908211408928),(1487,4685909891720273322016),(1488,563007134804353069),(1489,4612172464368527114300),(1490,108312969494662),(1491,1040449725718405270),(1492,968378385771700374),(1493,972895727079120967),(1494,69826370822199),(1495,1135030266232520901),(1496,76170591758970140204089492),(1497,9408979023553701355727),(1498,1148557009375109293),(1499,33853944789827131569438764),(1500,33853944789827131569438781),(1501,1148550411634647206),(1502,76473634974204078954348727),(1503,391858251249393671),(1504,9408979020803646873781),(1505,50583642480708),(1506,9408947495606255362220),(1507,549710667369743584149977751590),(1508,8523368657784785150088),(1509,132505782591689),(1510,68916741670855888258367620),(1511,8412688192242479177875),(1512,8892371078958057660582),(1513,1108018014988058799),(1514,9335178533707510620334),(1515,887284450118410310),(1516,1130538762374013094),(1517,1824027674583752780),(1518,1783495277937418316),(1519,4612194982366664065072),(1520,121502545199136),(1521,563003286044188704),(1522,68725987065888),(1523,132504104681649),(1524,76473450461717998394155197),(1525,138000857333908),(1526,9076798001593969074199),(1527,8523395679381877997718),(1528,9297978721614351212598),(1529,37783101295547713162223684),(1530,981902929958609095),(1531,968391031363379333),(1532,68726725247067),(1533,564565947730730927420475506820),(1534,68916741666347340694356100),(1535,594278926672802243065335120008),(1536,972891882211819653),(1537,68916741666351189388239046),(1538,7969952822025031950483),(1539,77078245480486929828659406),(1540,77078356133924276226678990),(1541,127008962543797),(1542,126452360945775),(1543,8191327264457543311495),(1544,118211661054084),(1545,9408974517204422500559),(1546,1148557009375371469),(1547,1144046262788169902),(1548,3837359659931050475552),(1549,4612154448320548937801),(1550,1067478469435760772),(1551,96768164429861),(1552,277331515718200808123054522372),(1553,18611402971251436539972530031500501053),(1554,68726255427661),(1555,96768164659209),(1556,69519950035413210758185094),(1557,463906499438460975),(1558,463901001544548359),(1559,468430992672694351),(1560,14462814868921438027822),(1561,4685981958111276572727),(1562,130300517253180),(1563,1148538315999994054),(1564,88255422209552704338296836),(1565,563017030878896181),(1566,1076486768202145926),(1567,1013431426489106636),(1568,123709890928846),(1569,8302007727800893161668),(1570,122608969900183),(1571,69219342056131922356371588),(1572,436900845800652817),(1573,53332622876737),(1574,571992890830938144),(1575,104465885880343),(1576,8302034751047723458720),(1577,1035950524204638342),(1578,1080995317645164721),(1579,972888032578633861),(1580,1148557009173799084),(1581,9335065929974743072916),(1582,1139548160853319900),(1583,3837377677628094857224),(1584,4990042282926429514369593045598345),(1585,1085493418237993136),(1586,9076770962401871954055),(1587,1067410293070250052),(1588,9076798002144061571255),(1589,9408979023553701093566),(1590,508960090515644448),(1591,972895730301067430),(1592,110510717608068),(1593,1035950523265114246),(1594,609136020532996765652469596294),(1595,2292167330482734923580456246067206),(1596,118757189025815),(1597,1148524020469432480),(1598,87970997764231),(1599,118757994430599),(1600,1080987616432103486),(1601,30225949719762040749342724),(1602,453117490250211826354417614911),(1603,453124442385452955703035224137),(1604,129757876101284),(1605,463922444504834121),(1606,129757876101316),(1607,9076770979996407218326),(1608,972891882211819655),(1609,1031445275377049801),(1610,96768768639111),(1611,3837377684775725768740),(1612,8449622216635707965641),(1613,1139540463198052540),(1614,626470505961037424157638836400),(1615,7969961830873688367239),(1616,52232909922324),(1617,9224480049372071608498),(1618,990910679573217413),(1619,508963937866604583),(1620,69827377725505),(1621,69827377668161),(1622,572010484829167681),(1623,1013430876733325493),(1624,8892344075504718635209),(1625,1148544913740783817),(1626,125906699329684),(1627,123708548235412),(1628,1148555360108077278),(1629,1071983720075550921),(1630,1148548761964372158),(1631,1148550411231813822),(1632,69218973103236599478550661),(1633,8523368657784919343254),(1634,118760745910420),(1635,8449581680390569533588),(1636,1148557008569901247),(1637,3689610048812018343940),(1638,9076770979996205965462),(1639,628947897160002727845331353750),(1640,972894631594926228),(1641,127005875159187),(1642,91268592312357),(1643,9408879927867479834831),(1644,562985691710398496),(1645,1076417492459208774),(1646,8302007727800557535380),(1647,9076798002144061571207),(1648,1139543212245663908),(1649,69219342056134121580953732),(1650,9076770979996205637767),(1651,9335137999112780685444),(1652,81917643235378),(1653,1139534415213011140),(1654,35737685082132),(1655,1139528917520589001),(1656,8892303534860459868296),(1657,1139534415078588564),(1658,1130525566757953671),(1659,1013431976714764481),(1660,125908377215123),(1661,4686036006804967137335),(1662,132506990543041),(1663,106114617475232),(1664,35738154827793),(1665,8892402629995650343087),(1666,1013428677844263047),(1667,314470926228392185669124931588),(1668,571992890830938160),(1669,9408852908469007302810),(1670,140201759989950),(1671,118761216090310),(1672,139104060408019),(1673,1139529467276435661),(1674,1071983719337238694),(1675,1013431976446263489),(1676,571992890495377430),(1677,1135039063399170237),(1678,9076798003793396162695),(1679,127008023060627),(1680,1148550410023805104),(1681,1085497266595815600),(1682,129757741613093),(1683,1085497266461343919),(1684,8523368653936427344008),(1685,53330676531260),(1686,4990042282019735149658621567631494),(1687,3837386685927331012676),(1688,77077913403062605470744752),(1689,127007083233415),(1690,563003285440184388),(1691,9076798003793396162710),(1692,9076784491345178968159),(1693,129757741736132),(1694,8892344072204908527752),(1695,127005875273864),(1696,972888032712851591),(1697,13503584177088541343783),(1698,752158319288533062),(1699,1148524020133838998),(1700,118761216090308),(1701,9335065929974743187652),(1702,1148557009039925461),(1703,127005875388566),(1704,117110136520868),(1705,118760477474949),(1706,972895729294057607),(1707,1144037465621381325),(1708,16711852215),(1709,98410317651988),(1710,68916741666347340694462600),(1711,77078356052833091903062164),(1712,8486529193585601749044),(1713,103915460001928),(1714,423386197419933718),(1715,8523395679932774531204),(1716,2089249138005804045390101610545156),(1717,1144046262788145329),(1718,125906699378869),(1719,132506654728328),(1720,1040435979809603750),(1721,1035894441527402581),(1722,47834460635158),(1723,752167665607172197),(1724,1148548762367180998),(1725,71939609680759268614389894),(1727,38386715538020300621275180),(1728,12064675088394053337134),(1729,127008962560183),(1730,4612231016111485501508),(1731,79171347292193),(1732,1842018980395655174),(1733,563003285440069692),(1734,123709689569481),(1735,1080990362527146057),(1736,423386197889835030),(1737,1139548159443722414),(1738,96768164536453),(1739,69827377766453),(1740,563017029805056045),(1741,117111478550676),(1742,8855337945131960279127),(1743,1013431976379072695),(1744,563000534513369133),(1745,391858251249369095),(1746,12027736547755672788998),(1747,4685909891719199383574),(1748,121504558719036),(1749,1148541614467629239),(1750,12282404997),(1751,68723839320096),(1752,1148541615004565708),(1753,106115154436246),(1754,69822218338743176177311826),(1755,7969961814378463543431),(1756,1139534415213011125),(1757,116010624778388),(1758,1139534413736353952),(1759,1031442526463664276),(1760,1148557009174192318),(1761,1148557009375518910),(1762,76473782525632611971645460),(1763,76473781971626089083576337),(1764,4021858626415561875526),(1765,140200484135007),(1766,123708011692208),(1767,136903493329060),(1769,9798975495),(1770,9076798001593970114583),(1772,125907034923189),(1773,609136323133382041685628076166),(1774,1108012517094400135),(1775,96768634192005),(1776,1031448573509214404),(1777,1107989974488637606),(1778,9113723013288842141860),(1779,896286151345365074),(1780,106115624206481),(1781,77078356160951919358492861),(1782,999917878961823879),(1783,114905475432480),(1784,1148557009173881015),(1785,118757994430597),(1786,9372031486712457068718),(1787,954875284611965093),(1788,1139543211977056432),(1789,1085491220154351761),(1790,1139534415213011092),(1791,1148555359436914878),(1792,8486529173794392449040),(1793,55313890842610679671480414),(1794,508960090381426753),(1795,454892702778163205),(1796,139101979844796),(1797,995412079304810661),(1798,9799016580),(1799,4058752127208774099017),(1800,495452590638293065),(1801,1139543211641315501),(1802,1139534415615705294),(1803,139103322218702),(1804,8892344075504718618825),(1805,1324087980348203017),(1806,12282265735),(1807,116560313360519),(1808,1139534415213011077),(1809,13503584176538181550119),(1811,972895729160028307),(1812,1013427027099943048),(1813,999917878961578119),(1814,53332488618001),(1815,68725986893841),(1816,1076457079710187656),(1817,69826371084375),(1818,139652338819167),(1819,68726725287996),(1820,1080989268317249641),(1821,1080917243191697440),(1822,572017629976780822),(1823,30830486416546749686530052),(1824,38386900045993434027507756),(1825,53332622811168),(1826,12282364039),(1827,1080990362929848399),(1828,83019436843090),(1829,3763342978061292322820),(1830,8486529194685113376822),(1831,1144037465621504206),(1832,623994323798635246088541937828),(1833,7896107245602079424593),(1834,37783101318059662709833774),(1835,118757994446993),(1836,2140065532221906542598),(1838,4169459613798484222000),(1839,572017632325853246),(1840,118757994446983),(1841,972878135564583044),(1842,4847802938558483782921619941998668),(1843,5172640920948847739914202960543924),(1845,68725987065921),(1846,130307094978766),(1847,3837283095438648598535),(1848,999917878961954963),(1849,9335115473968623616188),(1850,13490077833),(1851,11812520069),(1852,139104060407987),(1853,1013430876867526849),(1854,9335137974922718773320),(1855,999917328266281095),(1856,118211661512887),(1857,30225359338372845508116486),(1858,7121280977100065587333),(1859,4686022496006420889679),(1860,572024227046481959),(1861,572004986935435337),(1862,105565801316527),(1863,279805884713302022934367354884),(1864,1783478785128718412),(1865,16710942792),(1866,140200014872726),(1867,8389304373),(1868,572024230469156911),(1869,46733606690866),(1870,76473450434700249390358709),(1871,125907034873992),(1872,120960574890117),(1873,9076870067985174806711),(1874,130857387729079),(1875,9371909829592087273534),(1876,963883583378350217),(1877,1108003718115508390),(1878,1139543212379906212),(1879,1013427027099844741),(1880,972894628238917765),(1881,1013427027637084320),(1882,1148555360108077246),(1883,423386199232012307),(1884,121502545084448),(1885,117107988676740),(1886,118211795378312),(1887,972895729294246024),(1888,572008833883758630),(1889,8191327264456335212694),(1890,9408979010356273127603),(1892,1315079681447600149),(1893,631425893485965113704397832328),(1894,118210252169382),(1895,1842007985816510510),(1896,4685936917166730846270),(1897,68726725238869),(1898,135802303979684),(1899,1035941177416278183),(1900,34156250045217882449068076),(1901,69827377856572),(1903,4058752127208505663561),(1904,4685981954812607651913),(1905,68916630981380948211835061),(1906,972865490509766791),(1907,454910297112125460),(1908,54708505568571484302647369),(1909,32989308690468),(1910,563005484866117705),(1911,572013783632502857),(1912,69826370871355),(1913,1842033274382549031),(1914,68726725271643),(1915,68726724976693),(1917,508942496182009901),(1918,4169459613797343174701),(1919,508967238012370989),(1920,108307734503444),(1921,436895898468458528),(1922,3763397025106856566790),(1923,105007723020320),(1924,4612235519711716900941),(1925,468426593351049284),(1926,1819524072808636460),(1927,563017029469773901),(1928,554003234286264358),(1929,1008928926910283980),(1930,14647106637931078631428),(1931,972894627567829125),(1932,118210990096532),(1933,7969898772232433369169),(1934,118210990178454),(1935,53332018733109),(1936,14647097629632178044934),(1937,1148557007764594869),(1938,508963938873499696),(1939,77078319244938625835983020),(1940,15089828495700107870212),(1941,441403896880578610),(1942,572025878461669447),(1943,572025877991931983),(1945,68725584339004),(1946,563009331411722260),(1947,4686036006804832919605),(1948,572024230267854903),(1949,1085473625350406279),(1950,454899300049461268),(1951,8892344072204908544196),(1952,1085493417164054676),(1953,68726725025851),(1954,69521204585161854402232454),(1955,1085491219885859020),(1956,106115691372716),(1957,9076667379610442629270),(1958,127004733988935),(1959,1148518522441482390),(1960,77077839584549018143350918),(1961,15100813328),(1962,508966138500735047),(1963,563000536124137532),(1964,1139543212379906229),(1965,129757741654149),(1966,572019281391763503),(1967,1035927980860309638),(1968,77078356160949722348757182),(1969,69825297096763),(1970,77078356160942575187574974),(1971,1148550411634647238),(1972,3763586205431351590988),(1973,37782363340203724858834988),(1974,1139543212245418148),(1975,68723436593188),(1977,8892344074404938490016),(1978,66497561474192870334038068),(1979,1085497266327330992),(1980,1148557008100139191),(1981,391858252256043027),(1985,972878135564501124),(1986,680100174420918345),(1987,51131653275669),(1988,563003834994483255),(1989,138544975421525),(1990,3136266277794537988117),(1991,1819489987813892140),(1992,15089828512194930057237),(1993,140200686035104),(1995,1148550411030290604),(1996,139101174472881),(1997,1026867449788178452),(1998,132506520928429),(1999,140204712665248),(2000,2039880),(2001,1328615222764298316),(2002,53332018855968),(2004,2039904),(2005,67623992074276),(2006,88859885128367218314625047),(2007,11812503697),(2008,1819489987679658030),(2009,563009333223759925),(2010,118760746303684),(2011,2039934),(2012,255033179546521786635035754500),(2013,27203708975707367282163756),(2014,2400521),(2015,131406270963916),(2016,1139543212245614756),(2017,1085491219885859022),(2018,132506252427473),(2019,76473450452716847795536052),(2020,1139536614571745481),(2021,9335137999112310849719),(2024,1139531664823124145),(2025,453124441942654536740139360338),(2026,77078356178969069063225537),(2027,1148557009710866622),(2028,1139543211641372846),(2029,9408979020804653588671),(2030,1085497268072218831),(2031,1148557009375518913),(2032,9371954865035920687124),(2033,106115355689096),(2034,9335137994714801250492),(2035,1040435980078080166),(2036,1080930437801107541),(2037,76775645023141754673045687),(2038,125352446664809),(2039,131956697145449),(2040,8855464099249048592480),(2041,103366241173651),(2042,8855473108647326589028),(2043,76473450484245341910048944),(2044,132506990272679),(2045,1139543212782469326),(2046,1085487370991141065),(2047,127001042673703),(2048,314473646016437503046470606892),(2049,19647295310230786880356356),(2050,9335178533160573698257),(2051,864796144500637868),(2052,9076838540037728813191),(2053,9076870067985174896847),(2054,1139548157296091301),(2055,1085481873298555055),(2056,1139480531223371861),(2058,1139543212245663925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716604,get4 s2716604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e420d84c31481 0xbe4480831705ca 0x149e1fe83ef08de 0x14c60268007161a) (w 0x15144a2448f891e 0x1f4c2b780031256 0x35cc00383fd0fbe 0x26a4003848f1ac2)) (q (w 0xe298804d0a7a 0x28ec495851f0875 0x20fc3b1448f8996 0x26a61fe841b091a) (w 0x32245dd816915e9 0xb944d44a418b26 0xc2c985190a6e 0x2cc24787569353))) (q (q (w 0x123e1fe88690156 0x35ce47c847b0d81 0x14f44d4848f0e95 0x164c28c853705ca) (w 0xfbc7ee448f8006 0x12c425c831106ee 0x14dc0a0848f1f8e 0xb1c20a85191912)) (q (w 0x123e00185930a7a 0x17fa4d4c9db0ead 0x258616981d112c2 0x21cc2468267023a) (w 0x26a43bc8f750eda 0x164c28e853d0cba 0x1afa3b6c5df0006 0x28ac20e841f0696)))) (q (q (q (w 0x24ac164843b0072 0x147400383fd0996 0x3db2164c04d0a7a 0x99c17282230252) (w 0x164c1fe8625083e 0x150e2a184388c4b 0x1afe11882c90ead 0x1a1c2a281b71c95)) (q (w 0x245401c82a5128a 0xff4265892b0592 0xb26026853d000e 0x2efc0a690031369) (w 0x1e0c15289450402 0x2cc35f82c90faa 0x14741fe86250156 0x14f43b6848f0006))) (q (q (w 0x2ecc1bb42c98e96 0x18922a2c4b10972 0xbe2312c0030162 0x17dc7e38e170772) (w 0x1dc42b7876907de 0x164c24782c90c4a 0x14f416380070006 0x36b447e4003809a)) (q (w 0xff47f042c98462 0x123418b83da891f 0x370c1fe841d0872 0x194465c84c30c5a) (w 0x35bc18a43db891e 0xc585848f80e2 0xf6c052804d000e 0x1c41db8ea88c4b))))) (q (q (q (q (w 0x10c418a8d6f17a6 0x194465c80a50006 0xf6e1ed86250c5a 0x130c700806b1d95) (w 0xf0c27e84f5023e 0xc540f285cb0bfa 0x21ec24f841d014a 0x1c1fe83db1486)) (q (w 0xc026853d058e 0x8946d688f887b7 0x22c446c46258006 0xc5405d80b5001e) (w 0x12340388d6f1242 0x1f4c2ba87a9083a 0xc00383fd195a 0x1afe026853d07b6))) (q (q (w 0x35bc0388a3b1621 0xc00383fd062a 0x1db6052804d0a7a 0x1f4c2ba848f0f51) (w 0x189435f80a50eda 0x1341ed8003000e 0x1c808887a8c4b 0x269c31283db009a)) (q (w 0x2d440c243db8006 0x159c3d646259242 0x15bc3ef46bf8aea 0xf6a35fc6bf0f56) (w 0x3a741bb45318a62 0x12c425c861714e2 0x14c409f8fc119c2 0x3fd2001c00307b6)))) (q (q (q (w 0x3fa43ac43db962a 0x287a298c04d0006 0x22c60ae876d9182 0x1d7247ec1cf02d9) (w 0x15ac3ad49a98006 0x15ac3b849a99352 0x22c40b649db8ee6 0xc28c882902c2)) (q (w 0x13400389a90a62 0x5ec1348e8282c3 0x14c428c88b482db 0x1d720bdc74b0a7a) (w 0x152c40048b58ad6 0xc003817b13b6 0xe026853d02c2 0x14c2026c0710f5d))) (q (q (w 0x1eb2001c003134e 0x1c920b0c7af0ad6 0x5ee79e82230262 0x1bf46d284790871) (w 0xae47eb45318dee 0x1c96419883a8a7b 0x10ba400c5c70bf9 0x2b7c41349a9804e)) (q (w 0xa744e849db8ca2 0x13ea4e8c2cd043a 0x7fc1264a1f973e 0x10fc68388629457) (w 0x12ec1bb4a3b8996 0xb7c7e882e295bf 0x39dc0d08148962b 0x5f41584b5182e2)))))) (q (q (q (q (q (w 0x7060e081848563 0x2e7e0ae86351bb5 0x2f4e0fb8fcb0bfd 0x2722656c0030ea5) (w 0x26c24e4c5190282 0xa742d6855d102a 0x36d4301880b0d02 0x364a4d8c6350996)) (q (w 0x23f47524d078c2e 0x188458e8e7891fb 0x3ec40bd4d7d8c36 0x9ac13d86dc82f7) (w 0x100c325848084d7 0xa0436e427b899e 0x34445ad448184de 0x80c10e4d118b32))) (q (q (w 0x158c30f8d709b4b 0x202c18b85ad053a 0x18d421d843f10c6 0x16b452c84389b5b) (w 0x218a52cc6871016 0x293c1bb4db59ffe 0x132c405887c9ba3 0x8fc01d843e90fb)) (q (w 0x45c166403b8192 0xc5c2d688649baf 0xdda432cd831d4a 0x5744d84ddb8612) (w 0xbea700c74d1363 0x31455346ed8dda 0x3896152887c954f 0x396e1b8837309cd)))) (q (q (q (w 0x3ada734c25d052d 0x2d145c74e79880a 0x24aa5c7ce4309f6 0x202c343814b1e9a) (w 0x3a7615284cb1212 0x6bc14f84a31125 0x13f40c484c9098a 0x86c63682d3059a)) (q (w 0xf441008277023a 0x23e46ad8d4e9d6f 0x353e05280bd04ee 0xb3408b89ed01f5) (w 0x5746b88c65053a 0x188420682770c6a 0x356e25b84670852 0x1d5a669c0cf19a5))) (q (q (w 0x16826a7cd4f1ab6 0x31922d0c0bd11f2 0x3a6adc4670c6a 0x10343108d5b1aa6) (w 0x356e2338c5b1576 0x3b1e2618cf70e9d 0x356c0628edd8876 0x119c2d08abb07f6)) (q (w 0x3a2d0cd4f096e 0x356e05b8d4f817a 0x16863a585a10ead 0x262a50eca1d15c5) (w 0x190c6e24ae384ee 0x1d326e2c6851356 0x2b8c3c44ef995c6 0x1d745568f529e63))))) (q (q (q (q (w 0x29477c4aad822e 0x10346a98e0c9e7b 0x3cf455d8c5b01ee 0x2127b6c4670b42) (w 0x21447304f7180f2 0x2dc7b68467001e 0x119c07a4f75817a 0x1d2c7b68f7510a2)) (q (w 0x103421880dc9edb 0x3dd62338f3d1576 0x14227bec3871f7d 0x3df421d84c3155a) (w 0x3dd402480470ac6 0x184c1fd861d0816 0x168479e8abb18b6 0x3db40628467096e))) (q (q (w 0x99c58a874e8b43 0x37c7638821043a 0x31423384b7014a 0x2aec1fd8edc9e7b) (w 0x119c25b85a11e7a 0x1d5c3a58f6d018a 0x2b643858fc28b43 0x119c25b88e10a22)) (q (w 0x2ef45e880e49dbb 0x18d425b815d1dba 0x2ef62d0843101cb 0x21443b182771899) (w 0x3b7408b8bbd0e9a 0x1d2c3ab85a18b42 0x2f461898d4a977b 0xdda79ecbbd1959)))) (q (q (q (w 0x38943c44f6d95b2 0xb8c0e38abe9eeb 0x2dc2144f7f85c2 0xc0c68683689f03) (w 0x18c429e4f959992 0xc0c69d8cc68a7b 0x2b47034d3b8b26 0x3d942598ae09f4f)) (q (w 0x18c47bc82b91cb6 0x344c1fc4e5b8ca2 0x3de61818f9506d2 0x3e56259840b084d) (w 0x20ea7dfcca511f1 0x3f6c16e4fc18966 0x19ac2fc4fc390e6 0x99c4c580a50852))) (q (q (w 0xb546f585cb0c26 0x7dc7cf8fc3157e 0x3f36052898a9f8f 0x3f0a7e3cfc70e9d) (w 0x37ac7e04fc383ee 0x2d243a686311eca 0x3f0633b84ed0862 0x12cc3358d3109cd)) (q (w 0x3f1c7e044e78d26 0x329447c8e949a63 0x3f06259840b13b6 0x23ea698cd310e9d) (w 0x18841224fc780e2 0xf7c5e94fcf8c26 0x8741fd8b6697a7 0x2d425b3c8210876))))))) (q (q (q (q (q (q (w 0x2d464bf85f90b26 0x52c3ad8a3f0ea1 0x1afc60e802b02de 0x209c261883f085a) (w 0x172c309869309ce 0x11a4276843118d6 0xa2c43f8809157e 0xa4c7cf80ef01da)) (q (w 0x3f0c3ae44e78eba 0xf4c3d644e789ce 0x3f7c3ae4c6b8e86 0xa443a544e789ce) (w 0x89a7e1cfc31fa3 0x6041624fdb826e 0x20246f54fdd82fe 0x96c3114deb8526))) (q (q (w 0x20fc4ed851b052e 0x370c7b284b30816 0x9dc3bd425b8ca2 0x12cc12d86709fc3) (w 0x267a12dc6511eca 0x194c6ed499f82fe 0x10ba0e1cc5d0386 0x209c5708fe98722)) (q (w 0x49476e4ff58ca2 0x400e30c84269fff 0x404631888c104b5 0x70a7eccabf1fb1) (w 0x349c0c250139386 0x185c32a882915f6 0xaec65e46558b26 0x405e7fd8c9a9a4f)))) (q (q (q (w 0x208e3858ffb1045 0x1c2c80b82671f9a 0x1d8a7fdc4b708ce 0x386448082fd0e26) (w 0x342a7fdcffb096e 0xddc14b840b04ba 0x1de460a883b13b6 0xdda14bcffb096e)) (q (w 0xfac2834ffb982a 0x1c2c7fd837709d6 0xd1a7fdc4b708ce 0x1c4c3c780e51c3a) (w 0x3a8447582fd0292 0xfbc70c82f91202 0x12dc21882971ff6 0x119c05f882281cb))) (q (q (w 0x172c3b14297896e 0x18940f282971516 0x3a411c4b71c26 0x102c21480b7114a) (w 0x118c75084eb0292 0x1c8e3678722914b 0x276c27090070d25 0x1d8c25b883b0b92)) (q (w 0x2fc7718c5a9203 0x2a2e25b8467195e 0xf8431281e5201d 0x240625b89011c26) (w 0x2f4625b8ca517a1 0x2d6a32ac6550385 0x372c50a4b5b88d2 0x119c09285109b97))))) (q (q (q (q (w 0x119c05f8ff49dc7 0x36c467b4ffb896e 0x35342cf84b708ce 0x342c6578e689b63) (w 0x39a625b883b0816 0x144434c8d1306ed 0x1a6625b8467024a 0x3dc600780591ee1)) (q (w 0x403e233812515b1 0x401a693c5d51a4d 0xecc6868819195e 0x405e27084670a0e) (w 0x174c0b1833d0ac5 0x3b8c6d8900482c7 0xd4a19ec651096e 0x363c0b045d3984e))) (q (q (w 0x20ec6938abe82c3 0x7f40b74c27896e 0x3a340a48e6702be 0x3ac309800f0246) (w 0x2c7c28880bd016e 0x276c41d84671fea 0x228425b8651200a 0x3fd428880df200e)) (q (w 0x20ec2338ffb1afa 0x12dc328900513b6 0x10b6309842c83fb 0x1a6625b900f0d31) (w 0x1902693c155157d 0x99c674446b88d6 0x2f42674c6710852 0x12dc8028d130c32)))) (q (q (q (w 0x401c74689b897a3 0x35f625b883b13b6 0x2afa312ce130c49 0x4944704d8f83d2) (w 0x36c615486dc91c3 0x21cc2cd8c591fc1 0x99c41d4c5984ce 0x47427b82cd091a)) (q (w 0x32e46e184c3053a 0x202a709c6510eb6 0x28fc53487fd0472 0xf2c1e2836e9ccf) (w 0x414087827b09ea 0x5c354869f171e 0xec73c898b0436 0x4845324e8d8402))) (q (q (w 0x401609087489feb 0x13f280cc1ab04d5 0x40761e5901b8946 0x324280fc26b05a5) (w 0x40443b24c9188d2 0xe946c08328a023 0x8ec495854d036e 0x32440586871356)) (q (w 0xca62658da7054a 0x10b26c0c5df09cd 0x23047eb442d814a 0x35040074da78c62) (w 0x33e475081212043 0x1d343a8873308d2 0x28643018fd2a047 0x39261fd8e48a04b)))))) (q (q (q (q (q (w 0x286650c86030ff9 0x409e1818469084d 0xdda801d0030ce1 0x10d4431416382c6) (w 0x218e2d78b5d1fa6 0xb4c16681d91f1d 0x406e1e7901a9fa7 0xea794ce791e51)) (q (w 0x39e43548f291042 0xf3c25184f49e53 0x16c41928836a053 0x40b62658a1ea057) (w 0x40be34081bb0b79 0x1bd2818c6031016 0x10ee21c843b0072 0x1bd637e87272061))) (q (q (w 0x181c819cfad087d 0x13da81ac7fd063e 0x383a81bc4c50926 0x53430384030b7e) (w 0x34c281cca3f0ffa 0xb1c3f7903b9b02 0x17f42e38fd8a07b 0x1dc2820c1f7207f)) (q (w 0x123481c9041207a 0x13dc72183c3078a 0x1d2281ec5df09f6 0x3d4035811b1b02) (w 0x99c4c580a501e2 0x1d2c0fb811705c6 0xb8414e8d91018a 0x13b4050903d022e)))) (q (q (q (w 0x123481f4d8183ee 0x364627d84f70786 0xa746c8811705c1 0x3604733875b10fa) (w 0xb1c81d4d8183ee 0x17f281dc7631ccf 0x3f643a88fc70396 0x26fc10d503d83ee)) (q (w 0x3dfc09481171102 0x8040388fc702f2 0x7dc6c0874b0ea2 0x1d8a4dfc4ed0142) (w 0x3d926c0c1171f3e 0xdcc1c8898b085a 0x209c41d8ae104ce 0x10c432889db1012))) (q (q (w 0x13dc2468763085b 0x3d9627689bf1b02 0x3e7c1eb81210e69 0x13ec7b287790ee6) (w 0x13b405089bf1b02 0x444087898a9ecb 0x31b41e884f5207f 0x13dc2498b36a083)) (q (w 0x3e9c3ac4b3789f6 0x2cde1008b371e52 0x3e9c07c80c51475 0x1d443ac806f08d2) (w 0x410459b8117090e 0x1d7473c82010076 0x2843a589bf1eca 0x26c43ad406f89da))))) (q (q (q (q (w 0x1b3c81a8a3b8e9a 0xf0c246903d171e 0x147a59bc4fb09ee 0x86c21c808f002e) (w 0x26ac40588ed043a 0xb8c1708267053a 0x1bc81d8b37022e 0x13b4050874b03ee)) (q (w 0x1e2472d87f48a3f 0x1cdc0908f9e91db 0x396c80249ab8f1e 0x23b41eb89ab1646) (w 0x360421884fb09da 0xb840e68abe91db 0x1ac090808905c6 0x2c8c3a649ab83ea))) (q (q (w 0xe40654b37822e 0x81441086bb0872 0x124c10e86fb0c16 0xe68148111021e) (w 0x1d644d888630eb5 0x147c476875d0e9a 0x384c3b1406f80de 0x1bc1e290390e9e)) (q (w 0x147e27d8e430bbe 0xc3d188591a61 0x62414f89648d77 0xb4c1668017035e) (w 0x9dc100898b0436 0x80401d86bb0df7 0x23dc4e248219cf2 0x189423480711d42)))) (q (q (q (w 0x2084476c74b0ea2 0x13dc246806f0a3e 0x208608e874e8a3f 0x208228fc06f0a3e) (w 0x100c37a48f780de 0x54c39185bc8deb 0x3240db87fd1d16 0x245476086871016)) (q (w 0x177c037874f054a 0xca43a745bd8a3e 0x177c037851f0b7a 0x1b4435380ca8a3f) (w 0x40d45348037080a 0x1e6c065ca3f0ffa 0x1bc3d1877b04a6 0x18c412d45bd8a3e))) (q (q (w 0x1fba353c7630e9a 0xa743534723a06a 0x13b42188277059a 0x147c03782170d4f) (w 0x24562de811d0b7a 0x370c36790350f0d 0x2a6c166829d0dfe 0x276c338901104ce)) (q (w 0x1c8a4e2c4310ca2 0x1bfc16486cf044a 0x124c4e2878f0ef2 0x390c1e2848d09da) (w 0x245441084fb09ee 0x16f628f806f0b7a 0x147c2de80cb1475 0x369c5da87668197)))))))) (q (q (q (q (q (q (q (w 0x30547e083771a62 0xc3d188590ef6 0x147c06586a70b7b 0x16f408e821700de) (w 0x1c8e037851f0196 0x24563bc89db2021 0x27160f285cb0bf9 0x1ed416484691989)) (q (w 0x2fc18a89c50f1e 0x13dc1e1848d122a 0x474276843109f6 0x147c03785bd0e46) (w 0x6bc1ec42c98196 0x2d1413b8aed059a 0x287c2ef874f172a 0xbd22dece4309f6))) (q (q (w 0x1d9c03882f5817e 0x40ca391c7910ef6 0xd9c3b883170a2a 0x1dac3b280711362) (w 0x407a3b5c76f0ed2 0x2fc18a81ab07b2 0x1bfc37e86cf0ed6 0x390c50f85df168a)) (q (w 0x1c8c5ca84fb0786 0x147c06580030b7a 0x353a164c2c900de 0x1c46cd8d410132) (w 0xf663c888590ef6 0x32c1648117023a 0x32e03780030a3e 0x1bc3a742c99c76)))) (q (q (q (w 0x80401d86fa8a3f 0x3f4a2dec51f1cf2 0x2fc37e83152032 0x1bee3ae874b0792) (w 0x1bf47e9881104d5 0x13ec81b86fa8e47 0x32c28f85bd1c86 0x7b460f852e8a3f)) (q (w 0x109c3d188c105ca 0x218c28a815b1152 0x2dc3cd800f1632 0x23e439c80f708f6) (w 0x1e740388ea107ae 0x1e643c888590ef6 0x10a472480f688f7 0x3da297c46900e2))) (q (q (w 0x31e45b345bd91f2 0x1bee3a8846900e2 0x1bec0528fbb0439 0x2bb416681af03b2) (w 0x14bc3a846fb84ee 0x1dae05f874a8a5f 0x1d741e486fb0a5e 0x147c164847b206e)) (q (w 0x13ec27b8e43091a 0x23dc065806f0006 0x3714155848080df 0x21043b38e8d015a) (w 0x1bf41b78f2919fa 0x147432e8593134e 0xf141e18c6d1c86 0x13dc249848d09f6))))) (q (q (q (q (w 0x1bc636875d0197 0x9dc056898a8593 0xdbc794874b08f7 0xf1424982c9134e) (w 0x1bc27d84f71c86 0x13d41e185fe8593 0x1ce43b381f9207e 0x1bc2c989a7137e)) (q (w 0x1206164811b023a 0x2843a590410eb9 0x4743a7848109da 0x3e7c3fa42c98592) (w 0x147e65a874a8903 0xf0c2468cfd0e61 0x269c2c984fb09ee 0x47459b874e8a5f))) (q (q (w 0x14be164806f0a5e 0x2e7c41487d90fe9 0x1fa428c88651b06 0x1e241b786d3206a) (w 0x390c63683c50926 0xd2421884fb09ee 0x10e418c80388927 0x444087821d0c16)) (q (w 0x1d2a01cc3d109ea 0x1bee27681118142 0x1dec3b380bf1251 0x4743ae80390df6) (w 0xb24037852f0926 0xb260e882d28073 0x1e4442c83031a91 0xda2249c59319fa)))) (q (q (q (w 0x1343d7830308d2 0x1bee01c87508a5f 0x1cc618184691a91 0x1bc27d83c30df6) (w 0x20fc19487b48df7 0x40fc3a5476f8bbe 0xf0c39887508fb3 0x2843ec884189ea)) (q (w 0x1bc27686fb1042 0x1dbc24947d98072 0xf623b7c7310006 0x21021ecc0032046) (w 0x45c08d83d9091a 0xe43ec86fb023a 0x2843cc403980de 0x269c088876680df))) (q (q (w 0xecc75c81c287b3 0x7dc67e85f90786 0x224449446fb8b26 0x1e423ecc7890ee6) (w 0x1d32420c7690142 0x366c04c80bd2042 0x218e08b846900e2 0x16fa432c0c71e29)) (q (w 0x384428a814d172e 0x10b471a4891956a 0x40ec216c4ed0862 0x1d7247bc0390996) (w 0x123427e83d12076 0x1d3c01c84cb11ee 0x2456088874e91ef 0x1d6a47bc4ed11ee)))))) (q (q (q (q (q (w 0x1d643288cb91122 0x132c26184311c6a 0xe42ef84c50992 0x23dc75b875c9123) (w 0xa7c78249bf9122 0x2716412823f0546 0x28ee3a580bf0629 0x2ad436d81b71861)) (q (w 0x9ac7e94a3f9c22 0x40745b3c6fd1633 0x2e3e3ae8a3b0356 0x2e3a5cad01d147d) (w 0x131447b89bf1122 0x2582448c0390992 0x20fc538848d04ce 0x38d447bc5930ca2))) (q (q (w 0xe421886fb0e9e 0x399434946fb9122 0x1d7466483d1203a 0x258628e865d0e9e) (w 0xd541a7801505f5 0xc7c711823e85f7 0x1c8459e82fb086e 0x132c74886db0dde)) (q (w 0x26fe1e884c50992 0x29fe0a5851914fd 0x131426484c312c1 0x1d6a4b0c4311c6a) (w 0x10dc18f823f14fe 0x13f41c0834f062e 0x14743ae89bf07a2 0x1c8414f86d494ff)))) (q (q (q (w 0x10dc18f85c1104a 0x17c41a781d503b2 0x26fc1c283810bd6 0x170610084c90996) (w 0x1bec001865d14fd 0x26fe01c88910402 0x1fd41e885c109f9 0x197437d8961137e)) (q (w 0x147401c84cb0006 0x23dc3bc45c19122 0xf6627689a707b2 0x4441ec8b8f0e9d) (w 0x132c27688910b82 0xf6601c84c50992 0x130c2188b791c69 0x2e543ad45c18072))) (q (q (w 0x194465c85df0eb2 0x2e5c7d18e1a8df7 0x2ad428a85b306aa 0x16ce1e8831f1c22) (w 0x5bc44981291dd5 0x9dc0e881d503b2 0x4a4462489195da 0x5744488b910afe)) (q (w 0x1ccc03585b30eb6 0x1d741e88dc709fa 0x1314264874d0eb2 0x132426584c30df6) (w 0xf642e08039098a 0x82c32f45b38ca2 0x17063a6874b1476 0xe426183d90b66))))) (q (q (q (q (w 0x16ce01c84311c6a 0x197e17d86ef1d21 0x45237dc34f0702 0x13f437d8317063e) (w 0x2de447b875d07a2 0xe426180030e9a 0x27ec2d9851d07b2 0x47442541158072)) (q (w 0x45608a83d9822e 0x1abc34e84051ef5 0xd3c1aa801500aa 0x158a2d9c31f14ce) (w 0x4544fd46af8c2e 0x3de421641158072 0x1d741eb84fd091a 0x45c0908d310e66))) (q (q (w 0x212c3a7846900e2 0x45401c84ed0ea2 0x1bee81d86ba885b 0x2452425c61d1259) (w 0x3a2216c4ed085a 0x20ec67482671e0e 0x3f4a074c6510862 0x128e13b84a30dfa)) (q (w 0x10b427e848d01d1 0x4543a884690402 0x2dd457640e98072 0xda428a82e50a56) (w 0x19742ef8cb90eb6 0x194426284c90986 0xe43a8807108d2 0x3f4a295c3c3022a)))) (q (q (q (w 0x1d741e786fd04ee 0x13243ac80e90a56 0x3a601c842d098a 0xf0c3ae84a309f9) (w 0x1d44074873111ee 0x45401c84c50992 0x3ec47e940e9885a 0x47407443cf8dfa)) (q (w 0x2fc76540e9885a 0xb1c3a8874b00e2 0x6ac80d8b668947 0x130c2518a3b0eba) (w 0x45401c84c50992 0x38d41ec80e9085a 0xb32074c0390862 0x10b614e83d984ee))) (q (q (w 0x85c16384cb0d4d 0xe426180e916f2 0x5bc6bb875a8947 0x5c09481351a7e) (w 0x1a5c10e821b0b5a 0x224c14e86c70406 0x7540ec82cd1d22 0x2bb413b901b03a2)) (q (w 0x18c426284c90986 0x1d3403884a30eba 0x3a45bc86510ea2 0x75601c84c3022a) (w 0x1702251c8630ea1 0xe426184a303aa 0xe471a80e9022a 0xa7412d40398862))))))) (q (q (q (q (q (q (w 0x4567338fc281d3 0x120409084e71ef1 0x4541ed8161009a 0x15ac2a084ed0cee) (w 0x1fd2026c0390ade 0xe42b587792076 0x1c47fc88fa83ab 0x39f43a88593157e)) (q (w 0xe42b785670eb2 0xf6c6f7852e84b7 0x12062b7856b0a82 0xf7c1f38f9506ed) (w 0x1e643c884930606 0xc240825b10b2 0x96e01c856f0ace 0x1e72026c04d03a9))) (q (q (w 0x132c02687670df6 0xe42b5856f04b6 0x7565f08724809b 0x11a46898d0d07f1) (w 0xf6c0b087311992 0x13b40ea8f9f0242 0x1d620eac1150072 0x2ccc3ae85711992)) (q (w 0x754261875b0c5a 0x7560268039022a 0x7dc71a8d910eb5 0x1340ea875d0862) (w 0xc0c375836483ab 0x2724234807119f2 0x15c43ac875104b7 0x1df2249c0390aee)))) (q (q (q (w 0x1d6a251cb0904b6 0x75602681d50926 0x1e62249c5770f69 0xe452086bb0aea) (w 0x96c3c844e78cee 0x14ae2b885770f32 0xe42ba80cb0f31 0x40c46f340cb8996)) (q (w 0x14c4038872706ce 0xf0c06588590f22 0xec27d84f71c86 0x139c3d184cb143e) (w 0x1dec100852b0f3a 0x1340ea87670f36 0x1d6201dc0390006 0xe447b804d8ace))) (q (q (w 0xe42b5875d0076 0x7446f785fc8197 0x32e414e84c305a2 0xec3ad85c31b86) (w 0xde41e741d58ca2 0x13ec1bb84c9098a 0xf0c1b28f95075e 0x1c439883031022)) (q (w 0xf6c0b087e908d2 0xec01c87870ee2 0x3c2068f8086f3 0xf3e7508367066e) (w 0x139e3c485770ef9 0x1d42297cfef0071 0x1d7401c85318aee 0x1da2297c52f04b6))))) (q (q (q (q (w 0x2c143b9825b0aee 0x75429783788b83 0xca472640cb8196 0x15bc2b585411486) (w 0x1cc43b7877c83ab 0x13ec27b83c3091a 0x9dc7e68d3a8a5f 0x132c3c787b508d2)) (q (w 0x15bc01d81d50a5e 0xca43bc41d58072 0x15ac01d81d50eca 0x12020eac0390ade) (w 0x15ac0ea87f50996 0xca20eac0cb0072 0x1e1c3f786bf0692 0x80474e87628903))) (q (q (w 0xf0c24683ce8a5f 0x11a403884fb09ee 0x14bc3c78b110996 0x75406580390902) (w 0xd3445343cf8076 0x132c19482a509f6 0x86a194c7870fde 0x10e2240c20104ee)) (q (w 0x13ec721834d0dea 0x1e3c3be84cb205a 0x96c64481290902 0xe41e785930652) (w 0x177c0ea80cb0076 0x1de47128770869b 0x32c01d834d0eca 0x3dd43fa434d83aa)))) (q (q (q (w 0x15dc29784a2879f 0x32c01d8039079e 0x17040ea834d06f2 0xe40ea834d06f2) (w 0x1be4d3806e8077 0xe42b389a70eb1 0x17241d889168197 0x29c44e186111232)) (q (w 0x7563289015107e 0x1e6a065c0cb0075 0x2fc247434d8142 0xd341e7c84106f3) (w 0xe4276806f0aea 0x123e065803b042e 0x7543ad83791619 0x177c19441d58072))) (q (q (w 0xde47128b0a8653 0x7541948f590072 0x123c065803b0072 0x269c1bc8b1083ab) (w 0xec01c81d50f0e 0x29f448640cb8196 0x5843ce813f0522 0x7562a0856b07b6)) (q (w 0x284194c52b0f39 0x13b401c81d5069a 0x49a050c0cb0076 0xc540ac817703c6) (w 0x75605f80711b36 0xe427683db1c72 0x22d401c41e3858e 0x383431343158eb6)))))) (q (q (q (q (q (w 0x78c18a89c90ac2 0xee01d80cb0142 0x2860fb8f7f1f8d 0x32e3cd85670f31) (w 0x78e01c86bf0142 0xe41a6c56f0ea1 0x2d6c7ca8ffc891f 0x187418184690e62)) (q (w 0x1d6c24783030a6e 0x45c0f1848f8b26 0x2c3401c41e38076 0x1e642ba87908947) (w 0x128c050874e8a57 0xf3a050c03b022e 0x13b410b806f0aea 0x7dc5f482e280df))) (q (q (w 0x2204086821a879f 0x4a41e787670402 0x28412d85931912 0xec03781170862) (w 0x1dea037c1e30072 0x47401d806f166e 0x212c5ad403b8076 0x3e541b283af06ee)) (q (w 0xc0c23480710e62 0x2861ed816100df 0x3fba0f1c03b0629 0x1fd21e7c0390076) (w 0x14c43ae44938926 0x78c1e7825b0947 0x17e201dc03b0072 0x2afc7e58bd30bba)))) (q (q (q (w 0x23ec0fb811502aa 0xe435f80cb00e2 0x12ec1fa40cb8076 0x3fd42fc83b30386) (w 0x4562c981f719fa 0x4543cd856f0f21 0xe427680cb00de 0x7dc29540cb8076)) (q (w 0x28b4069800f1cee 0x2b7a08accd302ba 0x3c5d28ea11f2a 0xde43978d3f15ca) (w 0x334c08a846900e2 0x794400411582ba 0x10c408a41c38c4a 0x45601d80cb0072))) (q (q (w 0x4540f1c9c91ae5 0x32e01d84310196 0xb1c21880e90599 0x17244e140e98c62) (w 0x3a41338c590ce2 0x3a616382310ca2 0x391470e81ef0291 0x3a842de80b7001e)) (q (w 0x290c26584f7091a 0x32c2768d6101d2 0x1afc431807108d2 0xbd401d82310072) (w 0xe435f803b00e2 0x1fbc2b787b481d3 0x1dc42b78768822b 0x3a624780e885eb))))) (q (q (q (q (w 0x366a1bcc9b11615 0x21ac00780bd024e 0x13b4669837915ca 0x57406582c70072) (w 0x32e01d80e904a6 0x2c041128cd315fd 0x78c01d80e90196 0x32e01d843101d2)) (q (w 0x3a63ce856b0f35 0x3f9a0f1c0cb0629 0x1c4129cfe30566 0xc5671c815d0652) (w 0xca63ce85710f31 0xe40f183150075 0x26c458343158196 0x34fc00781391162))) (q (q (w 0x334c0ea807115ca 0x38e40f1803b09da 0xc5416380cb0072 0x22a446088fc8073) (w 0xee4414825b0682 0xe47528d830a32 0x10c401d80cb03c6 0x324419884ea8073)) (q (w 0x32bc38b870d0816 0x38641f78463017e 0x12dc688403b896e 0xfec6a540cb88c6) (w 0x130c1a787fd05ca 0x119c288850b0786 0x75618f84b7024a 0x167c80b8e6906ed)))) (q (q (q (w 0x12dc6a6883b13b6 0x3fec3098d7c83c7 0x10c1af425b963e 0xe43ab431586d2) (w 0xf3e7ff874e86f3 0xcf434c43f586f2 0x1d3c247c4b7201e 0xfd61fa83790862)) (q (w 0x14ae708867f14d1 0x3b4433c84330c19 0x29d2297c5151c22 0x8dc2974531969e) (w 0x16ca11bcab50a62 0x38f22cfc1db0bca 0x1c3c26a45c1886e 0x8e45348a750806))) (q (q (w 0x1a944328c2c89ab 0x179614f8f8f0db2 0x9dc23d80a7059a 0x8044738c2b1df2) (w 0x1d2a23dc1170462 0xb1c1528901052e 0x400c05e8c1c852f 0xb341338c9b19e6)) (q (w 0x45c23384b7052e 0xd2447642979dba 0x12dc76e847b052e 0x40ac26a8ab4852f) (w 0x11ee15287f50f6a 0x384413b859f0595 0x22ca26ac7f50f6a 0x1ebc2cfcb5d086e))))))))) (q (q (q (q (q (q (q (q (w 0x11ec11e84d50a5e 0x3cc226ac2010072 0x31439d80a50b3e 0x13543b182a51a32) (w 0x135614b8231155a 0x316c0628bd701ed 0x1ed4447831f0a62 0x22ca297c4670006)) (q (w 0x16bc2cfcb5d0b82 0x11ec29782370f5e 0xa943b142378072 0x48c57e874888f7) (w 0x1fd43bc8eb3022e 0x1dcc57c859e8a5f 0x167c6408eb28b3f 0x135411b847b0a5e))) (q (q (w 0xfd4163829704b6 0x153a11bc37908ce 0x1d6214bc601086e 0x24040724237846e) (w 0x394480882281cb 0x386462982f881cb 0x2ad4627852a88f7 0x1d64454847b0ea2)) (q (w 0x1356218829d0e9a 0x3b442618fc50a0d 0x119c25b870b0ea2 0x23ac19888a48a57) (w 0x386417c847b0076 0x10c4295803b87de 0x12dc26a8677096e 0xee25b803a85f3)))) (q (q (q (w 0xfd416382f901c9 0x383217cc23706f2 0xcc652f80f9016e 0xb1c233825b0ec5) (w 0x96e17c837907ea 0x3c3a58aad0469 0x3a842de80b7017e 0x119c3a68d9d00e2)) (q (w 0xbe412d8759096e 0x8d61bc83f5046e 0x32c70c87130075 0x12dc11a83db0d7e) (w 0x317201dc43106f2 0x1d5c065c4b70caa 0x8de613833c846b 0x3e64170425b83c6))) (q (q (w 0x96c3d18125162a 0xe411a8379096e 0x1e5c66487dc85f3 0x33fc29a866c867b) (w 0x13ac55f86531f2a 0x4948078cf7162a 0x12dc12d87a308ce 0x8d421882f9067a)) (q (w 0xb1c0f142358072 0xec11a83790ec6 0x285411c8554846b 0x1a0c3008e0e85f3) (w 0x16bc17c433d8b5e 0x1bc3a8831f0eba 0xde411a803b0196 0x1dec763902485f3))))) (q (q (q (q (w 0x119c25b81d50f3a 0xec065806f0ea2 0xbe61bc823505f2 0x7563ce81d50f5d) (w 0x1a0c3008e0f0ea1 0x32c03781d50b5e 0x8d41bc82f90076 0xd3c17586a483ab)) (q (w 0x14241e18fb11c82 0x30ac18f8ed10986 0xa945a08a670402 0xa5c45942f984ea) (w 0xbe43d785af102e 0x2d0455689b502da 0xa9468c820114ce 0xf0c0ec85ee82db))) (q (q (w 0x130c01b85091cb2 0x16bc50c8a150aaa 0xc7c15382a10f12 0x28546278554852f) (w 0xc7c14b875d0b5e 0xa5e3a8829d08ce 0xfec53a80c501f1 0xd3c02782e51a96)) (q (w 0x130c28483c306aa 0x119c25b831f1da2 0x5b455682970ea2 0x14740378467096e) (w 0xde406581d5046a 0x161c554416d8076 0x396436681d90db6 0x28542aa803702a2)))) (q (q (q (w 0x16bc719831f075a 0x1ea20a8c2a70542 0x2842b780cb00de 0x96c4478a788143) (w 0x75606580390006 0x7663b989fd0f39 0x8d63b489fd0f21 0x76411a8ec71431)) (q (w 0xe4050816d03aa 0xde423380cb096e 0x36ea0eac03b00de 0x223c3bc8abb027e) (w 0xcf43ae423588ce 0x36ec657425b854a 0xa5e3b48887027e 0x96c3ec81510679))) (q (q (w 0xb1c0f18235052e 0x5b4001806f03aa 0x32c25b80390142 0x404a01dc03b06f2) (w 0x4fc3a540a19a46 0xee01d875a82a3 0x3422072c0e503f9 0x12c1a0416d83a2)) (q (w 0x16820eac5590ab6 0xf3c247876703fa 0xde401d80390862 0xde433b80e483fb) (w 0xec01c8f3d01cb 0x37720fec1fd058e 0x8b211ac61d0c26 0x248212dc673165e)))))) (q (q (q (q (q (w 0xbf412d871702c6 0x1864310861d0816 0x12dc55d8c5b0c26 0xfbc0e1416388c6) (w 0xf746b588d88387 0x8d42ae8367163e 0x3c19b815f00c2 0x70c0b180b90182)) (q (w 0xb1c072876282c7 0x99c6eb40e587ea 0x3c1148c7f0387 0x2f3c62d86210616) (w 0x12dc2338caf1516 0x39415281fd06f2 0x3960fe80bf07ea 0xc2c0078c650e99))) (q (q (w 0x2f3c62d86130c42 0x12dc2338caf1516 0x2fc07281fd06f2 0x12dc0b140e583fa) (w 0xec0fe80e508c6 0x78c5de40e586f2 0x8dc072803b0072 0x32c01d8039177a)) (q (w 0x402201cc37901ca 0x102c0078ddb02be 0x2aec62d8613081a 0x119c05f89c90a32) (w 0xec07283790072 0x1e4450c879c8073 0x1a1201dc4cb0f36 0x2fca065c64d0552)))) (q (q (q (w 0x217a072c57305da 0x1164223416381ae 0x3b5c12141e389be 0x19e0338f1683fb) (w 0x199a0a3c0c1028d 0x114c2234235893a 0x130c34342378812 0x96e1218ec3053a)) (q (w 0x2b0a14bc41118c1 0x300400742f98b8a 0xde6487841c867b 0xf3e34f84990dfd) (w 0xfd6617839f10a9 0x298208fc11f09f5 0x97407f447b838e 0x123e338809f813e))) (q (q (w 0xdce329837315c1 0x19c412e881d01ed 0x233c247844906b6 0x1d5425885070ca6) (w 0xc3aa435b8006 0x1124006834289ab 0x19c412e809f01fe 0x18cc2478d36801b)) (q (w 0xd6c26a88cf001a 0x36258865306ea 0x27e3c980390f29 0x2aec245825d1039) (w 0x1d4c25886530816 0x3425886530ce2 0x3fe01c8752801b 0x166c1adc2930ce9))))) (q (q (q (q (w 0x1d7c2328752891f 0xc07f44658006 0x13ae196844681ff 0x14261d7838b06ed) (w 0x13aa295c2ed1719 0xcf2275c4dd08b2 0xf741968c0f1ce2 0x4d21eec4dd08b2)) (q (w 0x1374628452f8502 0x494591455988b2 0x111c30e85628b0f 0x18bc48b45638c66) (w 0xfb46ca80748b3f 0x2afc4d58f7f164a 0xb8c17080fb0526 0xfb609281f500d6))) (q (q (w 0xd0c2d0ca8d06ed 0x5dc5a88e1f01c2 0x5fc6de845d1ffe 0xb840e7847b0306) (w 0xdda070c12503c2 0x3841fb8e7b0962 0x2f62070c45d07da 0x78417081cf08f6)) (q (w 0x20d4630866d024a 0x30c06880990822 0x12e473d8d130716 0x49422e8dbd01c2) (w 0x3d463f88ee81c3 0x386092845d01c2 0x11ec0708d951be5 0x38622e812503c2)))) (q (q (q (w 0x2a220c1c4d90019 0xddc092845d157e 0x38622e818301c2 0x1cdc3c48a51155d) (w 0x112406288250efa 0x1cd22dec75f053a 0x1dd43b481d9155e 0x11842c382c70b7a)) (q (w 0x74416f83ed1b7a 0x19bc2bd8a5505c6 0x1374092850f075e 0x21fc131845d01c2) (w 0x49455f82e305be 0x78423d816e83b3 0x7640328df3004e 0x112406a80d1001e))) (q (q (w 0x38426e850f075e 0x3742070c45d024a 0x7662ac845d0306 0x78a070c12501c2) (w 0x183c59c41e38c5e 0x113424484e884c7 0x16d434343ed8892 0x15b46974489899a)) (q (w 0x173c19c8d7889d3 0x16142be8e828ab3 0x21847a684388adb 0x1f61de807c8b7b) (w 0xef631784df1665 0x50429d802102e5 0x1d4403687328b83 0x12c5dd406d81f6))))))) (q (q (q (q (q (q (w 0x188422346559ece 0xc3bf46798c2a 0x1c3ca46998f02 0x1b7c38f85908d4f) (w 0x1aee2658a188b23 0x27b2375c13902dd 0x334c0ae81751c3a 0x1bee13c821a8deb)) (q (w 0x82c33e8fdb1e91 0x26843a5467d9752 0x1c5e2728b4c8e1b 0x347c22f8ce50679) (w 0x143a393c3330c66 0xe041be472f88ba 0x15f42f482fa86fb 0x134e42184d28e6b))) (q (q (w 0x19a239dc4df0b3d 0x11323b2c42f091a 0x18dc06b89e918e6 0x1d923b3c4570812) (w 0xd3a3b2c2e50a52 0x29c218dcc2f0636 0x16e426947698ca2 0x2ac0598b3a8edf)) (q (w 0x1b8c0ef47718402 0x1b8e0558f2083bf 0x2ac3b9c4010839 0x1de625a8a4c8eeb) (w 0x10723ecc2671b51 0x137c39748019332 0x1b5437081dc8e5f 0x1b862488bf883bb)))) (q (q (q (w 0x200240bc4df14d9 0x1064334481d8956 0x20a6229842a9047 0x20d616f88b905c5) (w 0x3eaa420c49d09e9 0x210e4f58283025a 0x224a239c4730c79 0x1264139828715de)) (q (w 0x131427a463d895a 0x25546bc484b87a2 0x170c30b86570cb2 0x180c21e48559972) (w 0xd7c6f0891a90bf 0x3954143866486bf 0x2f421548638dbe 0x344482800e90d7))) (q (q (w 0x184422b844b19be 0x18f452b487f8c3a 0x15f432289431d0e 0x221e05f82288c7b) (w 0x223e74d80b111a9 0x1fea110c9cb0441 0x22960018891893a 0x13f242bc8570835)) (q (w 0xbe2453c3cb0942 0x6846fa42f98672 0x26a20d0c17f032e 0xed404248a98056) (w 0x181452b48b18116 0x233e49f8f4a918b 0xeee1dc83bb0891 0x235631983391441))))) (q (q (q (q (w 0x3dca33ec6370cf9 0x63416948d9896a 0xa7441248eb832a 0xcc619880f491db) (w 0x3012396c5190e59 0x161433448ef881a 0x80437d4585850e 0x23f613f8d008df7)) (q (w 0x5c2480c4d91a6d 0xccc79f490583ee 0x21ae182886a921b 0x3d6c1b483e5123d) (w 0x27400743e5860e 0x9fc6264027804e 0x16762ce8f76813b 0x12fa487c0d10899))) (q (q (w 0xfe248ac37106ea 0xc2466e49198762 0x24b612c82c4923f 0x24fe34384f105a1) (w 0x142c28884d91f89 0x295446c8c3e92ab 0x327a4aac45312aa 0x15945c64961867e)) (q (w 0x48404549a98afa 0x1a3c62a82dc9357 0x7a455f87089363 0x26fe26f88548e13) (w 0x323217cc63305f1 0x34741a149cb8b2a 0x115c22349db986e 0x18dc63449eb8812)))) (q (q (q (w 0xd024fdc45f13db 0x203232acf670caa 0xebe1d983af1032 0x36124fec1231cad) (w 0x16bc5254a198a2a 0x13e61eb84f8943f 0x3f5a510cb851859 0x3f52516c62f1992)) (q (w 0x169c0074a3b8c5e 0x111c18b854e8b4f 0x157a2a7c3fb0c0e 0x18cc19985190396) (w 0x3ce22ebc5d70bb6 0x137c60445db903e 0x29061b88d56903f 0x167e2e484e50b3d))) (q (q (w 0xcaa525d02f0d09 0x29361a78357006a 0x1334528c3c509e9 0x68e0d1807494ab) (w 0x2f12530c0d51e39 0xcfc6614a6d8c5e 0x84c06c824894f3 0x2f456240d98c6e)) (q (w 0x2a2e25a837694ff 0x3d8c449827d0559 0x191434288610376 0x122a156c6fd0dd2) (w 0x301a04dc4270136 0x73c48b448b8cae 0x1ba632886911b26 0x21a546c1cd00fd)))))) (q (q (q (q (q (w 0x15cc1ea4aa980ea 0x15f449c8ee687ab 0x186c122493985da 0x2bea122c6310d2e) (w 0x2ab62fe868d0cb2 0x19a43008a210ad9 0x15ac4c580a70cce 0xfd22b6c2850402)) (q (w 0x6640e043f5873a 0x311412641c184b2 0x18d40ae88150aba 0x3d8c0dd8974849b) (w 0x133c71988031496 0x1ac5bd49758c8a 0x10e43038fac955f 0x104c2424ac3887e))) (q (q (w 0x104e209865a890b 0x59232dc27f0f25 0x251a0b2c635067e 0x12ec3394947881e) (w 0x2a4e0698a928ce7 0x82c4d08aeb153d 0x9dc14287a09343 0x378a562c21b153f)) (q (w 0x376c29b4adf9182 0xea423b891295c3 0x1a1434181b10bc6 0x191461d83850596) (w 0x22e22f1c279120e 0x19a45cc1770422 0xf9c1b4406788d2 0xdfc449491385fa)))) (q (q (q (w 0xb4c1668669035e 0x271a572cb7d1702 0xd6a019c0350066 0x382c75640358b4a) (w 0x206a1adc593191a 0x169628c813f130a 0x199419383851221 0x199c23b8645120e)) (q (w 0x21c440183a90c8a 0x2acc6a18836864f 0x205e31788169037 0x244611e8b29047d) (w 0x190c3008cdb0d2d 0x2bbe6088c60938f 0x1a944a182eb12e5 0x16ec51e86dd06fa))) (q (q (w 0xb2c0c6866485d7 0x152411d497384fa 0xbac21982071f12 0x200c5a08531099e) (w 0xbaa219ca67063e 0x19fc73c87fd0806 0xc7c53384330552 0x1634178834e85d7)) (q (w 0xbc637e83ad0742 0xdf44a1837f1b91 0xe84737869e8867 0x100c202889305e2) (w 0x1c7c430843f0872 0x1b7436f86d91c82 0x14c60dd886085e3 0x1526152827f0595))))) (q (q (q (q (w 0x3a12006c4db0019 0x4943974af98302 0x243e208890e8e5f 0x20a2486c4591219) (w 0x13941d748298812 0x2bf62ba8c5e875f 0x215a57fc0d31b6d 0x18d4751485785da)) (q (w 0xf9603483e4962b 0x1cd231ec5710c79 0x15bc3f645e78bce 0xbfc1b447358f66) (w 0x136026875a963f 0x1e1a2d3cd330b4d 0xd92591c77d0ade 0x29400780491e02))) (q (q (w 0x2c4c50d8b049653 0x26407d8b2907ca 0xff4001807101f2 0xf96092846f000e) (w 0x3a7c04c8a2f07b5 0xf9462b807113de 0x1c20a846f024a 0x28be2b587ec87cb)) (q (w 0x3d2245ac8b50eb5 0xe0c6414b058272 0x1ab42bd8d249653 0x9e417284191f66) (w 0x28be51787f28833 0x88c3c681290de9 0x1e8413b80b11316 0x10f40628cb68deb)))) (q (q (q (w 0x106c1728365062e 0xff450684ab014a 0x169a21ec07108de 0x1bd43bb813f0ac2) (w 0x1c21e8b13145e 0x1d821f2c00307ca 0x25fc482443d8006 0x14640a2813f1bb2)) (q (w 0x169e26d88548ac3 0xa740628a2b0c19 0xff432288711aea 0x1dde17f89ca8deb) (w 0x3ccc7698c231785 0xdae1fe836b092a 0x21821f2c52707c9 0x14945e145278a86))) (q (q (w 0x1c24a8ed306d6 0x149655b8b8a86d7 0x185c4ad81bf0ab5 0x3f144ab45438c5a) (w 0x5e2482c5c30b4e 0x17fc1f583110042 0x7bc2cb8b650276 0x932482c9050d7e)) (q (w 0xd343ad424d8b86 0x24147cb88c1049a 0x93620a800707ca 0x1d6c1f2834d000d) (w 0xd3432a8b0c869b 0x1c1f2843109c2 0x25fe1f083c0869b 0x17f42ca816919c5)))))))) (q (q (q (q (q (q (q (w 0x141407c49cb8bee 0xfac1bb8d0b0a06 0x1a34308897f1396 0x11c025804504c2) (w 0x6144ad80090082 0x206420a81c702ce 0xc56240458d26 0x4a409f82f50402)) (q (w 0xc4432b868d1662 0x1afc1f083eb06ee 0x202412688551646 0xf94482834d0d26) (w 0x140e0048415000e 0xbd440cca1b0ec1 0xc4429d813f1397 0x17dc55685950c22))) (q (q (w 0xff400180090a06 0xf941a688550d7e 0x1ea281c415000e 0xf042fe81cd03f2) (w 0xc40c41cd87c2 0x206617a83c187fa 0x1c1f286bf027e 0x70411689ca941b)) (q (w 0x14ec4c283110b82 0x1a343088a0d0c2a 0x25ec0e683770cae 0x1a4c0228503068a) (w 0x1afc1fe80030862 0x1054482834d10aa 0x11600383e5049a 0x1afc1e08d6d05e9)))) (q (q (q (w 0x61412c834d10aa 0x105448280450b96 0x22020e6c00707ca 0x4fc17a83458162) (w 0x2c8c35f82f58252 0xf941a68855049a 0x246144503800e 0x14e418880210be6)) (q (w 0x2b2c30885031662 0x215435f824d039a 0x1c20a8905069a 0x11602285cb07ca) (w 0x141c0768f411031 0xfac63181f70a1a 0xd3442a80450d7e 0x14fa0e6c3e5000e))) (q (q (w 0x16540e6838f05ea 0x215435f8b23008a 0xf94003824d069a 0x1ecc2bb87f2808b) (w 0x9361f28750839b 0x9342bb80450eb9 0x3da43064045800e 0x302c09f8c46849b)) (q (w 0x128c003413f8a32 0xc5c2d686f485eb 0xd366c18ea50c6a 0xdbc3278d8910d1) (w 0x3cbc267834d0efa 0x18141fe85bd1e1e 0x1e32102c2050c12 0xc21882050d82))))) (q (q (q (q (w 0x1e3a017c15f005e 0x1b02102c4310d82 0x133c37e434d8862 0x145c74585bd099f) (w 0x1e343228f0f0c1a 0x814017834d0efa 0x150417a83fd0006 0x133a017c15f0a3a)) (q (w 0x183428b85bd1e5e 0x15041fe86451e1e 0x8040af851d087a 0x1d8c1f28045005e) (w 0x105409f874b008a 0x1c586800907ca 0x2c34003402f87ca 0x1632102c3e5027f))) (q (q (w 0xf3c38f89431b32 0x191405980ab1b12 0x934049864e869b 0x10741a584951aea) (w 0x15d478783fd10d2 0x2e7c3a64093800e 0x146401783e50862 0x1d441fe86f1040a)) (q (w 0x1914049402f87ca 0x1d8a049c3fd1e5e 0xd343a54045808a 0x10542d280938126) (w 0x14742a085df0006 0x191478783fd1e5e 0x177c2b08092849b 0xff4797851d0a82)))) (q (q (q (w 0xbc12686451e1e 0x1141f282f5040a 0xc3b083e50ea2 0x1d44003856f0eb6) (w 0x64c491402f87ca 0x218a022c2831db6 0xdda049c36f0c8a 0x243417c8a2305fe)) (q (w 0x9360bf8a94840b 0xd2e32384770ccd 0x3c0a1a6c0030f75 0x62429643e58796) (w 0x1e4c0178794892b 0xe844f344cf8f3e 0x13d451e81bb0bc2 0x14ea281c80310c2))) (q (q (w 0x3540074517860e 0x18cc28c885c8a5b 0x169605d822e8ac3 0x16f62c98ad714e1) (w 0x170631784df19bd 0x178600180390f79 0x241a1d1c3a31e59 0x21822f9c10d021e)) (q (w 0x612304c3a1073e 0x84459088bf1f3a 0x28467e46c1848e 0x5840fb86bf0b26) (w 0x6cc0dd85548143 0x8f4548821c8de3 0xebc28746f58402 0x142c1c4850e9033)))))) (q (q (q (q (q (w 0x20a6187882890ab 0x217620584af1931 0x1792431c14102f1 0xc401945e59856) (w 0xce6c68c008063 0x21a620584af195d 0x2fc53f801f1b75 0x132c6428ed0803f)) (q (w 0x2d451a48bf863e 0x23c2482c20b0176 0x193a478c0f51be6 0x108c20e83ff0802) (w 0x23d610588f48c9f 0x117406884111545 0x272e2b38b8c921b 0x306c253860712bd))) (q (q (w 0x94e0ae825293cf 0x9ec27b8107120d 0x1ca2083c4cb0922 0x1a542f7427b9de6) (w 0x76c47e469589ea 0x1ca6090890283b7 0xba61748b8306ad 0x22ba481c3b912b1)) (q (w 0x163476948af853a 0x367a38fc71f06de 0x256c49e495989ba 0x155c34b493d830a) (w 0xf1427d455788a2 0x28362468ca8878b 0x270a50dcae509f9 0x1552515c6e90b3e)))) (q (q (q (w 0x1bc416881ad0362 0x38646098c40835b 0x13d41bf86628363 0x2fb42a9437f8942) (w 0x182c1fd8607047e 0xa8e15186a28aa7 0x59a517c023001d 0x28d60b881790082)) (q (w 0x772245c3750915 0x7762f585ef031a 0x35fa4b2c0a912c9 0x202c34082810742) (w 0x180c1ff837b1316 0x13d4058894b0846 0x83c7f9437b893e 0x2241c680748743))) (q (q (w 0x1d60bf81e7164a 0x294a044cae702f1 0x29243a541e789c2 0x292626d8cf6871b) (w 0x1d2a4cbc9970e95 0xe43b04a539bb2 0x29fe28c814494e3 0x2a4631686570d21)) (q (w 0x193410382a904ad 0x95e30989a0840f 0x29e21a6c0390699 0x82c6a8461381aa) (w 0x132c797843a94f3 0xa4614888828877 0x17e254ac4e30915 0x6f207ec5ff01fa))))) (q (q (q (q (w 0x6d42dd814d1262 0x2d7c0de414d8556 0xe400187be837b 0x2a8e1388b689263) (w 0x14a4556c3831841 0x106c6d086ad0cd2 0x8d44e686030166 0x1a5a356c201093a)) (q (w 0x14a461046af8d5e 0x220435084230036 0x8fc0d98fb88a53 0x34da562c201104a) (w 0x6e2565c62f09c6 0x2fe23780bf096a 0x315c7138a61001d 0x34478c41b988be))) (q (q (w 0x1c474f4a61816a 0x2b9606b8f1c95af 0x16aa589c9310fe5 0xa1476d4b21872a) (w 0x16760f9859c964b 0x2cbe3e8802f0f89 0x3492599c02f0ea5 0xfc1214b3785ca)) (q (w 0x24041bb4b398082 0x2d465ea874a969f 0xa0c76d81930445 0x2d760308f3a96b7) (w 0x41c4a1837f0a05 0x1914483828704e6 0x50c2d24107894a 0x9ce15c83aa8287)))) (q (q (q (w 0x166c07e807104a5 0x1d743a88f4917ce 0x3a129c2b70566 0x17843e5401d803a) (w 0x1d7412983aa850f 0x7a60f482dc84a7 0x3f1a159c34d0f91 0x1d441298abf02aa)) (q (w 0x104c1bb42538eba 0xc361868376856f 0x1b7a209c4db1521 0x15f4493450384fa) (w 0x26ec18c82f08b4b 0x171419c855c85e3 0x9e411a87528633 0x1b7e0ac88768bc3))) (q (q (w 0x26022d5c1a50b55 0xa7c5bf48778afa 0x324190843e924f 0x15747be83668193) (w 0xdc3b8432186ca 0x34644a2821f1303 0x1d824ddc201054a 0x260411d4b6589aa)) (q (w 0x2fba4c0c201047a 0x34644a280c50296 0x2da6068844a96cf 0x14425bac5cf1979) (w 0x359a5bcc4b717a2 0x3446b34b7b8a5a 0x1d942d24b7b96f6 0x2a825bec57d1746))))))) (q (q (q (q (q (w 0x8a43a54aa194ee 0x2dfe1338d8a8453 0xc8601f80470641 0x1e525c1c27f0f29) (w 0x29ba5c2c7930006 0x265449c8a5d04ce 0x245a2b9c57305da 0x275249cc5cf09ca)) (q (w 0x20c43a24995894a 0x1c964e187248e8b 0x52c78281ab0215 0x85415b410b8a82) (w 0xade5b187588357 0x1992376c6d70dd9 0x87217bc28305ee 0x80404e8907021e))) (q (q (w 0x208c10e409d84fe 0xdc451c46659746 0x240c1bb482386ea 0x15f446286649063) (w 0x23161fe8d348ccb 0x10a2151c29f0545 0x26e32984b30136 0x13aa481cddb084d)) (q (w 0xbea314c6290812 0x397217dc57d0b06 0x12cc1b94a3983a2 0x20341dc891686e7) (w 0x1bfa406c62f09ca 0x368c34f8e830b12 0x180c32380a7015a 0x3684333898b0cd2)))) (q (q (q (w 0x27d2323c201050a 0xa143238667073a 0x297610988a293eb 0x10aa537cb270e95) (w 0x363c16f4b278c32 0xaac0494b8f85c2 0x21c45d68f0909a2 0x2e563228e3310c2)) (q (w 0x10cc11a8bb91285 0x13342638645093a 0x176e15285da972f 0x1a3a468c3eb11a1) (w 0x27325cfc5cb1a06 0x138c4ed4ba984f2 0x83c3a549db86ea 0x2ee624884f6841f))) (q (q (w 0x2ef62db8b710bdd 0x397c405854d1255 0x30ec0c48faa9257 0x2f4613a88eb05a6) (w 0x2e9a5e9c3af0e5d 0x4dc3a54ba781aa 0x89e113874a826f 0x1d2a115c22b0e95)) (q (w 0xa243a5424b8496 0xa3e147874a8513 0x1d2a116c22d0e95 0x85c061422f845e) (w 0x2d605a874a8187 0x1d2a05cc0b90e95 0x3043a540bb8176 0x4f609e874a8183))))) (q (q (q (q (w 0xa6a105c20b0e95 0x8343a5429b842e 0xa36146874a841b 0x1d2a0a4c2170291) (w 0x20f43a54295852a 0x25f64be874a907b 0x1d2a53dca7b0e95 0x22543a54a85950a)) (q (w 0x2486490874a912b 0x1d2a54dca9b0e95 0x2a743a54ab19562 0x291e523874a953b) (w 0x1d2a50bca170e95 0x2a0c3a54a7d94fa 0x2b0610b8ac09507 0x1d2a581cb030e95))) (q (q (w 0x2e243a54ae995d2 0x2f065e0874a9713 0x1d2a5dacbb50e95 0x21243a54bcf979e) (w 0x226644c874a9093 0x1d2a44ec89d0e95 0x28c3a54bd5995e 0x2f5e6dc874a8147)) (q (w 0x1d2a416c82d0e95 0x1aac3a54bd99aa2 0x2fa65fb874a8d57 0x1d2a494c9290e95) (w 0x2b743a5489f913e 0xd661ac874a95bb 0x1d2a5f6cdcf0e95 0x2cb43a54bef9c4e)))) (w 0x11f623e874a965b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,66527433515093),(6,1148557008301678808),(14,81923415285894),(15,972894629648212101),(18,13221855373),(19,98417364869254),(23,123703179010133),(24,47832446869511),(25,8302016736648811298949),(26,1139531665762689197),(28,139102516093015),(29,594280739471172763566899650624),(34,572025875844210733),(38,126459139006569),(45,8892303531561723240583),(51,117111478468741),(54,972865490374950928),(55,139103590588617),(58,477902587829124466117000102020),(62,122607224619151),(68,11812503698),(73,314474553079719074496963362862),(75,125906699346101),(76,118757994422408),(77,76472749431401102286930054),(78,572025876515315765),(79,9335016377178527531072),(80,76473044552275886439604329),(81,118207835955252),(90,10000425012),(92,117107988783156),(93,10000310324),(95,1013427027905683637),(96,117107988668468),(97,954845044417790005),(100,423386198628032519),(101,69825297080375),(102,10256777048639016419346),(108,118209782268051),(112,139103322169537),(114,4612194980717128228937),(116,8855473088856117289024),(121,972888031169265812),(126,76775681939148449984676014),(127,16979533911),(131,572025878663118935),(133,5152341178370925285263061067030534),(136,123159598080052),(138,9371981927318366920809),(143,436900846270685201),(155,11611185204),(158,11074052148),(159,1026930674324136021),(161,103366241132677),(162,1085493419445756077),(163,1031441424804364421),(164,1026915284114505781),(166,4685941425712012869679),(168,15369281588),(176,1080990367828877417),(177,1040449725517078711),(178,1040455773166428295),(182,797206957395509303),(189,122105234316143551899140102),(190,220455974060076),(193,1139534415481471191),(197,27203708975711765798461486),(200,572024227247915055),(208,1144046811939709093),(209,112162870763652),(211,76171182104311844110925957),(213,9076816011044274528403),(214,3837386676580475330592),(216,631425591254537249789562233033),(218,30239925592079),(220,118210990350496),(222,38387453335714109019439118),(224,12819341489),(225,103914653884478),(226,628946084029577268026895040695),(230,9298239987019668201577),(234,74357719596934553090506952),(236,1139534415212912800),(237,68727060570129),(238,279807698175818434919547650064),(239,14610325736477352624144),(241,9408852905719624179910),(243,9408924968811622949024),(244,1085473625820594351),(254,69520835587228885514117270),(258,8892371100951109099721),(259,571990141984759834),(260,1324114371378864147),(261,12282388532),(262,12550823988),(263,12013690932),(272,4612100382582011887636),(274,127005875413142),(275,103366039732276),(276,103366039601204),(277,97867541938228),(278,846774597487591476),(279,103365100077108),(282,563017030140862524),(283,9076811516241478590662),(288,2039910),(289,104465886920854),(290,9408911456361728368806),(293,1107989974219931700),(294,138551351550127),(297,9372085506265330876488),(299,7785390790851347792020),(301,65289927183391671882604654),(305,1130522268155822230),(306,1022421581635739802),(309,222105711386670),(313,1148550409084174519),(317,1652882090032988199),(323,1139537163924217958),(324,106115557187636),(326,139100906020916),(327,106115557072948),(328,1139543209829376160),(330,139100905906228),(331,4990042282926429514364092131991689),(333,1135011022429847605),(337,1751935993403334700),(342,314474552378742799696000426038),(343,4648867771589467684908),(344,4648863265240792809516),(345,1139536064412590180),(347,1026890542418370620),(350,1148550411634270344),(351,9408979025751315046583),(353,1144019871287713966),(356,97311141625888),(359,1085468127524077704),(372,4612154448319139618824),(373,2576175538225112369901912153579564),(376,778601282009859692592451802333586330252427369107312459820),(378,1080973869852581973),(379,563017027187785773),(380,1085494519158989007),(381,6571810230749138825169523169632326),(390,1031444175261311109),(394,972891882211803271),(396,1085494518219399334),(397,3837386691974577856580),(400,69823509836049005923197063),(403,38388006963242141405921340),(404,8855464081656862548032),(408,118761551298710),(413,999917878962151559),(414,7969930299079226704006),(418,46732935602212),(421,68725852823612),(422,1139536058171293783),(428,66498779337646440899985460),(429,76473450461726246140805320),(430,4685981960860726730799),(431,623994323798635254335147655364),(437,37783396479476191304785992),(439,224306412503116),(441,1139542662422683861),(444,414377898989232148),(445,4685909895568832258101),(446,468425493705203782),(447,563017030140936269),(454,1148550409083945012),(460,125359158239381),(464,12617949331),(465,69827377619015),(467,38387453479846891496267846),(469,132504104714428),(470,572019280922140745),(471,1148536666665394383),(477,1076479072627450006),(478,1148557008301646014),(480,5839167541),(482,436900846203641888),(487,37782363308677425270931460),(490,4169459612147606102033),(492,35738289086496),(493,1080990369707925609),(494,1013428127551529143),(498,436895898267099168),(502,628947897159993720095716720790),(506,468430991934496847),(515,14757823148216879308818),(521,1148544913673773246),(524,69215615241799853479993365),(534,105007722962976),(537,4686036001855420047430),(541,2576175535504770962805170025103432),(542,8322211925),(548,999917878962077846),(551,1013428127551529110),(557,16711950551),(560,2040023),(562,139103321391191),(565,2040021),(566,16711950537),(569,17114800329),(573,106114617499808),(574,972894630923362356),(575,1139541013222342862),(576,35737819324452),(578,9076816019291618295955),(579,9664471073),(580,572019281593229374),(581,9408947495057036656859),(583,1139543211641413805),(585,9372026963314640625769),(586,3984965149814423953453),(593,131954818097257),(615,9150598488138068787264),(617,3542202753600629358668),(618,16980295765),(619,4649007398023202455628),(627,8855337975369738035254),(628,4169428079254102941764),(629,9076811512392852299977),(636,508960090515800081),(639,9335178524913900683425),(640,74357239909522245437104278),(641,15089999637986056552494),(644,130306759336135),(651,1031448572972007557),(655,125906699059252),(656,37782953708079925550268453),(658,1148550411634475201),(659,38388006931717495716503634),(660,20771459291821579207615637477575196692),(661,3984965150914137202761),(662,118207634620548),(663,10773348932547776913412),(664,572025878461538351),(670,1148557007093506231),(673,9408970011955728621740),(674,9408979023553701355741),(675,6161784539901053427806),(676,572025876515315760),(677,46733606707253),(679,609133602681357481412095959123),(680,4058752127208773836847),(681,609133602643964089856338354214),(683,42374213577181429352227435052864430230),(684,1148544913740849359),(686,130857387475110),(688,1040457422434017446),(689,71939609662750368669941926),(694,37783396483986388337221685),(697,6678284366765464657993),(706,68727060791341),(707,139103321989303),(712,37480722248663321169739820),(718,1085480223628599469),(719,1148557009375387855),(720,68010047315149916877668502),(721,1031448573240516772),(722,4612194982366663901220),(723,1148550411634614491),(725,1135037413527748797),(729,31435871731116695655735312),(734,9335137994714465665188),(735,38085295888482371839295534),(736,9408852906269715611783),(745,53198861120723673651134532),(747,76775645059170552631640265),(749,572017630178107414),(752,7821982504282990583861),(753,4686036000755103023157),(754,2089303610390326816050881071562756),(755,6571810230749138735093132105924657),(761,69827377242133),(772,69827377635407),(777,1040450275608510599),(786,1139543211641315502),(787,139103590326408),(788,9187491976835310936265),(789,3136216737647807332357),(798,572025880273887333),(799,563003285440184340),(803,4612100397427096739893),(807,3394583758416736583686),(810,77077913371533560258347208),(813,954868682508107837),(815,17281992426353354334483322461829537862),(818,37783101295547712356712501),(825,9335178530960543686844),(828,999917878962077875),(829,9372053975570247237780),(830,968380035039142038),(841,140203706269886),(842,42374213577169033840686215347518963760),(844,1139528367697477686),(845,53332018872340),(846,216055242866692),(847,218254266122244),(848,563009333223923732),(849,213858904293420),(850,222652312633348),(851,7896071221203576725568),(852,224851335888900),(853,959351393092788276),(854,309518863323345474196097916981),(855,631423777755140872551546732710),(856,3318025),(857,3318031),(858,3186967),(860,4686035998007800537120),(861,4685981958111478079561),(862,139104060145843),(863,1035953272043544681),(864,9076883577682129248406),(866,3219749),(867,3252517),(869,3350821),(871,3252519),(873,3350823),(874,216057927548972),(875,213861052039244),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,1108018014988288175),(880,68726725288027),(881,1787975784867209222),(882,7084410011351044702356),(883,9408947493957323702462),(884,1148557009710989532),(885,792728653314195589),(886,30226466282644251840389124),(887,3252549),(888,468430990793498671),(890,7121163818632392917012),(891,3318087),(893,562985691240636452),(894,222657145061452),(895,217709342736460),(896,14647120165776485146642),(897,218259904036963),(898,224307217989731),(899,1040453574143418569),(900,1139543212245393585),(901,9335137989218249908424),(902,97868145918004),(903,508962288800735305),(904,567041827846159105529970335794),(905,140202833862860),(906,959377234770149510),(907,140202699579596),(911,1010196855121254340687550840876),(913,34155475169369098644021280),(914,9408979015305484943553),(915,8523364151436378710183),(916,972888033383858321),(917,1085493419378811013),(918,1040457421293019302),(919,1148541614467711169),(920,125908377272521),(922,9298194951023394496617),(925,1148557009174143191),(930,8855337954478413062225),(946,534854477731978009061391564837),(947,8486470664937690030214),(948,1148557009375502524),(949,14295408692),(950,1148544910854815910),(951,314470321470442572765213671500),(952,25995041347460474903633926),(953,50583239294995),(954,50583239565331),(955,1085494519158907081),(956,8302007727800557576352),(1004,121508719485053),(1022,463922444504809545),(1023,463924093772251215),(1024,563000536660934676),(1025,69827377741886),(1026,51682885672982),(1027,563009333223923780),(1028,140200686117036),(1029,69825297276990),(1030,9408979007059281985743),(1031,1747451633954234372),(1032,508942495712141344),(1033,1108016365720461478),(1034,130857387319462),(1035,1148541614467752086),(1036,77077323035183658147897504),(1037,7423673912400549873440004898406470),(1038,68725181480980),(1039,77078356133924276428005582),(1040,12885696545),(1041,76170628670472686065549519),(1042,34088551882774),(1043,140204713017564),(1044,8449622213886928388229),(1045,9408839395470833500310),(1046,10000318516),(1047,7969952822025367224453),(1048,76171218993305741778583751),(1049,1148557008704118973),(1050,869298094659117216),(1051,495453140528439366),(1052,119305065365576),(1053,140204712886460),(1054,990910679573217332),(1055,1148557009375502556),(1056,563003286044188752),(1057,563012082606710829),(1058,12953329760),(1059,972883632451551328),(1060,1148557007965921332),(1061,4169401060405856100425),(1062,119303454769224),(1063,972859992011702336),(1064,15100813376),(1065,64987179143083960426365063),(1066,1013431976446238880),(1067,3837377681477190885412),(1068,977386677893398592),(1069,68311392817365298662866998),(1070,1031448024424554697),(1071,67625804152854),(1072,69827377872990),(1073,125905893654661),(1074,1787976884513071108),(1075,8117540287063797637321),(1076,123709756711093),(1077,972894631594893445),(1078,1040442027794710700),(1079,572010484829167648),(1080,69827377872958),(1081,140204713017532),(1082,1031448024156020871),(1083,4612194982366664163396),(1084,4686035998007800373303),(1085,8486529217774857560160),(1086,8522967772538641825847),(1087,1031449124137525461),(1088,30240126828564),(1089,132504104698016),(1090,105015239254048),(1091,117110606307506),(1092,77078356138427325427032245),(1093,1116974629257904180),(1094,1139543212245614780),(1095,46733808115765),(1096,9372080965826292457557),(1097,3320765255823988736044),(1098,139100100599860),(1099,118209782366343),(1100,117107988676660),(1101,968384434159108228),(1102,1139548159443738676),(1103,120960709206068),(1104,1148522370866495638),(1105,1148524020133937302),(1106,9371513496330056687701),(1107,563003284903239712),(1108,990910679572848773),(1109,125905893957768),(1110,1148557006153883796),(1111,1107986123714617407),(1112,7637744768020833730696),(1113,572019281996005438),(1114,131956831363177),(1115,972890232944377992),(1116,7047480493306289627272),(1117,1139543211641512124),(1118,436899746289295377),(1119,55313042188794999574552649),(1120,140200551833772),(1121,2089209),(1122,563003285574426692),(1123,954851638131720256),(1124,132504104501384),(1125,69825498669118),(1126,116010759012502),(1127,9076667379610174193814),(1128,9335137992517187469517),(1129,37782953708079374922121269),(1130,8523409190731657134287),(1131,1144019321397624999),(1132,8892344072205713907872),(1133,1144045712428294318),(1134,132502896541832),(1135,8043753310768959438996),(1136,132506252288193),(1137,8523287566048020906046),(1138,132502762324104),(1139,454899300049502253),(1140,132506990543021),(1141,59927746158624),(1142,105007051874326),(1143,972894630655205523),(1144,118761685516436),(1145,10134519894),(1146,968374537346662550),(1147,77078356138427317708398624),(1148,12282159236),(1149,132504104517768),(1150,68723839205393),(1151,68727664812085),(1152,9076811514592278274198),(1153,69219120722233432773116110),(1154,1107994922022510741),(1155,69827377725500),(1156,571992890495352870),(1157,118756382793749),(1158,140202833797267),(1159,1108004270018969747),(1160,10847144912743133528070),(1161,8892303538159263228040),(1162,138553499295951),(1163,1148557009711120606),(1164,8855446084306689687696),(1165,9298240002969432588484),(1166,15906218120),(1167,8449622214436684669076),(1168,139100905914420),(1169,32989040255012),(1170,178676679950412),(1171,562985691509088288),(1172,125906363514932),(1173,38387195238944507204976679),(1174,1144019321397625006),(1175,1139536614974398628),(1176,1139542655241158743),(1177,34088551882790),(1178,13825794191),(1179,81919790981188),(1180,9408979023553030185167),(1181,3984965149814021595204),(1182,77077544414123640489361580),(1183,38387453493360987906490416),(1184,65803398109453214013232656589188038662),(1185,69827377856604),(1186,571992890495377446),(1187,9335160511064878801074),(1188,50583239802933),(1189,53332018872373),(1190,2040039),(1191,8412616123095850721344),(1192,8855464076159572877366),(1193,508960090381426720),(1194,1085491219684565152),(1195,132507124760749),(1196,1013428127551504567),(1197,140204578291884),(1198,563017031214440493),(1199,454914145604223049),(1200,8523368657785120546951),(1201,4686035998007666155573),(1202,25691813696313193794682884),(1203,563009333559468052),(1204,508960090381090833),(1205,106115489980583),(1206,414377898519330836),(1207,9298244511516996272300),(1208,9076816018191838306482),(1209,563017027993190445),(1210,2576175538527269983786079416197164),(1211,8412616117598292582454),(1212,563017029335531597),(1213,1085498367449768141),(1214,103366375276596),(1215,72846562295392469364818062),(1216,3173222820734921252885),(1217,869299194304921745),(1218,8449626715836416032917),(1219,125909248548901),(1220,67623992074260),(1221,32989040254996),(1222,562985691240636436),(1223,108308070047764),(1224,454914145604149268),(1225,4169432588350818664516),(1226,572025878663061536),(1227,106115557081140),(1228,68725651431484),(1229,563000536661000252),(1230,4169419070955336572998),(1231,105565935550637),(1232,9076662876011016405140),(1233,72543961342588656793755713),(1234,900799097895395409),(1235,16980418741),(1236,563012082741321796),(1237,7674714826158011154568),(1238,53332622876704),(1239,572010484829167686),(1240,5172633493308612027640250415694012),(1241,572025879736918108),(1242,247607655189311302961954177030),(1243,122602056810528),(1244,77078356160951372085706926),(1245,38386567995586860485615652),(1246,30240126844950),(1247,1148550411634614487),(1248,972894631594008597),(1249,139103053717710),(1250,252559415088166880182555295750),(1251,631423777164660360175984369734),(1252,127008962683013),(1253,544994935452770372),(1254,563000534983155732),(1255,68723168157716),(1256,609121813218970453612662358036),(1257,8449599696438547349637),(1258,572010485164728352),(1259,1040437078246555702),(1260,53332153114644),(1261,77078097834465200302645448),(1262,16712122581),(1263,16712122569),(1264,2040009),(1265,46733271146546),(1266,139646366089276),(1267,4612154448319676522569),(1268,122060220833975),(1269,1108007568553976006),(1270,999917878962176183),(1271,123708548317332),(1272,468430992873914404),(1273,6715263423303387627569),(1274,37782400265222019015434293),(1275,125352715100269),(1276,131947905556553),(1277,999917328870744247),(1278,123709554868369),(1279,572025878663045180),(1280,68725987065873),(1281,2040033),(1282,16712122593),(1283,990910679572709445),(1284,562985691106377760),(1285,972895731307806868),(1286,121504558719041),(1287,68725315903541),(1288,132507124736176),(1289,495453140528291910),(1290,4058752127208035762198),(1291,869299192425750580),(1292,4612231016111619743812),(1293,309514329667076999896604573728),(1294,9372026958920956649616),(1295,4685981958661636407358),(1296,3837386691972967055367),(1297,1040455223679312073),(1298,972895730301067411),(1299,3837377677628094578708),(1300,968374535333134468),(1301,77078356160951921304854741),(1302,9408979014206107541697),(1303,81923415318662),(1304,68727664713793),(1305,69827377668149),(1306,1035927981665927332),(1307,54709354136824269641654364),(1308,6530656369331193782345),(1309,77078356178959722744570049),(1310,38387490413869084560539692),(1311,2555860939762476901350322098241609),(1312,139653010940109),(1313,9371981942711529709673),(1314,118758464290951),(1315,972875386785407028),(1316,9408852908469007352001),(1317,110621398517234025747955790),(1318,807168341448901064183173947460),(1319,9335065929974206242976),(1320,436900847076106313),(1321,125907034923060),(1322,572010485164662857),(1323,563017031214735420),(1324,609136323133165828765366542398),(1325,105011884302430),(1326,1148524020133707923),(1327,118757994446981),(1328,118210990350483),(1329,1139531664957284500),(1330,1139543209829392544),(1331,468430991934283783),(1332,463922444504735766),(1333,1148544911525994674),(1334,9408924967162288283820),(1335,103366039478324),(1336,117106310848599),(1337,8855473099851636269140),(1338,463918595878494230),(1339,1108012517093875847),(1340,117110270763172),(1341,972894631594852404),(1342,124807187562548),(1343,1085494519158710445),(1344,4169432575156343152648),(1345,124805576818740),(1346,118211795779636),(1347,9408965512751396298927),(1348,9335065929974206136480),(1349,1013431426824708302),(1350,113262516625542),(1351,9408852906269715513494),(1352,1148544913472446654),(1353,127005875388551),(1354,9408947495057036632279),(1355,68726725189692),(1356,237713202851774116047855476780),(1357,1148557005885464628),(1358,1107986125392363572),(1359,138551350501429),(1360,74357461319994025059098759),(1361,68725651234869),(1362,972895180478136453),(1363,100609542119447),(1364,515044718053547153251739172996),(1365,4686036006804967399511),(1366,33853944789817235360546820),(1367,16174596241),(1368,1148518521837371444),(1369,544992186539229222),(1370,463926292795432998),(1371,1148550411634352305),(1372,8892344072204908544136),(1373,9335065929974743187604),(1374,1013430876933709857),(1375,139101174472878),(1376,138551150108725),(1377,88859885128365020432351286),(1378,255033179546553311831286497284),(1379,72846304040972138493051015),(1380,1135007166018068534),(1381,1148538315999994006),(1382,1135033556780195901),(1383,1135017062092513341),(1384,30226466255621554296102916),(1385,309519165997544756919897989124),(1386,38388006895679902000422967),(1387,125907571843253),(1388,1013430876934627488),(1389,16710942774),(1390,135802303709236),(1391,9408947465916823994534),(1392,8707894651365021622478),(1393,35737819324436),(1394,118210990366880),(1395,1196169),(1396,125904014696500),(1397,1148518522240204950),(1398,35737685065760),(1399,40878426381733310581670642744604803204),(1400,4612194980715517452305),(1401,96218274398343),(1402,1148550411970207920),(1403,77078356160941473930887350),(1404,869289845570257029),(1405,16174760113),(1406,4464566976134219612168),(1407,972895729294246023),(1408,117110270763141),(1409,100615247142964),(1410,869299743725232261),(1411,9372026978707803414633),(1412,8855464076159304409142),(1413,9371972920119112179817),(1414,125357748330601),(1415,1026930674324349033),(1416,8412616117600708796470),(1417,1080932088410931287),(1418,1071983720075411639),(1419,100616522317956),(1420,14905478154053029838880),(1421,8892344075504718643407),(1422,5132068672287809267906468764098770),(1423,8449581677641454919816),(1424,1135037413527888044),(1425,8486403093895547002934),(1426,69827377856565),(1427,1130522268021588116),(1428,32946918257610494450909188),(1429,4169432588350818648072),(1430,37783396429937145025208372),(1431,9371959417022582866041),(1432,135805055565988),(1433,123709286195287),(1434,106115355779217),(1435,129757740572709),(1436,104465886683271),(1437,25994192765705135744663556),(1438,2515298598550983041090666382344268),(1439,490942942623146004),(1440,47832917008403),(1441,53332421550148),(1442,69825498669088),(1443,1148557008100319422),(1444,106115690905654),(1445,1080994217999442092),(1446,1148540514956067020),(1447,74357239914028594380767382),(1448,9335178533707510562868),(1449,1148538315932745878),(1450,65289669037080275546341511),(1451,140204712763580),(1452,9408812373322977894601),(1453,572025875709927444),(1454,1085478024068391047),(1455,69822679752751),(1456,508960089911697440),(1457,572025879736918076),(1458,14362312789),(1459,571995401465826033167269027893),(1460,9076798002144061571219),(1461,8389361723),(1462,9408965508355497582782),(1463,118209782145156),(1464,69827176046639),(1465,37480832969667857997201445),(1466,1148544913673674942),(1467,9076798001594171465878),(1468,626470203840308023138704752800),(1469,1040453574210543748),(1470,534854477731978015660810477628),(1471,851249055560015940),(1472,68725651284027),(1473,963875881762865213),(1474,1139528367697559616),(1475,468430992873758767),(1476,1139516820878950452),(1477,1148550411634475184),(1478,486445941273698372),(1479,1139543209829449888),(1480,468429892825489444),(1481,33853944789819433645621292),(1482,38388006967750141697253431),(1483,21104030011616000502171808562579841094),(1484,1071983720276877513),(1485,9408924972110828986569),(1486,103908211408928),(1487,77078245480487479987011759),(1488,563007134804353069),(1489,4612172464368527114300),(1490,108312969494662),(1491,1040449725718405255),(1492,563000535318700052),(1493,972895727079120967),(1494,69826370822199),(1495,1135030266232520901),(1496,76170591758970140204089492),(1497,9408979023553701355727),(1498,1148557009375043636),(1499,33853944789827131569438764),(1500,563003286044237856),(1501,1148550411634647206),(1502,4686022496006152257583),(1503,391858251249393671),(1504,9408979020803646873652),(1505,50583642480708),(1506,9408947495606255362220),(1507,549710667369743584149977751590),(1508,8523368657784785150088),(1509,132505782591689),(1510,68916741670855888258367620),(1511,8412688192242478899252),(1512,562985691106353184),(1513,9408852906269715587265),(1514,1013430876733325364),(1515,1139534415213010996),(1516,117109935079476),(1517,1824027674583752780),(1518,1783495277937418316),(1519,4612194982366664065072),(1520,121502545199136),(1521,563003286044188704),(1522,68725987065888),(1523,132504104681649),(1524,968391031362986036),(1525,138000857333908),(1526,136903493189684),(1527,972895727750635572),(1528,9297978721614351212598),(1530,981902929958609095),(1533,564565947730730927420475506820),(1534,68916741666347340694356100),(1535,594278926672802243065335120008),(1537,68916741666351189388239046),(1539,77078245480486929828659406),(1542,126452360945775),(1545,9408974517204422500559),(1546,1148557009375371469),(1547,1144046262788169902),(1548,3837359659931050475552),(1550,1067478469435760772),(1554,68726255427661),(1557,463906499438460975),(1561,4685981958111276572727),(1562,130300517253180),(1563,1148538315999994054),(1564,88255422209552704338296836),(1566,1076486768202145926),(1568,123709890928846),(1569,8302007727800893161668),(1572,436900845800652817),(1573,53332622876737),(1582,1139548160853319900),(1587,1067410293070250052),(1589,8486403073003550941265),(1590,508960090515644448),(1591,972895730301067430),(1592,110510717608068),(1594,609136020532996765652469596294),(1595,2292167330482734923580456246067206),(1597,1148524020469432480),(1598,87970997764231),(1599,118757994430599),(1603,453124442385452955703035224137),(1604,129757876101284),(1605,463922444504834121),(1607,9076770979996407218326),(1609,1031445275377049801),(1610,96768768639111),(1611,3837377684775725768740),(1613,1139540463198052540),(1614,626470505961037424157638836400),(1616,52232909922324),(1617,9224480049372071608498),(1618,990910679573217413),(1619,508963937866604583),(1621,69827377668161),(1622,16980279383),(1624,8892344075504718635209),(1625,1148544913740783817),(1628,1148555360108077278),(1629,1071983720075550921),(1631,1148550411231813822),(1632,69218973103236599478550661),(1634,118760745910420),(1635,8449581680390569533588),(1636,1148557008569901247),(1637,3689610048812018343940),(1638,9076770979996205965462),(1639,628947897160002727845331353750),(1640,972894631594926228),(1641,15503646867),(1642,91268592312357),(1643,9408879927867479834831),(1644,562985691710398496),(1647,9076798002144061571207),(1648,1139543212245663908),(1650,9076770979996205637767),(1651,9335137999112780685444),(1653,1139534415213011140),(1654,35737685082132),(1655,1139528917520589001),(1656,8892303534860459868296),(1658,1130525566757953671),(1659,1013431976714764481),(1660,125908377215123),(1661,4686036006804967137335),(1666,1013428677844263047),(1667,1139535515060002990),(1668,571992890830938160),(1671,118761216090310),(1673,1139529467276435661),(1674,1071983719337238694),(1675,1013431976446263489),(1676,571992890495377430),(1677,1135039063399170237),(1678,9076798003793396162695),(1679,127008023060627),(1680,1148550410023805104),(1683,1139516821281890471),(1684,8523368653936427344008),(1685,53330676531260),(1686,4990042282019735149658621567631494),(1691,9076798003793396162710),(1692,9076784491345178968159),(1694,8892344072204908527752),(1698,752158319288533062),(1699,1148524020133838998),(1703,117107988775046),(1705,118760477474949),(1706,972895729294057607),(1708,16711852215),(1709,14295408774),(1710,68916741666347340694462600),(1711,77078356052833091903062164),(1713,103915460001928),(1714,423386197419933718),(1716,2089249138005804045390101610545156),(1717,1144046262788145329),(1719,132506654728328),(1720,1040435979809603750),(1722,47834460635158),(1725,71939609680759268614389894),(1727,38386715538020300621275180),(1729,127008962560183),(1731,79171347292193),(1733,563003285440069692),(1734,123709689569481),(1739,69827377766453),(1740,563017029805056045),(1743,1013431976379072695),(1744,563000534513369133),(1745,391858251249369095),(1746,32989308690452),(1748,121504558719036),(1749,1148541614467629239),(1750,69822218338743175975985174),(1751,68723839320096),(1752,14905541203348301398060),(1753,106115154436246),(1754,69820151979125755559075862),(1757,116010624778388),(1759,1031442526463664276),(1760,1148557009174192318),(1761,1148557009375518910),(1763,76473781971626089083576337),(1765,631406847849362325410199158806),(1766,123708011692208),(1769,9798975495),(1770,9076798001593970114583),(1773,1031444175731146949),(1775,96768634192005),(1778,9113723013288842141860),(1780,106115624206481),(1781,9408979023553701093565),(1782,999917878961823879),(1784,1148557009173881015),(1785,118757994430597),(1787,954875284611965093),(1788,1139543211977056432),(1789,1085491220154351761),(1790,1139534415213011092),(1791,1148555359436914878),(1792,1040401339421220918),(1793,55313890842610679671480414),(1794,508960090381426753),(1795,454892702778163205),(1796,139101979844796),(1799,4058752127208774099017),(1802,1139534415615705294),(1803,139103322218702),(1807,116560313360519),(1808,1139534415213011077),(1810,8522967772538641850423),(1812,1013427027099943048),(1813,999917878961578119),(1814,53332488618001),(1815,68725986893841),(1816,1076457079710187656),(1818,139652338819167),(1819,68726725287996),(1820,1080989268317249641),(1823,30830486416546749686530052),(1824,38386900045993434027507756),(1825,53332622811168),(1827,1080990362929848399),(1829,3763342978061292322820),(1830,8486529194685113376822),(1831,1144037465621504206),(1832,623994323798635246088541937828),(1833,7896107245602079424593),(1838,4169459613798484222000),(1840,118757994446983),(1841,972878135564583044),(1845,68725987065921),(1846,130307094978766),(1848,999917878961954963),(1849,9335115473968623616188),(1850,13490077833),(1855,999917328266281095),(1856,118211661512887),(1857,30225359338372845508116486),(1859,4686022496006420889679),(1860,572024227046481959),(1863,279805884713302022934367354884),(1864,1783478785128718412),(1865,16710942792),(1866,140200014872726),(1867,8389304373),(1868,572024230469156911),(1869,46733606690866),(1871,125907034873992),(1872,120960574890117),(1874,130857387729079),(1875,9371909829592087273534),(1876,963883583378350217),(1877,1108003718115508390),(1878,1139543212379906212),(1879,1013427027099844741),(1880,972894628238917765),(1882,1148555360108077246),(1885,117107988676740),(1886,118211795378312),(1887,972895729294246024),(1888,572008833883758630),(1889,8191327264456335212694),(1890,9408979010356273127603),(1892,1315079681447600149),(1894,118210252169382),(1895,1842007985816510510),(1897,68726725238869),(1898,135802303979684),(1899,1035941177416278183),(1900,34156250045217882449068076),(1901,69827377856572),(1902,1139543211977121952),(1903,4058752127208505663561),(1904,4685981954812607651913),(1905,1013430876733309121),(1906,972865490509766791),(1907,454910297112125460),(1908,54708505568571484302647369),(1910,563005484866117705),(1911,572013783632502857),(1912,69826370871355),(1914,68726725271643),(1915,68726724976693),(1917,508942496182009901),(1918,4169459613797343174701),(1919,508967238012370989),(1922,3763397025106856566790),(1924,4612235519711716900941),(1925,468426593351049284),(1926,1819524072808636460),(1927,563017029469773901),(1928,554003234286264358),(1929,1008928926910283980),(1932,118210990096532),(1933,7969898772232433369169),(1935,53332018733109),(1937,1148557007764594869),(1938,508963938873499696),(1939,77078319244938625835983020),(1941,441403896880578610),(1945,68725584339004),(1946,563009331411722260),(1947,4686036006804832919605),(1948,572024230267854903),(1953,68726725025851),(1954,69521204585161854402232454),(1955,1085491219885859020),(1956,106115691372716),(1959,1148518522441482390),(1960,77077839584549018143350918),(1961,15100813328),(1962,508966138500735047),(1963,563000536124137532),(1966,572019281391763503),(1967,1035927980860309638),(1968,77078356160949722348757182),(1971,1148550411634647238),(1973,37782363340203724858834988),(1974,8302025744948584349856),(1975,68723436593188),(1976,53199193144125696490176644),(1979,1085497266327330992),(1985,972878135564501124),(1986,680100174420918345),(1987,51131653275669),(1989,138544975421525),(1990,3136266277794537988117),(1992,15089828512194930057237),(1993,140200686035104),(1997,1026867449788178452),(1998,132506520928429),(1999,140204712665248),(2000,2039880),(2002,53332018855968),(2004,2039904),(2007,11812503697),(2009,563009333223759925),(2010,118760746303684),(2011,2039934),(2014,2400521),(2015,8117540287063797457047),(2017,1148557009375207476),(2018,132506252427473),(2019,132504641609894),(2020,1139536614571745481),(2023,116011228913830),(2024,139101174472756),(2025,14905478154053365456928),(2028,1139543211641413806),(2030,139650796011693),(2031,1148557009375518913),(2032,864791188107345973),(2034,9335137994714801250492),(2036,8744747601617900642452),(2037,76775645023141754673045687),(2038,125352446664809),(2040,8855464099249048592480),(2043,76473450484245341910048944),(2044,132506990272679),(2047,1139543211977121985),(2048,314473646016437503046470606892),(2051,864796144500637868),(2053,9076870067985174896847),(2054,1139548157296091301),(2055,1013430876733300929),(2061,62128917159968),(2062,53331481927712),(2066,55313042229327946379411543),(2067,1031445275242807497),(2072,110621398472192531379150926),(2075,53332421566496),(2079,51130982113313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2a5f9c2171c3d 0x3b543a54b019602 0x2fe6774874a97ef 0x1d2a600cf4f0e95) (w 0x19ec3a54a37946e 0x3016762874a8cf7 0x1d2a604ce9f0e95 0x1b943a54225844a)) (q (w 0x25e04b874a8dcb 0x1d2a605cf930e95 0x22b43a54a6394c6 0x303e791874a915b) (w 0x1d2a608cde50e95 0x269c3a54c1b9abe 0x221e443874a934f 0x401a444c8890e95))) (q (q (w 0x189c3a54217842e 0x1896312874a8c4f 0x1d2a33ec67d0e95 0x26843a548ef91de) (w 0x5160a2874a9343 0x1d2a0a3c1470e95 0x23d43a5486990d2 0x2fae5f5874a91eb)) (q (w 0x1d2a60fcdbb0e95 0x7c3a54905920a 0x29e653c874a803f 0x1d2a0dcc1b90e95) (w 0x95c3a542918522 0x50e0a1874a84af 0x1d2a1d0c3a10e95 0x2b5c3a54a6194c2)))) (q (q (q (w 0x2fe05f874a95af 0x1d2a53fca7f0e95 0x25343de45738ae6 0x11744ed474b8f82) (w 0x278e10089e29843 0x145a5f9cbf318fd 0xea426945178a32 0x191434188031847)) (q (w 0x2cc31582228d07 0x71628c81c48c57 0x3bd41288b710315 0x21c476d8e870bda) (w 0x62e3228f0910c2 0x191a2f6ca891ed9 0x27d427a4647894a 0x191e25286470992))) (q (q (w 0x1f2a4fac4d50ea5 0x1d02544c74b0006 0xbcc43b474183b6 0x15f47698f6b1126) (w 0x2f2622c8bc896e3 0x240e22984091205 0x140a613ca830a75 0x1874659450384da)) (q (w 0x30a61998633088e 0x3c19a8c7106c1 0x102422a8b58985b 0x274e05e89d2985f) (w 0x1d824fbc9f71649 0x10244334c3199de 0x273c3b0486788b2 0x1d6450c87609877))))) (q (q (q (q (w 0x113c2d04a198eba 0x3c06a833508b2 0x10a44338ea1016e 0x113a2d0c40908b2) (w 0x12d4257837701a2 0x26cc3f448678b42 0x30fe3f687ef0fbe 0x26cc3f1830306bd)) (q (w 0x30bc3f887f90fee 0xd84715801c86bf 0x10241818cc7003b 0x76212801c9367) (w 0xb944d98a1906bd 0x7461f84090856 0x235427586111366 0x2fd43148c2f09ba))) (q (q (w 0x102422c83771b1a 0x12d425784b7091a 0x3a1afc8670b42 0xcb4204801d105e) (w 0x168422c84dd0676 0xddc1af83ef10ce 0x762d084af096a 0xd7e25884b917e9)) (q (w 0x21c440184990edd 0x12b44834425920e 0x10fa212c27f084a 0x1eda215cd651b6a) (w 0x3f44114443f995a 0x6360c684948963 0x12563e088390c81 0xe322d0cd7f10e1)))) (q (q (q (w 0x138c34646298242 0x33aa320c62f0cae 0x7464d8e2119ce 0x1d342c3874e8edf) (w 0xa9c15587610eae 0x20be2eb8b988b0f 0x8aa33cc6790455 0x137c40c46158c2a)) (q (w 0x1a8459f85289033 0x1cbc1c48cf68a53 0x54429f46a189be 0x14ae2b4852a9073) (w 0x203a2b4c48d1579 0x260449182a38546 0x84c573480f8166 0x9e420c8d8a90cf))) (q (q (w 0x24ca20cc49d1752 0x332a0ddc1b70376 0x368433486490afa 0x394c27e46498cce) (w 0x2866142878c9367 0x16a225fc389097d 0x12944e64abd8716 0x14241b249cd850a)) (q (w 0x187423483030a6e 0x1cc467c8e750816 0x36345aa83768a13 0x409c181885d096a) (w 0x21ac67c800f00be 0x5da42ec4690a12 0x12c1fc80f90106 0xd9448a83890092)))))) (q (q (q (q (q (w 0x217402f806f0e62 0x11a44358cf9001e 0x1be1818509204e 0x13f21b2cc7106d1) (w 0x12343ab83f9890e 0xd941f883ef0786 0x14248138cf910d6 0x1be181846900de)) (q (w 0x1860308cf106ed 0x18603083e70629 0x188a181c40b06ed 0x18443734315841e) (w 0xf9e61a853e86cb 0x1d8a205c6310d81 0x2e400745099d4e 0x1b9e05c822a8d83))) (q (q (w 0x1b02398cd1b045d 0x10e2360cdbf17d2 0x13242d883251426 0xafe32882be8873) (w 0x47a083c4cb020d 0x14c4465411f87a6 0x1c745db86a317b6 0x19842c68a550e36)) (q (w 0x16366c685068a63 0x14c2330c2691b49 0x250c1bf8251032a 0x19144018235093a) (w 0xa9e1538f5c84a3 0x248a298c3d11081 0x11744f646a38312 0x2ef46538f108e3b)))) (q (q (q (w 0x4341f248418b5e 0xc8c0ca864f176e 0x127411a8b971286 0x19142b784c7099a) (w 0x2e4c1d48ef0821b 0x3bf47924195976e 0xdc4124323873e 0x368440740379266)) (q (w 0x203e13c8ba90402 0x193a509c6051b41 0xa946954b3f8dc6 0x9ae5af826a96ab) (w 0x362a49bc9370459 0x127413c8fb311a6 0xd747438b7091a7 0xd76322895d1e86))) (q (q (w 0x2bf24aecf0b14a1 0x30e400080130656 0xdbc36d86cb0de6 0xcae3038c9707fe) (w 0xd5e1ab839d15f9 0xe76210860b1d35 0x1ba428d89711c29 0x2f0460285c315ee)) (q (w 0x137c3178bb30e76 0x12ac74b8b2c8843 0x137c006858c8d97 0x12e445d400d88b2) (w 0x135401c843e8973 0x3b741b98376887f 0x293c25b806f201e 0xdce4fa846f024a))))) (q (q (q (q (w 0x13b41b9884503b1 0xdce7ee82dc83b3 0x403a26ac0390ea9 0x3844fa458d896e) (w 0x1d522c6c58d0de7 0x116c3af48bb88b6 0x25c60e5817688b7 0x278a527cfff0de5)) (q (w 0x194c2f64a5184ce 0x1bcc09284670ce2 0x3dc22f6c58d1c2e 0xc0c59a8abb016e) (w 0x274c68983f70346 0x1bcc2338b790a22 0x385c2f6828b157e 0x7642c68a4f024a))) (q (q (w 0x7663b587528347 0x1d7a145c3b32015 0x83c25845118072 0x17b609e822e8b1b) (w 0x3a2dec1290b79 0x10fc23246f3827a 0xdc782443f8eaa 0x293e01b8e4a88cb)) (q (w 0x804002808f1389 0x8e42028a74800b 0x23e412b44058bca 0x29e43b58bd51152) (w 0x27163b58cc484af 0x19be3378b4b0ce1 0x19c61558e891265 0x2baa53ccad50879)))) (q (q (q (w 0x25f4537813716de 0x28a2537c20b1536 0x13441d34a29912e 0x28a21d3c6090b72) (w 0x89610582251602 0x1992514c5191f39 0x2704333466584f2 0x4241038cca9383)) (q (w 0x19c44c58923015a 0xa143228907008a 0x2b5615285e29577 0x180c20f8f870835) (w 0x36c220fc2a51e72 0x1dfa575c2ab008a 0x12743a94afd97e2 0x3bdc36e4b358ec2))) (q (q (w 0x2dc624f877e9697 0x2de63e280030fa1 0x2e5e2ad8f510abd 0x1e021ebc3d71c59) (w 0x2ef63c1877f005e 0xb020f1c33303c5 0x4946f94bd58ba2 0xdd425e4bf188ba)) (q (w 0x2c41ce44bd86e2 0x30d603288f8873b 0x17b261fce310d1d 0x2fc43ab4c458176) (w 0x3a5f8c7550176 0x1d5c22e812517de 0x122a5f7c75517e2 0x122e3178a6d1522))))))) (q (q (q (q (q (q (w 0xcd4004862717f5 0xe54439405f80be 0x39821cacfd11092 0x3543ab812508ba) (w 0x8aa313c75517de 0x50a5f7c0b5041e 0x241c3f34143851e 0x1d164d2874497e3)) (q (w 0x1d22c6c0b50b19 0x2402c82c500f2 0x3c4c69b40758242 0xe5406f84bd06ee) (w 0x22b47cf8c0f1092 0x13da03cc62f0222 0x13f21cac4c3090e 0x26dc22444bd8e8a))) (q (q (w 0x45c25e48499136 0x212606f8848915b 0xb5409b8143045e 0x117c53081171012) (w 0x12946058121115a 0x269627680790ec2 0x298408b80bb1091 0xb6461f484988be)) (q (w 0x4f42f68beb132e 0x212478c80d5001e 0x22b45308071134a 0x1d842528c0b0242) (w 0x1e631784ed00f2 0x4f4456c89b17f9 0x117c03888c91812 0x12941ca49a594c2)))) (q (q (q (w 0x4dc1cac62914da 0x232403c8fc30ec2 0x18a6313875500f2 0xd0c15a86591d69) (w 0x243c5658ccd0206 0x1044051838d01de 0x18a402e800f01a2 0x44403c89a50c5e)) (q (w 0xad63aa862709da 0x1d8415a81430729 0x189c3aa80791f86 0x1f144af87b480f3) (w 0x50e48389990fce 0x1d443a98b2d0eb1 0x26944648151094a 0x189c3aa84ed0222))) (q (q (w 0xf4c42b873c856b 0x1d643a8857509fa 0x13b408889a7134a 0x1d841488121022e) (w 0x194c667438d8252 0x3b406f860f0c32 0x2d42076ca63113a 0x89c0e3861b041a)) (q (w 0x3b4246838d02de 0x1d847e8829105ba 0x189c2768755056a 0x3a076c1f700f2) (w 0x38bc39941c78b1a 0x26940e387610ea2 0x19402e84ed0222 0x215c3ac41c780d6))))) (q (q (q (q (w 0x1d52148c7510ea6 0x3b60768627038e 0x17b400780d518f9 0x1d4a0e3c58d1fa2) (w 0xad62768111093e 0xe362f6852d1e31 0x226c02f8a410891 0xe3405d80df001e)) (q (w 0x3f44088845f0372 0x48425e405f8b1a 0x17c15a8395822e 0x121c25e452d89da) (w 0x89c0948290897b 0x1d4529820d1c72 0x3f4425e81f505b6 0x2ec00784ed0222))) (q (q (w 0x29cc72e40758b1a 0x1d2148c7c50f7e 0x2ec00780d50cfa 0x163402f852d038e) (w 0xfe202fc2b509da 0x7d43a281f5056a 0x71e1ca82e280eb 0x1d40e3826713c9)) (q (w 0x1d602f8761056a 0xe341338a3717e1 0x1c460488490eba 0x1d8403a8a610372) (w 0x1e407682b500be 0x1d7a02fc6270eaa 0x1d5402f807588c2 0x1e606b8a9c80bf)))) (q (q (q (w 0x1a5a076c89b0899 0x48477241c7987a 0xe36462843c856b 0x25921cac1e11929) (w 0x8a21fcc58516d6 0x2cd451b44bd8c36 0x14b63dc87bb0f7e 0x2cd43ae8a370eb1)) (q (w 0x14b629680071fe2 0x20240c28a8705b9 0x8a410684bd15ba 0x17a25ec22f026e) (w 0x1aec24a458581fe 0x44402f874b0f72 0x10f425e87630b0a 0x1efa24ac76100be))) (q (q (w 0x161424a87f113ba 0x2b7402f8761087a 0x906120875e892b 0x1d422c2c05f0d76) (w 0x16143af8add13be 0x12f43ae87630eae 0x1614088852c8b0b 0x147c02f84950cba)) (q (w 0x14b6599875e892b 0x494114820d1069 0x1e12114c22f092a 0x1f4c3f387ab14f2) (w 0x44409f8752892b 0x18ec3af805f0a3e 0x4443dc413f95ba 0x17c08b86b88a3f)))))) (q (q (q (q (q (w 0x1d4c401829d05b6 0x10c471a81f70222 0x12f4114875700be 0x3f1a2c2c4bd0ec6) (w 0xb7410682c512d6 0x1d840fb8b890962 0x8a425e813f0b0a 0x12c60928882827f)) (q (w 0x27ba09fc229027e 0xbc3af4229824a 0x37423e852c897b 0x31fc07a805f0862) (w 0x3761148a03024a 0x17c06e84670a59 0x3c9c71c40dd9406 0x2a9464a800e8453))) (q (q (w 0x8a40a88ae9184e 0x3f4402f8431000e 0x265c3af813f051e 0x11d409f8c0b05b2) (w 0x105402f843101ba 0xf6c00342299186 0x17c56b886d0ebe 0x11ce2398289051e)) (q (w 0x265c2e58ad712dd 0x11cc5f3828f1fa2 0x8a609f82890452 0x8a406e81110ea5) (w 0xa3e24387568453 0x1cf425284cb09f1 0x1d8402f81110f8a 0x1d5a088c51f1fa2)))) (q (q (q (w 0xf5c3a4447381ba 0x444239849d13fe 0x3747e8876104ce 0x1422088c13f0452) (w 0x285c14e87570862 0x1d8402f81110242 0x8a406e813f1fa2 0xb1423d8aae8223)) (q (w 0xa243ae81fb05c2 0x4840888229027e 0x3f444ca87608223 0x8a43ab876300be) (w 0x4fc06e8111051e 0x36cc58188f881bb 0x37606e813f132e 0x3743b58b3300bd))) (q (q (w 0x280c25e888a8223 0x44608880dd00be 0x1a09fc1d901b9 0x27643ab41d98ad6) (w 0x44409f80dd014a 0x454003405f80be 0x82c54940dd8ff2 0x4fe507805e8223)) (q (w 0x4fc0fdc4610ea9 0x22c1da807e827f 0x4840bf81f115f2 0x2b0416d41f180c6) (w 0x22c1da8a8d00fe 0x10f40fd407f810a 0x19b209fc13f03f7 0x11ac3a94229963a))))) (q (q (q (q (w 0x262a09fc13f0513 0x1bc3be428f9382 0xa1471b42c58f0a 0x1e2460a878c876b) (w 0x1cdc3be8c6d1c5e 0x130c6a3889b0f06 0x33946478ccd06ee 0x3543178acb1056)) (q (w 0x4ec0b743d7801e 0x1d341218f4905ae 0x393c213831301f2 0x323c6668a411136) (w 0xad41eb8cdf19ca 0x35407c8117024a 0xe52189cebd001e 0xe5602f817f0292))) (q (q (w 0x3f64259839900c1 0xc4c31b874c80c3 0x307429a81748627 0x4fc3af43998cda) (w 0x2941cc8c3a827f 0x3dc67a8ded00be 0xe66213831301aa 0x130c3a88c490e65)) (q (w 0x35407c8117056a 0x35442343d78732 0x11cc5f083d688e7 0x35407c81170986) (w 0xe644e18c3a87af 0xc4c02f83d70676 0xe6606a80f7014a 0x18442985470eb9)))) (q (q (q (w 0xad43ad839500fa 0x226c22484c300de 0x1d8c06a80f71d7a 0x3af444d8c8f0c5e) (w 0x17c0528c3b01aa 0x1bc02680d501ee 0xc4c3098399027e 0x117c75e800f00c3)) (q (w 0x4fe68f800e80fb 0x13942ac86171971 0x2bd4292838b06ee 0xad62e18641156e) (w 0xaf21c5c4170a41 0x284215eccd315ce 0xdda1cac68f110a 0x35c5584399916e))) (q (q (w 0x33bc04d8bf487af 0x6a204dc3350812 0x11745e941a983e6 0x105e2c38e9883e7) (w 0x1cca239c13702f1 0x14b43aa44758232 0x11f6017875488f7 0x117423d44f98ea6)) (q (w 0x1cca238c46708e2 0x33c007811900c6 0x45c07a8c7f01f6 0x3e402c847480c7) (w 0x11c4031882d01a6 0x361c3ab4059822e 0x16408e875680c7 0x11c6105889680b3)))))))) (q (q (q (q (q (q (q (w 0x21ca23ac13712f9 0x230441d8bc11ec2 0x6ac007447b8c62 0x1e0401c86988a13) (w 0x119c5248fdc8a3f 0xd2c5dc4521895e 0x14b61438a888a4b 0x1de229ac62f1529)) (q (w 0x18b449c454788c6 0x161e31789da8b0b 0x21aa2c6c4e51851 0x117435045ed88d2) (w 0x7a615d81e88c1f 0x10f215dcbe30879 0x1bc44446279e1e 0x194e3288a3a8c53))) (q (q (w 0x7c233ec62f1841 0x7464e41f18012 0xdae1b5843c8d2f 0x95a34cc0b31c0d) (w 0x18b45cb425780be 0x122e404848a8d43 0x155a35cc5671035 0x19140c845578c5a)) (q (w 0xd5e2ba83568323 0x4092192c325074d 0x160c2f343a78ad6 0xbae2b782ea8bcf) (w 0x25d2174c57505d1 0x117c7da46bb86da 0x206e31887628ef3 0xa6a075c0eb02f1)))) (q (q (q (w 0x82c443483584b2 0x362c10c8990908f 0x866176849d10ae 0x286a424c15d0485) (w 0xd2e27e839f0696 0x364007485389ee 0x7e4093486b80ca 0x11a40bb8d3d01f6)) (q (w 0x5d2436c8fb060a 0xfbc5e4487380e2 0x5d45828d709107 0x17d62fa8abc910b) (w 0x3eca444c6371d55 0xc2429f488b893a 0x18f455d43098b2a 0x24a2cac7610eba))) (q (q (w 0x24e4838499095a 0x3aba05bc0b701e9 0x33c05b44ad80ca 0x2dc2568e62816f) (w 0x21c4606875c816f 0xa7430f8a58912f 0x36b406282430492 0x2da44ec63502ba)) (q (w 0x24a462c467108a 0x9e42f181910542 0x1d4c3ab88c50e9e 0x227471a80ff0ec2) (w 0x24e1d684310cee 0x177c07f85950e99 0x1d442ef82f50126 0xe43d240938eb6))))) (q (q (q (q (w 0x1554553889685eb 0x1d843a8831f142a 0x16bc2a085df01fe 0x1d321d6c0930ad6) (w 0x16bc07f8761172a 0x24e1d680930ad6 0x87409ac0170269 0x1b5413882031ede)) (q (w 0x339463a42038d8a 0x35c31b82431d02 0x3dc05e88c6875b 0x155606b806514be) (w 0x90a2cac05d00c1 0x7f206dc15b01b6 0x18dc2048c8f199a 0x3e0c31b8aee83fb))) (q (q (w 0x1dfc06b855515fe 0x3bea362c7b9118e 0x3aec214489784ea 0x2a8419e48c5994a) (w 0x2e6428c85d70766 0x331219ec3330c66 0x30dc1cc45d781ae 0x57444443998b1a)) (q (w 0xddc27284488b1b 0x270a463cacb17ea 0xa143ed883b101a 0x231241dc40904ce) (w 0x102466b86131386 0x7f606b81fc918b 0x295c05289890ed5 0x57c2ae48c996fa)))) (q (q (q (w 0x1ac0934337866e 0x21a2aec0f701ea 0x5dc1b489350726 0x21e1f4837103f2) (w 0x1c446380f9024e 0xe4e0fc817886e3 0x2ec06f862101d9 0x3b61d0822f044e)) (q (w 0xfa6069815b1a8d 0x243e4c580a516f9 0x243a0b3cce502cd 0x1e0c4e487d31fe2) (w 0x3dc00787db01ae 0x20ec6ad8ebd118a 0xecc346483b8fae 0xd9c46383770886))) (q (q (w 0x103c30c862f116e 0xcb42208c068767 0x186431783b30883 0x186431784408767) (w 0x233c0f581788883 0x351c4518155004e 0x1e0c06b85d707d2 0x18bc3ed82851316)) (q (w 0x110e02f87b90162 0x1e5c3c185550625 0xd82189c409082a 0x324c3e94555897e) (w 0x52c5e348a3891a 0x16bc701825b0986 0x246aa806084b7 0x10242ca40618812)))))) (q (q (q (q (q (w 0x84444240098012 0x7ac0f08149030a 0x8460ae817702ea 0x23322cac1f900c5) (w 0x58e06b816302ba 0x287a167c2cf1111 0x2a12442c8b31756 0x3ac47c148c5861e)) (q (w 0xede1db8ed6918f 0x226a49cc15117d9 0x10c64749658822 0x574435403f807e) (w 0x25ae5748bce8087 0x22e612188b90491 0x7c24b7c15d02ed 0x194375407380e6))) (q (q (w 0x24f400781f183d6 0x57430f86210426 0x22024baca6b07d2 0xaba00dc01b0032) (w 0xabe2be88431dee 0x204a421c2711b49 0x25d4535815d0ba2 0x33c52e48138c5a)) (q (w 0x8ce119840492eb 0x5d2202c63115bd 0x1bc3d4497d9172 0x26263ea887b0ade) (w 0x56c0ae87671ce5 0x6a435e83970492 0xb747a4848f0b36 0x6a606b863703ee)))) (q (q (q (w 0x2c44b68e090b79 0x12342c987b91ce6 0x18bc6f5459b911a 0x24841c48b9e8b7b) (w 0x19442cc8b570cda 0x1af63b4851a8cdb 0x24841bb85cb0c81 0x172e2cf862f0cda)) (q (w 0x6744c7c98f0a7d 0x2d1c3c982170162 0x12342c984e30966 0x1da42e585bd107e) (w 0x2204202877a842f 0x4a409d816915f6 0x1e4c058898f0bfe 0x85c1bb8c150712))) (q (q (w 0x167c41f848d0b26 0x5a63b485cb0b7a 0x1a453681f70dd5 0x27c418d8b7280d3) (w 0x2d4a10bc5150a56 0x103c4fd80d70686 0x6ec2a8431b89c6 0x1dcc137869f0db2)) (q (w 0x220434c812d06f2 0xe2605885150402 0xcda06dc2b901b5 0x11cc0c243378b86) (w 0x522020c1570082 0x19041bb4149833a 0x17241d785fc880b 0x7a656081e888e7))))) (q (q (q (q (w 0xdca073c0e71d29 0x3f941ad42938526 0xdce2c98ff7111a 0xede51283b71ce1) (w 0x194077886b001e 0x6840d440ef80ba 0x35c0aa8abf119e 0xb5480641a98c6e)) (q (w 0x3b340b7861b1e92 0xd2407781a90492 0x94c53280d70c6e 0x17b403e41a983ee) (w 0xdca295c40900e2 0x11fc41343738e12 0x28b432989c309c6 0x15462c2872488ff))) (q (q (w 0xb044cf82590cdd 0x39d4660800e8583 0x37da2e5c4111cfe 0x2bec29b8ce11bf2) (w 0x223462e825f0c2e 0x137458d425f8b26 0x144c63385f88a6f 0x144e2e386df03ca)) (q (w 0xcec2b181c900f5 0xce44bf845d1bf6 0x7942ee407b89ba 0x7262cc8f770bee) (w 0x1ba22b1c1a30f25 0x137c31785851c2e 0x36ac2e582c08b0b 0xebc0e7865103e6)))) (q (q (q (w 0x1cec70b83bf101a 0x341af845909be 0x2bec2fd400d877a 0xd7e2cb88e8839f) (w 0x34b21d7c3e11045 0xefe31784df0b82 0x16663958875001d 0xc04260831b1ebd)) (q (w 0xcd444d8d3d174a 0xfbc22c8d0f00e2 0x9ec35c4301921a 0x150a13dcab3106e) (w 0xc6e2e18b8b12ae 0x130629a860f06ed 0xddc1fb80730915 0x1174397860f16f6))) (q (q (w 0x168a039c4df03e6 0xddc2e881850276 0x1a4454886930cb2 0x7cc26043f78a32) (w 0x130609282e28917 0x104e5ba841306ed 0x183c0f9867d06ed 0x14840f3837683e7)) (q (w 0x373446c82590536 0x119c02f81250982 0x1040b8425983ee 0x12bc26d850c8083) (w 0x2e2c5088f4689b7 0x14362e185a703ee 0x2da290c4671a2d 0x373205bc467024a))))))) (q (q (q (q (q (q (w 0x130405b817111ae 0x12bc6c6454383ee 0x1c4c231850f0a16 0x2dc4702450b8a8e) (w 0x1e0c3bd877d0f12 0x22c449a80848a1f 0x7b40bc8177033e 0x4e458b408580d6)) (q (w 0xbb444741399172 0x33c05a89a0833f 0x82c5238e62819f 0x300405d8b1683db) (w 0x151e31880cf1342 0xf6214ac29508e9 0xa743a783d9823a 0x35c74a817f1372))) (q (q (w 0x27d43ab862f0e9a 0x39420c878488eb 0x1df43bf878d0f12 0x3e2c27e45a38ef6) (w 0x171e3a8875d07a2 0x171c08b808500c5 0x1d3c3a980d71d2a 0x18e3ab84750b46)) (q (w 0x1c46984190f91 0x1e4a042c1610ea6 0x2143b045a38d4e 0x18c3ab81610b46) (w 0x25c337406388ea 0x19442878a9b052a 0x358c622408580c6 0x40c051800f00ca)))) (q (q (q (w 0xf5c2388181026e 0x18c29a874d0207 0x1dfc00387808303 0x12744d987cc852b) (w 0x1643ab8753000e 0x1d840c085a3052a 0x18e0b08063010a 0x216469849d101d)) (q (w 0x164433a829f1739 0xc8c17685eb0af6 0x123426b8c190752 0x31b440884fd08ee) (w 0x4741e8800707ca 0x1d743b081610cee 0xc8e5f5868c8303 0x6043ae849d1c09))) (q (q (w 0x1d3c03187530ea2 0x30f422340638eae 0x1a44349861919ea 0xa3435e41818c5e) (w 0x103c6028af70c46 0x29bc336837709c6 0xf5e31786510b3e 0x85a207c1f91f5d)) (q (w 0x234c3c242179686 0x2a6c23d44758832 0x11ee5da83d70a3e 0x143e27b827f0695) (w 0x11ec2c8c761093a 0x11ee08e80631e3e 0x33c07180df03d9 0x7b631889290a8e))))) (q (q (q (q (w 0x1f241f282ed042d 0x152c1eb87cb0f4e 0x1c2ef865d11ee 0x151e5fc8750842f) (w 0x11ec03182170b21 0xf5e1eb8754842f 0x309c11782e516fd 0xb9441c459182a2)) (q (w 0x47410b45c78af6 0xc2a583d6842f 0x259c2e3842287af 0x127420c8591014a) (w 0x85c35f83d70e6a 0xdda031c06308f6 0x11e479542178cda 0xa7c7c3817a87af))) (q (q (w 0x239c1eb88930dfa 0x18c3a9417b8402 0x3f82031c7570e9e 0xeec08b82cd01ae) (w 0xef439d8819053a 0x10b21ebc45d103e 0x188407c88a1022e 0x137c3c6871d01ae)) (q (w 0x10b64868ae708ba 0x18c017875507ae 0x1cec2ea82c087af 0xb06328881f077a) (w 0x25221dec54b07ad 0x1ba4406848d07f6 0x137c317845d103e 0x18e41de84cf0f42)))) (q (q (q (w 0x19e21dece9700c6 0xee41dd815101be 0x207c39d82c11032 0x117433e87610206) (w 0x10fc3b0410389be 0x40e1de80630206 0x3ec07a806511e5 0x76c40e8f53014a)) (q (w 0x1d7413f845d005e 0xfe2081c0630206 0x18143008c2b1442 0x40c23e42c1815e) (w 0x40e3a9874f00c6 0x137c3b085450dd1 0x1d5403181030c5e 0xeee74b8063005e))) (q (q (w 0x10842cf8e1704bd 0xeec08180630ec2 0x215408b8dae8777 0x6041d7829d06ee) (w 0x137c081845d0cfa 0x11f41dd865d00c6 0x18e3a7875300c6 0x3b32081c1eb18f5)) (q (w 0x37c415c85d90396 0x18c3b0874d0a7a 0x108c5108c768397 0x2c4303840107fe) (w 0x1d5c3ae894b093e 0x1d4402f81610402 0x72e3ad80630396 0x72c1d7ce9700bd)))))) (q (q (q (q (q (w 0x16f413941cb80c6 0xef65b88b350777 0x2c466489910f09 0x17c13982dd0f1a) (w 0xf5c2de876087af 0x18c0e581f7077a 0x1f6c1dd8782877b 0x1ecc1dd877c87af)) (q (w 0x72c03183d7077a 0x127c1c487588777 0xb1c2b7876102d2 0x294416e829d006e) (w 0xef66358fa482d3 0x45c1de81690ea1 0xe220b4ca5105c6 0x15bc24787d3091a))) (q (q (w 0x1f543d487db0b36 0x2024090803702d2 0x294416e82e3053a 0x72c0fb805f0776) (w 0x4e40bc416980c6 0xebc03141cb9d2a 0x2614117416982d2 0x7cc0b442e394fa)) (q (w 0x2db20b4c75300c6 0x78472e895b0b5a 0xebe16d81d103d6 0x2cac00980111101) (w 0x1c3aa43bb8036 0xf5e0b48161077b 0x8844ba81290111 0x2c432382851646)))) (q (q (q (w 0x10f40fb8757093a 0x15bc3d44089800e 0xf5c044875487f3 0x13e43a9816900c6) (w 0x18e031805f02d2 0x2261008da10a51 0x2b120b4c54b0e9d 0x3c7c3a743d7818a)) (q (w 0x3a5c21644218eae 0x223a23cc00d085b 0x116423c8d3d05ca 0x18c210854b00e2) (w 0x11e62cf8e168843 0xc02210c4210e9d 0x11e422c83ef1046 0x1d4a180c4df1962))) (q (q (w 0x106421e44218842 0x1fb223cc7d70f9a 0x15ac3ea852d0832 0x11e61de83db08f2) (w 0x10f415d849d0695 0x1ffc1c18ad08577 0xff41b5838d1116 0x18ac2ef8755087a)) (q (w 0x1d843b487c88707 0x11ee1338279087a 0x159c23d83490705 0x234c20c87de8707) (w 0x1d5c1c1852d0fda 0x10840318479077a 0x1d4c3a7842108fa 0xe0c537874c8707))))) (q (q (q (q (w 0x6456944218ec2 0x362c799881d0cd2 0x13dc27e839f1592 0x45c32e878315fa) (w 0x11c441685d68033 0xd2422f81b90032 0x661c180630842 0x10863f98a6f0f11)) (q (w 0xddc2718c05128d 0x167c314866d0a36 0x10843b084798c5e 0x6600c838300c6) (w 0x35406886f31ebd 0x29456488008843 0x1c422f842101ee 0x19743c18afd0cba))) (q (q (w 0x175c4828d5c88f7 0x18bc038845f03da 0x123e09b88e483db 0x18c00c81ed08f5) (w 0xf200cc74f0706 0x15c18b80c5029e 0x2bc1b080f70d4a 0x1dc17280a50152)) (q (w 0x1acc1e18b431942 0x13f41cf84d70d62 0xd2424f8c4b1632 0x204422f8071000e) (w 0x371c0dc811716c2 0x1d6c32886770eae 0x641c180630ec2 0x6e408b850e807b)))) (q (q (q (w 0x18c01e8757093a 0x11e43ae403d8706 0x99c16440578ec2 0x6e40768179022e) (w 0x20aa03bc07108be 0x1084622844912ca 0xd2c133807108be 0x8c424e84f70986)) (q (w 0x117c21080f881db 0x8c4076811700e2 0x10841b8405780ae 0xf402b875681db) (w 0x1d3c00c838300c6 0x340314019877a 0xf65648a96801b 0x6e402bc1db1ea5))) (q (q (w 0x9fc160881c829f 0x1d820edc4ab1462 0x177c0068063029e 0x24da006c3830032) (w 0x14fc29c82e50c3e 0x343a7414f8af6 0x18c180875c801b 0x2a5a006c019001a)) (q (w 0x341de40199706 0x18bc03b8062801b 0x341ed815101d2 0x7b407640778706) (w 0x18c03b807108be 0x266431f40778706 0xc0445a40e9893a 0x1de03b8063001a))))))))) (q (q (q (q (q (q (q (q (w 0xc143856b0f99 0x266c17283e681db 0x12ac160c27f03db 0xf6c0a880ed0ec2) (w 0xb2603b800d0706 0xa1c31485670f91 0x99c0f643018006 0x2cd457d820d044e)) (q (w 0x1d84038875702f2 0x474429437182a2 0xdc443d8b3504fe 0x18c16483010ec2) (w 0x1d3c03b800d0706 0x363a9807708fa 0x3d7a03bc11d206d 0x25c2025c1750096))) (q (q (w 0x33244dc868f03c2 0x2da444d41e18ca2 0xda41b383070882 0x13f427b83c30986) (w 0x18bc0f0845f166a 0xb26006806300e2 0xc0622f80710885 0x2640fa8a2f00fd)) (q (w 0x45c2438bf301f6 0x117c0f083010592 0x18c00680710c5e 0x1fe3ae81d90eaa) (w 0x78405889cd0fd9 0x2663ea80710c5e 0x2643e588b5000d 0x1fe006806300fe)))) (q (q (q (w 0xffc2618ed90a9d 0x252c4d6826f0502 0x1bd204ccb6113c6 0x3e407d80c5014a) (w 0x117c3178099022e 0x266006806300e2 0xe241bb848d0069 0x26c451085351012)) (q (w 0x2d6428a82670ca2 0xecc3e989e30886 0x1d743a682010132 0x117c317807f07b6) (w 0x1d6c031800d00e2 0x1fc1ed80070eaa 0xbc2458754806b 0x3aa01ac00d006a))) (q (q (w 0x175c74a813903d6 0x25d422f80d715ca 0x3401a863100e2 0x2661de807f80c6) (w 0x3d1407181eb1d29 0x50418381a702f2 0x1c44ba83e9001e 0x3404c83db01da)) (q (w 0xd603f803500c6 0x17a03fc267029d 0xd63a9800d006a 0x220442182831995) (w 0x242c11f40999316 0x5dc094814b1102 0x804038845f02f2 0xd4031874d03ee))))) (q (q (q (q (w 0xf043aa40e3801a 0x35c0e540e381c6 0x7dc318807112ea 0x6740738fb481db) (w 0x1c44ba8179174a 0x7dc15c82e116ba 0x2d7469080ed068e 0xd40fb827300c6)) (q (w 0x17c3a9800d01c6 0x2d0c26b400d801a 0x1d6463682ed1e16 0x1d3201acb610ea2) (w 0x139c14a406382d2 0x39e20c8b6481c7 0x1e443ce85770b45 0x35c021897c81db))) (q (q (w 0x3e628c816502ba 0x4e6228868b1629 0x4e20a7cf1f0ead 0xc5c4ce41398c5a) (w 0x233430f87990272 0x35c44480f90486 0x1e443ce879707a2 0x18c0ae862d029e)) (q (w 0x1244be4139801a 0x146439686a114ee 0xef20a7c15d0c5a 0x18c09c814f1c72) (w 0xc3429d4063801a 0x161421641399596 0xa741fb4165801a 0x4e40628165104a)))) (q (q (q (w 0x18b422e8b7b0282 0x3428c855909be 0x59601b8e828273 0x1d8209cc13900c5) (w 0x38e42c287590cca 0x2e8c1c5899a82d3 0x263437d8279034f 0x8042c282ed0fe6)) (q (w 0x5a43d787890fc2 0x18c00681391c72 0xa8c0b241398e9e 0x18e42a584ce82cb) (w 0x38e09c806301c6 0x137c22e80d71d85 0x18c071800d02ba 0x5a60a7800c8273))) (q (q (w 0x1e9c0b4819f0f91 0xbc0718139099e 0x4fa031c63900c6 0x57c1998779060e) (w 0x117c1cc40e38ac2 0x18c09cc33300e2 0x39c3ab4169801a 0x2cc59440e782d2)) (q (w 0xe344458bbf0156 0x1f2421e83fd13b2 0x234c58987cc8397 0xef458481cb0ae2) (w 0x18c1a4875701ce 0x65c3b640e782d2 0x574038887302ee 0x3403180e7032f)))))) (q (q (q (q (q (w 0x65c323877a81cf 0x1e5c5c287950f42 0x34031816901ce 0x1044190800e81cf) (w 0xccc0f18a8f0066 0x11f40b4c4591446 0x18e03180e7001a 0x1d5a073c35b107d)) (q (w 0x18c07387610832 0x205444441cb801a 0x16541ca41e182ba 0x167c32083771422) (w 0x170c31687610ca2 0x2bf44cd41e3801a 0x9ce32e878312ee 0x1f4c1768575034d))) (q (q (w 0x1bec4c680850f52 0x9ca042c2790402 0x78c13c808503c2 0x3403185c30396) (w 0x2f2a0d3c74f0862 0x345422f8727186e 0x2e6c30e83330b86 0x3403181a70397)) (q (w 0x39b468381d4834f 0x7e42fe85f907c6 0x15d4289811f0e7e 0x39c26187c905da) (w 0x1f1c3d38dc3122e 0x170c316843d0ec2 0xaf413940e7801a 0x39c13c800d0832)))) (q (q (q (w 0x26d46d082a283c3 0x1c1fe8da30aea 0x1bec35680ab0166 0x7845d480850402) (w 0x9e43ab849d0832 0x69c03185df01ce 0x1ab40cb8474810b 0xd245b282790eae)) (q (w 0x18c2ef800d010a 0x1aa438f4085834e 0xbbc17380c71b42 0x8045df841b1aea) (w 0x195418b89d70736 0x15d43cc8f671776 0x1e541fe85df0f22 0x39c0cb877a81cf))) (q (q (w 0x2e143d08797093a 0x18c0d380850b46 0xbcc4a04197801a 0x1b8c37c87190af2) (w 0x2efc20d80891f22 0x12740738349032e 0x2e143ca87a107fa 0x69c04287970b46)) (q (w 0x18c2ef800d0a82 0x2144df847c810b 0x24f2031c00d00c6 0x3c40a85d103e2) (w 0x36c06c8fcf0c3e 0x1d3415c815d14d6 0x28e2042c063001a 0x20cc6e082dd0b5a))))) (q (q (q (q (w 0x2ac2008f9a8113 0xeec1e88e8e8157 0x24cc01b80ab01b7 0x1504044829d1992) (w 0x18c04287610aee 0x2263a8875d001a 0x260432481af0d29 0x8d407489230c86)) (q (w 0x80421883af04ce 0x45c29884c30776 0x12742bb83d109fa 0x1dc43b980da8157) (w 0x39e2bb8933006e 0x1504073829d0155 0x10c4031800d0c5a 0x224042875d093a))) (q (q (w 0x3409c87570ea2 0x32e2042ce9716ca 0x198c27a86430986 0xf0c2bd8761093a) (w 0x1d5c5c585f91fbe 0x3404281f70b86 0x4e4039408580c6 0x18c042847d0a1a)) (q (w 0x29bc3b04063801a 0x1e12039c0630e9a 0x1e0c3be808597f2 0x2ae105858c8113) (w 0x14ec4c283910e61 0x39e28c81510a72 0x3432e80ab0112 0x201a039c07300c6)))) (q (q (q (w 0x14e429d857b05ca 0x1ca044c51902a2 0x1012039c00d0272 0x8aa0cbc59f0cda) (w 0x1b7c4c28185041a 0x69e28c8a7f02a2 0x2ac3c1877d010a 0x170c0cb87610396)) (q (w 0x3403180730c5a 0x24bc5a68c1a80e7 0x14640a88559130a 0x7864d187aa810b) (w 0x24840c2820d044d 0x106c60c832a83c7 0xbb424f811d203a 0xc744ce41f18f5e))) (q (q (w 0x3f4c39185e90d4a 0x43c5c8849705a6 0x14cc05780a90226 0x2a61768a2710ae) (w 0x1c8c195810f1dcd 0x2be254849705da 0xf540998fbd00a9 0x3d5418e83a50b02)) (q (w 0xd5c1e38013133a 0x1c3c195405585da 0x2a402a80af12be 0x1f5c3d487d305da) (w 0x47401a40558f2e 0x150433b81e103e2 0x4e40428e390862 0xd600680630462))))))) (q (q (q (q (q (q (w 0x13d43878f0b0655 0x253c1e8849f12be 0xd43ce87910f32 0x21471c84310a82) (w 0x3403182310272 0x1d840428e3900aa 0x18c00685410272 0xd603982310862)) (q (w 0x2fe42be8acf0cd1 0x15624e865d03c2 0x257c176895d0655 0x1543d787e113ce) (w 0x4e424e84311c72 0x18c00685410112 0x2243cc4055893a 0x1e42039c49d01ca))) (q (q (w 0x1543ce80730272 0x1d5c01a8063001a 0x170c0cb8760806b 0x151c3ac40558c5a) (w 0x1540e5849d0112 0x1d5c006803500c6 0xaea02acb65006b 0x1d82039c11d04fe)) (q (w 0x2c4414a408593ea 0x32cc28481848153 0x5443bb85170dbe 0xcdc316851914fe) (w 0xd40398754815f 0x17c3ab874f00aa 0x16143b0403580c6 0x39a02ac00d006a)))) (q (q (q (w 0x18c01a858502d2 0x254401e4073801a 0x1cc2c280ab0ef6 0x154006803500c6) (w 0xa740628556807b 0x18840a5823b047e 0x8b40b981ff0c36 0x66c0d283110042)) (q (w 0x14ec4c283910b52 0x3428c81510a72 0x1d442b9875c8043 0xf401081690eb2) (w 0x137c0b4858500aa 0x1d5401a8063001a 0x85a010c035005e 0x2bc0d3403d9766))) (q (q (w 0xbc00c40558c5a 0xddc1f585f70af6 0xf43b080551826 0x842e185a7137e) (w 0xd4031800d0c5a 0x663a9806300be 0x1c8c1e484c909f5 0x8608e80772036)) (q (w 0xd636782090d3d 0x108a01ec3911a35 0x1a3202ac21f166e 0x186c1068dff17aa) (w 0x3684556888a80c7 0x2ae02f877a80e7 0xdda057c0d70495 0x3962e185a712f6))))) (q (q (q (q (w 0x18bc4f58cdf038d 0x19ca087c4570812 0x2941c8898b04ce 0x44e25d8cd1084e) (w 0x43c099c0c511d9 0x18bc08987170896 0x194400c84570812 0x604099844a821f)) (q (w 0x4ce00c84090c5e 0x130c3ae811d18d9 0x1d5c00c84570266 0x5a63a6874f0ea2) (w 0x337c1dc8ba50645 0x25ac38b837713d6 0x2a1444f876b071e 0x1024317858702d2))) (q (q (w 0x27aa0b4c01908ae 0x18bc67787170136 0x9e4464409b88ae 0x1dec162878d0303) (w 0x3af444d41978f12 0x12fc0168361038f 0x294094842f072e 0x2a14038898b1246)) (q (w 0x65c54f845705fa 0x14d41bb82fd150a 0x30bc03783db0136 0x6422b81690692) (w 0x23bc25f8c2c805b 0x11542048be9084e 0x7f20b4c37705fa 0x56c4be419788ae)))) (q (q (q (w 0x115c06b803f0397 0xb431780190ece 0x19c0e3844c807f 0x115420480d700e2) (w 0xb401f862f038f 0x18bc515402d8032 0x224c14f874c807f 0x14943a881af114e)) (q (w 0x9e45048bd1059a 0xd0c1cd8761023a 0x18bc22b89eb19be 0xb401f80190812) (w 0x161c5d741af8032 0x78622b8a85113e 0x9fc73584a50695 0xfc0d781e083e3))) (q (q (w 0x1d3c3ab8019005a 0x3c4148784835f 0x1e24464890d1ab6 0x7f622984090b82) (w 0xa745b68643051d 0x102413c81fd104a 0xee440b80c508a6 0x1d8400c862f046e)) (q (w 0x6411b83b9122e 0x7f600c89e90c5e 0xb9418789a90f31 0x209414e8b6d164e) (w 0x24346ad800f0ef6 0x1e743cd87a10ece 0x3142e0816103fa 0xefc1dc8917102e)))))) (q (q (q (q (q (w 0x6411b84530812 0x243400741fd8c5e 0x64c13d4209861e 0x85e4d489cb13e2) (w 0x19dc10b82090eb1 0x12345c08a0b05ca 0x114c2e088990852 0x5843ad80190812)) (q (w 0x114c20483bf0736 0x1e62104c7610032 0x21dc486800f118a 0x123417282090f3a) (w 0x1d8444c84291416 0xee418b891703fa 0x114c1df85c1046e 0x64204862f005a))) (q (q (w 0x241a141fd82c2 0x18bc104c45713d6 0x1e3422b880c842f 0x245450342278812) (w 0x2418b8d5b1326 0x1fcc3d9845713d6 0x85c113810f0fb6 0x5840fe80190c5e)) (q (w 0x18bc1048018821f 0x356c5d8420983fa 0x6420484570012 0x43c32e820906ea) (w 0x27a40fe81f303fa 0x43e0fe805f0032 0x64087809b0ec1 0x1bc4a883b483e7)))) (q (q (q (w 0xabc3ac41fd8032 0x6cc3ae82c70cee 0x1bc0628825137a 0x7401681fd0032) (w 0x18bc5bb81f30032 0x228a016c10f0032 0x1f6c142856d121e 0xb44c487d50f06)) (q (w 0x743ae84550136 0x644f4810f0032 0x195c28d8314805b 0x2fa40b486c11136) (w 0x26c66f8447005a 0x43c00e8455185e 0xb600c84090c5e 0x2dec66b89c31949))) (q (q (w 0xb400c840908ae 0xb945938dfe8137 0x1d344128993053a 0x43e3a8875d0032) (w 0x1f4c0b4c279121d 0x1f5c3cb87830fb6 0x2f44e480c5021e 0x27ac5bd844b062e)) (q (w 0x1c1c204862f08ae 0x26e04d8019005a 0x5c2087c11d03e1 0x61409d85390336) (w 0x1a240078ca3042a 0x11442ad833f0ba2 0x209449980c50296 0x644e484090c5e))))) (q (q (q (q (w 0x15641fb829d0a32 0x26c2738e390a32 0x6401687070c5e 0x254450c8e368137) (w 0x2a441bb419b8f1a 0x10bc412830b053a 0x1d140cd84fd091a 0x31466b85510e0e)) (q (w 0x272431784090896 0x19407d8121022e 0x115c0168b7b017a 0x2dec032883b0032) (w 0x6420484570c26 0x1aba04dc09b005a 0x20944de829d0296 0x173c19c8451018a))) (q (q (w 0x2f600c84090c5e 0x141a0cdc45716f5 0x104c25a8c43070e 0x23543a68825053a) (w 0x314016840908a6 0x27a400c809b102e 0x4f45ec409b8032 0x18bc031845716f6)) (q (w 0x17c04d8019005a 0xb404d82250136 0x271c3ad402d8032 0x474166829d0cce) (w 0x2b12031c4a5050a 0x2b40538da116d6 0x1dec3cd82011316 0x1d5c14284a500c6)))) (q (q (q (w 0x111c06283170ec2 0x18bc0d7845516ee 0x64016803f0812 0x1d3422b813280c7) (w 0x34444d409b8032 0x2ddc223816700d2 0x2f140bf809b08aa 0xb4204862f00c6)) (q (w 0xd946bd40638032 0x8f44de829d0296 0x115c309844b018a 0x6438384090c5e) (w 0x170c3a680bd0402 0x2ec2031c063005a 0x22641ac820f090a 0x337c223851b1136))) (q (q (w 0x18bc22a806f17d2 0x1a60f0803f0812 0x64031802d007e 0x26e087874e80c7) (w 0x18c01f82b50ec2 0x18e3ab8019005a 0x18c0d7806f0099 0x21fc29c40bd8032)) (q (w 0x6435f85970276 0x4ce016862f178a 0x2fd432b88ed0d21 0x16742238e4d018a) (w 0x4cc22a806f16ee 0x102431780bd178a 0x1a4031802d0032 0xfe00c802d007e)))))))) (q (q (q (q (q (q (q (w 0x34400789c91619 0x18bc22b86130896 0xfc00c87070812 0xfe00c89e900c6) (w 0x1a3432c8afb08e5 0x7420483bf0b92 0xfc4df862f08a6 0x8a2016c019005a)) (q (w 0x115c00c403f88fe 0x64328811280c7 0x10243a6876100d3 0x139427183770032) (w 0x12ec01f40bd805a 0xfe2048651182a 0x44e75e8d4f01f5 0x65a031c0630179))) (q (q (w 0x2f615f80d71092 0x138c1bb80190976 0x1d841a4802d09ca 0x12ec44f406380c6) (w 0xb427284e306ee 0x18e03187610032 0x137c099c10f0ead 0x18e031874f005a)) (q (w 0x45c243806b0225 0x356c668411388ae 0x6420484570012 0xb427284e306ee) (w 0x1dac668406380c6 0x1df20b3c40908ae 0x1ecc25d8069017a 0x138c1bb80190812)))) (q (q (q (w 0x30c4031802d09ca 0x139427183770032 0x1bc1ed4069805a 0x1d6205ec0190272) (w 0x2f4034874d02d2 0x1d7422a81c700de 0x18bc00c874f0ea2 0x1c4489406980c6)) (q (w 0x6422b8751017b 0xb427284e306ee 0x1552034c06900c6 0x1f40338ea1088a) (w 0xfc3d982fd00e2 0x137c00c840908ae 0xb427284e306ee 0x130c5f2403f80c6))) (q (q (w 0xfe034803f005a 0x208422b80090225 0x640b38019007e 0xb427284e306ee) (w 0xb601684df0eae 0xfe4a18d99176d 0x1f12031c02d0ec5 0x1f12033c7a31e3e)) (q (w 0x3645734069893e 0x3c203ec15d059e 0x14bc1bc40f181ae 0x4e6058899112da) (w 0xfa0b4cd970ec1 0x131c26686450432 0x2cfc0008138807f 0x2f743648fa509de))))) (q (q (q (q (w 0x131c26683e50dfa 0x1d443a989ad00c6 0x5fe6e9864e8273 0x65e15581bb0d0d) (w 0x35fc04082e71655 0xaac77f85ef03ba 0x1bdc52640818552 0x864575810d05ce)) (q (w 0x1a7201fca55007e 0x260435b84230036 0x1dd41008037019a 0x1c142918a4c821b) (w 0x1b4c306821f0dee 0x54c04a808f0da2 0x19345d685af01b6 0xb6a047cca70402))) (q (q (w 0x2d240fa8ecd1a4e 0x46c3fd87a30e92 0xb43c78e97023a 0x3e46064095822e) (w 0x1d741738759167a 0x3a5c53284231322 0x18dc0b4874f0162 0x1d3426384cd022e)) (q (w 0x25408e84f109e6 0x202a06dc7510272 0x8c20e80c3115e 0x1ac078808b014a) (w 0x20840fa863701ae 0x13d41e18117090e 0x25406d874d093e 0x47409c40238272)))) (q (q (q (w 0x99c14e89828117 0x46c4f1810d0e92 0xb4218806900ce 0x40fc0114067822e) (w 0x2e3c3ae40698272 0x10c4040803f0ec2 0x131c26684f3022e 0x4343a8867f053a)) (q (w 0x22c03380691042 0xdec21881390046 0x1d4c09c802300ce 0x1d6c31980f88047) (w 0x1d442b7874d161a 0x2202033c023007f 0x127c0588423130e 0x1a60b08e390a32))) (q (q (w 0x3a5c02a85930e69 0x15635f849f0162 0x1d8475681290689 0x8040348055161a) (w 0x8c03380631b2e 0x14dc1bb40238ea6 0x1e8202ac8d10306 0x19e3c98797093a)) (q (w 0x240a034c8910f89 0x6f2040c4d909ba 0x22e15581b5194e 0x25613882830db1) (w 0x30e22c844f169d 0x114c25b808100a9 0x37e45fa869680ab 0x5ba06dc4590306)))))) (q (q (q (q (q (w 0x287419f80f7004e 0x1843b3402795ce 0x29c0568b3a80c3 0x50429d40ad8402) (w 0x39c4007861d1aa6 0x18dc26e833b199a 0x1ea078c45d01ae 0xcb4687407b8b8a)) (q (w 0x341209cc45f07be 0x2a2c040414188ba 0xa941ec408189ba 0x3c06a8ccc82a7) (w 0x6be03781b082d3 0x17bc17d85b11249 0x219c4be41b18be2 0x6ce31a815d0492))) (q (q (w 0x9e44cd88d300e5 0x1ce24e8ba90166 0x376c213861d15c1 0x3b8c5248ad90bea) (w 0xe720dac1eb024a 0xc0c21441bd8956 0x48c03588c683c3 0x7ce277865e83e3)) (q (w 0x7d63a9846b0ebd 0x7f626284c9147d 0x322a104cd590e99 0x1d43aa82411c6a) (w 0x3ea43af88c303ea 0x1d63af8fa10ebe 0x22e10081bb0115 0x1a020ddc3cd09a5)))) (q (q (q (w 0x1fb20fac5b5099a 0x372c5344215850e 0x12444254217863e 0x179c5d08b4a8433) (w 0x6c437686ef170e 0xd5400a86ff0dfa 0x6c66fe8760802b 0x1fea10fc5630f85)) (q (w 0x8962188b2f0072 0x89e3c38c890f09 0x88c2bd857d0252 0x88e3bd82791e6a) (w 0x21c2114c6031dcd 0x2d6c51e88930de2 0x15bc1928eef0866 0x8b603a8843063e))) (q (q (w 0x1834488843506a5 0x1c0c000801b0026 0x1b3c44082010132 0x6ea000c98b012a) (w 0x22c0cb8f250c96 0xb32009cb5f082e 0x9a4103898b020a 0x225c01b80131e0a)) (q (w 0x4e1008909054a 0x1d43ea80230f95 0x1ee401187b6812b 0x18c03a409980ea) (w 0x1e3a0cbc755020b 0x1d5a0ddc781005a 0xb43e542378046 0xd6c12f423b8fde))))) (q (q (q (q (w 0x101c1b69030847b 0x162c76d423f8e02 0x18c3aa42418506 0x1e8c01687948497) (w 0x1f1c01687dc84d3 0xa0628f878c84e7 0x2d145ed83c50df9 0x63c4404287a03a)) (q (w 0x474143418f9316 0x2b842598fd8851f 0xbe428c85930dbe 0xec46ea429f8c66) (w 0xce40a585fd137a 0xa8e31983190b8a 0x8fa14fc29f06e5 0x5f4381860d0122))) (q (q (w 0x28a40c2824f0db2 0x3422048c5df082a 0x2a620bec2750d46 0xdc17484d10996) (w 0x1aec01a80310192 0x262c00081310db2 0x191433888811086 0x441a8400180ea)) (q (w 0x21941d186090036 0x32c2158a4b0db2 0xbc2008c6450ce2 0x19145c98e410aea) (w 0xc9417585a0806b 0x15bc777831f0866 0xea43fe40c980ea 0x180430183cf1c1e)))) (q (q (q (w 0x368417b812b06fa 0x8045338923018e 0xa0c03a856f063e 0x1a7c08c81de818f) (w 0x8cc5a08cd90596 0x263437d80171ad2 0x15bc1008a671856 0x3e1a065c27900ea)) (q (w 0x241c11686fd1e1a 0xc7c19284331dde 0x4ae13c80750ade 0xf2c2508f57069d) (w 0x77e2f9822c8263 0x804063885f05ed 0xe1401a40c7863e 0x3b6c48381910542))) (q (q (w 0x4d44c54035864e 0x293c49941359246 0x8b610f87b88323 0x8fe15284651289) (w 0x9d65118d8d1791 0xa0e3e6802d0fe9 0x2d9c0a584c311c5 0x1e92154c2a5128a)) (q (w 0x2de2155c7a7087a 0x68c3d442af8032 0xbd43d342b58f22 0xafe00c87c48577) (w 0xb2626483f509f5 0x2c92165ca131b31 0x743bf42db8afa 0x643b142dd8f02))))))) (q (q (w 0x34f4563871485c3 0x149a173c4631cea 0x104427542ef87fa 0x1164319882f067a) (w 0x23e406f886c85e3 0x58c463897d0f9a 0x37e0ae863500e2 0x1f43d385750f91)) (w 0x37a17ac0751c72 0x6fc2f508d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,172884213855158276717885331574808635605012),(1,16979255381),(2,30830006724629745713192979),(3,66527433515093),(4,972895731307782279),(6,140203169316985),(8,33434425862899048396035460463722015784834087354389),(9,172884047721941213207384988972891689639989),(10,11419241675325976303854778552950547654230151831605),(12,17114497145),(13,37936842579973),(14,123709488275657),(15,972894626695389236),(16,508960090045816887),(17,7933054824775393484853),(18,13221855373),(19,23204014896508708053304636930521777270029187956880),(22,17114521721),(23,123703179010133),(24,47832446869511),(25,8302016736648811298949),(26,21104030033901339134689810971707801644),(27,34088551882759),(28,139102516093015),(29,594280739471172763566899650624),(30,1135039063399112893),(31,968383879168466998),(32,837766298721116212),(33,1040449723704615046),(34,572025875844210733),(37,1035937327917334664),(38,126459139006569),(42,9335137994716412043477),(43,1013398435233931329),(44,100609676443681),(45,8892303531561723240583),(47,1581108),(48,69521204589672051368272055),(49,14429438073),(51,9298167936027263213632),(52,9372081013107238641757),(54,972865490374950928),(55,15369674953),(57,309518863323345474196433444914),(58,120),(59,53332421566529),(60,1108003718115483700),(61,1085494518890553551),(62,132506655056055),(63,69217054195936639607873588),(64,8449622218285310992597),(66,14363033724),(67,8892303533760947822728),(68,8523427155094132138036),(69,38387564205343480058650671),(71,95043005480889075027917684167204754384991363801473030),(72,2243753830540678437649135576458337440172486082028707872789),(73,7379269653164534194229),(74,69521499724059278435860533),(75,125906699345972),(76,8265096218099816497205),(77,12885925985),(78,572025876515315765),(79,9335016377178527531072),(80,76473044552275886439604329),(81,118207835955252),(84,68916667879370495026470966),(85,100059853537332),(86,3173119234095066554374),(87,1108003718585311284),(90,10000425012),(91,123709353894071),(92,117107988783156),(93,10000310324),(94,1085486271747956937),(95,1013427027905683508),(96,117107988668468),(97,9076811512392449597590),(99,37782732284089649324269613),(100,38388006922701498959192108),(101,2535578530158308645519021142614060),(102,10256777048639016419346),(103,1107991073731534900),(108,118209782268051),(109,9335137992516717584560),(110,76775940166527386445865045),(111,69823878757409779855728726),(112,139103322169537),(113,127008962699465),(114,9408924972111030395086),(115,76171182113334440823947316),(116,563003285440004116),(117,96768030417045),(118,72543445338214383221678144),(119,8486470657789723418761),(120,1031448024156070071),(121,972888031169265812),(124,1108012517295841463),(126,76775681939148449984676014),(127,16979533911),(129,1148524020469473440),(130,1761406),(131,69827377766487),(133,5152341178370925285263061067030534),(134,3394588265863916740661),(135,8389402689),(136,127005875036212),(137,968391026866397217),(138,9371981927318366920809),(143,436900845800923153),(149,314474552710770679474372911148),(152,37782769222615993248432188),(153,15033409601),(154,10773348931998155448364),(155,11611185204),(156,132505581248713),(158,11074052148),(159,1040449724912550020),(160,123709488226439),(161,76775202215699644704063548),(162,1085493419445690420),(163,1031441424602669108),(164,1026924629963341877),(166,4685941425712012869679),(167,9408879935014238224567),(168,15369281588),(169,572010483352526901),(176,1080990367828877417),(177,127008023060663),(178,16616668452505115169720554950204997636),(179,118211795853364),(180,74356907868128919269032068),(182,797206957395509303),(189,16783491353206144923873190786567094278),(190,571992890495377453),(191,44130662770747324395757588),(192,534854476883373740126638710837),(193,1139534415481471191),(197,4686036006805437251688),(198,468429893160804397),(199,30240126902292),(200,30829896044165303590076420),(202,21103766332862303684425424588553699372),(203,1032278),(205,1040453574143418500),(207,454910296508080181),(208,1144046811939709093),(209,16980385985),(211,74357830277400644480991284),(212,5152358509833669833081541937782896),(213,9076816011044274528403),(214,3837386676580475330592),(215,77078319244936979655860425),(216,1013428127953748092),(217,15503646870),(218,5172638439930280988446467359776945),(220,118210990178356),(221,819724409534857270),(222,562996687229427765),(224,12819341489),(225,103914653884478),(226,76775645023141755545518263),(227,1108003720128962743),(228,628950013407430390749389758665),(229,1107986123714527367),(230,9298239987019668201577),(231,1085498367919390906),(234,74357719596934553090506952),(236,544997684231725141),(237,37783101295548811868381239),(238,279807698175818434919547650064),(239,38388006922701498959175713),(240,8117540287063529193620),(241,1139506374780420148),(243,9408924968811622949024),(244,9408974517202073280565),(246,8449347444823514849340),(248,1013428677709848721),(249,17281992426353354555857764344249524294),(250,572024230469443663),(253,16711123029),(254,2555860939762476932879918140325961),(257,14499703846868267417644),(258,8892371100951109099721),(259,571990141984759834),(260,16711852086),(261,12282388532),(262,12550823988),(263,12013690932),(264,8523422688884007436341),(266,1035945570361876582),(267,77076031231611611451564054),(268,4612194978517702336585),(271,1013426472713093184),(272,4612100382582011887636),(273,475423985822573472452710932500),(274,9371959368638165622871),(275,8707682948089889194038),(276,553998285208625172),(277,97867541938228),(278,954831297166606400),(279,103365100077108),(281,2089303612808252278287980057387012),(282,563017030140862524),(283,8265109735503419088949),(285,1035897191648772182),(286,76473450461726246409240776),(287,314467599985224731469088669740),(288,572025878931218477),(289,104465886920854),(290,9408911456361728368806),(293,8456708182),(294,138551351550127),(296,314474553042870632792386609225),(297,9372085506265330876488),(299,8302025743848871223348),(300,77078319244936979051716790),(301,534855083486272505822936105063),(303,76473450452716847795699912),(305,1130522268155822230),(306,1022421581635739802),(308,864760405808562240),(309,14905541204448215752753),(313,1008875593884500054),(314,1040455223410761864),(317,20937795382504471522075606384950853676),(320,963870384137904182),(321,1080933187922559062),(323,1824027674583572512),(324,2039892),(325,1108012517094465743),(326,139100906020916),(327,1824027674583572545),(328,5152326320067437785970676999987248),(329,9372085506265264292013),(330,7896161326732369788982),(331,4990042282926429514364092131991689),(333,1135011022429847605),(335,9335137995816192106689),(337,596756922334681858764337242165),(339,572019281391788079),(340,69823399074479079516725301),(341,963886881912619080),(342,314474552378742799696000426038),(343,1139528367697019001),(344,4648863265240792809516),(345,1139536064412590180),(346,1139520663330553920),(347,1026890542418370620),(349,9335016381576574042184),(350,140203907670199),(351,116556689252436),(352,8449347444823514849345),(353,1144019871287713966),(354,959366782899519542),(356,3837386691425358962720),(357,68725651185709),(359,1085485719978557576),(365,572025879736918069),(366,8301940156755729874998),(368,14228111481),(369,8449563658843757772852),(371,8892371098751280423058),(372,4612231009512804917256),(373,2576175541247685173355517024067628),(375,38388006931717495716503637),(376,76775645023141756283838665),(378,8523422692732297879638),(380,1085494519158989007),(388,1085493418573537444),(393,554662427527168846319212560438),(397,1148555909863891152),(403,38388006963242141405921340),(404,8855464081656862548032),(408,118761551298710),(422,1139536058171293783),(430,314474553079800153585585135681),(431,132506520780973),(437,4464616519029595217992),(439,224306412503116),(447,563017030140936269),(457,132502158188680),(458,631424986976153437152909729824),(464,12617670708),(467,55313042265361691200700503),(469,132504104714428),(470,8486475169636829085879),(474,68726725287989),(475,69521204589664903401627795),(477,34155991763769905492959237),(491,373889023844109959390608637956),(493,1080990369707925609),(494,1013428127551529143),(500,140200686051463),(502,628947897159993720095716720790),(506,468430991934496847),(508,8265042131474853978208),(517,9408924971008901177494),(519,16174579857),(524,8449171789044414685237),(527,4685968437415044980791),(530,38388006922706447634014270),(537,4686036001855420047430),(540,4169432591650964299855),(541,2576175535504770962805170025103432),(542,8322211925),(543,16980386006),(557,15101255800),(560,2040023),(566,16711950537),(568,118209782014004),(576,35737819324452),(579,9664471073),(580,572019281593229374),(583,132502762094644),(585,9372026963314640625769),(586,628942456993733378521336307797),(593,131954818097257),(598,123709353894021),(600,132506252222652),(604,1139543211977056444),(606,136354542051413),(608,123708011675824),(615,9150598488138068787264),(617,3542202753600629358668),(618,139102583955577),(621,9408852907918848819360),(627,8855337975369738035254),(628,4169428079254102941764),(636,123709421158521),(639,9335178524913900683425),(640,74357239909522245437104278),(641,1842040971433844782),(645,1148541614333436064),(646,1148550411634614465),(648,139104865656919),(656,1013431976244936897),(661,118211795820737),(673,9372031480664002404516),(676,572025876515315760),(677,46733606707253),(681,609133602643964089856338354214),(686,1008925076672921748),(692,1013428669790265377),(716,8892362091552159899794),(721,7896161332229927927872),(722,4612194982366663901220),(723,1148550411634614491),(725,1135037413527748797),(729,31435871731116695655735312),(735,38085295888482371839295534),(745,53198861120723673651134532),(749,572017630178107414),(752,7821982504282990583861),(753,4686036000755103023157),(754,2089303610390326816050881071562756),(777,1040450275608510599),(778,135800693096500),(786,1139543211641258036),(787,67076048461901),(798,572025880273887333),(803,563003285574180917),(804,2535581002712844998079120905904132),(813,954868682508107837),(816,35738087759892),(824,572024226576769071),(829,9372053975568166846516),(833,38388006891177951707627582),(845,53332018872340),(847,218254266122244),(848,77077544414125840653402246),(853,959351393092788276),(858,3186967),(863,1035953272043544681),(866,4665489063924440606332902877691958),(867,3252517),(869,563016480653484105),(871,3252519),(874,216057927548972),(875,213861052039244),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,1108018014988288175),(880,68726725288027),(882,7084410009701508612148),(883,959364588171845684),(886,30226466282644251840389124),(890,7121163818632392917012),(893,562985691240636452),(895,217709342736460),(901,9335137989218249908424),(902,97868145918004),(904,567041827846159105529970335794),(905,140202833862860),(911,1010196855121254340687550840876),(916,972888033383858321),(917,1085493419378811013),(922,9298194951023394496617),(928,8412363884684957745217),(933,116556286443604),(946,534854477731978009061391564837),(947,8486470664937690030214),(949,14295408692),(951,9335137992516717682876),(952,25995041347460474903633926),(954,50583239565331),(956,118210990489796),(1004,121508719485053),(1022,463922444504809545),(1025,69827377741886),(1026,51682885672982),(1029,69825297276990),(1033,140203236270263),(1037,16577388670),(1040,12885696545),(1042,34088551882774),(1046,10000318516),(1048,76171218993305741778583751),(1050,1135012122142801973),(1052,129757741613108),(1054,990910679573217332),(1056,4685981958661636489263),(1058,12953329760),(1059,117110606323764),(1062,119303454769224),(1063,972859992011702336),(1064,15100813376),(1067,3837377681477190885412),(1068,977386677893398592),(1069,68311392817365298662866998),(1070,125909182619849),(1072,69827377872990),(1073,125905893654661),(1076,123709756710964),(1077,968374536339792006),(1079,572010484829167648),(1080,69827377872958),(1081,13490241700),(1082,1031448024156020871),(1084,4686035998007800373303),(1086,8522967772538641825847),(1089,8892371098751414640776),(1090,534855082268683806469490794558),(1091,117110606282804),(1092,118209782366374),(1097,3320765255823988736044),(1098,139100100599860),(1101,968384434159108228),(1102,1040432127760121943),(1103,120960709206068),(1106,9371513496330056687701),(1108,990910679572848773),(1109,125905893957768),(1110,564565947841447420656262119556),(1113,572019281996005438),(1114,131956831363177),(1115,972890232944377992),(1117,16711950422),(1118,436899746289295377),(1119,55313042188794999574552649),(1120,140200551833772),(1121,2089209),(1122,1031442526463107124),(1123,972894629782618248),(1124,65289853135177458511552572),(1125,69825498669118),(1127,9076667379610174193814),(1132,8892344072205713907872),(1133,1144045712428294318),(1134,132502896541832),(1135,8043753310768959438996),(1136,132506252288193),(1141,59927746158624),(1144,118761685516436),(1146,968374536339898420),(1148,12282159236),(1149,132504104517768),(1150,68723839205393),(1151,68727664812085),(1152,9076811514592278274198),(1154,1107994922022248500),(1155,69827377725500),(1156,571992890495352870),(1159,4381527874628597679117423983648821),(1160,10847144912743133528070),(1162,138553499295951),(1164,8855446084306689687696),(1165,9298240002969432588484),(1166,15906218120),(1167,8449622214436684669076),(1168,139100905914420),(1169,32989040255012),(1171,562985691509088288),(1172,125906363514932),(1173,38387195238944507204976679),(1174,1144019321397625006),(1176,1139542655241158743),(1178,13825794191),(1180,136904567332916),(1181,3984965149814021595204),(1183,38387453493360987906490416),(1185,69827377856604),(1186,571992890495377446),(1189,53332018872373),(1190,2040039),(1192,8855464076159572877366),(1193,508960090381426720),(1194,1085491219684565152),(1196,1013428127551504567),(1199,454914145604223049),(1200,8523368657785120546951),(1201,4686035998007666155573),(1204,508960090381090833),(1205,7969952816524252307508),(1207,127005875372168),(1209,563017027993190445),(1210,140200686051475),(1212,563017029335531597),(1214,1107986124788383880),(1216,3173222820734921252885),(1218,8449626715836416032917),(1221,32989040254996),(1222,562985691240636436),(1225,4169432588350818664516),(1226,572025878663061536),(1232,9076662876008936013876),(1237,7674714826158011154568),(1238,53332622876704),(1239,572010484829167686),(1243,122602056810528),(1245,38386567995586860485615652),(1246,30240126844950),(1249,139103053717710),(1250,972894630990495796),(1252,127008962683013),(1255,68723168157716),(1256,609121813218970453612662358036),(1257,1031445275444158597),(1258,572010485164728352),(1260,53332153114644),(1264,2040009),(1265,46733271162933),(1270,999917878962176183),(1272,468430992873914404),(1273,6715263423303387627569),(1274,16980295892),(1275,1026890542418370613),(1276,131947905556553),(1278,123709554868369),(1280,68725987065873),(1281,2040033),(1282,16712122593),(1284,562985691106377760),(1285,972895731307806868),(1286,121504558719041),(1290,4058752127208035762198),(1296,3837386691972967055367),(1297,1040455223679312073),(1300,132506655170733),(1304,68727664713793),(1305,69827377668149),(1306,1035927981665927332),(1313,9371981942711529709673),(1314,118758464290951),(1320,103909553528885),(1325,105011884302430),(1331,468430991934283783),(1332,463922444504735766),(1336,117106310848599),(1338,463918595878494230),(1340,4685909891720541708343),(1341,972894631594852404),(1342,124807187562548),(1344,4169432575156343152648),(1345,124805576818740),(1361,68725651234869),(1364,515044718053547153251739172996),(1365,4686036006804967399511),(1370,463926292795432998),(1372,8892344072204908544136),(1376,138551150108725),(1377,88859885128365020432351286),(1378,255033179546553311831286497284),(1380,1135007166018068534),(1382,1135033556780195901),(1383,1135017062092513341),(1386,4686036000755102965813),(1389,16710942774),(1393,35737819324436),(1395,1196169),(1398,35737685065760),(1400,4612194980715517452305),(1401,96218274398343),(1405,16174760113),(1406,9298113876332685008950),(1407,972895729294246023),(1408,117110270369844),(1411,9372026978707803414633),(1413,9371972920119112179817),(1414,125357748330601),(1415,1026930674324349033),(1416,8412616117600708796470),(1419,100616522317956),(1423,8449581677641454919816),(1424,1135037413527888044),(1425,8486403093895547002934),(1431,9371959417022582866041),(1432,135805055565988),(1433,123709286195287),(1434,138552692973661),(1436,104465886683271),(1440,47832917008403),(1450,572010483352567863),(1457,572025879736918076),(1458,14362312789),(1463,118209782145156),(1468,1144053407936053374),(1469,1040453574210543748),(1470,534854477731978015660810477628),(1472,68725651284027),(1474,1139528367697559616),(1478,486445941273698372),(1491,1040449725718405255),(1494,69826370822199),(1502,7896161326732369723446),(1503,391858251249393671),(1505,50583642480708),(1510,68916741670855888258367620),(1512,562985691106353184),(1515,1139534415213010996),(1516,117109935079476),(1519,4612194982366664065072),(1524,968391031362986036),(1527,11007057972),(1530,981902929958609095),(1531,135802303840308),(1534,68916741666347340694356100),(1535,594278926672802243065335120008),(1537,68916741666351189388239046),(1544,9113723013288842002484),(1545,9408974517204422500559),(1547,1144046262788169902),(1551,116009483796532),(1553,4095609582160590848076),(1554,68726255427661),(1557,463906499438460975),(1561,4685981958111276572727),(1562,12282159241),(1564,88255422209552704338296836),(1568,123709890928846),(1570,12617556020),(1572,436900845800652817),(1590,508960090515644448),(1591,972895730301067430),(1603,453124442385452955703035224137),(1604,129757876101284),(1621,69827377668161),(1628,1148555360108077278),(1629,1071983720075550921),(1631,1148550411231813822),(1642,91268592312357),(1644,562985691710398496),(1648,1139543212245663908),(1654,35737685082132),(1661,4686036006804967137335),(1671,118761216090310),(1676,571992890495377430),(1677,1135039063399170237),(1678,9076798003793396162695),(1679,127008023060627),(1684,8523368653936427344008),(1685,53330676531260),(1692,9076784491345178968159),(1694,8892344072204908527752),(1698,752158319288533062),(1706,972895729294057607),(1709,14295408774),(1710,68916741666347340694462600),(1716,2089249138005804045390101610545156),(1717,1144046262788145329),(1719,132506654728328),(1729,127008962560183),(1734,123709689569481),(1739,69827377766453),(1743,1013431976379072695),(1744,563000534513369133),(1748,121504558719036),(1751,68723839320096),(1766,123708011692208),(1775,96768634192005),(1780,106115624206481),(1782,999917878961823879),(1788,1139543211977056432),(1792,1040401339421220918),(1794,508960090381426753),(1799,4058752127208774099017),(1803,139103322218702),(1810,8522967772538641850423),(1812,1013427027099943048),(1815,68725986893841),(1818,139652338819167),(1820,1080989268317249641),(1823,30830486416546749686530052),(1824,38386900045993434027507756),(1825,53332622811168),(1827,1080990362929848399),(1832,623994323798635246088541937828),(1845,68725987065921),(1857,30225359338372845508116486),(1859,4686022496006420889679),(1864,1783478785128718412),(1865,16710942792),(1866,140200014872726),(1867,8389304373),(1869,46733606690866),(1872,120960574890117),(1874,130857387729079),(1876,963883583378350217),(1878,1139543212379906212),(1887,972895729294246024),(1888,572008833883758630),(1892,1315079681447600149),(1895,1842007985816510510),(1901,69827377856572),(1903,4058752127208505663561),(1904,4685981954812607651913),(1907,454910297112125460),(1910,563005484866117705),(1911,572013783632502857),(1919,508967238012370989),(1933,7969898772232433369169),(1945,68725584339004),(1947,4686036006804832919605),(1948,572024230267854903),(1967,1035927980860309638),(1973,37782363340203724858834988),(1986,680100174420918345),(1987,51131653275669),(1990,3136266277794537988117),(2011,2039934),(2015,8117540287063797457047),(2018,132506252427473),(2020,1139536614571745481),(2023,116011228913830),(2036,8744747601617900642452),(2037,76775645023141754673045687),(2038,125352446664809),(2040,8855464099249048592480),(2044,132506990272679),(2048,314473646016437503046470606892),(2066,55313042229327946379411543),(2079,51130982113313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f543e5801d0d7d 0x34f206fc07501be 0x1d5c3e688f90056 0x58c439884d12fa) (w 0x57417a834900e2 0xb940de42f58c6a 0xd240388d3d10b6 0x1fa428d846f11c2)) (q (w 0xbd43ea87bd0d7e 0x6f6118807501be 0x23e4069872b0681 0xee43ab87cd0366) (w 0x18d47528d8301f2 0x6f60de875b01a7 0xf741f781c90185 0x1afc3f480d70c6e))) (q (q (w 0x6410a87ed0faa 0x37e03a80df05ea 0x385c1bb8fc904bd 0x3c431b80551202) (w 0x1f543f480d708ba 0x37c06982150fda 0x1f2202ac1bd00ea 0x177c58783db02c6)) (q (w 0x5da06fc0750ae2 0x217403880191ad6 0x3e41dc87570f4e 0x18d40ae8ea51b06) (w 0x363458f40f180ea 0x18dc03889010186 0x1f543e5816101ae 0x15dc42680df01e2)))) (q (q (q (w 0x15603a80550bbe 0x1c43aa88830ead 0x740198bfc81bf 0x1f343eb83331446) (w 0xd24038884d01be 0xce3ad8075161a 0x130206fc0e30ea9 0x3c60fb8dcd106a)) (q (w 0x6aa07cc31b1971 0x184c6ad800f123e 0x27245148409030a 0x146436f82f908ba) (w 0xfc03a41ab8c66 0x373449684c0837b 0x2b543a741c983ee 0xb431986df0392))) (q (q (w 0x6f43b1825f80ea 0x6f603a802d0a32 0x27240cd84d90101 0x1d40de84a28103) (w 0x1b7c04889ce8337 0x1c8410086330a32 0x147432286710406 0x24603a8273008a)) (q (w 0x1e0c0488e970131 0xcc06f819b0fae 0x1f0a048c0550eaa 0x8f43d0878d0a96) (w 0x146436f81ab0392 0x66e3198075005a 0x42c2ad85ad1759 0x5f44a280370296))))) (q (q (q (q (w 0x3843ce810b854a 0x66c14187890fe6 0x18cc03a802d0a32 0x1e5c09484808337) (w 0x1e0c3ed829f1d5a 0x1d54048819b0fae 0x1d6c019805501be 0x24603882748067)) (q (w 0x177c5878ff10f92 0x139a06fc0750ae2 0x1ea404087a50a96 0x1d42bb80e30bbe) (w 0xad451981cc8357 0x1ea404087a50356 0x1d5401680e30926 0x15dc2ef805501be))) (q (q (w 0xce3ad80750066 0x12b426081490a85 0x1c4441405583ee 0x1f456a874c81bf) (w 0x184c6ad81b08293 0x1dfa0d5c45d0812 0x37c3be8785033e 0x2b4676419f80fa)) (q (w 0x2b615280370402 0x12e46fc826702d9 0x6ac056819e82db 0x13020cfc1050292) (w 0xb40fb81c91582 0x1d3c0d8c07d00ea 0x3843bd41bd8cba 0x6c43d041c98f1a)))) (q (q (q (w 0xddc52884b8839b 0x6ac10f81cd0306 0x1f422e807b0392 0x3afa03ec19f037a) (w 0x1d720cfcaff0086 0x1d5c3ad875500fa 0x6ae13c82b680fb 0x222463780270485)) (q (w 0x57406b80d913fa 0x9e22e8075005a 0x1f42ef82c70e9a 0x1d4206cc7550eb6) (w 0x24406c80330026 0x1d5403e875b0356 0x9c092819e8027 0x3843b0402788ba))) (q (q (w 0x4c4fb874f0067 0x1d54082807d0eaa 0x138407c40138eae 0x5243ae407d87c2) (w 0x1e7412f877a81b3 0x6c43ae40f98a32 0x66c32e80d901f2 0x1d5400980d301c6)) (q (w 0x1d54016875b0ec6 0x140b240d380ea 0x5c64485a9030e 0x29448f89230252) (w 0x147432e82791316 0x1d32002c20108ce 0x1d4016810b004e 0x1d4a013c5190c66)))))) (q (q (q (q (q (w 0x9c3a740d99466 0x4c06985df0eaa 0x4c04080d90066 0x1d54082875b0eaa) (w 0x23e40d940138eae 0xb9c005874d004f 0x6cc7e78fbe8017 0x90401a403382ba)) (q (w 0x123401987850efa 0x2c2f18907053a 0x4c3ab846704f2 0x4c01c876100ea) (w 0xbc3a9875d00ea 0x2e03a80130eae 0x5d445482851b51 0x2dc47c87a100ca))) (q (q (w 0x1d401c815d0366 0x1dea019c75708ce 0x19dc3ab803300aa 0x1e2405b879c8067) (w 0x23ea019c7570066 0x574040c1b3186a 0xcc3df8bbd099e 0xbc21886390016)) (q (w 0x2e03a80130eae 0xe4019cad50ec1 0x1d3a069c01300ea 0x2c3403a40d991c2) (w 0xc421b891081f3 0x4472082e90866 0x80436a86cd0e42 0x11400086450ce2)))) (q (q (q (w 0x424551401180ea 0x40088271040e 0x4c02287990f22 0x1e8406c80f90016) (w 0x19dc3ab80d300aa 0x1d400980390016 0x1d5c01787530eba 0x1d2000c0750026)) (q (w 0x2dc3a7400b9fda 0x1d82018c74d0023 0x4c01c875905b6 0xbc3a9800100ea) (w 0x603a80130eae 0xe52022c2bd0ec5 0xfac46c831b022e 0x18b42e18c1306ee))) (q (q (w 0x119c022878f0b4e 0x34e3ae8075057e 0xcbc1bb85a70ec5 0x119c0388ab9017a) (w 0x36603a802f057e 0x754052861d11bd 0x18b42e18c13131a 0x3643b187610b4e)) (q (w 0xe406984670862 0x1d5c0178001057e 0x34e3ae80750026 0x1d843ac8af10ea1) (w 0x29457140d98e66 0x1d640c0876081f3 0x119c01c80d30016 0x1d40178001057e))))) (q (q (q (q (w 0xc4005c0130eae 0x403a802f057e 0x1e8a069c0130eae 0x14343a7405580aa) (w 0x1d401782bf00aa 0xca4092850a80ab 0x41603a8b071c72 0x894084c285121d)) (q (w 0x41423387e70fea 0x1d5c03a802f057e 0x1e6408487a08217 0x40c260410988ce) (w 0x2df43b04103824a 0x99c4c580a50eb2 0x42c3ae81090206 0x2c0698055020a))) (q (q (w 0x415f803908ce 0x1d40098757005e 0x2e4e480268003 0xe400580330e99) (w 0x2e03a80010026 0x1d3a013c0930f11 0x1d401c8a2901e2 0x2c00987570002)) (q (w 0x9e01380748017 0x1d400580930eb9 0x2e009800100de 0x1d8c019c07d01c9) (w 0x1f60a781c480ab 0x45c09189f305a5 0x1ac540873681a7 0xb9406980fb009e)))) (q (q (q (w 0x88c052891f1236 0xb14273878904f2 0xe428c851d0502 0x1f403a82c708ce) (w 0x1bc3ab800b00aa 0x34e00984310002 0x2c06980550009 0xe43b087570002)) (q (w 0x1e8a002c01300ea 0x156514803301e2 0x1260af80490abd 0x38a40b58d1b044d) (w 0x1246ad86a1123e 0x494081862d0662 0x146428e877b0f1e 0x1402a807d08ce))) (q (q (w 0x1d5c03a80390016 0x4c218800100de 0x39605289ce81a7 0x1244de814b0d41) (w 0x18b407280f5018a 0x119c28c87a30f42 0x18b43b140e580de 0x1482024cd5b0092)) (q (w 0x3c631684e10516 0x124c3fa8a810e91 0x12bc1bb80f10f6a 0x1ac172840d0852) (w 0x38a448d804f15ce 0x3941988049123e 0x1402a80d310a2 0xe403784670016))))))) (q (q (q (q (q (q (w 0x1d400987570862 0xbc3a980010a32 0x603a80130eae 0x119c05e8713035d) (w 0x6000875a800b 0x4fa005c1630e99 0xccc5d38779060a 0x10c07b40498eaa)) (q (w 0x356c3a6804381ae 0x115c2048613009f 0x356c02140558eaa 0x1f2021c45712c2) (w 0x154218874d008a 0x1542a080011c02 0x1ac66a8bde80fb 0x36413c83d10b4a))) (q (q (w 0x1d843a887590eba 0x1140ae80751c72 0xe42a080010e9a 0x11603e807500aa) (w 0x9e41208f370069 0x22743c2877d0502 0x10c403e80450996 0x1d402a85410002)) (q (w 0x45c0e88aec806b 0x1d340ae88c702ee 0xd601a807108d2 0x1d84022c6470001) (w 0x1d42a0803900ab 0x1d4125803500fb 0x15040a98000817b 0x65a01ac0bd006a)))) (q (q (q (w 0x1d3a05ec07514e2 0x1140cb40d3806a 0x1d8a05ec0bd0a82 0x2f4069874d1026) (w 0x3663238760817b 0x2f4265889d0ef5 0xd403e85410002 0x3c603e874c81cb)) (q (w 0x3c40d98c3512dd 0x9a078c0e503ee 0x2f426580f1113a 0x9e03e85410002) (w 0x1bc03882110e99 0x9e072807d004e 0x19142a088ff0001 0x9c3aa407d817a))) (q (q (w 0x1c2c15188de817b 0x246ad840903ee 0x34c013875508ae 0x13f203ec07d0ec2) (w 0x1d44214848d13f2 0x246ad811301cb 0x1f405e84570812 0x12406985410002)) (q (w 0x10c3bd4049804e 0x2402740438f2a 0x12402180bd08ae 0x1e42013c035004e) (w 0xd643c879314f2 0xff420c895f0929 0x1f1403487a30f6a 0x8c400c84ed006a))))) (q (q (q (q (w 0x43aa865d00ea 0x1f2201ac0270a82 0x8fc75686710452 0x1dc44dd86610252) (w 0x5f443e80370132 0xaac5c28b79054a 0x13b400c80350ec2 0x1d401385410002)) (q (w 0xeec15381908087 0x24c42658b410aee 0x12615280750002 0x23c24d808b1125) (w 0x4342bb83d10912 0x232c02480990f9a 0x5f468c8909006e 0x1d841558b79054a))) (q (q (w 0x6402180ed006a 0x150400084ed0402 0x1e8a01ac075004e 0x80400c87c500e6) (w 0x189c21d403780ea 0x1e4c3ca83fd06d6 0x1d401b864515aa 0x1c20c8b06806f)) (q (w 0x643e287a30fa2 0x2cc71f404380ea 0x26bc4ec8775177e 0x1e4c033879507fa) (w 0x10c3228ad503ea 0x13b432e80370bbe 0x7440db893e806f 0x4a43308173047e)))) (q (q (q (w 0x1edc4dd8981021a 0x5f4484887d0296 0x1d845c28b79054a 0xd41a48071006e) (w 0x9c00c85410002 0x18c01ac0750402 0xaa43a7403780ea 0x9c01a80230666)) (q (w 0xdc03a85410002 0x9c1708074806b 0x1d542a08044806f 0x992021c027010a) (w 0x61465d83750202 0x7ac16c8c1717fe 0x5e40ac82d703ee 0x3ec015812102ea))) (q (q (w 0x3574601877917fa 0x1c468f8333116e 0x10c011845f01c6 0x150400084ed006a) (w 0xae03a80270032 0x22743bd89630efd 0x426580270056 0x1d5401b87610a82)) (q (w 0x3aa201ac02713ea 0x360c75288fb0b8a 0xde0ae8b0b0926 0x10e10888fb1fd5) (w 0x1c0ae803700e2 0x643e287d10f1e 0xd40158075004e 0x3b8428e8250806f)))))) (q (q (q (q (q (w 0x1dfc054877d15fa 0x132c03a802b113a 0x1d842a08001006e 0x2043df4049804e) (w 0x1d43bf815d0126 0xdc01a802b004e 0x13c0018048809f 0x640ae80428007)) (q (w 0x10e0388075004e 0x132c4ec8f8d1009 0x10c3bf8049935e 0x9c2a080010006) (w 0x1d5401b80350056 0xc00580228007 0x150400080270056 0x62409a400380ea))) (q (q (w 0x1b1c767892305a6 0xf2c0fe8e9106de 0x80461583d109e6 0x5ea005c4c50992) (w 0x22f41c081f30a2a 0x132400585b3069e 0xc7c1008c2b14ce 0xf441e585be8017)) (q (w 0x47c20185b307ea 0x30ac00587fd1dbe 0x1cd410a87a10f66 0x80420a80030c8e) (w 0x3e1a005c0750072 0x32c6b486490466 0x30ac2b780c714ce 0x263400b82790402)))) (q (q (q (w 0x1d3c3a880750df6 0x1d401c87610002 0xe406c400b8016 0x6d43d5402780ea) (w 0x31c096848d0f6a 0x23400b8ac51b42 0xa6c5738923049e 0xb7c71481eb04ce)) (q (w 0x1bd414e80a51b9a 0x1d401c8201104a 0x4942338331018a 0x58412c81148057) (w 0x85a01ac00300ea 0x1fec3d98825053a 0xcc406280350056 0x43ab812508ce))) (q (q (w 0x8c401c800b004e 0xf5a005c75500ea 0x40fc07982cb1702 0x9e44c580a7022e) (w 0x33640c485e4804f 0x5c053802705a6 0x80407c898b1246 0x1543a7827908d2)) (q (w 0x1d8400580750072 0x42a00bc0750072 0x1d5c09288e10a16 0x5c163800b00de) (w 0x1d5403a803901b2 0x231c61a83308017 0x4a43b285d2802f 0x9e10e821b014a))))) (q (q (q (q (w 0xb94741805106a5 0xae10e8711014e 0x3e1201ac0030eb5 0xa7401382430c16) (w 0x45c50482cd03a2 0x2ad40a5874d002e 0x9e18f846704f2 0x1ccc15882550055)) (q (w 0x2f4416681ad0eb2 0x1d340f88017022e 0x119c13c831f004e 0x23e420540278ea2) (w 0x119c65f8c4113a6 0x14141f081e08057 0x7bc1af830901d6 0x5c01588c10276))) (q (q (w 0x1afc0b08b23022a 0x26c3ab8467004e 0x1d4001874f006a 0x29c403a40278016) (w 0xe401387608057 0x2c3a6402780ea 0x10e0028762806f 0x10c3ae81810e81)) (q (w 0x11a40f8806f0072 0x9c3a7810f0eae 0xf6a021c03700ea 0x1d5c0218a43000a) (w 0x1d401c8003021e 0xac3a7802700de 0x1eb47178742800b 0x233c0ce8178804f)))) (q (q (q (w 0xeac4ba8ae703ee 0x1d42015c6310572 0x9c01580c5042e 0xc15c81e91bd2) (w 0x1d5c01c876303ee 0x1d40028037016e 0x16b46a28244804f 0x29d450a84c30c0e)) (q (w 0x3143a8831f14d2 0x377a015c0350572 0x3c0158e9503d6 0xae1f4897515ce) (w 0x264c00a85830769 0xc7c10c83d10872 0xac3f787b50fea 0x1d5c20a8003004e))) (q (q (w 0x560028037016e 0x25d45738863001d 0x58408a81f707d2 0x1d401b80150d7e) (w 0xe43b080050006 0xd1c78d401580ea 0x3a84246891509fa 0xfa44ba800f060a)) (q (w 0x2dc3ab80710006 0x9e2348017022e 0x9c71a8a010e91 0x11a400b81210072) (w 0x543a680b70eae 0x1d8403a80050016 0x163aa80750072 0x31c064400b9b2e)))))))) (q (q (q (q (q (q (q (w 0x9e3bd8791002b 0x23aa015c001013a 0x1df476d812b03be 0x401382790056) (w 0xe43b080050016 0x3bbc36d400b80ea 0x16e42198ac30d9a 0x2c8c3be8861063e)) (q (w 0x1d426586470f0e 0x543a840278006 0x9c00087570062 0x1d8400582c7000a) (w 0x1d3a005c0750072 0x563a68005013a 0x1d72013c6470e99 0x9c3ab88e113ee))) (q (q (w 0x2c0378005002a 0x2e03a80390ec2 0x5603a8c870ea1 0x1d4439981d70255) (w 0x45c0f8801105a6 0x1d5c2338017050a 0x2c0028035002a 0x5c08b8994802b)) (q (w 0x443ab402788d2 0x2c00a8005004e 0x126472090008023 0x74c0eb82a10b12) (w 0xb4c1668edb120e 0x4439987590c8a 0x43ab81f1050a 0x1bc00b8117004e)))) (q (q (q (w 0x2c002801508d2 0x1d5403a80390ec2 0x1608d82868003 0x1d8a005c0dd0f89) (w 0x1d40018001001a 0x1d5a00acd970023 0x400a80179666 0x24ac760401580ea)) (q (w 0xc0228786804f 0x1dfc17782948057 0x1d4265802b0c8e 0x1d400b80110002) (w 0x4600080850002 0x4a405882850441 0x10643d181f702f2 0x1c452187f500d2))) (q (q (w 0x1c21e81d90eae 0xabc59787ef0016 0x400686390f8a 0x1ef2005c0750006) (w 0xbbc2d1402b8092 0x178426580750f26 0x8c400080030056 0x5c00586450022)) (q (w 0x22fa00bc00100ea 0x5c042402b8ade 0xac12940178002 0x10f411684cb074e) (w 0xb1c00a8761042a 0x34008800b002e 0x1d5403a80030002 0x2e03a80630003))))) (q (q (q (q (w 0x10c400580ad0e9d 0x2005c74d0002 0x6c34f400d8a56 0x181c21186d91442) (w 0x2c40c7826f0eea 0x1d4c4f1849f1296 0x1d6c100814d001a 0x1ac4d5400d8006)) (q (w 0xf0c1e980250e66 0x12340fb84fd0526 0x10a4505811301ca 0x246ad87610ea2) (w 0x3401184570812 0x1d40058001005a 0x3f47fc81768013 0x13445a859303ee))) (q (q (w 0xb400180710ec2 0x1cd2006c0750002 0x2400680230142 0x2c000800300ea) (w 0x1d400080631b2e 0x1f6c25887f28013 0x1d840708756801b 0x11743ab40118002)) (q (w 0x273c05288f0802b 0x4400a88450002 0x1d3400580090002 0x21c69c8bf48013) (w 0x1d4c09383ed135a 0x35c03a802d0272 0x3afc08b8637038e 0x4004845f00e2)))) (q (q (q (w 0x96c3df400b89da 0x117c06b80030f7a 0x40048637038e 0x27b41fd869a8023) (w 0x2c00889ad0986 0x3dc0528ebf022e 0x2406b845f00e2 0x9dc4e8400b8002)) (q (w 0x45c052800b109e 0x117c0388ebf01ee 0x400480d70c6e 0x1d9c07781ca8017) (w 0xc01184570662 0x2406b863700ea 0xa5c57340118002 0x2406b86370006))) (q (q (w 0x2944e840178002 0x18dc75f80f7022e 0x6e000800901ae 0x9600580110ead) (w 0x5c42782770035 0x400480d7004a 0x4400a800b0022 0x6a005c0010016)) (q (w 0x3a6c57387c508ae 0xb400481ff0426 0x5613b80750002 0x9cc3a4845d13f9) (w 0xa741668d2b0232 0x9a413b8015048e 0x1d401684310016 0x400480d70c6e)))))) (q (q (q (q (q (w 0x218c4558aa88017 0x1340fc83f1010e 0xc09c8935024e 0x1c44be8ebf00ea) (w 0x2c000863701ae 0x4445a80158012 0x6e005800300ea 0x15ac3d480150fad)) (q (w 0x1d400d80130ade 0x5600580010862 0xbfc1c885f707b5 0x22dc1b4815511b6) (w 0x1c40618d8d12fa 0x35c480802d0006 0x1d400080090c6e 0x8c403a8015007e))) (q (q (w 0x5600580010012 0x117c04a801107f1 0xc03a845d08ae 0x5400580010862) (w 0x5540d088ce8017 0x18dc0fb82cf02f2 0x25a2008c0d700e2 0x1d743a98733093e)) (q (w 0x71c39484870022 0x18dc03a8003005a 0x2c000800901ae 0x540308022802b) (w 0x40018075002b 0x3200dc00b0012 0xb5436281a91d2e 0xb1c1188ebf0626)))) (q (q (q (w 0xb43eb8011075a 0x24000800300ea 0xedc435400d8016 0x440068d5515ce) (w 0x6c009825b0fae 0x1d4001802d0862 0x2c000800901ae 0x3afc0388016801b)) (q (w 0x2c0048001024a 0x3400a87dc8027 0x401680030026 0x36005800900ea) (w 0x1d422b845f046d 0x36000800d08ba 0x55446781eb1155 0x1c4008897d07b6))) (q (q (w 0x18dc03a802d0006 0x2c000800901ae 0x115c0304011801a 0x25401183f8802b) (w 0xc03a8011002a 0x2c00480010862 0x11740094003801a 0x1d62000c0010006)) (q (w 0xdda001c75100de 0xfcc0f388d909b6 0x5a2004c4670246 0x1dac0a8896b0c2a) (w 0x2314204845700de 0x227c4e1800b8002 0x1d82006c0010ec2 0x24e2006c00d09aa))))) (q (q (q (q (w 0x343af80118002 0x176c0628884801b 0x772009c5af054a 0x2eb477f86dd000a) (w 0x161e885af1082 0x1e5a00ac1a30e9d 0x120c68e40178076 0x18545f78377001e)) (q (w 0x2c22b889f118a 0x59c00081510ed6 0x51414c400b8002 0x11c07b401b8002) (w 0x664007805d02de 0x29ec1068299061e 0x8bc60f822b17de 0x3432e876b08ce))) (q (q (w 0x14e2011c00102a2 0x99c2bd802594fa 0xc6000805e805b 0x1974644803d0a75) (w 0xd60008151001a 0x1d72001c51d0005 0x19745ec820d0036 0x1dac0a88a83045e)) (q (w 0xde000800d00be 0x4c41aa80530dd9 0xc7c21c84e90b66 0xdc10c875b07a2) (w 0x105428e81610006 0x1d5c133875500de 0x6c01a800b0046 0x197402f8bd9041a)))) (q (q (q (w 0x544541822f001a 0xe3af80010ed6 0x2e000820f0dcd 0x6ec41e8ac91b51) (w 0x36000865d0156 0x2ce2001c0030e99 0x56c0b881750382 0x2c0a3800f0037)) (q (w 0x41058151012e 0x99c5aa40038006 0xe00880028017 0x39aa008c1e50081) (w 0x1fc4a140238996 0x10405a800e806b 0x2484146802903ca 0x338441c8a7d1506))) (q (q (w 0xa600081510b26 0x3d7c02d81271489 0x38c038804b02ea 0xde22f800102a2) (w 0xc3d28acf03d9 0x18744db84508077 0x474106822b130a 0x3540bc804b15f6)) (q (w 0x30440d384a500ba 0x13b4163803702a2 0x3d7a01ec0010006 0x1f1201fc00f00ca) (w 0xf401f40418582 0x2fbc01b8c11034e 0x13b416381510006 0xb40f6403d8002))))))) (q (q (q (q (q (q (w 0xf43b0402d9286 0x2462014c7550052 0x55c0f1403d8106 0x1740bc8175112a) (w 0x56449040438002 0xfc0328c4502ea 0x45f78043001e 0x40a887610087)) (q (w 0xd9c45b803c808b 0x5e40ba804b1bda 0x38c03881b9007e 0x117c000815117de) (w 0xb6000802c807b 0x6ec11d81db0fe9 0x12940b08291005a 0x38143f8402d8006))) (q (q (w 0x744252803b005a 0x2fbc01f805d02f2 0xc32e80e702a2 0xa401e80450002) (w 0x1d7a014c4ed0eaa 0xa601480030032 0x13b4000805f006d 0x19c01a8234805b)) (q (w 0x191427680030f26 0xe4c39c40358002 0x1e4401f8e2f00ba 0x30440d3805f17de) (w 0x1d84000800302a2 0xa34008803e806f 0x338453e8bef1242 0xb460881a7006e)))) (q (q (q (w 0x4600081510006 0xb6000805f04d1 0x5fa008c0110ea9 0x405280bb016a) (w 0x402f8794806f 0x39c002879a8077 0x1e44001879d0aee 0x54401e80430002)) (q (w 0x402f80ab09da 0xa401d8011005a 0x4602f879e800b 0x160008029000a) (w 0x29f402e88dd1241 0x2fbc7568ce1007e 0x102014c00102a2 0xa43b08b350046))) (q (q (w 0x14001801902a2 0x8c022402d8002 0x76404487ee8077 0x1f143fa88a50ec2) (w 0x64218803b055e 0x1401680010006 0x2474012402d8ebe 0x40a881790332)) (q (w 0x2e140a88034804b 0x10f400c87a30862 0x4001805f0f26 0xb4008802d000a) (w 0xc3a940058002 0xb64f080048023 0xd6000800305c5 0xee00281fb0021))))) (q (q (q (q (w 0x83411580a501d1 0x940ba81bf030a 0x2fbc01f805d02f2 0x40028151129a) (w 0x40a8803504ce 0x16008803b005a 0xb3408c840f0e79 0x54401487610cb6)) (q (w 0x4001805f0f26 0x280c3e082bf054a 0x1efc3dc805f0f26 0x4600080050006) (w 0x8ba012c0010455 0x405a402d8002 0xf600080b88077 0x302020c0010175))) (q (q (w 0x410540498002 0x13e000820c809b 0x1c32028c0010519 0x449040538002) (w 0x16e00080a280ab 0x2fa202fc0010d55 0x444f40618002 0x1960008bf680c7)) (q (w 0x1b92033c0010cf5 0x460840698002 0x1ce000862480df 0x268203ac001110d) (w 0x461c407d8002 0x20600088f480ff 0x7a041c0011209 0x4416401f8002)))) (q (q (q (w 0x21e00080be810b 0x21a2044c00117ad 0x43b5408b8002 0x23e0008614811b) (w 0xe82049c00102a1 0x408840958002 0x26e000813c8133 0x95a02cc00100b1)) (q (w 0x44e2409d8002 0x28e00081368143 0x2fba03cc00100f1 0x404b40a58002) (w 0x29e0008928812f 0x3112054c001108d 0x406740ab8002 0x2c6000848e815b))) (q (q (w 0x11c2059c0011d91 0x458040b58002 0x2e600080e6816f 0x2ba05dc001034d) (w 0x21d401f40018002 0x2bca057c093014a 0xd401f805500ba 0x1f5c0578093014a)) (q (w 0x150400287550052 0x2f6008843d0ec2 0x1402014c0290ec1 0x291403789850c3a) (w 0x12c001845d015e 0xfc02e8175008e 0x1d52023c093014a 0x1d5c5018047097a)))))) (q (q (q (q (q (w 0x5e457d804f004a 0x14052803f00ba 0xfe00880930a82 0x140c76d8f330329) (w 0x23c2a940478e3e 0x10cc4bc80370a9a 0x391c4b98047094e 0x200c43884c30b76)) (q (w 0x5841418645054a 0x118405787f10f5e 0x1f5c2a0851d0862 0x24c018879d000a) (w 0x1947288b30806f 0x11e502861100de 0x1d5202ec0930006 0x1743f8802f006e))) (q (q (w 0x1f5c05e865d0022 0x1d5a01bc03f000a 0x7442a44005800a 0x2ec12687ef146a) (w 0x2942cc806f006a 0xc432e80030126 0xc00c80370052 0xc05d4035800a)) (q (w 0xd43cd82050c66 0x1d540028031006e 0xd60088005005e 0x280c0198cab0ff1) (w 0xdc3f580110052 0x1e7c01a80051406 0x1401880351406 0xce04980428053)))) (q (q (q (w 0xbc401980030171 0x1fc400c802f0f9a 0x1401487e9129a 0x460018011006e) (w 0xa632584770d09 0x1d82019c06f0c75 0xc27c4015802a 0x46008874c806b)) (q (w 0x1ef405781610025 0x44002845d0bbe 0x28c400184610f82 0x114018874f0c8a) (w 0xdc17880b8806f 0x177c00180450cba 0xde00286770022 0xd601b80350009))) (q (q (w 0xc3d2846d0f81 0x10e01a875e807f 0xfc5b2865d008e 0x177c0018093006a) (w 0x1601b80050022 0xc04980330085 0x1f02002c0050692 0xc1704011857e)) (q (w 0x1f42001c75f000a 0xa019c7cf0032 0xe3a680051f6e 0x25c049801b0109) (w 0x73a001c003014e 0x19ac09385cd07c6 0x2ac07d805500a2 0x102409c8bcd003e))))) (q (q (q (q (w 0xc03189c3011a 0x1d3c5068062800b 0x1d7422b80050ec2 0xb42002c7530eaa) (w 0x4741478d2b04d6 0x26c012401b854a 0xf403e401f8092 0x2d400f8b6f001e)) (q (w 0x1d4201ac637009a 0x354068800f00c2 0x254c22b808d0aba 0x14031848d1042) (w 0x163ab87550ea6 0x117c05580951159 0x1d4201bc00300e2 0x105400580370036))) (q (q (w 0x3572005c0050e9a 0x3dc01d80411136 0x6e001845f00e2 0x180c4058c231e71) (w 0x12a40148f871dce 0x1ad43614029854a 0x10040c980b3019a 0x108c49d88570c16)) (q (w 0x1a0a01bc2ed0836 0x1d5a01eceed184a 0x3da005c74f0016 0x35c22f8071010a) (w 0x28c0c2403f816a 0xec02d802d04c2 0x50a016c0ab001e 0x99c02a8761166a)))) (q (q (q (w 0x403c803f005a 0x18dc20a8677016a 0x1d5c00580050006 0x2e161802c800b) (w 0x3a002c0050ea9 0xc4002403b8136 0xbcc2bf893a800b 0x11600187588087)) (q (w 0x2e00080790015 0x403c80550059 0x35c033402d816a 0x1262888004808f) (w 0x10c45c282a5004d 0x1d8402480050996 0x9c0838004804f 0x6140278074804f))) (q (q (w 0x1266b780b100aa 0x1c43a38c490f61 0x1fac08e804900d6 0x9c26580390f3e) (w 0x38943de4049800a 0x1240028431170a 0x1421e8761004e 0x9c49887f0804f)) (q (w 0x1d3a013c0050ec2 0x9c024c00510f2 0x2e34097858e804f 0xd8c172807f13e2) (w 0x1b3c38d8ac3062e 0x1bfc36b83c30d8e 0x1dc72184fb00e2 0x145401582c90576))))))))) (q (q (q (q (q (q (w 0x16421e84cb0ace 0xc2188281069a 0x9404d88f88057 0x57431a80850492) (w 0x13401582150132 0x10f42188281013e 0x9c002875f0ec2 0x2dc47c80a0804b)) (q (w 0x1c2d1879110b2 0x1e642188567190e 0x22743cd402b8006 0x132c011877b0056) (w 0x55452d82428047 0x17c58b402b8996 0x614034825d0486 0x2a402988f90056))) (q (q (w 0xae026808d016e 0x164015886f0f81 0x94011879f0f16 0x1e7a011c027000a) (w 0x2d9414440259cd6 0x8e00280230862 0x14252882113a9 0xa043c540238046)) (q (w 0x142888760804f 0x13e3108bcc8057 0x8a028c0ff0ec1 0x843c940238062) (w 0x1421e80230056 0x1f8c15987e48043 0x227410a402b8006 0x10c43fb8053874e)))) (q (q (q (w 0x132c2b2902480b3 0x16c44e87ea80b7 0x8c26580590072 0x10c401080270056) (w 0x10c4029402b800a 0x84013802b0f82 0x142658431087a 0x9e02480218046)) (q (w 0x2d8c370837f0559 0x191426585711d0e 0x9c02280250afa 0x8401180050996) (w 0x1426588b28043 0x3a4a012c2a50046 0x132c012811d18da 0x5a012c023000a))) (q (q (w 0x177c002802513c2 0x5e010894d0046 0x30ca012c0210412 0x2d943a587930996) (w 0x10c401180210c72 0x1dfa013c025000a 0x15942658027204a 0x18e45b2874b0f76)) (q (w 0x1421880230042 0x2b6a012c003004a 0x8400280171556 0x1d5c0188023004a) (w 0x5e0b68376800b 0x1cc04189591c2d 0x1433b8079008e 0x34401d40218c6e))))) (q (q (q (q (w 0x1c400d83350096 0x117400e83ef1a1e 0x1dbc0e189548037 0x2243e6401d887e) (w 0x13b4212401d803a 0xc9a011c2a5000a 0x743b0802304fe 0x1d5200ec005054a)) (q (w 0x32011c7610112 0x363c0840908a6 0x34012c0350ea9 0x740118005058e) (w 0x504007401d800a 0x12e4055809506ee 0xda011c45d0306 0x6c3a987510052))) (q (q (w 0x14152823109da 0x60c03d8016804f 0x1422e875d004e 0x5e3b08045003a) (w 0x37e435f807b06ed 0x60c02a81e501b6 0x8e001845d0046 0x8c3f480911c71)) (q (w 0x1400b85670006 0x5e3aa8761008a 0xb2010c0210e99 0x5c01087890c6e) (w 0x6a00bc7610eaa 0x1b2c3a8401b81be 0x8c400d80450ea6 0xa7401e401b800a)))) (q (q (q (w 0xfc31b82470ea2 0x1d3406b8753009a 0x11400d800509da 0x1d743aa8017003a) (w 0x1d5422d8004802f 0xc43a74017802e 0x2a00bc0170037 0x2e01880b50c6e)) (q (w 0x45c08c82eb00d9 0x25cc43882cd064e 0x119c046827f0c8a 0xa9407f87530ec2) (w 0x7600b8005005e 0x27405487d90ec1 0x1d4c002803908ce 0x14017801d0e9a))) (q (q (w 0x5e3af801b002e 0x5c00dca030009 0x21c4188d0e802f 0xc23183ef0116) (w 0x860488004803b 0x106c2da84d31015 0xa420f80431786 0x1d6c010875105da)) (q (w 0x15c415287530026 0x1d7c3a6808908ba 0x1427687590eaa 0x4e0018761002e) (w 0x200c48385690599 0x8e13f8021800a 0x142378013054a 0xb742b8835c804f)))))) (q (q (q (q (q (w 0x143c2878b12a2 0x9c00180170bbe 0x2dec56640278026 0x99c002845d0156) (w 0x33ec01088030986 0x1174152865d002e 0x860098755000a 0x9b413e8f6b0efd)) (q (w 0x3b6c00685b70b6a 0x254458889430316 0x5c2ef80050f16 0x8400180270026) (w 0x98c27f8a44801b 0x104041800f1b3e 0x11c056808100aa 0x117431b80d700f2))) (q (q (w 0xb1c3aa80050cee 0xa74011400f801a 0x1422e86370002 0x3400787610eaa) (w 0x1400a80051176 0x11431e80168003 0x1422d8001001b 0x1d7c00680510eaa)) (q (w 0x1612580018036 0xc03a80ab009d 0xb845388004801b 0x1d7a007c75f0002) (w 0x15c3ae4013800a 0x234038801d01f6 0x29a200ac4630cba 0x63411c827b0752)))) (q (q (q (w 0x46447e89271b5e 0x23243ae80090e66 0x119c006876304ce 0x14547078ab5011a) (w 0x1d440008567063e 0x3c0878757002a 0x159c00980070022 0x263a68001008a)) (q (w 0x16ac0d28b211fd1 0x243af400f8006 0x6400580328013 0x2e00082c7004a) (w 0x23447c881b00f9 0x4e000804d003e 0x4400c8a43000d 0x1504163800b0026))) (q (q (w 0x1e00080030012 0x1d7a000c0010ec5 0x34a43ad4007800e 0x21c04583771b1a) (w 0x1c099846900e2 0x1400c80390ec2 0x3f142fb40098002 0x2c345be875d0b86)) (q (w 0x3400787590eb6 0x9fc04684670116 0xc00c80390ec2 0x24003810f0eae) (w 0x6400280390ec2 0x2001c75f0002 0xc43a780031186 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h14 h15 h20 h28 h44 h58 h59 h64 h76 h79 h92 h116 h122 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2716604 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1239 57),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨Z370,(R u14 Z1517 14),(R Z2299 u173 173),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1751,Z2468,Z3666⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),Z2766,Z4055⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1313 u58 58) u154 154),(R (R Z2142 u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u65 Z446 65),Z1557,Z2343,Z3322⟩,⟨(R u76 Z820 76),Z1774,Z2548,Z3820⟩,⟨(R u85 Z1109 85),(R u37 Z1961 37),Z2797,Z4077⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2207,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨Z505,(R Z1600 u79 79),(R Z2380 u78 78),Z3446⟩,⟨(R u84 Z925 84),(R Z1813 u97 97),Z2594,Z3910⟩,⟨(R u85 Z1157 85),Z2009,(R Z2832 u53 53),Z4121⟩⟩,⟨⟨(R u84 Z177 84),(R u85 Z1487 85),(R u76 Z2259 76),Z3178⟩,⟨(R u76 Z593 76),(R (R Z1657 u92 92) u128 128),Z2416,Z3546⟩,⟨Z980,Z1866,(R Z2645 u116 116),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u84 Z1213 84),Z2045,Z2862,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨Z404,Z1527,(R u101 Z2313 101),Z3252⟩,⟨(R u14 Z678 14),Z1755,Z2483,Z3690⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),Z2770,Z4061⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1337 u92 92) u122 122),(R Z2166 u122 122),(R u121 Z3028 121)⟩,⟨(R u14 Z466 14),Z1566,(R u14 Z2347 14),Z3327⟩,⟨Z883,(R Z1788 u33 33),Z2560,Z3825⟩,⟨Z1128,(R u37 Z1972 37),(R Z2803 u117 117),Z4105⟩⟩,⟨⟨(R u65 Z129 65),(R Z1391 u92 92),Z2218,(R u57 Z3112 57)⟩,⟨Z532,Z1609,Z2387,Z3495⟩,⟨(R Z934 u81 81),Z1818,Z2607,Z3917⟩,⟨(R u85 Z1167 85),Z2019,Z2840,Z4125⟩⟩,⟨⟨(R u84 Z183 84),Z1501,(R u76 Z2264 76),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z600 76),Z1724,(R Z2432 u79 79),Z3611⟩,⟨(R u84 Z1016 84),(R Z1870 u116 116),Z2650,Z4038⟩,⟨Z1217,Z2050,Z2875,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1274 121),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨(R u1 Z415 1),Z1539,Z2332,(R Z3260 u128 128)⟩,⟨(R u14 Z687 14),(R Z1760 u97 97),(R Z2487 u128 128),Z3756⟩,⟨(R u21 Z1082 21),(R u101 Z1937 101),(R Z2778 u53 53),Z4067⟩⟩,⟨⟨(R u1 Z90 1),Z1341,Z2170,(R u121 Z3038 121)⟩,⟨(R u14 Z478 14),(R Z1579 u15 15),Z2358,Z3357⟩,⟨Z903,Z1798,(R (R Z2566 u58 58) u178 178),Z3872⟩,⟨(R u21 Z1133 21),(R u101 Z1986 101),Z2812,Z4111⟩⟩,⟨⟨Z148,(R u21 Z1449 21),Z2222,(R u121 Z3132 121)⟩,⟨(R u76 Z542 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2399,Z3505⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z1840 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1182,Z2028,Z2850,Z4132⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z1507,(R u76 Z2268 76),(R (R Z3207 u122 122) u128 128)⟩,⟨(R (R u76 Z612 76) u92 92),Z1728,Z2439,Z3639⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u101 Z1889 101),Z2658,Z4043⟩,⟨Z1222,Z2056,(R (R Z2885 u64 64) u184 184),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,Z2135,(R u121 Z2940 121)⟩,⟨(R u65 Z434 65),(R Z1550 u78 78),(R u14 Z2339 14),Z3317⟩,⟨(R u14 Z791 14),Z1770,(R u121 Z2516 121),Z3800⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),Z2793,Z4071⟩⟩,⟨⟨(R u1 Z103 1),Z1358,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨Z495,Z1586,Z2369,Z3425⟩,⟨(R u84 Z921 84),Z1808,(R (R Z2589 u116 116) u122 122),Z3903⟩,⟨(R u21 Z1143 21),(R u101 Z1996 101),Z2823,Z4115⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1475 85),Z2254,(R u121 Z3144 121)⟩,⟨Z554,Z1646,Z2409,Z3521⟩,⟨(R u84 Z969 84),Z1846,(R Z2641 u116 116),(R (R Z3973 u15 15) u79 79)⟩,⟨Z1197,Z2034,(R Z2855 u117 117),Z4138⟩⟩,⟨⟨Z332,Z1513,(R u37 Z2281 37),Z3225⟩,⟨(R (R u76 Z616 76) u92 92),(R Z1735 u33 33),(R (R Z2459 u64 64) u176 176),Z3651⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z1905,(R Z2670 u20 20),Z4049⟩,⟨(R u84 Z1227 84),Z2061,(R (R Z2907 u116 116) u128 128),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨Z399,Z1518,(R u101 Z2304 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1752,Z2472,Z3668⟩,⟨(R u85 Z1066 85),(R u37 Z1911 37),Z2767,Z4056⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨Z455,Z1558,(R u14 Z2344 14),Z3323⟩,⟨(R u76 Z821 76),Z1775,Z2551,Z3821⟩,⟨(R u85 Z1110 85),(R u37 Z1969 37),Z2798,Z4078⟩⟩,⟨⟨(R u65 Z118 65),(R Z1388 u92 92),Z2209,Z3105⟩,⟨(R Z510 u78 78),(R Z1603 u79 79),Z2382,Z3488⟩,⟨Z926,(R Z1814 u97 97),Z2600,Z3911⟩,⟨(R u85 Z1158 85),Z2011,Z2837,Z4122⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1488 85),Z2260,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z595 76),(R (R Z1658 u92 92) u128 128),Z2420,Z3547⟩,⟨Z981,(R Z1867 u116 116),Z2646,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u84 Z1214 84),Z2047,Z2863,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1265 121),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨Z405,Z1530,Z2325,Z3257⟩,⟨(R u14 Z681 14),Z1756,(R Z2484 u128 128),Z3701⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),Z2771,Z4062⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1338 u92 92) u122 122),(R Z2167 u122 122),(R u121 Z3029 121)⟩,⟨Z469,Z1571,(R u14 Z2348 14),Z3328⟩,⟨Z900,(R Z1791 u33 33),(R (R Z2562 u58 58) u178 178),Z3854⟩,⟨Z1129,(R u37 Z1974 37),(R Z2804 u117 117),Z4106⟩⟩,⟨⟨(R u65 Z130 65),(R Z1392 u92 92),Z2219,(R u57 Z3117 57)⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2388,Z3496⟩,⟨Z936,Z1821,Z2610,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u85 Z1168 85),Z2022,Z2841,Z4126⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R u14 Z1503 14),(R u76 Z2265 76),Z3204⟩,⟨(R u76 Z602 76),Z1725,(R Z2434 u79 79),Z3613⟩,⟨(R u84 Z1018 84),(R u37 Z1875 37),Z2652,Z4039⟩,⟨(R u84 Z1219 84),Z2051,(R (R Z2880 u64 64) u184 184),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1277 121),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨(R u1 Z420 1),Z1541,(R u14 Z2333 14),(R Z3261 u128 128)⟩,⟨(R u14 Z690 14),(R Z1761 u97 97),Z2488,Z3769⟩,⟨(R u21 Z1083 21),(R u101 Z1938 101),Z2790,Z4068⟩⟩,⟨⟨(R u1 Z91 1),Z1352,Z2183,(R u121 Z3039 121)⟩,⟨Z479,Z1580,Z2361,Z3388⟩,⟨(R (R Z904 u17 17) u20 20),Z1799,(R (R Z2567 u58 58) u178 178),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u21 Z1140 21),(R u101 Z1987 101),Z2813,Z4112⟩⟩,⟨⟨Z154,(R u21 Z1456 21),Z2250,(R u121 Z3137 121)⟩,⟨(R u76 Z546 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3506⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z1842 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1190,Z2029,Z2851,Z4133⟩⟩,⟨⟨Z285,(R u14 Z1510 14),(R u76 Z2269 76),(R Z3209 u122 122)⟩,⟨(R u76 Z613 76),Z1729,Z2444,Z3644⟩,⟨(R (R u84 Z1038 84) u116 116),(R u101 Z1891 101),Z2659,Z4046⟩,⟨Z1223,Z2057,Z2889,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R u65 Z437 65),(R Z1551 u78 78),Z2340,Z3318⟩,⟨(R u14 Z792 14),Z1771,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩,⟨(R u85 Z1106 85),Z1958,Z2794,Z4072⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨(R u76 Z499 76),Z1588,Z2372,Z3427⟩,⟨(R u84 Z922 84),Z1809,(R (R Z2591 u116 116) u122 122),Z3906⟩,⟨(R u21 Z1144 21),(R u101 Z1998 101),Z2824,Z4116⟩⟩,⟨⟨Z174,(R u85 Z1478 85),Z2255,(R u121 Z3150 121)⟩,⟨Z558,(R Z1653 u92 92),Z2411,Z3522⟩,⟨(R u84 Z970 84),Z1851,(R Z2642 u116 116),(R (R Z3974 u15 15) u79 79)⟩,⟨Z1202,Z2035,(R Z2856 u117 117),Z4139⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u14 Z1514 14),(R u37 Z2284 37),Z3226⟩,⟨(R (R u76 Z617 76) u92 92),(R Z1737 u33 33),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),Z2753,Z4050⟩,⟨Z1228,Z2064,(R Z2909 u128 128),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1245 57),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨Z400,(R u14 Z1519 14),(R u101 Z2310 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z672 14),Z1753,Z2476,Z3670⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1913 37),Z2768,Z4057⟩⟩,⟨⟨(R u65 Z68 65),Z1331,Z2161,(R u121 Z3026 121)⟩,⟨Z459,Z1560,(R u14 Z2345 14),Z3325⟩,⟨(R u76 Z822 76),Z1782,Z2553,Z3823⟩,⟨(R u85 Z1111 85),(R u37 Z1970 37),Z2799,Z4103⟩⟩,⟨⟨(R u65 Z126 65),(R Z1389 u92 92),Z2214,(R u57 Z3106 57)⟩,⟨Z512,(R Z1605 u79 79),Z2383,Z3489⟩,⟨Z927,(R Z1815 u97 97),Z2604,Z3914⟩,⟨(R u85 Z1159 85),Z2016,Z2838,Z4123⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1496,Z2261,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z596 76),Z1712,Z2425,Z3608⟩,⟨Z982,(R Z1868 u116 116),Z2648,Z4034⟩,⟨(R u84 Z1215 84),Z2048,Z2869,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),(R u121 Z2100 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z406,Z1533,Z2329,(R Z3258 u128 128)⟩,⟨(R u14 Z683 14),Z1757,(R Z2485 u128 128),Z3703⟩,⟨(R u21 Z1080 21),(R u101 Z1935 101),(R Z2776 u53 53),Z4063⟩⟩,⟨⟨Z87,(R Z1339 u122 122),(R Z2168 u122 122),(R u121 Z3036 121)⟩,⟨(R u14 Z476 14),(R Z1574 u15 15),(R u14 Z2349 14),Z3351⟩,⟨Z901,Z1796,(R (R Z2563 u58 58) u178 178),Z3866⟩,⟨(R u21 Z1130 21),(R Z1983 u167 167),Z2806,Z4107⟩⟩,⟨⟨Z139,Z1393,Z2220,(R u57 Z3118 57)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2390,Z3500⟩,⟨Z954,Z1824,Z2613,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u85 Z1169 85),Z2023,Z2842,Z4129⟩⟩,⟨⟨(R u76 Z185 76),Z1504,Z2266,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u76 Z604 76),Z1726,Z2435,Z3632⟩,⟨(R u84 Z1027 84),(R u37 Z1879 37),Z2653,Z4041⟩,⟨(R u84 Z1220 84),Z2052,(R (R Z2881 u64 64) u184 184),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1280 121),Z2117,(R u121 Z2938 121)⟩,⟨(R u1 Z421 1),Z1544,Z2335,(R Z3262 u128 128)⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1763 u97 97),(R u57 Z2490 57),Z3773⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),Z2791,Z4069⟩⟩,⟨⟨(R u1 Z92 1),Z1353,Z2185,(R u121 Z3040 121)⟩,⟨(R u76 Z488 76),Z1583,Z2366,Z3422⟩,⟨(R (R Z906 u17 17) u20 20),Z1800,Z2586,Z3901⟩,⟨(R u21 Z1141 21),(R u101 Z1988 101),Z2814,Z4113⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u21 Z1458 21),Z2251,(R u121 Z3138 121)⟩,⟨(R u76 Z547 76),Z1635,(R Z2406 u15 15),Z3517⟩,⟨(R u84 Z967 84),(R (R Z1843 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1191,Z2030,Z2852,Z4134⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1511,Z2270,(R (R Z3210 u122 122) u128 128)⟩,⟨(R (R u76 Z614 76) u92 92),Z1730,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u101 Z1895 101),Z2661,Z4047⟩,⟨(R u84 Z1225 84),Z2059,Z2901,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R u65 Z440 65),Z1553,Z2341,Z3319⟩,⟨(R u14 Z793 14),Z1772,Z2541,Z3816⟩,⟨(R u85 Z1107 85),(R u37 Z1959 37),Z2795,Z4075⟩⟩,⟨⟨(R Z113 u131 131),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R u76 Z500 76),Z1592,(R Z2377 u78 78),Z3428⟩,⟨(R u84 Z923 84),Z1810,(R Z2592 u122 122),Z3907⟩,⟨(R Z1154 u151 151),(R u101 Z1999 101),(R Z2829 u53 53),Z4117⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R u85 Z1481 85),(R u76 Z2256 76),Z3158⟩,⟨(R Z564 u79 79),(R (R Z1654 u92 92) u128 128),Z2413,Z3524⟩,⟨(R u84 Z971 84),Z1853,(R Z2643 u116 116),(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z1203 u20 20),Z2042,(R Z2858 u117 117),Z4140⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1515,(R u37 Z2287 37),Z3227⟩,⟨(R (R Z644 u5 5) u15 15),Z1749,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),Z2764,Z4053⟩,⟨Z1232,(R u57 Z2067 57),(R (R Z2910 u116 116) u128 128),Z1232⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1248 57),(R Z2086 u33 33),(R u57 Z2926 57)⟩,⟨Z402,(R u14 Z1520 14),(R u101 Z2311 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z674 14),Z1754,(R Z2482 u128 128),Z3689⟩,⟨Z1076,(R u101 Z1932 101),Z2769,Z4058⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1336 u92 92) u122 122),(R Z2164 u122 122),(R u121 Z3027 121)⟩,⟨(R u14 Z465 14),Z1562,Z2346,Z3326⟩,⟨(R (R Z827 u78 78) u79 79),Z1785,Z2557,Z3824⟩,⟨(R u85 Z1112 85),(R u37 Z1971 37),(R Z2802 u117 117),Z4104⟩⟩,⟨⟨(R u65 Z128 65),(R Z1390 u92 92),Z2217,(R u57 Z3111 57)⟩,⟨Z528,Z1606,Z2385,Z3491⟩,⟨Z929,(R Z1817 u97 97),Z2606,Z3915⟩,⟨(R u85 Z1166 85),Z2017,Z2839,Z4124⟩⟩,⟨⟨(R u76 Z182 76),Z1500,(R u76 Z2262 76),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z598 76),Z1723,(R Z2430 u79 79),Z3610⟩,⟨(R Z988 u81 81),(R Z1869 u116 116),Z2649,Z4035⟩,⟨Z1216,Z2049,Z2872,Z4147⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1271 121),(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨(R u1 Z408 1),Z1537,Z2330,(R Z3259 u128 128)⟩,⟨(R u14 Z684 14),Z1758,(R Z2486 u128 128),Z3752⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),(R Z2777 u53 53),Z4064⟩⟩,⟨⟨Z88,(R (R Z1340 u92 92) u122 122),(R Z2169 u122 122),(R u121 Z3037 121)⟩,⟨(R u14 Z477 14),(R Z1577 u15 15),Z2356,Z3352⟩,⟨Z902,Z1797,(R (R Z2565 u58 58) u178 178),Z3868⟩,⟨(R u21 Z1131 21),(R u101 Z1985 101),Z2811,Z4110⟩⟩,⟨⟨Z141,Z1447,Z2221,(R Z3129 u53 53)⟩,⟨(R u76 Z541 76),(R (R Z1630 u64 64) u160 160),Z2394,Z3501⟩,⟨Z956,(R (R Z1839 u44 44) u164 164),(R (R Z2615 u59 59) u179 179),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u85 Z1170 85),Z2025,Z2849,Z4130⟩⟩,⟨⟨(R u84 Z186 84),(R u14 Z1506 14),(R u76 Z2267 76),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u76 Z609 76),Z1727,Z2437,Z3635⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2655,Z4042⟩,⟨(R u84 Z1221 84),Z2054,(R (R Z2884 u64 64) u184 184),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1288,Z2124,(R u121 Z2939 121)⟩,⟨(R Z429 u137 137),(R Z1547 u78 78),(R u14 Z2336 14),Z3263⟩,⟨Z777,Z1765,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3774⟩,⟨(R u85 Z1103 85),(R u101 Z1940 101),Z2792,Z4070⟩⟩,⟨⟨(R u1 Z102 1),Z1355,Z2188,(R u121 Z3041 121)⟩,⟨(R u76 Z489 76),Z1584,Z2367,Z3424⟩,⟨(R u84 Z920 84),Z1801,(R (R Z2588 u116 116) u122 122),Z3902⟩,⟨(R u21 Z1142 21),(R u101 Z1995 101),Z2815,Z4114⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z1470 u157 157),(R u76 Z2253 76),(R u121 Z3143 121)⟩,⟨(R u76 Z548 76),Z1640,(R Z2408 u15 15),Z3519⟩,⟨(R u84 Z968 84),(R (R Z1844 u44 44) u164 164),Z2639,(R (R Z3972 u15 15) u79 79)⟩,⟨Z1196,Z2031,(R Z2853 u117 117),Z4137⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R u14 Z1512 14),(R u37 Z2278 37),Z3211⟩,⟨(R (R u76 Z615 76) u92 92),Z1732,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2664,Z4048⟩,⟨(R u84 Z1226 84),Z2060,(R (R Z2906 u116 116) u128 128),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨(R u65 Z443 65),Z1554,(R u14 Z2342 14),Z3321⟩,⟨Z797,Z1773,Z2547,Z3817⟩,⟨(R u85 Z1108 85),(R u37 Z1960 37),Z2796,Z4076⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨(R u76 Z501 76),Z1597,(R Z2379 u78 78),Z3430⟩,⟨(R u84 Z924 84),Z1811,(R (R Z2593 u116 116) u122 122),Z3908⟩,⟨(R u85 Z1156 85),(R u101 Z2000 101),(R Z2830 u53 53),Z4120⟩⟩,⟨⟨(R u76 Z176 76),(R u85 Z1482 85),(R u76 Z2258 76),Z3166⟩,⟨(R u76 Z592 76),(R (R Z1655 u92 92) u128 128),Z2414,Z3525⟩,⟨(R u84 Z972 84),(R Z1865 u116 116),(R Z2644 u116 116),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z1205 u20 20),Z2043,Z2859,Z4141⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u14 Z1516 14),(R u37 Z2290 37),Z3231⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1750,Z2465,Z3665⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),Z2765,Z4054⟩,⟨Z1235,(R u57 Z2070 57),(R (R Z2911 u116 116) u128 128),Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
