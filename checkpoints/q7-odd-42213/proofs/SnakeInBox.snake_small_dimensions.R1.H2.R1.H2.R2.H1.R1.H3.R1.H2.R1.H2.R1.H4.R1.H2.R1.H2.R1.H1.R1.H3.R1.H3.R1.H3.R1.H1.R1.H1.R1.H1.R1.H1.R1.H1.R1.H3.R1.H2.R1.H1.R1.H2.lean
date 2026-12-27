import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2717045 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (lf 1008911880453062800) (lf 56630687948871) (lf 136905372803301)) (node (node (lf 10268778629) (lf 123155503644696) (lf 10268778629) (lf 10268778629)) (lf 1053944579064430754) (lf 14966989007) (lf 16175194345)) (node (node (lf 46732801122309) (lf 1376363) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 999917328870719638) (lf 17114833089)) (node (node (lf 87971199107208) (lf 126458065109076) (lf 87971199107208) (lf 87971199107208)) (lf 103915996946589) (lf 123710025162959) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (lf 10773348923200854310916) (lf 15637995717) (lf 1925347)) (node (node (lf 918828892453732493) (lf 117658213859356) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 12396716465226540220432) (lf 2023651)) (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (lf 103366241173668) (lf 9224371956933029675162) (lf 1144050660901912768)) (node (node (lf 51131384569883) (lf 125359358771296) (lf 51131384569883) (lf 51131384569883)) (lf 8523341883) (lf 15101321377) (lf 3277117))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (lf 100617059377319) (lf 1794253) (lf 9298226494919463764140)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 6107619411) (lf 17114783927)) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (lf 1107986125593821334) (lf 123709890977949) (lf 3383707)) (node (node (lf 10551960982613844475918) (lf 16644882534) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 11806208975238779502624) (lf 1062977070778040516) (lf 3162443))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 15906480325) (lf 140203773452463)) (node (node (lf 1220629) (lf 2031651) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 121510330671253) (lf 16980484285)) (node (node (lf 963853893275631750) (lf 15033172035) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738221977645) (lf 53332690034775) (lf 3522845)) (node (node (lf 53330676293661) (lf 17047715966) (lf 53330676293661) (lf 53330676293661)) (lf 1859779) (lf 9076870068535266394278) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 319523) (lf 14430101703) (lf 136904835899561)) (node (node (lf 11342585993) (lf 15771828248) (lf 11342585993) (lf 11342585993)) (lf 7315267629) (lf 13893165199) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 2064552) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 9076798001593970114710) (lf 17114734817)) (node (node (lf 3959660571) (lf 16644735060) (lf 3959660571) (lf 3959660571)) (lf 9298023808194401632412) (lf 1008928926708973774) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 15637979273) (lf 62129722662957)) (node (node (lf 9961593105863934074886) (lf 15771861020) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 132506252353743) (lf 2056403)) (node (node (lf 7822230220957885309074) (lf 116560447045686) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103366241058964) (lf 51133398294557) (lf 3195139)) (node (node (lf 85837127663781805736230924) (lf 131956428636256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691405495) (lf 6913040483) (lf 3408193))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 1925339) (lf 62129856897071)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 14295916691) (lf 16712122600)) (node (node (lf 3691175943) (lf 125357211287616) (lf 3691175943) (lf 3691175943)) (lf 4228358203) (lf 123709890928845) (lf 3457297)) (node (node (lf 4362346525) (lf 16108052592) (lf 4362346525) (lf 4362346525)) (lf 12953575585) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 16912613392) (lf 13745036271621) (lf 13745036271621)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 29139004465171) (lf 17046683683) (lf 29139004465171) (lf 29139004465171)) (lf 106114751733905) (lf 990909030104334484) (lf 69827243532351)) (node (node (lf 10330320810210796666888) (lf 15436636262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11658630518499585654812) (lf 69825498701911) (lf 3178789)) (node (lf 53330676293649) (lf 11953868503918561476612) (lf 9076870067985174806694) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 14430036103) (lf 16175145129)) (node (node (lf 42333143965709) (lf 139648178307096) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 86321931657349) (lf 117659824472116) (lf 86321931657349) (lf 86321931657349)) (lf 1387141674136125476) (lf 8255152219) (lf 16980517089)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956091) (lf 1843297) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 127556637982856) (lf 132507057823949)) (node (node (lf 113261375783055) (lf 139648446742556) (lf 113261375783055) (lf 113261375783055)) (lf 3154436111) (lf 16175079633) (lf 1728691)) (node (node (lf 1677910035) (lf 126456051843126) (lf 1677910035) (lf 1677910035)) (lf 1396149973036711958) (lf 51132995575837) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 126459138850916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551833775) (lf 59930430971941) (lf 3522881))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 6715398561535624495238) (lf 6241755205) (lf 69826438291535)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 8043744303020015894674) (lf 8255135803)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 12685107355) (lf 123709890863261) (lf 3424537)) (node (node (lf 6509830169) (lf 2064619) (lf 6509830169) (lf 6509830169)) (lf 869299194305052832) (lf 56631493189671) (lf 3375445))) (node (node (node (lf 9731907719) (lf 10939990040) (lf 9731907719) (lf 9731907719)) (lf 483363) (lf 7449747535) (lf 62129722499121)) (node (node (lf 29139004497941) (lf 12886278208) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 1540282755446358038) (lf 1720444884026638398)) (node (node (lf 1261025489527685128) (lf 2031811) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103916399665309) (lf 8523620447) (lf 3326247)) (node (lf 106113677893777) (lf 13758931077) (lf 136904835916005) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 29140078338053) (lf 127007486173319) (lf 876643)) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 62128917192781) (lf 811059)) (node (node (lf 117108257235077) (lf 15772057652) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136010772) (lf 14832853147) (lf 16712081601)) (node (node (lf 119859250946194) (lf 131955757547606) (lf 119859250946194) (lf 119859250946194)) (lf 4362592303) (lf 1585320401457348640) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 745549) (lf 139104127590573)) (node (node (lf 82209907429036952849072140) (lf 12080930868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7449468943) (lf 1728595) (lf 16712130775)) (node (node (lf 3691192343) (lf 16644489270) (lf 3691192343) (lf 3691192343)) (lf 105015642742935) (lf 12839352759550854397980) (lf 3416479)) (node (node (lf 6375858199) (lf 139653278580836) (lf 6375858199) (lf 6375858199)) (lf 35738356260913) (lf 13134568226422340206628) (lf 3211591))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 97318121808009) (lf 14832771277) (lf 140203907735783)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 1531274456545771540) (lf 17114816731)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 139103053717661) (lf 3244315)) (node (node (lf 35736342732825) (lf 16913399920) (lf 35736342732825) (lf 35736342732825)) (lf 811075) (lf 13208337187768711561254) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 5302181903) (lf 13577312605488510795824)) (node (node (lf 46732801155093) (lf 14362673238) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 135804653068487) (lf 9408965512754617893054)) (node (node (lf 720660063086346376) (lf 17047249022) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115557138589) (lf 69825364418639) (lf 3260715)) (node (lf 123708011454617) (lf 125908377247941) (lf 132506789404841) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3457381) (lf 286727) (lf 286727)) (lf 1008911880453030032) (lf 56630687883271) (lf 16175145189)) (node (node (lf 11342520453) (lf 125354526933016) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 16040730831) (lf 132507191877809)) (node (node (lf 83418980840616371454885892) (lf 1925288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550856883) (lf 1108007568553951382) (lf 17114800369)) (node (node (lf 87971199090824) (lf 14227955796) (lf 87971199090824) (lf 87971199090824)) (lf 139100905971885) (lf 140202833862871) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 13356277897) (lf 2056427)) (node (node (lf 918828892453707908) (lf 123155772080156) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 15101206735) (lf 2023635)) (node (node (lf 117110136283269) (lf 105565330604086) (lf 117110136283269) (lf 117110136283269)) (lf 103366241173652) (lf 1810525) (lf 1135043461647171776)) (node (node (lf 51129505521685) (lf 126458870415456) (lf 51129505521685) (lf 51129505521685)) (lf 69823216672815) (lf 15101304993) (lf 3326269))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (lf 96218610196615) (lf 1695939) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 548899) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 5839151123) (lf 16577781975)) (node (node (lf 3691175955) (lf 116561118134336) (lf 3691175955) (lf 3691175955)) (lf 1107989974220062870) (lf 139103053766869) (lf 3178761)) (node (node (lf 10551960982613441822734) (lf 16913317990) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 125353990062096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 13758931085) (lf 9372026984762366017742)) (node (node (lf 15944596496403) (lf 2031779) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 120960574963908) (lf 16980353213)) (node (node (lf 963870385950048390) (lf 15033983072) (lf 963870385950048390) (lf 963870385950048390)) (lf 35738221977629) (lf 69825498701915) (lf 3359007)) (node (lf 35736342700049) (lf 1613893) (lf 8781695141208057757862) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 417827) (lf 15503843527) (lf 15638241449)) (node (node (lf 11342651529) (lf 131951596797976) (lf 11342651529) (lf 11342651529)) (lf 4094009381) (lf 16040845519) (lf 16175145137)) (node (node (lf 99516339626131) (lf 17047027838) (lf 99516339626131) (lf 99516339626131)) (lf 33538661834773) (lf 1794139) (lf 16980582641)) (node (node (lf 6107144219) (lf 16913170516) (lf 6107144219) (lf 6107144219)) (lf 1564735) (lf 1144037465621479638) (lf 3424565))) (node (node (node (lf 78582687194285503361908741) (lf 3506545) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229469349) (lf 127557309087940) (lf 13429734148749316948012)) (node (node (lf 96216999387271) (lf 131951865233436) (lf 96216999387271) (lf 96216999387271)) (lf 3288719375) (lf 15101206733) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1499191) (lf 53332555767885) (lf 3227907)) (node (node (lf 88521223397525) (lf 16644833376) (lf 88521223397525) (lf 88521223397525)) (lf 106115691372719) (lf 15504023779) (lf 3440961))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (lf 127004935774343) (lf 1053962173398220994) (lf 69826572574799)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 14698602707) (lf 2056315)) (node (node (lf 5838659591) (lf 126456722931776) (lf 5838659591) (lf 5838659591)) (lf 4094124083) (lf 139103322218709) (lf 3277077)) (node (node (lf 6509830173) (lf 2031723) (lf 6509830173) (lf 6509830173)) (lf 106115557105825) (lf 1892455) (lf 3342667))) (node (node (node (lf 1188959098322862084) (lf 139647641436176) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 385069) (lf 1695823) (lf 1974385)) (node (node (lf 46731190509587) (lf 17046986878) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607913) (lf 120960574849172) (lf 1720444884832075870)) (node (node (lf 10330320810210796666888) (lf 16107044931) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11658617006051033448476) (lf 6510338135) (lf 3211559)) (node (lf 88521223381137) (lf 11953940561512599404548) (lf 1908841) (lf 3195229)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 15503777927) (lf 16712016041)) (node (node (lf 86321394720901) (lf 10469269532) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 1712209) (lf 1007699)) (node (node (lf 99516339658901) (lf 123157382692916) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136125460) (lf 6241869851) (lf 16980517057)) (node (node (lf 102265051635858) (lf 126458199326806) (lf 102265051635858) (lf 102265051635858)) (lf 35738356211759) (lf 53332690051153) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 8412490009117514285188) (lf 127557309087880) (lf 132507057823917)) (node (node (lf 113261375774854) (lf 1376291) (lf 113261375774854) (lf 113261375774854)) (lf 7449468967) (lf 15101206673) (lf 1126035161941164210)) (node (node (lf 30238247673875) (lf 12214689846) (lf 30238247673875) (lf 30238247673875)) (lf 1396146124410372118) (lf 12839366271999406669900) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 131956697071716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1144019871287689390) (lf 57731139018789) (lf 3547567))) (node (node (node (lf 9597689991) (lf 11275468816) (lf 9597689991) (lf 9597689991)) (lf 8486285992611741450374) (lf 7315497029) (lf 69826438291503)) (node (node (lf 10403094675) (lf 15435874339) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 1744981) (lf 17114833147)) (node (node (lf 118207768879251) (lf 16644571200) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 139103322218653) (lf 3473689)) (node (node (lf 4362346513) (lf 17046683755) (lf 4362346513) (lf 4362346513)) (lf 565315) (lf 61029808136231) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 11275534360) (lf 92919001325703) (lf 92919001325703)) (lf 10994736881380318609442) (lf 5436465167) (lf 62129454063665)) (node (node (lf 46731190542357) (lf 1376323) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 1540278906820018198) (lf 17114718431)) (node (node (lf 1261025489527668744) (lf 2064451) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100906021045) (lf 69825364451415) (lf 3162411)) (node (lf 123705863938193) (lf 15369674949) (lf 15638257893) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 127008023044231) (lf 1007723)) (node (node (lf 112711552868493) (lf 105563585773596) (lf 112711552868493) (lf 112711552868493)) (lf 15906218149) (lf 53331750395921) (lf 679987)) (node (node (lf 117110136316053) (lf 131953475846196) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995749) (lf 14967070931) (lf 16711950529)) (node (node (lf 1286173) (lf 16644751446) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 12986944728738600452128) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 82209907429036952849072136) (lf 12214255651) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91277957943850287122137102) (lf 5839167571) (lf 16712130743)) (node (node (lf 5838675991) (lf 16912924726) (lf 5838675991) (lf 5838675991)) (lf 855784546461073558) (lf 12839366271999003951132) (lf 3449251)) (node (node (lf 10551816850932691550222) (lf 15435915366) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 11806208975238779502624) (lf 13134550210374361710628) (lf 3227975))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 128104984289445) (lf 15906513101) (lf 132507192058063)) (node (node (lf 12013723795) (lf 1925283) (lf 12013723795) (lf 12013723795)) (lf 11216124826914795126800) (lf 1531270608053633044) (lf 17114816699)) (node (node (lf 118209782145171) (lf 14228676692) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026805) (lf 139103053652125) (lf 3277083)) (node (node (lf 53328528777241) (lf 139654083887216) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 128108608413863) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 13087473688) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 29139004465157) (lf 15033761888) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 122609976533143) (lf 17114833145)) (node (node (lf 720660063086346376) (lf 117661971955796) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472885) (lf 8523604055) (lf 3309867)) (node (lf 864779649611399312) (lf 125908377182341) (lf 16712016103) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 1335331) (lf 12027664488512300269574) (lf 132506789388457)) (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 14966972615) (lf 16175177937)) (node (node (lf 86321931657363) (lf 16107503728) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 1108003719927611542) (lf 17114800353)) (node (node (lf 1269787) (lf 15772319828) (lf 1269787) (lf 1269787)) (lf 139100905971869) (lf 140202699612375) (lf 3326257))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 15638077639) (lf 1941613)) (node (node (lf 1171471) (lf 125354795368476) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 16174948559) (lf 2023603)) (node (node (lf 6641530511650192507012) (lf 12214362166) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517749035156) (lf 53332555817045) (lf 3162371)) (node (node (lf 51131384602653) (lf 15033262176) (lf 51131384602653) (lf 51131384602653)) (lf 8523341879) (lf 15101206689) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 1794255) (lf 69826572574823)) (node (node (lf 7674638256168252850312) (lf 1597475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 14430150867) (lf 16577781943)) (node (node (lf 5838659603) (lf 117660629778496) (lf 5838659603) (lf 5838659603)) (lf 9076653868811560468630) (lf 121510733455517) (lf 3227913)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 1441187618913386528) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 1122313) (lf 126453501706256) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 15906611405) (lf 9372026984762366017710)) (node (node (lf 29138736029715) (lf 2064419) (lf 29138736029715) (lf 29138736029715)) (lf 97318390276241) (lf 120960574963860) (lf 1139548160517701820)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 35738221912093) (lf 6510338139) (lf 3490079)) (node (lf 53328528744465) (lf 55531042086981) (lf 9076843046387410583718) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 811043) (lf 13893165191) (lf 16712081641)) (node (node (lf 6198790635083801870468) (lf 16644243480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 14966972559) (lf 16174948529)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 29140480991253) (lf 6376104027) (lf 16980582625)) (node (node (lf 10404369013426366930962) (lf 139652204838996) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738356244535) (lf 1144037465621479630) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 114362498449544) (lf 13429720636300764741676)) (node (node (lf 113809185431687) (lf 16644276252) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 16174948557) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 123157516910646) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 34638307581975) (lf 53332555767837) (lf 3252619)) (node (node (lf 121508719763613) (lf 16913268832) (lf 121508719763613) (lf 121508719763613)) (lf 140200686117047) (lf 8634112179769926238370) (lf 3473729))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 127005875364007) (lf 1679437) (lf 69826572574767)) (node (node (lf 1812111379) (lf 14362632278) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715618958) (lf 14430134419) (lf 8523833435)) (node (node (lf 5838921751) (lf 12885778496) (lf 5838921751) (lf 5838921751)) (lf 4094124059) (lf 123709890928797) (lf 3375385)) (node (node (lf 2214797329) (lf 2031851) (lf 2214797329) (lf 2214797329)) (lf 12953559201) (lf 61029942616103) (lf 3178833))) (node (node (node (lf 84122371432583) (lf 85772107743256) (lf 84122371432583) (lf 84122371432583)) (lf 385059) (lf 5436465223) (lf 62129856913489)) (node (node (lf 46732801122323) (lf 12080971828) (lf 46732801122323) (lf 46732801122323)) (lf 132503030800529) (lf 1761367) (lf 1720444884832075838)) (node (node (lf 1261025489527685140) (lf 16107724912) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557187765) (lf 69825498701903) (lf 3227943)) (node (lf 106113677893785) (lf 14295867589) (lf 62129454243941) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (lf 1859747) (lf 127008023109831) (lf 893035)) (node (node (lf 95117487743109) (lf 10940022812) (lf 95117487743109) (lf 95117487743109)) (lf 15906250925) (lf 62128917192783) (lf 1007667)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 1387137825643986964) (lf 6376087635) (lf 16980385985)) (node (node (lf 119857237680274) (lf 14362173526) (lf 119857237680274) (lf 119857237680274)) (lf 4362592311) (lf 53332555735073) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 8412526040113556504708) (lf 127557309071496) (lf 139104396091597)) (node (node (lf 44533509398543) (lf 1376419) (lf 44533509398543) (lf 44533509398543)) (lf 4228243471) (lf 16174948497) (lf 17114800375)) (node (node (lf 47830433718291) (lf 15772074038) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 12839366271999406669852) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 16644866148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1144019321196298414) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (lf 8486322024707295297670) (lf 7315628109) (lf 69826438094895)) (node (node (lf 12013707411) (lf 15436374118) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 51132995510293) (lf 16980599003)) (node (node (lf 100615582834823) (lf 16913006656) (lf 100615582834823) (lf 100615582834823)) (lf 16845889723) (lf 139103053717709) (lf 3490073)) (node (node (lf 6509830161) (lf 17047576702) (lf 6509830161) (lf 6509830161)) (lf 581699) (lf 13208364209916567371846) (lf 3424597))) (node (node (node (lf 10268778631) (lf 98966247473176) (lf 10268778631) (lf 10268778631)) (lf 1433773) (lf 6375989319) (lf 13577312605488510992464)) (node (node (lf 29138736029701) (lf 1597608) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 1540282755446259734) (lf 17114718399)) (node (node (lf 88520954929301) (lf 2064579) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021021) (lf 6376087639) (lf 3195179)) (node (lf 106113677861009) (lf 14295801989) (lf 128108608659625) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 55528357404677) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 62128917192721) (lf 1666398938913718322)) (node (node (lf 99516339626117) (lf 16644472884) (lf 99516339626117) (lf 99516339626117)) (lf 103915996995733) (lf 16846151899) (lf 16175079617)) (node (node (lf 51129237069845) (lf 16913186902) (lf 51129237069845) (lf 51129237069845)) (lf 8523358271) (lf 1585320401457250336) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012479320070) (lf 1695949) (lf 8855504637150434525356)) (node (node (lf 114910844690577) (lf 12215148598) (lf 114910844690577) (lf 114910844690577)) (lf 11879702695) (lf 6107603027) (lf 17114783975)) (node (node (lf 30238247673863) (lf 139650191573046) (lf 30238247673863) (lf 30238247673863)) (lf 1107989974220161190) (lf 123709890978005) (lf 3514795)) (node (node (lf 10551960982613844508694) (lf 15772467302) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 1441187619047702576) (lf 128108474179749) (lf 3293511))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (lf 128104447385737) (lf 14027432077) (lf 132507192058031)) (node (node (lf 14161207443) (lf 16107044899) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 12544200348022960848916) (lf 16980598973)) (node (node (lf 118209782145159) (lf 14362001475) (lf 118209782145159) (lf 118209782145159)) (lf 35738222026781) (lf 9298167940976811278492) (lf 3326235)) (node (node (lf 35736342732817) (lf 2064632) (lf 35736342732817) (lf 35736342732817)) (lf 1630403) (lf 131407143526599) (lf 3359063))) (node (node (node (lf 9731907717) (lf 116558433779736) (lf 9731907717) (lf 9731907717)) (lf 1532079) (lf 7449731087) (lf 13577312604388730732592)) (node (node (lf 46731190509573) (lf 15302197348) (lf 46731190509573) (lf 46731190509573)) (lf 12282405043) (lf 135804653068439) (lf 17114833137)) (node (node (lf 87971199107220) (lf 123159530176596) (lf 87971199107220) (lf 87971199107220)) (lf 106115557073053) (lf 8523604047) (lf 3326251)) (node (lf 1008894837687255184) (lf 8412670172895966150788) (lf 136904835915945) (lf 3539297))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 12027736546106338197510) (lf 16712016101)) (node (node (lf 10268844169) (lf 10201423896) (lf 10268844169) (lf 10268844169)) (lf 4094042157) (lf 16040714439) (lf 16175177905)) (node (node (lf 99516071190675) (lf 2031784) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 1108007568553853078) (lf 17114800321)) (node (node (lf 1946378259) (lf 131955623329876) (lf 1946378259) (lf 1946378259)) (lf 139100905906333) (lf 140202699579599) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 15638077637) (lf 62129722662989)) (node (node (lf 3154255887) (lf 126454307012636) (lf 3154255887) (lf 3154255887)) (lf 3288719399) (lf 14027448465) (lf 2056419)) (node (node (lf 7822122132367603810436) (lf 13087719478) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846776247694688404) (lf 53332555816989) (lf 3187075)) (node (node (lf 51131384569877) (lf 15772418144) (lf 51131384569877) (lf 51131384569877)) (lf 8523341871) (lf 1013431976714698912) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 1794243) (lf 62129856897103)) (node (node (lf 7674638256168252833928) (lf 1597603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 14698586323) (lf 16577650871)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 139103053766813) (lf 3326223)) (node (node (lf 2214830105) (lf 16107044971) (lf 2214830105) (lf 2214830105)) (lf 12953575601) (lf 1062975421309026468) (lf 3260747))) (node (node (node (lf 13745036271623) (lf 16644177936) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915957384) (lf 15906480269) (lf 9372026984762365821102)) (node (node (lf 46730922074131) (lf 2064547) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 117112082825364) (lf 2089087)) (node (node (lf 18143619768341) (lf 15435874371) (lf 18143619768341) (lf 18143619768341)) (lf 33538661785629) (lf 53332690001999) (lf 3522847)) (node (lf 53330676293657) (lf 55531042021381) (lf 9076870068535266164902) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 15503909063) (lf 136905372803241)) (node (node (lf 15944059559941) (lf 16912678936) (lf 15944059559941) (lf 15944059559941)) (lf 7315365933) (lf 16040714383) (lf 8892402629997261095088)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (lf 11363464594523139899412) (lf 6241869907) (lf 16980582593)) (node (node (lf 102814874558611) (lf 123159664394326) (lf 102814874558611) (lf 102814874558611)) (lf 4362592315) (lf 1144037465621446862) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 1044949476048404616) (lf 139104396091621)) (node (node (lf 113811198713999) (lf 16912711708) (lf 113811198713999) (lf 113811198713999)) (lf 4228243495) (lf 14027432081) (lf 1859763)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 1396149973036711974) (lf 53332555702301) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 139653010145376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866551) (lf 1876069) (lf 3506497))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 6241787981) (lf 62129856700463)) (node (node (lf 1812127763) (lf 15033172003) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 14698569875) (lf 8523833403)) (node (node (lf 47832446984199) (lf 15772155968) (lf 47832446984199) (lf 47832446984199)) (lf 12819341499) (lf 139103322218701) (lf 3408153)) (node (node (lf 4362346521) (lf 2064491) (lf 4362346521) (lf 4362346521)) (lf 12953460897) (lf 57731273252903) (lf 3211601))) (node (node (node (lf 92918464454791) (lf 10200834072) (lf 92918464454791) (lf 92918464454791)) (lf 876591) (lf 6376005711) (lf 62129856716849)) (node (node (lf 15944596496389) (lf 12215189558) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497320592) (lf 1540282755446358086) (lf 1720444884831944766)) (node (node (lf 1261021641035644936) (lf 2031683) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187741) (lf 6510338127) (lf 3309863)) (node (lf 123705863938201) (lf 15369609413) (lf 197919610052710) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 118211393151111) (lf 909419)) (node (node (lf 95118293082253) (lf 11275567132) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 53331750412305) (lf 811091)) (node (node (lf 99516071190661) (lf 12080472116) (lf 99516071190661) (lf 99516071190661)) (lf 11363464594523139899412) (lf 14967087323) (lf 16712081633)) (node (node (lf 119859250954395) (lf 15772336214) (lf 119859250954395) (lf 119859250954395)) (lf 69823350956087) (lf 1585320401457348688) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 647245) (lf 139104127590605)) (node (node (lf 44533509398537) (lf 12080021539) (lf 44533509398537) (lf 44533509398537)) (lf 7449600047) (lf 8855446076609906966672) (lf 16712130791)) (node (node (lf 1677910023) (lf 131953610063926) (lf 1677910023) (lf 1677910023)) (lf 11437260579116744491030) (lf 12839366271999406604316) (lf 3375365)) (node (node (lf 6375530511) (lf 16913301604) (lf 6375530511) (lf 6375530511)) (lf 1581121) (lf 13134568226422340206660) (lf 3227973))) (node (node (node (lf 11208302727) (lf 100065222246416) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 14161191059) (lf 876579) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 1531274456545771588) (lf 16980598971)) (node (node (lf 118207768879239) (lf 139650862661696) (lf 118207768879239) (lf 118207768879239)) (lf 9224227824150620029082) (lf 121510330736797) (lf 3522841)) (node (node (lf 6510092321) (lf 16644964464) (lf 6510092321) (lf 6510092321)) (lf 680003) (lf 13208364209916567371814) (lf 3473749))) (node (node (node (lf 11342520455) (lf 100065759117336) (lf 11342520455) (lf 11342520455)) (lf 1417379) (lf 7449731143) (lf 13577312605488510992432)) (node (node (lf 46730922074117) (lf 14228455508) (lf 46730922074117) (lf 46730922074117)) (lf 3557187603) (lf 12617996332616565440534) (lf 140203773386943)) (node (node (lf 88520954929289) (lf 17046683715) (lf 88520954929289) (lf 88520954929289)) (lf 106115557138605) (lf 8523604059) (lf 3244331)) (node (lf 123705863905425) (lf 15369543813) (lf 16175145191) (lf 3473761)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (lf 55528894275589) (lf 14027382981) (lf 1958123)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 12396644407632502292496) (lf 2056439)) (node (node (lf 117108525670533) (lf 16912908340) (lf 117108525670533) (lf 117108525670533)) (lf 103915996881045) (lf 14967070875) (lf 1144052859925168320)) (node (node (lf 51129237069837) (lf 139652339056726) (lf 51129237069837) (lf 51129237069837)) (lf 69823216705591) (lf 1585320401323032608) (lf 3178813))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 10847144907794593103878) (lf 1679555) (lf 9298240007368015970476)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 5704933395) (lf 17114783959)) (node (node (lf 47830433718279) (lf 12885450816) (lf 47830433718279) (lf 47830433718279)) (lf 1107989974220161174) (lf 139103322218715) (lf 3547567)) (node (node (lf 10551960982613844508686) (lf 131956831289446) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 1441187619047702560) (lf 130307497435301) (lf 3342663))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 14832738501) (lf 140203773452495)) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 1531274456545656852) (lf 16980484317)) (node (node (lf 819738705199775878) (lf 14362894422) (lf 819738705199775878) (lf 819738705199775878)) (lf 33539064504349) (lf 1826911) (lf 3440925)) (node (node (lf 53328528777233) (lf 17047683198) (lf 53328528777233) (lf 53328528777233)) (lf 1728707) (lf 9076870068535266394310) (lf 3408215))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 1532067) (lf 14027448519) (lf 16175194349)) (node (node (lf 46732801187861) (lf 15436415078) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 1108007568553951430) (lf 17114833121)) (node (node (lf 84122707067016) (lf 125358553464916) (lf 84122707067016) (lf 84122707067016)) (lf 139101174472861) (lf 123710025195735) (lf 3457327)) (node (lf 1008911880453062808) (lf 1630279) (lf 15638257833) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7244f1c395077d 0x10042b384ee93cb 0xcec352834293cf 0x1d4441a87f48677) (w 0x1fd617e833e8687 0x27a608e82290651 0x1bba4f5c4bb09e1 0x17fc21749ed8d26)) (q (w 0x200641d880093df 0x1f7427a49f1904a 0x5c44f9c74d0e82 0x27de231809e93eb) (w 0xc4a4fcc56b09e9 0x27f617989fb81f2 0x27fe35f858709fd 0x1e4a500c83f0fb9))) (q (q (w 0x280e3a68793907e 0x2816179816d0662 0x117c0d94a0781f2 0x1abc2f04a0988c6) (w 0x5040b64a0b8d4a 0x283e32286ec941b 0x112c05180ad0181 0x6d41a88198815b)) (q (w 0x28043a64199835e 0xcc2508c4f1035f 0x28563778a138d2a 0x1cec39e88430f36) (w 0x13c239dc7e10fca 0x1aa42724a178d36 0x286e17983309433 0x20fc41e4a1d829a)))) (q (q (q (w 0x15ec39d84f0943f 0x141a510c4bb029a 0x1024280c5010d46 0x3cc0b445078b02) (w 0xfd42734a2383b2 0x27e2513c123144b 0x1c344a349f98276 0x1c6c4aa4a298e1e)) (q (w 0x1392515ca29135a 0x1c3448f4a2d8236 0x1f42517c91d1226 0x1d7a518c7dd107e) (w 0xc3c0d4878b106a 0x1d04417869c861f 0x20be41d87a88f17 0x28ce38386fb12a9))) (q (q (w 0x278451ac70f12ad 0x20e43e14a379466 0x28ee41f87f09473 0x28fe2ce8a3d907a) (w 0x29062778a3109b5 0x1672521c7f30b35 0x1fe42ce4a458fe2 0xeec523c7af0e7a)) (q (w 0x292620880628777 0x292e4ef870112a5 0x1f8a526ca3713ba 0x1f4a527c80d1052) (w 0x294e3f98a519076 0xc5252ac60b0b81 0x1f7252bc7390f12 0x1fcc2cf4a3b9476))))) (q (q (q (q (w 0x1bc23e9c7d30e72 0x29663f88741107a 0x179252dc7410f0d 0x1fec3fc4a5d881e) (w 0x1e2252fc7af0ff3 0x1fe42cd482f905e 0x103c2824a61908e 0x1d7c41a87d494c7)) (q (w 0xc523afc1a909ba 0x1cf63ec873d0f1e 0x1bba3eac6930dd5 0x20ec3f94a65947e) (w 0x29a61f684e294cf 0x1402535ca470789 0xe5c3774a6d8822 0x29c641f87a694df))) (q (q (w 0x1d04539c7a70785 0x29de3768a75907a 0xc8a53cc7930f4d 0xb8c1404a7b8d4a) (w 0xad4158832e94fb 0x29fe1f684ea856b 0xc52540c4670dc9 0x1c2c4aa4a8385e6)) (q (w 0x148c31286e4950b 0x1ad435c899e950f 0x2a2e35d86c89513 0x46c4c44a8d8c26) (w 0x29e41e14a8f923a 0x262c08d891e9523 0x248408d898c9527 0x246c08d8986952b)))) (q (q (q (w 0x1dec3f787c8952f 0xd0254cc2730876 0xc041914a9b848e 0x1b2254fc10f153b) (w 0x104400d4aa18c26 0x9cc39a877c9547 0x2a964f684dc8efb 0x1392553c6b90d91)) (q (w 0x1b0419f4aa9898a 0x2ab6123833a9557 0x1bc2557c305067d 0x15642724ab18c8a) (w 0x2ad617e83229567 0x2ade21884570865 0x1e2255cc2910501 0x25c400d4abb9076))) (q (q (w 0x1fec3c7497191c6 0x136a55fc7d9157b 0x1f5a39ec2f30e7a 0x136c401c8031052) (w 0x4342754ac18b76 0x2b161f685571587 0xcea563c3850645 0xebc1404ac98482)) (q (w 0x29c6538883c875f 0x137a53aca750de1 0x1fec3ec47d38fa6 0x2a8e1ee8aa28fb3) (w 0x992565c2eb04d1 0x29b2566c20f0422 0x20fc4034acf8afe 0x2b4636686ee900f)))))) (q (q (q (q (q (w 0x2b4e35186b10681 0x136a56ac6c10681 0x1dec1394ad78d36 0x17fc12582668ef7) (w 0xec414882ee95b3 0x2b6e19d826704ca 0x6442904add8492 0x1a5418a4adf899e)) (q (w 0x1ce441e87890dde 0x1ce63d387a90e82 0x2b86171822304d1 0x20f4571c9ed09e1) (w 0x99a3a0c7410fba 0x58c140805d05ba 0x2b8456680db05fe 0x7b4089818281b7))) (q (q (w 0x2b8636383408fbb 0x2b961088213117a 0x99a563c2fd158d 0xefa573c61105d6) (w 0x155c53f4ae994f2 0x2bb6417831295d7 0x166a577c08702f5 0x21c0c04af183be)) (q (w 0x2bd61cb832e95e7 0x2ba61cb8ae9065d 0x18fa57bc1110305 0xfcc2e24af988c2) (w 0x2bf634d831295f7 0x176e2ed86b70d91 0x195c21d8a391039 0x20d43f0481d8736)))) (q (q (q (w 0x13bc51cc8430fc3 0x75c1ce83c295ff 0x210c41a87969603 0x2c0e377832f0f2f) (w 0x1ddc582c8330e55 0xa6c31f4b07800e 0x9a2584c5c10b8a 0x2c2e31f82950536)) (q (w 0x2c361b983830501 0x10ec0038b050f89 0x2c3e41987c4960b 0x13ba588c2fd0649) (w 0x294c26b4b138ad2 0x1ee03d8268962b 0xf0258bc6370b81 0xe5c1e14b1986b2))) (q (q (w 0xc1c36b86b29637 0x2c7634c832e860f 0xa0258fc2f3065d 0x1bba1bac375070e) (w 0x15c45324b21947a 0x1cca532c39d03ae 0x1a1c57c47338e6a 0x170c13485c5052a)) (q (w 0x1fe42cb47358456 0x1f963fd87e495f3 0x42c54e4b238f36 0x2c9e1818280964b) (w 0x2c7a594c11d158d 0x3fc26c4b2b872e 0x299c3c44b2d8a5a 0x299e10b83148f13))))) (q (q (q (q (w 0xc4a597ca530b31 0x20bc1df47898f12 0x1662599c3131663 0x2c8c1994b359476) (w 0x1d5e39f87569647 0x1a59bc49d0b39 0xc82395c72d0e56 0x1cfc3ce472d85fa)) (q (w 0x2ce612282808f3b 0x1e42541c0f91505 0x2c1c13947918e7e 0x1dde3bb8272960f) (w 0xa023e2c7c50875 0xdc41404b3b86da 0x20a44134b3d8702 0x19f459fc7f7104f))) (q (q (w 0x1bec4dc4b418b3e 0x1c0c4ec4b43936e 0x1c2c4ed4b458df6 0x1f4a5a3cb4513c2) (w 0x3cc45547d38a5a 0x19f439f882c9693 0xdc191473f8f62 0x2d3614b83229697)) (q (w 0x281a5a7c0f90629 0x2bd25a8c139074a 0x29ba5a9c3971522 0x7445a84b558d2a) (w 0x2d5e1ac8ae896a3 0xf0a5acc0930369 0x18e42e14b5b8f56 0x2d7e09c833496bb)))) (q (q (q (w 0x2d860f381db1135 0x5c25b1c6950ddd 0x29443a74b659406 0x1c9c392800696cf) (w 0x1c9e50087868e4b 0x50450681af09e5 0x16625b4c4bb035f 0x2c8c2794b6b8a5a)) (q (w 0x13645b3816c9647 0x2dbe5b384d896db 0x1eac3a8c8350ea1 0xf0c5b9c16d16e3) (w 0x2dde1ca833496eb 0x2de62b48b351625 0x16725bdc4bb1625 0x15ac4cf4b7d8cde))) (q (q (w 0x2e061fd85c496ff 0x2dc61e28b7102e1 0x16725c1c0f502e5 0x1ea41df4b858ad6) (w 0x1d5455e8312970f 0x16725c4c16d157b 0x15ac5c5c4f51476 0x2e3e1fd84ea971b)) (q (w 0x2e4647c85691215 0x2e4e26483050d65 0x2de252fca5f0b3d 0xe945104b958a5a) (w 0x2e661ca8b1e972f 0xf12598cb310621 0x21c0c14b9b8ce2 0x2e7e0458182973b))))))) (q (q (q (q (q (q (w 0x16625d0c2d90781 0xddc59d4ba383ae 0x2e9614b83889677 0x139a5d3cb730789) (w 0x20fc3ff4ba9898a 0x15ec1ce86ee9757 0x2d7e5b28b5e975b 0x22625b2c6970ba9)) (q (w 0x3440934baf81e6 0x2ece32286ea9763 0x2ed60c4818b1531 0x210a5d5cbab1079) (w 0x9e41d94bb7906a 0x16ac2f24bb984ea 0x5825ddc6b70be2 0x13fa5dec00b0012))) (q (q (w 0x2d2c3964bbf8b02 0x15fc27f4b4b85fa 0x13342824bc18996 0x2f16363815b1787) (w 0x13625e3c15b12e1 0x2cea518c9eb1462 0xa0259dc37b13a2 0x5aa1b7c36f06fa)) (q (w 0x8cc190437d96de 0xd025b7c27905fe 0x199a5e4c05f00c2 0x194c54c4bcb890e) (w 0x1a5c2ec4bcd8ca2 0x2f462d585e0979f 0x94a5e9c5fb0d91 0x15c0c042538586)))) (q (q (q (w 0xcfc5e4825297ab 0x94e0ac85050682 0x17525ebc9f10ced 0x200c2db4bd98d22) (w 0x20f652d883c9007 0x203252dcbb71015 0x564572480d9052 0x20457b425384a6)) (q (w 0x26742bd89e095cb 0x604016817c976f 0x1adc2f886c897b7 0xc8c1a78ba497bb) (w 0x44c1944ba5864a 0x2f3e5e784f297bf 0x27aa5f0c3e30859 0xeb419e4be39472))) (q (q (w 0xbc19443ad8d82 0x1741284be5805a 0x2602128c2c30672 0x2ae25f3c9870c8a) (w 0x1642f24ab9857e 0x2fae08d84e697d3 0xc825f6c0310b89 0x1abc1924bef8d5e)) (q (w 0x2fce2628bea97e3 0x1782399c733000d 0x15fc2804bf58d7a 0x2fe62c1850097ef) (w 0xeca5fdc24f0681 0xec41d74bfd869e 0x9f613e8388875f 0xd025ffc2c50679))))) (q (q (q (q (w 0x300617e87f50586 0x19141e08a710de1 0x1b5c60082809807 0x16a42eb4c058d3e) (w 0x302636287f4980f 0x302e3fa8c0117f9 0xc92606c4130865 0x240b14b4d969a)) (q (w 0xe746014c0f8016 0xe2c19d4c118af6 0x190c37c4c13846e 0x1ec63d987b0982b) (w 0x13c260bc38b0679 0x302c1914a399472 0xfcc1194c0b85fa 0x10ca60cc32509ce))) (q (q (w 0x1aca60dc4b10bee 0x17419e4c1d81ae 0x308652d86f0983f 0x1392405c8351015) (w 0x12ec51848358a96 0x308e01884e69463 0x306a3b3c7b30ecd 0x2c3c3db4c1b8826)) (q (w 0x24ea587c3eb0876 0x1a9c2e34c25829a 0xbf418081628b8f 0x27de01a89f6984f) (w 0x19a2128c21104a1 0x187c33146698c3e 0x10761ee841c8cc7 0x16b2332c61f0cc9)))) (q (q (q (w 0xf7c26845ad87c2 0xff61ed83fc89a3 0x199a12ac21104a9 0x187431e46678c3e) (w 0x18fe30e863e8c7b 0x8ca320c61d0c81 0x83c1184233841e 0x8d610782348463)) (q (w 0x2ae2614c6bb0fe9 0x187c5e54ab9841e 0x18b630a862c9797 0x8f2315c6150c55) (w 0x82411f423d8412 0xfae1e983ea847f 0x101a202c3d50809 0xf4c1f4440787aa))) (q (q (w 0x195e30b865687d3 0x2b62110c2070441 0x1adc5e94ad980ee 0x30ae0a68b7697a7) (w 0x2dba585c61d1615 0x185c5e64b6f84fe 0x94e1958252979b 0x1a056c0150159)) (q (w 0x1ca400347318e62 0x1e39780068e53 0x9ca015c7370055 0x1dd4139472f8ee6) (w 0x9ce3bc82728e6f 0x10ea15dc77f0575 0x1f0c21d47738f82 0x1de63e3843a8eeb)))))) (q (q (q (q (q (w 0x10ea3bfc7c90875 0x20c434e443b8f96 0x1d8e41f87628d3b 0x1d2234ec83b0d39) (w 0x20a415d47499052 0x1d563fd87548577 0x1d823b2c7fb0ec9 0x20dc39747618f66)) (q (w 0x1dce41b87728e5f 0x1ca23d9c8390fd5 0x20e439b47299072 0x1dd641c87748e6f) (w 0x1db23a2c8330e89 0x20cc3db476d9066 0x1eee41987ba8f6f 0x9ca003c81f000d))) (q (q (w 0x207c3bc4273903e 0x1ef63f787bc8ef3 0x1dfa398c7ef0e61 0x1e943a3477f8fde) (w 0x1d763d2875c8e8f 0x1e8a3b8c7a50ee1 0x1e943c247a38f4a 0x110e221801a8f0b)) (q (w 0x6a1efc3df0035 0x231400d43db87b6 0xf761ee801a8f4b 0x6a1f0c3e10035) (w 0x111c00d443f887e 0x1f0647a801a888f 0x6a3e1c95b0035 0x25d400d47c79282)))) (q (q (q (w 0x1f2e4bc801a8f93 0x6a3f5c96d0035 0x249c00d47ef92be 0x207e4b4801a8ff7) (w 0x6a414c87b0035 0x216c00d483192c6 0x6e44e801a9067 0x112a00cc0190895)) (q (w 0x3c2254837918e 0x5600a844a801f 0x16b2225c8db106d 0x8143d245ad842a) (w 0xf8610a83e08f4b 0x1f0a3e0c8b50f81 0x23043e347c39192 0x1f2647387c88f8f))) (q (q (w 0x1faa3e5c8eb0f95 0x23343f747eb91be 0x1fee45e87fa8fdf 0x20a240fc8d5103d) (w 0x2344418482990e2 0x20ce42888329063 0x1cd200dc8950035 0x1b1c12947358c12)) (q (w 0x2b600480ac84a7 0x306a06dc2fd01b5 0xfd41ef483780ea 0x152c27284eb0992) (w 0x20ee1b188ae9073 0x20fe17b82f5160d 0x12c430183f30869 0x2d34017823290a3))))) (q (q (q (q (w 0x644b8485b864a 0x21ee4e6800f002a 0x22560aa815107b5 0x22760aa815112e1) (w 0x22f61ca814d0661 0x231612486c50bc9 0x2124463c79d0661 0xbfc31983889193)) (q (w 0x2fc419483250b86 0x8d246dc6050456 0x17fc56c82650522 0xe2419148f58496) (w 0xe2635586db169a 0x8ac36dc3010649 0x25061d78aaa924f 0x256e25886110865))) (q (q (w 0x185414484531531 0x24524afc5b90b76 0x24f24b1c91b0c8a 0x22f24b4c39d072a) (w 0x8a4192496d85e6 0xf6a4bcc2fd12eb 0x2c1e2758a2d0992 0x306e0aa81510f81)) (q (w 0x1782616c73b13d5 0xc82617c6590492 0x2dbc17f8c31806e 0x30ce3da83e896df) (w 0x12f625f84bd1609 0x2aec5288ad70625 0xbfc5b78322897f 0x30d6099872a96df)))) (q (q (q (w 0x2b4261bc38b07a1 0x126421d4ad18ac6 0x189c33a4c39892a 0x30f635485049877) (w 0x2a1e2cf8a870cf9 0x18b261fc5650b31 0x1662316c77f1036 0x14942b18ad1147a)) (q (w 0x310617d83309037 0x158c2cc41338266 0x30fa622c5251887 0x4c40b64c3f8a4a) (w 0x27b426c4c4781ce 0x1fcc3f88a51143e 0x161443d4c498b32 0x136434d83309897))) (q (q (w 0x1d3c3a68a510f26 0x1e82626c13902da 0x1d2a627c36b04e6 0x149c6214007800e) (w 0x118e23180a28e97 0x310e1d285710de1 0x1392628c40d0859 0x10244ff4c538242)) (q (w 0x31562aa8a6893ff 0x13fc06981231545 0x150c2c2852109ca 0x238c4ff8c5510f6) (w 0x315e35f86d3098a 0x1cc262cc12309c9 0x19142ea4c5b81c6 0x103c4e08c5d8b52)))))))) (q (q (q (q (q (q (q (w 0x1f40634c5f87fe 0x129c0634c618126 0x24c03e800f18c7 0x319e24c859e98cb) (w 0x30d21d0c3a10ddd 0x4e41984c35827a 0x21243b381bc98d3 0x1e7450f8a1498d7)) (q (w 0x2f1a50ac7fd0fe2 0xf4c26b4bc782ba 0x20643154c6d87ae 0x1f32315c6150ee6) (w 0x13fa250c4a10ee6 0x140a3e6c6c3081e 0x18642dc4819898a 0x187c1628b0c8c33))) (q (q (w 0x1e1421d4c6f8422 0x1e00381028f0b 0x40e15682a7180d 0x136426f83e50979) (w 0x11ec2ea4c6d98da 0xde4457447b88ea 0xdec55a4c7186f6 0x31d62d485b698e7)) (q (w 0x1cb263bc18d037d 0x38c29c4c7986f6 0x1de439587ed01ce 0x185c3754c7b8f8a) (w 0x1b3c3774c7d8c36 0x11542db4c7f8722 0x320e20785de9903 0x1baa642c6590bee)))) (q (q (q (w 0x321e2b6859d08e2 0x314a30cc6150c31 0xec1ed4c89898a 0x31de1558c769917) (w 0x323637c86590e45 0x322a647c4c514c5 0x157c2804c8b841e 0xe641e14c9187fe)) (q (w 0x325636786ec9927 0x325e273845f0ab9 0x10ca64cc01907b9 0x543f74c9b8926) (w 0x1fbe4cb8019001e 0x32763638bc70a05 0xc040878b4d1831 0x5742824c19944e))) (q (q (w 0x10b264fc6c70822 0x15443d84ad07da 0x27fc27f85050b0a 0x328620884c50d7e) (w 0xefa63fcc7f1531 0x21ea651c7510f56 0x1b92652c55b0a8e 0x2d541984ca78dae)) (q (w 0x5c25aac793143e 0x287c3774ca98eae 0x32b620784329957 0x12b443d4caf8bee) (w 0x11bc2cc4cb1894a 0x13fc02f815e88df 0x1e744084cb38a06 0x1dfa65bc32f196b))))) (q (q (q (q (w 0xcd265cc56d0ac6 0x158c3e24a039406 0x3cc6244cbb8ada 0x21243784cbd8a5a) (w 0x1e6c3aa8168997f 0x330e0798c4c9983 0x3316109820f0641 0x1672661c52d1985)) (q (w 0x1792663c1730686 0x3262664c5090d5a 0x1faa64cc4090822 0x332e4e48019002a) (w 0x33363d387930661 0x289a667c10f07b9 0x103c2804cd1898a 0x3356038843299a7))) (q (q (w 0x335e55b83fd0861 0x2d5266cc7fd0b3d 0x1d445ad4b55872e 0x4bc50a859c96b7) (w 0x1c425a843299b7 0x16b631085ac99bb 0x337e21980310855 0x29ce1cb8b5514e5)) (q (w 0x1362670c10f09cd 0x338e2cc8a5394a6 0x10b2618cc310645 0x339603e83f1095e) (w 0x339e208815d0a01 0x1baa674c4cd07bd 0x10b251ec599147a 0x2cf41914ceb87fa)))) (q (q (q (w 0xe7453a4ced8242 0x120c3334cef8ae2 0x324e1688c9299e3 0xcc2081c1030785) (w 0x1672679c139072a 0x144202447b88f6 0x11be237859e99eb 0x33de09c83950381)) (q (w 0x33e61c98239065d 0x11ec238846d0ba9 0x8dc167826688f7 0x33f62b7859c99f7) (w 0x33fe044823704cd 0x13fa680c2410679 0x1afc6424d038b0a 0x30be2fc8c2e990b))) (q (q (w 0x137a5bbc13916ed 0x1342682c3e701ee 0xfcc1194d0781ba 0x2dae0f08b6a9a13) (w 0x2102685c1130645 0x1d43e04d0d8d3a 0x306c0be8181020a 0x45c0c14c1b95ca)) (q (w 0x152c2754d0f8102 0x344e42386f09a23 0x19ea5fdc6c517f5 0x5640be4d15904e) (w 0x2fa602b8be89a2f 0x1fc468cca0109e1 0xd0402b817e9a37 0x347e34984f09a3b)))))) (q (q (q (q (q (w 0x1662690cd1b0b39 0x5644774d1b9a36 0x349631285b69a47 0x27aa693c52d1461) (w 0x2b4c2824d299402 0x7ac4294d2b82b2 0x127433e4c1b9836 0x34b603a83de8cfb)) (q (w 0x2d02697c6070d91 0x2ac25a0c2d9093a 0x27aa698c39d0ae2 0x129c0604d33829a) (w 0xec2de82329a6b 0x5f402a81829a6f 0x34ee3498d1a9a73 0x1712684c3f51a11))) (q (q (w 0x1ed41f54d3d97e2 0x2d3411943eb8e4a 0x1b3c54c4233864a 0x1bc437784770c9a) (w 0x1ed65008a1f09de 0x34fe08281110f81 0x35062ef85db0bc1 0x350e32287e51a25)) (q (w 0x2ffa5c2c1d71709 0x13142824bff8592 0x342668484ea9a8b 0x351e091810f0f81) (w 0xbf435d8c1f1851 0x1fc43498d18983f 0x1662532c59d14ca 0x16ac6a04b219642)))) (q (q (q (w 0x1baa68cc6b70be2 0x293c2ea4d498c96 0x293c2ec4d4b89ea 0x353626284e2949f) (w 0x1d326a7c3f309c5 0x15ec5184d299a52 0x354e249867a9aa3 0x136a6aac1a10379)) (q (w 0x17b42dc48039006 0x130468d4d578b52 0x143428a84d89ab3 0x356e0a084f28a2b) (w 0x3576271803909c9 0x25ca6afc07f15ed 0xc046454d618df6 0x5b2645c3290646))) (q (q (w 0x79c0b64d6381e2 0x359e38689729acb 0x2da26b4c3950785 0x14b426f4d6b81e6) (w 0xe5c39d4d6d81e6 0x35844bb4d6f8ad2 0x2dae2b48b6a9ac3 0x346a6b8c1d5166d)) (q (w 0x5346b9c56b0396 0x47c1fa84ea9aeb 0x35e625985a69aef 0x197c6bdc40b0bbd) (w 0x8ac1944d7d8d7a 0x27604e81989aff 0x6662c084a30b4d 0xc4a6c0c6c31905))))) (q (q (q (q (w 0x1b0c2824d8381fe 0x361e14d82309b0b 0x298a6c4c08b02fd 0xfcc2734a638d86) (w 0x36362ac86e49b17 0x1f9a6c7c1f10189 0x1e444024d91918e 0x140c24285049b27)) (q (w 0x365e35c85029b2b 0xe5409c8a150b31 0xbcc6344d9983ce 0x366e34e87de98d3) (w 0x3676272845f09cd 0x23ca64bcc9709c9 0x33341df4d9f8c26 0x36860e88598999b))) (q (q (w 0x1e74634c3a518d1 0x36962a484ea9b47 0x369e27f805f0a05 0x14026d4c4610c79) (w 0x75c1e14417882e 0x369a6d6c3951b57 0x1e6a6d7c6b9098a 0xe540de8db18eca)) (q (w 0x17526d9c13919e6 0x25dc32283971842 0x1c3c37d896b127e 0xf661ec83d50e16) (w 0x170a6cfcd9f154d 0x1742824db58c5e 0x16dc4f886749b6f 0x25cc387893e93e3)))) (q (q (q (w 0x15a432286f1072e 0x1f840a684f69b73 0xf5c1ea8db91086 0x1b8c1914db98ad2) (w 0x36ee5f584eb0d62 0x2cda6dec4c518a9 0x4545594dbf83ca 0x10d26e1c4c51b83)) (q (w 0x371e1fe8dc5894a 0x372634f86a91b4d 0x372e0de8db10661 0x169a6e6c1d9077d) (w 0xfbc2164dcf8956 0x73c1df4dd18956 0x22f26eac3951ba7 0xfcc2754dd78f3a))) (q (q (w 0xc0426680de9bb3 0x526edc153020e 0x1392567c507159e 0x55c20b4ddd8992) (w 0x10446e88ace882f 0x23ca567c07502ae 0x13246c54dd18c16 0x1b0c20785e69bbf)) (q (w 0x378e4068c5c9bc3 0xbcc6f2c3970661 0x18fa6f4c1411bcf 0x359c4b7429f853e) (w 0x37ae2fe86c88c7f 0x259a6f6c70f12e5 0x18fc4b086b71b72 0x259a6dcc6c9124a))))))) (q (q (q (q (q (q (w 0x36e42f585fb07b2 0x258437385690e3e 0x37b4492866b0c7e 0x1e7465f43d99ac2) (w 0x24962668a628c7f 0xf661ec8d9f12b9 0x2a9a65fca3f0de1 0x22c42d4d618c26)) (q (w 0xf64385896a9b73 0x26406343d992e6 0xf661ec896e9bdb 0x129430183f30855) (w 0x102c2194def8812 0x37ce0f083be9be3 0x1d46fac4810859 0x16626fbc1570a02))) (q (q (w 0x46c5544df98ad6 0x35361f98d4c9bf7 0x17026fec4cb0a05 0x361c2e04dff8d5a) (w 0x38063568d878b8a 0x299a701c4b10869 0x9241324a6781c2 0x381e0848dde9c0b)) (q (w 0x25ba704c0750301 0x3472705c3d91516 0x37447054d1d82aa 0x259c6f187e29ba3) (w 0x1b244bb85fb1626 0xf5c1ea89730df6 0x25961ec86bb12ca 0x25944b3c5eb0d91)))) (q (q (q (w 0x25bc6e883d90d76 0x25bc385897292cb 0x25ba4b2c96512d6 0x25964b2895d1b3e) (w 0x25bc4b28d6712c1 0x25962a584e292c3 0xc924b5c2490681 0xe40bf4d678236)) (q (w 0x1646954d9f8062 0x16326e8c6c700ae 0x1aec6974de38882 0x8ac08383249c17) (w 0x383e04581809c1b 0x37a6dccdb902fd 0x2c4206fc4cf0322 0x1f421641918456))) (q (q (w 0x133e50b833280fb 0x5400780190f85 0x106c6744e11930a 0x33a636185010a06) (w 0xc82709c2c10ccd 0x2dea70ac22b05fe 0xb7453e4e178802 0x914170826694fb)) (q (w 0x386e362833c9c33 0x387601c84e107f9 0x14b459681cb165d 0x323e3618c8e9c3f) (w 0x388632c86bd0bcd 0x388e1cf83a31531 0x8f2712c3851135 0x389e2ea85d90566))))) (q (q (q (q (w 0x329a714c5ab1189 0x1cca715c28106ea 0x52716c0ed0202 0xcc2717c4a30956) (w 0x28043c98141142e 0x27240078cca9c63 0xdc016825e9997 0x20fe41f83129c67)) (q (w 0x340e35f84cb1a05 0x38a271ac1590a01 0x15245344e298bea 0x38e623684069c6f) (w 0xe5c71dc56915c5 0x1e6c3f289ea9c7b 0x390650e814d1c7f 0x5443d2807f1165))) (q (q (w 0x1c3c4724e439176 0x391e04588b29c8b 0x392616c8087109d 0x391e0708e4702fd) (w 0x390c61583951521 0x2a460eb80550412 0x29cc46581591175 0x233c2b881d71522)) (q (w 0x239437d870d11d2 0x1c2c4724a91825e 0x22fc5488e4911ba 0xb644274a919c8a) (w 0x1c2c44988dd03d6 0xf0c1df88e506c6 0xe5419a87930f4e 0x22ca427c1c50412)))) (q (q (q (w 0x19c42cd48939542 0x22ec35d88929c87 0x4bc5488183109e 0x22ea427ce45117e) (w 0x1a9435d832316ae 0x75c449820b0412 0x1bec38688e9119e 0x213c45b8e45117e)) (q (w 0x213e0708e4711ca 0x287c27886931759 0x3443d248939402 0x9045868b4b0646) (w 0x8146148c1f067a 0x2a4635d82fd11b2 0x6340d080b50781 0x7040de80a98152))) (q (q (w 0x1f9c3ad87470ece 0x11c427887790876 0xc37889ed15a2 0x230c138826d000a) (w 0x1e9c548838b11ae 0x1fc42cc859d089e 0x2a205ac5691126 0x1de421d875b0e8e)) (q (w 0x166422784730a26 0x9b400280030b3a 0x6f446b88c304e2 0x1ec43b387f90382) (w 0x15c40eb8849108e 0x1671989788007 0x2a602a861304cd 0x1c3446780030169)))))) (q (q (q (q (q (w 0x232c43781cf0007 0x2a43d2815b02a2 0x23a4459812f000a 0xb0c15f83b1117e) (w 0xe2c35d83ab1802 0xecc0018b6e800b 0x4bc1c583b7039e 0x574465815510de)) (q (w 0xbf419180d10f4a 0x23640028b0d1696 0x22fa001c6e7040a 0x3072001c0030e1e) (w 0xa043d285ad06aa 0x81411182470492 0x22cc35d82fd11b2 0x1bec47480030682))) (q (q (w 0xc841918b4b0d76 0x81446c8005161a 0x8ac459400385fa 0x1458683210006) (w 0xe17e88d9040a 0xe0018a911165 0x3402002cca302d9 0xc47240a98756)) (q (w 0x2d60ac85048007 0x2a6a102c12312e9 0xc470426d82ba 0x9c608b89788007) (w 0xd56114802d04c9 0x27b23a3c1c9077d 0x9345e8475b943e 0x1e963ea84f0849b)))) (q (q (q (w 0xc923eacdd10301 0x1c3447048938d62 0x235e0a083329187 0x238246cc4c51b15) (w 0x16ac64149758df6 0x2a6e38788e09523 0x1914470870b11b9 0x2bd43cc880d0bae)) (q (w 0x22fc106820b0412 0x2f4c470420d9536 0x25d4474820d11a6 0x232a106c0031176) (w 0x1bc42b488cb954e 0x17ac46188cf0c8a 0x259a46ec70b11ba 0x212446e88d30d6e))) (q (q (w 0x8241058af50f3a 0x83400188bb072e 0x22fc4ba88e911c2 0x30842eb40039536) (w 0x234e3cb86ec841b 0xc47248dd872e 0x82c10488d68007 0x1b243528d6691af)) (q (w 0x2a6e08d8b9e92eb 0x38525a5c4c91831 0xfcc2744b5786da 0x2f460e88df896df) (w 0x167260cc45b0b81 0xc0c19e4c1d83a2 0x30a617482669843 0x320e23382a10c79))))) (q (q (q (q (w 0x319a651c08b02f1 0x230c4724c678a56 0x22ee54588ba9187 0x1e746b788491c79) (w 0x22fc45d88d70282 0x239437d88e91c8a 0x1e52461c8c3119e 0x82c1048af514ae)) (q (w 0x22ec00188b7040e 0x23a4461886f109e 0x391445f88e50df6 0xefa001c8b30c26) (w 0x113c29c4207873a 0x11b43498b128413 0x1b14126420b990e 0xe00188e0849b))) (q (q (w 0x232a427c2950c79 0xe45986130006 0x2492437c8451561 0x131441a48b382a6) (w 0x22ee52d8bb2916f 0x3872001c00311c1 0x13146cb48bf88be 0x232e35b8d409187)) (q (w 0x9b2467c6bd185d 0x17e470c426d8d8e 0x23862f68c5c91af 0x2d2a1c4c6d30711) (w 0x1b1c69548e5802e 0x24960e78cf691d3 0x23d252bc1d31925 0x46c58348f58012)))) (q (q (q (w 0x18b630a862c95eb 0x36ca583c1d719dd 0x1af46464b4b839e 0x31760ed8cbc985f) (w 0x4b2532c56914c9 0x163a094c1290016 0x179a096c58b088a 0x38322c5c5e30d42)) (q (w 0x1dc47a458f8602 0x10c401c8cd68bc7 0x241c04488668bcf 0x241c03b897091eb) (w 0x2f0e0688bc2991b 0x10ea63cc22318f1 0x316a649c5250a56 0xc52077c00301de))) (q (q (w 0xc1f54c5b843e 0x32f62d686b287d7 0x133e3c98a01099d 0x33be18a8d930b75) (w 0x175a67bcd2902d9 0xab41548b1d963a 0x34a61608cf08553 0x992695c13509e1)) (q (w 0x1f2a6a0c073048e 0x4aa6c9c15702a6 0x2c126cbc0110012 0x27ac27781350802) (w 0x189c2db4b058006 0x333e0918cce9b67 0x132c2844df989ca 0x41c0be45098d7e))))))))) (q (q (q (q (q (q (q (q (w 0xdec4d64e0d82a6 0x38760fc81829c33 0x38ce10286b1144d 0x111c1ed855d09d1) (w 0x15c45bf4e45887e 0x391e121825e96ff 0x46c1808e190645 0x392e38089ac9c93)) (q (w 0x19142dd8bab0de1 0x2b9c4d189a90b52 0x29f42f583e315b2 0xbfc06d821709ce) (w 0xc8c19489a10d62 0x17446889a71afe 0xe940ab898f0af6 0x5544968e4b135e))) (q (q (w 0x20c408d807302fe 0x36e70c8e331c92 0x190c50f8c431499 0xf242cd82cd0fe2) (w 0x275c24e81c5076e 0x219c4cd8ae70ad6 0x16c02e8a7d0502 0x273449c81f502ae)) (q (w 0x22c5508b9f02fe 0x139c51683db0a46 0x1ac418082ff0446 0x331455a83290d4a) (w 0x60a70cc11b0646 0x46c12e8e49879a 0x97671980db1c32 0xf2e1e582590305)))) (q (q (q (w 0x46c1e5808b04cd 0xf2c12b8e488797 0x36c70c811b04ba 0x391c140425d9c66) (w 0x3914224807314fa 0x84c3588301192e 0xdb41bc825d064a 0x46c70c837706f6)) (q (w 0x213206dc0db1c66 0x19ea12ec1cb03aa 0x35221e5c2a70566 0xa2431644498d26) (w 0x2eca144c6750cf6 0x1842804a3f947e 0x1642804c9780ba 0x18a454c4d4980aa))) (q (q (w 0xc2dd85b908a6 0x1b0c2078bc088a7 0x1f61fa807c9783 0x33ae004807119d5) (w 0x386636685730dd5 0x38ce09d857b0f49 0x15d609d857509e1 0x27ea3dfc7bf080d)) (q (w 0x1ab427449fb85ea 0x39160e7817089d3 0x113c2cc4e478276 0xc5da4e498b3a) (w 0x2f360018bcc976b 0x1c924afc00312bd 0xc39447258006 0x12f600184bc8e53))))) (q (q (q (q (w 0x1caa399c0030e65 0xc398472b8006 0x1dee001877a8e63 0x1dda3bec0030ef9) (w 0xc39747778006 0x1cde00187368e5f 0x31b2139c00304e5 0xc63f4c6d8006)) (q (w 0x2a660018a9898ff 0x31ea627c003189d 0xc0034c7b8006 0x30d60018c34800f) (w 0x388a3dac0030f69 0xc41f4e238006 0xe0018e2c907f 0x374a2c4c5170b11))) (q (q (w 0x4343e04dd3873a 0x392e08289709c5b 0x3936039824704cd 0x1b24727c6b71261) (w 0x2ee411a4e519516 0x41408889709ca7 0x2d8c0eb8b329cab 0x10ea72bc39d0ae2)) (q (w 0x1dbc11f4e599c92 0x1de43f64e5b8e62 0x1cca72fc2091cbb 0x3a40de81bf0092) (w 0x6fa0cec0fb033a 0xc0c681bd0092 0x1fa40ce820901da 0x11c421d87730eba)))) (q (q (q (w 0x185c2cc859d1c92 0x1ebc3fc87a70ec6 0x1262f98a908007 0x2a620cec76f0479) (w 0x3924104c4a105aa 0x52c27842d58b3a 0xefc4b080028c2f 0x2b4437786cf1cae)) (q (w 0x15c41ce86f103ae 0x1fa62fe8a8a8007 0x2cca505ca0b0681 0x22c1344a9181f2) (w 0x1ec41df4e578c26 0xe740018e619092 0x9041a0400383ae 0x1b94715869f0d56))) (q (q (w 0xa6c148868e9cc7 0x19142f6820c8523 0x1c943a1420d8b52 0x1d6463b474380d6) (w 0x31de398872b0ef6 0x39960f580850301 0x399e3bb876d0479 0x3122734c5790de1)) (q (w 0x14946714e6b8ad2 0x15a43784e6d8ac2 0x39c60a08cf69cdf 0x11b4739c7330875) (w 0x9c1f280cb009e 0x135c27789eb0b2e 0x29443f087f909b2 0x12ec4208843108e)))))) (q (q (q (q (q (w 0xc0441440cb8ad2 0x2c7a73ac32117ca 0x8e432983a311a6 0x1b1c0ad850291a7) (w 0x11642164e77899a 0x36746ae802d1cf3 0x20c4144e7b87da 0x39f62ff8ad904ce)) (q (w 0x39fe133802f04c1 0x1abc35285ff0bc1 0x2ce61088b389d03 0x1ac43518159067d) (w 0x3a1609d8cf69d07 0x15843e24e87839e 0x9045934e898ace 0x1be2593c33b1282))) (q (q (w 0xa840504e8b875e 0xcc453c89e48143 0xd8c6c142a1872a 0x25ae362896a94f3) (w 0x3a361fa811909d5 0x3a3e17981410661 0x101e3e287bb080d 0x30c2748c2b3047d)) (q (w 0x3440c14e938d4a 0x1ae46974e958302 0x20ae57c882a9d2f 0x60a57cc1191c39) (w 0x50427a4e998232 0x1efe39987be9d37 0x36364e88d8d1151 0x231a0bcc11102f1)))) (q (q (q (w 0x1745ea48c7825e 0x54c084817e97ab 0xe406983dc9d3b 0x79c0a08a729d3f) (w 0x35bc27a4a738ad2 0x4141ee4ea18ad2 0x5ee0f5817b0222 0x152c751c4c51ab9)) (q (w 0xe740e783c29d4b 0x3aa656985029d4f 0x188c1ac83631b19 0x17c20e461d8c3a) (w 0x36363148e668c47 0x3aae145828f0b71 0x3a1a756c3010641 0xd843be4eaf81f2))) (q (q (w 0x20bc1de4eb186b6 0x3ace3228b06905f 0x2f3e201814f179d 0x27aa75ac1e70785) (w 0x184c4814eb78276 0x3ae635283209207 0x36da75dc0610839 0x1e4c5cc4db780c2)) (q (w 0x3afe38789d09d7b 0x2464760c11b0645 0x1ec41df83590c3a 0x1bc4454884903c2) (w 0x1a8c35283971b82 0x253c54586c9126a 0x232c4de86451d7e 0x1c2c4e486210c3e))))) (q (q (q (q (w 0x275455389970ad2 0x187638689a70df6 0x22a642187e11a65 0x1aec49a83970de2) (w 0x3afc4a789850d92 0x187c46589bd0c8a 0x15a438589c90c42 0x1bec4ea8aa7132e)) (q (w 0x187630e870d134e 0x35bc50b88c90de1 0x24662b48141072e 0x191448c8a8b1269) (w 0x188430f88cb137a 0x1bec4ea870b1392 0x3afc4a7861d1112 0x265a30ec70d134e))) (q (q (w 0x18764e8861d154e 0x2c0a30fc2371655 0x35bc7508a170ba6 0x5041cb89190ad2) (w 0x22261798b308c43 0x187249ac39d0de1 0x4540be461d9206 0x18a43138a989207)) (q (w 0x232650b88c8929f 0x6024c2caff1765 0x15a474d406d80da 0x269e1c88c94932f) (w 0x26f609a813f0e65 0x1dda4e4c4951531 0x1ae145806b0e8a 0x1d161cd83910ef5)))) (q (q (q (w 0x2e3a4e8cbd9141d 0x1a442eb49d5823e 0x2c0e3228bb315ff 0x22f20bcc07f02f1) (w 0x28042b5814d142e 0x34ce0a7872a971f 0x175a5e7c23b179d 0x5fa15bc2af056e)) (q (w 0x125c54c4e9b8232 0x124c2164ea194ae 0x7b44814ebf87c6 0x3b0e080872a9207) (w 0x2732762c56b1c3d 0x320426b461d8c3a 0x1fb429b49cd87ca 0x38e427745378ef2))) (q (q (w 0x1fb61bd8e248ef3 0x320637286cb0dd5 0xfaa712c3970dd9 0x945874ec7804a) (w 0x1454279816f08ea 0x136426d845113d6 0x9cc3d045158976 0x86c18c427386d2)) (q (w 0x12c421547a186c2 0x44c5634ec98bee 0x2c0c6098ab09d97 0x3b363998c929827) (w 0x1792602c61d1809 0x8441404ecf849e 0xcfc1a083a90756 0x17dc7104ed18c3a))))))) (q (q (q (q (q (q (w 0xe8636783a09c43 0x1bbc23b86cd0875 0x19343784ed38de2 0x1b3c1a486ee9dab) (w 0x3b6636083449daf 0x3b6e31786030b91 0x3b761c783990eed 0x1b463bb86d10f15)) (q (w 0x136426d845107d5 0x3b860aa87c89dbf 0x3102374c6e90f15 0xbec374878b828e) (w 0x310631c82308dd3 0x68e0d381a3077d 0x2b20d3c61d0501 0x187439a40ad8c3a))) (q (q (w 0xdd630e83748503 0x2c2239ac61d1679 0x18741b74b098c3a 0x2ae630e8ab886df) (w 0x2c321d7c61d075d 0x18744a04b0d8c3a 0x3e30e800e9283 0x6200ac61d0029)) (q (w 0x187463240198c3a 0x319630e8cec967b 0x2b3a64cc61d1931 0x187453e4acf8c3a) (w 0x33b630e8e2e94fb 0x398a715c61d1c55 0x18747454e2f8c3a 0x2ce630e8b389cc7)))) (q (q (q (w 0x1dea30ec61d164d 0x2ffc7314b278726 0x6400a881e97ff 0x1844701481f801e) (w 0x83c1924e8b8116 0x18cc2e44ee38426 0x1f02319c605044e 0x16e2772c00f0032)) (q (w 0x24c01e4ee78b52 0x8ac3058d3c9dd3 0xd6c1b0877a9a7b 0x3bb60f78b9e9dd7) (w 0x3bbe44080f91225 0x1722778c08b12b5 0x16ea779c6050c5e 0x90c1324ef58b52))) (q (q (w 0x1b4c3608bfe9def 0x222c07c891a97ff 0x25c04c863c9df3 0x2c3277dc1b50dca) (w 0x2ad47718b4d17fe 0x18441334bff85fa 0xebc6804efd85da 0xe0655a83810e6a)) (q (w 0x2ab256ac24715a9 0xb9c0d34aad82aa 0x8ac3964d0185c2 0x29ec1118ed09dff) (w 0x8ac77d4f018652 0xe1419183290d56 0x18761d7861c9df7 0x7ac2ce849d10b1))))) (q (q (q (q (w 0x3b2c4764f03838a 0x215a782c8ef112e 0x88c3964f07893a 0x3c2e0f48b369e13) (w 0x20a25d7cbaf10ed 0x3c36436810b023a 0x1fc431858f1065 0x24ea431c073010a)) (q (w 0x1f942774ee19dc2 0x3c460148ede9e1f 0x10c42168611096d 0xd8410d83109e27) (w 0x3c5e3578ed89e2b 0x383a772c0151dc9 0xea40d34f19825e 0x3cc56388b08753))) (q (q (w 0xbf44b54f1b81c2 0x25ac35788c49e3b 0x11b421d4f1f8bfe 0x16746228e49137a) (w 0xf542b4816701ee 0x27c3558a8082cf 0x6d41918efb0446 0x2c0a04fc9e90652)) (q (w 0x29f41344a81846e 0x2d5e1158b570c16 0xc8c11483010f8d 0xeac1d44efb8652) (w 0x90c039825e8753 0x99c30282348757 0x2ac448a4f2184be 0x8fe3b8823e9e47)))) (q (q (q (w 0x3c9607380f70e65 0x97a793c64d0dd9 0x992794cb0d057e 0xf02795c24b0bea) (w 0x194c5e682d51d56 0x273216ac5a90de2 0x3aae4008a510b52 0x8d2796c6cd0a6d)) (q (w 0x193433b4f2f812e 0x3cce1ba81b49e63 0x1db611e876d0f89 0x1bc279ac1ef1945) (w 0x3bb2748cb1f1d22 0x2f2c2f04f378226 0x22b4079888c9e73 0x36606c83569e77))) (q (q (w 0xbf44ef86c10701 0x3cf60f7817c8703 0x19ea79fc3e3085d 0x15ac4d54f41967e) (w 0x22c407988909e87 0x3d1e56389dc9e8b 0x9c444e4f4981c2 0x3cec7a6cd891e97)) (q (w 0x1f227a4c0e11e92 0x5540a88f4f8e1a 0x228c07988809ea3 0x3d265468f489ea7) (w 0x3d247aaca8d1239 0xcec1648bca9e93 0x92478f896b1d02 0x27ac0b384ee9797)))))) (q (q (q (q (q (w 0x59e25d87e50ff2 0x247a7abc1d71a35 0x31cc4ee4f598df6 0x2d347688c0a9eb7) (w 0x2a459d4f5d85fa 0x144c22885368153 0x6f426d86f108fa 0x1d9c52888470382)) (q (w 0x1f7c3f2839d039e 0x4bc51889eb0fce 0x275a7afc96f0976 0x1c4440688471826) (w 0x27ac4ee87e30fca 0x3d7c78e89c10276 0x3d7e0cd85910af6 0x29442498be109b5))) (q (q (w 0x17c4f587df14ca 0x15a425d812f00aa 0x20047734be183ce 0x18943ef89b5042e) (w 0x38bc4f58eff0e5a 0x2774291813b070a 0x27041c58e6b1772 0x79c5f08f1d0676)) (q (w 0x91c7af89ab0ad2 0x42c08e888d12e2 0xedc7a48f470226 0x294a5f0c6e711c6) (w 0x294e25d8b6b0a5a 0x1bc423e869112bd 0xf040e08bad0742 0x1ec43b38801108e)))) (q (q (q (w 0x1f941ac8217054a 0x2c3429487e70fbe 0x28c44f58323064a 0x15ec1ce813b13ba) (w 0x26d47a6888d03b2 0x238c4b782fd0322 0xc7c794495f915a 0x16e45d58ab09dcf)) (q (w 0x1b94312871113ae 0x85c70785a30b52 0x3b9c77f872d136a 0xd0434f857b13ba) (w 0x1cc55682470716 0x41c78e89711382 0x238c17e8f4b022e 0x39ca5d5ca531356))) (q (q (w 0x940c3847d0082 0x6f40e084db0de2 0x1d9c528884702d6 0x1f9c3ef87e50eae) (w 0x28c44f585310a52 0x7642bd839d0276 0x22b44af8bab111a 0x25bc7a484bb17c2)) (q (w 0x1cd4111832092bf 0x91c19e83b1075e 0xe04085811d12e2 0x277c36088e305fa) (w 0x2d3430e438192be 0x238c17e8f4b1757 0x227456a897097c3 0xbf45f08117020e))))) (q (q (q (q (w 0x2ffc28d8d0695ab 0x134c2d689dd0d66 0x64436082fd09da 0x2ffe58689dc97c3) (w 0x2f841248e1b0762 0xbf45d588e305fa 0xedc1c48ab511c6 0x3445de81269757)) (q (w 0x2ffa5f0c4ed09a6 0x3004111832111c6 0x2b545d58be10c3a 0x257c4ef86c10702) (w 0x3b821c0c2fd11c6 0x2a341c0495f82a2 0x2b565f18bac8703 0x49a5d5c1171779))) (q (q (w 0x2f86068800902aa 0x36325ffc6090d91 0x2ac45818d57074e 0x88c1d48e1b1382) (w 0x2b9c4eb8321042e 0x200440688470742 0x27ac3ef87e30fca 0x1541d689df0af6)) (q (w 0x42c4b8803f048e 0xbf4195812f1eb6 0x3bfc4da89e911c6 0xbf478043ad86f2) (w 0x3ae411183a89b1b 0x25c412383410676 0x27a41d68d8d0216 0xbf4471895306f2)))) (q (q (q (w 0x25c21d6c381151a 0x134c0688be11756 0x2eae4a98f5b09da 0xddc59d83a91591) (w 0xd5c069897086ef 0x2b2419d81a7048e 0x88c76883a90d3e 0x2eac1bb8c310e5a)) (q (w 0xbf447189531eb6 0xbf405440d3951a 0xe041d680d28153 0x28ec59b40d39eaa) (w 0x74398437793d6 0x3234068833a8703 0xd541308265057e 0x90411581910c16))) (q (q (w 0x1aec5ff8b4286ab 0x3bfc1aa8b0c875b 0xd5647189dd136a 0x3bf251dc22716b9) (w 0x23d41334ac98112 0x17825d5c2cf05b2 0x2d9c506465d8cba 0x9a25b3c4bb09b6)) (q (w 0x3b9e3088d8d85c2 0x3d5a527ca4f1ab5 0x90c1334f018ad6 0x3afa7a3c2e11e53) (w 0x7645b64ebf87fe 0x3d2644688ad1e76 0x294440089cd1da5 0x3f43f986910e66)))))))) (q (q (q (q (q (q (q (w 0x15a40658b790dde 0xe5c5298b6b1036 0x27360f0852d0976 0x3d2e2b48d6f13d5) (w 0xd641c28f3b0009 0x1bfc4ef4f4d911a 0x3d5e1ca8a211eab 0x1bc416b847d1769)) (q (w 0x211c1e081c1037a 0x1f9c3f287b10ece 0x11f60e4857b13d6 0x277449c8f571355) (w 0xae416a8656976b 0x1bf44ef8c430742 0x20840eb83950cd6 0x7ac04f42d58efe))) (q (q (w 0x63232bc3850226 0x22346ea8133069a 0x275c24e88670cae 0x11cc649875d05aa) (w 0x22b40e081bd170a 0x1d9c40087f1108e 0x14ac29287b10f3a 0x28043f285230a5a)) (q (w 0x27ac68d87e70fbe 0xe545da856b03ae 0x24e41ec84bb029a 0x1c544d542d593ba) (w 0x7b404f465792a6 0x324a04fc37b0226 0x193419b823f847e 0x1bc45b18ab10c96)))) (q (q (q (w 0x70402583369043 0xe940e88b631042 0x1d9c423809f111a 0x27ac3f387e50f3a) (w 0x1c0445689df0ad2 0x1c4c4eb85230a5a 0x2ed60628866813f 0x127453e807300b6)) (q (w 0x165c17f8c270926 0x7143f883231946 0x28c468d8a0101c2 0x238c25d84ed13d6) (w 0x3d6e38089de9eaf 0x275c1bd8f570ad2 0x74468d4f578e26 0x3d8644684bb1ebf))) (q (q (w 0x254c04f8f570ad6 0x53404fc9dd0cae 0x34c49c83d905aa 0x218c16f825e85ab) (w 0x195e4da822b10ce 0x8dc32b81d31741 0x1ec43ce8395066e 0x1f9428a46578fce)) (q (w 0x1e543cd8a510eaa 0x238c6468b568a2b 0xde4194810b13d2 0x145419848638456) (w 0x223438a8953072e 0x38408982f113be 0xe1419483210dfe 0x1c4423e89d69743))))) (q (q (q (q (w 0xca41ac8b0d054a 0x22b4298839711c6 0x11f64da822b1742 0x275a5ecc64517b1) (w 0x136c55883e31de6 0x1f7c3f28a51108e 0x3cac4e0857b13d6 0x38408b897100e6)) (q (w 0x277411584bb08fa 0x11f61cb89b50b1e 0x163e31786050b85 0x275c2bd865713d5) (w 0xd6458682f10b1e 0x238c194832517e2 0x35422c7c9b50456 0x277423e858f01c2))) (q (q (w 0x277449c83d91eaa 0x163e38a895288fb 0xc8223ec9dd08fa 0x195e7a6833105e2) (w 0x22b40ec8515072a 0x11f42c78f3b111a 0x8ac49c83d91742 0x2f7a23ec9dd136a)) (q (w 0x14b46b9458f870a 0x8ac25d858f115a 0x22b42968f488b1f 0xe2c60a82889743) (w 0x11d42af8593104e 0x39c429587530cae 0x2db46b2851516d2 0x3ae44eb80e11cda)))) (q (q (q (w 0x2e841c286fd0652 0x79c7a589df0da6 0xa2644689dd0976 0x3d8429688631159) (w 0x163c14489530ad6 0x24e41ec847d1356 0xa264ee89b50456 0xa2223ecb5d034d)) (q (w 0x34c49c82d5029a 0x27046088f548513 0x275c16c82650bfe 0x309c773886700ba) (w 0xc941ac8b0d03ee 0x13b41948d89173e 0x22b40e4808b11c6 0x2fbc23e42d59e6e))) (q (q (w 0x9a415e8b0d1c2a 0x22c305847d84ca 0xe5c002458f8456 0x323477b400583b2) (w 0xc0401c83db034e 0x2fbc19085c516ba 0x8ac4718e150652 0x7c41e846578c16)) (q (w 0x2d763078d8c90c7 0x279c21d8bcf0e65 0x1fc03987c89743 0x2f7e1fe8434979f) (w 0x18420e843d1b8d 0x8a41708cd704ce 0x342c192871f0e6a 0x2b3479b81130fba)))))) (q (q (q (q (q (w 0x18412a47dd8116 0x99419282bd0bce 0x1a9404586131cae 0x2f7a60acaa10d6e) (w 0x2f7e66b843d08fe 0x2b042d283e30869 0x270c52985a9135a 0x22bc4aa89b713c2)) (q (w 0x36e40c083cf01c2 0x1074030805f04ce 0x85c1148cd717be 0x1adc14087dd182a) (w 0x22c35086a50d6a 0x13b426986131542 0xa0614480d30976 0x11f23eec6e10b85))) (q (q (w 0x10d223ec22b159a 0x201c1f188231aa6 0x16a447086451582 0x35464d189af1352) (w 0x203445588e1114d 0x2c4c5bc87e30a5a 0x124c5434d538976 0x294421a88270fe6)) (q (w 0x2b0426c83e30fae 0x2d1c45885a90a5a 0x12ec6a88d53138a 0x22923ebc70b0e1a) (w 0x1f5c4dc89a1172a 0x384089831f038a 0x99c6dc8181059e 0xffc20e806100be)))) (q (q (q (w 0x85c1148cd717be 0x1ad423e8c150e1a 0x22c5e9869f0d4a 0x134c14086131542) (w 0xa2406984bb09da 0xc7e16c8c108503 0x1f5e49885fd1ca1 0x229607981d916cd)) (q (w 0x1cca543c6b71bd5 0x100c21d87930dd2 0x2db428685790e9a 0x7647388a0d16d2) (w 0x19da374c1410976 0x1c3449d4b67850a 0x32525cac0d30512 0x343636782f91a1a))) (q (q (w 0x301a510c3971441 0x28844aa4d51996a 0x1c144f0870d0e36 0x2e561448b950e1a) (w 0x9826a9c281111d 0x232c5868c6f0582 0x346a6c6cbf10652 0x3ac0f089cd029e)) (q (w 0x27362b484bb0a5a 0x69c59c82c11cf9 0x1abc17f83011196 0x273443683850646) (w 0x184c0708d8d0446 0x232e387887910e2 0x33c421e83fd13dd 0x104c2c582c11c26))))) (q (q (q (q (w 0x27be03b824b15b2 0x27bc4148f0d1539 0x2a76436838513d2 0x1c3c43c88cb14a6) (w 0x220c30984d30e16 0x135406548cb8dce 0x200434e85bb0d9a 0xbc44458ab11082)) (q (w 0xca4191870b042e 0x3844e6886d070a 0xe5c2d485690976 0xf9c0a38ba08197) (w 0x136426d89eb0a4a 0x294475587e11016 0x222c55888411086 0x12ec1cb80cb0e16))) (q (q (w 0x232c44285691106 0x32c38788788197 0x135637d88908197 0x21dc4408d530196) (w 0xa2414080d307b2 0x88c0d340cb972a 0x232e191832905fe 0x1dc79449cd8e6a)) (q (w 0x273418082dd0f92 0x31c4457832313d2 0x2ce607080f31dc6 0x114c678c21704c9) (w 0x352c5818401046e 0xe8c1cf85a90c8a 0x27644f788211386 0x1f2401f80770e32)))) (q (q (q (w 0x31c445789e9164a 0x2ce4518852d0a4a 0x203442389b712aa 0x1f8c3f2879d1002) (w 0x15a44f587e70fbe 0x24ec0a08a21135a 0x34c1ec84d30dce 0x32c5ca82890c26)) (q (w 0x12542008b8a9673 0x1ad43644d538ace 0x2ce43098db993c2 0x42c3e44b398512) (w 0x15ac7384dc7823a 0x1e54755843a9c2b 0x27bc1988f251346 0x15cc178870b007e))) (q (q (w 0x30b419188310af2 0xe5c1c289e9164a 0x24b44d08f530282 0x184c1ec84bb09a6) (w 0x2c0a728c0e10dce 0x24dc3988931033a 0xa94385803f13de 0x27a459289cd0ff6)) (q (w 0xf642698baf070a 0x38477186e70c26 0x39f60a08f4a833b 0x59c423880f033a) (w 0x39c07b8e510ad2 0x2c944f788309ca3 0x2d7a773c38513d2 0x14c4203804700a2))))))) (q (q (q (q (q (q (w 0x3b9c45181d91ad6 0x184c26989a30e16 0x11544014b5f8282 0xf9c3744ef387ca) (w 0x16a47798537114a 0xe5c37384bb16be 0x174c4d146e99342 0x20c477e86ed13de)) (q (w 0x2c9404482370d2a 0xcc46ad838513d2 0x287c4518861066a 0x7640f1879d1402) (w 0x13645b687db0fa2 0x30b42bc85730dd2 0x134c4968141072e 0x1b9c30983d90976))) (q (q (w 0x184c38589ee8dd3 0x1dc41ff8e2696bf 0xf8c2498c93085e 0x1fc426d859d08f6) (w 0x1f8c5008a51101a 0x1d143da47718fbe 0x200c3e8821d0c56 0x1dfc1f384db1582)) (q (w 0x14ac3b88e17160a 0x79c25d8e6d0ad2 0x2d7c4988ce30b52 0x2c943fd803f00ee) (w 0x294c44c838513d2 0xf6425d84d3125e 0x79c2b486e70c26 0x1ba42b481e71ce2)))) (q (q (q (w 0x189c744421d9ca2 0x21ac6498b411a36 0x1cac4e282df1aa6 0x2d7c1338b471e4a) (w 0x1f2c121803f00ee 0xe144f48b25139a 0x3cc07380f71162 0x26e425d84d301c2)) (q (w 0x79c30986fb11d6 0x26bc0a081e71c2a 0x1bec1ec821d127a 0x3864200843a843b) (w 0x252c32288e11d56 0x1f7c01f8b5f1e4a 0x25444f589491df6 0x8a438581410e1e))) (q (q (w 0x211c4078329033a 0x39c07b81670fda 0x12ec26980e101e6 0x6762b486fb07b2) (w 0x1f1a315c70f1245 0x252c4f48b2513de 0x1fb4387870b1136 0x184c37d84d30a5a)) (q (w 0x2a645b384528dd3 0x1b3c11c84010c4a 0x2ecc58188e11902 0x25244a885a90c8a) (w 0x1ba438787ed0e16 0x148c296852b0a4a 0x203441388471462 0x1f7c3f187e51002))))) (q (q (q (q (w 0x674315814113d6 0x28a451a83d90ad2 0x32c59c86fb043a 0xa2414080d3172a) (w 0x170c1f7829e8197 0x1a8475c85c5033b 0x8ac3098aa10e2e 0x192411c85d6843b)) (q (w 0xc943528aa0853f 0x22443446498456 0x5047a58db88dd3 0x184c44789ad1276) (w 0x1dc3e44771843a 0x22bc5ab89e9164a 0x14b4473895518e2 0x2d5c0f286e89007))) (q (q (w 0x15a447389551a36 0x21aa374c1410976 0x194044837d03ca 0xdf6475895716ae) (w 0x1ba41be870712a9 0x26b4401893b0282 0x19240708771111e 0xa0406984bb043a)) (q (w 0x220210ec0cb0512 0x384786887914a6 0x20a473a892706f6 0x251a1bec22b1122) (w 0xd641bd88a3000a 0x249c19080e10216 0x26bc41881410602 0xf6a002c22b125a)))) (q (q (q (w 0x19267718d3d124e 0x1ba63fd810b1131 0x3d2c3e5810b1161 0xfaa374c6e90282) (w 0x6a426f8091011e 0x1fcc09f876114a2 0x15a45b58d1b0ffa 0xf6425d893d10ae)) (q (w 0xd646ba852d03ce 0x49c06483010642 0x134c374819b0a5a 0x1f1a047c0e10976) (w 0x1c3c3f6889b164a 0xdec75640918a5a 0x6a649187fb024f 0x1fb44268b251065))) (q (q (w 0x1f2a1f5c1db03ca 0x346c2b48957024e 0x2440d4814107d6 0xdf40028649011e) (w 0x1dc04180890e1a 0x8ac10e847d0df6 0x12ec30980cb0b5e 0x246140828901a6)) (q (w 0x247a093c56b1ebd 0x247438681a98122 0x22a4558421d8122 0x1c3c48d890f072e) (w 0x15a45e9870b122a 0x243448e86fb1242 0x87448981a901a6 0x3d2c48740918122)))))) (q (q (q (q (q (w 0xcd2069c90d0282 0x127443341a980a2 0xa0616983c2843b 0x5b2144c21f0e79) (w 0xb4c79843eb839e 0x357c7a88f3c8ec3 0x38407f88af03de 0x13b45db8ad48ee3)) (q (w 0xffc4c247c793c2 0x22c6c4857b0bce 0x4bc3f489c30c26 0x12ec269893b0f8e) (w 0x1f1e4f08a2113c2 0x2edc21883ff09dd 0x136c1f186130116 0x1e1c3c78a010fb2))) (q (q (w 0x12ec27687710626 0x1fb6510893a8ee3 0x2443e386950ee2 0x4145e7477193c2) (w 0x1f1e0f781811e7a 0x357c3e38f510fd9 0x2443b8883b03de 0x11fc20e477193c2)) (q (w 0x3a1a3e3c431086a 0x24407c84ed176e 0x1c5c4ec8771111e 0x162a3b8c9dd0e0a) (w 0x10046a548038c86 0x17c3e448338af2 0x9a434385c89077 0x1814041822d07ee)))) (q (q (q (w 0x22a650b831290d7 0x1f2248fc6091515 0x247c3f649859abe 0x1dc44ee870513c2) (w 0xfdc70287c68ee3 0x182c44e8155045a 0x3cd445647ed8116 0x171248fc0e101fe)) (q (w 0x15ac5d14a358d42 0x2c160f48b4095ab 0x294a59ccbc907b9 0x2a344ee4b4181fe) (w 0x27846128f4a972b 0x2e5449d8771135a 0xffc24e8b8a9747 0x7ac66b856b10d2))) (q (q (w 0x13b45cf8c0f038a 0x2f260458613025e 0x3442f381111075 0x2f2604586131792) (w 0xbcc5968abf14f1 0x22bc2698bc894f3 0x12ec048893b14f2 0x12746128b8c957f)) (q (w 0x179c43481c507fe 0x22c0bf8e650302 0x29e44578abf0c26 0x2e5449d8ba3168a) (w 0x26b404884bb09a6 0x3a1a53cc9dd0ee2 0x2d1607c8abf8ad6 0x26b453c888f0122))))) (q (q (q (q (w 0xaf412a4a798ee2 0x27747058a7884ab 0x29e61ca8e40857b 0xaf449d8b8d8ad6) (w 0xaf60488771135a 0x19ea3b8c5f51c09 0x2a625cac493059e 0x28ac4ee4ba38c96)) (q (w 0x17fc73f4c71857a 0x25c2640c249113a 0xaf44aa4d5b860a 0x5446af8ee09b73) (w 0x2ac270ac1ed0656 0x2f245ee89c3074a 0x2cb44578e151276 0x1f7c3f28a51108e))) (q (q (w 0x12ec269812f13d6 0x36e438c89d90122 0x29342b4888f13ba 0x22ba5e4cc71057a) (w 0x2f2470781ed1c3e 0x12ec526888f0ad2 0x36e463882bd0122 0x79424e859e9793)) (q (w 0x16bc797826897bb 0x2c3c17481f1018e 0x94249849510d2 0x5ac2ce8b3700ca) (w 0x136c3098bbd03a2 0x1d5c52887f1115e 0x2804296852b0a4a 0x27ac51887e70fbe)))) (q (q (q (w 0xc2425d84ed025e 0x27644b980f902ca 0x1c645e48a4d0ad2 0xaf404889dd1b72) (w 0x211c6094b3798e2 0x38563f187e5101a 0x2cb429681db165d 0x270c70a8eb6965f)) (q (w 0x15a44ec8b370fd2 0x36e438c8bc9149a 0x2cde15e8c7113ba 0xccc30982e919fd) (w 0x1f9c0f2879d10d2 0xbcc0a089eb1ce2 0x29342b48b371276 0x2446dc8bc901f2))) (q (q (w 0xaf64ee8c71057a 0x2cde53e83c71841 0x38123bcc7790b2d 0xe545034bc9842e) (w 0x8441304c21839e 0x85c18b4c71841e 0x36e60e88cf699ff 0x385e20184011ce5)) (q (w 0x25ae0bc8d5b12d5 0x277a401c3ff1005 0x2e5c49c4e27972e 0x17fc5e484529c83) (w 0x1a44366864b0c9a 0x2eb41d086f11382 0x1f9440088471562 0xe742bd896f0fbe)))))))))) (q (q (q (q (q (w 0x219c1b1831e9793 0x7bc0fb89c1115a 0x4bc7078bcb038a 0x2442bd8bc913d6) (w 0xc7e4eb86e70116 0xc7c5e4ca211271 0xaf438a871112a6 0x11cc15c8c7e863f)) (q (w 0x1d9c42381c10de2 0x27ac22787e70fca 0x15a425d8a651e02 0xae61ce81d71036) (w 0x25c45568e531a81 0x4bc0bf8111020a 0xc2400183610572 0x22b42d7808b12de))) (q (q (w 0x184404889ab1682 0xc7c37383b70e42 0xabc3b64c7f9792 0x2c0c4198e190806) (w 0x191475588e11562 0x20343ef84bb0b52 0x27ac3f288470fc6 0x92459b8c808edb)) (q (w 0x4bc3b689c10d8a 0x275c2b488e312de 0x320619582bd0e26 0x2b0426c83e71d99) (w 0x97c420821714a2 0x91c1c583c71562 0x185c4f38145155a 0x16a470a876d12e2)))) (q (q (q (w 0x328c4e080e1020a 0x7b46408bcb02f2 0x12ec1958e1f115a 0x1b9c045896f0122) (w 0x275c18f89ab0ad2 0xaf463f89530e26 0x114c2ff8cf08c2f 0x19344e08691046e)) (q (w 0x1bbc56883370c96 0xe9462183a11562 0x1f943ce8801108e 0x4bc4f587e70fbe) (w 0xbcc2b4808b12de 0x86c2294ac18122 0x1dfc367829f0ef6 0x1494400869d101a))) (q (q (w 0x20cc3ef87e30a56 0x15a425d89eb1462 0x320632285a905e6 0x202c62d86cd1741) (w 0x1e44755869d0fc2 0x2ac442488411086 0x16a417985690976 0x19ea5d0cc81028e)) (q (w 0x201c4338823093a 0xf4460382cf05d2 0x32045d0838b065a 0x25c42f189c10c8a) (w 0xc241bf8179020a 0x16bc4b782bd0122 0x7b465180e11582 0x24e45608e1f115a))))) (q (q (w 0x254c38989d70c2e 0xc7c4d5856918fe 0xc7e15e80910976 0x185e27687ed1791) (w 0x1fb61ff83e31481 0x169421984350af6 0x254c30b891f1c1e 0x182c04584bb0e2a)) (w 0x22747a589388b4b 0x1b9c4a9872110d6 0x30bc12f1356 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,572010483352567861),(2,2832539044022408218459380420594538017045798937),(3,207993875794555023565875363844),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,124521868339641412000743429),(36,1108016365720871127),(53,2150086464202991532840833551220740),(54,720660063086321799),(61,8560081976655388745861),(62,959381083127947397),(71,1557151674623382263278168125379827162150302073650787393561),(72,6235476935654773530676),(78,544759511306622050728527675525),(79,41209739403926426035159384992174759958),(80,1067465272343003277),(84,74356059200793093166407842),(86,4422080338314117699579800034803847),(90,9076766473646994022553),(101,564555368042947902978929631284),(105,3894673308481768392367968931446809),(108,75564874335441879278215315),(109,8265100717857529208985),(111,8080475631340185878675),(119,14942159953224739758086),(129,7261894951168312449307894763348000),(147,3579082729299630039062),(148,954862087519273109),(150,139653010940118),(153,1396149973036507155),(179,8701468188776658409987367395074069),(188,6235720159176139391109),(189,492749102924242514252317917318),(200,1031424932129874068),(204,1013430876867518624),(206,623994323909329235073576706212),(209,11806335077677747380245),(211,102266259734690),(212,11437301115362016935943),(215,26297162157928485549711380),(258,959366238378991749),(259,1441221704109490208),(260,152464114477142015958780054190553332850734),(261,7748752081750438496603893685411872),(262,38387564200851427920691238),(270,1116971880009179217),(272,1315106069726666756),(280,810742502202318980),(281,8412530547011919970436),(282,1026919682631049348),(286,1324087980348203014),(287,17614339990118186069326309215617474566),(294,8781695141208258961583),(296,105014636109975),(297,69521167673649411661299865),(298,1035927981732978822),(302,85771571437601),(310,968374537145360519),(312,824258248953766021),(313,32038895677780574146494492),(318,9298023808193663434908),(320,11806425149670294937632),(324,250089580634885929502739955717),(328,8892402627796626940069),(335,108203030288100962167349295),(336,2398346975799809384470),(340,886458763716739078921877053478),(346,1396146124410445839),(347,13208337187768711503919),(348,2576128492271751886425419048910870),(349,128452426897000134244352014),(350,9297920179767735935061),(362,42041865961407397902344894249735741505),(387,9335160511064274591891),(391,1866130252360779871084523250941964),(399,5030456051684991274364864266166357),(413,104465886920854),(417,2892057),(426,1116993325049913444),(439,869298643609600157),(442,1139514621251829917),(443,279803768798001342641057480721),(446,23204159848631568105307119103091892014353083965464),(448,1824030971037630470),(452,9408969986663605567636),(464,210015244501051),(468,869299743725289634),(469,6494042136800291659911),(470,1121496923871625316),(471,1148522920622260386),(477,240188780329896536974230421536),(485,13577312602188096593959),(492,1491011),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(500,1459212463857246212),(501,1261043631469543444),(510,1026937276964839556),(514,1468220762757849094),(515,262474119257666047147430658054),(523,999917328669024391),(526,1035945575865442438),(541,15053020595190753755202),(543,923326993851793540),(545,932334193106534532),(547,986377388634980484),(548,14093884491595489370191),(549,119860593524899),(553,3969686470582679748221268326546125840978395172),(561,887303695062114436),(567,1585320401323024416),(573,886471457437845056170932953120),(574,9335097462316812542088),(592,277330608654923736974124138512),(606,262468981064678267941168398340),(607,15384967400829514850324),(615,15237433991081509568534),(616,981902380739747986),(618,1139547605123973144),(628,1022438075987951764),(640,122060220711062),(643,123709488226454),(644,9408839397120100843670),(650,6308091860250353609142682482032660),(667,262472305979671133941301526556),(698,1540281106178916377),(708,1008928926910300366),(709,1071984270166769830),(711,9335083925128846000281),(722,42041865971324216400594143476204609589),(726,15436906723),(739,1130533264211607716),(749,136904701436071),(753,1040456870329131143),(755,8560316187477793742984),(779,41210713095786800567425598822896296021),(780,1603340298196131876),(782,9408663730893022838934),(783,11437733496661043765301),(784,314473646016451012195346997273),(785,1035945575865442455),(789,1139547607136731190),(790,32946918338680239438708780),(793,1085493417432424617),(798,1080994217999302828),(799,1400689310483333182),(800,1135037413527748780),(804,8449424030210194456708),(811,9335169519911320330409),(814,74357830281905344559308966),(817,1144046262788341966),(818,1144046262788341934),(819,1144046262788145326),(820,1144045712428351662),(830,111225344855152483302244369),(846,1878068121400131634),(872,8377615646859404097766704512614444),(877,99516809379987),(884,2832442395853313397648931940271761754373193753),(914,1751936540138848260),(915,2810165),(916,1769950938648330244),(917,1787965337157812228),(918,103366375415972),(919,1751958533056086060),(920,1823994134176776196),(921,1842008532686258180),(922,851279847053607069),(923,1769972931565568044),(924,97020982920441166886633492),(925,12655038443398636167190),(926,25692699239113973116993556),(927,11843318661460032880688),(928,15237582613719651172374),(929,2435051291319650533380),(930,14905541226988472623148),(931,1441187619047702557),(932,3481873),(933,12987079838376621506589),(936,3449113),(938,3514649),(939,3547417),(941,1860056471401291838),(942,3350811),(943,1866192158128120523177374324523020),(944,111225861386506744799698991),(945,3383583),(946,3514655),(947,3547423),(950,1416251145350923403468095583448615952241311766),(952,8523427186985137373320),(953,14352044320389790793794),(954,14499618272979467206722),(955,1783483730447679532),(956,58492969205788484080612352138458841094),(957,1819512527466643500),(958,1842030525603495980),(959,14942340130748496445506),(962,11252991316006586122306),(964,1589803657367797780),(965,1396163717401862163),(968,3547445),(969,3383607),(971,3137847),(974,3547447),(976,11363649248705133256724),(977,3350845),(978,115465033918161135642271766),(984,3547457),(985,3219805),(986,4605276765716465124106420426129301742576713772),(987,3252549),(989,3252551),(990,3318087),(991,30830486412040401280090116),(992,92368775725188),(993,954843394345042004),(994,14610298737421724516418),(995,8560325195776425787526),(996,138548264091780),(997,1143994578694602878),(998,127008492937426),(1001,29319587432472643843104788),(1002,7932924198398115102855),(1003,1121496374115614774),(1004,3514709),(1006,9335097462319832604836),(1008,3449175),(1010,3514711),(1012,136904701305001),(1013,1080944183911415920),(1014,60151327966379042438529044),(1015,981902380337037398),(1018,1107989974220185750),(1020,3514721),(1021,819735405523927094),(1024,3416421),(1025,1044962118283944007),(1027,3383655),(1029,3449191),(1030,3481959),(1036,1108007568553975958),(1037,4685909893919564873760),(1038,172882053839387668386208036979474164097087),(1039,1035947774888738918),(1040,285874654246201747948771095031146506943484295058210822),(1043,3481969),(1044,684627416702812184),(1045,1661881595122647120),(1047,1391648023146627120),(1048,1008886589873487968),(1049,314470019275912684101796749334),(1050,1139534415078768788),(1051,1085494518890045575),(1052,9335065928322052685958),(1053,1135016517638963332),(1054,3137845),(1055,51177427936563469212387987540404125700),(1063,1080994217999302833),(1064,1085493419378909320),(1069,8412530547011919970441),(1073,7121298999746992775313),(1079,15643410993787695775806),(1085,136354073264332),(1092,19647332235249081842434080),(1097,116010624778388),(1098,7268841412844082880644),(1102,1116993323170717828),(1106,26297272829391227653955609),(1108,846844077627690166491336065044),(1113,127008022667411),(1115,1139534415213011092),(1117,13245334269153927553118),(1118,1396163717603188786),(1119,125359158239381),(1121,1121518367436087446),(1122,8560329705973257527465),(1123,1950141655940522034),(1124,115767265224433358701256726),(1125,6936791018916199809172),(1127,9408924972110828724393),(1129,4686022490505305563183),(1131,1085494515534733448),(1132,125908511531156),(1133,623994626029937016361509421204),(1134,11474446838077608960055),(1136,13208440776058035019846),(1138,117110136438931),(1140,968382783818088601),(1146,16644120592),(1153,959372834039341206),(1164,38387453493357689371549721),(1170,10551960984264655446030),(1171,1031423831812767891),(1178,1720444884026638401),(1184,9408663734191759048854),(1191,2292182188181463838263381710028846),(1197,1085491218543353992),(1199,9297983256004196859958),(1200,67),(1201,8855473082259450224692),(1202,1139534415078768836),(1203,16712122473),(1204,139650191073343),(1205,5030609565318356078354382596522118),(1206,1396163717603188789),(1208,136349240836228),(1210,9187523500931043066009),(1212,824258248953725061),(1218,76168562355880814145847430),(1227,103367843486942513972305945),(1235,1720444884026400827),(1246,15089828501747556081668),(1252,18777495616067495222851165422361100332),(1254,6678505073937625620628),(1256,7748766872050630666602952947974206),(1258,1031445275242373253),(1265,1441187618913443872),(1266,1441187618913443869),(1267,12618036870511105556559),(1268,846776247090651269),(1269,1540282755446382614),(1270,1720444882952806462),(1271,5152326320672602230562373967601796),(1272,279807698323500494243930701892),(1273,1265563178176659478),(1274,28412966809682178847457288),(1275,108313439240333),(1276,1540284404713701401),(1277,11363577188362718978073),(1278,11363577188362450542617),(1279,140202162667727),(1280,3383639),(1281,1265545583842869270),(1282,18740379584583234373206036),(1283,25691961310803128658108438),(1284,7564052382712138514580),(1285,74357719601440899416244374),(1286,10330568524683647590420),(1287,14093884496544566927422),(1288,1265563178176757782),(1289,1396183508611162134),(1290,13023973324872827199510),(1291,1540282755446104086),(1292,138003474981012),(1293,1396149973036736534),(1294,1396163717401862197),(1295,3383679),(1296,572004987136647223),(1297,84627943612266493228793864),(1298,117112082432133),(1299,117112082702469),(1300,139104931807296),(1301,16710893632),(1302,990909030104211609),(1303,12080382004),(1304,3468402264857574031380),(1305,17114800192),(1306,1112516666678870180),(1307,16711139392),(1308,1724930340168548374),(1309,9335097462319832473769),(1310,38387896273767753061204000),(1311,314473646385412920766806753312),(1313,15348127970173423058976),(1314,1855536379099480096),(1315,1445708813008764960),(1316,7932847631706153353351),(1317,139104864944192),(1318,1032256),(1319,2109625644049759195788039638269977),(1320,3416405),(1321,38386973832974677137661972),(1322,1062975421309026473),(1323,175926222905361),(1324,1589840494832894014),(1325,3137895),(1326,9076843046387410722982),(1327,1445708812874547232),(1328,14130642861308592652320),(1329,127008023134358),(1330,38386973832971928358617110),(1331,1387199404939059250),(1332,120960574963917),(1333,29319919473864323226796064),(1334,122060220317831),(1335,14093884496543291547703),(1336,3137857),(1337,38386973832963681350451225),(1338,38387453479834795660148768),(1339,38387896273750158727315488),(1340,3468379745758583644213),(1341,135802303979668),(1342,869296994543542434),(1343,120960574922900),(1344,945894395036670579235120537694),(1345,11363577185613537116185),(1346,136905372467264),(1347,16711999657),(1348,136905774579798),(1349,16712007863),(1350,16711606441),(1351,1116976830227316788),(1352,210469454010749894714980565017),(1353,1134991228736798772),(1354,9371635122109512581172),(1355,8855126288044705611828),(1356,262470492037476332793191841836),(1357,959366237774938265),(1358,2832539045850259093272799274180083002089111576),(1359,117110606307475),(1360,16712122537),(1361,968383332164452484),(1362,7748722306208515335563014614532116),(1363,16712007895),(1364,120960709206164),(1365,1148522370866495638),(1366,855784545856987271),(1367,1107989974219931795),(1368,14093884491596093440062),(1369,1139527817807241364),(1370,103366375415956),(1371,127557107761288),(1372,105015844151461),(1373,3416373),(1374,1265544484197122068),(1375,3579060210200840708116),(1377,990909029164490899),(1378,117111746961555),(1379,1139511323186667668),(1380,132502493905041),(1381,8892375584755768656008),(1382,127554691555464),(1383,1031448024155627655),(1384,1720444883154198590),(1385,116010759012502),(1386,1585320401323089985),(1387,1531270607113969684),(1388,127005405552775),(1389,42374010718411283269738077724578283656),(1390,42374010718423070628583765729854226568),(1391,9224371956933029240979),(1392,968374537145335958),(1393,115465033918152339079282710),(1394,87971467567237),(1395,1085473624411127944),(1396,38385793119740276106379296),(1397,117111746961556),(1398,1445688469291941908),(1399,720660063086346385),(1400,106389051217826614903808017),(1401,87971199107217),(1402,66498779207020608142491780),(1403,720662262310830213),(1404,8301994206003068993669),(1405,1044961022799683748),(1406,1387154318989631508),(1407,13208422760010325221414),(1408,1441221706257014832),(1409,945894393560867997995703713830),(1410,34156139369260889183625233),(1411,572017632325673008),(1412,76171182117838041390874820),(1413,76171182140357687318487176),(1414,1139514621721690274),(1415,262473514794756239832709087236),(1416,100617461989524),(1417,12618144956902162448454),(1418,1589821251701588036),(1419,9335097462319832735940),(1420,11806767423241975103520),(1421,11806488200064608370720),(1422,886458763938104537795170590758),(1423,1396149973036736550),(1424,38387896215219308503482400),(1425,26297162157928486757777430),(1426,103366241001619),(1427,122105418783589787358388268),(1428,1139511323186667653),(1429,11437553318590417379366),(1430,12544222866021097578525),(1431,29319919496391666742566937),(1432,19647332235247982129479712),(1433,19647332235247982129446932),(1434,1544788004811014176),(1435,74356059173768196061970594),(1436,74356280534697629862477956),(1437,869298644079460514),(1438,65893984233300869403254917),(1439,3023201),(1440,38386973832974677137858589),(1441,136904499511396),(1442,3579060210200840937497),(1443,16711139440),(1444,8855139778500810186773),(1445,3468280650073100206105),(1446,99517749108884),(1447,11363577184513824161817),(1448,4685909890619016650777),(1449,38385793097219529056239648),(1450,15237582613718174720022),(1451,8449478080004202184840),(1452,66497856775238581375606917),(1453,1265547233580154912),(1454,9187564012436163166344),(1455,5152358512251558383811695337332868),(1456,864776896871931929),(1457,1720444882952634419),(1458,13208364209916567248966),(1459,111225344864161882049978405),(1460,26297272838392927807021076),(1461,106390158035979087915786269),(1462,27808430166941764950343700),(1463,1031445275242807444),(1464,19647258394216945212899336),(1465,1445673074249875476),(1466,19647332181193240051105812),(1467,1396151622304055321),(1468,38386973855493775927328800),(1469,12618144956902162473030),(1470,106389641590200916993515552),(1471,139652338819167),(1472,8560320698775009263749),(1473,10330415389651463372805),(1474,1585320400987488321),(1475,1873533183275270176),(1476,18135842874288826065534996),(1477,29319919505397767626555414),(1478,3579060210200840953909),(1479,15238406774100727439415),(1480,1144031964371361887),(1481,9224480046622218576019),(1482,13577744987886713684072),(1483,69824827531319),(1484,1396151622304178214),(1485,96718235024267886302036000),(1486,87971199090833),(1487,92919471218836),(1488,95043005503199350957757562276294054639478736142376980),(1489,21103786620225480697436294949256937516),(1490,76169411045732989051043988),(1491,19647258394216945212899348),(1492,118211795779732),(1493,74961960866556814138286129),(1494,1720444884831887425),(1495,6715317487940734992405),(1496,7822122132367738052740),(1497,14093884496544566927454),(1498,74961075454363176883257360),(1499,139654889914463),(1500,139650863194285),(1501,1121523316177813670),(1502,117657945956485),(1503,9076811512392852299974),(1504,127008694296791),(1505,1108003719121903763),(1506,118210789040275),(1507,1117010917370028164),(1508,9150404785516946563137),(1509,9372026980360896454806),(1510,314470321470415540720478142508),(1511,1135000025098764425),(1512,1585320401323089945),(1513,2040039),(1514,91819959591047),(1515,13171484235866900856880),(1516,108203546882508916916019270),(1517,87971199107205),(1518,12987016787981905371153),(1519,8560316187478397616260),(1520,7822243731756700311687),(1521,1724930340168572950),(1522,103366240837765),(1523,8855473099851636269140),(1524,9076843046387410083975),(1525,959382182505652377),(1526,8560320698771720708229),(1527,124807187701924),(1528,124806717800596),(1529,968391031027835033),(1530,9408911461862038323366),(1531,1013430327111630998),(1532,1148541614467629206),(1533,1040432131183132807),(1534,1144019871287713966),(1535,136905708314793),(1536,1107986125795221654),(1537,2576145825245948775514051426254880),(1538,76473819180408546650243222),(1539,13208364209916567396390),(1540,1040435979809628310),(1541,76775866208404963610247316),(1542,1044962121102721159),(1543,117659959222405),(1544,314470925933311831188466696224),(1545,7748766888976957276835357435682910),(1546,616563056158076652664898486425),(1547,1107986125593821247),(1548,8560320698774741164228),(1549,824251101322878992),(1550,1585320401457250329),(1551,1121500773102297223),(1552,3136239256746529595414),(1553,959382179284066437),(1554,138550679625751),(1555,963869838073323654),(1556,8560158537849188262024),(1557,1396163717603188774),(1558,38386863152510234679238678),(1559,5172638446277990141194655717916862),(1560,103366241173637),(1561,1747442840008957956),(1562,14647012062339038109700),(1563,869298093987987519),(1564,123314603042287727034376258),(1565,111225344864159682825683021),(1566,1130538760830238870),(1567,1585320401255964704),(1568,76473302878739515617616004),(1569,1720444884026662967),(1570,12987079838376621940768),(1571,1261054627055607827),(1572,314466089898014508338383159316),(1573,9408956492909435797708),(1574,27808430076882417256439828),(1575,32038784983802034472189980),(1576,936862535100989575),(1577,990909030104211613),(1578,139102516822221),(1579,9408979024651468054709),(1580,990909030104211589),(1581,11363649242107861958661),(1582,38386973864499874327928857),(1583,886440029462144621684131168357),(1584,7674638256169058181253),(1585,7637744768020833730696),(1586,7859128224801036189853),(1587,12987016787981436035104),(1588,1396185707164639257),(1589,14130629332913497522198),(1590,6896281739058667973788143892611076),(1591,1139542110049312935),(1592,127555161366691),(1593,1139516820879220884),(1594,13134568226422474448964),(1595,214020291254243630300654520572190951057104303491694596),(1596,9334921796642577686697),(1597,17614157431096058850378155918396276740),(1598,210015244607582),(1601,131957302001805),(1602,1148550411634622679),(1603,115465402853049207104331808),(1604,990910129817165981),(1605,887312492832915590),(1606,136349240860804),(1607,127008023158934),(1608,118207567093831),(1609,123314344747336099095494722),(1610,1720444884026376251),(1611,122060220457095),(1612,8043748802220791185540),(1613,127556637491281),(1614,9150584977888808198276),(1615,118211594346631),(1616,9408956502805040504967),(1617,761196308224721044),(1618,1139547059999326365),(1619,1139540462862303419),(1620,1950076232515371016),(1621,1860056473280430142),(1622,1044962121573073032),(1623,1085494518219407496),(1624,136355616866513),(1625,74357129229057802105979026),(1626,2941239),(1627,1616826354777866278),(1628,122408425186410819356295234),(1629,119688342092277903713206338),(1630,9224480048822248685746),(1631,38387453493361538668937248),(1632,11474018942780788867080),(1633,29319587351400703724855321),(1634,12617949347),(1635,29319919473846178935898120),(1636,609136625549340423124380074134),(1637,1080983771162443888),(1638,19647332235249081641074710),(1639,7859209291242790887558),(1640,118211795656837),(1641,127008492937366),(1642,1044949476047986823),(1643,8560316187477793636484),(1644,1945608371512672288),(1645,373896278838049340145084588064),(1646,1085495066833854599),(1647,127557309087877),(1648,959382182505652371),(1649,29319919527918515347783700),(1650,112713230590085),(1651,122060220588167),(1652,8523395679379461947524),(1653,68916594074382001775976583),(1654,123709689569415),(1655,257522057164172478927826354196),(1657,1396151622304153625),(1658,1468220762757849127),(1659,28412966877236173258014740),(1660,11437445232199360462895),(1661,1044928031409709095),(1662,1585320400517718048),(1663,11363937476332505939988),(1664,1085469776657326242),(1665,140202431144134),(1666,12544240884268098854917),(1667,981902380739747991),(1668,8117526753722108256404),(1669,846776247694631065),(1670,38387453497858540018556983),(1671,99516540985477),(1672,1139534415078654100),(1673,1927610466885681214),(1674,15680241429891131244592),(1675,968374535937269908),(1676,136905171460325),(1677,29319919527919614859411478),(1678,9076622340863711936647),(1679,1540298698834763798),(1680,29319919505398867809271830),(1681,968366289130283062),(1682,13135149190774271000644),(1683,29319919505400513654079508),(1684,1144046262788169905),(1685,12617996332616565071891),(1686,7785255666367503343748),(1687,16712122597),(1688,14093884491596093464641),(1689,119989097627488584571437060),(1690,7637744759774295195784),(1691,1049447026616762533),(1692,87971199090823),(1693,37178048044889095121666070),(1694,1031432078955454612),(1695,756691059329900678),(1697,12655038453846748414014),(1698,1108003720128938134),(1699,959366237707739270),(1700,122060220211335),(1701,272378244514564324466885181462),(1702,125908847091925),(1703,125908847075538),(1704,11474370266987869544486),(1705,34155954870289456265691158),(1706,708130115659372115452030590998),(1707,13134590746619634556964),(1708,29319919527921814218211350),(1709,1116993324915409028),(1710,120960574963845),(1711,761196308493181061),(1712,16711868585),(1713,10330415389651731947542),(1714,10330613566177009647636),(1715,959366238378950809),(1716,1441187618577842208),(1717,26297272838392927807053849),(1718,12544222866020157857817),(1719,103670074941846170930438166),(1720,1585329197751713809),(1721,3579082729299630071830),(1722,3579082729299630284829),(1723,120960574529669),(1724,1013431976714305681),(1725,9076870068535266394319),(1726,1148545463832297679),(1727,1031427680908943508),(1728,1071984270166999255),(1729,11363577188362316300317),(1730,1040449725517054102),(1731,70126147164355531113824388),(1732,92919001432212),(1733,125908377288852),(1734,5132066193989657485290552578818196),(1735,62871263855893024783581320),(1736,1544768760739938326),(1737,9371914347487110922366),(1738,1108003719927685270),(1739,954862087519248519),(1740,38386973864503722820165657),(1741,1544801748974714930),(1742,117112082899092),(1743,108312164221061),(1744,1585320401457348633),(1745,1950128461331210265),(1746,1013427027905642644),(1747,1108007568553951367),(1748,1080994217999245484),(1749,1441205211435089968),(1750,1441205211435032624),(1751,1121518367436087431),(1752,2547999),(1753,107598567378292548068548676),(1754,9335137996365948010660),(1755,1108003719927357575),(1756,29319919505400513385644052),(1757,9335011875781950513300),(1758,139102651064525),(1759,12987016787982039588881),(1760,1139527817807241369),(1761,1139528917520195737),(1762,1085495067438252168),(1763,1135006622436991110),(1764,138003609215111),(1765,28412044404934395033763862),(1766,11806208975238779346969),(1767,1013431976714674336),(1768,968374535467376775),(1769,1441221704109490201),(1770,1441187618913443865),(1771,1950106471769759794),(1772,125908847075476),(1773,968373436022988947),(1774,120960574455955),(1775,125908376780947),(1776,1071984270166909094),(1777,1144037465621381325),(1778,11437553318590417354774),(1779,11437553318590417379350),(1780,93696436884977388666396697),(1781,136905708331177),(1782,62871706577752443885592712),(1783,1085493418707820751),(1784,1044962121103302792),(1785,11806353092076257116189),(1786,1004416529646256264),(1787,7933032305682778628231),(1788,66498779337645340180627590),(1789,990910129817165977),(1790,1108007568822427798),(1791,1062977070777917636),(1792,70126147096801536703266948),(1793,1085495068646211720),(1794,8560329682331811217544),(1795,125908376821907),(1796,87971199107207),(1797,16711983287),(1798,968373436425642131),(1799,92919471218838),(1800,981901280825409620),(1801,1144046262788145329),(1803,2150190460839210870385628521054212),(1804,1720444884026613847),(1805,1040435979809603750),(1806,1013416029299310728),(1807,3579091735399373381661),(1808,1148550411634393254),(1809,2576128490155799620174094440783916),(1810,14093884496544365289527),(1811,1144050650633117751),(1812,1040457421293019305),(1813,76473265944715673285705885),(1814,7859069666459330330756),(1815,42041622560114869826175201392704331926),(1816,15237433991081979469849),(1817,14094852773213029195801),(1818,999917328065290393),(1819,123709354033357),(1820,1468229559052197894),(1821,115465033918153988346724374),(1822,945889557857517472536567668758),(1823,1400671166997897238),(1824,1116992771669549141),(1825,871543943833138935718927015968),(1826,1261043631469543432),(1827,1261055728781828104),(1828,1585320401457225760),(1829,9150292209824074612868),(1830,8560113505701406646407),(1831,1121532109115932726),(1834,1116979029519540358),(1835,1121493075581239449),(1836,8276094660117651752209828521984032),(1837,30830043577577798159613956),(1838,12876304794493026664514),(1839,2150165702038314504837535380291612),(1840,1724914395572043808),(1841,631424986976139917556459077794),(1843,32038674285319895036256262),(1844,14093884489945752133694),(1845,314466089824205014045408100372),(1846,29319808824936074953621524),(1847,14093884489946423287870),(1848,28412966877248818111520788),(1849,262470492037476332790507159556),(1851,122060220588179),(1852,995408230879887496),(1853,959382183109771397),(1854,38386973832974677137874969),(1856,1071983716921057446),(1857,968389931113570457),(1858,3468379745756368805908),(1859,3468379745758583398420),(1860,119687567288493311217205314),(1861,1085491218409136281),(1862,120960574496901),(1863,11437373172956055117849),(1864,63476925073653995207123740383540322310),(1865,135802303979653),(1866,87971199082632),(1867,16711983319),(1868,959354691828908165),(1869,959350843336884357),(1870,968391028141875336),(1871,7342691439533838475398),(1872,435579043897361968613270922097335309008913),(1873,120960709206149),(1874,1139534415213011077),(1875,1441221704109391897),(1876,9076798001592157913238),(1879,3468379745758583627801),(1880,15089914069593136472110),(1881,4685981958111477899312),(1882,11806353092076257017881),(1884,135802303979684),(1885,1035945575865442471),(1886,1860022383923339302),(1887,74772227088453),(1888,959370086871089305),(1889,119989023840511190087385094),(1890,3579060210201981788189),(1891,30225949706249592599814150),(1892,1085494518890414276),(1893,1139511323186667673),(1895,74357498236005667501957255),(1896,9076667379610442629270),(1897,8276168942867201469388755357417534),(1898,14093884491595489198127),(1899,1720444882952626235),(1900,9408695262138332397718),(1901,1139543212245418148),(1902,1783483730917580844),(1903,6896266878942124250284575321800708),(1904,9297848146915528572982),(1905,12148039828),(1906,119860593524904),(1907,2832539045850259093272799717041558957778509920),(1908,59243416400319521383055493),(1909,14905446628856040955950),(1910,1013402835428253844),(1911,8264952076524132671509),(1912,1085491218543354009),(1914,13134550211474074664996),(1916,8855247886883912065045),(1919,1031427681043259561),(1920,3579082729299630366742),(1921,7139883598125530781495834702495808),(1922,9334809190150695190556),(1923,6715263423305535332406),(1924,846777347407716521),(1925,12987016787982039916561),(1926,6678405983748827086872),(1927,1932095923027591238),(1928,56494218272293881969218881507607855110),(1929,554659404806723919120503537800),(1930,11363649248705133297709),(1931,9408861899173171347606),(1932,92919471218711),(1933,628950011267387356729242230805),(1934,1040432131384615062),(1935,1040440377856041110),(1936,596741507091464576815783280772),(1937,945855709890058257017306857524),(1938,15089819494548301324294),(1939,14093884496544566591535),(1942,2576170584953502760916402861260828),(1945,626464157218677832465591206028),(1948,5152341178370962201361576002699430),(1949,1116978479696093205),(1951,1044949476047913029),(1952,13023910283276955811888),(1953,136354475008087),(1954,9371648634557662142485),(1955,8892375574860163776647),(1957,38386973832974677137874966),(1959,1121520012072370308),(1961,8264843990133075779605),(1962,139104865755262),(1964,140204444123188),(1965,139104865493118),(1966,9372053975570247237780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2717045,get4 s2717045 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2717045 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc41328a811381 0x29f23b8c89d045a 0x17c1ee83c701b2 0x1b2c740858b04ce) (w 0x1bbc32182371382 0xe9462183371562 0x1dc449c8c0f05e6 0x185c389837f13ae)) (q (w 0x20344238b2d115a 0x1f8c3f2879d14a2 0x4bc4f587e70fbe 0x22c47184bb09da) (w 0x16944d585690c16 0x135c6588f3e81b3 0x28ea3b8c5230a8e 0x21ae3728e2f0d4e))) (q (q (w 0xffc3f98a510ee1 0x21ac291859916f2 0x12ec0eb800306b2 0x15a4305808b11c6) (w 0x26ac5a088ad0c5e 0x254c3908bc90ee3 0x21ae4da85a50dce 0x247e55683c71c99)) (q (w 0x7b465181791c95 0x201c50f8c129477 0x28ec4568b2d0fa2 0x12ec5e589c1123e) (w 0x275c4d585690dce 0x1e7442388209483 0x27ac51887e70fca 0xfc070814d074a)))) (q (q (q (w 0x25bc0f68a3b1946 0x1c4c4eb89ab0ad2 0x2a0670f88ac94fb 0x1c4c520893914fa) (w 0x26ac2b480d910d6 0xc7c4da860b0b4a 0x36615e80910976 0x318416f80931e65)) (q (w 0x124c24e886703d6 0x148c50087f1170a 0x238c25d8f0113d6 0x22b418fc1110ad6) (w 0x12ec44e856b1c3e 0x38fc45e486b825e 0x24e41798a418ad6 0xaf4048812f10d6))) (q (q (w 0x2b064d58e0f14fb 0x2e143fe87b11b55 0x2ab46ad8aaa9793 0x127416c8bc90716) (w 0x277c56081eb10ce 0x29f42b58e1f115a 0x2aae04889ab0976 0x1ff43bd87b114ad)) (q (w 0xb641dd8b8506b6 0x1cc44338edd093a 0x52c0a281eb0e56 0x2aac00e831f02f2) (w 0x15ac70f81d7115a 0xa0c4b780910976 0x275c53e88e30c3a 0x277c37f89ab0dfa))))) (q (q (q (q (w 0x5e606c82bd149a 0xa0e0f482d90785 0x24e218fc14d1481 0x2440bc83bb971a) (w 0x277c37f89ab149a 0x2e1206cc2bd01b2 0x1b9424e8523162a 0xf8c172829310ce)) (q (w 0x18e411385c904d2 0x1b4c47184bb0c3a 0x36606c888c82f3 0x396c42288270795) (w 0x1dac1cb8b2b1d22 0xd84110461d8e52 0xa22110c313062a 0x36444f5428987ce))) (q (q (w 0x7a452382829483 0x16a411c86d0948f 0x1fcc1978f150ef2 0x29443ce87911402) (w 0xcbe17987db0fa2 0x19da368c49d148d 0x174c74847798b6a 0x280450f8b7b0de2)) (q (w 0x1e743948b2b0ed6 0x1cf43ed87d1043e 0x53c1cb84bb09b6 0x13622e9cf4b028e) (w 0x15a44d5432f865e 0x1cf64a98a4d0e2a 0xaf437f857b13bd 0x2423b5c56b1356)))) (q (q (q (w 0x26ac38a89531d5e 0x291e06c876b057a 0x291a53ec2d114e9 0x24406c80f9157e) (w 0x23d40f2816a9557 0x2cdc1334aad80ca 0x19d432587729583 0xa2c1b485b50f3e)) (q (w 0x3e41898b4f1dae 0xda461b8b6286d3 0x7942ca886705d2 0x211c26d8cf7038a) (w 0x1f943c88a51104e 0x14943f387df0fc6 0x25bc51889eb0a56 0x2cbc456837f01f2))) (q (q (w 0x2443b580d9148e 0x1c4c4eb8a4d0976 0x4ec15e8aab12a6 0x79c67b436981b2) (w 0x125458745b581f2 0x1e7e0b5859d004a 0x29443f884db03a2 0x1f9c3ef8a010eae)) (q (w 0x275c4f5852b0a4a 0x16d44a987131462 0x16d625d80f912de 0x167403283ff1935) (w 0x28043f9817316f6 0x1f6c3e88a510eae 0x4fc09a8ec68fc7 0x124c305842a9557)))))) (q (q (q (q (q (w 0x1ff4277859d07fe 0x5cc3a687571402 0x26d44b784bb1556 0x16d2555c45107c6) (w 0x1dac52383690276 0x36615e809101b2 0x21ea150c3630541 0x24e21b4c53f0a9e)) (q (w 0xd8415c453f829a 0x277c4b782b98006 0x19f616c867c8a9f 0x6343d38763037d) (w 0x1dec3ac80a714ae 0xd6c40d87310e56 0xc1ce814b06c2 0x25bc0e281eb10ce))) (q (q (w 0x3b44ef8b41115a 0x4bc0708ca30202 0xe361c68b268eb3 0x300a3b1c39d1561) (w 0x6946aa476b85b2 0x2c562bd8e86948f 0x294425f8f110631 0x2aac26d4b279576)) (q (w 0x9ce14582729557 0x2f2629681db16d9 0x362601c695141d 0x28845154c37951a) (w 0x24b438686fb135e 0xaf406c870d186e 0x288261bc56b1443 0x318604889610572)))) (q (q (q (w 0x254444d8f03173d 0x28043f88c6110f2 0x364385870f13d6 0x38461b8a21057a) (w 0x24da63fc09101fe 0xb4c5834c81951a 0xd6c398877b0c9a 0x33c6001814b06c2)) (q (w 0xaf406c870b1902 0x40407689611442 0x248a67bcc7f0122 0x1c3c67b8d41951a) (w 0x350267bc2bd01b2 0xaf406c870f18c2 0xf9c316876098c3 0x30e424a87330efa))) (q (q (w 0x1fc441184db0b3a 0xd6c29587b50fa2 0x5147368c4906c2 0x75c001839d0296) (w 0x30dc51080910976 0xb647a08f0a8297 0x52c640462d893a 0x258415e80d90e16)) (q (w 0x1c3c6a08c6119ee 0x24f20a5c2bd01b2 0xaf437d814b151a 0x6340e1414b81b2) (w 0x324c000804b0eba 0xe8432583371042 0x28c42928c43074a 0x379c596895118fe))))) (q (q (q (q (w 0x1e743b38a51108e 0x27ac3f387df0fca 0x364385870f0976 0x258461b8a21057a) (w 0x534048814b05e6 0xc7c51b40018296 0x2440a582f30002 0x3a12000ca2101b2)) (q (w 0x30dc00080f903ce 0x252a025c0911442 0x27ac09787e91826 0x52e5008807143e) (w 0x248c0a587f11839 0x364387870b12a2 0x293461b8a210002 0x8d20e1c2bd0096))) (q (q (w 0x381413382e5177a 0x10bc4a585db1796 0x216403285af0eda 0x165424e816b0f3e) (w 0xc2427681c30926 0x1d34309893f02ca 0x14ac26d83e30fe2 0x52c3e884d90a4a)) (q (w 0x293438589511246 0x1c3c37d8c370096 0x407c80d9057a 0x4ec51080910976) (w 0x114035414b8002 0x27f454184db004a 0x1e44528833302de 0xe7c1d1879d0eae)))) (q (q (q (w 0x30b40f287e70fbe 0xbcc0a08e7113d6 0x3e40258a4d0296 0x12ec5108c370002) (w 0xcbc21d40018122 0x1cac1f287b91926 0xa242e987290e66 0x53c1cb85690976)) (q (w 0x5b2025cf4b028e 0x4ec1f5406b8e9a 0x19d459f859c8297 0x53451c8c428387) (w 0xcbe32282bd8ad2 0xc521f5c6fb1161 0x304a2cac31304e6 0x201c50f84f1025e))) (q (q (w 0x1c3c47845db9402 0x15ec1d28a408e53 0x1db632d858a8ec3 0x1e7e3878aa111e1) (w 0x294454185b309b5 0x27ac3f387df0f22 0x1ed607c84bb0282 0x1c2c514832f12a1)) (q (w 0x252c35a89570976 0x1aec38789230d6e 0x5343b0432f8f3e 0x2a623cfc2f30ec3) (w 0x35c443347d18c9a 0x21660f68a809043 0x35cc49c812f1811 0xf24456852d1aea))))))) (q (q (q (q (q (q (w 0x364483493f83da 0x1712510c32f13fb 0x24e2514c5c11882 0x9245604a398f3e) (w 0x241c0458a390d8a 0x28844e088e30bd6 0x290a51cc32f111a 0x29062b58a51093a)) (q (w 0x24e251cca391499 0x8bc2e24a439aea 0x12ec49f4b3f87ee 0x30264f78970927f) (w 0x24e261bc117020e 0x31cc097809f813e 0x241c2c78c371946 0x1c5438089ab127e))) (q (q (w 0x17ac4b084d30e26 0x24744e088e31442 0x24fe197888d1472 0x23ba510c08b1599) (w 0x28844384a39972e 0xcbc4e5893e90e3 0x2b361ff8cd6927f 0x2c0a4fec9cb13f9)) (q (w 0xaf2581c807143e 0x310638a89ab0976 0xe2c1e882e91041 0x1f943f888471562) (w 0x12ec4d588591402 0x4bc51d8a809043 0x24e448f882109e2 0x26d42c7891d1882)))) (q (q (q (w 0x27f42f585ed120e 0x1cf44eb89ab0c8a 0x238c3898715149a 0x24fc19784bb111a) (w 0x1cf470f89aa9043 0x12ec456891d0e2a 0x20841bd837f065e 0x936160824c9043)) (q (w 0x386a42ccf390bc9 0xbf41248c790752 0x1c546dc89aa923f 0x2f2c49c493f81f2) (w 0x2b024fec12f0282 0x24e43628249155a 0x238c07c85b50f6a 0x272c06c87151356))) (q (q (w 0x13c43f387570bfe 0x1c4c380890713fa 0x247c04f45b58976 0x241c4fe85b5123a) (w 0x238c4b789cb1042 0xcbc39e87010e26 0x2aaa04fc32f1382 0x17b40e88ce30fc6)) (q (w 0x241c06c893f0bd6 0x208425d891d01f2 0x275c39e8a4d1396 0x27c38a89ab0e26) (w 0x17b44da45b5865e 0x16d448380d90cae 0x27c38989d71396 0x2cbc4d5409f865e))))) (q (q (q (q (w 0x22b448e87150e7a 0x12ec04f837f06f6 0x3b7a04fc821065e 0x338a2dac96105ee) (w 0x102c3b646578a5a 0x1db61f78b168e7b 0x23c4460858f10f1 0xcbc04f89528f6b)) (q (w 0xcbe7698b12813f 0xcba3f1c6c51415 0x1ccc3c38a01143e 0xbcc25d8289062a) (w 0x15a41cb8c2d028e 0x196e32d8d7a865f 0xefc410ca7116c5 0x228a460c39715d2))) (q (q (w 0x151c372491f83b2 0x8dc401493f8daa 0x28ee5c688ee9417 0x355a540c70b120d) (w 0x19345d14aab97ae 0x2b0658a809e955b 0x18b460d4b179216 0x2f4c47f85ed0c8a)) (q (w 0x23f44828b1710e6 0x2d0444b84ed1722 0x2c5e485809f11f6 0x21245d0879d0c39) (w 0x192c1978e690b66 0x53c0a38437092a 0xe5c7a5804b0ba6 0x12ec58b88ef0512)))) (q (q (q (w 0x24144798901013e 0x13b447d8b9111fa 0x7ac5ce404b9216 0x17b4322862d10a6) (w 0x3e44398bd311fe 0x2d0444b804b01c2 0x23f447d890b1722 0x13b438686fb120a)) (q (w 0x19e2025c09f1502 0x346444242898c4a 0x28ea197c6430c8a 0x2ac221bc09f1c16) (w 0x10dc47d45b38f2e 0x39c2025c04b0e1a 0x12c476443783ce 0x174e1698eea8097))) (q (q (w 0x18760eb8cf114c9 0x11a251dce310e99 0xfbc2ad84af0132 0x7a453540998c6e) (w 0x18de0888b5888d3 0x241a410c8211665 0x20bc1894a6b8096 0x118a417c2f3072e)) (q (w 0x119c0504463806a 0x119e2c285088143 0x122102c2fd0409 0x17dc39e40498d86) (w 0x196e2fb865a8a13 0x15d225ec3d70979 0x1b0473145758982 0x2c5e3618cc88e7b)))))) (q (q (q (q (q (w 0x1efa597c6c71d51 0x3b8c4e647bf87aa 0x2d062b88d70939b 0x2992465ccc51195) (w 0xf4c5874a6583ae 0x101e1ea8406961f 0x385a30ac615129d 0x4e4610494f87aa)) (q (w 0xaa611c82a896b3 0x34325b1c4c11cd9 0x17b45554b9d873e 0xf561ea8ed29557) (w 0x2c92229c61908a5 0x1ac42724619870a 0xe1409085590646 0x49e09d81269743))) (q (q (w 0x36321eacc7d07a9 0x1bec4854ba38bfa 0xe140898a7a97af 0x1e4c0d484069837) (w 0x11d41f2874d0ae6 0x35ac4528a0d1ce2 0x6a60a0839703b2 0x22964d18a53114d)) (q (w 0x3c143868a5311f5 0x27c5608873172e 0x2e5e5eb804b0612 0x274c4e285ed0001) (w 0x308637d8b471686 0x308437d8e0b1279 0x30b65cb8a871843 0xbcc386831f135d)))) (q (q (q (w 0x27c61686fb1242 0x1bc41818c16985b 0xb9416f866d034e 0x1fc442382670b3a) (w 0x215450087e50112 0x2f2c097837713d6 0x15a445c86e70492 0xdde48d89170122)) (q (w 0xffc42187e116f5 0x2c4c75f8b8490ab 0x29443f087f909b6 0x34c44208843108e) (w 0x22c3858931126e 0x12ec546887717a6 0x24b2560cac1013e 0x1c345608c179516))) (q (q (w 0x2b066168b970c26 0xaf2620cc2d0f3e 0x28bc5e9870b12c6 0x12ec6168ac11882) (w 0x18644f7816092c7 0x338a517cbcb1652 0x28bc1f5852d16fe 0x79c2d785ed138a)) (q (w 0x26bc04889db075a 0x134c4e9870b127a 0x1bec18484bb09da 0x59404f86130e1a) (w 0xe1477f8a2e875b 0x4bc68d852d1156 0x134c38589371796 0x2b0637d84bb09da))))) (q (q (q (q (w 0x1acc31e84411a0d 0xafc29186d71c56 0x99c1a08ce31572 0x16b403b8247183e) (w 0x1cb477f87eb0446 0x134c59483850c32 0x1aec46f84bb09da 0x195c4554ab985fa)) (q (w 0x12ec56089371572 0x24232bc70b0ad2 0x167463e86f10cda 0x28043f287f1108e) (w 0xcf4097838b13d6 0xc2417e82491796 0x11f44f74ab98ad2 0x18644f487fb00ee))) (q (q (w 0x294c44c4ac1870a 0x134c35b8ab91582 0x30b6385809f0df6 0x1dc04186e90c91) (w 0x338c497852d08fa 0x24cc49880910bda 0x12ec32b8c2d1516 0x15a40b286fb0612)) (q (w 0xeb460b809f03ce 0x21da1d6c6130e1a 0x17b404846499516 0x24bc49989370caf) (w 0x2a842c786bb0fae 0xc24324870b1442 0x2e5c4b18613075a 0x18644f487ca875b)))) (q (q (q (w 0xfc5e483eb070a 0x1c344d789d3080e 0x20c047832487d7 0x8ac178808900ee) (w 0x173c4dc833308fa 0x2d1c63383eb0bda 0x11d42b087930ffa 0x2da4738874d0eae)) (q (w 0x5940a081e71aca 0x2441d6832b0976 0x1c344d7830913a6 0x27c30989630df6) (w 0x17b45a1408f972e 0x2714385858f13b6 0x2440478a871122 0x1bec18488eb13a6))) (q (q (w 0x10ba047cb9712c6 0x3b9c45143eb881a 0x26842f689a30352 0xc244d2809109a6) (w 0x50404f8f4b1352 0x1dc04180048353 0x1c3438581a908fa 0x3d2c19586130df6)) (q (w 0x22aa002c141013e 0x222c5508c1b14a6 0x20c1be41a98e16 0x6a404f437d80ee) (w 0x294c54e88848353 0x221c44180910bda 0x101e335830909a6 0x229466b88551561)))))))) (q (q (q (q (q (q (q (w 0x22c60a8c1b0452 0x134c2038bd31542 0x101e2b485910df6 0x101c23e808b06f9) (w 0x164430986fb0352 0x17b44d041a9813e 0x268c4d480910b1e 0x1c344d288d11102)) (q (w 0x140d48a870e16 0xeb4195808f072e 0x2e5c04f89630612 0x23e2bd8762800b) (w 0x6a61cb8a1d0f2e 0x344a1bec61f04cd 0x2dec39b87e50736 0xffc40986430ad2))) (q (q (w 0x23142f785e113be 0x272c2e58249119e 0x26aa1d6c66b0bd6 0x14446809f157e) (w 0x27c58a89de880f 0x101c37f8005111a 0x11d635386e4880f 0x3c7c1d685dd0fc5)) (q (w 0xeb62f586c50492 0x136c58983e7129d 0x21044218a510fc2 0xeb44e08bcd0de2) (w 0x25bc15c812f028a 0x2d8c1ce89cb01b2 0x14ac001835b06c2 0x15ec25d81d719c6)))) (q (q (q (w 0x4bc2a7414593be 0x275c2f689c11796 0x36448e89ab028a 0x1449c89cb013e) (w 0x1fb4745414594d6 0x22b21d6c4bb1de2 0x1ec43b383c1148e 0x2e7c3f381c503de)) (q (w 0x227401b8a3109e2 0x2f2c7028bab025e 0x275c2f689c10492 0x24e40a2808b075a) (w 0x3642f584070976 0xe742bd89cb14d6 0x51604f800513be 0xedc39086170ee1))) (q (q (w 0x26d453584071272 0x27c4ef879f028a 0x277a1d6c005123a 0x5144da83ad0b4a) (w 0x29ac48e89df0f3e 0x1bf40a2c005080e 0x25ac0f58ada875b 0x924045886b115a)) (q (w 0x17b44e08e1f0bc6 0x12ec49c83ad13ae 0x17ac203891d076e 0x272c04f8a6b01b2) (w 0x144d5856b028a 0x21ac0bc45a58b5e 0x272c06c85eb0116 0xeb44eb8179813e))))) (q (q (q (q (w 0x29e449c85a5136a 0x247420389ab0ad6 0x514002809f14d6 0x22b20a2c1450dfe) (w 0x277c0a28ecb14a6 0x99a1d6c09f000a 0x91c02f8e2f0d0e 0x32344b882230bce)) (q (w 0x2b1c4f48b250e5a 0x338c4568523070a 0x134c1aa85af14a6 0x5142b488e30976) (w 0x27c48380d90bd6 0x2ae2203c0051396 0x275c2f689c10d8a 0x241c06c840706aa))) (q (q (w 0x26ac1d6888d03ce 0x277c0a2809f1396 0x241a1d6c0051272 0x1c441d64407800a) (w 0x16960e7888c875b 0x177632586450f7d 0x1bc41ae83651559 0x14a43d888470782)) (q (w 0x28c43f387e50a62 0x7642bd84bb09e2 0x386c1c58a2f115a 0x27044fe82491756) (w 0x101c06c85eb0bda 0x25bc4e584d309da 0x24e417e89df013e 0x22341d689d7028a)))) (q (q (q (w 0x19da294c5af000a 0xd544834617851e 0x14a449c81450c3f 0x30dc4e04529800a) (w 0x17ac2f6889d02fe 0x241c06c82710116 0x275c4e584d30b5e 0x51449c8529075a)) (q (w 0x51449c861f000a 0x3d1c4b84271800a 0xe144f48b251196 0x12ac251800e875b) (w 0x27a45928c088a53 0x14713461f870a 0x32d42ec427184e2 0x9c437e89d68bb3))) (q (q (w 0x7640b64649800a 0xebc5868f088dd3 0x2704124833d0762 0xbf436083550bda) (w 0x36429f835591c6 0x140a282711396 0x342c178831e8a7f 0x28c429688ad070a)) (q (w 0xd5449c8437111a 0x9c44e5809f01b2 0x101c29f8005028a 0x26aa0a2c56b0c92) (w 0x9c40a2831f8dfe 0x20841df4005800a 0x2b1c0798896828b 0x14b468d40f381c2)))))) (q (q (q (q (q (w 0x3cc448886d0ad2 0x3ce0708ac70976 0x9c60f081e710d9 0x3ce0978f5301e6) (w 0x2c8a203cf4b1215 0x10de0a08a4f0d32 0x27c4778141080d 0x3cc605440790e6)) (q (w 0xedc07086bb158e 0x12c47d8407013e 0x2dfc69040f3800a 0x23ec203c4bb09da) (w 0x111420e842d0926 0x60c35981c509a2 0x4bc0a88d370dba 0x2d34191885b1a3a))) (q (q (w 0x12c17e8b111816 0x1407084d309da 0x16b435d870f1516 0x12e0798e0b17a6) (w 0x241c0258a391215 0x297c141404b8df6 0x241a079c1e9093a 0x2262025c70d0096)) (q (w 0x29d20f4c90d01fe 0x12c48344d18c9a 0x194c31f8cf88097 0x3e4069453f872e) (w 0x29d2069c0f91242 0x18741ce86730cda 0x1c2c37d8ef91122 0x21d400080ed0202)))) (q (q (q (w 0x75c0258961110e 0x14777856b013e 0x3be44238f228c3b 0x1c2c0b3839d06ee) (w 0x1bec06989210d76 0x15ac04f81d7076e 0x12c04885eb1dde 0x1430e80f9122e)) (q (w 0x2e3461040d38e1a 0x1bec5e9809f135e 0x3c1c20341678096 0x24b40f4893703d6) (w 0x1c2c37d81670f3e 0x2e7c0e28aa10d76 0x12c045817f025e 0x59e069800501c2))) (q (q (w 0x15a41cb8d4309e1 0x2454490891b121a 0x5fc09781671226 0x2f4c37d870b0d76) (w 0x38425d8aa10116 0x27c02580d3000a 0x3c6c49e40d38e1a 0x2b1c5a441679122)) (q (w 0x7a607089371116 0x2ac455c808910c9 0x211c0eb82671e16 0x1f941c582bf0fe2) (w 0x15a4278833d1402 0x2c347a9812f0482 0x2ad417e8ac71816 0x38477184bb0d76))))) (q (q (q (q (w 0x1bec04f83b7000a 0x24ba1bbc04b01a6 0xca4498822b0cae 0x2ebc49983851582) (w 0x59c38581e906ee 0xc2400280e109a6 0x12c06986130df6 0x26e42f689c482cf)) (q (w 0xca43e5822b13de 0xe1430c809113d2 0x134c7a289d313b6 0x1bec184800501c2) (w 0x26a20f4c04b01a6 0x1bc21bbc88b1cfa 0x2de450f814f0bba 0x78429687f11a36))) (q (q (w 0x186443680fd16d6 0x15a41cb84bb0192 0x20a2064c09f1cfa 0x8a4064822b16be) (w 0x134c73e88851746 0x1bec00280e11dc6 0x32602580d3013e 0x268c1c28d7f1dcd)) (q (w 0x38426980c91ea6 0x1bec0f48377000a 0x1c2c025861301a6 0x220a064c09f02ce) (w 0xf6a203c9a11cfa 0x249c23e83f700ee 0x1884443461d9a7a 0x17b4065861b134a)))) (q (q (q (w 0xddc064861d080e 0x3b8c184870b03d2 0x27c309800501c2 0x3260b3804b01a6) (w 0x8a45ef862319ad 0x163c546817f182a 0x184c7718bd30116 0x38402584d309da)) (q (w 0x1c3406480d3000a 0x22344e587588193 0x26ac4ef856901f2 0x1bf44ef82b90197) (w 0x272c025809f12de 0x324002891d1356 0x7ac56e89c081a7 0x21ac4da8ca30bda))) (q (q (w 0x27c1db80e102f2 0x26ac4e580d90bd6 0x223404580ff115a 0x275c025800501f2) (w 0x26ac04f83bb0192 0x153a0b3c0c9123a 0x247406981670196 0x272c025809f000a)) (q (w 0x24e2065c0c91356 0x223479d8e7d158e 0x34e064800501c2 0x2c34680824104cd) (w 0xf520b3cab506e6 0x53c26b873307ca 0x2de468d8a51143e 0x78429687f30fe2))))))) (q (q (q (q (q (q (w 0x22b407e80eb16d6 0x59c49c8397075a 0x277c2b480d30116 0x12ec30e89b50dfa) (w 0x238c4b7800501c2 0x12c06c85eb013e 0x32c06489ab1396 0xb5c169877c81a7)) (q (w 0x1984740832282cf 0x27341c2861f048a 0x1bc20bcc8e30c3a 0x3c742ee8939072e) (w 0x1fc4097804f143e 0x15a45b58b791a36 0x14b40f084bb13be 0x7a658688ca809f))) (q (q (w 0x14b402783551485 0x5e445680fd01d6 0x18744da85ed1382 0x134c06580d313ae) (w 0x238c00280e10976 0x12c06c85eb013e 0x13e06489ab1396 0x3e44568eed1119)) (q (w 0x14070891d01fe 0x32e02780c90096 0x24e44ef82f10ec1 0xe1456386ff0646) (w 0x13c064800501c2 0x1c4402740d38196 0xc8c3d88b1881d7 0xe542798c270fce)))) (q (q (q (w 0xb6449c83ff00be 0x8a4433889d19ae 0xb540e281f7025e 0x2e7c6c4808b0b1e) (w 0x34c79d80eb13ae 0x3642f5804f0196 0x12ec26984ed013e 0x272c025800501c2)) (q (w 0xcfa002c0c911c6 0x23ba025c6a10d5e 0x104c1ee404f872e 0xd141c586f0813f) (w 0x17942c586af0c86 0x2c4c27883ff025e 0x15a43628a01143e 0x23ac32c8bf48193))) (q (q (w 0xf82065c211042a 0x34e00a8019001e 0x284206cc12f1bcd 0x2072075c14b0276) (w 0x31f44f686eb190e 0x1a4c3fe88491c92 0x28440b640fd87ae 0xae639c8eb482f3)) (q (w 0xb563a284d10ef5 0x5e6261813502f1 0xd161ad836105a9 0x242c011839d0571) (w 0x27cc0b642b99722 0xdde09f804706ab 0x79c1a282b90e61 0x2e44485890111e6))))) (q (q (q (q (w 0x20f462d42b9920a 0x1cc4075869b13da 0xae416983b91dd6 0x5e4482890111e6) (w 0x13b45c883771216 0x87c41f42b983ce 0x2a621d6c7a10632 0x125433782d71c32)) (q (w 0x1ea4724859d078a 0x1e3c55d8a1f0ff2 0xe441cd83ad0f0e 0x79c1bb82b9028a) (w 0x2e44485890111e6 0x13ba15cc90509da 0x1ef43bf8e390a1e 0xd162e9834486ef))) (q (q (w 0xddc287813f09e1 0x1d140a243778efe 0x12541bb83450723 0x1e842cc8e490b3a) (w 0x1d5c55d8a010ffa 0xae40b9874f0e9a 0x23f44858b91120a 0x13b437d88f31202)) (q (w 0x23b448381e70b96 0x1c3447d42b99502 0x21cc15c89070773 0x1b7c01b8d088573) (w 0x2bec2e08a290536 0x155477243bb87e6 0x17c41dd43d58a86 0x16ac002890711ee)))) (q (q (q (w 0x3d042ce42b98572 0x4342648ab28777 0xd0e1a1816c87af 0x15ac09d84078b3a) (w 0xae439444d183a2 0x13ce01b84ea8573 0x219a2a7c3fb1702 0xae448345dd8966)) (q (w 0x82e105859c8573 0x174e1df85d30785 0x17cc57d45f18e8a 0xddc775461b8b56) (w 0x39242ce83130c9a 0x285c3d284490b32 0x280450f80c90ffa 0x1d3c3a687571576))) (q (q (w 0x2f2c2b4812f02da 0x79c37d8987131a 0x25f44a185fd0e16 0x172c4ac89831312) (w 0x2f42064c249000a 0x4ec0b687570ffa 0x1126291855916c2 0x30e230ece3b13bd)) (q (w 0x130407e45138a26 0x1c842b484f10cd6 0x213a07ec95313be 0x17fc217826307da) (w 0x219c71482170112 0x124c24e83ff062a 0x15ac5c289f9142e 0x1b4c37e86e513ae)))))) (q (q (q (q (q (w 0x1d5c50087fd01fa 0x79c09d816d0e9a 0x172c22487e912a6 0x32615c80c90492) (w 0x3f62a1855510f5 0x1126189869b01d5 0x112215fc2bf034d 0xd643f489530ad6)) (q (w 0x254a064c2b90192 0x1d543f484498296 0x32615c80c90f1e 0x1b140648deb1355) (w 0x1fa448e40c98572 0x1e92064c2b90192 0x162c5008a1f0c86 0x2e2c2ce83ff0fe2))) (q (q (w 0xa2c16a461f8ad2 0x19bc1bb83130692 0x166423b89ed062a 0x285c27a8e490b3a) (w 0x287c3fe87a509e2 0x1d343ab8abb1402 0x15a409d816d0e9e 0x1bec385893d126e)) (q (w 0x24cc496892303ce 0x3241ec8939121a 0x315443d40c98b96 0x512145c6a90daa) (w 0x1d6c3a642d5873a 0xe742bd814b01d6 0x1c344a986ff13be 0x127447a40c98192)))) (q (q (q (w 0x2cdc4eb861f04ce 0x1b141db8713149a 0x1c3c4d588e30492 0x26ac09d81d10bfe) (w 0xdde38a870f01d7 0x3241bb870f1271 0xb5c3a240c98572 0x16ac1168b8086ef)) (q (w 0xeb677583ac88ef 0xd961ae83650ef5 0xdde1df83770789 0x187e1af83670ef5) (w 0x16ea311c1d102d9 0x9ac77545bb804a 0x347a2f8c5f106ee 0x223231fcbad0af6))) (q (q (w 0xae406488770fd2 0xae625984348193 0x1e92324c4c31cb5 0x195e4cb84cf1416) (w 0x254a336c10d12e1 0xe8c324466f8e1a 0x280471884cf09e2 0x19260a0832b07b2)) (q (w 0xd8418c82850789 0x1d343c9896c850b 0x195a34cc0c90296 0x15a40a08a01143e) (w 0x195c3a686228caf 0x19bc2fe8947149a 0x3240a0869912a6 0x1e7442486ee8cdf))))) (q (q (q (q (w 0x26ac0a086228dbf 0x316c32446238e2a 0x265c2fa8051136a 0x2aec5008657099e) (w 0x15a4311874f0e9a 0xbcc0a085cb1356 0xedc3878a4d0e2a 0x2482311c0c90cde)) (q (w 0x1d3432b86498df6 0x1c3448789131aca 0x188c48e85fd0e1e 0x23c2311c0c90282) (w 0x241a337c6230d32 0x23b4337870f0c46 0xb5c41746238c46 0x188c446466f86c2))) (q (q (w 0x316c3938b128d33 0xacc2c58e5b07fe 0x2cac3c5814f046e 0xcac1ec85cb1bce) (w 0x1bae321839705e6 0x38f40a781470e61 0x1e6c55d87e518b6 0x1dec44186eb0f2a)) (q (w 0x1b3c326832f0cde 0xf6453789ed0de2 0x15a417988870656 0x21220a7c5fd072e) (w 0x2204179814f1bae 0x1c2c439888b10f2 0x32434c870d10ea 0x135434c870f0c46)))) (q (q (q (w 0xf6a064c6230d32 0xfe422580150032 0x144c4414f87f6 0x104c35688c4865f) (w 0xfee2ff88391566 0x13566ec85e31071 0x24e447183fb1159 0x1c8406480f101c2)) (q (w 0xcbe19789070dce 0xcbc1fdc7111355 0x178e33f86e4865f 0x1ab432e85e106ea) (w 0x22b42ac8ab30d52 0x17e4362824911c6 0x1c8407880e11272 0x144c486e70b22))) (q (q (w 0xcbe064832f120e 0x1c5449c80eb120d 0x18fa075c91d065e 0x1e74424879b0fca) (w 0x24744a981411bce 0x212430e432f81d6 0x1b9c747873b0f3a 0x26ac1d285690282)) (q (w 0x2474075832f0e2a 0x3aa197ca8701d7 0x225a1dcc32f0772 0x38427884b91566) (w 0x4ec500856901e2 0x131c22583dc8c3b 0x104c1fa83ed0992 0x10cc21a84e50816))))))))) (q (q (q (q (q (q (q (q (w 0x148c249840b8bf6 0x5c42cc859d00ca 0x1fc43a680e103ce 0x187630e856911e2) (w 0x17945f4821107bd 0xc421186ad0992 0x17ec20584e509d6 0x4ec30e40318d6e)) (q (w 0xee419780eb0192 0x1447b80eb0e1e 0x79c5be432f865e 0xee62b4891914e6) (w 0x379c6b7879715c5 0xf7a205c569072e 0x1ab4264841f1d9e 0x13ac272803107ea))) (q (q (w 0x23b2018c5fb0d6e 0x1fc41dc441f951a 0x17ec387890f0cae 0x1c34489841f121a) (w 0xee4385891a8773 0x228a075c32f01d6 0x62197c8b10dfe 0x135448543b995be)) (q (w 0x107e2ac86ff11d6 0x26aa211c2f319e5 0x3ac078832f083e 0x144c480c901c2) (w 0x107e07589de865f 0x3b6226ac0f11159 0x104c1ee86f5177a 0x1ab426488c50bc2)))) (q (q (q (w 0x9242ff8ab30d62 0x13b448388e30d7a 0x107c06484d501c2 0x1d0c02389f889ab) (w 0x1e6c3a687e502e2 0xe5467986d11c62 0x24e40a082f30ad6 0x275c4a981e709aa)) (q (w 0x3d420f870112de 0x262419780c901ca 0x11b463d432f800a 0x5c42ce8e49008e) (w 0x7444fc857517a2 0x274c4bb8b7f0276 0x1bf44ef404789da 0xcbe19780eb083f))) (q (q (w 0x156447580e10062 0x32407880eb1162 0x1f943fc80468063 0x22f451b40478eaa) (w 0x24f417980470f36 0x3d407589af0062 0x1bec064832f0e1a 0x1bec4c64031865e)) (q (w 0xcbc07580050062 0x1922023c91d0063 0x11e018804701d6 0x15cc064c4c109e1) (w 0xcbe023888c81d7 0x2a2a236c14d0815 0x11b443b44d58bf6 0x21d4387887909aa))))) (q (q (q (q (w 0x2244197870d1102 0x14bc54c4047808e 0xcbc37d804688db 0xcbe097863e808f) (w 0x18a26ac2d910a5 0x106620c85e9091e 0x115e22b84830029 0x241c04585ff04d1)) (q (w 0x37fc6c5448f911a 0x15ce31783f30c06 0x17862a184c709c5 0x17ee07084b91565) (w 0x2e2230ec08b15cd 0xbcc0a081db01e2 0x2aec50088a88c47 0x3c40b6874f0e9a))) (q (q (w 0x192604482668c7f 0xed232bc793171d 0x2d2a1dac27504f2 0x393a066c2fb019a) (w 0x133c03542fb8d76 0x3c455e8d6480d7 0x1762267c2f306c6 0x1a6c59183330d2e)) (q (w 0x49221bc141086e 0x112c1ef45d981a2 0xe5451d814a8cbb 0x1a5e297859e8cff) (w 0x53439d88c915c5 0x1a4c2ed4699874a 0xb5c1c645db9766 0x1a5a35bc3c5077e)))) (q (q (q (w 0x397429c46978932 0x126429785968a73 0x287c500820a8b2f 0x1bae63e89d28417) (w 0x1bd625784a71dc9 0x166230fc61f0625 0x1872393c5610a4e 0x149c61c461d8422)) (q (w 0x3862394c59d0b32 0xe9c37847398c8a 0xd941c982808eb3 0x5fa140c77f0d6e) (w 0x10d23adc4eb112a 0x1d861f9808b0c16 0x1ada0a3c1471a65 0x129c6f8477186ca))) (q (q (w 0x1efe356876c8f17 0x1f5e3bf8eeb0d6d 0xa023f1cc5b0e61 0x5046b147ed8d2e) (w 0x3d407287329027 0x1c9e39387ec903b 0x1fb630583f3085d 0x176a23ec60b08f9)) (q (w 0xb4c73345db943e 0x2e0c10f85ba9043 0x20a63058afa8b77 0x10c2417c0471109) (w 0x22c70383f3013e 0x27e30d820f08ee 0x107400a87bf18a9 0x1d842f0843108fe)))))) (q (q (q (q (q (w 0xd9223bc3f30116 0x164215461b81de 0x15ec34c47bf886a 0x1d1e1b18746907b) (w 0x213e25284ad001d 0x214e09f840309e9 0x1dc242ac4c31a55 0x3be0ec86e901de)) (q (w 0x35e23b8c7431c8d 0xb5c33b485b83e6 0x21ae23086e490cb 0x21d6385871312a5) (w 0x228e1b181e11661 0x1cbe16d872f0f01 0x13923c0c70d120d 0x1b243518a7b0dc6))) (q (q (w 0x35bc68f48a58236 0x18862b481410c42 0xa027c04f1215 0xd6400148a986c6) (w 0x23160ac8a62917b 0x162a464c58309fd 0x240237bcb170dee 0x20474d48cf951a)) (q (w 0x233e46789ca91a3 0xf6a475c7b11ba5 0x2bf426c490f99be 0x245607c816c9227) (w 0x166a467c8cf1265 0x1c5c4ec49178ade 0x2c22493c9ad1237 0x9fc0c949598d42)))) (q (q (q (w 0x1a6c17b8b2684ff 0x255c4f1893c85ef 0x9fe00b827e92c7 0x20d24b5c40909fd) (w 0x20d62628ea5024a 0x23e24b6c70d1119 0x16044b54997800a 0x39dc66f83de92d7)) (q (w 0x128c204896b19ce 0x3b224d0c5810d8e 0x332c40f83db1932 0x207e00a8019001e) (w 0x2d24cbc99711ed 0x1470840b58d8e 0x1ab42f447ef8fde 0x13fa4d2c6c309fe))) (q (q (w 0x1afc46449e38d5a 0x27a634f8c3c9193 0x1404282851b0b19 0x15b432586f08a37) (w 0xfcc30585c893df 0x5740ad83da93e7 0x5c4010816c93fb 0x8ec20184368043)) (q (w 0x24946d88c2a886f 0x39ca505c041008a 0x12340584045808a 0x5cc0218c6c891b) (w 0x1c82508cd0502da 0x367250ec6e50da6 0x9425e4a218d62 0x5cc26f84d90086))))) (q (q (q (q (w 0xb4c25044bd82da 0x1ac427f42d185a2 0x1449444d98d4a 0x126461d44df9256) (w 0x28be65587a69453 0x582518ca8d11ed 0x2cec4654a3981a2 0x84410a85e49197)) (q (w 0x28ee46686c3081e 0x22cc2158db7121d 0x361a487c40f0d86 0x17fc3e046018c02) (w 0x83c1098d669487 0x15446e742139172 0x293e0768ec29173 0x854107860315f5))) (q (q (w 0x1f04309887094bf 0x4c006801711c6 0xe7e1cf8c9490e3 0x17562eb8cf50ba9) (w 0x25c251dca431475 0x290e0098017001a 0x994638808905dd 0x9dc33588b50c26)) (q (w 0x290c13d8211041e 0x290c38788e684ef 0x78c1e2427784ee 0x1534644427b85b2) (w 0x152429e844a85df 0x290e35c8970916b 0x298e3e486fb12e1 0x298c2c68f4f10f5)))) (q (q (q (w 0x9dc2238443087e 0xf7452184fe94c7 0x290e531827707be 0x39e07380f70e61) (w 0x1f14531c7bb0ba9 0x29e60e8891494d7 0x1d0a540c6071611 0x22425b4135826a)) (q (w 0x25c254ec42b0862 0xf6c3358a9d0c26 0x9dc21f844307ba 0x25943e44a9d8f82) (w 0x9dc1ef83db153a 0x2a743f787c8953b 0x10fc22184471486 0x16046d347ef84ee))) (q (q (w 0x2a762bf8da69487 0x3ba55cc83d13bd 0x2c22077c7b10eae 0x117c4354abd9832) (w 0x464273486b8d4e 0x2b1e50f8ab09583 0x40e2d482b70205 0xade665800f0fdd)) (q (w 0x2b6e2558ced0032 0x2b7635586dd0645 0x1242571c6131149 0x5fc6c9805b025a) (w 0x10a42a180150cca 0x28845e984270842 0xa6c5a686e51916 0x34dc01d82750706))))))) (q (q (q (q (q (q (w 0x2b7438588a51b76 0x2a544f0870d15c6 0x2782096c921131a 0x1a8c53d84e50dc6) (w 0x1c9a210c6130d92 0x1d543ab87af0ffa 0x7644d78d530dd2 0x278451b8b470e1a)) (q (w 0x1aec544893d0282 0x2714550897713a6 0x38409088b1150e 0x2244490898d0842) (w 0x1b22096c9df025a 0x242a210ca7b0c1a 0xec279412d825a 0x362c1f98e00884f))) (q (q (w 0x13ce38689e08853 0x37040a682a11161 0x2a8417986a31512 0x29344f08a8d127a) (w 0x139a150c9df1216 0xee262803b006e 0x39407a874d0ee1 0x19fc32b86d1007e)) (q (w 0xf5c49e89690f96 0x15ac3098a8b084e 0x2d1c448855912ee 0x33ba306c70d135e) (w 0x26e417985a90bda 0x3845468d4d127a 0x131427183e31552 0x122c13a86668da3)))) (q (q (q (w 0x106c5dd858b046a 0x36dc36889c50bfa 0xec1eb87cb1b5e 0x18344cf8a89098a) (w 0xc2410b870b168e 0x242c4ef8a4d0ab2 0x258a01dc9e10542 0x2aec3d48a8d038e)) (q (w 0x85c1db83630632 0x22c44488a3701e2 0x4b448582a10076 0x140201dc98d13be) (w 0x1514007412d9bea 0x10545df42a18aae 0x132467043d78d86 0x118e14c8462882b))) (q (q (w 0x2b022fec57f1bf9 0x1514272460d87ea 0x362c35685c48da3 0x1392393c3f30c0e) (w 0xf723b8c4c9021e 0x26b2452c03701aa 0x26ba4b1c6fb0e0a 0x2422279c96309e6)) (q (w 0x1c3448d4977979e 0x270c2c884f30352 0x2672279c70d150e 0x242438684f31ac2) (w 0x1c3448444f38e1a 0x24ec35d8aa11237 0x2e7a279c70d09e6 0x2a8435184e50b46))))) (q (q (q (q (w 0x134c38684f31526 0x1644515870d1212 0x168e65c877a89e7 0x1572549c1530a09) (w 0x28f254ac43d088a 0x120425b4ac19a76 0x3264204800e95bb 0x32fc3398a7495c7)) (q (w 0xfe61fc8da495cf 0x1a8471b83f31501 0x154404e4b138d46 0x28542cd409d8882) (w 0x15461cb820c8883 0x2c5671887f117a1 0x2c5e35c8aa111d9 0x1dd465d86cd1765))) (q (q (w 0x29aa3bac7b90f76 0x1dda3ddcc6708f6 0x1a644864a6394c6 0x24442bd88ed151a) (w 0x1a667ac8921162e 0x492476cb550f4d 0x202c58e490d8012 0xb8c11a49118f3a)) (q (w 0x1ee174807a9243 0x1bb442489111085 0x1dd63ba85d49223 0x354281851d0d65) (w 0xd0c2cf40d581a2 0x147626284fe8687 0x1472414c22d1051 0x1ab45404a6b8d72)))) (q (q (q (w 0x2742540cd8b07e6 0x27463228807143e 0x24d2578c49d15e1 0x15c460e49358ae2) (w 0x2c665718500962f 0x16ac2f982c50bc9 0x198c33386c3081e 0x198e5098e24858b)) (q (w 0x34b2333c0511ccd 0x31143dd40818102 0x284e1fa842c8f77 0x247258ec43d1bc5) (w 0xa74051491d8d32 0x99c4908264853b 0x2c8e1d28cbe9243 0xd02593c41b1b09))) (q (q (w 0x2cc6363830502b6 0x2cde03b840d0fd9 0x308a561c3f31585 0x3441ee4b3b8232) (w 0x230e5358daf1186 0x1dea5a1c5711b41 0x4448642b38566 0x138c74f8520921b)) (q (w 0x2d7e1b783d09693 0x13146ae88c31551 0x3fc57e8b2c96d3 0x1fcc52887fd0f22) (w 0x3140f580a295fb 0x27f46474b6b8182 0x44404e49fd87ea 0x2382005c1ef0016)))))) (q (q (q (q (q (w 0x1f0a04ec76314b6 0x1f0e068802d00aa 0xafa105c5690415 0x97c15fc34f0526) (w 0x296e266815e869f 0x1caa1f4c02507d1 0x14d25bcc131026e 0x237a29ac53b0872)) (q (w 0x1faa29dc27714be 0x106c76747eb8fde 0x9dc46f441b8d8a 0x2dee2bd8a7494bf) (w 0x302a5c0c15517f5 0x2d3617e8b4d1282 0x2e0e085811d0fd5 0x2e3643e800510fd))) (q (q (w 0x266a0a7c14f0b81 0x24325c7c989000a 0x131c27384e30a8a 0x42408c8442972f) (w 0x14f42a48ee49747 0x1fac2fb84309757 0x10d25d6c3dd07b6 0x1fba5d7c3ed095a)) (q (w 0xca411783230602 0x18bc30185c2845f 0x9dc46f8215041e 0x32e0658a5e842b) (w 0x229213bc61d14bd 0x8542c7420f841e 0x163e0f58636842b 0x2a7204fc60b013d)))) (q (q (q (w 0x1334549461d8996 0x1f560aa87d48c6f 0x11da419c6511065 0x112c40f409f813e) (w 0x846108890e88ef 0x1aa40fcee31699 0x113c72f406b8282 0x9be13782d0914b)) (q (w 0x822168c56b1629 0xc1406f420984de 0x9be41e893a81bf 0x9f2254c4a90921) (w 0x2d43fd427d84ea 0x2c8a05ac3dd07be 0x4f479247fb8ae2 0x171209ec17302e2))) (q (q (w 0xcc246fc5f307ee 0x29721a4c34b0692 0xd2e36185ab0be6 0x7641cb8e611c49) (w 0x29760868ddc921f 0x2dea103ca2f040d 0x17b44934a2f873a 0x2f7c20e49278b22)) (q (w 0x24245468c249527 0x2f8c0474a9d933a 0x270c38d8955176e 0x1c1454389d913c2) (w 0x2a744ce89090e2e 0x21143314b159316 0xe5c408880d0f3a 0x85c16782608cc7))))) (q (q (q (q (w 0x200441384530cee 0x1a5419887950f32 0xe5c1cf8e250c2a 0x1a642a68c529647) (w 0x1e740778de9115e 0x2c8a077c973139e 0x8dc07788491c32 0x20cc33185d7053e)) (q (w 0x26dc2d48927086e 0x25543518b131276 0x184c38d8aa11516 0x27644e189e10c8a) (w 0x1c5c5438963111e 0x16444b98b1509e6 0x3be54e899d1212 0x389428288c71091))) (q (q (w 0xe5c34d86930972 0x1c6e1798b3289e7 0x3be4848d6101dd 0x20ce0f182d91635) (w 0x2b8a463c54d1aed 0x14f46a748b99172 0x256c4844927898e 0x258e2f58a8a92b7)) (q (w 0x82a54ecd27115d 0x82e3a687570ffa 0x24ea589c0ef13b9 0x3b14457479f8f3e) (w 0x44c52988ae962b 0x294e58989ad01c2 0x21a42968a411659 0x7140f681f5115e)))) (q (q (q (w 0x290658989ad0976 0x2591c0f91d09 0x27aa596c909139e 0x16743f88a011e32) (w 0xedc5208a4d0ad2 0x29064848b13135a 0x2a824c2ce951309 0x29045a6c71f0d6a)) (q (w 0x2424335888f1626 0x7ac58a4a4193ba 0x2c5658989ad0976 0x383c74a80391075) (w 0x10cc21a8b15173e 0x124c24e8869010a 0x26b459685eb1482 0x20ee484888f1626))) (q (q (w 0x2c4c4d68f190815 0x383c4844a419212 0x14b46af88ae965b 0x4bc0a88ee11a36) (w 0x15a4520893b165a 0x12ec38c8b4712aa 0x24244478b13135a 0x290641d89d913ba)) (q (w 0x20ec4ec870313b9 0x27745458c24965b 0x7040538eea96f7 0x125c1ce877f0006) (w 0x14ac3b387f10b3a 0x346c3f38a010a4a 0x2c544348b7b13d6 0x27842b4871912aa)))))))) (q (q (q (q (q (q (w 0x27643078a41165a 0x12ec4b989cf1076 0x24244ee8b13135a 0xba443440a7911e) (w 0x99c0eb81d512aa 0x22c0e2898500ba 0x255403d88689077 0x4ac0f081df006e)) (q (w 0x383c74a883b115e 0x7140458613173e 0x2c4c4d689dd1212 0x29c184888f09a6) (w 0x242430989dc80f7 0x14ac3d787d6814f 0x2db43aa85670726 0x5045068e71140e))) (q (q (w 0x3e40f38b630976 0x26b455f89548257 0x77e03d80f91626 0x30a23ebc3b71465) (w 0x39c40f288690112 0x8dc3eb89e10ad2 0xbcc0a085150666 0x273c0ef89631276)) (q (w 0x277458989ad12e6 0x1ec07c80a71212 0x29e48489cf0002 0x273c00089630f3d) (w 0x27820efc9dd1212 0x27740efc1df0e0e 0x24ec3f489c283cb 0x2554000812b0bda)))) (q (q (q (w 0x273c4ec80a703ca 0x277458989ad12e6 0x2c8a000c07b1212 0x79c38189e10ad2) (w 0x1ec4ee8b13135a 0x77c4aa40018002 0x2772000c9dd0002 0x17b44db407b8e32)) (q (w 0x22c5e98b571386 0x38454e40a791ce 0x9143f788cb0216 0x8a42f689c315b2) (w 0x2d5c1338269136e 0x36fc434808905d2 0x5044f58a010fe2 0x1ec4ec80a7111e))) (q (q (w 0x258c4f0893b0ad2 0x2c4c4d688e70e0e 0x2442f589dd0d32 0x1ee4e789090002) (w 0x24244ee8b13169a 0x39f4045888e814f 0x1c0c4f0807b12aa 0x26b44ee8909014e)) (q (w 0x2a2c49d412b9626 0x273c04885eb0256 0x4ae48489dd0002 0x39ac2968dc7115d) (w 0x1fd41a0838b048e 0x1c0c4f08b13135a 0xbf435d8909014e 0x3844ee80010d32))))) (q (q (q (q (w 0x27dc10181b083bf 0x10bc564873506a6 0x91c7a38bb90766 0x1f2459c8493183e) (w 0x22bc3f8811d0b3a 0x27ac291852d1402 0x77c09780d11a36 0x27842b484bb11ce)) (q (w 0x1aec09580a70e06 0x25540f3869905fa 0x2c4c0b289ad00f6 0x44e780910bd6) (w 0x8220d8c90913ba 0x24d41d083c108e2 0x1ec44238a65073a 0x1f9c3f285250a56))) (q (q (w 0x4bc1ac89eb1a36 0x79c0d88f5d156a 0x1ec4aa84bb12e6 0x1c0c4f085690cd6) (w 0x1aec58989ad014e 0x277400089cf0d32 0x77e4bc895e8363 0x223c529832b1eba)) (q (w 0x1ec4aa86bb0362 0x1a64053870313c2 0x6c64ee80011212 0x24ec73e8a53111d) (w 0x29c38189e10362 0x26b44ee80010d32 0x79603d89551626 0x8ac1148a9319ad)))) (q (q (q (w 0x17ac7a38b5d11ae 0x346c097817e8407 0x2734457852d03c2 0x39f444781e50406) (w 0x15a409581b11276 0x2554053870313c2 0x434c809100f6 0x2c4c4d689dd1212)) (q (w 0x13b44e784d30976 0x12d4176868e8003 0x190454a86690402 0x88c6ce8a2d173e) (w 0x1b244ba827d0d46 0x183c38188db0842 0x2d3454380ef01b6 0x44c580ef01b6))) (q (q (w 0x2460ef893a80f7 0x29e0ab81530f91 0x4ae263853d1459 0x24220d8cb131359) (w 0x23944bb41df9536 0x79608d817f1b12 0x79408d80911211 0x2fcc1fa80a68123)) (q (w 0x6b457a40a783ca 0x184c5a684211e8e 0x1ec08d89cd01b6 0x2774053899d181e) (w 0x5dc048832b1212 0x164408d88e703ca 0x2ce203dc1df0362 0x24617e8117020e)))))) (q (q (q (q (q (w 0x2772053c6831b01 0x262c000899d1ac2 0x55c704407b80f6 0x6b617e8ae082ef) (w 0x10ca03dc07b1211 0x7d457941df881a 0x80e3b98c3283cb 0x1dea13ec41319a9)) (q (w 0x21c0bd40e781ce 0x2bea043c5010822 0x5ee3568e01005e 0x253a176c40f0ded) (w 0x27e409d88550042 0x36021d9c56b03a2 0x57c233442193c6 0x12ee2258ae288cf))) (q (q (w 0x247222ec45d0145 0x2dfc4c7437b86f6 0x2114558899d0e1a 0x10ca28ac3970dce) (w 0x8dc1ff8267172a 0x203441385d711c2 0x23e404586130a2a 0x14562d485ed0c8a)) (q (w 0x175e30e8a430029 0x1082013c0270405 0x207a101c6c3081e 0x285c66644218d46) (w 0x18760f38d6f0ad2 0x312a320c1410815 0x2f645d946698b0e 0x1a660ab8b268d07)))) (q (q (q (w 0x359a1c4c3891239 0x1400046f785fa 0x1c6438789d88e6b 0x1dee39a89868ee7) (w 0x1e7e4ce80011315 0x1f5e08f810d0fd5 0x31223f4c9970f3d 0x1a4c590483b8ae2)) (q (w 0xaea465c5691a36 0xad432982390552 0x2b7c55142a98746 0x9ca15ac6d90b0a) (w 0xccc1988349055e 0x1afc2c28dfc84e7 0xcce3b989d68577 0x1faa1d1c54914fd))) (q (q (w 0x1b666878e0d02ee 0x284246bc40d0855 0x322c5d4446f88de 0x41c0a98d8891b7) (w 0x22cc266825291cb 0x383c5ed87eb060a 0x1faa129c15902ee 0x1242182c15d02b6)) (q (w 0x2472248c4090b02 0x17f457148e797ca 0x24d6363815b178a 0x110a4afc07b111d) (w 0xd6c4fd4963805a 0x25d607789ac92e7 0x3ad24bbc005131d 0x2cd427a497996e6))))) (q (q (q (q (w 0x261665c85f089eb 0x1fbe6bb8a5d0fdd 0x227e44f80051141 0xb524cbc49319bd) (w 0x1c6454242d5839e 0x278e39a899e939b 0x27ae180810f064d 0x3224fbc89309c9)) (q (w 0xb6423440c98ac2 0x162c22b843288d3 0xe5466644578862 0xf0c67d8b2a93f7) (w 0x167c3fe87b10f3a 0xd845564a07872e 0x1bc43cb8de6941b 0x13fc282855f025e))) (q (q (w 0x55c3f54a11872e 0x25de4bb897c942f 0x2c8246dc8db1239 0x28ce2b883a50396) (w 0x1b423f4c4d30fd1 0x2fa460646d1898e 0x290e191891c9483 0x1f4a529c6fb0f3d)) (q (w 0x28545be47d383c2 0x14a62948cde94ff 0x115a32ec00f0cb9 0x224a22bc05500ba) (w 0x2a1662c8123084e 0xada543c6fb1211 0x391215bc019002a 0x144a24a938272)))) (q (q (q (w 0x25dc0004a9b9286 0xcc2000c97d131e 0xe5c34d869311ba 0x197600a865c91bb) (w 0x25de2b085271ab1 0x166254ec3951899 0x145c15b4a5994b2 0x151c2ad82b6955b)) (q (w 0x2afe1ad8b32956b 0x2b262a18555056d 0x15c41d28a15162d 0x368c4244ad98272) (w 0x27963d489e495bf 0x16ce1cb85b31bd1 0x1b6a077c70d01dd 0x153452e46db821e))) (w 0xbcc1cb8b328a9b 0xadc67681de95c3 0x25545538a9a83bf 0xaa78c26)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123159665344608),(1,572010483352567861),(2,16979255381),(3,207993875794555023565875363844),(5,1013422626637553797),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1261025489527685125),(19,262470492258846274375257702421),(21,124521868339641412000743429),(24,76473081297118850762317849),(29,139649050722388),(34,2150158270771006118231380328521732),(35,1139537711398584407),(36,130857387729111),(37,124807321936022),(39,1144014372185055295),(53,28412966742131483441569812),(54,720660063086321799),(61,16912916633),(62,959381083127947397),(64,950348592085876873),(67,67103315818233075869073553),(71,14093884491596093382721),(72,74356280534699279129976981),(76,1139536613564719249),(78,38387564200851427920756801),(79,76473118411317473239703705),(80,130302598054029),(83,72846340961487382174638257),(84,74356059200793093166407842),(86,4422080338314117699579800034803847),(90,64985740238497216365363254),(100,1540284404982276118),(101,127558852305022),(102,3468280650071422443539),(105,124809201172684),(106,74357276821027540949966995),(108,11437661439067005837365),(109,8265100717857529208985),(111,8080498149338322731155),(115,2150145887743171632728846970822662),(117,1540300897656692758),(119,2040033),(121,4169401060404111065105),(126,1139547059999383758),(129,886461786031288140784654999584),(147,436899747228958745),(148,954862087519273109),(149,1013430326977274009),(150,7933032305682778603656),(153,1396149973036507155),(154,215421515034120604487434420228),(158,1012719580079057849254460727304),(162,314465182133603519358027694100),(163,14647106643980540108804),(165,1261055728781828116),(167,71335183677961896652873934),(179,15089945617330784911409),(187,118208238657671),(188,3468379716618840866835),(189,574473397090852727759310225545),(200,1031424932129874068),(204,1013430876867518624),(206,623994323909329235073576706212),(209,11806335077677747380245),(211,102266259734690),(212,38387564200843729393082421),(214,968374537346662550),(215,26297162157928485549711380),(216,2064480),(225,279807698323500492044639010848),(239,72544109479557728331432071),(242,106113140965521),(244,9334867748498441519252),(257,1071984270166966487),(258,959367338091946117),(259,38387896201692564689485856),(260,18611342099260499994968268333807779889),(261,10367642179909597126688),(262,38387564200851427920691238),(263,896314743211597958),(264,70126220901799928511389849),(265,117108928356404),(266,1139536611954204825),(270,1116971880009179217),(272,762659319474267695125717221380),(279,8449455562004655816817),(280,810742502202318980),(281,8412530547011919970436),(282,1026919682631049348),(286,1324087980348203014),(287,17614339990118186069326309215617474566),(294,8560329707621518287023),(296,105014636109975),(297,1080982120351137945),(298,1035927981732978822),(302,85771571437601),(310,968374537145360519),(311,138550679953495),(312,702645111263600673),(313,6287809439765410196378455652925462),(315,106114214813849),(317,11806425149670160539665),(318,1044962121102794887),(319,10940022939),(320,435580207154399965940830382033066233430045),(321,11806425167262682431505),(322,96725429056282854917668884),(324,13577871053491706396720),(325,1139548711078764750),(328,8892402627796626940069),(334,918838238302544004),(335,108203030288100962167349295),(336,995412629462950021),(340,8620910540316525224013882622099503),(345,14905469169393964777511),(346,631415919036265032420110344324),(347,131956026753228),(348,1044958821762605192),(349,140202431144086),(350,4685968444013389955127),(351,105016045478050),(354,9372026984762030350542),(360,3579082729298288107545),(362,38386863053417298377515028),(374,77077581330132535361192086),(375,1013428127954018461),(379,8458012418422712550114701357514758),(381,136905774383158),(386,1080982120351064196),(387,9335160511064274591891),(391,1866130252360779871084523250941964),(399,140204713115744),(407,14094852786408309579841),(409,16107708528),(413,104465886920854),(417,29319845686869884097708052),(418,8194407950801318875095517702299680),(420,1396149423549374486),(421,127008962699430),(423,57733181517058012800630920),(426,28412966809682178847457300),(434,14905446628856040898589),(436,1139547060267884750),(439,869298643609600157),(442,1139514621251829917),(443,1000352270494138392211066683424),(445,139101174472756),(446,6288121434509217922971171281100853),(448,1824030971037630470),(452,9408969986661927780404),(454,14905446628856175190060),(456,67128589915629615827394634609185783828),(463,1720444884026351671),(464,210015244501051),(465,123709353992340),(468,869299743725289634),(469,6494042136800291659911),(470,67132261031769992436841700808414363654),(471,1148522920622260386),(473,6937277362911205783909408464011289),(474,139650796011693),(476,75566055071188231870718099),(477,279807698175895012607363776544),(485,13577312602188096593959),(490,1139532216055480488),(491,1040455223410835663),(492,1491011),(493,887298196832829572),(494,896305396087570564),(495,950348591616016516),(496,124804368744580),(500,1459212463857246217),(501,8560226112736332939399),(508,1031448024021835924),(509,139104865886304),(510,1026937276964839556),(514,1468220762757849094),(515,29319919473846178935914516),(517,38386973832963681350492182),(522,117111143178387),(523,999917328669024391),(524,609136323133350497794323972231),(525,8560329705974398378119),(526,1035945575865442438),(527,139104865886334),(528,7785390790851347792020),(529,1396151622304178201),(531,120960574595205),(532,70126147105799939059515524),(539,3837386685925652897799),(541,15053020595190753755202),(543,923326993851793540),(544,2576106208444534829790038247866390),(545,932334193106534532),(547,986377388634980484),(548,10331293679543891730452),(549,119860593524899),(553,484580867950477526198262923972349360717860),(555,8560329701575210754183),(558,941346890590560388),(561,108312969576589),(563,631415616657159605632954941574),(564,34155733495845923638968337),(566,17614238568165740544017971682778382365),(567,479174070493839378320782106385083955093524),(570,1139540463332327612),(571,68010121102126211715170406),(573,886471457437845056170932953120),(574,1139536611954204808),(582,122607224619151),(583,1117019712993394712),(584,8781663607213365256334),(592,277330608654923736974124138512),(596,72846562295392469364818062),(605,981902930092851399),(606,56497869158019043824780075127055523860),(607,15384967400829514850324),(615,29318849450111458238210070),(616,436896997979660308),(618,756683909819277361),(620,122060220711091),(623,1139528367697477686),(628,1022438075987951764),(633,609131486396694052388878164023),(634,29319919527919614054105110),(640,122060220711062),(643,123709488226454),(644,132506654990502),(649,1010193228122421061514877747227),(650,41376562183308727587128935009516789815),(653,76775866352537745550262422),(654,1108007568553976006),(660,1044958823239434373),(666,1567305453124878364),(667,262472305979671133941301526556),(668,262471399174598936929398964252),(669,15369674915),(671,38387195225417763256680495),(678,123709353599123),(679,8560320698775479427205),(680,314470925933374897526504087590),(697,1139543212245557396),(698,188022595969049),(708,1008928926910300366),(709,1071984270166769830),(711,8117414155484079988869),(714,6247244620557996166058920242282516),(715,12987016787982040014877),(721,2576128492272046993798201285656620),(722,136349642924065),(726,15436906723),(729,2576145825245948874594892160344089),(730,6896266878942124191754822730432516),(733,7221231096757792477544315527307269),(739,1130533264211607716),(745,1000352269977598010409617891360),(746,886463599641382996314285588558),(747,9076811512392852275335),(748,6641530511650326749316),(749,1022593785491953435013056020567),(750,136354543050768),(752,139102919499972),(753,9335178533711067709628),(755,8560316187477793742984),(760,1000352270494138392211066626080),(765,1139527814249865237),(766,1108009218089869462),(768,616566985794377865346520776836),(774,117112082473093),(778,279807395833728110513388732462),(779,111225344864159680141066285),(780,139100368904339),(781,2150098845719558013830939430526982),(782,2576106206327918440218564071989270),(783,1000348642941646050462498267156),(784,38387195238940657437827097),(785,29319661129369800717606937),(789,1139547607136731190),(790,34156213156237184156049425),(793,1085493417432424617),(795,1108003719121936531),(798,1080994217999302828),(799,232759023736076107085114449942),(800,38386973832963681350492185),(804,1044931881915957393),(811,1860039978256965687),(813,1108018014988288207),(814,981900731069595794),(817,13245334262553636167702),(818,1144046262788341934),(819,32039153918684608174850087),(820,1148554259388358860),(822,9150544413602230616196),(823,38387564029689350561570836),(830,111225344855152483302383633),(831,3468379734762796032020),(833,945894393560867997995703713862),(843,12987016787980898795549),(844,1040449725516685447),(846,1878068121400131634),(859,1000352269977598010409483690016),(872,120410818715796),(876,1080982120216920217),(877,117110136406163),(879,1400689311288639550),(884,10330469431197724491796),(885,210023767433310),(890,119860794556561),(891,959367338091905177),(909,19647332235249081842401300),(914,1751936540138848260),(915,1121522215592165524),(916,8276094662233603991441753449431069),(917,1787965337157812228),(918,103366375415972),(919,33853833920188962826453008),(920,1823994134176776196),(921,1842008532686258180),(922,712789),(923,1769972931565568044),(924,14093884491596093415511),(925,12655038443398636167190),(926,77078245444448234050519202),(927,11843318661460032880688),(928,15237582613719651172374),(929,2435051291319650533380),(930,14905541226988472623148),(931,1441187619047645213),(932,3481873),(933,12987079838376621506589),(936,3449113),(938,3514649),(939,3547417),(940,1720444884026638383),(941,544757999337699798199070425220),(942,3350811),(943,1866192158128120523177374324523020),(944,1031441426616230041),(945,14093884491596093440065),(946,3514655),(947,3547423),(949,2576145825245948775514051426123793),(950,1139538264443338957),(952,120960574726291),(953,16711688304),(954,285879038751113741322322270426359037289875089757143106),(955,1783483730447679532),(956,911158025127196121707256872997),(957,131955623329879),(958,1842030525603495980),(959,14942340130748496445506),(960,16980385960),(962,11252991316006586122306),(964,1589803657367797780),(965,1044962121035686024),(968,3547445),(969,3383607),(971,3137847),(974,3547447),(975,16913187028),(976,11363649248705133256724),(977,3350845),(978,115465033918161135642271766),(984,3547457),(985,3219805),(986,9335083931176964456472),(987,3252549),(989,267919558568477607174841064820129082938210620164030496),(990,3318087),(991,127557309071495),(992,92368775725188),(993,954846144130785364),(994,14610298737421724516418),(995,8560325195776425787526),(996,138548264091780),(997,1143994578694602878),(998,127008492937426),(1000,21103786620225480697445307646606786604),(1001,29319587432472646057697300),(1002,968374535937269895),(1003,1080981019094589574),(1004,3514709),(1006,9335097462319832604836),(1008,3449175),(1009,8215138491070938470153360337158150),(1010,3514711),(1012,14362673237),(1013,131951194325124),(1014,8449568166842102784136),(1015,990909026547056753),(1018,1107989974220185750),(1020,3514721),(1021,4685968444012919971872),(1024,3416421),(1025,1044962118283944007),(1027,3383655),(1029,3449191),(1030,3481959),(1033,84628017354219986402648089),(1036,1108007568553975958),(1037,4685909893919564873760),(1038,15089733919008555704326),(1039,9076662876011016405140),(1040,2292174748148151892795913272614918),(1043,3481969),(1044,1031448573777354885),(1045,1661881595122647120),(1047,9334863232799689334808),(1048,1008886589873487968),(1049,96718751551107551914565649),(1050,626465669888815059372287918226),(1051,1085494518890045575),(1052,9335065928322052685958),(1053,38386973855492675073212436),(1054,8523538487),(1055,51177427936563469212387987540404125700),(1063,132505782591621),(1064,1085493419378909320),(1065,12618036868861837647879),(1066,1540282755445891091),(1068,628947897750361596845895303334),(1069,1013431976714281105),(1073,7121298999746992775313),(1074,111225344864161882050142253),(1077,1139535514053419196),(1079,15643410993787695775806),(1080,1335320),(1082,16980516928),(1085,136354073264332),(1092,19647332235249081842434080),(1097,116010624778388),(1098,7268841412844082880644),(1102,1116993323170717828),(1103,1139528367697264668),(1105,29318849481636657039179805),(1106,262471399174598938578800623644),(1108,572010483352510493),(1113,127008022667411),(1114,1013431426489106595),(1115,1139534415213011092),(1116,557140121105158535093331165341),(1117,13245334269153927553118),(1118,851250155071479861),(1119,125359158239381),(1120,38386863053417298511839264),(1121,75263823593770421912248452),(1122,1040449725516931225),(1123,123709353599109),(1124,1148541614467727558),(1125,38386973855493774584840214),(1127,876598),(1128,117108257243269),(1129,4686022490505305563183),(1131,1044949476652384391),(1132,125908511531156),(1133,7933059321779763331124),(1134,4685968436315331944470),(1135,1040457423171911813),(1136,13208440776058035019846),(1138,968373437029621907),(1139,103363288014900),(1140,968382783818088601),(1141,1950128462002356249),(1142,11843381704155617222678),(1146,16644120592),(1153,959372834039341206),(1158,810733705035423879),(1159,314473646274561299195126587417),(1160,314473646274736963220564008998),(1161,102770058275970783923052564),(1162,10330559516384881221654),(1163,12986944727638283509792),(1164,38387453493357689371549721),(1165,16711950504),(1166,1474612),(1167,8264843959344669401113),(1168,574473094121388434720839237764),(1170,10551960984264655446030),(1171,125909182669013),(1178,8302003219251651166355),(1183,1139540462795194525),(1184,9408663734191759048854),(1191,262474421489161483201370275844),(1196,76171440408285519812329668),(1197,1135039612349628552),(1199,16912916504),(1200,67),(1201,7637681711578803675270),(1202,1139534415078768836),(1203,16712122473),(1204,139650191073343),(1205,1108009217821393103),(1206,139103321653272),(1208,136349240836228),(1209,11363577191111498047513),(1210,16913473632),(1211,3579078225696647258134),(1212,240180014953544966570481205268),(1218,435582533445409076593525453312685498605600),(1227,127556637466705),(1232,8560302678328783331490),(1234,8781690632659889864870),(1235,1720444884026400827),(1246,15089828501747556081668),(1252,18777495616067495222851165422361100332),(1254,16712081472),(1256,124826276857169123924820030),(1258,1031445275242373253),(1265,139652339056725),(1266,1873533183141011485),(1267,12618036870511105556559),(1268,138003139313814),(1269,959370086870974611),(1270,1720444882952806462),(1271,14093884491595690663998),(1272,279807698323500494243930701892),(1273,1062975420436390052),(1274,28412966809682178847457288),(1275,990909028157915284),(1276,1540284404713701401),(1277,2398346975799809409046),(1278,8523364153084907806882),(1279,140202162667727),(1280,3383639),(1281,1265545583842869270),(1282,18740379584583234373206036),(1283,315810119202764022628278079755507928047648),(1284,7564052382712138514580),(1285,28412966787176825094217735),(1286,172882219992887137873398128228162129575989),(1287,14093884496544566927422),(1288,4990005140191114650248081272397877),(1289,959381083127873669),(1290,13023973324872827199510),(1291,8855405513423243591812),(1292,138003474981012),(1293,1396149973036736534),(1294,626472622134718654160500687036),(1295,3383679),(1296,117111747141780),(1297,84627943612266493228793864),(1298,117112082432133),(1299,117112082702469),(1300,111225344864159682825822285),(1301,16710893632),(1302,990909030104211609),(1303,4685968438514355142688),(1304,136903426236500),(1305,4686022487209253724189),(1306,1112516666678870180),(1307,16711139392),(1308,963853893275656326),(1309,8523129929066416734294),(1310,38387896273767753061204000),(1311,314473646385412920766806753312),(1312,9076843046387410665607),(1313,103366039601204),(1314,1855536379099480096),(1315,86441664509200697686990870),(1316,7932847631706153353351),(1317,139104864944192),(1318,1032256),(1319,14647097636781151133702),(1320,3416405),(1321,140204444401876),(1322,1062975421309026473),(1323,175926222905361),(1324,38387453493361539474243616),(1325,7933050311282242281606),(1326,120960574529683),(1327,1966243),(1328,14130642861308592652320),(1329,487302628465918862921509093492559708536876),(1330,4685909891720206098454),(1331,1387199404939059250),(1332,120960574963917),(1333,1121518367436087494),(1334,122060220317831),(1335,14093884496543291547703),(1336,3137857),(1337,38386973832963681350451225),(1338,38387453479834795660148768),(1339,38387896273750158727315488),(1340,10330613577174004998166),(1341,135802303979668),(1342,314470018906806646047871598609),(1343,21103786620222760761853058180589027350),(1344,76171514195260164309352596),(1345,11363577185613537116185),(1346,120960574726277),(1347,17114800296),(1348,136905774579798),(1349,16712007863),(1350,16711606441),(1351,1116976830227316788),(1352,210469454010749894714980565017),(1353,1261043633482833928),(1354,1135030266232430748),(1355,8855126288044705611828),(1356,262470492037476332793191841836),(1357,1139528367697559616),(1358,27808430090393216138551316),(1359,117110606307475),(1360,16712122537),(1361,968383332164452484),(1362,7748722306208515335563014614532116),(1363,1121512868334084160),(1364,120960709206164),(1365,34156213174254881670037540),(1366,1080986520948162764),(1367,1107989974219931795),(1368,14093884491596093440062),(1369,1139527817807241364),(1370,1139542661952815261),(1371,127557107761288),(1372,139654620438583),(1373,3416373),(1374,76171182117838041390915780),(1375,19647332230744382502076436),(1376,314470019017617731374681423894),(1377,1031445275242373267),(1378,117111746961555),(1379,15237582624166085640254),(1380,1139542661952872654),(1381,8892375584755768656008),(1382,8560316187473632854087),(1383,1031448024155627655),(1384,1720444883154198590),(1385,116010759012502),(1386,1585320401323089985),(1387,1531270607113969684),(1388,572010484359159833),(1389,1080987620258488526),(1390,8855446084306689687696),(1391,1724948479962685465),(1392,38385793119740276307656724),(1393,981902929958592674),(1394,87971467567237),(1395,2576145827361974932342054689685536),(1396,38385793119740276106379296),(1397,117111746961556),(1398,1445688469291941908),(1399,720660063086346385),(1400,106389641527148872808505361),(1401,87971199107217),(1403,720662262310830213),(1404,8301994206003068993669),(1405,1044961022799683748),(1406,13023838211936069525533),(1407,13208422760010325221414),(1408,1441221706257014832),(1409,124826276857169123925016614),(1410,34156139369260889183625233),(1411,572017632325673008),(1412,76171182117838041390874820),(1413,76171182140357687318487176),(1414,1139514621721690274),(1415,32040223973969267557703684),(1416,100617461989524),(1419,1585336894332993561),(1420,8191336271656999207062),(1421,11806488200064608370720),(1422,139653010940109),(1423,1396149973036736550),(1426,103366241001619),(1428,1139511323186667653),(1429,11437553318590417379366),(1431,999917327058518166),(1432,118209782268051),(1433,19647332235247982129446932),(1435,8449568166842706763911),(1437,959382179619610757),(1438,65893984233300869403254917),(1439,1044961022799421573),(1440,1585336895406874641),(1441,1585336894333091865),(1442,3579060210200840937497),(1443,16711139440),(1444,41542878107970445532528149560772698246),(1445,3468280650073100206105),(1447,11363577184513824161817),(1448,4685909890619016650777),(1449,38385793097219529056239648),(1450,15237582613718174720022),(1451,8449478080004202184840),(1452,382841706145816601),(1453,1265547233580154912),(1455,58337681351883070110957725),(1456,864776896871931929),(1458,13208364209916567248966),(1459,111225344864161882049978405),(1460,9187478468785342161058),(1461,4219246330294658315468693994274948),(1463,1031445275242807444),(1464,19647258394216945212899336),(1466,19647332181193240051105812),(1467,1396151622304055321),(1468,1787965337627713540),(1471,139652338819167),(1472,1040432131183157383),(1473,1080963426908545158),(1474,1585320400987488321),(1475,1873533183275270176),(1476,18135842874288826065534996),(1477,29319919505397767626555414),(1478,1139528367697231896),(1479,139104865665236),(1480,1144031964371361887),(1481,9224480046622218576019),(1483,8080633278769633886343),(1484,1396151622304178214),(1485,96718235024267886302036000),(1486,4685968444562810036279),(1488,139102516584605),(1489,7859245309593845407878),(1490,76169411045732989051043988),(1491,19647258394216945212899348),(1493,1013431426489106600),(1494,8523125425466923597956),(1495,1085495067840979080),(1496,7822122132367738052740),(1497,14093884496544566927454),(1498,74961075454363176883257360),(1500,139650863194285),(1504,127008694296791),(1505,1108003719121903763),(1507,1117010917370028164),(1510,314470321470415540720478142508),(1513,2040039),(1514,91819959591047),(1515,139104932397182),(1517,87971199107205),(1518,12987016787981905371153),(1519,8560316187478397616260),(1520,7822243731756700311687),(1523,8855473099851636269140),(1525,959382182505652377),(1526,8560320698771720708229),(1527,124807187701924),(1528,124806717800596),(1529,968391031027835033),(1531,1013430327111630998),(1532,1148541614467629206),(1534,1144019871287713966),(1535,136905708314793),(1536,1107986125795221654),(1537,14093884491596093177907),(1538,76473819180408546650243222),(1539,13208364209916567396390),(1543,117659959222405),(1544,314470925933311831188466696224),(1545,7748766888976957276835357435682910),(1549,1139546507558756505),(1555,963869838073323654),(1559,5172638446277990141194655717916862),(1560,103366241173637),(1562,14647012062339038109700),(1564,123314603042287727034376258),(1567,1585320401255964704),(1569,1720444884026662967),(1570,12987079838376621940768),(1571,1261054627055607827),(1575,32038784983802034472189980),(1576,936862535100989575),(1579,9408979024651468054709),(1581,11363649242107861958661),(1582,38386973864499874327928857),(1583,886440029462144621684131168357),(1585,7637744768020833730696),(1586,7859128224801036189853),(1587,12987016787981436035104),(1588,1396185707164639257),(1589,14130629332913497522198),(1591,1139542110049312935),(1593,1139516820879220884),(1594,13134568226422474448964),(1595,214020291254243630300654520572190951057104303491694596),(1597,17614157431096058850378155918396276740),(1601,131957302001805),(1602,1148550411634622679),(1604,990910129817165981),(1605,887312492832915590),(1606,136349240860804),(1607,127008023158934),(1608,118207567093831),(1609,123314344747336099095494722),(1610,1720444884026376251),(1611,122060220457095),(1613,127556637491281),(1614,9150584977888808198276),(1615,118211594346631),(1616,9408956502805040504967),(1618,1139547059999326365),(1619,1139540462862303419),(1620,1950076232515371016),(1622,1044962121573073032),(1623,1085494518219407496),(1624,136355616866513),(1625,74357129229057802105979026),(1627,1616826354777866278),(1628,122408425186410819356295234),(1630,9224480048822248685746),(1631,38387453493361538668937248),(1632,11474018942780788867080),(1633,29319587351400703724855321),(1635,29319919473846178935898120),(1638,19647332235249081641074710),(1639,7859209291242790887558),(1640,118211795656837),(1641,127008492937366),(1643,8560316187477793636484),(1644,1945608371512672288),(1645,373896278838049340145084588064),(1646,1085495066833854599),(1647,127557309087877),(1649,29319919527918515347783700),(1650,112713230590085),(1651,122060220588167),(1652,8523395679379461947524),(1653,68916594074382001775976583),(1654,123709689569415),(1655,257522057164172478927826354196),(1657,1396151622304153625),(1660,11437445232199360462895),(1662,1585320400517718048),(1663,11363937476332505939988),(1665,140202431144134),(1672,1139534415078654100),(1674,15680241429891131244592),(1675,968374535937269908),(1677,29319919527919614859411478),(1681,968366289130283062),(1682,13135149190774271000644),(1684,1144046262788169905),(1687,16712122597),(1688,14093884491596093464641),(1690,7637744759774295195784),(1692,87971199090823),(1695,756691059329900678),(1698,1108003720128938134),(1699,959366237707739270),(1700,122060220211335),(1701,272378244514564324466885181462),(1702,125908847091925),(1703,125908847075538),(1704,11474370266987869544486),(1705,34155954870289456265691158),(1707,13134590746619634556964),(1710,120960574963845),(1712,16711868585),(1714,10330613566177009647636),(1716,1441187618577842208),(1718,12544222866020157857817),(1723,120960574529669),(1726,1148545463832297679),(1728,1071984270166999255),(1729,11363577188362316300317),(1732,92919001432212),(1733,125908377288852),(1735,62871263855893024783581320),(1738,1108003719927685270),(1739,954862087519248519),(1740,38386973864503722820165657),(1741,1544801748974714930),(1742,117112082899092),(1743,108312164221061),(1747,1108007568553951367),(1748,1080994217999245484),(1750,1441205211435032624),(1753,107598567378292548068548676),(1754,9335137996365948010660),(1758,139102651064525),(1759,12987016787982039588881),(1760,1139527817807241369),(1761,1139528917520195737),(1762,1085495067438252168),(1764,138003609215111),(1765,28412044404934395033763862),(1766,11806208975238779346969),(1768,968374535467376775),(1769,1441221704109490201),(1770,1441187618913443865),(1773,968373436022988947),(1775,125908376780947),(1776,1071984270166909094),(1778,11437553318590417354774),(1779,11437553318590417379350),(1782,62871706577752443885592712),(1783,1085493418707820751),(1785,11806353092076257116189),(1786,1004416529646256264),(1787,7933032305682778628231),(1788,66498779337645340180627590),(1789,990910129817165977),(1790,1108007568822427798),(1792,70126147096801536703266948),(1793,1085495068646211720),(1795,125908376821907),(1796,87971199107207),(1797,16711983287),(1801,1144046262788145329),(1804,1720444884026613847),(1805,1040435979809603750),(1806,1013416029299310728),(1808,1148550411634393254),(1809,2576128490155799620174094440783916),(1813,76473265944715673285705885),(1814,7859069666459330330756),(1817,14094852773213029195801),(1818,999917328065290393),(1819,123709354033357),(1824,1116992771669549141),(1825,871543943833138935718927015968),(1828,1585320401457225760),(1834,1116979029519540358),(1835,1121493075581239449),(1836,8276094660117651752209828521984032),(1838,12876304794493026664514),(1843,32038674285319895036256262),(1847,14093884489946423287870),(1851,122060220588179),(1852,995408230879887496),(1853,959382183109771397),(1854,38386973832974677137874969),(1857,968389931113570457),(1860,119687567288493311217205314),(1862,120960574496901),(1865,135802303979653),(1866,87971199082632),(1867,16711983319),(1868,959354691828908165),(1870,968391028141875336),(1872,435579043897361968613270922097335309008913),(1873,120960709206149),(1875,1441221704109391897),(1880,15089914069593136472110),(1881,4685981958111477899312),(1882,11806353092076257017881),(1884,135802303979684),(1885,1035945575865442471),(1886,1860022383923339302),(1888,959370086871089305),(1893,1139511323186667673),(1896,9076667379610442629270),(1898,14093884491595489198127),(1901,1139543212245418148),(1906,119860593524904),(1908,59243416400319521383055493),(1909,14905446628856040955950),(1914,13134550211474074664996),(1919,1031427681043259561),(1926,6678405983748827086872),(1927,1932095923027591238),(1929,554659404806723919120503537800),(1930,11363649248705133297709),(1931,9408861899173171347606),(1936,596741507091464576815783280772),(1938,15089819494548301324294),(1939,14093884496544566591535),(1942,2576170584953502760916402861260828),(1949,1116978479696093205),(1953,136354475008087),(1962,139104865755262),(1965,139104865493118),(1966,9372053975570247237780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2717045 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9c3878d610f3d 0x18a410d8aaa954f 0x1a543c44af585ae 0x1dd651487748f13) (w 0x287c4138b1393de 0x1e1c3c68b15900e 0x1e362f685a90c8a 0x1f8a590cd511655)) (q (w 0x14545c680f90266 0xf641798b210476 0xe5c00285ed0c8a 0x3aea590ca8d09be) (w 0x3a4c13385e717be 0x217c1ac808914f6 0x3ad441983bf059e 0x335a591c39703ce))) (q (q (w 0x99c1148bdf1d76 0x22c3098bd31cae 0x203465c886e964f 0xffc55588e10c4e) (w 0xc8c75c85e7042e 0x2c9c16783c106b2 0x22c60d889f03c2 0x1b243528b23171a)) (q (w 0x184c5e98b21123a 0x265432283d90b5e 0x2a3426f8397000a 0x1542437c79d0f62) (w 0xf041b2823916fe 0x2c9c44f82cf03c2 0x1b245918b8d1836 0x16bc373861317a6)))) (q (q (q (w 0x2a3426f8397132a 0x14540f38b8c86cb 0x21bc1b2891d0be2 0x265454684df0f62) (w 0x21245894365800a 0x1e341b28811105a 0x358426f8995072e 0x1c7c54683d9000a)) (q (w 0xedc33586e701de 0x17b42d48645154e 0xf0635186c886cb 0x16be1f9860709ce) (w 0x13922f8c5591aed 0x1e3636a85431692 0x1df465f851314b1 0x1d9c6e981bd069a))) (q (q (w 0x212416982d70f62 0xe742b88d31160e 0x240447981e70c8a 0x23ec38788f1025e) (w 0x23fc38589050e1a 0x242437d890b17a6 0xbc408b83228a27 0x379c1988359123a)) (q (w 0x21243d8879d077e 0x13c3e08c4303ae 0x21cc0ac815311de 0x241447d86450a26) (w 0x1c2c38688f11216 0x23fc484870f0df6 0xc8e02f812f17a6 0x25aa1bcc3791239))))) (q (q (q (q (w 0x2c7a289c6b9098a 0x1c3c484486f8f3a 0x201c3fe87ba913f 0x2966322874d0eae) (w 0x2a9e1f3821f19dd 0x191456fcadf1885 0x1fee32287fa9627 0x2b0258fc6931479)) (q (w 0x2b062b4814103b6 0x39a590cc311239 0x241a073c2390476 0x17dc6f04b23913e) (w 0x2cb62048df6964f 0x16e259acbc10a51 0x12f22dcc62916ce 0x47c7164b3981f2))) (q (q (w 0x39ec5e187c0969b 0x1bd25aec4c51b3a 0x2d8e6ae807d0a2e 0x2d7427180551cf1) (w 0x1afc7728d4507da 0x2d7668184c513fe 0xf543dc846b0809 0x24042dc89090e6e)) (q (w 0x10c402a8d46880b 0x23f41f9860711b2 0x8e42e78b9d080a 0x1e7419a80510ba2) (w 0x1ffc411891d1092 0x2d5450884f31562 0x131427688f1072e 0x35140978a6b0abe)))) (q (q (q (w 0x242c3228b230d72 0x241c5e988ff16ba 0x135453a433587fe 0x21cc5b181cf073a) (w 0x13144788159060a 0x29ac2af86b91a8a 0x242c322866b1646 0x241c5e988ff16ba)) (q (w 0x29d45238e42880b 0x37340ec88fb0b6e 0x21cc2eb85a90bda 0xfb447e8767112e) (w 0x32245168d4707c6 0x2aa42718d4d1092 0x2ac43d387ff123a 0x28545aa8a11066a))) (q (q (w 0x191420288ef009e 0x157c0978b5d1216 0x1ae453588ff1a8a 0x23c41ff890717a6) (w 0x247219ac4c51646 0x48448e42ef85de 0x44e089891c8243 0x8ca180c3011239)) (q (w 0x1a8c35886c90b7a 0x27dc5428a2d09d6 0x182c4834233923a 0x88e111891c880b) (w 0x2472190c3211239 0x1fd448e4325864a 0xdb61b6891c89e7 0x247208dc11b1239)))))) (q (q (q (q (q (w 0xca448e4327864e 0x49618481248653 0x247208ec11d1239 0x41c48e410b8216) (w 0x43e087891c820f 0x247208bc1171239 0x8a448e41238246 0xbf617e891c8453)) (q (w 0x247218dc31b1239 0xbfc48e431d863a 0xdc61b8891c85ff 0x24721b9c3731239) (w 0xc24118422b8456 0x8d618482348463 0x24721c2c3851239 0x28b448e43838706))) (q (q (w 0x16f6396891c8b6f 0x24722e7cb291239 0x2fac48e45d19622 0x1fd65f9891c8e5b) (w 0x24724fbcba51239 0x300448e4a2d961a 0x2a165f7891c94d7 0x2472586cbf11239)) (q (w 0x315c48e4b11984e 0x2d76639891c9653 0x2472513ca271239 0x351c48e4b6398de) (w 0x2db6632891c96cf 0x24725b9cc891239 0x376c48e4b7b9916 0x2e361848e0096fb)))) (q (q (q (w 0x24725caccd11239 0x37ec48e41918322 0x29ee53d891c973f 0x24725d2cdf91239) (w 0x333c48e40db81b6 0x2ede1848d969753 0x2472094c3090251 0x3ae448e4205840a)) (q (w 0x2ef6602891c9777 0x24725dfcecb1239 0x2a448e4bc39eba 0x2d5e5ab891c8153) (w 0x3c825e2cf0d1239 0x3bfc48e4bc98612 0x85610a891c9797 0x2472592cb251239))) (q (q (w 0x1ed448e4ba19742 0x186630c891c8f6b 0x247259fcb3f1239 0xc240184bcf9d82) (w 0x7a60f4891c8063 0x20ba23ec47d1239 0xc24300482f8612 0x11e18480468c03)) (q (w 0x20d22ecc3090bb1 0x1dc448e48358612 0x105620a891c8ee3 0x247254fca9f1239) (w 0xc24490481f903e 0x2e5e1848b969243 0x24325c1cb831239 0x8bc48e490d8612))))) (q (q (q (q (w 0x4ae095891c845f 0x24720d6c1ad1239 0xc240bd407b80f6 0x224e449891c82f7) (w 0x2472048c0911239 0x1b6448e46f78dee 0x257e4af891c8db3 0x2472210c4211239)) (q (w 0xc2421449eb93d6 0x10a6472891c8613 0x316a36dc6db1239 0x2d3a472c3e715ae) (w 0x9401184db0d36 0x26245e9898089b7 0x26061798d82923b 0x175246fc5ab11bd))) (q (q (w 0x3ba256bc5a90c8a 0x299c6c54bd18222 0x1c3c4ce4a6795f6 0x8e41698b5295f7) (w 0x2474002899296a7 0x2f7e37f89dc97b3 0x1ab4584c4051611 0x2f963588a4297c7)) (q (w 0xc9a251c4a315b5 0x65a1b8c2ff06e2 0x2c342e241978a32 0x124c24e8bb48a33) (w 0x2ed62b48b0295b7 0x17fc4d282510df1 0x1aa42808d7d0cbe 0x103c36184ff0d5a)))) (q (q (q (w 0x266c6de89dc84a3 0x43c6608c68934b 0x4e4032802d191a 0x2b8c4ef8481085a) (w 0x13844d2866910f6 0x145c4cd88e301c2 0x116443d49a583b6 0x35dc3364be98a2e)) (q (w 0x2fae26289fe8cdb 0xcba071c0e302f1 0x38da0bcca1f1402 0x29a449a432f898a) (w 0x1f2249ac4c5002e 0x327c75187eb0e22 0xada49ac935098a 0x270223bc4770cd6))) (q (q (w 0x2f042bf88d516d2 0x144c1eb89c091ab 0x235423b43d7898a 0xf5e2628e3707ae) (w 0x140400b8b490031 0x35742ec81250a0e 0x11de19784c50d3e 0x30414e84630641)) (q (w 0x140466e805b0d16 0x175c2088d490d4a 0x1c544ee429d8962 0x17f425d850488c7) (w 0x12ee4b585d702be 0x9fc225857f0a41 0x1a7c0af83db0a0e 0x2fdc00a427f8976))))))) (q (q (q (q (q (q (w 0x7ea225c4110a0e 0x12c42d3871d053a 0x13142718d5d065e 0x36a437289dc853b) (w 0x64e0c9827906a2 0xb04056846303f5 0x664248866504ea 0x64c29082b70946)) (q (w 0x13f402a805b053a 0x138c092827f0896 0x1a7c35c86bf1aba 0x24d46a684c50976) (w 0x64e19783d70b96 0x642bf84771bf9 0x443b880d10a0e 0x112a008c193065e))) (q (q (w 0x21c427183db02ae 0x13140b28e8d0212 0x20cc4a94193865e 0x27743c987150f4e) (w 0x275c4ef886718d2 0x223427e885b1272 0x1ae435f832f0896 0x24d40c9801105de)) (q (w 0x148425480148333 0x169c21981ab0d02 0x15402d81990962 0x1314208844b09fa) (w 0x1a7c0c98011065e 0x4346bb86b912e2 0x43425d81930022 0x24d426281930022)))) (q (q (q (w 0x4626284e5065e 0x64289854b13b9 0x64e00885490a7a 0x258a0ccc51313b9) (w 0x6ae270842d1a92 0xada0fdc33312a1 0x152429e854b0332 0x1544ad41998022)) (q (w 0x64c008854b02be 0x1b1c20485070332 0x110a0afc4c512d6 0x102426281ab144a) (w 0x57c0b2841710e2 0x12c40c980110b02 0x18445d5415f8332 0x3c1ee83db0856))) (q (q (w 0x12c40af8015116a 0x14f42a481930332 0xdec52140118022 0x64e387898882bf) (w 0x1220ccc1a50a69 0xe9410641a5858a 0x1c4c4ee41ab8ae2 0x2aec528891284f3)) (q (w 0x18c430185c084ff 0xd24627429d87de 0x1ec43ce83bf1bce 0xd8c66642c1872e) (w 0x1a5448742ef85e6 0x2d52197c397199a 0x3846b2874d0ae2 0x1bec001899e8667))))) (q (q (q (q (w 0x2514077898f06a3 0xa6c11843d795f6 0x28d42e084e7006e 0x17221f7c6a10d46) (w 0x10d220bc60b0456 0x2f6a225c603109e 0x3bc4cd4477981e 0x12a64068afe8923)) (q (w 0x2cac32287991222 0x1c2c4cd44bb872e 0xd9410a899089cf 0x2f4c4c986fb133e) (w 0x134c4cd8491131e 0xdf210ac4e71332 0x2c1c42482cf0f3a 0x22c54486451886))) (q (q (w 0x2f4c4c986131542 0x854248898f1336 0x26744a284e71332 0x27c28a8990842b) (w 0x1bec4cc899f0c26 0x267410a897b0e16 0x25144cd8bd31326 0xd96546892a842b)) (q (w 0x266c387899b042a 0x1e6210ac8f9133a 0x44c0c1437d8952 0x12a608a8d8a8923) (w 0x10d4273c607120d 0x2043b083f309fb 0x1572289c53b1c0e 0x11fc007451588b2)))) (q (q (q (w 0x11b6293846c8a43 0x10c422d847f0cb9 0x1ab41f9860b14aa 0x381c29d8081098e) (w 0x1db429045358a26 0x139c3568431171a 0x144c04083f31212 0x14d470384c70a76)) (q (w 0x46c2d789068a27 0xada289c5350a26 0x249c2a48ced18a2 0x1fac03a8d4f07e6) (w 0x1486289860d1c0e 0x145229ac4a718a1 0x14042168ac90a2e 0x1d40ab8411165a))) (q (q (w 0x60405e82668a2b 0x116402f8061096e 0x27c3b08431152a 0x148428a80750c16) (w 0x353c3068e070fd6 0x27e1f985130952 0x256469781e50e45 0x11fc02f8ac9096e)) (q (w 0x381c3f58521084a 0x353c22c83f30c1a 0x139c21844258a26 0x381c3f58075084a) (w 0x27c1f985130c1a 0x1fac03a809f09fa 0x144c30683f31c0e 0x10ac03a83dc813f)))))) (q (q (q (q (q (w 0x22c3004425886a 0xf744b883e10862 0xfcc3968e070a76 0x27c30185130c1a) (w 0x18cc3468bc888ff 0x12a41f786c88953 0x381c30684250e5a 0x10c403085130a76)) (q (w 0xfcc04f860300ea 0x11fc00a854313ba 0x10942528d4f08b2 0x381c289860d0c06) (w 0x27e04f853b07e6 0x1574069862f029d 0xfcc3428a5481a7 0x1a8469789dc829f))) (q (q (w 0x362c016808d029e 0x129406984c70a86 0x10ac22c84b1096a 0x180c04f83f30862) (w 0x36f42f080d2811b 0x53e6f7860307e6 0x20c016817b1b15 0x964118417b87e6)) (q (w 0x10d434285c88463 0x180c1f9802d006e 0x230c4ee425991b2 0x96646c853b04b2) (w 0x13e44ee86030d91 0x234008814f04b2 0xa44118868e829f 0x32c401b84870f8e)))) (q (q (q (w 0x15cc31780fd0062 0x180c1f989dd0bc2 0x266c04f888d011a 0x3b6c4ee4037829e) (w 0x2a5201bc3f3006e 0x2f4c20e87170e16 0xde046814f006e 0x1dc14e88510ab9)) (q (w 0x362c2b983090d5a 0xdc004890d172e 0xde301809f07e6 0x1ab4264854f0249) (w 0xfcc01b84e309d6 0x5201bc603013e 0xf7c14e80771b8a 0x297435684c7171a))) (q (q (w 0xfcc29d84e313aa 0x2cda046c0370c06 0x19745c683df094a 0x180c1f9853b0992) (w 0x5425288d6829f 0x96634285c08463 0x4341ee83e10856 0x8c429d814f1b16)) (q (w 0xdc04685570a8a 0x112a0a7c3f30c06 0x2342a2814f02f6 0xde30183f3006e) (w 0x19741188b3f0885 0x2bac6c586d10d5a 0x1054301853b0242 0x34a046c3f3006e))))) (q (q (q (q (w 0xf7c21584e30962 0x14ec1ee843f0886 0xfcc01b84150c06 0x12b43df40d3811a) (w 0x1ab4513414f8462 0x53c069417b967e 0x180c01b817b07e6 0x4ec09c892a81a7)) (q (w 0x105c3448266829f 0x1b2402c8061120e 0x5ec22387bf0d42 0xdc06984150a76) (w 0x2182118c3f30c06 0x23ea0e6c1cd04ba 0x7340b9875719b2 0x19403b849310e6))) (q (q (w 0x23404f82310862 0x148c6c580e1124e 0x1efc25a84c709c6 0x14ec0bd80d3088e) (w 0xfcc3018037082a 0x34c22387bf04b2 0x14ec01b841502f6 0x197201bc60307e6)) (q (w 0xfaa046c4c9098e 0x2d5a069c44300ee 0x43c4b8417b80ee 0x266a0e6c191040a) (w 0x10143df42058ad6 0xfcc463854d12e2 0xdc4d589270946 0x8c40e388ac8463)))) (q (q (q (w 0x377a0e3c09f111a 0x1c429a4231821a 0x9663f6890680e3 0x9765008a1f0f49) (w 0x27c44681d1038d 0x47e08f8c8c838f 0x2772148c49d09a1 0x47c274429d8ab2)) (q (w 0x47e1f9829d1586 0xfcc2ab85591611 0x323208fc11f006e 0x47e118811f13aa) (w 0x22b4078829111e9 0x223401b89d7023e 0x5045b84231813e 0x32344f5893906b2))) (q (q (w 0x20c11581cd05b2 0x275c48388f500ee 0x71c04f888d006e 0x736118895300ca) (w 0x8ac4b8810f0a31 0x2c8c305817b0106 0xfcc29d8231039a 0x20646ca8aac82f7)) (q (w 0xfcc4f98a3508ca 0x182c2628d4d006e 0x102407e89dc839b 0x8c64cd89a50a02) (w 0x95c1188b311271 0x241c64680d1039a 0x47c456809f111a 0x266c46c802d1a9a)))))))) (q (q (q (q (q (q (q (w 0xb464640d182f6 0x34445f18d8a823f 0xdc1f9811f07f2 0x277208fc0d11356) (w 0xfcc08f84c912ca 0x24e2068c0d11356 0x38425c8ad3035e 0x17c03084eb09c6)) (q (w 0x35344cd81c707e6 0x17e1ff809f111a 0x14ec02f8ba909d5 0x116c585405f87e6) (w 0xdc1f9841708fa 0xfcc202842f120e 0x10c202fc05f01a2 0x1194585411f880a))) (q (q (w 0x241c305841708fa 0x34401b83f300be 0x128c202843480bf 0xdc1f989ab124e) (w 0x15d41d9417b81a2 0x49e3498126835f 0x28044038b6509dd 0x7362b386470802)) (q (w 0x101a118c0f506a9 0x8c41ff87ed0926 0x5ec07a80d1038e 0x4ec04f888d00be) (w 0x8c6483809f111a 0x8c2148c77d0e51 0x4b2118c17b0ad6 0x3f42ac84090bb2)))) (q (q (q (w 0x8c44cd88d91a9a 0x34404f83f3003a 0x47a096c9dd00be 0xfcc6a680fd0812) (w 0x13d208fc9dd01a2 0x962118c3ff0ad6 0x266c291823101a2 0x3460e3817b023e)) (q (w 0x3c406884930685 0x71c2918559115a 0x22344ee805f02f6 0x386429c40d1813e) (w 0x1fc43f28e49108e 0x191412e84f11a36 0x34a118cd530ad2 0xfcc29d860b1052))) (q (q (w 0x124c04c82b7120e 0x71c6df859d10ce 0x277401b89d702f6 0x142c3f8809f111a) (w 0x354c07088a509d2 0x15ac2248ad5170a 0x66c2ac8ac30276 0x272c4b783f309a6)) (q (w 0xdc4eb817b038e 0x266c4ee80311382 0x254c3f8874d023e 0x34e04f888d00be) (w 0x5cc13d813f0269 0x22b4078836302da 0x71c4b7895301a6 0x27c446812d00be))))) (q (q (q (q (w 0xdc4eb811f1336 0x5b2069c74d0f4e 0x277c2b48729137a 0x272c4b780f10e02) (w 0x4b44ee805f038e 0x47c4cd809f111a 0x1d3401b89d702f6 0x8c209ac0d30fe2)) (q (w 0x125445284c10276 0x277c2b485990b3a 0x1fc406981350e02 0x71c4e5896f09a6) (w 0x270401b89d702f6 0x22344ee805f0062 0x34e08f899b013e 0x4d62b4864504b9))) (q (q (w 0x12645b780e109a1 0x2154278894f0972 0x344064856b13f2 0x275c0bd812d1396) (w 0x277401889c1006e 0x34c500811f1336 0x4ec04f888d00be 0x27c446811f1336)) (q (w 0x17e38089dc8063 0xb4c3fc835d0521 0x28bc42383bf050e 0x242c322808f073a) (w 0x23fc47989010df6 0x227c47881e117a6 0xe82068c56b120e 0x22a444b40d38ae2)))) (q (q (q (w 0x227c4788b4d16ce 0x29843b1411f920e 0x5ee37d8906825b 0x47c04e8d8b11f9) (w 0xcd40bd890b0ae2 0x1c2c008890511f6 0x227c4788bd311fe 0xf5208fc907098a)) (q (w 0x13546a683f300e2 0x191404e8b0711fa 0x241447d890b066a 0x23fc385801102f6) (w 0x157c44f88f117a6 0x241c35c811f1b4e 0x8ca08fc909098a 0x1e04484417b8236))) (q (q (w 0xe540a682ee838f 0x96654389068467 0x34212ec7b101a1 0x2a2c2f585db0f4e) (w 0x242438589051722 0x23e44838bd311fe 0x242c0e388fb023e 0x97442440d184b2)) (q (w 0x23e45e988ff1562 0x47c5c8890b1212 0x34402781c711f6 0x241c44f88f104b2) (w 0x13c3858904809f 0x242a027c9071212 0x23fc0bd86fb0352 0x23bc2ac88f117a6)))))) (q (q (q (q (q (w 0x13c44b870b120a 0x227c08f88f91212 0x188443940d1920e 0x2f4c47f88ef01a2) (w 0x47c47c889f11e2 0x23ec48486fb1216 0x399a068c907038e 0xc169820d06b6)) (q (w 0x191457a8b07073a 0x23c448088fd1742 0xfc1958b91113e 0x34438589050fde) (w 0x242c08f8bd311fe 0x13c44b85590df6 0x241c0e388fb1212 0x241c06886bb1a5e))) (q (q (w 0xc441468676809f 0x241a068c36105ae 0x23dc39a88f91d2e 0xa3c1de411f809e) (w 0x374a0bdc2d70cee 0x2c8c47841c786b2 0x9ee1cd8ed484bb 0x1752146c2d30cf5)) (q (w 0x1bb439b86910f72 0xc8c27f428f992a 0x2b8214ec6b90a06 0xe5c6f9430986c6) (w 0xc8e0bb8d3e8623 0x7bc0a98ae50f81 0x5dc0f78d3f02fa 0x22f4485433583de)))) (q (q (q (w 0x6d21aac89f11e2 0x47c64183550646 0x241c54389090e16 0x348a0dac33511f6) (w 0x23841ff85051422 0x157c5d988431016 0x1b9435486cb053a 0x23c435c811f11fa)) (q (w 0x2f4c47f8645113e 0x227c47881b5117a 0x242c484870b120a 0xcd447d8907150e) (w 0x241c484870b0db2 0x13547598bd6836b 0x242447f870b120a 0x7ac478890717a6))) (q (q (w 0x23ec0da829d83da 0x1c2c48441b5866a 0x23ea1aac9070647 0x1f0214ec335053a) (w 0x135437a8b3d19d6 0x2a1c4858eb3059e 0x151c2ad84090c6e 0x242435c88ff156a)) (q (w 0x23ec08f804f17a6 0x241414e81b5066a 0x6d61aa825d120e 0xddc2dc89a706d5) (w 0x1ec441188450f46 0x203407c8c391972 0x167c2cc8811100e 0x311463387bb08de))))) (q (q (q (q (w 0x17b42d48a590c8a 0x2a6214ec80114a2 0x158c2b68a290b72 0x1d8c4138103134e) (w 0x1fdc3d88807143e 0x23cc48087fd0fe2 0x47c47e85ed0b52 0xa3454c43358c8a)) (q (w 0x1672146c56d0b26 0x269c146827b1392 0x203441188450b72 0x319c3dd829d100e) (w 0x24044008335188a 0x16a402788f711e6 0x191408f88fd0bda 0x1fcc40487ba84f7))) (q (q (w 0x16a42f6864504f6 0x24044838bd311fe 0x66c08f88fd11e6 0x242c1aa890509da) (w 0x21cc02788f704b2 0x21cc0e8825d036a 0x246c47d411f836a 0x239208fc907023e)) (q (w 0x200419a41b58202 0x349437242598fe6 0x1fa212ec6cb0d22 0x47e02788f7023e) (w 0x9ee4c08abb13c9 0x23ec484857117ad 0x9645eb428d9236 0x24245e988ff0b32)))) (q (q (q (w 0x78402788f70a5a 0x47c44b889f11e2 0x241448d88fb051a 0xb74027c9070646) (w 0x266a12cc2cd023f 0x15fc43d428d9572 0xc8e180815e853b 0x108219ac2290651)) (q (w 0x16dc21384eb112a 0x8ca1aac6f70236 0x22ec47042338392 0xdae0ab8a6c86bb) (w 0x74409c83a51409 0xd3e1a7833c86ef 0x13a0c8c191009d 0x18140274227844e))) (q (q (w 0xece5e5804e8743 0x267a124c249009d 0x2322002c98d000a 0x21402743d5881e) (w 0xfae58f8ce2810b 0x1eac52887510979 0x3e41f589850f52 0x1ef456b43ef83ce)) (q (w 0xac423c823d0ede 0x202c1a0812f0382 0x210c11b80510ece 0x34c404e820d1092) (w 0xbf44c885ed16fe 0x266449586bb1796 0x21fc0f38bd31326 0x1464cf839d042a))))))) (q (q (q (q (q (q (w 0x5ec3788c950b45 0x209c3d388491452 0x17b43cc87930f3a 0x8ac17889910662) (w 0x7a41948a43054a 0x23344ae89950666 0x2f4c4c989990c8a 0x263c028899f073a)) (q (w 0x1c2c02786fb0e1a 0x1c3c4a2821510fe 0x20945148a9882f7 0x114c555880105ae) (w 0x2b4464a89ef0c2a 0x7a62f685a90c8a 0x144195814f02f5 0x1bec385821510fe))) (q (q (w 0x263c3878945009e 0x29c40f440518e1a 0x2fa0a7c3971b9a 0x217c02a80c508ba) (w 0xafc163876b02c2 0x2dfc0ff80dd0716 0x90453586b3067a 0x16b40a7892b0d76)) (q (w 0x85c115831b1322 0x264c466895d132a 0x25140f3899f17a6 0xd644c7821510fe) (w 0x170a05fc8a1054a 0x17b43ba40c58c12 0x209c4f780c51322 0x1e9c3d68807143e)))) (q (q (q (w 0xe5c4878dcd0d22 0x26542e88b0d1256 0x2f4c4c9864512ba 0x2fa06ec21510fe) (w 0x2c543d640bf8452 0x19141cb8dcd0f4e 0x28e20a7c5ed0b52 0x904535834f00aa)) (q (w 0x2ffa0b0c31d0d76 0x53c4c880c50d42 0x2f4c4c9895d132a 0xe0c05f821510fe) (w 0x28b41c288a10dba 0x1441ac86e1119a 0x1c3c4a2870d131e 0x266402786fb133e))) (q (q (w 0x58449540c58e16 0x228405f80dd018a 0x1b741c18a2d070a 0x263c02883590dc2) (w 0x2334387870d128a 0x13c3858999042a 0xf5c028c6fb133e 0x31607c8b88817f)) (q (w 0x3761ac835100a1 0x37606e870f1289 0x37606e80ef131d 0xa0c167864910bd) (w 0x53e1cb81e71636 0x201c41680d1051d 0x1ec450f8abb13de 0x8dc0a787a70f52))))) (q (q (q (q (w 0xe5c32289950976 0x3460f382f316a6 0x3ac46338c9307dd 0x1fe453380bf12f6) (w 0x26543d487af1576 0x2d4c309864512ba 0x3bc4c781e705e6 0x2f4c4c9821510fe)) (q (w 0x1c3c4a286a30d42 0x13c37d899f00a2 0x138a05fc70b1332 0x14ac372897b0b7e) (w 0x2241348a070a46 0x2614167867310be 0x15b405f8b1b0506 0x19144ae899515ce))) (q (q (w 0x26441cb81e701ba 0x3bc4c780d10bda 0x14438789450c26 0x21fc02786fb133e) (w 0x26645e98993042a 0x2ffc351869f0e16 0x184c06885ed1322 0x13c077898f00a2)) (q (w 0x1c3c4a2821510fe 0x2f4c4c9870b1332 0x30e2028c6fb133e 0x1441b240bf9d62) (w 0x1d9c4244051809e 0x37663586ee81a3 0x13a0a7c5f9009d 0xd8c0a241618c22)))) (q (q (q (w 0x7a606d804e82f7 0xde41b6819716f9 0x2e7c1098b7b07b6 0x15720cbc11b0fea) (w 0x351428b8a7b06f6 0x240c0fc80591a92 0x46c0ab8d3902fe 0x7fe5cf87f508be)) (q (w 0x65c59d8e1d03d1 0x85408d84c503fe 0xca41bd807a832f 0x8a402741ff822e) (w 0x10b20ffc1ff0427 0x9a4027423d909e 0xb1e19a804e84d3 0x13a18dc71500f5))) (q (q (w 0x57c03d42238446 0xc6c41881070602 0x1cc02741ff83fe 0xc76304804e80e7) (w 0x3c4a125c24b009d 0x2423e83fd165a 0x13c03ac0750822 0x1ec2088501163a)) (q (w 0xcce0fa81570dce 0xd3e230845b0859 0x26bc1a8c70100f5 0x65c10a81ff0666) (w 0x8ae115804e832f 0x10642f482cb0161 0x65c0bb406380c6 0x3822058c21503fe)))))) (q (q (q (q (q (w 0x7fc0ab80b103f2 0xc0419240b1842a 0x28ec5d64197820e 0xb2e083832283ff) (w 0x2d5c1148aa319ad 0x22c30882771596 0x8542c880db0852 0x3622114c04f0162)) (q (w 0x140213bc335142e 0x1fac5518075163a 0x7d413b811702ea 0xdec52f80db0db2) (w 0x8a403d85910596 0x2c410a804f06a2 0x2c60ac8a6a80eb 0x36e0a9815712e1))) (q (q (w 0x13a0bac25f009d 0x7d40364229848a 0x91608b82c680db 0x5fc02c8be50a09) (w 0xb741d5405982ae 0x9de3558a4284bf 0x1d439a81e90325 0x1faa03ac31b00f6)) (q (w 0xbe69c8183005e 0x13a0f4c0311369 0x2a8402740a98152 0x6aa165c6b9058f) (w 0x183449081ab846e 0x2a84309808b0d46 0x27c4db8075009e 0x2f4c4e1871913b2)))) (q (q (q (w 0x1e7c38389e112ea 0x2a3402742dd8596 0xb74191c93b0637 0x184c02742dd8e1e) (w 0x55c5518d448667 0x3a740b28871016a 0x9d411a825e816b 0x1b1c49c425f80ea)) (q (w 0x1b9205ac2dd016a 0x9940274335879a 0x275c0d58a4884cb 0x1b412f8713091a) (w 0x26ac4ee809f136a 0x277c280818103f2 0x3a745518d450d7e 0x13c16e81570026))) (q (q (w 0x2d416e86991382 0x2d60b0843080db 0x6ae27688b303fd 0x13146de878d15c5) (w 0x1b7c50d41ff8822 0x75c0e7888084bf 0x9c448f888086a3 0x41c0e4801a84e3)) (q (w 0x7244564365822e 0x6c03c884c86db 0x60c0a881c903a6 0x6e0e2817d1a72) (w 0x2f541a086bb06d9 0x6c08d836517c2 0x1ea00dc1c505fa 0x13a00dc01b177e))))) (q (q (q (q (w 0xd4203dc2fd04da 0x3bc2d2426d8036 0x13a00dc26d0036 0x7644464247848e) (w 0x91c1a041d9915a 0xd4611185bc84db 0xd962c28587056d 0x13a1b6c5c70dc9)) (q (w 0x183c027426384c6 0x1fac38589708757 0x1c2c47143cd8f92 0x128a1ebc7c90fd6) (w 0x5c1eb43db8962 0xf5e2408be8802f 0x2f42128c58704a1 0xdc540407980f2))) (q (q (w 0xfe60e78d6887df 0x123a1fecbd3185d 0x35c06a440597a6 0x35e1cb861c81ab) (w 0x2a9a013c3d3004d 0x1d41aa43d38202 0x101e24e846886ab 0x136a20ac1e712f1)) (q (w 0x17b456b441781ee 0xb8e171804e8833 0x13a172c2e5009d 0x89402742e785ce) (w 0xba6174804e844b 0x13a175c2eb009d 0x182c027441d8bea 0x10962ff804e8843)))) (q (q (q (w 0x13a170c2e1009d 0x96c02742df85be 0x226044804e84b7 0x13a045c08b009d) (w 0x1bc027407f80fe 0x1de03b804e80df 0x13a120c241009d 0x8b402742438486)) (q (w 0x20e041804e845b 0x13a12bc257009d 0x99c027426184c2 0x8c639a8230809f) (w 0x1712133c3db0855 0xbac02744278456 0x10ae12485e48853 0x250a218c08b0861))) (q (q (w 0x2d221fc949013e 0xea45af40b58116 0x10ae362842a8887 0x196406583dd0bbd) (w 0x32e3e583e10fd6 0x32a1b7c24106dd 0x1f2c35e87eb029e 0x1f9c4248e328197)) (q (w 0x5bc011831487bb 0x1a6c2da416f81ea 0x111e045826487c3 0x99470d82250751) (w 0xe4c5ad813c844b 0x11261d0868e827b 0x7c187869b0ebd 0x3662011c023004a))))))))) (q (q (q (q (q (q (q (q (w 0xb744a540258ae2 0x69a187cbd3110a 0x1a0a225c2e705c2 0x2c62229c847101e) (w 0x1166222843d11c6 0x277c04c8669010d 0x34c44ee8867025e 0x1e7450f82830662)) (q (w 0x238c41688230f62 0xc5222dc39505e6 0x98c3bb8217149e 0xb5c1ad82370476) (w 0xefc67c8b99059e 0x1ec43ce87911b5a 0xc561ca82f303ae 0x36c11683f700f1))) (q (q (w 0x277c04c8669010e 0xc544248d3113ba 0x272c471808b0842 0x173475e407992de) (w 0x19f414186790f4e 0x1e4433849d05b2 0x23a203cc39508b6 0x5fc72a8411048e)) (q (w 0x245a043c08b02b2 0x2bb435b4099892a 0x22c0b0843288b7 0xa762c0829c88bb) (w 0x15645598c9f0cd9 0x4c463b445f898a 0x6d46228915026e 0x31a449c845f1312)))) (q (q (q (w 0x1e4452887f91602 0x1ec43ce87570ece 0x272c4248841108e 0xd6c4ee839d12de) (w 0x22a4456800306c2 0x31c02980c2836b 0x266c55c893880a7 0x1186084817c8187)) (q (w 0xf32232c07f15f1 0x11a674a818102aa 0xf32230c15108c1 0x1184232846900e6) (w 0x90404b844288c3 0x110e1748175018e 0x1f54232c1050799 0x1b2237cd1717b6))) (q (q (w 0x57419d406d80e6 0x3744232415d848e 0x11960ac818102fa 0xf3223cc1090799) (w 0xb142418a4119be 0x1b0c02485f30b56 0xa846bb447d881e 0x340c2a282b48543)) (q (w 0xf3215acbeb0542 0x22c0bf447f82a2 0x12361ca871a8907 0x162a247c2cf04c5) (w 0x1bda251c4130496 0x21410044a98426 0x1b2042c17f02fa 0x892036c009098a))))) (q (q (q (q (w 0x47c11a81a70606 0x924027826505c6 0x9245694225884a 0x2742256c159118a) (w 0x12c650f8ab11922 0x379225ace9908d1 0x20f44d744b7825e 0x9a412a8264897b)) (q (w 0xcec12081a684ab 0xc0e4a083af0606 0x12f2173c2e704d1 0xccc49686c90d6a) (w 0x55423f44bd8636 0x11fe25e89aa82ab 0x5a25ec21704c9 0x10a2006c00d0026))) (q (q (w 0x4e03b8161048e 0x5e0b086590945 0x15c0d3822304d1 0x641e640578486) (w 0x1722007c00f002a 0x98200ac3a10456 0x8ec792401980ae 0x7e423040578876)) (q (w 0x25c17282a283f3 0x89c2e14097844e 0x1fc1e642278c72 0xa6c134407380e6) (w 0x41c40f4295852a 0x1bc0ba415182a2 0xe0c1a8406f848e 0xd4623f898e8547)))) (q (q (q (w 0x2bda0b3c1670875 0x5dc1e6442983da 0x33f20bbcae51d2a 0x295c3bb4461892a) (w 0x311c09b8b790e86 0xa144b98961082e 0x8dc0ba428581f2 0x136e5ec89c289ab)) (q (w 0x7bc0458ae508d1 0x25e31c809688d3 0x1352173c22305cd 0xf946d944d5842e) (w 0x10cc2a088b889cf 0x12cc044885b03e6 0x8dc24744e9801a 0x12460f78490891f))) (q (q (w 0x13be167806504d1 0x5d2248c08b0921 0x95215fc339057e 0x218a030c26500c2) (w 0xdbc027433985d2 0xdbe17480890672 0x13c6174808904d1 0x2cba27cc13914f1)) (q (w 0xfdc0d544fd82b2 0x103c212808b0862 0x237a289c34b0496 0x132c18380cb045a) (w 0x1db4113800f034e 0x8a412585ab084a 0x2adc15b43078696 0x10940458d0304a2)))))) (q (q (q (q (q (w 0x115c1ef4251881e 0xf545fc8529099a 0x213a15bcbc1081e 0x22c10881ab1a06) (w 0x19645938017029e 0x6ae64286ad081e 0x8460068425056d 0x1b9c2d58d7d060d)) (q (w 0x32a15bc4250d7a 0x13a065c0770106 0xc1e0a782e10452 0x8ba1a5c4fb19c9) (w 0x13ca117c3791706 0x16446d43d582b2 0x1665cf811b0dc6 0x36f41b281ff0a39))) (q (q (w 0x2a8a0ffca5f0d7e 0x22c46885051d3a 0x3a1b2c4c502b2 0x8d40ba43df8a86) (w 0x1084116826888af 0x4641e644f38106 0xc1455783cc8233 0x5840458bae860b)) (q (w 0x75c0e5889a89f7 0x31c14c83a88a2b 0xa6617484430672 0x7040df80cf0319) (w 0x6361d289ee819f 0x2a620dfc4751b69 0x2afa19ccbcd0eb2 0x1b1c163444385ea)))) (q (q (q (w 0x2944142891488eb 0x1fcc3d887570f22 0x3e42ce8cc70ffa 0x105c0b9451783ce) (w 0x2de455d8a510ea2 0x174c20a87a90f56 0x110c3bf87c502ce 0x145a28cc0f903ce)) (q (w 0x146428ec56f092a 0x11d44b7832b119e 0xbdc10c83168a43 0x4dc5bc8abb075a) (w 0x3ac41e28ba70f52 0x1dfc3e281671532 0x79c07c84951872 0x59c7588ba6826f))) (q (q (w 0x145c2b781b91926 0xe3c1cc81b9826e 0x149407c81e70a42 0x25bc19588cf0a56) (w 0x11d4043888d08ea 0x29d424a81668433 0x34543d642f7997e 0x15b42c9898502ce)) (q (w 0x51450682f68a43 0x21c44645358886 0xf2c333453b88ea 0x86423a89d68a7b) (w 0x24e437d893c8433 0x2aec528841688eb 0x105409e87a9186a 0x1f140b38a990ba6))))) (q (q (q (q (w 0x14ac2928c930efe 0x2a441b080f90886 0x147409ec2f303ce 0x151e5ac84748a83) (w 0x26d43bb8a4f0fc5 0x10841ad823b0286 0x174c1df8b990662 0x1ec43ce8791062a)) (q (w 0xeec3fe82d705a6 0x1254323856f08c2 0xe540eb89cb05e6 0x3ac45278b328777) (w 0x1e4c5cc8cf90476 0x1dfc3e285d30f4e 0xbcc29585251926 0xeec2a4c39503ae))) (q (q (w 0x223404582511382 0x151c16589df1396 0xeee10c83d908ea 0x149422185210a69) (w 0xa458744758a56 0x11d42b687d08053 0x149433784430a6a 0xbda23ac3970a56)) (q (w 0x272c2b8800306b6 0x33340268ae885ef 0x192c6498eb10e66 0x3b408082f70c9a) (w 0x272c295852508ea 0x24e40eb839705e6 0x8641ec83bb0596 0x29d424b872e81db)))) (q (q (q (w 0xe5c2b68cbf0a7e 0x3b416589d68203 0x2124153886e81db 0x15b432a86f114ea) (w 0xdf44694219872e 0xbcc5e68cf90472 0xbde0a1872a854f 0x146a080cbcd0201)) (q (w 0x336a1bec40f0d86 0x2704657837d0926 0x2a6465c846b0202 0x272c33585911dd6) (w 0xe5c37382f312de 0x13fa1ddc3610116 0xd426581b30a3e 0x2d466b85e71962))) (q (q (w 0x1b0c2078513195e 0x270201ac08b02c2 0xd6c01a83bb054e 0x75c001835906c2) (w 0x25bc2698b51111a 0x149429580ed0e16 0x1c2c49c841f0a46 0x1d9c067403581da)) (q (w 0xce453a88490556 0x1b9205ac26b0ca6 0x25c71540cf8d56 0x9ae00689b50c5e) (w 0x12fc18c87a10051 0xe744ef40299576 0x3b438582a78dfa 0x3ac40148b868557))))))) (q (q (q (q (q (q (w 0x14ac2928c931532 0xb6c58340298886 0x1e0c28b8471092e 0x15b40a283610e6e) (w 0x25bc4e5866b0052 0xaac22186fd13be 0x1c2c0eb853b01f2 0x2c9a18cc03501da)) (q (w 0x270458382490c86 0x15c428b80b50412 0x14940cd8c930eba 0x25bc4e5866b0a56) (w 0x75c22186fd13be 0x9aa05ac53b01f2 0x1bc424b8867036a 0x2d42b68655197e))) (q (q (w 0xaac18c82a506ea 0x1bf44ef81d70a76 0x3b4291870b006a 0x1a9c1134035801a) (w 0x26d431786e51c56 0x17ba076c00d06ea 0x3ac454c88170202 0x25bc4e5852b0a4a)) (q (w 0xd6c1b082f30cd6 0x15c429f41018006 0x8643bf88150bde 0x1bf417989df0202) (w 0x272c29585251272 0xd40eb866b12de 0x125c1b0872e8203 0x194465f814514ea)))) (q (q (q (w 0x82622180290ada 0x17bc0a28eb1102d 0xa9c01482090ada 0x75c335896f1396) (w 0x3e437e89df006a 0x1bc20a2c1010a76 0x3b42b68655036a 0x514152839b016a)) (q (w 0x40437e853b13be 0xd42f5852303ae 0xc543fe8460816b 0x15bc28b888d0116) (w 0x272c2f58549092a 0x2d44eb803512de 0x4065018d6481db 0x270412885411119))) (q (q (w 0x275c4b789cb01da 0x14740144145816a 0x51449c853b01f2 0x2d44eb896f1396) (w 0x14941c781b88053 0x24e429d80f90a56 0x25bc4e58029072a 0x19e2014c0b513ae)) (q (w 0x4f42d884950c9e 0x209c44689b51506 0x1eb412882b71576 0x3b41e189c10f52) (w 0x25bc4e580350726 0x2d44eb802905a6 0x4c439240ed801a 0x25bc1f082210ed2))))) (q (q (q (q (w 0xbb478b413181f2 0x270420782490856 0x105c02181310bda 0x2aec528875102e6) (w 0x10543d487ab025e 0x14ec07c85eb0786 0xb4c07689390732 0x2d44eb80350052)) (q (w 0x2d42c883b70e42 0x1ae44b3402983ae 0x24fa014c0350052 0x10cc1ac8cb10d0a) (w 0x3234551893915c2 0x58422f8a5d01c2 0x1bf44ef8aa90be2 0x22340f38523001a))) (q (q (w 0xd601489891b86 0x262405ac1ff13bd 0x1c82014c0350052 0xd401480ed8dce) (w 0xa61658591076e 0x277a01ac62f0891 0x4f637e81319152 0xd8c2464145915a)) (q (w 0x51405a41b581e2 0x2d64c488ad1152 0x5164e085ed03d1 0xa4456852d0169) (w 0x16b406a40298596 0x36546de8d4d001e 0x2d626285d9024a 0x21ea06ac13913f5)))) (q (q (q (w 0x27fc15a866d15d6 0x6e600684c51942 0xa6165802913b9 0x4da0f4c1eb15dd) (w 0x125428c8399071e 0x1e4c06c84b0826f 0xe1c04b40d9872e 0x1e740998730812f)) (q (w 0x8ec3c38849075a 0x3641e9853f1562 0x16a417983970976 0x115429b41338bda) (w 0x5de04581768413 0x9341168bed04c5 0x16ac20d8859079a 0x86612486c7083a))) (q (q (w 0x23d443381f31bd9 0x29d41ed82cf05b2 0x7ce2af857f053a 0x14dc22784550cf1) (w 0x1eb4286857d104e 0x219c16c8ea714ea 0x26ac29181f310b6 0xe740cd896f1396)) (q (w 0x8a41ba886a8443 0x162c1338d81053a 0x103c5e084250406 0x88432186451382) (w 0x1c444eb888d0b4a 0x3416580291356 0x26ac7aa82cb13ba 0xb2c4ee82cb0052)))))) (q (q (q (q (q (w 0x88638889dc8407 0xb2c01482299356 0x36c0f78af2849b 0xa44d5829d0016) (w 0x29ba133c2cb0406 0x1e9c3258a1f1e5a 0x119449c83c314ea 0x99c43381d305b2)) (q (w 0x277c226800b073a 0x272c2af8583053a 0x80c0f7819b12de 0x9344eb80291356) (w 0x564237400b8596 0x14342be820884cf 0x82632287630cf2 0x4bc1048cd31381))) (q (q (w 0x1e4c50f88271bce 0xb641e187a70f5a 0xe7442d886703a6 0x275c0cd896f1396) (w 0x2c2d38493049a 0x7bc13389390a46 0xb2c10180291356 0x74e5ef89de8017)) (q (w 0xa416589ab0016 0x160c16a89de8017 0x223407883630abe 0x8644da4203915a) (w 0x283c54c89c10f42 0x2a444b986951e4e 0x39dc41a89890a62 0x14342be8a1f1576)))) (q (q (q (w 0xb543d387a91272 0x272c1ce8dd3036a 0x3c40ec836312de 0x2c10188ad111a) (w 0x275c37380291356 0xb2c4ee82cb049a 0xb2c01489ab03a6 0x7242af817a836b)) (q (w 0x22dc4c4417b873a 0x13f2104c0e101fe 0x287c50789c10492 0x1d1c59987a70d2a) (w 0xd8c5708939073a 0x17742d3424d93ae 0x5ec12681c503ba 0x22b429187110412))) (q (q (w 0xb2c4d581b50016 0x74c16589dd0052 0x2e01482cb1356 0x18a4581866708a5) (w 0x1fc43fc86cf074e 0xa651f8cbf0386 0x138c6ae89fd0169 0x3436384c51552)) (q (w 0x8641248b30816b 0x2aec3678594836b 0x2b7c3ca825f0c9a 0xbcc6348139074a) (w 0x2aa422f80e11272 0x66c4e585230ae2 0x2c4d5887513ae 0x2aec0d083128387))))) (q (q (q (q (w 0x4e41d287951b96 0x68607882f318d2 0x68405ac0b51271 0x22b40ed85230ae2) (w 0xb2c4d5888d0386 0x34c2dc853c8343 0x19142d48b0308a6 0x2932069ca1f0ae2)) (q (w 0x22320d0c00b0342 0x26ac0d0898916a2 0x209c14441c38596 0x1fdc167836d03bb) (w 0x2d0427983f7045a 0x5744338305093a 0x1914363837f06de 0x275c37381b51382))) (q (q (w 0x872104c00d0842 0xe2c1d48cbf012e 0x15c40e886450412 0x70c49c81b51382) (w 0x223400589530a46 0x6844c4852d115a 0x1b9c16589ab13ae 0x2d444d54097801a)) (q (w 0x4bc2f68c128387 0x287c11289151382 0x1fc40328757100e 0x3e42ce8cc70ffa) (w 0x344da89d71312 0x23d40f882988413 0x866249849d10ce 0x74400689d70412)))) (q (q (q (w 0xdfc0e189390ae2 0x26ac4c4852d115a 0x34a0e1c00b12a6 0x20c64640d38bda) (w 0x3412482251662 0x1914014859c8413 0x270410c80298bda 0x26d44eb89cb0412)) (q (w 0x70a10cc00d1272 0xb2c0d0888d012e 0x2a0a04bc00b10ea 0x1d3455d879304e6) (w 0x4e427c80c50e9e 0x292a062c1d105e6 0x2774165800b012e 0x37c57140978596))) (q (q (w 0x686231895281bf 0x25c07780970016 0x35740368478812f 0x70e4c484c509ca) (w 0x14b445681ed02ed 0x254c04b85230386 0x254c23189ab0016 0x1fec014400b8016)) (q (w 0xb2c00540978ae2 0x70e07883768017 0x26ac7ad888d115a 0x6d4104421d93ba) (w 0x87449c870104bf 0x2c4c526421d93ba 0x2d44e089d7076e 0x15c41f540b5911a)))))))) (q (q (q (q (q (q (w 0x76c4eb800b0c8a 0x262444689ab01e2 0x26ac05a8a4d04cf 0x8744e088ad076e) (w 0xa7c53140b593ba 0x1c0458989de843b 0x284a135c9d71382 0x13fc5e383d70106)) (q (w 0x24e43638ae31b2a 0x150c564855504d6 0x3d6a139c00d098a 0x22344e0827304ce) (w 0x2d605a88ad1356 0x277c0e1825f1271 0x22b44d580b50e02 0x26aa05ac9dd111a))) (q (q (w 0x190c56f41c384d6 0x103c3f7805d0b16 0x275c0e18c8f084a 0x26ac38089df0ab2) (w 0x70c22f89388387 0xedc4e580c48387 0x2d40e189890336 0x2702062c88d1356)) (q (w 0x6d43498a1f1766 0x2d0c10c8ce30fe2 0x275c00586e70ae2 0x3d6c49c81d101f2) (w 0xdfc0e18989018a 0x277405a89ab111a 0x201c154861e816b 0x1d343a98abb0f26)))) (q (q (q (w 0x2d2062c2f30e9e 0x151400740b584f2 0x155c00741b58aae 0x340dc8beb056a) (w 0x1114204823c8373 0x70e150808307ea 0x2d44ee81ff0e41 0x262407c8a9c8433)) (q (w 0x22340f3800b0432 0x8664d580b512a6 0x8f64ef81ff13b9 0x1e4441f425f9152) (w 0xb4c02180230fb6 0x1ba40b98b3905ae 0x1ea43a78495078a 0x2bf413f8c670b3e))) (q (q (w 0xd8c078825f1312 0x79c4b789cb0016 0x2772011c9d7111a 0xe7441d404388be) (w 0x167c61f813684bf 0x5ca09bc1e718ce 0x1e445288915050a 0x1ff43f987b10eae)) (q (w 0x10c4c480f9026e 0x86449c8023115a 0x25bc4e5800b13ae 0x223405a895303ce) (w 0x1bf44ee40239356 0x4de00580248087 0x22a40b9c04313bd 0x4dc4a9421992a6))))) (q (q (q (q (w 0x43456280de826f 0x327c5e383cd0a0a 0x70c09b89390d8e 0x22b426281b913be) (w 0x277a06fc00d0432 0x3e44ee86fd04be 0x79c00580df1312 0x26ac446802312a6)) (q (w 0x254c2318023816a 0x141c2fe800e816b 0x43600681a681bf 0x28b209bc00d075d) (w 0x3441c41a7801a 0x70e00688948373 0x33a210cc00d16d9 0x345d2425f801a))) (q (q (w 0x9ae006873c84cf 0xea2139c00d1779 0x343ad427f801a 0xa2600689a0850b) (w 0x2e8a040c00d0101 0x340484299801a 0xa760068aa28123 0xafa150c00d06a9)) (q (w 0x3411242a5801a 0xa9e006844a844b 0x2a200cc00d0031 0x3418140a9801a) (w 0x3600683648553 0xd8c0ec80d51119 0xaae17980b5115a 0x10d42e484b30141)))) (q (q (q (w 0x20c1fb822d007a 0x1ab464e403d8842 0x2f1c06f82030eda 0x28601180b50d8e) (w 0x282101c2ab1271 0x440948421007a 0xf9454c403d8046 0x294479387a109ba)) (q (w 0x1a5434d8a1f1576 0x1e9c3d485770afa 0x374c16a84431522 0x2c050c0f9073a) (w 0x2624446896f1396 0xd8c0ec80230022 0x26d44eb80b5115a 0x8c7aa8203007a))) (q (q (w 0xf64ee80230e22 0x5a4753821709dd 0x2aec3aa87a7169e 0x4e43ca879b0f26) (w 0x3e449c82f30846 0x124c0ee4129911a 0xf0c21a85c90f5a 0xb6404183f7045a)) (q (w 0x339c73b8867079a 0x270432281f310b6 0x4a414482c50092 0x275c1ce85a50842) (w 0x1bfc4ef80111312 0x2d4011803d0aa6 0x4cc2be821c8093 0x270440686450b52)))))) (q (q (q (q (q (w 0x108c2f584250f32 0x110c27689390252 0x2841b080f9073a 0x223401180111312) (w 0x2d400589cb12de 0x2d3c3bc84dc8143 0x1eb455d8a51104e 0xf0c34a86930f52)) (q (w 0x216c43382d914ee 0x10944e0864503e6 0x262407c800b0bd6 0xf444680230022) (w 0x317c4cb40f9816a 0x4a632285ed0cf6 0x4a44e0840f1669 0x1e9c3d68807104e))) (q (q (w 0x219c1e682d90786 0x4a642d8ce71cee 0x270420782490b15 0x4a40f986430c8a) (w 0x1244da80a101f2 0x1bfc4ef85a5073a 0xf401180b50aa6 0x8a01ec9dd13ae)) (q (w 0x8e4ee803d0e22 0x1b474e860d0799 0xf60458989098a 0x5fc025820f0b89) (w 0x56419f83e30a0a 0x3a0c0ae84dd0d8e 0x310c1c586931272 0x27043228ab11766)))) (q (q (q (w 0x15c401e84210a26 0x287c3f98a510116 0x310c06940498fe2 0x2a92025ca1f0c8a) (w 0x10c449c83e3074a 0x270420784250412 0x209c02489b50096 0x1fe45288801143e)) (q (w 0x166c3f987f10fee 0x15c401e89cb0016 0xcc06d40498046 0xba40f280c70306) (w 0x124c24e886703ea 0x12452640338116 0x72c01e80ff0066 0x254c4d589d7115a))) (q (q (w 0x1e9c18840338046 0x51411e836301b2 0x123201ec9c113ae 0x78401e898901fe) (w 0x161c22c403d86c6 0x26c25780c08093 0xb94024887b0166 0xaa415d82750402)) (q (w 0x5fc5db88a913be 0xedc0458253001a 0xf449c81590d8e 0x8c45689ab0066) (w 0x8c1288130801b 0x22b44d58033001a 0x4413d8988801b 0x22b400681a106c6))))) (q (q (w 0x169c0e2824c8067 0x2774011817b06d2 0x444c481d301fe 0x37c25585070342) (w 0x24e4363802302b2 0x36456800d0066 0xce4ee88ad027a 0xcc4a982790019)) (w 0x1c4400640339356 0x4b2006c9dd0066 0x1ca019c1d70ae2 0xf60c0817d020a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123159665344608),(1,572010483352567861),(2,1144053407936053374),(3,207993875794555023565875363844),(5,14429167669),(6,136353871527989),(7,14631420108),(8,15101255893),(9,132504104657031),(10,1085497267937902644),(11,140203907670151),(12,8560127016499953066036),(13,100609676443681),(16,1261025489527685125),(17,136353871495221),(18,4685909894467978453017),(19,32039855012066195602448405),(20,21103786607845174016140741836808831008),(21,124521868339641412000743429),(23,8855180337290299998354),(24,16644874453),(25,38387564200849228763365441),(26,9335137999664482746544),(27,16175112405),(29,139649050722388),(30,87971467567254),(33,17114792177),(34,2150158270771006118231380328521732),(35,1139537709519003701),(36,1148554258851422358),(39,127555161342088),(40,139104932773974),(41,7674638256168252833927),(43,144296839210550977012521007721243650236437),(44,9335160505017161687092),(47,17114792129),(48,8560325187529149284488),(49,4990044759108075236537775745466503),(53,28412966742131483441569812),(55,824255499839086727),(56,113812608000135),(57,10268852361),(58,12953264180),(59,1122439),(60,22655829106623151743419654751734171223064047968309),(61,118209782014004),(62,959381083127947397),(63,10268778629),(64,116008745582729),(65,1122437),(66,8265006121922510110868),(67,1117010917370077337),(68,1187977),(69,1253513),(70,117112150016204),(71,14093884491596093382721),(72,9076694401206528942132),(75,314470926044064373018454523936),(76,12987016787981905813536),(78,38387564200851427920756801),(79,15369674905),(83,72846340961487382174638257),(84,1107991623890296884),(86,4422080338314117699579800034803847),(88,9076766458802043297844),(95,18777495616067495222806128876532965422),(97,139654621479094),(98,67131713458705688051124431552608706580),(100,1540284404982276118),(101,127003392024702),(102,3468280650071422443539),(103,1139540462862303411),(104,3137823),(106,2398346975799809409049),(107,314466089639638480372145266710),(109,1117010915356762244),(110,38387896201690913408499734),(113,3468379716619109343251),(115,17614360242809067532637432951517421589),(117,1540300897656692758),(118,1117024664017174655),(119,2040033),(121,4169401060404111065105),(126,1139547059999383758),(128,240180014953576495066407682068),(129,886461786031288140784654999584),(131,84122639949876),(133,86321663205428),(134,12483674284),(135,117107988783156),(137,86321931657268),(139,84122639835188),(140,959350843269857414),(141,117108257234996),(142,86321663090740),(143,12953460911),(144,117108525670452),(145,117107988668468),(146,5756068780064155664437),(147,553996086655246361),(149,1013430326977044532),(154,124826276857168573766492182),(155,140200551833772),(162,1117019165720191081),(163,14647106643980540108804),(165,1261055728781828116),(167,16175145191),(168,9076662876009137332276),(170,100615582834820),(175,1139516820543406132),(176,1974505),(179,2292174755704676234238833057022001),(183,93097618525725993520513029),(185,16644972670),(186,96768164659336),(187,118208238690457),(188,1860069667755450433),(198,14093884491595690663991),(200,125906363514932),(201,139102449573972),(203,90170222338100),(204,12839366271999003828257),(206,623994323909329235073576706212),(208,16644841536),(209,11806335077677747380245),(210,9372026980363983839438),(211,139100905914420),(212,38387564200843729393082421),(213,1148550411634532505),(214,968374536339898420),(215,846835615589746799793427546137),(216,2064480),(218,121510330744989),(220,1139534415078260870),(223,626470506366942364320038092964),(225,887309742174822532),(227,1441255793130741785),(230,124825760307802113252712527),(233,16644841598),(236,1116978479695929377),(239,72544109479557728331432071),(242,106113140965521),(244,707149264204234897),(252,1013427027100229785),(253,16107044928),(255,1148557009308278997),(258,136353803935839),(259,38387896201692564689485856),(261,10367642179909597126688),(262,38387564200851427920691238),(264,140203236532439),(265,11074052148),(266,14362550358),(268,959364588843016244),(270,3991987216445864941503620972782266136431878188),(272,16644972769),(273,11611185204),(274,8523422688884007436341),(275,1139538264443338925),(276,16644972640),(277,15369281588),(279,72543998654944558195810356),(280,172882219891467664330930148580140991610902),(281,391848905400557597),(282,1026915284114505781),(287,17614339990118186069326309215617474566),(288,12282355879),(289,11745419399),(290,103364361756724),(291,12282290311),(292,15503646887),(293,15503515783),(296,1148549861878718617),(298,8560325178182092259462),(299,11208532105),(300,8781519478279179124878),(301,15637815461),(302,881489780646695517812570234948),(303,1040453574142902404),(304,127555161342116),(305,1044931881714614408),(306,127554490237064),(307,8117526774614909304884),(308,127555161325704),(309,9408965508355497320620),(310,1107986125593690247),(311,138550679953495),(312,1008892088639037473),(313,9335183005420361007156),(315,138001326964788),(316,16644972737),(318,1044962121102794887),(319,106115691372716),(320,435580207154399965940830382033066233430045),(321,11806425167262682431505),(322,66498779216022859259379844),(325,1139548711078764750),(326,139654621478967),(327,4259929638372505564529667108835480893705797676),(328,479136350120297425260026634645980542402589),(330,130307698565256),(332,959380530352267398),(334,118210855846020),(335,108203030288100962167349295),(336,990909028292042804),(337,139100503253044),(338,7047507517102942773384),(339,16174760113),(340,140200014872726),(345,14905469169393964777511),(348,1044958821762605192),(349,140202431144086),(350,4685968444013389955127),(352,71947041400341170785480792323603529750),(355,2040054),(357,2040023),(360,3579082729298288107545),(366,16711688345),(367,11879702673),(368,16174686383),(369,12953460909),(370,11879686289),(371,1085495065156059188),(372,12953460881),(373,16174817457),(375,19647332212729982784610326),(379,14647012062338903752708),(381,136905774383158),(382,12282388532),(383,12550823988),(384,12013690932),(387,132506654728328),(388,38385793097221177249865748),(391,136896043286552),(392,96718751479049958212427805),(397,2039991),(398,16712016101),(399,140204713115744),(400,103366039732276),(401,16913473590),(402,97867541938228),(403,846774597487591476),(404,103365100077108),(407,2576138386119663353243921593606166),(409,2040041),(410,9335178530961013350561),(413,104465886920854),(417,29319845686869884097708052),(418,8194407950801318875095517702299680),(420,1396149423549374486),(421,8228216243504421150853),(423,130305886830728),(424,15034138720),(430,38387896287281850947977286),(437,122060220342407),(440,842263300809064500),(441,139100906020916),(444,106115556941876),(445,139101174472756),(446,9371986444118107209878),(448,1824030971037630470),(449,139100905906228),(450,139100905775156),(452,9408969986661927780404),(454,14905446628856175190060),(456,67128589915629615827394634609185783828),(463,1720444884026351671),(464,16175145189),(465,123709353992340),(469,16712081641),(473,125906699345972),(474,139650796011693),(476,75566055071188231870718099),(480,16712007891),(485,13577312602188096593959),(486,9798992004),(490,9076766462650870865972),(492,1491011),(493,15101280465),(494,1945624865395105817),(495,1139532216055480524),(500,1459212463857246217),(503,9298280535365206507668),(508,1441187618577842201),(509,139104865886304),(510,631425591586592153365460287678),(514,127005405511704),(515,4169401061503622676497),(517,38386973832963681350492182),(524,886463600268612827217258004558),(527,139104865886334),(528,1908965),(530,1908967),(531,1044961022799544372),(532,869281050014056581),(539,3837386685925652897799),(541,15053020595190753755202),(543,864775247806234688),(544,2576106208444534829790038247866390),(547,127554490237081),(553,129359748680723983330164806),(555,68915265746658213221138485),(557,67128305961886399807326534551321444372),(558,132505111412889),(560,1585329197751590944),(563,631415616657159605632954941574),(564,123707340333209),(566,2150175606465101724096830399414301),(571,963870386554085509),(573,886471457437845056170932953120),(574,9372026980363983839378),(575,15033172055),(577,10268885140),(583,1044925282630639655),(584,123705595469876),(592,277330608654923736974124138512),(593,130857454854279),(596,959367336212602932),(598,127008022913177),(600,1022603457747123634779745738814),(602,959367336682528904),(603,11437661439067005837362),(606,127554490007589),(615,29318849450111458238210070),(616,436896997979660308),(618,96766150369317),(620,122060220711091),(621,126458200227942),(623,1139528367697477686),(627,107598567378292548068614221),(628,8560302682177610686609),(632,127556302176401),(634,29319919527919614054105110),(637,132505447014553),(640,122060220711062),(644,132506654990502),(649,127008962699417),(650,105563586043937),(660,1044958823239434373),(668,262471399174598936929398964252),(671,38387195225417763256680495),(680,314470925933374897526504087590),(708,1008928926910300366),(711,8117414155484079988869),(715,12987016787982040014877),(722,136349642924065),(726,15436906723),(729,2576145825245948874594892160344089),(731,990909030103982132),(732,911231467481445198121057140781),(733,7221231096757792477544315527307269),(734,103366375276596),(743,1139511321575858228),(749,1022593785491953435013056020567),(752,139102919499972),(753,9335178533711067709628),(755,8560316187477793742984),(760,139102516387973),(765,1139527814249865237),(778,279807395833728110513388732462),(779,111225344864159680141066285),(780,139098758209588),(781,2150098845719558013830939430526982),(784,38387195238940657437827097),(785,29319661129369800717606937),(789,1139547607136731190),(790,34156213156237184156049425),(798,1080994217999302828),(799,232759023736076107085114449942),(800,38386973832963681350492185),(811,1860039978256965687),(813,1108018014988288207),(817,13245334262553636167702),(819,32039153918684608174850087),(820,1148554259388358860),(830,111225344855152483302383633),(831,3468379734762796032020),(843,12987016787980898795549),(846,1878068121400131634),(876,1080982118807576628),(877,117108995416116),(885,210023767433310),(915,1121522215592165524),(917,1787965337157812228),(920,1823994134176776196),(921,1842008532686258180),(922,712789),(924,14093884491596093415511),(925,12655038443398636167190),(927,11843318661460032880688),(928,15237582613719651172374),(929,2435051291319650533380),(930,14905541226988472623148),(932,3481873),(933,12987079838376621506589),(936,3449113),(938,3514649),(939,3547417),(946,3514655),(947,3547423),(949,2576145825245948775514051426123793),(952,120960574447668),(953,16711688304),(955,1783483730447679532),(957,131955623329879),(959,14942340130748496445506),(962,11252991316006586122306),(964,1589838292453859348),(965,1044962121035686024),(968,3547445),(969,3383607),(971,3137847),(974,3547447),(975,16913187028),(984,3547457),(985,3219805),(986,9335083931169112621080),(987,3252549),(990,3318087),(991,127557309071495),(993,954846144130785364),(994,14610298737421724516418),(998,127008492937426),(1001,29319587432472646057697300),(1003,1080981019094589574),(1004,3514709),(1006,9335097462319832604836),(1008,3449175),(1010,3514711),(1015,990909026547056753),(1020,3514721),(1024,3416421),(1025,1044962118283944007),(1027,3383655),(1029,3449191),(1033,84628017354219986402648089),(1037,4685909893919564873760),(1038,15089733919008555704326),(1039,9076662876008936013876),(1040,2292174748148151892795913272614918),(1043,3481969),(1045,1661881595122647120),(1047,9334737104521325355032),(1049,96718751551107551914565649),(1051,1085494518890045575),(1054,8523538487),(1065,12618036868861837647879),(1066,1540282755445891091),(1074,111225344864161882050142253),(1082,16980516928),(1085,136354073264332),(1092,19647332235249081842434080),(1097,116009483796532),(1102,1116993323170717828),(1105,29318849481636657039179805),(1106,262471399174598938578800623644),(1108,572010483352510493),(1113,127008022667411),(1119,125359158239381),(1120,38386863053417298511839264),(1125,38386973855493774584840214),(1128,117108257243269),(1134,4685968436315331944470),(1136,13208440776058035019846),(1139,103363288014900),(1141,1950128462002356249),(1142,11843381704155617222678),(1146,16644120592),(1160,314473646274736963220564008998),(1164,38387453493357689371549721),(1166,14227914836),(1170,10551960984264655446030),(1183,1139540462795194525),(1191,262474421489161483201370275844),(1199,16911859736),(1204,139650191073343),(1205,1108009217821393103),(1206,139103321653272),(1208,136349240836228),(1210,16913473632),(1211,3579078225696647258134),(1246,15089828501747556081668),(1254,16712081472),(1265,139652339056725),(1267,12618036870511105556559),(1268,138003139313814),(1270,1720444882952806462),(1271,14093884491595690663998),(1272,279807698323500494243930701892),(1274,28412966809682178847457288),(1275,76169411045731338307141684),(1280,3383639),(1282,18740379584583234373206036),(1284,7564052382712138514580),(1285,28412966787176825094217735),(1287,14093884496544566927422),(1290,13023973324872827199510),(1292,138003474981012),(1294,626472622134718654160500687036),(1295,3383679),(1296,117111747141780),(1297,84627943612266493228793864),(1300,111225344864159682825822285),(1301,16710893632),(1303,4685968438514355142688),(1304,136903426236500),(1305,4686022487209253724189),(1306,1112516666678870180),(1307,16711139392),(1310,38387896273767753061204000),(1313,103366039601204),(1314,1855536379099480096),(1315,86441664509200697686990870),(1316,7932847631706153353351),(1318,1032256),(1319,14647097636781151133702),(1320,3416405),(1321,140204444401876),(1325,7933050311282242281606),(1330,4685909891720206098454),(1333,1107986125392363572),(1337,38386973832963681350451225),(1339,38387896273750158727315488),(1341,135802303709236),(1342,314470018906806646047871598609),(1343,21103786620222760761853058180589027350),(1346,124807187562548),(1349,16712007863),(1351,1116976830227316788),(1353,1261043633482833928),(1354,1135030266232430748),(1355,8855126288044705611828),(1356,262470492037476332793191841836),(1357,1139528367697559616),(1359,117110606028852),(1362,7748722306208515335563014614532116),(1364,120960709206164),(1368,14093884491596093440062),(1370,1139542661952815261),(1371,127557107761288),(1373,3416373),(1374,76171182117838041390915780),(1376,314470019017608721424500105241),(1379,15237582624166085640254),(1382,8560316187473632854087),(1383,1031448024155627655),(1384,1720444883154198590),(1388,572010484359159833),(1389,614071458125209349542170599505),(1390,8855446084306689687696),(1400,106389641527148872808505361),(1402,34156213151735781605679149),(1407,13208422760010325221414),(1410,34156139369260889183625233),(1411,572017632325673008),(1414,124805576818740),(1416,963868736682508340),(1417,38387564200849226280116249),(1419,1585336894332993561),(1424,103366039478324),(1426,103364630306868),(1428,9408979024651468054580),(1432,118209782268051),(1439,1044961022799028276),(1440,1585336895406874641),(1442,3579060210200840937497),(1443,16711139440),(1445,3468280650073100206105),(1449,314470925933212746498435309600),(1450,15237582613718174720022),(1454,1139516820878950452),(1456,864776896871931929),(1457,1139542110049198132),(1461,4219246330294658315468693994274948),(1465,990910129816969268),(1466,19647332181193240051105812),(1467,1396151622304055321),(1470,968358592548855860),(1472,1040432131183157383),(1473,1080950232232017972),(1476,18135842874288826065534996),(1477,29319919505397767626555414),(1479,139104865665236),(1481,9224480046622218576019),(1482,118211795263540),(1484,1396151622304178214),(1485,96718235024267886302036000),(1486,4685968444562810036279),(1487,990910129816936500),(1488,139102516387892),(1496,7822122132367738052740),(1497,14093884496544566927454),(1498,1022576860013929463193937829926),(1500,139650863194285),(1501,135802303840308),(1503,1139511321576022068),(1504,127008694296791),(1505,9372053975568166846516),(1506,5608481308422950846488),(1507,1117010917370028164),(1511,959370086669557812),(1513,2040039),(1514,91819959591047),(1516,1139537163924963430),(1518,12987016787981905371153),(1519,17114792161),(1523,8855473099851636269140),(1525,140202162692303),(1534,1144019871287713966),(1537,14093884491596093177907),(1539,13208364209916567396390),(1543,117659959222405),(1544,314470925933311831188466696224),(1564,123314603042287727034376258),(1567,1585320401255964704),(1571,1261054627055607827),(1575,32038784983802034472189980),(1581,11363649242107861958661),(1582,38386973864499874327928857),(1583,886440029462144621684131168357),(1585,7637744768020833730696),(1587,12987016787981436035104),(1594,13134568226422474448964),(1597,17614157431096058850378155918396276740),(1601,131957302001805),(1606,136349240860804),(1611,122060220457095),(1613,127556637491281),(1618,1139547059999326365),(1619,1139540462862303419),(1620,1950076232515371016),(1622,1044962121573073032),(1623,1085494518219407496),(1624,136355616866513),(1625,74357129229057802105979026),(1627,1616826354777866278),(1630,9224480048822248685746),(1631,38387453493361538668937248),(1633,29319587351400703724855321),(1638,19647332235249081641074710),(1643,8560316187477793636484),(1649,29319919527918515347783700),(1657,1396151622304153625),(1663,11363937476332505939988),(1677,29319919527919614859411478),(1684,1144046262788169905),(1687,16712122597),(1688,14093884491596093464641),(1690,7637744759774295195784),(1698,1108003720128938134),(1700,122060220211335),(1701,272378244514564324466885181462),(1705,34155954870289456265691158),(1707,13134590746619634556964),(1714,10330613566177009647636),(1718,12544222866020157857817),(1728,1071984270166999255),(1735,62871263855893024783581320),(1741,1544801748974714930),(1743,108312164221061),(1748,1080994217999245484),(1750,1441205211435032624),(1754,9335137996365948010660),(1758,139102651064525),(1759,12987016787982039588881),(1760,1139527817807241369),(1761,1139528917520195737),(1764,138003609215111),(1765,28412044404934395033763862),(1769,1441221704109490201),(1770,1441187618913443865),(1778,11437553318590417354774),(1786,1004416529646256264),(1793,1085495068646211720),(1797,16711983287),(1801,1144046262788145329),(1805,1040435979809603750),(1808,1148550411634393254),(1809,2576128490155799620174094440783916),(1818,999917328065290393),(1824,1116992771669549141),(1828,1585320401457225760),(1836,8276094660117651752209828521984032),(1838,12876304794493026664514),(1843,32038674285319895036256262),(1847,14093884489946423287870),(1854,38386973832974677137874969),(1860,119687567288493311217205314),(1862,120960574496901),(1866,87971199082632),(1867,16711983319),(1872,435579043897361968613270922097335309008913),(1882,11806353092076257017881),(1896,9076667379610442629270),(1914,13134550211474074664996),(1927,1932095923027591238),(1930,11363649248705133297709),(1938,15089819494548301324294),(1949,1116978479696093205),(1953,136354475008087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2717045 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c06d80730851 0x8c00681ed007a 0x10644da403d92a6 0x19c43de880b00f2) (w 0x2c1c1a28843092a 0x15c40018d310066 0x27746e1898903ae 0x2c27680871272)) (q (w 0x191400680231396 0x275c4d589df007a 0x10ec00f87328067 0x6dc2b280bb0172) (w 0x2642cd823b0286 0x1d243fc8b990662 0x1e9c3d687af0f26 0xbcc16c8283093a))) (q (q (w 0x5da00fc39503ae 0x113400f886703d6 0x2c02482bb10f6 0x24e401e89cb12de) (w 0x7e011800d010e 0x163c6318ca513b9 0xb3c43381eb0126 0xd643d38dad0506)) (q (w 0x36c1988ccd0f26 0x75c1ca801f025e 0x21c01e893905e6 0x275c011800d0116) (w 0x7e4d589c10066 0x32c4019c62f127d 0x44414e845d19ae 0x370c0458161020a)))) (q (q (q (w 0x1294204845c8097 0x1ce0a482f680db 0x166c3d3849b1d41 0xe5c0eb8a1516aa) (w 0xcc4da40798ae2 0x287c3ec8aa48067 0x316c1f387870f1e 0x5240398a4f0066)) (q (w 0x272c4b7850b00f2 0xd642b8839705e6 0x2774001835b06c2 0x1a3c34f85e28067) (w 0x63c26682a70a06 0xdac1f88a0912e2 0x21ec2c684350c6a 0x7a443380331962))) (q (q (w 0x370c4c489390016 0x329400183590096 0x3404389dd00da 0x277c0b080230116) (w 0x2b4475040339356 0x1e9c42488670936 0x2d54160858f0b36 0xcc09780db142a)) (q (w 0xd6c4ee8777194a 0xc29f835906c2 0x2c4ef83970ae2 0xbcc0cd89cb12de) (w 0x3404381d71272 0x10c011806d1356 0x12415d887a8067 0x7c019803c8093))))) (q (q (q (q (w 0x7bc0bb401f9382 0x7e011800d003e 0x335a019c5710881 0x370c0a481430702) (w 0x75c4ee8033068a 0x25bc00585710006 0x10cc249800d1396 0xe5c00f840f0046)) (q (w 0x26ac5e083da801b 0x10cc4ef8939001a 0x144c12884ad007a 0x103c01184250116) (w 0xca006c9d7003e 0x75c1be8493025e 0x11744ef893912d2 0x6ac256803d00da))) (q (q (w 0x7c006840f0016 0x25c2005c9ab0046 0x2c5e088370a52 0x22cc207800d0bee) (w 0x2552005c023003e 0x28c4494400d85ba 0x8e1b18310803f 0xae2005c2cb0015)) (q (w 0x11c4ee40338112 0x2c146403d9382 0x3c406288128097 0x5b42dd89bc80e7) (w 0x24e42ed874d0ffe 0x149c3bf843b00e6 0x25bc0ed80f10a5e 0x2c4cd85691396)))) (q (q (q (w 0x11444f840738b52 0x1e629c88a508aa 0x210c3ab87e1035d 0x10e439c80879092) (w 0x2c4cd89df1396 0x25bc03980788127 0x2c4cd87351396 0x19144ee87151356)) (q (w 0x1f944f340738b52 0x10041ae84530d26 0x24c03940998ad2 0x277438a89ab0132) (w 0x26d4005899b13be 0x2c4ee8b8f0062 0x11c5c789c1028a 0x2c4cd888d13ba))) (q (q (w 0x113c4f8407392a6 0x1cc4eb409388a2 0x26e72e853280e7 0x26a049c4550125) (w 0x28639a850d0ad2 0x7841b180f10721 0x24c03c877f0136 0x6643d987ce80f3)) (q (w 0x3ad41de81e3093e 0xe6c16981030796 0x209c17a8c071cce 0x100c3d8869d1016) (w 0x21244208843108a 0x1b34287873906ba 0x1cd405085b300f2 0x19142d4809315ea)))))) (q (q (q (q (q (w 0x114c3498f0e80f3 0x10042bc809386ba 0xc44da80790137 0x11c5c789c1028a) (w 0x266c4e5896f13ba 0x1cc4ef888d0016 0x49c5d9407393ae 0x254c38a89ab0ad2)) (q (w 0x26ac4e5808713ba 0x266c4ee89530e2a 0x20ac51440878016 0xc44da80870932) (w 0x254c38a89ab0ad2 0x2e3c0a28073111a 0x277402389c10c8a 0x277c4eb800b1336))) (q (q (w 0x223447583dc80e7 0x28bc410820c810f 0x1fbc01f85a5073a 0x22b42ac857b0b66) (w 0x272c043835b06c6 0xc44da8af5111a 0x27044ef8645171e 0x2774005899b008e)) (q (w 0x812039c07313ae 0xf44cd40878016 0x1cd44c4403d8016 0x1cc02f89528143) (w 0x19f407287428167 0x20946b2816f02e2 0x201440087570f22 0x79c22a845118ea)))) (q (q (q (w 0x366c06440b585e6 0x2d429c85110a1e 0x16a421b873505e6 0x2fa05ac141099e) (w 0x28145c483430726 0x32a205cc2f303ce 0x167c58287fd0e86 0x207421d8c390c4e)) (q (w 0x79c05c80f501ca 0x79c1b1863e8173 0x16745cd8d568177 0x1fc40b6830d0616) (w 0x1ec43ab88010d3a 0x3243f387df1402 0x16a429c85110a1e 0x2fe05d81e71aa6))) (q (q (w 0x253c3ab879102dd 0x1a6c26084c30ffa 0x2fc27a8d1b0b32 0x19f43a140bf83ce) (w 0x209c0b8802110aa 0x1fdc20187571402 0x39245c587fd0fe2 0x21c05f86270932)) (q (w 0x266c0f389cb12de 0x275c0a284d30016 0x21e01889b50b96 0x3160e684951489) (w 0x2c4cd813b010d 0x21c5a28988810f 0x2234005899b007a 0x2f7c039403d8166))))) (q (q (q (q (w 0xf1201ec03d1356 0x21d44ee40738e7e 0x1c447a14087807a 0x277401e800b1336) (w 0x2cc09d80ba8167 0x2c4cd8087115a 0x1c4401e40c7911a 0x31e4ee80c71356)) (q (w 0x82c4528a0101d5 0xe740a588cb0e9a 0x79c39a813b09a2 0x1d143298a7c81a7) (w 0x1a439587310eee 0x272c0cd80d281b3 0x2c4cd80c712de 0xf420f888d010e))) (q (q (w 0xf44ee83fb13ba 0x20740648e58818f 0x82c2018a010ffa 0x5c44fa874d0eae) (w 0x19e03380d88193 0x1043f387670381 0xd6c033874310a6 0xe7400180c906c2)) (q (w 0x25bc02389c10276 0x39407a80b31396 0x2c4cd89df018e 0x2774043888d03ce) (w 0xf2001c03d0452 0xe4ee80030dfa 0x6f454c81890a71 0x16e411c87670982)))) (q (q (q (w 0x12643ff8823057a 0x4d4322820d1092 0x16a455880971aa6 0x272c4b789c1028a) (w 0xf61d288cb0e6a 0x79413e8e9502c5 0x1674433849303ea 0x10943a087f11682)) (q (w 0x15ac01889b5007a 0x22c1d2832b1336 0x13da023c9dd171e 0x27b437882371006) (w 0x1e4c5008a1f066e 0xcd40848a1880cf 0x8d414d824b079a 0x3a341e78405009e))) (q (q (w 0x22b44338af10a46 0xc40b281ed03ea 0x27742b5808b171e 0x2c4cd800312a6) (w 0x12f418b4087884a 0x11dc4b880e10496 0x1fc40438e950306 0x275c21280670f0e)) (q (w 0xbcc195899b0ad6 0xc005808b074a 0x12e46e088ac80cf 0x277401e82bd0396) (w 0x275c03389c10c8a 0x266c2b58031136a 0xc00589dd171e 0x70c0f2403d949a))))))) (q (q (q (q (q (q (w 0xffc216886707ea 0xa46a58493093a 0x16a449c808b1396 0x19e3228031136a) (w 0x1aac145826d0531 0xcd444e82850d3e 0x19d429186251d1a 0x22b4433849d15e2)) (q (w 0x1fc404581ed03ea 0x15ac03340879046 0x22c49c84b5038a 0x27040a28a4d00cf) (w 0x22c01e8939044a 0xc4eb899b12a6 0x2c4ee8b8f0062 0x93c3578062807b))) (q (q (w 0x4244b88b810826 0x1b147468285113a 0x277443a803c80c7 0x25e171810c807b) (w 0x19145588a1f010d 0x275c4e081450716 0x91c00982250676 0x4240a689711272)) (q (w 0xc4468817f0302 0x17c5c7856b13be 0x4bc005899b13ba 0x254c009c0030116) (w 0x514033403d807a 0x266c49c82251382 0x2c4ee8b8f0062 0x254c00180130116)))) (q (q (q (w 0x219c0ea804680bf 0x254c00180130016 0x4e4eb89df00be 0x58c1da805d08ad) (w 0x79423b8e9507a2 0xcac00981f505d2 0xd644a9808b00be 0xc400189d7007a)) (q (w 0x277c00589dd171e 0x21d44a989dd0e02 0xe5c444401393ba 0x1cc415986f0807b) (w 0x3a402686cf143e 0x81c3d3821f0436 0x228c18488c105de 0xbcc0f083630046))) (q (q (w 0x42408c4023872e 0x4542f88284808f 0x22b44c4804d8ab2 0x22c454873513ba) (w 0x4c001800b1336 0x12e025893913be 0x2aec1778f150719 0x3a243bf87a9028e)) (q (w 0x158417981e10502 0x3ec22d405f8ace 0xd8c179805f0efe 0x6ca02fc5670ac2) (w 0x6142ac8a1d1906 0x372c4ee811506b2 0xe540a688ad199a 0x1644001856b0466))))) (q (q (q (q (w 0xbcc005899b076e 0x10c01880131272 0x28400981d70096 0x33a021c00b1336) (w 0x1bc1a0829b052e 0xaa402382e5048e 0x1b04746889d050a 0x138403840678116)) (q (w 0x254060406f808e 0x1224242826b05ca 0x5fc44e807d090e 0x19c07e84a700de) (w 0x802033c6d30116 0x22c25a8067009a 0xedc025804313ba 0x28400185910026))) (q (q (w 0x13a009c00b1336 0x30a021c4331a52 0x4c4d58bdf0016 0x27042a580628097) (w 0xb640e28c1113ba 0x74c25a81f710ce 0x266c0fc895306c6 0x22b404589d70016)) (q (w 0x12c00989ab08d2 0x2c4cd80a10006 0xcec5dc8234809b 0xdc0238247088e) (w 0x2c4cd87351312 0x12c6cf817f0e3a 0x26ac001808b1c06 0x1c2402681610026)))) (q (q (q (w 0xde00989ab009a 0xdc44e83f50141 0x13404581611c06 0xc005899b0096) (w 0x2672001c0131356 0xc005801380a2 0x1a5c1408a4c806f 0x1d543ab87af0ffa)) (q (w 0x24f44e983d91026 0x9a41678072808f 0xccc04584990c4e 0x26e41b185ed00be) (w 0x224416e809f12ae 0x24f44c6803b008e 0x15a44e289d313b6 0xf6439a85610ace))) (q (q (w 0x1bac148404797a6 0x1d5c1578a1f0ffa 0xd9c0358a050e9a 0x188c0a0881306be) (w 0x4d43a6404b81e2 0x18ac001404d82da 0x16643c48a3c80a3 0x13ac264812480bf)) (q (w 0x1cac1f9801d09c6 0x31403c87c5125e 0x24c4499816507b2 0x148c39a892917a6) (w 0x12bc253808c803b 0x24bc1f9843509c6 0x14bc293801d0bda 0xccc044805f0a46)))))) (q (q (q (q (q (w 0x101c071813f10ae 0x191402883630176 0x24f4498893b1252 0xf6439a80f10096) (w 0x26c200ec00317a6 0x2714187809f0046 0x2c4dd8bd9105e 0x12e0018bd307b2)) (q (w 0x4d45da832d1561 0x33fc0304051943e 0x124c272843301c2 0x1fc42cc859d0a46) (w 0x10fc2f680510f0e 0x28dc43c8a9b0116 0x2c36486a30e1e 0xccc179873517a6))) (q (q (w 0x17e02582330006 0x18e44382dd1299 0x19e4ab82dd1121 0x11b471182390419) (w 0x1fc42cb85990e96 0x10fc2f6809b00a2 0x18c033870f10f2 0x17c1b1835f06ce)) (q (w 0x1cd400183d90096 0x223c16e871e8097 0x12e00180470096 0x21dc16e88a91245) (w 0x74001804b127a 0x7601b8003008e 0x85c07087271365 0xd8c01e83090046)))) (q (q (q (w 0x7ec4ed8937130e 0x1cd4023801d138e 0x76001803707b2 0x223a011c70f0a29) (w 0x784011800d801a 0x76001801d03b6 0xc011c6b5058d 0xc6c001401d803a)) (q (w 0x11e37d898a807b 0x22ba00ec03d0039 0xc6c44c403d8e1e 0xf601e889a8097) (w 0x188445886fb115d 0xf45e988a71132 0x6a4458403d8636 0x228416e889b0046))) (q (q (w 0x2f4c453886d0016 0xc01e804b0006 0x74455800b1142 0x740058350803b) (w 0xf610a887e803b 0x16444ba870d0005 0x252a00ec003003a 0x12e5e989c30e1e)) (q (w 0x28dc0068b131275 0x12c18d8a2b0e1e 0x1784038800e801b 0xb1c3518dc080a3) (w 0x255c589887900bf 0x251c4aa89230df6 0x7418d804b001a 0x20f4002400d8006))))) (q (q (q (q (w 0x262c18d86fb1252 0xc0098735001a 0x2712006c1fb0016 0x24c437d81410816) (w 0xb1a025cbd30636 0x17c44240638d46 0x2f4c4d189c30096 0x1342fd82308097)) (q (w 0x1ab427140678336 0x2fa035c3f30b8a 0x2e4037c5610872 0x26e4038c5ed016a) (w 0x24f40a08d5300d6 0xccc39a89d30076 0x1ae0f3831b07b2 0x1884499813b00cd))) (q (q (w 0xc6c1ec81e700d6 0x15643f7803f0df6 0x26bc0d4892c80cf 0x2c00986fb00ce) (w 0x2af2033c0030636 0xfcc21a84e30d5a 0x1ac03889b680d7 0x1cd43f7803f00ee)) (q (w 0x354c4e783d90666 0x79c18d893b0282 0x10dc05c406b92ea 0x79c0a08d530bda) (w 0xd0c24987be80e3 0xfcc1f780e10fae 0x26dc037807080e7 0x1ac291855700e6)))) (q (q (q (w 0x25d449d81e70282 0xc6c1ec8067139e 0x3402587350666 0xc00e800b0026) (w 0x37943cb8e6e80cf 0x21da035c2f3072e 0x1914035406f80be 0x1c61e08dc080d7)) (q (w 0x1bc03881a91121 0x12c01183330636 0x19c001801d0026 0x1c7a025c00d0016) (w 0xedc001804b0046 0x1bec002404b801a 0x262c5e98bd900d6 0x2c0098735003e))) (q (q (w 0x1cd400f814d0006 0x25f4001800b0026 0xc00987350096 0x276a00fc00d0016) (w 0x2f4c4df86210df6 0xc6c49b404b93b2 0x344d4804b00cf 0xc00f800b0026)) (q (w 0x3402f888a801b 0x7400f89d9130e 0x2c00180130e6a 0x340778002801b) (w 0x20c03b83cc801b 0xc4e6800c803b 0x24ec3208974803f 0xdc00f800d0e16)))))))) (q (q (q (q (q (q (q (w 0xc3358b470006 0x7e001831b001a 0xde001870b0019 0xcac01b826f13c1) (w 0x2e00f800b007a 0x24ea00fc31b10ed 0xeac0058a8b0e16 0xc3818003001a)) (q (w 0xa1c30b4003801a 0x36120833c8017 0xf7a01bc11f012d 0xf6c656404b8aaa) (w 0x148c0708aa880bf 0x25aa035c16d0b32 0x1b0c0d2847d099a 0x22c212805e80df))) (q (q (w 0x278c4c6405f9782 0x1ce08f810c80e3 0x8ac1f98a35058d 0xc60188003063a) (w 0x1b6a03cca850b85 0x124c3e9407d8006 0x41c01a887d178a 0x6413083cd16c6)) (q (w 0xdcc070803905c2 0x2a1458683e3034e 0xc43178db5002a 0x5600183a10456) (w 0x661e6807f04a9 0x56001801512bd 0x10cc55b80bd15b9 0x9a41328061192e)))) (q (q (q (w 0x108404586d90032 0xc11581970a26 0xe6001895e806b 0x5401ac5910069) (w 0x43200ac88d007a 0x1c4c3da4061994e 0x1fe001895f0006 0xc43f80751289)) (q (w 0x20c03f80348107 0x90c1324035802a 0x2cfc00e83cd021a 0x2a1418082ff044e) (w 0x108401c837b0642 0x5443c80030456 0xc40504015806a 0xa5403c4015802a))) (q (q (w 0xc11582690526 0x2c9447383cc806b 0x1ca03cc00306f2 0x1dc17f8269006a) (w 0x8ac1bc822f0642 0x6fa01ac0030842 0x148c4ee862f070a 0x1ce00183a10456)) (q (w 0xbac134807700f1 0x1e600183a10456 0x277437e802513bd 0x275c039807912a6) (w 0x92039c939002a 0x5cc01889890a5a 0x9e44eb407993ae 0x22b403c895300ff))))) (q (q (q (q (w 0x1ce00a893900e6 0x109c542837b13b9 0x1fcc5288d6d07c6 0x13c4296886717ba) (w 0xc44c48035115a 0xc210822b0cd6 0x8dc47a8262806b 0x2dd408082cf05b2)) (q (w 0x1e60f38139072a 0x1fe401f846118f5 0x33cc59f879b079a 0xc9c17886af0602) (w 0xe1403c80e101ee 0x2624292852b13ba 0x108411589cb0062 0xc01a895303ce))) (q (q (w 0x108411580788107 0x21e001803512a6 0x43416f824304c5 0x89c00e8867079a) (w 0x1abc18080f3167e 0x27741c28327072a 0xc11583710842 0x254c041808701c2)) (q (w 0x5449c8073006a 0x3cec03c408387b2 0x108401a89530106 0x262400a81650456) (w 0xc03989390062 0x1cd474b8012802b 0x8ac3ee8bba806b 0xc30386c90d42)))) (q (q (q (w 0x1ce00a800312be 0x25ec31080471319 0x540398e970062 0x1e673e8012808f) (w 0x1e4529803100e1 0x1cc74b8031008e 0x1cd40094047802a 0x3a5c02384da80e3)) (q (w 0x11e00a8bd30062 0xc402380351251 0x1c3c4c54047802a 0xd401889430062) (w 0xc8200ac015008e 0xc19240358006 0x1ce0018a42808f 0x48203cc0030651))) (q (q (w 0xc08340838006 0x256001810e810f 0x48a04bc003022d 0xc17e409b8006) (w 0x28600182fe813f 0xe12059c00306f5 0xc1c140b58006 0x2ee00185b68173)) (q (w 0x2a5a05ec003151d 0xc2de40bf8006 0x30e00185ce8183 0x69a062c00313ed) (w 0xc53540c78006 0x33e0018b0c8193 0xe22069c0031621 0xc59440d98006)))))) (q (q (q (q (q (w 0x38e0018b5c81bf 0x1a072c003189d 0xc5b140078006 0x3c6001821881d3) (w 0x2dca079c0031641 0xc5be40f58006 0x3e60018b9481ef 0x29ea07dc003173d)) (q (w 0xc13340ff8006 0x40e0018bba8203 0x2efa082c00304e5 0xc5e141078006) (w 0x43e00186188213 0x2f3a088c0031741 0xc3b841158006 0x4660018a9e822f))) (q (q (w 0x6b2090c003103d 0xc44941238006 0x2460018090824b 0x4aa093c0030db1) (w 0xc08541298006 0x44e00181128217 0xde208dc0030235 0xc5c1412b8006)) (q (w 0x476001811c825b 0x1d2098c0030455 0xc0af40758006 0x4f600182768267) (w 0x6a09fc0030425 0xc150401b8006 0x51e00182228287 0x65a058c0030161)))) (q (q (q (w 0xc1d941498006 0x57600181908297 0x12420afc0030489 0xc0a841638006) (w 0x5a600182a282a3 0x1ea0b7c00305cd 0xc054407b8006 0x5de00184a88153)) (q (w 0xf5202cc00300b1 0x2b3c00c40038006 0x52609881490842 0x1a84081819d1469) (w 0x5438589ac82f7 0x5f600a89ab1352 0x5f40c0c7170441 0x47608e83cc82fb))) (q (q (w 0x6160be8e9713ad 0x6144cc80310ef5 0x4ac039417d82fa 0x5474b89aa8257) (w 0x61400a8000830b 0x5244b640018062 0x5f4335803900de 0x2a0a4c0010dce)) (q (w 0x2d4c1478799104e 0x1a542be8cf301aa 0x73c1cb8a0f1562 0x2e32281390cc6) (w 0xe5c3c984b70961 0xf8c79d84dc830b 0xcc27480e50a62 0xfe443382d702ce))))) (q (q (q (q (w 0x1e4c52887a71066 0x33cc06a8b530f2a 0x1a54366855f0afa 0x5941cf8a0f1562) (w 0x23740e783971396 0x1c544a986450272 0x23d4247403393ba 0x1e7441983f916ee)) (q (w 0x254c01988490f62 0x26244e089dd0e2a 0x5f41ec80310842 0x5240008e970262) (w 0x356050810c8067 0x19ac00086e700dd 0x2bfa019c03302fa 0x1be4888695196e))) (q (q (w 0x28d4081870d0339 0x26242108d2f0d42 0x34ba0a4c1310062 0x59e210813102f6) (w 0x5ee3cf8071171d 0x5f433580310292 0x6c2000c0330002 0x44ef80150dfe)) (q (w 0x26b2019c0151356 0xcc00089af0df6 0x140b34015802a 0xcc00a8e970e0a) (w 0x40be866b0062 0xe540e483c28003 0x474b8938800b 0x5f43358166802b)))) (q (q (q (w 0xc400a893909be 0xb415240018002 0x904064833d178e 0x4c404f89dd018e) (w 0x4363815d0296 0xa9200ac0011c16 0x904064833d0f86 0x52c098809f0062)) (q (w 0x2622016c00102ba 0x52c063802d0d76 0xc44c580310002 0x54018817a8003) (w 0x1b402540018002 0x275c446803901f6 0xb632d800e802b 0x564c480150079))) (q (q (w 0x28545aa874d00d5 0x24e41cb81390ae2 0x254c4cd898903ce 0xf3200ac9ab002a) (w 0xf32018c11901e6 0x11a019c0950136 0x482023c09b027e 0x11c5e383cd012a)) (q (w 0x27c363898900f6 0x48200ac99b002a 0x11c1e6809502b6 0x1ae363809f00f6) (w 0x1b9c036c66b0e41 0xa742f34015802a 0x22c0bf8087012e 0x32ba04ac00102c2))))))) (q (q (q (q (q (q (w 0x6413480cf014e 0x54c06d8097027e 0x22c04a816102ae 0x54076888d09a6) (w 0x25606889248033 0x16741e180b702e1 0x2d5450a87a70e9a 0x1bc2053c1e7072e)) (q (w 0x12842388473012a 0xe5c09c8ad9014e 0xf6429585711396 0x24e41cb81e71036) (w 0x1b449c89ab004a 0x254c00a80190dce 0xd4c0a3810c8033 0xf3404380f700f2))) (q (q (w 0x30c1e6402582be 0x2ff40124095821e 0x2234058800300f6 0x2772001c6e70d8e) (w 0x3172012c07b012a 0x94456839d0ae2 0x644a989ab0006 0x18f2001c99b002a)) (q (w 0x405986e50e26 0x13846fa804a802b 0x3fc0818147002a 0x746a2850113d2) (w 0x3e40598119053a 0x43424582588033 0x1b5436b8dc90b1a 0x51c0ba4025802a)))) (q (q (q (w 0x7f41e840b185c6 0x13840868051023e 0x13646e480ff06ae 0xa7426280751966) (w 0xf3400c805d0162 0x150c0ca801d01f2 0x432028c0b30232 0x1e4050825b059a)) (q (w 0x10cc21688bf0266 0x12c02884810916 0x2c402d829d004a 0x3e41e6801900ba) (w 0x40598119003a 0x14609f8078804b 0x2a401840b7879a 0xc604f86c700f6))) (q (q (w 0x1461e6809b00a1 0x3cc76880951761 0x1b1c03d80e302d2 0x26e0598075013e) (w 0x4aa054c12d016d 0x46402840838106 0x2de085811c80a3 0x166c4e08ac70fe1)) (q (w 0x148c0278adb084a 0x2cc37283c9078e 0x14a061c9d70716 0x124c43382e903e2) (w 0x1d44468b171682 0x2ac4158823e80a7 0x287c19b81c113de 0x1ff43f8879d0ece))))) (q (q (q (q (w 0x25bc09c83a500a6 0xfc03a888d1396 0x262429186e51906 0x275c088809b1272) (w 0x1a54059810f0152 0x10ea029c0010d96 0x287c26b83e5031a 0x1fcc3f88f2514a2)) (q (w 0x25bc029859919c6 0x262403a888d1396 0x44404d8939136a 0x43c054803f13ae) (w 0x436686930166 0x1d40e8888c80a7 0x33c2b88052819f 0x27744cd87131356))) (q (q (w 0xba46c740538006 0x2d04052849310ce 0x1d9c3fc81c1162e 0xe943778849108e) (w 0x33c03a888d0272 0x44404d8939191a 0x43c054800913ae 0x15c438989ab0166)) (q (w 0xc4cd89ab00a6 0x1a4015400993ba 0x10ec39983e310ce 0x67c50f842d015a) (w 0x85c293852f030e 0xdc23580e10902 0xd451980dd0dde 0x1b5c145813d1b92)))) (q (q (q (w 0x30c35586cb0daa 0xed402e805b0c7a 0x1dc20880250032 0x272c4b786e71b7a) (w 0x15c438988ad03b6 0x2cc028803f1356 0xe9403a888d0272 0x6600080311272)) (q (w 0x26c49c83a518b9 0x26ac2b880191312 0x266c4568075111a 0xe004800313ba) (w 0xa004c0b700e5 0xe00180130596 0x26d200cc1590211 0x10341e640258002))) (q (q (w 0x117405d8117011a 0x299424984fb1d1a 0xc0a689530a46 0x22b40f0814d1196) (w 0xc4a983970222 0xe439a8989111a 0x452015c9d70006 0x5bc063810d0142)) (q (w 0x3c2018c14f060e 0x53c183816f01aa 0x3ac2388784806b 0x1cec2ce82db1c92) (w 0x29c14382ad142a 0x24641cb81e701ae 0x15a44e5895314e6 0xac0a0832b07b2)))))) (q (q (q (q (q (w 0x554042402b8006 0x2f449c810702ee 0xe439a888d1312 0x13a029c02b0006) (w 0x14437280770d0e 0x14202ec161018e 0x13c34780770dc2 0x58402e82e10592)) (q (w 0x4142768b8f0676 0x31c028406982d2 0x1a2039c241048e 0x299446584930a46) (w 0x79c19d838b0276 0x13b45c7807312a6 0x1b5c02e40698006 0x45c00e405d821a))) (q (q (w 0x58402e82e1009e 0x5e43f885990a46 0x254c0f3856900d2 0x13b45c7807302d2) (w 0x275c4ee89390006 0x2ea015c0530056 0xb1c35180ff0dc6 0x17603180ba80a7)) (q (w 0x148c465812f0905 0x22ac1cb81e100ba 0x1c2c4a8888b017e 0xac03880390222) (w 0x270a02ec00309da 0x2542031c9550c42 0x18c38589bf0c42 0xac5e9800300ba)))) (q (q (q (w 0x1e7c385898680bb 0x13b4015807100ba 0x1c2c191405d8006 0xae015805d00ce) (w 0xb202ec73510f9 0x13ac35684c707da 0x1fc015402d8176 0x1b4015c02b0ee6)) (q (w 0x29fc48c40678dce 0x15a40f3814114e6 0x1a61cb802b0006 0x220c029c11b00a5) (w 0x22464d406d8002 0x212c1998cbf00ff 0x23841ff805304e2 0x2ac431688431016))) (q (q (w 0xc2b485ed0c8a 0x26e1cb802b0222 0x2f4c04d80531109 0x26c02988788137) (w 0x1b6033803900da 0x45c249801d0865 0x1fc429183ff0b3a 0x2d8444d8ac11a96)) (q (w 0x17b432281350666 0x25244a581110b52 0x1b40a0806900c6 0x2f4c01580030ad2) (w 0x24ba031c00100ce 0x7a036c0010636 0x24a00fc03900a6 0x1fc01440538bda))))) (q (q (q (q (w 0xccc18d893310ae 0xffc32285ed0c5a 0x1b62b4806d00a6 0xb1a03fc31b1245) (w 0x2d8403f806d05f6 0x19ac373871f0222 0xac0338063003e 0x2b34470401f8006)) (q (w 0x210c132880b027e 0x1544558808b046e 0x15a41cb806900ba 0x2474199897f1286) (w 0x13b4015806700e2 0x176000801f0006 0x13a030c0c700c1 0x36a4030824105be))) (q (q (w 0x2242cc842f0a46 0x124c1ff885d0fe2 0xa4029862d0bb6 0x17449481690036) (w 0x250c3cf85690666 0x19ac5e98be71306 0x1c448e897f0bda 0xc276802b00ce)) (q (w 0x3bd200fc001003e 0x210c4058c0709aa 0x19142b4825d1766 0xa609a87ff0bda) (w 0xa401383e902d5 0x1f1443387b705d2 0x1dc291852f1b7e 0x4d4560874d0fe2)))) (q (q (q (w 0x15a432285ed0132 0x25bc059805109a6 0x76c0a089771396 0x52013c111115a) (w 0x2b0421e86d70a46 0x2c43218e13006e 0x109403b84a3009e 0x9c4e0824b0dce)) (q (w 0x22b405980510cd6 0x1344e040158222 0x9fc0708e1b0276 0x27c039816901c6) (w 0x22b40ed80151272 0x223401289dd0222 0x7c03a802b0006 0x9e3878038802b))) (q (q (w 0x124c45781db0b39 0xffc35284330106 0x14c16383330112 0x9c6df89b710d2) (w 0x1fc438780010ad2 0x9e0138141026a 0x2f4c013870f1385 0x9c3878322804f)) (q (w 0x7c0158003002a 0x1cd40c9879e802b 0x5400f800309da 0x5423f8002802b) (w 0x4141248cbc8007 0xf34266815b1662 0x1b1c03d816901e6 0x6e200ac001013e))))))))) (q (q (q (q (q (q (w 0x604001401f8066 0x97c6a48a5a804f 0x3bc4eb40298f9a 0x2232013c0270006) (w 0xae456800302c6 0x29dc3d386950309 0x7dc43382d9000a 0xc01e888d024e)) (q (w 0x19140e4839d0cd6 0x1601280270bda 0xf4001805f1381 0x1449c4037911a) (w 0x2f52002c02b006e 0x2441e68e350b42 0x640a88123012e 0xc37386c702b2))) (q (q (w 0x223400283b7007a 0x1372002c00301de 0x39c1f1857d148e 0xb04528842d043a) (w 0x210462f8b9d0ece 0xb5c33188dd1092 0x4e46e9800b0966 0x169443388f507f2)) (q (w 0x272c00281651066 0x16a400180111312 0x19140378239136a 0x2e0008027072e) (w 0x1e9c50f8c030309 0x2e1cb80270016 0x23d42af88ed1065 0x335c00cc1390052)))) (q (q (q (w 0x103c5e084250a52 0xc008800b1382 0xf640028165004e 0x10ca005c0011272) (w 0x2f041ed85290032 0x17ac2f689c1081e 0x59401380030016 0x449c89b5000a)) (q (w 0x140e380148017 0xc2c881b10016 0x4fc03282a48023 0xcf40978bc71446) (w 0x31c45682410192 0x1ac00a80951312 0x1b1c04f83b700f6 0x6c400887ab0ea2))) (q (q (w 0x2c00280030b22 0x2e0778002800b 0x4c4cd4005800a 0x6840014005800a) (w 0x1600180ef000a 0x400180ef1369 0x219c3b589c08023 0x77c1ac81f7084a)) (q (w 0x15ec0e48115005e 0x1ac40928081003e 0x4a405d83a3022e 0x22344568397017a) (w 0x19ac38681111272 0x152c2698005004e 0x15ec5aa40138006 0xa7c30d816d0e9a))))) (q (q (q (q (w 0xf6432285a90cc6 0x22b40a089cb0022 0x594013811103b2 0x1449c801f007e) (w 0x9c322832f0006 0x4600289390282 0x92c20980430945 0x9c33586e7084a)) (q (w 0x514008401980ee 0x76400f80191382 0x5943868111115a 0x6c401380030026) (w 0x12008c0030b22 0x2c00889891c82 0x6c438681a08023 0x4600880030b22))) (q (q (w 0x219433340138286 0x62c0c482b10c2a 0x1d9c41381bd0382 0x83442488450802) (w 0x514322808f013a 0x272c19580271382 0x22b400d89b512de 0x6841ce857b0222)) (q (w 0x152c009888d0276 0x6c439a89890022 0x400280030b22 0xc00c801e8023) (w 0xc2c881b10022 0x2c00287351312 0x223435f80588007 0x16001803d13be)))) (q (q (q (w 0x28c02582df1a69 0x28840a380bb021a 0x1e402d86b10142 0x22c0888051022a) (w 0x13ac1f6808c8017 0x134c05e80fd0176 0x129c0578b6a8023 0x2e416f8011087a)) (q (w 0x804607800b018e 0xedc0458183010a 0x1426980bd09da 0x22344ef86ff0222) (w 0x19a2002c0030072 0x3a416186f90696 0x2d410082df02ea 0x36c0af813f018e))) (q (q (w 0x22c4ef86d30d7e 0x2ac524400b8006 0x22fc50e80c70486 0xf34257842d069e) (w 0x21c04b8201053a 0x2c024817f0226 0x277c09386ff0116 0xedc37e80030002)) (q (w 0x22340bd800313be 0x1601c80051312 0x277400180df13bd 0x104792400b9336) (w 0x2a4c6b281bb0876 0x1d942b7856509ce 0x1e6c5a588010eaa 0xbe41a4834d0f2a)))))) (q (q (q (q (q (w 0x392009c3950272 0xfe400982d305ae 0x4e1ca8cc31baa 0x139c6b28c3f00ad) (w 0x1d443fc8b7708f6 0x1ebc3c988071002 0x4c3d387a90f56 0x275c37f85ed1356)) (q (w 0xf642d286fd0272 0x277c4e581650b52 0xc4c4893913ba 0x2e0058005004a) (w 0x195c33f87a70345 0x4e1ca856b05a2 0x1a00cc003083d 0x19fc3a680cd0042))) (q (q (w 0x5042b580130cae 0x17b421b800783ce 0x2774012801913ae 0x1449c800b0e6a) (w 0x27744ef831f07b2 0x6d407a40058006 0xf3406c8b928017 0x27c1d8800c8027)) (q (w 0xcc009400d8d82 0xa9406040138d82 0xcf402a8137028e 0x3c400982470682) (w 0x34360809f008e 0x277406380148027 0x144ef800d1336 0x4c4c487350006)))) (q (q (q (w 0x172c2d6800513be 0x60008003076e 0x388428481b50201 0x32c264807d04ae) (w 0x160018035002e 0x2702006c00302e5 0x277c4cd800104a2 0x4e001800d111a)) (q (w 0x277c4cd8beb0015 0x1abc004400b8006 0x262128d810946 0xee4007824b08cd) (w 0x4340a3863b04c6 0xb4c47a80e5068e 0xfe41418287059e 0x66c0b289cb077e))) (q (q (w 0x103c4eb801303ce 0x1bcc3728661084a 0x1b4c006865f156a 0x277405a800913be) (w 0xe5400089c11336 0x112004c0031272 0x8461f846118ce 0x1fe45bb8a93188e)) (q (w 0x1eac3d787930ea2 0xf6409c80090f4e 0x448e89391396 0x2c00689d703ce) (w 0x2f7c4d540098026 0x2600189df0012 0x24744d583951985 0x270449c81ff0422))))) (q (q (q (q (w 0x344cd89df0002 0x59400481d9115a 0x264ee80030026 0x162406980c507f9) (w 0x21406c8031152a 0x140458017005a 0x223408d89df0d7a 0x44e083b70006)) (q (w 0x16004859109da 0x2772005c1110e45 0x2c100878b0022 0xedc212808b0306) (w 0x46c2c880011382 0x2472002c005111a 0x13b4000800502f6 0x282c54940058012))) (q (q (w 0x15ac00386570e9a 0x24e4004800509a6 0x1cd448e400587b2 0x160048001000a) (w 0xc00281d31355 0x4dc0b489dc800b 0x277c4e082491c36 0xc0008005013e)) (q (w 0x1616580708003 0x9940818243018d 0xccc163801d04aa 0x44f0807d17a6) (w 0xc4c6803b0006 0x400280010046 0x1418d8000800b 0x3149a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h60 h62 h64 h79 h92 h100 h108 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2717045 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z827 u79 79),Z1782,Z2684⟩,⟨⟨(R u100 Z182 100),Z3931,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u128 Z2890 128)⟩,⟨⟨Z479,(R Z4028 u20 20),Z479,Z479⟩,(R u121 Z1271 121),(R Z2218 u108 108),(R u128 Z3294 128)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4117,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1543,Z2413,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z906 u20 20),(R u100 Z1847 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z297 u69 69),Z3951,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),(R Z2034 u36 36),(R u121 Z2936 121)⟩,⟨⟨Z504,Z4049,Z504,Z504⟩,(R (R Z1336 u92 92) u122 122),Z2325,(R u128 Z3315 128)⟩,⟨⟨Z681,Z4133,Z681,Z681⟩,(R u15 Z1569 15),(R u128 Z2471 128),Z3602⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,Z967,(R u101 Z1891 101),Z2804⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R u121 Z3038 121)⟩,⟨⟨Z522,Z4066,Z522,Z522⟩,(R Z1391 u92 92),Z2359,Z3341⟩,⟨⟨(R u15 Z749 15),(R Z4151 u60 60),(R u15 Z749 15),(R u15 Z749 15)⟩,(R Z1630 u64 64),(R Z2588 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3909,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),(R u101 Z1937 101),Z2850⟩,⟨⟨Z459,(R Z4011 u60 60),Z459,Z459⟩,Z1215,Z2161,(R u128 Z3199 128)⟩,⟨⟨(R Z560 u79 79),Z4085,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1511,Z2383,Z3458⟩,⟨⟨Z793,(R Z4167 u62 62),Z793,Z793⟩,(R u101 (R u65 Z1704 65) 101),Z2642,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),(R u100 Z1796 100),Z2688⟩,⟨⟨(R u100 Z186 100),Z3935,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z2901⟩,⟨⟨Z489,(R (R Z4032 u20 20) u62 62),Z489,Z489⟩,Z1288,Z2222,(R u128 Z3298 128)⟩,⟨⟨(R u15 Z621 15),(R Z4121 u60 60),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1550,(R Z2430 u79 79),Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,(R u100 Z1860 100),Z2766⟩,⟨⟨(R Z323 u5 5),Z3956,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),Z2045,(R u121 Z2940 121)⟩,⟨⟨Z508,Z4054,Z508,Z508⟩,(R (R Z1340 u92 92) u122 122),Z2336,Z3319⟩,⟨⟨Z697,Z4137,Z697,Z697⟩,Z1580,(R u57 Z2490 57),Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,Z971,(R u101 Z1901 101),Z2813⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R u15 Z529 15),Z4071,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u21 Z1449 21),Z2366,Z3395⟩,⟨⟨(R u15 Z780 15),Z4155,(R u15 Z780 15),(R u15 Z780 15)⟩,(R u128 Z1642 128),(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨Z152,(R Z3916 u62 62),Z152,Z152⟩,(R Z1041 u92 92),Z1957,Z2858⟩,⟨⟨Z465,Z4015,Z465,Z465⟩,Z1225,(R Z2168 u122 122),Z3227⟩,⟨⟨(R Z586 u28 28),Z4090,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1524 u62 62),Z2388,Z3488⟩,⟨Z797,(R Z1734 u36 36),Z2646,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),(R u100 Z1800 100),(R u100 Z2692 100)⟩,⟨⟨Z262,Z3939,Z262,Z262⟩,(R u85 Z1103 85),Z2009,(R u57 Z2923 57)⟩,⟨⟨Z496,Z4040,Z496,Z496⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2284 37),(R u128 Z3304 128)⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,Z1557,Z2435,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,Z930,(R (R u100 Z1868 100) u108 108),Z2791⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3960,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1141 21),(R u100 Z2054 100),(R u121 Z2944 121)⟩,⟨⟨(R u15 Z513 15),Z4058,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1364 u28 28) u59 59),Z2347,Z3325⟩,⟨⟨Z721,Z4141,Z721,Z721⟩,Z1597,Z2554,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,Z983,(R u37 Z1910 37),Z2823⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,Z2112,(R u57 Z3124 57)⟩,⟨⟨Z541,Z4075,Z541,Z541⟩,(R u85 Z1481 85),Z2370,Z3434⟩,⟨⟨(R u15 Z784 15),(R Z4159 u62 62),(R u15 Z784 15),(R u15 Z784 15)⟩,(R Z1653 u92 92),Z2610,Z3707⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3921,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1053 21),(R u37 Z1961 37),Z2875⟩,⟨⟨Z471,(R Z4019 u20 20),Z471,Z471⟩,Z1235,(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4098 u60 60),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1532,(R u15 Z2392 15),Z3506⟩,⟨Z817,(R u100 Z1751 100),Z2675,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z900,Z1810,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,Z3945,Z288,Z288⟩,(R u85 Z1108 85),Z2025,(R u57 Z2927 57)⟩,⟨⟨Z500,Z4045,Z500,Z500⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2311 101),(R u128 Z3308 128)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4129,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u15 Z1561 15),(R (R Z2458 u44 44) u64 64),Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,(R u37 Z1875 37),Z2797⟩,⟨⟨Z377,Z3984,Z377,Z377⟩,(R u21 Z1145 21),Z2064,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z518 15),(R Z4062 u60 60),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1384,(R Z2354 u62 62),Z3331⟩,⟨⟨(R u15 Z743 15),Z4147,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1608,(R Z2563 u58 58),Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u101 Z1933 101),Z2837⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z548,Z4081,Z548,Z548⟩,Z1500,Z2374,Z3445⟩,⟨⟨Z789,(R Z4163 u62 62),Z789,Z789⟩,(R u37 (R u1 Z1678 1) 37),(R Z2618 u59 59),Z3713⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R Z2883 u64 64)⟩,⟨⟨Z475,(R Z4024 u20 20),Z475,Z475⟩,(R u57 Z1248 57),Z2213,Z3263⟩,⟨⟨(R Z612 u92 92),Z4102,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1538,Z2399,Z3522⟩,⟨Z822,Z1755,Z2680,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3780,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z828 u79 79),Z1785,(R u100 Z2685 100)⟩,⟨⟨(R u100 Z183 100),Z3932,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,(R u101 Z1987 101),Z2895⟩,⟨⟨Z484,(R Z4029 u20 20),Z484,Z484⟩,(R u121 Z1274 121),(R Z2219 u108 108),(R u128 Z3295 128)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4118,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1544,Z2414,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,Z920,(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R u100 Z2042 100),(R u121 Z2937 121)⟩,⟨⟨Z505,Z4050,Z505,Z505⟩,(R (R Z1337 u92 92) u122 122),Z2329,(R u128 Z3316 128)⟩,⟨⟨Z684,Z4134,Z684,Z684⟩,Z1571,(R u128 Z2477 128),Z3604⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,Z968,(R u101 Z1894 101),Z2806⟩,⟨⟨Z403,Z3989,Z403,Z403⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨⟨(R u15 Z524 15),Z4068,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1392 u92 92),Z2361,Z3351⟩,⟨⟨(R u15 Z750 15),(R Z4152 u62 62),(R u15 Z750 15),(R u15 Z750 15)⟩,(R (R Z1631 u28 28) u64 64),(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨Z139,Z3910,Z139,Z139⟩,Z1038,(R u101 Z1938 101),Z2853⟩,⟨⟨Z460,(R Z4012 u60 60),Z460,Z460⟩,Z1219,(R (R Z2164 u108 108) u122 122),(R u128 Z3200 128)⟩,⟨⟨(R Z564 u79 79),Z4086,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1512,Z2385,Z3460⟩,⟨Z794,Z1712,Z2643,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),(R u100 Z2689 100)⟩,⟨⟨(R u100 Z187 100),Z3936,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1081 21),(R u101 Z1998 101),(R u128 Z2903 128)⟩,⟨⟨Z491,(R Z4033 u20 20),Z491,Z491⟩,Z1294,Z2276,(R u128 Z3301 128)⟩,⟨⟨(R u15 Z622 15),(R Z4122 u62 62),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1553,(R Z2431 u79 79),Z3566⟩⟩,⟨⟨⟨Z61,Z3831,Z61,Z61⟩,Z924,(R (R u100 Z1865 100) u108 108),(R Z2777 u62 62)⟩,⟨⟨Z332,Z3957,Z332,Z332⟩,(R u21 Z1132 21),(R u100 Z2048 100),(R u121 Z2941 121)⟩,⟨⟨Z510,Z4055,Z510,Z510⟩,Z1341,Z2340,Z3321⟩,⟨⟨Z698,(R Z4138 u60 60),Z698,Z698⟩,Z1584,(R u121 Z2516 121),Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3895,(R u1 Z100 1),(R u1 Z100 1)⟩,Z972,(R u101 (R Z1904 u69 69) 101),Z2814⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3105⟩,⟨⟨(R u15 Z530 15),Z4072,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1452 21),Z2367,Z3417⟩,⟨⟨(R u15 Z781 15),(R Z4156 u60 60),(R u15 Z781 15),(R u15 Z781 15)⟩,Z1646,Z2594,Z3670⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3917,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1044 21),Z1958,Z2859⟩,⟨⟨Z466,Z4016,Z466,Z466⟩,Z1226,(R (R Z2169 u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z587 u44 44),Z4095,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1525 u62 62),(R u15 Z2389 15),Z3500⟩,⟨Z814,(R Z1735 u36 36),Z2647,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z873 65) 85),(R u100 Z1801 100),(R u100 Z2693 100)⟩,⟨⟨Z284,Z3941,Z284,Z284⟩,(R u85 Z1104 85),Z2011,(R u57 Z2924 57)⟩,⟨⟨Z497,Z4041,Z497,Z497⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2285 37),(R u128 Z3305 128)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4126,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1558,Z2437,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,(R (R u100 Z1869 100) u108 108),Z2792⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3981 u20 20),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1142 21),(R u100 Z2055 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z515,Z4059,Z515,Z515⟩,(R (R Z1365 u28 28) u59 59),(R Z2350 u62 62),Z3327⟩,⟨⟨Z722,Z4144,Z722,Z722⟩,(R Z1603 u79 79),Z2557,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3900 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,Z985,(R u37 Z1911 37),Z2824⟩,⟨⟨(R u65 Z437 65),Z4003,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,Z2117,(R u121 Z3132 121)⟩,⟨⟨Z542,(R Z4076 u60 60),Z542,Z542⟩,(R u85 Z1487 85),Z2371,Z3436⟩,⟨⟨(R u15 Z785 15),Z4160,(R u15 Z785 15),(R u15 Z785 15)⟩,(R u37 (R u1 Z1666 1) 37),Z2613,Z3708⟩⟩,⟨⟨⟨Z175,(R Z3922 u20 20),Z175,Z175⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1962 37),Z2878⟩,⟨⟨Z472,(R Z4020 u20 20),Z472,Z472⟩,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),(R u128 Z3245 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4099 u62 62),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1533,Z2394,Z3517⟩,⟨Z818,(R u100 Z1752 100),(R u100 Z2676 100),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z901,Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z289,Z3946,Z289,Z289⟩,(R u85 Z1109 85),Z2026,(R u57 Z2928 57)⟩,⟨⟨Z501,Z4046,Z501,Z501⟩,Z1319,(R u101 Z2313 101),(R u128 Z3309 128)⟩,⟨⟨Z671,(R Z4130 u60 60),Z671,Z671⟩,Z1562,(R Z2459 u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨Z378,Z3985,Z378,Z378⟩,Z1154,(R u57 Z2067 57),(R u121 Z3029 121)⟩,⟨⟨(R u15 Z519 15),(R Z4063 u62 62),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1388 u92 92),(R Z2355 u62 62),Z3333⟩,⟨⟨(R u15 Z745 15),Z4148,(R u15 Z745 15),(R u15 Z745 15)⟩,(R Z1627 u28 28),(R Z2565 u58 58),Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1028,(R u101 Z1934 101),Z2838⟩,⟨⟨(R u65 Z446 65),Z4008,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1205 u20 20),(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z554,Z4082,Z554,Z554⟩,Z1501,Z2375,Z3446⟩,⟨⟨Z790,Z4164,Z790,Z790⟩,(R u101 (R u65 Z1692 65) 101),Z2630,Z3715⟩⟩,⟨⟨⟨Z179,Z3927,Z179,Z179⟩,(R u85 Z1065 85),(R u37 Z1972 37),(R Z2884 u64 64)⟩,⟨⟨Z476,(R Z4025 u20 20),Z476,Z476⟩,(R u57 Z1251 57),Z2214,(R u128 Z3291 128)⟩,⟨⟨(R Z613 u108 108),Z4114,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1539,(R u15 Z2401 15),Z3524⟩,⟨(R Z824 u79 79),Z1758,(R u100 Z2681 100),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,Z830,(R Z1787 u36 36),Z2686⟩,⟨⟨Z184,Z3933,Z184,Z184⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u128 Z2899 128)⟩,⟨⟨Z486,(R Z4030 u20 20),Z486,Z486⟩,(R u121 Z1277 121),(R Z2220 u108 108),(R u128 Z3296 128)⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,Z1545,Z2420,Z3551⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u100 Z1850 100),Z2753⟩,⟨⟨Z300,Z3953,Z300,Z300⟩,Z1129,(R u100 Z2043 100),(R u121 Z2938 121)⟩,⟨⟨Z506,Z4051,Z506,Z506⟩,(R (R Z1338 u92 92) u122 122),Z2330,Z3317⟩,⟨⟨Z687,Z4135,Z687,Z687⟩,(R u15 Z1572 15),(R u128 Z2481 128),Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,(R u101 Z1895 101),Z2811⟩,⟨⟨Z404,Z3990,Z404,Z404⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R u121 Z3040 121)⟩,⟨⟨(R u15 Z525 15),Z4069,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1393,Z2362,Z3353⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,(R (R Z1632 u28 28) u64 64),(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,(R Z1039 u92 92),(R u101 Z1939 101),Z2854⟩,⟨⟨Z462,(R Z4013 u62 62),Z462,Z462⟩,Z1220,(R (R Z2166 u108 108) u122 122),(R Z3209 u122 122)⟩,⟨⟨Z565,Z4087,Z565,Z565⟩,Z1514,(R u15 Z2386 15),Z3465⟩,⟨Z795,Z1729,Z2644,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),(R u100 Z2690 100)⟩,⟨⟨Z188,(R Z3937 u60 60),Z188,Z188⟩,(R u21 Z1083 21),(R u101 Z1999 101),(R u128 Z2905 128)⟩,⟨⟨Z492,Z4034,Z492,Z492⟩,Z1296,(R u37 Z2278 37),(R u128 Z3302 128)⟩,⟨⟨(R Z643 u5 5),Z4123,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1554,(R Z2432 u79 79),Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,(R (R u100 Z1866 100) u108 108),(R Z2778 u62 62)⟩,⟨⟨Z333,(R Z3958 u60 60),Z333,Z333⟩,(R u21 Z1133 21),(R u100 Z2049 100),(R u121 Z2942 121)⟩,⟨⟨Z511,Z4056,Z511,Z511⟩,Z1358,Z2342,Z3322⟩,⟨⟨Z713,(R Z4139 u62 62),Z713,Z713⟩,Z1586,Z2537,Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,Z980,Z1905,Z2815⟩,⟨⟨(R u1 Z411 1),Z3998,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1180,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨(R u15 Z531 15),Z4073,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u21 Z1455 21),Z2368,Z3432⟩,⟨⟨(R u15 Z782 15),(R Z4157 u60 60),(R u15 Z782 15),(R u15 Z782 15)⟩,(R u128 Z1648 128),Z2601,Z3689⟩⟩,⟨⟨⟨Z172,Z3918,Z172,Z172⟩,(R u21 Z1049 21),(R u37 Z1959 37),Z2865⟩,⟨⟨Z469,(R Z4017 u20 20),Z469,Z469⟩,Z1227,Z2170,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4096,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1527,Z2390,Z3501⟩,⟨Z815,(R u100 Z1749 100),Z2648,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z875 65) 85),Z1808,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z285,Z3942,Z285,Z285⟩,(R u85 Z1106 85),Z2019,(R u57 Z2925 57)⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2287 37),(R u128 Z3306 128)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4127,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u15 Z1559 15),Z2450,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z934,(R (R u100 Z1870 100) u108 108),Z2793⟩,⟨⟨Z363,(R Z3982 u20 20),Z363,Z363⟩,(R u21 Z1143 21),(R u100 Z2056 100),(R u121 Z3026 121)⟩,⟨⟨Z516,Z4060,Z516,Z516⟩,(R (R Z1366 u28 28) u59 59),(R Z2352 u62 62),Z3328⟩,⟨⟨Z723,(R Z4145 u60 60),Z723,Z723⟩,(R Z1605 u79 79),Z2560,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3901,(R u65 Z116 65),(R u65 Z116 65)⟩,Z988,(R u37 Z1913 37),Z2826⟩,⟨⟨(R u65 Z440 65),Z4004,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,Z2135,(R u121 Z3137 121)⟩,⟨⟨Z546,(R Z4077 u62 62),Z546,Z546⟩,(R u85 Z1488 85),Z2372,Z3437⟩,⟨⟨(R u15 Z786 15),Z4161,(R u15 Z786 15),(R u15 Z786 15)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2615 u59 59),Z3710⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3923,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R Z2880 u64 64)⟩,⟨⟨Z473,(R Z4021 u20 20),Z473,Z473⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),(R u128 Z3246 128)⟩,⟨⟨Z592,(R Z4100 u62 62),Z592,Z592⟩,Z1536,(R u15 Z2395 15),Z3519⟩,⟨Z820,(R u100 Z1753 100),Z2677,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z902,Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z291,Z3948,Z291,Z291⟩,(R u85 Z1110 85),Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z502,(R Z4047 u60 60),Z502,Z502⟩,Z1320,(R u101 Z2316 101),(R u128 Z3310 128)⟩,⟨⟨Z678,(R Z4131 u62 62),Z678,Z678⟩,(R u15 Z1563 15),(R (R Z2460 u44 44) u64 64),Z3579⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,(R Z957 u20 20),(R u101 Z1889 101),Z2802⟩,⟨⟨Z399,Z3986,Z399,Z399⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨⟨Z520,Z4064,Z520,Z520⟩,(R Z1389 u92 92),Z2356,Z3337⟩,⟨⟨(R u15 Z747 15),Z4149,(R u15 Z747 15),(R u15 Z747 15)⟩,(R (R Z1628 u28 28) u64 64),Z2583,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3907,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1031,(R u101 Z1935 101),Z2839⟩,⟨⟨(R u65 Z447 65),Z4009,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,(R Z2142 u58 58),(R u128 Z3188 128)⟩,⟨⟨Z558,Z4083,Z558,Z558⟩,Z1503,Z2379,Z3449⟩,⟨⟨Z791,(R (R Z4165 u60 60) u62 62),Z791,Z791⟩,(R u101 (R u65 Z1698 65) 101),Z2632,Z3716⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3929,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1066 85),(R u37 Z1974 37),(R Z2885 u64 64)⟩,⟨⟨Z477,(R Z4026 u20 20),Z477,Z477⟩,(R u121 Z1265 121),Z2215,(R u128 Z3292 128)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4115,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1540,(R u15 Z2402 15),Z3525⟩,⟨(R Z825 u79 79),Z1763,Z2682,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),(R u100 Z2687 100)⟩,⟨⟨(R u100 Z185 100),Z3934,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R u128 Z2900 128)⟩,⟨⟨Z488,(R (R Z4031 u20 20) u60 60),Z488,Z488⟩,(R u121 Z1280 121),(R Z2221 u108 108),(R u128 Z3297 128)⟩,⟨⟨(R u15 Z619 15),Z4120,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1546,Z2425,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R u100 Z1856 100),Z2765⟩,⟨⟨(R u15 Z308 15),Z3954,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1130 21),(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,(R Z1339 u122 122),Z2333,Z3318⟩,⟨⟨Z690,Z4136,Z690,Z690⟩,(R u15 Z1573 15),(R Z2483 u108 108),Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,(R u101 Z1898 101),Z2812⟩,⟨⟨Z405,Z3992,Z405,Z405⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R u121 Z3041 121)⟩,⟨⟨Z528,Z4070,Z528,Z528⟩,Z1447,Z2365,Z3390⟩,⟨⟨(R u15 Z778 15),Z4154,(R u15 Z778 15),(R u15 Z778 15)⟩,(R u128 Z1641 128),(R Z2592 u122 122),Z3666⟩⟩,⟨⟨⟨Z146,(R Z3915 u60 60),Z146,Z146⟩,(R Z1040 u92 92),(R u101 Z1941 101),Z2856⟩,⟨⟨Z463,(R Z4014 u62 62),Z463,Z463⟩,Z1221,(R (R Z2167 u108 108) u122 122),Z3211⟩,⟨⟨Z566,Z4089,Z566,Z566⟩,Z1517,Z2387,Z3467⟩,⟨Z796,Z1732,Z2645,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),(R u100 Z1799 100),Z2691⟩,⟨⟨Z258,(R Z3938 u62 62),Z258,Z258⟩,(R u21 Z1085 21),(R u101 Z2000 101),Z2908⟩,⟨⟨Z495,Z4035,Z495,Z495⟩,(R Z1309 u28 28),(R u37 Z2281 37),(R u128 Z3303 128)⟩,⟨⟨Z650,Z4124,Z650,Z650⟩,(R u15 Z1556 15),(R Z2433 u79 79),Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z929,(R u100 Z1867 100),Z2790⟩,⟨⟨Z336,(R Z3959 u62 62),Z336,Z336⟩,(R u21 Z1140 21),(R u100 Z2050 100),(R u121 Z2943 121)⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,(R (R Z1363 u28 28) u59 59),Z2344,Z3323⟩,⟨⟨Z719,Z4140,Z719,Z719⟩,Z1592,Z2541,Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,Z982,(R u37 Z1907 37),Z2816⟩,⟨⟨(R u1 Z417 1),Z3999,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨Z532,Z4074,Z532,Z532⟩,(R u85 Z1475 85),Z2369,Z3433⟩,⟨⟨(R u15 Z783 15),(R Z4158 u62 62),(R u15 Z783 15),(R u15 Z783 15)⟩,(R u128 Z1652 128),Z2604,Z3690⟩⟩,⟨⟨⟨Z173,Z3920,Z173,Z173⟩,(R u21 Z1052 21),(R u37 Z1960 37),Z2869⟩,⟨⟨Z470,(R Z4018 u20 20),Z470,Z470⟩,Z1232,(R (R Z2191 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4097 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1529,(R u15 Z2391 15),Z3505⟩,⟨Z816,(R u100 Z1750 100),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1809,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,(R Z3943 u20 20),Z287,Z287⟩,(R u85 Z1107 85),Z2020,(R u57 Z2926 57)⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,(R Z1313 u58 58),(R u101 Z2304 101),(R u128 Z3307 128)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4128,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1560,(R (R Z2456 u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R u37 Z1873 37),Z2796⟩,⟨⟨Z372,Z3983,Z372,Z372⟩,(R u21 Z1144 21),Z2061,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z517 15),Z4061,(R u15 Z517 15),(R u15 Z517 15)⟩,(R Z1367 u59 59),(R Z2353 u62 62),Z3329⟩,⟨⟨(R u15 Z742 15),(R Z4146 u62 62),(R u15 Z742 15),(R u15 Z742 15)⟩,Z1606,(R Z2562 u58 58),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,(R u101 Z1932 101),Z2829⟩,⟨⟨(R u65 Z441 65),Z4005,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,(R (R Z2138 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z547,Z4078,Z547,Z547⟩,Z1496,Z2373,Z3439⟩,⟨⟨(R u15 Z787 15),(R Z4162 u60 60),(R u15 Z787 15),(R u15 Z787 15)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2616 u59 59),Z3712⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3924,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R Z2881 u64 64)⟩,⟨⟨Z474,(R Z4023 u20 20),Z474,Z474⟩,(R u57 Z1245 57),(R Z2196 u59 59),Z3257⟩,⟨⟨Z596,Z4101,Z596,Z596⟩,Z1537,(R u15 Z2398 15),Z3521⟩,⟨Z821,(R u100 Z1754 100),(R u100 Z2679 100),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,Z903,(R u100 Z1845 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R Z2033 u36 36),(R u121 Z2935 121)⟩,⟨⟨Z503,(R Z4048 u62 62),Z503,Z503⟩,Z1331,(R u101 Z2317 101),(R u128 Z3314 128)⟩,⟨⟨Z680,Z4132,Z680,Z680⟩,Z1566,(R (R Z2461 u44 44) u64 64),Z3598⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R Z959 u20 20),(R u101 Z1890 101),Z2803⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨⟨Z521,Z4065,Z521,Z521⟩,(R Z1390 u92 92),Z2358,Z3339⟩,⟨⟨(R u15 Z748 15),Z4150,(R u15 Z748 15),(R u15 Z748 15)⟩,(R (R Z1629 u28 28) u64 64),Z2586,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3908,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),(R u101 Z1936 101),Z2849⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,Z1214,(R (R Z2143 u44 44) u58 58),(R u128 Z3198 128)⟩,⟨⟨(R Z559 u79 79),Z4084,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1506,Z2382,Z3454⟩,⟨⟨Z792,(R Z4166 u60 60),Z792,Z792⟩,(R u101 (R u65 Z1703 65) 101),Z2641,Z3718⟩⟩,⟨⟨⟨Z181,Z3930,Z181,Z181⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u128 Z2887 128)⟩,⟨⟨Z478,(R Z4027 u20 20),Z478,Z478⟩,(R u121 Z1268 121),(R Z2217 u108 108),(R u128 Z3293 128)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4116,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1542,Z2409,Z3540⟩,⟨(R Z826 u79 79),Z1765,(R u100 Z2683 100),Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
