import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2715240 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 6241787981) (lf 141304224768189) (lf 141838207991812)) (node (lf 118209782145171) (lf 119311441748167) (lf 3293511) (lf 118209782145171)) (node (lf 15906250925) (lf 130307497435301) (lf 131956831289446) (lf 15906250925)) (node (lf 4501284810151336230938) (lf 13503584177088541343790) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 4764803079) (lf 7449862223) (lf 1153061709118554334) (lf 4764803079)) (node (lf 990895282450497676) (lf 14967087323) (lf 3178861) (lf 990895282450497676)) (node (lf 8781505959783715618958) (lf 131407143297191) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139100905971885) (lf 508966138500743216) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1216014783430647814) (lf 5704933395) (lf 3252619) (lf 1216014783430647814)) (node (lf 1026919682631049348) (lf 16980353237) (lf 125356405981236) (lf 1026919682631049348)) (node (lf 12550840499) (lf 16175145191) (lf 12550840499) (lf 12550840499)) (node (lf 140200551833775) (lf 2056419) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 117110136283283) (lf 117112149942421) (lf 3227943) (lf 117110136283283)) (node (lf 1044931881714614408) (lf 17114587343) (lf 1966192) (lf 1044931881714614408)) (node (lf 846776247694688404) (lf 139104396091597) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1630279) (lf 8389615675) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1409359877) (lf 14027432133) (lf 1139548160517701820) (lf 1409359877)) (node (lf 118209782145159) (lf 999917878962176150) (lf 3244363) (lf 118209782145159)) (node (lf 8707709976289488437388) (lf 1062977070777794724) (lf 136355548954736) (lf 8707709976289488437388)) (node (lf 1548349) (lf 140203907735759) (lf 1548349) (lf 1548349))) (node (node (lf 10134560903) (lf 16040714439) (lf 1148555359906676926) (lf 10134560903)) (node (lf 1351717) (lf 8389369947) (lf 3211631) (lf 1351717)) (node (lf 401453) (lf 1071984270166769830) (lf 401453) (lf 401453)) (node (lf 4228341815) (lf 9445818464107210014896) (lf 4228341815) (lf 4228341815))) (node (node (lf 10134659219) (lf 14430150867) (lf 3326211) (lf 10134659219)) (node (lf 1324087980348203014) (lf 8523604059) (lf 1490998) (lf 1324087980348203014)) (node (lf 12550824083) (lf 16712016101) (lf 12550824083) (lf 12550824083)) (node (lf 507964) (lf 1859763) (lf 507964) (lf 507964))) (node (node (lf 117110136283269) (lf 990910679573217428) (lf 3195179) (lf 117110136283269)) (node (lf 163831125229612) (lf 770128) (lf 125358553464916) (lf 163831125229612)) (node (lf 34088551858198) (lf 139104127590573) (lf 34088551858198) (lf 34088551858198)) (node (lf 1468229558850871302) (lf 17114833147) (lf 1468229558850871302) (lf 1468229558850871302)))) (node (node (node (lf 2483200005) (lf 13758931085) (lf 69827176546398) (lf 2483200005)) (node (lf 163848) (lf 136903762043093) (lf 3277139) (lf 163848)) (node (lf 4228243495) (lf 61029808365607) (lf 4228243495) (lf 4228243495)) (node (lf 4094074925) (lf 140203773255855) (lf 4094074925) (lf 4094074925))) (node (node (lf 11208417415) (lf 7583965263) (lf 141304224751857) (lf 11208417415)) (node (lf 12148121765) (lf 8389369933) (lf 3252619) (lf 12148121765)) (node (lf 16174686381) (lf 66527500755045) (lf 16174686381) (lf 16174686381)) (node (lf 8523341871) (lf 9445818463007429755056) (lf 8523341871) (lf 8523341871))) (node (node (lf 3556941843) (lf 14430134419) (lf 3277079) (lf 3556941843)) (node (lf 15503581351) (lf 69825364451415) (lf 126456051843126) (lf 15503581351)) (node (lf 33538661720085) (lf 68727060930637) (lf 33538661720085) (lf 33538661720085)) (node (lf 55531042086981) (lf 140754200363224) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 3691175943) (lf 1761367) (lf 3326251) (lf 3691175943)) (node (lf 1417261) (lf 15504023779) (lf 139652204838996) (lf 1417261)) (node (lf 104465887019174) (lf 1135039063399170220) (lf 104465887019174) (lf 104465887019174)) (node (lf 117661570228358) (lf 17114816699) (lf 117661570228358) (lf 117661570228358)))) (node (node (node (lf 13221666949) (lf 6376005711) (lf 141304358985967) (lf 13221666949)) (node (lf 1794203) (lf 6376104027) (lf 3211615) (lf 1794203)) (node (lf 16040468655) (lf 495453140528414758) (lf 16040468655) (lf 16040468655)) (node (lf 12685107381) (lf 62129722499121) (lf 12685107381) (lf 12685107381))) (node (node (lf 73735) (lf 925777) (lf 3162371) (lf 73735)) (node (lf 15369281669) (lf 14832853205) (lf 3342715) (lf 15369281669)) (node (lf 3557187603) (lf 132506789404901) (lf 3557187603) (lf 3557187603)) (node (lf 12819325111) (lf 811091) (lf 12819325111) (lf 12819325111))) (node (node (lf 5704687637) (lf 50583239802948) (lf 3227941) (lf 5704687637)) (node (lf 127005875364007) (lf 17114587355) (lf 1736788) (lf 127005875364007)) (node (lf 32988905898004) (lf 13429788193594314162220) (lf 32988905898004) (lf 32988905898004)) (node (lf 117111747289221) (lf 140754200363224) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 47832446984199) (lf 51682885648454) (lf 3227973) (lf 47832446984199)) (node (lf 4094009381) (lf 486445941139456068) (lf 139652339056726) (lf 4094009381)) (node (lf 855784546461073558) (lf 69826572574767) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794253) (lf 68727664902236) (lf 1794253) (lf 1794253))))) (node (node (node (node (lf 1106053) (lf 7315529805) (lf 1153060609606910172) (lf 1106053)) (node (lf 12282159239) (lf 122610110881991) (lf 3342663) (lf 12282159239)) (node (lf 12684992677) (lf 1062977070778040516) (lf 136354877866086) (lf 12684992677)) (node (lf 12819341499) (lf 140203907735783) (lf 12819341499) (lf 12819341499))) (node (node (lf 2617434119) (lf 14027448519) (lf 1153061709118554302) (lf 2617434119)) (node (lf 1564827) (lf 9224371956933029675162) (lf 3244397) (lf 1564827)) (node (lf 1450033) (lf 1071984270166999238) (lf 1450033) (lf 1450033)) (node (lf 16980091061) (lf 141303419363565) (lf 16980091061) (lf 16980091061))) (node (node (lf 11745222791) (lf 6107619411) (lf 3260675) (lf 11745222791)) (node (lf 1368103) (lf 16980353229) (lf 126455917625396) (lf 1368103)) (node (lf 12148170899) (lf 16712016103) (lf 12148170899) (lf 12148170899)) (node (lf 17114325175) (lf 2056403) (lf 17114325175) (lf 17114325175))) (node (node (lf 12147925125) (lf 121510599237781) (lf 3309863) (lf 12147925125)) (node (lf 127555161342088) (lf 6376104017) (lf 2031736) (lf 127555161342088)) (node (lf 103366241058964) (lf 139104396091565) (lf 103366241058964) (lf 103366241058964)) (node (lf 56630687948871) (lf 8523833435) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 2483101701) (lf 14832771277) (lf 1153060608667254972) (lf 2483101701)) (node (lf 180244) (lf 972895731106496662) (lf 3260747) (lf 180244)) (node (lf 3288719399) (lf 1892455) (lf 138554572243056) (lf 3288719399)) (node (lf 4094124085) (lf 140203907735727) (lf 4094124085) (lf 4094124085))) (node (node (lf 11208302727) (lf 13893165199) (lf 141304359002361) (lf 11208302727)) (node (lf 55528894341157) (lf 68725718605909) (lf 3244399) (lf 55528894341157)) (node (lf 7583703085) (lf 1071983720075411622) (lf 7583703085) (lf 7583703085)) (node (lf 8523341883) (lf 8892402629997261095088) (lf 8523341883) (lf 8523341883))) (node (node (lf 12013756563) (lf 14698586323) (lf 3350935) (lf 12013756563)) (node (lf 1324114368627269638) (lf 6376054863) (lf 116560447045686) (lf 1324114368627269638)) (node (lf 837769598330101906) (lf 16712081641) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 507952) (lf 1728691) (lf 507952) (lf 507952))) (node (node (lf 1237015) (lf 972894631594852500) (lf 3244331) (lf 1237015)) (node (lf 1433773) (lf 753744) (lf 126458065109076) (lf 1433773)) (node (lf 30239925518358) (lf 130307497500845) (lf 30239925518358) (lf 30239925518358)) (node (lf 127008023109831) (lf 16980599003) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 4630683653) (lf 15906611405) (lf 69827176546366) (lf 4630683653)) (node (lf 155037179535378) (lf 14564376788) (lf 3342675) (lf 155037179535378)) (node (lf 7449468967) (lf 56631493189671) (lf 7449468967) (lf 7449468967)) (node (lf 8389107765) (lf 1080995317645164718) (lf 8389107765) (lf 8389107765))) (node (node (lf 13355901063) (lf 663631) (lf 141304291885296) (lf 13355901063)) (node (lf 15369347237) (lf 68725718556749) (lf 3187075) (lf 15369347237)) (node (lf 1466419) (lf 66528037642343) (lf 1466419) (lf 1466419)) (node (lf 69823216705591) (lf 1007715) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 5704425491) (lf 14698569875) (lf 3293463) (lf 5704425491)) (node (lf 12282290311) (lf 12913288357382577635406) (lf 131953610063926) (lf 12282290311)) (node (lf 32988906012708) (lf 68727060930605) (lf 32988906012708) (lf 32988906012708)) (node (lf 55531042021381) (lf 17181909224) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 5838659591) (lf 52232641470535) (lf 3277117) (lf 5838659591)) (node (lf 3288703013) (lf 15436906723) (lf 125358687682646) (lf 3288703013)) (node (lf 104465887019158) (lf 1957999) (lf 104465887019158) (lf 104465887019158)) (node (lf 126457663250566) (lf 16846119099) (lf 126457663250566) (lf 126457663250566)))) (node (node (node (lf 13221798021) (lf 7449747535) (lf 141304358887647) (lf 13221798021)) (node (lf 14698111123) (lf 6241869907) (lf 3293535) (lf 14698111123)) (node (lf 12819226791) (lf 468430992672604198) (lf 12819226791) (lf 12819226791)) (node (lf 139100906021045) (lf 508967238281003088) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 73733) (lf 1728595) (lf 3187075) (lf 73733)) (node (lf 99517413499013) (lf 16980353243) (lf 1474612) (lf 99517413499013)) (node (lf 3959873587) (lf 136904835916005) (lf 3959873587) (lf 3959873587)) (node (lf 140200551866551) (lf 811059) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10182981059645083369476) (lf 50583239802900) (lf 3326245) (lf 10182981059645083369476)) (node (lf 127005875298439) (lf 140202699579599) (lf 1753174) (lf 127005875298439)) (node (lf 103366241173668) (lf 139104396091621) (lf 103366241173668) (lf 103366241173668)) (node (lf 125908377182341) (lf 2056315) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 10256777044238822162438) (lf 51682885648406) (lf 3293509) (lf 10256777044238822162438)) (node (lf 7315365933) (lf 486445941139456036) (lf 131956697071716) (lf 7315365933)) (node (lf 4228358203) (lf 69826438291535) (lf 4228358203) (lf 4228358203)) (node (lf 1794255) (lf 68727664902204) (lf 1794255) (lf 1794255))))) (node (node (node (node (lf 9798992004) (lf 7315497029) (lf 1153060609606910140) (lf 9798992004)) (node (lf 14429642887) (lf 119311441649815) (lf 3162443) (lf 14429642887)) (node (lf 15906218149) (lf 1062977070778040484) (lf 138553901154406) (lf 15906218149)) (node (lf 12550824091) (lf 132507192058063) (lf 12550824091) (lf 12550824091))) (node (node (lf 4764917767) (lf 14966989007) (lf 1153061709118423230) (lf 4764917767)) (node (lf 1564823) (lf 1810525) (lf 3309933) (lf 1564823)) (node (lf 401455) (lf 1071984270166999206) (lf 401455) (lf 401455)) (node (lf 16980091053) (lf 141303419363505) (lf 16980091053) (lf 16980091053))) (node (node (lf 5436219401) (lf 5839151123) (lf 3293443) (lf 5436219401)) (node (lf 56628540203047) (lf 1826911) (lf 131953475846196) (lf 56628540203047)) (node (lf 12550856883) (lf 136905372803301) (lf 12550856883) (lf 12550856883)) (node (lf 17114325167) (lf 2056371) (lf 17114325167) (lf 17114325167))) (node (node (lf 14295408773) (lf 119311307415701) (lf 3326247) (lf 14295408773)) (node (lf 127555161325704) (lf 6308986960) (lf 2064508) (lf 127555161325704)) (node (lf 1499191) (lf 132507057627309) (lf 1499191) (lf 1499191)) (node (lf 56630687883271) (lf 8523833403) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 4630585349) (lf 14832738501) (lf 2089087) (lf 4630585349)) (node (lf 1476558856) (lf 999917878962077846) (lf 3293515) (lf 1476558856)) (node (lf 4228259887) (lf 61029942616135) (lf 139654620758136) (lf 4228259887)) (node (lf 8389107771) (lf 140203773452495) (lf 8389107771) (lf 8389107771))) (node (node (lf 13355786375) (lf 16040845519) (lf 141304359002353) (lf 13355786375)) (node (lf 55528894275589) (lf 6241820749) (lf 3285391) (lf 55528894275589)) (node (lf 925745) (lf 1908841) (lf 925745) (lf 925745)) (node (lf 4228309039) (lf 9445818464107209818288) (lf 4228309039) (lf 4228309039))) (node (node (lf 7748434236364146507923) (lf 14295916691) (lf 3326223) (lf 7748434236364146507923)) (node (lf 12282355879) (lf 8523604055) (lf 117659958689846) (lf 12282355879)) (node (lf 1482805) (lf 1941613) (lf 1482805) (lf 1482805)) (node (lf 491568) (lf 137454121795762) (lf 491568) (lf 491568))) (node (node (lf 3691175955) (lf 990909030104334484) (lf 3260715) (lf 3691175955)) (node (lf 1532079) (lf 1859683) (lf 131955623329876) (lf 1532079)) (node (lf 34088551759894) (lf 139104127393965) (lf 34088551759894) (lf 34088551759894)) (node (lf 118211393151111) (lf 16980598971) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 11074084997) (lf 1695823) (lf 69827176415294) (lf 11074084997)) (node (lf 1269907) (lf 16644776150) (lf 3178845) (lf 1269907)) (node (lf 7449600047) (lf 61029808136231) (lf 7449600047) (lf 7449600047)) (node (lf 8389107757) (lf 1144046262788145326) (lf 8389107757) (lf 8389107757))) (node (node (lf 13356032135) (lf 7583965261) (lf 141304291852528) (lf 13356032135)) (node (lf 12148056197) (lf 12839492372788973043788) (lf 3219847) (lf 12148056197)) (node (lf 3691421747) (lf 66528037642341) (lf 3691421747) (lf 3691421747)) (node (lf 69823216672815) (lf 1007699) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 3556941829) (lf 1744981) (lf 3244315) (lf 3556941829)) (node (lf 15503646887) (lf 140202699612375) (lf 136351656640566) (lf 15503646887)) (node (lf 32988906012692) (lf 68726792429645) (lf 32988906012692) (lf 32988906012692)) (node (lf 1459221259950268420) (lf 17181909208) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 5838921751) (lf 47834326425623) (lf 3277119) (lf 5838921751)) (node (lf 4094042157) (lf 59930162520101) (lf 126458199326806) (lf 4094042157)) (node (lf 100617260679318) (lf 69826572574823) (lf 100617260679318) (lf 100617260679318)) (node (lf 181425459019852) (lf 2072701) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 1543577607) (lf 6375989319) (lf 141304358887615) (lf 1543577607)) (node (lf 1548443) (lf 8255152219) (lf 3318163) (lf 1548443)) (node (lf 16040452263) (lf 128108608413863) (lf 16040452263) (lf 16040452263)) (node (lf 16980091067) (lf 508967238281003056) (lf 16980091067) (lf 16980091067))) (node (node (lf 9195012228) (lf 5839167571) (lf 3195139) (lf 9195012228)) (node (lf 125906229502117) (lf 139103053717709) (lf 116560312827956) (lf 125906229502117)) (node (lf 3691405331) (lf 15638257893) (lf 3691405331) (lf 3691405331)) (node (lf 17114325179) (lf 679987) (lf 17114325179) (lf 17114325179))) (node (node (lf 12147925139) (lf 46734747664404) (lf 3162407) (lf 12147925139)) (node (lf 96768164659336) (lf 14967038159) (lf 1867876) (lf 96768164659336)) (node (lf 103366241173652) (lf 132507057823949) (lf 103366241173652) (lf 103366241173652)) (node (lf 116561924366468) (lf 8523849851) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 12282159251) (lf 47834259308566) (lf 3211591) (lf 12282159251)) (node (lf 11879686309) (lf 468429893160960036) (lf 138553766936676) (lf 11879686309)) (node (lf 4094124083) (lf 69826438291503) (lf 4094124083) (lf 4094124083)) (node (lf 14631420108) (lf 68727664771132) (lf 14631420108) (lf 14631420108))))) (node (node (node (node (lf 1089541) (lf 7315628109) (lf 1153060609606779068) (lf 1089541)) (node (lf 14429905047) (lf 999917878962176198) (lf 3195211) (lf 14429905047)) (node (lf 15906349229) (lf 1044961022799544484) (lf 139653412798566) (lf 15906349229)) (node (lf 9224227824150620029082) (lf 132507192058031) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 4765048839) (lf 14966972615) (lf 1153061708313116862) (lf 4765048839)) (node (lf 999903581216882830) (lf 6241869909) (lf 3342701) (lf 999903581216882830)) (node (lf 7583703087) (lf 1044962122311188646) (lf 7583703087) (lf 7583703087)) (node (lf 1564735) (lf 141303419347121) (lf 1564735) (lf 1564735))) (node (node (lf 43981404733448) (lf 12470404365078758055954) (lf 3318163) (lf 43981404733448)) (node (lf 56628540137479) (lf 6376087639) (lf 139650057355316) (lf 56628540137479)) (node (lf 12282388627) (lf 16175145189) (lf 12282388627) (lf 12282388627)) (node (lf 4161241136) (lf 1859795) (lf 4161241136) (lf 4161241136))) (node (node (lf 14295670933) (lf 990910679573217476) (lf 3162411) (lf 14295670933)) (node (lf 385069) (lf 770140) (lf 2080894) (lf 385069)) (node (lf 34088551858214) (lf 139104127590605) (lf 34088551858214) (lf 34088551858214)) (node (lf 1468220762757849094) (lf 13946306041455445753914) (lf 1468220762757849094) (lf 1468220762757849094)))) (node (node (node (lf 1409392645) (lf 15906480325) (lf 69826438225983) (lf 1409392645)) (node (lf 180232) (lf 999917328870719638) (lf 3342667) (lf 180232)) (node (lf 7449485359) (lf 61029808365639) (lf 139654889193596) (lf 7449485359)) (node (lf 68723570860085) (lf 140203773452463) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 13355835527) (lf 1712209) (lf 141304358969585) (lf 13355835527)) (node (lf 1315106069726666756) (lf 8389369941) (lf 3342703) (lf 1315106069726666756)) (node (lf 16174686383) (lf 62129454243941) (lf 16174686383) (lf 16174686383)) (node (lf 8523341879) (lf 9445818464106941382832) (lf 8523341879) (lf 8523341879))) (node (node (lf 1220629) (lf 14698602707) (lf 3277077) (lf 1220629)) (node (lf 11745419399) (lf 8523604047) (lf 125356540198966) (lf 11745419399)) (node (lf 29140480991253) (lf 68727060930661) (lf 29140480991253) (lf 29140480991253)) (node (lf 1613893) (lf 2039929) (lf 1613893) (lf 1613893))) (node (node (lf 5838659603) (lf 990910679573102740) (lf 3309867) (lf 5838659603)) (node (lf 12483674284) (lf 6913040483) (lf 136353669906516) (lf 12483674284)) (node (lf 105015642742935) (lf 1080994217999302828) (lf 105015642742935) (lf 105015642742935)) (node (lf 127008023044231) (lf 17114816731) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 13221568645) (lf 5436465223) (lf 69826371108926) (lf 13221568645)) (node (lf 1532059) (lf 16644776148) (lf 3277149) (lf 1532059)) (node (lf 12819243183) (lf 495453140528414790) (lf 12819243183) (lf 12819243183)) (node (lf 11658900734477227950124) (lf 1974385) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 1122313) (lf 663629) (lf 141304157634800) (lf 1122313)) (node (lf 15369412773) (lf 139103053766869) (lf 3309947) (lf 15369412773)) (node (lf 3959857203) (lf 1621361844068098150) (lf 3959857203) (lf 3959857203)) (node (lf 11732696719070832541742) (lf 1007667) (lf 11732696719070832541742) (lf 11732696719070832541742))) (node (node (lf 5704425477) (lf 51132995510293) (lf 3178789) (lf 5704425477)) (node (lf 15503515783) (lf 14967070935) (lf 138550679928886) (lf 15503515783)) (node (lf 29140413874196) (lf 13429734148748914294828) (lf 29140413874196) (lf 29140413874196)) (node (lf 125908377247941) (lf 16712007896) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 47832446984211) (lf 52232641372183) (lf 3350935) (lf 47832446984211)) (node (lf 7315267629) (lf 55531981545509) (lf 138552827412566) (lf 7315267629)) (node (lf 104465886920854) (lf 69826572574799) (lf 104465886920854) (lf 104465886920854)) (node (lf 1695949) (lf 68727731888189) (lf 1695949) (lf 1695949)))) (node (node (node (lf 2617319431) (lf 7449731143) (lf 140204578824383) (lf 2617319431)) (node (lf 1810587) (lf 6376087635) (lf 3228009) (lf 1810587)) (node (lf 16040583343) (lf 127008828350631) (lf 16040583343) (lf 16040583343)) (node (lf 12685058221) (lf 508967238012370992) (lf 12685058221) (lf 12685058221))) (node (node (lf 13758734477) (lf 6107603027) (lf 3227907) (lf 13758734477)) (node (lf 125906229436549) (lf 14832804045) (lf 117659824472116) (lf 125906229436549)) (node (lf 12282405043) (lf 136905372803303) (lf 12282405043) (lf 12282405043)) (node (lf 12819292335) (lf 67076786634802) (lf 12819292335) (lf 12819292335))) (node (node (lf 14295408787) (lf 50583239688212) (lf 3211559) (lf 14295408787)) (node (lf 127555161342116) (lf 17114587351) (lf 1884262) (lf 127555161342116)) (node (lf 99517749035156) (lf 132507057823917) (lf 99517749035156) (lf 99517749035156)) (node (lf 125358017388676) (lf 8389615707) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 14429642899) (lf 51682885550102) (lf 3227975) (lf 14429642899)) (node (lf 12685025453) (lf 128108474179749) (lf 139653278580836) (lf 12685025453)) (node (lf 8254890043) (lf 13503521126143398363182) (lf 8254890043) (lf 8254890043)) (node (lf 5436448837) (lf 68726725247036) (lf 5436448837) (lf 5436448837))))))
set_option maxRecDepth 65536 in
private def p2715240 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14460f182cb04f1 0x18c05d819f02c5 0x145609f81728a27 0x145e03180b502c5) (w 0x96228cc23d04f5 0x105228dc3f9076a 0x1640aa451d876a 0x22a290c1350a3f)) (q (w 0x834050452380b2 0x115c05745258422 0x14a61e483248a4f 0xdba295c0750115) (w 0x83c0b080b70162 0x77a130c3cb04c2 0x99c134835b0032 0x14b612583eb0806))) (q (q (w 0x9ea297c3b702d1 0x17c0024531877a 0x99c13480190a67 0x14de1e182688a6b) (w 0x4d40b445398806 0x14f61f484028a77 0x14f229fc23d04b5 0xbbc18b45418856)) (q (w 0x121e25a84868a87 0x3ba2a2c3e9080d 0xee413c4547838a 0x152e1ee84108a93) (w 0x104a2a6c3b50821 0xfa4202454f87ba 0x154e05880ee8aa3 0xf742aac1af0829)))) (q (q (q (w 0x156609a81568aaf 0x13942adc42b09cd 0x114e22384528abb 0x7d4237849d0919) (w 0xe2c077455f81d2 0x158e06981748ac3 0x1842b2c14302b9 0x15a603080048acf)) (q (w 0x15ae1528189080d 0x11c6074844b08e1 0x105a2b6c1a3080d 0xb04134456f86ea) (w 0xae415f81fc8ae3 0xb0c1b0840a8ae7 0x15de04a804c8aeb 0x3541944579828e))) (q (q (w 0x6ee0dd80ee8af7 0x10522bec42b07a5 0xf2c0ba457f87c6 0x160e1f582a28b03) (w 0x3a22c2c2bb03f9 0x3c4223846f88de 0x161e10681fc888f 0x26e129809b0545)) (q (w 0x94e1b181310761 0x136a2c4c51d04f5 0x15cc29a458b83d6 0x163616f84e68a6b) (w 0x12ec2b4c0690ad1 0x16461ee83fc8b1f 0xdc22c9c1af02cd 0xfcc1e64595841e))))) (q (q (q (q (w 0x7d424384a887e7 0x14d22cbc1b106fe 0x14d601a81f10492 0x164c2ccc3b70aa9) (w 0x16761f484208b37 0x3922cfc4b1087d 0x16861b88101020a 0x168e0cd81a101dd)) (q (w 0x7d4000859f0911 0x169609a81528b3f 0x9e22d3c13f02bd 0xaec15145a9859a) (w 0x6bc0e545ab8132 0x16be1b383048b5b 0x59a2d8c3ed0799 0x69407745b3826a))) (q (q (w 0xb0c2c2419d833a 0x112622584488b6b 0xc1c08083a70b29 0xe9e05b830501ca) (w 0x112e12c83b905f1 0x5740dc810301dd 0x165609f851502be 0x16de031805d0009)) (q (w 0x3ba2b2c05d0ac9 0xf741fc45b9828a 0x16f60d785b28b77 0x10822dfc31d07a5) (w 0xfc407742838506 0xb3403a827e8b83 0x17161a983fa8b87 0xbaa2e3c23905d1)))) (q (q (q (w 0x11ac07445c9845e 0x421f844108d7 0x110421f80008b97 0x13741a784e0887f) (w 0xfce12783f28883 0x12ba2e6c19307f9 0x1ac04545cf88e2 0x12a425a843c8ba3)) (q (w 0x1c4167837f0002 0x15560b685550826 0x1554209810f0395 0xabc1ee825b00ae) (w 0xef40b6806d072e 0xfd421980c302ce 0x3542644555881a 0x155618585550ba7))) (q (q (w 0x3642eac5b902e5 0x145414283d68baf 0x69c0d784bb0992 0xf7418e85cd0aaa) (w 0x4fc0ad4555855e 0x145c0a180048bb3 0x34407745db82ba 0x15562aa85be8bbb)) (q (w 0x13722efc0590ab1 0xd3c1fc45e183a6 0x77610781dc8bc7 0xe9c1828307002e) (w 0x5521d3c3f5016e 0x64c02c85e5876e 0x4d40aa45cd8b9a 0x13242f4c1930bcf)))))) (q (q (q (q (q (w 0xe9c06a84bb00b2 0x16fc12a831f063a 0x173615785cc874f 0xabc12d83b507f1) (w 0x17ae27084dd069e 0x139a2f6c3b305f1 0x7d22f5c5eb085e 0x15542f544898912)) (q (w 0x3ba1d3c3a70b7e 0x176c2aac19f0332 0x17be01a85eb81a2 0x17c612c83b507f9) (w 0xe9c25d804f0bdd 0xa0c1e843a78b9a 0xa0e27384e507d2 0xfbc16c80990545))) (q (q (w 0xc8418e82828133 0xdac18242838aba 0x40e081815c8547 0x2c40a185b101dd) (w 0x13242ef84ba86d7 0xd4002836b0abb 0x34406a80a9063e 0xdac05a855c86d7)) (q (w 0x2a41eb828101aa 0x1640ab436b863a 0x16c621883d28abb 0x10060ad84010799) (w 0x4cc06185930991 0x12c0a544018802 0x164c09a84ba8097 0xf5c14084010992)))) (q (q (q (w 0xc7406a831f0186 0xa0616b81fc8297 0xe9c141836b0295 0x61a0a5c31d07a6) (w 0xda41824097812e 0xa0e1db8414830f 0xc7e21d84390001 0x52e1d3814b09c9)) (q (w 0x9fa1b5c07504f9 0xf742f143a780d6 0x10e615782e68803 0xc7421dc29307ad) (w 0x13320a5c14b04aa 0x13c04545938b7a 0x17ce1f484228bdf 0x5aa111c22303e1))) (q (q (w 0x52c26c45f5826a 0x30c2c984be8bef 0xadc0fe44bf859a 0x9ac134820d0b27) (w 0x17ee15e85928bf3 0x124002801904ce 0xa4412482890bf2 0xb1425f803503d6)) (q (w 0x166c26444bf81aa 0x3542fb80c3097e 0x176a25fc5bf0ab6 0xd42b480d10b46) (w 0x17aa25fc5f7097e 0x5aa2adc0350ad2 0xc1a2b4c27d077a 0x156c26c459b83b6))))) (q (q (q (q (w 0x70c214414b8296 0x16fe02a80908ab7 0xc742edc29107ad 0xd40f8431d8bee) (w 0xc742e1858b0bd7 0xff218ec4c903c2 0x14d22c5c155076e 0x170229ac5eb0522)) (q (w 0x7d4068848d088e 0xf6c1fe82b10552 0x69c0d681a90852 0x64c19080c30b66) (w 0x15a2113c227042a 0x7ac11384f900ea 0x17dc06181e10a6a 0x12fc27284c9063a))) (q (q (w 0x9340a383cc844f 0x111e02f8576863b 0x12ea25fc1bd0851 0x52e0a580d5044e) (w 0xb4c0fa84870931 0x121e1f884be844f 0xa4a24cc23905d5 0xee418b44bf83d6)) (q (w 0xdd4208453584fa 0x17ae04080048aef 0x5d22fbc2ef0631 0xe522fcc033006a) (w 0xdf42af45fd8452 0xbc419245ff86f6 0x180e1a783fa8c03 0xf5a302c1e10655)))) (q (q (q (w 0xcfc1ec46078676 0x182e1ad84048c13 0x57a306c3c902b5 0x1124000460f8792) (w 0x6ee0e081ba8893 0x5d205fc0bf02bd 0x46e09f85150236 0x5da081c10302bd)) (q (w 0xc6a308c0c3034e 0x46c2ca461385de 0xc601881708237 0x17022cac2f10645) (w 0x185621384250716 0x170407781bd0849 0x12e0c2804a8c2f 0x20c2c4450001))) (q (q (w 0x110c000443d887a 0x110e23380e88003 0x3a2222c46901d1 0x12140fa40e988da) (w 0x11a624581f488cf 0x7d2236c48d03e9 0x124412341f5891e 0x91e2498246890b)) (q (w 0xf9a245c4b907cd 0x12cc22e43e7896e 0x110e259844288bb 0x10f2233c4b308cd) (w 0x12d4222443d896a 0x11662588458888b 0x11e2230c4b108c1 0x12c423f44798962))))))) (q (q (q (q (q (q (w 0x1236258849e88ff 0x3a2000c4ad0001 0x12b423440e9895a 0x11ee24e847a88d3) (w 0x126a240c49d0901 0x12740c2448f893a 0x11b624e846c830b 0x116a226c4770899)) (q (w 0x11dc232445b88ee 0x11de2eb817688cb 0x55a0fcc1f90a59 0x4dc2e544918776) (w 0x35419344938272 0x127608384068937 0x83c1e1849f86de 0x12b629c826904de))) (q (q (w 0x1302258c12d0395 0x1372259c4c5066a 0xcd427644b5866a 0x34c00244b789d2) (w 0x83c24f84028973 0x8fc2cf449f84ce 0xa441ea42418482 0x13a61f484248983)) (q (w 0x15fa296c06d087d 0x8d40fa45398592 0x50404b457f8462 0xb5c12785aa8baf) (w 0x1fc02642d787d6 0x17404a814304a2 0x1ec0008450809b 0xfae09e8168812b)))) (q (q (q (w 0xb24173445180da 0xb540fe45ab854e 0x186e1de81688c33 0x65e0cb80e908e5) (w 0x9a2000c001089d 0x101a227c2c100ce 0xb7414044738426 0xbbc1ba83168503)) (q (w 0x187e1db81668c3b 0x14b211ac23505d5 0xabc175452d80e2 0x188e1ee86028c43) (w 0x12312c3e107f9 0x17aa03fc07f010a 0x43c20945eb8112 0x43c20b4627821a))) (q (q (w 0x12841ac4629821a 0x3dc101846788ce 0x119e07b84668943 0x434085861f0c4d) (w 0xd6607b83588c3f 0x13a2315c42d0b39 0x42c0b6462d8386 0x3d41ff462f821a)) (q (w 0xd540e8844a8c63 0x18ce0c686248897 0xc6a000c00100b5 0x42c2fb4025804a) (w 0xbbc17d405b821e 0x97c0e8824085f7 0x88418b463584b6 0x8c0124221843a))))) (q (q (q (q (w 0x125c02982b4804b 0x18de2448469087e 0x129a233c20708cd 0xd661ac863988e2) (w 0x18ee0d583e50829 0x9b231ec2ef0049 0x86c208463f8492 0x722320c2cf05d2)) (q (w 0x6c00246438356 0x18c607b86308c8b 0x10942148383086d 0x924033826c8c8f) (w 0x192e04381788c93 0x1052326c3cb0511 0xf94209464f859e 0x194e21685448ca3))) (q (q (w 0x19560ff82030a35 0x72a321c18d0c85 0x36419246578362 0x11d40db4659870e) (w 0x11d61e08428836f 0x157a32dc249051d 0x8fc12c465d8c76 0x16662cc8168847f)) (q (w 0x3ba241c48303cd 0xfb41938323023a 0x102c20383630782 0x9ac10681de8cbf) (w 0x864173466184d2 0x19961c383288cc7 0x3bc2d183630809 0x9a42c3826a880b)))) (q (q (q (w 0x199e0e286148b0f 0x19a616782c908d9 0x19ae16782c90911 0xa3a169c29905a5) (w 0xa44134466d878e 0x10ac2a8466f8492 0x19ce11b82ea8ce3 0xc9a33ac3c502bd)) (q (w 0xfe233bc28f078e 0x6bc2cc467987be 0x19ee08f83928b33 0x1233ec4730ce1) (w 0xaf429e425184a2 0x15540ae467f86c2 0x16c0e5468180ce 0x4c409780ee80b7))) (q (q (w 0x1a1610781de8d07 0x79a110c22105d1 0x11ec2524687804e 0xbaa23dc35703aa) (w 0xdc07044a58cc6 0x6b406281668cc7 0x14b4063816a8d13 0x1a2e237846b030a)) (q (w 0x86e10d8217062d 0x4a40e642218442 0x1a3e06681708d1b 0x97a348c2d5050d) (w 0xc920e9c1d300ae 0xfea349c3230296 0xdd42a546958326 0xd7c05e83048d2f)))))) (q (q (q (q (q (w 0x10bc1a283d28d33 0x1a76124828a8d37 0xc609f80310a29 0x1a7e19d82f10d25) (w 0xb9a05fc063017d 0x732350c2a9058e 0xf32318c1950c62 0x6413446a385e2)) (q (w 0x50c32246a584ce 0x1a9e136816302ba 0x1082354c38b084d 0xb8421346ab8706) (w 0xb0420446ad8712 0x1ac614882888d5f 0x836134820d04d5 0xa22134c1930391))) (q (q (w 0xa44359c2870066 0x21414746b58492 0x108433d84248d6f 0x1ae616685568cf7) (w 0xefa0f6c1ed051d 0xdd42a746bb826a 0x1afe08b83ac8d7b 0x71a360c2f1060d)) (q (w 0x6542e246c3835e 0x4d40d781688b8b 0xdc608383708d8b 0xf5a359c24f0d65) (w 0x2a418446c78686 0xd6c21684028d93 0x44c1c046cb87d2 0x1b3e06a81748d9b)))) (q (q (q (w 0xc1a368c33f0b61 0x14c40b5426584ca 0x175e0de85d68da7 0xa3414481ef04a1) (w 0x46608c839484a3 0x6741c3812f0751 0x44c06443a98816 0x126a064c3170636)) (q (w 0xabc2f846d585e2 0x1b5e0dd85f28be3 0x14c603a853102d1 0x100c083818301dd) (w 0x124c0aa4107880e 0x1a4612786908927 0x9f236ac33d0da9 0x1b6603c816b004e))) (q (q (w 0x162236dc21703d1 0x158a2c4c1af059a 0x6fc0bb40898112 0x3643004563819a) (w 0x11fe23f84aa8c03 0x61a2a6c54d04f5 0xe0c2f946dd817a 0xd340c484088dbf)) (q (w 0xbac1d081cd054a 0xf4a1d0c12d0472 0x1042370c34b085e 0x1992371c3dd059a) (w 0x8a40f8466581a2 0xab411a46e5864a 0x1ba61e1826c8dcf 0xb9a375c2010569))))) (q (q (q (q (w 0xed42d446ed859a 0x25a377c641042e 0xcfc1e94097828a 0x92435846f1885e) (w 0x1b7e21686de8d63 0x18f2309c3310c25 0xd04332463d8662 0x7e615b81f88ccb)) (q (w 0xbea30ec32f0c39 0xe6425042fb8662 0x12861f4867c8733 0x12821d4c3410751) (w 0xacc22544a18856 0x195615986548897 0x19f615382ad03e9 0x16c2379c0ad02ad))) (q (q (w 0x1bc13e45b18696 0xd2c1e946f5848a 0x5ec0be81668def 0x6c17f81de82fb) (w 0x1d4046401b841a 0xbfe0f1859e841b 0x4f603b813d02d5 0xb842cfc2d903f9)) (q (w 0x1bee25a84e08df3 0x10a220cc4190799 0x8e427046fd871e 0x1c06215859c8dff) (w 0x104214fc29f0909 0x104a168c3e305a2 0x4dc28f43e38a5e 0xba410082e6890b)))) (q (q (q (w 0x1c0e1a483d68a5f 0x1c160c284630195 0x1c1e267833109a1 0x1bac24bc469092d) (w 0x4a6094855e8e13 0xc92385c52902e9 0x1c3617880d5067a 0x37a150c2a103f9)) (q (w 0x100a00ac0e3002a 0x8641cd470f878a 0xdfa388c3770822 0x3342dc4713821e) (w 0x1c560dd84288b73 0x1c5e09a807502d1 0xc12016c02d03e1 0x7bc35b4719867a))) (q (q (w 0x23602c808c8d6f 0xe9a1a9c3530abd 0x9ea1d3c17903c2 0x1d42cc471b80ee) (w 0xa0c0b34599859a 0x1d430d836a8e3b 0x62c0c8847086d7 0xf7c15583f88c37)) (q (w 0x21c2c0828e8e3f 0x1c861ee83fa8b03 0x1a2a017c02f03e5 0x1c9602a872380a2) (w 0x1042393c13702a5 0x6121bdc2cf06f6 0xaac11f47298c7a 0x51c03e8446847f)))))))) (q (q (q (q (q (q (q (w 0x6ac3284447849a 0x1cb608984708e57 0x1cbe1ef829907f1 0xb9c17482a90afd) (w 0x1bc03984488e63 0xf840c783fa8e67 0x1cde07a855e8e6b 0x1d4010801f0ad1)) (q (w 0x1ce614a85708ad3 0x72222fc44508bd 0x8041cd473b834e 0x32a100c35107f2) (w 0x6ac237445f88be 0xecc18c41ab8362 0x1cfe1ba85770e7b 0x19ca3a0c2c70abd))) (q (q (w 0x45418c46738562 0x79413e47438222 0x1b7a3a2c7330892 0x1ccc33e47478386) (w 0x8f412d82cb0116 0xfee1f083fa8e93 0x104a189c313077d 0x34048474b835e)) (q (w 0x8f412e87490e9b 0xf8c18a816c8e93 0x644055815887c7 0xfee0c683fa8157) (w 0x15ba3a7c17f077d 0xc9a2b7c73f0c22 0xde420b40db81b6 0xf940bd841486f3)))) (q (q (q (w 0x1c9e0c787268c23 0x122e14e817f0915 0x1d3a03bc07707d5 0x6b423743eb8276) (w 0x1d3e0e181708e7f 0x1d46059835f0609 0x7143544753868e 0x10a23aac5a30d53)) (q (w 0x1d5e1e281410ac2 0xffa012c0250191 0x8413e47598326 0x14c399808f0892) (w 0xedc0a9475b847a 0x1d6c0ff81f4876f 0x8f412c801305d6 0x4e16582c70a7e))) (q (q (w 0x11ba12cc33d0d81 0x1229fc18b0322 0x1d7604186c180fa 0x7f23afc3b707f9) (w 0xbbc17e476186ce 0x1bf60e286fc85fb 0x1d6a3b1c1910abd 0xb2c33e875b80ae)) (q (w 0x1d5432940138026 0x4c3a44755885a 0x1d260c681c88027 0x23a12cc0b704b1) (w 0x2dc2ec40398072 0x6fc0dc80ee8ecb 0x1ccc3a6825c8ecf 0x19f23a6c23d0eb6))))) (q (q (q (q (w 0x9e43a682e9042e 0x4c11e82e70a32 0x8f605885d88027 0x1b3a28cc1470009) (w 0x49c0e5474d827e 0x444065475b835a 0x12602480048ed3 0x123b5c75d02ed)) (q (w 0x15c224476d8106 0x189c0e3476f80a6 0x5406080de838f 0x1dce07c80ae8ee3) (w 0x40c2aa87670d1d 0xc9a081c13f02ba 0x8f2372c3430dca 0x8f60df87670aaa))) (q (q (w 0x40c02e80630ed9 0x17411e851480bb 0x10ac2a2405d8976 0x4c401680e28207) (w 0x47c2fe822901de 0x5dc1a185290936 0xb60ba81450792 0x61a11ec34307a5)) (q (w 0xe1c19241878166 0x3bc2e085d68a2b 0x175e2f685e28a8b 0xffa2a2c5550a89) (w 0x77418245e38312 0x12841b786708bdb 0xc1400c81dc8ce3 0x5042a94019860e)))) (q (q (q (w 0x9fa0eec15d02c6 0xd4a2a9c2cb03c6 0xe44214435186a2 0x185e333861686a7) (w 0x1a520e3c1b1038d 0xca22f2c1930bca 0x354016466786e6 0x1b9606a86e48eeb)) (q (w 0x1b3c0bb841d0a51 0x1de61a1877781aa 0x157a3bdc01f0635 0x972155c2b30556) (w 0x18e41ab42b385ee 0x18e616684e685ef 0x1b923bec1bf02f1 0xd0c1ec46e58106))) (q (q (w 0x1b8e1ba86e287b3 0xbfa34dc69b09cd 0x31c2e541e583ca 0xbfe0f08666818f) (w 0x5540ab8191015d 0x11bc0d583788ccf 0x1dfe11882e886f3 0x17ca39fc1a90e7d)) (q (w 0x16fa2f9c38f038a 0x145407747818076 0x1d9c0bc83c9028a 0x19940ce865e8f07) (w 0x19960ce84068cbf 0x15ba2b5c56b02a9 0x13a22b7c27b00d6 0x1e161f48423045a)))))) (q (q (q (q (q (w 0x10223c3c38f0649 0x1dcc290436f86de 0x17743c345df8bbe 0xaec20345dd81de) (w 0x1dce1b180ee8577 0xf041f686590816 0x25c0774787880e 0x6941c586d6812f)) (q (w 0x30c17f4789833a 0x151e0de854685ff 0x25a3c5c1850a7d 0x25e20483690ece) (w 0xd9e1b382c30805 0xa8625082a1080d 0x102a1b4c1370abd 0x1e360ce80ef06da))) (q (q (w 0xe7a3bec0d90ef9 0x49c29f439f881e 0x18061c78600881f 0xd621fbc3f70915) (w 0x10b43c4435981ee 0x1e260d986508917 0x159232fc3410cbd 0xc342478f8346)) (q (w 0xf2c13683010d4e 0xb040ae83c50812 0xe0d1806702c6 0x101204bc19d012d) (w 0x5761f481c5037a 0x101c20583ed0ee5 0x61c07741bd833a 0x9b604b83c107da)))) (q (q (q (w 0xdfa180c3c502f1 0x11cc2a8437f88fe 0xb840e2835287db 0x1016218860886a7) (w 0x105a0eec5a303b9 0xb342d4871d05fe 0x11fe1e4817288e7 0x13fe27f83310a0d)) (q (w 0x105a304c33109bd 0xf241b98179034e 0x78403583270652 0x1a9e16685a904f6) (w 0x73409185c90761 0xc3618682788763 0x101a2e4c60909b9 0x1804136471d8782))) (q (q (w 0x138419984de84db 0x1dce19984e08c03 0x147420886410b2d 0x62c0c883788b2f) (w 0x564056849286f3 0xa6c13c40ad8156 0x124e240846d0db6 0x124c14d807304f5)) (q (w 0x124e118829b88da 0x15c236dc2c1080d 0x13c202fc05f049a 0x14f2126c4ed0e8e) (w 0xba224ec3e9093a 0x103c0e5453d8dde 0x1bbe0d5840f8392 0x9c427783430875))))) (q (q (q (q (w 0x1de4016443b8026 0x1ac367402d81aa 0x1e46203808b078a 0x37c00a81050181) (w 0x30408087668183 0xf24178840902e2 0xd0c01686e50782 0x6da082c0d504e2)) (q (w 0x41427140e981d2 0x41621d82c10f22 0x4cc2e8873b02f1 0x3ba0dbc0d502aa) (w 0x17440ba4117822e 0x1c6617887188877 0x12ec0828189036d 0x1df42fe41058992))) (q (q (w 0x1c741e283250936 0x1d8a0dbc0d5080e 0x14740aa86410362 0x14bc1de83b50486) (w 0x1cee16686a70c76 0xb14099856b05cd 0x13c41f4862d02ea 0x12f4045806b0e76)) (q (w 0xb043c344bd8026 0x198a2b5c0d5097a 0x2a40e680910246 0x1d8e06a866382b2) (w 0x8bc12985d10f05 0x1d8c26382cd05d2 0x15ac0c4874701aa 0x47c2e8830084a7)))) (q (q (q (w 0x1c74192849b0bfa 0x15ae06a82c1080e 0x12f42b583e90db5 0x624331456b81aa) (w 0x15ae06a856b0cc7 0x1bb415285d1036d 0x84c37c41b7898e 0xfa42a8862d080e)) (q (w 0x4ac0d541b7836e 0x7340e4829b0427 0x1bb4174852f0462 0x10ea14dc30b059a) (w 0xaf424e80ef028a 0x17cc17082d903fa 0x62414d84c70c5a 0x12f42b584c5036e))) (q (q (w 0x139a0dbc25301aa 0x94e21680d50e76 0x1a9c1da82430b2d 0x94c26382cd0a5e) (w 0x3541858397085a 0x61c25b83a084a7 0x5d41e481450bba 0xfa420680d5049a)) (q (w 0x4042fd84088537 0x17741c680a901c2 0xf240a2852902ae 0x5d41f480d50266) (w 0xdc14d866301aa 0x354045809100d6 0x2e42cd41578026 0xe8215ec2f10537))))))) (q (q (q (q (q (q (w 0x5142ee81870966 0x13142e881750792 0x94c21a83e902ae 0x4140db80d5079e) (w 0xca429483a682af 0x147420881a706e6 0x6de16686a7076a 0x99c352878d03bd)) (q (w 0x1df40dc81070786 0x127c38741b982f2 0x10d40dc83c50796 0x10220dcc3cf0582) (w 0xb0413386a50d0a 0x4cc1e581550312 0x17440dc83e902ea 0xa5426c84bb01aa))) (q (q (w 0x4ce1e7801304e2 0x6e60e482130399 0x55c19e83410265 0x39c29f4105820a) (w 0x1322073c6ef0372 0x4dc0aa4105820a 0xcac1e481708267 0x14740f08373034e)) (q (w 0x4de13d827f0a9a 0x14741b9860504f1 0x5ec22f4157882e 0x179c088856901f2) (w 0x156438b816b041a 0x153207cc075026a 0x6e62e186d305fe 0xc2c08280f90975)))) (q (q (q (w 0x56407981cc820b 0x1d40dc41598322 0x147423941b9859a 0xb04332420d859a) (w 0x94e06881bc8427 0x9c414a82c10959 0xebc041822285ff 0x69409783870f06)) (q (w 0xd043c3865f037a 0x7f2041c2c101aa 0x124c073422383ae 0xe1e37682e90a5e) (w 0x3540db833d05fd 0xbfc1c384d285ff 0x6da17fc2cd0616 0x4bc06041b781aa))) (q (q (w 0xea40de825306b6 0x13c17f83410582 0xb341c341bd820a 0xbfe1a081b684a7) (w 0x6f4265825309da 0x13620dec30b0026 0xe8c20442538026 0xf1c28a8325033a)) (q (w 0x13221c3c7390786 0x6f4206843505fe 0x1d436241bd8976 0x6f60de84bb05ff) (w 0x7841b985d30651 0xd0c166827f0a9a 0xd0c01683d2874f 0xe9c03584c9005b))))) (q (q (q (q (w 0x6f617f81bd04e2 0x12ea15dc2bb03f9 0x6b438241bd837a 0x139a17fc71702d6) (w 0x17cc10943a7837a 0x26c0fe43a987d2 0x23c2b487048137 0x101e2458574875f)) (q (w 0x4d403a86d905fd 0xcb413686fa85ff 0x138416083e90742 0x8ec17f426d874e) (w 0x9c414a84c90ae2 0x14402a804f0616 0x138c13682ff820a 0xe1c041426d84a6))) (q (q (w 0x13c160834101aa 0xbfc1368271020a 0x14c412684ca8107 0x1b7c35581a7058a) (w 0x20c27883e9085a 0x6f4009826d072e 0xe3417087008107 0xe9c21583a8820b)) (q (w 0x128415d424d8106 0xfa42f98105033a 0x4c12684f10856 0x12ec041c083037a) (w 0x6f6121827a820b 0x84a126c2450e35 0x3fc1d642138d52 0x1b5c2ce822506c6)))) (q (q (q (w 0x118425542258712 0xadc16c875484db 0x19fc0ae86ad03fa 0x87c1bf81e882bb) (w 0x59c2d483150226 0x1e428e84170506 0x1e61668589035e 0x2b41ac814f05f5)) (q (w 0xed42b740ad839a 0x4ac39f41138aee 0x6120a7c1cd0392 0x14e40d8853f0f02) (w 0x59e121827b00de 0x14f210fc4970569 0xc25d4283859a 0xade1b48154856b))) (q (q (w 0xe5c365807909cd 0xa940c483b08577 0xfa4365842d0c16 0x10b410942fb86b6) (w 0xf04195421387d2 0xc5635681fc85ff 0x87e1cd8207043d 0xcae02a80510891)) (q (w 0xb04227826104dd 0x1baa1acc29500ce 0xba4173827b0486 0x14d4139831286d3) (w 0xb1c1f383a10702 0x12a424a83690596 0x1c1421e831f030a 0x1440d681a90ad2)))))) (q (q (q (q (q (w 0x1c5c047816b00aa 0x4c1fa80750116 0xc4e09a83e9081a 0xd660d183590d5d) (w 0x936004824d0001 0x9c410983590989 0x93416283e9079e 0x1d4045808f0ad2)) (q (w 0xbaa109c0130626 0xd6425d421f843e 0xf3c1388213072e 0x118a109c31307d2) (w 0x1664273424d8902 0xc5a109c2130627 0x18da139c3b904e6 0x9ec045824300aa))) (q (q (w 0x121acc52f05ce 0x1e142cf436980ca 0x6240e481a709d2 0xdfe216867f0ca6) (w 0x9fc119802106b1 0x1c221acc2e9011e 0xe061dc82430442 0xb9c152837f09c1)) (q (w 0xe9e1f483a0870f 0xd6c1d54387870e 0x48c05684dd068e 0xdcc18781cd077e) (w 0x14e416881670362 0x1cc11784e70c76 0xd64384829d04ea 0x4c0f182e90a5e)))) (q (q (q (w 0x2b627082e707ea 0x1c2414e857709cd 0xe042888279015a 0xba4297801307ea) (w 0x137c1c384bb05ce 0x124401240ad820a 0x24413b87330016 0xb2c10f40258116)) (q (w 0x11940124167858e 0x1540288744804b 0x15fc0b34025804a 0x961398025058e) (w 0x59e27082c106fd 0x59e0b386390159 0xfa4162855b0991 0x2b40b3802506e6))) (q (q (w 0x18e41fa80130426 0x41426f84bb015a 0xc2c2e440038006 0x96001832d05f6) (w 0xa056c6010005 0x1e438341678df6 0x1e6199830b09fe 0xb9c15282bb0991)) (q (w 0x1dcc00180790c72 0x5aa012c0250006 0x15402881ad075e 0x1d409a80f90a76) (w 0x138203cc4d10986 0x41403c8333004a 0x10b40ae40258006 0x1e626480250626))))) (q (q (q (q (w 0x66c0a082610799 0x6e427383e90bba 0x96417886dd060a 0xcb40b380b7015a) (w 0x9403c84c90006 0x1e62e48002804b 0x576121830d05a1 0x19fc0fc822503f9)) (q (w 0x66e1ad842d0aa2 0x14bc384815d09bd 0xb3414182e705d2 0xfd414a819b09ce) (w 0xc1e7801304e2 0x139a03cc079004a 0x1d1c001832d036e 0x2b4001c02500f2))) (q (q (w 0xe001816680f3 0x7c4019874d0209 0xc38686d50452 0xe138802500f2) (w 0x262012c1af0391 0xf8c1b540798496 0x12ea04cc075035e 0x6cc20a406780ce)) (q (w 0x8a41c940ad87ca 0xc04147811d0642 0x47621284270786 0x5761a1877907a5) (w 0x15220b3c3850b29 0x7c20cdc21b0432 0x5d41c282850bf2 0x17da0d8c325064e)))) (q (q (q (w 0xd40bc40c5818a 0x5401e80e2806b 0x38e1bb8416807b 0xc8a03cc2b900f1) (w 0x22a0dbc38d03d6 0x7d2004c08f0012 0x11c429882cb0ce6 0x72c0ca818d024a)) (q (w 0x11aa0f1c6a10392 0x18d20f8c6310c66 0x74c0458091003a 0x10241f4843483a7) (w 0xaa40fa41f98816 0x7400682408427 0x22c048825f04b6 0x7c010831a8437))) (q (q (w 0x72a010c63d011e 0x7c2e5421f8c5e 0x5b4004808f0276 0x4ee228821f02d2) (w 0x89626680130995 0x1c2a121c33b060d 0x3ac06c8477023e 0x54098876681b3)) (q (w 0x96e00b85a08497 0x18620a9c19302a5 0x1a1c18b426185b6 0xaa433c42738632) (w 0x9de043817484eb 0x1de03b87170001 0x16e177874300b5 0x59a13cc2b105d5))))))))) (q (q (q (q (q (q (q (q (w 0x6c135416783d6 0x9ae00a875c8037 0x3ee07d80f70399 0xe20a9c13502a5) (w 0x434237818500e6 0x90a01cc1cd0392 0x1954175424385e2 0x17f43854283855e)) (q (w 0x1b3a06cc28501b2 0x1fc128429d810e 0xc1c107825a80ff 0x1dc205cc0b9060a) (w 0x1acc0f9425181d6 0x21c147425b8d22 0x11c00780908573 0x924143400f8076))) (q (q (w 0xb6c31540478522 0xce40b342878712 0xa2e0f7828a82cf 0x51e0a3808102e9) (w 0x1ac215dc0650a65 0xa02024c6b50092 0x214145428183ae 0x18440ca855e8517)) (q (w 0xf7420a854b022a 0x9407a81ca822b 0x19ea168c1af0276 0x76c31f42db87de) (w 0x4ee07a813a85f7 0x1672186c42d0cfd 0xfa42128107023e 0x1a94024866e820f)))) (q (q (q (w 0x41a187c2490522 0x158438a4313885a 0x7b604281ec8633 0x66a191c11f0729) (w 0x3fc08b419b842e 0x37606e80ff8306 0x16fc02a800b0ab1 0x36e0f780da822f)) (q (w 0x157a0c1c2230605 0x7241ff810d0406 0x85e3188633039a 0x7a60f4824d0ed1) (w 0x93630986cd0a85 0x5b4004802700ed 0x1de03a836b0a56 0x5a60b4876902d5))) (q (q (w 0x5b6389861f0b9d 0x7a215ec33d0579 0x6b410f4027804e 0x4a6092812883d3) (w 0x1b22010c3310041 0x95c3ac875f069a 0x185210fc193039e 0x65434642578376)) (q (w 0x96405b85ec8607 0xa641fe425985e2 0x1c43b7429987be 0x13aa193c091011e) (w 0x3ba1acc0130006 0xdae1e481450ea6 0x6c21bfc19d0d5d 0xb6421241b181aa))))) (q (q (q (q (w 0x45c3c542d987de 0xd4415883f88703 0x634327816d0abe 0x14e430f83dd0a9e) (w 0x1c4a0b6c0f5035e 0x32c23284af025a 0x5fc0be872b0c9e 0xe0407a816d032e)) (q (w 0x16b430f82d100e2 0x5b601281af08a2 0x9e2168c2c10c91 0xb2c16381f50afe) (w 0x1cb425742798e62 0xd3c13a857e8703 0x57414286d4870f 0x7d41ab871e82bb))) (q (q (w 0x3ec3904389894e 0xe5618084288727 0xbaa1d4c3e9086d 0x30c1ca4217842e) (w 0xc6e18b831b06e6 0xac4172820307f1 0xb960d684428407 0xb6a1a8c2c906a1)) (q (w 0x8ac01742db83f6 0x8ae10e8316805f 0x1a2a1cac00309c9 0xce434c43ad80da) (w 0xfbc212433985e2 0x18341328162875f 0xec624081e684cb 0x13b216dc2d505b5)))) (q (q (q (w 0x11ea1dac0030026 0xbfc2144205840a 0x5ac08880c685ff 0x74a063c1350a76) (w 0xd6427a4111894a 0x60e3b0818282d7 0x12120e9c33b04b1 0xdac0d842598316)) (q (w 0x6c6178833b0cb2 0x362016c6e50059 0x1c0c36a802d02ba 0x36619d82f101aa) (w 0x132406c81b10e05 0x126c142802c81b3 0x10740b8802d8792 0xf4c1eb80d50eee))) (q (q (w 0xb40bb415d8686 0xd0c1eb80d502e2 0x8b406a8580805b 0xb408f85fd0646) (w 0x41426d41b182ba 0xdba116c433020b 0x7740ad826301fa 0x3fc1498433045a)) (q (w 0xc8c0fb83d707a6 0x17f424d83c90782 0x3640ae802d023e 0x35413581b10686) (w 0x17f424d83c90d9e 0xd0c0ae802d023e 0x69c09181ca81b3 0x5436040fd805a)))))) (q (q (q (q (q (w 0xcc1a180d501fa 0x35406c857b0e16 0x11c206cc4c90686 0xb0433740fd832a) (w 0xb4125875c823f 0x41608284e4805b 0xca20aec5730d49 0x120d8c38503d6)) (q (w 0x1a4c06d83a5002a 0x51c11e80d9067e 0x5614e83c90992 0x10bc19f802d0ee9) (w 0x132406a80d9047a 0x5626480d5002a 0x582016c0d10a29 0x6f2030c14300c2))) (q (q (w 0xb7402340d1858e 0xd3c2eb404783d6 0x924148826681b3 0x75c1b882648287) (w 0x51e17883050486 0xafc01f80a30141 0x28603c81fc807f 0x6f613c875b08e1)) (q (w 0x7320eec6f109c1 0x7760ca81dd0256 0x6f40fbc1a90e91 0x1bc427081dd002a) (w 0x139c1a1857d09ca 0xbc405c81d2837b 0x4b40e640b98686 0x47c02f836883a7)))) (q (q (q (w 0x1fe16f807e823f 0x7bc04280d70ced 0x1ac061867683bb 0x942116c6c50b7a) (w 0x8f62fe81190642 0xca2121c42b020d 0x38c244424b83de 0x35c12540e38cd6)) (q (w 0x2e2125c343000a 0x12ec36380b7028e 0x1ae426d40b98686 0x1b1c00a829109ca) (w 0x1bc42d884e709b2 0x1b44270414789c2 0x15940ee800484a3 0xb9c0c482c50a2e))) (q (q (w 0xa4c37884e70b22 0xabc25d84e1067e 0x1b1c12a825109ca 0x10342194147828e) (w 0xd0c1e981bd03bb 0x9460a383f5072e 0xf4a131c29109b5 0xe5c1fa834303ba)) (q (w 0x21433b41dd828e 0x92c06b81ef0836 0xf4c28b8565000a 0x77427382930686) (w 0x1b1c12882630976 0x110426c82af0bc6 0x2e4363825104c6 0x2e60a3839707ea))))) (q (q (q (q (w 0x12c206bc26309b1 0x542be84e7035e 0x2e42728343028e 0x51e00984da8173) (w 0x147c0c484a10b09 0x5405c8135020e 0x10ac15041078856 0x41c0ce81dd87d2)) (q (w 0x772083c38f071a 0x1c0428f818905c2 0x2e400a8135020e 0x2e40a6808301ae) (w 0x19b4349410789ce 0x7f425f838505ba 0x1ac0c482d70aea 0xcfc218852302aa))) (q (q (w 0x35c02c8263026a 0x5405c814d0106 0x30409185ac83bb 0x8f434983c10812) (w 0x147c0c4840d029a 0x52c00a80b9026a 0x1a7c08c803c8183 0x7bc0fe82c30182)) (q (w 0xd0c116814b097e 0x20c06b826305ae 0x5420680b9029a 0xde201ec10703ba) (w 0xba40aa823108da 0x5409a85ab0dce 0x53404180d700b2 0x41c0ee84e10172)))) (q (q (q (w 0xfd4082803d058a 0x1201ec0b9029a 0xf412486a50516 0x2e40a6808309b6) (w 0x17e160803d00be 0x1362041c03d07b1 0xf4303405f80be 0x74429680e28183)) (q (w 0x1bca083c5390bc2 0xab412f4119826a 0x41c08c852d01c6 0x148c29c805909ba) (w 0x10ac27384e1035e 0x101405c80150106 0x1394060805f007a 0xa44023815c807b))) (q (q (w 0x173405c40478492 0x11c03f405f807a 0xa4400a81af09ce 0xf402f84d904d2) (w 0x22a01ec4db0172 0x64c012404780a2 0xf40dc81bc804b 0x136200ac343002a)) (q (w 0x78430e403d828e 0x20e0d482e480bf 0xeec1dc82b30ab9 0xe4c0d540b980b2) (w 0xe2c35f84228183 0x41e16f861681c7 0x96a08cc1930b15 0xada0a5c1fb05aa))))))) (q (q (q (q (q (q (w 0x7240e6810d02b2 0x6e615482e682bb 0xb620dec35507fd 0xe7c0e541dd8386) (w 0x1a5407983b683f7 0x3ee0c880fb039a 0x12ea0cfc19f0975 0x2c425d40bb8176)) (q (w 0x56e0ad84ba8163 0x12ea0afc15f0975 0x58425d422d8a26 0x58e0b184ba82c3) (w 0x12ea031c0630975 0x2d425d406980d2 0x4fe09f84ba816b 0x12ea0a0c1410975))) (q (q (w 0x2dc25d41998332 0x2f605e84ba816f 0x12ea0d1c1a30975 0x15b425d41a18342) (w 0x92e2ec84ba847b 0x12ea08dc11b0975 0x169c25d42518aaa 0x12e0a6804a84b7)) (q (w 0x12ea131c5a30975 0x183c25d42678c1a 0x13602684ba84d7 0x12ea142c6490975) (w 0xc425d428b8d02 0x2fe05f84ba8063 0x12ea14ec7570975 0x151425d42a18b6e)))) (q (q (q (w 0xade2b284ba8567 0x12ea161c7650975 0x159c25d42c78f1e 0xb7633a84ba85b3) (w 0x12ea168c2d10975 0x18425d426584ca 0x4160a6810480c3 0x15720a6c3390975)) (q (w 0x34005825d077a 0x5ec31387368017 0x1c84388839d0e5e 0xf74100854b0a9e) (w 0x10a41d48426801b 0xfc40a083cc82f7 0x157c0e880d88403 0x3661a7871f0556))) (q (q (w 0x7460a0819902c1 0x3f2155c26b060d 0xb5421040fd831a 0x8dc00742e187de) (w 0x81c1ab400f8082 0x1060c983fd0d2a 0x149a103c6410abd 0x87c2f840838106)) (q (w 0x46615781190326 0xc22019c0330069 0x45201ac35f017a 0xdd42a640bd8406) (w 0x3040e44115859a 0x67c05d81608183 0x3dc32182068177 0x71c0e682b10552))))) (q (q (q (q (w 0xf740c985910d2a 0x67e16481b881ef 0x16920e3c18b0265 0x11f4139420381e6) (w 0x194420984450766 0x189c085873c840f 0x16cc011853a8217 0x97c0ff821a8047)) (q (w 0x186c09281ca83ff 0x164055815d0356 0xc26d40ab8b56 0x8e011845e824b) (w 0x5760368071063d 0x17d4046801f02d1 0x177c22b845d02ba 0x23615784d8803f))) (q (q (w 0x7a0aec7670c95 0xd9c0fe401f826a 0x3f4313865682d3 0x67c23681f50182) (w 0x137a060c3dd0ce6 0x87e371819f802a 0x94212fc58f02c1 0x4fc0444273819a)) (q (w 0xb96058824a8113 0x89218fc3e907d9 0x6e2112c4cd0006 0x1f42bc43218532) (w 0xc8e00a864680fb 0x42a062c37d0189 0x540bd410b821e 0x5ee198824c821f)))) (q (q (q (w 0x2a126c3330225 0xbbc010400b80ae 0x11e03680468043 0x1b60e5813b0391) (w 0xd1c09dc0b7060d 0x86414c82168653 0x16ec113421785d6 0x10fc0f8429984ea)) (q (w 0x38219cc02100b6 0x12e219dc1310166 0xc7623f8177063a 0x2ee1e280630175) (w 0x7160e2838f021d 0x8b416e83530565 0xb3c33e42dd80c6 0x101a19fc2eb05d2))) (q (q (w 0x34c3b54343885a 0x69c1e4815686a7 0x4dc035817702ea 0x44057413781aa) (w 0xd3c1fd80d882af 0xd560d3832281b3 0x96a02fc05f0d39 0x63c099425b816e)) (q (w 0x9f410e827a8267 0x140dd8030843b 0x37a018c0b50162 0x38a07fc17101fe) (w 0xc7c20182630416 0xa32071c3e906c2 0x7ce0f9865b052e 0xac07780b101c9)))))) (q (q (q (q (q (w 0xd04016402b819e 0xd1c05b8308805b 0x98e111835d0417 0x184c2a1838102f5) (w 0x3bc05982a282f7 0x109c1f881fd071e 0x9ee1788425075e 0x57a015c02b01bd)) (q (w 0x614207427d816a 0x8a401981f28547 0xa242ad828d0796 0xa5c1f482df0386) (w 0xf3c21b8087079e 0xb92019c03d0992 0x21c08e41a18342 0xcc08ec2df0386))) (q (q (w 0xeb2019c03d0992 0x96408b85230322 0x4d426f86890a42 0x8a622882a283e7) (w 0x180412cc3a709c1 0x15c0ea823e851b 0x11e410d822701b2 0x18840f886310432)) (q (w 0xa3427282af0872 0x4c27086e70eb6 0x13643008033081a 0x2bc22c84a28067) (w 0x7f41a184c8815f 0xc5206cc2870296 0x8941a181c303ba 0xcc0f9842d01b2)))) (q (q (q (w 0x7f206cc3cf052e 0x10b4143814b01c6 0xcc06c84db03bb 0x36600983cf052e) (w 0x8120f8c1590759 0x1c7c02980570672 0x137c113821b047e 0x18c417582e70432)) (q (w 0xabc00983970506 0x151c1d1842880a7 0x82c01a83c1020e 0xd61a382df0276) (w 0x364206805309c9 0xa1c0b440538066 0x52c2e483e9085a 0x464272801309b6))) (q (q (w 0x3fa02bc5c9065a 0xcb409f82c304e6 0x58206cc5c9016e 0xa241e583c70032) (w 0x62423881e900d6 0xb1410c82170712 0xb9c141863105d6 0x36426482af0c66)) (q (w 0xcb41cb81dd09ca 0xa5c02b80b70c12 0x14c0a385c9079e 0x31a019c4d90066) (w 0x6a439f80830e52 0x54c0c980fb0392 0x106057804080a7 0x25c0fc83910ec1))))) (q (q (q (q (w 0x156c16b809f013a 0x47202bc3e905be 0x4ac3914097886e 0x7240e685e70352) (w 0x27608b875b026a 0x27e09982f70bc9 0x3a41f080410e4d 0x434339809f00aa)) (q (w 0x64c07d81cd0392 0x840f380c8813f 0xec40bd40af85de 0x72434681a90e7e) (w 0x33c0218120818f 0x151c002838b025e 0x10e05880b50566 0xbbc1108021018d))) (q (q (w 0x3f4241817a818f 0x3260638195031a 0x1aea067c16f01b9 0x11241fb82890476) (w 0x11c088806b00e2 0x11e02c840d0116 0x11a03fc00700fd 0x7c05c852105be)) (q (w 0xc2c1e7829700fe 0x7e0a384c90066 0x192a023c5cd09c9 0x10342c681c30c9a) (w 0xf3c14b803301aa 0x7c02c808b00d6 0x7c2e68104803f 0x14a413b401f8066)))) (q (q (q (w 0x73c28d407f81aa 0x2dc1828307069a 0xb840fe40b985e2 0x366143842d01c6) (w 0xe9a06ec14102b5 0x38e27284e1065a 0x93c10081c501dd 0x6dc2d781fd05aa)) (q (w 0x3fe17880b7030e 0x38c07f86fb04b1 0x38e2728033003e 0xc9c39f80450395) (w 0x8dc11981f508da 0x2e619e80b8808b 0xa0c11884410531 0xabc13886210872))) (q (q (w 0x7c01980b909c2 0x139205cc0e3055e 0x1bf2071c38301b2 0xd5207fc02d0782) (w 0x4c409781cb0b82 0x1c7c1a683ab0246 0x8bc1628219044e 0x103431082e70506)) (q (w 0x9c415783410706 0x7c071838301b2 0x7e0a380330172 0x1362019c0d50e9d) (w 0xd3c0ab401f803e 0x11c41fd87270266 0x9e407d812708b6 0x1fa05cc193039a)))))))) (q (q (q (q (q (q (q (w 0xdc203fc3410706 0x99c00c40d9841e 0x38e0a083f28033 0x1892083c2b10469) (w 0x7c40454111831e 0x1c8c08cc1350d12 0x1a240c8818b022e 0x4d427084df013a)) (q (w 0xf3c12c8436813b 0x88c142411d8c02 0xa941698441042a 0x103417582e90736) (w 0x4862708271003e 0x2dc0c4806702c1 0xe1c2bf84dd0642 0x1cfc238848f0242))) (q (q (w 0xf141ed83730b8a 0x69c0d48425084e 0x1d6c206858d003e 0xa3425884e109ca) (w 0xb6c27084c9013a 0xe8204ec601023a 0x13ea08ec3e90c02 0xdcc053854300ae)) (q (w 0xae42ad81e1005e 0x47428081c3010e 0x7c12483cf07d2 0xf3c04b8601013a) (w 0xc4a017c2df013a 0x15e18682870b26 0x45c2f3818b0231 0x14402984de813b)))) (q (q (q (w 0x139426485e9022e 0x14e017801f00ae 0xd2053c057003d 0x29c272403583b6) (w 0x38208cc02f014f 0xa72070c0b7068e 0x149408481610146 0x84410786830312)) (q (w 0xa1410080c70086 0xafc17985c909ba 0x9c420681fd04c6 0x1e403383970492) (w 0x322021c04d003e 0x172426e805b0042 0x8540f68005006a 0x9c4206804d0086))) (q (q (w 0x13241cb801f0492 0x14c017811909be 0x20c1ed8602806b 0x69c02a80fb0646) (w 0x54c13481930bd2 0xbc26484e109ca 0x160c0c1404384b2 0xfa42fd86a30096)) (q (w 0x40406f404b85e2 0x52407780b3060a 0xe3c20f80050d46 0x30c147832503de) (w 0x92429d85b300d6 0x69c178801f057a 0x6dc025843704f6 0xcb426486fb05e2))))) (q (q (q (q (w 0xbc12483cf0086 0x30c17f4043803e 0x1ac29d85f5034e 0x9241c681eb051e) (w 0x7bc28c404b803e 0x3542f5828f02f2 0x18fc0ec80a080a7 0xdb404d408380ca)) (q (w 0x6ec0f7837f000a 0x17ac029828f0382 0x20c2fd83e90492 0x7c021802f0bf6) (w 0x14e02183cf012e 0x92402981eb0571 0x10e021801f005e 0xa1400281d903f9))) (q (q (w 0x1adc02680790ae6 0x7c021802f0492 0x7ac052828e8087 0x924021838d021e) (w 0xc8a017c01f005e 0x82402781a70dd2 0xeac2f48269057e 0x12c03c81fd06ca)) (q (w 0xd0402b80a70992 0x121c0778683003e 0xd401780ff0706 0x6dc01f81fc8087) (w 0x58405d83c90646 0x13403c8251000a 0x1adc2c782490d6e 0x121c07780b10492)))) (q (q (q (w 0x15c1a080ff0706 0x10c01a801f005e 0xc0414d85ea806b 0xe2c066831908ea) (w 0xbea021c34701da 0xbb418b404b80ca 0x10a40a283730832 0x95c02185c101de)) (q (w 0x7c01782490376 0xbbc27e83470ea2 0x15c282831b05da 0xae40f081c3005e) (w 0x10e00f8249010e 0x10417a831b09bd 0x4cc1f087350022 0x43407d80e90e4e))) (q (q (w 0x10340c981cd0392 0xbc1cb81c302ca 0x7c12482b903c2 0x1fc01a8043010e) (w 0x27a020c035005e 0xe5c20684e50c12 0x59400f802f00ae 0x9a2021c041006a)) (q (w 0xc942728475034e 0xcb4021838301aa 0xd401780570082 0x163c08d402f803e) (w 0x14034827c8083 0x4fc04480410102 0xb7c00f8035005e 0x6ac31481ca805f)))))) (q (q (q (q (q (w 0x73201ac46d0cba 0x14bc01a81290322 0x2ac0ea40358c76 0x19a4120847904ba) (w 0xbac19f82ad0cd6 0x10627382cf00b2 0xb3c02082e303fd 0xd2020c05909ce)) (q (w 0xbc27382e90466 0x244005801d0082 0x139c2d580590a46 0x139a005c02f09b2) (w 0x3c42dc4035805e 0x90a020c17302ee 0xa9427184e70b1a 0x14e167877e8087))) (q (q (w 0xa9c029846d01cd 0x10e2708043055a 0x138a029c3c50811 0xf42021c0430b62) (w 0x9c4218834b01ae 0x136202bc4e30086 0x150427340438086 0x9842734059841e)) (q (w 0x166187814300b2 0x21426f805f09b9 0x17e148801503ae 0x77c03cc3490bb5) (w 0x47c270805900be 0x9240a182910d4a 0xa9427180570086 0xb7c21984c08087)))) (q (q (q (w 0x138c04682a5061e 0x15e02184e50086 0x6aa02cc34b0bb5 0x1362020c1a70082) (w 0xabc02b84e300b2 0x17e3b385d480af 0x10e021805709c9 0x5dc0c380cd00bd)) (q (w 0xbec002405788fe 0xcf417880db0576 0x1b14038822880bf 0x1264270407f835e) (w 0x11c26c40438086 0x10c27180590b62 0x11e06a87828087 0x6aa02cc2b10379))) (q (q (w 0x136a040c1c90d1a 0x1ac08a40838086 0xdd420b81a700ae 0x15e2cc84c9059a) (w 0x216166832f0225 0x21426e834900ad 0x15e0cf85990992 0x139c081818903a5)) (q (w 0x138c26d80570582 0xf202bc4e50086 0x10e27080570086 0x1384021819303a5) (w 0x15e27186f70087 0x10c427280250991 0x139c271804300ae 0x10c2718057085e))))) (q (q (q (q (w 0x15c21884e4804b 0xc72042c4e30086 0x5cc0c283c5000e 0x79413f40078082) (w 0x6e4045805500a2 0x10616686ed0562 0x1ac0378073000d 0x138c012819f0082)) (q (w 0x20c0428269034e 0x139c04285cd09b2 0x10c2718057085e 0x16b430f8022800f) (w 0x1152011c1af0b7a 0xb2429d80930a5a 0xf9405681b30302 0x55402885a50022))) (q (q (w 0xb3c2084011826a 0x5ac282402586ee 0x10e08b807e8083 0xc0202bc6b70009) (w 0x6941bf81fd007e 0xfe075808705ae 0x1ae287802f09ed 0x195a037c1350e49)) (q (w 0x1a241d640738216 0x89426b407f826a 0xf0406d80048107 0x111c01f837f00ca) (w 0x80c361403f81d6 0x7404840658322 0x8e40fd40858116 0x139a046c12d0b8e)))) (q (q (q (w 0x1c046806b074e 0x24e01a84da80d7 0x21c0238363007d 0x2c26485d30362) (w 0xfe1a0800709ca 0x5b427084df09b6 0xd4003404780d6 0x17a01ac04709b6)) (q (w 0x10c25a84c9088e 0x62c0084043800e 0x10c27040118046 0x1394005803f0582) (w 0x137c01a8011000e 0x136c003802f09ce 0x9c408280408023 0x1a32008c0070022))) (q (q (w 0x1fa008c0110322 0x1b1403281c90316 0xbc08b84e7035e 0xccc0464023800e) (w 0x2ba01ac0070022 0x4e433382ef0442 0x1164230807b0076 0x11bc23584530902)) (q (w 0x5640458091010a 0x1201fc007038e 0x88c17d828103da 0x54404040438492) (w 0x137401082fd030a 0xb5c31f81cf0086 0x92426482c100fa 0x14402a804f000e))))))) (q (q (q (q (q (q (w 0x8c1388073007e 0x5540c480528043 0x25419d813902ba 0x12c002803b01a6) (w 0x1724160844706b6 0x9c400384c909c2 0x24400e8037065a 0x10c31f401d8116)) (q (w 0xb5c223801d009e 0x8426485c90582 0xd401180070616 0x139c003800b0022) (w 0x1a005c007005e 0x2e005803d024a 0x1a240c8818b00dd 0x6a40374011826a))) (q (q (w 0x7340e485a501e6 0x4d4344809d0022 0x105c1d9822a8023 0x760d7874b040e) (w 0x3dc005c00b09c9 0x8e00380930043 0xe2017c01f09e1 0x3e408b81a900a2)) (q (w 0xd607d82690326 0xd041d582090df1 0x14dc22083230706 0xa54273871904de) (w 0x2a41a683f509be 0x1c9c39a804f054a 0xd407481330222 0x3ec0d3810d0246)))) (q (q (q (w 0xbc0c98269039a 0x8401182710026 0x86003800b079e 0xba201ac2b10425) (w 0x23a01cc2cb0336 0x1d1439983b90ef6 0xaa401a81e50656 0xe402880550562)) (q (w 0xe4198809e8073 0x44400380110172 0x4408680e90266 0x64c13481cd01f6) (w 0x2c010802301ee 0x88c07780e3000f 0x5340b3802d0652 0x1392005c00705e2))) (q (q (w 0x15a008c007056a 0x8612481db0502 0xc1a011c5990991 0xfd419e871901b2) (w 0xb600380b70022 0xf7426f837b0181 0x4426d80930016 0x941a8400b89c2)) (q (w 0x6cc0da83dd001a 0x4435e83750d2e 0x82006c00b02da 0xbc4016813b00c2) (w 0xcb419984db09be 0x2c1cb80b7001a 0x302005c093000e 0x361ee81af0c9e))))) (q (q (q (q (w 0x2dc07081d10d05 0x4f406184e1000e 0x13c01b85690002 0x954045808f0012) (w 0x86003800b00ea 0x9e423680fd029d 0x15a40008245043a 0x1d6c083808f0012)) (q (w 0x1c03a80d10116 0x8400582550022 0x96a005c4c909c6 0x2c010c00700ce) (w 0x2c03c84da8017 0xb6381800a804b 0x9ac0eb83710609 0x1c00883f50556))) (q (q (w 0xe634d800a806f 0x8c01c85ef006d 0x2dc132802500ea 0x1c0058349005a) (w 0x1364005c0210992 0x10fc01d83268043 0x2b4320866b0cfa 0xabc156819702fe)) (q (w 0xbaa011c00701ea 0x3d40388023008a 0x1b40e484510c3e 0x8e0d785ad0b56) (w 0x2c010801f09ce 0x640b140258992 0x9601284e28033 0xb6003819901b9)))) (q (q (q (w 0x1403180170555 0xb4341802b01ca 0xa4c00380b7009a 0x9400583450e06) (w 0x2c00c401789c2 0x1c05b8349000e 0x2c0d184e48017 0x1bfc310400b800e)) (q (w 0x9400b83970016 0x1c0ad400b8042 0x66003815e802f 0x58a010c0070459) (w 0x1c0344025800e 0xb6003813e8057 0x8f201bc0070345 0x1c1254039800e))) (q (q (w 0xf600382508077 0x65a01fc0070099 0x1c0004043800e 0x116003828a8003) (w 0xada023c007017d 0x1c163404b800e 0x13e00382d8809b 0xa82028c00705a1)) (q (w 0x1c12f4053800e 0x15e00380b480ab 0x2c202ec00700b9 0x1c161405f800e) (w 0x18e003825a80c3 0xc2032c0070341 0x1c16e4031800e 0x1e003808880cf)))))) (q (q (q (q (q (w 0xd4a017c02f09dd 0x11c01e8053037e 0x2c0308063005a 0x11e00684e48017) (w 0xbaa030c00b09b9 0x18417c84670732 0x152031c16d0622 0x172429486b70c8a)) (q (w 0xb141b98063065a 0x2b43c4864f0186 0x3d402183e502fa 0x16b40e4861f0a72) (w 0x2c0e781af0492 0xfd401f803700a2 0x11e27184c9008e 0x1134224800f08d1))) (q (q (w 0x1362007c247053e 0x9b43894047808e 0x3c1f582ef0196 0x5f43c480ad0c82) (w 0x1c407a804307ca 0x724228861f0a72 0x6bc00681cb00da 0x2c02384cd09e6)) (q (w 0xac02b8018801f 0x3e02e800e8087 0x72c1ba812b0039 0x6bc37d816d0eb6) (w 0x3c264800b072e 0x1322007c05d09c6 0xcda007c00f0046 0x19ac24684130bfe)))) (q (q (q (w 0x6540c68621046e 0x6bc29c83dd0b22 0x843b3401d85ce 0x21c01f8173000a) (w 0x3c003c007005a 0x15c012400f89b6 0x13c15d8005800a 0x1602980048043)) (q (w 0x1c264855709c9 0x314225855e8047 0x16440c68195003a 0x5427284df055e) (w 0x35c0308397079e 0xf5c01182c9059e 0x1c264800f0696 0x1004270401d89b6))) (q (q (w 0x139403080d7055e 0x103400e843307aa 0x12c4270401d801e 0x3c00e85b1035e) (w 0x3e26d80070992 0x3c001c00309c5 0x8e04c800e803b 0x13ac0d783410419)) (q (w 0x1394011801d001e 0x142200ec00f0026 0x3c272801d076a 0x174264401d801a) (w 0x9602e84d48047 0x10200ec01d0045 0x674010403f826e 0x5c2010c0cd01a6))))) (q (q (q (q (w 0x166400740418ece 0x13e2d884e4808f 0xb401080650081 0x13c28584d30043) (w 0x13b2020c01d008e 0x51c02084e50b62 0x3400e800f04e2 0x20c26a400d8046)) (q (w 0x8e129800e803b 0xe007800309c9 0x13bc138824d007d 0x4c023801d0006) (w 0x3400782cd04e2 0x188c13a80bc8007 0xf7416683350e22 0x174267401d869e))) (q (q (w 0x9201fc00b0d72 0xc35c803f003a 0x1322001c00d001e 0x87c02384e50042) (w 0x8c001800d001e 0x111c3b685628007 0x360168043008a 0xe54007c0030125)) (q (w 0xbc0098092803b 0x762718003003a 0x1a32010c00f09c5 0xaa401a855f01fa) (w 0xb9c31887408047 0x16c11086730046 0x132419882ef03ee 0x138c0108061003a)))) (q (q (q (w 0x654339855e803b 0xc0c2af4021835a 0x154c0d6802100b2 0x1a3a010c07503c6) (w 0x139a011c02d0382 0x3400e40258006 0x4c00384f8801b 0x74006802f003e)) (q (w 0xb402240078006 0x1c271400d8046 0x4f410e8026800f 0x15a400082450dea) (w 0x22c047800900ee 0x7c12a800700ea 0x138c264800f004a 0x141c006801e8003))) (q (q (w 0xa415d40098006 0x17c00b8019019e 0x5c4012801f0376 0x1c00480d502ea) (w 0x140a004c001005a 0xb4004850d0066 0x600180070002 0x6c33080670b0d)) (q (w 0xa440a585db0492 0x1362003c00b002a 0x163402440098022 0x1e00180070056) (w 0x136c35081f70041 0x5426f84dd000e 0x2400080250992 0x7b2003c4d90016)))))))))) (q (q (w 0x17c13080170796 0x19c425080050b6a 0x1b8401b804d0072 0x2c000842b07d2) (w 0x1c0a384e709ca 0x1b8427040038006 0x1262000c001004a 0x40038003055e)) (w 0xec02580308003 0x940008023007a 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2715240 : (runProg 5 (evenMask 217) (s2715240,get4 s2715240 0) p2715240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h58 h59 h64 h79 h80 h92 h100 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3949 u14 14) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u8 := (R (R (R Z3906 u36 36) u72 72) u100 100)
  have u12 := (R (R (R Z3928 u36 36) u76 76) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u48 := (R (R (R Z4105 u36 36) u100 100) u112 112)
  have good : Claims4 f s2715240 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u37 Z1907 37),Z3188,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z554,Z2198,Z3649,Z554⟩,⟨(R u85 Z1106 85),Z2586,Z4150,(R u85 Z1106 85)⟩,⟨(R Z1470 u157 157),(R Z2830 u53 53),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1972 37),(R Z3258 u123 123),(R u1 Z92 1)⟩,⟨(R u78 Z722 78),(R u101 Z2304 101),Z3810,(R u78 Z722 78)⟩,⟨Z1180,Z2639,Z1180,Z1180⟩,⟨Z1544,(R (R Z2885 u64 64) u184 184),Z1544,Z1544⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u57 Z2074 57),Z3322,(R (R Z326 u5 5) u15 15)⟩,⟨(R Z934 u81 81),(R u78 Z2374 78),Z4042,(R Z934 u81 81)⟩,⟨(R u121 Z1268 121),(R u84 Z2680 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1597,(R u121 Z2939 121),Z1597,Z1597⟩⟩,⟨⟨Z495,Z2152,Z3501,Z495⟩,⟨(R u84 Z1038 84),(R u79 Z2428 79),(R (R Z4110 u36 36) u100 100),(R u84 Z1038 84)⟩,⟨(R Z1339 u122 122),Z2793,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1765,(R u57 Z3112 57),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1932 101),(R Z3209 u122 122),(R u1 Z37 1)⟩,⟨Z558,(R Z2219 u123 123),Z3665,Z558⟩,⟨Z1128,(R Z2593 u122 122),Z4162,Z1128⟩,⟨Z1500,Z2840,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1996 101),(R Z3263 u123 123),(R u65 Z116 65)⟩,⟨Z883,(R u48 Z2332 48),Z3820,Z883⟩,⟨(R u32 (R u8 Z1196 8) 32),(R Z2645 u123 123),(R u32 (R u8 Z1196 8) 32),(R u32 (R u8 Z1196 8) 32)⟩,⟨(R u32 Z1554 32),Z2907,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨(R u65 Z434 65),(R u121 Z2093 121),Z3327,(R u65 Z434 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R u48 Z2385 48),(R (R Z4053 u36 36) u100 100),(R (R Z957 u17 17) u20 20)⟩,⟨(R u121 Z1280 121),(R u84 Z2688 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u121 Z2943 121),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z505,(R Z2166 u122 122),Z3519,Z505⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z4116,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2797,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z3132 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1938 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z43 1)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z2252,Z3703,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1140 21),Z2607,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u32 Z1511 32),Z2852,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u48 Z2019 48),Z3301,(R u65 Z128 65)⟩,⟨(R u84 Z920 84),(R u48 Z2343 48),Z3854,(R u84 Z920 84)⟩,⟨(R u84 Z1221 84),Z2649,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u32 Z1562 32),Z2911,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u12 Z462 12),(R u121 Z2106 121),Z3427,(R u12 Z462 12)⟩,⟨(R u84 Z969 84),Z2394,Z4058,(R u84 Z969 84)⟩,⟨Z1305,Z2767,Z1305,Z1305⟩,⟨Z1729,(R (R Z3099 u122 122) u123 123),Z1729,Z1729⟩⟩,⟨⟨(R u12 Z520 12),Z2170,Z3525,(R u12 Z520 12)⟩,⟨Z1076,(R u121 Z2516 121),Z4123,Z1076⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z2803 u117 117),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R (R Z1813 u97 97) u100 100),(R u121 Z3144 121),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 Z1960 37),Z3239,(R u65 Z70 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z2278 37),Z3752,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1159 85),(R (R Z2616 u59 59) u179 179),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u78 Z1532 78),Z2875,(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R u48 (R u8 Z2031 8) 48),Z3317,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u84 Z925 84),(R u78 Z2362 78),Z3872,(R u84 Z925 84)⟩,⟨(R u57 Z1245 57),Z2674,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u79 Z1591 79),(R u57 Z2926 57),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3491,(R u12 Z475 12)⟩,⟨Z980,(R u79 Z2424 79),(R (R Z4103 u36 36) u100 100),Z980⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2777 u53 53),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨Z1756,(R (R Z3104 u92 92) u122 122),Z1756,Z1756⟩⟩,⟨⟨Z532,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3635,Z532⟩,⟨(R u21 Z1081 21),(R (R Z2562 u58 58) u178 178),Z4132,(R u21 Z1081 21)⟩,⟨(R Z1393 u123 123),Z2815,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 Z1891 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1908 37),(R Z3205 u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z555 79),Z2201,Z3651,(R u79 Z555 79)⟩,⟨(R u85 Z1107 85),(R Z2588 u122 122),Z4151,(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),Z2837,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1985 101),(R Z3259 u123 123),(R u1 Z102 1)⟩,⟨(R u80 (R u79 Z753 79) 80),Z2325,Z3813,(R u80 (R u79 Z753 79) 80)⟩,⟨Z1182,(R Z2641 u123 123),Z1182,Z1182⟩,⟨(R u78 Z1545 78),Z2887,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u79 Z343 79),(R u57 Z2076 57),Z3323,(R u79 Z343 79)⟩,⟨Z936,(R u78 Z2375 78),Z4043,Z936⟩,⟨(R u121 Z1271 121),(R u84 Z2682 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u79 Z1598 79),(R u121 Z2940 121),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R u78 Z502 78),Z2156,Z3505,(R u78 Z502 78)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u48 Z2437 48),(R (R Z4111 u36 36) u100 100),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2794,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1782,(R u57 Z3117 57),Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1933 101),(R Z3210 u122 122),(R u1 Z38 1)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R Z2220 u123 123),Z3666,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1130 21),Z2594,Z4163,(R u21 Z1130 21)⟩,⟨(R u32 Z1501 32),Z2841,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1997 101),Z3291,(R u65 Z117 65)⟩,⟨Z901,Z2335,Z3821,Z901⟩,⟨(R u32 Z1197 32),(R Z2646 u123 123),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u32 Z1557 32),Z2908,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u121 Z2096 121),Z3328,(R u65 Z449 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R u48 Z2387 48),Z4054,(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1282 u81 81),(R u84 Z2691 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u121 Z2944 121),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z512,(R Z2167 u122 122),Z3521,Z512⟩,⟨(R u85 Z1060 85),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z4117,(R u85 Z1060 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2798,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1808,(R u121 Z3137 121),Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1939 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z44 1)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z2271 u76 76) u100 100) u112 112),Z3706,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1142 21),Z2610,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u32 Z1513 32),(R Z2855 u117 117),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u48 (R u8 Z2020 8) 48),(R (R Z3314 u96 96) u112 112),(R u65 Z129 65)⟩,⟨(R u84 Z922 84),Z2346,Z3866,(R u84 Z922 84)⟩,⟨Z1235,Z2652,Z1235,Z1235⟩,⟨Z1566,(R u57 Z2923 57),Z1566,Z1566⟩⟩,⟨⟨(R u12 Z463 12),(R u121 Z2109 121),Z3428,(R u12 Z463 12)⟩,⟨(R u84 Z970 84),(R Z2408 u15 15),Z4061,(R u84 Z970 84)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2768,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1732,(R (R (R Z3100 u92 92) u122 122) u123 123),Z1732,Z1732⟩⟩,⟨⟨(R u12 Z521 12),Z2181,Z3602,(R u12 Z521 12)⟩,⟨(R u21 Z1077 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4125,(R u21 Z1077 21)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2806,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R Z1814 u97 97) u100 100),(R u121 Z3150 121),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1961 37),Z3245,(R u65 Z71 65)⟩,⟨(R u78 Z651 78),(R u37 Z2281 37),Z3755,(R u78 Z651 78)⟩,⟨(R u85 Z1166 85),(R (R Z2618 u59 59) u179 179),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1533,(R (R Z2880 u64 64) u184 184),Z1533,Z1533⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z2064,Z3318,(R u12 (R u8 Z152 8) 12)⟩,⟨Z926,(R u78 Z2365 78),(R (R Z4038 u36 36) u100 100),Z926⟩,⟨(R u57 Z1248 57),Z2675,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1592,(R u57 Z2927 57),Z1592,Z1592⟩⟩,⟨⟨(R Z484 u14 14),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3496,(R Z484 u14 14)⟩,⟨Z982,Z2425,(R (R Z4104 u36 36) u100 100),Z982⟩,⟨(R (R Z1336 u92 92) u122 122),Z2790,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1758,Z3105,Z1758,Z1758⟩⟩,⟨⟨(R Z538 u15 15),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3639,(R Z538 u15 15)⟩,⟨(R u21 Z1085 21),(R (R Z2563 u58 58) u178 178),Z4144,(R u21 Z1085 21)⟩,⟨(R u21 Z1449 21),Z2823,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1895 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u37 Z1911 37),(R Z3206 u122 122),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z556 79),Z2205,Z3661,(R u79 Z556 79)⟩,⟨(R u85 Z1109 85),(R Z2589 u122 122),Z4152,(R u85 Z1109 85)⟩,⟨(R u85 Z1490 85),Z2838,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1986 101),(R Z3260 u123 123),(R u1 Z103 1)⟩,⟨(R u80 (R u79 Z756 79) 80),Z2329,Z3816,(R u80 (R u79 Z756 79) 80)⟩,⟨(R u32 (R u8 Z1190 8) 32),(R Z2642 u123 123),(R u32 (R u8 Z1190 8) 32),(R u32 (R u8 Z1190 8) 32)⟩,⟨(R u78 Z1546 78),Z2894,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u8 Z372 8),(R u57 Z2080 57),Z3325,(R u8 Z372 8)⟩,⟨Z954,Z2382,Z4046,Z954⟩,⟨(R u121 Z1274 121),Z2684,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u79 Z1599 79),(R u121 Z2941 121),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u78 Z503 78),Z2158,Z3506,(R u78 Z503 78)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),(R (R Z4112 u36 36) u100 100),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1341,Z2795,Z1341,Z1341⟩,⟨Z1785,(R u57 Z3118 57),Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1936 101),Z3211,(R u1 Z39 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z2221 u123 123),Z3668,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1131 21),Z2600,Z4166,(R u21 Z1131 21)⟩,⟨(R u32 Z1504 32),Z2849,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1998 101),Z3292,(R u65 Z118 65)⟩,⟨Z903,(R u48 Z2340 48),Z3823,Z903⟩,⟨(R u32 (R u8 Z1202 8) 32),Z2647,(R u32 (R u8 Z1202 8) 32),(R u32 (R u8 Z1202 8) 32)⟩,⟨(R u32 Z1558 32),Z2909,(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨Z455,(R u121 Z2100 121),Z3390,Z455⟩,⟨(R u84 Z967 84),(R u48 Z2388 48),Z4055,(R u84 Z967 84)⟩,⟨Z1288,Z2753,Z1288,Z1288⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u12 Z515 12),(R Z2168 u122 122),Z3522,(R u12 Z515 12)⟩,⟨(R u85 Z1066 85),Z2488,Z4120,(R u85 Z1066 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2799,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1809,(R u121 Z3138 121),Z1809,Z1809⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1958,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z64 65)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3742,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1144 21),Z2613,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u32 Z1515 32),(R Z2856 u117 117),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u48 Z2025 48),(R (R Z3315 u96 96) u112 112),(R u65 Z130 65)⟩,⟨(R u84 Z923 84),(R Z2354 u14 14),Z3868,(R u84 Z923 84)⟩,⟨(R u57 Z1239 57),Z2658,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1571,(R u57 Z2924 57),Z1571,Z1571⟩⟩,⟨⟨(R u12 Z473 12),Z2117,Z3445,(R u12 Z473 12)⟩,⟨(R u84 Z971 84),Z2420,Z4062,(R u84 Z971 84)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2770,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1735 u33 33) u36 36),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨(R u12 Z522 12),Z2185,Z3610,(R u12 Z522 12)⟩,⟨(R u21 Z1078 21),Z2548,Z4126,(R u21 Z1078 21)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2811,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3158,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u37 Z1969 37),Z3246,(R u1 Z90 1)⟩,⟨(R u80 (R u78 Z700 78) 80),(R u37 Z2284 37),Z3756,(R u80 (R u78 Z700 78) 80)⟩,⟨(R u85 Z1168 85),Z2630,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u78 Z1536 78),(R (R Z2881 u64 64) u184 184),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R u57 Z2067 57),Z3319,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z927,Z2372,Z4039,Z927⟩,⟨(R u57 Z1251 57),(R u84 Z2677 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u79 Z1595 79),(R u57 Z2928 57),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u78 Z491 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3498,(R u78 Z491 78)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u79 Z2426 79),(R (R Z4106 u36 36) u100 100),(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2791,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R Z1760 u97 97) u100 100),(R u57 Z3106 57),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3644,(R u79 Z550 79)⟩,⟨(R u85 Z1103 85),(R (R Z2565 u58 58) u178 178),Z4146,(R u85 Z1103 85)⟩,⟨(R u21 Z1452 21),Z2824,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u37 Z1913 37),(R Z3207 u122 122),Z35⟩,⟨(R u79 Z557 79),(R Z2217 u123 123),Z3663,(R u79 Z557 79)⟩,⟨(R u85 Z1111 85),(R Z2591 u122 122),Z4153,(R u85 Z1111 85)⟩,⟨Z1496,Z2839,Z1496,Z1496⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1995 101),(R Z3262 u123 123),(R u1 Z104 1)⟩,⟨(R u79 Z776 79),(R u48 Z2330 48),Z3817,(R u79 Z776 79)⟩,⟨(R u32 Z1191 32),(R Z2644 u123 123),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1553,Z2900,Z1553,Z1553⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u136 136),(R Z2086 u33 33),Z3326,(R (R (R u8 Z375 8) u16 16) u136 136)⟩,⟨Z956,(R u48 Z2383 48),Z4049,Z956⟩,⟨(R u121 Z1277 121),(R u84 Z2686 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z2942 121),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u78 Z504 78),(R Z2164 u122 122),Z3517,(R u78 Z504 78)⟩,⟨(R u21 Z1044 21),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),(R (R Z4113 u36 36) u100 100),(R u21 Z1044 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2796,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z3129 u53 53),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u101 Z1937 101),Z3231,(R u1 Z40 1)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R Z2222 u123 123),Z3670,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1133 21),Z2606,Z4167,(R u21 Z1133 21)⟩,⟨Z1507,Z2850,Z1507,Z1507⟩⟩,⟨⟨(R u65 Z127 65),Z2011,Z3295,(R u65 Z127 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R u48 Z2341 48),Z3825,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1215 84),Z2648,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u32 Z1560 32),Z2910,(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨Z459,(R u121 Z2102 121),Z3417,Z459⟩,⟨(R u84 Z968 84),(R u48 Z2390 48),Z4057,(R u84 Z968 84)⟩,⟨Z1296,Z2764,Z1296,Z1296⟩,⟨Z1712,Z3052,Z1712,Z1712⟩⟩,⟨⟨(R u12 Z516 12),(R Z2169 u122 122),Z3524,(R u12 Z516 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2490 57),Z4121,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1384,(R Z2802 u117 117),Z1384,Z1384⟩,⟨Z1811,(R u121 Z3143 121),Z1811,Z1811⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1959 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z65 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z2275 u76 76) u100 100) u112 112),Z3746,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1157 85),(R (R Z2615 u59 59) u179 179),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R Z1525 u14 14),Z2859,(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨Z141,(R u48 (R u8 Z2026 8) 48),(R (R Z3316 u96 96) u112 112),Z141⟩,⟨(R u84 Z924 84),Z2361,Z3871,(R u84 Z924 84)⟩,⟨(R u57 Z1242 57),(R (R Z2672 u20 20) u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1579 u15 15),(R u57 Z2925 57),(R Z1579 u15 15),(R Z1579 u15 15)⟩⟩,⟨⟨(R u12 Z474 12),Z2135,Z3488,(R u12 Z474 12)⟩,⟨(R u84 Z972 84),(R u79 Z2421 79),Z4063,(R u84 Z972 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2776 u53 53),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1755,(R (R (R Z3102 u92 92) u122 122) u123 123),Z1755,Z1755⟩⟩,⟨⟨Z528,Z2188,Z3613,Z528⟩,⟨(R u21 Z1080 21),Z2551,Z4131,(R u21 Z1080 21)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2814,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u101 Z1889 101),Z3168,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u37 Z1970 37),Z3252,(R u1 Z91 1)⟩,⟨(R u80 (R u78 Z701 78) 80),(R u37 Z2287 37),Z3795,(R u80 (R u78 Z701 78) 80)⟩,⟨(R u85 Z1170 85),Z2636,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u78 Z1543 78),(R (R Z2884 u64 64) u184 184),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R u78 Z293 78),(R u57 Z2070 57),Z3321,(R u78 Z293 78)⟩,⟨Z929,(R u78 Z2373 78),Z4040,Z929⟩,⟨(R u121 Z1265 121),Z2678,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u79 Z1596 79),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500,(R u78 Z492 78)⟩,⟨(R (R u84 Z1037 84) u92 92),(R u79 Z2427 79),(R (R Z4107 u36 36) u100 100),(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2792,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z1761 u97 97) u100 100),(R u57 Z3111 57),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3645,(R u79 Z551 79)⟩,⟨(R u85 Z1104 85),Z2583,Z4147,(R u85 Z1104 85)⟩,⟨(R u21 Z1456 21),(R Z2829 u53 53),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1906 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2715240 ok2715240)
