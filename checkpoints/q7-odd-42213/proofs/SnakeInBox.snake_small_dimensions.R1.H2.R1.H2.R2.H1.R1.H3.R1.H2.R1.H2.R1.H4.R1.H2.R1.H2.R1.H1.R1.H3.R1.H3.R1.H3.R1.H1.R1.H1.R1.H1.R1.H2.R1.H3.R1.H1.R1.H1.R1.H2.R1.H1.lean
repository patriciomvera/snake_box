import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2715632 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 17114325167) (lf 17114833147) (lf 141838207991812)) (node (lf 117108257235077) (lf 1728595) (lf 3244315) (lf 117108257235077)) (node (lf 123705863938193) (lf 69825364418639) (lf 3424613) (lf 123705863938193)) (node (lf 1080961229026328720) (lf 13429788191944442740780) (lf 136349911810076) (lf 1080961229026328720))) (node (node (lf 4764917767) (lf 125908377247941) (lf 9335178535360133824700) (lf 4764917767)) (node (lf 87971199090824) (lf 1098995421161226388) (lf 3227955) (lf 87971199090824)) (node (lf 1368103) (lf 9371950412022486253726) (lf 3391859) (lf 1368103)) (node (lf 1098981675319574676) (lf 132507191861423) (lf 136351522422836) (lf 1098981675319574676))) (node (node (lf 6493974569610265067656) (lf 6241787981) (lf 141304358969585) (lf 6493974569610265067656)) (node (lf 85837127663781805736280084) (lf 1810525) (lf 3227975) (lf 85837127663781805736280084)) (node (lf 12483674284) (lf 59930162520133) (lf 3506557) (lf 12483674284)) (node (lf 12685107355) (lf 2056437) (lf 125358687682646) (lf 12685107355))) (node (node (lf 46732801155093) (lf 14966972615) (lf 3293443) (lf 46732801155093)) (node (lf 53328528793617) (lf 123709890928845) (lf 3359063) (lf 53328528793617)) (node (lf 12819243183) (lf 8121032805) (lf 98966247473176) (lf 12819243183)) (node (lf 103916399665309) (lf 16443547861) (lf 139654889193596) (lf 103916399665309)))) (node (node (node (lf 9798992004) (lf 516157) (lf 17114816699) (lf 9798992004)) (node (lf 117110136283269) (lf 14295916691) (lf 3522845) (lf 117110136283269)) (node (lf 1351717) (lf 140202833862875) (lf 3408231) (lf 1351717)) (node (lf 12550840499) (lf 139104127393965) (lf 1294366) (lf 12550840499))) (node (node (lf 9731907719) (lf 1630279) (lf 1720444884832075838) (lf 9731907719)) (node (lf 87971199090824) (lf 1540282755446358086) (lf 3522869) (lf 87971199090824)) (node (lf 11208532105) (lf 12986944728738600452128) (lf 3424633) (lf 11208532105)) (node (lf 1556658) (lf 62129722499121) (lf 1753174) (lf 1556658))) (node (node (lf 1812111379) (lf 7315628109) (lf 141304224751841) (lf 1812111379)) (node (lf 86441664369572614550798358) (lf 68725718605909) (lf 3244363) (lf 86441664369572614550798358)) (node (lf 4094009381) (lf 13134568226422340206628) (lf 3408255) (lf 4094009381)) (node (lf 4094124085) (lf 2056419) (lf 125359358771296) (lf 4094124085))) (node (node (lf 46732801122309) (lf 8781650092566125265038) (lf 3449251) (lf 46732801122309)) (node (lf 6509830173) (lf 139103053717661) (lf 3539287) (lf 6509830173)) (node (lf 12819226767) (lf 136905372803301) (lf 123155503644696) (lf 12819226767)) (node (lf 139100905971869) (lf 25233924200) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 10000343173) (lf 516129) (lf 1711436586065559612) (lf 10000343173)) (node (lf 47830433718279) (lf 51132995510293) (lf 3211559) (lf 47830433718279)) (node (lf 12148121765) (lf 140202833862863) (lf 3260777) (lf 12148121765)) (node (lf 1482805) (lf 8523751535) (lf 125354929586206) (lf 1482805))) (node (node (lf 9887797121270329483268) (lf 13826056326) (lf 1153061709118554334) (lf 9887797121270329483268)) (node (lf 87421711769747) (lf 122060220809414) (lf 3408193) (lf 87421711769747)) (node (lf 127555161342116) (lf 1013431976714698912) (lf 3539321) (lf 127555161342116)) (node (lf 434201) (lf 13577312604388730732592) (lf 2031736) (lf 434201))) (node (node (lf 14161191059) (lf 15906480325) (lf 1157564758855909600) (lf 14161191059)) (node (lf 999903581619609754) (lf 68725987057741) (lf 3178833) (lf 999903581619609754)) (node (lf 12684992677) (lf 9003074083391570215076) (lf 3539327) (lf 12684992677)) (node (lf 4094074925) (lf 1126034062429536434) (lf 131956697071716) (lf 4094074925))) (node (node (lf 117108257235091) (lf 62128917192721) (lf 3178765) (lf 117108257235091)) (node (lf 88521357631641) (lf 69825498701915) (lf 3375457) (lf 88521357631641)) (node (lf 3288719377) (lf 136355549880548) (lf 138548666662936) (lf 3288719377)) (node (lf 1564735) (lf 16712106216) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1543626759) (lf 55531042086981) (lf 9445872513900345131228) (lf 1543626759)) (node (lf 10256777027746147745798) (lf 12544200348022960848916) (lf 3195179) (lf 10256777027746147745798)) (node (lf 125906229502117) (lf 140202699579599) (lf 3408241) (lf 125906229502117)) (node (lf 11363464594523139899412) (lf 8523735119) (lf 1474612) (lf 11363464594523139899412))) (node (node (lf 87420906365063) (lf 1794253) (lf 1148555359906676926) (lf 87420906365063)) (node (lf 981886983952629915) (lf 122060220809414) (lf 3178821) (lf 981886983952629915)) (node (lf 163831125229612) (lf 1153045214430625952) (lf 3391869) (lf 163831125229612)) (node (lf 4228358203) (lf 1007699) (lf 131955623329876) (lf 4228358203))) (node (node (lf 29139004465171) (lf 6375989319) (lf 3195139) (lf 29139004465171)) (node (lf 2214846493) (lf 105181121531399715726917660) (lf 3391829) (lf 2214846493)) (node (lf 3288719399) (lf 1612345847780524070) (lf 131951059927056) (lf 3288719399)) (node (lf 8389107757) (lf 16712114357) (lf 136355548954736) (lf 8389107757))) (node (node (lf 86321931657349) (lf 123709085573265) (lf 3326229) (lf 86321931657349)) (node (lf 123705863954585) (lf 53332689936415) (lf 3490145) (lf 123705863954585)) (node (lf 7583703057) (lf 62129722662957) (lf 1277980) (lf 7583703057)) (node (lf 69823216705567) (lf 8389615707) (lf 69823216705567) (lf 69823216705567))))) (node (node (node (node (lf 1106053) (lf 17114325151) (lf 16980599003) (lf 1106053)) (node (lf 117110136316053) (lf 5839167571) (lf 3277083) (lf 117110136316053)) (node (lf 123705863905425) (lf 52232641437727) (lf 3457381) (lf 123705863905425)) (node (lf 3959857203) (lf 139104396091621) (lf 138548935098396) (lf 3959857203))) (node (node (lf 4765048839) (lf 117111747289221) (lf 9445872510601273245884) (lf 4765048839)) (node (lf 10738671764) (lf 1098999269653250196) (lf 3309875) (lf 10738671764)) (node (lf 161631296610310) (lf 1843297) (lf 3252619) (lf 161631296610310)) (node (lf 1098977826827436180) (lf 131957436039342) (lf 138550545711156) (lf 1098977826827436180))) (node (node (lf 7674638247921714299016) (lf 7315529805) (lf 141304358969569) (lf 7674638247921714299016)) (node (lf 85837127663781805736230924) (lf 53332555817045) (lf 3293511) (lf 85837127663781805736230924)) (node (lf 1417261) (lf 55531981545509) (lf 3539325) (lf 1417261)) (node (lf 12819325083) (lf 2007267) (lf 136353804124246) (lf 12819325083))) (node (node (lf 29139004465157) (lf 16040714439) (lf 3326211) (lf 29139004465157)) (node (lf 6509830175) (lf 139103322218709) (lf 3424599) (lf 6509830175)) (node (lf 12819226791) (lf 8121098345) (lf 1245208) (lf 12819226791)) (node (lf 139100906021045) (lf 16443547829) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 2483200005) (lf 4228358193) (lf 2072701) (lf 2483200005)) (node (lf 6641530511650192507012) (lf 14698602707) (lf 3359007) (lf 6641530511650192507012)) (node (lf 55528894341157) (lf 123710025162959) (lf 3424615) (lf 55528894341157)) (node (lf 12148170899) (lf 1080994217999302828) (lf 116558836432926) (lf 12148170899))) (node (node (lf 10268778631) (lf 5839118407) (lf 1720444884831944766) (lf 10268778631)) (node (lf 50029859676187) (lf 1540282755446358038) (lf 3391803) (lf 50029859676187)) (node (lf 15637733541) (lf 1585320401457250336) (lf 3449251) (lf 15637733541)) (node (lf 1458342) (lf 13577312605488510992464) (lf 1835104) (lf 1458342))) (node (node (lf 3422724115) (lf 14832771277) (lf 141304224686305) (lf 3422724115)) (node (lf 86441664369572614550798350) (lf 53332555767885) (lf 3260747) (lf 86441664369572614550798350)) (node (lf 3020201997) (lf 13134550210374361710628) (lf 3441023) (lf 3020201997)) (node (lf 8389107771) (lf 2056371) (lf 136354475212896) (lf 8389107771))) (node (node (lf 83417800140907063963435012) (lf 1712209) (lf 3514795) (lf 83417800140907063963435012)) (node (lf 2214797329) (lf 9298154428528259072156) (lf 3178845) (lf 2214797329)) (node (lf 16040583343) (lf 16175145189) (lf 125354526933016) (lf 16040583343)) (node (lf 139100905906333) (lf 140754200461544) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 11074183301) (lf 499761) (lf 14020088513050138345532) (lf 11074183301)) (node (lf 47830836371475) (lf 1531274456545771588) (lf 3227943) (lf 47830836371475)) (node (lf 12148056197) (lf 140202833862815) (lf 3309933) (lf 12148056197)) (node (lf 3557187621) (lf 7584211023) (lf 136350046027806) (lf 3557187621))) (node (node (lf 95118293082253) (lf 14362927238) (lf 1153061709118554302) (lf 95118293082253)) (node (lf 120407194837147) (lf 14899929298) (lf 3506497) (lf 120407194837147)) (node (lf 127554490237064) (lf 1153045214564941984) (lf 3187075) (lf 127554490237064)) (node (lf 991285) (lf 132507057856721) (lf 2064508) (lf 991285))) (node (node (lf 945853788618653843) (lf 5436465223) (lf 1157563659344281824) (lf 945853788618653843)) (node (lf 999903581619609742) (lf 68725987057693) (lf 3211601) (lf 999903581619609742)) (node (lf 15906349229) (lf 7449944103) (lf 83572547584016) (lf 15906349229)) (node (lf 4094074909) (lf 16980582645) (lf 136354743648356) (lf 4094074909))) (node (node (lf 99516339626131) (lf 12396644407632502292496) (lf 3244301) (lf 99516339626131)) (node (lf 88521357631633) (lf 53332690001999) (lf 3408225) (lf 88521357631633)) (node (lf 7583703087) (lf 1941613) (lf 139648178307096) (lf 7583703087)) (node (lf 8523341883) (lf 17181909224) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 2617368583) (lf 55531042021381) (lf 9445872513900345131196) (lf 2617368583)) (node (lf 1253401) (lf 1098999269653364932) (lf 3244331) (lf 1253401)) (node (lf 125905692565637) (lf 140202699579551) (lf 3457393) (lf 125905692565637)) (node (lf 103915996881045) (lf 8523735087) (lf 116560312827956) (lf 103915996881045))) (node (node (lf 113809185431687) (lf 1794255) (lf 141304359002361) (lf 113809185431687)) (node (lf 981886983818403986) (lf 6376104027) (lf 3227973) (lf 981886983818403986)) (node (lf 1433773) (lf 827491) (lf 3416479) (lf 1433773)) (node (lf 4228341811) (lf 1007667) (lf 136353669906516) (lf 4228341811))) (node (node (lf 46731190509587) (lf 7449731143) (lf 3227907) (lf 46731190509587)) (node (lf 2214846489) (lf 105181121517887267174711324) (lf 3424597) (lf 2214846489)) (node (lf 7449485359) (lf 1612349146718060582) (lf 136349106503696) (lf 7449485359)) (node (lf 8389107741) (lf 16980549861) (lf 138554572243056) (lf 8389107741))) (node (node (lf 99516339658901) (lf 132506252353741) (lf 3211543) (lf 99516339658901)) (node (lf 123705863954577) (lf 69825498701855) (lf 3514795) (lf 123705863954577)) (node (lf 16174686383) (lf 68727060930637) (lf 116558702215196) (lf 16174686383)) (node (lf 12819325087) (lf 8389615675) (lf 12819325087) (lf 12819325087))))) (node (node (node (node (lf 1204357) (lf 140200551768223) (lf 16980598971) (lf 1204357)) (node (lf 99516339626117) (lf 14430150867) (lf 3293467) (lf 99516339626117)) (node (lf 725166411895472272) (lf 69825364418591) (lf 3506533) (lf 725166411895472272)) (node (lf 1378133375302656018) (lf 139104396091597) (lf 139648446742556) (lf 1378133375302656018))) (node (node (lf 13355786375) (lf 125907840311429) (lf 2089087) (lf 13355786375)) (node (lf 10268868744) (lf 1761367) (lf 3391797) (lf 10268868744)) (node (lf 1433767) (lf 1585320401457348688) (lf 3375481) (lf 1433767)) (node (lf 1098981675319459988) (lf 1974385) (lf 139650057355316) (lf 1098981675319459988))) (node (node (lf 1204243) (lf 6241755205) (lf 141304358904033) (lf 1204243)) (node (lf 88521223397525) (lf 68725987057755) (lf 3162443) (lf 88521223397525)) (node (lf 3288703013) (lf 59930162274341) (lf 3359103) (lf 3288703013)) (node (lf 16845889723) (lf 2007251) (lf 138552827412566) (lf 16845889723))) (node (node (lf 46731190509573) (lf 16040845519) (lf 3350935) (lf 46731190509573)) (node (lf 2214830105) (lf 139103322218701) (lf 3473751) (lf 2214830105)) (node (lf 11745419407) (lf 66528037642341) (lf 116558433779736) (lf 11745419407)) (node (lf 103915996946589) (lf 16443416757) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 4630683653) (lf 4228358177) (lf 1711436586065690716) (lf 4630683653)) (node (lf 47830433718291) (lf 14430134419) (lf 3522847) (lf 47830433718291)) (node (lf 55528894275589) (lf 140202833862871) (lf 3457383) (lf 55528894275589)) (node (lf 1532083) (lf 1135039063399170220) (lf 117658348077086) (lf 1532083))) (node (node (lf 10268778629) (lf 5839052807) (lf 1720444884026638398) (lf 10268778629)) (node (lf 32437673615379) (lf 1540278906820018198) (lf 3350935) (lf 32437673615379)) (node (lf 15637733513) (lf 1585320401323032608) (lf 3473785) (lf 15637733513)) (node (lf 1556646) (lf 13577312605488510992432) (lf 1867876) (lf 1556646))) (node (node (lf 3422740499) (lf 15906513101) (lf 141303956250849) (lf 3422740499)) (node (lf 86441664369572614550765582) (lf 68725987057749) (lf 3293515) (lf 86441664369572614550765582)) (node (lf 7315365933) (lf 9003074085041039229092) (lf 3473791) (lf 7315365933)) (node (lf 68723570860085) (lf 1859763) (lf 138553498501216) (lf 68723570860085))) (node (node (lf 86321931657363) (lf 62128917192783) (lf 3547567) (lf 86321931657363)) (node (lf 6509830169) (lf 1826911) (lf 3277149) (lf 6509830169)) (node (lf 16040452239) (lf 16712016101) (lf 131951596797976) (lf 16040452239)) (node (lf 851282596235411612) (lf 140754200461544) (lf 851282596235411612) (lf 851282596235411612)))) (node (node (node (lf 13221666949) (lf 1441185969645944864) (lf 1711436585126035516) (lf 13221666949)) (node (lf 47830836371463) (lf 1531274456545771540) (lf 3309863) (lf 47830836371463)) (node (lf 15369412773) (lf 140202699612375) (lf 3285391) (lf 15369412773)) (node (lf 4094074901) (lf 69826572574799) (lf 138549069316126) (lf 4094074901))) (node (node (lf 918828892453707908) (lf 181425459019852) (lf 1153061709118423230) (lf 918828892453707908)) (node (lf 102814874558611) (lf 14430126278) (lf 3522881) (lf 102814874558611)) (node (lf 127555161342088) (lf 9445746397716005126304) (lf 3219847) (lf 127555161342088)) (node (lf 8120606745) (lf 9445818464107209818288) (lf 2080894) (lf 8120606745))) (node (node (lf 1220629) (lf 6376005711) (lf 3162371) (lf 1220629)) (node (lf 999903581552459918) (lf 68725718556749) (lf 3293521) (lf 999903581552459918)) (node (lf 15906218125) (lf 1612349146718289990) (lf 1179664) (lf 15906218125)) (node (lf 8389107765) (lf 16712114405) (lf 138553766936676) (lf 8389107765))) (node (node (lf 117108525670547) (lf 12396716465226540220432) (lf 3244303) (lf 117108525670547)) (node (lf 123705863954589) (lf 69825498701911) (lf 3440993) (lf 123705863954589)) (node (lf 3288702993) (lf 68727060930661) (lf 86871887822876) (lf 3288702993)) (node (lf 8523341871) (lf 2056315) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 4764852231) (lf 1459212463857246212) (lf 9445872513900345000124) (lf 4764852231)) (node (lf 18143619768341) (lf 990909030104334484) (lf 3309867) (lf 18143619768341)) (node (lf 125906229436549) (lf 140202699514015) (lf 3482023) (lf 125906229436549)) (node (lf 846776247694688404) (lf 140203907735759) (lf 117659824472116) (lf 846776247694688404))) (node (node (lf 927837190414786694) (lf 14631420108) (lf 141304359002353) (lf 927837190414786694)) (node (lf 1286173) (lf 14967070931) (lf 3342661) (lf 1286173)) (node (lf 1532077) (lf 1868003) (lf 3441021) (lf 1532077)) (node (lf 94905178124558541550665754) (lf 811091) (lf 138552693194836) (lf 94905178124558541550665754))) (node (node (lf 46732801122323) (lf 7449862223) (lf 3252619) (lf 46732801122323)) (node (lf 53328528793625) (lf 139103322218715) (lf 3473749) (lf 53328528793625)) (node (lf 7449468967) (lf 1908841) (lf 85772107743256) (lf 7449468967)) (node (lf 68723570810925) (lf 16980549845) (lf 138555109113976) (lf 68723570810925))) (node (node (lf 117108525703317) (lf 123709085556881) (lf 3227927) (lf 117108525703317)) (node (lf 88521223381137) (lf 69825364451415) (lf 3539297) (lf 88521223381137)) (node (lf 11879686289) (lf 68726792429645) (lf 123155772080156) (lf 11879686289)) (node (lf 17114325179) (lf 8523833435) (lf 17114325179) (lf 17114325179))))) (node (node (node (node (lf 1204359) (lf 1144019321196232862) (lf 17114816731) (lf 1204359)) (node (lf 117110136348821) (lf 14698586323) (lf 3326235) (lf 117110136348821)) (node (lf 1008894837821505680) (lf 123710025195735) (lf 3359079) (lf 1008894837821505680)) (node (lf 1482931) (lf 139104396091565) (lf 98966650126366) (lf 1482931))) (node (node (lf 13356032135) (lf 125358017388676) (lf 1720444884832075870) (lf 13356032135)) (node (lf 10738671752) (lf 52232641372183) (lf 3506485) (lf 10738671752)) (node (lf 1368199) (lf 1585320401457348640) (lf 3408249) (lf 1368199)) (node (lf 12752142502) (lf 62129856716849) (lf 1736788) (lf 12752142502))) (node (node (lf 1543675923) (lf 7315497029) (lf 141304224751857) (lf 1543675923)) (node (lf 103914654638229) (lf 53332555816989) (lf 3195211) (lf 103914654638229)) (node (lf 7315267629) (lf 13134568226422340206660) (lf 3383707) (lf 7315267629)) (node (lf 1548349) (lf 2007219) (lf 139652339056726) (lf 1548349))) (node (node (lf 46732801187861) (lf 16040714383) (lf 3416479) (lf 46732801187861)) (node (lf 2214830097) (lf 139103053717709) (lf 3490135) (lf 2214830097)) (node (lf 16040452263) (lf 1621361844068098148) (lf 117657945423896) (lf 16040452263)) (node (lf 139100905971885) (lf 2039929) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 4630814725) (lf 516145) (lf 1711436586065690684) (lf 4630814725)) (node (lf 47830836387863) (lf 1744981) (lf 3227941) (lf 47830836387863)) (node (lf 1315079681447600132) (lf 123710025162911) (lf 3506535) (lf 1315079681447600132)) (node (lf 1466515) (lf 1957999) (lf 123155906297886) (lf 1466515))) (node (node (lf 10268844169) (lf 1468220762757849094) (lf 141304358756543) (lf 10268844169)) (node (lf 10404369013426366930962) (lf 1540282755446259734) (lf 3375425) (lf 10404369013426366930962)) (node (lf 96768164659336) (lf 1153045214564942032) (lf 3506553) (lf 96768164659336)) (node (lf 12752142502) (lf 13577312605488242360368) (lf 1966192) (lf 12752142502))) (node (node (lf 10403094675) (lf 14832738501) (lf 1157564759124345056) (lf 10403094675)) (node (lf 122608365609119) (lf 53332555767837) (lf 3342667) (lf 122608365609119)) (node (lf 12685025453) (lf 9003056068993060733092) (lf 3506559) (lf 12685025453)) (node (lf 68723570860061) (lf 1728691) (lf 139653010145376) (lf 68723570860061))) (node (node (lf 99516071190675) (lf 62128917192781) (lf 3383707) (lf 99516071190675)) (node (lf 6509830161) (lf 53332690034775) (lf 3318163) (lf 6509830161)) (node (lf 1450033) (lf 16712081641) (lf 136349643374616) (lf 1450033)) (node (lf 1135011022429847708) (lf 17181909236) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 7231862348606289805445) (lf 1613893) (lf 139104127525053) (lf 7231862348606289805445)) (node (lf 10256524826167014998022) (lf 1531270608053633044) (lf 3326247) (lf 10256524826167014998022)) (node (lf 99517413499013) (lf 140202699612319) (lf 3375473) (lf 99517413499013)) (node (lf 3557072917) (lf 69826572574767) (lf 139648580960286) (lf 3557072917))) (node (node (lf 9961593105863934074886) (lf 1695949) (lf 1153061708313116862) (lf 9961593105863934074886)) (node (lf 837756402579759250) (lf 14899929286) (lf 3547567) (lf 837756402579759250)) (node (lf 127555161325704) (lf 1153045214564843680) (lf 3375485) (lf 127555161325704)) (node (lf 991257) (lf 1007715) (lf 125358553464916) (lf 991257))) (node (node (lf 46730922074131) (lf 7449747535) (lf 3187075) (lf 46730922074131)) (node (lf 1318945) (lf 68725718556701) (lf 3375445) (lf 1318945)) (node (lf 1433647) (lf 1612349146718289958) (lf 125353990062096) (lf 1433647)) (node (lf 4094009373) (lf 16712114389) (lf 139653278580836) (lf 4094009373))) (node (node (lf 117110136283283) (lf 132506252353743) (lf 3178773) (lf 117110136283283)) (node (lf 88521357598865) (lf 53332690001951) (lf 3473761) (lf 88521357598865)) (node (lf 7583703085) (lf 62129722662989) (lf 98966515908636) (lf 7583703085)) (node (lf 8523341855) (lf 8523849851) (lf 8523341855) (lf 8523341855)))) (node (node (node (lf 2617434119) (lf 1459221259950268420) (lf 9445872513899808129212) (lf 2617434119)) (node (lf 88520954912905) (lf 1098999269653364884) (lf 3326251) (lf 88520954912905)) (node (lf 1026919682631049348) (lf 9371954918371161129118) (lf 3359091) (lf 1026919682631049348)) (node (lf 1098981675319574692) (lf 140203907735727) (lf 123157382692916) (lf 1098981675319574692))) (node (node (lf 44533509398543) (lf 5436448837) (lf 141304359002337) (lf 44533509398543)) (node (lf 51129237069845) (lf 9224371956933029675162) (lf 3162439) (lf 51129237069845)) (node (lf 1532079) (lf 1876069) (lf 3473789) (lf 1532079)) (node (lf 12819341499) (lf 1666398938913718322) (lf 139652204838996) (lf 12819341499))) (node (node (lf 46731190542357) (lf 14966989007) (lf 3260675) (lf 46731190542357)) (node (lf 2214846481) (lf 139103053766869) (lf 3490133) (lf 2214846481)) (node (lf 7449600047) (lf 7584161893) (lf 86871619387416) (lf 7449600047)) (node (lf 68723570810909) (lf 16980549813) (lf 139654620758136) (lf 68723570810909))) (node (node (lf 99516071190661) (lf 1080978823360118928) (lf 3277079) (lf 99516071190661)) (node (lf 123705863938201) (lf 52232909938719) (lf 3391845) (lf 123705863938201)) (node (lf 16174686381) (lf 68726792429613) (lf 125354795368476) (lf 16174686381)) (node (lf 12819226783) (lf 8523833403) (lf 12819226783) (lf 12819226783))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178e11582f30551 0x6760ce83c70349 0x45e042811703ca 0x10aa0d2c1870351) (w 0xa0c15545e587ee 0x17a61dc842a8bcf 0x14642f5c53b09fd 0x108c1e0841e8bdb)) (q (w 0x108e2a384e0883f 0x13cc2f7c53b0a71 0x17ce193840d0be3 0x10cc2fac167035d) (w 0x5b401e45f78402 0x17e61c88428807b 0x8f401a803b0085 0xe0c00a8226806b))) (q (q (w 0x100c20c829b053e 0x2da01dc28707ba 0xa72021c0c5009e 0x106205bc2a3078a) (w 0xa761ee80c58802 0x1512151c2830529 0x17f629b85fb8a8e 0xc1420885ff8856)) (q (w 0x17bc28c460187ee 0x180e1d5840d0a33 0x3161e9843b0189 0x18161ec83df0bb9) (w 0xd52303c0f9014d 0x151c29246098676 0x20c14f460b8a8a 0x11bc28f83be8c1b)))) (q (q (q (w 0x183e200841c8a3f 0x1514308c54709e1 0x185622183f28c27 0x10fc20081e70839) (w 0x186610181ac8c2f 0x6a230dc44107dd 0x14ec26c461d8406 0x1382310c4f30c3f)) (q (w 0x188e15486118c22 0x109a27cc4fb09f1 0xf4c1f7462587ee 0x18a629584da8c4f) (w 0x106a315c30f0565 0xf94306462d8802 0x18be08881408c1b 0x183a318c547095d))) (q (q (w 0xd842e44633887e 0x18de2a385368c6b 0x15ea31cc47b012d 0x166231dc5770106) (w 0x18fe2d3863d8106 0x16ea320c5470a2d 0x16ea321c5a10106 0x166a322c3d307ba)) (q (w 0x20c2df464787ba 0xf7c32345bf8b4a 0x127427784cc8c8f 0x6aa324c139046a) (w 0x62c0d0464b824e 0x4440ce464d80ee 0x19460f881a88c9f 0x127e09c8465093d))))) (q (q (q (q (w 0x194e1f883c50569 0x6b232ac285053d 0xf7c20e4657824e 0x148c23e465983d2) (w 0x1ec03e859a88fb 0xe44216463b8c76 0x19761e381aa8cb7 0x197e17483dd053d)) (q (w 0x1292330c1870341 0xe1420f44a58a76 0x140c28e84dc8cc7 0x140e0f481a089bb) (w 0x502332c1250359 0x18c42a241fd83fa 0x199e27d84de8c63 0x163a334c3cf0569))) (q (q (w 0x14a2335c0ff01e2 0x187c293466d8a56 0x19c62a385068cdf 0x6aa339c3fd0855) (w 0xb941974675879e 0x127624e81388cef 0x10a42a2c6410a89 0x19e61e384188c83)) (q (w 0x30a33dc66f07d1 0xf7c281467d85a6 0x14ac29e4503830e 0x1a061eb83f08cff) (w 0x2a22fec5fd081d 0x38c2af468380f2 0x1a1e29584e28d0b 0x100421846898a96)))) (q (q (q (w 0x1a36291845a8d17 0x502347c0010936 0x1322348c1e303ce 0x1a3611a80010d1a) (w 0x13222f8c5f10821 0xedc1a446938a46 0x1a5e0c381a28d2b 0x10aa34cc2f50551)) (q (w 0x1194231469b8c26 0x11c429984c488c7 0xef41a34465846a 0x119c26c84ff0526) (w 0x7ec0a8814088e3 0x61c0d281a30342 0x1a76039800889ff 0x108c29b469f810a))) (q (q (w 0x139e27d84e68d43 0x50227dc0730a05 0x21428146a3831a 0x104410685e48d4b) (w 0x13c429b854b064e 0x1384271846f08d2 0xb341fb82830552 0x11be1fb840c841b)) (q (w 0xc9a270c3f70821 0x17c419344e38c46 0x184630883268be3 0xcaa204c4090281) (w 0x17c2bb462384e2 0x1aa6314853c8d4f 0x116e22e845b0001 0x117623484db0529)))))) (q (q (q (q (q (w 0x11a62d683750b5d 0x67a26dc2470819 0x11b4254419f830e 0x12a6347813888db) (w 0x4e208cc119033d 0x1aa414a449b8936 0x1aae1db83468d1f 0x502264c4c90469)) (q (w 0x10420f0c1e503c2 0x136429c82930772 0x147428d446788ce 0xec427bc4f709b3) (w 0x17c2bc451b865a 0x1ab600981a08a73 0x1a9a357c1510341 0x9c42aa406180c2))) (q (q (w 0xeee1dd842a8d4f 0x115622b84550001 0x83222bc2cf064d 0x184434c420d85ea) (w 0x1004219461185ea 0x11ae23585408d63 0xf42359c2030871 0x81a35ac289031e)) (q (w 0x103205ac0b1016a 0xa1415946b786ea 0xbdc07184e28d73 0x1aee1ea83f089c7) (w 0xaca35ec1790429 0xf641f846bf878a 0x1b0e2a086b68d83 0xeb20a8c15103dd)))) (q (q (q (w 0x10aa0f7c4270a8a 0xeb2362c30503ee 0xb5c15146418c82 0xf641f746c780be) (w 0x1b2e1c884268d93 0xeba366c2d70529 0x14ac2a546cf8a8a 0x1b4e1eb83ee8da3)) (q (w 0x1b5609d813d040d 0x67a36bc67f0a01 0x1b660c386ad8d5a 0xd5c20786370a0d) (w 0x1042283c33b06ea 0xfdc31bc2d70d1e 0x6aa36dc05f0d1f 0x4240ce46dd804e))) (q (q (w 0xe641cd86488dbf 0xfdc1c885068dc3 0x17b62f683ac8dc7 0x104a372c3b706a9) (w 0x1402373c2990d52 0x13741a345018a56 0x1b46368850a89bb 0x103a286c51d0a19)) (q (w 0xc142ca451d86ea 0x28a2e2c5c50bc2 0x542374c0a70022 0x5460d181a1037e) (w 0x14a2375c3cb0341 0xfdc1f484110cfe 0x19fe21185248a53 0xaaa305c60b07d1))))) (q (q (q (q (w 0x19fe14183e90cfe 0xa52376c60b0bc9 0x106a337c3e90cde 0xe442dc46ef8706) (w 0xf0c1e681a28de3 0x118e23180008787 0x1802103c1bf040d 0x8040fe460183ee)) (q (w 0x1bce16b841083fb 0x4761f1811d0345 0x17da37ac26b066d 0x58c0d545f78802) (w 0x10b20b1c187034a 0x18c61c882150c62 0x81a37bc33b06ad 0x1b3237cc1a502c6))) (q (q (w 0x68a33dc2830cf6 0x7c40d646af8d5e 0xe441d646fb8242 0x1b7e0e386de8dfb) (w 0x1bfe0ed82d70c01 0x85425ac4b70969 0x7c40d347018aa2 0x6b40b280d28e07)) (q (w 0x7f40d2416583fe 0x1c1e19d83588e0b 0xc1436286890555 0x13fc37c468987ee) (w 0x1be60c381a102c6 0x17de0c385f70d21 0xf4236dc2830db5 0x1b44216470980a2)))) (q (q (q (w 0x142e295850a8e17 0x1b32295c2e3053d 0x11ac20a470d80ce 0x12dc246446b89be) (w 0x137e2fe85e4891b 0x15e22fec3f70d89 0x12ea387c5b303b6 0x1a4e10f82350d26)) (q (w 0xf2388c1870c39 0xf640cf403d84ce 0x1a5e1ec86968e27 0x1b8a30bc3df0c2d) (w 0x58c27f46e386be 0x141e1af850689ff 0x2230c4610001 0x117c000445988b2))) (q (q (w 0x4e624c81388003 0x61222fc4a10309 0x12ac0de41858946 0x12662628234837b) (w 0x8d2250c4c70469 0x133411a44a38996 0x8d626782348957 0x122a1dfc521077d)) (q (w 0x14ec0de448b8a8e 0xefe29d83be837b 0x12fa244c4b70911 0x14cc24c44b78a66) (w 0x116629a84588933 0x128209cc5350271 0x148c24744a18a6a 0x124e2918492891f))))))) (q (q (q (q (q (q (w 0x130225dc5230975 0x148c22f44bf8a46 0x130628a851088bf 0x128a000c5150001) (w 0x13bc24244a38a2a 0x130e27784c2890b 0x1182262c4ef09a9 0x13bc255446189de)) (q (w 0x121e25684868957 0x11e224bc4ad092d 0xf6436c4479895a 0xee11c803a895b) (w 0x69a01ac0030069 0x54c20e44c782a2 0x6021c5c38b0997 0x62c0d1416182c2))) (q (q (w 0x7f40d44181822a 0x51c1238648899b 0x68a0a3c3490696 0x76c2bb44cf8226) (w 0x49c00444d583aa 0x1062288c67509df 0x9dc197438b8716 0xe2a290c3110a2b)) (q (w 0x1552291c29b04a2 0x1032299c5af02f2 0x17ac2f78349076e 0x14ee20084348a6b) (w 0x8d22a3c2f10ce5 0x14a137c26d04de 0x2c4339c18b051a 0x144c1c046d980e6)))) (q (q (q (w 0x184c19343818956 0xbc617883268a27 0x187c2fd85e90529 0x1c5619384f309e2) (w 0x107238bc3150479 0xb1c1784719880a 0xcec1c8835485e3 0xe401980408e37)) (q (w 0xe60fc842a8067 0x1042020c3f70a39 0x73e0e781f987f6 0xfee13a849909a1) (w 0x3410e84630979 0x1c7621e868a843b 0x126a38fc2030a75 0xefa0ddc1bb08be))) (q (q (w 0x864238445f8676 0x72c0fc447186fa 0x8fc355840c8397 0x841ac41f986fa) (w 0x56c0ac86f68e43 0x96412e83548e47 0x1c8600f872084bb 0x10aa392c33b068d)) (q (w 0x872393c1f307fe 0x9241a3421d8522 0x1ca61f285bc8493 0x103a395c33b0e41) (w 0xcec28f46ab8d56 0x1ca61ef87288e5b 0x10a2397c3cf0565 0xe1c316473187fe))))) (q (q (q (q (w 0x183a316c3df03ce 0x18b2399c3df087a 0x7f421a4735887a 0x100421e862d0e6f) (w 0x1ce636b83468c5b 0x89a39dc229056d 0x93e14f82a1049e 0x1792002c00500ee)) (q (w 0xe1c20d42a18a26 0x17c2289c1410d22 0xb34193473d87ee 0x1d0616983268e7f) (w 0xa523a1c3f90819 0x1d1619386218c42 0x109a3a3c16b0745 0xa72309c3270c26))) (q (q (w 0x682173c38505ce 0xfaa3a4c08703c2 0x974195474b8882 0x1d36011822e84bb) (w 0x1d3e12b825306a9 0x4940d3425d84ba 0x10e41c783568ea3 0x19c420883f5076e)) (q (w 0xfa429385250bde 0x13d433683e8871f 0x19b60ea840e89eb 0x115a3a9c07b0a05) (w 0xfdc0f7445781d2 0xe8c21941ef8722 0x1d5e22486268eab 0x1d662a485ef0a39)))) (q (q (q (w 0x19023adc44307dd 0x19ba320c37507ee 0x112c20c466f8506 0x1d7e0c381aa8ebb) (w 0x10623b0c2e3016d 0x1ec05147638706 0xedc1de86e68ecb 0x141433382988dcf)) (q (w 0x1b9c20983470772 0x104e1ea83ee868f 0xad418580250461 0x108c15545058566) (w 0xd7434046e789e2 0xdd439c84148ecf 0x1b9c193473983aa 0xf4c22383ee8dcf))) (q (q (w 0x1dae0fb865a8ed3 0x8c23b6c6750569 0x1dc6159876f84c2 0xc21d8c2710761) (w 0x9c428d446588ca 0x3f4051451b82f2 0xa343b882b48ee7 0x1dd607b80a28ee3)) (q (w 0x1dde0fb82fb0cb5 0xcb2239c48f08e5 0x1b5c20a448f89ea 0x17c41dc86e689eb) (w 0x1dee06b80a28ef3 0x19223bec03d0871 0x10ac12d839707fe 0x108c2fd82a9085a)))))) (q (q (q (q (q (w 0x1df61e5877c8eff 0x6b23c0c3e50341 0x14941f4416782ce 0x11041b483ec8f07) (w 0x17d60b585f486d3 0xc9a3c2c2850569 0x15141d5469b8d36 0xa6a3c3c3910d96)) (q (w 0x17d42044789850a 0x10260fe8437086a 0xd2208cc1e50231 0xa7a3c5c33b06be) (w 0xf5c00ac29b002a 0x1a0e01686828f1b 0x10da22bc2f508ad 0x384311478f873e))) (q (q (w 0x1e4608a819c81c3 0x14aa3c9c3e30301 0x98415a452b87ba 0xc6415947958566) (w 0x1e6607183268f2f 0x28a1b4c3d506d1 0x1d1c21a479b81fe 0xf6c3b144318862)) (q (w 0x19ce03786728ec7 0x1bba3cec30d065d 0xa2c15946ef87b6 0x1e7e1b783f28517) (w 0x1bc0c047a1889a 0x63c0d5418187c6 0xf4c21d83ee8f47 0x9e01382308f4b)))) (q (q (q (w 0x1b74118426184c2 0x33e06780a68f4f 0x1ea604183e50345 0x68a18fc239063d) (w 0x1eae08a818707c6 0x1eb6037807f0011 0x17ca3d7c3d307e1 0x184a3d8c2cd07ee)) (q (w 0x1a123d9c2cd07ee 0x1a4231468581da 0xb3423347b580ba 0x1ee60fe86b08f6f) (w 0x10640a981bf0281 0x99c1d147bb883a 0x76c2f8416d82da 0x1fc08e47bd85a6))) (q (q (w 0x7160e28708823b 0x133e1f28089099d 0x68a384c3c500a5 0x71c21047bf879e) (w 0x1fc0ce437386e6 0x1c2e38583568f83 0xa8a3e1c2ed0d95 0xac05042a3859a)) (q (w 0x97e12f83388f8b 0xad216dc24105b5 0x1b44365476f8ede 0x19561eb86548f8f) (w 0x1c1a290c4450a41 0xd84395470786c2 0x1e5e14287968f93 0xea08cc3e30231))))) (q (q (q (q (w 0xd7c38d403b85be 0x161f2800485bf 0x1d2238dc0070ee1 0xf7c289474987ca) (w 0x1614480048a27 0x7e2238c2d508e1 0xb2c11a41f98482 0x1bac32c47718586)) (q (w 0xf74174808703d2 0x1bae21f868a8cb3 0xfb23e5c33d07a1 0x10041e847cd86de) (w 0xe1c0f3841e8f9f 0x1f463888594870f 0x4ca2f0c5a30bc2 0x1a32099c02b024e))) (q (q (w 0x3c405d468d8456 0xa4a05dc0d301aa 0x17bc30f82d509b6 0x115423b806a81ab) (w 0x136e03780a288ef 0x171a3e9c187099d 0x165a2e3c2fb05ee 0x16362e3858d05ea)) (q (w 0x1e2a2cbc6950a39 0x9c42d744f589ea 0x97e12f83328b8f 0x5660ac815d075d) (w 0x1603b87930009 0x19220aec6cf0859 0xd2c1a4824706f2 0xff417e84268d2b)))) (q (q (q (w 0x1e4e21f871e8d9f 0x9061958241064d 0x9d23eac36d07e1 0x128432484d302ea) (w 0x9041d382570faf 0xca23ecc15b0656 0xe9c1ca849f0ee2 0x8521d3c15b02ee)) (q (w 0x129427c84b10fb2 0x151c21680e3094e 0x7dc17d842b07fe 0x129e3b88714894b) (w 0x1a042de84470b71 0xe6425387d987e6 0x127c2f280e30eee 0x10ac1ff842d02b6))) (q (q (w 0x16ba253c1f705f6 0x514253836f0eee 0xbec1dd84a50332 0x18c42d744a783ee) (w 0x7dc25382fb06de 0x18c43ec47db81c6 0x38c17d85e50fb6 0x176a3edc4a703ee)) (q (w 0x86414c47dd8f5e 0x42c24f86490ee2 0x1f7422386bb0baa 0x17a41f983990736) (w 0xffc2a385e5085a 0x854258861f0856 0x12ec085821e8533 0xa5c2648649001e)))))))) (q (q (q (q (q (q (q (w 0xa641cb83950482 0xffc2a3842d0bd2 0x13e4258861f0856 0x1b82007c2150966) (w 0x90431885d10216 0xdb410a84b309f2 0x129c3ed800f06de 0x6641ff8547085a)) (q (w 0x10ac1dd80e3094a 0x6cc2d881f705f6 0x32c00c8462801f 0x18c05f80590192) (w 0x32400c80ca80b3 0x1ed4031c0af0033 0x16416d805d017f 0x8d424c848709d6))) (q (q (w 0xc9c195824104ae 0x12cc27c84af0916 0xa660d985b080b3 0xb6e23084950245) (w 0xb6a1ddc0470e42 0x32406680490036 0x2fa00dc3530776 0x322024c235090e)) (q (w 0x120423d80af0132 0x16ba04cc45b08b2 0x95c02440bf86de 0x1234278832b0482) (w 0x17403384e90846 0xcac12b87708093 0x26424584f1064e 0x1a402e80670f6a)))) (q (q (q (w 0xcac12087d68133 0xd6400e80cc8193 0x6c10c83670e42 0x130425187710526) (w 0x640578483090e 0x13c4246861f0ce2 0x38c06484fd09e6 0xedc04c839902b6)) (q (w 0x1a402e806707ce 0x38c2a3842b07fe 0x7dc17d85e9085a 0x5d401b80ca8033) (w 0x120424d848d015e 0x32422d84fd08ea 0x1a64155825b0042 0x19c0ad85e90032))) (q (q (w 0xffc024806900ba 0x38c21685470856 0x118200cc1f705f6 0x1274246848500c6) (w 0x641d3817709fa 0x38c033805d00d2 0x56c21583ff0a8e 0x6617d81f7085a)) (q (w 0x1f6200dc0950555 0x85400c8777017e 0x10b407181b100b2 0x10ac1ff85470bca) (w 0xa6400781f705f6 0x664056821c801f 0xffc0c181bd0652 0xd2c09c83a906ee))))) (q (q (q (q (w 0x48c08484910692 0x1bdc0908023025e 0x5cc0bb8391005e 0x16bc299833b05be) (w 0x17ac23682fb0b5a 0x13e42a5850b0a92 0xd7410a816f0a9e 0x154425a836d06de)) (q (w 0x158c07181f7001e 0x1ebc2d940198362 0xb342d3401d8032 0x13e4193801d006f) (w 0x6434082fb0a9e 0x6cc2d880e3001e 0x6ac0928140801f 0x1c2a00cc3cb080a))) (q (q (w 0x7619d839106be 0x48a024c02f014d 0x1aea02cc49b0926 0xb0c3a2406386da) (w 0xac053409985de 0x1d02056c6830012 0xa3415940bf81d2 0x3361e586788193)) (q (w 0xe5421382550755 0x14b426c85250bf6 0x56e22c86388273 0x60e09d813f03d9) (w 0x1a8a0ccc04708ed 0x6b40d481bd824a 0x6b40de84cc843b 0x9560fe8438837b)))) (q (q (q (w 0xae212bc2cd0f31 0xfdc2fc4299878a 0xb6e1c886408557 0xd221a9c6750565) (w 0xb6a0a4c149029a 0xfdc207414d86be 0xd9e16286e085b7 0xe441fb87590851)) (q (w 0xeb410585f8872b 0x17bc28b854d0a3a 0xdd428486710a1a 0x1922105c3f70722) (w 0xd2a1d3c37906ee 0x7cc39843a98016 0x19fc04e866e8777 0x2340488462813b))) (q (q (w 0x10161fb86ca811b 0x10a60fa81f30939 0x35222cc6e50bf1 0xedc1ab40d58506) (w 0x11b61c886cb08c3 0x66223ac02d0141 0xc4c3c9447b8042 0x120e0ed86f28903)) (q (w 0xab2242c43f0a75 0x2360468463045a 0x92610c82490525 0xb6625184ed05b1) (w 0xc9c12982c30991 0xa0c19582a90482 0x103e1bf840e8917 0xc041fb80d50469)))))) (q (q (q (q (q (w 0x3b4247449185fa 0x7660ec840e892b 0x8d4231804d0e59 0x17ec31283f704b6) (w 0x1c442c7404d8042 0x12663888588881f 0x127623686fb0cb5 0x8d201cc3ff0071)) (q (w 0x10b4215825b07fa 0xff412d82d88947 0x10aa16cc42b085a 0x13220dcc3ff0372) (w 0x11ea1ffc2d50592 0x108c14982a9001a 0x19fc29385250c3e 0x56a215c28307d2))) (q (q (w 0x99c21c447b81c6 0x3e42ba426781a6 0x14e05a8052894b 0x96418180970559) (w 0x1ed4000823508fe 0x602e80690506 0xcb205ac0f90145 0x118c0748235047e)) (q (w 0x56a196c00d08ee 0x343494477808e 0x15d4388858488ff 0x14d436f8414894f) (w 0x12ce2fa82548963 0x6741e081e503c2 0x15f40c3807b0346 0xf062b4859f0b9e)))) (q (q (q (w 0x68412a85f50d21 0x173c0c384010d5e 0x2d42e244bb87be 0x1cda260c5710b9a) (w 0x13a621f84010c2e 0x19402d822d08b5 0x108c14a84c9055a 0x149c292861f08e2)) (q (w 0x17bc25844718506 0x12c61ba83e90a4e 0xd2a275c0550cdd 0x80c0de44ed8676) (w 0x18741e5843489fb 0x1df4069450b8406 0x1f14101861d0eea 0x1a44102878e81a7))) (q (q (w 0x14ce19d8348840b 0x14d61ef85f70cc1 0xa0c2b080570119 0x23624a856280af) (w 0x67424ac1110e09 0x8d40d980568a9b 0xbcc046800d047e 0xa4c292842305de)) (q (w 0xa0c1f485270c3e 0x6dc2af40578cde 0xbdc02b81a50406 0x23617b849880af) (w 0x186426a8121071d 0x161c069820301e2 0xbdc17681b30b46 0x1052069c66f00aa))))) (q (q (q (q (w 0x234069423f83aa 0x1f24196405780ae 0x3c42c2805b08e2 0x16343d585d70146) (w 0x6442f080570ae6 0x19bc02a82f7054a 0x14bc27c85250ce2 0x149c30f82830526)) (q (w 0xbcc17781b707d2 0x34e0d985a4811b 0x15c202bc08d00ae 0xbc2aa408d836e) (w 0xcb60db856285e7 0x11c41e081110999 0xe3e04d81870322 0x1f1400481170811))) (q (q (w 0x1ac2bc804501fe 0x26c0c3819100aa 0xe3c2d7844508e2 0x964153823508f2) (w 0xa4c006805705da 0x149c30f8283065a 0x19bc02a84b107d2 0x6ac0908706808b)) (q (w 0x61c2928671008a 0x11fa022c5b507d2 0x175c38885910606 0xa4c02a87ab008a) (w 0xa0c1f485270c3e 0xf8c2d640458cde 0x91c20a81c70342 0x19bc02a80450432)))) (q (q (q (w 0x149c30f82930bde 0x1160c3828307d2 0x11417f84990b69 0x6dc0d98560808b) (w 0xa9e0db856080af 0x166217fc1b30b31 0x1162d981b3008a 0x6b2181c4010965)) (q (w 0xc0c2c6838f83fe 0x6843578691024a 0xbb4152866f00aa 0x14d2204c18707be) (w 0x13ac25d8471887e 0x11417684090b6a 0x15740338560808b 0x12942be406180c2))) (q (q (w 0x1142cc44098cd6 0x81439940458366 0xc0c3484205887a 0x2409381a688ff) (w 0x1a940cf811103fa 0xf7c0c381e909f6 0x12c60db855c894b 0xb3417b87d1094a)) (q (w 0x1782259c045059e 0xb3c25984a70ea6 0x12ce02282f7059a 0x12cc25dc1b70ad1) (w 0x67c0f3847e89ab 0xf0416b85cd07be 0xbb426a809b092a 0xf060c384b3008a))))))) (q (q (q (q (q (q (w 0x1d420dec1fd0379 0x7940f0847f83fa 0x2224ac1870a9a 0x1cc04284b38c96) (w 0x12c40c3849509ab 0x193a258c04505ae 0x13ae10081fd03c2 0x15e427dc07b0929)) (q (w 0x11416b84b10a9b 0x12c427485b28963 0xbb402282c10782 0x5fc0a040458b32) (w 0x8ec05d417f82f6 0x5b60b680bb8746 0x67a022c1b30089 0x5021e0c3e3022a))) (q (q (w 0x4640fdc1ff03f6 0x11602285b48233 0x11ea258c1b70ae5 0xc9c0068021013a) (w 0x108c27c82930552 0x149429780470c3e 0xfa433f866f0a4e 0x12942ae409d8506)) (q (w 0xb3c0db85610ae2 0x276022809d059a 0x27223dc06908ed 0x3a4215409d8366) (w 0x13a61418295064e 0x15427c877b064d 0x15461f4866f0a5e 0xed22c2c06d0145)))) (q (q (q (w 0x78c348817f073e 0xe1420c841b0496 0x13a2125c3df0802 0x13e4293861f0366) (w 0x168a1cfc3e90a5e 0x166220dc58309f6 0x4440cf44a5894a 0x13a638283df03ce)) (q (w 0xb3420d84a50aee 0x27404d839f059e 0xc743aa409d808a 0x80c30e850b0796) (w 0x129607786228837 0x172204ec1b30139 0x103a27dc59f0f56 0x15d2207c569011e))) (q (q (w 0x19fc215808f092a 0x2322bbc66f00aa 0x19fc20785770902 0x17c29a8570811b) (w 0x12063378055011a 0x15ac06c87230429 0x126c02f81db08ee 0x6940a1857703e2)) (q (w 0x61c0de87ab0c3a 0x14c425a80550396 0x8422d86710bde 0x11c29284230552) (w 0x19bc1418293001a 0x19fc1f485270c3e 0x10fc2b84143808a 0x50c046848100be))))) (q (q (q (q (w 0x11433f866f081e 0x23c2b8408d813a 0x1a7c2ae41438b2a 0x116e2ae84eb081f) (w 0x15d408b869d09d5 0x6ac093845b011e 0x61c0de861d034a 0x50a22dc67f05ae)) (q (w 0x61c0de861d0c2e 0xb0425d867f08b6 0xa9c04e8045011a 0xfe41158234811b) (w 0x118c20a8411048e 0x11c215806503b6 0x187c04d82950526 0xaa401085270bde))) (q (q (w 0xa0c1f485250846 0x61c32541438cfe 0xa9e16b854c848f 0xb42ab81810011) (w 0x50a215c02b005e 0x17320a1c599054e 0x11c42d942a789d2 0x11404e8143054e)) (q (w 0x13bc3af4045811a 0x114037807f013b 0x147a022c599011a 0x6cc022408d8686) (w 0x50e1668550808b 0xe3a022c0450b69 0x198434882a7824a 0x7ec332434387be)))) (q (q (q (w 0x7ec3a8438f8d22 0x1abc1c7445b83c2 0x6121c7c3df0cc2 0x11bc1a0851f0096) (w 0x3414886930396 0x15c20c2c4ab07ee 0x15fa0e5c187071e 0x157a1a0c5d50a06)) (q (w 0xa0c0c241cb8396 0x3561fb80d50bde 0x13b2025c04b08bd 0x16b4025806b0016) (w 0xfdc04d85eb0f56 0xa0c06a829305ae 0xc0417e861f0a4a 0x149c196849108f2))) (q (q (w 0x28a025c04507d2 0x12c33d806b8812 0xcb4022830505ea 0x19940ff85888097) (w 0x3561ef86610d22 0xbd421282a50982 0xcb404d8045060a 0x7ec0d6404b8096)) (q (w 0xbf633d8578830b 0x195c0cf811103f5 0x195c0ff83df0d22 0xc062c485b30012) (w 0x1ec037807f05fa 0x114182804b00aa 0x194035404b865a 0xa0c154802102b6)))))) (q (q (q (q (q (w 0x26c1f485250846 0x16b2035c67f008e 0x341d442fd8f56 0xbf4124823508c6) (w 0xedc1fe842d04b6 0x187c03586c503ee 0x842fd85270bd6 0x149421182830552)) (q (w 0x12c33f804707d2 0x1e441a0400d808a 0xd2c01f8215038e 0x2bc13a83b70196) (w 0x134c3bb86c503ee 0x1dc42508097090e 0xcac245825308fa 0x66414880d70016))) (q (q (w 0x50c16582c30146 0x11c0068457073e 0x17ac298848d096a 0x1c9c29784f90a4e) (w 0xa0c15480210bf6 0x19fc1f485250846 0x2e04d80450096 0x16ca006c2c90099)) (q (w 0x118c251403f81aa 0x3401f81f70126 0x842fd82fd0436 0x91421182830552) (w 0x187c005866f052e 0xfa429282830a4e 0x2e022804b0cfe 0x362bc82d70601)))) (q (q (q (w 0x10ac05381030aa9 0x75c10a81750b56 0x364231821b0dc2 0xff421682d90946) (w 0x17f436281f70126 0x1c9c29884b5001a 0xa0c15480210bf6 0x19fc1f485250846)) (q (w 0x15e2006c245008a 0x19bc14b800d08ae 0x15403d806f00fe 0x13e4293861f0016) (w 0xfa4141804b0a5e 0x6cc2cc832d008a 0x112c13b83348017 0xfe1cb83ac801b))) (q (q (w 0x11609184930991 0x1a5c0958187098d 0x161c025c3d90d82 0x1e6c20580b50b26) (w 0x1ae1ec84fe809b 0x1342e5859f0b1e 0x684357845a809b 0x69204bc18707b2)) (q (w 0x7840ce811103f6 0xbb407a859902ca 0xf6437c40af80aa 0x10942c985870197) (w 0x160402f856e81ab 0x2bc030806b01eb 0xbd4182804d01aa 0x15f2035c00b00aa))))) (q (q (q (q (w 0x163c2b4809700be 0x13403585cb0b3e 0xc1417a800b00aa 0x1ae1a185cc809b) (w 0x25e02a860509fd 0x2be2d087570b45 0x25c2c987570b29 0x1ac2c74097815e)) (q (w 0xc1402680970b3e 0x13602a800b05ea 0x782035c4950bbd 0x1ac1ec81a102c6) (w 0x1664035c00b030e 0x2be10087ba812f 0x16c206ac4f7075d 0x1d5c025412b8016))) (q (q (w 0x164a025c0550256 0x177c2e5871105ee 0x1c1402a86f88287 0x50c0b2c3d90d5e) (w 0x15400581870096 0xfcc096865c8287 0x154221875b014a 0x5d6030800b0b42)) (q (w 0x63c21c803d0175 0x4f43ba84410796 0x195c28581a90cca 0xbdc2c3820309fa) (w 0x169403081750b3e 0x13404b81430b42 0xf6005805505da 0x109402a80cb0255)))) (q (q (q (w 0x1c142ef404d8b32 0x118c2f1823480c3 0x76c20883f90036 0x13c421184f30bde) (w 0x18200dc0e9064e 0x86400d86050d5e 0xc9c279861f0526 0x1c4416780e90b26)) (q (w 0x16042e5806500b6 0x61c14185df0ba6 0x12c0b280550f56 0x154005818700d6) (w 0x12e07186e68037 0xf4026801b0b31 0xf604786888037 0x13608485eb0a65))) (q (q (w 0xa0c22b82cf0c41 0xfdc0ed863680b7 0x49c34f86f880c3 0xf640c384250356) (w 0x135403540658256 0x1f32032c18700ca 0x1a440a8406b889a 0x18dc2bc408f8342)) (q (w 0xf441fa85b30506 0x61c02887d5067a 0x11a420a405187b2 0xb5c36686670a82) (w 0xdb42d982830af2 0x12cc008813706de 0x1a440a0814f00a2 0x23c0e3819b037e))))))))) (q (q (q (q (q (q (q (q (w 0x61c1ec81a502c6 0x5040e280088023 0x1c4c1e08111067a 0x49c0478011095a) (w 0x1940d281630356 0x61c00d812b07b2 0x6e21d860e8023 0x1662028c0f10f89)) (q (w 0x146428e40118022 0x9e413e823c80cb 0x12e17b804a811f 0x1cc05887090341) (w 0xe841da40978316 0x2c6348841702f6 0x1d8a019c0290065 0xe4437240bb8896))) (q (q (w 0xe0c1b5834c8197 0x54601580088287 0x7840ce4165805a 0x1ac1c6417580f6) (w 0xd3c1a6815304a2 0xdb41ec83c3033a 0x6243174153822a 0xca0c4c1a1033a)) (q (w 0x1374149403382fa 0x199c1db86c28333 0x66e1ba82930332 0x199c1db85410819) (w 0xdf410c82930332 0x2c613b80b08333 0x8fa0e2c1b10add 0x1c3416b86670a82)))) (q (q (q (w 0x1b60368150846b 0x1b42bc4245814e 0x102405386e90146 0x4411a83230bfa) (w 0x17ec1ba85b50506 0x440ea851d0a6e 0xfe0b9803e80db 0x16d2036c06d0b5d)) (q (w 0x15b2036c06d07ee 0x926008844d0362 0x14f428083750f15 0x96e2b983f70a3a) (w 0x65c0c9808d052d 0x14dc29e862904b6 0x6c42b983f70a3a 0x44046c1d50506))) (q (q (w 0x1b404682488327 0x16cc008844d0886 0x6c4008408d8256 0x23604685ac832f) (w 0x872056c5850159 0x18c046421d83f6 0x3bc13a408d8256 0x138435085e68493)) (q (w 0x16d412dc2cd05ea 0x117213ac1d50b56 0x1384010853d08f6 0x754141820d001e) (w 0x16ac2da820d859a 0x9d604d801104ea 0x9d2106c20d04b5 0x8b4000425b811a))))) (q (q (q (q (w 0xab42f3829505de 0x14dc29e84230c52 0x442d78375047e 0xb340cc84410136) (w 0x1e62000c2830b56 0x1cac0ad419985ee 0x13e414a805d0332 0x14f42a086710c52)) (q (w 0x66c11f821b0a6e 0xa0c00085af06ea 0xb34220809b0022 0x146a000c5ad0b56) (w 0x412d415b81de 0x832000c12b011a 0x6c42b1408d83aa 0x600080110333))) (q (q (w 0x16a0cdc6dd0011 0x42d9406780ce 0x1a0a000c12b00c6 0xbcc050420d81e2) (w 0x14342a7849c84b7 0x87a13ac4e509ce 0x1ed41bd8375097a 0x1edc14a823f00d2)) (q (w 0x13cc04a861f0bde 0xa0c17b82570096 0x106a13cc2cd03aa 0x4aa13ec1bd0276) (w 0x64c2b642918f42 0x104c14885ad00da 0x6aa036c0010256 0x15e407f80a7025a)))) (q (q (q (w 0xfcc1e38469046a 0x158c20982830eb6 0x1b4000812b0022 0x440d885b30522) (w 0x43cf812a80db 0x162413e85b48327 0x16bc2d58279011a 0x1b40c980010022)) (q (w 0x1a32000c5b3032e 0x9c41d7406d845a 0x19c42fd849c811b 0x12608180488327) (w 0x65e16e82e50479 0x3a11ac1790761 0xf240a14195832a 0x18c205dc3db0176))) (q (q (w 0x11242d5427982f2 0x16d213ec12b0002 0x409582f50876 0x9d42f3429184fa) (w 0x422385af0522 0x153c23642758256 0xaa427284e70a1a 0x65423d8021003e)) (q (w 0x4ac22382830b5e 0x44148827d0002 0x19440ae401f84ea 0x241388179031e) (w 0x834078805104b6 0x15e4078820d048a 0x9f403382910722 0xe0401f40518022)))))) (q (q (q (q (q (w 0x9b4231849f0436 0x145c14b832b04de 0xb2c3bf84d709e2 0x26438a81d10392) (w 0x3c0fb80950126 0x102c008828301c6 0xfe148827d0002 0x1292028c0510b11)) (q (w 0x19e138817901aa 0x16bc01f80510ac5 0x7c000812b088e 0x421d85b504ea) (w 0x7e00881b10256 0x609580010c4e 0x14ea01fc7690b5d 0x146200843304ca))) (q (q (w 0x15f204cc35d0f5d 0xe8c35840d581ca 0x5762f6878a8257 0x4aa0cac24d0715) (w 0x6fc0f6405180a2 0x6560ca84188257 0x50a08ec1870239 0xd8c37e414387b6)) (q (w 0x7b61af820a83a3 0xc0a105c43d0495 0x112c058420d8276 0x5761af815c8163) (w 0xba40d083cf053d 0x7a60f4808707be 0xca122c4490da5 0xd74000403381e6)))) (q (q (q (w 0xc143b540f38f5e 0x3ce07985b08497 0x342102c3130409 0x3b42ae40b38166) (w 0x14e42b140d181d2 0x5fc092813481db 0xf7c33081e30d22 0x6263488188849b)) (q (w 0x3ca12dc3cd0351 0x8f2138c5990366 0x82c3dc8265057a 0x1f3c21e87350c5a) (w 0xf7c0c3833d0b6a 0x6261ef81888417 0x9c2132c3610ad5 0xd842bf420b8416))) (q (q (w 0x16c0db82650ea6 0x16e079800b0c6a 0x99402f83610681 0x41c051426580aa) (w 0x4a41328185005e 0x140c35781a3049a 0x102c0c3805b00aa 0x82c13883df06ba)) (q (w 0x1a4202dc0f30016 0x9c402d83c102c6 0x1a4438c814080b7 0xd842d640a387be) (w 0x4a6079800b020f 0xf2437780b10479 0x2ec0a182dd05ca 0x16c2258129022a))))) (q (q (q (q (w 0xd8c2d7405b84e2 0x3cc02d800b0163 0x1d4144865e80b7 0x1004265829c80eb) (w 0x88411e40bb87ba 0x4a61d383ac81e7 0x8f20a1c6d502c1 0xce412f803b04f6)) (q (w 0x6f20b0c44b05c6 0x9401a420b8176 0xe2c12880b6804b 0xd620083dd053a) (w 0x8f4190827b065d 0x58407c803b0416 0xc2429d420b85c6 0xb9c05d81fd047a))) (q (q (w 0xa9410582e30ae6 0xb8c29080d28417 0xf3c267822681a7 0xb8c30680830ec2) (w 0x9a401282328443 0x10dc006810502d2 0x8ec11b8311040a 0xe1c05183a104ee)) (q (w 0xa94051817b0962 0x34c32c8221070e 0xd2006c23705c6 0x142012c2e30106) (w 0x2ec063812b0306 0x2ee17183dd0c66 0x1822063c3870145 0xc9a069c3930456)))) (q (q (q (w 0x9ba082c2ef058e 0x5a61958327058e 0x1dd20bdc4990b31 0x8162aa857900fa) (w 0x97401c81470429 0x16d42c481f10676 0x6140d681050212 0x15e40e387a90e0a)) (q (w 0x61c09d8157024a 0x18fc0c481e90cc2 0xf7402d85ad0b32 0x12d42fd86710366) (w 0x13e429385eb0a62 0xe63c183e90a5e 0xe42cc863f0f55 0x162201cc05b0366))) (q (q (w 0x38c07480ef040a 0x20c0c440398072 0x18b42c340ef8b0e 0x832082c43d0e3e) (w 0x6cc2c380ef030e 0x3be01c82f705da 0x5b2082c1b30209 0x6a433286b5031a)) (q (w 0x41410186b304b6 0xbb41ee840101de 0xbd42da803905ee 0x195c00440398072) (w 0x14443e740ef80ee 0x10041ee833d0d6a 0x79c23f8690820b 0xf040824147830e))))))) (q (q (q (q (q (q (w 0x4160c387d3028e 0x49c0c480770011 0x51e3e981ad0cca 0x1f5c37081d70429) (w 0x12d427c832b0482 0xe6c1f485310a5e 0x151c2f4842d0bc6 0x17ec393814703e2)) (q (w 0x15cc0f4855d0846 0xe40d98561020a 0x64c3c141858f06 0x4142b981850313) (w 0x41601c81b30ac2 0x72a02bc03900ad 0x80c02b87d301de 0xbd417b85730abe))) (q (q (w 0x3be01c840b020a 0x3a42ae81e900ad 0xe60db803901de 0x4940984057820e) (w 0xf040f1869102fe 0xd7402b82ff022a 0x13c04540578072 0x15c0588038809f)) (q (w 0x65405d83388073 0x100421f8035004a 0x15ca012c2e307ba 0xddc02240358b7e) (w 0x16aa022c3ab02b2 0x3410540578072 0x8842cc400d8896 0x6cc1fa875d070a)))) (q (q (q (w 0x17ec17183dd0d8a 0x3e42c440bb8a4a 0x158c1f480bb02c2 0x1be2006c057001a) (w 0x6cc1ee85a5006a 0x3402b805b004a 0x92c2d740258ac6 0x1c40a840358bf6)) (q (w 0x3e405a86e9014e 0x149401a85890177 0x42c2b0403587d2 0x7d40a380590d2a) (w 0x742077c1f103e6 0x154c0bc821506e6 0xbb419880d701f6 0x3bc2fc865b07ea))) (q (q (w 0x8b42af804504d6 0x34c37b824b0d9e 0x19c42fd84d905be 0x149429684b50bd6) (w 0xf741f485310a4e 0x15b41c8833b05c6 0x3401280350ad6 0xaba006c10700ae)) (q (w 0x32012c091045a 0x20c27d400d836e 0x6cc19f85690b3e 0x183201ac039001a) (w 0x166431f81150f7e 0xb8c0d983dd00b6 0x6dc2b1800d006a 0xd609f80c6801b))))) (q (q (q (q (w 0x6b201cc2630745 0x1afc3ad4045804e 0xd741f84057861a 0xb4c0ef85f08123) (w 0x3be17c832881a7 0x9fa01fc03f0b79 0xee11c823b0076 0xa2c2e141058b76)) (q (w 0x3ec197810500b6 0xfca082c2dd0666 0x8e411d827f0766 0x100c16e83d30832) (w 0xccc07d832f020a 0x6dc2b240fb85ba 0x4c602d800d020b 0x4c414581b70acd))) (q (q (w 0xb7419980f901f6 0x16c14585a881f7 0xd40b185128263 0xec13f81b30b36) (w 0x100c11c823b0206 0x4c416e832f0666 0xee01d8104806b 0x167415f81e30085)) (q (w 0x100c00682870a56 0x191c20e810505ba 0xccc07d80350806 0x40e098828b05ba) (w 0xafa082c1b50ac9 0xa1c2958015009e 0x40c0c8810507ba 0x100c01a803b0202)))) (q (q (q (w 0x4c416e8333065e 0xafc0e08042802b 0xb7420182870a56 0xecc1b68194806b) (w 0x16ec20c832f07d6 0x54322841d006a 0x3ec16e83330806 0x2200ac3070262)) (q (w 0x60408a811d0266 0x121201ac35d020e 0x1004228403b861a 0xfea021c41f0842) (w 0x682027c17102e6 0x6440e381db0c76 0x4060e9800e81f7 0x142081c3190e2d))) (q (q (w 0xb0420a41058876 0x1dbc35c4131816e 0xd140984133850a 0x182c3124131842e) (w 0xd5c3a68354827f 0x5461628742828f 0xe441fb80650759 0x2a032c37506be)) (q (w 0x49c097416186c6 0x606041878082e3 0xa2a0c2c44f07dd 0x9142d94195860e) (w 0x70617a873c836b 0xb04169863b053d 0x7b416f41cb851e 0x8a433481ae83a3)))))) (q (q (q (q (q (w 0x75e1ab83550242 0xfba001c0030115 0xa0c3a2408b8d7e 0x1c042f241e3859a) (w 0x19c42fd845883d3 0xf3c15c41f58722 0xac41148354840b 0x75a105c281077a)) (q (w 0x10b421381f1076e 0x48439781ae83af 0x8a40fa835b03e2 0x75c17682b70ce2) (w 0x1620d7c6710bf6 0x8dc18f41d78046 0xe7418c871c83eb 0x85e142862a841b))) (q (q (w 0x8860f6835f0c11 0x10c2001c0070005 0x10f41734007880e 0x1eec0b5868a845b) (w 0x10f40b5c401086a 0xfdc069423387ba 0x17ac2f786aa81a7 0x1dac36882de8483)) (q (w 0x8bc25b84d0849b 0x8c129817904e6 0xd5c110878703de 0xcec1c8835f03da) (w 0x1ef20f7c37507ee 0x1bfc2bc422181d2 0x1be2117c5b50b12 0x9460c386af099a)))) (q (q (q (w 0xfa2129c3e50c99 0x13c3eb425b86ca 0xd601a8598809f 0x6cc0db85630016) (w 0xd60d9803484bb 0x97e1fc82bb0821 0xc3421f829902d5 0x9a602d85b684cb)) (q (w 0xfdc35b426b8b82 0x9c6364859884df 0x1bdc11481210ed9 0xdb42d681ed03a2) (w 0x16cc00885a90d82 0x1d6c2da83910892 0x11342d7859907b2 0x16641ec85a70122))) (q (q (w 0x17ec1dd80588023 0x14dc0b981770046 0x141c03281d10047 0x54c38785ad0082) (w 0xe4400880830f36 0x16cc1fb844d0b5e 0xf643ad85b50892 0x782008c2710b32)) (q (w 0x61c1e081a7024a 0xc5c07880b280b3 0x2460db85dc8107 0x66a050c0550141) (w 0x2ce0c3807f00de 0x68c0e3810909e9 0xb6a084c3750342 0x17bc2f5837f0292))))) (q (q (q (q (w 0x2de11180b68293 0x2920a9c30b056d 0x10320b9c081005a 0x88e16883250486) (w 0x16f2003c23b000d 0x112c33b4229859e 0x9ce1e282508487 0x1662134c00d04d1)) (q (w 0x32c36542758362 0x2de17080b68197 0x137a003c315000d 0xbd40f1427d87ee) (w 0x57c01084a884ff 0x1a434d81dd039a 0x7043d986e700ba 0xbd413f861107ee))) (q (q (w 0xa2a010c2cd0506 0x91c2cc41c1862a 0x6960d28598839b 0x77616682d30af5) (w 0xd9a123c2690b81 0x89411e426985a2 0xa060808578844b 0x165a143c07d0ee5)) (q (w 0xa261ba85eb0bde 0xa2e02d82a30b65 0xa22148c3d70f11 0x17bc1ba82410262) (w 0x5ae21d816a8263 0x1b6a120c7650b31 0x171c2ac428983b6 0xa5e2f78040852b)))) (q (q (q (w 0x1b4c2d480010b4d 0x18541ae844300ae 0xa7603185ac8533 0x18c2a482970b59) (w 0xbb414c85b5080a 0x13214bc5af0b66 0x15242d6846906ba 0x101403183f10e26)) (q (w 0xf6417682990b6a 0xa5c0ea8599038e 0x1e843ab85af0b66 0x9d408c8058809b) (w 0xd7c2c485790b5a 0xa0c000803d0512 0x1e842d785b50b4e 0xa642d3805b0b66))) (q (q (w 0x130c0a284288003 0x51c155878b075a 0x1d3c2fd850109b2 0x180c29b853d0a7e) (w 0xe440f6833b04de 0x1661fb835f06ea 0x9640a384bf07fd 0xd7c02c82d503de)) (q (w 0x16cc0f681d10722 0xc8c22684490b5e 0x6c413841198676 0x414c85b50232) (w 0x46404540018b4e 0x3fc175408b8b52 0x8ec11b832f066e 0xb5c20483328233)))))))) (q (q (q (q (q (q (q (w 0x1e1c30183050582 0x5161fb83910646 0x51e07f80f9045d 0x51c00f86f50289) (w 0x16cc1af84690116 0x158c3d087570b5e 0x16d4026833f0002 0x614e85a70532)) (q (w 0x400287d30139 0x8c032400584ea 0x7540e8866d0dc6 0x16b423483f70722) (w 0x1e8403181b50b5e 0x400285630022 0x1ce2000c2990b6a 0x572002c33b06be))) (q (q (w 0x7e0bb83790216 0x8e14182cd0525 0x184a026c0f30535 0x1ab42cc408b8772) (w 0x51618e8266813b 0x90a043c0870b31 0x4242cc414784f6 0x1ee03d85988213)) (q (w 0x17c20aec18b0b31 0x2da0bbc3f9058a 0x7942cc40818102 0x4460888598816f) (w 0x16620c5c1a30b31 0x6842cc4117822e 0x6760ce85988343 0x1662042c0850b31)))) (q (q (q (w 0x1bc2cc407380e6 0x1de03b859880df 0x166203fc07f0b31 0xf642cc40898112) (w 0x6d61ef85988347 0x16620e8c3e50b31 0x44c2cc41e587c6 0x61e0c385988227)) (q (w 0x47a08ac1150b31 0x79c2cc411f8322 0x7b6306859883cf 0x16620cfc19f0b31) (w 0x7842cc41ef8e26 0x8be360859883c3 0x166211dc7110b31 0x1be42cc42438d22))) (q (q (w 0x99e382859884b3 0x16620b1c1630b31 0x1ca42cc426f8db2 0xa263a4859884eb) (w 0x1662149c6730b31 0x136c2cc42978f5a 0xa8e32c85988533 0x60a08ec11d0b31)) (q (w 0x103c2cc41838322 0x25e04b85988553 0x1662155c4eb0b31 0x5d42cc42ad894e) (w 0x6060c0859882eb 0x4aa051c0a30b31 0x31c2cc412b8322 0x3ee07d8598818f))))) (q (q (q (q (w 0x1662129c2530b31 0x1a7c2cc425184a2 0xe0c88002855f 0x16620c8c7c10b31) (w 0x9cc2cc40b38166 0x3402d858a84e7 0xae63ab85b28563 0x13215dc2ab0349)) (q (w 0xb5c2dd828507c2 0x8e411b84110582 0x17bc02085d307ee 0xd1a026c5e50a92) (w 0x16ca11bc7250dae 0xf4c00d423980b6 0x61c32582968037 0x55400b42bd84a2))) (q (q (w 0x2ba00bc11b06a2 0x82a057c401085e 0x46e1c883b90f86 0x8f20aac2e50cc5) (w 0x914135420b860e 0x18f413981ec84d7 0x1440c1841c83db 0x1f1c16f40518802)) (q (w 0x64608981908307 0x19c42fd84610bf1 0x8a42c142bf8722 0x22c3a241dd83ba) (w 0x1bc0ae818a8117 0x62e353829482bb 0x15e2114c5290b69 0x8e214ac5a7059e)))) (q (q (q (w 0x148c20c40238046 0xb1603e879a8587 0x77e0ef82d30829 0xab20cfc111033d) (w 0x1a12120c4250482 0x3a407182410476 0xaa415d424181ae 0x4440b842ad8aba)) (q (w 0xa40d381fd02fa 0x37c2a982ad024e 0x61c11d855f01b2 0x35c03f84748053) (w 0x1fc14c800880ff 0xa403fc1cd01ae 0x36c11d85748053 0x22014c02901ca))) (q (q (w 0xaac093811700e6 0xa40d281ab04ce 0x3542b44029830e 0x68c12c40d181a2) (w 0xce01981fa81ab 0x13ba06fc07f0659 0x3540d5808500e6 0x61c075855b00e7)) (q (w 0xaa2042c0df0052 0x15bc06a81ab024e 0xa40c3808501ab 0x21606f80bd00fe) (w 0x1fc014818701a9 0x1ca05ec0df017a 0x22014c029030e 0x7ec0f08117012e)))))) (q (q (q (q (q (w 0x692039c1a503fe 0xa42c980730066 0x37c04280bd01b6 0x1604072856e8053) (w 0x1ce121819e8067 0x37c019800101a1 0x552014c07f0052 0x11143ce40338896)) (q (w 0x216363823880ff 0x5aa04bc27f0471 0x1cfc11c40bd87a6 0x3560f1823881a3) (w 0x72a06dc1d501f5 0x8411c40df83a2 0x14e0c780528043 0x622072c3dd0585))) (q (q (w 0x27c09b40eb86c6 0x3ee0c38180813f 0x32a0aac7a30011 0x8fa065c54f0a1e) (w 0x9b4077416b859a 0xdec1ba821e81df 0xac096815482e3 0xc2c105402b805a)) (q (w 0x15c40068564825b 0x5f600685a682ab 0xa143c287950089 0xf1c21783ee808b) (w 0x8c401386dd035a 0x6ba0c0c2b3056a 0x6340bf41898722 0x194a09ac1ab026a)))) (q (q (q (w 0x5fe15981ab04c2 0x13ba0d3c1d104b1 0x6b630e8619031e 0xd220d7c11104cd) (w 0x1452085c37f0216 0x9dc08c41cb8616 0xae01580a68233 0x6d40b1807304cd)) (q (w 0x6d40f3819e80e7 0x114c0d98072833f 0x53c09b41e387ce 0xa4c004802d0322) (w 0x7940ba83710172 0x73415e813d0222 0x2e611d826702c6 0x6cc0f183e7000e))) (q (q (w 0x169c00585a8800f 0x1e19680b1000e 0x8540fc82f9009d 0x16b40e780bf04be) (w 0x12d42f585ef09f2 0x7c40f285790e1e 0x5d429885270a5e 0x123c0d482bd0222)) (q (w 0x61c133816307d2 0x1cc2d982cd02f6 0x1e00383a50366 0xd400381b30481) (w 0x1e2d585a7065a 0x16a41f381c10171 0x169c12e81b3065a 0x13e1c2823c806b))))) (q (q (q (q (w 0xadc08c83cf0f4d 0x1cc2d940b18566 0x111405840738366 0x102c003830d006a) (w 0x9742d4832d00e6 0x70411e40078b4e 0x1ce0bc808c806b 0x952046c2f701c1)) (q (w 0x2c609d820102ce 0x6a421c80390409 0x6a41e580398162 0x2fe08f812e8173) (w 0x10c01c83890205 0x10040d483c7020a 0x6f40f581bd0276 0x5940534039815e))) (q (q (w 0x2be38d80f10087 0x16d41e980390179 0xe619182c10b62 0x145c0c5815903ad) (w 0x3f4385824d0392 0xbec0fb800f0312 0xe44015801f0676 0x2bc1f885ad0b12)) (q (w 0x16c42b183d300c6 0x3e2d780390362 0x3e00787690b61 0x3e00780990b61) (w 0x7e119822d0205 0xacc01cc0cf0089 0x164c142807102ca 0x26614f81c50202)))) (q (q (q (w 0x160400f85df050a 0x2be2178044803f 0xacc3ca80f301ca 0xa1414d84010382) (w 0x160404c801f0bbe 0xb3c2dd82850c8a 0x7e00782c10b02 0x31405e8315009d)) (q (w 0xe24095404f841a 0x6c21d810300a2 0x6e1e980c5017a 0x6a028c00f0529) (w 0xc099401b809e 0x89c01c81f48007 0xc031807102ca 0xa4432a878d0036))) (q (q (w 0x7c02882850d72 0xe19182c1001e 0x16ec09986dd0f09 0x15bc03e829f078e) (w 0x6c42dd82850b02 0xc2ee82cd05a6 0x2bc227400f8582 0x6e19186b90da6)) (q (w 0xda00fc2030171 0x16cc001800f0036 0xf1c0bf40038006 0x6e1b783f1078a) (w 0x10a001c00f0006 0x16aa007c0ff0e36 0x71401bc0030002 0xc00785ca8073))))))) (q (q (q (q (q (q (w 0x4aa007c0370072 0x72c11e404f8daa 0x562258147002a 0x13c1c280cd0351) (w 0x112c187812d0066 0x156a00ac425002a 0x17640e9804904f2 0x164c0fb80d905da)) (q (w 0x1ae42dd4033861e 0x27c1ae82be809f 0x1af40098143095e 0x156c0f880a50c0e) (w 0x6a40b281210dd2 0xf3c1a9819b0092 0x10940e982b30192 0x23a009c2b70bb2))) (q (q (w 0x39c198855b032a 0x54019801301ae 0xe400785810582 0x4e00180370b96) (w 0x7a41b5816f017d 0x141401386d5026a 0x7dc1428425008a 0x20406c87850b26)) (q (w 0xc2c187812d0b26 0x74c00185cb05da 0x177416b85bb0072 0xdc00785810026) (w 0x177416b85bb0d72 0xdc00785810026 0x164c0fb804c802b 0x74c176830f025a)))) (q (q (q (w 0x16ec00a86b90bb2 0x160400985dd05ae 0xc01b85cb001e 0x148413d80348027) (w 0x98c3a3401580fe 0xc34375803b04ca 0xb5c0274015802a 0x177c18680150bba)) (q (w 0x172c00785810026 0xe1608003006e 0x1ca007c0ab08c9 0x4e1c881890a2e) (w 0x2b200ac31b003d 0x374045401f81e2 0xa042c4402785f6 0xa143cb81808067))) (q (q (w 0x3dc07e8032806b 0x16ac05380130aaa 0x16d402c85b30eae 0xd7c38d8165054a) (w 0x4e2d780630b5a 0x3bc33e800f0181 0x3f402a85890af2 0x29c052801501ae)) (q (w 0x155401a85a70432 0x42c3c58235021a 0x122428084d909f2 0x14f429f85410b56) (w 0x1411f80010a86 0x1e942d9846903aa 0x16b41af833b0026 0xc03181650b5e))))) (q (q (q (q (w 0x6c0cc85b10e36 0x139c2f140038b62 0x8ac0c180cb0772 0x12e40b8400585ea) (w 0x17bc233845502d6 0x13cc02e8069012a 0x38c12b80d50ef2 0x3e11c81d5059a)) (q (w 0x16cc2bc80d30b69 0x16d400185a905ea 0x15543b380668027 0x16242d3839101ee) (w 0x15e417a81010b5e 0x16a402d85b10b56 0x4c2da80030332 0x1a0200ac0d70b56))) (q (q (w 0x16a402d85a70056 0x3a400985b10006 0x540cc85ab0af2 0x16c36985a68027) (w 0xc2d480130876 0x2c40b640158b62 0xf2c0c6818f0872 0xbdc2c4861d0406)) (q (w 0x18c234401b85da 0xc9c27985ef03be 0x6c2d880e905a6 0x16a42d985790332) (w 0x16ac00a80130006 0x5612285a68027 0x4c000c0010b61 0xae0b280a48027)))) (q (q (q (w 0x155403985450495 0x3f41c8835d0b12 0x2a42da868101e2 0x1d403e81650f4a) (w 0x16c400985a90ac6 0x16cc00181b10b56 0xd611c85a68067 0xce01980030b52)) (q (w 0x15b403a807d0055 0xcc2ed85b90362 0xc2d482390026 0xac00a85b28057) (w 0xc2d885a90472 0x158c00f8588802b 0x1554279808c803f 0xa741af82870262))) (q (q (w 0x7542b1801f00fa 0x542d480130b62 0x16bc00181b10b56 0x6c41628562803f) (w 0x5a00fc01f0026 0x5140168079044a 0xf2c1e681bd0106 0x3c430e8203035a)) (q (w 0x113c00d800f0b12 0x158c1ea836d07da 0x4c2d885a70b5a 0x16ac00a801f0816) (w 0x3e00181b10b52 0xbc07e80a10515 0x56c29e85550c52 0x169c2b182cd02d6)))))) (q (q (q (q (q (w 0x4c007837506be 0x16a42d58015003e 0x42d780030362 0x3e17781768003) (w 0x41b786810b4d 0x92419240138b62 0x1aa40b54015864e 0x8e410c837d0046)) (q (w 0x24c034806c802f 0xbdc02584e301aa 0xda42d6400f801e 0x138410885fe8037) (w 0xb341fb82f50042 0x16a4009823903aa 0x6c2da801f8006 0x6e2d580010b62))) (q (q (w 0x7e2da801f0b55 0x18742c480e3001d 0xa0c1b7874b078e 0x5c11c81d5059a) (w 0x16a4009801b0b56 0x16c4000801f0006 0x6cc00085b10f42 0xe0be85a88003)) (q (w 0x69a007c23902a9 0x16a2009c0010c7a 0x405b40178472 0x7e00081168037) (w 0x682010c0010349 0x40ce40238002 0xb600080868057 0x1da017c00100dd)))) (q (q (q (w 0x404440338002 0xe6000810e806f 0x6d201dc0010345 0x40e840458002) (w 0x12e00081e48093 0x190a026c001030d 0x40f7404f8002 0x16600081e080a3)) (q (w 0x58a02dc0010485 0x4137405d8002 0x1a6000827480cf 0xa22036c0010375) (w 0x404e406f8002 0x1ce000829280e3 0xa6203ac00104e1 0x415140778002))) (q (q (w 0x1f6000811c80f3 0x28a03fc00104b1 0x406340818002 0x21e000822e8107) (w 0x94a044c00101bd 0x4128408b8002 0x460008010811b 0x2ca047c0010211)) (q (w 0x413940938002 0x2660008296812b 0x18f203dc00100f5 0x4157409d8002) (w 0x2860008114813f 0xa2051c0010225 0x40f640298002 0x29e0008110814b))))) (q (q (q (q (w 0x3ea054c00102b9 0x40c840ab8002 0x2be000819e815b 0x732058c001035d) (w 0x442d840018002 0x2a400440118ac6 0x158c050804b00fa 0x7c4010404b8002)) (q (w 0x16c40db804a80fb 0x28602e805a8097 0x17bc36683b90905 0x6dc2d840a98c3e) (w 0x12e031804a8167 0x18607a80610b01 0x4031c0ad0011 0x5040df81c300e6))) (q (q (w 0x2de010805d0daa 0xce01980370011 0x2e60248001011a 0x16403140bd8b4e) (w 0x17403d809500a6 0x4212832d0042 0x70c053814080a7 0x2401780730056)) (q (w 0x774114402f815a 0xbc0e3805b0b66 0xcb4010805d020e 0xa3c212800100a6) (w 0x7c0fd40538096 0x13403381a90012 0x14c05e401f8002 0x14e2d485b10b56)))) (q (q (q (w 0x2401b80a30055 0x27c03f40378116 0x1094031c03b0002 0xdbc043406780a6) (w 0xca03dc05300e7 0x1d2019c1ab024e 0x109403d8087889e 0x12c2d6407b80a6)) (q (w 0xbc0fd82068117 0x4057802100ba 0x1ec2d484250ac6 0x1624057821c8147) (w 0xa540768391004e 0x1da42d7809b0b4e 0x14c03d80b90146 0xa013c5ab00ce))) (w 0xe2d982a50472 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,135),(1,8322490455),(2,38387564205355027749593167),(3,17114497145),(5,66527433515093),(6,139102516093015),(7,684615321202122776),(8,15100477464),(9,17047396505),(10,871611341558262915737674432588),(11,14362312789),(12,16980598956),(13,12684992669),(14,4685981957011764920358),(15,14429708445),(16,190),(17,134153036513428),(18,1540282755445891079),(19,15033426006),(20,33),(21,12617810068),(22,14295474325),(23,7932960242589706166406),(25,14295646357),(26,14228095063),(27,14295728262),(28,160531650748420),(29,2040053),(30,4686035992509906411545),(31,1121512863770214484),(32,14020097521898996146236),(33,10738671762),(34,2072821),(36,2007253),(37,229),(38,179),(39,1116976830227611732),(40,16711647396),(43,140204444491991),(44,12685000861),(45,16980091054),(46,175),(48,614065413200895811175689396306),(49,17047691421),(50,4686036006804832878640),(52,16442687572),(53,136905574195425),(54,283754817158217746),(55,117109935161501),(56,134153036513413),(57,2040049),(58,2097401),(59,10738671763),(60,140754468642973),(62,63),(63,17047650452),(64,1153060607593136300),(65,1153060609002799278),(66,1531271707766267929),(67,1144052860529279200),(68,7859258815443045720157),(69,100),(70,1998996),(71,73751042703984092169150556),(72,138555109113881),(73,13355917461),(74,1728660),(75,4685909891720541372436),(76,10268876934),(78,14295441557),(79,10537312390),(80,2072765),(82,14765695129),(83,1417381),(84,1878069769794723860),(85,14295728281),(87,2072749),(88,2089125),(89,2031641),(90,123705729687700),(91,139652406427801),(92,213),(93,123709353615513),(94,84),(104,12986944728738264948768),(109,9002812832824961957949),(117,69827109462110),(131,15301812329),(141,115465624610297608680570963),(148,61146779990769587233074341389279821870),(156,113945944521174806136946767),(159,4686036011203483730014),(164,126035202730826948493983789),(166,4686036006804832895024),(168,1711436585126076507),(169,123709488226502),(176,66528037494869),(180,123323420617480157859676189),(185,14295441541),(194,9372081033456123773152),(201,1860056472676532318),(203,139103322218702),(220,1720444882952626235),(236,1711436586065633325),(238,1135023664799686749),(253,12819202207),(267,123709488275615),(272,563017030140936221),(273,114860939934234693262360653),(276,9371509005925307088956),(282,13577312604388730871825),(283,2535568626940742411793932019531796),(284,8322211925),(291,1139536064412590180),(295,9003038045797384093828),(301,206716307120229),(302,8120885333),(308,38388006958735794878496812),(309,9335174022963675185252),(318,4686036004055584063548),(336,38388006895683750760792096),(339,1433759),(344,1139497575264215070),(348,16711950460),(354,123709353599129),(376,12987079838376621506589),(406,1245305),(458,4686036006804832895036),(479,1878068121400131634),(532,222109872152620),(564,131956697178221),(565,1535796199658586172),(569,2400525),(580,3547421),(587,3350823),(610,3318097),(620,3481969),(624,1711437685778513980),(636,3514721),(640,3449189),(759,3416445),(761,37783433354953239219109920),(765,3383679),(768,4686035995259021262879),(781,140204444647665),(804,3320765255823988736044),(805,1458311),(811,1556615),(813,1720444884227964990),(824,3383655),(835,3449175),(839,38388006841633956014825492),(883,29319919527919614859411478),(886,4686036011203080994878),(888,1080980467325198420),(897,11946737727),(903,16912711741),(925,14899929159),(936,12752142511),(948,16980582641),(965,1603343596999450660),(976,16712081633),(978,17114833145),(984,38388006945224996063715360),(985,38388006954232195318456352),(997,1126034062563754162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2715632,get4 s2715632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2715632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x16ec029c0a10155 0x16cc11c80030ade 0x131400a4003804e 0x13e4111842904d2) (w 0x7cc1cc85ef0292 0x1bb409f85270a5e 0xbd41b0833b07d2 0x93a00ac08b07ee)) (q (w 0x27404a81730092 0x1b41df40678096 0x11c279839b06fe 0x1ecc3d882a10dce) (w 0xa0c166809701a2 0xbd419d80670b76 0xa42e9856f07ee 0x9c00180150096))) (q (q (w 0x49c02d80368007 0x2cc0014015824a 0xde3b485b28007 0x5602680150355) (w 0xfc00180370bb6 0xc01382a5002e 0x102c0398184802f 0x1094001803b002e)) (q (w 0x3e007856e8007 0x9c00780530b65 0x174c12385d4802f 0x1a1c01240378096) (w 0x7432d81230a96 0x7cc1078128803b 0xb040408157003a 0x5a41788327092e)))) (q (q (q (w 0x64c00284f10a2e 0xa417a835f0722 0x3403c8581015e 0xe9422880170122) (w 0xa9401b84250006 0x3ac2dd4005804e 0x9c17a8239000a 0x3ac2e940058006)) (q (w 0x1922006c04b05ea 0x5440dc822303b2 0x17ec27c815f0082 0x4e4376813f0bde) (w 0xd9429385250a5e 0xdd41fb82f504b6 0x17cc04a8088802f 0x5c2b7804f0052))) (q (q (w 0x9c17a800d06ea 0xa3c00283f70006 0x12c0db85d2801b 0x71c381827c803b) (w 0x1bc01681250046 0x5c110804d0b02 0xbd4006801d06ea 0x141fb8003004e)) (q (w 0x5842db400d8092 0x4fa00bc04b0ba6 0xbd41b2800b0de2 0xa43d8400b874a) (w 0x5c1ba800b0b76 0x9c002800d05ea 0x5404340058006 0xc00283a5084a))))) (q (q (q (q (w 0x2c01a80268017 0x113c03a80048017 0xc1d2800b0816 0x1fa001c5ab084a) (w 0x1602680490066 0x20c0498153032d 0x114212805d00fe 0x170419680030896)) (q (w 0x2e02585d10baa 0xc005806b0ba5 0x12c2ea80450ba2 0xa9413580368017) (w 0x12c00185d50016 0x363d085d28017 0x16411482d70afd 0x40178107038e))) (q (q (w 0x4c2db805d0042 0x1e842e9804b084a 0x2c2e880030ad6 0x340db804b0b82) (w 0x4e02585d10006 0x5616086010b21 0x15fc05280b503b6 0x2c2b5809d058a)) (q (w 0x4c001825d0b6e 0x174400681b70096 0x10a005c04b0006 0x1f2a006c0f900ee) (w 0x1c4004828d0032 0x1140268001015e 0x2dc2b140018096 0x2840004009884a)))) (q (q (q (w 0x2cc00440018b66 0xc006832c8013 0x19c439d83588027 0x48427085370676) (w 0x6ac2c082d703b6 0x85c00f80010b76 0x241878013009a 0x1e842d480030016)) (q (w 0xd8400540098006 0x3405b40098012 0x1e8400485b08017 0x262004c5af0006) (w 0x16c0fd80230cae 0x1342d98069015e 0x192c04f400d854e 0x7ec053801b0056))) (q (q (w 0x109400240138042 0x2412e85a6800b 0x5e00280030022 0x18401e80130b25) (w 0x6dc2dd82390506 0x2400280170136 0x16bc00187a1009a 0x10940058562800b)) (q (w 0xe52004c5a90006 0x2e002814d0426 0x174a000c0010b51 0x12c0db807d0016) (w 0x5e10780648027 0x1a3c28485490235 0x15fc0ed805f0152 0x6602580050b6e)))))) (q (q (q (q (w 0x1410982090299 0x1400b800a8037 0x18c00c800b8036 0xec1f8835d0172) (w 0x1702009c4250026 0x2400080130016 0xc1407540018096 0x16cc007800d0562)) (q (w 0x41f3800504ba 0x540524005836e 0x16dc02480bb01b6 0xc002800104ba) (w 0x2c025804d065a 0xa000c5b1000a 0x16b400580010572 0x27404640018096))) (q (q (w 0x16d2001c0490ac6 0xe0008003000e 0x1602682010ea1 0xe2d881b70005) (w 0x12c2d6808f0b5d 0x600085b4800f 0xec000861b0b5d 0x2c402840098006)) (q (w 0x16002800300b2 0xc2005c46b0109 0x8d40a5803908e6 0x140426c80c30f16) (w 0x14fc10c821b0912 0x105411b85430a7a 0x15e4387835f00aa 0x16cc2d6800708d2)))) (q (q (w 0x43d2800503ba 0x241d280bd051e 0xa402680030076 0x2c2d440078096) (w 0x15e4387805705ae 0x2f42d5801108d2 0x16cc002803b0c36 0xc1f380010f4a)) (w 0x4b000e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h58 h59 h64 h75 h81 h91 h96 h100 h108 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2715632 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z1597 91),(R u121 Z3132 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z500,Z2064,Z3445,Z500⟩,⟨Z818,Z2399,Z3778,Z818⟩,⟨(R Z1232 u96 96),(R Z2778 u53 53),Z3958,(R Z1232 u96 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1755,Z3209,(R u1 Z103 1)⟩,⟨(R (R Z612 u75 75) u92 92),(R Z2167 u108 108),Z3557,(R (R Z612 u75 75) u92 92)⟩,⟨Z936,Z2434,Z3835,Z936⟩,⟨(R Z1337 u92 92),Z2842,Z4047,(R Z1337 u92 92)⟩⟩,⟨⟨Z400,(R u37 Z1907 37),Z3295,Z400⟩,⟨Z694,Z2329,Z3645,Z694⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2547,Z3878,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1481 85),(R u121 Z2931 121),Z4125,(R u85 Z1481 85)⟩⟩,⟨⟨Z475,(R u101 Z1995 101),Z3325,Z475⟩,⟨Z786,Z2366,Z3716,Z786⟩,⟨(R u85 Z1157 85),(R u51 Z2649 51),Z3923,(R u85 Z1157 85)⟩,⟨Z1532,(R u121 Z2980 121),Z4167,Z1532⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 (R u28 Z1607 28) 32),(R u121 Z3144 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z505,(R u121 Z2100 121),Z3458,Z505⟩,⟨Z883,Z2411,Z3786,Z883⟩,⟨(R u121 Z1268 121),Z2799,(R (R Z3969 u36 36) u100 100),(R u121 Z1268 121)⟩⟩,⟨⟨(R u84 Z173 84),Z1765,(R (R Z3233 u59 59) u64 64),(R u84 Z173 84)⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z2191 u44 44) u59 59),Z3570,(R (R Z617 u92 92) u108 108)⟩,⟨(R u84 Z1018 84),(R Z2459 u64 64),Z3860,(R u84 Z1018 84)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2875,(R (R Z4104 u36 36) u100 100),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z1913 37),Z3302,(R u1 Z411 1)⟩,⟨Z747,Z2335,Z3665,Z747⟩,⟨(R u21 Z1081 21),(R Z2563 u58 58),Z3882,(R u21 Z1081 21)⟩,⟨(R u32 Z1501 32),(R u121 Z2939 121),Z4133,(R u32 Z1501 32)⟩⟩,⟨⟨Z479,Z2009,Z3333,Z479⟩,⟨(R u32 Z793 32),Z2374,Z3724,(R u32 Z793 32)⟩,⟨(R u85 Z1169 85),Z2684,Z3931,(R u85 Z1169 85)⟩,⟨Z1545,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R u28 Z1612 28) 32),(R (R Z3181 u58 58) u64 64),(R u65 Z63 65)⟩,⟨Z521,Z2135,Z3500,Z521⟩,⟨(R u84 Z920 84),Z2416,Z3797,(R u84 Z920 84)⟩,⟨Z1288,(R u51 Z2811 51),Z3973,Z1288⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z3258 u123 123),(R Z270 u5 5)⟩,⟨Z645,(R (R Z2217 u108 108) u123 123),Z3615,Z645⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z2483 u108 108),Z3864,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z2885 u64 64),(R (R Z4111 u36 36) u100 100),(R u32 (R u28 Z1406 28) 32)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1937 101),(R Z3315 u96 96),(R u65 Z441 65)⟩,⟨(R Z773 u75 75),Z2343,Z3689,(R Z773 u75 75)⟩,⟨(R u85 Z1107 85),Z2592,Z3886,(R u85 Z1107 85)⟩,⟨(R u32 Z1511 32),(R (R u121 Z2945 121) u123 123),Z4144,(R u32 Z1511 32)⟩⟩,⟨⟨Z489,Z2031,Z3372,Z489⟩,⟨Z804,Z2385,Z3758,Z804⟩,⟨(R u32 Z1190 32),(R (R Z2694 u100 100) u115 115),Z3938,(R u32 Z1190 32)⟩,⟨Z1553,(R (R (R Z3102 u92 92) u108 108) u123 123),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1729,Z3205,(R u1 Z99 1)⟩,⟨(R Z536 u27 27),(R Z2142 u58 58),Z3519,(R Z536 u27 27)⟩,⟨Z927,Z2425,Z3827,Z927⟩,⟨(R Z1313 u58 58),(R u51 Z2823 51),(R (R Z4038 u36 36) u100 100),(R Z1313 u58 58)⟩⟩,⟨⟨Z331,(R u101 Z1891 101),(R Z3263 u123 123),Z331⟩,⟨(R Z668 u69 69),(R (R Z2222 u75 75) u123 123),Z3632,(R Z668 u69 69)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2487 u108 108),Z3874,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u21 Z1449 21),(R u57 Z2924 57),Z4120,(R u21 Z1449 21)⟩⟩,⟨⟨Z465,(R u37 Z1969 37),Z3319,Z465⟩,⟨(R u32 Z780 32),Z2353,Z3708,(R u32 Z780 32)⟩,⟨(R u21 Z1130 21),(R (R u51 Z2618 51) u59 59),Z3914,(R u21 Z1130 21)⟩,⟨(R u32 Z1515 32),(R u121 Z2976 121),Z4162,(R u32 Z1515 32)⟩⟩,⟨⟨Z496,Z2046,Z3420,Z496⟩,⟨Z810,Z2391,Z3762,Z810⟩,⟨(R u32 Z1202 32),Z2766,(R (R Z3949 u36 36) u100 100),(R u32 Z1202 32)⟩,⟨Z1569,(R u57 Z3111 57),Z1569,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1598 91),(R u121 Z3137 121),(R u65 Z19 65)⟩,⟨Z501,(R u57 Z2067 57),Z3446,Z501⟩,⟨Z821,Z2400,Z3780,Z821⟩,⟨(R u57 Z1242 57),Z2790,Z3959,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1756,Z3210,(R u1 Z104 1)⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R Z2169 u108 108),Z3560,(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2435,Z3854,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R Z1338 u92 92),(R (R Z2855 u115 115) u117 117),Z4048,(R Z1338 u92 92)⟩⟩,⟨⟨Z402,(R u37 Z1908 37),Z3296,Z402⟩,⟨Z697,Z2330,Z3649,Z697⟩,⟨Z1076,Z2551,Z3879,Z1076⟩,⟨(R u85 Z1487 85),(R u121 Z2932 121),Z4130,(R u85 Z1487 85)⟩⟩,⟨⟨Z476,(R u101 Z1996 101),Z3327,Z476⟩,⟨(R u32 Z787 32),Z2367,Z3719,(R u32 Z787 32)⟩,⟨(R u85 Z1166 85),(R u51 Z2652 51),(R (R Z3928 u36 36) u100 100),(R u85 Z1166 85)⟩,⟨Z1533,(R u121 Z2981 121),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1608 32),Z3158,(R u1 Z43 1)⟩,⟨Z506,(R u121 Z2102 121),Z3460,Z506⟩,⟨Z901,Z2413,Z3787,Z901⟩,⟨(R u121 Z1271 121),(R Z2802 u117 117),Z3970,(R u121 Z1271 121)⟩⟩,⟨⟨(R u84 Z175 84),(R u51 Z1782 51),(R (R Z3234 u59 59) u64 64),(R u84 Z175 84)⟩,⟨Z622,(R (R Z2193 u44 44) u59 59),Z3591,Z622⟩,⟨(R u84 Z1019 84),(R (R Z2460 u44 44) u64 64),Z3861,(R u84 Z1019 84)⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R Z2880 u64 64),(R (R Z4105 u36 36) u100 100),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 Z1933 101),Z3304,(R u1 Z414 1)⟩,⟨Z748,Z2340,Z3666,Z748⟩,⟨(R u21 Z1082 21),(R Z2565 u58 58),Z3883,(R u21 Z1082 21)⟩,⟨(R u32 Z1504 32),(R u121 Z2941 121),Z4138,(R u32 Z1504 32)⟩⟩,⟨⟨Z480,Z2011,Z3337,Z480⟩,⟨(R u32 Z794 32),Z2380,Z3742,(R u32 Z794 32)⟩,⟨(R u85 Z1170 85),(R u84 Z2686 84),Z3932,(R u85 Z1170 85)⟩,⟨Z1546,(R (R Z3099 u108 108) u123 123),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u32 (R u28 Z1617 28) 32),(R Z3183 u58 58),(R u65 Z69 65)⟩,⟨Z525,(R (R Z2138 u44 44) u58 58),Z3501,Z525⟩,⟨(R u84 Z923 84),Z2418,Z3816,(R u84 Z923 84)⟩,⟨(R u28 Z1290 28),(R u51 Z2812 51),Z3978,(R u28 Z1290 28)⟩⟩,⟨⟨Z287,(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z3259 u123 123),Z287⟩,⟨Z648,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3618,Z648⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2484 u108 108),Z3866,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z2897,(R (R Z4112 u36 36) u100 100),(R u32 (R u28 Z1407 28) 32)⟩⟩,⟨⟨(R Z455 u75 75),(R u37 Z1959 37),(R Z3316 u96 96),(R Z455 u75 75)⟩,⟨(R Z775 u75 75),Z2345,Z3690,(R Z775 u75 75)⟩,⟨(R u85 Z1111 85),(R u51 Z2601 51),Z3895,(R u85 Z1111 85)⟩,⟨(R u32 Z1512 32),(R u121 Z2973 121),Z4145,(R u32 Z1512 32)⟩⟩,⟨⟨Z491,(R Z2033 u36 36),Z3375,Z491⟩,⟨Z805,Z2387,Z3759,Z805⟩,⟨(R u32 Z1191 32),Z2753,Z3939,(R u32 Z1191 32)⟩,⟨(R u32 Z1557 32),(R (R (R Z3103 u92 92) u108 108) u123 123),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1732,Z3206,(R u1 Z100 1)⟩,⟨Z565,(R Z2164 u108 108),Z3521,Z565⟩,⟨Z928,Z2427,Z3829,Z928⟩,⟨Z1331,(R u51 Z2824 51),Z4039,Z1331⟩⟩,⟨⟨Z333,(R u101 Z1895 101),Z3291,Z333⟩,⟨(R Z669 u69 69),(R u37 Z2278 37),Z3635,(R Z669 u69 69)⟩,⟨(R u85 Z1060 85),(R u57 (R u51 Z2490 51) 57),Z3875,(R u85 Z1060 85)⟩,⟨(R u21 Z1458 21),(R u57 Z2925 57),Z4121,(R u21 Z1458 21)⟩⟩,⟨⟨Z466,(R u37 Z1970 37),Z3321,Z466⟩,⟨(R u32 Z783 32),Z2354,Z3710,(R u32 Z783 32)⟩,⟨(R u21 Z1133 21),(R (R u51 Z2619 51) u59 59),Z3915,(R u21 Z1133 21)⟩,⟨(R u32 Z1516 32),(R u121 Z2977 121),Z4163,(R u32 Z1516 32)⟩⟩,⟨⟨Z497,Z2051,Z3424,Z497⟩,⟨Z812,Z2392,Z3763,Z812⟩,⟨(R u84 Z1215 84),Z2767,Z3950,(R u84 Z1215 84)⟩,⟨(R u91 Z1591 91),(R u57 Z3112 57),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1599,(R u121 Z3138 121),(R u65 Z21 65)⟩,⟨Z502,(R u121 Z2093 121),Z3447,Z502⟩,⟨(R Z824 u96 96),Z2401,Z3782,(R Z824 u96 96)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2793,Z3960,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z118 65),Z1757,Z3211,(R u65 Z118 65)⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z2170,Z3564,(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨(R u91 (R u84 Z967 84) 91),(R (R Z2456 u44 44) u64 64),Z3858,(R u91 (R u84 Z967 84) 91)⟩,⟨(R Z1340 u92 92),Z2859,Z4049,(R Z1340 u92 92)⟩⟩,⟨⟨Z406,(R u37 Z1910 37),Z3298,Z406⟩,⟨Z698,Z2332,Z3661,Z698⟩,⟨(R u21 Z1077 21),Z2560,Z3880,(R u21 Z1077 21)⟩,⟨(R u85 Z1488 85),(R u121 Z2933 121),Z4131,(R u85 Z1488 85)⟩⟩,⟨⟨Z477,(R u101 Z1998 101),Z3328,Z477⟩,⟨(R u32 Z789 32),Z2369,Z3721,(R u32 Z789 32)⟩,⟨(R u85 Z1167 85),Z2658,Z3929,(R u85 Z1167 85)⟩,⟨Z1543,(R u121 Z2982 121),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1609 32),(R (R Z3179 u58 58) u64 64),(R u1 Z44 1)⟩,⟨Z516,(R u121 Z2106 121),Z3467,Z516⟩,⟨Z903,Z2414,Z3789,Z903⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2803 u117 117),Z3971,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u84 Z181 84),(R u51 Z1785 51),(R (R Z3236 u59 59) u64 64),(R u84 Z181 84)⟩,⟨Z630,(R (R Z2194 u44 44) u59 59),Z3613,Z630⟩,⟨(R u84 Z1025 84),(R (R Z2461 u44 44) u64 64),Z3862,(R u84 Z1025 84)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R Z2881 u64 64),(R (R Z4106 u36 36) u100 100),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1934 101),Z3307,(R u1 Z420 1)⟩,⟨Z749,Z2341,Z3668,Z749⟩,⟨(R u21 Z1085 21),Z2589,Z3884,(R u21 Z1085 21)⟩,⟨Z1507,(R u121 Z2943 121),Z4139,Z1507⟩⟩,⟨⟨Z486,Z2019,Z3339,Z486⟩,⟨(R u32 Z796 32),Z2382,Z3746,(R u32 Z796 32)⟩,⟨(R u85 Z1171 85),(R u84 Z2688 84),Z3936,(R u85 Z1171 85)⟩,⟨(R Z1547 u96 96),(R (R Z3100 u92 92) u123 123),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u32 Z1630 32) u64 64),(R (R Z3184 u58 58) u64 64),(R u65 Z70 65)⟩,⟨Z530,(R (R Z2140 u44 44) u58 58),Z3505,Z530⟩,⟨(R u84 Z924 84),Z2420,Z3823,(R u84 Z924 84)⟩,⟨(R u28 Z1300 28),Z2814,Z3979,(R u28 Z1300 28)⟩⟩,⟨⟨(R Z298 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3260 u123 123),(R Z298 u69 69)⟩,⟨Z650,(R (R (R Z2220 u75 75) u108 108) u123 123),Z3619,Z650⟩,⟨(R (R u84 Z1040 84) u92 92),Z2485,Z3868,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u28 Z1410 28),Z2909,(R (R Z4113 u36 36) u100 100),(R u28 Z1410 28)⟩⟩,⟨⟨Z459,(R u37 Z1960 37),Z3317,Z459⟩,⟨(R Z776 u75 75),Z2346,Z3694,(R Z776 u75 75)⟩,⟨(R u85 Z1112 85),(R (R u51 Z2615 51) u59 59),(R (R Z3906 u36 36) u100 100),(R u85 Z1112 85)⟩,⟨(R u32 Z1513 32),(R u121 Z2974 121),Z4146,(R u32 Z1513 32)⟩⟩,⟨⟨Z492,(R Z2034 u36 36),Z3385,Z492⟩,⟨Z807,Z2388,Z3760,Z807⟩,⟨(R u32 Z1196 32),Z2764,Z3940,(R u32 Z1196 32)⟩,⟨(R u32 Z1562 32),Z3105,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1734 u33 33) u36 36),Z3207,(R u1 Z101 1)⟩,⟨Z566,(R Z2165 u108 108),Z3524,Z566⟩,⟨Z929,Z2428,Z3830,Z929⟩,⟨(R Z1335 u92 92),Z2840,Z4040,(R Z1335 u92 92)⟩⟩,⟨⟨(R Z349 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3292,(R Z349 u69 69)⟩,⟨Z671,(R u101 Z2313 101),Z3641,Z671⟩,⟨(R u85 Z1062 85),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3876,(R u85 Z1062 85)⟩,⟨Z1470,(R u57 Z2926 57),Z4122,Z1470⟩⟩,⟨⟨Z469,(R u37 Z1972 37),Z3322,Z469⟩,⟨Z784,Z2358,Z3712,Z784⟩,⟨(R u21 Z1142 21),Z2647,Z3918,(R u21 Z1142 21)⟩,⟨Z1518,(R u121 Z2978 121),Z4165,Z1518⟩⟩,⟨⟨Z498,Z2052,Z3425,Z498⟩,⟨Z814,Z2394,Z3764,Z814⟩,⟨(R u84 Z1220 84),Z2770,Z3952,(R u84 Z1220 84)⟩,⟨(R u91 Z1592 91),(R u57 Z3117 57),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1603 u96 96),(R u121 Z3143 121),(R u65 Z25 65)⟩,⟨Z504,(R u121 Z2096 121),Z3449,Z504⟩,⟨(R Z827 u96 96),Z2409,Z3784,(R Z827 u96 96)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2794,Z3964,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1761 u97 97) u100 100),(R (R Z3232 u59 59) u64 64),(R u65 Z130 65)⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z2188,Z3569,(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨(R u91 (R u84 Z970 84) 91),(R (R Z2458 u44 44) u64 64),Z3859,(R u91 (R u84 Z970 84) 91)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2869,(R (R Z4103 u36 36) u100 100),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1911 37),Z3301,(R u1 Z408 1)⟩,⟨Z709,Z2333,Z3663,Z709⟩,⟨(R u21 Z1080 21),(R Z2562 u58 58),Z3881,(R u21 Z1080 21)⟩,⟨Z1500,(R u121 Z2934 121),Z4132,Z1500⟩⟩,⟨⟨Z478,(R u101 Z2000 101),Z3331,Z478⟩,⟨(R u32 Z791 32),Z2372,Z3722,(R u32 Z791 32)⟩,⟨(R u85 Z1168 85),(R (R Z2673 u20 20) u36 36),Z3930,(R u85 Z1168 85)⟩,⟨Z1544,Z3052,Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 (R u28 Z1611 28) 32),(R (R Z3180 u58 58) u64 64),(R u1 Z45 1)⟩,⟨Z519,Z2117,Z3491,Z519⟩,⟨(R (R Z904 u17 17) u20 20),Z2415,Z3791,(R (R Z904 u17 17) u20 20)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2806,Z3972,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1787 u33 33) u36 36),Z3247,(R u84 Z184 84)⟩,⟨(R Z643 u5 5),(R (R Z2195 u44 44) u59 59),Z3614,(R Z643 u5 5)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z2482 u108 108),Z3863,(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2884 u64 64),(R (R Z4110 u36 36) u100 100),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1936 101),(R Z3314 u96 96),(R u65 Z437 65)⟩,⟨Z760,Z2342,Z3670,Z760⟩,⟨(R u85 Z1104 85),Z2591,Z3885,(R u85 Z1104 85)⟩,⟨Z1510,(R u121 Z2944 121),Z4140,Z1510⟩⟩,⟨⟨Z488,Z2025,Z3341,Z488⟩,⟨(R u32 Z797 32),Z2383,Z3756,(R u32 Z797 32)⟩,⟨Z1182,(R u84 Z2691 84),Z3937,Z1182⟩,⟨(R Z1550 u96 96),(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨Z87,Z1712,Z3204,Z87⟩,⟨(R Z533 u27 27),(R (R Z2141 u44 44) u58 58),Z3506,(R Z533 u27 27)⟩,⟨Z926,Z2424,Z3826,Z926⟩,⟨(R u28 Z1302 28),Z2815,Z3980,(R u28 Z1302 28)⟩⟩,⟨⟨(R Z323 u5 5),(R u101 Z1889 101),(R Z3262 u123 123),(R Z323 u5 5)⟩,⟨(R Z665 u69 69),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3620,(R Z665 u69 69)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z2486 u108 108),Z3873,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R u57 Z2923 57),Z4116,(R u32 (R u28 Z1413 28) 32)⟩⟩,⟨⟨Z463,(R u37 Z1961 37),Z3318,Z463⟩,⟨Z777,Z2348,Z3707,Z777⟩,⟨Z1129,(R (R u51 Z2616 51) u59 59),Z3910,Z1129⟩,⟨(R u32 Z1514 32),(R u121 Z2975 121),Z4147,(R u32 Z1514 32)⟩⟩,⟨⟨Z495,Z2045,Z3412,Z495⟩,⟨Z808,Z2389,Z3761,Z808⟩,⟨(R u32 Z1197 32),Z2765,Z3944,(R u32 Z1197 32)⟩,⟨(R u32 Z1563 32),(R u57 Z3106 57),(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1735 u33 33) u36 36),Z3208,(R u1 Z102 1)⟩,⟨Z602,(R Z2166 u108 108),Z3525,Z602⟩,⟨(R Z934 u81 81),Z2432,Z3833,(R Z934 u81 81)⟩,⟨(R Z1336 u92 92),Z2841,Z4041,(R Z1336 u92 92)⟩⟩,⟨⟨Z363,(R u37 Z1906 37),Z3293,Z363⟩,⟨Z678,Z2325,Z3642,Z678⟩,⟨(R u85 Z1066 85),Z2541,Z3877,(R u85 Z1066 85)⟩,⟨(R u85 Z1475 85),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4123,(R u85 Z1475 85)⟩⟩,⟨⟨Z472,(R u101 Z1986 101),Z3323,Z472⟩,⟨(R u32 Z785 32),Z2361,Z3713,(R u32 Z785 32)⟩,⟨(R u21 Z1144 21),(R u51 Z2648 51),Z3919,(R u21 Z1144 21)⟩,⟨Z1519,(R u121 Z2979 121),Z4166,Z1519⟩⟩,⟨⟨Z499,(R Z2060 u100 100),Z3427,Z499⟩,⟨Z816,Z2395,Z3776,Z816⟩,⟨(R u84 Z1221 84),Z2771,Z3953,(R u84 Z1221 84)⟩,⟨(R u91 Z1596 91),(R u57 Z3118 57),(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
