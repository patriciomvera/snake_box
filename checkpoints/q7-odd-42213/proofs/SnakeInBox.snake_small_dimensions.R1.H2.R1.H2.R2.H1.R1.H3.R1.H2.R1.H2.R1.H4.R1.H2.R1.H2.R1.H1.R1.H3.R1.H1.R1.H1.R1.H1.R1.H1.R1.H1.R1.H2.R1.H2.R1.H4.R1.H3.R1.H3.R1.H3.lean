import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2724971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597560) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 15503909063) (lf 2023651)) (node (lf 11342585993) (lf 128655344124076) (lf 14027448463) (lf 3211559)) (node (lf 10268876933) (lf 1482805) (lf 9224371956933029675162) (lf 3211615)) (node (lf 33537319477269) (lf 68723570810925) (lf 9076870067985174806694) (lf 10470015004))) (node (node (node (lf 2483200005) (lf 1925216) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 127557309087880) (lf 16846119099)) (node (lf 9731956871) (lf 3288719399) (lf 1712273) (lf 3326257)) (node (lf 10256777044238822162438) (lf 34638307680279) (lf 53332690001999) (lf 3187075)) (node (lf 10403111055) (lf 1432213954964701238) (lf 1925227) (lf 100066832859176))) (node (node (node (lf 2617434119) (lf 1925240) (lf 2617434119) (lf 2617434119)) (lf 22542605918217) (lf 1794243) (lf 3187075)) (node (lf 1543675923) (lf 16040583343) (lf 120960373522580) (lf 3350935)) (node (lf 118209782145159) (lf 12416639157) (lf 436899747296051232) (lf 9664692240)) (node (lf 10805813393) (lf 1548449) (lf 15906676909) (lf 12080382004))) (node (node (lf 13745036271621) (lf 8560081976655523119240) (lf 14832738445) (lf 3178773)) (node (lf 29139004465171) (lf 11879653521) (lf 53332287348761) (lf 3293515)) (node (lf 828750302635278472) (lf 4228341811) (lf 1062975421309026468) (lf 10201563160)) (node (lf 29139809902597) (lf 15369609413) (lf 1076488969238724782) (lf 12214796342)))) (node (node (node (node (lf 286739) (lf 1597566) (lf 286739) (lf 286739)) (lf 1026919682362613892) (lf 127008023044231) (lf 1859763)) (node (lf 9887797121271134814221) (lf 7315267629) (lf 14966972559) (lf 3326247)) (node (lf 12147990677) (lf 29140413874196) (lf 68725987057741) (lf 3228003)) (node (lf 3394345040695296950284) (lf 11658900734477227884572) (lf 66527500754985) (lf 548899))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 745549) (lf 68726792364093)) (node (lf 13892968591) (lf 4228243495) (lf 6107586579) (lf 3277107)) (node (lf 10268893319) (lf 34088551858198) (lf 69825364418639) (lf 85771570872336)) (node (lf 999903581619568790) (lf 1564859) (lf 1007723) (lf 11275075624))) (node (node (node (lf 10134560903) (lf 1925246) (lf 10134560903) (lf 10134560903)) (lf 468400752277372964) (lf 5436448837) (lf 3260675)) (node (lf 3025491222364862709779) (lf 26941055115281) (lf 52232641372183) (lf 3260741)) (node (lf 18143619768329) (lf 12416639129) (lf 15504023779) (lf 92369177608216)) (node (lf 1319057) (lf 1597507) (lf 1957999) (lf 15772057652))) (node (node (lf 9740061023700435124228) (lf 368675) (lf 5436465223) (lf 3211543)) (node (lf 29139004465157) (lf 3691421747) (lf 6376104027) (lf 3244369)) (node (lf 1270064576834273307) (lf 12685107379) (lf 57731273252903) (lf 98966515908636)) (node (lf 55528894275589) (lf 15369609413) (lf 15906513073) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 14362173526) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 13356277897) (lf 16577781943)) (node (lf 112710479126669) (lf 11879686309) (lf 53331750395921) (lf 3260715)) (node (lf 30238247673875) (lf 103915996881045) (lf 12839366271999406604316) (lf 3342701)) (node (lf 88521223348365) (lf 12685058221) (lf 128108608659625) (lf 15301640227))) (node (node (node (lf 13221666949) (lf 15301836900) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 12175328519692063703106) (lf 563017030879117372)) (node (lf 2951695233922430500872) (lf 7449600047) (lf 1728659) (lf 3277117)) (node (lf 118207768879239) (lf 105015642742935) (lf 14967038159) (lf 100065222246416)) (node (lf 1318945) (lf 12819325111) (lf 2056427) (lf 15771959336))) (node (node (lf 13355835527) (lf 97318121824421) (lf 7315497029) (lf 3350935)) (node (lf 10403111059) (lf 11879702697) (lf 423386749323493398) (lf 3211591)) (node (lf 396330512580509704) (lf 101716973658265) (lf 59930162520101) (lf 13087473688)) (node (lf 303139) (lf 811075) (lf 13503584176538450182222) (lf 12214362166))) (node (node (lf 11342520455) (lf 876591) (lf 7449731143) (lf 3195163)) (node (lf 99516071190675) (lf 3691405331) (lf 4501428942933745877018) (lf 3227987)) (node (lf 14698127515) (lf 12550824091) (lf 495453140528414758) (lf 117658213859356)) (node (lf 95119098552453) (lf 56630687948871) (lf 1007715) (lf 15302418532)))) (node (node (node (node (lf 1089541) (lf 14362329174) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 127557309087940) (lf 8389615675)) (node (lf 1171471) (lf 15906218149) (lf 14027448465) (lf 3211569)) (node (lf 47832447000599) (lf 846776247694688404) (lf 121510666272924) (lf 3285391)) (node (lf 8117288054694580748428) (lf 1564735) (lf 1908965) (lf 983075))) (node (node (node (lf 2617319431) (lf 15436021862) (lf 2617319431) (lf 2617319431)) (lf 1035923583082487942) (lf 1925325) (lf 69827176546366)) (node (lf 7674638256168252850316) (lf 12819226791) (lf 14832672917) (lf 3244351)) (node (lf 118209782145171) (lf 9076653869361651925142) (lf 53332555735073) (lf 125353990062096)) (node (lf 53328528744465) (lf 1564849) (lf 68726792233005) (lf 100067638165556))) (node (node (lf 7305658333200028598407) (lf 101716168319113) (lf 14832771277) (lf 3195149)) (node (lf 7748434236364146507923) (lf 11879686313) (lf 1108003719927611542) (lf 3162443)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 486445941139210276) (lf 126454038577176)) (node (lf 1351717) (lf 1859779) (lf 16040911055) (lf 125356540198966))) (node (node (lf 10268778629) (lf 1532077) (lf 4058707078566841466894) (lf 3178789)) (node (lf 12147925139) (lf 12148170899) (lf 14832853147) (lf 3195229)) (node (lf 14698373275) (lf 33539064504349) (lf 9076870068535266394278) (lf 10469859356)) (node (lf 125905424130181) (lf 12027736550504384708614) (lf 811059) (lf 1925187))))) (node (node (node (node (node (lf 155653) (lf 1015875) (lf 155653) (lf 155653)) (lf 810742502202318980) (lf 14430036103) (lf 2023635)) (node (lf 11342651529) (lf 3288703013) (lf 14966972615) (lf 3227943)) (node (lf 12147957909) (lf 33538661720085) (lf 1810525) (lf 3244383)) (node (lf 51129505521685) (lf 68723570810909) (lf 1908841) (lf 11274616867))) (node (node (node (lf 4630683653) (lf 983136) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 127557309071496) (lf 138004414546106)) (node (lf 11745239183) (lf 4228259887) (lf 1728595) (lf 3162419)) (node (lf 10268893331) (lf 30239992635415) (lf 69825498701911) (lf 3195259)) (node (lf 14966513807) (lf 1432213954964701230) (lf 893035) (lf 11274838056))) (node (node (node (lf 4764917767) (lf 1015915) (lf 4764917767) (lf 4764917767)) (lf 26940786663433) (lf 1925339) (lf 3195139)) (node (lf 5570207763) (lf 8781505959783715618958) (lf 14765555860) (lf 3178821)) (node (lf 1253401) (lf 101717107974313) (lf 1859683) (lf 9664708624)) (node (lf 1319069) (lf 1515697) (lf 15906480301) (lf 125356405981236))) (node (node (lf 22541666164741) (lf 8560118005452542083208) (lf 15906480269) (lf 3195157)) (node (lf 15944596496389) (lf 1450153) (lf 66526426882073) (lf 3342667)) (node (lf 828750302635262088) (lf 4228341787) (lf 1062977070777794724) (lf 10201579544)) (node (lf 55528894308389) (lf 1876165) (lf 16040960209) (lf 12214829110)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362083414) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1026919682631049348) (lf 8486466157489704943750) (lf 1728691)) (node (lf 9887797121271134789636) (lf 4094009381) (lf 8781650092566125265038) (lf 3162411)) (node (lf 12147925125) (lf 270245118056103956) (lf 53332555702301) (lf 3178861)) (node (lf 3394471143134332141580) (lf 12685107381) (lf 66527500738601) (lf 1597475))) (node (node (node (lf 13221568645) (lf 15301697636) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 647235) (lf 68727664902236)) (node (lf 927837190414786694) (lf 3154436111) (lf 12470404365078690807826) (lf 3178813)) (node (lf 12282175639) (lf 30239925518358) (lf 12913153249393756520526) (lf 9663963152)) (node (lf 999903581619568782) (lf 12819292335) (lf 1941739) (lf 125355600674856))) (node (node (node (lf 11208302727) (lf 1015928) (lf 11208302727) (lf 11208302727)) (lf 468396903785332744) (lf 6241787981) (lf 3293443)) (node (lf 10134659219) (lf 1369121227842879528) (lf 423386749323591750) (lf 3293509)) (node (lf 18143619751945) (lf 101717107875993) (lf 1053968771944571074) (lf 98966247473176)) (node (lf 10805813401) (lf 565315) (lf 69826438291535) (lf 12080578612))) (node (node (lf 9731907719) (lf 483373) (lf 6376005711) (lf 3277079)) (node (lf 10182728842672787832836) (lf 3959857203) (lf 6241869907) (lf 3293521)) (node (lf 1270064576834265106) (lf 12685107355) (lf 56631493189671) (lf 100066027552796)) (node (lf 88253503491431971867082756) (lf 13758931077) (lf 1908945) (lf 786499)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 30239321546759) (lf 15638077639) (lf 16577650871)) (node (lf 95118293049477) (lf 12685025453) (lf 1513254010252525584) (lf 3309867)) (node (lf 47830433718291) (lf 846777897163571364) (lf 12839492372788972978204) (lf 3162479)) (node (lf 103914386137229) (lf 12685058205) (lf 1908967) (lf 15435874339))) (node (node (node (lf 13221798021) (lf 15301853284) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 1695949) (lf 68726725247036)) (node (lf 6493974569610265067656) (lf 4058562945784431820814) (lf 14698602707) (lf 3309885)) (node (lf 118209782161559) (lf 135801968320663) (lf 122610177982670) (lf 13087408144)) (node (lf 18143888220177) (lf 12819292335) (lf 1941613) (lf 11275272232))) (node (node (lf 11208417415) (lf 92919941079177) (lf 7315628109) (lf 3178761)) (node (lf 12013723795) (lf 11879702673) (lf 1108007568553951430) (lf 3227975)) (node (lf 396334361072549896) (lf 12416524441) (lf 486445941139456068) (lf 117657945423896)) (node (lf 319523) (lf 1614019) (lf 13503584176538450182190) (lf 13087719478))) (node (node (lf 84122371432581) (lf 876603) (lf 5302181903) (lf 3244315)) (node (lf 10268876947) (lf 92484965266054652776169490) (lf 14967087323) (lf 3277139)) (node (lf 120407060603027) (lf 16845856923) (lf 468430992672604198) (lf 10469769244)) (node (lf 125905692598437) (lf 56630687883271) (lf 1007699) (lf 15435874371)))) (node (node (node (node (lf 1409359877) (lf 15301640288) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 114362498449544) (lf 8523833435)) (node (lf 1215997189231337478) (lf 15906349229) (lf 1712333) (lf 3244337)) (node (lf 47832446984211) (lf 846777897163456660) (lf 1826911) (lf 3309935)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 15638241449) (lf 1015843))) (node (node (node (lf 4764803079) (lf 15436054630) (lf 4764803079) (lf 4764803079)) (lf 1035927981531652230) (lf 1695939) (lf 69827176415294)) (node (lf 7674638256168252850312) (lf 11745419407) (lf 14765670596) (lf 3277119)) (node (lf 12282159239) (lf 9076626847213796245654) (lf 436900847076180048) (lf 126453501706256)) (node (lf 1297054836503805968) (lf 1548473) (lf 13429720636300764741676) (lf 12080144436))) (node (node (lf 1122313) (lf 128104447385737) (lf 15906513101) (lf 3260685)) (node (lf 1220629) (lf 11879686289) (lf 1108007568553853078) (lf 3195211)) (node (lf 720660063086346376) (lf 4094124083) (lf 1062977070778040516) (lf 10201423896)) (node (lf 29140078370853) (lf 1613893) (lf 16040911023) (lf 126456051843126))) (node (node (lf 11342520453) (lf 1925293) (lf 14027448519) (lf 3227941)) (node (lf 86321931657349) (lf 12550856883) (lf 16846151899) (lf 3277149)) (node (lf 981886983818403986) (lf 68723570860085) (lf 8781695141208057757862) (lf 15771861020)) (node (lf 99517413499013) (lf 14430101703) (lf 679987) (lf 1597547))))) (node (node (node (node (node (lf 286725) (lf 1597564) (lf 286725) (lf 286725)) (lf 1026919682631073957) (lf 15503777927) (lf 2023603)) (node (lf 6198790635083801870468) (lf 4094042157) (lf 16040714439) (lf 3260711)) (node (lf 99516339626117) (lf 32988906012708) (lf 68725987057755) (lf 3293535)) (node (lf 33537050976269) (lf 68723570745373) (lf 66527500755045) (lf 12080021539))) (node (node (node (lf 2508919334607006007301) (lf 1015904) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 96218610196615) (lf 647245) (lf 68727732019293)) (node (lf 13892722831) (lf 3288719375) (lf 6107619411) (lf 3195187)) (node (lf 100615582834835) (lf 34638307581975) (lf 69825498701903) (lf 3219847)) (node (lf 855771900466610318) (lf 1432213954964668462) (lf 909419) (lf 13087604776))) (node (node (node (lf 4765048839) (lf 1925244) (lf 4765048839) (lf 4765048839)) (lf 26940786647049) (lf 1053962173398220994) (lf 3227907)) (node (lf 1812127763) (lf 1450033) (lf 1761367) (lf 3195205)) (node (lf 18143619768341) (lf 101717107974297) (lf 6913040483) (lf 85772107743256)) (node (lf 10805780625) (lf 1515681) (lf 130307497500845) (lf 126455917625396))) (node (node (lf 22541666230281) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 3227925)) (node (lf 29139004497941) (lf 1450129) (lf 66526963769369) (lf 3178833)) (node (lf 1270046982634954770) (lf 8254906427) (lf 1892455) (lf 10469269532)) (node (lf 55528088969221) (lf 1613957) (lf 1941737) (lf 12214845494)))) (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 14027382981) (lf 1126035161941164210)) (node (lf 86321394720901) (lf 7315234853) (lf 1712209) (lf 3195179)) (node (lf 6641530511650192507012) (lf 32988905898004) (lf 68725987057693) (lf 3195245)) (node (lf 86322065875085) (lf 12685107357) (lf 15638257893) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 745551) (lf 68727664902204)) (node (lf 1771031555610981269512) (lf 7449468967) (lf 1761491) (lf 3195197)) (node (lf 14429659287) (lf 34088551759894) (lf 12913288357382577635406) (lf 92368640737296)) (node (lf 999903581619536014) (lf 1564855) (lf 1958123) (lf 126455112319016))) (node (node (node (lf 13355786375) (lf 1032312) (lf 13355786375) (lf 13355786375)) (lf 468400752277372936) (lf 7315529805) (lf 3318163)) (node (lf 10403094675) (lf 1369121227842879504) (lf 423386749323591702) (lf 3342661)) (node (lf 144128933447761928) (lf 12416622761) (lf 1876069) (lf 100065759117336)) (node (lf 10805813393) (lf 581699) (lf 69826438291503) (lf 12080611380))) (node (node (lf 92919001325703) (lf 385059) (lf 7449747535) (lf 3293463)) (node (lf 10182836931262867980292) (lf 3557187603) (lf 6376087635) (lf 3162451)) (node (lf 10537361555) (lf 16845873339) (lf 61029808136231) (lf 10469531676)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 1908913) (lf 1597536)))) (node (node (node (node (lf 1597587) (lf 14362280022) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 14027382921) (lf 8523849851)) (node (lf 112711552966797) (lf 12684992677) (lf 1712335) (lf 3326251)) (node (lf 30238247673863) (lf 846777897163571348) (lf 14832853149) (lf 3211631)) (node (lf 121508719730829) (lf 12684992669) (lf 15638257833) (lf 876579))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 1679555) (lf 69826438225983)) (node (lf 7674566190327676371080) (lf 11879702695) (lf 14430134419) (lf 3162431)) (node (lf 12282159251) (lf 7010591510958326464662) (lf 53332690051153) (lf 117657408552976)) (node (lf 53328528777241) (lf 12819341473) (lf 68726792429645) (lf 11275305000))) (node (node (lf 13355901063) (lf 128104984289447) (lf 6241755149) (lf 3211529)) (node (lf 12013756563) (lf 1450159) (lf 999917328870719638) (lf 3293511)) (node (lf 396334361072533512) (lf 833265998702641304) (lf 486445941139456036) (lf 10201333784)) (node (lf 417827) (lf 1630403) (lf 13503516619794991923246) (lf 117659958689846))) (node (node (lf 9731907717) (lf 10994736881380318609442) (lf 7449862223) (lf 3178785)) (node (lf 99516339626131) (lf 12282405043) (lf 14832853203) (lf 3342675)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 495453140528185382) (lf 125354795368476)) (node (lf 99517145063557) (lf 12027664488512300269574) (lf 1007667) (lf 15436636262)))) (node (node (node (node (lf 2483101701) (lf 15435874400) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 1044949476048404616) (lf 8523833403)) (node (lf 1216014781417381894) (lf 15906218125) (lf 14027432081) (lf 3260721)) (node (lf 47832446984199) (lf 1499191) (lf 53332690034775) (lf 3342703)) (node (lf 8117414157133615890572) (lf 69823216672815) (lf 15638241449) (lf 1032227))) (node (node (node (lf 1543626759) (lf 15436071014) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 1794255) (lf 69826371108926)) (node (lf 7674638256168252833928) (lf 16040452263) (lf 14765670548) (lf 3309887)) (node (lf 14429642887) (lf 9076653869361651826838) (lf 436900847076180000) (lf 15771762704)) (node (lf 1297089471455658000) (lf 12685025441) (lf 13429788191944845393964) (lf 13087703092))) (node (node (lf 13745036271623) (lf 6789194545579406164104) (lf 14832738501) (lf 3162383)) (node (lf 15944596496403) (lf 1450157) (lf 9076798001593970114710) (lf 3244363)) (node (lf 828750302635278484) (lf 4094124059) (lf 1062977070778040484) (lf 15771828248)) (node (lf 24741763391493) (lf 1459208065340948484) (lf 16040714415) (lf 12214689846))) (node (node (lf 92919001391241) (lf 1925295) (lf 14966989007) (lf 3309861)) (node (lf 10537345173) (lf 12282388627) (lf 14967070875) (lf 3342685)) (node (lf 1286173) (lf 68723570860061) (lf 9076843046387410583718) (lf 10469965852)) (node (lf 125906229502117) (lf 15503843527) (lf 67076786634802) (lf 1925315))))) (node (node (node (node (node (lf 286727) (lf 1032259) (lf 286727) (lf 286727)) (lf 1026915284316102788) (lf 118211393151111) (lf 1859795)) (node (lf 9887797121270329483268) (lf 3288702989) (lf 16040845519) (lf 3309863)) (node (lf 10537312389) (lf 32988906012692) (lf 53332555816989) (lf 3318163)) (node (lf 51129237020685) (lf 11658617006051033448476) (lf 57731273498665) (lf 12214255651))) (node (node (node (lf 10000343173) (lf 1032288) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 630851) (lf 68727732019261)) (node (lf 11745222791) (lf 7449485359) (lf 5839151123) (lf 3227955)) (node (lf 118207768879251) (lf 34088551858214) (lf 69825364451415) (lf 83572547584016)) (node (lf 999887088542466190) (lf 12819325111) (lf 876643) (lf 117659019165736))) (node (node (node (lf 9597689991) (lf 1032299) (lf 9597689991) (lf 9597689991)) (lf 216195324652584968) (lf 1679437) (lf 3252619)) (node (lf 5570224147) (lf 26941189333009) (lf 52232641470535) (lf 3227973)) (node (lf 13745439023113) (lf 12416639145) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 1319065) (lf 855787295642878112) (lf 1067481769849749676) (lf 12080472116))) (node (node (lf 9739988966106397196292) (lf 8560118009301034107016) (lf 1695823) (lf 3277077)) (node (lf 29138736029701) (lf 1466419) (lf 1794139) (lf 3211601)) (node (lf 1270064574820999186) (lf 4501284810151336230938) (lf 61029942616135) (lf 92369446043676)) (node (lf 55528894341157) (lf 15369543813) (lf 1941713) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 15637995717) (lf 16577781975)) (node (lf 95118293082253) (lf 7315365933) (lf 53331750412305) (lf 3244331)) (node (lf 1237015) (lf 101716973625493) (lf 68725718491165) (lf 3309933)) (node (lf 103914386186381) (lf 103916399665309) (lf 15638257893) (lf 786467))) (node (node (node (lf 11074183301) (lf 15301804132) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 745539) (lf 68727664771132)) (node (lf 2951623176328392572936) (lf 4228243471) (lf 1794259) (lf 3244349)) (node (lf 100615582834823) (lf 101717107859607) (lf 14967070935) (lf 98965710602256)) (node (lf 999903581216882830) (lf 1564847) (lf 1925347) (lf 11275165736))) (node (node (node (lf 11208351879) (lf 1032316) (lf 11208351879) (lf 11208351879)) (lf 468400752277356552) (lf 6241755205) (lf 3326211)) (node (lf 12013707411) (lf 11879702697) (lf 396364601467912214) (lf 3162439)) (node (lf 396334361072549908) (lf 12416622745) (lf 59930162520133) (lf 10201096216)) (node (lf 10805780625) (lf 680003) (lf 61029808201775) (lf 12080627764))) (node (node (lf 10268778631) (lf 483375) (lf 6375989319) (lf 3326231)) (node (lf 86321931657363) (lf 3959873587) (lf 6376087579) (lf 3195219)) (node (lf 12550643867) (lf 16845889723) (lf 495453140528414790) (lf 13087506460)) (node (lf 99517413531813) (lf 1630279) (lf 1071986469257216176) (lf 15301640259)))) (node (node (node (node (lf 106662426886276) (lf 14362312790) (lf 106662426886276) (lf 106662426886276)) (lf 56627600613383) (lf 14027366537) (lf 8389615707)) (node (lf 918828891648401540) (lf 11611185293) (lf 14027448465) (lf 3178801)) (node (lf 47830433718279) (lf 828761849185206420) (lf 14832738461) (lf 3244399)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 15638257833) (lf 1925155))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 1035927981531660455) (lf 1794253) (lf 69827176546398)) (node (lf 7674638247921714299016) (lf 12819243183) (lf 14698569875) (lf 3211583)) (node (lf 14429642899) (lf 9076653869361651925158) (lf 53332690051105) (lf 9664462864)) (node (lf 53328528777233) (lf 1564857) (lf 68726792429613) (lf 11275321384))) (node (node (lf 13356032135) (lf 97318121808009) (lf 14027432133) (lf 3178765)) (node (lf 14161240211) (lf 11879702673) (lf 1108007568553951382) (lf 3342663)) (node (lf 101715094462601) (lf 1531963) (lf 468429893160960036) (lf 125354526933016)) (node (lf 811043) (lf 1728707) (lf 13503584176538449985582) (lf 12214599734))) (node (node (lf 92919001325701) (lf 1433773) (lf 7449731087) (lf 3326241)) (node (lf 10537312403) (lf 12550840499) (lf 16846135515) (lf 3178845)) (node (lf 14698111123) (lf 1548349) (lf 9076870068535266394310) (lf 126454307012636)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 811091) (lf 876611)))) (node (node (node (node (lf 4630585349) (lf 876640) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 127556637982856) (lf 114248139091603012690067514)) (node (lf 1216014783430647814) (lf 1433647) (lf 14027432081) (lf 3309873)) (node (lf 10256632912558071889926) (lf 34638307680295) (lf 69825498701915) (lf 3252619)) (node (lf 10805764239) (lf 1432179320012849198) (lf 1908905) (lf 98967321215016))) (node (node (node (lf 2617368583) (lf 983147) (lf 2617368583) (lf 2617368583)) (lf 26940786663461) (lf 1925327) (lf 3162371)) (node (lf 1204243) (lf 12819226767) (lf 14094467220) (lf 3326271)) (node (lf 14429905047) (lf 9076653868811560468630) (lf 436900846807679008) (lf 9664659472)) (node (lf 10805813401) (lf 1548465) (lf 15906676941) (lf 117659824472116))) (node (node (lf 22541666164743) (lf 8560118009301034123428) (lf 15906480325) (lf 3211535)) (node (lf 29138736029715) (lf 11879686289) (lf 66526963769431) (lf 3260747)) (node (lf 828746454143238280) (lf 8254890043) (lf 1044961022799544484) (lf 10201530392)) (node (lf 55528357437477) (lf 1679557) (lf 131407143362735) (lf 15772074038))) (node (node (lf 10268844169) (lf 1925307) (lf 16040730831) (lf 3162407)) (node (lf 99516071190661) (lf 12550824083) (lf 14698569883) (lf 3162463)) (node (lf 33537319477275) (lf 33538661785629) (lf 9076870068535266164902) (lf 10469998620)) (node (lf 125905692565637) (lf 13893165191) (lf 2056439) (lf 983107))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a30fc5a90c3d 0xcf2428c3f10a42 0xce219ac3350c0a 0x185431d433d85ea) (w 0xa5414b819690a7 0x215e2f9863a90ab 0x14f242cc34f0629 0x18242bc485b8a12)) (q (w 0x17d4194485d8c0a 0x1332430c63b10bf 0xba419448638bf6 0x219e30a862e90cb) (w 0x21a60918129002d 0x135626a860309b5 0x42c26dc3e5097d 0xbf417d817a90d7))) (q (q (w 0x1a1638c868490db 0xea61d483af0501 0x15ba437c1c702c1 0xd4c43748718a8a) (w 0x21d608184bc90e7 0x1eca43bc7250db5 0x21cc3d4487986a6 0x166201805890e7)) (q (w 0xce243dc59d0ab5 0x100426c487d8c26 0x22062f9863690ff 0x100c26a48838996) (w 0x221e1128280910b 0x19c2444c5851035 0x19a408f46718e4a 0x222e0818768823f)))) (q (q (q (w 0xa02446c6050629 0xaac193488f85b2 0xf7c26142ab855e 0x22461748308855f) (w 0x57a326c64d0cd9 0xd4c3cf466d8206 0x40c3e74893869e 0x1a4c38386e0912b)) (q (w 0xcea44bc2750862 0xbe418a48998452 0x220a44ec0f91137 0x5a239c47308ee) (w 0x7bc18d44778806 0x9d432886949107 0x227e25684bc8d2b 0x22861d682290669))) (q (q (w 0x155a451c2fd0671 0x6fc0ad48a58bf2 0x222e07e888a914f 0x22a620f84570841) (w 0xa02337c6510cdd 0x200400b48ab8522 0x22b620184d89003 0xf7c28b80f70985)) (q (w 0x22c61118334915f 0x18ea23bc3d508ed 0x182c19d48b38c36 0x3340d248b58c06) (w 0x1a4e3498274916f 0x22e62cb822d04c9 0x21a245dc4850bc1 0xcea434c12d0fd2))))) (q (q (q (q (w 0x137c26848bd8c26 0x23061718264917f 0xe0c31748c38b3e 0xba418348c58a1a) (w 0x232627b860c918f 0x56a465c517055d 0x16c21148cd80fe 0x1fc0b048cf891a)) (q (w 0x234e281862e91a3 0x58a46ac3ed097d 0x63405948d781f6 0x120c27e853291b3) (w 0x157a46dc1ad034a 0x126c21148dd87c6 0xc9a470c3df11bf 0x17d431748e385d2))) (q (q (w 0x10c443b871491cb 0x1912474c5d511cf 0x2c34788eb8e3e 0x2c47586dc91db) (w 0xba418248eb8862 0x23c62f8855491df 0x132a479c2f5062d 0x194432748f58a46)) (q (w 0x194617c80d88c9f 0x10c432b87210db1 0xa5414048f78116 0xcf418b83150762) (w 0x3d444d48f985ea 0x23ee0f182489137 0x134247ec2fb0501 0x2a47fc5230232)))) (q (q (q (w 0x54a322c6470c8a 0x1144315464780ca 0x8c447e83389203 0x240e17a831291fb) (w 0x9d2482c2f50f91 0x16cc31548ed91da 0x1a3e3478274920f 0x10c2484c5f10aa5)) (q (w 0xe2c14046dd8dba 0xe5c1c782809217 0xe5e0b88500871f 0xc62486c2950629) (w 0x17d431d490f85ce 0x190431f800a9223 0x19060da853c8c7f 0x1342489c119099d))) (q (q (w 0x146c29e4915821e 0x246608a8152922f 0x53a48dc1c9078d 0xba4195491d81b6) (w 0x133c2fd832a923f 0x248e1f6855e9243 0x66a492c0e702a9 0x23c05c492782da)) (q (w 0x24ae47283069253 0x130a496c6151189 0x148c3db492f87da 0x5b406c49318f4e) (w 0x464490493381ee 0x24d60b8819a9243 0x135a49bc0cd034d 0xdc43064939895a)))))) (q (q (q (q (q (w 0x21dc380437186e6 0x21de29683738862 0x58a49dc2bb0155 0xe44485493d8106) (w 0x24fe1ed84c29217 0x15524a0c4ad097d 0x251618489438bf2 0x251e26785f70add)) (q (w 0x13624a4c0a30175 0x184c09c894b896a 0x253e09c8800929b 0xa024a8c8451215) (w 0x1b124a9c38d072a 0x255637386c58e4a 0x9e417b82070625 0x15402b833a84f3))) (q (q (w 0x172c2e6889692af 0x256e2fb857292b3 0x8e24aec5490af1 0x12c0b0495f8572) (w 0xce44ab895e92c3 0x255e09984d90676 0x18c61c285b70c61 0xcea46bc07911ad)) (q (w 0x5724afc20d021e 0x130a4b1c161004e 0x8c419b49658a06 0x256e4ad84ce92cf) (w 0xdd24b4c3ef0ae5 0x17242bb496b82de 0x25be0b7819a92db 0x12fa15bc2b71155)))) (q (q (q (w 0xac2af48ab8206 0x25ce304831692e3 0x2a4bac4ad1155 0x183c2be464f8c9e) (w 0x25e605080ba92ef 0xbd419e82b90675 0x25f62a2857092f7 0xcf24bfc61112cd)) (q (w 0x243418b49818c22 0x260e2a28572921b 0x122a47cc97b11f1 0xf8c103448b814a) (w 0x261618b84bf12f7 0x156a4c3c103062d 0x25b24c4c5bf07c2 0xeb419a496d87de))) (q (q (w 0x263630a86389317 0x263e0168297040d 0x188a49dc04f1275 0x16b42f046238b62) (w 0x102e1ea840a8bc3 0x171a2a5c3d90a95 0x16b445d45c78b56 0x16f62d185bc9177)) (q (w 0x8722ddc5a30b75 0x74c110421d83a6 0x87e0e9821e8443 0x12aa179c1d505e5) (w 0xf341fa44ab879e 0xfe61e683f887eb 0x7aa1fbc3cd07ed 0x16942eb41eb83a2))))) (q (q (q (q (w 0xf761e583dc8baf 0x174a2e8c5a50ba1 0x16942ea45d38b4a 0x151e2d385468bab) (w 0x22820f6c1d103d9 0x1c445c48a18276 0x23f630888fc9173 0x2562239c52908e5)) (q (w 0x192c00549598b4a 0x190e321800a8c97 0x9d2005c6490015 0x1a3413a46498d16) (w 0x9d634882748d17 0xbca346c6a705e5 0x1a9417946918d52 0xbce35182f28d4b))) (q (q (w 0x10c2351c6d90861 0x1b7c21846a78db6 0x1b6637084308d53 0x12aa218c6e30861) (w 0x1bcc25546db8de2 0x1b8637a84aa8dbf 0x12aa371c6ef0955 0x1c242a344ab8dda)) (q (w 0x187e391861e8a8f 0x197235ac7210d69 0x1c8433f465d8e42 0x1b3e39086ce8cff) (w 0x1c4a376c7210dfd 0x1c8432446ef8e42 0xbce39082f28c93 0x12aa351c7210d45)))) (q (q (q (w 0x1c9432c44ab8e42 0x198e39286628cb3 0x1be2356c7250d59 0x1c9438646f18e4a) (w 0x190e39286428de7 0x1a92345c7250d15 0x1c9435346a58e4a 0x1b8e39286e28d4f)) (q (w 0x199230fc7250c3d 0x1c7c33d46658e3e 0x1a0e38f86828cf7 0x1b4a363c71f0d8d) (w 0x1c7c34646d38e3e 0x1b6e38f86da8d1b 0x1b222a3c71f0a8d 0x1c6432d46c98e32))) (q (q (w 0x1a7638c869c8cb7 0x9d2005c7190015 0x1c6435442758e32 0x1b2e38386ca8d53) (w 0x1baa36ac7070da9 0x1c1c38246eb8e0e 0x192e383864a8deb 0x1afa36cc7070db1)) (q (w 0x1b0434446bf8d82 0x19de36086768d13 0x5a350c6c10d41 0x10ec00b46c18ffa) (w 0xf5e1eb80168877 0x5a1e9c3d3002d 0x1fec00b46f98f16 0xf261e480168dff))))))) (q (q (q (q (q (q (w 0x5a1eac3d5002d 0x10d400b43d987b2 0x11062208016886b 0x5a382c7a5002d) (w 0x201400b47078fe2 0x1c3640480168e13 0x5a389c7e9002d 0x1fd400b47198fa6)) (q (w 0x1c863a880168e3f 0x5a391c7ed002d 0x1ccc00b47258f7a 0x5e3b780168e67) (w 0x111200ac0150889 0x4c222400f801e 0x11161a388a08027 0xcd22a3c1d70a8d))) (q (q (w 0x184c4ab475191fa 0x1e2e0f189448edf 0x181c31985b30ac1 0x1e9626184bf0a06) (w 0xc123dec1e30ab1 0x23b23e9c1e3114a 0x108a3f4c2ed05d6 0x81a3f6c59907c6)) (q (w 0x1fc618b890d0052 0x3c00980151001 0x4941e947f59082 0x18442be47fb825e) (w 0xc5a402c22b0ffb 0x1c12404c1f705f2 0x107a452c0f30202 0x49409787fb07aa)))) (q (q (q (w 0x25160fa831691fb 0x130c43a84b107a5 0x26461ed84c092af 0xbdc4c9c02f0625) (w 0x17c4315427984f2 0x250c19449958aaa 0x84410b88ec9287 0x7641068248932f)) (q (w 0x266617a8903066e 0x9e617b82790629 0xb4e16d82d30501 0x263c127805b0179) (w 0x191216dc23d03b2 0xe641e3499b8222 0x9240ef8692933b 0x267e1ce83250736))) (q (q (w 0x552459c51f1165 0x8544be49a181c6 0x54c192824c9347 0x269e08888ea934b) (w 0xc9c0f282ef11d9 0x74412449a98496 0x4dc06c49ab83a6 0xbe44d7c4b5135b)) (q (w 0xb4a07ac0f502da 0xb4a4d8c7310fbe 0x267a4d9c3c304f2 0x18c02f81110c96) (w 0x19aa4cfc9a5029e 0x1daa4d2c1210016 0x16024dac731039a 0xd044cc49b78802))))) (q (q (q (q (w 0x45432749998c26 0x18c02f864e9373 0xbbc08883289377 0x84c10786950c9e) (w 0x93c12681e503be 0x26fe1788328937b 0x26ec4de49c18222 0xeb44cc49bb9382)) (q (w 0xeb419c49998fb2 0xbd41a0813f137b 0x83c34749c38c26 0x6c41d683c6938b) (w 0x272628f853c938f 0x257e124895f029d 0xe861d0826f0749 0x240a1d2c3ad0fc9))) (q (q (w 0x17ec19449cb8682 0x36c0ec8318939b 0x274605083d2939f 0x27224e9c00b0ccd) (w 0x4f41e945078a0e 0x272630282f909ae 0x154c2aa81e507b9 0x76406d895e93ab)) (q (w 0xbd41a08903062a 0x3740c4495f8c26 0x275e08484bc8313 0x276608880dd029d) (w 0xf224edc2150ae5 0x21824eec0f90216 0x134c26c851b021e 0x1fd2430c60f0802)))) (q (q (q (w 0x42c25e49df88ba 0x14c429787f493c3 0x279606e864a93c7 0x92a4f3c5f5064d) (w 0x7540e8832b0292 0x84c19549e983a6 0x3c009870c93d7 0x1d405e49ed9092)) (q (w 0x1ac4bc49ef811a 0x27ce1a083c693e3 0x4f405088d90349 0x3d4082871900d6) (w 0x3c24b80bc820b 0x1daa46cc08d00ea 0x1f624fac1b51386 0xd044e349f79386))) (q (q (w 0x27ce1d689f2938f 0x27e60e489c30e61 0x7440eb85550f21 0x266e08a899a93f7) (w 0x3b40a849fd8656 0x7944fe832105e2 0x240a4fec6650496 0x1f442ab834103b2)) (q (w 0x27fe1e583d10fde 0x53c1e9810f1109 0x12ec06d80f90216 0x5043864a01897a) (w 0x281609e88849407 0x12f41f280f91002 0x26e2503c4ad0976 0x5544ec815301c6)))))) (q (q (q (q (q (w 0x16a431688429373 0x1aac1c34a098b46 0xd7c506c6491417 0x2cc0d08196941f) (w 0x1a3c4fe83269423 0x18642aa8245047e 0x1aea509c5f50be2 0x28561ac83a304ea)) (q (w 0x18cc31585a9141d 0x285e2d4862a941f 0x219c317861710ed 0x1a4c1ac86389433) (w 0x22b250dc6d910ee 0x18c1ee48ad827a 0x17f250ec24f0ab2 0x14c426a4a1f85de))) (q (q (w 0x4f420180131443 0x145c1f287071447 0x12b425e84bf0a2a 0x18643174a25905a) (w 0x2002514c37d144f 0x1462515c9ef13e2 0x4f44004a2d89e6 0x5044a74a2f826e)) (q (w 0xa8c1538638929f 0x27a44e187869463 0xa8c153863c9467 0x27bc4f88708946b) (w 0x92a51bc0f50942 0x28e602f81530082 0x6e43bf8a370e81 0x1a6251bc1b1036a)))) (q (q (q (w 0x28ee16685bd0de6 0x16f251ec289089a 0x113451fc6a30e16 0x92a520c5a30512) (w 0x168c51f4a4380c6 0x28c2522c289147f 0x279e15182a113ce 0x1514523c5d50c6d)) (q (w 0x192434b4a498be2 0x8c2ac4a4b859a 0x28de1628a36949b 0x293e24986a30dc9) (w 0x2752528c39b064d 0x1b9c36286a707a2 0x8fc1934a538926 0x29562a985590bf2))) (q (q (w 0x2954141839b1495 0x294e52984490ab2 0x2956307840109a5 0x294252bc2890b79) (w 0x155c324823f05de 0x1e241e583d10e16 0x28fe2d18a3f0b7a 0x29461ee864f0d99)) (q (w 0x23aa52cc3cb0046 0x15642d383d103ca 0x28fc4fd8a590aa6 0xc52475c0c1022a) (w 0x23aa51fc2f50682 0x184c49c48eb8a3e 0x184c09f893894b7 0x54c121832a94bb))))) (q (q (q (q (w 0x2986011815494bf 0x1c0632187010a59 0x10c2487c1d9121d 0x155409085a70cde) (w 0x169c2aa466f9472 0xd84346868e94c7 0x55447581528d1b 0x294c03282c90922)) (q (w 0x279c28f846b09ca 0x1e6c42189c30fc6 0x200c235851f1482 0x29062ea863891d7) (w 0x294e0a081390e11 0x2996256893910d6 0x150429e88eb109d 0x10c2475c4e5146e))) (q (q (w 0x168c2da82cd0d42 0x14943158a31050a 0x28de30a88670a3e 0xe4c1e383410fc9) (w 0x6c44fa8a67874a 0xa8c150832c94d3 0x292c1ad85fc94d7 0xf3c3c487f707a2)) (q (w 0x219c51b8a31050a 0x9432247f78c2a 0x15440a48145022a 0x17f419480890a9e) (w 0x1a6434d835b0cb2 0x28541668a4b1382 0x79412540258512 0x1ac40a481150016)))) (q (q (q (w 0xa841c389c1065a 0x13b4012826f0546 0x16d443b8a190c2e 0xc9a044c9e90512) (w 0x284c11f854f8546 0x18ac4ca82850bea 0x27042554a138c66 0x18643178025142a)) (q (w 0xa241668a4b0d2e 0x191435740258b6a 0x92c31781e5070e 0xc9c0a481150bea) (w 0xa844e08a6d865a 0x10b4012826f0546 0x27a450982890112 0x284e2d18a168113))) (q (q (w 0x1fdc53488070111 0xb1418081b50372 0x3b2044c4e51426 0x1c000889706fa) (w 0x1aa4330866b0242 0x54c4ff80c10d46 0xc043fb806502aa 0x147c2a0846b1426)) (q (w 0x219c14283771462 0x139430a862b0b6a 0x17542a285fc8003 0x225c50d82ef0cd7) (w 0x92a4ffc6d90e36 0x27fa50bc1d303a2 0x17f24ffc6a90dbe 0xf3c1e88557121e)))))))) (q (q (q (q (q (q (q (w 0x45450b8a5913fe 0x5540a980db0182 0x16d400087f700ca 0x18ac5188377050a) (w 0x284c30a88670a3e 0x6272854108d6 0x1fde2db82850c65 0x1bac31585b50925)) (q (w 0xb34525869f0c32 0x150423587f71426 0x1a942fe490f89ca 0x3042a884930dce) (w 0xc040aa81530496 0x21c0c483868d4b 0x1b9c32c86ad0c86 0x21e031805f0926))) (q (q (w 0x45432286e90925 0x92c352811103ca 0x13bc315808702a6 0x21dc50c861709da) (w 0x201c2358a130602 0x18aa0c4c4e50a82 0x13be2da84491212 0x243c13782a10311)) (q (w 0x2242a084ef0fee 0x1b2c34f418989ca 0x9b42ab82cd07ba 0x62400281d103ae) (w 0x2242a084ef0fee 0x2554249418989ca 0x1a962a885fc8cb3 0x24e2487c9d301d9)))) (q (q (q (w 0x21da4aac83d0c1e 0x15142fe83cf09da 0x1864317835b12aa 0x21de087851b1426) (w 0x45451c86910d49 0x18ac1c380e30c8a 0x10bc30b84ed1432 0x1a3c37a86ab0a5a)) (q (w 0x21dc349864904ea 0x285c0608a130602 0x194163815502a6 0x11ac00084ef0312) (w 0x23ac3fb80890a82 0x28cc525408989ca 0x219c4298a3506b2 0x10ac21680248313))) (q (q (w 0x283c34f86eb0926 0x963fb8a13059a 0xa844e0880714d9 0x943fb826f0546) (w 0x27a427781b9036a 0x14ec0dc818914d2 0x284c3fb80890a7a 0xb14272830111d6)) (q (w 0x2260218572804b 0x62615382a112f9 0xc6a215c5450aa9 0xf72348c34112a2) (w 0x18c53046ab8d9a 0x54c060864e8deb 0x1fde12281e502aa 0x22243bc3930efd))))) (q (q (q (q (w 0x8c2ab40898082 0xa0c1d1894291d7 0x1a6c166826b0512 0x15524a1ca6b0d72) (w 0x29ac12285f9147a 0xf724aac15314be 0x113452b49d38892 0x9b451e89fa93ff)) (q (w 0x164c20089769437 0x154a519c83d12ef 0x7945264a618a8a 0x18fc3fb8a42949b) (w 0x274a521c70b0e22 0x36c3484a6d8d8a 0x10a4249469182aa 0x142c0764a6f885a))) (q (q (w 0xb3434c86630d4e 0x54c0aa829f0182 0x9140f288430d22 0x142e18081d90506) (w 0x198e22784530ab1 0x1754135839f0c71 0x1a8438d8a31059a 0x10c436c85f10d76)) (q (w 0x10ac2aa85a70d52 0x13942858663148a 0x142e29284e90a6e 0x2bc22a818711ed) (w 0x79442189a5007a 0x291433746918182 0x285c06086910cc6 0x194164815302aa)))) (q (q (q (w 0x14d427485250a16 0x12aa285c4e50a6e 0x144a337c4eb0186 0x15142ea8425085a) (w 0x1bbc0a8866f0bfa 0xcf61a0833c884b 0xe641b08425021e 0x1874378863b0c6e)) (q (w 0xb3452586990d2e 0x74414182451086 0x28ea212ca350c26 0x4fc19f46918512) (w 0x190a378c2f50c26 0x292c34c83630192 0x1b141ee4363859a 0x9ac1cf86b70d8b))) (q (q (w 0x52c0a489fb06c6 0x834125806300be 0x169c31d83990de2 0x15642fc85f10bee) (w 0x109433186910aaa 0xd8e51a81b50372 0x18dc346846d0cd5 0x304377866f0c76)) (q (w 0x54c0aa86970c3a 0x91442182cd1496 0x109651a83010506 0x11b42ea8a6d0e29) (w 0x15642f886f50c6e 0x286c212842b0aaa 0x139429f8a35147a 0x19ae06d889e884b)))))) (q (q (q (q (q (w 0x109403286f182aa 0x140c3f1850b06c6 0xd8e40184e5004a 0x109608a81110c85) (w 0x79416681530d32 0x142e0e88283048a 0x169c37a89a714bd 0x27ec2aa85590bf2)) (q (w 0x23de51c8663148a 0x2bc22a81870115 0x18fc32f8657013e 0x55408a81110c86) (w 0x9140f2850b02a6 0x149447b81d10506 0x61e29b853509d2 0x8fc12289fd0659))) (q (q (w 0x109414182cd0d36 0xa0c0f282cd0d32 0x1754362871488ab 0x1bec36483dc8caf) (w 0x293432b842d0a26 0x195e195824302a2 0x195c0a483250495 0x17e42f8863b0c6e)) (q (w 0x1a4421585550ab2 0x6e44f484550cc6 0x115627289e7036a 0x18dc38b846d0ba9) (w 0x4442f886f50c8a 0x10ac2aa85591472 0x28f450d850b12aa 0x29244ea450b93ce)))) (q (q (q (w 0x290c366871d13fe 0x195e225823f0fee 0x92c47b83251165 0x285c08a81110cae) (w 0x142c032848f02a6 0x279c0c384550a7e 0x94180880306c6 0x1a54388418789ca)) (q (w 0x18da1b1c5a314ae 0xcaa22ac5a90b4a 0xb341778699084a 0xfe423c44259496) (w 0x61e0c3884e87f3 0x155a285c66b029d 0x53c2fc82f114b2 0x195e3318a3914be))) (q (q (w 0x222335c4010aed 0x128420e46918a8a 0x19bc06381508d37 0x18b42a885fd0956) (w 0x1a5c525836106b2 0x14dc166885308aa 0x185451885050372 0x291a063c28309ca)) (q (w 0xb340578535091e 0x1bbc32d869d0116 0xf434886610cce 0x554060890f01da) (w 0x9140f280c702a6 0x28c428685090506 0x227a063c4e50c2a 0xf1c1a08731020a))))) (q (q (q (q (w 0x27d442983990726 0xb140d881b90a6e 0x193409041058a06 0x155c2a282210d0e) (w 0x554060890f0dea 0x28c4125815306c3 0x14d62728a390c2a 0xb341ee85b70ab1)) (q (w 0x18da326c6970d86 0x19be292853f08da 0x18b23fbc5a314c5 0x214a47bc5b7050a) (w 0x14dc0828a4b0736 0x41630a8a310372 0x14d410a83251481 0xb34032824b02a6))) (q (q (w 0x1a8c35386970e2a 0x31c3fb81050cde 0x143428285090602 0x139430a88f71462) (w 0x41625689d6818f 0x4244c845358eda 0x75c3b28557095a 0x1ab41c3495583a2)) (q (w 0x109434c82731412 0xfe42184425859a 0x270408a864f0dae 0xa9c1528a6b0312) (w 0x29a421282710546 0xc040dc85390a6e 0x31c2828509058a 0x140c286853512aa)))) (q (q (q (w 0x8fe0f2823f0506 0x2bc24788470d45 0x9c631286a4815f 0x9c4152c9090c59) (w 0x9bc179838707ba 0x1abc04580af059a 0x12ac364865b0d3a 0x199c3328115007a)) (q (w 0x304076890f0cc2 0xc0411f815302aa 0x255406385050a12 0x1394281850d0a6a) (w 0xf60f282450506 0x1352057c0c1121d 0xcc1e940ed80ae 0x27e4533876a847f))) (q (q (w 0xbce16282459386 0x19416383610495 0xbce4aa830105e6 0xbcc0a980650489) (w 0x9161628a691472 0x90c2fc854f0c99 0x294431f81550aae 0x59a121c111015e)) (q (w 0xb341b386990ce2 0x17c414486291496 0x15641508323064a 0x18c37a824b0aae) (w 0x90e08887f70486 0x155c179c5431465 0x83410a80af0dea 0x90c032824b02aa))))))) (q (q (q (q (q (q (w 0x14241808a390cae 0x14344aa85350a0a 0x23c447b42438a06 0xbcc2fe43618b6e) (w 0xb3430c86990dc6 0xa8410a83231496 0x524088824b041a 0x26c2e983f885e7)) (q (w 0x19743778213042a 0x1a6434b832b0d4e 0x292c16686d305de 0xd841798a6b1286) (w 0x90c0dc85390a6e 0x31c01e87f7048a 0x1414286853512aa 0x9428181870a12))) (q (q (w 0x4143ba402589ca 0x140c012850d007b 0x31e118833e8137 0x12f420180f90e0d) (w 0x43c25684d910d6 0x28e44e78154830f 0x17c48c424380be 0x9404d8830848b)) (q (w 0xbce010824a8137 0x20a4204860f09b9 0x92c07a82150e0e 0x5544dc80210eea) (w 0x1e44327801900c6 0x44408782450fde 0x17e431a83268647 0x8541fa85730aea)))) (q (q (q (w 0x24e430788331052 0x12b408783230dae 0xc8e235851b048a 0x1ba40c58a6f02d5) (w 0x191414382850ce6 0x18c032890f1496 0x54c0a782ef05e2 0x15041918a6b14be)) (q (w 0x139418082450a7a 0x27dc3f787911056 0x54009870682d7 0x3d4512418b801e) (w 0xa1e0da87750212 0x96012809b02d6 0x26e0f28063049d 0x2ba0b5c61314c9))) (q (q (w 0x9340a981550082 0x4143b540af9356 0x1096082878087f3 0x140c28689c307f1) (w 0x1f8c309833c87f3 0x14e608587088957 0x1394255810f0a15 0x15d606d81548957)) (q (w 0x12ac1d5895112bd 0x1f8c1fc850309ca 0xe1a1fcc02507f2 0x77c13882a506b2) (w 0x2c36f82490d62 0x444190832514a2 0x2e04d89ab048a 0x1354212851b10a5))))) (q (q (q (q (w 0x53c201810f0016 0x12ec06d80f907a6 0x14d4256886b097a 0x141428685030602) (w 0x25e2005c4e50a12 0x14e425082e50392 0x19444f80f90e82 0xfe400586f100b6)) (q (w 0x2e281802509ca 0x12ec05d80f913a1 0xb94256886b097a 0xa9608287290942) (w 0x12b425e80f9002d 0x414394807500d6 0x6c428182a5854a 0x2e00581b9036a))) (q (q (w 0x14f428d84ad1401 0x146c26a43f989ca 0x4443f24425821e 0x12ae35386430a3e) (w 0x286412683851389 0x1914374849300ca 0x14f4235824513b2 0x14d62728a290a82)) (q (w 0x2b21fcc00b07f1 0x6c4152409f813e 0x2b61fc81b9036a 0x1d0a152c5250c75) (w 0x112432c43f985ca 0x185c296444993a6 0x8822e9c8670c5e 0x190c13783591382)))) (q (q (q (w 0x16dc1e88545070e 0x26ac12489950aae 0x299a312c6ad0136 0xcb43b589b1136a) (w 0x12ae35384ab0a3e 0x154425583cf0bf9 0xd6c30c8359141e 0x9041c3835704de)) (q (w 0x26ac180862503be 0x19402f8a130136 0x18e4519426f8d5a 0x84415686270a86) (w 0x26542ab820d0552 0x10bc29643578492 0x11ac4d58535073a 0x139450985410a7a))) (q (q (w 0x1f4428386a6885f 0x28a4345842f0742 0x174c1c28a131356 0x139429e854108d6) (w 0x1fcc2568860885f 0x174428386a30fa2 0x9044c1842f0566 0x28a41c2868b06ae)) (q (w 0x174c1bb895f04de 0x1bb4377809d07ea 0x1ad432e867f0d9e 0x112424986e70dca) (w 0x26c4d5805f00ca 0x13bc509853d08d6 0xc6204ec4e50a82 0x1db449c83930c0a)))))) (q (q (q (q (q (w 0x54c0878301015e 0x93c0ec815501b6 0x219c4038a18815f 0x83c3e8426f9426) (w 0x27a1abc6430d16 0x1b9c0908493041e 0x257c1ab865f0cd2 0x28a41378377030a)) (q (w 0x10406081df015e 0x54c0aa824f049a 0x146c04d89ab013a 0x13bc509853d08d6) (w 0x213a04ec4e50a82 0x124c37386a70a3e 0x267c380409f88d6 0xcac19381470222))) (q (q (w 0x154c2ac85f90482 0x139404f8429089a 0x194224805f1356 0x154a04fc09b08d6) (w 0x1f8a057c5a30b4e 0x1bcc2de409f813e 0x155c24981df0dce 0x4861e884270aa6)) (q (w 0x2bc090816b013d 0x146c04d80650892 0x187431c409f88d6 0x854307883a815f) (w 0x43c0b587e31272 0x139404f8153049a 0x150429e809d0a36 0x276005802509ca)))) (q (q (q (w 0x27e25f845d0a31 0xb6c29889c90631 0x236425084bf13da 0x21241fc874301ea) (w 0xe4c08485150a2e 0x6d40d88781095a 0x9404e80ad0372 0x29424c80b88243)) (q (w 0x181445683d282d7 0x21ac25f82db0632 0x42425682e50942 0x288c399418581ea) (w 0x3d40c2873d10d6 0x61625685150a2e 0xc6422e8a2d1391 0x106a137c4ad097e))) (q (q (w 0x12e400b840300d6 0x21ac16d826f01f2 0x1dec39489b30942 0x6c4256823d030a) (w 0x21da0c2c1b9036a 0x6d40c2837710ce 0x2c056809d0242 0x61c285400b804a)) (q (w 0x2b600a83d4813b 0x266204ec4e50139 0x14f4433832306ee 0x142c01e850d0a82) (w 0x1c3c2dd403d89ca 0xa3c22681218db2 0x14f4433862b0a3e 0x19bc01e85030a82))))) (q (q (q (q (w 0x13943f7882b0c2a 0x1c742ea403d9066 0xa1c01e8830830b 0x272005c0250016) (w 0x162c2c488290c1e 0x245c26940258016 0x13940128503095a 0x162441484010c1e)) (q (w 0x162c143800b0b16 0x8c42bc400b8016 0x4c38940258bb6 0xf64098015001e) (w 0x263c18c860b0979 0x4240e1809d833a 0x140c28687710726 0x28a40434187847a))) (q (q (w 0x53c3b880c500ca 0x36c084864502aa 0xc0417a8a3f0486 0x21e1bb87e70f1a) (w 0x19141cd89d9070d 0x31604d82451376 0x1acc06280870fa9 0x1b7436c84310136)) (q (w 0x147c00084ef0b6e 0x14f42a088670c56 0xc0430a866f030e 0x206440887e70f1a) (w 0x1394005880d0b16 0x272000c00b102e 0x21e0d885030212 0x1acc4dd839b070d)))) (q (q (q (w 0x147c51b86d90862 0x16dc2da88670a4a 0x27630a858b0c56 0x214c1cd839d1419) (w 0x219c31585b7013a 0x8f41808615010e 0x206440887e70f1a 0x1dc41c989c70faa)) (q (w 0x6e439a82e5036a 0x2c0008817101a 0x1434082877c8003 0x704515400b8a06) (w 0x2762da862a810f 0x316309894f09ad 0xbe407c890d1309 0x50426c418790d6))) (q (q (w 0x277a121c6130806 0x12f425f84fd07f6 0x4e407c80d9129a 0xbd406282431002) (w 0x106a062c4ad10d6 0x3143f0426f87be 0x28bc4f184d4818b 0xb6e2a28556850f)) (q (w 0xc8e1c98109147d 0x277a1abc39b0d25 0x3e406c84bf09f2 0x18141fd84031002) (w 0x281c517893909aa 0x15ca1c3c4ad10d6 0x15142c389a308e2 0xf7c25f4427842a))))))))) (q (q (q (q (q (q (q (q (w 0x10be000884c8853 0x2052224c4ad14a9 0x2da1c3c001070e 0x10820cfc0bd033e) (w 0x1fd222ec5930802 0x12ea255c4950936 0x7241ef80bd08c2 0xb9425084ad13c6)) (q (w 0x205402d80650e7e 0x100451784d888c3 0x142e256886b0c1e 0x7944d4864b06ad) (w 0xd5e126824b058e 0x1cfc1ab81110299 0xd4201841b00d6 0x3e43be88010c62))) (q (q (w 0x12ec25f851701b6 0x14bc4f184ab07be 0x20fc3cc86150016 0x2054256886b0ffe) (w 0x20e442582150b0e 0xe1c06284610a16 0x440a882f085e 0xb942508a2a8017)) (q (w 0x6e43be873f01ea 0x205400581b1036a 0xdb413c40018002 0x3162ed857e8017) (w 0x1b620a6c013047d 0x1b721abc5250a3e 0x15fa1c3c5250a3e 0x27b2217c5d907fa)))) (q (q (q (w 0x14f2230c849002a 0x12442a0450b8a06 0x14d6286853c8a5b 0xb7616e82d50501) (w 0x1546084810b002d 0x2b61fd84030159 0x16f618c898f032d 0x21aa2e9c0f907a9)) (q (w 0x14c42694625895a 0x3e42a8462787f6 0x15dc15e82348aa3 0x16bc2a542bd8afa) (w 0x108401584188a97 0x195e07c84be8c9b 0x92232cc9930629 0x195c1ea465d842a))) (q (q (w 0x18942568403081e 0x197e30a8636881f 0xfd2332c3b312cd 0x86c1954669808a) (w 0x1a3c325899b0d4b 0x11a42b746ad8d26 0x88c19b46af88da 0x1ad614681ea8d67)) (q (w 0x6a40d382bf0155 0x1e407f8162857f 0x48c09487048dc7 0x1bc6099815c8ddb) (w 0x248a37ac37711a5 0x12c0af47018052 0x234e093870490c3 0x69246cc13309ad))))) (q (q (q (q (w 0x22d426c48f18146 0x1bc1eb48b58266 0x2426094816091ef 0x58a487c13102bd) (w 0x25ea48bc15d0092 0x2434103491987ca 0x7f42ae4943862e 0x15242ae494f8b82)) (q (w 0x3ec039815892ab 0x4d409d870480e7 0x259e25684d892bf 0x1c124bcc9190985) (w 0x8e24bdc10b01f2 0x11cc23c498580a6 0x11e625684ba88e7 0x263e0e482d3078d))) (q (q (w 0x24c24c8c02d0165 0xf8c25d49939386 0x25e64bc83169333 0xc9a4cfc14112cd) (w 0x244a4d2c1d303aa 0x18324d3c3cf079a 0xf9425d49a98a92 0x26ce0da85409363)) (q (w 0xc6c18a82f9047d 0x26d6072814e847f 0x3341e449b9836a 0x13fc4d884bd1377) (w 0x4044dd44ff89f2 0x271630a88069377 0x269a4e3c9a70fcd 0xe0c46349a789c6)))) (q (q (q (w 0x41c1f284c29393 0x27461fe8576939f 0xc6a4e9c58b0aad 0x23d24eac35103ee) (w 0x137c4ecc3cf079a 0xd7e1af8a1e93bf 0xf3c4f4c2e90bf9 0x183c33549ed87a2)) (q (w 0x5400783c88cd7 0xdac1c9817a93eb 0x8fc30588aa86d7 0x26ec1b5823f862a) (w 0x71c0ae49f7869e 0x27dc4fec0d113f3 0xb6a4fbc9bb069e 0x1e40b149ff83c6))) (q (q (w 0x26ec4fe83c9038e 0x71c03c815a93fb 0x183c26c4a018792 0xf2c0f189d2940f) (w 0xf8c25f4a0d87a2 0x286625689bb141f 0x286450dca0d0fdd 0x1e8c27f89f70f76)) (q (w 0x80a50cc9fd06a6 0xf8c3d24a238532 0x289626f87ea8f4b 0x2804515c0d7141d) (w 0x283426787ef021e 0x1eec4dd83cf079a 0x28643f38a2513ee 0x27f41a987a309fe)))))) (q (q (q (q (q (w 0x27de1a989f89377 0x1e8a4fec08302bd 0x183c43f4a0193ee 0xf441e689da90ff) (w 0x7d44e987a29433 0x28ac1e44a258792 0x246425f4a2b8402 0xf441e589d2945b)) (q (w 0x14344e2862e93a7 0xddc1c9876d0fd6 0x274c3d1834d062a 0x1f9a06ac7ef01aa) (w 0x28924e9c4e30c4a 0x76451587ef01aa 0x35640183d10796 0x274c48980010fd5))) (q (q (w 0xdac18d834d0f46 0x274e1e783cd0792 0xb8c1a6859f04bd 0x28644c187a3041a) (w 0x28963f783cd0b0a 0x271c512887f0fe5 0x289427287ea944b 0x3464e980d701a2)) (q (w 0x283c06bc4ad0fcd 0xdac18c49d389c6 0x344507860b096a 0x1d3c3e884ff01aa) (w 0x3444e989c71376 0x13fc4dd874f01aa 0x107a068c9dd0fa2 0x271440140d58802)))) (q (q (q (w 0xba41e783d10bfa 0x3443dd836b8fa2 0x3941c1830681a3 0x26ee1fd84d889ff) (w 0x271e1e783cd099d 0x562466c1c51199 0x13fa0e2c1c500fa 0x27c25e49d385d2)) (q (w 0x1fcc50c87a2813f 0x34606887fe944b 0x28ae269805509ad 0x1362203c40709a9) (w 0xf8c2ad4a3380a6 0x277e4ef8806946b 0x146c5024a378ffe 0xf7c2c184189473))) (q (q (w 0x1fcc00985730936 0xc7c43f84fd0a62 0x18542fe813d140a 0x100c4018807095a) (w 0xf441e787f9079a 0x201c51c88529477 0x1f9c0688a3b1006 0x57a068c7d1146e)) (q (w 0x27e21e2c15b078a 0x108a51cc34f0206 0x123429d4a3b892a 0x29062988a04947b) (w 0x283a521c405083d 0x27243b64a4581b6 0x36c08180fd0f76 0x34606887ea948f))))) (q (q (q (q (w 0x130a524c4ad1331 0x2892528c10307c6 0x255a512c5930b3e 0x40c1f2815f00aa) (w 0xbe425a80d892af 0x12f252bc12701e2 0x12b443f4a5f8962 0x1fe400989f494c7)) (q (w 0x40c1a8816293eb 0x4c42034a658106 0x299e2588a0e880f 0x21fa534c0f30791) (w 0x4045344a6d896a 0x1fc604187f094d3 0x127e24f80910179 0x1db41c981c30335))) (q (q (w 0x53c281850d01b6 0x27b43dd80d10a7a 0x18542fe88530642 0x1fac27283d1079e) (w 0x66a190c7ff0fa2 0x1db41c981090a2e 0x27d419081b1036a 0x34428d85310a5e)) (q (w 0x27b43dd89a70fce 0x1f443ff87eb0c2a 0x26b431283c88643 0x1eec1738a0513ba) (w 0x185419089ed0bfa 0x269c3f384ad100e 0x3441e883cf1006 0x1062190c7ff0fa2)))) (q (q (q (w 0xfec24a859907c6 0x27762c18a24935b 0x289609881270791 0x1fcc2c28a191401) (w 0x1fbc1f28a2510fe 0x1d3c3e88a0f097e 0x137c3f384ad0642 0x1f42500c7ff0fd6)) (q (w 0x200c190874f148e 0x146c51e4a019402 0x27b251ec44908ba 0x40446a49c5938a) (w 0x291e096815a91ab 0xf22538c3210e9e 0x29c40158a7380de 0x1f9c0d88a5712ea))) (q (q (w 0xf3c1e684cb0a7a 0x1d3c08187eb01a2 0x1bc0ad402b8642 0x289444283c894e3) (w 0x3442568a5710d6 0xac28d83210e9e 0xc840e3874e910b 0xf242588650944b)) (q (w 0x69c0ad804700f2 0x1f9c4e3810f144a 0x1d3c08180d1110a 0xae015851b0642) (w 0x140c500836b0f76 0x1b403b83c881a3 0x7dc133880906d7 0x11fc4fa488586a2))))))) (q (q (q (q (q (q (w 0x181c25785770842 0x21d44ab83df0c06 0x16143f980830986 0xd442c180d10ffe) (w 0x255e190874f0206 0xbdc13188870791 0xc5c149836b1246 0x2754442880912e6)) (q (w 0x40c4ab87ef03ee 0xc843a787f906a2 0x29443f742938b06 0x1ffc14987a30b16) (w 0xa4e06883210e9e 0x3441908a510e9d 0x2216202857686d7 0x180c30384b10792))) (q (q (w 0x2774261887507ca 0x1e8c50c87f30bb6 0xc6418b838f06a2 0x9c428682e70eda) (w 0x155c2a981d90056 0xf441e583cf0ff2 0x40c3f580d10fa2 0xdac3f783210e9e)) (q (w 0x21d2015c8030526 0x1fac01584df01ae 0x344190874f0ffe 0xac4e287ba8057) (w 0x227a015c7d11006 0x12cc26b40d18206 0x12cc29784d681af 0xc86080815e8527)))) (q (q (q (w 0x181c2af8a230ab5 0xe3e1a4802a86d7 0xf3e079810114e5 0x5823e8c0f314cd) (w 0x175a443c12f00de 0x8342b9489f855a 0x1ffc50687a292af 0xac1a2834b0f76)) (q (w 0x90c53484be938b 0x28dc3f384ad0056 0x27560418422938f 0xcea4e3c9c70fd5) (w 0x13445a49dd8456 0x57a45ac6130096 0x1fbc2088a69138a 0x12b41f184d90486))) (q (q (w 0x137c3f386130266 0x1ffc4e3802b0fd6 0x27d628d8a5a938b 0xac4ef853d0fce) (w 0x1db428681b1138a 0x5824e2c7eb0396 0x1ffc4e2815d079e 0x1fea1c7c803071e)) (q (w 0x271c015838f07ca 0xf3e3f8815e871f 0x80a3f8c6830441 0x5cc06c4297852e) (w 0x7dc4794173896e 0x218c19547fb8686 0x7dc17b831291e7 0x223e167888e938b))))) (q (q (q (q (w 0xb4611382d104c9 0x10c24e3c611066d 0x225a4efc45309d2 0x80a500c39b073a) (w 0xab410e4a198066 0x2012511c56f0ae6 0x125c2454a258a92 0x4c00a87208917)) (q (w 0x194224bc75d001e 0x24da51bc4b101f2 0x218c19449378196 0x277a52dc11914af) (w 0xc1c31680210c9e 0xcd2534c3050c5e 0x29ce49d83490256 0x18ba3f4c7e9060d))) (q (q (w 0x17142b04a758702 0x28962c88a248b8b 0x19ec08e89eb03d9 0x7b6349868f0c96) (w 0xe04182828d0c65 0xcac02284ce8cf7 0x11a41fb4a77823a 0x29ee08c832a94f3)) (q (w 0x1aca53ec0f90df1 0x64405b46b38756 0x4cc26c40b78176 0x130428188668323) (w 0x1a8c25283f494ff 0x1e4c2b885730b96 0xf7436185930d9e 0x1e444fd85570b6a)))) (q (q (q (w 0x7540e985990bfa 0x75c0e88007000a 0x18542c187950f12 0x2a0e08589449503) (w 0x175a44cc1411131 0xf741f886c30dde 0x155c2da898312fa 0x164c3c889fb0f26)) (q (w 0x74400281d30b32 0x1bbe2c1826d03ae 0x1be2207c40f1299 0x1e34256840f0486) (w 0x1bba207ca810dde 0x103c312878d1502 0x49437c440f8f36 0xbd41e746ef825e))) (q (q (w 0xf3e08187fb0686 0xf3c37780ff1289 0x1be21e7c34305ea 0x8a407c86ef9506) (w 0x25161a182f50676 0x2a160fa802704c5 0x2a16542813b0df1 0x32c1a1840f0662)) (q (w 0xcdc02986ee8663 0xbd44a280cb0662 0xccc54243318686 0xcc41a1840f0196) (w 0x148c0dc853e8667 0x1284395878f0ddf 0x172417185ef091a 0x74c4fd85710b66)))))) (q (q (q (q (q (w 0x1e442c284e303ae 0x1d1c207879903ee 0x184c3c6879d079e 0xcc619886110f26) (w 0xc4c48583ab1161 0xd0c17a87970662 0x128c25e43318666 0x185443385fd0a06)) (q (w 0xddc0eb81d50f36 0xcc41a182f5062a 0xbd454143318f3a 0x140c43a43338686) (w 0x21d6118895c879f 0x283a332c6110cc9 0x140c4834945895a 0xf8c4cc89078ab6))) (q (q (w 0x1e7430a85fd0946 0x25762a481d703aa 0x1e4a542c6150f39 0x162c3c8858912ba) (w 0x1e6420783310f06 0x16c336495d8f36 0x25740e881d30496 0x4ac1a283310f06)) (q (w 0x220644084cc8cdb 0xf6c1f185570f21 0x12840eb81d10846 0x194395805b081e) (w 0x74c125866d0e8e 0xcc43c1895d03a2 0x103e03281548663 0xc5a336c8b502c1)))) (q (q (q (w 0x74c195495d8c16 0x5437c4a8783aa 0x29ea544c00f0026 0x1be2545c1d503a6) (w 0x298c3128131024e 0x2a3e35486de951b 0x2a22548c1ef04bd 0x2a4e3cb852f0a62)) (q (w 0x2a5630a85230c6d 0x31254bc5bb0c59 0x26943c340c5844e 0x43c26e49a58662) (w 0x146c2fe832b0946 0x1d94272850d0a7a 0xf1c0d881c30f1e 0x1e7430a89a50732))) (q (q (w 0x1e6c0eb81d503a6 0x1e6454687470c1e 0x242c20083310f0e 0x183c3cb82e3018a) (w 0x3162cb834d0802 0x15f415e805314c5 0x31420083310c1e 0x43c744dd8b26)) (q (w 0x3143c184dd0a92 0x3162628a8d0e8e 0x13761988a8b0f0d 0x43c08c8a390e8d) (w 0x1e1c0ea81d30656 0x316062878d0662 0x27120c3c4b1030d 0x5524d2c34d0716))))) (q (q (q (q (w 0x25c437c49c58366 0x99c025880912e6 0x2694447859b04be 0x20260fb834d0f2e) (w 0x12c404802714f9 0x223c2cd826704be 0x1e5c1a681f7134a 0x135424e8a929013)) (q (w 0xfbc1f1872b0836 0x285c2b9805b00ca 0x75c0e98a87021e 0xcc43c384dd0f1a) (w 0x1e4c40487830b12 0x57a24ec799018a 0x162450b872b80b6 0x40c3cc80c50f26))) (q (q (w 0xcc43c38a87021e 0x1d1a198c8090f06 0xb32198c331093a 0x11c41fa86d70d42) (w 0x285c2b8857300ca 0x75c00381d31356 0x1d1c26e826d04d2 0x1e0c2c48331069e)) (q (w 0x1e6406287931012 0xfd436286d084d3 0x15c42b985b508e2 0x140e989fb0aae) (w 0x1e6c0eb81d1000e 0x9a43c8858509ba 0xcc63cc80c50f26 0x185430b88e70bad)))) (q (q (q (w 0x16d43ca878904da 0x15c4238879b13f6 0x1e442c281d70ae6 0x1e64062879304d2) (w 0x128c455426d83a6 0x155c1ed826d0bfa 0x1e442c283310e8e 0x1e64062879304d2)) (q (w 0x3160eb81d103aa 0x3f418583830ec9 0x1e140e881d501b6 0x16d41ee4269818a) (w 0x74400285570aaa 0x162c3cc426d83ae 0x1e0c1a9893c8617 0x199c364826d0616))) (q (q (w 0x1d940e5830901d6 0x2400281d50706 0x50c062878503a2 0x283c3c8830504d2) (w 0x3143c281d103aa 0x75c2fe84a304d2 0x2a043ce400583aa 0x9a60dc853c8013)) (q (w 0x2a22185c4a3141d 0xcc63cb85170a2a 0x1b0c35184670986 0x155c2da826d07b6) (w 0x1e24185879113f6 0x75c2fe84a50f2a 0xc24072876501b6 0x3143c281d103aa)))))))) (q (q (q (q (q (q (q (w 0x10ba185c0050e8e 0x162c3c987830456 0x2a543ce442f8b0a 0x1e0c17185ef0b92) (w 0x156c2a487930b12 0x16cc217879107c6 0xcc43c784950c56 0x128c18584bd0a06)) (q (w 0x1d9406d81d70bfa 0x7440ea830901ca 0x1e6400480c50f0a 0x1302198c0050e8e) (w 0xf8c483442f87c6 0xc2c2c28791097a 0x180430887930012 0x1e6418480db0662))) (q (q (w 0x1e142fe84a303a2 0x260ea81d7018a 0x1d1c0048a7b0f0d 0x2a140ea81d3000a) (w 0x261958786800b 0x1e140e881d50611 0x36c49f41d7818a 0xcc6291853c8617)) (q (w 0x19bc23485f311e9 0x13763088874893b 0x58a002c0050f35 0x29b2333c35300ee) (w 0x4cc00446a1824e 0x1e340ea81d3021e 0x1b3c3614009800a 0x260c136847107ea)))) (q (q (q (w 0x1c0e9858512fa 0x1be2003c799000a 0x8ac09c88c300f6 0x1e44003879314c6) (w 0x12b41a38a0f0486 0x75c06d80050f1a 0x744448426d8f36 0x3143c2826d0f0e)) (q (w 0x1e4400387928d8b 0x1e342568a0f14c6 0xcac087879b000a 0x9b43c381d503a6) (w 0xf120e9c6c501b6 0x36c50b805b0012 0x7540e987830612 0x260e880c50f0a))) (q (q (w 0x1c3148a3d0f25 0x283c3c889fb0f36 0x243a384e5095a 0xc14184805b01b6) (w 0x1e340e881d5142e 0x1e640e98783000a 0x1e3c780c50f0a 0x75c004c4ad1489)) (q (w 0x1e0c003858b0f22 0x143c6879903a6 0x1e1c7874e800b 0x260a062c3d10a8d) (w 0x161434841d18b0a 0x7564d3800683a7 0x22620ebc613133d 0x1654168426d8c26))))) (q (q (q (q (w 0xe3e2d189de85a3 0x2721e2c5850855 0x161c4d1409d8896 0xd86141836087a3) (w 0x15fa2a3c90d12f1 0x13ba2bdc57b0c02 0x162c41444ef8896 0x20439f457f8b12)) (q (w 0x1c440046c58f66 0x32c4a546c98f66 0x1be60f188908d9f 0x38e00280e313c9) (w 0x27fa0a6c0150299 0x22447647478b0a 0xc1415183590182 0x238c19582490612))) (q (q (w 0x1d3e002821505d2 0x1d3c12482850609 0xc223a7c21505d2 0xac174874f0036) (w 0x11441ee474f863a 0x1d3c1254765803e 0x151410a85870e9f 0xf442d2878383c6)) (q (w 0x1b7436383dc87a3 0x1e1e0f483088f0b 0x1e2610b805f0495 0x1c3a3c6c2150655) (w 0x44c26746eb8dd6 0xd6c193478f894e 0x4640a8479186b2 0x62e416818a8f27)))) (q (q (q (w 0x5540a980c114b1 0x44c2664795800a 0x1b411482628f2f 0x4c4093870c8f33) (w 0x1e762c587b68f37 0x5ea2e9c10b0ba5 0x6be0d681af037e 0x202608d82f10655)) (q (w 0x20a609380f102b9 0x138c43ac11911e5 0x2a0c305886a9133 0x146426048ed869e) (w 0x241e21a844107a6 0x24fe394850d0e81 0x58a4a5c22504b9 0x99212bc3bd04ae))) (q (q (w 0x40c1a782570106 0x223c4a5828084af 0x27c483844300da 0xe2c1c9860b05f2) (w 0x40c18d83170722 0x58a1c5c8ed069e 0xd3c0818253038e 0x1b446143bd8716)) (q (w 0x182c17c84bf07a6 0x23b41a78103062a 0x96c461488f877a 0xe2c1de888f04ae) (w 0x543994257869e 0x96e39e8013001e 0x3b21c5c4ed0dbd 0x149c31b40ed80a6)))))) (q (q (q (q (q (w 0x217c31c43bd8c36 0x1b5e36b83f690bf 0x142938529112d 0x23b630384c0911f) (w 0x112e29f844b0a79 0x265a483c00512b1 0x1431f494b800a 0x190e00286428c7f)) (q (w 0x1912327c0050c9d 0x143254645800a 0x1a4e00286928c97 0x1a3a34ac0050d29) (w 0x14324468f800a 0x1a2e002868a8c93 0x225a13ac00504e9 0x143464897800a))) (q (q (w 0x25660028a4a8d1b 0xd8a4b8c00514b1 0x1450a4363800a 0x25e6002899a92e7) (w 0x2802356c0050d59 0x143f44983800a 0x265e0028a688fd3 0x107a002c00503d9)) (q (w 0x1a1c10f41ed87ca 0x16143ed46878c96 0x192c349499b8fb2 0x268e3228716933f) (w 0x269614c82910bdd 0x1a44d3c63f0ca5 0x1a3c341821c9357 0x3c0098722843b)))) (q (q (q (w 0x10c24efc821002a 0x17e42b849e58c9e 0xe7447149fb8656 0x4e426b4a018432) (w 0xc2250ac4b50c26 0xa412f4a1783c6 0xd2419c4a3984ca 0x291630586030266)) (q (w 0x1bde35186f70a21 0x1f3a525c34f0dc5 0x18bc2fa8615060e 0x47e321811e94b3) (w 0x1b72481c3431205 0x2772534c5210a3a 0x40426149dd8c22 0x4641944a6d87ca))) (q (q (w 0x1ec253ec2e914f7 0x28d2540c58b05c6 0x2a162d785ab0b1e 0x1cf2543c52310a5) (w 0x2a144164a8985ca 0x1572546ca811517 0x245c11f45918b22 0x16b4442423f8206)) (q (w 0x1b4c1fb48858b5e 0x181432c4a938dba 0xba410a83269533 0x2a6e079815c864f) (w 0x2a760b080cb02c5 0x2a7e092812f0d81 0x28d2550c0651511 0x93251ac5af0b56))))) (q (q (q (q (w 0x166451a4aa3842a 0x58409886c0954b 0x2a944164aa7953a 0x1f241a78986954b) (w 0xb1412481d903c6 0x2aa607986c0930f 0x2a9a44cc2151131 0x25c2553c1630202)) (q (w 0x2a843d84aab81be 0x2abe10a88fa955b 0x932558caa1092d 0x2ace10a858700ca) (w 0xbd419e8985066d 0x2ad654c8206930b 0x1b0255bc6350659 0x58454e8a4b0252))) (q (q (w 0x1d74551805b038e 0xb9412d85871566 0x110c21f8439058a 0x96e3d887df154a) (w 0x254443385031361 0x180c13e8a9906ee 0x81c1df83129363 0x96c17a89851362)) (q (w 0x15941dc827d04f6 0x96e4248aa50a9a 0xcd4556812b0eb9 0xb14124824f041a) (w 0x2a940f185870772 0x26c612d87c90f62 0x78c4d8865d0fbd 0x161c162825b0f92)))) (q (q (q (w 0x2ac212dc7b1154a 0x93c10a87df0692 0x10e416281e30492 0x1ec42c38443087e) (w 0x2a2232ecaa504b6 0xd0424b87df1566 0x96c32e87c9069e 0x10e416287b1154a)) (q (w 0x58a12dc443087e 0x184c306465d8202 0xbd42d785b1095a 0x96e171825a8b63) (w 0x26c642084e51041 0x8340f18905138d 0x15ea482c24d049e 0x148c43a4a8987de))) (q (q (w 0x15dc106860f1026 0x2a8e2d785ad0af6 0x18aa36bc64f0dad 0x164c41b4aad8c2a) (w 0x183c4db4ab184b6 0xcfc1f78914936f 0x13442918820922b 0xfbc3ef88490232)) (q (w 0x26c42bc857b0c22 0x16bc2f6866b1026 0x125c12d88370b5a 0x19ae21c843f0886) (w 0xc4c12481e30f91 0xb140c582071502 0x10fc221884104f6 0x8341e183bf0872))))))) (q (q (q (q (q (q (w 0x184411a800d0c0a 0x19ac13e825b106e 0x96c41b8a850f62 0x2a045508904877f) (w 0x221411a8a850316 0xb143d8866b077e 0x17b41dc83c304fa 0x125c420825b106e)) (q (w 0xefe21c843f0886 0x17b619585fb1225 0x20b21dfc2e3077d 0x19ae0ec81e30aba) (w 0x22162d785ab049e 0x9ec2ae8a190ab5 0x58a482c5af0b56 0x224406d83bf0786))) (q (q (w 0x16c17187b10482 0x71c482818b130e 0x15e442e86110fbe 0x16bc1df88850602) (w 0x16b421c843f0886 0x96c41b82e30f62 0x19ac12443c3858a 0x16ac16283c3041a)) (q (w 0x2a342d782e30f62 0xf0e12d88371082 0x17f221cc4a70bf9 0x2ac41e140c5818a) (w 0x1b0454f88a28787 0x221608d84cc8cd7 0xee4308812b0679 0x1f241df825b106e)))) (q (q (q (w 0x3fc36043b98786 0x1440d740ff81e2 0x5720d7c01100aa 0x1b8c1ea80f10246) (w 0x3c61df81c7069e 0x101407883c30f91 0x15ea078c25b106e 0x14c43048a38b26)) (q (w 0x16042bb8255046a 0x20dc2d7827d0b5a 0xd3c1dc80f104b6 0xefc1e187c90206) (w 0x18541e7862e81e3 0xc54424837712a2 0x40c07886030c0a 0x9f41e187c9069e))) (q (q (w 0x14c4b040f1877e 0x9561a486f0846b 0x96e09380f302bd 0xc601880cd07a9) (w 0x33608c89cd1225 0xcda1dcc1011551 0x840f543bf85ea 0xa2c147855483d7)) (q (w 0x40c48786c08787 0x28d441643cf84b6 0x161c55745818b0a 0xbac176894a8de3) (w 0x19e4d3806690c3 0x24161f9811d12b5 0xc4a487c12d09a9 0x21ac1e7495b8c0a))))) (q (q (q (q (w 0x15c0eb43cf895a 0x28ca0ebc239046e 0x1854316423780ae 0x261e03786c092c3) (w 0xc124d3c505120d 0x14343bd49b183c6 0x28ce291853a939b 0x1ab2540c0fd02b9)) (q (w 0x1cf2542c0e701be 0x100425088130dde 0x2a8c246884109ca 0x16ac2d680f10bde) (w 0x1bbe42084e51092 0x148c3bd81051025 0x150429f85030a1a 0x1394250873d0372))) (q (q (w 0x14ea082c48d1082 0x16841c386dd0a0a 0x4142f74a8d8ff2 0x21242d585ad01e2) (w 0x30c088814e820b 0x20b42a285fd0db6 0x14242918387146a 0x6e42a0853f0a0a)) (q (w 0x1fe42d084a10e7a 0x3c42f7848d0c2a 0x210427285ab0b5a 0x212408287c905d2) (w 0x204a082c6ef106e 0x14fc28d852314ba 0x1394250873d0372 0x3c42f7848d1082)))) (q (q (q (w 0x2612377c5ab0b5a 0x1bbc3ef473d8682 0x21144108849020a 0x1bbe32786e0820b) (w 0x154e2ab86b50aa5 0xddc1c989cd10cd 0x273606f89e48d6b 0x18da51ac2eb0609)) (q (w 0xf7252ec5250b96 0x2562550c30901ce 0x249404d81b91462 0xbac176864500c6) (w 0x1fe42d086c71542 0x78c42084e51092 0x124c28282689543 0x1ba454683870dba))) (q (q (w 0x1e242da85b71542 0x16840f18747078a 0x18542728a5d0ff2 0x256a134c8491082) (w 0xe641a08985156a 0x148c44c88530fbe 0x9a43e486b50002 0x164c41687b1106e)) (q (w 0x4142c185990b3e 0x9ec4248821108a 0x4163ae884104fa 0x12c417e81351265) (w 0x85c1f981d084d3 0x1d760108556842f 0x1912499c2ad0d29 0x193a109c68f0426)))))) (q (q (q (q (w 0x18b24c2c113022e 0x1902546c61906f6 0x16ac2b04aa18a1a 0xe42f64aa38b5e) (w 0x1a022f6c1190076 0x6b2554c21f0d16 0x40c0824aaf9276 0x1b0407981049563)) (q (w 0xcd44b1815d046a 0x41c4974ab3820a 0x2ad60968104925f 0x267255cc20d0659) (w 0x208407888530d6a 0x71c4228105069e 0x20844248523020a 0x26762f885708d6b))) (q (q (w 0xce4335807310d9 0x29cc02782390c22 0x4ac0d681a9066a 0x10fc13e8349075a) (w 0x13e08281c70886 0xba418281e31515 0x1410a880880e7 0x840f181db106e)) (q (w 0x1684463830500e6 0xe741cd82e90ff2 0x24ec0d7857a80e7 0x164c2f784a10156) (w 0x10fc13f827d0b5a 0x41407885ab0886 0x6be1e88aa48157 0x11c40d6810f117d)))) (q (w 0x6bc41b85d50156 0x1314221843f0a66 0x21044108a950a46 0x21141c086950e3a) (w 0x1cc1cc8105038e 0xe742d086b50f92 0x39c8490736 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,1182075622925584638699248678375628351238979588),(3,548888),(4,15369691157),(5,9261292448533922095272),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,9076843046387410460847),(21,1491011),(24,896324638145159302),(30,981902380337037398),(39,129207515930792),(44,7932847631706153353351),(51,19948161548430509430849540),(57,1058393745416183849),(67,7674638254519052542072),(68,468430992672219143),(77,3837377657284981891077),(78,563017030409265229),(79,119860861567124),(86,8634058129426028748932),(87,69826370846779),(91,62870636581021727692275848),(98,14647264289761727758386),(99,74357461157846294518423702),(102,3247018808627530489881),(104,120960708944025),(106,1044962121572974728),(107,1108007568822427798),(113,14942159953224739758086),(118,122060220457095),(120,1925297),(122,118209647976595),(127,1058445428503257222),(130,1925272),(143,19949268380100378662846468),(144,269902968788186869195566759980),(166,8634058124478226407589),(181,932341890627543180),(185,8080475631340185878675),(194,1837529677708247086),(195,101167217836179),(196,468430992873758767),(197,1026940575633997924),(200,9076766473646994022553),(207,7674638251220450508936),(226,6789163011584847675537),(232,544992186539229222),(233,544992186538844167),(234,66526292500535),(235,1035946123473518759),(245,10773132750418941878293),(246,127556637491333),(265,17613609726801645310645872814238875652),(267,4464575992130506661895),(270,262460819745340580137078677510),(271,10847144907794660253702),(272,10847144912193109417990),(282,828754151395762311),(283,1108003719927357575),(287,846777897163423897),(289,118211594346631),(290,3246874677494522519559),(298,968374535937269908),(299,12148088985),(301,968375085223272584),(308,12282208403),(310,7932928714643804070023),(311,114362968227976),(312,37782953708079925550268453),(314,1806001728584532012),(316,8412562077158187901096),(323,968386083359326328),(329,135254628819094),(331,810740302977540228),(338,572024229395554366),(341,30239925592079),(343,14765629588),(347,1053947328648847525),(350,609136625549358428175966994566),(351,67102983767830900373586054),(360,1040432680737775752),(361,128655344148625),(365,468430992873914404),(366,15704998065),(377,3837107435808439205893),(389,14764515349),(400,828746454143139973),(401,12282405021),(403,463904850171043881),(408,4685909894469522219040),(409,100617462030469),(410,855785096552431766),(414,1107989974220185750),(427,122408425186410819356295234),(431,441397847553171511),(432,563007134804353069),(433,37480722140567033904218156),(437,70126147096801536703266948),(440,1108009767241474203),(441,12950091770787864870978),(451,119688342092277903713206338),(453,1801492083522560018),(455,15053034108739421585474),(459,9224371956933029675165),(464,174830805049398),(466,12818825270),(468,15705039020),(476,129202885140614),(478,69826371084375),(479,9076653869361651949734),(481,468429893160902701),(482,544994935452770340),(484,80273342496835),(487,8670938089730591629448),(488,463926290647785513),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(494,178125984538628),(506,1468220762757849094),(507,1468229558850871302),(508,11879301136),(515,999917328669024391),(517,1035945575865442438),(519,3246811622151467204625),(530,118210788319255),(531,463926292258414633),(532,14094540948),(533,486445941273698340),(535,125908847050900),(536,15053020595190753755202),(538,112709740839044),(540,549493036447842323),(541,113809252466820),(544,120406322233476),(546,12282306695),(548,15503966423),(549,436900846807654432),(554,8523702366),(558,127008023117960),(560,119860593524862),(569,314470018906910242585411444806),(571,118210855846020),(572,14765711556),(581,1071978770998018193),(587,981897982155882520),(590,38386973837479377350811680),(591,7563957791726800871560),(597,14631444600),(618,122060220711062),(621,14094073989),(622,8781695141208258961583),(631,563007134804615245),(639,562979093835128857),(643,4685909893919765954589),(645,995348850271780896),(662,3579082729849050365969),(666,4612122919274195189789),(668,815233455969321084),(675,8117396154281387950228),(677,15436906723),(679,247725470584791078),(680,99515802632220),(681,722988418740655753939327975428),(698,671084725137514504),(701,1071984270166769830),(703,1035953266741813289),(704,1058473463901921383),(712,8707903660214080315556),(728,129207046168757),(733,1639370194458083372),(734,4624854909797813294788254985568404),(738,8449626711987856973988),(739,130307430383788),(744,1648386740300070990),(745,109413554888838),(746,1648378493358686254),(747,1648386740299874350),(752,131407076245678),(758,3247018800378709876743),(783,14499708363666732302394),(785,16846110906),(786,14429888645),(787,135254360342735),(792,4612235513113438691357),(799,1751936540138848260),(800,3579091739248066535449),(801,1769950938648330244),(802,1787965337157812228),(803,3246811622151467221009),(804,1751958533056086060),(805,1823994134176776196),(806,127557309087877),(807,1842008532686258180),(808,7748447747163028619411),(811,115461875736723),(812,846777897163571333),(813,3285261),(814,828750302635163781),(815,69827377872990),(817,468429892825489444),(818,1040432681274720431),(819,761196308224704645),(820,1468220762757849127),(822,64986552030352146263359623),(823,4686022487208985485344),(824,3219739),(827,3350817),(829,563000534513369133),(831,3186983),(833,3252519),(834,3285287),(835,252559716987521837668862312452),(836,3350823),(837,1769972931565568044),(838,262462330902642123870004674578),(839,1783483730447679532),(840,468430992873545735),(841,1819512527466643500),(842,1842030525603495980),(845,1044943978355630216),(846,3285297),(848,127008022667411),(849,14352044320389790793794),(850,463901001544548359),(851,14499618272979467206722),(852,14794766178158820032578),(853,224305472905220),(854,144296838723706290810476723457673614475268),(855,468430992672694351),(857,9076626847213796319401),(858,15772065879),(863,3350847),(864,129202415255684),(866,75324599894032),(867,3252549),(868,657600871001948200),(869,3318085),(871,1108003719121903763),(873,3252551),(874,3318087),(875,30830486412040401280090116),(876,14942340130748496445506),(877,1787978535861379090),(878,14610298737421724516418),(879,1801489334743490578),(880,1837518131762454546),(881,828761847977156741),(885,2990417),(886,756688860172288040),(887,27204004155144888637243396),(888,3800484172986658979881),(889,3219821),(890,121508719468666),(891,262472305979671133941301526556),(892,454893802491289620),(895,80273342496875),(896,1044961022799061125),(898,756685010740740136),(899,1026900988382969956),(900,80273342496892),(902,80273342496894),(905,963850593599782998),(908,819735405523927094),(911,1035908187637710950),(912,684627416702812184),(913,80273342496864),(914,810728206269186100),(917,828746454143238153),(921,657604719426961424),(926,74357424264358147300638888),(931,4464575992129231691817),(935,2150192940648704088677855290245156),(936,70730683699002957085638806),(942,3837377684774584492037),(946,178128199131145),(951,569517405582540486678446145689),(961,3911173669917072728105),(962,32039854985043497856811012),(963,454892702778163205),(964,3837386660635610390535),(965,3984965149811403989012),(966,463901001544704022),(967,396364600662237203),(968,33539064520742),(969,3247018800378709966856),(970,26599172247387013847777286),(971,3468384250458863247379),(972,70124486763719268796407943),(973,968358042658701438),(974,756674014751826021),(978,1031414484554457148),(990,3984965149812410720297),(1000,15369183379),(1001,3837377668281373466665),(1012,2150098844208105591415719610859524),(1014,15369633928),(1016,14647174191377277050886),(1018,119860593524856),(1019,58830852235300),(1021,1031424932129874068),(1022,8560329705973257527462),(1024,80273342496888),(1026,8560329705973257527465),(1028,47832447107091),(1044,7932928713543084351635),(1064,3800466176732373336143),(1065,69827377741886),(1066,6383316631413488566420),(1067,69825297276990),(1068,846776247694598292),(1069,4612122919274195558432),(1070,1071984270166614182),(1071,572017629976780822),(1072,2150190453584401461496005454520324),(1073,423386749323337750),(1074,34088551882774),(1075,69827377725500),(1076,84122774044758),(1077,14094344325),(1079,101165338640520),(1080,495453140528439366),(1081,689133215487361064),(1082,3468384250457051414553),(1083,103915996545052),(1084,101715094208552),(1085,1062975421309026473),(1086,7932955736791659724950),(1087,127008023134358),(1088,4685968442364189663254),(1089,6936804533563641110676),(1090,3468384250458863493139),(1091,828762947488784519),(1092,1026887242541228128),(1093,84122639171612),(1094,1112492474403037332),(1095,2576128491667288936085707345477676),(1096,30240126828564),(1097,101715093651496),(1098,84122639777844),(1099,262470492037476332793191841836),(1100,36573806496007914122453017),(1101,846777897163399315),(1102,103366442524819),(1103,1648386740299874343),(1104,101167352062087),(1105,130857387475110),(1106,756688860038086696),(1107,707149264204234888),(1108,127557107761288),(1109,115461875736729),(1110,135254360342663),(1111,13758603411),(1112,7010591510958125162646),(1113,69825498669118),(1114,7932928714642126086279),(1115,7010483406423381401742),(1116,1040432680804884615),(1117,131407076188334),(1118,7932928714643804045462),(1119,4464548966684451979286),(1120,1044936279962468488),(1121,101166412513416),(1122,563017030140600349),(1123,32989040254996),(1124,9076816019291618558130),(1125,13758603412),(1126,84122707067025),(1127,127556502822921),(1128,828750302635278481),(1129,64985961599428849659052072),(1130,125908175495301),(1131,828750302903738501),(1132,9076798001593969991833),(1133,7896102784337878106254),(1134,127558718603428),(1135,127557107744904),(1136,15570935944),(1137,34088551882790),(1138,68725651243059),(1139,13540387581146570522690),(1140,274854729019115366590001463342),(1141,3837377684772437008389),(1142,124809335308436),(1143,32989040255012),(1144,7010550965915685666961),(1145,3468384250457051414550),(1146,4685909892270431813702),(1147,950343643813716100),(1148,74357571811289139212632212),(1149,3837377660034230853670),(1150,8560113493055814828164),(1151,38386973837479376612417561),(1152,563017029805252677),(1153,846777347407683748),(1154,31435871735624142365704199),(1155,314470321470415540720478142508),(1156,828750302635163783),(1157,128655545508014),(1158,828761849185280148),(1159,122060220711065),(1160,69825297104947),(1161,3247018815225137127449),(1162,4989965520064675247398296608243799),(1163,828750302635262087),(1164,108313439436965),(1165,855787295642878097),(1166,671084725137514518),(1167,30240126844950),(1168,3247018808627060588569),(1169,1044961022799282309),(1170,3246865665346995552261),(1171,8117414157133615890579),(1172,62870636653085369849487502),(1173,563000534983155732),(1174,572025878662783005),(1175,125908846616709),(1176,963862685744357416),(1177,15089936610131060293671),(1178,8117553784115428565140),(1179,999887088206897294),(1180,135254830145686),(1181,113260906021007),(1182,828755250907390100),(1183,702640713217318928),(1184,14430011540),(1185,68915560935102388437680260),(1186,15369691284),(1187,33249297426088779860983830),(1188,7674638264415596716168),(1189,2150190453584585897409895756611588),(1190,118210789040275),(1191,1044961022799421613),(1192,103915996954748),(1193,128655545450653),(1194,1062977070912282788),(1195,752158319288533062),(1196,3910970979345934680080),(1197,1112492474403037348),(1198,950360688592978068),(1199,824251100920053800),(1200,69827377856572),(1201,828750302635278469),(1202,13154549853),(1203,135254360244374),(1204,896273507364388902),(1205,9224227824150620029085),(1206,9076843046387409870919),(1207,8117414171977224265876),(1208,342311506240749574),(1209,4649056922774018572332),(1210,118210654806169),(1211,127008761372838),(1212,14647012062339038109700),(1213,815243901531111464),(1214,495453140528439334),(1215,8523251547150365376687),(1216,8523251547150365401238),(1217,2576128490155799620174094440783916),(1218,15089828501747556081668),(1219,1058430034870608004),(1220,127558718603469),(1221,101167352037526),(1222,69827377872958),(1223,8633932013791847317649),(1224,53198824209243672341971077),(1225,6752323574875737022504),(1226,4612172464368527310884),(1227,170161456337575601869779096912309474443270),(1228,15369732306),(1229,8486529194685113376822),(1230,554003234286264358),(1231,262463237744553761983627837444),(1232,3246771088105553330181),(1233,1652857348336697348),(1234,1071984268623061157),(1235,21104030009139818081447655068085469228),(1236,9224480049372071608498),(1237,19948751844240868136501252),(1238,15369691343),(1239,968371786755506323),(1240,454896551270432809),(1241,3579082729849251667993),(1242,3246865665347264126998),(1243,1071983720075550886),(1244,3579064696205866115094),(1245,1108003719927685270),(1246,1107986675685277846),(1247,34088551628819),(1248,34088551653395),(1249,14429905077),(1250,3246757575107312492552),(1251,8523251547150365376678),(1252,562980193548083220),(1253,103366375415972),(1254,17614096554156082120614521895129235460),(1255,14765236357),(1256,9076870068535266394319),(1257,562980193548083225),(1258,1044949475913965721),(1259,120960373399709),(1260,572010484896292931),(1261,3837386691973973729321),(1262,8523224525002509721750),(1263,119860593524832),(1264,120960373399685),(1265,122609976574072),(1266,262470492037476332790507159556),(1267,69822679752751),(1268,549493036112338997),(1269,247725470047715335),(1270,67074706038837),(1271,7674638256169058181253),(1272,936845490254913671),(1273,846777347407741088),(1274,118209782136927),(1275,92919001432212),(1276,101165338640532),(1277,4058752127205888016406),(1278,828755250437603476),(1279,3837386693623106936873),(1280,572013781216305199),(1281,7932924193449842868350),(1282,14899929223),(1283,1040449725517054102),(1284,876604),(1285,14314948152665208881180),(1286,544991084745760809),(1287,15369650324),(1288,3813528808743168235908076846284936),(1289,8389484636),(1290,122060220588179),(1291,454892702778335252),(1292,887308094182588581),(1293,1026887239990681641),(1294,6571768138067424754081498210271257),(1295,549493036112371767),(1296,118211393142934),(1297,727940178971584252433408524294),(1298,1040457421293019305),(1299,68725651243067),(1300,68725651234845),(1301,1108007568553951367),(1302,945850491023433876),(1303,118207634505848),(1304,69827176046639),(1305,4685909894469522219088),(1306,32989308690468),(1307,99516138307731),(1308,8560118009301034123397),(1309,127557241962632),(1310,8523364110746998505560),(1311,103366375415956),(1312,14430101639),(1313,1044962120297414791),(1314,968389931113570457),(1315,968361891083747464),(1316,15369732311),(1317,99516540985477),(1318,3984965149810598518789),(1319,32039854998555396720312336),(1320,125908846813337),(1321,968374535333118076),(1322,127008492937426),(1323,3468384250457521315862),(1324,810716658577932308),(1325,3468384250457521315865),(1326,572024229798355023),(1327,14765162643),(1328,486445941273698372),(1329,15503909014),(1330,99517145022617),(1331,15369142419),(1332,119687567288493311217205314),(1333,30239858483222),(1334,14765203589),(1335,184724061036560),(1336,720660063086346375),(1337,7600914342913118437519),(1338,563017029805056045),(1339,3247018815224130453511),(1340,1468229559052197894),(1341,391847256133091353),(1342,391847256133115929),(1343,7748515297857360601148),(1344,828750302903738518),(1345,828761849185247365),(1346,144296838723706290810587421937615168020501),(1347,572025878663061566),(1348,1071984270166507591),(1349,15772475492),(1350,68726724976693),(1351,262470492332655769768214151186),(1352,70124486754715918436475046),(1353,262474119257666047147430658054),(1354,572025879535558743),(1355,110016861820443817507520556),(1356,1112492474403037317),(1357,828750302635278483),(1358,828750302635253896),(1359,1058446528014901380),(1360,4612122919274195165209),(1361,129207985799332),(1363,8670938089729182343304),(1364,262474118076930293647676858374),(1365,2804215876716876439558),(1366,69827377856604),(1367,67102983902946036691419280),(1368,15772065941),(1369,8670825499740041642134),(1370,15772344471),(1371,4685972946511357853718),(1372,91813382119446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724971,get4 s2724971 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724971 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d441b83ef1145 0x238c42b8327041a 0x16b402787df00e6 0x1314221843f0a66) (w 0x208442484df0a46 0x1ec442086b50f92 0x29b454f8ab2809f 0xddc42288670a06)) (q (w 0x4141a480f1078e 0x1ce08281c7075a 0x12841cc810f155d 0x8342f788e30656) (w 0x16b404188c30b3e 0xd4c07885ab087e 0x1f7c1748105038e 0x110c21f853300e6))) (q (q (w 0x1ad43e48849098a 0x141444b404f809e 0x2ae284852c80e7 0x19120d7c51d0861) (w 0x86c4824327823a 0xaa41588570887f 0x13c2d888128a5b 0x1b0406d84da8b57)) (q (w 0x16c617382fd060e 0xce419f834b03ad 0x298c25682430b62 0x414099827d0732) (w 0x1f2402788130c26 0x100411c45ab8b56 0xd2419a84d9046e 0x9f40998613148a)))) (q (q (q (w 0x16c60278813020a 0x18941e78187130d 0x13c4098105069e 0x78c4a2882c879f) (w 0xba446380db060a 0x16c43ef83cf0f92 0x1ec402788130732 0x16c60828257079f)) (q (w 0x19ae06d89f70209 0x1b04106807704b9 0x43c09881270656 0x764335810501e2) (w 0x1f7c17488c7060a 0xd4c02788130b56 0x16c43e48105079e 0x4141a789f8879f))) (q (q (w 0x16c64db88368b57 0xf3c42488531089 0x83410a85b0879f 0x16aa2d6c5af0b5a) (w 0xcc4ba45ab9562 0x49c07f86c10636 0x4141a785ab0262 0xf3c1bb804f1026)) (q (w 0x16ae246841a81ff 0x16be08283491315 0x20b40f185450e9d 0xee408245b1941e) (w 0x20b41f18aa28773 0x404448820303c6 0x1f24082827b01b6 0x1f7c2d685b10f62))))) (q (q (q (q (w 0x21fc41b81d70b5e 0x3fc3e485a104fa 0x13c40987b1095a 0x75e0278813156a) (w 0x4141a9808310dd 0x9f60e58a8084f7 0x211213dc27b03ad 0x2a9c0e5877b0706)) (q (w 0x4c409386c100ee 0x1f240eb835304f6 0x204c08283cf01fe 0x10440ad40ff809e) (w 0x41426a81c7097e 0x13c409851b095a 0x1440d341d781fe 0x3cc1dc817b04f7))) (q (q (w 0x13540e381d701fa 0x204c082844304fe 0x4b407f851b009e 0x13e082804f1026) (w 0x160441b858b1515 0x3fe02785831082 0x22e41dc81c71279 0x21042c0883701e2)) (q (w 0x1ec41a9804f0b06 0x133a027c10501fe 0x3c64c2864f07e6 0x132c07fc4710cbd) (w 0x29e426541058a52 0x93c150822082f7 0x11412541d78496 0xee635b83a284ff)))) (q (q (q (w 0xf3e3f183411315 0x1ac2221c56b0bf9 0xa141c4c38904ea 0x168603787088b03) (w 0x15f22d6c7f10d1d 0xeac14045af8466 0xe9e0278339074e 0xc94179c01b05e5)) (q (w 0x6c010824e8b63 0x16a42d385fc8cd7 0x1ac6163868e8b4f 0x93a35ac61b0861) (w 0xd6431d46c18512 0xd240ae474f8c3a 0xb2616486b08ef7 0xb2415080670495))) (q (q (w 0xb2600386450d1e 0x922358c37b1469 0xb26003894b0592 0x18aa1b2c3650bf9) (w 0xec13f47b18bea 0x10401b824a84ff 0xa5a01bc27f099e 0x16342ad427f805a)) (q (w 0x1f2608d89be852f 0xa5a3efc21507ed 0x13c14042978a92 0xea602783a88503) (w 0x23e23a8c04f0ea1 0x13c48547f1809e 0x204e02789528ff3 0x3a15bc04f056d)))))) (q (q (q (q (q (w 0x13c169400f809e 0x4e027801285a7 0xb7200ac04f0029 0x13c05642dd809e) (w 0x2086027898e815b 0x47a027c04f0299 0x1d3208fc0070182 0x1c220a6c341069e)) (q (w 0x186450f482d8246 0x20de0e587728c33 0x282a420c00f0e49 0x5438448458c92) (w 0x7240e187289093 0x228e1748a7690db 0x210247cc2230ff1 0x1572420c0150026))) (q (q (w 0xb8c1e349058b82 0x54382490b8752 0x2245114953801e 0x263e2fa8304930f) (w 0x212600780131091 0x54a4c7c98f0c5d 0x3ec391405d80ba 0x5bc14049b781de)) (q (w 0x27e60c48896937f 0xa02481c1f71205 0x16aa1d9c3b30762 0x16ae0aa853f00b6) (w 0x254a4eec2fd13b9 0xaa410f49538026 0x287e11589c69417 0x230a51ac0cb0e49)))) (q (q (q (w 0x4ec3914a4580e2 0xa341824a79826a 0x4ec09a88009503 0x2a7e14788449517) (w 0x1acc3fc4aa38562 0x2a9e1d988b0954b 0x2002552c2f51549 0x242a557c1230252)) (q (w 0x15e2441c3931106 0x4640a74ab18bb6 0x2ad609187069567 0xc6c17b81ef0501) (w 0x5b40d54abb862a 0x2afe0dc8742957b 0x223a560c1230e49 0x15413d4ac38b6e))) (q (q (w 0x2b16156863884f7 0x2b1e2df83e10ac5 0x102a416c1291059 0x2b2620f842308f6) (w 0x157a565c5c90af5 0x48c3864acd8c02 0xe42b94acf8252 0x98c15a823a95a3)) (q (w 0x4ec3844ad384ce 0xaa44b94ad5826a 0x2b6653e8ad78656 0x6620bdc17b0a75) (w 0xfc44f24adb82e2 0xfbc5654add87e6 0x2b7e03089849597 0xe22558cab10501))))) (q (q (q (q (w 0x2b861ac83898516 0x1552571c60501b1 0x191a572c54503c6 0x6e42074ae78372) (w 0x2ba62ec857a881f 0x157a575c06f1001 0x15f2576c3e70402 0x1e744194aef80a6)) (q (w 0x1f0c2c5879e8f3b 0x2bce03289c495e3 0x11821fec3fd15d1 0xb5c4a44ae98bb2) (w 0x5c404a87f485af 0x2baa4a4c19b033a 0x17644e84aeb80f2 0x2bd624a884093a3))) (q (q (w 0x2b2a215c5870855 0x16344aa4acb841a 0x1d461d9875092ab 0xc1257bc05f02a5) (w 0xbc2af4af983b6 0xf9e03c83e702b6 0xff2563c599158d 0x113c4b843fd8b26)) (q (w 0x1e661a5879895f7 0x924ffc58713fd 0x164c4e840258c22 0xd8e144836293a3) (w 0x19a3c9c4e30f25 0xf3436b4067800e 0x23fe27088fe8daf 0x2a4a552c34d1549)))) (q (q (q (w 0xd344414a93879a 0xf361e68adc9107 0x2b92485c1c31215 0x70c4414add8b0e) (w 0x2b9603784209107 0xc220bcc17906e9 0x16143d6437583c2 0x207257ec57f0f56)) (q (w 0x20f257fc7a90b12 0x20f2580c7b70b12 0x1f12581c8330b0a 0x2072582c7c30b0a) (w 0xe6431e48899112 0x15ec30485c9067e 0x13341f7810f0afa 0x18f6291861111ea))) (q (q (w 0x1d6247ac13b0e19 0x2b02583c7570b0a 0xbb41844ac18252 0x2c2e01784c29613) (w 0x1b5a1f6c3ed1246 0x41c0ce4b0d88e2 0x163c46e4b0f811a 0xec36b4b118a92)) (q (w 0x16462a485908daf 0x2452285c5230a15 0xe642e4857b10ba 0x18f42f988570c6e) (w 0x201231ec6110a46 0x13c2402c3d907aa 0x186e29384a50c36 0xdfe1bc837f0d25))))))) (q (q (q (q (q (q (w 0x18f20b4c67102d1 0xc1a48ac22b0b2a 0x2a240664b1385d6 0x138c08c885f0b92) (w 0x1a1a42fc1191572 0x169c3454a89894e 0x87c3438681094e 0x742f6828b06b2)) (q (w 0xcac3c988c70552 0xac174889114fa 0x87e2718119063a 0x23cc2d3cacb1101) (w 0x3dc3924ab991fe 0x249e07b89269597 0x23cc266839d1511 0x46418e802b14b6))) (q (q (w 0x148c08c8ab894b7 0xb0c4df81aa9513 0x22fa4dfc47f08fa 0x2ae608e832b008a) (w 0x217a57bc11715ed 0x76c0024b158b26 0x114268400583c6 0x296e08c88f314b6)) (q (w 0xc7401582e90009 0x133c29086d6800b 0x129426646d7899a 0x3aa58cc527162f) (w 0x3ae003863f0cc2 0x1332330c4a71109 0x47e075811f094e 0x22161ce820f11c5)))) (q (q (q (w 0x27761a5812513b9 0x2c6e07981010e45 0x115e22b847f0025 0x130a23fc11d13d5) (w 0xc2c18649eb81b6 0x612185c1e30fa6 0x3a432541858d2a 0x26c258ec37f01c2)) (q (w 0xbb44b84b1f85d2 0x4644dc4b21861a 0x1e36174878c9647 0x2c961a980831185) (w 0x1e32593c1b51565 0xe6452b4b298232 0x2cb608c8ae69657 0x2cbe1a681ef0625))) (q (q (w 0x1ef2598c2a112b1 0x40c42c47bd87b6 0x2cce0d8891c90b3 0x279259ac2151241) (w 0x32c08649e5894a 0x2ce61cd8692966f 0x19aa59dc0370c95 0x225a2c0c0eb0b02)) (q (w 0x12c447b466b855a 0x193a59ec4bd02b6 0x2cfe2188a4f00c2 0x1c9a59eca6d1679) (w 0x3aa393c745036e 0x4ac3f84b418cc2 0x1c121a2c103068a 0x2d0e0e089ef13e2))))) (q (q (q (q (w 0x1f4a11fc34f047d 0x1f4e0f189b11642 0x2682590c0631309 0x18c49249a180c6) (w 0x2d1e22a8846968b 0x2d26536836b0975 0x175631b82b10ba9 0x130a42bc5f310ae)) (q (w 0x840754b4b81fa 0x166c1f189d4969b 0x46e08d832693ab 0x193a193c1010e19) (w 0x220a5a7c0e701be 0x1e043e788838212 0x16741f1841c96a3 0x23d609a88f496a7))) (q (q (w 0x15a6479856909a1 0x2d5625880f90979 0x2d5e211804d0831 0x2aca44ac8950ec5) (w 0x8344b44b5989c6 0x2d6e085872092d3 0x2d7624a849b001d 0x2d7e08b83f309a1)) (q (w 0x13423cbc4a70f2d 0x46406689470c6a 0xb8448d40cd89c6 0xd0c30883be96c3) (w 0x30407543bf8456 0x285c58e89b08183 0x18741cd863a96c7 0x2d9e099887e96cb)))) (q (q (q (w 0x1fde41581e30fed 0x15f620085970af9 0x134a190c0790641 0x4fc4fa4b69895a) (w 0x27d63ee8811168e 0x10cc24d85e11349 0x83c1094b4784ee 0x11ac2fb84ca8427)) (q (w 0x25e41954b6b8d5e 0xba406f80e70426 0x25f610c897c96db 0x2dbe2ff860512d5) (w 0xa025b8c3471161 0x642063c3b3018e 0x16742b141918c26 0x4e41e94b7387c6))) (q (q (w 0x6c0a74b758282 0xfcc490401b82a6 0x2ac21849218436 0x128416f80bc96ef) (w 0xb7e1d6887c817b 0x14d243ec38115f1 0x2d0408f4535836e 0x2be62828430823f)) (q (w 0x54c01c803b0ae5 0x2c9c2a841d383a6 0x1dc4024b4181b6 0xd2c11582630f32) (w 0x1fe455d407793ba 0x1b4c3474799869a 0xa24124480587ea 0x1bda4eec1df0856)))))) (q (q (q (q (q (w 0xdcc29546f788a6 0x2de6237889686e7 0x2d2a057c39b015d 0x19a42b74b7b8a2e) (w 0xeb419f46698ae2 0x19a25bec613027e 0x72c49e4b7f8da6 0x2e062f984ce927b)) (q (w 0x2e0e1a1822904b9 0xf625c2c101097d 0x135c515812711aa 0x190a46ac6070c02) (w 0x23944d84b8781be 0x26c44fb87b69363 0x228c3f2812b0b76 0x1b64534870f0c8a))) (q (q (w 0x201c4238541089a 0x18bc30b85f309be 0x3a4319898f051a 0xc041c18a5901c2) (w 0x17424fbc5210a1a 0x26411c82b30aca 0xcd40d681c5041a 0xe841d2812b0692)) (q (w 0x191401a88a30fca 0x29a435b8715053e 0x201c42386a7112e 0x148428d84df0ec6) (w 0x9341f980668133 0x1edc580894b0ae6 0x71641e8807108e 0xd4c03e859b04cd)))) (q (q (q (w 0x20cc1fc8955038a 0x28a40e380990b6a 0x18bc30b85f30be2 0x16cc4c7828d03b2) (w 0x296407080e90c66 0x1d0c28683010706 0x1f63b189f7036e 0x20cc58185b513f1)) (q (w 0x211c41e885116e6 0x17cc51484df100e 0xa340ec862f0c2e 0xe0c31985b3131e) (w 0x1e9441940998a1a 0x7160ec87b703c6 0x16d41e6807d0995 0x20f45b980991066))) (q (q (w 0x185c2f984df108e 0x18cc2d981d90c5e 0x3a407080e5038a 0x263c1808a5901b6) (w 0x5ea03ec50d0706 0x19143218a690da2 0x165403b87e514ee 0x76440388470b6a)) (q (w 0x164441940778aca 0x1d8c0e2807d00ee 0x36c07280e901c2 0x17d42f981d90b66) (w 0x18bc4c7863314b2 0x137c180850d0706 0x4068876280ef 0x6d45a8407d9032))))) (q (q (q (q (w 0x3464a280008133 0x13c57484951349 0x108c2508742809f 0x3941c1830c82f7) (w 0xe862708b22838b 0x108a1fcc0331615 0xa40b1459196ba 0x1e962708b268ba3)) (q (w 0x228e09b813d0e19 0x12b4019802f097d 0x27de29784609297 0x27e61d382fb0501) (w 0x6d42d58425029d 0x90c3f2442589ca 0x22543e888910e1a 0x36c25681d90ec6))) (q (q (w 0x213a2d5c945005e 0x1c3407b87810706 0xc3444887e50486 0x109252cc0db095a) (w 0x3e43c0870d0806 0x209c52c87cf0212 0xf8c42681d90b56 0x16ae4a2802f01b6)) (q (w 0xaf2501c1391405 0x145400742bd95de 0xcc4a04a598a2e 0x2bbe000876295d3) (w 0x822585c4c512ea 0x209c4a5879b15de 0x20f2577c7b7098a 0x25d41ed887f05b6)))) (q (q (q (w 0x76410480010ec6 0x1edc41984ad098a 0x21342d58aef0f3a 0x1c32104c8271296) (w 0x135c201860501b2 0x252e27984f909aa 0x25d641e8b0305b5 0x20cc25681d910fe)) (q (w 0xcc4514aef87b6 0x25d441948a395de 0x16ac451884c92eb 0x13cc06588ec9147) (w 0x94c230870d0afa 0x125424d80290092 0x10042248419083e 0x160c581860f14c6))) (q (q (w 0x36c4a584c28afb 0x6e40a98155021e 0x126c230882709ca 0x2bbe2568419092a) (w 0x22ee13b88bb1349 0x105445d86570415 0x1d0c3868aef0802 0x20c04080710ec6)) (q (w 0x167c256805b0052 0x86c57d8540882b 0x1f9427281b91122 0x9941a983470ec6) (w 0x195c3e7820b0522 0x20f40ec870d017e 0x1e0205fc20d104e 0x1454365898f06fe)))))))) (q (q (q (q (q (q (q (w 0xfe41ee87cf0a06 0xab405f801903ea 0x15542b9887108a2 0x11842a2884f0aae) (w 0x128424d883d0e86 0xfec2008403091a 0x105420f842307de 0x12b40ec88470b3e)) (q (w 0x824451857d1066 0x1c3205fc84d0b56 0x23d2104c89d0452 0x3744b8437f83ea) (w 0x6d441343f9829e 0x10ac10b85b507f2 0x43c0ec883d12ea 0xdfc3db83230f02))) (q (q (w 0x2fc40c84e3109e 0x19621bfc833109a 0xbd433288f50ff2 0x23d21bfc37f0682) (w 0x299a1bfc37f0402 0x1ff21fcc70d0196 0xd1c46144158a92 0x12402a84151602)) (q (w 0x5e220ac58300a6 0xa0423082fb0c42 0xa5c01289d10b7e 0x2c041d985490c22) (w 0xfe401981f903fe 0x23d20bcc583082a 0xd1c11582e31472 0x160c0bc879d1606)))) (q (q (q (w 0x1d0c4368a1082f3 0x54c4da80650f02 0x2f43a143f9821e 0x1d0a05ec1b100ca) (w 0x68441380b315ce 0x5440728781032e 0xa441fc81b1017a 0x1f3c08787b7040a)) (q (w 0x287c069870c8167 0xd1c51283b300aa 0xb4c161405583e6 0x2b9c11885df0e86) (w 0x68441384610502 0x65c28b851502de 0xecc08781c3033a 0x7fc0f880b2817b))) (q (q (w 0x5bc14f82810167 0xbc32581970d26 0x201c4238019005a 0x53c0d881c50f02) (w 0xc341c082eb05da 0x17ec267803b00b6 0x5440ec884f0612 0x206427187cf021e)) (q (w 0xa405940d391ea 0x1e2441e40b3805a 0xd1c48540bd817a 0x1a3c32280bd0f6e) (w 0xdec0598281053e 0x140c0b7898f0702 0xb40e1819d032e 0x36c06f80e711ea))))) (q (q (q (q (w 0x5e40e2878101a6 0x213c0ec8807108e 0xb63e7881909c6 0x25d44c783f315f5) (w 0x7e41a38a1f107a 0xc1417682e7061a 0xe3c31640b383b2 0xdc32780bd931e)) (q (w 0x133c23780b30f6e 0x17d42fd82ed10c6 0x213c0ec8807060a 0x1f3c087881909c6) (w 0xb414a83b306ee 0x2fc00c884d06fe 0xbb4078883c8167 0x133c23780bd004a))) (q (q (w 0x17ec43188ed1026 0xc1428187810bea 0x2cc2c1898f038a 0x201c00c8033005e) (w 0x2064271884f03b2 0xb41bb87cf021e 0x2ce42680bf06fe 0x133c078846f0179)) (q (w 0x17ec176886301ce 0x138c182830d0bea 0x80c02a883d017b 0xddc14a80b30416) (w 0x43c1bf87cf005a 0x206442781d9100e 0xf1a016c84d017e 0xc7417181c3074a)))) (q (q (q (w 0x1f3c0e28781068e 0x204a02ac1d9109e 0xd1c02a8295154e 0x213c3e781c50f02) (w 0x51c05e405583b2 0x160c106883d0496 0x180c2ad833f018e 0x23b431684c10b66)) (q (w 0x140c17385f501b6 0xc341d982051432 0xa541c6898f060a 0x7143c0880706ee) (w 0x1edc0ec884f0f9e 0x14f405a8abe8167 0x2a40d6851b08fa 0x209c230816f0502))) (q (q (w 0x67427c85030a2e 0x80c014802f032e 0x14f2054c27f0766 0x24944c280b5835e) (w 0x19457381b90156 0x1184233816b0e86 0x13e42818517104e 0x201c4238855033a)) (q (w 0x213c0e287810386 0x2f614884e303b2 0x31e3db840f104d 0x2e427e847d0a65) (w 0xe9405081ad034a 0x3dc38680c70e86 0xa4405e80db005e 0x9fc05981c30152)))))) (q (q (q (q (q (w 0x7143c080550f6e 0x138c42781d90f9e 0x28b202ac31d1032 0xb144f982950622) (w 0x2c04301820d0492 0xe944c0833d066a 0x1541a0831d03b2 0x7f43a840a98f6e)) (q (w 0x2ce1a08b010f3a 0x2e603281c90e85 0x2f60d884e302aa 0xcd410680b90495) (w 0x2f406d8a3f076a 0x7643db80a90166 0x2a602a83411032 0x22c419a87f90411))) (q (q (w 0x2a40f781f50766 0x213401680550682 0x2ccc55d402d817e 0xd341288225078e) (w 0x206408c84e3148a 0x213401687e5017e 0x7d41a6889d0e1a 0x25c202ac1ef0752)) (q (w 0x25d41e280a988a2 0x16c2f682d1107a 0x7640a7815301ba 0x206427188330232) (w 0x209a059c84d017e 0xd3418080b30132 0x1543fc83930f02 0x15601687e503ee)))) (q (q (q (w 0x25ca04cc4b10cad 0xcac47782a90702 0xba408c884714fa 0x1543e781d9109e) (w 0xb43f280bf1032 0x39c1bd821280ab 0x2244477887d01be 0x1f3c059c2e90656)) (q (w 0x213c0ec8807108e 0x107205cc7b70232 0x299a035c40500d6 0x1284035870d1682) (w 0xf8c4138ae70e86 0x160c580879d0402 0x138c05c87b70232 0x31e1f18098817b))) (q (q (w 0x29ac03189a30bad 0x2024124824b13f6 0x138c59a821507e2 0x128403540d38232) (w 0x5e6573882680d7 0x20f40d0c06b0e86 0x31c386803501a6 0x201c100859907c6)) (q (w 0x206408c84e303b2 0x6862c981a0835f 0x1334267846f1525 0x17dc2da84e703e7) (w 0xf7c2ab8559009e 0xd410381a107b6 0x1edc0ec8847001a 0x6862c985651066))))) (q (q (q (q (w 0x16d4273847f03e5 0x156402785f90bee 0xf6c48c83df0aae 0x13e2c9856503b2) (w 0x7ce0fd80990e19 0x81c014817902f5 0x164c0d0804f03e6 0x20cc08c884f108e)) (q (w 0x2e427180bd035e 0x34a027c7b71032 0x20cc027883d042e 0x1edc0ec8807035e) (w 0x15440c80bd0172 0x213405f802d0fca 0x13e25884be805b 0x150429e846b0925))) (q (q (w 0x2e6037870c80ab 0xca205ec02f0ccd 0x3f449e40d395ae 0x95c3e780770f02) (w 0x20644278353104e 0xb43b1884d017e 0x1f3c1a7815c82f3 0x21540b680b882f7)) (q (w 0xc0403b82030f02 0x209c0ad817b109e 0x21340bc802d0ec6 0x25ca05cc0bf1032) (w 0x3ac40487c9041e 0xba4182887d08fe 0x1f3c3f280771122 0xa40ac834f0692)))) (q (q (q (w 0x76442380b90032 0x5e43db802d0ec6 0x20644268827109e 0x1dc3c040b9817e) (w 0x2064427889501fa 0xb43b1884d017e 0xb4567876280ef 0x23bc43e80d2817f)) (q (w 0x58a075c10f05d2 0xa407587e50692 0x1d8c0ec8847017e 0x1dc0bc87b7005a) (w 0xd3c2e840bf909e 0x2fc3e78acf0ec6 0x1dc05c802d0ec6 0xb43b181c7104e))) (q (q (w 0x1de1a4866c805b 0x2e1205cc2e304bd 0xbf438680bf87ca 0x12b41218b670ede) (w 0x27f412d832681d7 0x90c09980eb0106 0x12544fb40eb895a 0x100c0768ae51152)) (q (w 0x20c12d859f0e1a 0xf9406a8ad281db 0x20c13180ed001a 0x118206ac0eb0b3e) (w 0x106c27984950936 0x285c41940ed8976 0xba426a80ed07c6 0x1c3406d88950806))))))) (q (q (q (q (q (q (w 0x3ac3f2825b02be 0x3b63b184ad0f36 0x1f3c41981e30495 0x1bc38681870fa2) (w 0x2c0410a80ed00b6 0x2fc3cd887f107a 0x3ac3f280d50f6e 0x137c3b18819095a)) (q (w 0x356016884d09ca 0x1d8c075c4e51099 0x118427988d501db 0x181c25d8ac7135a) (w 0xf8c016859911ba 0x5e626f884c82b3 0x12f20acc1591032 0x55c0f6417b8a2a))) (q (q (w 0x10042c9887f0f36 0xf6c4ff41a1895a 0x6841e8883c835f 0x20cc06a81791032) (w 0x35418e835502b2 0x1d8a0d0c23d0602 0x6843f280eb0692 0xd4c06a40eb81aa)) (q (w 0x3ae07680eb0f6e 0x2882076c35101d9 0x1e6c4a58461015a 0x41ef84b90ec6) (w 0x3b43db8b0b00fa 0x12b407587cf0c4a 0x3540ac81791032 0x79425389e480fb)))) (q (q (q (w 0xc3206ac5570bfa 0xf52075c2850506 0x1c92076c02f019e 0x49c26c415980de) (w 0x10cc21e851882f3 0x2b41fd800e8343 0x11f422c8840815b 0x9dc10541f389e6)) (q (w 0x143444584bc83f3 0x3ec0ad41fb8a06 0x4c4093872481f7 0x816006810c8403) (w 0x82632f896d0995 0xa5a128c4fb0c19 0x7cc20c425b8b7e 0x135212fc4490802))) (q (q (w 0x7cc03d8071146a 0x150213fc419083e 0xa463a5828389ca 0xa5652485030fa2) (w 0xa5422081010521 0x210428a8769036e 0x1234250849b0e5e 0x9fc20189ad0a06)) (q (w 0x9fe1f189451492 0x1cbc27281b902a9 0x275402d80810e96 0x251406d827f0846) (w 0x1f142c4879f07c6 0x160c1f18a4904be 0x13940dc815284bf 0x20c040874b0e5e))))) (q (q (q (q (w 0x21fc087845d00b6 0x29b4100427f895a 0xa5629788408523 0x112413f849b08fa) (w 0x1f0412f8b0515e2 0x140c01784c084bf 0x16cc2e08aad0406 0x152414b855f0f9a)) (q (w 0x105c261427f8b1a 0xc9e30988d88623 0x6d43a5812d01ad 0xd4630785150ed2) (w 0x183c0f9847b16d1 0x21041a8854086ff 0x7cc281848d06fe 0x1f3a1a8c7c108b2))) (q (q (w 0x1efc29d837f8a46 0x1f04281848d06a2 0x137c22487be86a3 0xd460f987c106a2) (w 0x11021c7c45915e9 0x103425f80f30202 0xe3e1c784ad0806 0xe3c26a80bf0401)) (q (w 0x137c3a587bf095a 0xe3e3e081f309ca 0x83410a8b250f3d 0x16cc2ad87c303a2) (w 0x35c3e78601155a 0x13d409683270f72 0xfbc056840d0826 0xd443e281f308b2)))) (q (q (q (w 0x7cc48787cd0a06 0x7ce0dc854081af 0x1d2c250872f0f82 0xe3c281848d01ae) (w 0x1f3c51987c081af 0x12341c780d70f7e 0x170414b40d78a06 0x35e06b87ca852f)) (q (w 0x11f425d83df0529 0x12b406b829109aa 0x22604486a481af 0xa4629785311081) (w 0x23da14ac1370e49 0xa4426a432780f2 0x281414a4351825a 0x175431d438f89aa))) (q (q (w 0x18ac551865e874b 0x1854429886706b2 0x71c1a98234876b 0x1b61a9806d1186) (w 0x281a11ac5e10bdd 0x4e419d43f98812 0x2d4a204c61305fa 0x2a5a206c07107fe)) (q (w 0x104e30a826b0e9e 0x10a425d85170219 0x4426a829107be 0x4f42568403001a) (w 0x106c1ef8290882b 0x1bc09880d709aa 0x80206bc403082a 0x10a41a8441580f2)))))) (q (q (q (q (q (w 0x1f0c2a2857307de 0x1f143e880f3042a 0x1e443f879f0e4a 0x105425680d70106) (w 0x1dba1a8c7b904be 0x1c941a882fd0692 0x35c041807910fe 0xd4620a87cb095a)) (q (w 0x80408083e51281 0x3cc06b87248403 0xd440e3815b0202 0x222c45342018402) (w 0x41c56543518ed2 0x145c3208768882b 0x1d2c14884e50a06 0x1f0428d87cb0402))) (q (q (w 0xa5609e8294882f 0x15620bac175135d 0xabc148441d8516 0x13e45714291882e) (w 0xe3c14a80ad09ae 0x12b406b83e50e4a 0xa4625684bd0522 0x139429e81b50769)) (q (w 0xcb4177866a852b 0x147c4c1898d0652 0xa4425f438f852a 0x14b431c4291895a) (w 0x12b42148290882f 0x16ec2a286188523 0x263436f87c5120e 0x260c38781110c1e)))) (q (q (q (w 0xd5c1c784d70d52 0xa54147851b0a3e 0x13143e387bb155a 0x8043a587cb095a) (w 0x35e06b8414871f 0xa44230c50d0ed2 0x12e41c788668973 0xac43a7839e871f)) (q (w 0x1af430a863b0cbe 0x118414a44b98db2 0x1ee430984d70a36 0xa4425687c7071e) (w 0x1f04100874b088e 0xfe420a44618f96 0x29740da87c50ed2 0x12b430a84610cde))) (q (q (w 0x8043a584e50522 0x11863e687cb0f82 0x6d43b4813d0829 0xa52260c2010e96) (w 0x13040a744fb8a1a 0x118408787c109ca 0x36c3e582010e96 0x14541cb44618522)) (q (w 0x35e06b8290872f 0xe3a008c0110409 0x1f342928aad089a 0x1ee4281853d1366) (w 0x43c25684d70c26 0x6d414880db029e 0x1f2c27280d70ed2 0x1402102c2010e96))))) (q (q (q (q (w 0x2b410284bb0062 0x12b426a84d70bfe 0x6d40a7810f08c2 0x36c3a584e50ed2) (w 0xa4406b80110f96 0x13ec3e640318402 0x35c3b480310a36 0x1f2c100874b0f8e)) (q (w 0x145456d40318f82 0x8160bb89ae81af 0xa461f28b7514c5 0x267a1c7c13114e1) (w 0x6262a2818903a6 0x21ba0e9c0e7170d 0x11a45b54461825a 0x148c24e853e88d3))) (q (q (w 0x39c00e8890893b 0x24ec0d244c1924a 0x13ee17d816f067e 0x13f63a980e50ee1) (w 0x261a280c01f07b9 0x14ce26884cb0bee 0x156630884050b5d 0x194225bc4b71191)) (q (w 0xcbe17a8315065e 0x8c426e82c1067d 0x262400a42c18c22 0x274400a433f890a) (w 0x117e2af855d08be 0x18843fe833f0af1 0x152417a84b10c1a 0xc3c22f433f8c22)))) (q (q (q (w 0xcfc19780cb1302 0xdc41b6862106de 0x152430884b10c1a 0x253c140432f85ea) (w 0xcfe19785490462 0xcec140830f1209 0xcbc17a80cb0582 0xb063088549067e)) (q (w 0x7f42ae829b0631 0xcbc19f82c11562 0xa6e17a85490c22 0x15dc1198aed07a9) (w 0xa6c2a486110af2 0x156c2f184188583 0x156457683e307aa 0x163c14d85490582))) (q (q (w 0xb060fe85c48537 0xecc3fc81fd1395 0x12ec28a8010865f 0xada19fc4af097e) (w 0x3e45ad42b785f6 0xa5e1f1829686df 0x27121b8c359153d 0x2bdc322445f81ca)) (q (w 0x227c43844859342 0x282c19544dd83a2 0xd1c35945598652 0x214c158865e8abb) (w 0x15e60b781aa8aef 0x5d220ac1090829 0xeac5b8417585fe 0xdbe081836e8afb))))))))) (q (q (q (q (q (q (q (q (w 0xb7a2c6c391165d 0x164c03542df827e 0x5e625a817880d7 0xcba1cbc4af072d) (w 0x4bc03b432f8756 0xdc62d1837080ef 0x6121d5c4e11659 0x161c4ee41858b4a)) (q (w 0x16ae06f8b08896b 0x2a22240c481137d 0x115425c45af89c2 0x6262c281888973) (w 0x20c2157c0f7055d 0x2a422e0c83b0b0a 0x8ac1df83b305c6 0x17161bb8960877f))) (q (q (w 0x17461d98347143d 0x5ca12dc3e104b5 0x162c3da417385fa 0x149c1d245d59062) (w 0x177e35a871d0862 0x924144828512c1 0xa3447741dd83ba 0x1c622f0c38112c2)) (q (w 0x6461ea83d70322 0x178e40d89ff1039 0x119604a85c308c9 0xcde1a083b3066d) (w 0x6122a7c54f0491 0x14ec48382b108da 0x248a2e1c8530cbe 0x4c439145ff8b1e)))) (q (q (q (w 0xd641944127824e 0x3dc52f435b86b6 0x3fe23780fe8c83 0x6060c0818310cd) (w 0x60e236846b0cbd 0x3ea32bc34d16c1 0xd944e040fb80f2 0x192431f82ef0186)) (q (w 0x8414685530cf2 0xd962a282db14c2 0x2e61a681f70171 0x2040a981b90e81) (w 0x15b4440463f80b6 0x46406685230ccf 0x74c44840cd89c2 0x6d43bf88830f9a))) (q (q (w 0x1adc40186430036 0x187c221466b8746 0xe8c25386b7099e 0x138408c831f0cd6) (w 0x148c427431f8432 0xc7a221c11914ae 0x1984335431f8a3a 0x1ed44908119063e)) (q (w 0xb6a18fc0cd0432 0x20c42a285550152 0x54c02d825d03ee 0x1dfc0da87a501ba) (w 0x23bc3e6834d1106 0x83418f835905c6 0xc7e3da89210232 0x202429182ef0cd5))))) (q (q (q (q (w 0x27ec15888750656 0x1ed44908119063e 0xcb608c832c863f 0x2e218fc31f0885) (w 0x189440b44438b36 0x1e42d0461f89be 0x1b8c48b87088b43 0x2c74448466b830e)) (q (w 0x31c101466d91de 0xa5c58880750e12 0x20ec2ea83e300d6 0xf8c21187b50b12) (w 0x1ae25085d50b06 0x1c24257802f141d 0x107c24a84051092 0x2c443e885a10846))) (q (q (w 0x26a203ac25b07c6 0x212417d8621095e 0x184401289d10502 0x9612d82970a92) (w 0x1d8403583ab0e81 0x20ec01287e300ea 0x160c2ea87b50b12 0x9415e406b904a)) (q (w 0x183c200854914c6 0x20ec0358817018f 0x1ed42c185d50b12 0x1d842d7882480d7) (w 0x1f8c063881700ea 0x272a012c84f004a 0x40c335407592a2 0x5b404f40c794ca)))) (q (q (q (w 0x1684258865102ee 0x106a14bc10302b6 0x133c1f782bd96ba 0x21ac40b84a3095e) (w 0x20b4096861f07ca 0x209414b810f02ae 0x31e0e380c71096 0x2e0a0abc2f51179)) (q (w 0xa5e2be87090092 0x2982160c3e90581 0x2c840aa43e98b0a 0x3f40b145a1829e) (w 0xa7423185c68bab 0x16dc1e18960853b 0x219c0bf83b48787 0x137c282861b0a7a))) (q (q (w 0x148c2bb417f8a46 0x1514483841688c7 0x1d2c10087be8b8f 0x1c7230fc4e509be) (w 0xc43e746219266 0x73e0e788d08ca3 0x1e542d086cd0a01 0x130a2d0caf712e2)) (q (w 0x1c041b543eb87d6 0x18541d2466b8c0e 0x19bc36c871b0a46 0x18542b287bb0f8e) (w 0x138c3e685090a0a 0x1f2c271853d0f96 0xdc431746798a46 0x1e7a1b8c615155a)))))) (q (q (q (q (q (w 0x1a140a48221048e 0x1aec2688035088a 0x3fc39282850516 0x12e45878845073e) (w 0x1eec3e3837706b2 0x214c0d884e3063a 0xa163b482690f96 0xa341448221048d)) (q (w 0x1adc35d868b0d0a 0x25545784221873e 0x1f2c123824d03b2 0x162c0eb42478f3e) (w 0x190c33f85bb03ca 0x75e34c86970de6 0x91c10685930c79 0x88413581d7059a))) (q (q (w 0x3fc26881170292 0xa144b085b30f2e 0xdc428185050a12 0x6e4397846310a6) (w 0x19e42b28523036a 0x1f343e387bb063a 0x24543cf87cb09c6 0xdc4282850911d2)) (q (w 0x6d454a846310a6 0x1eec3e385230cf2 0x1f2c3e684e30aca 0x1efa0a4c7c10f9e) (w 0x5263e781490062 0xbf411983210e49 0x214c1cc8339066a 0x1f043df85230c22)))) (q (q (q (w 0xd243e782010f9a 0x1d2c09581490e96 0x14344d941498292 0xd4407d815883af) (w 0x1da41348769037e 0x6fe00d83cc82b3 0x142429d844d0c55 0x80632887be83cb)) (q (w 0x14f4328837f0f7d 0x1f34286861f0362 0x8863e581c30ed2 0x27c20acc12b02b1) (w 0x10ba123c2e50942 0x1f0c2cc83e306d6 0x168406d802105b6 0x91c39781b9081e))) (q (q (w 0x1c94222879f0b12 0x5243e287bb0032 0x142428187cb0c3e 0x5643a5876904d2) (w 0x1f3a142c7cd0a1a 0x10c426585f314ba 0x1e5c142864f079a 0x1f143dd87c716be)) (q (w 0x8843e5861f0292 0x5643a585050a12 0x5261bf87cd0a1a 0x794317817f0971) (w 0x1eec3e381830c2a 0x187c29d87cd063a 0x5241bf87cf0f96 0x23a20a4c7c10402))))) (q (q (q (q (w 0x148c47f889901fe 0x12d20acca9508c6 0x8064c188e9042a 0x11b425181fb1465) (w 0x5643a58201020a 0x2a5423187bb0f8e 0x1efc29181e510a6 0x18540a487b90062)) (q (w 0x1f120acc7cb0c3e 0x41452e84a304fe 0x1efc30a87cb0c3e 0x77432741fb8062) (w 0x23a42188215087e 0x118c3dd81fb1306 0x7944298661152a 0x1f0c1f186150a46))) (q (q (w 0xc43df817f02b2 0x1f2c0a487b90c3e 0x1f043e7879f0f8e 0x180c251820882b3) (w 0x1efc3e7827f0a46 0x97c3e283e30a92 0x5642c1858915e2 0x1f0430f879f0f9a)) (q (w 0x16bc3a541598f96 0x2b020eec1490f72 0x71c4378267017a 0x5640ee83530106) (w 0xb8c3e080310f7e 0x7e205ec1590b3e 0x2b2411d83e507c6 0xd4c0368b2504ce)))) (q (q (q (w 0x20c2cf814905c6 0x15a406688f280db 0x1f14036874b0232 0x148c0ac861f017a) (w 0x1ee43e080310f7e 0xc63e787cb0292 0x1b608c8ab710e9 0xc205ec20f0a9d)) (q (w 0x113c48041498ff2 0x1d407c829682b3 0x1d617187fb0666 0x254407c82250e11) (w 0xb9c18983171506 0x464221820d0656 0x7dc1a680c70ec2 0x1e6444e853883bb))) (q (q (w 0x13a0fcc34d0ff2 0x15ec38485d30822 0xb4411385db00f6 0x170417188b903f2) (w 0x1d02027c34d0b06 0x16c04081530366 0x9720fdc5971182 0xc7c31f81d905c6)) (q (w 0x4640ee804f104a 0x31c3b084e3047a 0x2b5419a4209869a 0xd3417a858d0766) (w 0x20ec10487e30666 0x77403a87e28413 0x148c412407583ee 0x89c0fc41dd909e))))))) (q (q (q (q (q (q (w 0x16342e8420f845a 0x774595422185ea 0x53c0d987410cae 0x1e6406d81090efe) (w 0x1f8c08c84e30ff2 0x89e06387610442 0x6c41e381fb10ed 0xe6402286870036)) (q (w 0x295c26888750cc2 0xd3411e84e31006 0x31c3b081190aca 0x89c14f82cf03ba) (w 0x77610782210fc6 0x13c4fd806d109d 0x464106883b09c6 0x77410480c70ec2))) (q (q (w 0x8a40fc404f80ea 0x82402787e30446 0x11a4527404f83ba 0x19429f85070896) (w 0x209429181b502aa 0xc8c3bf88031086 0x1d8427187b500d6 0x213c51f80db018e)) (q (w 0x196438482331076 0xd043fc889d05ea 0x1f8c56a83ce80eb 0x1fe432c807503bb) (w 0x1d63f182f50682 0x42c18b8033097d 0x1f8c17a834103ba 0x1f8c17a83370c06)))) (q (q (q (w 0x7ee0e4899083bb 0x1c22104c20d0495 0x8861a0820f830e 0x19411081fb0e81) (w 0x1ed40ec820900b6 0x8bc03580c70ec2 0x14e20fdc2b50576 0x7ec18b420981f2)) (q (w 0xd0417a822f0412 0x1f8c03a827703ba 0x2ba418b40759096 0xbd40a08a530412) (w 0x8dc10441dd902e 0x184c0ee833b0fe2 0xbd403a8817095a 0x209203ac7e30682))) (q (q (w 0x20920eec4e3164e 0x20920fdc14f036a 0xc4c0fec1fd0002 0x1d841d783a90ff2) (w 0x31c3b081dd018e 0x77606d81090efe 0x1d40ee890d0751 0xb0400041dd8f6a)) (q (w 0xea414988250026 0x36c0fd810f1376 0x7ee26280c70ec2 0xea43fc81fd0635) (w 0x13140638761075e 0x34441241fb83f6 0x13140fd877f0212 0x205a068c0c70ec2))))) (q (q (q (q (w 0x31c3b080d114f6 0x139441240d18732 0x31c3b080d103f7 0x7f6435870881a3) (w 0x182430582f901a2 0x1ed40ee860505ce 0xbe40fe40d180ea 0x116428c41dd8c16)) (q (w 0x244c1f7841b03fb 0x12b427a881709c6 0x1682110c7610946 0x89e2ab855508a2) (w 0xa40198221097d 0xc5c18a8393018e 0xcaa014c20903ba 0x85419683a305de))) (q (q (w 0x46426686d70a46 0x163c012403380c6 0x1af42638032804b 0x83a019c0e310ea) (w 0x151a014c0750052 0xa6014820903ba 0x38e06381fb0ec1 0x1dfc20183e30849)) (q (w 0x209400080db0212 0x25140638761098a 0x1ed426288250002 0x77601480c70ec2) (w 0x53c15880dd0065 0x2cd419689fb02a6 0x6d408c8803042a 0x9041134033904a)))) (q (q (q (w 0x1b5c17385f70656 0x18c06d80dd1286 0x944188153029e 0x20940da80331076) (w 0x46403587b51006 0x77440b80c70ec2 0xa4006803501c6 0xb741e3402580ea)) (q (w 0x73432387408053 0xc5417b80290362 0x9443b877f0212 0x38c0ee88170232) (w 0x31c3b087b501a2 0x8c3c2402580ea 0xa60948ab48047 0x1c1c257836901b1))) (q (q (w 0x28c050818b0502 0xa02019c1a5014a 0x28c0c5839706da 0x24404780a50346) (w 0x9a409d870680d7 0xb0c10688748147 0x1384409838d05a6 0x12f4257818b090e)) (q (w 0x1f640148757032a 0x1ac0d5851b0146 0x23c04681930066 0x1ae048818f0382) (w 0x203409e81370e0d 0x704019881b00d6 0x64c0468091011e 0x14bc0c54033831e)))))) (q (q (q (q (q (w 0xea4019406b8a62 0x145449a4033811e 0x2042de835481a3 0xbfc17280bb078e) (w 0xb9405d40d98e0e 0xa405180d90092 0x3660e0816f034a 0xa43ab84e110e9)) (q (w 0x9a40b687d9034a 0xb0c106804b0e0e 0x36414082d30176 0x121c23e881b101a) (w 0x294046851b00d6 0x70401980d10316 0xa604783a90122 0x12402984810175))) (q (q (w 0x6b4169816d0e0e 0xea401485790356 0x704068818b014a 0xcc0468091011e) (w 0x17ac13083548053 0x82c01980b7078e 0x3f40298049011e 0x2840d281090146)) (q (w 0x70404680f70e0e 0xea41728029031a 0x23c44094029811e 0x20ca019c1c1031e) (w 0xddc281883110ce 0x70407b81970332 0x204a014c16d0052 0x1bc484406b875e)))) (q (q (q (w 0x24640289da811f 0x23fa050c0db062d 0x1944ac40a38ada 0x36608384da816f) (w 0x2da071c0eb12b1 0x168c14488850f22 0x2b743788b1f0496 0x2de10a81e30b0e)) (q (w 0x19d40dd84910b75 0x3ae34a86490e22 0x178442981e51305 0x18144d7413b8c2a) (w 0x4dc07b816d1272 0x148c06688748317 0x6362608978819b 0x173410c89e70565))) (q (q (w 0x231a0c7c39d0556 0x1af407383a306f6 0xfc40f286d9079a 0x1e5c45f85f3094a) (w 0xcac10c8a7d099a 0x2ca0c9c2e90232 0xaa41c440b383c6 0x656195832906b6)) (q (w 0x140c31487bd0985 0x68e1ff8418832f 0x239205cc8f90171 0x6ae27f83830a1a) (w 0x6920ddc01d1355 0x10e20d2c1a90912 0x100432641cd85da 0x12419a41dd8b26))))) (q (q (q (q (w 0x17244c6404b8096 0x494079877a83f7 0x83e19180308413 0x2584110c28d0619) (w 0x204c4b742278702 0x8de0e182d505ba 0x8ee0da84e50a79 0xe1a05cc0b91205)) (q (w 0xe141be890716fe 0x16142a08867013a 0x1f9c407880d0a8a 0x149428f85230c2a) (w 0x167c1df80b91386 0x27d40da84e50682 0x16ea04ec31d0a46 0x2e622684930dd6))) (q (q (w 0x36c5568541081e 0x15341bb8385147e 0x2744c980010c5e 0x6d411d85230a4a) (w 0x27630a84e50062 0xb7439e8b6f0e51 0x6c41e382d505ca 0x103c14780b90a82)) (q (w 0x28fc06d832f155a 0x18bc2a6829b06ee 0x13941a089930002 0x8ee29285230c2a) (w 0x270c4f983930ee1 0x9740e1877084bb 0x148c11d82e31386 0xe4c0e189f28477)))) (q (q (q (w 0x97e3bc829484bb 0x9de01882e304ba 0xb5416e8b6f0e79 0x9fe1d6839304ba) (w 0xa6c13f87790769 0x9fc12f42858062 0x2c4b542898062 0xbd41a0825d05ba)) (q (w 0x19943fc825f075a 0x8ec13b82850512 0xc417a8341013a 0x36c207893e8017) (w 0xd0413c8a3f1042 0xb3404d409d875a 0x16843c2869f0372 0x2d7c52e80d50db2))) (q (q (w 0x16dc3bb868d0a8a 0xddc3fc862d12fe 0x214c3cb8463013a 0x1db43b387750b16) (w 0xd0418e87710ef2 0x142430a84e505ea 0xeb400585050a1a 0xc419180311386)) (q (w 0x1e6409a857c813b 0x9745418551002e 0xbd41a082e3088a 0x4d6209839e81ab) (w 0x297436c86bd0e1e 0x1db43bb885308c6 0xa6c13f87710ef2 0x185418e809d0a9a)))))))) (q (q (q (q (q (q (w 0x3544e185050a12 0x276018800b0a1a 0x27429183230ee1 0x2c28680311386) (w 0x205c02780248017 0x9b42ae81f8804b 0xd04012861305ea 0xc4005831d00ea)) (q (w 0x13e06387608017 0x1d1203ac9c30ea5 0x1d204ec0310646 0x7942e140758a46) (w 0x219c1c2837d02fe 0x356286861509be 0x1c841b781390fe1 0x184c25686250486))) (q (q (w 0x27403a80d50ea6 0x1c01883410eb6 0x71c081877a80eb 0x4ac0188075013b) (w 0xc4005804f00ea 0x21641e08a4a8017 0x27409781250e46 0x42c4b2407585ea)) (q (w 0x18541bb862f07ca 0x27617a83410cb2 0x32c18a8aa5030d 0xbd41a0809d0e46) (w 0x27617a833700a6 0x2741c8865914f1 0x29e204ec2f50682 0x10ba092c3411532)))) (q (q (q (w 0x61e4a188670a06 0x29e41f2810b14fd 0x274301812506ee 0x3e4391409d8062) (w 0x18bc28189e1030e 0x15f43018335045e 0xe443fc83a70766 0x185417a834106ee)) (q (w 0xb1448d8736824b 0x834125824900ca 0x1ea457f83ad066a 0x184444e87231142) (w 0x61e1a0895b03b2 0x4940c383ad0679 0x1d5404e81250cb2 0xd04005882500ea))) (q (q (w 0x1a2a005c03105ea 0x175c38a86a70b72 0x185c2b8857308e2 0x18cc3178a290be2) (w 0x213c3c0883d0a1a 0x88c42388071602 0x1fe41d9829f12fe 0x209c17a8341041a)) (q (w 0x1d61c8839306ee 0x6d40a7802d0141 0xd0403e812b0ec6 0xecc19a810f05ea) (w 0xe4c1c880750f02 0x272a03ac8270682 0xc40058075005a 0x1d62288aaa8017))))) (q (q (q (q (w 0x2761e2876505b5 0xe7a050c509134d 0x214c092c68b0d6e 0x27320c3c52308c6) (w 0x36c0cb41f981ce 0x65e0f189950f16 0x26c2117c13d07f1 0xc211dc30b0a06)) (q (w 0x78c0e240018002 0xbe407c83188493 0x97e28e8b1684bb 0x9b60078a5907d5) (w 0x107c2bd84570841 0x2f423f8b6284ef 0x78c174831d0056 0x9fe07e88ca84f3))) (q (q (w 0x5ea142c12d1441 0x3c1eb417b895e 0x12402982768513 0x9de009828880a7) (w 0xa2608c84e1029d 0x18b2146c97910c9 0x2a0431642978706 0x2db4347429b8702)) (q (w 0xc74015887d118e 0xf9456442ab85d2 0xad61c980308567 0x102a15dc36d0c45) (w 0x148429d427b84f6 0x1c140b681a48583 0x232c07d806f12a6 0xc2161c0fd02b6)))) (q (q (q (w 0x5d414042cd8cb2 0x112457e4175926e 0x17740ba42d1935a 0x2942458b431252) (w 0x6e43b3872d05ca 0xfec24a87a9036a 0xb4616887b282eb 0x1adc38588ff0269)) (q (w 0x1a9c35185850ace 0x14f4225850511d2 0x214c2318a9509ca 0x29455e8b42826b) (w 0x6c40dc872d05ca 0xe6455081350ece 0x1e9c49887b510a6 0x1e8c3a484e505a2))) (q (q (w 0x1edc3d987a90f5e 0x1932168c49508ce 0x43c37688bf07de 0x1d9c0db872c85a7) (w 0xb4c0d682c3014a 0x23a20d6c1b1087a 0x137c45f825f0ace 0x14f4286876685df)) (q (w 0x43c0e381ad0586 0x214c0f2839905de 0x1ed430a8a9508c6 0x119c21e87af0f46) (w 0x24c41688583092a 0x1ea43db87a709be 0x193446941ad8f66 0x6b41fd840709aa)))))) (q (q (q (q (q (w 0x6b62c1849505a2 0x5b45a142d18a62 0x43c39681a505ca 0xe643b381b10372) (w 0x214c550813505de 0x185454a846303ca 0x119c3d787a30f6a 0x6b426f851b092a)) (q (w 0x1ea43db82d10f4e 0x14d43b341358f66 0xe6403f82c30e5a 0x1ed4429842105a6) (w 0x71c3d987b709be 0xb443d381350e92 0x160c0d6851b0906 0x4d624a843d0f52))) (q (q (w 0x27a20d6c3fb0509 0x15140bf8285894a 0x16dc0c28897030e 0x2a5430a8aad03ca) (w 0x137c433874f08c6 0xb4449680ea85a3 0x28cc29e84630e9e 0x137c4338aad051e)) (q (w 0x3ac06a83b481d7 0x1d9c37682c281d7 0x3ac281850d14da 0x24c43da88530732) (w 0x50c0e381ad0f4e 0x1ecc3d487af0f46 0x3ae233843d0f6e 0x2c20981e90d61)))) (q (q (q (w 0x2d7c3d0839f0c9e 0x23a435b870b019a 0x1e8c35386a30862 0x79442987970f5e) (w 0x118c54a85230c2a 0x1edc3d984e50f6a 0x4641ae8186819b 0x97c30d8a7510ce)) (q (w 0x1854066817f0a0a 0x1ecc27287af0f6a 0x11243d640cd8f6e 0x147c09088970b8e) (w 0x5d42a0853d089a 0x6ac1bd87670386 0x1e9c29887af0f46 0xa3c30a8467019a))) (q (q (w 0x1edc09a8867155a 0x1ea4075874909ca 0x4dc38241758f66 0x5fe3128a0509aa) (w 0x14c41fd81750062 0x3ac3a480cd0f4e 0x5d63d48467026a 0x61e4dc810f09a9)) (q (w 0x61a0bac1750f69 0x1c120c3c7b309ca 0x1d9c0c589cf140a 0x14c41fd8031030e) (w 0x3ac3a480cd0f4e 0x140c3d48467026a 0xfec298817f02ea 0x119c3d480cd0f4e))))) (q (q (q (q (w 0x3360758749026a 0x292c04788290e09 0x3ae0e380311126 0x118c0f2874f112d) (w 0x1ebc3d187a71262 0x1854315862f051e 0x260c25c41358f6e 0x10a44a9417590a6)) (q (w 0x1d9c20a81c301a2 0x19a4483837d06f6 0x28143d68afd0a8a 0x1b440ba851b0892) (w 0x1e8c09086a70a9a 0x3343db87b30f5e 0x12b4262828f06ee 0xbc59b893882ff))) (q (q (w 0x1454452897b0c02 0x29244a2855b0ac6 0x1eac50283e30b32 0x7942da89530a36) (w 0x33409a817f088e 0x1ea431585b30c5e 0x1d9a09ac7b70c2a 0x6e40db874916f6)) (q (w 0xf7c34586e714de 0x14f429d874f0562 0x147c45989530cbe 0xa3c06687af09ce) (w 0x18543d4862b0c5e 0x149429d417f8f6e 0x1ea40bf81350306 0xb945a141358f6e)))) (q (q (w 0x2d2c3a481b90e5a 0x5fe3d4849b07be 0x1c140dc82470e59 0x34407e81070e92) (w 0x1ea4493817f12a6 0x9f20c3c1c3019a 0x6e43a48a6d0dda 0x17bc1dd84a10e5a)) (q (w 0x204c31682d50b66 0x17242c9818706ee 0x2974337865f0f5a 0x140c3db86150a4a) (w 0x1ea409a850d0ece 0x30f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(2,17614035657403322253988199937570127876),(3,548888),(4,15369691157),(5,12281913396),(7,119860593524869),(8,810733705035423879),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,396334361072549893),(17,32039854985043497856811029),(18,963871487474761849),(20,1026907036569444452),(21,1491011),(22,1351806),(24,1474612),(25,7010614014660932935821),(27,31435318328795581733175303),(30,981902380337037398),(37,855785096552194183),(39,12147720216),(41,8560329701575210754183),(42,101553347930358699658575888),(44,7932847631706153353351),(46,3246771085906328821767),(51,885524789128048197636),(53,12819341469),(54,38387490346313439473090585),(57,20771337609745775615891122542405337132),(58,4021700985581706846214),(59,968374535937269895),(62,8456511577),(67,7674638254519052542072),(68,3837386691972967055367),(71,101165808427143),(72,1182081070102560471723406510263045880218460166),(76,13154820243),(77,3837377657284981891077),(78,97927455969281793736343561),(79,119860861567124),(80,2576175538225075449395465035399212),(81,314470321470447071964445335577),(84,490930293943975942),(85,4612122915974922108945),(86,119861197504711),(87,69826370822199),(89,2535563674272599466825920662413334),(90,67792777960636872757392821310898847776),(91,38387195256937462955843609),(92,4021840612566875078672),(94,3837170492802037260324),(95,14094114949),(96,1033125767164584837124),(98,14647264289761727758386),(99,12147957884),(102,13892911144),(104,986391683225854100),(105,38085074302354262623354902),(106,21104030033899525561524481184890257437),(107,986376289861664908),(108,14094147717),(113,32038674280817944810389520),(117,968366289129472040),(118,896314743211597958),(120,8295760570141204126053177307054084),(122,118209647976595),(125,720662262310944901),(127,69827377619015),(130,4686035993059998187599),(141,14647106643980540108804),(143,232759326963542596333456113668),(144,269902968788186869195566759980),(146,3910993502292410744876),(147,968358042658701408),(154,756673463049715752),(157,172884213733446485517684422509100114829365),(164,12685000756),(166,101716972716056),(171,7932928714644005372054),(172,68727664648261),(180,1769964135472398363),(181,932341890627543180),(185,8080498149338322731155),(186,21104029996757697347177748377106882604),(188,1108003719121936531),(189,14698127508),(191,66498484000565884384247841),(192,572025874367619093),(193,69827377635407),(194,4095636594410358423596),(195,756673462781206568),(196,11053788212023593901830770188056120536301184368644),(198,982950989995841404960120184855),(199,572013781216280623),(200,7932789082711437377590),(201,11510719355270048594807108448369251933020077072409),(202,307041168527744598310457147414),(203,37782916828106973650526249),(207,7674638251220450508936),(208,14832754844),(209,1044949476652384391),(210,932349587209011350),(213,563003283292266521),(214,14430101657),(215,887265758219247657),(221,19948751929810361037955078),(223,144296839210558407372839836641161501655058),(226,562979092895604761),(230,549493036447866899),(231,101165338640529),(232,544992186539229222),(233,14499438108649850052614),(234,66526292500535),(235,4612122915975123410969),(238,127008023117957),(242,4612235510914550005837),(245,10773132750418941878293),(246,127556637491333),(249,3579082729849251635217),(252,2150158270771006118239077379776518),(253,131400163369022),(254,121510666313884),(256,1416248423091927156538183912380439050125164585),(258,986406527840714899),(260,100616052613267),(263,12282208308),(265,2150098843603716459575852614696964),(267,4464575992130506661895),(270,262460819745340580137078677510),(271,299612320325443395514253123604),(272,490925348289355796),(275,572025875709927444),(279,127008023134343),(282,71335183682455599869984942),(283,120958158610580),(285,4612154448317998604329),(287,103366241026201),(289,118211594346631),(290,3246874677494522519559),(291,10738606215),(292,4612140911129562161177),(296,9076816020391130185906),(298,968374535937269908),(299,12148088985),(301,15504023757),(302,103366241058963),(303,436899197540294678),(308,12282208403),(310,981897979001733253),(311,114362968227976),(312,37782953708079925550268453),(314,1806001728584532012),(315,981900731069595794),(316,262474724126444744934194225181),(317,69521425946093487897444506),(319,13758603417),(320,12483674284),(321,4464548965584470278169),(322,4501446956782230888501),(323,968386083359326328),(324,3579060193705951698964),(326,119988322846223092274110468),(328,127008023027895),(329,135254628819094),(330,2576175541247500678897031730069529),(331,563017030878797853),(333,563017027187785773),(334,15906668685),(338,572024229395554366),(341,2535563661880814667870792604524569),(343,120960037658771),(345,8560325195772399239301),(346,12684861492),(347,860288146155643045),(349,16846110909),(350,981893583572369541),(351,67102983767830900373586054),(352,3579082729849721847887),(356,144297005627654915935194551739055584886788),(358,846777896961876020),(363,936844940499099784),(365,468430992873914404),(366,1523889),(367,118209849516210),(377,468396903785209861),(392,120960306020489),(400,101165338640517),(403,116008745582729),(408,4685909894469522219040),(410,855785096552431766),(411,9076622342514657296550),(415,986396082614501511),(418,135252212621465),(427,122408425186410819356295234),(431,441397847553171511),(432,563007134804353069),(433,4575283464424686755886),(434,9683608126280673479743481142049248843134893465606),(437,70126147096801536703266948),(439,99515802632216),(440,38388006873148707509223452),(441,262472306053458114634320543810),(442,238718270792957957),(451,119688342092277903713206338),(452,37480611392548597034950684),(453,1801492083522560018),(455,968361891083747463),(464,3579060193707361017881),(466,13503588686185123004494),(468,1564844),(469,3579060193706555678737),(473,12819292332),(476,1765480327390117934),(478,69826371084375),(481,4686036001857030864941),(484,80273342496835),(486,262474421489161483201370275844),(488,463926290647785513),(489,108311694327940),(490,109411205955716),(491,116008275722372),(492,124804368744580),(494,178125984538628),(499,70126147164335738092437637),(500,544994935452770372),(502,1044961022799741061),(506,1468220762757849094),(507,1468229558850871302),(510,15503843494),(516,968375087236694163),(517,1035945575865442438),(518,1031438677770051719),(519,3579064689608527872017),(523,38387896273771601955930159),(526,3984965149812410785837),(531,463926292258414633),(532,14094540948),(533,486445391383175204),(536,15053020595190753755202),(538,112709740839044),(541,113809252466820),(543,3837386686477556441095),(544,120406322233476),(548,15503966423),(549,436900846807654432),(554,8523702366),(558,127008023117960),(559,3246865663697728184328),(560,118209849270408),(561,572025878663061551),(562,8117504253867792375965),(564,3837386686477556654159),(569,314470018906910242585411444806),(571,118210855846020),(572,14765711556),(575,391843407506776071),(578,8052334516393199116736534071681042),(587,981897982155882520),(590,4685909892270431789088),(591,7563957791726800871560),(597,14631444600),(603,9076816019291618295955),(608,3246874684091592286213),(618,122060220711062),(622,906210194384796718875747663942),(631,563007134804615245),(637,4989982851225372839189438702731408),(638,7895909108658213396501),(639,562979093835128857),(640,178125984538633),(643,4685909893919765954589),(645,8154032891064518107168),(662,468430992672546863),(665,5963285946135070703064830202789928),(677,15436906723),(680,99515802632220),(681,722988418740655753939327975428),(684,88859811125191751070040070),(698,671084725137514504),(699,69827377741871),(701,1071984270166769830),(703,1035953266741813289),(704,1382790499313674428488400820171910202171473926),(712,1044954973471834245),(723,4706090994732200541057700115832854),(725,29139474259987),(726,262474118076966323544475885574),(727,70126220505421030774726681),(728,31434395847454166983286789),(733,1639370194458083372),(736,1035953266943271017),(738,103912372674668),(746,828750302903738504),(751,1010197459362812227416389943362),(752,572025875844210733),(753,8486529147402556186665),(758,3247018800378709876743),(767,1040457423171911813),(780,563003834994483255),(784,13540410107939457957927),(786,14429888645),(787,135254360342735),(792,4612235513113438691357),(798,574474000446755190729370959959),(800,14765236371),(802,1787965337157812228),(804,1751958533056086060),(805,1823994134176776196),(806,127557309087877),(807,1842008532686258180),(813,3285261),(814,828750302635163781),(815,69827377872990),(816,423386749323370515),(817,468429892825489444),(818,1040432681274720431),(819,314467903286725916983751401494),(820,98531513050719486512644174),(821,70126147096801536703266953),(822,262463237633904823839481896966),(823,4686022487208985485344),(824,3219739),(827,3350817),(829,563000534513369133),(833,3252519),(835,252559716987521837668862312452),(836,3350823),(837,1769972931565568044),(838,262462330902642123870004674578),(839,1783483730447679532),(840,468430992873545735),(841,1819512527466643500),(842,1842030525603495980),(845,1044943978355630216),(846,3285297),(848,127008022667411),(849,14352044320389790793794),(853,224305472905220),(854,144296838723706290810476723457673614475268),(855,468430992672694351),(856,68723436593188),(863,3350847),(864,4021858607171692167176),(866,75324599894032),(867,3252549),(868,657600871001948200),(869,3318085),(871,1108003719121903763),(873,3252551),(874,3318087),(876,14942340130748496445506),(877,1787978535861379090),(878,14610298737421724516418),(880,1837518131762454546),(886,756688860172288040),(887,27204004155144888637243396),(890,121508719468666),(891,269902968640626434001976442908),(892,454893802491289620),(895,80273342496875),(898,756685010740740136),(899,1026900988382969956),(900,80273342496892),(902,80273342496894),(905,963850593599782998),(908,819735405523927094),(911,1035908187637710950),(912,684627416702812184),(913,80273342496864),(915,5756068777312087449624),(917,828746454143238153),(921,657604719426961424),(931,4464575992129231691817),(936,1040432681274671254),(942,3837377684774584492037),(957,824246703007907988),(961,3911173669917072728105),(962,32039854985043497856811012),(963,454892702778163205),(964,3837386660635610390535),(965,3984965149811403989012),(966,463901001746030614),(967,396364600662237203),(969,4464503909243540373512),(970,26599172247387013847777286),(971,423386749323124755),(984,68726725247027),(996,47832917008403),(1000,15369183379),(1001,31435797894589808457883654),(1007,98530332310453589293457414),(1012,2150098844208105591415719610859524),(1014,15369633928),(1018,119860593524856),(1019,1026879545892315177),(1024,80273342496888),(1028,47832447107091),(1033,12685000861),(1051,88520954478620),(1058,32038784983802034472189980),(1064,3800466176732373336143),(1065,69827377741886),(1067,13503588675189469765710),(1069,4612122919274195558432),(1070,1071984270166614182),(1071,574473998380517170498087870489),(1072,2150190453584401461496005454520324),(1073,423386749323337750),(1074,34088551882774),(1075,69827377725500),(1076,84122774044758),(1077,14094344325),(1079,101165338640520),(1080,495453140528439366),(1081,689133215487361064),(1082,3468384250457051414553),(1084,101715094208552),(1085,1062975421309026473),(1086,562979093835259945),(1087,127008023134358),(1088,4685968442364189663254),(1090,571987392802971689),(1091,828762947488784519),(1092,1035953266741813344),(1094,1112492474403037332),(1095,2576128491667288936085707345477676),(1096,30240126828564),(1099,262470492037476332793191841836),(1101,846777897163399315),(1102,103366442524819),(1108,127557107761288),(1109,115461875736729),(1110,135254360342663),(1111,13758603411),(1113,69825498669118),(1114,7932928714642126086279),(1115,7010483406423381401742),(1119,4464548966684451979286),(1121,101166412513416),(1122,563017030140600349),(1123,32989040254996),(1125,13758603412),(1126,84122707067025),(1127,127556502822921),(1131,828750302903738501),(1133,7896102784337878106254),(1135,127557107744904),(1136,15570935944),(1137,34088551882790),(1139,13540387581146570522690),(1140,274854729019115366590001463342),(1141,3837377684772437008389),(1143,32989040255012),(1145,3468384250457051414550),(1149,3837377660034230853670),(1150,8560113493055814828164),(1151,4685909891719534927897),(1155,314470321470415540720478142508),(1160,69825297104947),(1161,3247018815225137127449),(1163,828750302635262087),(1164,108313439436965),(1166,671084725137514518),(1167,30240126844950),(1170,3246865665346995552261),(1171,990895282853224595),(1172,62870636653085369849487502),(1173,563000534983155732),(1174,572025878662783005),(1175,125908846616709),(1180,135254830145686),(1184,14430011540),(1186,15369691284),(1187,33249297426088779860983830),(1188,544755883902032456779906056312),(1190,118210789040275),(1193,981897982156013608),(1195,752158319288533062),(1198,950360688592978068),(1199,824251100920053800),(1200,69827377856572),(1201,828750302635278469),(1203,135254360244374),(1204,896308142047813730),(1208,342311506240749574),(1209,4649056922774018572332),(1211,127008761372838),(1212,14647012062339038109700),(1214,4058752127208975163439),(1217,2576128490155799620174094440783916),(1218,15089828501747556081668),(1221,101167352037526),(1222,69827377872958),(1226,4612172464368527310884),(1227,170161456337575601869779096912309474443270),(1228,15369732306),(1229,8486529194685113376822),(1230,554003234286264358),(1231,262463237744553761983627837444),(1236,9224480049372071608498),(1237,19948751844240868136501252),(1239,968371786755506323),(1240,4612140932571314167849),(1241,3579082729849251667993),(1243,707149264137011296),(1244,3579064696205866115094),(1245,1108003719927685270),(1246,1107986675685277846),(1248,34088551653395),(1251,8523251547150365376678),(1252,562980193548083220),(1255,14765236357),(1257,562980193548083225),(1259,120960373399709),(1260,572010484896292931),(1261,3837386691973973729321),(1263,119860593524832),(1265,122609976574072),(1269,14765555733),(1270,67074706038837),(1271,7674638256169058181253),(1274,7181353014),(1276,9076626847213527859350),(1277,4058752127205888016406),(1279,463926291520200745),(1280,572013781216305199),(1281,968374535333118078),(1282,14899929223),(1284,876604),(1286,544991084745760809),(1287,15369650324),(1289,8389484636),(1290,122060220588179),(1291,454892702778335252),(1293,1026887239990681641),(1294,6571768138067424754081498210271257),(1297,727940178971584252433408524294),(1299,68725651243067),(1300,68725651234845),(1301,1108007568553951367),(1303,118207634505848),(1304,69827176046639),(1305,4685909894469522219088),(1307,99516138307731),(1309,127557241962632),(1310,8523364110746998505560),(1312,14430101639),(1313,1044962120297414791),(1315,968361891083747464),(1317,99516540985477),(1318,3984965149810598518789),(1319,32039854998555396720312336),(1320,125908846813337),(1322,127008492937426),(1324,121509860581509),(1325,2576118587844780141161545656901636),(1326,572024229798355023),(1329,15503909014),(1332,119687567288493311217205314),(1334,14765203589),(1337,7600914342913118437519),(1338,563017029805056045),(1339,3247018815224130453511),(1342,391847256133115929),(1346,144296838723706290810587421937615168020501),(1347,572025878663061566),(1349,100615448461432),(1350,68726724976693),(1351,262470492332655769768214151186),(1354,572025879535558743),(1357,828750302635278483),(1358,828750302635253896),(1360,4612122919274195165209),(1364,262474118076930293647676858374),(1365,2804215876716876439558),(1366,69827377856604),(1367,84122774044792),(1369,3247018800379179769876),(1372,36573585135079029607907335),(1377,172884213794315999365151217887529065201710),(1378,572024227046481959),(1379,15369609380),(1382,1112516666678870180),(1383,84122774044798),(1384,3837386691973973352455),(1388,20937491084450417059085756914458632214),(1391,123615875086315979421130761),(1392,37480611401557445557133340),(1395,3579064689608527888401),(1397,84122438541432),(1398,1044961022799421573),(1401,3246811620502199762961),(1403,3247018792682598375431),(1404,1010196854899879905402200621122),(1409,1035953267077488745),(1411,8486529178192438960152),(1414,4095636590559383044100),(1416,15504023716),(1417,32989308690452),(1418,69820152100722944894230553),(1420,572007186361409558),(1421,84122639843424),(1422,262463237855265752723526688774),(1423,454896551404675113),(1428,3800421122591875735577),(1432,3910970979345800421392),(1435,6641530511650326749316),(1436,122106193731488467680346156),(1437,67294276875113889915846157713799266308),(1438,990879889220616340),(1439,17614096561584327188230039128256880646),(1442,3246865670295267778565),(1443,1044961571145883813),(1444,70126147137333933349601433),(1445,120959433679001),(1446,1365185175439622160390),(1447,15089733919008555704326),(1450,14765432979),(1451,127557309071495),(1452,4464503909244010176532),(1454,14631444613),(1455,3800452665933490757639),(1458,69825297080375),(1462,65965089389670053909351535265074847765),(1465,129757741392036),(1466,968382234062151812),(1467,67793163348703774077333719437120110609),(1468,2150170653798176453410861072367660),(1470,118209782366374),(1472,553991138517237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724971 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29b407e86ed1679 0x35c1ca80968317 0x25e21b81c301a2 0x26143d082430f4d) (w 0x5540a7806112f2 0x1cb40dc809701b6 0x12bc3208705048e 0x14140c384310dba)) (q (w 0x1d243d785090f46 0x14343b381c30316 0x35e09a85030f52 0x106c028840311b5) (w 0x36c1d4815500b6 0x232c232817f0e0a 0x254c24d83df055e 0x70c0c5874901ae))) (q (q (w 0x140c3d4850d0ece 0x2472028c0cd026a 0x1d2415788cb02fe 0x14343b381c30316) (w 0x35e09a85030f52 0x14dc1138175118d 0x36c084814f0062 0x254c0bd85090a0a)) (q (w 0x43c4af87a101ae 0x1edc3d787a300a2 0x70c0c58749030e 0x140c3d4850d0ece) (w 0x1d9c4e780cd026a 0x1ea409a85030a1a 0x62c496876680a3 0x1d2407581c70f6e)))) (q (q (q (w 0x14426f87a709ca 0x35e3d487b30f6a 0x1d24075892d0f6d 0x14426f87a709ca) (w 0x3ae3d487b30f6a 0x1d9c13f851512a5 0x13943a480d701d6 0x1ea406687b500a2)) (q (w 0xf8c5a440518f66 0x35e0848030819b 0xc2075c50d1255 0x141429e410985f2) (w 0x5d61a78030826b 0xc20b4c1690ca9 0xc3c132417f847e 0x7bc018418784c2))) (q (q (w 0x7be18b80308317 0xc211fc3150061 0x40c018427d8722 0xabe18d80308207) (w 0xc2086c3010219 0x42c01840f981f2 0xb0e1a680308217 0xc20fac1f50061)) (q (w 0xbd401842d18686 0xb5617b803085a7 0x80a0fbc1f70061 0xc0410542038602) (w 0xbbe45580308417 0xc207ac0f50061 0x154401842f590d6 0xbe6528803085ef))))) (q (q (q (q (w 0xdaa17fca370061 0x1894018430b8602 0x95e12b8030861f 0xc2189ca4b0061) (w 0x226c018414d829a 0xc5e4468030862b 0x2cda18ccaed0061 0x2d54018431b8602)) (q (w 0x26604c8030863f 0xc2191c89d0061 0xc0419f432d868a 0xcce1b78030865f) (w 0xc2008c3010021 0x55c0184337866e 0x31e063803082af 0xc219ec3010cd5))) (q (q (w 0x13c018433f92ba 0x960128030809f 0xc212ec25d0061 0xc04066434193ae) (w 0xc60c38030819b 0xdca0c3c5490bfd 0x185431c885308ea 0xd0e4bc81508603)) (q (w 0xdd20c0c18102a5 0x3dc21a434581ce 0xe0c495434d939e 0x276a1a8c0e5069f) (w 0x76416d435587ea 0x23cc2d384d086b3 0x1b603689fa86b7 0x46442f863506b5)))) (q (q (q (w 0x1b6c381852a86bb 0xda62fe863b09da 0x1b020dbc1b70155 0x16642ad41db83b6) (w 0x158a1b5c3e10b7e 0x16420fbc59d03ee 0xac4471436d8b32 0x27243b8436f855a)) (q (w 0xb6a1b9c0db01fa 0x16142aa889100ea 0x139440540758a8a 0x3f450743758ea6) (w 0xdfe2fa862c86fb 0xe163e883270fd9 0x9da066c5990199 0xe141c6c459092a))) (q (q (w 0x3aa1c8c7d1095e 0xe4406640eb8706 0x116c23d8276819b 0xf8c2ce887b083e) (w 0x1f4419384af0c0e 0xbe2066c0cd070a 0x12bc1c280cd071a 0x3ac40b40cd8fa2)) (q (w 0x290a17cc80b0ee2 0x3ac42543858b1e 0xe46411877d071b 0x108c20c806f07a9) (w 0xbbc06d83908727 0xf8c0668a0f06fa 0x150426f82f88723 0x9ee0d8827a872b)))))) (q (q (q (q (q (w 0xd3c3b94395872a 0x13e42018395104a 0x4c1c2841f09e6 0x283c06d837d00de) (w 0x266422c848d0a06 0x2fc2cc8393092a 0x33417783910fa2 0x110428c42ef87c6)) (q (w 0x16641c9845905de 0x3341be8999017e 0x1d4a05fc3e30fa2 0x3363b888170356) (w 0x7ce3a281f30e51 0xbbe3a0845f0ec1 0xd3e1f185e710f5 0x1df43f0838311dd))) (q (q (w 0x964129833b1096 0x94e2f38b7303b2 0x1cdc3aa84e308bd 0x150212cc80b0ee6) (w 0x137c05f81ab0e4e 0x137c02d80bf05de 0x96406684df03e6 0x13541a7860104a6)) (q (w 0x434042831b019e 0x12bc2798a0f004e 0x123422c84a10a32 0xf8c20f841900b6) (w 0x2162818599017e 0x22443f180eb0ed5 0x36c07689a90c22 0x146425784f7141e)))) (q (q (q (w 0x102c588825b03b2 0x33e04284c50342 0xb455688910fc5 0x334279810d142a) (w 0x16cc28c80db005e 0x156c1b58a0f03b2 0xf8c3008603159a 0x3362818599017e)) (q (w 0x14641a38b470405 0xc6c3b5829305be 0x18240ec802f1122 0x2ab42d9855b0ac6) (w 0x16644a280db0a06 0x3b61f1877f017e 0x13942a088cf02a9 0x3b6076878083e7))) (q (q (w 0x7ca075c0db01d5 0x3ac3b081f3836a 0x251420080db01da 0x140c2cc80bf07c6) (w 0x1dc40f9875281d7 0x33c06680eb09fa 0x140c2cc80bf07c6 0x7640e240cd810a)) (q (w 0x6842058b11019f 0x2fc41287730eaa 0x283a042c0cd010a 0xf8c03d8027067a) (w 0x18542d9829681d7 0x24e430088270ab6 0x33c56340ed87c6 0xc6c07684f30a32))))) (q (q (q (q (w 0x20944a2859901d6 0x21405f87550ee6 0x32c07640cf819a 0x179c2b140ed928a) (w 0x13cc0768441005e 0x1dcc067842303fa 0x3340428945104a 0x2132017c59907c6)) (q (w 0x212c411877d125a 0x1462017c02f010b 0xcbc507860706d6 0x2fc1f1802f0022) (w 0x12c41f6810c8023 0x4425d84c30c0e 0x462cc80bf07c6 0xdac0388a3b0025))) (q (q (w 0x181c257830b07ae 0xf8c25d892f0c82 0x1032017c0110b32 0x9dc18583d7092a) (w 0x3362cc83e30962 0x33e00984950345 0x1064076c5e70ab5 0x283c07b83d507b2)) (q (w 0x145c28a80cf019a 0xf8c2cc8011005e 0x334075836c819b 0xf8c008802f0a2a) (w 0xc6421d40118b32 0x5ec3038277019e 0x166406b88cb141e 0xbe1f180110132)))) (q (q (q (w 0x10d41eb85190975 0xbc1f180110132 0x33c24d8b56819b 0xc6430382f4819f) (w 0xf8c06780cc81d7 0x3362cc801101d6 0x1d5439384df0a81 0x9ec14140cf8ea6)) (q (w 0x1cdc57987a8821b 0xdd2086c10d0ee6 0x33c086817b89c6 0x13844d9410d891a) (w 0x20543be875f1046 0xbc05f810d017e 0x140c50780db087a 0x2d5c250848d09f2))) (q (q (w 0x11043008a2b0a92 0x13cc04c859901d6 0x12bc1f180110976 0x17a4018410d819a) (w 0x13402b810d03ee 0x264075844116ae 0x4406684af141e 0x69a018c3e30b32)) (q (w 0x5ec0aa404d8362 0x13624680cf009a 0x1cfc02bc4e1081d 0x2054364875f1046) (w 0x16c0248047009a 0x18045158031083e 0x283c06d802f017e 0x12ec27c84f30a06))))))) (q (q (q (q (q (q (w 0x11045ab84a1095e 0x4404c80eb019a 0x2d5c07683e30b32 0x26407580cd0882) (w 0xbe2cc83e30022 0x21d447f866714b5 0x39c018c5230232 0x162410a806c808f)) (q (w 0x2cfc29f404d8232 0x141c0aa849d0896 0x3362918797036a 0x33e29f80ab14d1) (w 0x352075c5231101 0x4641cf40d58a46 0x177c25286bf099a 0x11410e40ed91d2))) (q (q (w 0x28c4150899c821b 0x238c020886482f7 0x68e2fa867a8083 0x1420d3c28f0839) (w 0x193c35541f386a6 0xe7456288e283ef 0x876280824e83fb 0x60c2e5852908e5)) (q (w 0xe742f08b3884a7 0x574189886884b3 0x96e0ba8103038e 0xaba133c26700a1) (w 0xbc4174277856a 0x5fe0e3817e84f7 0x130c25e8919067d 0x5d443382570a06)))) (q (q (q (w 0x5fc063827d06ee 0x57417a8ace818f 0xb419f817f0782 0x31e0818175018e) (w 0x1f62047c1c7011d 0x14343194103817e 0x98c028415d8706 0x5fe4e4882482eb)) (q (w 0x206a12bc8c300a1 0xbc4444263805e 0x151421383548507 0x14c429789de852f) (w 0xbbe23a81848543 0x30602080210181 0xbd62da815907d1 0x142185c02f0001))) (q (q (w 0x72412343138b3e 0x41e083826c848f 0x25f2136c2d3066d 0x169447443198b9a) (w 0x4862d18120865f 0x8a19bc3cb0f09 0x1ac01940238796 0x5ee153817a8067)) (q (w 0x1372153c3b109f5 0xfc4129433d8b0a 0x160f0800484a7 0x1420cbc1970475) (w 0x7c402841e185b2 0x62e0c5805083e3 0x142167c2cf00a1 0xb8c02842d985c2))))) (q (q (q (q (w 0xb8e2cd805085c3 0x14219fc59500a1 0xb0c0284347868e 0x20604080508587) (w 0x142041c08300a1 0x7d4028407180e2 0xd2e1a5805083eb 0x142168c2d100a1)) (q (w 0x89402842238446 0x8b61168050844b 0x142115c22b00a1 0x8a4028407b80f6) (w 0x99613280508453 0x8e2028c26100a1 0x8f41034239847a 0x80e11e8202840f))) (q (q (w 0x8f61c081db12c1 0x156c2af82990405 0xa66170826484c3 0x25021a7c083083d) (w 0xd4e27283d30aea 0xd5618980810d35 0x6e420f805b06a5 0xd3c39083550e66)) (q (w 0xf541e9831313be 0xd3e21d8441086a 0x107a1a9c5cd082d 0x157a1b6c0830626) (w 0xbc38342e385c6 0xdbc10c857086eb 0xdf61e98b4a86df 0xe641e382c50439)))) (q (q (q (w 0x225c34988b30d96 0xbd40f189ff06a6 0x297437f83c90a8a 0xdd438486150b12) (w 0xddc1bd83490396 0xdf4281862f14ea 0x1c3430a892d002e 0xf541b6421d8e12)) (q (w 0x4b443f42c587a6 0x2fc38383d10e3e 0x1c4c0c884ad058a 0xdb62c583748323) (w 0x1c621bec23b0e11 0xbc38383d1043a 0x28ca10ec2c50e46 0x164c1c9870d091a))) (q (q (w 0x137c1e98b4b0a06 0xe0c00b821d0e3e 0xdb4384872306fa 0xb1401787070322) (w 0x20020c8c801018e 0x644390872309ca 0x1943748054843b 0x1e241ee87950d8e)) (q (w 0x146c224871f0e8e 0x78c2da86290a7a 0xbc383823b032e 0x1c8410e836d168a) (w 0x15640087090322 0x154162c34f1001 0x8ac1a3833480ab 0x15521c2c3ad06fb)))))) (q (q (q (q (q (w 0xc2418685f90c52 0x1be40a280b2861b 0x92c1b08b308723 0xb5c11c4393849e) (w 0xb9c51e84a116fa 0x16c0a58a17061a 0x1ac41c887190726 0x1bfc1e4836d03c6)) (q (w 0x6c44008709043a 0x1c8402a81b90e66 0x204a02ac3750322 0xb1210ec3c70446) (w 0x87419a405580aa 0x8761a3813f075a 0xda02ac0550e45 0xde18287d30bf6))) (q (q (w 0x1adc1cf8b6d1121 0x1af21bac68f0d16 0xe7c07385fb1676 0xdd42f082270536) (w 0x214c3cb846306da 0x138438686150a46 0xf2437f81910e42 0x15438987090d62)) (q (w 0x218c14d436d8e46 0x1adc0e9868b022e 0x13840738031073e 0x148c42984630c2a) (w 0xdd6113812483a7 0x1ac41b681d31122 0x1c34291885308c6 0x1c8402a87130e46)))) (q (q (q (w 0xf2437f87090322 0x1fa408b886283a7 0x219c28189eb060e 0x1c641a383c706ee) (w 0x1c1c0f381e90062 0xf641e982e105c6 0x70c429839908c6 0x1c4c270870d0a46)) (q (w 0x5c1e486ff00aa 0x1c8439187090356 0x158200bc1d90322 0x78c38382610bca) (w 0xf4c0e981d9002e 0xb1200bc80107b2 0x13140c887210616 0x1c8a02ac0170e46))) (q (q (w 0x1c8402a87130b5e 0x2c38c41d38322 0x1c340e9c1d3058b 0x5c2c185850e3e) (w 0x5c0e942e39002 0x74e386833f1002 0xb12185c3370aa5 0x7ac00e83378f26)) (q (w 0x1c4c0c88721002e 0xcda0f5c80100aa 0x7ac16d809d0046 0x1a8c33e86c30616) (w 0x5c37f83c90db2 0x185417a85450786 0xb8c0e9871f04a6 0x15438984e30e12))))) (q (q (q (q (w 0x2760c887211002 0x214c3cb81190d19 0x149c2fe85cd099a 0xf0c04e84a5077a) (w 0x151400b86ff0c2a 0x138c17181d30e3e 0x1c4c38481910e42 0x200204ec80100aa)) (q (w 0x1c8a0f5c0170016 0x7ac38c811904be 0x200402a871309c6 0x6fa185c1910e42) (w 0x1ccc39181b905ea 0xbc448983ef06aa 0xf4c37f85f50bf6 0x138c0e9871f0616))) (q (q (w 0x1c4c08c88010e12 0x6fe0c8872100aa 0x2d64055802306c9 0xd5439987230372) (w 0x1bfc1e483ef07e2 0x10fc185801707a6 0x4640df832b0432 0x138c17181d30e3e)) (q (w 0x1c4c38481910e42 0xcf2011c80100aa 0x134423a82f511ce 0x46401189471702) (w 0x27418586ff0792 0x138c17181d30e3e 0x1c4c38481910e42 0x5c162880100aa)))) (q (q (q (w 0x7ac38c40239002 0x2d9423880ec813b 0x118c54a88ff03ca 0x6fe30a8523150e) (w 0x1c340268b150e3d 0x200402a871309c6 0x74e0c887210046 0x2004271859306b9)) (q (w 0x64439080550e26 0x69c42241eb8e3e 0x56455689610a1e 0x28720acc6150b6a) (w 0x16dc1b081df0d86 0x14a40ac888f0d46 0xe6c0f583bd0cbe 0x1c3402681d3073a))) (q (q (w 0xf241718023013a 0x138c38480170dfe 0x1c8440080550e26 0x5e01787070322) (w 0x8e3ba80290e71 0x99a012c2c30049 0xc22014c2e10626 0x1560738151003a)) (q (w 0xeca04ec3470531 0xd1c0ba89c703e2 0x69e2e5887082b3 0xaca0e9c2cf0501) (w 0x35c13b41eb801a 0x244c2b5891e83e3 0x5a133c5f70232 0x4be54e8161025e)))))))) (q (q (q (q (q (q (q (w 0x12e097804b002d 0x258c03b80ef002d 0x4cc1a481cb04aa 0x21845558a1680ef) (w 0x106c02d81db0496 0x178c21583db08a2 0x207440f87eb0f12 0xc4c40d81e31112)) (q (w 0x5c00c81dd0c9a 0xc4a077c94d0282 0x774326881d0f1a 0x1f5c09b813d002e) (w 0x5863aa810f01de 0x12cc52a41db92ce 0x126c24a82a113be 0x2dc40e860f03b6))) (q (q (w 0x2074200881b0eaa 0x76e3aa881b016e 0x26e2c5809b03ed 0xee01d804302a1) (w 0xe0c20f823b0625 0x130c4128773004e 0xbc40d84f3139e 0x9244124027861e)) (q (w 0x41c15e877300f6 0x10e187802f1036 0x1f5c3b980db02fd 0x134c30980d9097e) (w 0x12b41878043004e 0x9e27284e31016 0x12fc065813d002d 0x138c40584ad09aa)))) (q (q (q (w 0xd414b404389ca 0x26434980170daa 0x5fc1cd839d0c62 0x209c3eb88530c2a) (w 0x2094405881f0c26 0x1b3c02480168197 0x1dcc18980cb12ce 0x116428b841b0832)) (q (w 0x140c27980db13be 0x202c25684bb097e 0x32e28d802f1036 0x139427184791015) (w 0xc3c04c872281b3 0x36428183510133 0x202c25687d70486 0x2b206cc4e309ca))) (q (q (w 0x259c2a582fd04a2 0x2dd414884d70e46 0x90c30983e507be 0x36441241dd895a) (w 0x202c01787d703ba 0x1ab206cc4e509c6 0x207c3f583690736 0x2704254898283bb)) (q (w 0x17f417a81a703ba 0x138c30a8a010bc2 0x7a4272881f0fd6 0x1514174808900ea) (w 0x77652c89ce834f 0x66a0fbc3131151 0x206a128c3770396 0x2fc4444277817e))))) (q (q (q (q (w 0x1014116857a8523 0x100c0248966852f 0x12dc15d860c8093 0x1c8c18f81090646) (w 0xa6618784ad115a 0x3e41ed835903dd 0xace18787230132 0xaee25e86f5047d)) (q (w 0x12ec0d080cb0085 0x138c405830f095a 0x10e2b2802f1112 0x10c1ef82a11409) (w 0xacc15d840301ae 0x209414c86150c0a 0x138c40584ad104e 0x206c2b288890a96))) (q (q (w 0x1c8a021c823005e 0x68650284d5026e 0x14c4065c3df0195 0x276c1f781a10542) (w 0x159444484e31016 0xb0c017881b0a8a 0xc3c00587d70086 0x10e41184e31016)) (q (w 0x138c40582a10891 0xa66021881d1046 0x10dc1ef80530131 0x298c20085930532) (w 0x207441184e31016 0x126c15040438086 0x298c200844902c2 0x10c411802f0286)))) (q (q (q (w 0x77406c87728133 0x1c8c09c829281b3 0x184c18e843d01b2 0x26ea0b0c4ad0486) (w 0x277c056849501de 0x255c5be40ef8c26 0x1c8c4a682fd07de 0x584077843301b2)) (q (w 0x2224256831d0486 0x206c40e85451046 0xfbc0d340d9805e 0xf7c24d88250832) (w 0x209c0ed83131036 0x682077c02f0286 0x125432681618542 0x76c18989df015a))) (q (q (w 0x1f5c0778143104e 0x2074017888901b2 0x68602188230132 0xfbc0b083e5004d) (w 0x68421e8825034e 0x222406c87d701de 0x206c4118099103a 0x9e0218827005e)) (q (w 0x9c40584e31045 0x10e0418872804f 0x26601381c70ea9 0x100c04c8b1b04a9) (w 0x184c4b380270eaa 0x26601387550266 0x3661a488b508c1 0x20740d680cb0541)))))) (q (q (q (q (q (w 0x131405f8a631112 0x100c26a800d1046 0x3601387550262 0x1934096829316b9) (w 0x10043078593002e 0x3401387550d42 0x3be0e38a468197 0x9c3aa807903d9)) (q (w 0x10640d7881a8263 0x10c150849b06d6 0x1c8c26a81790c02 0x1d540638131024e) (w 0x32c40e800d004e 0x16c58d80ee824f 0x4c640d81e30496 0x160c1898599042a))) (q (q (w 0x1d5406380990fae 0x32c40e800d004e 0x10c13080c682c3 0x5840938411025a) (w 0x5e6013875500f2 0x2b1c0d0cb470405 0x5e43008293015a 0x49c06580c700f2)) (q (w 0x1d54096804302c2 0x5fc3b94127804e 0x3bc06d89b702c3 0x1f5c00680c7024e) (w 0x4c401387550132 0x4b40218589042a 0x1f5c00680cb103a 0x1d5441180c70132)))) (q (q (q (w 0xff44ef400d804e 0x1f5c3c1881d012e 0x1dcc41b88cb0412 0x8ec1258383041a) (w 0x162c0f18b1b0e46 0x20c03f806f00f2 0x2094063881f00b6 0x1d5441180bf1036)) (q (w 0xff452c406f804e 0x8345368773103a 0x247c00b827907a2 0x43c091812903e6) (w 0x206c40f815b02c6 0x58203fc0c7017e 0x1bc03f80db01fa 0x31c006880b038e))) (q (q (w 0x58a04cc0270eaa 0x162c0f9808f1636 0x2fc40d81c70132 0x1bc01387551046) (w 0x2224115809c8133 0x32e40d85830b16 0x82c14082fb02b1 0x9940ba81e1059e)) (q (w 0x57a077c33f0456 0x27447e82291636 0x3bc091c31303d6 0x2643eb8349018e) (w 0x1d5400680bf00de 0x20dc2ea400d804e 0x3411d83830ee6 0x2643eb83490196))))) (q (q (q (q (w 0x2fc412881b00de 0x9c3aa80c71046 0xf842cc88de801b 0x1be32e812e804f) (w 0x102419c82b90471 0x99204cc2fd0272 0x32e19a833b056e 0x1fa077c3d104ed)) (q (w 0x7cc041808f1636 0x48a03fc7d7038e 0x15940f9807f0106 0x82400b4123898a) (w 0xb2441b8019110e 0xf0c0e686b10706 0x151410b81e30476 0x50c40f80bf1036))) (q (q (w 0x208c09188250c2a 0x1f5a093c349018e 0x31c091812701de 0x3be2b288230522) (w 0x8ac1a5812b1315 0xcb2091c0ef103a 0x49e077881d0c22 0x8cc1258b1b0e55)) (q (w 0x2074095898b041a 0x162c09381e301de 0x61a091c8230246 0x206c17e872303fe) (w 0x262c11987510246 0x26f4077881d0256 0x3bc40e86110256 0xde0f180368247)))) (q (q (q (w 0x10a091c3490245 0x10e2c58559021e 0x47a03fc12300fd 0x78c5268663111e) (w 0x25841c1807f0df2 0x1a0c02181430c56 0x207c30a81fd0d1e 0x206c17487eb0bc2)) (q (w 0x1f5c0068825017e 0x1fe41180ef0246 0x18542da888f0749 0xf1a093c6950e3a) (w 0x7cc0b7809303a6 0x9440ce87230732 0x10423f80fd124e 0xe0c03f8773006a))) (q (q (w 0x18ac4b0850306ee 0x2fc40d881f024e 0x18540fe82e90bc2 0x209407787eb038e) (w 0x23aa03fc1230fae 0x46c021878703d2 0x3fc2fb84d1023a 0x1a0c03f81050a52)) (q (w 0x2fc40d881f0d1e 0x18540fe82e90bc2 0x48c3eb87eb001a 0x10e0778823104a) (w 0x14a43e48041132d 0x10c5b2839b06f6 0x185440f87eb05d2 0x31c41281230fae))))))) (q (q (q (q (q (q (w 0x8ac19f82648087 0x24e2c588fa80ff 0xee2021c043104d 0xdec00240ef8d16) (w 0x2c4a08dc891118e 0x11bc266411d86f6 0x32c0ba4123899e 0x197c2968b788197)) (q (w 0x1514483863910e2 0x79c2aa41278c2a 0x148c5af41298b6e 0x88c136412f89c2) (w 0x272098c27d0292 0x4e603883130452 0x5661b182eb142d 0xcf20afc02f1065))) (q (q (w 0x5860e888710c42 0x54009800f002d 0x144106891e801f 0x8a40a081568027) (w 0x10c405401585a2 0x146052800e8087 0xc74015818d029d 0x7e00f82da8283)) (q (w 0x55e0a78adf02a9 0x17ba0bcc0430ea9 0x904448417f853a 0xba405e866c830f) (w 0x12e4b1804a831b 0x1d32033c0670499 0xba443e41a7818e 0x18bc147862a835f)))) (q (q (q (w 0x76e063875683a7 0x1a3a0f5c37b144d 0x6ac3b541ed8686 0x247a0ffc74d0fae) (w 0x484546420392f2 0x4040c8412184d6 0x1dd41e887768323 0xc441a6831a8417)) (q (w 0x1064029807b08b2 0xf7c2008a63083e 0x8a6273800e80a7 0x8ce4488389118d) (w 0x70424f80510175 0x3a05dc2d900a3 0xb6424f80510932 0xc1c570830880a3))) (q (q (w 0x1460e080508473 0x12ac36280bb0e7d 0x249c03581a88177 0x1ae0e1813702da) (w 0x273c035847709a9 0x22bc36488e080d7 0xc4c517806b13c6 0xcc0cc406b939e)) (q (w 0x70c07b816d124e 0x6660e1821c8067 0x4fc0f082cf13f1 0x6661a386130332) (w 0x706255864d050d 0x78628b8515001d 0x145c28a80ad0381 0x1ae042831300d6))))) (q (q (q (q (w 0x2161bd83810d1d 0xfec15e41c192f2 0x77403d83e5087a 0x1df4072838c843b) (w 0x93641182418ebe 0x90c31381dd002d 0x90e256861304d2 0x298c31381dd145d)) (q (w 0x1f8405b88390c1e 0xbc41784ad0486 0x934035875f109a 0x936149800e816f) (w 0x212c1c18b1f04f5 0x946035877d0fc2 0x36419080991001 0x9441a486130266))) (q (q (w 0x68204cc06b016e 0x16640138ac700f2 0x12ac193845c804f 0x183c096829310fe) (w 0x2dc04c80d98d42 0x4ce05b80fd0133 0x20bc0f185870495 0xafc30489e306d6)) (q (w 0x200402d816d135e 0x4cc466838f02b6 0x72c09681ad01f6 0x26403b87e1042a) (w 0x1ae41c80b700d6 0x1de23b88a9050d 0x1ae05b80d900d5 0x225a04cca410875)))) (q (q (q (w 0x90c3bf40b788a2 0x3ee3c4864a81b3 0x492099c4e10c79 0x56e29388530aee) (w 0x68608c82e915b1 0xf1a10ac1cd0d59 0xa9a128c1c31026 0xb9416e816f034a)) (q (w 0x1f820d2c1c3075a 0x95603588150742 0x10f405d81b91565 0x20543af84e10fc2) (w 0xcc04340bb80d6 0xa240dc873f0942 0x205417080bb03c2 0xce3f0875f00d6))) (q (q (w 0x8d2135c4e1008d 0x12840cf82d7053a 0xcc0dc873f0d8a 0x213413580bb0512) (w 0x1d7c3f0806b102a 0x70c01782e10626 0x1e343af82550efa 0x20543af87e10232)) (q (w 0xce411883900d6 0x17205dc4a1010d 0xb5c409405d8372 0x21320cfc4a101a2) (w 0x1d7c3f085930b5e 0xcc411806b102a 0x88c03d809c8067 0x9041348251002e)))))) (q (q (q (q (q (w 0xd1c1708313075a 0x212a04ec0330272 0x8d604e875f0492 0x2a544c285cb0861) (w 0x19442d813502a6 0x4d629184e10372 0x4d205dc0bb0e7d 0x21a09ac05701ce)) (q (w 0x4d439f84a105ca 0x1df4134884b109a 0x1ffc017882f046a 0x20e4019875f107e) (w 0x21e04e806b102a 0xdf403f807b1515 0x1fe1d682e1068e 0x17642ed89490501))) (q (q (w 0x12ac0b7829d0bde 0x164c068819b033a 0x2174332409d805e 0xeec40985db0462) (w 0x36c285809c826b 0x1fc0e181b900ae 0x148c550877d026a 0x1d7c270884b109a)) (q (w 0x21c2c9806b102a 0x1df413480bb0066 0xcc42685231542 0x20543af84e11096) (w 0x43c573405780d6 0x15c17281a50e7e 0x148c550877d0c22 0x1d7c270884b109a)))) (q (q (q (w 0x21c03f806b102a 0x4ca019c8230066 0x40455740578456 0x1fe0e3886f02c6) (w 0x21e01988790106 0xcc1a48b1f0fc1 0x200204ec02f105e 0x23c03c8aaf1536)) (q (w 0x27401981c700fe 0xf441d2407f810e 0x20bc06887f508ce 0x72c01780fd04fe) (w 0x1df41bb884d0066 0x1c7430a85230706 0x213404384630d2a 0x20fc1c0806b102a))) (q (q (w 0x1ae03f884b06f6 0xd241048aeb00dd 0x1df40e5806b0fc2 0xcc03f884b0706) (w 0x58c07981908067 0xce019882280d7 0x1dec53988b70095 0x12e0958349075a)) (q (w 0x1fe1828b1d0611 0x20c2043c2e709fd 0x7aa04ec761017e 0x97c1e640bb8a0a) (w 0xba408c88ff00aa 0x3ce29184e10f2e 0x1ee03d8071002d 0x1ca080c14509a1))))) (q (q (q (q (w 0x1e5c1e640738a12 0x4ae27085090a6e 0x4ce4ca83030c65 0x138407580a311e5) (w 0x138400640a38a46 0xc1c5a688ee826b 0xbc3ab416385d2 0xcc023821e8323)) (q (w 0x1a3c5548202808f 0x19ca0d2c31d0056 0x147c432816712f2 0x18745b2839b06ce) (w 0x23bc010831d0056 0xba418380df01ca 0x59e09f83848043 0xa32101c0210555))) (q (q (w 0x7ac33d868f01de 0x6643ed423185d2 0x7b608e81ec846b 0x4362b7810d0ae1) (w 0x2632120c37f060d 0x926092885305de 0x20ec02380570fc5 0xe2c216885680af)) (q (w 0x13a418042558db6 0x7ac1cd8b650b6a 0x2a3c138426b951a 0xe042db896084db) (w 0x1c5c1c383a484e3 0x203c11a877684ef 0x89c08e8248846b 0x8ac04389c684f7)))) (q (q (q (w 0x118c128881d0ee6 0x9f61d68347053e 0xa1e2d28a95103d 0xa2654686f703d5) (w 0xd7a146c9d90fd5 0xa3e4e088b30dde 0x2a12148c37b0041 0x9b4090429385d2)) (q (w 0x1ac454681eb0a0a 0x21c3b9412185d6 0x21e1a3819905be 0x4644488195118d) (w 0x884120419585d2 0xa2c44842218702 0x3041944241918e 0x306174839b0d62))) (q (q (w 0x2632136c5450251 0x28c404982ad0552 0xc1a145c6150066 0x14214cc2eb06f2) (w 0x139400640518102 0x1fcc0b387e6853f 0x14c00741678056 0x14e22485310a5e)) (q (w 0xcfc27180571049 0x15e42780331076 0x20ec153c33f00a5 0xaac02b88168557) (w 0x41c4dc877e80af 0x4dc412852f002e 0x11241178627021e 0xa7c30784ad14c6))))))))) (q (q (q (q (q (q (q (q (w 0x3aa083c0331076 0x46447f8345161a 0x148c3cb82e908fe 0x38a075c03309c6) (w 0x24c17589110546 0x18f4418820d142e 0x210c2078593005e 0x205c291803309c6)) (q (w 0x112c37e85128127 0x52c5a78b190a7a 0x162c125805f028e 0x18f4418820d03c6) (w 0x24c0728593005e 0x15c29180eb0fc6 0x205c27188031076 0x1e4a02bc033020e))) (q (q (w 0xcc08c891f030e 0x213c02b88248127 0x444260899e80af 0x6d414c8241022a) (w 0xcc27280e51372 0xa3a071c31d0056 0xba446382330472 0x38e071831d0056)) (q (w 0x38c14983030041 0x22403a81e703d2 0xc7401585850a8a 0x8601982e9031e) (w 0x43451185cb07e9 0x1a2c34086930daa 0x26004881a80eb 0xec0a8803903a1)))) (q (q (q (w 0xfbc4ab80ca8077 0x55426c805b0626 0x3944dc81b5021e 0x364309803309ca) (w 0x151401087e3068e 0x159401785c11062 0x131401980571086 0x5ec0ac4021895a)) (q (w 0x10ac228809b12e2 0x78c4ff87890b56 0x842c4802f1062 0x8601980571006) (w 0xcc27280e50199 0x1ec11182648137 0xd1c1d6826904a2 0x210c0ca87e30197))) (q (q (w 0xc43f140cd8efe 0x1dfc06680cb01ce 0x200c17083130136 0x8440b812f1086) (w 0xc6019805709ca 0x1284066c9ef002d 0x103c3a082e5048e 0x1dfc0e1803309ca)) (q (w 0x27fc054842a81b3 0x364017883103c6 0x1f8c04d877f04d2 0x4bc3cb80311652) (w 0x200c01088170a46 0xcc02b84e51086 0x8444ce86368043 0x8441240318b9a))))) (q (q (q (q (w 0xb9412380cc8043 0x8442740578392 0x1ddc15387708043 0x20d415388108137) (w 0x25e401c891e8153 0x21408e81a503da 0x95406240cd918e 0x1c5406680030f0e)) (q (w 0x474042868b04ea 0x7f446382e9044e 0x2a401984e50c2a 0x32a001c02102ce) (w 0x14c3ea80c585c2 0x33611a833f0136 0xe01081ab0006 0x5b409b852f0351))) (q (q (w 0x87439d834f00a2 0x67c02840d992ee 0x150c06c87350102 0x6c404d82550bfa) (w 0x247c106803902a6 0x45402e87150732 0x9d434780350082 0x6ac05481a50d16)) (q (w 0xa442f082e901be 0xcc272861503fa 0x8400180db01ce 0xe01081ab019a) (w 0x1272028c11d06e9 0x148c27280ff0202 0xcbc05d80ec8103 0x214c0f280510102)))) (q (q (q (w 0x11c2918463152a 0x185400189d9050e 0xe01984e50042 0xc41e82a71031) (w 0x3bc02081a4808f 0x14dc50982308083 0x1a1c2f68ab902a6 0x39c06f891f0552)) (q (w 0x87c0ea8a7d0232 0x26e01984e505d2 0x1ec016834702e9 0xcfc3f2822b04d2) (w 0x20f40d5809b0f02 0xe0108003008e 0x1e1c044806903d9 0xc7401585850a8a))) (q (q (w 0xcc2f082e9031e 0x15e2508056808f 0x8e01187390eea 0x6e4023809b805e) (w 0x192434786530282 0xc7401581ab0526 0xa442f082e9031e 0x1bfa023c03309ca)) (q (w 0x146c4e78927140a 0x1de40e1850306ee 0x20445098a0908aa 0x1ab2023c1ab008e) (w 0x16142a2878706de 0x474069811102be 0xac17488c70482 0xcc0238847063a)))))) (q (q (q (q (q (w 0x186428286e08153 0x2241498231169e 0x2c0c2a2812906de 0x37c40c894502be) (w 0x159405480db01ce 0x211c18e802b05d2 0x259a023c033008e 0x16142a2833512d2)) (q (w 0x4fc30983ad068e 0xcc3b881ff0eea 0x1d4348803a8153 0x266c3ec854506a6) (w 0x3144fa856509ca 0x474189802f0152 0x11c01981ab044e 0xee01080030c2a))) (q (q (w 0x22cc21885b50265 0x43409286950142 0x266c3ec854506a6 0x18540198a5d0aca) (w 0x2860b980ac80eb 0x482056c3130189 0x9c403a81eb0a12 0x2a4056802b0fb2)) (q (w 0x6ac01d80df005e 0x185452e804713ea 0x253201dc0210006 0x280c45780f70142) (w 0x206409c821d069e 0x11c01d87810fca 0xcc00180210356 0x21428288668077)))) (q (q (q (w 0x39c5a786450862 0x214c0f280f300a2 0xa1c23185230f2e 0x185409789d914ba) (w 0x1ae2023c03309ca 0x9cc0e683a30c8a 0x7e45ac40518b52 0x8c429085370a12)) (q (w 0x29f40ea80510326 0xba402a825f04ce 0x46448f82190436 0x146023803309ca) (w 0x59203ac50915f1 0x129430b84f10f2e 0x4ac45f40a18a3a 0x2a6272825f0a6e))) (q (q (w 0x2ee29084690a7d 0xc2426485f91445 0x1b94249801d0a7e 0x1a8c3448157130a) (w 0x554284850500ea 0x139405d814f022e 0x1ec418440cd8066 0x76030801d0172)) (q (w 0x744c28b771355 0x14742648161003b 0x2ec066853d0a82 0x45c0aa811d008e) (w 0xcc272814f0226 0x1d40ab809a80c3 0x2e601984e50356 0x17ec24781bb0611))))) (q (q (q (q (w 0x33629088510a7e 0x14f42a0851d0039 0x14403085850172 0x53c08b8113019a) (w 0x7601984e502aa 0x193c04d81e90619 0x173c345406180ea 0x14cc2fb86810ade)) (q (w 0x1e5c03083f110a2 0x1440d5853716be 0x88400e81b9023a 0x7a028c03309ca) (w 0x5a4064401f83d2 0x7c4d5806905da 0x147426484c702a2 0x7e1f9803309ca))) (q (q (w 0x124c05086710dcd 0x7c29d84ef149e 0x47402381ab02c2 0x7e01984e50442) (w 0x7c030c6af0581 0x6ac028809b0a8a 0x1394110801d0372 0x161404d401f8066)) (q (w 0x88400e81b9003e 0x17200ec0330356 0xcc2728b4f130a 0x1d405a401f81ce) (w 0xcc27280ab003e 0x17dc5688152803f 0xf345a780f1130a 0x39c284850500ea)))) (q (q (q (w 0xcc27280bb01be 0x293c277809a80a3 0x14429e85410a3a 0x13940d580bb003e) (w 0x26a028c01d0066 0x161400e81ab003e 0x26a02ec03300a2 0x174290853f091e)) (q (w 0x13940d580510b0a 0x16d41e640518066 0x39c04d81610266 0x17601981eb01be) (w 0x172034c1a314e9 0x26c2c2854500c2 0x51412f80a900d2 0x7407380510372))) (q (q (w 0xcc27280470356 0xac056876c803b 0xec01081ab003a 0xec02388470006) (w 0x202a001c0210006 0x76001881d054e 0x7b44bc805b0025 0xc4c170881b0f0e)) (q (w 0x47434782e9005e 0xba40c7889103b2 0x1fac11080870fae 0xee04387d68027) (w 0x3441380131015 0xc6413582928027 0xa0c004803b04da 0x4c413880b0fd6))))))) (q (q (q (q (q (q (w 0x84019801d0aca 0xb8413e40098006 0xcc10f827b0fae 0x17140684013904e) (w 0xff440d800f0b6a 0x111c40e8773005e 0x83401c81530362 0x296c48f8aa9111e)) (q (w 0x4642f0839b073a 0xcc27181d514fa 0x4c07280e701b6 0x1f5c19f80c4803b) (w 0x6f201dc81d0ee6 0x19dc04582cb0162 0x1bec37e865b0d3a 0xa24229846b0a22))) (q (q (w 0xa6c0d080410c5a 0x54c27585f309a2 0xfc1188a77008a 0x247c15486870072) (w 0x75453e8119003a 0x39406f803b05d2 0xc010801301ce 0x4e019800909c6)) (q (w 0x17841cd80550429 0x29f408c82671402 0xcc27182e903aa 0x143c1a8401d8c2a) (w 0x32c40d8773024e 0x15940198283005e 0x1f5c17083130fd6 0x74110811d02b6)))) (q (q (q (w 0x1f5c05687728073 0x209c00e803901ca 0xc01080090026 0xfda001c003103e) (w 0x129458c84cb022e 0x212004c42d0a4e 0x15c39a401396da 0x1f5417c840f04d2)) (q (w 0x76019829f1016 0x90c0f181c50ee5 0x191201cc7d71036 0x214031805f141a) (w 0xa2c11d85ab0726 0x103c01181e30b16 0xbc00e80390356 0xcc14f811d13ea))) (q (q (w 0x1a4c07d8248803b 0x162c14582710d62 0xcc3f3880d03c6 0x4fc531403b93ea) (w 0xfe2c5857f0fb2 0xa2c42986b10249 0x24e43ba851b03c6 0x106309813f0486)) (q (w 0x16d445982a50db1 0x65c35881250d26 0x8a022c1e30516 0x146138823d00ca) (w 0x185402080450fb1 0x286c020c033007e 0xec01c803f00a2 0x39c4fa8033005e))))) (q (q (q (q (w 0x7600e80df01ca 0xd1405981c1163d 0xa44009403985d2 0x8c40d840f0406) (w 0x274c30a89ed0072 0xcc14f85e1110a 0x1fdc2c5882a8027 0x4e019802f0026)) (q (w 0x22cc05b401d803a 0x49452e89ff0856 0xa2c13886b10492 0xa01dc61503c6) (w 0x92200ec021003a 0xa2c3c585b5024e 0xcc08e82210b16 0x118c023827a807f))) (q (q (w 0x4740ad803f04c6 0xfe14380930442 0x92434782170c89 0x78c14582710d62) (w 0xcc143802f1036 0x22022c0df01ce 0x79413b832f0da6 0x2a5429180470102)) (q (w 0xcc271861508c6 0x2400980448013 0x138c1468287007e 0xc010801d0066) (w 0xba405e80388013 0x162c40c82430fca 0x211c017883303c6 0xcc0d58781100e)))) (q (q (q (w 0x240018021104e 0x26c428480368027 0x16b200ec0330b16 0x92c57b82c70312) (w 0x1940dc8925049e 0x1f9413480570e86 0x1e0400e83810342 0x7142c58a0d104e)) (q (w 0x138c0f186b10b56 0x198c01b401d8066 0xcc2c581e31362 0xc00e8020806f) (w 0x33a00ec0130012 0x7c57b8645091e 0x103c0dc892501be 0x1fbc0d5802300ca))) (q (q (w 0x84017801d1036 0xcc00984e30006 0x1d12001c009108e 0x260018763125a) (w 0x2242fe80c302c5 0x1d645838545118e 0xba40c8802f00a6 0x240be81990e9a)) (q (w 0xcc3b186150626 0x8a2004c0030eaa 0x17bc093849b092a 0x18ac2e485b30b6a) (w 0x297436980750cd2 0xc642a280850d2a 0x14c3a68759160e 0xc4c3ad80070332)))))) (q (q (q (q (q (w 0xcc3a987630c2a 0xe0c3a2837b0702 0xc017819105c2 0x1d4c00480030eaa) (w 0x2600187610006 0x18f2009c0030ea9 0x70c493401d8456 0x5c0b1850306ee)) (q (w 0x192c0c180191466 0x2ae45b28259030a 0x1d3417486610bc2 0x18ec2e48297003a) (w 0x23143a28463152a 0x1854009852309be 0xc4c019875b000e 0xc00487610aca))) (q (q (w 0x1d1200cc0030ec6 0xc4c3b0892d018a 0x4ea00ec0130006 0x94c2a2874d050a) (w 0x1d840c8801d0c2a 0x1d643ad80070a46 0x4c26f80030032 0xc3b180330012)) (q (w 0x24b400380408013 0x1d5c138875b0026 0xc7400187630012 0x344313800e8033) (w 0x183c0e184ad1196 0x23bc3ac80db06ee 0x643a687831122 0x4c3ad892d0e8a)))) (q (q (q (w 0x1d8c004875703c6 0xc3b080030ea6 0x1c01d4019805e 0x1d8400480130eb6) (w 0xc18e87630006 0xd6c2d8811e803b 0x1d8c26f8523150e 0x1e0c37c87590b26)) (q (w 0x743a682e908fe 0x1d6c2c580370706 0x4c001876109be 0x64401980090032) (w 0x23c03540038006 0xc0f981c70106 0x4b40d6824c8013 0x3c46680968027))) (q (q (w 0x6613f81dd01fa 0x2441d83d11061 0x82a00ec003017e 0x2fc00c801d125a) (w 0xc0d6812d0012 0x6a41db8460803b 0x5c13081770822 0x14bc1f38a0509aa)) (q (w 0x1664009800f0c02 0x71c0968009004e 0x10200fc003035a 0x1f643f1892d04e2) (w 0xc0a18007003a 0x76004801f0fee 0x1f5c40e83d11035 0x76004801f003a))))) (q (q (q (q (w 0xf44010c0bf1065 0xc00e883d0fca 0xc0968a630012 0x2400f857e803b) (w 0xc9c454401f8066 0x1a84200887f0026 0x4b42c1801f0c1e 0x73c02540138006)) (q (w 0x6b4009801d0692 0x4e001812d038e 0x23bc448807f0b01 0x148c5b28661000a) (w 0x50c003847f09be 0xba401988430006 0x4c40b8009110a 0xa00ec7e3109e))) (q (q (w 0x7600e80130086 0x47200fc0bf1019 0x8e00181430182 0xd5c01e84670749) (w 0x65c1bb85b501a2 0x9fc40683d1163e 0xdcc0a18007017e 0x1a4c3b886150006)) (q (w 0x24b4011868b0e2a 0x6bc0098811110a 0xc0e388190012 0x3fc09d40278026) (w 0xbcc192825f117e 0x1984347811b0c8a 0x2a1c29182870046 0x50c0038885125a)))) (q (q (q (w 0x11fc26f81af0006 0xde019800905d2 0x1e0441e83fd0031 0x25cc08788e3041a) (w 0xf4458f80bd01a6 0xba4001815f03c6 0x9c01b8009035e 0xa8c0db8066806f)) (q (w 0x84c38888e30b76 0x3a40f580050c9e 0x14340ae818d01c2 0x1c01b82791392) (w 0x137c0d780030286 0x24174802708fe 0x2fc3fb40058066 0x10c0048003000a))) (q (q (w 0x16009801d0006 0x1c021803b0205 0x1f7400480030286 0x1f9400e8013000a) (w 0x235c00b4005800a 0xd2407e8209122e 0x1e400b40078396 0xd24104806f110e)) (q (w 0x160018005038e 0x162c009801f0005 0x760048033000a 0x43c0c284670031) (w 0x160c1ad81af0046 0x148c2bf84df0b12 0x24b43ba8463152a 0xc0a1809d003a)))))))) (q (q (q (q (q (q (w 0xcc002858b0022 0x1c08140198012 0x27449687750032 0x4400181430b16) (w 0x8400280090066 0x2401980030b16 0xc0098043000a 0x42407c81ee8007)) (q (w 0xc16181f0800b 0xac05181be800f 0x12004c119063a 0x48c3ef40058006) (w 0x191425388090f1e 0x46418e802b0da6 0x4640c087928023 0xa1c004401389c6))) (q (q (w 0x2640f0400989c6 0xc256834101ea 0xc12d87528033 0x7e001823e803b) (w 0x35a010c003055d 0xc07c40238006 0xce001810a804f 0xb4a01bc0030211)) (q (w 0xc16a40398006 0xf600181488077 0xb32000c0030001 0xc17f403f8006) (w 0x10e001830e8083 0xc5a022c0030299 0xc18a40478006 0x14600183228097)))) (q (q (q (w 0xcca029c0030529 0xc1b840558006 0x13e001804e80bb 0x972005c0030015) (w 0xc17b40618006 0x1a600180d480cf 0xad2035c003041d 0xc063406f8006)) (q (w 0x1e600182c280eb 0x62a03fc00303e9 0xc01240818006 0x20e00182ba804b) (w 0x4c200ac0030029 0xc0ed40858006 0xe00181a6810f 0x5a044c5db0501))) (q (q (w 0x62045c043140a 0x23e3a280198086 0x5a049c0190ee5 0x99201fc051007e) (w 0xb3c11280490626 0x11c00b803b0502 0x20403f8051003e 0x1e4011800700de)) (q (w 0x12603c8256808f 0x5c010c07f0041 0x3a04bc05100aa 0x22c520852f03ee) (w 0x14404b807b08ee 0x89402440978086 0xdc102409980e2 0x12b402a8017013e))))) (q (q (q (q (w 0x894053805880ab 0xf402a8071027a 0x10c0238079012e 0x54042803e807b) (w 0x5603c80390c26 0x14fc007848d04dd 0x22c28d85310a5e 0xfe021807b08ee)) (q (w 0x26bc023c177013d 0xfc02cc037004e 0xa7c00c877f036a 0xcc0104085895a) (w 0x21401e4021802e 0x20404c82808067 0x5c011801f0076 0x1bc025800700fe))) (q (q (w 0xf0c039400780f2 0x151418c8a5d00a6 0x146c3bb8b650b0a 0x1de430a8a05045e) (w 0x20a00fc02f0eea 0x7c0338017006e 0x12b430a80430032 0x5401580790ed6)) (q (w 0x14401f4015800e 0x6d403c886706ee 0x16400b40198a1a 0xa7c00c8014803f) (w 0xa8200ac03d0066 0xc4c0388a0511c2 0xdc01380828033 0x12b40218019002e)))) (q (q (q (w 0x660288020802f 0x544128615002d 0x1d4047401580f2 0x15140188090802f) (w 0x8bc28d8759084e 0x10c02a8035140a 0x16dc2c584ad0eb6 0x1854286862b1452)) (q (w 0x1d400b817d009e 0x5e0178001010e 0xc022803905bd 0xbc00a8001002e) (w 0x6cc2ba8428802f 0x281439b82a100ca 0x1d54256800d048e 0x12b4021801f00ea))) (q (q (w 0x5400b809302fa 0x1c41168048802b 0x25404485ee802f 0x5c414e800f0936) (w 0x8dc0cd819d02de 0x3e017859300de 0xc4c2f7898303f5 0x74c17085b30b6a)) (q (w 0x19bc283848d0c56 0x1dc40da81d70a1a 0x1f9c40b80070c2a 0x203440580011022) (w 0xbc00a801d053e 0x7400587d4803b 0x1b2403b4015802a 0x11c020401d8086)))))) (q (q (q (w 0x1c517801d004e 0x205402184ad0626 0x1d7c4118001002a 0x560178075002a) (w 0x193c2a287950eb9 0x10c41978065081e 0x2bdc29f849d149e 0x212a00ec5230f2e)) (q (w 0x7e00a84c5004a 0x1d84425804d1075 0x164c1ad402180ea 0x1d8429181190042) (w 0x2c425402180ea 0x4d400f80210fc6 0x7e00a80750ec2 0x1d6c00380690e89))) (q (q (w 0xac03a875f00ea 0x148c5504021863a 0x94003877c804b 0x5401081350012) (w 0x2c0014021803e 0x62001c0750ebe 0x1daa00bc377002e 0x2c01587dd00d2)) (w 0x943be4019800e 0xc0038019004f 0x540108003026a 0x19803e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026874047126118425),(1,442392),(2,12349374611),(3,1286184),(4,38388007003771790749523993),(5,1499257),(6,786521),(7,8523386667232270721172),(8,982950990770604649458381668356),(9,314474553374853456229895970824),(10,1040470),(11,127005941538856),(12,8523620392),(13,396334361072549893),(14,778590804504532453478438018254341287838089406976861929497),(15,8523841633),(17,1286293),(18,38388006895680451890094105),(19,386275680264037913959716282393),(20,101166076723240),(21,1491011),(22,1351806),(23,229),(36,11141185576),(38,314473343784955576140735782937),(43,10537287825),(46,4686035995257410535452),(48,12617810067),(52,314474553374939047716452843549),(53,1499293),(54,2576123542325020376815560762269718),(55,1548445),(58,153),(60,1515560),(61,9799016488),(62,8456511577),(67,15301640216),(87,69826370822199),(104,986391683225854100),(130,4686035993059998187599),(154,5973401625),(181,932341890627543180),(188,14362083352),(191,8781695139557582176397),(233,68727664771117),(235,4612122915975123410969),(240,14832746653),(242,4612235510914550005837),(256,1416248423091927156538183912380439050125164585),(259,1026915284114505769),(283,120958158610580),(290,3246874677494522519559),(323,69827377848407),(326,69824894656579),(408,4685909894469522219040),(415,15638257704),(429,574473998380395573859582402582),(430,4706090994733196768821022690828313),(469,3579060193706555678737),(532,14094540948),(561,572025878663061551),(578,8052334516393199116736534071681042),(587,981897982155882520),(597,14631444600),(631,563007134804615245),(815,69827377872990),(817,468429892825489444),(839,1783483730447679532),(878,14610298737421724516418),(1065,69827377741886),(1071,574473998380517170498087870489),(1075,69827377725500),(1171,990895282853224595),(1172,62870636653085369849487502),(1200,69827377856572),(1332,119687567288493311217205314),(1354,572025879535558743),(1360,4612122919274195165209),(1377,172884213794315999365151217887529065201710),(1420,572007186361409558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724971 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xac418e802b0401 0x125c25184288043 0x14140108467020a 0x8c02e81e501a2) (w 0xac43a281c300de 0x137c42980690cbe 0x148c3af80870eb6 0x7c30a801500ea)) (q (w 0xbc18e802b0032 0x15c1d5873e8043 0xae03781c3124e 0x184494808d040d) (w 0xb9402b80a502d6 0x78419881b90e7e 0x344255802b0a06 0x1df4011806f0386))) (q (q (w 0x4d4004802f004a 0x6400f80150042 0x6e402b87308013 0x1bc0e1801d124e) (w 0x2c3ec876b0b16 0x1742818505005e 0x118c4298aa103ca 0x148c1468287152a)) (q (w 0xc09a80190c2a 0x6600a801f0012 0x643f0806b004d 0x7c0048003026a) (w 0x264128003802a 0x16c024820d00d9 0x46440d85850026 0x13140018179001a)))) (q (q (q (w 0x2b0a00cc02f002a 0x206c43389610a1e 0x54001881f0fd6 0x2bc1ce8017005e) (w 0xcfc1ae885f06b6 0x1c3b98019103a 0x5e4004811900f2 0x344118015098a)) (q (w 0x198c0e940078006 0x162c34786dd03be 0x91400d8010802f 0x17640bf40198232) (w 0x8dc007819d092a 0x1bc011805d0a06 0x3e017859302fa 0x4c02f80630021))) (q (q (w 0x640d8800f0ee6 0x2bc1ce8529002e 0x164c1ae885f06b6 0x2c6430a881f0fd6) (w 0x207440d81190012 0x13140bc800d009a 0x1c0178003002a 0x1f5a003c0031046)) (q (w 0xc41180070016 0x1ec03c80288007 0xc0168079000a 0xc03a8762800b) (w 0x1bc0308056800f 0xc00083ab0e86 0x1c016802f000a 0x13bc53440098006))))) (q (q (w 0x3742428aa103ae 0x211c2c5814f109e 0x408c8833100e 0xbc0018005036a) (w 0x1c0048781109a 0x1f92000c00300fa 0x442680030016 0x188270006)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h79 h81 h96 h100 h106 h108 h120 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4098 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R u100 Z1799 100),(R u121 Z2936 121)⟩,⟨(R u100 Z186 100),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1988 101),Z3500⟩,⟨(R u106 Z500 106),Z1288,Z2325,Z3752⟩,⟨Z683,Z1518,Z2646,(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4136 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,Z962,(R (R u100 Z1869 100) u108 108),(R u121 Z3150 121)⟩,⟨(R u79 Z331 79),(R u21 Z1130 21),(R u120 (R u100 Z2056 100) 120),Z3551⟩,⟨(R Z538 u15 15),Z1353,Z2387,Z3866⟩,⟨(R u79 Z761 79),(R (R Z1576 u15 15) u32 32),Z2700,Z4018⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4157 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,Z992,(R u101 Z1898 101),Z3318⟩,⟨(R u1 Z408 1),(R u85 Z1170 85),(R (R u106 Z2168 106) u122 122),Z3613⟩,⟨Z558,(R u96 Z1421 96),(R (R Z2461 u64 64) u176 176),(R Z3916 u126 126)⟩,⟨(R u79 Z805 79),(R u128 (R u96 Z1648 96) 128),(R u120 Z2792 120),(R Z4041 u112 112)⟩⟩,⟨⟨Z152,Z1038,(R u101 Z1940 101),Z3412⟩,⟨Z465,(R u96 Z1225 96),Z2230,Z3668⟩,⟨(R Z616 u108 108),(R u21 Z1458 21),(R Z2592 u122 122),(R Z3938 u126 126)⟩,⟨Z897,(R u100 Z1750 100),(R Z2858 u127 127),(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4102 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z933 u81 81),Z1811,(R u121 Z2943 121)⟩,⟨(R Z271 u5 5),(R u21 Z1080 21),(R u101 Z1999 101),Z3506⟩,⟨(R u106 Z504 106),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2343,Z3769⟩,⟨(R Z693 u142 142),(R Z1524 u32 32),Z2656,Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u37 Z1875 37),Z3178⟩,⟨(R u79 Z346 79),(R u21 Z1140 21),(R u57 Z2083 57),Z3559⟩,⟨(R u79 Z543 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2399,Z3896⟩,⟨(R u79 Z773 79),(R u96 (R u79 Z1582 79) 96),(R u37 (R u21 Z2720 21) 37),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4161 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1906 37),Z3323⟩,⟨(R Z429 u137 137),Z1194,Z2188,Z3637⟩,⟨Z570,(R u96 Z1426 96),(R u121 Z2516 121),Z3922⟩,⟨(R u96 (R u79 Z811 79) 96),Z1659,Z2806,Z4045⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1045 21),(R u37 Z1959 37),Z3424⟩,⟨Z476,(R u57 Z1239 57),(R u37 Z2278 37),Z3691⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1478 85),Z2604,Z3944⟩,⟨Z903,(R u106 Z1755 106),(R u120 Z2901 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u100 Z1848 100),(R u121 Z3040 121)⟩,⟨Z288,(R u85 Z1103 85),Z2026,Z3522⟩,⟨Z515,Z1331,(R Z2351 u42 42),Z3817⟩,⟨Z708,(R u96 Z1537 96),Z2677,Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4146 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z376 u136 136),(R u21 Z1144 21),(R u121 (R u106 Z2100 106) 121),Z3602⟩,⟨Z547,Z1384,(R u79 Z2426 79),Z3902⟩,⟨Z777,(R u79 Z1591 79),(R u101 (R u85 Z2746 85) 101),Z4029⟩⟩,⟨⟨(R u65 Z127 65),Z1016,(R u37 Z1911 37),Z3328⟩,⟨(R u65 Z443 65),(R u120 Z1215 120),(R (R Z2195 u59 59) u171 171),Z3644⟩,⟨(R (R Z589 u28 28) u140 140),Z1434,Z2548,Z3927⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R Z2827 u56 56),Z4051⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1052 21),(R u37 Z1970 37),Z3443⟩,⟨Z488,(R u57 Z1251 57),(R Z2299 u173 173),Z3701⟩,⟨(R u79 Z648 79),(R u85 Z1490 85),(R (R Z2616 u59 59) u179 179),Z3951⟩,⟨Z921,Z1782,(R u57 Z2923 57),Z4088⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4132 u127 127),Z35,Z35⟩,Z954,(R (R u100 Z1865 100) u108 108),(R u57 Z3112 57)⟩,⟨Z300,(R u85 Z1109 85),(R u120 Z2047 120),Z3546⟩,⟨Z522,(R Z1339 u122 122),(R (R Z2379 u112 112) u126 126),Z3823⟩,⟨Z719,Z1553,(R u120 (R u100 Z2685 100) 120),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4151 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z985 u81 81),(R u101 Z1892 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z403,(R u85 Z1166 85),(R u106 Z2161 106),Z3609⟩,⟨Z554,Z1390,Z2450,Z3910⟩,⟨Z795,(R u128 (R u96 Z1641 96) 128),Z2773,Z4034⟩⟩,⟨⟨Z139,Z1029,(R u101 Z1933 101),Z3373⟩,⟨Z455,(R u96 Z1219 96),(R Z2220 u108 108),Z3661⟩,⟨Z612,(R u21 Z1449 21),(R (R Z2567 u58 58) u178 178),Z3933⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R u120 Z2838 120),Z4057⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1062 85),(R Z1983 u167 167),Z3488⟩,⟨(R u106 Z495 106),(R u121 Z1271 121),(R u101 Z2311 101),Z3743⟩,⟨(R u79 Z660 79),Z1506,Z2642,Z3955⟩,⟨Z925,(R Z1789 u36 36),(R u57 Z2927 57),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4099 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z930 u81 81),(R u100 Z1800 100),(R u121 Z2937 121)⟩,⟨(R u100 Z187 100),(R u21 Z1077 21),(R u101 Z1995 101),Z3501⟩,⟨(R u106 Z501 106),Z1305,Z2329,Z3753⟩,⟨Z684,Z1519,Z2647,Z3981⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4138 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R (R u100 Z1870 100) u108 108),(R (R Z3155 u126 126) u127 127)⟩,⟨(R u79 Z334 79),(R u21 Z1131 21),Z2064,Z3553⟩,⟨(R u79 Z539 79),Z1355,Z2388,Z3867⟩,⟨(R u79 Z768 79),(R (R Z1577 u15 15) u32 32),(R u37 (R u21 Z2710 21) 37),Z4020⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4158 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z995,(R u101 Z1901 101),Z3319⟩,⟨(R u1 Z415 1),Z1180,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3632⟩,⟨Z565,Z1422,Z2488,(R Z3917 u127 127)⟩,⟨(R u96 (R u79 Z806 79) 96),(R u128 (R u96 Z1650 96) 128),(R u120 Z2795 120),Z4042⟩⟩,⟨⟨Z155,Z1039,(R u101 Z1941 101),Z3413⟩,⟨Z470,(R u120 (R u96 Z1226 96) 120),Z2233,Z3670⟩,⟨(R Z617 u108 108),(R u21 Z1461 21),(R Z2593 u122 122),(R Z3939 u127 127)⟩,⟨Z898,(R u106 (R u100 Z1752 100) 106),(R u120 Z2888 120),(R Z4063 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4124 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z934 u81 81),Z1817,(R u121 Z2944 121)⟩,⟨(R Z272 u5 5),(R u21 Z1081 21),Z2009,Z3517⟩,⟨(R u106 Z505 106),(R (R Z1313 u58 58) u154 154),Z2344,Z3810⟩,⟨(R Z695 u142 142),(R u96 Z1527 96),Z2662,Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u37 Z1878 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R u21 Z1141 21),(R Z2086 u42 42),Z3598⟩,⟨(R u79 Z544 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3898⟩,⟨(R u79 Z774 79),(R u96 Z1584 96),(R u101 (R u85 Z2736 85) 101),Z4026⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4165 u124 124) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1907 37),Z3325⟩,⟨(R u65 Z434 65),(R (R Z1204 u32 32) u56 56),(R (R Z2191 u59 59) u171 171),Z3639⟩,⟨Z576,Z1428,(R Z2537 u81 81),Z3923⟩,⟨(R u96 Z815 96),(R u37 (R u1 Z1666 1) 37),Z2823,(R Z4047 u124 124)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1046 21),(R u37 Z1960 37),Z3427⟩,⟨(R Z481 u42 42),(R u57 Z1242 57),(R u37 Z2281 37),Z3694⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1481 85),Z2610,Z3945⟩,⟨Z904,(R u106 Z1756 106),(R u128 (R u120 Z2902 120) 128),(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,Z944,(R u100 Z1850 100),(R u121 Z3041 121)⟩,⟨Z290,(R u85 Z1104 85),(R (R Z2034 u36 36) u56 56),Z3524⟩,⟨Z516,(R Z1336 u122 122),(R Z2354 u42 42),Z3818⟩,⟨Z714,(R u96 Z1538 96),(R u120 (R u100 Z2679 100) 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4147 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u101 Z1889 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z400,(R Z1154 u151 151),(R u121 Z2102 121),Z3603⟩,⟨Z548,Z1387,(R (R Z2429 u112 112) u127 127),Z3905⟩,⟨Z788,(R u79 Z1596 79),Z2753,(R Z4031 u124 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1018,(R u37 Z1913 37),Z3351⟩,⟨(R u65 Z446 65),(R u96 Z1216 96),(R Z2217 u108 108),Z3645⟩,⟨(R (R Z590 u28 28) u140 140),(R u96 Z1437 96),(R (R Z2562 u58 58) u178 178),Z3930⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2828 u56 56),Z4052⟩⟩,⟨⟨Z178,(R u21 Z1057 21),(R u37 Z1971 37),Z3445⟩,⟨(R u106 Z489 106),Z1256,(R u101 Z2304 101),Z3703⟩,⟨Z651,(R u85 Z1493 85),(R (R Z2618 u59 59) u179 179),(R Z3952 u112 112)⟩,⟨Z922,Z1785,(R u57 Z2924 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4133 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R (R u100 Z1866 100) u108 108),(R u57 Z3117 57)⟩,⟨(R (R Z321 u5 5) u15 15),(R u85 Z1111 85),(R u120 (R u100 Z2049 100) 120),Z3547⟩,⟨Z528,(R Z1340 u122 122),Z2382,Z3824⟩,⟨Z720,Z1566,(R u120 Z2686 120),(R Z4013 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4152 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z988 u81 81),(R u101 Z1894 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u85 Z1167 85),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3610⟩,⟨(R u79 Z555 79),Z1391,(R (R Z2456 u64 64) u176 176),Z3911⟩,⟨(R (R Z798 u15 15) u32 32),(R u128 (R u96 Z1645 96) 128),(R Z2776 u56 56),Z4036⟩⟩,⟨⟨Z141,Z1031,(R u101 Z1934 101),Z3376⟩,⟨Z459,(R u96 Z1222 96),(R Z2221 u108 108),Z3663⟩,⟨(R Z613 u108 108),(R u21 Z1452 21),(R Z2588 u122 122),Z3934⟩,⟨Z894,Z1712,(R u120 Z2839 120),Z4058⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1064 85),(R u101 Z1985 101),Z3491⟩,⟨Z496,(R u121 Z1274 121),(R u101 Z2316 101),Z3746⟩,⟨(R Z669 u69 69),Z1507,Z2643,Z3956⟩,⟨Z926,(R u100 Z1796 100),(R u57 Z2928 57),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4100 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z931 u81 81),(R u100 Z1801 100),(R u121 Z2938 121)⟩,⟨Z188,(R u21 Z1078 21),(R u101 Z1996 101),Z3503⟩,⟨Z502,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3755⟩,⟨Z688,Z1520,Z2649,Z3983⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z4139 u112 112) u126 126),(R Z61 u130 130),(R Z61 u130 130)⟩,Z968,(R u37 Z1873 37),Z3166⟩,⟨(R u79 Z335 79),(R u21 Z1132 21),(R u57 Z2076 57),Z3555⟩,⟨Z541,Z1358,Z2390,Z3868⟩,⟨(R u79 Z771 79),(R (R Z1578 u15 15) u32 32),(R u37 (R u21 Z2716 21) 37),Z4021⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4159 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1001,(R u101 (R Z1904 u69 69) 101),Z3321⟩,⟨(R u1 Z417 1),Z1182,Z2170,Z3633⟩,⟨Z566,Z1423,(R u57 Z2490 57),Z3918⟩,⟨(R u79 Z808 79),(R u128 (R u96 Z1651 96) 128),Z2798,Z4043⟩⟩,⟨⟨Z158,Z1040,Z1957,Z3415⟩,⟨Z471,(R u120 (R u96 Z1228 96) 120),Z2242,Z3689⟩,⟨(R (R Z639 u5 5) u15 15),(R u21 Z1462 21),Z2594,Z3941⟩,⟨Z899,(R u106 (R u100 Z1753 100) 106),(R u128 (R u120 Z2896 120) 128),(R Z4064 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4125,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u100 Z1845 100),(R (R u121 Z2945 121) u122 122)⟩,⟨Z284,(R u21 Z1083 21),Z2011,Z3519⟩,⟨Z506,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2345,Z3811⟩,⟨Z702,(R u96 Z1529 96),(R u120 Z2674 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u37 Z1879 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z374 u136 136),(R u21 Z1142 21),(R u121 (R u106 Z2093 106) 121),Z3599⟩,⟨(R u79 Z545 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3900⟩,⟨(R u79 Z775 79),(R u96 (R u79 Z1585 79) 96),(R u101 (R u85 Z2742 85) 101),Z4027⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4166 u124 124) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1908 37),Z3326⟩,⟨(R u65 Z437 65),(R (R Z1206 u32 32) u56 56),(R (R Z2193 u59 59) u171 171),Z3641⟩,⟨(R (R Z586 u28 28) u140 140),(R u96 Z1431 96),Z2541,Z3924⟩,⟨(R u96 Z817 96),(R u37 (R u1 Z1672 1) 37),Z2824,(R Z4048 u126 126)⟩⟩,⟨⟨Z175,(R u21 Z1049 21),(R u37 Z1961 37),Z3428⟩,⟨(R Z484 u42 42),(R u57 Z1245 57),(R u37 Z2287 37),Z3697⟩,⟨(R u79 Z645 79),(R u85 Z1482 85),Z2613,Z3947⟩,⟨Z906,(R u106 Z1758 106),(R u128 (R u120 Z2903 120) 128),(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u100 Z1851 100),(R u57 Z3106 57)⟩,⟨Z293,(R u85 Z1107 85),(R u120 (R u100 Z2043 100) 120),Z3525⟩,⟨Z520,(R Z1337 u122 122),(R u106 Z2362 106),Z3820⟩,⟨Z717,(R u96 Z1540 96),(R u120 Z2680 120),Z4005⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R Z983 u81 81),(R u101 Z1890 101),Z3231⟩,⟨Z401,(R u85 Z1156 85),(R u121 Z2106 121),Z3606⟩,⟨(R u79 Z550 79),Z1388,Z2437,Z3908⟩,⟨Z790,(R u96 Z1635 96),Z2770,(R Z4032 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1022,(R u37 Z1914 37),Z3352⟩,⟨(R u65 Z449 65),(R u120 (R u96 Z1217 96) 120),(R Z2218 u108 108),Z3649⟩,⟨(R (R Z591 u28 28) u140 140),(R Z1444 u124 124),(R (R Z2563 u58 58) u178 178),(R Z3931 u112 112)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R Z2829 u56 56),Z4055⟩⟩,⟨⟨(R u100 Z180 100),(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z3469⟩,⟨Z491,(R u121 Z1265 121),(R u101 Z2307 101),Z3706⟩,⟨(R u79 Z656 79),Z1496,(R (R Z2619 u59 59) u179 179),Z3953⟩,⟨Z923,(R Z1787 u36 36),(R u57 Z2925 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4134 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,Z957,(R u100 Z1867 100),(R u57 Z3118 57)⟩,⟨(R (R Z322 u5 5) u15 15),(R u85 Z1112 85),(R u100 Z2050 100),Z3548⟩,⟨Z532,Z1341,Z2383,Z3825⟩,⟨Z723,Z1571,(R u100 Z2689 100),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4153 u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,Z989,(R u101 Z1895 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z405,(R u85 Z1168 85),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3611⟩,⟨(R u79 Z556 79),Z1392,(R (R Z2458 u64 64) u176 176),Z3913⟩,⟨(R (R Z801 u15 15) u32 32),(R u96 Z1646 96),(R Z2777 u56 56),Z4037⟩⟩,⟨⟨Z146,Z1036,(R u101 Z1936 101),Z3382⟩,⟨Z460,(R u120 (R u96 Z1223 96) 120),Z2222,Z3665⟩,⟨(R Z614 u108 108),(R u21 Z1455 21),(R Z2589 u122 122),Z3935⟩,⟨Z895,(R (R Z1734 u36 36) u42 42),(R u120 Z2842 120),Z4059⟩⟩,⟨⟨Z184,(R u85 Z1068 85),(R u101 Z1986 101),Z3495⟩,⟨(R u106 Z498 106),(R u121 Z1277 121),(R u101 Z2317 101),Z3749⟩,⟨Z671,Z1510,Z2644,(R Z3958 u124 124)⟩,⟨Z927,(R u100 Z1797 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4101 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z932 u81 81),Z1809,(R u121 Z2942 121)⟩,⟨(R Z270 u5 5),(R u21 Z1079 21),(R u101 Z1998 101),Z3505⟩,⟨(R u106 Z503 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2333,Z3756⟩,⟨Z689,(R Z1521 u32 32),Z2651,Z3985⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4140 u112 112) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u37 Z1874 37),Z3167⟩,⟨(R u79 Z343 79),(R u21 Z1133 21),(R u57 Z2080 57),Z3557⟩,⟨Z542,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3895⟩,⟨(R u79 Z772 79),(R u96 Z1580 96),(R u37 (R u21 Z2719 21) 37),Z4024⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4160 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1010 u28 28) u148 148),Z1905,Z3322⟩,⟨(R u1 Z421 1),Z1188,Z2181,Z3635⟩,⟨Z567,(R u96 Z1425 96),Z2511,Z3920⟩,⟨(R u96 (R u79 Z809 79) 96),(R u96 Z1653 96),(R Z2804 u126 126),Z4044⟩⟩,⟨⟨(R Z163 u36 36),Z1041,Z1958,Z3417⟩,⟨Z473,Z1235,Z2276,Z3690⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1470 u157 157),Z2600,Z3943⟩,⟨Z901,(R u100 Z1754 100),(R u128 (R u120 Z2899 120) 128),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,(R u100 Z1847 100),(R u121 Z3039 121)⟩,⟨Z287,(R u21 Z1085 21),Z2020,Z3521⟩,⟨Z512,Z1328,Z2349,Z3816⟩,⟨Z705,Z1532,(R u100 Z2676 100),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4145 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,(R u37 Z1882 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u21 Z1143 21),(R u121 (R u106 Z2096 106) 121),Z3601⟩,⟨Z546,Z1375,(R u79 Z2421 79),Z3901⟩,⟨(R u79 Z776 79),(R u96 (R u79 Z1587 79) 96),(R u101 (R u85 Z2745 85) 101),Z4028⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4167 u126 126) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1910 37),Z3327⟩,⟨(R u65 Z440 65),(R u96 Z1213 96),(R (R Z2194 u59 59) u171 171),Z3642⟩,⟨(R (R Z588 u28 28) u140 140),(R u96 Z1432 96),Z2547,Z3926⟩,⟨(R u96 Z820 96),(R u37 (R u1 Z1677 1) 37),Z2825,(R Z4049 u127 127)⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1050 21),(R u37 Z1969 37),Z3430⟩,⟨Z486,(R u57 Z1248 57),(R u37 Z2291 37),Z3699⟩,⟨(R u79 Z647 79),(R u85 Z1488 85),(R (R Z2615 u59 59) u179 179),Z3948⟩,⟨Z920,Z1765,(R u120 Z2908 120),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4131 u126 126),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z946,(R u100 Z1857 100),(R u57 Z3111 57)⟩,⟨(R Z296 u69 69),(R u85 Z1108 85),(R u100 Z2044 100),Z3545⟩,⟨Z521,(R Z1338 u122 122),(R u106 Z2373 106),Z3821⟩,⟨Z718,Z1543,(R u100 Z2683 100),Z4006⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z984 u81 81),(R u101 Z1891 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z402,(R u85 Z1157 85),(R u121 Z2109 121),Z3608⟩,⟨(R u79 Z551 79),Z1389,Z2439,(R Z3909 u112 112)⟩,⟨Z792,(R u128 (R u96 Z1639 96) 128),Z2771,(R Z4033 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),Z1027,(R u101 Z1932 101),Z3372⟩,⟨(R u65 Z450 65),(R u120 Z1218 120),(R Z2219 u108 108),Z3651⟩,⟨Z599,Z1447,(R (R Z2565 u58 58) u178 178),Z3932⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2830 u56 56),(R Z4056 u112 112)⟩⟩,⟨⟨Z181,(R u85 Z1060 85),(R u37 Z1974 37),Z3475⟩,⟨(R u106 Z492 106),(R u121 Z1268 121),(R u101 Z2310 101),Z3742⟩,⟨(R u79 Z657 79),Z1500,Z2641,Z3954⟩,⟨Z924,(R Z1788 u36 36),(R u57 Z2926 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4135 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,(R (R u100 Z1868 100) u108 108),Z3129⟩,⟨(R (R Z326 u5 5) u15 15),Z1129,(R u120 Z2053 120),Z3550⟩,⟨(R Z533 u15 15),Z1352,Z2385,Z3854⟩,⟨(R u79 Z755 79),(R (R Z1574 u15 15) u32 32),(R u120 (R u100 Z2692 100) 120),Z4017⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4156 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,Z990,(R u101 Z1896 101),Z3317⟩,⟨Z406,(R u85 Z1169 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3612⟩,⟨(R u79 Z557 79),Z1393,(R (R Z2460 u64 64) u176 176),(R Z3915 u124 124)⟩,⟨(R u79 Z804 79),(R u128 (R u96 Z1647 96) 128),(R u120 Z2791 120),Z4040⟩⟩,⟨⟨Z149,Z1037,(R u101 Z1937 101),Z3384⟩,⟨Z462,(R u120 Z1224 120),Z2229,Z3666⟩,⟨(R Z615 u108 108),(R u21 Z1456 21),(R Z2591 u122 122),(R Z3937 u124 124)⟩,⟨Z896,(R u106 (R u100 Z1749 100) 106),Z2851,Z4060⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1073 85),(R u101 Z1987 101),Z3498⟩,⟨Z499,(R u121 Z1280 121),(R u101 Z2320 101),Z3750⟩,⟨Z674,Z1517,Z2645,(R Z3959 u126 126)⟩,⟨Z928,(R u100 Z1798 100),(R u121 Z2935 121),(R Z4097 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
