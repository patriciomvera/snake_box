import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2613440 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550840499) (lf 136903762026649) (lf 141303956250849)) (node (lf 26940249612297) (lf 16980091053) (lf 140202699612375) (lf 3211569)) (node (lf 123708011454609) (lf 56630687883271) (lf 16980517101) (lf 3342703)) (node (lf 7315365933) (lf 53331750363153) (lf 16577781943) (lf 105565330604086))) (node (node (lf 73735) (lf 34638307680295) (lf 8255168603) (lf 3293443)) (node (lf 3691192327) (lf 140200686117051) (lf 8302034753247350751392) (lf 3326271)) (node (lf 1368103) (lf 44535120453641) (lf 1648386740367253550) (lf 131951059927056)) (node (lf 4228243471) (lf 132506252353737) (lf 17114816731) (lf 138551351017536))) (node (node (lf 40134925950983) (lf 4501284810151336230938) (lf 12839366271999406669900) (lf 3227927)) (node (lf 14496825497) (lf 35738289143840) (lf 56631493189671) (lf 3293515)) (node (lf 127005875364007) (lf 6241787981) (lf 62129789829200) (lf 139648178307096)) (node (lf 62125695688745) (lf 5704933445) (lf 1139548160517701820) (lf 139652204838996))) (node (node (lf 92919001325701) (lf 11658900736126696718380) (lf 14832804045) (lf 3227941)) (node (lf 35736342700049) (lf 46734143692805) (lf 2040049) (lf 3342687)) (node (lf 792726454291169416) (lf 14027448519) (lf 2023635) (lf 105564391079976)) (node (lf 132504104607919) (lf 1108004270019068102) (lf 9445881518900173848766) (lf 138554572243056)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 136903761928345) (lf 9482770506747171700960)) (node (lf 6493974569610265067656) (lf 35738356211759) (lf 1843297) (lf 3326257)) (node (lf 29139809902597) (lf 118211393167559) (lf 132507057627309) (lf 3309947)) (node (lf 12684992677) (lf 12396644407632368042000) (lf 140754200477912) (lf 123157516910646))) (node (node (lf 581639) (lf 34088551858214) (lf 14832853147) (lf 3178761)) (node (lf 152835740336134) (lf 140200551866551) (lf 9445746396616225063072) (lf 3227973)) (node (lf 30239321546759) (lf 40136872591368) (lf 140203907735727) (lf 92369177608216)) (node (lf 12819243183) (lf 1728595) (lf 68726792364093) (lf 123158724870216))) (node (node (lf 40134925950981) (lf 16845856923) (lf 139103322218715) (lf 3195163)) (node (lf 1269787) (lf 106115691421857) (lf 56631426072614) (lf 3293521)) (node (lf 1384489) (lf 5167947789) (lf 62129655382064) (lf 1572928)) (node (lf 26941055115281) (lf 120960776315090) (lf 69827243532351) (lf 136353804124246))) (node (node (lf 110512261243017) (lf 12685107381) (lf 53332690034775) (lf 3211559)) (node (lf 1297071879269580816) (lf 117111747322053) (lf 2039977) (lf 3309923)) (node (lf 163831125229612) (lf 14966972615) (lf 2056371) (lf 126455112319016)) (node (lf 106114751766673) (lf 119311441764553) (lf 141304359002337) (lf 106114751766673)))) (node (node (node (lf 303109) (lf 4094074917) (lf 9150593986187843141784) (lf 9482761497348356702400)) (node (lf 115460667555987) (lf 69823216672815) (lf 53332555735073) (lf 3277117)) (node (lf 99517413531813) (lf 127008023109831) (lf 139104127393965) (lf 92368640737296)) (node (lf 8707709976289488437388) (lf 132506252353743) (lf 8389615675) (lf 139650191573046))) (node (node (lf 11208351879) (lf 135252212596902) (lf 1810525) (lf 3211535)) (node (lf 1253401) (lf 1144019321196298414) (lf 1941701) (lf 3211591)) (node (lf 56628540137479) (lf 745549) (lf 131407143362735) (lf 109961363914776)) (node (lf 11745419407) (lf 1522266157846528083) (lf 563017030879117372) (lf 138551887888456))) (node (node (lf 40134926082057) (lf 68723570860085) (lf 16980353243) (lf 3178785)) (node (lf 119859250946194) (lf 1153027620231151792) (lf 131407143297191) (lf 3178845)) (node (lf 26940786647049) (lf 14832771277) (lf 1007699) (lf 1835104)) (node (lf 62126769446953) (lf 1761367) (lf 69827176415294) (lf 131956428636256))) (node (node (lf 11611021453) (lf 12953559221) (lf 1576312652513886294) (lf 3326247)) (node (lf 12953329817) (lf 117111478853765) (lf 16711753897) (lf 3244397)) (node (lf 12483674284) (lf 16040714383) (lf 17114800375) (lf 100067638165556)) (node (lf 132504104607889) (lf 136904298930391) (lf 141304358904033) (lf 132504104607889)))) (node (node (node (lf 11074117765) (lf 12148162724) (lf 6241869907) (lf 3219847)) (node (lf 5704687621) (lf 11732696719620923932718) (lf 53332488618016) (lf 3211583)) (node (lf 99517413499013) (lf 1035941177416278150) (lf 69826572574767) (lf 109960827043856)) (node (lf 7449485359) (lf 114912724066449) (lf 13946306041455445753914) (lf 123158187999296))) (node (node (lf 22541129293831) (lf 4094124083) (lf 53332555767885) (lf 3277077)) (node (lf 2214797321) (lf 35738356162593) (lf 129757540286628) (lf 3162443)) (node (lf 100617059377319) (lf 1794255) (lf 62129856946257) (lf 126454038577176)) (node (lf 16040452239) (lf 14698602707) (lf 139104127525053) (lf 126458065109076))) (node (node (lf 84122371432583) (lf 68723570810925) (lf 139103322218701) (lf 3293473)) (node (lf 120958896832666) (lf 1153027620096835744) (lf 1892553) (lf 3342685)) (node (lf 26391030824968) (lf 15906480325) (lf 679987) (lf 2064508)) (node (lf 91882494582086001678942224) (lf 51682885648454) (lf 9445881521099734106334) (lf 131956831289446))) (node (node (lf 918828891648401540) (lf 16980123837) (lf 140202833862875) (lf 3260715)) (node (lf 15101075617) (lf 1630279) (lf 68727060930605) (lf 3244399)) (node (lf 7315267629) (lf 44535388905489) (lf 17114783975) (lf 126455917625396)) (node (lf 3959857203) (lf 123709622493385) (lf 141304224751809) (lf 3959857203))))) (node (node (node (node (lf 17314136068) (lf 12148170899) (lf 136904298930377) (lf 141303956250817)) (node (lf 2951623176328392572936) (lf 1564735) (lf 140202699579599) (lf 3244337)) (node (lf 1351717) (lf 1468220762355195910) (lf 16175177901) (lf 3252619)) (node (lf 11879686309) (lf 62127843385361) (lf 16577650871) (lf 109963377180726))) (node (node (lf 2617319431) (lf 4228309043) (lf 6376087579) (lf 3318163)) (node (lf 5838675975) (lf 106115691372719) (lf 9445746397716005191840) (lf 3350935)) (node (lf 30239724216359) (lf 44535120437257) (lf 1648386740300070958) (lf 138548129792016)) (node (lf 7449600047) (lf 132506252353681) (lf 17114816699) (lf 139650862661696))) (node (node (lf 40133315338245) (lf 12819341499) (lf 12839492374438441861196) (lf 3277079)) (node (lf 14496768136) (lf 35738289045536) (lf 61029808136231) (lf 3342667)) (node (lf 127005338427527) (lf 7315529805) (lf 62129789829168) (lf 1376296)) (node (lf 62126769446959) (lf 6241820741) (lf 1153060608667254972) (lf 123159664394326))) (node (node (lf 110511187370117) (lf 106115557187765) (lf 16980353237) (lf 3260709)) (node (lf 53328528744465) (lf 46734412128261) (lf 1974473) (lf 3162467)) (node (lf 385069) (lf 14966989007) (lf 2023603) (lf 109962437656616)) (node (lf 132503030849681) (lf 1108007568621101254) (lf 9408965512754617893054) (lf 139654083887216)))) (node (node (node (lf 73733) (lf 33538661834789) (lf 9150593986187843240136) (lf 9482770506747171700928)) (node (lf 7674566190327676371080) (lf 69823350956087) (lf 53332690051153) (lf 3277107)) (node (lf 29140078338053) (lf 127007486189767) (lf 16980484301) (lf 3342715)) (node (lf 11611185293) (lf 12396716465226405969936) (lf 2056315) (lf 126456051843126))) (node (node (lf 4765048839) (lf 104465887019174) (lf 14967070931) (lf 3211529)) (node (lf 152837887819782) (lf 140200551833775) (lf 1859683) (lf 3293509)) (node (lf 56628540153895) (lf 43985364631560) (lf 132507191861423) (lf 98966247473176)) (node (lf 11879702671) (lf 5839167571) (lf 68727664902236) (lf 126457259802696))) (node (node (lf 22541666230281) (lf 1548349) (lf 15101305051) (lf 3244315)) (node (lf 18925174811) (lf 141300197744829) (lf 60480052314150) (lf 3342673)) (node (lf 26940786663461) (lf 7315628109) (lf 17248952559) (lf 1638472)) (node (lf 62125695672361) (lf 118761551708356) (lf 69826438225983) (lf 138552827412566))) (node (node (lf 1207006484530044932) (lf 139100906021045) (lf 69825498701915) (lf 3227943)) (node (lf 1297089471455625232) (lf 13758963909) (lf 1646761) (lf 3342691)) (node (lf 1433773) (lf 16040714439) (lf 1859795) (lf 131952670539816)) (node (lf 132504104607917) (lf 136903762043093) (lf 141304359002305) (lf 132504104607917)))) (node (node (node (lf 565253) (lf 32988906012708) (lf 9150593986187708924056) (lf 3162371)) (node (lf 3556974597) (lf 11732417495893935570990) (lf 53332622934096) (lf 3309885)) (node (lf 11611218085) (lf 127007486173319) (lf 1957999) (lf 98965710602256)) (node (lf 1433647) (lf 123709085573265) (lf 8523833435) (lf 109964048269376))) (node (node (lf 13356032135) (lf 135252682399910) (lf 53332555817045) (lf 3244303)) (node (lf 270361) (lf 1581121) (lf 1941669) (lf 3227975)) (node (lf 10846928735012546469894) (lf 22146662476) (lf 140203773255855) (lf 116558433779736)) (node (lf 16040452263) (lf 14430150867) (lf 68726725247036) (lf 139651399532616))) (node (node (lf 79790579942186610048679940) (lf 35738221977645) (lf 123709890928845) (lf 3211553)) (node (lf 12684894363) (lf 1153027620231151776) (lf 9076870067985174806694) (lf 3195229)) (node (lf 26391030841380) (lf 15906513101) (lf 1007667) (lf 1884262)) (node (lf 62125695639569) (lf 6376054867) (lf 69826371108926) (lf 136354475212896))) (node (node (lf 13758505101) (lf 139101174472885) (lf 1576329145255452762) (lf 3162411)) (node (lf 15100813465) (lf 14295867589) (lf 1117024664419893416) (lf 3309933)) (node (lf 1417261) (lf 1712209) (lf 16712130791) (lf 105565196386356)) (node (lf 8855234388183685070992) (lf 123709622509721) (lf 141304358904001) (lf 8855234388183685070992)))) (node (node (node (lf 13221601413) (lf 103366241173668) (lf 8255152219) (lf 3227907)) (node (lf 151736094490628) (lf 11732696719620923899950) (lf 123710025179297) (lf 3244351)) (node (lf 12148121765) (lf 1646665) (lf 69826438291503) (lf 117657408552976)) (node (lf 4228243495) (lf 132506252353741) (lf 17114833147) (lf 126456722931776))) (node (node (lf 40133315338247) (lf 8254890043) (lf 68725987057749) (lf 3293461)) (node (lf 119307817394313) (lf 35738221944865) (lf 1892455) (lf 3195211)) (node (lf 96218610196615) (lf 14631420108) (lf 62129856946225) (lf 131951596797976)) (node (lf 1450033) (lf 14430134419) (lf 1153060609606910172) (lf 131955623329876))) (node (node (lf 92919001325703) (lf 11658630518499585720364) (lf 15101305037) (lf 3326241)) (node (lf 120958896783500) (lf 1613893) (lf 1892521) (lf 3211615)) (node (lf 11879653543) (lf 13758931085) (lf 67076786634802) (lf 2080894)) (node (lf 91882494649641645491191824) (lf 9076798002144061571270) (lf 9445881521099734106302) (lf 138553901154406))) (node (node (lf 148437156880390) (lf 12685058221) (lf 123710025162959) (lf 3309867)) (node (lf 106113677861009) (lf 56630687899719) (lf 62129722466349) (lf 3260783)) (node (lf 4094009381) (lf 62128917192781) (lf 17114783959) (lf 131953475846196)) (node (lf 3959873587) (lf 136904298930389) (lf 141304224686305) (lf 3959873587))))) (node (node (node (node (lf 1204357) (lf 12550856883) (lf 123709622395033) (lf 141303956119745)) (node (lf 2951695233922430500872) (lf 35738356244535) (lf 1008928926708973774) (lf 3260721)) (node (lf 29140078370853) (lf 1468229558448218118) (lf 139104396091597) (lf 3187075)) (node (lf 12685025453) (lf 62128917192721) (lf 2039929) (lf 116560447045686))) (node (node (lf 4764803079) (lf 3691405351) (lf 4501428942933745877018) (lf 3326211)) (node (lf 5838921753) (lf 140200686117047) (lf 9445746397716005126304) (lf 3178821)) (node (lf 25841275035655) (lf 43985364631620) (lf 140203907735783) (lf 139647641436176)) (node (lf 4058562945784431820814) (lf 8855446076609906966728) (lf 2072701) (lf 116561655005256))) (node (node (lf 22541666164741) (lf 12685107355) (lf 12839492372788973043788) (lf 3293463)) (node (lf 118757994471560) (lf 35738154827808) (lf 60480052543558) (lf 3178833)) (node (lf 127005875298439) (lf 6241755205) (lf 508967238280806448) (lf 1474612)) (node (lf 62125695688721) (lf 50583239802948) (lf 2089087) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 12953559227) (lf 16980353229) (lf 3309861)) (node (lf 53330676293657) (lf 1459208065542299652) (lf 1974441) (lf 3195235)) (node (lf 483373) (lf 16040730831) (lf 2056419) (lf 117659019165736)) (node (lf 106114751766697) (lf 1108007568553951430) (lf 141304359002361) (lf 139654620758136)))) (node (node (node (lf 2483101701) (lf 4094074931) (lf 8265118743802991411352) (lf 9482770506746634698944)) (node (lf 7674638256168252850312) (lf 69823350956079) (lf 53332690051105) (lf 3178813)) (node (lf 1315075283132653572) (lf 127008023060679) (lf 16980484269) (lf 83572547584016)) (node (lf 15906349229) (lf 12396716473473078755344) (lf 8523849851) (lf 131953610063926))) (node (node (lf 11208302727) (lf 1107989974220161190) (lf 14967070875) (lf 3227913)) (node (lf 1252047979033067526) (lf 864796144299327662) (lf 23757373539) (lf 3342661)) (node (lf 56627600613383) (lf 43985364615176) (lf 140203773452495) (lf 100065759117336)) (node (lf 16040468655) (lf 6107603027) (lf 68727664902204) (lf 131954818023496))) (node (node (lf 40133852274697) (lf 35738222026805) (lf 139103053766869) (lf 3277083)) (node (lf 18925436955) (lf 141300197728433) (lf 16040911047) (lf 3162451)) (node (lf 22542605918217) (lf 6241755149) (lf 9445818464107209818288) (lf 1736788)) (node (lf 62126769446957) (lf 120960574963908) (lf 69827176546398) (lf 139652339056726))) (node (node (lf 9731940485) (lf 16980091067) (lf 69825498701911) (lf 3260711)) (node (lf 1297089473536073752) (lf 112713432342661) (lf 16712081609) (lf 3178861)) (node (lf 1532077) (lf 16040845519) (lf 1859763) (lf 138549740404776)) (node (lf 106114751733905) (lf 119311441764505) (lf 141304358969569) (lf 106114751733905)))) (node (node (node (lf 4630814725) (lf 103366241173668) (lf 1794139) (lf 3187075)) (node (lf 5704458245) (lf 96114251527134608856891438) (lf 53332622934048) (lf 3326269)) (node (lf 99517145063557) (lf 127008023044231) (lf 69826572574823) (lf 100065222246416)) (node (lf 3288719399) (lf 132505178595473) (lf 8523833403) (lf 116561118134336))) (node (node (lf 891803995215036551) (lf 1107989974220161190) (lf 68725987057755) (lf 3178773)) (node (lf 204809) (lf 35738356260913) (lf 1613989) (lf 3293511)) (node (lf 10847144907794660253702) (lf 1695949) (lf 1080995317645164718) (lf 117657945423896)) (node (lf 12819226767) (lf 14698586323) (lf 141304224768189) (lf 117661971955796))) (node (node (lf 79791760533807327459983364) (lf 68723839311925) (lf 139103322218709) (lf 3244321)) (node (lf 103364831690892) (lf 9445602264933595480224) (lf 1974503) (lf 3277149)) (node (lf 22542538801160) (lf 14027432077) (lf 811091) (lf 1966192)) (node (lf 62126769446929) (lf 5839151175) (lf 141304358756543) (lf 138553498501216))) (node (node (lf 13758472325) (lf 12953559213) (lf 1576329145188302934) (lf 3195179)) (node (lf 12953329809) (lf 14295801989) (lf 1941613) (lf 3342701)) (node (lf 3288703013) (lf 53331750395977) (lf 16712130775) (lf 109963242962996)) (node (lf 1466419) (lf 119311441666201) (lf 141304358772929) (lf 1466419)))) (node (node (node (lf 882795696314450053) (lf 12617949348) (lf 6241869851) (lf 3252619)) (node (lf 151738241974276) (lf 11732696719070832541742) (lf 123709890961569) (lf 3277119)) (node (lf 11611185285) (lf 44535120453701) (lf 1648386740367253606) (lf 123154966773776)) (node (lf 3154436111) (lf 123709085556881) (lf 16980599003) (lf 131954281152576))) (node (node (lf 22541666164743) (lf 4228341811) (lf 68725987057741) (lf 3326229)) (node (lf 10738671752) (lf 292768064666468384) (lf 61029808365639) (lf 3244363)) (node (lf 100616656707719) (lf 1679437) (lf 62129856716849) (lf 136349643374616)) (node (lf 35737416622121) (lf 14698569875) (lf 1153060609606910140) (lf 136353669906516))) (node (node (lf 110511187370119) (lf 11658900736126696767532) (lf 16980386013) (lf 3178789)) (node (lf 120958896832652) (lf 46734412161093) (lf 16711999689) (lf 3293535)) (node (lf 11342766217) (lf 15906611405) (lf 2056439) (lf 98967321215016)) (node (lf 106114751783081) (lf 999917878962176198) (lf 9445881521099733975230) (lf 139653412798566))) (node (node (lf 113261375774854) (lf 139100905971885) (lf 140202833862871) (lf 3326251)) (node (lf 123705863905425) (lf 47833655336967) (lf 1639371844329504812) (lf 3285391)) (node (lf 7315234853) (lf 53331750395921) (lf 17114783927) (lf 138550545711156)) (node (lf 1378133375436881971) (lf 123709622493337) (lf 141304224686273) (lf 1378133375436881971))))) (node (node (node (node (lf 1204359) (lf 12282388627) (lf 136904298930329) (lf 141303419248833)) (node (lf 2951695242168969052172) (lf 69823350956091) (lf 1144037465621479630) (lf 3309873)) (node (lf 24741763391493) (lf 1468229559387742214) (lf 139104396091565) (lf 3219847)) (node (lf 15906250925) (lf 12396716473473078755400) (lf 17249018073) (lf 117659958689846))) (node (node (lf 319495) (lf 4228309031) (lf 14967087323) (lf 3350935)) (node (lf 5838921735) (lf 140200686117039) (lf 9445746397715736690848) (lf 3195205)) (node (lf 56628003282983) (lf 360328107062231048) (lf 140203907735759) (lf 1245208)) (node (lf 11879702695) (lf 8855378520966094717072) (lf 68727731888189) (lf 117661166649416))) (node (node (lf 40133852209157) (lf 12819325083) (lf 123709890978005) (lf 3326231)) (node (lf 118757994471560) (lf 106115691421873) (lf 60480052543526) (lf 3211601)) (node (lf 1035923583082487942) (lf 7315497029) (lf 62129789599792) (lf 1490998)) (node (lf 35737416605737) (lf 990910679573217476) (lf 69827243663455) (lf 131955757547606))) (node (node (lf 110511187435657) (lf 139101174472891) (lf 1826911) (lf 3326245)) (node (lf 53330676293649) (lf 1459212463857246212) (lf 2040009) (lf 3228003)) (node (lf 483375) (lf 14027448463) (lf 2056403) (lf 123156577386536)) (node (lf 97318390276241) (lf 123709622509781) (lf 141304359002353) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 3557187621) (lf 9150562459341049888920) (lf 9482770504547611443392)) (node (lf 7674638256168252833928) (lf 69823216705591) (lf 53332689952801) (lf 3244349)) (node (lf 1315079681447600132) (lf 118210990497927) (lf 15906480301) (lf 1179664)) (node (lf 15906218125) (lf 123709085573321) (lf 8389615707) (lf 138550679928886))) (node (node (lf 13355786375) (lf 135252682399922) (lf 9224371956933029675162) (lf 3244301)) (node (lf 152837888065542) (lf 1144019871287689390) (lf 1892579) (lf 3162439)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 140203773452463) (lf 105563317338136)) (node (lf 12819226791) (lf 6107619411) (lf 68727664771132) (lf 136352864600136))) (node (node (lf 40134926016521) (lf 68723839311931) (lf 14832853205) (lf 3293467)) (node (lf 14698111123) (lf 869299194305052832) (lf 15503777959) (lf 3277139)) (node (lf 26940786663433) (lf 14027432133) (lf 1007715) (lf 1753174)) (node (lf 35737416572945) (lf 120960776315076) (lf 69827176546366) (lf 126458870415456))) (node (node (lf 95117487743109) (lf 106115557138605) (lf 69825364451415) (lf 3309863)) (node (lf 10805780625) (lf 14295834821) (lf 16174882985) (lf 3195245)) (node (lf 1532079) (lf 14966972559) (lf 1728691) (lf 139649252048936)) (node (lf 132504104607913) (lf 123709622509769) (lf 141304358969537) (lf 132504104607913)))) (node (node (node (lf 11074084997) (lf 12617949362) (lf 6376104027) (lf 3195139)) (node (lf 5704687641) (lf 11732696719620923932726) (lf 53332622835744) (lf 3162431)) (node (lf 12148088997) (lf 1035945575865450695) (lf 62129856897071) (lf 105562780467216)) (node (lf 4228259887) (lf 123709085556937) (lf 8255135803) (lf 117660629778496))) (node (node (lf 1122313) (lf 4228358203) (lf 68725718605909) (lf 3227925)) (node (lf 2214797321) (lf 35738356260897) (lf 15906414757) (lf 3342663)) (node (lf 10847144912193109417990) (lf 1794253) (lf 1974385) (lf 123155503644696)) (node (lf 16040583343) (lf 14295916691) (lf 141304224653501) (lf 123159530176596))) (node (node (lf 79791760605869319544422404) (lf 68723839311917) (lf 15101305045) (lf 3277089)) (node (lf 120957017735308) (lf 1153027620231053472) (lf 2040039) (lf 3293533)) (node (lf 26391030841352) (lf 14832738501) (lf 811059) (lf 2031736)) (node (lf 91880723694654925561987088) (lf 6376054855) (lf 140203773386943) (lf 139653010145376))) (node (node (lf 13758734477) (lf 139101174472877) (lf 123710025195735) (lf 3244331)) (node (lf 15100813457) (lf 954875284611965060) (lf 68727060930637) (lf 3211631)) (node (lf 4094042157) (lf 62127843418185) (lf 16712130743) (lf 123157382692916)) (node (lf 3691421747) (lf 136903762043033) (lf 141304224751841) (lf 3691421747)))) (node (node (node (lf 1105927) (lf 1499191) (lf 6376087635) (lf 3260675)) (node (lf 151738242203652) (lf 106115691405495) (lf 9445746397716005191888) (lf 3309887)) (node (lf 12148056197) (lf 40136939708425) (lf 1648379043718676526) (lf 126453501706256)) (node (lf 7449468967) (lf 132505178579089) (lf 16980598971) (lf 136352327729216))) (node (node (lf 40133852209159) (lf 8254906427) (lf 68725718556749) (lf 3211543)) (node (lf 118757994471560) (lf 35738289143856) (lf 61029808365607) (lf 3260747)) (node (lf 127005875314855) (lf 5436448837) (lf 62129722499121) (lf 138548666662936)) (node (lf 26941189333009) (lf 1744981) (lf 1153060609606779068) (lf 138552693194836))) (node (node (lf 84122371432581) (lf 11658900734477227950124) (lf 139103053717709) (lf 3195173)) (node (lf 1318945) (lf 42336097181701) (lf 15503794345) (lf 3318163)) (node (lf 97318121808009) (lf 8707854109071898083468) (lf 2023651) (lf 100066832859176)) (node (lf 106114751783057) (lf 1108007568621101266) (lf 9445881521099197104318) (lf 136355548954736))) (node (node (lf 1187857) (lf 16980091061) (lf 140202833862863) (lf 3178801)) (node (lf 123708011454617) (lf 56629748359175) (lf 1639378441399271468) (lf 3309935)) (node (lf 4094009357) (lf 62128917192777) (lf 16577781975) (lf 139650057355316)) (node (lf 12282405043) (lf 119311307448473) (lf 141304224555201) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ca3f4c2fb07b1 0x8ba115c22b0ac6 0x45410e423383fe 0x1fb62c685d08fd7) (w 0x1fbe0c4818b01a9 0x1fc62d585510789 0xa8615082a702e1 0x223f9c5510ba1)) (q (w 0x85a3fac05d00c6 0x120c1ed47f784e2 0x48c11447f98af6 0x19dc08681690522) (w 0x186c30a861d0cba 0x173a3fdc0030c26 0x159c2ec47fd8a2a 0x14042dd47ff8ac2))) (q (q (w 0x342401c59d1003 0x35e06b80dd048a 0x9162dd85670791 0xf7a402c59b0b75) (w 0x15841f148078af6 0x11ec18483dd87ba 0x19b637e866c87c7 0x1df2404c5e51009)) (q (w 0x1ea2405c77b0a02 0x1eba406c409080e 0x1ebe40687d3080a 0x1cf439884030e6d) (w 0x17ac2df47af8f5e 0x17943d047d38b36 0x17e43d1480d8bde 0x2012406c80d0fce)))) (q (q (q (w 0x1dbc3b6880f8a02 0x1c1c35d48118ed6 0x205607f87509027 0x1f4a40bc59b0b7d) (w 0x17d4251481984e6 0x1ea41fa87c29037 0xfcc20287a6903b 0xc3c01a481d903a)) (q (w 0x2086273873c903f 0x1e62411c30d07c1 0x1f5a412c793080a 0x1d42413c7b3080a) (w 0x16f2414c74b080a 0xc3c1ee482b8b36 0x20be14585d0905b 0x1922418c5e9102d))) (q (q (w 0x1d22324c6db0e0e 0x18fc054483381e2 0x20de2b18216906b 0x5c241cc63f0155) (w 0x674114483b83ca 0xe84254419d8342 0x10c427a85c0907b 0x210628085c2907f)) (q (w 0x1b02311c6230c89 0x5a4199867b0dbe 0x210e2bb85888c8b 0x22422c203042d) (w 0x9cc2df4847861e 0x5a4313867c9093 0x212e1d983c88cfb 0x16fa426c57d045d))))) (q (q (q (q (w 0x167c0b8484f84fe 0x214e14182c290a3 0xf22320c7030c81 0x118419d485588c6) (w 0x189c3234857889e 0x5c242cc0a90c8f 0x14142e1485b8306 0x11841e7485d88ca)) (q (w 0x81c00442e985d2 0x218613f821690bf 0x1e62154c2a902e1 0x1d42431c0f301e2) (w 0x3cc05f486581e6 0x21a62c985d090cf 0x21ae2b0856f0461 0x8c2436c59d085d))) (q (q (w 0x114419d486f8afa 0x19ee33d816888a3 0x213a438c5710b11 0x217c118484f88ba) (w 0xef4067842e90bf 0xef607880c6819f 0x2182439c5830461 0x9e416c486183fe)) (q (w 0xc2c3d3487581e2 0xbcc19d430b8622 0x21e617783ca90ef 0xb0a43dc067017d) (w 0x16342d7487d83a2 0x220614582c290ff 0x220e19d82f3078d 0xb3a442c28b0451)))) (q (q (q (w 0x21fa443c1af034e 0x204c37b488984aa 0x223628f888b8666 0x11b44428553105d) (w 0x22462cd85d8911f 0x186a449c04f0e19 0xc33b88958e06 0x185435282e6912f)) (q (w 0x5c244cc3330d72 0x1af244dc26b04fa 0x22561998003112a 0xc30b86191069) (w 0x20d60fb82128c33 0xf6244ec1ff0431 0x7dc114489f88da 0x9b414081709143))) (q (q (w 0x114623284509147 0x18920d8c1b100f9 0x1a9417246258c4e 0xccc35c86278c2a) (w 0x229e1028170914b 0x16aa454c3ab07b1 0xa2c45048ab8b1a 0x22be285833a915b)) (q (w 0x1262458c29f05a5 0x168c0b848b386fe 0x22de0e88156916b 0x14445cc37f0655) (w 0x22f605287469177 0x16b245fc2f91175 0xdfc24b48c189f2 0x231629d85ac9187)))))) (q (q (q (q (q (w 0x16aa463c385092d 0x186c00148c989ea 0x69c168461b8c3a 0x92c2d7461d835e) (w 0x233633e87009197 0xc37b87070c2d 0xd1c2d548cf8a3e 0x234e37684fc91a3)) (q (w 0x235619986b90c2a 0x235e0a088a7045d 0x2246cc1ff0429 0x7b416748db8406) (w 0x225e44b816891bb 0x87410b811f11b5 0x237e08d88d891b7 0xc92470c3810931))) (q (q (w 0x19dc0b448e386fe 0x23962ab82288cef 0xcca473c0510651 0x98c0b846bd8d7a) (w 0x9ec134817091d3 0x23ae2a885ae84d3 0x62410b48ed878a 0x23be32e810c8313)) (q (w 0x23c600186130c2a 0x23ce1bf83850e31 0x170247ac06d01b9 0x154c2e848f78a1a) (w 0x23ee21c83c491f3 0x185630a86130005 0x189c30948fd8142 0x11b445446138006)))) (q (q (q (w 0x23fe16d83c48c4f 0x1d22480c4670929 0x1a6414949038bf2 0x241e2f2875a920b) (w 0x1d3a484c59b0bb5 0xa1c466490b814a 0x17342e881a30a3e 0x117c226833a921b)) (q (w 0x243e236849688bf 0xf3a488c46d0925 0xbbc1e3491385ea 0x1d94236876e922b) (w 0x245e466851e8ecb 0x16b248cc3b307bd 0x1b6a48dc4f904b2 0x11d4409c3331026))) (q (q (w 0x247e03480c6923b 0xb12490c0e70e1d 0xdfc3aa4923839e 0x249e1bf8492924b) (w 0x23a2494c46d0eb5 0x47c10c48e984de 0x10c406f84a49257 0x24be16d83ce925b)) (q (w 0x55a498c3b30795 0x14542a3493380a2 0xb640f482a0926b 0x85249bc27105a6) (w 0x61c2de85690306 0x24ee1c1832a9273 0x162249ec5150b99 0xa8c0b8493f87f6))))) (q (q (q (q (w 0x14bc0b84941853e 0x6b40c281f29287 0xf6a4a2c2d705a6 0x9940b8494788f6) (w 0x252616b82d3030a 0x252e1dc847707b5 0x25362c183bb07c1 0x60e16c81830439)) (q (w 0x253e028804b0e31 0x996132827502e1 0x1a9a4a8c2db0971 0x3e416c46a78e0e) (w 0x255628d864492a7 0x132a4abc5550991 0xa8c13249598256 0x22c24adc2d705b2))) (q (q (w 0x7ac0f0817104ca 0x153c26248b192b6 0x11641cb84a892bb 0x25862c685cc92bf) (w 0x31a4b1c391094d 0x12d41e5496580c6 0x259e17c84d2896b 0x10c41e749698a26)) (q (w 0x13c1c1832c92d7 0x25be0d382d692db 0x16fc4b8c569042d 0x5c24b9c3c50862) (w 0xb6414f82a303d6 0x11742df497585a6 0x25e614f817092ef 0x25ee2be82a50459)))) (q (q (q (w 0x8724bec3e71231 0x13d425c4017802e 0x260628085bc92ff 0x216a4c1c5ff109d) (w 0x874100885b8352 0x25824c2c2d9042e 0xb6c19649878a2a 0x262e2b682189313)) (q (w 0x12a24c6c1ad0bb5 0x1894001498f86a6 0x2646027832c8c4b 0x8b24c9c1e111d1) (w 0x23a24b7c2a312de 0x265616c82d70546 0x265e3f181d30e49 0xaba4ccc2fb0995))) (q (q (w 0xaac15442af8486 0x266e0d9822c8553 0x7fc11981af0461 0x24d61c18934835f) (w 0xaba4cec5810465 0x1e72157c233035e 0x8624cfc5bb0a02 0x11f440341898312)) (q (w 0x268e141822a9343 0x14542a149a58242 0x26a628985e2934f 0x26ae0e881cf0e41) (w 0x8ca0d3c1a70455 0x162c2e049ad8552 0xabc10b49af89ea 0x15f44d642af83fe))))))) (q (q (q (q (q (q (w 0x26c628a8998935b 0x210a4d9c8b50bb5 0x135c39c49b58c0a 0x26e628a84ca936f) (w 0xf224ddc3830e19 0x6b445a49bd88aa 0x270623384a2937f 0x270e13b826702e1)) (q (w 0x27164e181ad1211 0x69e15181a705ad 0x1e724e3c51309a5 0x173a4e4c71703a6) (w 0x14a445a49cb8b1a 0x22924e6c5e10bba 0x264c4ba49cf89ee 0x159425c4993932a))) (q (q (w 0xb4a4e8c5bb132b 0x17824c2c273130a 0x6c22efc5df0aba 0xfbc1f140318062) (w 0xf8e2bb82328363 0x24e22f0c3ed1261 0x160446b493984fa 0xb3616689c491af)) (q (w 0xa310c6210005 0x187c00146178c2e 0x187e33981688007 0x5a2339c67502d1) (w 0x1a2c0fe41698cf2 0x19d635c833283fb 0xcca33cc6bb0665 0x1b04199468b8d7e)))) (q (q (q (w 0xcce36183328d73 0xec235dc6cf0761 0x1b9c25643b18d9a 0x1b0637584ac8d7f) (w 0x12b2361c6e50959 0x1b8c25646cd8dd2 0x1b3e3858598895b 0x1a5a2ccc7090b31)) (q (w 0x1c1435746978e0a 0x187e382861e8d5f 0xec233ac7050ce9 0x1c1425643b18e0a) (w 0x197e383865e895b 0x1bba369c7070da5 0x1c1c30b46e38e0e 0x19ce38386728c2f))) (q (q (w 0x1b0a33cc7070cf1 0x1c0c31646c38e0e 0x18de38186368c5b 0x19aa330c7030cc1) (w 0x1c0c354466b8e06 0x1ace38186b28d53 0x198a35fc7030d7d 0x1bf437d46638dfa)) (q (w 0x1a1637e86848dcb 0x5a2001c6fd0005 0x1bf434541698dfa 0x18ee36f863a8d17) (w 0x1962327c6df0c9d 0x1b7c35546598dbe 0x1ad636f86b48d57 0x1b5a364c6df0d91))))) (q (q (q (q (w 0x1b7c36e46d78dbe 0x188636f86208dbb 0x1a8235cc6df0d71 0x1a8c33346a18d46) (w 0x19c635186708ccf 0x1a5231ec6a30c79 0x1a8c32d46958d46 0x1a2635186888cb7)) (q (w 0xb32351c8d70455 0x6342df42c7858e 0x45c1018218859b 0x1b9e154884c8dbf) (w 0x1ba63ba82fb0ef1 0x22442ee81b70559 0xbf430d46eb8b36 0x1bee0ea82c28ddf))) (q (q (w 0x1bf623f8391093d 0x26fa381c3830a91 0xa9c16b4705830a 0xb1e4e182c70e0f) (w 0xb4c0ef81e912f1 0xa8c16b470985b2 0x1c244e181df0e17 0x25e616d83cc91af)) (q (w 0x173a163c2c705a5 0x162c26989bf8a26 0x39445949c58aca 0x6a40da808893a7) (w 0x275e1d6889493ab 0x21424ecc37f0659 0x61e2e185bf030e 0x2146093812d112d)))) (q (q (q (w 0x5c24edc59b0bb9 0xb3a4eec1e903be 0x11ac43449df8506 0x27861bd833290d3) (w 0x20fe24c883f0a91 0xb124f1c22702ad 0xc32149e583a2 0x13fa4f3c0af0c87)) (q (w 0xf124f4c6b90de6 0x11ac24a49eb8866 0x15ec4ed49ed8866 0xa5c0b3829a93df) (w 0x1d1c152875a852f 0x27c6240833a8537 0x97c348c1690d21 0x27ce001863884bf))) (q (q (w 0x1fe24fac12b0991 0x26bc2e649f78612 0x154c11449af8a82 0x27ee2f589da93f3) (w 0xa4a4fec4f50a81 0x12624ffc6a10b2a 0x28430d4a0186f6 0x281628a85409407)) (q (w 0x96a503c0f50e1d 0x1a72504c61f0d1a 0x283614c8a0b82d2 0xa0c16a4a0f846e) (w 0x284e1f483c89423 0x178a50ac5910b5d 0x6642e74a178af6 0x6642e94a19832e)))))) (q (q (q (q (q (w 0x17ac4154a1b832e 0x6544fc8a18943b 0x187c33f49f9832e 0x1b12510c1db143f) (w 0xc341ed46c58cea 0x7fc10b4a238afe 0xecc1f483de944b 0x28a62f38890944f)) (q (w 0x27ba515c5251121 0x9bc4e64a2d8bce 0x28be2f982a505a2 0x8a2518c5570991) (w 0x5dc2d94a33832e 0x28de1278a14946b 0x27a51cc6ab0d0d 0xa426449f393e6))) (q (q (w 0x28f61398a249477 0x8a251dc0271475 0xa4c2e74a3f8506 0x284e1d98a129483) (w 0x290e10d85690b7d 0xa1c522c5950ba1 0x179c2f5879c948f 0x1e8c2fe87e29493)) (q (w 0x17cc3f34a499492 0x292652487e10f42 0xf32525c5250bbd 0x13d42dd4a4d8766) (w 0x2946028832a949f 0xcb2529c2870581 0x440aa4a558702 0x28d60bc8a3494af)))) (q (q (q (w 0x17742f185250c21 0x8ce2c1823294b3 0xb5252dc4670fd9 0xa0c2e84a5d8be6) (w 0xbe423383dc94bf 0x298e2ca85ce94c3 0x299613e85071055 0x8d2533c5e7102d)) (q (w 0xd0c3f84a698242 0x60446a4a6b867e 0x29be2c785ae94db 0x19ea529c24f14a5) (w 0x2992538c1bd038e 0x7ac4e64a658bce 0x17cc2be82a5145e 0x29ce34e829c945f))) (q (q (w 0xf9253ac58307bd 0x291c3224a778766 0x29ee1d683c494f3 0x29f62f982a11399) (w 0x7ac0f082a11365 0x9c451249b38be6 0x2a06095815494ff 0xf12541c59d0675)) (q (w 0xecc5114a858752 0xbe41ee4a2387d2 0x2a262cf85bc950f 0x1ae2545c2db0651) (w 0x11ac35e4a8d88d6 0x11d620b8474951f 0xf224f5c3ad13d5 0x5c2548c3b307d6))))) (q (q (q (q (w 0x862549c1eb03c2 0xbe41f24a958ad2 0x2a6621d878e952f 0xcea54dc2710439) (w 0x95c1624a9d8612 0x2a8618683dc953f 0x14d2551c12b02a5 0x27bc4488aa5836e)) (q (w 0x2a9e28a875293df 0x372554c3bb0011 0x9a410b4aab80e6 0x29560268a54955b) (w 0xc0a465c58b1195 0x1aac3794aaf8056 0x8a2558c4fd05ca 0x19da559c289025e))) (q (q (w 0x4e41164ab59406 0x2ae624083da956f 0x153c2f18513098d 0x16b255dc5af0b16) (w 0xfdc2c44abd84aa 0x187c4694abf8aea 0x2b0614582c091a7 0x129a561c1210455)) (q (w 0x17dc2c44ac5871e 0x2b262f68870958f 0x60a565c05d0011 0x60e2fa82a104de) (w 0x16ea566c57d1211 0x15dc5634acf8bf6 0x11541e74ad1880e 0xa942be82c695a7)))) (q (q (q (w 0x270c549870a858f 0x2522385c97504ce 0x69e2fa82a5034e 0x25262bc85251365) (w 0x11ec4bac02f0631 0x2b224d9c3df07c2 0x17bc4384ac9880e 0x8c401680c290e3)) (q (w 0xb1e2f582c695ab 0x1c2a56bc5eb1211 0x17c063470b8bfa 0x2b6e2fc858895b3) (w 0x25fa56ec3850a91 0x14542e94adf85b6 0x2b8e15082d295c3 0x1fa20f4c1e9059d))) (q (q (w 0x8ac090895792ae 0xbec3f68ae58506 0x2ba625b83cc95cf 0x85c2b4856f0b82) (w 0x2bb625985bc95d7 0xf3a4cdc1b71335 0x118c3e94aef85de 0x28c3124af184f2)) (q (w 0x1af257ac33315e7 0xb6c1e34af78cc2 0x17744cd88b495f3 0x177257dc2a90bbe) (w 0xfe448a4afd8bde 0x2bbe1fc8aee922b 0x170a57fc3e71095 0x40446b4b0188aa)))))))) (q (q (q (q (q (q (q (w 0x235e13d88de8203 0x2c0e21a84690929 0x2c1612b8a350589 0x216a583c3a1094d) (w 0x2c2616c82d3048e 0x173a585c6050945 0x17e442448c5918a 0x2c3e1fe83c8961b)) (q (w 0xe861d083ef093d 0x1292178c2f1079d 0x45c10e4b118746 0x2c5603a80d69627) (w 0x2c5e293847f0bbd 0x140458cc2790b85 0x2c760f788749637 0x16fa411c57f1045))) (q (q (w 0x2c862f58b1f84f2 0x1702584cb090439 0x9dc2de4b2388c6 0x432592c50d0b36) (w 0x166c4274b278cc2 0x2cae2fb884e9653 0xf82596c393094d 0x302597c3df06d2)) (q (w 0x2cce2038b3181fe 0xf2a59ac3eb07bd 0x30259bc3c906ae 0x73c1614b3981e2) (w 0x92412385dc9677 0x2cf62c6882e8493 0xf3a59fc28b0ff9 0xecc59a4b4188a6)))) (q (q (q (w 0x2a942ee4b358aea 0x2d0e2b88aa58bb2 0x2cf2447c12b111d 0xfb442a4b4588da) (w 0x9cc5894b478766 0x15742b383de9693 0x263e4c785c29697 0x2d362ff80ff0945)) (q (w 0x12825a7c45715dd 0x14544e54b51872e 0x2d561388b1296a7 0x2a225abc3b70791) (w 0x6a42a64a898a02 0x2d6e1db887896b3 0xafa436c47710d9 0x16842174b5d8516))) (q (q (w 0xd942ef442f88f2 0x159c2dd4b5f86c6 0x2d8e031832e96c3 0xf7a460c2571181) (w 0x7442a34b658772 0x2da61dd882296cf 0x26025b5c27f1081 0x15325b6c59b04fe)) (q (w 0x3c406c4b5f96be 0x2dc621d83c496df 0x312425c3ed1095 0x13d42a44b7380ba) (w 0xafa5bbc5c116eb 0x17ec4204b798506 0x14042f385ba96f7 0x17942c44b7d8b36))))) (q (q (q (q (w 0x2e06152822a96ff 0x20125c1c455078d 0x24625c2c4550bd2 0x10c42e049198b06) (w 0x247e202891e970f 0x19ba5c4c66b026d 0x22725c5c38d0d92 0xc545544b8d822e)) (q (w 0x2aa62bf83dd07be 0x8a45598285112d 0x45c1008214971f 0x20ee0ee883a9723) (w 0xcca5c9c5810459 0x2e5e1a58b95882e 0x2e6614782910c89 0x1314264819f0265))) (q (q (w 0xcac05b84969737 0x2e7e0728726973b 0x23b25d0c0990c49 0xee44364ba38876) (w 0xe5c19d486d8892 0xaa45664397871e 0x6341218170959b 0x2ae2121c5bf0b76)) (q (w 0x16ba55cc57b0772 0x19c2054ba584b2 0xf725d3c0bd0182 0x143c25c4ba987e6) (w 0x159413c85bc8a1f 0x19ec05386209757 0x2ebe0be85b2975b 0xdc60dc83710a69)))) (q (q (q (w 0x2ec612c8baf0425 0x21fa4b7c56912dd 0x6244d64bb38862 0x2ede23e8ba8976b) (w 0x8625dcc6b30df1 0xfa443c4bbb8ade 0x15e448448798766 0x92c2e04bbd8a4a)) (q (w 0x1524162843109ea 0x7541c280e70932 0x2f061a38324977f 0x178c5e1c56707c9) (w 0x2f1e13782a0978b 0x2f262c6846d1279 0x2f2e2c6846d0b99 0x2e425e6c4fd0b59))) (q (q (w 0xc74249426384c6 0x240606f89009723 0x15025e7c05b0179 0xbbc1e64bd18a26) (w 0x20f6202883c97a7 0xb4a5eac5fb1001 0x1a42054bd784f2 0x28025ecc0c1017a)) (q (w 0x179c4c04a018872 0x2f7623185be97b7 0x156a1b1c3630951 0xd042224bdf8b26) (w 0x208e1fa882297c3 0x26024c7c459131d 0xe8c2534be384f2 0xf9c4de4be581fa)))))) (q (q (q (q (q (w 0x162c2ee4be78766 0x2c962f58b2497d3 0x2dfa5dec5e71779 0xffc5ad4b7f8ae2) (w 0x2da61fa8b6896b7 0x2bf237ec5f10df9 0x179c5b64afd8ae2 0x2dbe1388b6e96db)) (q (w 0x27ba401c44d1005 0x17fc08049ef8af6 0x2fae07881a68203 0x2a7a4e2c55d1389) (w 0x3e40d34bed839a 0x2bee2be8afa834f 0x29aa52cc57914b1 0x11b43f44a6b887e))) (q (q (w 0x10cc21c833297df 0x2fce22e8b6a97e3 0x170c521856715d1 0x9fc2318a438b7e) (w 0x253c449873095d3 0x1894360855a9127 0x1fb417e82fb0446 0xf141d582e107b2)) (q (w 0xf40aa42238756 0x17a44484bf5825a 0x2c462f88b1097ef 0x8a25fcc3590b85) (w 0x131a5fdc2370472 0x6640cb88e591ca 0x2ffe17d84c497fb 0xf6419283a912f1)))) (q (q (q (w 0x11f41f98be492f3 0x300601384ca97cb 0x189436682fd0a2a 0x11ca601c3330d72) (w 0xf92602c6790db6 0xf12603c57b0772 0x18943098333086e 0x10fc46883c49813)) (q (w 0x30360cf85229817 0x303e30a86350135 0xe32608c175021d 0x43a609c1cb0392) (w 0x24a43a74c158cba 0x1b7e36f8008982f 0x250e2bc894309a5 0x30661c283810f59))) (q (q (w 0x22421b1c3630945 0x29c6074c1b8bca 0x11f41f24c1d814a 0x116c2524c1f8af6) (w 0x107c2494c218736 0x67c2a34c238832 0xf9c5c14c25832a 0x151c0bc89e8984f)) (q (w 0x107c35d4c298a82 0x1aee12b85ae883f 0x30ae11480270155 0x252a616c02f07b9) (w 0x17324a5c57f061a 0xc12617c59308de 0x11bc3224c318d6e 0xe741c9833a9867))))) (q (q (q (q (w 0x30de2b583cc986b 0x30e624b83410929 0x1f2639e83ed0f91 0x1f241f584010e69) (w 0x1ed41fb87328f93 0x188433781349877 0x30fe34586d4987b 0xbfc2644c4197c2)) (q (w 0x227c17e88ce9887 0x1f2461d48cf8fd2 0x139c3d547c98b0a 0x6406880da9877) (w 0x18543144c45800a 0x312603280c4988f 0x312e33b866b0265 0x151a626c3f1158d))) (q (q (w 0xa145384c4f86fe 0x254a628c2c1058a 0xdfc452495384ca 0x315607a82d498a7) (w 0x29d262bcb250541 0xd5c5fc4c598776 0x25fe2b6897e97f3 0x1cc262dc5690b75)) (q (w 0x12a24ddc73b1376 0x2fa62ec0ff07e6 0x15841174c2d985a 0x1b442204c5f8ade) (w 0x107620e8c618cea 0x23c6109801111e1 0x17c4ee806f0111 0xbf45d086c080df)))) (q (q (q (w 0x5a45394c6385f6 0x31961fa887a94e7 0x147a633c4690d79 0x4e44534c698332) (w 0x178a453c22b0dce 0xb7444a4c6b8552 0x31be1ff83ce98db 0x134a638c12112cd)) (q (w 0x305c3f64c738242 0x1af4359830498eb 0x31e635f86bc98ef 0x88a63dc4bf0451) (w 0x2282111c58d08da 0x40c4a84c7d8256 0x31fe54384ca92a3 0x55a640c4f90c89))) (q (q (w 0x94433d4c838256 0x321e17d8324990b 0x55a644c5790bb5 0x1894618404b8096) (w 0x322e35f855a9863 0x2fa56bc57915ad 0x23e41144c8d81de 0x309e1d98c26991f)) (q (w 0x19f2435c86b07bd 0x1fa2648c24d04a6 0x186c5474c938fe6 0x325e07282c2992b) (w 0x32660958a311109 0xc0c64dc6250d6d 0x20e630b8838993b 0x1524abc2fb12ad))))))) (q (q (q (q (q (q (w 0x198433b4c9f988e 0x163c21b85aa9943 0x4ac51882289947 0x32962b182149463) (w 0x562653c467191d 0x25d405f4ca980a2 0xf5c647497587c2 0x32ae095828b1932)) (q (w 0x1912656c0330631 0x8441624caf8a2e 0x32ce2c685ac9963 0x2e761bf82fb1739) (w 0x26c265ac28b16a5 0x15545ff4cb78256 0xdfc4884cb98fd2 0x32f61bb85489977))) (q (q (w 0x2b9a65fc0931569 0x7e41094ae788da 0x330e35983069983 0x27ca662c1fb0451) (w 0x10dc53d4cc78026 0x1b16362838c9993 0xdd419683450931 0x33361438a629997)) (q (w 0xcb2025c19b0095 0x66c0ab4ccf80a2 0x19dc094861a99a3 0x33560e882be99a7) (w 0x335e2c784170b55 0x125424b843513c1 0x164412885ac99b3 0x33761a184fe99b7)))) (q (q (q (w 0x191266fc5190ced 0x13e45cc4ce182ee 0x33960e682be99c7 0x5e42a04ce784ae) (w 0x18b433b4ce98a8e 0x33ae21c84988c5b 0x1502676c3410a91 0x33be27b85ab0682)) (q (w 0x33c614682870cf5 0x302a4aec95d0ff9 0x4146784cf38756 0x73c02782bf02b2) (w 0x17fc22e8b1899eb 0x33e60ba821299ef 0x24f467dc54f098d 0x4ac4ab4cfd8a2a))) (q (q (w 0x3406053861a99ff 0x340e0cd81a3098d 0x84a621c12d1885 0x341615f88a10296) (w 0x1522321c6431855 0x15bc1f24d078302 0x2cee0738b3a9a13 0x303a685c0990c35)) (q (w 0xeac1ec8d0d8052 0x344600a81589a1f 0x276a689c0a70c49 0x5ec33d4d158bd2) (w 0x564310819b046e 0x28c16182c502ae 0x25468bc0b3016a 0x13dc2a44d1983a2))))) (q (q (q (q (w 0x105c53d4d1b94d6 0x29ee356833305ca 0x4b468ec02102ad 0x8f405982c09a3f) (w 0x19ec2c8824f0ab6 0x348604a83ab0c42 0x110a691c41b0ab5 0x28aa345c68b0daa)) (q (w 0x66c0a946d58b02 0x19dc6348a629457 0x10dc53746f98df2 0x125421986bc9a4b) (w 0x27f43ce4d279872 0x1e8c2cd8a670b82 0x5640ca813693fb 0x116c19d4d2982aa))) (q (q (w 0x166c4c14d2b8896 0x1d2451287910f12 0x260e234846f04fe 0x2fca696c6d10885) (w 0x1f5c3f18bf38bf6 0x34bc41887509a5f 0x1e345b687909a5f 0x34c613f8d2e96db)) (q (w 0x1bb45e6c5911799 0x34ce21b86750c8a 0x4da69ac5910b59 0x3044087815702c6) (w 0x29c468b4d379a52 0x34e60518621148e 0x58c0bd829d0579 0xaf6608810f02ca)))) (q (q (q (w 0x9fc697845d0ea1 0x34bc69087589a5f 0x56409384c1038e 0x346469c82bd02aa) (w 0x199469b87491a4e 0x188430d86690d32 0x25405980b50c2e 0xf6405180a50412)) (q (w 0x17fc3a84d218756 0xa6c13882ce9a4f 0xccc3388d289a5f 0x28f43a34d398986) (w 0x34f6081821c9a77 0xb3a69fc5f50f11 0x6ec03d8083140e 0x34f40aa8159032a))) (q (q (w 0xd24455829b04e2 0x10fc1e2833f068e 0xbec69d87591812 0x18c433486651a6e) (w 0x2cc05a86170c42 0x2940518d21012a 0x348610483ab07b2 0x8e453184bf0ab5)) (q (w 0x19d46998d2c897f 0x2f361278bcc9a5b 0x346468b8a71038e 0x186c63384430e92) (w 0x188430a86d10de6 0x346620b80a3012a 0xa1c2ca84bf0581 0x345c6088a7102aa)))))) (q (q (q (q (q (w 0x10e425fc4730e92 0x2cc69084171a32 0x199469b83ab0db6 0x2d430b86690c42) (w 0x82405280a3012a 0x73c0e8838c9a2f 0x29443a482bd02b2 0x2bd4633861308de)) (q (w 0x1b1c34c861b07ae 0x28c30b86210cca 0x12fa15ec209014a 0x199469b86db0166) (w 0x2d430b86690c42 0x126410480a50146 0xf1415e8331067e 0x25469083ab1a2e))) (q (q (w 0x1d4215ec0b50166 0x5ec2d844bf81f2 0x6ec0ac810f02fa 0x260c3ac84bf1a5e) (w 0x2e5457a842108de 0xacc052820918ce 0x16c669d8758897f 0x22ac4c1c3470789)) (q (w 0xeac23985b1087e 0xcfc24c45b18662 0x12fc2d88bf1078a 0x186c36d8665057a) (w 0xeac30b86210c4a 0x28c05280951a42 0x156a15ec0b50166 0x199469b44bf8b32)))) (q (q (q (w 0x16c630b86210cd2 0xb925cacbd10bc5 0x30440ab4bd1867e 0x5ec0ac4d1782aa) (w 0x348616e83329a33 0x34be007831f0c25 0x152215ec2bd0e85 0x58c14c4d3383aa)) (q (w 0x188434c869304b6 0x1a4412e4d378c2e 0x1d1269dc1770d23 0xaf615e8d3d812e) (w 0x11bc2c68cf30665 0x103c1c7833a9a83 0x1294251850b0b3a 0x117467b82790b7e))) (q (q (w 0x1262207c0f90bfe 0x14041d34d4381ca 0x17a459443a7931e 0x1cac39b87410e7e) (w 0x351623c833a9653 0x1dfc3bd85e9101d 0x2a26a3c7770efa 0x13643e746238c46)) (q (w 0x54a6a5c7a91a93 0x34b26a6c19b021e 0x34b621b8645049e 0x19ca69ac24f1a69) (w 0x22525e6c6e3179a 0x74c1c44d4f85c2 0x9cc2ff82d88713 0x354e07f87591aa3))))) (q (q (q (q (w 0x354c3ea88190fad 0x34fc3c84d538e8a 0x2dbc1388b09144a 0x1dc269fc2b310c6) (w 0x34fc3bb877f034e 0x209e41380c0834f 0x2f1e16c8bc705ad 0x352c07f88270bea)) (q (w 0x21843c048278e8a 0x2e2433b4d3f8f42 0x355643087909713 0x27f63d0827f13f9) (w 0x34426abc23b0ab5 0x13643ee4d11801e 0x13643ec4d598f66 0x13643ed4d5b8f5a))) (q (q (w 0x35646ad8b7d0f62 0x356e152822e9ab3 0x2b82590c59b1641 0x8ba6aeccfd134a) (w 0x357e2ae858b14be 0x295a6b0c941045d 0x440ac4a578016 0x23346344d638016)) (q (w 0x343c6b181d1038e 0xa2c2e98c8f033e 0x29c26b2ca471956 0x18640148d630c46) (w 0xaf43a48a471aca 0x35961d583d90052 0x166c3c485e9109d 0x21be0ff886e9acf)))) (q (q (q (w 0x1f9a6b3cd551ace 0x34b26b4c78f10de 0x1b141964d2d887e 0x359c6968d689ad7) (w 0x6f40e881c70242 0x2c0088d6302aa 0x20f43a54d2d9a1e 0x352c07987550be2)) (q (w 0x1d6421f84371ad6 0x4ac69887270eb6 0x358c0aa81cf03a2 0x10c4687800b0022) (w 0x1c3a41ecd2d0786 0x20f43a44d4b81fa 0x2db26b2c2bd1aca 0x35a40e88d5510de))) (q (q (w 0x1cb42ff887490df 0x271c3e74d678f12 0x17fc2b1856d0ba6 0x89c0958973042e) (w 0xbe41398a3d1ace 0x25ce09083ab07b2 0x271e1388a250f1d 0x10fc21b8d3912c1)) (q (w 0x440aa8029138e 0xf641048d0f0016 0x1d62512c2bd0756 0x25cc51282270fda) (w 0x446b181550376 0xf0c15e8d0f0016 0x19da4b9c2091aca 0xaf43934a25837e))))))))) (q (q (q (q (q (q (q (q (w 0x34e607f8d50947b 0xf141ec80131a19 0x8246a8c2bd0756 0x26430c497392e6) (w 0x29c41298b5c9acf 0x35a630d86210cee 0xcca4b9c9730e89 0x5626b5c5d10b26)) (q (w 0xa430c4d6d82f2 0x2646b7c3ab07b2 0x353c6318bde9ae3 0x156a6b9c3ab05ba) (w 0xd04221841b18c6 0xdc6b983c5065a 0x218c06080bd104a 0x20965d086d90756))) (q (q (w 0x291c45681231ad1 0xf6401481f7104a 0x359c4b980990756 0xa415e8a3d12e6) (w 0x20962d283ab07b2 0x327a2d8c0130b61 0x5fc0ac8d69810e 0x414109817f82ee)) (q (w 0xa44147867700f6 0xb9419f8c3118fa 0x18cc5d086ad1ae6 0x35d60fb80990c36) (w 0x1fea6bbc28f1489 0x16fa6bcc1f7020a 0x1b042ad8d7b8b16 0x9740bb81530256)))) (q (q (q (w 0x35dc6bc82130496 0x3b46ba83c50862 0x19543478d7103ee 0x17fc04c8ba10c36) (w 0xeac1ec8029057a 0x25cc41282b30b4a 0xa4433b48258ea2 0x1d646bec7ed04b2)) (q (w 0x186c6bb8d790426 0x25cc6b881f70132 0xeac1ec8029104a 0x34fc3b94825857a) (w 0x2a433c863e92e7 0x4c1e289eb0872 0xeac1ec80291a1e 0x72c37f8c689a7f))) (q (q (w 0x35ac2ca867d0d72 0x4ac21c85d30ba2 0xf144f58a1b044e 0x4c0088d6302aa) (w 0xaf469f8d0f0016 0x174269fc8250756 0x54a6bfc595046e 0xa2c113825d02ee)) (q (w 0x10e465d8c309b03 0x174c6b581230a3e 0x35f46c08c7d1142 0x1a3c6bb8d790426) (w 0x2645d0861b0e02 0xaf469f8d7103ee 0x20941d583d90052 0x271e4e3877c904b))))) (q (q (q (q (w 0x7040ab819f0a89 0x356e2be8d5a9a7f 0x31e26bec3450d15 0xe1c0434d8185f6) (w 0x360e0ab854300aa 0x12fe6c086b9097d 0x8d26c2c6cd0ab5 0x9e43c04d878afa)) (q (w 0x72c0e086769b13 0x36361a584fe9b17 0x363e21f84370d79 0x26020e4c1c91449) (w 0x11743d44a259146 0x364e22e87989b23 0x7240ca8c9f02a9 0x330264fc61b0cee))) (q (q (w 0x35946a34cc184a2 0x8aa6a3c8250862 0xc7c2d84d658552 0x69c39345b185f6) (w 0xe1c04181da834f 0xe1c1c48540870f 0xe266b48156870f 0x35a64288c9f02a5)) (q (w 0x2e2a6cac2bd1ae1 0x34a40e781d10682 0x2c0088d63065a 0xbec2d883c51a1e) (w 0x3f443d45b18756 0x1cac3ba8713080a 0xf140e78d2d0eee 0x16c46b780131ac6)))) (q (q (q (w 0xf640148825057a 0x76a07ecd950756 0x4da2d8c0830a82 0x1c4e17d83330ce2) (w 0xf1421881a70e91 0x209415e8d6f0026 0x3f607e8d950756 0x69e450814d0659)) (q (w 0x1b3c22182850682 0xeac631855b0836 0x21ee1e186d903ee 0x2e2e0a981230ced) (w 0xa24091819d0349 0x353c2cb8bad14e2 0x318c1e2855b05ba 0xeac17d851d10f6))) (q (q (w 0x7dc31287010c42 0x4ac5c74d2d820a 0x106c11d86ce971f 0x2fec6c581529adf) (w 0x365e22e87589b2b 0x278a6ccc12302a5 0x7441e282bf063e 0xeac696821110f6)) (q (w 0x21ee05380990c4a 0x94c1268a711715 0xcca5c5c1f70426 0x34946c785b31306) (w 0xeac5c5821110f6 0x264310861b0c4a 0x8fc0d3487b814e 0x106c22186cf0682)))))) (q (q (q (q (q (w 0x55a0d3c6d90786 0x2eb409188a1032e 0xc7c16e83330b2e 0xeac08281a7078a) (w 0x5dc18f8158834f 0x8ec6b7825d078a 0x7dc1d581a70426 0x163c69083c4834f)) (q (w 0x318c2ad81a71b1e 0x21ec34783ab03ee 0x29c04c861b0c4a 0x165e0358d82834f) (w 0x21ee1a683410711 0x1b2c0ce81a30b2e 0x18ac30d862f0c4a 0x12f42cb49838c2e))) (q (q (w 0x1ec11f887b0ab6 0x18943658983175a 0x18ac30d86330c5e 0x165e618812b0c2e) (w 0x16c2035c06b070d 0x12f4035834d0682 0x2eb403d823f0ab6 0x36342cb8bfd02a2)) (q (w 0x18bc31286f50d96 0x30c409586830c66 0x1ae30d865501da 0x15020d0c1a100f5) (w 0x8fc0ed855b097a 0x2ff40a88bad0106 0xcfc1a383490712 0x3b403583c50c26)))) (q (q (q (w 0x19540fb8105171e 0x31f40d0812b0d06 0x186c31983ab1862 0x5dc5fd8c9e80d7) (w 0x4ac03581530426 0x16ca035c1f71862 0x30241e28083868e 0xeac108861b1b1e)) (q (w 0x9646b48c3082a3 0x7dc0a8821304a2 0xaf404c81a700d6 0x203c3aa406b814e) (w 0x8fc2ad41518eb2 0x1ac68741a78452 0xaf441283ab07b2 0x154c2d5438781fa))) (q (q (w 0xacc0e88d468713 0xe1c00983c51ac6 0x3f441283d900d6 0x354c3a445978756) (w 0x6ec15e8b290b2e 0x4c1e284311ac6 0x20941ec806b070e 0x19f22cbc3ab01fa)) (q (w 0x156c36385911826 0x10dc35f83330cf2 0xcb41a085971b1e 0x48c00983c51ac6) (w 0x2c0aa82250256 0xeac07e83870022 0x16c641e87448b2f 0x16c43a488270e4d))))) (q (q (q (q (w 0x358c0dd82bd0b2e 0x4400581550256 0x1ac1c38013078a 0xeac07e882507b2) (w 0x3f65c883c480d7 0x3f41c3cba117e1 0x3f61d583d90052 0xeac1ec8029070d)) (q (w 0x1e4c271879c8b2f 0x184c19f84928b63 0xa42cb83c50132 0x1ac07e83ab07b2) (w 0x1df45be877a81fb 0x8ec628462b8efe 0x360435c84910ab6 0x4ac6ac832d097e))) (q (q (w 0x484315886f044a 0x5640aa83d903a2 0xeac687800b0022 0x10cc2188825057a) (w 0xf0c035843b0872 0x20646aa44bf81fa 0x1dc45928d648c5f 0x25cc4e3862f0efe)) (q (w 0x1c9c07882d88c5f 0x2924315874904e2 0x2c00881590376 0x276463b462b9a1e) (w 0x484317812b0c56 0x2c008815507b2 0xaf41d58d0f0002 0x3f41e184390866)))) (q (q (q (w 0x1ac21d8431097e 0x3f46a8406b904a 0x3c4458406b80d6 0x1d043c887e301fb) (w 0x18ae1308240897f 0x14342be82a913b5 0x166c40085bb0f1a 0x17a42f387d08c5f)) (q (w 0x203e2f387548d97 0xbf46a748258c5e 0x14a4512482785ba 0xcac0dd83730a9a) (w 0x1864013802102ae 0x1d2c280859b07ae 0x20f63aa85e709c6 0x1014583486f8132))) (q (q (w 0x1ac437875890f7 0xe44541486f857a 0x30842528acf12e7 0x260e22e85fb01e6) (w 0x14044c18c170fad 0x21bc3a087e70fc6 0x1ac23382bd07a2 0x1d1c36a875290df)) (q (w 0x840aa46d58bce 0x33d41c64983804e 0x1044c1832b0422 0x22945d086c7104e) (w 0x26419986b90cf2 0xb040e780ea871b 0x4141088cf1057e 0x20044b984a48d8f))))))) (q (q (q (q (q (q (w 0x17ec43d8d9112e7 0x21ee393875101e6 0xe344e3c33d05ba 0x17ec6a58972871b) (w 0x25cc4c8887a92e7 0x10c40358467057a 0x1c9c3a883ab078a 0xf14345833d0682)) (q (w 0x11b42378467071a 0xeac15e886f00d6 0x1e8a1c6c7590eaa 0x20f43ac486f897e) (w 0x20f6524809910de 0x21be2fd85fd0f31 0x12e243dcb1b0e91 0x2e844c181031756))) (q (q (w 0x21ec6c985010666 0x10c41e289c705b6 0x1d541d5886f10f6 0x20f4236846f0eb2) (w 0x1ac15e838d08ce 0x20f61a38548871b 0x21ee345834b19d9 0x15f42ee824b16f1)) (q (w 0x1d6c3a3859b1062 0x25ce3a88d9703a2 0x25cc3a885e90eb5 0x105c43d497388ce) (w 0x25ce4b9875890f7 0x20f64f0883d0665 0x15244e3c34713d1 0x41410882c5091e)))) (q (q (q (w 0x74441e8ba11306 0x8444c14a2588d2 0x2fc42468ba1058a 0xeac0e88a25078a) (w 0x27a412982be944b 0x2d9c2a485cb068e 0x1b1c4c14a8383a2 0xccc35c865b1742)) (q (w 0xf142378a83067e 0x744512887b12e6 0xe3403582bd0756 0x15f415289fa92e7) (w 0x17ac2ff87d69507 0x117440b4acf8e92 0x2c1e4fd857d1b12 0x2c1c3a080ff17ad))) (q (q (w 0x2c1e3a487510536 0x1f52594c45d0945 0x1e8439f878f17d6 0x2b3c5834b798fce) (w 0x1d22583c46716f2 0x1d1a5bccc170bd6 0xa6c4fd8b918afa 0xdc0ab49fb8e92)) (q (w 0x119c4fd8c1697af 0xaf41e88b070eb2 0x30ca4fdc97300d6 0x55c2ad81c10b2a) (w 0x1040138105041e 0x300c1998ba11306 0x26423783ab114a 0x2fae6938874960f))))) (q (q (q (q (w 0x2faa609c40f0e6d 0xd1c2a48beb8376 0x2c1e2368b07067e 0x2c1c1e28beb10f5) (w 0xefc2c287491826 0x119c15e83ab07a2 0x27ec035846d12e6 0x11ca1c6c759071a)) (q (w 0x1b1c21089738dc2 0x4145c786c10ab6 0x186c3108ba11716 0x7dc05386150ca2) (w 0x1482363c0990756 0x4ac63e84cb0346 0x29ec2ad8c630d9a 0xeac0fb83310842))) (q (q (w 0x8fc36749fb8e02 0x228426586c10ab6 0x12ec2794b0783ee 0x156c29b831b0d9a) (w 0xcc421089fb14f6 0x7dc3108ba112e6 0x16541204a7b8756 0x41410887fb051e)) (q (w 0x172c26547fb83ee 0x5fa5f5c12b18fa 0x8ec12e816300f6 0x1ee5f586c10ab6) (w 0xb7419f87fb0426 0x35d423780cd0666 0xeac0fb80ed14f6 0x185434686511742)))) (q (q (q (w 0x185c31880030c9a 0x29ee5d0897282ff 0x84c1eb832500f5 0x29ec07680cd0ff6) (w 0xf1420b84430682 0x1b642c286c702fe 0x185434686511742 0x185c31880030c9a)) (q (w 0x7dc053809900d6 0x1ee15e838d0756 0x2c1c113814b057d 0x8445c783050a3a) (w 0x18845128b8b020a 0x11a423687010d6e 0x2e845f883c505ba 0x29c04c861b18ce))) (q (q (w 0x1d520bfc3ab03ee 0x3222221c5b117c6 0x110c3ac451d8a4a 0x22840a585451492) (w 0x8ec11f85230426 0x156c2c586cf02ce 0x52e38081f70d82 0x28042a481d301d1)) (q (w 0x31f426581a30a42 0x5fc1eb814b0256 0xf1416e833f068e 0x11b42348c6717e2) (w 0x186c380865100f6 0x1ac15e8ba10c2a 0xe341d580a70132 0x52e4c1861880f7)))))) (q (q (q (q (q (w 0x52a0bfc099041e 0xd1c199423b8132 0xe3612a8d250b66 0x110e2be82a50bb9) (w 0x21fc69280831809 0xf0c6b389830422 0x151615e806b00f6 0x10437988b909f9)) (q (w 0xd1c45286b905fa 0x8442a284690b66 0xf0c6b38983020a 0xaf4035807b0132) (w 0xbf402083288a8b 0x13f435f86f08b63 0x4b418089b88c63 0x156c2d686bf09fa))) (q (q (w 0x1bcc36d84730b1a 0xeac6c786b90cf2 0x1b1e21f84170876 0x18c62ad86310b59) (w 0x41410886c71acd 0x5fc2a283c50476 0xeac03d806b057a 0x8ee30d8d8e82ff)) (q (w 0x36522a2c099014e 0x1b04692812b0422 0x188421089fb0ab6 0x2e846a080990c36) (w 0x1b1e1d581f7014e 0x9440e48d990cf5 0x2ec42d980e90422 0x11cc19f83470932)))) (q (q (q (w 0x1b1c37081f70666 0x19442a283c5071a 0x1854310861b1a82 0x1ec03582bd1742) (w 0x5fc1d580a70132 0x5fe2fd875480f7 0x7262e385151b09 0x199402080271a2d)) (q (w 0xe3600086b9114a 0xe342a2c0130c31 0xe3600988a505ba 0x1d643a288610e8d) (w 0x2fda367c07b0d8f 0x267a3fdc5790a5e 0x34e43ce499f9092 0x267c437873b0fa2))) (q (q (w 0x7446b18c0e90df 0x26e6005832c933f 0x1f5c3d180ff1309 0xb4a4fdcacf0e82) (w 0x1f82512c0ff0306 0x1ec3a24b0789aa 0x2e3e0e885489717 0x144c2ab8a3f0bbd)) (q (w 0x2f8e09589590992 0x4c609c07b1839 0x1164224833a98ef 0x31de63b86ce9913) (w 0x10c469881d110f5 0x1ac63b83ab078a 0x4c60e487b9716 0x195c07582c09717))))) (q (q (q (q (w 0x156c2ca816904be 0x73c11286f90d7e 0x358c0aa81bd038e 0x267c60e800b0022) (w 0xeac1458cab014e 0x1be443d87588df3 0x1be615e807b0d9e 0x1d1243dc9fb0efd)) (q (w 0x21ec3a4899f9032 0xaf45c583c50862 0x169437c83ab0d9e 0x26e24fdc14900f6) (w 0x1a2c60e87750682 0x1cac3b98b4d080a 0x327e21885a50eee 0x33434a862b0cf9))) (q (q (w 0x7242ad864f0d82 0x171e2a081cb0b8e 0x8942e3897110dd 0x5540dd8123044e) (w 0xd0400580111ac6 0x1a2c60e827f0696 0x1ec37c8467193e 0x1ac4fd846f057a)) (q (w 0x169436783c50862 0x156a2e3c3ab0292 0x2e2c2e3462b83f6 0x5242d2807b0d9e) (w 0x193e52b8c0e8b8f 0x171c34ac12b014e 0x169436782bd00f6 0x7ec0d345c78292)))) (q (q (q (w 0x1ec0098c0e834f 0x21be0538149057a 0x27ee0a485a518ed 0x20645248b6b0fc5) (w 0x20662d289fd1852 0x1d124feca570135 0x27f40958c0d1032 0x1ae433a86ff0c6a)) (q (w 0xf14218848b0872 0xaf403d83ab13f6 0x11a423685a50d9e 0x20660a4806b0b8e) (w 0x156a5b5c1fb1aad 0x29c42cc82c30442 0x1b3462889fd16d6 0x10e45f886b90c7a))) (q (q (w 0xeac4fd83c5091a 0x206423482bd00f6 0x169436785c708da 0x1b3c34a814900d6) (w 0x52415e807b0b4a 0x171e0a48c128b33 0x5ec31c8663021d 0x16cc60789830136)) (q (w 0x21bc367838d068e 0x1ac234807b057a 0x1a5600983c30292 0x1d6240cc17d021d) (w 0x16641d5869516e2 0x156c11c81fc8d2b 0x206432e8663095a 0xe342108cd71a4a)))))))) (q (q (q (q (q (q (q (w 0x260c00986cf057a 0xeac0a4806b00f6 0x52415e854483fb 0x8468b41fd83fa) (w 0x197c30c8239804e 0xd1c45584730db6 0x1ac15e81fd0662 0xf0c0a486cf00f6)) (q (w 0x198c11c41fd8026 0x8e6000809b0c72 0x4469486230cdd 0x151611c86190016) (w 0x150429181c10a91 0xaf403d85448c47 0x4c2e385458292 0x1f3c26a87d08b8f))) (q (q (w 0xb5c0d688e88cbf 0x6b62fa80ff144a 0x105c602843f0eb1 0x173c0e58c688db7) (w 0x7ec1108d631866 0x48c37f855b181e 0x27f435c86bf0252 0x163421f8d8f0c7a)) (q (w 0xaf403d83ab1a82 0x1d640a4806b082e 0x16640a4806b0db6 0x15142e383c50d2a) (w 0x135439c42218756 0x171e2c8862a8a8b 0x260c68f86631821 0x1ec04d8c0f0c72)))) (q (q (q (w 0x3492315c149057a 0x205439346398496 0x1a560ff8d5a8cc7 0x60e0c181ad0bbd) (w 0x1d143a48a7f0e8d 0x193a0d6c14900f6 0x29c0a4807b057a 0x6b60d682210256)) (q (w 0x26a110c1bb059d 0x52c08786650c76 0xe341a385b304ae 0x1ac234807b057a) (w 0x4c0d681490876 0x4c60e83ab16e2 0x52403d83ab16e2 0x52c31581fc8297))) (q (q (w 0x7f61d583c50026 0x52415e807b181d 0x2a45e6863e871b 0x358c0de81c703a2) (w 0x7f421f8239071a 0x6b40a482bd00f6 0x7f611381528153 0x1ec11ccb8b0789)) (q (w 0xe360a483ab0152 0x18ae0a48c130151 0x93c2d38c8b0ced 0x3ac32c8a708b4f) (w 0x169c31882c10b22 0x7440958225044e 0x295c0de81c7039e 0xe3421f862b1ac6))))) (q (q (q (q (w 0x6b40a482bd0756 0x19ea054c0a90296 0xeac11c414b8512 0x2a4367807b0473) (w 0x30a4583438d8292 0x1bfc0958c0d0fb6 0x2fc431e89fd0d72 0x11a41c6848b0872)) (q (w 0x2a436786f908da 0x1ec0358599035a 0x3472035c149057a 0x66c4e5407b804e) (w 0x266c63540a9833e 0xaf62028b28835b 0x2e821c6c0970e5d 0x23a45714599814e))) (q (q (w 0x169e5e381dd03ca 0x18ae24c8a0118a5 0x92c10c897f0b65 0xb6c318cb13022e) (w 0x158c53e464f878a 0x45c589821904de 0x1b6e5aa8a3c8d9f 0xa8237ccd3d0e4d)) (q (w 0x21be16982d903ca 0x1d0a36dc6db0df1 0xec195497f80d6 0x196c5d0882701d2) (w 0x4c68d883d114a 0x15a427a8b948077 0x86425c82cb0ac6 0x169c08b8b131316)))) (q (q (q (w 0x4c31580df091e 0xeac23483c505b6 0x3fc0c142cb88ce 0x193c3ea41838bea) (w 0x119c0c183ab0596 0x60c36787548307 0x2ec4478418388ce 0xa6c165c1f7014e)) (q (w 0x3c416c82d70496 0x7bc03587450eb2 0x25fc0c187550be6 0x94433b45a78db6) (w 0x228430d88f1184a 0xa0c14d81f7014e 0xec0dd8a35059e 0x37c058806b0eb2))) (q (q (w 0xeac1e280130c56 0x196c0e280e88c9f 0x16441a383330c8a 0xec2d785b3146a) (w 0xeac1e280130c56 0x23c40ba883c8077 0x7dc05382131742 0xec3ac41c580d6)) (q (w 0x1d14058864f0496 0xf14009862b091e 0x25fc0c183ab08d2 0x1d4201dc5a70db6) (w 0x30120c1c86f0bea 0x16bc2d98421068e 0xeac0c1824b078a 0x25fc01d80f10eb2)))))) (q (q (q (q (q (w 0xee3a4875b0db6 0x60e2be82a91399 0x1b3409785170995 0xcc423945a798c6) (w 0x25c5a4874488e7 0x193e01d8a3d0e4e 0x99c150883b05ad 0x196e2f5886f04ee)) (q (w 0xec327897f01e2 0x364123883a8d9f 0x9e422e887505a6 0x3663eb80ff159e) (w 0x36236dc2631075 0x193c367876f1252 0xee3a4803b00d6 0x3662b182010dd5))) (q (q (w 0x2e6a165c2550595 0x18dc04d464f9476 0x7204dc01318ce 0x2ec4593463780da) (w 0xd1c2a98c670426 0x1b3e12a85b30b5e 0x1e3c437c2550b65 0x18c439f48a58ee2)) (q (w 0x260e16d833f1a86 0x260c1998af30e4d 0xeac1e2801308d2 0xf124c1c97f0076) (w 0x2c410483ab0136 0x18c43c7409b9306 0x126406f8bd88c63 0xf441df809b067e)))) (q (q (q (w 0xeac1e284890b0a 0x84a04dc98312fe 0x1b3c3ac49838aa6 0x4c035809b0e8a) (w 0x26e01d83ab078a 0x166441e82bb0389 0x2bcc19f8332838b 0xeac1e280131a86)) (q (w 0x1ac318875e8d9f 0x30741d583c505b6 0xeac1e280130412 0x266e6928c048c63) (w 0x18c404d877104aa 0xb2c3a249fb8076 0xec318806b13f6 0x229443782388597))) (q (q (w 0x18c41e282cb068e 0xafa11cc3ab0076 0xb2e10988f102ea 0x132c07587030a41) (w 0x5d40be8227058a 0x7dc10988f10596 0x934129867a8e07 0x1b345598703114b)) (q (w 0x156c1eb891f0f62 0x3cc32a89730842 0x1cfc380861b0c42 0x25c2cc80a703ee) (w 0x1db43c7877d0faa 0x4c04d806b0472 0xeac01d8631078a 0x1ac5da876e8473))))) (q (q (q (q (w 0x8e45c6823903fe 0x1cdc04b87768473 0x25ce4c185ae8c63 0x266a11cc2390e89) (w 0x8e44378255068e 0x26c01d83ab078a 0x11a4367409b8eb2 0x1b3e13f8b128473)) (q (w 0x36608b80d90431 0x3644c585b70971 0x1d6c15981171626 0xf1416d846712fe) (w 0x36604d803b0756 0x305c2cd857d0359 0xf4410b81891136 0x2bea0d6c1ff08ce))) (q (q (w 0x1dbc3b385e90312 0x6b45c681ff00d6 0x36604d846701b2 0x166460e41ad8df2) (w 0x1c422dbc4690666 0x16141e883bf174e 0x1c4607380df0912 0x1d524cdc4eb0ee9)) (q (w 0x27f63a589fb89c6 0x1264388899b038a 0x1ac2db833f05ba 0x11a41d583c50026) (w 0xec06c81ad0e8e 0x17a407982bc838b 0x1d1215ec7670ec6 0x94c33b45b781b2)))) (q (q (q (w 0x1b342d38703049a 0x3014210855b07ae 0x11cc30d870100d6 0x19440fb85990dc2) (w 0xeac05386210c2a 0x169422e81508843 0x184c21086cb0ea2 0x166405386e108e6)) (q (w 0x26c0e287470b6e 0xeac01d83c50026 0x5463ad81ad0162 0x30020d6c6d50ea9) (w 0x179c18088910a26 0x1d146b38755035a 0x8e42be821f08ce 0x716077870e835b))) (q (q (w 0x8e606f8499070a 0xc6c490840b1891 0x319c35482e50c56 0x12242c283d1077e) (w 0xeac1e2801308d2 0x8e603587430472 0xb74210c4eb0e95 0x1be40d687430472)) (q (w 0x6b603583ab078a 0x365c11cc8a3102d 0x17a44ed82ab0b4a 0x6b43a884738afa) (w 0x36404d803b08ce 0x2bca01dc75b02a2 0x2efc3aa409b812a 0x9fc0778a670e1e))))))) (q (q (q (q (q (q (w 0x2c4c3a140d98b36 0x10ec035875904fe 0x45c46c41518076 0x1c9a2d3c27f035b) (w 0x247c3d845b7917a 0xaf2315c76d0faa 0x2c196862b0d9e 0x10fc1a08345183a)) (q (w 0x105c233806b180a 0x54443287470076 0x235c4d641518b6e 0x5463a28151057b) (w 0x1d4211cc5e90471 0x1be22dbc03b0876 0x1b2e0a8862b8412 0x20cc3ac82c70e91))) (q (q (w 0x8dc0d1829c8d9f 0x75437d82c50a8e 0x1b8638788250dab 0xec5f885990e8d) (w 0x3bc370470382a2 0x1a84246848b0862 0x166438187590d9e 0x1b2c01d815117e2)) (q (w 0x1c3a370c4670b6e 0x161441286d5174e 0x16dc36787590dc2 0x2fc435081510b32) (w 0xec218848b091a 0x1b2c38183bf07a2 0x29ea2dbc75108ce 0x1d22367c0a7082e)))) (q (q (q (w 0x2a0c3a446d581f2 0x122420b8c048dc3 0x1c0e01d843f0b6e 0x1e2a388c4171af9) (w 0xc9417d82390ff6 0x10141b987830e22 0x1e3c2f484a3094a 0x122421884670e06)) (q (w 0xec2db86cb01e6 0x1c0c2398758880b 0x10162db8467080a 0x16dc24486cf0075) (w 0xee3ad8151080a 0x4c01480b30c31 0xeac1e283d9092a 0x1cfc2d3872c82a3))) (q (q (w 0x2fc2202ca3d0e56 0x54421d84050136 0x25c6b3409b8076 0x5461d583d90052) (w 0x25c01d8d710135 0x294393409b8136 0x176204dc09b080b 0xdb4242447386d6)) (q (w 0x229a2d3c9db1212 0xe1438b45b78552 0x1b2e06f80ef092e 0xf441df80f117b1) (w 0x26c4bf84890b0a 0xc7430946cf8e92 0x124c1e28013067e 0x184e1d583d90052))))) (q (q (q (q (w 0x12242c280d917b1 0x1d643a183d10e8a 0x184c218843b077e 0x1ac04d86cf0076) (w 0x36621d87588137 0x26a367c0e7118d 0x26e01d86130b2e 0x28f43a388d70b6d)) (q (w 0x163c21245978e8a 0x165e20285968b6f 0x2f402d80610dbd 0x26c3a2886512fe) (w 0x26c3a845978b2e 0x23c4126867a8c27 0x11fc23c88ae8dbf 0x165c01d81508e07))) (q (q (w 0xbec26d87528b2f 0x165e20285968e23 0x1d2a042c08501d5 0x1ac3a1891f0e22) (w 0x184c1d583d910ca 0x1d6c2cb809b0076 0x26e28b85468077 0x3ae14481c30585)) (q (w 0x2544f68c3915e9 0x103a2cbc46d0166 0x25c4424440f877e 0x2d544bf461384e6) (w 0x5823b3c7450e92 0x4d209dc13b00b6 0x16040d7476d833e 0xb8400583288ff7)))) (q (q (q (w 0x229e1708c6c904b 0xc1428f83771371 0x185c35a870105c6 0x19a433786710cf2) (w 0x164c261819f026a 0xa2c41785d3191e 0xeac1ec802900d6 0x25431242e38076)) (q (w 0x25fc5c6874691af 0x173a4dcc4051337 0x841944a3d8a32 0x247c3a54a6785fa) (w 0x2bee4328bd914f7 0x352a583c8251839 0x3143aa80df0df6 0x1d2c41484ef00d2))) (q (q (w 0xa2c1eb8b070ea2 0x1d9c23689b91336 0x2f7a414c97f0076 0xb8c4cd497f8d82) (w 0x1d9e3a287671052 0x2c43b38a671acd 0x266e31587669053 0x219453d48299052)) (q (w 0xec414846d1373 0x299e43280bc9053 0xec23688290ea1 0x29ee0be82129053) (w 0x2c1e2e78c69057d 0x1292414c8291335 0x20a43a1499b8722 0x181c458482980d6)))))) (q (q (q (q (q (w 0x2ca650c82be964f 0x1d525a4c3c31051 0x247c593874b1806 0x2642ad874919e6) (w 0x21fc106825510ca 0x1d9c01d83ab0b1a 0xe0c0bf84a4841b 0x194195870f06e6)) (q (w 0x299c4138d97006e 0x219448f874b0eb2 0x11b42338b49041a 0x1d44414803b08de) (w 0x5fe3a3803b08da 0x18aa106c5190a85 0x1ac3a1876702fe 0xf1404c823a82ff))) (q (q (w 0x20a604c88968477 0x1d9a345c97f0d15 0x27fa0a8c17f02a2 0x33f449e83330336) (w 0x19cc482417f95c2 0x27fe4328bd8920b 0x1ec43d685fd1639 0x10dc4134b1d8f26)) (q (w 0xc9211dc3ab0476 0x229c19988278682 0x29c1eb88250c4a 0x209601d846f02a2) (w 0x27e40ce80850585 0x94c36f40858516 0x26e2042c0850596 0x209641286df8912)))) (q (q (q (w 0x174a345c1f70d15 0x33e23b6c8a10eda 0x68433b808702ee 0x14c3b68291051e) (w 0x1a2c1a0834d065a 0x1954314866901da 0x186c30a86170c66 0x7dc03580990b32)) (q (w 0xec11d82fb05c6 0x1d9c1d580a71152 0x18944bf408782a2 0x21c076c2e1114e) (w 0x29c0fb803b05f6 0x5443b388a90756 0x122405888250dbe 0x686207873e810f))) (q (q (w 0x21e0a880870809 0x16645f889ff0c61 0x16141e883bf010e 0x21e0a887670412) (w 0x2160fb828b0109 0x2c7211dc1c90a81 0xb8e43289ff123e 0xb8c39b81a10e5d)) (q (w 0xcfc1a380850476 0x229c19980570692 0x119c236846f1a82 0x1ac2c283d1077e) (w 0xf1404b803b03ee 0x186c32a86210b32 0x29c04c86150c52 0x1d9c0a883ab010e))))) (q (q (q (q (w 0xefc57d872680af 0x2145e88492810b 0x1ab402b88a91ae6 0x25c1e280990b32) (w 0x7dc2c283d1010e 0x1d9c01d83ab014e 0xee035874302a2 0x15e07984070181)) (q (w 0x7fc0c48d61055d 0x2160c08a0880d7 0xec3ab40878346 0x68623389a882a3) (w 0x25da11dc5e5102d 0x39c47042e38bee 0xd36295854c8693 0x34e2207c3430649))) (q (q (w 0x8722ccc2631076 0x14340b8462984fe 0x1a2e07a82ce8c67 0x872111c43b0445) (w 0x13a40a846df84d2 0x1db62038ac68ecf 0x205e595827f12e1 0x20963cd85ef0fb9)) (q (w 0x3202470c46d0fd9 0x9e43b9491f89ee 0x25de0cf85ce92e3 0x21c24bfcc251879) (w 0x21c63eb8799081a 0x8324d4c28d1651 0xdc533420d8386 0xca401184c89373)))) (q (q (q (w 0x189e17d862693ff 0x299e21f84370c89 0x283a4efc24b13bd 0xe1424c4ac78336) (w 0x140c2a64afb81c6 0xe6c25445038a4e 0x3c413282d8963b 0x2cae1c285469653)) (q (w 0x225a5a4c3730649 0x52a5aac2850512 0x117411c414b850a 0x2dae1cd833a8473) (w 0x1f3a5b8c28b15c1 0x1d4a5c5c78b15a2 0xbec4544b958c4e 0x2e6e45185be9153))) (q (q (w 0x1d8a5dac5710eb5 0x4246bc4bc789ce 0x2f40dd8bd6979b 0x1c9c43a80f117a3) (w 0x2f1e2748bc70256 0x61a5ebcbeb07b1 0x2f6616c82d30352 0x2f1c17d8bd70e85)) (q (w 0x1d4a5e3c4e90756 0x1f3a5ebc76d0ae6 0x2f5c4db4bdf89ae 0x3b41e24bd797be) (w 0x2e840fb83ab17e2 0x3b65e38bd7014e 0x1ce25ebc1bb02b1 0x1eaa26ec73109ba)))))))))) (q (q (q (q (w 0x137459c840909ae 0x3b63a48bc701da 0xefc24488210819 0xf442bb8adb0b0a) (w 0x13844dd832a89bb 0x100c08082fb1126 0x26dc26e87370f5e 0x1ca4396857715b6)) (q (w 0x135c3c544038b0a 0x2eac47f84b889bb 0x25040c3850d0862 0x6a426e829f10b6) (w 0x9e443a80f105a6 0xeac07684e90806 0x13761c08990853f 0x139c3d68d5d0f05))) (q (q (w 0x11b43f4846d09c2 0xa7e14f80ed0756 0xa7c3a38ad10ea1 0xa7e07684e90806) (w 0x1e4c31384d70f35 0x15dc3cc85890812 0xa7c397878115a2 0x3c457140ed81da)) (q (w 0x100e5928279053f 0x135c3ee8c7d0535 0x9e407882d30506 0x143414f46278ede) (w 0x100c313429f9056 0x3b6076872709d2 0x166c2ed836d13b5 0x3b6076874886db)))) (q (q (q (w 0x1d2a201c56915d9 0x1274206462789ce 0x2614309883715b6 0x85a24ec72b04e6) (w 0x1dda201c21d0806 0x135c201877917de 0x1dfa309c76d0756 0x1de2309c6130806)) (q (w 0x1dfc3bb84d717de 0xeac3b6861304e6 0x4ac4d8880a8c27 0x1d743bf87790ee2) (w 0x15742d288370b7a 0x1cae30985770ae6 0x4ac27089b10ef5 0x1d743bf87790ee2))) (q (w 0x15cc2bb872b04e6 0xf441df849d0c26 0x9cc3a2449d8636 0x13a424e86268ae7) (w 0x15cc14f449d81da 0x1d24076849d0e4e 0xa7e45e80ed9206 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26910703620),(11,103366240837765),(24,13825794191),(29,8120885333),(37,2324505951910792208401),(43,16711950489),(53,139654487007413),(55,477901076598062975933941399685),(61,3221561351),(65,563000536124137532),(66,4021678471983831351342),(67,33551713172779043142451252),(77,508963388110798895),(84,69827377356839),(103,1126021967399051411),(107,990911775527551116),(108,138544975421525),(117,508942495712141344),(118,9335173945438708957208),(126,1153054008711504025),(128,1139534413736370321),(157,6494042136800291659911),(165,1819489987813892140),(168,16643711061),(180,220455974060076),(191,314470925933343370130827509814),(193,9445881516150320717996),(195,9445872497403912134830),(196,12148162733),(206,30239925592079),(208,9408965512751395758175),(211,441397847418920998),(214,103366375415977),(215,135252212621487),(216,123709488226505),(226,10805780496),(228,122106193763040056035655730),(244,7121298999746791473297),(254,283757016315666468),(262,572019282331312175),(272,869299194304921649),(273,38388006895679902000422967),(277,12752183462),(281,118210252169397),(284,140204712927406),(285,1148557009912299708),(289,9445872513898734149806),(290,9445872506202152960213),(292,9445881518899099820187),(303,4575067281746565644332),(305,106115422920873),(306,12953559214),(308,12685058222),(331,1432213955031851062),(333,106115690905654),(335,9335173997665645666368),(336,140200686117036),(340,140200551833772),(343,1144049558168723637),(350,17114259637),(355,1148557006153900192),(357,19647332235247982129512454),(358,9445872513899875238061),(369,1139548161390158012),(372,118761551667401),(376,990910679573143685),(389,1040445326731427912),(409,27381153868),(420,436899746289295377),(422,77380144848943670346776751),(433,9445746396616225054880),(438,9445881522749001294014),(440,131957436235919),(451,436900296850317318),(452,68726725247027),(454,864774697043623989),(459,123709689569481),(464,77380144799411771899830473),(467,348491185369895898923806418571888220700816),(472,1751949738842423379),(478,118760209064072),(494,122060287959238),(497,136901949841589),(513,140754468438197),(514,10201260087),(519,490934695480574020),(526,432396697156026395),(527,1801492083522568275),(528,1384520),(535,9408852908469007302810),(545,9445881521098123124919),(552,16980353230),(559,139103053717710),(569,77380661420849020725223623),(570,1576329145188327510),(598,26106183779),(602,118761551708325),(607,77380624270589716465106968),(622,436889300593090577),(641,77380661380295732351074477),(647,1017926228882333860),(654,9445881521099398504638),(674,132501352529944),(697,139101174472756),(715,572010484829167641),(716,9335065917328211648665),(723,633902378470275643323539177662),(728,391853304319385607),(731,4612109407376003186714),(739,563003834994483255),(751,1153061708313116862),(752,118211795779737),(778,26105397252),(779,26373832708),(780,29688424611844),(781,26642268164),(782,1153027620096827559),(783,213858904293420),(784,27179139076),(785,110621361583211282659147817),(786,27447574532),(787,2039880),(788,16980025508),(789,10201243701),(790,145689183371308),(791,77380661434346625332805686),(792,1008905282778824789),(793,139104127238318),(795,882795696649994373),(796,103912238178389),(797,3318037),(798,3350805),(800,3252503),(801,25994192765705136147316740),(802,405365751797891116),(803,3350807),(804,2875675),(807,10847149439983603335208),(812,3318049),(813,1148557006153785504),(815,123152819339360),(816,3252517),(817,106113677393944),(819,3350821),(821,3252519),(822,3285287),(824,3350823),(825,216057927548972),(826,26106085452),(827,217707194990636),(828,26374520908),(829,222105241501740),(830,224854020571180),(834,3285297),(836,3350833),(837,869299194305052817),(840,4575080794195117850668),(842,140200686051509),(843,3187007),(848,3350847),(849,127006345191596),(851,3219781),(852,3252549),(853,3318085),(855,3187015),(857,3252551),(858,3318087),(860,27179827276),(861,563017029805154349),(862,26575847500),(863,26643054691),(864,27381252195),(865,26374619235),(866,4132503067558626820112),(867,8321941556),(868,3318097),(869,58034379882206806766501952),(870,27112816739),(871,508960090515578897),(873,3219805),(874,15100813376),(875,3318109),(877,106115020234921),(878,3318111),(879,12148129956),(880,1148557008100057152),(881,3219821),(882,3285359),(883,140200014921900),(884,8486403092793753395252),(885,633902378470275642222282490038),(887,1787976885721423876),(892,12080840789),(893,508942496181780497),(894,9408924968811891458255),(897,1148557009107034335),(898,1148555909729329329),(899,9445881489758954578080),(900,9445602263833748177041),(901,1139543209829392544),(904,92914571616327),(905,1825632288867770111421064421892102),(946,9371909852130196578344),(947,11342110805),(996,1121515609998917656),(1001,1148557007965921468),(1012,463922444504809545),(1013,103366241099909),(1014,69827377741886),(1015,95118830076058),(1016,563009333223923780),(1017,69825297276990),(1018,110511187443849),(1019,12953493682),(1020,9408812373322977894598),(1021,127005875413167),(1022,572024230469492798),(1023,1153061708313116883),(1024,1153060609606951132),(1025,1153060609002791125),(1026,1153061709319864540),(1027,1148539965267435730),(1028,1148557009912430812),(1030,1157562001888608320),(1031,141304359002224),(1032,77379369779402714337116200),(1033,23555948620),(1034,106113677860960),(1035,139104932864181),(1036,1315111018065862660),(1037,77077323035185857238147232),(1038,977365238222078024),(1039,7933005266489204342919),(1041,1040449725517078681),(1042,9482747976646218530880),(1043,418877101442646084),(1044,3136207730449156767750),(1045,1153061709319864508),(1046,999917878962102407),(1047,572024229194113079),(1048,1148557008301686972),(1049,10805780544),(1050,32989040255012),(1051,16577429685),(1052,47280610656260),(1053,106115355779241),(1054,15053052124237241294896),(1055,626473224678613065226743316512),(1056,1153060609002799292),(1057,140754200232119),(1058,12617949331),(1059,968384434159108228),(1060,9445872513898734166197),(1061,120960709206169),(1062,140200484724914),(1063,1153060609606820021),(1064,3800290512154562715652),(1065,105007722922016),(1066,139102718173394),(1067,14832804046),(1068,224853751955462),(1069,105015844151461),(1070,1153060609002676412),(1071,1107986124788252804),(1072,16980041909),(1073,88520954478656),(1074,10805780576),(1075,123709554892936),(1076,69825498669118),(1077,9076798002144061350054),(1078,1139534415481462938),(1079,563009333223759925),(1080,5050874653132219455599430888849472),(1081,118209782366374),(1082,1153060605781213337),(1083,119861063303365),(1084,14430150857),(1085,76776124165536583529168920),(1086,508942496181854240),(1087,69827377725500),(1088,571992890495336480),(1089,8117549295912521187534),(1090,571992890495352870),(1091,869298093920936096),(1092,572025878327337013),(1093,24629690444),(1094,4132570628150711124014),(1095,38387195238940657437827113),(1096,9445881522749001547998),(1097,900803498021822473),(1098,49483123572740),(1099,261234070107766788),(1100,405370151052550148),(1101,139100905971886),(1102,12282405028),(1103,572010484829143110),(1104,34088551882790),(1105,16980091054),(1106,1819489987679658030),(1107,405370700607037446),(1108,463922444504834121),(1109,69827377856604),(1110,571992890495377446),(1111,139104127500494),(1112,1153054008711504032),(1113,508960090381426720),(1114,140204578291884),(1115,508942494772543496),(1116,508960089106333704),(1117,4169401049959085973529),(1118,12214525977),(1119,7342313101425507639321),(1120,563017031214440493),(1121,508960090515644448),(1122,38388007008284184792236081),(1123,508960090515308561),(1124,130300517498972),(1125,138001393885276),(1126,201764276387884),(1127,21103766337813157110295239069039706116),(1128,563017029805252677),(1129,4132561606655657492524),(1130,504463087689629740),(1131,224855832338438),(1132,103366375415972),(1133,12617949318),(1134,7121298999746523037841),(1135,103366375415981),(1136,572025878663061566),(1137,508960089106333764),(1138,495452588020785190),(1139,328801260268757017),(1140,106115557138606),(1141,68725651431484),(1142,563000536661000252),(1143,1747420847360221188),(1144,2213848007116140642310),(1145,900799097895395409),(1146,990895282853126277),(1147,1139548159443697837),(1148,69825297104947),(1149,436895898602676292),(1150,213858702794756),(1152,122606351818844),(1154,2361467000100808409132),(1155,141304224751742),(1156,9445881522749001547966),(1157,14361747481),(1158,38387896282777701094793260),(1159,572010484829126688),(1160,572010485164728400),(1161,120960776315013),(1162,1013430876733325513),(1163,4132570628148563394604),(1164,999917878962200759),(1165,563017031214342189),(1166,567505785891504204),(1167,4612194985114704756782),(1168,79171347292193),(1169,292766963879641105),(1170,131947905556553),(1171,508960090515800137),(1172,139644487065687),(1173,12148162693),(1174,9445746397715198877729),(1175,120960776314949),(1176,118761685950660),(1177,328789163828887577),(1178,4685981958109867147281),(1179,9445881489759289999505),(1180,1153060604975915181),(1181,508946894765039624),(1182,572024230469492830),(1183,1153058410315129045),(1184,106115691372716),(1185,77077544414117043620905126),(1186,633897844481704544924962390160),(1187,74357239914028594649227462),(1188,1148550411634352305),(1189,8523409192380991725769),(1190,972895730301067411),(1191,900799093062967305),(1192,129757539246117),(1193,1153045212618424494),(1194,38387490413869084560539692),(1195,463922444504735782),(1196,495452588557656105),(1197,1153027619761291424),(1198,4685981961960171290686),(1199,77380587521266241387438240),(1200,69827377872990),(1201,77380144799411771631329440),(1202,972888031169290373),(1203,9076870067985174544455),(1204,9076838540034976899143),(1205,118761551593565),(1206,508946894631018513),(1207,77380513828852892863684768),(1208,1139514621653680180),(1209,563000534983155748),(1210,4990042280206309504228332823380121),(1211,572024227046481959),(1212,66498778815166203975770182),(1213,1148524020133937318),(1214,1108009218291196117),(1215,34155917900214273973469188),(1216,1153060609606951100),(1217,67623992074276),(1218,1153060605781254304),(1219,572025879736934494),(1220,108307264643080),(1221,15235195044),(1222,77380661420849018577494191),(1223,77380587521266241387331744),(1224,360328106927792145),(1225,9445818439364641202336),(1226,138004548583588),(1227,9372026932528314458153),(1228,495452589698654246),(1229,77380144799411771899764896),(1230,127006345191605),(1231,1148557007965921332),(1232,1148541614534877394),(1233,12282282047),(1234,12281438247),(1235,572019282331623472),(1236,572024227247915055),(1237,1080943079768596521),(1238,140200014946476),(1239,626464157735029014700822872144),(1241,609136020865042665328319463561),(1242,1121520016770474167),(1244,10268442633),(1245,8855337958878606925848),(1246,1139534415280120018),(1247,131400163344446),(1248,9445746396616224669791),(1249,139101174472878),(1250,9261305965378909757502),(1251,558506283218018348),(1252,8855301925678172479529),(1253,69827377872958),(1254,77380661402831873436532908),(1255,37783101318059662307270660),(1256,9445872506202152796324),(1257,4169401060404647960601),(1258,7047444454062500708488),(1259,382851603159367684),(1260,508960089106317320),(1262,106115355779217),(1263,869291495843684413),(1264,1837530776884428881),(1265,283757016315666440),(1266,508942496047636512),(1267,47282623922180),(1268,558506283218075692),(1269,53332421550148),(1270,572010485097603104),(1271,633902378470248625024578281678),(1272,1148540514956067020),(1273,46182978076676),(1274,463924642386993193),(1275,9408812373322977894601),(1276,69822679752751),(1277,1646704),(1278,917576),(1279,3800470672084522532871),(1280,508960089911697440),(1281,218256749305860),(1282,572019282331623504),(1283,12953329680),(1284,2361457992901419450412),(1285,175375997321260),(1286,4648867771589467684908),(1287,4648867771589669011500),(1288,9445602263833278414911),(1289,120960709206217),(1290,68725651243067),(1291,9408965508355497582782),(1292,69827176046639),(1293,69825296998447),(1294,1148557009039663292),(1295,167679415926828),(1296,33852284393686771224117264),(1297,1040453574143418569),(1298,77380661308229890700910745),(1299,1108007568553976009),(1300,9408979023553701462238),(1301,283753167957860388),(1302,9408979020803647135934),(1303,9408924967160811806901),(1304,463909248687333417),(1305,247725470584791078),(1306,68725651152941),(1307,68725651284027),(1308,2662705),(1309,6913015815),(1310,572024230469156911),(1311,105007051849766),(1312,787368252881775604444546121774),(1313,9445872497405589946549),(1314,69825297104955),(1315,69825297129531),(1316,1157494381789184064),(1317,9445881516150925017278),(1318,120960709206212),(1319,1153060609606778989),(1320,360328107062009881),(1321,572025876515348512),(1322,436889300592959505),(1323,2751774725),(1324,5172638446277990141194655717916862),(1325,122604070346814),(1326,77077913200375332196450464),(1327,105011884277854),(1328,118761684983879),(1329,69826370846779),(1330,1148557009375109293),(1331,4612104899925870231596),(1332,1107989974220161063),(1333,68725181653069),(1334,504463087689629757),(1335,68725651497020),(1336,1819489987478298665),(1337,4648863265240792809516),(1338,999917878962176183),(1339,1108007568553976006),(1340,38386863166016085960278060),(1341,490925348289396781),(1342,9408947495606255362220),(1343,12953510069),(1344,463901000940683272),(1345,1148557008100139191),(1346,116004651442244),(1347,122060287959111),(1348,1153060609002537147),(1349,108306794856456),(1350,1824027674583752780),(1351,1783495277937418316),(1352,136903963369685),(1353,132504104681649),(1354,16845807780),(1355,1108007568553951303),(1356,9297978721614351212598),(1357,12953493668),(1358,981902929958609095),(1359,562985690770808864),(1360,1040453574210543817),(1361,463901001410486308),(1362,633902378359595187678180262094),(1363,126452360945775),(1364,1040453574210543748),(1365,990904630581133457),(1366,12148162734),(1367,1468220762355195943),(1368,33853944681730844303654916),(1369,463906499438460975),(1370,2140070035821533798404),(1371,9076653868811560542377),(1372,1148538315999994054),(1373,5172623582532897679568312717508646),(1374,563017030878896181),(1375,140754200223897),(1376,571992890830938144),(1377,12752183335),(1378,77379554490087314904653984),(1379,4648867771589668995111),(1380,140204444491929),(1381,905307647540011140),(1382,9445881522748464226476),(1383,1157564200911634496),(1384,1139547610023387289),(1385,1139534415280120004),(1386,9076770962401871995015),(1387,9408979019154983493822),(1388,972865490711093381),(1390,508966138030718993),(1391,124255820685381),(1392,572019281996005438),(1393,9445881489759759859872),(1394,55312156700034667538595903),(1395,55313042283370591749333065),(1396,140754468642997),(1397,9335043410325660934309),(1399,123709823819977),(1400,140204712829121),(1401,224855966556164),(1402,405371800319631364),(1403,19663634508),(1404,990910679573217349),(1405,508960090381033489),(1406,9408965514402811355326),(1407,123709823836373),(1408,9445872506202488479932),(1409,563003285842878496),(1410,563000535318634528),(1411,906210496653181138925307543612),(1412,9445602263833613959323),(1413,75263934305763913476087968),(1414,9335178538107838931125),(1415,1013430876733325465),(1416,77077913344508114605703313),(1417,12617949353),(1418,8117549289861649940613),(1419,9445881516150522241214),(1420,1153060608667254977),(1421,1153060609002799297),(1422,77380144799410672119685280),(1423,1153060609606779073),(1424,140204712886465),(1425,1139548160517644476),(1427,1085491218207924384),(1428,1153027619291512985),(1429,508967237542346769),(1430,77379554490087314904318097),(1431,1108004270019068111),(1432,123709555220633),(1433,136904298733721),(1434,136904097587413),(1435,118761551708365),(1436,14497095833),(1437,436884902143926289),(1438,572025878461554743),(1439,4686022496006085025847),(1440,1013428677710028996),(1441,633902378359608698477062373582),(1442,4686035998007800373303),(1443,139102651064473),(1444,114903864623172),(1445,138003609223383),(1446,76472860125378542650794137),(1447,15101239497),(1448,68010268698602297154412704),(1449,572025879736934462),(1450,2398360486598288654340),(1451,120960776315027),(1452,77380144857966262831538351),(1453,117111478493331),(1454,571992890830938160),(1455,633902378027517763353822347440),(1456,1153060608667254995),(1457,65289669010057028514816133),(1458,1108007568822436055),(1459,508967236401635369),(1460,1040449724912705683),(1461,1085491219885859022),(1462,9334872255943473496118),(1463,990898033041555609),(1464,4685981958111276572727),(1465,972888031169290375),(1466,130299711848496),(1467,76473782453557429774450736),(1468,9482765982246688776256),(1469,1139543211977179324),(1470,140204713058524),(1471,140204713124056),(1472,140200686051494),(1473,9335065929974743187652),(1474,1148557009039925461),(1475,1139548160517439581),(1476,30829748465705265861550086),(1477,76473745605086036437499958),(1478,12282405033),(1479,508966136890007593),(1480,17114783798),(1481,1040435979809603750),(1482,8486074284391222911049),(1483,224307687710813),(1484,4685878360474359619628),(1485,1153060609606779054),(1486,34155954870293305093595161),(1487,83569393803297),(1488,224855832567814),(1489,563003285440069692),(1490,563017029805056045),(1491,74961665921338909939409041),(1492,1013431976379072665),(1494,3209994707843506601988),(1495,563000534983090213),(1496,563000534513369133),(1497,121504558719036),(1498,16712130686),(1499,1148541614467629209),(1500,3006791),(1501,14161453220),(1502,1148557009375518910),(1503,9335178463332792803345),(1504,490936345016475718),(1505,1130538761300140230),(1506,77078097870495646521802942),(1508,4686036006804967399511),(1509,572025879535558743),(1510,38385534842804145920188422),(1511,92919471218823),(1512,797225105242791974),(1513,120960574963913),(1514,1139548160853287132),(1515,97309530816520),(1516,9445872497404247769248),(1517,1148557009979580604),(1518,1153060609606721724),(1520,12839492372788973043793),(1521,77380661294669605875671081),(1522,77380661380305078736593041),(1523,139103322169557),(1524,9445881518899099844731),(1526,563012080190726176),(1527,4685936918815998361673),(1528,224306882388053),(1529,139104395993269),(1530,463893304023654407),(1531,9408979023553500029150),(1532,1153060606586691772),(1533,33539064520742),(1534,463901001477644326),(1535,495452590436966473),(1539,1148539965468762310),(1540,37782068178786648051466244),(1541,563017029335531597),(1542,1648386740300070951),(1543,28588912984068),(1546,1747425245675167748),(1547,139652338819167),(1548,1080973868241920017),(1549,9408979025203304448222),(1551,1148541614467727558),(1552,9445818456959444689056),(1553,53332421533776),(1554,62127776063527),(1555,1139534415213011140),(1556,4575301497517041647692),(1557,10256777048639016419352),(1558,8191327264454791602311),(1559,69826371084375),(1560,459406749175169028),(1561,38386900045993434027507756),(1562,123709689569425),(1563,124809335447748),(1564,53332622811168),(1565,136904633532488),(1567,23421730892),(1568,4575211414528975315020),(1569,463924642588205063),(1570,8117549280517546090629),(1571,17783898116),(1573,17531416839961858464342022),(1574,1139547611433017559),(1575,508967237542551600),(1576,14905261978522136944672),(1578,9445602264933595480209),(1579,140204712665279),(1580,999917878961954963),(1581,1153060608667254963),(1582,77379554481079565961142425),(1583,14161526967),(1584,432396697558745164),(1586,968384431541919889),(1587,1783478785128718412),(1588,1648379043718676529),(1589,77078245480485829779841196),(1591,990909029500354713),(1592,9076870067985173766183),(1593,9076870067985174806567),(1594,9371909829592087273534),(1596,56081737531468),(1597,4095641109555126394930),(1598,463904850171043881),(1599,8191327264451435749414),(1601,463901001410486280),(1602,14905532195049400811564),(1603,463918595744276548),(1604,139103322218702),(1605,1787996129121157170),(1606,118757524643976),(1607,572008833883758630),(1608,1842007985816510510),(1609,4685936917166730846270),(1610,4685909896117983690756),(1611,436884902143983641),(1612,4685936903971114770473),(1613,21944647684),(1614,387349155137241092),(1616,161082346160172),(1617,68726725238869),(1618,135802303979684),(1619,1004372540053184550),(1620,328789163828871193),(1621,4685936913316963606569),(1622,1035941177416278183),(1623,34156250045217882449068076),(1624,292763116058746912),(1625,69827377856572),(1626,4686036006804967137335),(1627,38387564200843729929953321),(1628,495452590168531017),(1629,4685981954812607651913),(1630,508966136688746544),(1631,2140070039669958869017),(1632,68723436593188),(1633,1787985132931047430),(1634,34088820334630),(1635,46184119304198),(1636,68725584339012),(1637,436891499951816712),(1638,69826370871355),(1639,360328106927792153),(1640,283753167957860360),(1641,17531453733450005950554116),(1642,508942496182009897),(1643,68726725271643),(1644,15053106176229332729888),(1645,68726724976693),(1646,1639378441399312428),(1647,14610393325660497461292),(1648,3320756240378396811310),(1649,314474553079804649486953209911),(1650,508942496182009901),(1651,563012080190865453),(1652,62129789599789),(1653,436895898468458528),(1655,563017031214809165),(1656,1819524072808636460),(1659,139104060448961),(1661,67627347927078),(1662,572019281996005414),(1663,3800452665382795665449),(1664,218258897035268),(1665,56631426015279),(1666,19647332235249081842548777),(1667,508950742452011053),(1668,1108007568553853107),(1669,218258762801158),(1670,39036152643588),(1672,37936372719621),(1673,224855966801924),(1674,9408979023552627589310),(1675,10773132748769539981316),(1676,274745968568901640),(1678,26391030841351),(1681,441403896880578610),(1682,68725584339004),(1683,141304224292960),(1684,88859811120683203371794438),(1685,15101305038),(1687,342312608973529094),(1689,508966136890007569),(1690,68726725025851),(1691,311980235037594168095374622724),(1692,9335065917328211706009),(1693,4575080794195117875246),(1695,4169450593401734242312),(1698,1148541615004565708),(1700,123158792028256),(1701,123705863905296),(1702,722976025442998593239973699588),(1709,140200686051506),(1710,824228558381310046),(1711,1130504123730354270),(1713,3221561349),(1717,1837538473264382014),(1718,490917101146767368),(1723,69825297080375),(1725,1153060607593250939),(1727,69825297096763),(1731,1148522370866495654),(1733,1783487578738401321),(1734,1639378441399410732),(1735,217711691669589),(1739,15101304956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefc2c484e70819 0x17e407680b107a2 0x4044a7449d8912 0x2943f487828203) (w 0x11bc45346138756 0x14405183290c26 0x2943c5878305f6 0x1d7a309c4d709ce)) (q (w 0x184e309872b814a 0xeac3a987e90e95 0x1d2c45383288ebb 0x1d7423780a307ae) (w 0xefc273840d0202 0x162426b80b107a2 0x4063a185f90c26 0x402206c0a50f05))) (q (q (w 0xa7a080c0ed09d2 0x8aa080c1010aee 0x2ed424e429f8366 0x294076449d8202) (w 0x2a0c24d82c68c27 0x162427388710e8e 0xf441df86130eb6 0x4042fc80ed0162)) (q (w 0x2943c842c7893a 0x3b416385710aee 0x3b60a887490202 0x1732080c8af1055) (w 0x2a2454942c79af6 0x270c2978ad68937 0x17ac3ad449d98ae 0x1d762fe87548c27)))) (q (q (q (w 0x5c23b6c50b1055 0x14a4566476f8a0e 0x1d5a3b8c8a30502 0x2e2c39c477789c2) (w 0x2b3429788a28ef3 0x202e2978acc8f5f 0x18ca410c5351211 0x11942dd46338b3e)) (q (w 0x3514251482b8a16 0xa2c63e487186c6 0xc0618083d891ff 0xc0618080a70ef1) (w 0x174a481cbcd0425 0xd0c4f4494f88ce 0x26de2898b669363 0x22a626b88a90ea5))) (q (q (w 0x229a4dbc9b71835 0x15c44db49db8082 0x3b41bf84671252 0x22a63a188a90eaa) (w 0x228c2df86330b85 0xd8c6a286ea8c67 0x15c42038ad101e6 0x20ac171826d08ba)) (q (w 0x6dc11c426d8b36 0xb8e1b688208473 0xacc3a8826d0c55 0x9b6454875b01da) (w 0x2e52375c7e90fb1 0x9b4410c75109ae 0x5c428885c29153 0x3bc05e45119146))))) (q (q (q (q (w 0x117407989c0936f 0x229415f49c18dd6 0x1884319828b0326 0x119c3f483010ef2) (w 0xeac22e80f30946 0x101c24480970132 0x101c4e080ed03a2 0xeac45484d70df2)) (q (w 0x22e2136c74304da 0x74462743018082 0x1de626b87528df3 0x9b42fb8821120d) (w 0x20860e188a484db 0x1ddc313826d0e89 0xe64039835e84db 0xbae28582eb08ca))) (q (q (w 0x84a1afc26d0ead 0x10b406848a9820a 0x27060208156920f 0x252a56bc0590011) (w 0x1204603494b87de 0x2bb62ba8c4c95b7 0x24aa48cc3ed1231 0x17c45f2492b83fe)) (q (w 0x2e2e2be8c6a964b 0x2c9a435c58310d5 0x179c3b84b2781f2 0x28962fa8a248ee3) (w 0x357a5cac12f17f9 0xbf43894bab8ad2 0x1b2e36588628e27 0x3022431c2371a6d)))) (q (q (q (w 0x9fc4224bb593ae 0x8742318aea978f 0x12c41e34aeb84fe 0x11542dd83fb0ac2) (w 0x24fe2fb893f0aba 0x1ba5efc0251a5d 0x3c4365406f81f6 0x2f96415833a8d97)) (q (w 0x20da5f5cc170fd1 0x2b243a84bfd84fe 0xddc02488949803 0x26c64d885469807) (w 0x3016076888f0ea5 0x1dba603c1d10ea9 0x228c2df85c30b3e 0x30262b482348edf))) (q (q (w 0x6042a14c118aba 0x2ee65dc851e9827 0x300e1928c030651 0xaba60dc8cd0a45) (w 0x15dc076826d0566 0x1d1c26b8c0481db 0x3b43a8875b0e86 0x9fc20140ed8eae)) (q (w 0x1d5c07685e506be 0x1d1a076c26d102e 0x3b43ab426d95a2 0x70c33e40ed8ece) (w 0x15b4117435f839a 0xec076422f8abe 0x59412688f081db 0xc1420c83d88807)))))) (q (q (q (q (q (w 0x1d5a2afc6b50d72 0x118c58c476789ae 0x1f4e24e87d2902f 0x61e16a81df030d) (w 0xb362cd82cd1009 0x227c1d7862513c1 0x2c6623684971862 0x208616088210585)) (q (w 0x4246944c0599e2 0x30c626c874a983b 0x152261ec1090c41 0x2f72624c17d02ea) (w 0x7346784bdd8b36 0x16ec0c687ae989b 0x1154418859b0bd2 0xb0462682c4831b))) (q (q (w 0x1ebc0b188a48f5f 0xaec5bb47af980a 0x259c1ec4b778496 0x259e2e987f30a26) (w 0x115448a8567163d 0x257c19d4c058bfe 0x3136024861a92bf 0xcea5cdc4631735)) (q (w 0x15a45c94c5386c2 0x56252fc58b14be 0x2cc1624b93839e 0x1440ac821118c7) (w 0x1d543a5874903a2 0x136c26a84d90e86 0x31b60a0863298d7 0x233a63bc0e50581)))) (q (q (q (w 0xebc6178869051a 0xf32467c46d15ea 0x205c2df85670962 0x3206635827908c6) (w 0x327e23680b31185 0x24c05180b31631 0x3b4640874c9633 0x33b66358d271903)) (q (w 0x2c62679c0b90659 0x17f43aa84bb193e 0x2c666358c8119da 0x1444ec8411125d) (w 0x2c643a2492f8636 0x31ae09489f29633 0x5625d6c1051759 0x6343ad4c819962))) (q (q (w 0x2943a38b190ea2 0x2e6a0c6c0ed0e9a 0x166c23182cd1016 0x2e6e067833a9017) (w 0x217264fcb190eb5 0x2d44ec485d8ee2 0xc6c20883cf05b6 0x1d54231848907a2)) (q (w 0x137c3a5418d831a 0x1d0c0e88c809963 0x1d5405a80b30e92 0x327c578818d1962) (w 0x202a0c6c0ed0e9a 0x63458c875b0bce 0x636076874d117a 0xcd619a83370909))))) (q (q (q (q (w 0x6363a284d70319 0x202e30a86350139 0x15242a384fb19bd 0x2c6635e8d8b06ee) (w 0x320640580110425 0x84a0c6c18d0e4d 0x9c45b4c9f8ab2 0x7446b186190082)) (q (w 0xa4409188a09963 0x119c5a6874899bf 0x74c0278156969b 0xff407980c099db) (w 0x72267cc18d19eb 0x165453185d107a6 0x29c5e68621051e 0x33e43a841c983ee))) (q (q (w 0xd8c4018b6a99f3 0x17ec1fe84550952 0x250435145fb81e6 0x346e0fb8c809a1f) (w 0x118c2df8c6d14bd 0x8c30c4a5f88da 0x7440ac81531ac6 0x11341da83c68047)) (q (w 0xdb662b836c98db 0x169e2be88030b4d 0x11342dc8b5f0909 0x2a4c2948b7d0bbe) (w 0x9dc13389c30542 0x1d2a13bc48907a2 0x2602226c70f0702 0x85213bc59b04ee)))) (q (q (q (w 0x5b415844858222 0x15643f442b182d6 0x200e2318b1e8b73 0xd325afc567078d) (w 0x99e13389c31526 0xd361fe83b510a9 0x315e1fe80f306c5 0x14c40a1831309a5)) (q (w 0xfe41c7849e8287 0xd3462b833a8627 0x12c42b38b82871f 0x14c622a8b010b7e) (w 0x2c065c2847f115d 0x21dc4578b611705 0xfec29848af88aa 0x2d86147867a8a63))) (q (q (w 0x35fc4058d3b1ac5 0x347e053846d19be 0xb0a690c0fb0e15 0x1fa44864d27837a) (w 0x2e4a694c3af0b26 0x9dc3a44b93809e 0x67c5dc830484ef 0x23e4114889f0986)) (q (w 0xa2c05387f30ba6 0x358c30c45d388da 0x23e61468d268fe7 0x1d6a5dccaf10e91) (w 0xa3c481427784ee 0x255a481c1f7014e 0x1e043cd879314d2 0x13541778903102e))))))) (q (q (q (q (q (q (w 0x15742808c5b079a 0xa0c420824b0ace 0x11b4400858b0ba2 0x1ba45a44a6984ee) (w 0x138c16d854d0eea 0x9cc26a83cd1526 0x167c2b388410a02 0x2ba43b946e99002)) (q (w 0x17342898a690dd2 0x9dc23688010b16 0x29c5228bcc8dd3 0x1dce0fb89030426) (w 0x1532133c26708bd 0x162c2e685130936 0x1d2428082671302 0x1ba4218849306e6))) (q (q (w 0x99e3a1827708da 0xa0c3af81211821 0x1d8c2e8882f12ae 0xf4440887650ed2) (w 0x53464f42778b16 0xca460b89570fd2 0xf443ee87b305f6 0xdcc0dd854c829b)) (q (w 0x1c3a374c497058a 0x78c3874395872a 0x39c1ca854d0c66 0x11b42e685130dd2) (w 0xbbc43b8277029a 0x169426a83cd05b6 0x159c2808b7d0a6e 0x92c400859d0b16)))) (q (q (q (w 0x118c57487451082 0x61a0a6c75104ce 0x68c2a1418781f6 0x1d520f1c9e90c8a) (w 0x9cc3a44267829a 0xe5613c874884ef 0x2f72374c27f12e1 0x2b743924801872a)) (q (w 0x1d6a408c7e3132e 0x8fc14948019002 0x293a11fcae1127a 0x15443f449038b16) (w 0xffc1e34971927a 0x1c8460c8a4585de 0x162c2e88283030e 0x125c21885bf0ace))) (q (q (w 0x10441e44a4f892a 0x16fc2b38bd30b0a 0x11b41e884950862 0x20041ca846d149e) (w 0x347c3b9414d829a 0x61c38c477388da 0x61e2df8567148a 0x61c3a98ae90319)) (q (w 0x162c49e85d10506 0x125446384310b7e 0x2004236814d1186 0x118c5ec414d872a) (w 0x2d7c2df418781be 0x231e0dd8a109003 0x61a508c12b19f9 0x5363a4814d072a))))) (q (q (q (q (w 0x7dc0538c3d0425 0x34a41c541878296 0x30e467886c90d72 0x71c0e782c1092e) (w 0x1d0a1c5c46d058a 0x99c125814d13ca 0x61c0fb88a8872b 0x144c5c88908830f)) (q (w 0x1b2640284f50a86 0x61c23181d10eb6 0x1d140e882bf0506 0x151a0c3cae90496) (w 0x201628a89a719ba 0x32c4484cc310ea5 0x41433e86f5100a 0x11b452385a50046))) (q (q (w 0xafc0c3828d16ba 0xe54072874303a2 0x1d140a6824b04ce 0x68c539402395d2) (w 0x16fc2cd875a830f 0x1d4a1cac02308c6 0x1454417874714be 0x11b42df82c70b16)) (q (w 0x8c133839508c6 0x269a011c751029a 0x52a0a6c93d1206 0x99e16282c1039a) (w 0xb1e45280930c41 0x11121cac869051a 0x71c4864445987e 0x11b446787e91ac6)))) (q (q (q (w 0x3941ca838a919f 0x66c11f43958146 0x1d2211fccfd15c2 0x122401189038bfa) (w 0x17340d1851e948b 0xc9402482e6949f 0x27a252fc37f1172 0xbec311852302c6)) (q (w 0x19e435286f714be 0x297e1bf8c290cea 0x125a534c6130e91 0x1e0a492ca45124a) (w 0x2bac3ba87730d46 0x9e436580dd00e2 0x3b42d287190f56 0xbbc63746cb8162))) (q (q (w 0x1e0a365c6cb0ee7 0x1cc40c680a514fe 0x1140ab4add8f56 0x1ce40528af3026e) (w 0x1adc3658add09b2 0x14f42af83050cde 0x24943aa8385127a 0xf6414181a30052)) (q (w 0xebc2c98869185e 0x29a42e2860f1882 0x169424a84970862 0x1d0c522858501da) (w 0x2de2022c4890046 0x8c022813787a2 0x4dc61c40458912 0x1162448023008a)))))) (q (q (q (q (q (w 0x124c21883d512f1 0x1b0c329413786fe 0xc160fb80e90ab6 0x1c41828d0f0f21) (w 0xc163ee80b100fe 0x264427a895102b1 0x265c3928811009e 0x12468986188a7b)) (q (w 0xd1431189d90e02 0x106c2e08a5f09ea 0x4dc29e83050b16 0xbf417d87dd095e) (w 0x2bac06e89790efe 0x37c07685a504f2 0xdfc24984310162 0x186c32a80e8826f))) (q (q (w 0x16c44ec896d0092 0xc161d78445068a 0x19cc02481cb02ad 0x33b4074453d8c2e) (w 0x89c147853d0ca6 0xa4c11e855a8a7b 0x194c32886c30d2e 0x13ca11ec0b101d2)) (q (w 0x13d408184b9095e 0x26442a4815905b6 0x157e18d81d3009e 0x12430c853d191d) (w 0x15244ec8519029e 0x11141a583450a82 0x124c18283d905fa 0x169407680b106fe)))) (q (q (q (w 0x68c29e823c829f 0x53c2c98869185e 0xc141ec82fd0abe 0xdfc249813712e2) (w 0x161407685a50eba 0x17ac3a180b1008a 0x305c24480230bfa 0x122401183d10bd6)) (q (w 0x19d432880e8808b 0x1160228748826f 0xbec1d48af90651 0x2943c6414f8fd2) (w 0x53c3ec818d14fe 0x1cec236805108c6 0x10442d2876b1492 0xc6c1e88585008a))) (q (q (w 0x8f624480230bfa 0x1da40c68a7f0e55 0xf443948765173a 0xf3c2588b22860b) (w 0x10c413c88550ace 0x1614208837f0926 0x14f618d848907a2 0x11b43a083d71175)) (q (w 0x17ac11e83050a7a 0x8f624480450046 0x53c182c4d50f35 0x1694524879d08da) (w 0x144231892f08c6 0x104411e87610e5e 0x16141e8831b008a 0x5fa022c4890046))))) (q (q (q (q (w 0x53e28a8a11185e 0xbbc1ff8463079d 0x1d2a11ec7b302ff 0x116022853d82fe) (w 0x26ba0a7c46d029d 0x11b428a814f06f6 0x12243ae8022829f 0x122430980228c47)) (q (w 0x1b2e0c687528c27 0x1c9c3658a7f1179 0x184c3a18279029e 0x1d2423180450c46) (w 0x53e2aa864e808b 0xcba309c7e905f6 0x203c01146239596 0x13543b4464f8912))) (q (q (w 0x71c68c82c48d97 0xc84365875b121a 0xebc20d83d90fd2 0x183c07685a51882) (w 0x122401185850566 0x125c02284951872 0x54c105855a8d97 0x1eac15a84c3097a)) (q (w 0xf643ba84d50716 0x106c4348c2f10c2 0x174c6208783075e 0x30e43658763047a) (w 0x3b42d28495092e 0x114159864f0c1e 0x305c24480230b0a 0x1d2a105c3d10c9e)))) (q (q (q (w 0x1d0a11ec20b1186 0x1264222834b171e 0x1d2c07685a506fe 0x114105823d08d2) (w 0x1694222417f82fe 0x1512105cc3901da 0x8f61d787310fd2 0xe2e61c88cf0eb5)) (q (w 0x9fc42a85671645 0xe2c3d983950eea 0x16141e88411047a 0xebc20d85010912) (w 0x179c27184950416 0x122401187430eaa 0x152105c04502fe 0x54c006817b0c5a))) (q (q (w 0x136439c84c302ae 0x358c30b40558e62 0x154052829d0d32 0x13d401485430346) (w 0x8dc1d785c107b2 0x27941618c410496 0x17142cd874303a2 0x14dc46183850c1e)) (q (w 0x125c61c84310416 0x161407685a5092a 0x11415984890046 0x2a2c1e7405582fe) (w 0x10443d9805107ae 0x1d04244858507a2 0x179c23184e308da 0x4ac606420b8eaa)))))))) (q (q (q (q (q (q (q (w 0x1bfc14e81530a86 0x58c0bd81810d42 0x8dc0f189e10d72 0x92c2cd883f06f6) (w 0x7444f2860f0586 0x11a43a1820b0a6e 0x16940bf805508da 0xacc24480230b0a)) (q (w 0x13543a94055808a 0xc940f1c2fb02ff 0x16942498445068a 0x3134194420b81da) (w 0xea41e682db0b62 0xdd435e81e307b2 0x1fca0f1c7430416 0x3942e8882f0572))) (q (q (w 0x164c1d783d90052 0x11402a81e30eb6 0x122401185e70e86 0x1d54271874b08c6) (w 0x5f40fe829c83c7 0x1b8c3508d8d02ca 0x1fa429186f70e02 0x111415f83af0346)) (q (w 0x2e3c218834b16ee 0x16941bf8c4f0926 0x1d2a0fec1d101da 0x17142cd81fd0ee6) (w 0x161415985370c1e 0x1d0c0f184890046 0x2e7c231804500aa 0x305a0f1c04500aa)))) (q (q (q (w 0x13ca0fec3d10bce 0x144c14185e30af2 0x7445b38b77057e 0xc6c23187430eaa) (w 0x7f4307859b08ce 0xacc02a81e3091e 0x12240118585008a 0x11402a8b9f0a7a)) (q (w 0x19a43698be08047 0x1163f48613075e 0x1563ad85a70e8d 0x15415584630edd) (w 0x8a02ac5e70e8e 0x2c4c3a241e389ca 0x10c4388897883fb 0x78c3aa837f0926))) (q (q (w 0x1084011420b8046 0x1262105c20b047b 0x2e343bd429d8862 0x2bac3a2438b8f1a) (w 0xc9400782e6872b 0x1b843a3441b8656 0x106c3548c668b4f 0x184e19283450ba7)) (q (w 0x1d541bf84990e22 0x82c01180ed09ca 0x184e30984988c5b 0x202a327c65b0e91) (w 0x84c008865b814e 0x118c5be875516ee 0x2c401180ed0c9e 0x82c316848f01be))))) (q (q (q (q (w 0x14a327c1f70b36 0xc94195800f188e 0xe52029c2fb014e 0x193e10589290c9e) (w 0x193c10584670b4d 0x248403280bc8b4f 0x18b401185a701be 0x82e10583d1182e)) (q (w 0x99e35c88a504cd 0x432105c20b0a79 0x24c312453d8022 0x184e17d86128b4f) (w 0x184a316c20b0e4d 0x294316461386fe 0x78e0f187548c9f 0x125c24a80450479))) (q (q (w 0x3b401181490c9e 0x82c0c687530b4a 0xf4402a8754808b 0x114236864f0912) (w 0x15602283d1182e 0x11402a86130841 0x6343a980ed0046 0x193c3a340458416)) (q (w 0x116575804480ab 0x18b402280e51771 0x1c9414d88dc847b 0x184e13c8d5d0843) (w 0x1a74013866d0265 0x53411f8cfd1436 0x184c3d1860f08c6 0x161411e81e30a6e)))) (q (q (q (w 0x193c01181490912 0x11407180e501be 0x108202ac0550c5a 0x11b45dc87a304f2) (w 0x1543a9414d81be 0x82c011818d029a 0x11407180e50c9e 0x239a011caeb0c5a)) (q (w 0x8c3a8404585f6 0xb6c022874a80ab 0x1d0c39383cd0ea6 0x11542fd8bd50ace) (w 0x2e0a0a6c4e300aa 0xc943f482db0752 0x12a4251837308ce 0xbec22a80ff07fa))) (q (q (w 0x2e14285838e83c7 0x2d344b8420b88aa 0x16140a684f2847b 0x8fe2ff8748829b) (w 0x1cba1c7caf30d59 0xcea105caf10416 0xbbc6368b010626 0x159c2dd850b07f2)) (q (w 0x11545774313922a 0x8d20a6c14d00aa 0xb2455b43cd805a 0x20042b785611386) (w 0x153c1eb84c48593 0x17ee0ba89a68843 0x2b4a309c0130651 0xff462b834d10ee)))))) (q (q (q (q (q (w 0x1c9c1a6c4550bd2 0x132a316c0550eb6 0x153c5ff464f844e 0x1a7628a85cf0cdb) (w 0xbec3aa85150c9d 0x53427284eb0e96 0x17fc0f146a18c5a 0x1e045a68d5c83c7)) (q (w 0xff422a81e30f3a 0x53427284eb0e96 0x15431686a10e4e 0x1e740f187ac8d43) (w 0x153c5ff874a83c7 0x13ac0f185150b9e 0x1a84393814d09ca 0x18820f1c62d00aa))) (q (q (w 0x2294619832505be 0x324c23384a106e6 0x29c0fb8ab305f6 0x2b82350c2530516) (w 0x1eb428a87fd0842 0x219416584030d42 0xb2e14581f7014e 0x312c1b981cd0a8d)) (q (w 0x132c23380270942 0xa1c3c6851512e2 0x132a210c2fb051a 0x10843aa85151586) (w 0xa0c1fe814905f6 0xdc06244218e96 0x119c25083730656 0xff422a82fb1926)))) (q (q (q (w 0xb2c43284210e96 0xff422a81490046 0x13940f1862d09d6 0x269a0f1c14d00aa) (w 0x19a40e6867909f6 0x9c165c1331896 0x145461782fb0996 0x1c9a210c28d050e)) (q (w 0x82c43d41e383c6 0x1e72105c023159e 0x1e4a27dc77b0b32 0x13ec11e87750b32) (w 0x139422a81e30416 0x534275805507fa 0x26f408b8bba8417 0x1d5211ec3fd0efe))) (q (q (w 0x2c3a27dc28b0d3a 0x16663ba81171776 0x13ec1c584210d39 0x82c1a6823d0b32) (w 0x11540f1814909d6 0x1c9c0a6805509ca 0x82e5dc875a83c7 0x185c1bb80470655)) (q (w 0x66c09986690cf2 0x2ffc265854f0b9e 0x1d5428a80a3185e 0x52417d820b014a) (w 0x30143d9413389ca 0x128a105cbb90f46 0xfe417789150592 0x1d1c6ae84670e96))))) (q (q (q (q (w 0x1d543a484550bfe 0x1394099820b014a 0x4ce0a681e300aa 0x2e142f487030c5d) (w 0x23c2105c4550fc6 0x2ffc05181cd0aae 0x2b3415485130d92 0x20c4166824b0e8e)) (q (w 0x100a11ec4550bd2 0x8f43ad42c983f2 0x15427280a50416 0xc4c3a5420b8292) (w 0x4cc10584550bd2 0x1d6c0a681e300aa 0x1bb415a88048417 0x8f6164861f11e2))) (q (q (w 0x7341298a7b134d 0x155c2a787fd047a 0x145416482cb098e 0x70c4d8820c847b) (w 0x1454617823d02c6 0x82c05287550146 0x53427281490b4a 0x1d12099c1e30266)) (q (w 0x4cc1ca4117822e 0x12dc10d41338ea6 0x8c67c414d8b82 0x9dc52140238266) (w 0x8fc02a802308aa 0x50c44d41e380aa 0xbd443b814d0012 0x159c2b783b7076a)))) (q (q (q (w 0xff45878ad30ac2 0x8a0a1c455095e 0x301c0ac414d84fe 0x40c3a1872700a2) (w 0x11540a68b7b043a 0x1540f180230286 0x4cc26d874b0266 0x31a011c13309b2)) (q (w 0x14d202ac037038a 0x6cc268813386d6 0x177c2b38c1107ca 0xf6a0a1c57d0bba) (w 0x12920a6c47d07de 0xfdc5bf41e381ee 0x21ac141894e8417 0xeec4d9420d8456))) (q (q (w 0x8fe07c8b0a847b 0x54a13bc0930c35 0x48c66942c9801a 0x186c6c7880a8597) (w 0xc4e43f875a859b 0x125a1a6c34709f9 0x24c501436b81ce 0x100e2f489ee8717)) (q (w 0x34e43680d30b7d 0x34c210c0ed0e9d 0x34e22484a30b3a 0x34c3a683b51379) (w 0x12de54b832a81a7 0x8d227dc0230e99 0x3b427d45998066 0x16742248b1e8c5b))))))) (q (q (q (q (q (q (w 0xfec3ab462f8bfe 0x8c49f87568d3b 0x11ec45746a18e9a 0x1d3c1d983e714ea) (w 0x1a843a685ff0c5e 0x145467d85ce8d43 0x1a8621086a08d93 0xcea30ec61d0459)) (q (w 0x18be67b850b0c5e 0x1b2e252836107c9 0x16fc2b3862f08f6 0x160c2ff827901f2) (w 0x2b12350c45d0d42 0x2fda369c3ef08f6 0x40c0ac46e18af6 0xd4c1a789d08dc7))) (q (q (w 0x7dc10981030676 0xe9c2e1434f8496 0x31742ff8363069e 0x3fc1f984a308ee) (w 0x157c3c6434f8bfe 0x1e0c3af87150736 0x2afc350834f0676 0x11dc62e837306c6)) (q (w 0x17fc07f83f30946 0xe741a7c45d0e8a 0x11dc1b18c5d0676 0x17fc07f83f30946) (w 0x1a861c98c88874f 0x3fc253847b0675 0x112422c85ff07e6 0xe9c350834e8893)))) (q (q (q (w 0x2cb21a7c3a70892 0x6a40f98c8908f6 0x24e424d82d317b2 0x3fc1a78d3904e6) (w 0x21d2139c5ff07e6 0x9ce13985ff03ba 0x263a069c47701a5 0x3fc2ff83f31386)) (q (w 0x17fc06982730676 0xd841ee427387e6 0x3fc139847b094e 0x257a139c5ff07e6) (w 0x9cc36983f301a6 0x532069c5ff01fe 0x10ac243414d8af6 0x2a7a139c3dd07c2))) (q (q (w 0x28dc33b434f838e 0x11f468a43a7960a 0x166c307442b8af6 0x22a2224c5c30b82) (w 0x10d4199445984b2 0xeec10380908d43 0x158c2b783da8123 0x1e1c07687848e07)) (q (w 0x1ca601d87968e23 0x13fa395c3830abd 0x85a27fc67d0dea 0x11b44b8475d8496) (w 0x3c430188b08ebf 0x1d8e12a82be8ec3 0x1d961d7846f0fd1 0x5823b4c2550425))))) (q (q (q (q (w 0x120c4f841618db6 0x1ac40d386728db7 0xec51d830313ae 0x320c0128c9c834f) (w 0x1ffc0a6476b972a 0xfcc253414d88fa 0xebc20b83d88edf 0x1dd61a288268ee7)) (q (w 0x11c23bdc34b18c1 0x11f4370477f9026 0x1fce2cd8bda8dc3 0x190a400c45b16a1) (w 0x132a321c1f70132 0xf92098c13105fe 0x11f43b743198632 0x2624526476f8bea))) (q (q (w 0x287c0eb48058172 0x20461478a62901f 0x1fc616e84f70fe1 0x204e2638aaf0989) (w 0x25f2413c457079d 0x384162482f88fa 0x115c57f40e183aa 0xa2c4628b5c9063)) (q (w 0x28c310483f8b1a 0x10fc3f8486b8126 0x21b604a86208fe3 0x21ee169885b05b1) (w 0xb4a454c43b0925 0x1c162ef82d70e0a 0x22be1d78cd707b1 0x23161bf84690925)))) (q (q (q (w 0xf7a413c3fd104d 0x3fc40d48cf88f6 0x23761d583c49037 0x1f9a491c0e71245) (w 0x12c412249258876 0x16d410b4245879e 0x10f424c43cf8ad2 0x222494c3750b6b)) (q (w 0x9921b3c08f06ce 0x7440a9492f83be 0x253e0e887629273 0xf84213836910ed) (w 0xf862bf83b31552 0x12da4a8c0511501 0x257e23384b780a2 0x251e2bf8311128d))) (q (q (w 0xb124b6c4531639 0x3424bcc18102f2 0x7dc3b444298852 0xcfe19f82e68ed3) (w 0x127a4bec47716c9 0xf224c4c3910c02 0x1004060498f889e 0x24fe49f87589323)) (q (w 0x265e21d8a6b0931 0x2d024d7c4310791 0x116c58a49b185e6 0x25142ed49b3866e) (w 0x12c62588816928b 0x2ca240bcbb30949 0x2822383c0f10e0e 0x15224dec28f0522)))))) (q (q (q (q (q (w 0x24bc38449d18396 0x1dac0d3470992b6 0x7844e1849a834f 0xf241f083ca83c3) (w 0xfc30d43cb8766 0x1ffc3fc43e1808e 0x1dae14589bc8937 0xd861b283610935)) (q (w 0x257224dc6a90835 0x17f40f047f98a2a 0x17ac2bd836c83c3 0x100e23e8402925f) (w 0x28a20f4c1e90d45 0x7c462a495d8af6 0x149c241895c83e3 0x26f6008810e92bb))) (q (q (w 0x174247dc2dd11f5 0x9418349c3949e 0x2582504c325065a 0x21fc11b85ab010e) (w 0xf12043c58d0fda 0x29f250fc09513ae 0x3945604a298af6 0x160c10382309487)) (q (w 0xf7c2338496948b 0x297e229833a949f 0x21e24a80e5010d 0x29a6195833f0651) (w 0x292a535c5a11549 0x6dc4484a4b8be6 0x90e2cd85dd0486 0x90a545c0f70941)))) (q (q (q (w 0xa2c59d4a9f8bce 0x2ade14586c8955f 0x26ce07980051365 0x6e00d835b05ed) (w 0x178a17bc0930c2d 0x11621adc57d1812 0xf62560c8c10aa6 0x2914004414f829e)) (q (w 0x2b0e01d874e948b 0x237a287c11b0a1d 0x6bc46fc94111d2 0xaba0d7c581133a) (w 0x6bc2c082bd857a 0x1ccc0768734835f 0x2676210874c8e6b 0x55c4e4c9ab1391))) (q (q (w 0x175c11a4ac59126 0xa94167423589a6 0x2b3637a834c8baf 0x1d32567c03b0e99) (w 0x10dc2db4ad3812e 0x105c44645b7875a 0x17442e781990a76 0x163455e834b057e)) (q (w 0x191256ec25510fe 0xb042d981970686 0x2ba65828a37058a 0x16bc042c2370109) (w 0x2be62a9888495d7 0x16b4583834b1115 0x16bc20b858d10fe 0x78a445c7ed0b1a))))) (q (q (q (q (w 0x3dc58841e38746 0x2c06418875095ff 0x2332417c57b105d 0x103a466cc6913f2) (w 0x1dd431088ab05be 0xb7e28d89550cf6 0x95c15f81790b59 0x7ec63d85c6881f)) (q (w 0x1fb423782df07a6 0xb7a1e9c0a705f6 0xa3c2e587e9075e 0xb7e17d80a707a6) (w 0x1dd445583431781 0xf641d786b887a7 0x25822e3c67b1866 0x2c1e3f689558346))) (q (q (w 0x1ba585c5f9157d 0x3bc47a406f82da 0x1216137848491eb 0x1dba298c5f70a61) (w 0x120c1b045f781fe 0x1dbe1fe886686c3 0x144246fc2a311bd 0x2cbc4ba451188ca)) (q (w 0x2c461fa80c092eb 0x1f2395c1490e55 0x1f6047808b0356 0x22e39f80970ef9) (w 0x156a047c0ed0eb1 0x5f441a41ab98f2 0x22aa3bec2591966 0x19d4368891f0882)))) (q (q (q (w 0x2c5621d85ae9627 0x2c762c784170b5d 0x33aa58fc0a111ad 0x14d45c54b2386ea) (w 0xc620b7c16d02de 0x8b2003c583000e 0x1ca43ca43199282 0x54a394c79f0a6b)) (q (w 0x8c3dc4a339466 0x11ec2504b2d81da 0x11dc19d43938726 0x66c0d184ca9683) (w 0x2ade0958ab69693 0x24525a6c8011539 0x2a825a8c3b5088e 0x25bc0f94b5f87ea))) (q (q (w 0xb5c1698185128a 0x6bc3a24185854a 0xed42238b0e835f 0x11b45728c9283e7) (w 0xfd45b9494585f6 0xfcc1dd89a092df 0x2714185833a95cb 0x10c43ba85bf0b3a)) (q (w 0x14dc4f0860f0932 0x1c0419e830718d2 0x19bc33886790d6a 0x333409081350cd2) (w 0x12243ac825f17f6 0x92c2e282b30b0a 0xb1c0bb8869014a 0xa2c44089f90142))))))))) (q (q (q (q (q (q (q (q (w 0x4d625d80e51486 0x191448f843d0b55 0x16344e5824f119a 0x21a44fc84bb026a) (w 0x39444081770516 0x16d209ac7531486 0x3364234833313c2 0xc2e2368b06858f)) (q (w 0x68624981a10a8d 0x22ca2dac0671919 0x10f435c466f8876 0x233633e8acc8ce3) (w 0x1bd419984fd1945 0x163457588aa938b 0xc4423d8ba8959b 0xf9426885e295d7))) (q (q (w 0x2c3e2cd861089a3 0x12622dac3f50b69 0x257422f4ae995d2 0x664265445f953e) (w 0x2d241618a9f832a 0x124c1a185aa96e7 0x122c2e94b77887a 0x2dee33e89c496f3)) (q (w 0x6125bfc2dd199d 0xdd45bf41858e12 0x132654b84c896ff 0xb925c1c2890c3d) (w 0x13e44e84b858026 0x2e362a888fa93a3 0x32625c8c46b123d 0x11c1964b9d950e)))) (q (q (q (w 0x2a2e22b8a8a9753 0x203a19cc33914d5 0x203e2a0854702f2 0x258a519c1231465) (w 0x11fc4cd496388fe 0x111c23c881a9337 0x23a6474874494d7 0x2342131c2630e89)) (q (w 0x2be42e748d1868a 0x1d6257cc28b0256 0x233c19d4bb38046 0xa3c12048cf92fa) (w 0xaf25dcc59503f6 0x18ec04e4bbb8ac2 0x18ee008810d0cca 0x151a5e0c0e50589))) (q (q (w 0x1d2a4b4c32512d2 0xce2276c75509da 0x116446943398902 0x2f562d0833a97a7) (w 0x1d525ecca03151d 0x2d40aa4bdb89c2 0x228414780a1179a 0x2ddc5cc4bcd8256)) (q (w 0x2f762c6877d0fda 0x146c0978b950349 0x1eea5f0c291033a 0x211a5fbc02301da) (w 0x33e2d08481019e 0x2ac250ac2511429 0x2ec42d98ab1868e 0x2c542a88099078a))))) (q (q (q (q (w 0x188a5ffc1f70876 0x188e1fa8b69061a 0x25964b28acb017d 0x2b2e2bd848116c9) (w 0x3016019802d065d 0x1f02604c47d0305 0x30463e68c0d8076 0x1d5261ecacf0e9d)) (q (w 0x264c3a24b27964e 0x30fe07c8c209327 0x372517ca2f0e89 0x310613a80d50852) (w 0x87253fca7f0e89 0x1fdc3a24c478232 0x1fb44ef887e8fef 0x312e59687c493bf))) (q (q (w 0x2252626c4e30e95 0x100439348958126 0xe961b283a498ab 0x1eba302c6050ea1) (w 0xd541d24c57951a 0xbc45ab800886ab 0x12a61ce84a8874b 0x26d262dc2570cf9)) (q (w 0xdfc52749b587f6 0x6162f78184949f 0x2b5a10dc2030435 0x21da56bc0bf15b2) (w 0xfac1e34ad988ee 0x2a6c3a243c78766 0x317621a84929537 0x22b4321c0270c85)))) (q (q (q (w 0x190c1144c6d8516 0x7dc682464383ee 0xc9e183832698df 0x128a63cc25518dd) (w 0x263a251c0f31a56 0x85c3a243b5876a 0x31bc0538b54842f 0x31ee1fb80c0931f)) (q (w 0x111206bc46501ad 0x90a644c497082e 0x3bc63d42438bca 0x324e0e98158991b) (w 0x325a254c0f70951 0xde41994c9d83a2 0x14b4241889086f3 0x1c8660c87209123))) (q (q (w 0x97a60cc46918b9 0xcf419d4c9f97f6 0x334e04a8a029963 0x29a266cc53f02ad) (w 0xe742524cdd85fa 0x12a62548870873b 0x21c612c8a7b0b59 0x29ee0fb8459197d)) (q (w 0x32ba239c4731549 0xd062a185490682 0x1d62253c0f3094d 0x115c5ab48899112) (w 0x24e60958938954b 0x1d125abc2851705 0x13dc20d427184e2 0x24c617a89308837)))))) (q (q (q (q (q (w 0x17642a6858b1191 0x33bc1488b129193 0x163461789cb1022 0x146450d85469627) (w 0x2c5453688aa9707 0x11ac2c6843b07a6 0x30be2f6858894db 0x176e2948b590bb5)) (q (w 0x1d121f1c3e30e89 0x10d424a42038406 0x21c62ac887096b3 0x32fe28c8a190a8d) (w 0x260a675c1f911e1 0x25e41628abd02ea 0xdfc4e8497984a6 0x23441bb832c9307))) (q (q (w 0x10430d8b1899db 0x274444b4b198092 0x11bc1ec8b070642 0x1240208b19075e) (w 0x17dc2fa836087b3 0x9ee13d87449633 0x1d1208cc1190e89 0x8543a241118222)) (q (w 0x86610c8744842b 0x1d12137c26f0e89 0x1fac3a2421d843a 0x45608a87448fd7) (w 0x1d120ffc1ff0e89 0x9ac3a242018402 0x46e08d874484d7 0x1d1208fc11f0e89)))) (q (q (q (w 0x9f43a2427f84fe 0x236646c874484fb 0x1d12430c8610e89 0x22743a2426984d2) (w 0x5e00b8744913b 0x1d120c4c1890e89 0xabc3a2489b9136 0x26b64d68744855f)) (q (w 0x1d124c5c98b0e89 0x8cc3a24985930a 0x299653287448467 0x1d12556caad0e89) (w 0x2c243a2484f909e 0x212642487449613 0x1d12586cb0d0e89 0x2fcc3a24b6f96de))) (q (q (w 0x3296652874497e7 0x1d12495c92b0e89 0x28943a24b6d96da 0x1ae0358744944b) (w 0x1d12318c2090c61 0x1fec3a246958d2a 0x6b60d687448ff7 0x1d1241bc8370e89)) (q (w 0x18a43a246df8dbe 0x2ff65fe87448c53 0x1d125e3cbc70e89 0x1d743a24485890a) (w 0x5860b087448ebb 0x1d120c6c2090319 0x237c3a243cf879e 0x22e104808a91bf))))) (q (q (q (q (w 0x1d12104c2bd0e89 0x236c3a242bd8a1e 0x236e54a87448a1f 0x1d1254acbbb0e89) (w 0x311c3a2421b8436 0x211642287449777 0x1ee23a2c9370e89 0x1fb23dec7bd09ae)) (q (w 0x98c41d49378efe 0xb5e5e882d69077 0x2f4629b85850e55 0x311e0ab8c710655) (w 0x31c64558ba511a9 0x33825cbcc91172d 0x150c66b82371432 0x33bc4b089cb1966))) (q (q (w 0x2c3c2ef4ce18b1a 0x1f12587c5790bc6 0x1b823dec7bd01da 0x220a11cc42b0472) (w 0x29da441c3e70766 0x93c62d4a778af6 0xc345b1862298b7 0xb2c4e086208c47)) (q (w 0x13e4650881896c7 0x11e42258afe9033 0xecc1f489f695ff 0x111c0d8833a93ef) (w 0x2c4a0d8ca1308a6 0x12042ec44539796 0x32ca589c57b0b42 0x41412c815302f2)))) (q (q (q (w 0x26042b482149943 0x2afa4c0c5730bfa 0x2a5453a46018c02 0x8662b18218952b) (w 0x35b2620c16d1881 0xd4440d4cf7820a 0x1e22fbc47d0bee 0xd2c27e481b8032)) (q (w 0x77c07d82ce99f3 0x33f665f8b9083bf 0x190c41a8b5711dd 0x45c31448ef8132) (w 0x344e28a8b669a0b 0x61268ac27f042d 0x68c45041858aee 0x7042a381a3833e))) (q (q (w 0x28c401480aa9a33 0xa2c33b89170c82 0x59467c8cda8c83 0x12e40c7801c99f3) (w 0xffc061411d823a 0x26a0c7cb5b0fea 0x242c3c3409b8382 0x8c3a748bd917a)) (q (w 0xb1c05185a696b7 0x2bde57b810c9a3f 0x189258bc5f1162d 0x46410a4d27804a) (w 0xe041b5411984f6 0x5e4529864486d7 0x26a4162843d086a 0x95443f8abd01ca))))))) (q (q (q (q (q (q (w 0x255443441798b1a 0x1bcc46a861f151a 0x25560c084fd0dda 0x150a121c5710485) (w 0x94c0e6821302fa 0x150c0c082be94a7 0x8dc4aa4d29839a 0x2c5421d88ab16ee)) (q (w 0x29ba4aac58d0fda 0x22a2537c64514ce 0x5d441a48a986fe 0x34be1bf85409a5b) (w 0x2f2698c3f314e9 0x25c3214d3780b2 0x15d41f8897c9a73 0x32fc6128cfa92fb))) (q (q (w 0xdd41924d3b8a2a 0x32146074d3d85ba 0xcb400580b90c42 0x235416e83751646) (w 0x29b445582ff0302 0x1634235843b162a 0x153c3588812990b 0x19ce53185cf0ce6)) (q (w 0x204e50c819519f5 0xf926a0c51b1395 0x22826a1c5830776 0x2ec44774d45804e) (w 0x2bda477c25503ee 0x15442c7897311f6 0x23ee04c8255162a 0x23ec57bc5531761)))) (q (q (q (w 0x326a47dc255162a 0x276450480250132 0x326e1bf82dd1a7a 0x946a3cd0b0d79) (w 0x27ac4ec8439064a 0x108427d4d4f86fe 0x3e41b144fb8e9e 0x1a741b1c5ff08aa)) (q (w 0xd8e1b183e716b6 0x13ee39380d309f5 0xd8c39a8aed0e79 0x34c4ce44fb89f6) (w 0x1d5a069c36309f6 0xd8c3a644fb8ef2 0x34e31780d3012e 0x1d3c01185310ead))) (q (q (w 0xd8e3a680d30ae6 0x309c1f38bf9119d 0x21242ae856706c6 0x15cc2ff874d08aa) (w 0x15cc10b436381a6 0x2d8c33d44558406 0x157407c86ca8a63 0x34c22e88490ace)) (q (w 0x34e317847b0bfe 0x34e069842106c5 0xd8e14482850a61 0x2282210c2fb17c5) (w 0x23a2ffc29112ee 0x16142af42238446 0xa34619455f8292 0x2d4c4c38cef199a))))) (q (q (q (q (w 0x18be2c688c10a2a 0x126e35e86c50935 0x1d0a34ecb4d07b9 0x6b43a144db89b6) (w 0x1b161e18a36835b 0x33ec685802b0989 0x28dc2d786770a9e 0x2c69344c584aa)) (q (w 0x682365c32d064a 0x1df45b04849916a 0x2a643c248b58522 0x1f0407687cc919f) (w 0x1e1401d87868f9b 0x2a661f984a292ef 0x1d0a5a6c02913cd 0xe0c6994117822e))) (q (q (w 0x26fe4df854c8707 0x5a5b0c3ed1671 0xfcc0638b6384e2 0x31e3a7875101fe) (w 0x225fcc5fd1309 0x31e13880c7108a 0x2dea119c8df0465 0xd7450e48459816)) (q (w 0xcba1aec573133e 0x1e22197c35906a6 0x15b410b435391be 0xb3c0818bd686b3) (w 0x16c3a18271043a 0x8524cfc0bd006e 0x17541584a1d8206 0x5842b7803307ca)))) (q (q (q (w 0x5c40888485194a 0x16c41d82d904c6 0x7d43fb4033843e 0xcc3a1812b0452) (w 0x152c3e840338506 0x134c0dd81d31652 0x1c7401b802d02b2 0x34dc05e83590206)) (q (w 0x1f3c18a857f0dbe 0x1f3c26d899f0066 0x134a016c99f0066 0xce2bf831506b2) (w 0xdc02d8a810e85 0xbe4518811682c3 0x74e0818161006a 0x8a4131c1f50429))) (q (q (w 0x74c09d87430256 0x6d40d480330f9e 0xa0c0168887036e 0x20544cf8353133e) (w 0xb6138874f018e 0x302019cc830ea5 0x4ee07f80c787e6 0x1d32016c74f005a)) (q (w 0x80c3fb41a98876 0x85a0dacb630012 0x119c41b83e50ade 0x6a443f89df0496) (w 0x74e2b18d08836f 0xe0424987f708ce 0x1f043d987250876 0x6d402c802f036e)))))) (q (q (q (q (q (w 0x3c40dd80c107da 0x6d608d82a080b3 0x3c413882cf043a 0x2ce202cc1bb00b2) (w 0x1d3c02c81b787ea 0x40c54d4059805a 0x16401b874302b2 0xac61378bba80b3)) (q (w 0x1643a783f50779 0xef65b0874c86a7 0x1262242c8f30e41 0x2f406f80fb089a) (w 0x2f21dec3bd0876 0xef2226c48501f6 0xb43a7805906a6 0x374285807880b3))) (q (q (w 0x119c24984310b82 0x2405e802f07ca 0x15bc08f811b090a 0x2ff44c28bf9079e) (w 0x3c45e38d150c52 0x1d64016874f0ae6 0x27540b8402f80b2 0x5c1588019059e)) (q (w 0x34dc100800913ba 0xbc07d8d150c52 0x1643ac84550ae6 0x2f200bc74f036e) (w 0x44415082cf02be 0x6613880f11536 0x5a017c4850931 0x139400b40198032)))) (q (q (q (w 0x3c45848b6e80b3 0x10c4244860904e2 0x1fac5e7800880f3 0x1e208fc4550ae6) (w 0xba03cc5851a0a 0x1e4017c0df01f6 0xb6208fc11f09d6 0x92c189402f805e)) (q (w 0x182403c883b005e 0x47c3ac85850912 0x5c00c805909d6 0x216a00bc757005a) (w 0x1fdc16c82d30402 0xb60788a9b0033 0x5c017c3f71671 0x15a410b40178e9e))) (q (q (w 0x5c44c682d080b3 0x17bc03cc11b0542 0x20dc10b82010eae 0x1e208fc21d00b2) (w 0x87402c88370be6 0x1d2a03cc2170402 0x277440d415f831e 0x241c16780d50fde)) (q (w 0xac643d85d5066a 0x178c150818b1881 0x5c1e880f10562 0x8745128059106e) (w 0x16610b82030402 0xdc0b08c930e3d 0x63c18b8747006a 0x143c081874307a2))))) (q (q (q (q (w 0x7f401d87550e9a 0x14bc0d981b90a66 0x5c10e817103be 0x47c10b81ff0402) (w 0x87408d805900f2 0x1d0a01ac21d036a 0x161c060405989d2 0xb407880350c12)) (q (w 0x3b41ca874c805b 0x1d5a016c017005a 0x47e00b8079959e 0x47a0b0cb310059) (w 0xb40b083fd080e 0x1d441e88c74805b 0x80454982cf0506 0x1d6401a82170eb6))) (q (q (w 0x3c400b802d17f2 0x3fc3038018802f 0x5e10e802d002e 0x5a00cc4e30f51) (w 0x16c3a1401784e2 0x31f414182d6805b 0x3c40c287830256 0x1d0c29b85ef002e)) (q (w 0x139c276877909d2 0x17bc3828afc806b 0xa6c05388a680b7 0x119c23480f100b6) (w 0x17141d587e911ba 0x300421d80350ef2 0x101c4218746806b 0x139c49a87a880b7)))) (q (q (q (w 0x256c3e8871d0376 0x1e243eb87610e12 0x135c078805b0f9e 0xf445f5411f806a) (w 0x58465d87dc82c3 0x10ec01a83ab09ae 0x1d1c3b086ea82c3 0x135c0b084bf08da)) (q (w 0x47c01a83ab0162 0x1eac5e487b282c3 0xd426b816109da 0x30208fc4e7023e) (w 0xdfc3d581618812 0x10ec5e4891109ae 0x5845f587b2830b 0xf441598185104a))) (q (q (w 0xd408f80f10756 0x2fbc3ec416189ae 0x135c0b084ed0fc6 0x47c30180350756) (w 0x1d6a08fc11f0c0a 0x135c3a980351792 0x13b4111875a82c3 0x1d4408f803502c2)) (q (w 0xbc3a740359666 0x261c3a9402f806a 0x1d3c5858758806b 0xbe3a6802f011e) (w 0x2ce208fc9b50e8d 0x1e0a017c02f0802 0xf546014161831e 0x185468c86a5067e)))))))) (q (q (q (q (q (q (q (w 0xebc0538109175a 0x33b435c418584a2 0x28cc405867b0092 0xebc68d8251030a) (w 0x7dc22c80a70aa2 0x156c2c786b8830b 0x4ac19686c106ee 0x34040248a570026)) (q (w 0x330433b867b0cfa 0x62e0fb84591466 0x19f20dac23714c5 0xb041628287038e) (w 0x6420dcc8f91922 0xfcc58c41df83d6 0x80627b8a0483fb 0x3514101c0111015))) (q (q (w 0x85c13d89ac8447 0x15f4104427b83fe 0x1e603c874e8563 0x1e216bcb9f0ea1) (w 0x15c06083f307fa 0x24843a8405781be 0xc4e2bb806a80f3 0x56218bc0570ea1)) (q (w 0x1d3c3a188e10572 0x1c6a19ac03700ca 0xcd438f871915ce 0x21843ac80bd01ce) (w 0x37c06083ff07da 0x1fec44e81030eb6 0xc5c13d81ff155a 0x2e9c2c182ae862f)))) (q (q (q (w 0x37c18b80790626 0x15e02b82b304f6 0x19ea18bc8610eb1 0xacc157433590da) (w 0x11bc63042af84f6 0xd2c3b98c60867f 0xd4e43f8cb305f6 0x20dc1fc824b0e96)) (q (w 0xec3a684570792 0x16042c187530e9e 0x1d6c18b82af0ac2 0x15c16b848904f6) (w 0x1d5c13d831280af 0x14e44e5405780ae 0x205c21882b71156 0x9ee06f8373094a))) (q (q (w 0x145427386f90e95 0x35e19b80d6855f 0x1d0a189cb1d16b1 0x5c393433789de) (w 0xf3e62587bc877b 0x266a19cc57b0671 0x15e444843d58be2 0x10262038c2e87ff)) (q (w 0x18da22ac4831541 0xfcc2fb44bf80be 0x13a626b8b4289a7 0xc62276c0f50e11) (w 0xeec003431983fe 0x13be2f88c08800f 0x188a287c57715a9 0x5c54a453387ea))))) (q (q (q (q (w 0x158e26b8a588a97 0x12a22bbc2550eb9 0x66440944a981ee 0x170626b8b0e8b0f) (w 0x13422fbc519123d 0x16344d444d18af2 0x180e0778ad68af3 0x1d0a0f2c1e50e85)) (q (w 0x4443a141e783ce 0x7760ee87428223 0x1d0a0f6c1ed0e85 0x13c43a141ef83de) (w 0x1396272874289e3 0x1d0a275c4eb0e85 0x56c3a144df89be 0x196032874282b7))) (q (q (w 0x1d0a034c0690e85 0x4543a1406180c2 0x5760ae8742822b 0x1d0a09cc1390e85) (w 0x44c3a1413f827e 0x4f609e87428227 0x13ca0a3c149028d 0xec22941498292)) (q (w 0x13ce29b872a88a7 0x19022afc5370abd 0x33dc659460583f6 0x63c3ca462384b2) (w 0x7bc38346378f26 0xe0419546eb8be6 0x1c260ff82168e0b 0x2ba238dc13f0455)))) (q (q (q (w 0x31ac0ab4721963a 0x184522472b9ac6 0x356c2b484d08e87 0x462268cc5f1702) (w 0x32fc32241198ad2 0x1d762c6843d0916 0x135c39c802f0f35 0x1ef621d886e8ec3)) (q (w 0x1a43f5c3f50185 0xb40ae885e80d3 0x179c42e415d80c2 0x142e28584488fdf) (w 0x2bd23fbc13f12f5 0x13dc65e47fb8126 0x1b6433f844103ae 0x322a36cc67d0c3e))) (q (q (w 0x9441e486770752 0x2ee41ec84da9027 0x13dc29c841d065a 0x1d4c4098cb310fe) (w 0x114c16d85ff0a2a 0xff441384570efa 0x1d543a6874b0b1a 0x7dc244803b0eb2)) (q (w 0x3fc1fe80c08bff 0x205e61b84b89027 0x206e4e58aa70ea9 0x318436683af0ab5) (w 0x336c43f84f710d6 0x1fb4482825103f2 0x20962c6891b160e 0x1d643fd83d707a5)))))) (q (q (q (q (q (w 0x11bc3a587270c5a 0x14402686d8906f 0x33b42d58cdb157a 0x246c3fd84f716ee) (w 0x19da36ccb070b1a 0x20ee48d827784ee 0x336c412853918b9 0x294051883b148e)) (q (w 0x25c44b08b070db2 0x1d643a5858d106e 0x1b6601d862d0e4e 0xf440c68023079d) (w 0xa0c2b68966831b 0x160409f822b0462 0xff440a80c08b03 0x21fc3bd8abc902b))) (q (q (w 0x163440a874904aa 0x18b43ac874d0ea2 0x17142c0846f182e 0xbf45c4477b87a2) (w 0x13dc2e383d902ae 0x15e4560828703a2 0x163412a8add157a 0xf6631687590e92)) (q (w 0x13cc30484ed0e1d 0x14dc2e285851026 0x1dec1ec862d0e9a 0x10d45ee43d9843e) (w 0x17fc3a8846d1976 0x14dc31687590e8e 0xec36c83d90db2 0x206a1ecc7530e96)))) (q (q (q (w 0x1d2c17d84cb134a 0x12ec29b862d0eb2 0x1d1a265c3d90a2a 0x1454316875908a6) (w 0x33021ecc4cb07b2 0x94c67244538a7a 0xbc642b82f08997 0xbc455c844f019d)) (q (w 0x8d41ee40cf93ee 0x208c186856f0ad6 0x21e43db42358af6 0x143c00442f1812e) (w 0x285a1dbc56f076e 0x27d42898557147e 0x1782227c12b12b2 0x4f45c044ed85ea))) (q (q (w 0x119c0908c7e827b 0x83628a8d5d041a 0x143e5708a610ff1 0x32b229ecca71739) (w 0x45410e436986d2 0x22741db84b4822b 0x171e2318a128af3 0x5c22bcc92b0af1)) (q (w 0xaa4102822b0272 0x193c4e5422b8dce 0x22722f0c2fb05be 0x81c6ad45ff822e) (w 0x6160c2818a8c9f 0x62e4e88c1b0a81 0x331236cc4d50f9d 0x1dee0e38a710296))))) (q (q (q (q (w 0x279236cc12b0db1 0x15de02b81ff0aee 0x21d23fcc28d1a81 0x4e418c481583de) (w 0x176a18cc26f11d2 0x1db42dd889b06a2 0x2df21a8c59b0a0a 0x201a282c95d08a2)) (q (w 0xda462c45bb87da 0x2ec3a18009129a 0x16f205dc02d00c2 0x4ac47243698ae6) (w 0x176e0e78c828b7b 0x34c3ca4743809e 0x129e1c884a69037 0xcec54e85270299))) (q (q (w 0x11f41d0845b0896 0xce4269833a829b 0x1772269c1fd0743 0x140a411cb1717aa) (w 0x1ffc60f45038722 0x16f417c85130fff 0xcea412c47d17c6 0xff407f896d14d6)) (q (w 0x111c23c84a4906f 0x242cc8c1e888f 0xc6618c81ac88f3 0x6ec04683550111) (w 0x22628983710a8e 0x15ec3a3815d0179 0x175409084c8811b 0x15ac255822f10e6)))) (q (q (q (w 0x220aec57b0ada 0x2e1a016c02d00c2 0x37c24284990502 0x18442cd80ef0a1a) (w 0x268a030c22b0b0a 0x1c740c886fb02b6 0x1e643e880ef0502 0x44c25c801b00c2)) (q (w 0x8ac2c286110a1a 0x2343a9815d01be 0x1614308899d0e8e 0x23608888d880c3) (w 0x1d32088c6211041 0x18603081138c56 0x2320adc7750889 0x226c0d6408d84fa))) (q (q (w 0x234154822d0272 0x1d1c2be806103fe 0x11d2030c5850c22 0x230c41084990dba) (w 0xf442e2875506fe 0x15ec0b582e30506 0xd9c19d408d8e96 0x144403281e700e2)) (q (w 0x5b40b580df00f2 0x1d1c1158749011a 0x26743a880610672 0x1d6421d88fa80c3) (w 0x1843a4874d0e96 0xac43a340618ea2 0xcca030c11300c2 0x1842ff407186be))))))) (q (q (q (q (q (q (w 0x105c13340618e8e 0x2c8c1bf88c30932 0x1d54046c1f71566 0x353a089c74b0ea6) (w 0xa0c15c81a10786 0x1d543a5837f1a72 0x166c2bd83d10226 0xf0c36541138e9a)) (q (w 0x5760bb8d068273 0x44e03081130e91 0x2c43ac843b11dd 0x44c3a4874d07a2) (w 0x302089c75100c2 0x1f1c3d3808d01be 0x23629a803b0f8a 0xe0c1a48b970589))) (q (q (w 0x14c07381d506d6 0x1eec3da8ab306fe 0x2c404687a50f72 0x102c3a8853503ee) (w 0x23603085850226 0x230c24c84171239 0x44e1bf803b1646 0x10c40c8c27f0891)) (q (w 0xae42a481a109ea 0x166c2bd85850506 0x45400441e786fe 0x1c3c13f8bc71a6e) (w 0x17145df811301be 0x4563aa87590b36 0x22408b88db0bb1 0x119c06f870f00ca)))) (q (q (q (w 0x15ec1bf88a90932 0x18443aa843b0692 0x1d3c2c281150b4a 0x2343a6874b0076) (w 0x44a044c7510e92 0x1d5404482d70b8a 0x1dd448e408d8e96 0x17141e883dd05f2)) (q (w 0x394461841708ce 0x1ed417d815a822b 0x3944618417022a 0x10f4052891c822b) (w 0x3944618417022a 0x1ccc3dc87bb13a6 0x1842e2808d0f4a 0x1d242c280890826))) (q (q (w 0x1c8424a40618ea2 0x182044c2550876 0x15c396406189ca 0x1064691408d81ca) (w 0x56e2a78a3a822b 0x1d62116c2dd11a5 0xfcc43342678472 0x2b0c13ecae5005a)) (q (w 0xd94252428180c2 0x17a420186e108ba 0xa0431542b188fa 0xa5650582948503) (w 0x32ba171c0970e61 0x213a1aac4c509ee 0x1d641afc5e90b36 0x1821b2c28100c2))))) (q (q (q (q (w 0x17fc3a3406184fa 0xcb4170800284fb 0x14fc06680b70c9a 0x164469a81fb0482) (w 0x3dc38743679a4a 0x34940388c6286e3 0x1c9c13e82850fe2 0xd9c29d813080e3)) (q (w 0x339c3f88a6f1a6a 0x1d4c15f81c30582 0x1d54393827d00e2 0xc742d483c480e3) (w 0x2dcc2a385430aaa 0xad453985171a06 0x9f61278257056e 0x6b612581ad0e8d))) (q (q (w 0x2cc07580a10669 0x1d540d68257049e 0xa04030872700e2 0x1d2c3a48ac306ca) (w 0xab2030c4e50e9a 0x2c4c21785290492 0x11f42f883b90896 0x149c46440718af6)) (q (w 0x2b8a0d6c33b0862 0x9e4078824983ca 0x1d6403085eb0e0e 0x193c01680bc8503) (w 0x351a156c74701e2 0x56c58a42b79a4a 0x774424415b856e 0x77616781bb03ca)))) (q (q (q (w 0x92c0ee82830c85 0xf4421d837f02b6 0x1d443aa87f10af6 0xab400b80b101e2) (w 0x184140874b0ea6 0xa062bd831883bb 0x17ac2cd892f17c9 0x104c0308acb0eb2)) (q (w 0xa02156c58503ba 0x77403087470c56 0x283c0d181308503 0x56c04c8d391072) (w 0x10ec5d8873b0fe2 0xb8c318809703ee 0x229c31c821682b7 0xcac17c82ff0e06))) (q (q (w 0x22cc23380b913b2 0x1d5421d837f1152 0x56c3a587510e4e 0x104c1e882b30b8a) (w 0xab414087530b0a 0x1d620adc06103ba 0x13940ad41dd8a0a 0x9c412482d882b7)) (q (w 0x2fa210bc5f501f2 0x92c13785af0542 0x134c31582168493 0x1394030815b0bea) (w 0x2c4ec40618e9a 0x184561400b8026 0xcbc22440618e9a 0x7560ea8b2a82b7)))))) (q (q (q (q (q (w 0x170c24085070305 0x179c4ae84510676 0x1820c1c7ef0ee2 0x17c40a6406189d6) (w 0xa140e68ab4829b 0x24c0758c771782 0x2e1466441cd81ca 0x2fb41d386a90c8a)) (q (w 0x10ec51b80eb1402 0x9be23e854a842f 0x166c497833917c9 0xce408042818bd6) (w 0x16ca080c5eb125e 0x10ec5d18d25139e 0x7b60f6868a855b 0x182080c5730201))) (q (q (w 0xdfc4bf406189b6 0x11443e942b78016 0x1d1a171c5eb07fe 0x2c7c1994319835e) (w 0x26743ac431d86fa 0x88c5ab8634866b 0x19f219cc011013a 0x25e40e1866708a6)) (q (w 0x9540728bc1058e 0x24a463388c28387 0xaac14f8b8a86cb 0x4cc0e9416b82d6) (w 0x2702099c84d142e 0x26c41441d3825a 0x9340e8837f03a6 0xa0c66a84cb0ea6)))) (q (q (q (w 0x313c289859b0bc6 0x74c6a3429f83a2 0x124c3a984330872 0x7441bf829f08ce) (w 0x1d443aa874b0af6 0x311400e429f80c2 0x5bc17680750496 0x211c3fa82c508ca)) (q (w 0xf744d58a9d0612 0x166c03085b518b2 0x16d403c83f51596 0x10cc4f48340803b) (w 0x279424a8253049a 0x248203ac1d10b4a 0xcec19e807505d6 0x2b2c00e84670906))) (q (q (w 0xa7c1fa80610e8e 0x5ac099401d8ea6 0x1d5400e862a80eb 0xe1c0d0401d8ea2) (w 0x4ce0e8837f03a6 0x76076801d0e9d 0x1c9c06f8c651241 0x2263ac80970112)) (q (w 0x29ca0b7c5850292 0xec4a787c51a06 0x68401d87c68343 0x16bc082854f0b22) (w 0x1d6421d825512e6 0x7403085c502de 0xa0c099401d8ea2 0x166c3a9874b18fa))))) (q (q (w 0x280c39341338af6 0x42401b86770fd6 0x24e46418285020a 0x7dc3a98ab318fa) (w 0x5be03081d1003a 0x2674030801d0266 0x522099c7510eaa 0x5be030858502de)) (w 0xa0c17c8bc30bb9 0x6862bd8c7d17c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,26910703620),(3,69521425950597087592112275),(5,62128917127173),(11,12953264180),(12,132506184319048),(13,116561655931021),(14,42374010713469195588848412615493730357),(17,139102516093015),(22,84122438541352),(23,16711688345),(24,13825794191),(25,1035858154086539272),(26,1035897741673111646),(29,8120885333),(34,3800421132488487018521),(37,2324505951910792208401),(41,255041945181172799619350069264),(42,118757523587081),(43,100609676443681),(44,2039848),(45,1153058408905252918),(48,140201960611880),(50,84122371432488),(52,118210990121000),(53,139654487007284),(55,7121222419309793493125),(56,631422266118196961304408219830),(58,631424986754742959877073125559),(60,123154966519841),(61,3221561351),(62,62871743399174749788635270),(65,563000536124137532),(66,4021678473083544305710),(67,38388006895683750760710169),(68,76170259640950190233886773),(69,1134990677303271477),(70,5608247083309310836769),(71,8322211925),(72,118209782169747),(77,508963388110790697),(84,69827377356839),(93,569517405213601089508321861672),(99,123709487841433),(103,9408825884671951413449),(105,16980385985),(107,1139523416405196940),(108,138544975421525),(112,508942496047505425),(117,508942495712141344),(118,16979255381),(126,1153054008711504025),(128,77078356133924275756736564),(136,34154552760095172529799172),(137,38085627938886746626400288),(138,53882311630898),(139,11073388584),(140,138000320208948),(141,11611185204),(142,1017921279536201861),(143,1121520016569147446),(152,495452588758982663),(153,42374274409554657678132656499176513589),(154,314473343748102608295335100441),(155,3320756242025986326544),(156,1842023380590133321),(157,123709488111769),(158,1148524020133584936),(159,127005875298344),(161,77380661375799829842084023),(163,1035923583015108649),(164,1117024664419893289),(165,1819489987813892140),(166,1148550411231879369),(167,88859848194340626935234600),(168,16643711061),(173,2821381867603493076417625034286679578874708104),(174,62127776178221),(175,14295441480),(176,959366786456289334),(180,220455974060076),(181,1148555358832615599),(183,347127895764739651173898030434488603385909),(188,4686035998006323879961),(191,1974374),(193,1148557009375387831),(194,20771479561851480124220328282301956120),(195,4649079440771954163756),(196,11946795060),(197,2555893129226071178730420241285161),(198,9334737114967692730421),(199,14295834777),(200,626472622134718654160500686900),(206,30239925592079),(208,633902377326437832633704947753),(209,61026586763311),(211,11053754754097656404162726119832296047181140639748),(212,116556621946973),(213,4501464970630649184306),(214,348491517859476147480728315835282764464253),(215,15503646772),(216,123709488275657),(218,69826370838587),(219,118210990448793),(220,15090008645184774283296),(225,309519165554809381203885752345),(226,10805780496),(228,314470925342871899043340263428),(230,34155733365230538657800217),(233,463910897015136263),(234,508967237542486033),(238,140203907539068),(239,72846488364282292471103628),(240,139104395731121),(241,9445818456959444811921),(242,106114751766568),(243,190836766440957332454400034352565059112090335141330977),(244,69822587381744582301843601),(246,869299194304798760),(247,132504104607784),(248,9445818439365111021713),(249,123709756711065),(254,9408852905719422787737),(255,12282388532),(256,4686036006804967260237),(257,46181971591174),(260,135252816617524),(261,1148557009912258713),(262,7969961814376248647783),(266,103366039732276),(267,309519165554800377853727137824),(268,16577232948),(269,103365100068916),(270,12617809972),(272,869299194304921649),(273,3099332257800228479000),(277,140200014872616),(278,277331515164784973462880239660),(279,15235268791),(281,118210453495860),(282,631419243471588509309004464281),(284,140204712927447),(285,1148557009912299708),(286,609136020865042665327647940745),(287,9187491980684071469249),(289,1148557009912316124),(290,1153060607593480405),(292,5192928282311992302437756488613940),(303,4575067281746565644332),(305,103365099290675),(306,12953559214),(307,140202833797244),(308,12685000756),(309,139100906020916),(310,1139547610023141430),(311,77077323008161508479934516),(312,12953559092),(313,76775866352538295910121670),(315,2140061028622279057414),(317,5192853998652575074272923622055969),(318,20937876514618463311664264476055019574),(319,16980090932),(320,9408979020254428192961),(330,38083524784860919811653676),(331,1432213955031851062),(333,106115690905654),(334,121502545084448),(336,140200686117036),(340,140200551833772),(342,37783101264013717999681540),(343,75260318252968777603358761),(344,77078356133924276428005536),(347,34155917976793609648005126),(350,1017926228882333748),(355,15053106176229332672544),(356,216195324652363781),(357,2140070034721820958724),(358,563001082322665476),(363,123155503390753),(367,314474553005990649944881946668),(369,1148557008704299201),(372,118761551667401),(373,139101979877521),(376,8265109729449125257241),(379,216057591832582),(384,4169401049959085973511),(386,132504036884544),(389,572025878663061551),(393,563003285842657312),(395,12281937972),(396,15502590004),(398,29319771922438527444525073),(403,807167736395668421063154401286),(407,8744729581171271843976),(409,27381153868),(410,14363033724),(411,16174882856),(412,25389840536363914427146264),(415,38386936975519726260879436),(420,436899746289295377),(422,1639371844329447468),(423,562985690569449504),(424,77380661434359820882386996),(425,314474552710811219568875872316),(426,1393950400650832969098293923421677650224463916),(428,15235252276),(429,9408911456361728368806),(430,1148557006959288372),(431,140204712927284),(432,9445881502405955821775),(433,180758893104771735517502185476),(434,119688268336826805729697824),(436,9445872513899807907892),(437,436900845800923153),(438,9445881522749001294017),(440,15100813328),(444,1837518131426828305),(452,68726725247027),(453,218256749535257),(454,864774697043623989),(455,178676478189572),(457,68010194893611054184792209),(458,16980287540),(459,123709689569481),(462,77379554490089513793355921),(464,5192928280498898865050479243042969),(466,990910679573143686),(472,1751949738842423379),(474,14698610901),(475,75263602223833240040579204),(478,12952436760),(483,1121517267924459716),(485,1040450275608535172),(486,9076653868811560231047),(487,1139537163924963430),(489,572025877320769606),(490,9408924968811891384480),(492,7379269653164534194229),(494,122060287959238),(496,218257957265417),(497,136901949841460),(514,10201260087),(516,1148554810687758489),(518,900819986871287833),(519,563017027993190445),(525,802222928558244474498941788230),(526,432396697156026395),(527,1801492083522568275),(528,633902377325933420680554405929),(532,121508518387858),(533,1148557008301646014),(545,9445881521098123124919),(546,558497487125119052),(547,77380661308244186030014624),(548,626472622134718654160500687036),(550,72542928743786084152647761),(551,631424986090592553798444965929),(552,16980353230),(554,9408879927867479810249),(556,562979093835259945),(559,77078356160951921304854741),(569,633902378359595187678180262087),(572,42374132395544696949446846597471289476),(578,1080973871396167761),(589,277327586340388210100356562960),(590,1148557008704118973),(593,9445746397715736674457),(595,77380144799411771631329433),(596,9445881507354093748369),(598,26106183779),(600,1153060607123562689),(602,118761551708325),(603,609133602644441458771784704025),(607,882795697186939013),(616,77077544396111991430168759),(621,1892392),(622,436889300593090577),(623,15503794216),(626,1974312),(628,77380661420850671200747726),(629,1646632),(630,118211795427461),(631,9408924968811555643564),(632,16711753768),(633,1116954834894135313),(637,983142),(639,4575283464424686731308),(641,77380661380305078199910573),(642,140204713058519),(645,626472622134664608764942352572),(647,7969961783588983463998),(654,9445881521099398504638),(664,180756777189407978440190402564),(665,8523364150336397279385),(666,963886881375723584),(670,4381532826992848619902537696616486),(674,132501352529944),(687,4464621016580968751121),(689,631425591586592153365460287678),(697,139101174472756),(699,6752071343057886674985),(700,9187451443337139265588),(704,8523219990610918957096),(707,69825900978223),(715,572010484829167641),(716,9076694405056833142919),(723,224853684854790),(728,391853304319385607),(731,563001636575420442),(732,463922444504735795),(733,9408839394920943468697),(734,495452588020785193),(736,631421964366411451708906930366),(739,139102651064521),(745,240189082819691435953056456774),(747,9408708775686329204896),(749,3800322043399268081672),(751,1153061708313116862),(752,38388006922701498959192108),(763,38388006967750691788636218),(765,4685981960860659458085),(767,12281348136),(768,1121528813467656345),(769,118757524652177),(770,172882053839338139600781396634314574471192),(777,40136872099845),(778,26105397252),(779,26373832708),(780,29688424611844),(781,26642268164),(782,633899656173320000190058741935),(783,213858904293420),(784,27179139076),(785,4686035973815725793288),(786,27447574532),(787,2039880),(788,16979886132),(789,10201243701),(790,16979533911),(791,4686036006804967317569),(792,1008889885857849397),(793,140754468700334),(795,864775246732394560),(797,378326560639590424),(798,3350805),(800,172882053839338139600892095113155341262872),(801,3173222820734921252888),(802,405365751797891116),(803,3350807),(804,2875675),(807,140200686051475),(812,3318049),(813,391859350760783876),(815,123152819339360),(816,3252517),(817,106113677393944),(819,3350821),(821,3252519),(822,554003234219024457),(823,4612194978517299568672),(824,1824026575072108634),(825,314470019238942620465383194668),(826,26106085452),(827,217707194990636),(828,26374520908),(829,222105241501740),(830,224854020571180),(834,3285297),(836,3350833),(840,4575080794195117850668),(842,140200686051380),(843,3187007),(846,68010268689595098570760352),(848,1837537373954220108),(849,127006345191596),(851,3219781),(852,3252549),(853,3318085),(855,3187015),(857,3252551),(858,3318087),(860,27179827276),(861,563017029805154349),(862,26575847500),(863,26643054691),(864,27381252195),(865,26374619235),(866,562996687296536635),(867,8321941556),(868,572019281995743270),(869,224855497187396),(870,27112816739),(871,508960090515578897),(873,9445746393866841956512),(874,15100813376),(875,3318109),(876,8892339502624784326695),(877,140202699579596),(879,11678285876),(881,90712930852872),(882,3285359),(883,140200014921900),(884,139100905013300),(885,1148550409083887656),(887,1787976885721423876),(892,4169459609948582846505),(894,9408924968811891458255),(898,436889300727111688),(900,12617965620),(901,1139543209829392544),(904,1139528367697477686),(905,222855504012178968679329153063),(909,127006345191464),(916,1117010369560707136),(917,3099300730953233932296),(922,1139528367697231896),(929,3800358077694784905233),(930,9445881489757880590388),(942,2576175538829316989266697464004652),(943,4685981958111478079561),(944,136896043286552),(945,562985691710398512),(946,572013783632502857),(947,1892472),(948,562985691240636452),(949,4685756755037546512428),(950,1153061709319610556),(951,123709353566344),(953,51133398310982),(954,51132458672198),(955,1974392),(956,2039910),(957,14905261975772955222054),(958,572025875844210733),(959,432397797070389324),(983,14905541230836763238432),(990,4612172460519162650677),(996,1121515609998917656),(998,1144053407936053374),(1012,463922444504809545),(1014,69827377741886),(1017,140204713058492),(1018,110511187443849),(1019,9408879915220948369448),(1020,572025879065534511),(1021,405371800319860761),(1022,572024230469492798),(1023,77380661366794280324751558),(1024,8302034751047589240992),(1025,1153060609606721729),(1026,66498853138067005710278681),(1027,1148539965267435730),(1028,1148557009912430812),(1029,46181099028484),(1030,1157562001888608320),(1031,279807697290302658488111005712),(1032,69826370822199),(1033,123709353894041),(1034,9445872508949119574056),(1035,1062970472634286244),(1036,309519165997400627436425879556),(1037,1139534415010627648),(1038,977365238222078024),(1039,7933005266489204342919),(1041,633902378211998708843492769982),(1042,633902377437118297076432035881),(1043,123709353918617),(1045,140754468946125),(1046,999917878962102407),(1047,140202833797333),(1048,15101255893),(1049,10805780544),(1050,32989040255012),(1051,633902378027459203914215727257),(1052,47280610656260),(1054,15053052124237241294896),(1055,4686036006802416959543),(1056,1153060609002799292),(1058,309521886191296838477745078316),(1061,120960709206169),(1062,140200484724914),(1064,3800290512154562715652),(1065,105007722922016),(1066,139102718173394),(1067,14832804046),(1068,224853751955462),(1069,105015844151461),(1073,38083524784862568944549892),(1074,10805780576),(1076,69825498669118),(1078,222656809082886),(1080,563017029201076269),(1083,119861063303365),(1084,14430150857),(1086,508942496181854240),(1087,69827377725500),(1088,571992890495336480),(1089,8302025744948517314766),(1090,571992890495352870),(1092,1134976931260276789),(1093,38388006963242141405921340),(1094,4132570628150711124014),(1095,38387195238940657437827113),(1097,900803498021822473),(1098,405365751462174726),(1099,261234070107766788),(1100,405370151052550148),(1102,12282265652),(1103,572010484829143110),(1104,34088551882790),(1105,16980091054),(1106,1819489987679658030),(1107,405370700607037446),(1108,4612194978517903646793),(1109,69827377856604),(1110,571992890495377446),(1111,563009333156831302),(1112,1153054008711504032),(1113,508960090381426720),(1114,14905541237433698803765),(1115,508942494772543496),(1116,508960089106333704),(1117,4169401049959085973529),(1118,14362787865),(1119,7342313101425507639321),(1120,563017031214440493),(1121,508960090515644448),(1122,4169401060405856100425),(1123,9445602263832203878449),(1124,42540468488705584999568901700238418012),(1125,138001393885276),(1126,4132561602807366795308),(1127,9298113876332685008950),(1128,68727664648261),(1129,4132561606655657492524),(1130,504463087689629740),(1131,224855832338438),(1134,50583374045252),(1135,106115691372596),(1136,572025878663061566),(1137,508960089106333764),(1139,328801260268757017),(1141,68725651431484),(1142,563000536661000252),(1144,2213848007116140642310),(1146,990895282383364229),(1147,1139548159443697837),(1148,571992889958408224),(1150,213858702794756),(1151,4685936901221664596009),(1152,122606351818844),(1153,141304224686144),(1154,2361467000100808409132),(1155,122608030015634),(1156,835656),(1157,14361747481),(1158,38387896282777701094793260),(1159,572010484829126688),(1161,120960776315013),(1162,1013430876733325513),(1163,4132570628148563394604),(1164,999917329071923353),(1165,563017031214342189),(1166,567505785891504204),(1167,4612194985114704756782),(1168,79171347292193),(1169,436884902009708561),(1170,9372080965826292457557),(1171,508960090515800137),(1172,563003284903239712),(1174,9445746397715198877729),(1175,1148557007630491841),(1176,118761685950597),(1177,328789163828887577),(1179,38388006891177951707627582),(1180,4169428067157797052452),(1181,508946894765039624),(1182,572024230469492830),(1183,136904298897532),(1184,106115691372716),(1185,77077544414117043620905126),(1186,6752080344761731047497),(1187,8523409190731657134287),(1188,1148550411634352305),(1189,1040455223679312073),(1191,4612194960923569856553),(1192,3800358072196287201305),(1193,1153045212618424494),(1194,4686036006254808907861),(1195,463922444504735782),(1196,495452588557656105),(1197,1153027619761291424),(1198,1148557009375387855),(1199,609131486839271778476485845017),(1200,69827377872990),(1201,77380661380305078804144288),(1202,972888031169290386),(1204,4990044759106894406187790411268144),(1205,118761551593565),(1206,77380144799408472895103136),(1207,968384431541919879),(1208,4685981958111276752969),(1209,563000534983155748),(1210,609136020532996765652469678233),(1211,963886880704634934),(1214,136904298946775),(1216,1139543209829236788),(1217,4612194978516494032937),(1219,572025879736934494),(1220,75264524615086170844102863),(1221,15235055668),(1223,215421214094081921521199423492),(1224,136903493157017),(1225,9445818439364641030196),(1226,138004548583588),(1227,563003285440143392),(1228,495452589698654246),(1230,16980295892),(1232,1148541614534877394),(1235,572019282331623472),(1239,118761551708253),(1240,123709555384525),(1241,123708816695429),(1243,10268844168),(1244,10268442633),(1245,8855337958878606925848),(1246,160532187676709),(1247,633898146602546530435076145214),(1248,328789163828887559),(1249,13503588686185794158686),(1250,15053106175678771462188),(1251,558506283218018348),(1252,1080969473349263401),(1253,69827377872958),(1254,77380661402831873436532908),(1256,563012081197359145),(1257,4169401060404647960601),(1258,7047444454062500708488),(1259,382851603159367684),(1260,508960089106317320),(1261,3320796779372851044361),(1262,106115355779217),(1263,58337164770965571198763100),(1264,1837530776884428881),(1265,283757016315666440),(1266,508942496047636512),(1267,47282623922180),(1268,558506283218075692),(1269,53332421550148),(1270,572010485097603104),(1271,633902378470248625024578281678),(1272,1148540514956067020),(1273,46182978076676),(1274,463924642386993193),(1276,69822679752751),(1277,1646704),(1278,917576),(1279,3800470672084522532871),(1281,218256749305860),(1282,572019282331623504),(1283,12953329680),(1284,12027736550504988745796),(1286,4648867771589467684908),(1287,4648867771589669011500),(1288,4685981958111276490793),(1290,68725651234869),(1291,9408965508355497582782),(1292,69827176046639),(1293,69825296998447),(1294,103366038814757),(1295,3394583757316889452550),(1296,33852284393686771224117264),(1297,1040453574143418569),(1299,1108007568553976009),(1300,9408924967162288283820),(1301,283753167957860388),(1302,9408979020803647135934),(1303,9408924967160811806772),(1304,463909248687333417),(1305,247725470450524196),(1306,68725651152941),(1307,68725651284027),(1308,2662705),(1310,572024230469156911),(1312,787368252881775604444546121774),(1313,4685909879624235933721),(1315,69825297129531),(1316,1157494381789184064),(1317,9408924972110560370878),(1318,120960709206212),(1319,609131789255712054971575377952),(1320,360328107062009881),(1321,4169459592355054501933),(1322,436889300592959505),(1323,2751774725),(1325,122604070346814),(1326,77077913200375332196450464),(1327,1013431426824708302),(1329,69826370846779),(1330,1148557009375043636),(1331,4612104899925870231596),(1332,11953868502269360668676),(1334,314474553042857120893388791878),(1336,1819489987478298665),(1337,4648863265240792809516),(1338,999917878962176183),(1339,1148539965200310470),(1340,38386863166016085960278060),(1341,37781071932996831668412441),(1342,9408947495606255362220),(1343,12953509940),(1345,1148557008100139191),(1346,116004651442244),(1347,122060287959111),(1348,1153060609002537147),(1349,8302034751048126169233),(1350,1824027674583752780),(1351,1783495277937418316),(1352,136903963369685),(1355,1108007568553951303),(1356,9445746397715669565593),(1357,12953354292),(1358,981902929958609095),(1359,56629546852399),(1361,463901001410486308),(1362,123709555384467),(1364,1040453574210543748),(1365,990904630581133457),(1367,4685909879623900274705),(1368,4132561604457372418052),(1369,463906499438460975),(1370,2140070035821533798404),(1371,4685981958109330333737),(1372,1148538315999994054),(1373,5172623582532897679568312717508646),(1375,140754200223897),(1377,14362288213),(1378,72542928739281935305875494),(1379,4648867771589668995111),(1380,140204444491929),(1381,140202431152343),(1382,38388006873149258003284014),(1383,14228070487),(1384,1139547610023387289),(1385,14227513369),(1388,8302039254097997709509),(1389,140202431144134),(1391,124255820685381),(1394,1148541614467260563),(1395,55313042283370591749333065),(1396,37782510945688109466484768),(1397,1040455223410811033),(1398,139104932864215),(1399,123709823819977),(1400,140204712829121),(1401,224855966556164),(1403,563017579560869933),(1404,4685968447310448222249),(1405,508960090381033489),(1407,1148550411231912081),(1408,14430150752),(1409,563003285842878496),(1410,563000535318634528),(1411,69827377741871),(1414,9335178538107838930996),(1416,118210990178457),(1418,563017030140862524),(1419,1148550411231813822),(1421,1153060609002799297),(1422,68725852823612),(1423,224855832584217),(1424,140204712886465),(1425,436895898267099168),(1426,9408924968811555397777),(1427,123708011634800),(1430,1139537157682937943),(1431,1108004270019068111),(1434,136904097587413),(1435,118761551708365),(1437,436884902143926289),(1438,572025878461554743),(1439,4686022496006085025847),(1440,1013432526134952140),(1442,4686035998007800373303),(1443,139102651064473),(1444,56629546967087),(1445,138003609223383),(1446,47283765166084),(1447,15101239497),(1448,123709756711113),(1449,572025879736934462),(1450,2398360486598288654340),(1451,1751935993403334700),(1453,139102583955577),(1454,571992890830938160),(1455,1040453574143320217),(1456,118211795755161),(1458,1108007568822436055),(1459,508967236401635369),(1460,1040449724912705683),(1461,1085491219885859022),(1462,9334872225705963733044),(1464,4685981958111276572727),(1466,130299711848496),(1467,563017030140936269),(1468,240189083041065877835476443206),(1471,3579051198604076458009),(1472,140200686051494),(1473,572019281391910959),(1478,553996086185402441),(1479,508966136890007593),(1480,314474553079804653336518934574),(1481,328798509677707281),(1482,56628540219439),(1484,4685878360474359619628),(1485,9224371956932157210771),(1486,549710667369639997507639894057),(1488,224855832567814),(1489,563003285440069692),(1490,563017029805056045),(1492,360328106927661061),(1493,138000991248478),(1495,563000534983090213),(1496,563000534513369133),(1497,117106310848599),(1498,4612068866181988139012),(1499,1148541614467629209),(1500,571990141984759834),(1502,1148557009375518910),(1503,9335178463332792803345),(1504,436884902009765913),(1506,77078097870495646521802942),(1508,4686036006804967399511),(1509,572025879535558743),(1510,4685936895723972141081),(1512,544997682218082321),(1513,2535578531971291479010751478612009),(1516,38386973868998525683179524),(1517,2039920),(1519,41786207150089),(1520,572013781216280623),(1521,77380661294669605875671081),(1523,139103322169557),(1526,563012080190726176),(1528,224306882388053),(1529,139104395993140),(1530,463893304023654407),(1531,1139542655241158743),(1533,33539064520742),(1535,309518863323345474196097916981),(1538,7969930299079092658311),(1539,131945757810729),(1541,563017029335531597),(1542,1144030862041358423),(1543,28588912984068),(1544,1144031967324389497),(1545,508967235126427693),(1546,1747425245675167748),(1548,563003285842878544),(1549,4649079462212430839852),(1550,727939572700690847966047551493),(1552,9445818456959444689056),(1553,53332421533776),(1554,62127776063527),(1556,4575301497517041647692),(1557,10256777048639016419352),(1558,8191327264454791602311),(1560,1892424),(1562,123709689569425),(1564,53332622811168),(1565,136904633532488),(1566,14363033721),(1567,9445818456959444689089),(1569,463924642588205063),(1571,4990062091780815136696132941717512),(1572,62127776047141),(1574,1974344),(1575,508967237542551600),(1576,14905261978522136944672),(1577,119860794851527),(1578,136903762026520),(1579,314470925711986937148620578848),(1581,1842040971433844782),(1582,563003286044237904),(1586,968384431541919889),(1588,1648379043718676529),(1590,38386567995586860485615640),(1591,2398355985748178935849),(1592,314474553411859554713058508853),(1593,9076870067985174806567),(1595,436884902144081945),(1596,4611978786491718869033),(1597,136903627374745),(1598,463904850171043881),(1600,3099323249501260677126),(1601,463901001410486280),(1602,2576175538527306904300223115894830),(1603,463918595744276548),(1604,37480279495284754272059424),(1606,136903627317393),(1607,572008833883758630),(1608,1842007985816510510),(1610,4685909896117983690756),(1611,436884902143983641),(1612,4685936903971114770473),(1613,279805280065951821773176119349),(1614,4169401045560502591513),(1615,37478951158557066876256294),(1616,4686035973815725793318),(1617,68726725238869),(1620,328789163828871193),(1621,4685936913316963606569),(1624,14631419981),(1625,69827377856572),(1626,4686036006804967137335),(1627,38387564200843729929953321),(1628,495452590168531017),(1629,4685981954812607651913),(1631,572024230469304367),(1632,68723436593188),(1633,1787985132931047430),(1634,34088820334630),(1635,46184119304198),(1636,68725584339012),(1637,436891499951816712),(1639,360328106927792153),(1640,283753167957860360),(1641,218258762817561),(1642,508942496182009897),(1643,68726725271643),(1644,4169455097550714748936),(1645,68726724976693),(1646,97926201500596290023645188),(1647,571987392802971689),(1648,572025879736991852),(1649,314474553079804649486953209911),(1651,563012080190865453),(1652,62129789599789),(1653,2213875030363172306950),(1654,4612235519709502054408),(1655,563017031214809165),(1656,1819524072808636460),(1657,360328106927726617),(1658,15101239449),(1660,13429792697192867651637),(1661,67627347927078),(1662,2576175541549990442262565954912314),(1663,3800452665382795665449),(1664,218258897035268),(1665,56631426015279),(1669,218258762801158),(1670,39036152643588),(1671,127006546518188),(1672,37936372719621),(1673,4685981958110337048617),(1674,16980000820),(1675,10773132748769539981316),(1676,4169324478868675223593),(1678,26391030841351),(1679,37783101264014816236011545),(1680,9335137974922383663249),(1682,68725584339004),(1684,508967235394977837),(1685,15101305038),(1686,270246217769164845),(1687,508967238280945737),(1688,8302034750498168823961),(1690,68726725025851),(1692,387356301359243317),(1693,572019281995890735),(1694,436895898267099206),(1695,4169450593401734242312),(1697,999917328065290387),(1698,34088551882759),(1700,123158792028256),(1701,123705863905296),(1702,722976025442998593239973699588),(1709,140200686051506),(1710,824228558381310046),(1713,3221561349),(1717,1837538473264382014),(1723,69825297080375),(1731,1148522370866495654),(1734,1639378441399410732),(1739,15101304956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef45598a3706a9 0x10ec12a84591a4a 0xec0b787590f8a 0x4cc030801d03ee) (w 0x23b41168bfe82df 0x95422c87bd050a 0x1f845598c7d0876 0x740fb816f0fb2)) (q (w 0x18c2099c13300c2 0x1f440e88c831372 0x18400e81330f9e 0x4ce17f8300803b) (w 0x1d3a0b7c01d0e91 0x8b60b780ed0502 0x119c3ac88a90e95 0x356c2b480748503))) (q (q (w 0xa042e2829b0e8e 0x18aa03ac16f045a 0x1d3c0b78075036e 0x84451940758076) (w 0x10ec22c8abb141e 0x7dc2e282810eb2 0x31f4141812b0af6 0x159c17c844e82df)) (q (w 0xa7e2bd83df07ba 0x124c1c28c650e1d 0x10ec078829f08ce 0x18ac0b783f50eb2) (w 0x184116801d0e92 0x20e20b7c75300ea 0x283a099c1330016 0x20e415680291692)))) (q (q (q (w 0x116401d81330132 0x1f1404b8c7d03ee 0xec03a816f0eb2 0x8b400e80610b8a) (w 0x99c00ec7510eaa 0x361c0d9814680eb 0x253a0a3c5990bc6 0x15bc0a387490506)) (q (w 0x1d1c5db8d310ace 0x1d400e847d0af6 0x17d41d0407580c2 0x18ac00e807503fa) (w 0xa7c1f9862a80eb 0x18400e847d00ea 0x7656187530eaa 0x313c0a9819f1835))) (q (q (w 0x51e27a844880eb 0x17042898c4f0ea1 0x5be0e88cd50506 0x12ec2e2821100e9) (w 0x94c03081d1003a 0x740b78751049a 0x1d2c03087471506 0x2d7c3a38a830e92)) (q (w 0x81c06b4075803a 0x6ce0778aaa81af 0x35c6c381411146 0x37c490828300e6) (w 0x2e3a06bc9e519aa 0xacc2c2837f028e 0x1fd40ad41478ea2 0x1d2c18683f516d2))))) (q (q (q (q (w 0x114406b824b028e 0x742c282b30ea2 0x120419d874700c2 0x1db206bc0750906) (w 0x35c3a4849d0bd6 0x1d424184810676 0xa942684075803a 0x1d603a875881af)) (q (w 0x253c30882830285 0x1d220a1c5a50566 0x35e2c2814301ae 0x16943a880890501) (w 0x8d40a2807c8113 0x1c5c03983f500ce 0x1bc00441438f26 0x2c440a28031090a))) (q (q (w 0x50c3278b811a1e 0x12541b9838501be 0xc621d88a90926 0x9d403b890701a9) (w 0x193c6ad8d0f040a 0x224018879901e2 0x119c24184810676 0x743a3807501ae)) (q (w 0x346460d403180c2 0xdfc6278253049a 0x7425d85c502de 0x1840e882b30062) (w 0x1d4400e8b5f0e96 0xa1408284fe80df 0x2e3c1258cd50426 0x7dc1bf81471a32)))) (q (q (q (w 0x1d642288c31067a 0x1204241833b003a 0x2e8a03ac75100c2 0xd8c355875105ca) (w 0x9544a780990296 0xcec19e807508b2 0x74403784830902 0x1be01881f700c2)) (q (w 0x2e6c56d83150011 0x1d619d85a10676 0x74044c2e30e91 0x2c5206bc75900de) (w 0x51612881438b22 0x283441c81c11a39 0x11640a282cb1142 0x2c41e885c501ae))) (q (q (w 0xc404c806f03ee 0x285433b403180c2 0xc43a8406f8c36 0xcea018c7550c56) (w 0xfcc5758acb1366 0x11f400e83f31552 0xec3a7862b0062 0x15c429884c803b)) (q (w 0x327c66a403183fe 0x26c5c781e702fa 0x24e4095837f0226 0x5c2e287530e96) (w 0x1840e880310e8e 0xcea06bc01d0eb2 0xa7c241848105d6 0x35c1fa87530e1e)))))) (q (q (q (q (q (w 0x2efc0e880310e8e 0x743ac859b00c2 0x10460740318ea2 0x9fc1ac8c470092) (w 0x15ec1bf8c4f0a26 0x35e3ac81d10162 0xe6429983570321 0x19c55c833b065e)) (q (w 0x1d2c18683f508aa 0x5c2c2870f01ae 0x1843ac859b177e 0x1d243a8801d0062) (w 0x1b1a018c01d002e 0x150c0c0825f01d6 0xa0c11b8a170a26 0x74416b89e50586))) (q (q (w 0x166c00e80610062 0x1254218850a81af 0x92c15985850227 0x1b6c16b875113ca) (w 0x18401880d708ce 0x4043a441478eb2 0x4063ac8147003a 0x2220a3c0b71905)) (q (w 0x44a044c10101ae 0x161416b89e50496 0x119c36d835d0e92 0xc400e80610112) (w 0x54a018c7590ea2 0x226539819b143a 0xdfc2ee8569042e 0x1264125828308ce)))) (q (q (q (w 0x2fb44f282c3092a 0x28dc0e8857b0b8a 0x9460740d78876 0x24e46418be3001a) (w 0x3940e887470ea6 0xacc30880d700ae 0x7401885a50b0a 0x25bc03e402580c2)) (q (w 0x1e4039839900ce 0x120c36d828105ae 0x184406b80df004a 0x18400e85850566) (w 0x1d22012c0310b4a 0x9400e807d802e 0x4b401e8cd8804b 0x25448e8bb51946))) (q (q (w 0xdfc1e885c50e4e 0x10ec24a849906f6 0x2cc39340d78ea6 0xc4030802501ae) (w 0x35e02b8746804b 0x303a080c021181d 0x1ee0e88d6300f6 0x44e6648adf1945)) (q (w 0x74058807b00f9 0x56e393807b80c2 0xc6c45d8413150d 0x1ec0308c310b0a) (w 0xa0203dc15b004a 0x1694012807b09b2 0x51a012c7510062 0x21b40a5403183a2))))) (q (q (q (q (w 0x7444f282c304ae 0x91c50b407b8142 0x34ac214852d0b46 0x1b423e80dd01aa) (w 0x16844a3833a81bb 0x275450b41478ace 0x1b406e82690a5e 0x51c572847d00be)) (q (w 0xcea02fc3f31366 0x1d1a036c94b08aa 0x7401283f304de 0x56e0208154828f) (w 0x24ea0b7c47d053d 0x1eac38f82f9006e 0xa7c1ee8603017e 0x11f41f98061028e))) (q (q (w 0x1c3a0a3c02515ca 0x51c3a5805f17a2 0x74616800900c2 0x94572847d07e6) (w 0x941f98ae512ca 0x1a7202fc02501e6 0x1ffa0a3c47d1596 0x64623e852d0622)) (q (w 0x1b61f7880100d9 0x1d2c161827d13c9 0x7443a380570ea6 0xac43ac801d0b8a) (w 0x1d220f3c061004a 0x740f387470d2a 0x79c1f7814683cf 0x51e00e8319004a)))) (q (q (q (w 0x13cc2d189dd0e19 0x209414185dd05aa 0x11f42bd87390e62 0x79e2fa858500c2) (w 0x320a0fec05f0e4d 0x81e3ed87b100a2 0x51c0e880510065 0x1eaa019c1fd00c2)) (q (w 0x81c03d80330062 0xac4030814703a2 0xc63a481fd004a 0x4ac41288c71265) (w 0x79c2fa87530e96 0x17c00e803104e2 0xc60128061028e 0xc41f7816f0ea5))) (q (q (w 0xc60308025028e 0x644695839d00e9 0x40c10e403388fa 0x335203ac1d11952) (w 0x24cc03a824b044e 0x1840e88147003a 0x1d63a481fd0e96 0x1c3c019800501b9)) (q (w 0x1d2c13885f517a2 0x94018806100ea 0x9423e806d003a 0xf4405740058062) (w 0xb0c36a4031804e 0x185c31f803113c6 0x2b144e48893004e 0x1c9c06f809501ee))))))) (q (q (q (q (q (q (w 0x184012805f000a 0x9e002802501f2 0x29ca018c3170f1d 0x93c12b83710096) (w 0x37c2e289e50586 0xd7c4e480310daa 0x7f4002801d01ee 0x1f6a00ec061004a)) (q (w 0x37c11c879b00f6 0x9c1f7816f000a 0x74030802503fa 0x1407c802709b2) (w 0x21b2002c755004a 0x24cc3bd801d8142 0x1456140258256 0x197468b40058e9a))) (q (q (w 0x9e52b88fd016a 0x5ac4ee82650bad 0x3ec6ad8569040a 0x309460c87128063) (w 0x1854352403386fe 0xcc0aa810905ce 0x62a019c2fd00a2 0x13dc66d804b9a7e)) (q (w 0x22ec66782fb0066 0x3532019c37f00a2 0x95c3338c5b1ac6 0x325c0728bc1058e) (w 0xb240ab405f83a2 0x1d602889e280db 0x1ee4a780570585 0x1d3c3ac81830e8d)))) (q (q (q (w 0x7743a740af800a 0x185206ec005011e 0x29cc376819b1382 0x1ef4082834d1562) (w 0x23ac1e289730d8a 0x171412a843b0132 0x37403080050a6e 0xc8c55840f78ea2)) (q (w 0x55c4f58ca3001a 0x29cc0cd891d02a6 0x12645828997092a 0x171451b874700ae) (w 0x10ec03080050a6e 0x2b0c06e80f707a2 0x340c14a40f78ea2 0x16bc4b9854f020a))) (q (q (w 0x147446582d481f7 0x8440a941479292 0x3ec12c885102d7 0x3ee21d8099028a) (w 0x1e6c39c85f301f9 0x28bc480899281fb 0x3f20b7c0050be6 0x25c3a3818389aa)) (q (w 0x171407b800501f6 0x1d2207dc0dd00c2 0x3ec0c5c74702de 0x1d4406e843b01ee) (w 0x320c010883881ef 0x2ef43ac40fb8132 0x18407d81918ea6 0xf4407b8283000a))))) (q (q (q (q (w 0xd444f840fb812e 0x15ec2f38a2d12ba 0x3ec0fec75903cf 0x233207dc283000a) (w 0x7dc3de8ba308b2 0x2d5c60a420784aa 0x85c12b8bae842f 0x320c0958153001a)) (q (w 0x2e8c1a685b2845b 0x8b40bf42358876 0xa2407d82070876 0x1429b80f7050a) (w 0x20e207dcac300c2 0x55c04c8021012e 0x7dc0a284590596 0x26f451942078132))) (q (q (w 0x1bb437a861f0cce 0x16bc11a85530b22 0x1a3c12d422d8876 0x2b1c0a9810f0cc2) (w 0x358c103822d046e 0x13c0748498821f 0x21b4172822d8646 0x1a6434f86a70cb2)) (q (w 0x54c0ac81290532 0x2e8c2d9834702fa 0x58c0b2843b1ac6 0x54c09488628473) (w 0x43c6b1823902f6 0x14dc2e283d1040e 0x3ec07b8061000a 0x234a07bcac301ba)))) (q (q (q (w 0x3ee2d785ad087e 0x54a07bc0f70ea1 0x4846c3410f8db2 0x15a427187b11266) (w 0x1e3c2b38d310e7e 0x15ec215847d0bba 0xa0c00280610be2 0x81e01d874f01ee)) (q (w 0x8e6162892d0b5d 0x954044c24f0111 0x1842e282390496 0xe6c2c58569040e) (w 0x15ec2ee85a10676 0xa0c58b85f108fa 0x81e561800501ee 0x14dc3c78b270f41))) (q (q (w 0x30fc3974247800a 0x1bb434b829684b7 0xcf429b85ad09fa 0x6e00d81de84cb) (w 0x14243c084e3132a 0x142f8825a83bf 0x2c9c271879284cf 0x77c698826700a2)) (q (w 0x66c0a981570206 0x9941258237052a 0xcec2c585670b8a 0x91c58b85dd0b42) (w 0x17c42bd847d139a 0x14dc3a782830856 0x3dc103803b000a 0x46c10a419b80c2)))))) (q (q (q (q (q (w 0x8e4125825503bf 0x168419d87590736 0x27342ee85690b16 0x17c42bd842b08fa) (w 0xa0c3a78005162e 0xfcc669825a840f 0x10c427e849f0de2 0xcf429b85af0b5a)) (q (w 0x6840ef42378736 0x46c00d41df8f36 0x6e2718509057a 0x92c0ef81eb05a1) (w 0x162c2b48061046e 0x168419d85df0a4a 0x15ec4e68b170bba 0x17c401d874f08fa))) (q (q (w 0x10ac3ac81df800a 0xec0cd82070e9e 0x27320cdc28301ee 0x81e2f8857b08fa) (w 0xec0cd81730e9e 0x3de002828301ee 0x2bc06bc25501ad 0xec07b82c3057e)) (q (w 0x54c1088aba8337 0x10ec04c814510a2 0x66e0cd8748846f 0x292c03082370ea5) (w 0x5bc3a34237800a 0x66c3a8843b046e 0x1d1a0b7c0dd0af6 0x37c00285f31162)))) (q (q (q (w 0x1d44233843b092a 0x5be06e816f0336 0x2ef40f38c7d0ea5 0x18407b80050eb2) (w 0x358c0808c828337 0x1464b817f0203 0x18415f819b04aa 0x2f120f3c16f01ee)) (q (w 0x16f4518851305f2 0x287408742378af6 0x8dc3e785630ad2 0x92c159800503ce) (w 0xafc0cd82550b4a 0x43e0b780f700c2 0x235432383891855 0x35406485b70666))) (q (q (w 0x37c01d843b00e6 0x2c403c82bf0496 0x1d4419e82c305ae 0x119c24184810676) (w 0x1429b819b021e 0x642039c16f01ee 0x7f4002806118fa 0x51416540c9800a)) (q (w 0x6c19d40d59142 0x177429385650b42 0x17cc51482490bbe 0x13542bd80050f36) (w 0x197c21d8d6301aa 0x1840028537046e 0x3dc0b780730192 0x31f406a865e8037))))) (q (q (q (q (w 0xc840d340d58132 0x4ac2de8a31097a 0x51a087c03b1906 0x43c3a987490be6) (w 0x358c24a849301be 0x18407b80050876 0x120c19d833d08ce 0x32400d87510902)) (q (w 0x6e07b816f00e6 0x92c039c7f30009 0x3263ac80f7057e 0x14143c782a50f41) (w 0x43e00d80c9000a 0x35e16180d7057d 0x51e2e2829b0e91 0x6c07b810f01ae))) (q (q (w 0x35e0ee80048037 0x5fc64180b50201 0x35c06a8061000a 0x18407b80050a6e) (w 0x6e01d874f0036 0x92c12b80730eb1 0x1ce00d80f7057e 0x37421d825912e5)) (q (w 0x62a06ac061020a 0x1d4406e80d50876 0x1162039c01b00e6 0x6042d540d583ee) (w 0x5fc00240d78b5e 0x35c2a982290256 0x6c07b80dd0876 0x6e3a8807300c2)))) (q (q (q (w 0x11f42bd85f11045 0x232442d821480e7 0x176421885690b46 0xcec1c8852707aa) (w 0x92c610807300e2 0xb0c15f80df00ae 0x15ec15980050be2 0x6c064876308fa)) (q (w 0x2a62038cac301ee 0x25c13340c988fa 0x17c40398b170192 0x11e2064c00508fa) (w 0x2c5c0a68119000e 0x159c2ef8525040e 0x17c423e85dd0ad2 0x1d3c06487810af6))) (q (q (w 0x6c03880050076 0x11f42f88073187e 0x1400d803b0e9e 0xfcc25384a280e7) (w 0x254a080c47d0be2 0xe3415082a703d6 0x40600285f10202 0x171414d80710e91)) (q (w 0x20940bf407180e6 0x1d3c07b807100c2 0x1400d85f10076 0xe2460588d28037) (w 0x1ef44668ba280e3 0x2ba039c255028a 0xd2c46a40af8076 0x34940e38d35146e)))))))) (q (q (q (q (q (q (q (w 0x153c62140f784aa 0x3dc33b80fb1a16 0x3de12a81c7037a 0x14dc03987cf0032) (w 0x1405781c7037a 0x7f400cc0610036 0x2db43c74073800a 0x1d62057c5370b8a)) (q (w 0x1cc05782a914ca 0x271200cc019000a 0x1bb411a82bb132e 0x10ec51b861f0cfa) (w 0x6f40e3875100e7 0x6c03080050a6e 0xe40aa40198032 0x84468580fd10a2))) (q (q (w 0x1bb411a80970132 0x14dc33b861f1442 0x285400d8a35000a 0x3f201cc43b00c2) (w 0x10ec04b85af19f6 0x8445ef8154815f 0x2a7c2aa8c0b078a 0x65421d84c719f6)) (q (w 0x3d452e40fb8332 0x92c07d871f0f36 0x6540cc81bf015e 0x6ec00287470072) (w 0x62c0a380610036 0x1d4400c80dd0876 0x1ca00cc03b0e9e 0xe621d8a35037a)))) (q (q (q (w 0x18400285370036 0x15640fd807080e7 0x283c0a140718aa6 0x2e540388229141a) (w 0x1d4c21d8a350256 0x1429b85c500e6 0x3743a880610036 0x6600284d50032)) (q (w 0x1e2c07b814d0f05 0x37400d80050a6e 0x78a038c0610032 0x1c6428180739a56) (w 0x142f8801b0376 0x1c7a057c01908fa 0x140c05780f700e6 0x142f881bb0a6e))) (q (q (w 0x6423e801b039e 0x13bc27180dd00c2 0x1c600c800500e2 0x78c57f845b0359) (w 0x15ec2f887150746 0x7fc0c4407388fa 0x73c038807309de 0x1400d81bb01ba)) (q (w 0x12038c0610032 0x1c6038807389aa 0x2c941f9829f0e3d 0x2be23e8061000a) (w 0xa1415a8a671575 0x1ce409588250506 0x11f42bd81c7037a 0x3dc012875281ef))))) (q (q (q (q (w 0x2bc06e80050be2 0x6c03081cf00e2 0x140a6874b0032 0x2b0c00284d50032) (w 0x1c608080c8804b 0x11f43a38a2f0e91 0x9401d874f00e2 0x1d4a038c0050032)) (q (w 0x1d3c23e8061053e 0x77a057c0190076 0x28a441281730506 0x17c439787390193) (w 0x2bc1f9847d01ba 0x943a7806100e2 0x2be00c803b000a 0x2544141817503bd))) (q (q (w 0x3742f8801b104a 0xec00280250e9e 0x2bc3a980610032 0x3243d5401b80e2) (w 0x11f406e85f10f26 0xec00280250e9e 0x6c03880610032 0xec002874f029a)) (q (w 0x663a680730032 0x6e144828514f5 0x9600c83b3100d 0x1dd4030c2f914ed) (w 0x119c20b84450032 0x1cb44e980e51186 0x1e343c487810f06 0x1c62d28019077e)))) (q (q (q (w 0x2d52039cce91569 0xa0c2ef851314a6 0x230c23381f70222 0x15ec22f40af81ca) (w 0x27cc03086128193 0x6206ec019077e 0x17ac4f740f7905e 0x641d985ba81f7)) (q (w 0x1c12087c7270203 0x2d41954111809a 0xecc2bd83e505f2 0x43c08cc37f0032) (w 0x50e3a587550ea2 0x640a183e70049 0x50e2bd8a26804b 0x2ba012c019004a))) (q (q (w 0xada057c00b0142 0xca20a3c8a11a8a 0x322424c414d87c2 0x33c1748a9c82df) (w 0x3243ac40cf87d2 0x59446a8cda8193 0xfa406783da82e7 0x962728024819f)) (q (w 0x113a0c0cb470eb1 0x1e6a0c4c57b152e 0x6243ec87ab0df2 0x166c03885e30a26) (w 0x9400c83b30af6 0x1844057418b8202 0x1e3c3f087b10f42 0x1ce2057c5850e7e)))))) (q (q (q (q (q (w 0xa0c3ec879b193a 0x166c038818b0312 0x40400c83b3015e 0x166c0c44071804a) (w 0x2be3ea87890f9e 0x22ea07dc92f01f5 0x1f843d88189952e 0x2bc03880fb0e7e)) (q (w 0x40400c83b30af6 0x6243964071804a 0x2be1d9878d0f06 0x1cec39c81330e61) (w 0x46608c874a81f7 0x2ad43788cf91429 0x1440ab8a03172a 0x4643ec87ad0256))) (q (q (w 0x2bc06a80fb0126 0x942bd801907a2 0x33c08080710ea2 0x1c600c83b30af6) (w 0x2be1f689311551 0x12dc39380710032 0x641d9857b06fe 0x64511874b004a)) (q (w 0x1c63a8875500e2 0x1d2a00dc01b18f1 0xecc2bd87270312 0x9400c80711232) (w 0xecc2bd80cf0eaa 0x324038c7510032 0xce43b440c98032 0x33e06a8019077e)))) (q (q (q (w 0x1cbc2f981a10a89 0x94080872d019e 0x239a067c0c900e2 0x18449483131132) (w 0xefc12a80e50126 0x3ee3a480250032 0x3ec3c1801b0f25 0x6843a9401b804a)) (q (w 0x13542f980250e8e 0x1c406480cf0036 0x1c9a00dc07109c6 0x6c48c80c901f6) (w 0x36a064c74b0032 0x34413a846100ee 0xcec003801902da 0x292c2ef85a10a4e))) (q (q (w 0x17cc53e82a50886 0x6c038857b0192 0x1e3a8807109c6 0x27c00dc63d0d59) (w 0x374030800114d2 0x940288019077e 0x50c3a58007021e 0x280c35e40078032)) (q (w 0x1e07b8006804b 0x6442b88771499 0x1e00384830902 0x1861d983ed166d) (w 0x1c612a8b470fa9 0x350a03bc0070eb5 0xdc016832b05f2 0x27b409c8332813f))))) (q (q (q (q (w 0x2052064c4991646 0x1d243ac80cf8bfa 0x36e0e280bc81a3 0xe0406d80650e1d) (w 0x32603b87270192 0x29e46788a1b0585 0xbfc4ff40db8d72 0x84c2a985571386)) (q (w 0xb145d083c302ea 0xccc24a80db04a6 0x2c8c4f686b90dfe 0x37603280bc81b7) (w 0x33e07880cf0e46 0x32656980c90e99 0x3de2fe827903e1 0x31c2064c0c90e95))) (q (q (w 0x34e207dc46b0b1a 0x37438741018516 0x122416b80e701be 0x8842a340e78192) (w 0x46609c8bf0821f 0x50e06481398922 0x123c3a3809f0179 0x113204fc0df08ce)) (q (w 0x196242879d00ca 0x1d240f789df019d 0x124c1c0837f00ca 0x19603b80df013e) (w 0x2e6404082dd13b1 0xa446748547101e 0x190c2e58755051e 0x2061e8848f08d6)))) (q (q (q (w 0x20424980dd0909 0x20603b806501be 0x4c416e83c10355 0x27e0fb8ba10d96) (w 0x321416e86b51411 0x34414880fb116a 0x14dc1e8848f0c86 0x196445a80ce81a3)) (q (w 0xe0432180e90e92 0xf4404080d10926 0x3240a1806500ee 0x1963a5872701ce) (w 0x20614185cb021d 0x1963a6809700c9 0x20441478515028d 0x33e1bf8d128193))) (q (q (w 0x3462c2814900c9 0x16341bf8cfd1151 0x514455875501bb 0x61c4a740e78876) (w 0xf0c4b440fb96ce 0x5043a484af03a2 0xdfc2bf84310c66 0x3a40e88c46821f)) (q (w 0x342c28986510082 0x11ac5478c290cea 0x12ec24c84931936 0x43a0a0c37f095e) (w 0x122400385850c1e 0x119c26783e4821f 0x159c2b48bab0462 0x43c13c8d0f11ee))))))) (q (q (q (q (q (q (w 0xf4405881410862 0x157c3a385a50afe 0x344032807706fe 0x4640a0410f8c56) (w 0x22c058837f0abe 0xf44032810f01ce 0x1d5403b80d10afe 0x2cec2e581d48117)) (q (w 0x22c3a540d18d9e 0x248c1088b928117 0x12340dc8bf0821f 0x50409c80da8283) (w 0xcac17f88a68273 0x2f605e8037065a 0xdd424781b90665 0x276c195414388d6))) (q (q (w 0x229c5424145864a 0x11ac0a180bc828f 0x5b60e98d0a817b 0x61e35c86bd14e2) (w 0x32c0e98d0b0c95 0x164c43484250572 0x124c1ba8187075a 0x4e405e80db148e)) (q (w 0x1c3a05ec10f038a 0x12fa065c065021e 0xac00481550206 0xb6c453831f003e) (w 0xf946a183a9078a 0x11ac0a1814505f2 0x29e200fc58308ce 0x1040928159020a)))) (q (q (q (w 0x1af45388d0b1382 0x562087ca470d72 0x243415c8323020a 0x43c2c9886913d6) (w 0x7c06d849306ea 0x19405e80cb0272 0x1d1c03b808b0a6e 0x1c5c3858722803f)) (q (w 0x55205ec71701e2 0x2b2020c041025a 0x191c027832b05fe 0x76c0b640ad8702) (w 0x1d22065c16502ce 0x2b405e87591a42 0x22c1e8843b17e2 0x19400f87470162))) (q (q (w 0xbfc0a383e4815b 0x161c0ed40bd85f2 0x342c0e9804102ea 0x2a3454783810d0e) (w 0x11ac05e8d3d028a 0x2d24149404188ce 0x342c43480cb05fe 0x195433c86970d0a)) (q (w 0x3a432986510cae 0x124c24a838106ea 0x14dc03280ad0082 0x2c42c180770116) (w 0x22a00fc01f0e8e 0x1d2c315801f02fe 0xa140828530803f 0x170c1258cd5106a))))) (q (q (q (q (w 0x7442a48d1909ea 0x2643f187e706fe 0xacc307843b0862 0x35aa020c4890b0a) (w 0xa2c0a08c6f1922 0x10e4003804119be 0x14dc09c80768083 0x10600f80650082)) (q (w 0x22e3aa837f0231 0x1f9c5248b1b0f45 0x3dc38740ad8a6e 0x4a40ad40bd8e92) (w 0x2e645f881050c4a 0x26469c84390866 0x10ec020808b015a 0x19400383d10862))) (q (q (w 0x31b403b4041803e 0x326a045c3d1012e 0x34e42e58c290266 0xdfc249846b012e) (w 0x22ac50a80dc815b 0x27c19940ad815a 0x124c23585cb0b92 0x1dc0568754813f)) (q (w 0xa403740ad87a2 0x1be3be895514da 0x13741c082dd013d 0x27c05e8758813f) (w 0x1dc1e88d390506 0x1dc66f809900de 0x10404580ad0a6e 0x7e3a5801f00ca)))) (q (q (q (w 0x10628c81c1189d 0x1be21a843d02e5 0x17942cd882b0db5 0x90c3ad408b8486) (w 0x2b6278874a813f 0x245a05ec0590ead 0x1b6c3ad40cb8332 0x1d5c548874c81b7)) (q (w 0x1d6a06ec4310876 0x1d6407bc4310116 0x37405e8755055e 0x1d5c27084fb0eae) (w 0x43e4be8b6a81bb 0x2cd43a8847b15b1 0x2d2c2744119878e 0x17b423e849f06c2))) (q (q (w 0x10c408c874c824b 0xa2c287411981ba 0x4e606e87508267 0x4e20a0c37316cd) (w 0x1dfc4c3414395da 0x135c1e887530eaa 0x4961f88124828b 0x10c427081450eb6)) (q (w 0x50c3ac843f086e 0x37609c811901ba 0x49424f8989021d 0x43e1f885ed08fa) (w 0x46647f820d0f11 0x1e8206ec0dd0ead 0x1d42092c7990876 0x12c209cc74d01b2)))))) (q (q (q (q (q (w 0x10c41e387490bf2 0xa8c30e414381ba 0x51e0a18ad2828b 0x31f45cc81cb134d) (w 0x18cc0a2872d00b2 0x16fc2b484d70e72 0x17e413c85c309ea 0x1ccc39d84330872)) (q (w 0x1d242ba8431028e 0x50e06e84e10286 0x167c286814502e1 0x17e42df85c30ad2) (w 0x50e0a18750828b 0x1eea0a3c4311521 0x1d620acc7e10876 0x51c09c415b8352))) (q (q (w 0x2c843c841398286 0x2cd417980da8287 0x1f0206dc431078e 0xbfc44a4147924a) (w 0x3dc06d815a82cf 0x36e3ab87510272 0xb9a07bc01505cd 0x11ec44141398126)) (q (w 0xb845d4415b88ee 0x256c0f2894082db 0x1d5401a875a82eb 0x34c3ac823f08ce) (w 0x1d5c08783f109ae 0x3743a480db0862 0x1d2201ac75709c2 0x1d5c06e80db805e)))) (q (q (q (w 0x96433b4035806a 0x28840ab40dd84a2 0x61e28a8c4e821f 0x6264ba83bb0c05) (w 0x2b4a0c5c46b13d1 0x55a0c8c72707d6 0x1d5a093c1270b0e 0x22fc1ee41918322)) (q (w 0x6542338492832b 0x2f4393875506fe 0x6463a58191006a 0x2cd423d8a5f02b5) (w 0x6443a8815b92fa 0x6463938ad30eae 0x36c3bc88ff0eb5 0x33c6468724832b))) (q (q (w 0x33e06d87790692 0x1f3c3cc81190fad 0x135c01783f7019e 0x6440ca80bc819f) (w 0x9b444441198eae 0x95406f89e4832b 0x1e44568875918f6 0x33c06d8119032a)) (q (w 0xd43ab8191017a 0x7140c440cf8eaa 0x15d43a883490e1e 0x46606d84d707ee) (w 0x33c08c85ed157d 0x1d2c3ab8191006a 0x1d5c270875709ce 0x33e29b8bda806b))))) (q (q (q (q (w 0x11bc3f68b071209 0x18240ba82d28233 0xff4552860282eb 0x1e6c3af87928313) (w 0xd43a741918f3a 0x1e8c0178740832b 0x5860b0872c8333 0x66e39f802f0f41)) (q (w 0x686399802f0f29 0x69e3a4802f0e4d 0xa1c237891f134d 0x7444b88b53051a) (w 0x6ae2fc87588353 0x2943c4875f0285 0x200c2ae8145081a 0x1d6413c84630bf2))) (q (q (w 0x13ec3ab80350e9e 0x1d7c57881988287 0x50c3a887310336 0x1d5c3a7802f09f6) (w 0xbec528402f806a 0x1cbc20082448287 0xdfc40684630286 0x1e4c0c8879b0f42)) (q (w 0x1d3c26b802f0f32 0xbe05e80350eae 0xbe01784e70ead 0x2942368d5d0e21) (w 0x11420a1c4d7079e 0x1f342b88b2106da 0x1e540d085f90286 0x23c01787bf0f6e)))) (q (q (q (w 0x1d5401a87570e9e 0xdfc072890e805f 0x27e231809e8287 0x125c06f899105ad) (w 0xdfc3af809f08ce 0x1d5c3a78779015a 0x1d6401780350ea2 0x8ec12589e4813f)) (q (w 0x135c07281430fba 0x2b623184d71876 0x189c0a2c2fb1175 0x1d5c01a874f015a) (w 0x1d443ac802f013e 0x66648983b6815b 0x1d043c8840110aa 0x1d5a0cdc4630eae))) (q (q (w 0x12440541a18c4e 0x6b60e880a71906 0x6b40cd8b751011 0x13ec0d0875f06fe) (w 0x1d5c3a7808f08c6 0x2b43a8809f03a2 0xbe3ac802f006a 0x1d5401780350669)) (q (w 0x23c3a68757127e 0x106a017c0350e9e 0x2a3c0b38a050d52 0x261c1bf820108d6) (w 0x2b62358166813f 0x65427d81450e95 0x1d443ab84e7017a 0x31543ab41458eaa))))))))) (q (q (q (q (q (q (q (q (w 0x13dc5c7419b828a 0x68617d837f0ba6 0x1d5c06d81450e4d 0xf240cc874681b7) (w 0x6b40d089270862 0x1d3c0cd87790e4e 0x2f406d8757005e 0xefc0a280350ea2)) (q (w 0x1d543ab84e70e96 0x516052819481b7 0x1d5c06d811f0e91 0x504250411f828a) (w 0x1d6c28a897108ce 0x115c12a80e106e2 0x516254870e8283 0x115c07081410bda))) (q (q (w 0x13ec3a5825507f6 0x36c017811f032a 0x1c9a070c757017a 0x36c070811f99ea) (w 0x36e3aa875709ce 0xccc5d080210655 0x23743f482dd08d2 0xdfc3a683ab0876)) (q (w 0xbc06d874b05f6 0x13ec01a874f0ea2 0x50606d874c81c3 0x1d543ab84e701c1) (w 0x50604b814081c3 0x1d2a0cac757034e 0x65401784fb0352 0x66601a874f017a)))) (q (q (q (w 0x95404c80d5131d 0x2f401a874f0e9a 0xbe01780db032a 0x1d6c2f6805b0e4d) (w 0x1d5c0a08199005e 0x1d543ab84e701c2 0x1d5a017c757019e 0x136c3a9403597b6)) (q (w 0x2660158a6880b7 0xdfc064851500e5 0x7dc41a801117c2 0x334501864a80e7) (w 0x35dc147824108d6 0x7dc41a80110b2a 0x1ce0398754817b 0xdfc064815d0d21))) (q (q (w 0x27e0fb8be1013e 0x2a3a064c3d31519 0x1d52067ca031996 0x1ce03983bf013e) (w 0x29403980650e9d 0x313a039c02f0636 0x1d6a04fc1a3172a 0x290c3f1407380e6)) (q (w 0x28431088a5039a 0x7dc0398ab30126 0x2ad40be85fa80e7 0x9da06dc8350022) (w 0x204409881f717c2 0x5dc60940e18a2a 0x204406d80e10283 0x1f443eb851517c2))))) (q (q (q (q (w 0x1ce02d81f700e6 0x33a40988811112d 0xdfc0058515013e 0x1cc39d87370e82) (w 0x75c41e407380b6 0xf8466589d901c6 0x241433f88690d72 0x19dc33d867d0c3e)) (q (w 0x1e3c2c087da813f 0x36e017818d08da 0x12b42ad8c230761 0x84c008810d0cba) (w 0x27c2ca81f9012e 0x10f43fd401186fe 0x11b465d80db18ba 0x2762008c37f0022))) (q (q (w 0x1634478803f138e 0x32fc697846b0aa6 0xdfc00885191706 0x2e43ba88b28023) (w 0xc1c434832b0666 0x189434c86b10526 0x201205cc37f0c2e 0x4363ac80e188c6)) (q (w 0x1920bec4db0f89 0xc6c017817d021a 0xfc014832a821b 0x24c48d80db0172) (w 0x58c62482130aa6 0x461bf801102ca 0x56023801513b1 0x16344e58cbf1209)))) (q (q (q (w 0x152434181d6808f 0x332c1a5804d07c2 0x4341bf88b302de 0x25c1bf815d01b6) (w 0x1912026c5190022 0x24141f0886919da 0x1342c6825101ba 0xdfc008815d0a32)) (q (w 0x1abc1a38a08809b 0x2e0c3468693151a 0x57406d869104ba 0x34bc0da804706fe) (w 0xdfc008815d009a 0x2822008c0730eaa 0x1ebc62b86b5068a 0xdfc4e981431186))) (q (q (w 0x1d6c008875501ca 0xbfc01f832a8023 0x34ec675809e807f 0xdfc01f851519d2) (w 0x1a444828b52808f 0x34ec6748047036a 0x11e3aa837f0a2a 0x230c697834b18ad)) (q (w 0x1d54072851513a6 0x1cc008875b008e 0x230a008c7270ea2 0x29ea023c051019e) (w 0x257c461404d817a 0x11ac222407386fe 0x230c4598ccb012e 0xdfc070409f80a2)))))) (q (q (q (q (q (w 0x7c3a6409f813e 0xbc18d809f0173 0x1d64017818d0e9e 0x24c44c409f8022) (w 0x27644938435017b 0x33e2c6805119da 0x33b4067846b0179 0x276404f858d01ce)) (q (w 0x1d543ad801100a2 0x25c2c98444813f 0x34bc1a3893d124e 0x62c02889d90a2a) (w 0x14546978ce9068e 0x1d6c028837f13b2 0x261c10080ac817b 0x2f43ad837f1176))) (q (q (w 0x1d443aa8011013e 0x188404c81548023 0x16bc33d82110d56 0x334451e4099942a) (w 0x44393409f8382 0x282407b8cc08023 0x10ec35486b30cf6 0x12645478a8d08da)) (q (w 0x2f61bf89291186 0xbc002800716b5 0x442067c0110eb2 0x1c45e40db87ae) (w 0x1d3a070c02f0022 0x250a073c02f000e 0x7b41ad84cd04ea 0xa943fb856d040a)))) (q (q (q (w 0x1d4c3a4870f027e 0x119c07381c301b6 0x38406780111186 0x1d4c152871a81b7) (w 0x38406d80e50e92 0x285206dc7550022 0x2c55a40e192d6 0x39e1bf89d11a32)) (q (w 0x39e07380330f0d 0x39c10f80330e9d 0x276416d80cf01c2 0x104400283bf0b8a) (w 0x1442c28011000e 0x1d5401780db0636 0xbec3ba816e8067 0xefc3a788b306fe))) (q (q (w 0xcc0088007000a 0x2bc43cb40cf805e 0x33c0728bb30f96 0xbc0088007000a) (w 0x1f1c01187e0819f 0x440038005019e 0x2dc1b240cf805e 0xbec1bf832b07c2)) (q (w 0x1c067874f0eaa 0x1d4401780330022 0x2c32d40118e4e 0x2de21a88c48067) (w 0xcac007c00f1131 0x36e0698796819f 0x4456988310e9d 0x554107811481c3))))) (q (q (q (q (w 0x1b5c534802b0882 0x19ec35486bf0c36 0x246c04c80510cee 0x1efa015c05119da) (w 0xbfc53440e79036 0x1f2a086c62101ef 0x2f9c07340db81b6 0x307430d40db81b6)) (q (w 0xf643ad41118cd6 0x456070831b005e 0xec3548cdd0221 0x4460288093005e) (w 0x226435e86ef0651 0xbc01d8ced027f 0xddc27b804a8287 0xec0a1813f0b22))) (q (q (w 0x29a2025c02f00a2 0x2ecc002413f871e 0x50e01780e1022a 0xebc2ad8af30d81) (w 0x32a4107804b0b1e 0x1a6c14b41638126 0x7e420e81110482 0x163c015809904a2)) (q (w 0x14401d804b0662 0x2940e081cb0126 0x16c017816303a2 0x4542e280110912) (w 0x4fa008c14301c2 0xec049802b816a 0x38417d802f0097 0x1cfa008c7550022)))) (q (q (q (w 0x44393409981a6 0x20d408481c88023 0x2d41088184816b 0x38603b802e816b) (w 0x1dc3a741118e9e 0x1e1c0038790822b 0x50e5a68328827f 0x58e3ee80070f89)) (q (w 0x5f6017801f0f71 0x55a0c2c17f0021 0x2a62c68a190152 0x1e5a0bcc1790ea1) (w 0x1f5a0c5c7a3000e 0x420c6c7c3000e 0xbfc064419589ca 0x19ec48286210fda))) (q (q (w 0x24a44688cf28193 0x2b45a4419986ea 0x66428d89cb12c2 0x10d40b940ad8b1a) (w 0x22640a6419b942a 0x2e9421a81670d7a 0x16340cc8093012e 0x24c056819b0192)) (q (w 0x432056c58d0332 0x28e40ed40c98d56 0x50c1c081d30272 0x49c665816f13ce) (w 0x43a086cbcd00a2 0x107c2ad410f90a2 0x130c26085cd0273 0xc34081db02ae))))))) (q (q (q (q (q (q (w 0x7e404b82ff05ee 0x24c093810f0b2a 0x76c0e9400380a2 0x1a9435686150d12) (w 0x434071800314d2 0x49c0498097015a 0x19ea001cbcd00a2 0x24c04b80510192)) (q (w 0x1d6406d8750815b 0xe29b8003012e 0x1bcc30a86ab01ed 0xc50a8cf90dda) (w 0x24c04b8537015a 0x2902001c051024e 0x1a642a98a690986 0x169c17b82130d5a))) (q (q (w 0x32a45fa815502ee 0x25c0018165020a 0x1440938bcd0126 0x11c432480cc8007) (w 0x165463b82410846 0x9340fc8a47050e 0x4140e38ca8812f 0x49c0018097015a)) (q (w 0x44017811500a2 0x12a001c195030a 0xbc0c2800305f6 0x34b45ae40038e4e) (w 0x88c660401184a6 0x404101404b851e 0x95414588351a8a 0x2ec408582cc812f)))) (q (q (q (w 0x9640fb80a7106a 0x3265bc85b8815b 0xbec10188f112e6 0xc9206dc02f0076) (w 0x20e1ba843d0106 0x3de2c68871113d 0x954017803b06a5 0x1be0378a148203)) (q (w 0x4161858bcb122e 0x1be185806f0cf5 0x5cc02781270c89 0x1ae403783d30936) (w 0xbc01d876507a6 0x22bc199406f85f6 0x42e33e82fb11a6 0x10f4192822d0655))) (q (q (w 0x19ec32c810b06ea 0x4b44ab410d85f6 0x330421e8b790406 0xbec017803b142a) (w 0x1dd43b988d4821f 0x49e17d8a1519b6 0x188c07b804f0935 0xec3b283d300de)) (q (w 0xafa037c2fb005e 0x19b2096c1bd1692 0x1dd438085af0a42 0xbec093810b0cfa) (w 0xc4fe410b80de 0x50e0bf8754824f 0x5363e380070fc5 0x1d2a0b2c4df0ea5))))) (q (q (q (q (w 0x1d3c56980030b8e 0x1e920b3c02f0c5a 0x1f320b7c7a7011e 0x13943aa41738032) (w 0x6561458672830b 0x1d620ccc2f10f51 0x5943a5416782ce 0x17dc3ae88aa82cb)) (q (w 0x66e4e587ed10d2 0x6863d380070f65 0x21fa0d4c0190f81 0x186c19980dd086a) (w 0x11b45bb80930b4e 0x28e2c680a30616 0x2e920d6c43d0d41 0xcdc3a541b595ee))) (q (q (w 0x6c40cc41b98eaa 0x6f6275874a8333 0x95443f843115dd 0x6f600181bc837f) (w 0x1d6a0d8c1b10e9d 0x6c43a541c38032 0xe2c06e41b18006 0x6c60d88ad28393)) (q (w 0x205a0e6c9050335 0x336c218810309ea 0x32520e9ca151982 0x146401e896119de) (w 0xbbc0e981cd0152 0x21e42c6891b0f86 0xf60bc809313f6 0x1f0a026c1c90099)))) (q (q (q (w 0xf466f804d0332 0x59c00181bd15a6 0xf6001874b0362 0x8440e08a2b1479) (w 0x46443f88ab123e 0xbbc57781d30862 0x16344fd891b037e 0x2b3c017404d814a)) (q (w 0x6f401e874b009a 0x1d42026c00302ce 0x59c01e804d0146 0x1360178115007b) (w 0x24e22c85531235 0x301405282310e8d 0x24541d285610ade 0xbbc5a8839708ae))) (q (q (w 0x13401d81a907f2 0xc3a5802f007a 0x1d440598d1e8007 0x59c0268003024e) (w 0xf606080038e4e 0x13600188130e91 0x28e00180b11901 0xcb2054c1f7014e)) (q (w 0x1e4208cc3810086 0x7bc304412782ea 0xa0c12582cf05a6 0x16143f680a901e2) (w 0xbc23685c50912 0x3c401e41678006 0x68c5a481a481e3 0x7dc097819d172a)))))) (q (q (q (q (q (w 0x2c4056863a82eb 0x1d243b483bf0006 0x5e601780230eb2 0x340400586eb0ea9) (w 0x2a43ad80dd0006 0xefc02d82fb02ea 0xbc01187590e96 0xff401e400b82f2)) (q (w 0x2c3a8800301fe 0xc0c7874f02f2 0x29a400d809c8017 0x6d200dc0010042) (w 0x6c06d80a30192 0xc05882fb0106 0x9541df874b0043 0xf204ec74900b6))) (q (q (w 0x1d4400183fd01e6 0x8c3ac809d0147 0x276001818f005e 0xa064c00b0e8d) (w 0x36e04e875b0dd6 0x8ac11782f50239 0x193c152802d0012 0x49a08ec003027a)) (q (w 0x24a404180df0496 0x2dc1bf88e3019e 0x1f743d987e305f6 0x136c2c280db023a) (w 0x1d44011800b077e 0xc04e80c91026 0xbc0118759005e 0x2e3a78003031e)))) (q (q (q (w 0x1e043c9877d05bd 0x1e0a04ecbcb0f36 0x2d1412a805b0042 0x2c1df84db013a) (w 0x1e4c05685e08043 0x27600180b10f02 0x21fc3f6834b067d 0xefc14582551966)) (q (w 0x1e0a056c05b013a 0x16c04e80ad0202 0x8c3ac800b0042 0x1d9433c4021805e) (w 0xbec1e9814f0cd2 0x11b40b3878b0f06 0x1343a8409d89b6 0x8c00583bf013a))) (q (q (w 0x1d6401082b3005e 0xc0c7802f0046 0x28c573874a8043 0x63c010800b00b6) (w 0xbc01187590006 0x1d3c0178acf0e9e 0x8601780770017 0x1d1a026c18f0f65)) (q (w 0x1d2400180b1012e 0x8600583d10042 0x8400581810005 0xf4469c874c8043) (w 0x1d1c010800b0516 0xbc00583d1022a 0x2c4400140218e92 0xc1fa80f080b7))))) (q (q (q (q (w 0x3c4001409d8016 0x27403283ed015b 0x84001800b005e 0x3261f98750813b) (w 0x2740058003015a 0x1a400140218042 0x2ec06140698016 0x136c03283ed007a)) (q (w 0x2c0018021005e 0x136c11e802c807b 0x2c00180210b06 0x1a401e87508043) (w 0x8443280c4805b 0x1a401e8003005a 0xc034803d0192 0x30c001400b8016))) (q (q (w 0x1d1c557870e8043 0xc02d88330016 0xb6001802100ce 0x4fc0c585db0e49) (w 0x245b4802d0fba 0xdc033806300ba 0x1c1e880030042 0x3522010c02f0016)) (q (w 0x1e240c6879911fe 0xbc00583d10042 0x1e1447f87948043 0xbc005817d003e) (w 0x25c5a387da803f 0x2c00180b111fe 0x1d2400f874707a2 0xc55781c4803f)))) (q (q (q (w 0xdac0e2402d8016 0x304233802d0f06 0x7c3a48003015e 0x8401780b90042) (w 0x7e01783d1022a 0x1c433b8d0b0f6d 0xa2c0948c6f049a 0x1e6400888ad19be)) (q (w 0xf440018789031a 0x2e2008c02f0016 0x7c010c3ed07ea 0x4601780030022) (w 0xbc00383b5090d 0x24642c183b3165e 0xb1200fc0110006 0x484603800b02d6))) (q (q (w 0x9cc1b7881f09c6 0x20b44b7830f01be 0xbc003800b00ba 0x1912016c0030b06) (w 0x1c3c4918c3904a6 0x71201ec00b11f2 0x37c01e805b80fe 0x2440048063017e)) (q (w 0x121c5238415085a 0x1c53a8b2f08ce 0xb401780030b06 0x3444fd40118022) (w 0x2fc02d800b0e1e 0xc00883bb0fea 0xbc00f80b90e92 0xa008c0e10ea2)))))))) (q (q (q (q (q (q (w 0x1d4401780110042 0x4407980c68023 0xc0db80118006 0xc5b080b8803f) (w 0x1d4400f8011005e 0x4600180110276 0x440178bb30e9d 0x1d3c5a28748803f)) (q (w 0x2a2010c01f0022 0x84088874904aa 0x6b2010c3bf003e 0x156444f802910b2) (w 0xa1c21a85f717a6 0x11b443f8cb316ee 0xc2c2c688e11796 0x95400580030162))) (q (q (w 0x860108746805b 0x28a01ec8650181 0x2c402540218042 0x443a7404b8006) (w 0x16e0af80028023 0x4c6b181191441 0x35412880dd1a02 0xcca02ec0a90016)) (q (w 0x13c07489291606 0x18540cb865102ae 0x28cc45081090c4a 0xc058805d0246) (w 0x16c00581f7014e 0x1761df82b30022 0x2c402e803302bd 0xce1df80110006)))) (q (q (q (w 0x358c19683791441 0x196c1d780130092 0x19dc33e86bf0ab6 0x163466f81f70096) (w 0x2c400580d50bc2 0xacc1df805b0006 0x2d40af404b8022 0xc00583bf0162)) (q (w 0x20da025c0110096 0x3fc303875b12c6 0x1d443aa800307fa 0x7c010804b0066) (w 0x13cc22b814480bb 0xff4017800b0b0a 0x57c3ad85f50006 0x1d4402e804b0006))) (q (q (w 0x8600f80210066 0x32845d284350e25 0x2c037810501ee 0x1d1a019c30b0b1a) (w 0x116408640218042 0x255c0cf810f0ab2 0x2ddc09b80bc8097 0x1634185846d1792)) (q (w 0x2dc04980030162 0x10f409b405d8016 0xc05889271186 0x2b3c0084063816e) (w 0x21da010c02f0042 0x6c30c4065876a 0x4b408581c71ac6 0xec010821f05f6))))) (q (q (q (q (w 0x4400180b104aa 0x16c0a1802f0016 0x16c4405401b803e 0x3ec0e98d6305b6) (w 0xec058805b06fe 0x744010821f005a 0xc3a8801b0126 0x7c005802f0022)) (q (w 0x25b4223833a805b 0x1dba033c5f112c6 0x242b0856f079a 0xff417a8aa50792) (w 0x1a622b8003104e 0x253c141802d0042 0x6e005801f0036 0xca016c5f31161))) (q (q (w 0x87c2c6846d16ee 0x3f2019c0110042 0x13c19584d505f6 0x8400180b10702) (w 0x1c5a027c0110016 0x843ad804f005a 0xcc3aa80031066 0x1d4400f801b00b6)) (q (w 0x1be019875a809f 0x2c43f4804b1971 0x12e008800b0006 0x84058818300dd) (w 0x7a2037c04b0006 0x1a8a038c021054a 0x1f64152807104ea 0x12c03787e30f3a)))) (q (q (q (w 0xc07780210066 0x1d6c01687488067 0x11b43aa800301de 0x7c027805b0066) (w 0x1d4400d80110042 0x16c279870e805b 0xce017800b0b0a 0x119c3ad80310e91)) (q (w 0x16c00f805d00c6 0x84016803300fe 0xc00887510036 0x1e8c52d84a0803f) (w 0x19414186fd0722 0x209c07983fd00d2 0xc40987a108ae 0x8c00d801f0042))) (q (q (w 0x1c5a010c02f0022 0x840c4879d17a2 0xbc005881300b6 0x1d3400d8003003e) (w 0xe01780110076 0x2e145812b0a79 0xfb408b8219165d 0x185a008c0030766)) (q (w 0x190431f81c700da 0x221417f81fb0156 0x2be40958c990a36 0xc20085788037) (w 0xbec009802a803f 0xe543ac4013808a 0x34c3a440218006 0xae00185fe8047)))))) (q (q (w 0x22da016cbd91421 0x2a22017c0510256 0x2d92018c00304d6 0xce10c833b084e) (w 0x11600883ed1096 0xfb442580610065 0xc08b87270022 0xc08b80448023)) (w 0x3380c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,140203840405625),(3,17114521721),(5,65289926931155452428738601),(7,405370151052550153),(8,118211794501656),(9,3800421138536136515609),(10,4169401049956871249925),(11,12953264180),(12,17114497145),(13,2576143349365575092878768225984536),(14,222656809328665),(15,136903493345433),(16,1745020),(17,16980385856),(18,405365751596392452),(19,247726569559474201),(21,1499176),(22,2576145825246059505514240018685956),(23,34155954762190968970354713),(24,140754468872379),(25,118211795427368),(26,983152),(28,37783064370525570110726185),(29,8120885333),(30,14496768096),(31,463914746983424007),(32,4685981954811332255785),(35,2576145823431785237793468837994500),(38,1144031413609152584),(41,255041945181172799619350069264),(42,118757523587081),(43,100609676443681),(44,2039848),(47,309519165554809381203818651673),(48,118211795853465),(51,77077913344504815601451168),(53,139654487007284),(57,4990005140187978568627219251593241),(58,2693508391777910202393),(59,14429438073),(60,123154966519841),(61,55312968442330208312623145),(62,10268180532),(64,477901680581208796550788677695),(65,4612122909927340032060),(66,4021678473083544305710),(67,38388006895683750760710169),(68,2096512350645002679254472836891758115709878313),(69,1148557009912299735),(70,5608247083309310836769),(71,8322211925),(76,1013416029232005144),(77,508963388110790697),(79,4686022496002326732808),(91,4612194978517702336585),(101,4132570628148563419180),(105,16980385985),(107,68727664771117),(108,138544975421525),(115,1013426472713093184),(117,508942495712141344),(118,16979255381),(137,1017903684128563285),(138,8456708182),(139,11073388584),(141,11611185204),(143,15101239320),(146,9298167925025503092800),(152,495452588758982663),(153,65289926931160952537096247),(154,314473343748102608295335100441),(156,120897083408421898657890354),(160,62129789444141),(163,9372081013107238641757),(164,1117024664419893289),(165,1819489987813892140),(166,1080933187922559062),(168,16643711061),(172,9298239993615932465245),(173,136904298914005),(174,62127776178221),(175,14295441480),(176,959366781020323864),(177,1035897191648772182),(178,6845693992),(180,220455974060076),(182,382849953690755077),(183,963886881912619080),(185,1139528367697019001),(191,1974374),(194,917544),(195,4685981958111477964848),(197,864760405808562240),(198,1008875593884500054),(199,14295834777),(200,594280739471172763566899650624),(202,2576138397605417946854069002158124),(205,38388006967742992052863020),(208,900789202827526216),(211,16710631448),(213,141303955857532),(214,224308761469021),(215,15503646772),(217,990904630581076113),(220,7516782632),(225,14228111481),(226,10805780496),(240,139104395731121),(246,869299194304798760),(248,9445818439365111021713),(249,123709756711065),(255,12282388532),(256,4686036006804967260237),(260,135252816617524),(261,1148557009912258713),(266,103366039732276),(267,19647369106217581253271556),(269,103365100068916),(270,12617809972),(281,118210453495860),(303,4575067281746565644332),(305,103365099290675),(312,12953559092),(317,5192853998652575074272923622055969),(334,121502545084448),(363,123155503390753),(386,132504036884544),(389,572025878663061551),(393,563003285842657312),(398,29319771922438527444525073),(403,807167736395668421063154401286),(409,27381153868),(423,562985690569449504),(436,9445872513899807907892),(457,68010194893611054184792209),(478,12952436760),(485,1040450275608535172),(487,1139537163924963430),(494,122060287959238),(497,136901949841460),(514,10201260087),(516,1148554810687758489),(519,563017027993190445),(527,1801492083522568275),(528,633902377325933420680554405929),(569,633902378359595187678180262087),(602,118761551708325),(621,1892392),(626,1974312),(629,1646632),(630,118211795427461),(633,1116954834894135313),(642,140204713058519),(664,180756777189407978440190402564),(666,963886881375723584),(697,139101174472756),(699,6752071343057886674985),(715,572010484829167641),(763,38388006967750691788636218),(768,1121528813467656345),(770,172882053839338139600781396634314574471192),(779,26373832708),(781,26642268164),(783,213858904293420),(784,27179139076),(788,16979886132),(791,4686036006804967317569),(795,864775246732394560),(800,172882053839338139600892095113155341262872),(802,405365751797891116),(816,3252517),(817,106113677393944),(823,4612194978517299568672),(824,1824026575072108634),(828,26374520908),(829,222105241501740),(830,224854020571180),(861,563017029805154349),(862,26575847500),(864,27381252195),(865,26374619235),(868,572019281995743270),(870,27112816739),(873,9445746393866841956512),(877,140202699579596),(879,11678285876),(881,90712930852872),(882,3285359),(883,140200014921900),(884,139100905013300),(900,12617965620),(916,1117010369560707136),(917,3099300730953233932296),(922,1139528367697231896),(929,3800358077694784905233),(930,9445881489757880590388),(944,136896043286552),(947,1892472),(949,4685756755037546512428),(955,1974392),(957,14905261975772955222054),(996,1121515609998917656),(1012,463922444504809545),(1014,69827377741886),(1020,572025879065534511),(1022,572024230469492798),(1024,8302034751047589240992),(1030,1157562001888608320),(1031,279807697290302658488111005712),(1032,69826370822199),(1036,309519165997400627436425879556),(1038,977365238222078024),(1048,15101255893),(1055,4686036006802416959543),(1056,1153060609002799292),(1058,309521886191296838477745078316),(1076,69825498669118),(1078,222656809082886),(1084,14430150857),(1086,508942496181854240),(1087,69827377725500),(1088,571992890495336480),(1090,571992890495352870),(1093,38388006963242141405921340),(1094,4132570628150711124014),(1095,38387195238940657437827113),(1097,900803498021822473),(1100,405370151052550148),(1102,12282265652),(1109,69827377856604),(1115,508942494772543496),(1116,508960089106333704),(1117,4169401049959085973529),(1120,563017031214440493),(1121,508960090515644448),(1127,9298113876332685008950),(1130,504463087689629740),(1131,224855832338438),(1134,50583374045252),(1135,106115691372596),(1136,572025878663061566),(1146,990895282383364229),(1153,141304224686144),(1156,835656),(1157,14361747481),(1163,4132570628148563394604),(1166,567505785891504204),(1167,4612194985114704756782),(1171,508960090515800137),(1172,563003284903239712),(1177,328789163828887577),(1179,38388006891177951707627582),(1180,4169428067157797052452),(1186,6752080344761731047497),(1192,3800358072196287201305),(1196,495452588557656105),(1200,69827377872990),(1204,4990044759106894406187790411268144),(1211,963886880704634934),(1216,1139543209829236788),(1217,4612194978516494032937),(1219,572025879736934494),(1221,15235055668),(1228,495452589698654246),(1230,16980295892),(1232,1148541614534877394),(1239,118761551708253),(1240,123709555384525),(1243,10268844168),(1245,8855337958878606925848),(1247,633898146602546530435076145214),(1248,328789163828887559),(1253,69827377872958),(1256,563012081197359145),(1257,4169401060404647960601),(1259,382851603159367684),(1260,508960089106317320),(1261,3320796779372851044361),(1264,1837530776884428881),(1266,508942496047636512),(1268,558506283218075692),(1270,572010485097603104),(1274,463924642386993193),(1276,69822679752751),(1283,12953329680),(1288,4685981958111276490793),(1294,103366038814757),(1295,3394583757316889452550),(1304,463909248687333417),(1307,68725651284027),(1310,572024230469156911),(1319,609131789255712054971575377952),(1322,436889300592959505),(1323,2751774725),(1329,69826370846779),(1334,314474553042857120893388791878),(1336,1819489987478298665),(1343,12953509940),(1349,8302034751048126169233),(1351,1783495277937418316),(1357,12953354292),(1361,463901001410486308),(1364,1040453574210543748),(1371,4685981958109330333737),(1380,140204444491929),(1382,38388006873149258003284014),(1396,37782510945688109466484768),(1404,4685968447310448222249),(1405,508960090381033489),(1408,14430150752),(1414,9335178538107838930996),(1422,68725852823612),(1423,224855832584217),(1430,1139537157682937943),(1434,136904097587413),(1437,436884902143926289),(1438,572025878461554743),(1439,4686022496006085025847),(1440,1013432526134952140),(1442,4686035998007800373303),(1444,56629546967087),(1447,15101239497),(1449,572025879736934462),(1454,571992890830938160),(1464,4685981958111276572727),(1467,563017030140936269),(1471,3579051198604076458009),(1478,553996086185402441),(1479,508966136890007593),(1480,314474553079804653336518934574),(1484,4685878360474359619628),(1486,549710667369639997507639894057),(1500,571990141984759834),(1509,572025879535558743),(1512,544997682218082321),(1528,224306882388053),(1529,139104395993140),(1531,1139542655241158743),(1533,33539064520742),(1542,1144030862041358423),(1543,28588912984068),(1544,1144031967324389497),(1549,4649079462212430839852),(1556,4575301497517041647692),(1558,8191327264454791602311),(1560,1892424),(1562,123709689569425),(1566,14363033721),(1571,4990062091780815136696132941717512),(1572,62127776047141),(1574,1974344),(1575,508967237542551600),(1576,14905261978522136944672),(1577,119860794851527),(1581,1842040971433844782),(1588,1648379043718676529),(1593,9076870067985174806567),(1601,463901001410486280),(1603,463918595744276548),(1606,136903627317393),(1607,572008833883758630),(1611,436884902143983641),(1620,328789163828871193),(1621,4685936913316963606569),(1624,14631419981),(1626,4686036006804967137335),(1627,38387564200843729929953321),(1631,572024230469304367),(1633,1787985132931047430),(1634,34088820334630),(1635,46184119304198),(1642,508942496182009897),(1643,68726725271643),(1648,572025879736991852),(1649,314474553079804649486953209911),(1651,563012080190865453),(1654,4612235519709502054408),(1655,563017031214809165),(1656,1819524072808636460),(1658,15101239449),(1663,3800452665382795665449),(1664,218258897035268),(1670,39036152643588),(1672,37936372719621),(1674,16980000820),(1675,10773132748769539981316),(1684,508967235394977837),(1694,436895898267099206),(1701,123705863905296),(1713,3221561349),(1723,69825297080375),(1734,1639378441399410732),(1739,15101304956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x642008c0110e9d 0x63c2728b4509b6 0x2d1439740458042 0x460088021008a) (w 0x46008811f0ea1 0x44022c0030779 0x30b410d80088023 0x2cec233824b038a)) (q (w 0xfb44d787ed10fe 0x13b425a80030766 0xa2c01083b307da 0x263a480110e9e) (w 0x119c5ce88310f9d 0xf2a025c28b0fda 0xfb402584ed07da 0x24008874f0042))) (q (q (w 0x2d1401040098e92 0x19144c1888c8097 0xa445bb8acd086a 0x23844b08cff051e) (w 0xefc236804b0c6e 0x12e00180210b1a 0x22140a981f51439 0x93c06589170246)) (q (w 0x32ac445840f0496 0xc145858d1396 0x16e0108537009f 0x9ec127891f0a91) (w 0x14640e882c316ba 0x272c027846708de 0x169402d860b0fda 0x8402587510b8a)))) (q (q (q (w 0x4400487490516 0x2262004c0450e4e 0x14c041832b0086 0x1d4c1bf82fb190e) (w 0xefc0af8185016e 0x33d43a8824b0e9e 0x87401084db0066 0x3312008c003022e)) (q (w 0x320c0068819042e 0x74409589390136 0x316c041400d8006 0x148437b87010cf2) (w 0x26642348a310512 0x5fc0958cff05f6 0x10e29b8021022a 0x10f404180850b55))) (q (q (w 0x153c29086f70cf2 0x11a451889f51692 0x4ac67f82fb1332 0x14dc02183050006) (w 0xc0108115002e 0x1af40248d008087 0x344444c404593b2 0x2dc5c784f7008a)) (q (w 0xefc3aa81d106fe 0x4408a815f0086 0x1f2021c0210012 0x10e02180458006) (w 0x1d0c6a580670eb5 0xcec0bf839107fa 0x12e0f983fd1362 0x13542f884210f35))))) (q (q (q (q (w 0x5c02587a308fe 0x7cc1fe89b10676 0x30d4545404b8006 0x11fc3aa84f30e1e) (w 0xff44d8833b0eb6 0x1d440af804b03e6 0x2400881150086 0x3382004c7270eae)) (q (w 0xa4427587a91722 0x2d4c28a8987051e 0x4540dc81650042 0x10e54d879a8023) (w 0x203c0018cc714a9 0x145401f828b051e 0x16341bf8cbf16a6 0x136c0018042807f))) (q (q (w 0x45c1df803f026a 0x443a880030042 0x247201fc009030a 0x274c4618929086a) (w 0xc54d404381ca 0x12c021818a8097 0x440c2803f031a 0xc0108009022e)) (q (w 0x156a008c009014a 0x5a4360841f04c6 0x28f4125824f18b6 0x20fc59e88c116a6) (w 0x45c1df858d0516 0xfe08a80030042 0xfc418804b0f2d 0x6140528003022e)))) (q (q (q (w 0x463ab80090022 0x4e201fc34311a9 0x147c37b86e50d86 0x58c2c689cb0fda) (w 0x89c112812b0246 0xefc0108003004e 0x1d2a021c75509aa 0xb2025c74f10f2)) (q (w 0x52200ac951002a 0x10c025831b0a6e 0x2a3a016c0090022 0xc04380a11986) (w 0x6b46bb867c809f 0x22ec4e8804f091a 0x33b404f807306fe 0x15fc58080510b1a))) (q (q (w 0x12ec01080430766 0x335c29d872a8087 0x89c4e587ed126e 0x1442c68ced004e) (w 0x10c3a7404f8006 0x24008804b005a 0x1d5c00480a5022a 0xac019872c8013)) (q (w 0x45c44e81608023 0x20c007402d8006 0x2dc17d832b190e 0x136c3c6878b06fe) (w 0x8743a8824b09ca 0x841df8cf5113a 0xb43938003022e 0x1aa007c0110e9e)))))) (q (q (q (q (q (w 0x1c3a380030b06 0x1d1a003c0090e9e 0x19c457440118012 0xc4c160804d19e2) (w 0x15c373824b069e 0x227431b87090236 0x840ff83bf002e 0xb600787270006)) (q (w 0x1e6c21a85771119 0x11b44a2887f16ee 0x5c2c68bcb0616 0xce00187090496) (w 0x46c01986e70eb5 0x7fc0d78021113a 0x1d4401687270006 0x1c0048011001e))) (q (q (w 0x17c3aa400f823e 0xac0038021189a 0xb6001800f0022 0xce3a9862f0ea9) (w 0x10e3d68b4f0fa1 0x279403d824b0111 0x3134019804303a2 0x6bc02b834f005a)) (q (w 0x24008802b03fe 0x1d240018021000e 0x26001801114fe 0xefc0d780130ea5) (w 0x4401580070012 0x1e3ab8003001e 0x2603086db1669 0x1c9a007c60d0b11)))) (q (q (q (w 0x1a004c0070012 0x13840034011834e 0x1ce459f873a8027 0x24007402d8e5a) (w 0xacc2ba80210b4a 0x56c00384e10022 0x1c1df87c90e9e 0x1d2c01787548013)) (q (w 0x1f3c0728a4e801f 0x293a010c7ab0fb2 0x1e0c3c4878d011a 0xecc0588021001e) (w 0xc26b857507d6 0x139c02c80131062 0x26004874f000e 0xecc3a484b51535))) (q (q (w 0x24003800307d6 0x16400340098e9e 0x862738006801f 0x22da017c15f0e61) (w 0x1d0c095875500aa 0x4c010802f080a 0x135c3a98009001e 0x1004202400f800e)) (q (w 0x3e0038009001e 0x3a010c0210e95 0x443a38009014a 0x263a38009014a) (w 0x24003801f0e4d 0xc371889c801f 0x3c028875503a2 0x24009802b0042))))) (q (q (q (q (w 0x1d2446f83e2801f 0xc0048007001e 0x1ff45c68c28800f 0x1d62004c37f0a2a) (w 0x3e00181170c52 0x21fc467883f02b1 0x247c2d940118b4a 0x51c3f18113146e)) (q (w 0x64c12580110f82 0x1c36f898b043a 0x45c00780030b4a 0x1d5a009c00309ca) (w 0x13940098007000a 0x1e9400d87b8800b 0x1aec32040138f82 0x28dc2c68af90ff2))) (q (q (w 0x1d64009843b022a 0x29b200fc0070a6e 0x2cf4010cd631a1a 0xe400f81630f56) (w 0x1c3ac85370026 0x2c3a940138006 0x6426a8012803f 0x18a2009c00709c6)) (q (w 0x26dc392402f8006 0xc68a81f5110a 0x2a8c0aa81cf006e 0x13543a980190256) (w 0x1c009802f0206 0x1c9c00287570e8e 0xfd426c801e8027 0x1d3c0028727022a)))) (q (q (q (w 0xe401087ac803f 0x103c127819b0f76 0xa2c2c68b3d0022 0x4600180070eb2) (w 0x306c09189c1181d 0x358c5c789d1001a 0x7446278a3706fe 0x443f181470342)) (q (w 0xc00380190eb2 0x46003874c801b 0xb745fd812112d1 0x27a412f84af0afe) (w 0x33545c7815d0ea6 0xdfc020800903a2 0xa2c434874b0eaa 0x358c68640098006))) (q (q (w 0x2e3c0ae89e91a7a 0xc0e885a506fe 0x442d280088043 0x14009801f001a) (w 0x860108cd48013 0x82004c0090229 0x1ed43e3828b10d2 0x1694004817302de)) (q (w 0x1c002801f001a 0x1143ab87470026 0x122c61440058e4e 0x185a004c5151422) (w 0xa418186b114ae 0x3628a812b12b2 0x4e39e80170f3d 0x1d6444784d51659))))))) (q (q (q (q (q (q (w 0xf440038977168a 0x1c00c84e5181a 0x2d144bb401f800a 0x30341e88007001e) (w 0x97a010c0070032 0x2d746bb837f02ba 0x323c09184d902de 0x2fdc5b881d1165a)) (q (w 0x1c5a2828b0eb2 0xa6001846d07a2 0x3032017c03b0f09 0x7c010802f0052) (w 0x7e0038019000a 0x320c46e846913b5 0x23c21d83ab0fd2 0x7e00f87568043))) (q (q (w 0x1c1e880170a69 0x7c00287270006 0x16001801f0026 0x2943c285970f21) (w 0x4ac63440138032 0x2204538877b1022 0x45400fc6ff01ca 0x4405080950c42)) (q (w 0x1c00984e50a6e 0x2fc2014c747000a 0x1a1c0ec402f963e 0xc7446b886d13c2) (w 0x5dc050802f0932 0x22044f682c113f2 0x4408a80e50516 0x22040e8801e8067)))) (q (q (q (w 0x24e4291401f81ca 0x325c0a5814102f6 0x7c3f180eb03a2 0x25431086ff18a2) (w 0x6400880330142 0xa43a380e5000e 0x4e00380050026 0x125424c846b007d)) (q (w 0x1ba44818840803f 0x4c008843101b2 0x2cc00f40298006 0x1d642c680d71156) (w 0x7e01480050a6e 0xcca019c0130e91 0x153446b852b1962 0x27b424c80a106e6))) (q (q (w 0xe7c62983da806f 0x26fc4ce870f08ce 0x38c16a82830ba2 0x159c2ae857301be) (w 0x17f41b4859d0b16 0x5c42ce80370006 0x138c01883690826 0x26040f085fd0236)) (q (w 0xa400f85010066 0x1400880b10912 0x87200fc003000e 0x70a014c003022e) (w 0x1d1c00f8031800e 0x186c68884da803f 0x1af43cd853b143e 0x21a45a989cb0142))))) (q (q (q (q (w 0x22ac27c84f70ed6 0x4943d0879d10fe 0x1c00c84890f46 0x9c401440338006) (w 0x7c00880330006 0x287a014c0050026 0x28430d853b1a22 0x21c3b58a8f1396)) (q (w 0x21fc45580d709ee 0xc3ac87550b1a 0x7c008802901b2 0x1c00c875b000a) (w 0x45c374821c8053 0x11c61840338006 0x5b40124037812a 0xdc24884d90e96))) (q (q (w 0x169421c80090ea6 0x2422004c7550866 0x3b45bf800d801a 0x4401480330eaa) (w 0x960028013003e 0xa401980ed0019 0x345a006c0130022 0x30a4330851318e6)) (q (w 0x2a3c17c84af0afe 0x543a9816d08d6 0x1441bf89271172 0x16944ce8025001a) (w 0xa401980090eaa 0x1c0088013003e 0x643ad8003000a 0x163ab8747000e)))) (q (q (q (w 0x12004c75509c2 0x21f402c400d89ce 0x4e00280090516 0x1d041bf829d0115) (w 0x1d6a00ac4e70e62 0x1d3c00980150416 0x440028759011e 0x843a940138012)) (q (w 0x1d2a00ac74f0e96 0x24009800d0cde 0x323403c40138022 0x164002401f8912) (w 0x74400f80148043 0x2400284d70042 0xb5c008800d0026 0x12009c4890026))) (q (q (w 0x1d12009c013034e 0x1d1a00ac00301ea 0x1d443e40138026 0x843a581d101ca) (w 0x1d1c009800d0012 0x2e645318644801b 0x2ee200fc4330872 0x19ec3258261019a)) (q (w 0x254436861b0d26 0x72c00f849308d6 0x22ec04d818705fe 0xc28a879306fe) (w 0x6ec0d582d8803f 0x2bec503874b030e 0x139c00f8271005e 0x338a00fc0030022)))))) (q (q (q (q (q (w 0x261c100854108d6 0x173c3a5851506fe 0x139c28a801f0b1a 0x345a00fc4d70ea6) (w 0xbfc43680950cca 0xc028812b1176 0x15a42598214804b 0x20343ac8b0d0b86)) (q (w 0xc13884310876 0x5457d87188053 0xa401287b30bde 0x7c27380110e92) (w 0x1426b80210ea6 0x1d1c00680130012 0x26001821c800b 0x2fca006c00307c5))) (q (q (w 0xc3b540138006 0x7e00188de802b 0x2b32010c0030411 0xc13840258006) (w 0xbe00181168053 0x15a00bc003002d 0xc11940338006 0xe0018026806f)) (q (w 0x1ea2013c3f50015 0xfcc00540398036 0x23c3a780270072 0x1d2400780050022) (w 0x6c3984027802e 0x264397800b07de 0x1c01387370e6a 0x440478759000a)))) (q (q (q (w 0x4543f2400f801e 0x23c3a784e10a0a 0x6e00780110eb2 0x1cec3f18ac90fbd) (w 0x3c00d87d1029a 0x3e0088005011e 0x1da00dc0050ea1 0x1d5c02283f30016)) (q (w 0x103c302400b8c02 0xa2c57c851b110a 0xec60887290b1a 0x1ddc09585850032) (w 0x6c0058007002e 0x2e008800f09ca 0x103c2ac81fb1089 0x4ac14588850ff2))) (q (q (w 0x6ec0ab400f8b1a 0xa40f882d51126 0x1c9a00cc60701f2 0x2e0bf87550016) (w 0x23d40d98b411551 0x1d52013c39307e6 0x4c3ac400b8016 0x135400787528027)) (q (w 0x139400980070e9a 0x13843ab80770036 0x1d62007c00b1216 0x8e00d80138046) (w 0x4ac0014039801e 0xfe00584e50077 0x48c28f88d70e01 0xe4e580030252))))) (q (q (q (q (w 0xa0c05882270031 0xfc00883050006 0x3c27284e30072 0xf4408a800b0036) (w 0x30f2001c4e10eae 0xc01a800b800e 0x1ee2001c7470eaa 0xc00d83f30266)) (q (w 0x1ccc07384db000e 0x4ca007c01b000e 0xf443988793103a 0x15046c683c48033) (w 0x187c1bb82dd0dda 0x15442c9812f0c8a 0xa2c69487fd0d92 0x4c01ac5151022))) (q (q (w 0x13ac00d80d30032 0x1400780030eb2 0x22007c4db0ea6 0xbc001883f0496) (w 0x202004c0170e92 0x14dc01481ed1376 0x1cbc5a986630506 0x1ce428a8cb512c2)) (q (w 0xc00780050012 0x652004c4db09d6 0x34a43a6812f006a 0x1c1458cb50d92) (w 0x8c007c0030a2a 0x2c74220401987a2 0x187c00a80250da2 0x20440028ce109f2)))) (q (q (q (w 0x14542c68cef12c2 0x560018b530522 0x1d2c33d813110d9 0x14544088ce109f2) (w 0x6400a8b530522 0x13ac00183d1001e 0x2626d87530012 0x240018ab70ea5)) (q (w 0x4e00d8013001f 0x92c1f98d97004d 0x2f446a5870f19aa 0xc145801b0026) (w 0x4c61887270012 0x4e00984d70eae 0x74414580b30585 0x8c00480130006))) (q (q (w 0x72c0e0867a8027 0x164c112855a802b 0xddc30d89d70d7a 0x48c33d8c49020e) (w 0x5465489330252 0x200419d4015803a 0x30c43d583ef0da6 0xc29b82b30c16)) (q (w 0x3444193401988ce 0x6429880010092 0x1adc5c785f7082a 0x93c62d80df04f6) (w 0x119c66a8ce70586 0x272c30587ed0a32 0xf442e285370b0a 0xa2c15985a50036)))))))) (q (q (q (q (w 0x16340048b3f03a2 0x3a000c0030026 0x1d4a000c0010ece 0x402287270076) (w 0x1b3400a400f8012 0x30c40074015803a 0x14e429d8c468033 0x1fb449b851319ae)) (q (w 0x762c68ced1396 0x1e5400b804f0e65 0x41e88005000e 0x6400180090026) (w 0x8e0228726802f 0x14400e828f0029 0x15fc00c80170046 0x1400784bb095e))) (q (q (w 0xc009800907a2 0x1d5c00580018002 0x22005c0590013 0xf3a007c74b09ce) (w 0x1d6404780e7156e 0x2c004874f09ae 0x1c001801b0002 0xb4203803c800f)) (q (w 0x6c26b8537000a 0x1c00180090b1a 0x1c65b8760800f 0x3c00580090e9e) (w 0x1d3c05280030002 0x1d5c01880018002 0x6000875a800f 0x26841ee856708e5)))) (q (q (q (w 0xfc400085ed08fa 0xc29b85750036 0x1012001c00709ae 0x1d3c00085710812) (w 0xc00380050ea2 0xa0c00640018e8e 0x1601580008007 0x42c182b30041)) (q (w 0x54400840078e9e 0x1384003c0070013 0xc161400b8eaa 0xcc005800703a2) (w 0xe3a480050002 0x24000874f006e 0xc00f800c800b 0x1000a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h11 h14 h15 h28 h39 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have u74 := (R u10 Z459 10)
  have u75 := (R u11 Z512 11)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1268 121),Z2265,Z3307⟩,⟨Z370,(R u78 Z1546 78),Z2420,Z3546⟩,⟨Z823,Z1785,(R u114 Z2790 114),Z3825⟩,⟨(R u21 Z1085 21),Z2029,(R u121 Z3040 121),Z4050⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),Z1352,(R u37 Z2290 37),Z3325⟩,⟨(R u11 Z520 11),Z1583,Z2483,Z3612⟩,⟨Z936,Z1825,(R (R Z2830 u39 39) u53 53),Z3914⟩,⟨(R u21 Z1143 21),Z2054,(R u121 Z3143 121),Z4077⟩⟩,⟨⟨Z151,(R Z1470 u157 157),(R Z2351 u14 14),Z3425⟩,⟨(R (R (R Z614 u74 74) u75 75) u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2610,Z3668⟩,⟨Z980,(R u37 Z1907 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3939⟩,⟨Z1189,(R u10 Z2126 10),(R Z3209 u122 122),Z4123⟩⟩,⟨⟨Z181,(R Z1526 u14 14),(R u78 Z2373 78),Z3491⟩,⟨Z794,Z1727,(R u116 (R u114 Z2684 114) 116),Z3757⟩,⟨(R Z1036 u92 92),(R u101 Z1985 101),(R u121 Z2937 121),Z4019⟩,⟨Z1217,(R Z2220 u75 75),Z3262,Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,Z2269,Z3311⟩,⟨Z400,Z1558,Z2435,Z3551⟩,⟨Z897,Z1796,Z2795,Z3871⟩,⟨(R u85 Z1107 85),(R Z2033 u39 39),(R (R Z3101 u92 92) u122 122),Z4056⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3351⟩,⟨(R (R u11 (R Z533 u9 9) 11) u15 15),Z1592,Z2487,Z3635⟩,⟨Z944,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2841,Z3922⟩,⟨(R u85 Z1157 85),Z2064,Z3178,Z4105⟩⟩,⟨⟨Z157,(R u85 Z1493 85),Z2358,Z3443⟩,⟨Z618,Z1635,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3694⟩,⟨Z989,(R u37 Z1912 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z3966 u15 15) u79 79)⟩,⟨Z1194,(R (R Z2166 u74 74) u122 122),Z3227,Z4130⟩⟩,⟨⟨Z187,(R u78 Z1532 78),Z2383,Z3500⟩,⟨(R (R Z798 u14 14) u15 15),Z1749,(R u116 (R u114 Z2688 114) 116),Z3773⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1995 101),(R u121 Z2941 121),Z4027⟩,⟨Z1222,Z2251,Z3293,Z1222⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u10 Z1305 10),Z2274,Z3316⟩,⟨(R (R Z455 u74 74) u75 75),Z1571,Z2450,Z3602⟩,⟨Z920,Z1808,Z2799,Z3900⟩,⟨Z1128,Z2045,(R u57 Z3112 57),Z4064⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1391 u75 75) u92 92),Z2329,Z3384⟩,⟨Z565,(R Z1605 u79 79),(R u116 (R u114 Z2579 114) 116),Z3644⟩,⟨Z956,(R u37 Z1875 37),Z2851,Z3928⟩,⟨(R u85 Z1167 85),(R (R Z2086 u9 9) u33 33),(R (R Z3183 u58 58) u190 190),Z4112⟩⟩,⟨⟨Z161,Z1507,(R u78 Z2365 78),Z3469⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1654 u92 92),Z2639,Z3742⟩,⟨Z1001,(R u101 Z1933 101),(R u57 Z2924 57),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1200,Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4137⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1538 78),(R (R Z2404 u15 15) u39 39),Z3506⟩,⟨(R u78 Z815 78),Z1753,(R u116 Z2693 116),Z3813⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2000 101),(R u121 Z3026 121),Z4034⟩,⟨Z1228,Z2255,Z3298,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1338 u74 74) u92 92) u122 122),(R u37 Z2281 37),Z3320⟩,⟨(R u10 Z479 10),(R Z1577 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨Z926,(R Z1814 u97 97),Z2815,Z3906⟩,⟨(R u21 Z1133 21),Z2050,(R Z3129 u53 53),Z4070⟩⟩,⟨⟨Z147,(R u21 Z1452 21),Z2340,Z3417⟩,⟨(R u10 Z576 10),Z1614,(R (R u114 Z2592 114) u122 122),Z3661⟩,⟨Z967,(R u101 Z1895 101),Z2862,Z3933⟩,⟨(R u85 Z1171 85),(R u121 Z2102 121),Z3204,Z4117⟩⟩,⟨⟨Z172,Z1518,Z2369,Z3473⟩,⟨(R u78 (R Z720 u74 74) 78),(R Z1658 u92 92),(R u116 (R u114 Z2676 114) 116),Z3749⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u57 Z2928 57),(R (R Z3979 u15 15) u79 79)⟩,⟨Z1205,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3258,Z4150⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1542 78),Z2411,Z3522⟩,⟨(R u78 Z819 78),Z1765,Z2768,Z3821⟩,⟨(R u21 Z1080 21),Z2024,(R u121 Z3036 121),Z4043⟩,⟨(R u57 Z1242 57),Z2260,Z3303,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R u121 Z1271 121),Z2266,Z3308⟩,⟨(R Z375 u136 136),Z1553,Z2425,Z3547⟩,⟨Z883,(R (R Z1787 u33 33) u39 39),(R u114 Z2792 114),Z3854⟩,⟨(R u85 Z1103 85),Z2030,(R u121 Z3041 121),Z4053⟩⟩,⟨⟨(R u1 Z91 1),(R u11 Z1353 11),(R u37 Z2291 37),Z3326⟩,⟨(R u11 Z521 11),Z1584,Z2484,Z3613⟩,⟨Z941,Z1831,(R (R Z2832 u39 39) u53 53),Z3916⟩,⟨(R u21 Z1144 21),Z2057,(R u121 Z3144 121),Z4078⟩⟩,⟨⟨Z154,(R u85 Z1475 85),(R Z2353 u14 14),Z3427⟩,⟨(R (R (R Z615 u74 74) u75 75) u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3670⟩,⟨Z981,(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z3963 u15 15) u79 79)⟩,⟨Z1191,(R u10 Z2135 10),(R Z3210 u122 122),Z4124⟩⟩,⟨⟨Z182,Z1527,(R u78 Z2374 78),Z3493⟩,⟨Z795,Z1730,(R u116 (R u114 Z2685 114) 116),Z3765⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),(R u121 Z2938 121),Z4022⟩,⟨Z1218,(R Z2221 u75 75),Z3263,Z4164⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1293,Z2270,Z3312⟩,⟨Z401,Z1560,Z2437,Z3559⟩,⟨Z900,Z1797,(R u114 Z2796 114),Z3872⟩,⟨(R u85 Z1108 85),(R Z2034 u39 39),Z3105,Z4058⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1388 u75 75) u92 92),(R u101 Z2313 101),Z3352⟩,⟨(R (R u11 (R Z534 u9 9) 11) u15 15),Z1597,Z2488,Z3639⟩,⟨Z945,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2842,Z3923⟩,⟨(R u85 Z1158 85),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4107⟩⟩,⟨⟨Z158,Z1500,(R u78 Z2359 78),Z3445⟩,⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),Z1636,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3696⟩,⟨Z990,(R u37 Z1913 37),(R u116 Z2890 116),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1195,(R (R Z2167 u74 74) u122 122),Z3231,Z4131⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1533,Z2385,Z3501⟩,⟨(R (R Z799 u14 14) u15 15),(R u114 Z1750 114),(R u116 (R u114 Z2689 114) 116),Z3774⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u121 Z2942 121),Z4030⟩,⟨Z1223,Z2252,Z3294,Z1223⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2275,Z3317⟩,⟨(R u10 Z473 10),(R Z1574 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3603⟩,⟨(R u114 Z922 114),Z1810,Z2806,Z3901⟩,⟨Z1129,Z2046,(R u57 Z3117 57),Z4067⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u75 75) u92 92),Z2330,Z3385⟩,⟨(R u11 (R u10 Z566 10) 11),Z1606,(R u116 (R u114 Z2580 114) 116),Z3645⟩,⟨(R Z957 u17 17),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u53 53),Z2852,Z3929⟩,⟨(R u85 Z1168 85),(R u121 Z2093 121),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4113⟩⟩,⟨⟨Z162,Z1511,Z2366,Z3470⟩,⟨(R u78 Z700 78),(R Z1655 u92 92),Z2646,Z3743⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z2925 57),(R (R Z3974 u15 15) u79 79)⟩,⟨Z1201,(R u11 Z2183 11),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4138⟩⟩,⟨⟨(R u78 Z288 78),Z1539,(R (R Z2406 u15 15) u39 39),Z3517⟩,⟨(R u78 Z816 78),(R u114 Z1755 114),(R u116 Z2698 116),Z3816⟩,⟨Z1076,Z2011,(R u121 Z3027 121),Z4035⟩,⟨Z1231,Z2256,Z3299,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1339 u74 74) u122 122),(R u37 Z2284 37),Z3321⟩,⟨(R (R u10 (R Z480 u9 9) 10) u14 14),(R Z1578 u15 15),Z2468,Z3609⟩,⟨(R u114 Z927 114),Z1818,Z2824,Z3908⟩,⟨(R u21 Z1140 21),Z2051,(R u121 Z3132 121),Z4072⟩⟩,⟨⟨Z148,(R u21 Z1456 21),Z2341,Z3418⟩,⟨Z609,Z1620,Z2594,Z3663⟩,⟨Z968,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2863,Z3936⟩,⟨Z1182,(R u121 Z2106 121),(R Z3205 u122 122),Z4120⟩⟩,⟨⟨Z175,(R Z1521 u14 14),(R u78 Z2370 78),Z3475⟩,⟨(R u78 (R Z722 u74 74) 78),Z1712,(R u116 (R u114 Z2677 114) 116),Z3752⟩,⟨(R u116 Z1022 116),(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1206,Z2217,Z3259,Z4152⟩⟩,⟨⟨(R (R (R Z326 u5 5) u15 15) u39 39),(R u78 Z1543 78),Z2413,Z3524⟩,⟨Z820,Z1773,Z2769,Z3822⟩,⟨(R u21 Z1081 21),Z2025,(R u121 Z3037 121),Z4046⟩,⟨(R u57 Z1248 57),Z2261,Z3304,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),Z2267,Z3309⟩,⟨(R Z376 u136 136),Z1554,(R Z2430 u79 79),Z3548⟩,⟨Z894,(R (R Z1788 u33 33) u39 39),Z2793,Z3866⟩,⟨(R u85 Z1104 85),Z2031,Z3052,Z4054⟩⟩,⟨⟨(R u1 Z92 1),(R u11 Z1355 11),(R Z2299 u173 173),Z3327⟩,⟨(R u11 Z522 11),Z1586,Z2485,Z3632⟩,⟨Z942,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2837,Z3917⟩,⟨(R Z1154 u151 151),Z2058,Z3158,Z4103⟩⟩,⟨⟨Z155,(R u85 Z1481 85),(R Z2354 u14 14),Z3428⟩,⟨(R (R Z616 u75 75) u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3689⟩,⟨Z982,(R u37 Z1910 37),(R (R Z2882 u52 52) u184 184),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1192,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211,Z4126⟩⟩,⟨⟨Z184,(R u78 Z1529 78),(R u78 Z2375 78),Z3495⟩,⟨Z796,(R (R Z1735 u33 33) u50 50),(R u116 (R u114 Z2686 114) 116),Z3767⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R u121 Z2939 121),Z4024⟩,⟨Z1219,(R Z2222 u75 75),Z3291,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u10 Z1294 10),Z2271,Z3314⟩,⟨Z404,Z1562,Z2439,Z3598⟩,⟨(R (R Z906 u17 17) u50 50),Z1799,(R u114 Z2797 114),Z3895⟩,⟨(R u85 Z1111 85),(R Z2035 u39 39),(R u57 Z3106 57),Z4061⟩⟩,⟨⟨(R u65 Z117 65),(R Z1389 u92 92),(R u101 Z2317 101),Z3353⟩,⟨(R (R u11 Z537 11) u15 15),(R Z1600 u79 79),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3641⟩,⟨Z946,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2849,Z3924⟩,⟨(R u85 Z1159 85),(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4110⟩⟩,⟨⟨Z159,Z1501,Z2361,Z3446⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),Z1647,(R u116 Z2626 116),Z3697⟩,⟨Z992,(R u37 Z1914 37),Z2909,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1197,(R (R Z2168 u74 74) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4132⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1536 78),Z2388,Z3503⟩,⟨(R (R Z800 u14 14) u15 15),Z1751,(R u116 Z2690 116),Z3810⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),(R u121 Z2943 121),Z4032⟩,⟨Z1225,Z2253,Z3296,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1336 u92 92) u122 122),Z2276,Z3318⟩,⟨(R u10 Z474 10),Z1575,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3604⟩,⟨Z923,Z1811,Z2811,Z3902⟩,⟨(R u21 Z1130 21),Z2047,(R u57 Z3118 57),Z4068⟩⟩,⟨⟨(R Z139 u75 75),(R Z1393 u75 75),Z2332,Z3412⟩,⟨(R u11 (R u10 Z567 10) 11),Z1608,(R u116 (R u114 Z2583 114) 116),Z3649⟩,⟨(R Z959 u17 17),(R u101 Z1889 101),(R Z2855 u117 117),Z3930⟩,⟨(R u85 Z1169 85),(R u121 Z2096 121),Z3188,Z4114⟩⟩,⟨⟨Z163,Z1513,Z2367,Z3471⟩,⟨(R u78 (R Z718 u74 74) 78),Z1656,(R u116 (R u114 Z2674 114) 116),Z3746⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R u57 Z2926 57),(R (R Z3977 u15 15) u79 79)⟩,⟨Z1202,(R u11 Z2185 11),Z3247,Z4139⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1540 78),(R (R Z2408 u15 15) u39 39),Z3519⟩,⟨(R u78 Z817 78),(R u114 Z1758 114),Z2753,Z3817⟩,⟨(R u21 Z1077 21),Z2022,(R u121 Z3028 121),Z4038⟩,⟨Z1235,Z2258,Z3300,Z1235⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z1340 u74 74) u92 92) u122 122),(R u37 Z2285 37),Z3322⟩,⟨(R (R u10 (R Z481 u9 9) 10) u14 14),(R Z1579 u15 15),Z2474,Z3610⟩,⟨(R u114 Z928 114),Z1819,(R (R Z2827 u39 39) u53 53),Z3909⟩,⟨(R u21 Z1141 21),Z2052,(R u121 Z3137 121),Z4075⟩⟩,⟨⟨Z149,(R u21 Z1458 21),Z2343,Z3420⟩,⟨(R (R (R Z612 u74 74) u75 75) u92 92),(R (R Z1627 u28 28) u160 160),Z2606,Z3665⟩,⟨Z970,Z1905,Z2869,Z3937⟩,⟨Z1187,(R u121 Z2109 121),(R Z3206 u122 122),Z4121⟩⟩,⟨⟨Z176,(R Z1524 u14 14),(R u78 Z2371 78),Z3488⟩,⟨(R u78 (R Z723 u74 74) 78),Z1723,(R u116 Z2681 116),Z3755⟩,⟨(R u116 Z1025 116),(R u101 Z1939 101),(R u121 Z2935 121),Z4017⟩,⟨Z1213,(R Z2218 u75 75),Z3260,Z4153⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1544,Z2414,Z3525⟩,⟨Z821,Z1774,(R (R Z2776 u50 50) u53 53),Z3823⟩,⟨(R u21 Z1083 21),Z2026,(R u121 Z3038 121),Z4048⟩,⟨(R (R Z1256 u9 9) u17 17),Z2262,Z3305,(R (R Z1256 u9 9) u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),Z2268,Z3310⟩,⟨(R Z377 u136 136),Z1557,(R Z2432 u79 79),Z3550⟩,⟨Z895,(R (R Z1791 u33 33) u39 39),Z2794,Z3868⟩,⟨(R u85 Z1106 85),(R Z2032 u39 39),(R u116 Z3095 116),Z4055⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u11 Z1358 11),(R u101 Z2304 101),Z3328⟩,⟨(R u11 Z532 11),Z1588,Z2486,Z3633⟩,⟨Z943,(R (R Z1841 u52 52) u164 164),Z2840,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1156 85),Z2060,Z3168,Z4104⟩⟩,⟨⟨Z156,(R u85 Z1487 85),Z2356,Z3430⟩,⟨(R (R Z617 u74 74) u92 92),Z1634,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3690⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1193,(R Z2164 u122 122),Z3225,Z4129⟩⟩,⟨⟨Z185,Z1530,Z2382,Z3496⟩,⟨Z797,(R (R Z1737 u33 33) u50 50),(R u116 (R u114 Z2687 114) 116),Z3769⟩,⟨(R u21 Z1050 21),(R u101 Z1988 101),(R u121 Z2940 121),Z4025⟩,⟨Z1220,Z2250,Z3292,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u10 Z1296 10),Z2273,Z3315⟩,⟨Z405,Z1566,Z2444,Z3601⟩,⟨(R (R Z908 u17 17) u50 50),Z1800,(R u114 Z2798 114),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1112 85),Z2042,(R u57 Z3111 57),Z4063⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1390 u75 75) u92 92),Z2325,Z3375⟩,⟨(R (R u11 (R Z538 u9 9) 11) u15 15),(R Z1603 u79 79),(R u121 (R u114 Z2516 114) 121),Z3642⟩,⟨Z954,Z1866,Z2850,Z3925⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4111⟩⟩,⟨⟨Z160,Z1504,(R u78 Z2362 78),Z3447⟩,⟨(R u78 Z651 78),(R Z1653 u92 92),(R u116 Z2630 116),Z3703⟩,⟨Z995,(R u101 Z1932 101),(R u57 Z2923 57),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1199,(R (R Z2169 u74 74) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4134⟩⟩,⟨⟨Z285,Z1537,Z2394,Z3505⟩,⟨(R u78 Z814 78),(R u114 Z1752 114),(R u116 Z2692 116),Z3811⟩,⟨(R u85 Z1066 85),(R u101 Z1999 101),(R u121 Z2944 121),Z4033⟩,⟨Z1226,Z2254,Z3297,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1337 u74 74) u92 92) u122 122),(R u37 Z2278 37),Z3319⟩,⟨(R u10 Z475 10),(R Z1576 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3606⟩,⟨(R u114 Z924 114),(R Z1812 u97 97),Z2813,Z3903⟩,⟨(R u21 Z1131 21),Z2048,(R u57 Z3124 57),Z4069⟩⟩,⟨⟨Z141,(R u21 Z1449 21),Z2335,Z3415⟩,⟨(R u11 Z570 11),Z1609,(R u114 Z2586 114),Z3651⟩,⟨(R Z962 u17 17),(R u101 Z1891 101),Z2859,Z3931⟩,⟨(R u85 Z1170 85),(R u121 Z2100 121),Z3199,Z4115⟩⟩,⟨⟨Z165,Z1515,(R u78 Z2368 78),Z3472⟩,⟨(R u78 (R Z719 u74 74) 78),(R Z1657 u92 92),(R u116 (R u114 Z2675 114) 116),Z3747⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u57 Z2927 57),(R (R Z3978 u15 15) u79 79)⟩,⟨Z1203,(R u11 Z2188 11),Z3257,Z4140⟩⟩,⟨⟨(R u78 Z293 78),Z1541,Z2409,Z3521⟩,⟨(R u78 Z818 78),(R Z1760 u97 97),Z2767,Z3820⟩,⟨(R u21 Z1078 21),Z2023,(R u121 Z3029 121),Z4041⟩,⟨(R u57 Z1239 57),Z2259,Z3302,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z88,Z1341,(R u37 Z2287 37),Z3323⟩,⟨(R (R u10 (R Z484 u9 9) 10) u14 14),Z1580,Z2482,Z3611⟩,⟨(R u114 Z929 114),Z1822,(R (R Z2829 u39 39) u53 53),Z3911⟩,⟨(R u21 Z1142 21),Z2053,(R u121 Z3138 121),Z4076⟩⟩,⟨⟨Z150,(R u21 Z1462 21),Z2346,Z3424⟩,⟨(R (R Z613 u74 74) u75 75),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2607,Z3666⟩,⟨Z971,(R u37 Z1906 37),Z2875,Z3938⟩,⟨Z1188,Z2117,(R Z3207 u122 122),Z4122⟩⟩,⟨⟨Z178,(R Z1525 u14 14),Z2372,Z3489⟩,⟨Z777,Z1725,(R u116 Z2683 116),Z3756⟩,⟨Z1027,Z1957,(R u121 Z2936 121),Z4018⟩,⟨Z1216,(R Z2219 u75 75),Z3261,Z4162⟩⟩,⟨⟨Z353,(R u78 Z1545 78),Z2416,Z3545⟩,⟨Z822,Z1775,(R (R Z2778 u50 50) u53 53),Z3824⟩,⟨(R u21 Z1084 21),Z2028,(R u121 Z3039 121),Z4049⟩,⟨(R u121 Z1265 121),Z2264,Z3306,(R u121 Z1265 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
