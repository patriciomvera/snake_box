import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2596469 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106115557187765) (lf 3482023) (lf 141838207991812)) (node (lf 117108257235091) (lf 14832771277) (lf 3473751) (lf 117108257235091)) (node (lf 12148088997) (lf 1810525) (lf 131954818023496) (lf 12148088997)) (node (lf 62126769446929) (lf 68727060930605) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 11208302727) (lf 1441187619047702560) (lf 3375401) (lf 11208302727)) (node (lf 10330320810210796666888) (lf 62127843385361) (lf 3178861) (lf 10330320810210796666888)) (node (lf 22542605918217) (lf 139103322218701) (lf 22542605918217) (lf 22542605918217)) (node (lf 1482805) (lf 13577312604388730732592) (lf 1482805) (lf 1482805))) (node (node (lf 79791760605864921497911300) (lf 117111478853765) (lf 3359031) (lf 79791760605864921497911300)) (node (lf 10478020867438598586380) (lf 1744981) (lf 3539325) (lf 10478020867438598586380)) (node (lf 12483674284) (lf 9445746397715736690848) (lf 12483674284) (lf 12483674284)) (node (lf 170428463464470) (lf 8389615707) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 11745239183) (lf 12101532530700077023240) (lf 3424585) (lf 11745239183)) (node (lf 53330676293657) (lf 15101272277) (lf 105564391079976) (lf 53330676293657)) (node (lf 12819243183) (lf 7584161865) (lf 12819243183) (lf 12819243183)) (node (lf 12819325083) (lf 141304224555201) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 4630585349) (lf 139101174472885) (lf 3211529) (lf 4630585349)) (node (lf 117110136316053) (lf 15906611405) (lf 3318163) (lf 117110136316053)) (node (lf 810742502202318980) (lf 53332555767885) (lf 131955623329876) (lf 810742502202318980)) (node (lf 106114751766697) (lf 16980517101) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 13355901063) (lf 141300197728433) (lf 3506473) (lf 13355901063)) (node (lf 1261025489527685128) (lf 132506252353743) (lf 3375473) (lf 1261025489527685128)) (node (lf 10920940892388331929608) (lf 6510338127) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1387137825643986964) (lf 9445818464107210014896) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 84122371432581) (lf 954875284611965060) (lf 3522871) (lf 84122371432581)) (node (lf 999887088542466190) (lf 121510599237829) (lf 116557896908816) (lf 999887088542466190)) (node (lf 11879686309) (lf 15637979301) (lf 11879686309) (lf 11879686309)) (node (lf 106115288703129) (lf 1711436586065559612) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 10134659219) (lf 8560262138234951729288) (lf 3162443) (lf 10134659219)) (node (lf 15100813465) (lf 14564368537) (lf 1376296) (lf 15100813465)) (node (lf 16040583343) (lf 1974505) (lf 16040583343) (lf 16040583343)) (node (lf 68723839311931) (lf 141303419248833) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 3473689) (lf 11074084997)) (node (lf 1677910035) (lf 16040730831) (lf 3473761) (lf 1677910035)) (node (lf 2751782919) (lf 6510321741) (lf 138553498501216) (lf 2751782919)) (node (lf 132504104607913) (lf 1135039063399170220) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 40133852209159) (lf 9445602263833815416992) (lf 3309867) (lf 40133852209159)) (node (lf 7969714099905612644488) (lf 132506252353741) (lf 3252619) (lf 7969714099905612644488)) (node (lf 8560118009301034123428) (lf 1843297) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101716973625493) (lf 1007699) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 92919001391241) (lf 581639) (lf 3440961) (lf 92919001391241)) (node (lf 2214797329) (lf 118761551593620) (lf 92369177608216) (lf 2214797329)) (node (lf 11611185293) (lf 15570862244) (lf 11611185293) (lf 11611185293)) (node (lf 106115288604825) (lf 140754468831452) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 3556941843) (lf 1794255) (lf 3342667) (lf 3556941843)) (node (lf 123705863905425) (lf 1008925627771322520) (lf 1474612) (lf 123705863905425)) (node (lf 62126769446959) (lf 1908905) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362575925) (lf 3195139) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 13221798021) (lf 12953575611) (lf 3391773) (lf 13221798021)) (node (lf 188423) (lf 62128917192781) (lf 3359079) (lf 188423)) (node (lf 96218610196615) (lf 139103322218715) (lf 96218610196615) (lf 96218610196615)) (node (lf 3959857203) (lf 16040706222) (lf 3959857203) (lf 3959857203))) (node (node (lf 22541666230281) (lf 1459208065542299652) (lf 3424565) (lf 22541666230281)) (node (lf 7969822190145161560200) (lf 8855446076609906966672) (lf 3391869) (lf 7969822190145161560200)) (node (lf 163831125229612) (lf 1585320401457250336) (lf 163831125229612) (lf 163831125229612)) (node (lf 103366442524820) (lf 679987) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 7379454313395251101828) (lf 57729796874309) (lf 3547567) (lf 7379454313395251101828)) (node (lf 6509830161) (lf 188022797254678) (lf 116558433779736) (lf 6509830161)) (node (lf 1433647) (lf 1612349146718289958) (lf 1433647) (lf 1433647)) (node (lf 864792845361676440) (lf 17249050849) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 3556941829) (lf 7315529805) (lf 3490133) (lf 3556941829)) (node (lf 29140078370853) (lf 14967087323) (lf 131954281152576) (lf 29140078370853)) (node (lf 62126769446957) (lf 132506789159081) (lf 62126769446957) (lf 62126769446957)) (node (lf 8389140541) (lf 3326211) (lf 8389140541) (lf 8389140541))))) (node (node (node (node (lf 1204359) (lf 139101174472891) (lf 3514795) (lf 1204359)) (node (lf 117110136283283) (lf 15906513101) (lf 3490135) (lf 117110136283283)) (node (lf 11342749829) (lf 68725987057755) (lf 138551887888456) (lf 11342749829)) (node (lf 106114751783081) (lf 62129722466349) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13355786375) (lf 1441187619047604256) (lf 3408169) (lf 13355786375)) (node (lf 10330320810210796666888) (lf 62128917192721) (lf 3309933) (lf 10330320810210796666888)) (node (lf 57727112241189) (lf 139103053717709) (lf 57727112241189) (lf 57727112241189)) (node (lf 11363464594523139899412) (lf 141303419347121) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 84122371432583) (lf 13490495621) (lf 3408183) (lf 84122371432583)) (node (lf 10478164998020239933460) (lf 1531274456545771588) (lf 3383707) (lf 10478164998020239933460)) (node (lf 1417261) (lf 9445746396616225063072) (lf 1417261) (lf 1417261)) (node (lf 170427658059798) (lf 8389615675) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 13892706439) (lf 119311039013001) (lf 3457353) (lf 13892706439)) (node (lf 53330676293649) (lf 123709622493337) (lf 109962437656616) (lf 53330676293649)) (node (lf 11879702671) (lf 7584161833) (lf 11879702671) (lf 11879702671)) (node (lf 1548349) (lf 17248952545) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2483134469) (lf 139101174472877) (lf 3375385) (lf 2483134469)) (node (lf 117110136283269) (lf 6375989319) (lf 3375457) (lf 117110136283269)) (node (lf 1368103) (lf 68725987057749) (lf 138552693194836) (lf 1368103)) (node (lf 106114751766673) (lf 16175177933) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13356032135) (lf 141300197728417) (lf 3522857) (lf 13356032135)) (node (lf 1261025489527668744) (lf 123709085573265) (lf 3457393) (lf 1261025489527668744)) (node (lf 10920940892388331913224) (lf 1576312652513886286) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1387141674136010772) (lf 9445818464106941382832) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 92919001325701) (lf 598087) (lf 3277119) (lf 92919001325701)) (node (lf 999903581619568790) (lf 119311307415701) (lf 123154966773776) (lf 999903581619568790)) (node (lf 12685025453) (lf 15839592644) (lf 12685025453) (lf 12685025453)) (node (lf 12953526453) (lf 1711436585126035516) (lf 12953526453) (lf 12953526453))) (node (node (lf 10403094675) (lf 8560262142083443753096) (lf 3195211) (lf 10403094675)) (node (lf 12953329809) (lf 15101272265) (lf 109963242962996) (lf 12953329809)) (node (lf 8781505959783715618958) (lf 16175145161) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 4094124085) (lf 1157563658807279808) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 13221568645) (lf 4362592315) (lf 3490073) (lf 13221568645)) (node (lf 1677910023) (lf 14966972559) (lf 3490145) (lf 1677910023)) (node (lf 335911) (lf 8389402717) (lf 1835104) (lf 335911)) (node (lf 132503030800529) (lf 7584211023) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 40134925950983) (lf 1613893) (lf 3326251) (lf 40134925950983)) (node (lf 7969822190145161576596) (lf 123709085556881) (lf 3449251) (lf 7969822190145161576596)) (node (lf 8560118005452542083208) (lf 53332690051153) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 103915996881045) (lf 1007667) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 110511187435657) (lf 113812943986823) (lf 3473729) (lf 110511187435657)) (node (lf 4362346521) (lf 990910679573102740) (lf 98966247473176) (lf 4362346521)) (node (lf 15906218149) (lf 15839297700) (lf 15906218149) (lf 15906218149)) (node (lf 12953526441) (lf 140754468831420) (lf 12953526441) (lf 12953526441))) (node (node (lf 3556974613) (lf 14631420108) (lf 3375445) (lf 3556974613)) (node (lf 123708011454617) (lf 6376104027) (lf 109964048269376) (lf 123708011454617)) (node (lf 35737416605737) (lf 15638012073) (lf 35737416605737) (lf 35737416605737)) (node (lf 68723839311925) (lf 3227907) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 2617319431) (lf 12953575599) (lf 3490077) (lf 2617319431)) (node (lf 10268893331) (lf 53331750395921) (lf 3408231) (lf 10268893331)) (node (lf 11678310534) (lf 139103053766869) (lf 11678310534) (lf 11678310534)) (node (lf 3557187603) (lf 1974385) (lf 3557187603) (lf 3557187603))) (node (node (lf 40133852274697) (lf 117111747322053) (lf 3473717) (lf 40133852274697)) (node (lf 1270064576834265106) (lf 696403) (lf 3416479) (lf 1270064576834265106)) (node (lf 1433773) (lf 1585320401323032608) (lf 1433773) (lf 1433773)) (node (lf 101167217803412) (lf 2105561) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 112161729912964) (lf 12101532530700077023300) (lf 3178821) (lf 112161729912964)) (node (lf 6510092321) (lf 188021991850006) (lf 123155503644696) (lf 6510092321)) (node (lf 4228259887) (lf 1612345847780524070) (lf 4228259887) (lf 4228259887)) (node (lf 4228358203) (lf 17249050817) (lf 4228358203) (lf 4228358203))) (node (node (lf 5704425477) (lf 6241755205) (lf 3539285) (lf 5704425477)) (node (lf 29139809902597) (lf 14832853147) (lf 1572928) (lf 29139809902597)) (node (lf 35737416572945) (lf 15638012073) (lf 35737416572945) (lf 35737416572945)) (node (lf 4094074925) (lf 3350935) (lf 4094074925) (lf 4094074925))))) (node (node (node (node (lf 9798992004) (lf 139100906021045) (lf 3547567) (lf 9798992004)) (node (lf 99516071190661) (lf 14832738501) (lf 3539287) (lf 99516071190661)) (node (lf 11611185285) (lf 6510321755) (lf 1638472) (lf 11611185285)) (node (lf 106114751783057) (lf 1639371844329504812) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 13355835527) (lf 1441187618913386528) (lf 3424553) (lf 13355835527)) (node (lf 1261025489527685140) (lf 123709085573321) (lf 3211631) (lf 1261025489527685140)) (node (lf 10920940892388331929636) (lf 1826911) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1387141674136125476) (lf 141303419117745) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 92919001325703) (lf 14295867589) (lf 3473719) (lf 92919001325703)) (node (lf 10478164998020239884300) (lf 1531274456545771540) (lf 83572547584016) (lf 10478164998020239884300)) (node (lf 4094042157) (lf 15906709701) (lf 4094042157) (lf 4094042157)) (node (lf 170428463366166) (lf 2072701) (lf 170428463366166) (lf 170428463366166))) (node (node (lf 6493974569610265067656) (lf 8560262142083443769540) (lf 3490121) (lf 6493974569610265067656)) (node (lf 10805780625) (lf 14564368585) (lf 123156577386536) (lf 10805780625)) (node (lf 16040468655) (lf 7047028777) (lf 16040468655) (lf 16040468655)) (node (lf 35738222026805) (lf 17248952513) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 4630683653) (lf 139100905971885) (lf 3408153) (lf 4630683653)) (node (lf 954846693886673028) (lf 14027448519) (lf 3408225) (lf 954846693886673028)) (node (lf 3154452519) (lf 6510321749) (lf 1736788) (lf 3154452519)) (node (lf 132504104607917) (lf 16980484301) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1122313) (lf 9445602264933595545760) (lf 3244331) (lf 1122313)) (node (lf 101715631349909) (lf 123709085556937) (lf 3482023) (lf 101715631349909)) (node (lf 128104447385737) (lf 15101321435) (lf 128104447385737) (lf 128104447385737)) (node (lf 103916265447589) (lf 9445818463007429755056) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 110511187370117) (lf 4899528711) (lf 3375425) (lf 110511187370117)) (node (lf 999903581619536014) (lf 120960776315076) (lf 131951059927056) (lf 999903581619536014)) (node (lf 15906250925) (lf 15839592612) (lf 15906250925) (lf 15906250925)) (node (lf 12416622761) (lf 141304224653501) (lf 12416622761) (lf 12416622761))) (node (node (lf 1220629) (lf 181425459019852) (lf 3244363) (lf 1220629)) (node (lf 15101075617) (lf 15101272217) (lf 131953475846196) (lf 15101075617)) (node (lf 1450033) (lf 16175145129) (lf 1450033) (lf 1450033)) (node (lf 8389107771) (lf 3162371) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 11074183301) (lf 4362592303) (lf 3522841) (lf 11074183301)) (node (lf 204823) (lf 62128917192783) (lf 3514795) (lf 204823)) (node (lf 385063) (lf 8389369941) (lf 1966192) (lf 385063)) (node (lf 132504104607889) (lf 7584210991) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 22541666164741) (lf 46734412161093) (lf 3375413) (lf 22541666164741)) (node (lf 7969822186296669536392) (lf 132506252353737) (lf 3219847) (lf 7969822186296669536392)) (node (lf 8560118009301034123400) (lf 1585320401457348688) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 846777897163456660) (lf 811091) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 110512261177481) (lf 1646665) (lf 3506497) (lf 110512261177481)) (node (lf 6509830169) (lf 6375923735) (lf 105563317338136) (lf 6509830169)) (node (lf 12684992653) (lf 7047012391) (lf 12684992653) (lf 12684992653)) (node (lf 12953526425) (lf 140754468700348) (lf 12953526425) (lf 12953526425))) (node (node (lf 5704458261) (lf 5436448837) (lf 3391829) (lf 5704458261)) (node (lf 1008911880453030032) (lf 6376087635) (lf 116561118134336) (lf 1008911880453030032)) (node (lf 62125695672361) (lf 16175145161) (lf 62125695672361) (lf 62125695672361)) (node (lf 4362575917) (lf 3252619) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 4764803079) (lf 1581121) (lf 3522845) (lf 4764803079)) (node (lf 10268893319) (lf 62128917192777) (lf 3457383) (lf 10268893319)) (node (lf 1384489) (lf 123709890928845) (lf 1384489) (lf 1384489)) (node (lf 483379) (lf 13577312605488510992432) (lf 483379) (lf 483379))) (node (node (lf 40134926016521) (lf 13758963909) (lf 3506485) (lf 40134926016521)) (node (lf 119859250946194) (lf 745555) (lf 3441021) (lf 119859250946194)) (node (lf 1532077) (lf 123710025212113) (lf 1532077) (lf 1532077)) (node (lf 4228177943) (lf 2105529) (lf 4228177943) (lf 4228177943))) (node (node (lf 9731956871) (lf 12101424440460528091144) (lf 3293509) (lf 9731956871)) (node (lf 35736342700049) (lf 188022797156374) (lf 131951596797976) (lf 35736342700049)) (node (lf 4228243495) (lf 1612349146718060582) (lf 4228243495) (lf 4228243495)) (node (lf 8254873627) (lf 141304224686305) (lf 8254873627) (lf 8254873627))) (node (node (lf 5704687637) (lf 7315497029) (lf 3359063) (lf 5704687637)) (node (lf 1315075283132653572) (lf 14967070875) (lf 116561655005256) (lf 1315075283132653572)) (node (lf 62126769446953) (lf 1941613) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723570810925) (lf 3416479) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 1409359877) (lf 106115557138605) (lf 3383707) (lf 1409359877)) (node (lf 117108257235077) (lf 15906480325) (lf 3244383) (lf 117108257235077)) (node (lf 12148056197) (lf 8389369947) (lf 123159530176596) (lf 12148056197)) (node (lf 132504104607919) (lf 1639378441399271468) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11208417415) (lf 106115557171361) (lf 3457321) (lf 11208417415)) (node (lf 1261021641035644936) (lf 114912858284177) (lf 3285391) (lf 1261021641035644936)) (node (lf 10920940888539839889416) (lf 6510338139) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1387141674136125460) (lf 9445818464107210014928) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 110511187370119) (lf 14295801989) (lf 3506487) (lf 110511187370119)) (node (lf 855771900466610318) (lf 1531270608053633044) (lf 109960827043856) (lf 855771900466610318)) (node (lf 7315267629) (lf 15906709669) (lf 7315267629) (lf 7315267629)) (node (lf 106115288703145) (lf 1711436586065690684) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1543675923) (lf 7969930299079227113608) (lf 3539273) (lf 1543675923)) (node (lf 12953329817) (lf 119311307448473) (lf 131952670539816) (lf 12953329817)) (node (lf 12819226791) (lf 62129453998121) (lf 12819226791) (lf 12819226791)) (node (lf 4362575931) (lf 17248821441) (lf 4362575931) (lf 4362575931)))) (node (node (node (lf 10000343173) (lf 1135012671898730668) (lf 3424537) (lf 10000343173)) (node (lf 1237015) (lf 14966989007) (lf 3440993) (lf 1237015)) (node (lf 3154452519) (lf 68725987057741) (lf 131956428636256) (lf 3154452519)) (node (lf 106114751733905) (lf 16980484269) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 22541666164743) (lf 9445602264933327044768) (lf 3260715) (lf 22541666164743)) (node (lf 119307817394325) (lf 114912724066449) (lf 3539313) (lf 119307817394325)) (node (lf 6789194545579406164104) (lf 15101321423) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 103916265447573) (lf 1007715) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 110512261111941) (lf 647239) (lf 3408193) (lf 110512261111941)) (node (lf 1318945) (lf 120960776315028) (lf 1179664) (lf 1318945)) (node (lf 12684992677) (lf 129757942939812) (lf 12684992677) (lf 12684992677)) (node (lf 12416622745) (lf 141304224522429) (lf 12416622745) (lf 12416622745))) (node (node (lf 29138736029715) (lf 1794253) (lf 3293515) (lf 29138736029715)) (node (lf 106113677861009) (lf 14564270233) (lf 138550545711156) (lf 106113677861009)) (node (lf 62125695688745) (lf 1908937) (lf 62125695688745) (lf 62125695688745)) (node (lf 35738221977645) (lf 3187075) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 13221666949) (lf 1432179870104240174) (lf 3293467) (lf 13221666949)) (node (lf 188435) (lf 53331750395977) (lf 3539297) (lf 188435)) (node (lf 319495) (lf 123709890978005) (lf 2064508) (lf 319495)) (node (lf 434227) (lf 1648379043718479918) (lf 434227) (lf 434227))) (node (node (lf 40133852209157) (lf 46734143692805) (lf 3391797) (lf 40133852209157)) (node (lf 7969822190145161576584) (lf 8855378520966094717072) (lf 3375485) (lf 7969822190145161576584)) (node (lf 8560118009301034107016) (lf 1585320401457348640) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 103366442524836) (lf 811059) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 110512261243017) (lf 40136939708425) (lf 3522881) (lf 110512261243017)) (node (lf 4362346513) (lf 188022797254726) (lf 109961363914776) (lf 4362346513)) (node (lf 15906349229) (lf 1612349146718289990) (lf 15906349229) (lf 15906349229)) (node (lf 12416524441) (lf 17249050865) (lf 12416524441) (lf 12416524441))) (node (node (lf 46732801155093) (lf 6241787981) (lf 3473749) (lf 46732801155093)) (node (lf 1351717) (lf 8255135771) (lf 123158187999296) (lf 1351717)) (node (lf 35737416605713) (lf 16175145129) (lf 35737416605713) (lf 35737416605713)) (node (lf 68723839311917) (lf 3293443) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 10134560903) (lf 1441187619047702576) (lf 3227941) (lf 10134560903)) (node (lf 1253401) (lf 53331750363153) (lf 3539303) (lf 1253401)) (node (lf 26940786663461) (lf 139103322218709) (lf 26940786663461) (lf 26940786663461)) (node (lf 417811) (lf 13577312605488242360368) (lf 417811) (lf 417811))) (node (node (lf 40134926082057) (lf 14295834821) (lf 3522869) (lf 40134926082057)) (node (lf 6241394709) (lf 679955) (lf 3506557) (lf 6241394709)) (node (lf 1532079) (lf 9445746397716005191840) (lf 1532079) (lf 1532079)) (node (lf 170428463464486) (lf 140753059381432) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 96216999387271) (lf 12101532526851584983048) (lf 3408201) (lf 96216999387271)) (node (lf 53328528744465) (lf 123709622493385) (lf 1245208) (lf 53328528744465)) (node (lf 11879702695) (lf 1908841) (lf 11879702695) (lf 11879702695)) (node (lf 12819341499) (lf 141304224686273) (lf 12819341499) (lf 12819341499))) (node (node (lf 99516071190675) (lf 14027432133) (lf 3408215) (lf 99516071190675)) (node (lf 99517413531813) (lf 122060556427418) (lf 123158724870216) (lf 99517413531813)) (node (lf 62125695639569) (lf 68727060930637) (lf 62125695639569) (lf 62125695639569)) (node (lf 8389107765) (lf 3449251) (lf 8389107765) (lf 8389107765))))))
set_option maxRecDepth 65536 in
private def p2596469 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5a28cc24b05ad 0xb6228dc24f0652 0x1dc0d3451d8576 0x130c23e451f832e) (w 0xd6c1db81c28a43 0x1004201849d088e 0x44c16e84810906 0x1102200c24b06ca)) (q (w 0x70420585238986 0x12e2292c197014a 0x14a624685278976 0xf42295c0950149) (w 0x1484205452d8712 0x14c619682728a5f 0xb12299c3b905b1 0x1cc0d345358576))) (q (q (w 0x14e61dc81f10a6f 0x13ba270c1d709c1 0x2da277c4ed0712 0x86c0a0453b81d2) (w 0x39c05b42198432 0xbbc17684fe8437 0x135c17584da8a7b 0x12ec20c453d8a7a)) (q (w 0x14fe04482ce8833 0x11ca2a0c37b077d 0x113a2a1c47d0986 0x75427045458976) (w 0x14141ba851489c3 0xf6c27d4547877e 0x130c24545498a2e 0x153625984388a97)))) (q (q (q (w 0x153e24e84ad0901 0x11d22a8c5230869 0x155624685538976 0xb5c23ec54b08f9) (w 0x155e24a84928a97 0x156e19c855988aa 0x77617b81dd0175 0x138426881d309a9)) (q (w 0x8ee11d82cc85ef 0xefa270c5230899 0x6240a0455d86ea 0x158617784ea8abf) (w 0x6a22b1c441037d 0x65c0d14565832e 0x106e201841a8347 0x159e27880890a19))) (q (q (w 0x11ba2b4c101036d 0x4e413684310912 0x15b610483d48ad7 0x10ca2b7c1e307a9) (w 0x10da219c13907f6 0x125421e45718976 0x6a42bac4790ae7 0x15562aa833a8aef)) (q (w 0x4da2bcc49508f1 0x130c24c457b8322 0x10c621881388933 0x4d2261c2fb067d) (w 0x8821bcc3790322 0x153425e457d89c2 0x7fc1e481a70a9b 0xf222bfc0730626))))) (q (q (q (q (w 0x8fc168454d8a9a 0x160e1be834c8b03 0x12e2141c2830695 0x161611085458a8a) (w 0x161e21b84bb0845 0x89421284b308a1 0xa1c1c84589824a 0x163611f83508b17)) (q (w 0x7fc189854d0349 0x163e17285808a9b 0x11822c8c0f70249 0xfca230c48f0966) (w 0x123e000842d0962 0xd2c1a881530721 0x165610681408b27 0x1652212c4b30849))) (q (q (w 0x12e41e44205840a 0x14a41e4459587fa 0x70a2ccc33b0b2f 0x692220c4070882) (w 0x12ec22f459b832e 0x101c2b1445f88ea 0x158e1c6834a880f 0xfe22cec197037d)) (q (w 0xe8c2c543f987f6 0xd3409b8351029a 0x120a1fdc1cd0202 0x162e2238483892a) (w 0x116e1f7845b0471 0xb122cfc26d08d2 0xcea2d0c30d00fa 0x152c19b45298a52)))) (q (q (q (w 0x16162c283c88a97 0xcda2d1c29d0675 0x162c0e145978b2e 0x10a424a84648b17) (w 0x1696094826108cb 0xb1220ac4050829 0x12f423c83c90762 0x10e421e83ff0806)) (q (w 0xfd41f9800087ff 0xfbc250838487e7 0x10aa1f7c26d08d2 0x100e09483f5880a) (w 0x972215c4050891 0x159212ec33b08c2 0x101421f443980ee 0x11262478138887f))) (q (q (w 0x4e21ffc3ff034d 0x11b4136442d885a 0x11a6100814088c3 0x133a236c5450795) (w 0xec41e44479853e 0x11d425c82c3091f 0x12b4255447587fa 0xe84255c4910943)) (q (w 0xf5c28a44bd8676 0x12ec20645658a2e 0x101425744bb886e 0x118a202c4570742) (w 0x12be2088463895a 0x131e14e82a3098d 0xb0a2d3c5530819 0x12b421343098612)))))) (q (q (q (q (q (w 0xfb22d4c411084f 0xb6a1f6c00108b6 0xaec04a852b0a5e 0x162e2c582da88b7) (w 0xb142d5c5a70149 0x169e2d382c48b5b 0x70a207c4b3081d 0x91c1a844b3832e)) (q (w 0x15f62be859c8b5f 0x16c60d383b30791 0xff61fe84370972 0x69a21bc1f30af9) (w 0xce225cc4130ae6 0x2a22b9c2dd08fa 0x91c16944af895e 0x15f611f82cc848f))) (q (q (w 0x16c625f843d0b61 0xaec18685550b41 0x16ce0eb83be8aab 0xffe0ff807d07fd) (w 0x133c2dac05109d1 0x11f419a45b78172 0x125422a82248b73 0x892249c33b0926)) (q (w 0x81c234417b82f6 0x4ec09f820e88d3 0x83e2a881a6827f 0x71611184e10389) (w 0xffa12fc46504bd 0x11960cb83ff862a 0xd9c09485a90155 0xdbc1df44e1807e)))) (q (q (q (w 0xb6c1da83568aa3 0x8b40c2846886af 0xc5429a45bb845e 0xb322dfc0750b7b) (w 0xd1c0db45c1863e 0xf4a2e1c3bf07a6 0xc5416245c5829a 0x14742a182c48b8f)) (q (w 0x28e2d380a28b93 0xb6a2d3c021016d 0xaec12585350a86 0xd0a2e5c08f0a87) (w 0x14122e6c321055a 0x63410c45cf86de 0x12722e8c22d0462 0xaa41a0449d895a))) (q (q (w 0x174e1a482d0895b 0x3e05b800f0165 0x11a410c815f045d 0x62c10c45d5840e) (w 0x5aa2ebc22d0462 0x175410c818500c2 0x1862eb820708d2 0x3320b5c38907a5)) (q (w 0x22416845d5864a 0xfe61fc80008bb3 0x176e28a817f099d 0xeb22eec369077d) (w 0x116422b45df86d6 0x13140bf84dc88af 0x3b410c822e8bc3 0x179618f82ce8bc7))))) (q (q (q (q (w 0x179e10582030281 0x17222f4c07d0b8d 0x4c16845c98576 0x17ae04380b90027) (w 0x15722f6c34507a1 0x63411845ef85d6 0x8240dc45f1840e 0x17be1f185ee8be7)) (q (w 0x175a106c20d0b89 0x3ac03045c581d6 0xfde1fb800080c3 0x4e2000c3f10001) (w 0x11ac1364139885e 0x10be237826c87e3 0x104a136c47104d9 0x116420e4413892a))) (q (q (w 0x625a8000883b 0x107a1f8c4b507e1 0x129c09c441f8962 0x105e24484168273) (w 0xfda22cc48908b9 0x122421743f78912 0xfee1b883fa885f 0x3ec0cd81990891)) (q (w 0x113a0ccc1ab034e 0xc54112819b87fa 0x6ea1fec07d03e2 0x6140a0445d8202) (w 0xa6413641858316 0x5f4112418b852a 0x10bc251838688d7 0x3dc016812a870f)))) (q (q (q (w 0x11c6089835a88df 0x70a133c25304cd 0x4e422541118222 0xf2209cc1db042e) (w 0x7b60f681db8786 0x76a0a2c1450795 0x8240db41db83d2 0x5160a38144842f)) (q (w 0x103e20784510441 0x127a225c5a9024d 0x7e42c244898856 0x156419b44958626) (w 0x12c620980a0894f 0x12d609485a90151 0x1842dd816908d1 0xcda030c0eb0b8a))) (q (q (w 0x61c0a045598626 0x148c0e0418d831a 0x20c0024585889a 0xe0423682248b77) (w 0x44c0e2446d83ee 0x175e04182d0838b 0x128a2fac4250b21 0x8e61c2823908b2)) (q (w 0x45610a8115037d 0x8921c2c1170385 0x42c09a445982ee 0xf1e0f983c68947) (w 0xd022aec2e50ab9 0x2e22fbc32f054a 0xb62026c04d010a 0x2e223ec33708fa))))))) (q (q (q (q (q (q (w 0xa8c25e40498092 0x17ee04e80b68bf3 0xcea2fec04301ca 0x2e21cfc39f0956) (w 0xf2a00fc0b3003e 0x36c2aa44ab8a52 0xebc12c835a8a53 0x127424583c9066a)) (q (w 0x1204290852708ea 0xc2c15d851908fe 0x153c1ad42598496 0xb7e16f857c8aab) (w 0xd5e290849906ad 0xc0c19382bd08f9 0x7dc0a282248afb 0x17fe15a8340828b))) (q (q (w 0xbce17982f50589 0x69a17ac09505b5 0x1cc0524601832e 0x1816074833e8c07) (w 0x69a303c575034d 0x54c084460980fa 0x74407380b28c17 0x183e07380b88c1b)) (q (w 0x8b2308c371077d 0x72c0dc461381ce 0x185e17085e48c2b 0xefa2c2c5850441) (w 0xbb40ea861987ce 0x181618086048c37 0x130a30ec06d034d 0xc041e842fd85fa)))) (q (q (q (w 0xc6417f44c38712 0x187e30382c685ff 0xb32310c23f04c9 0x55c1c8427f84fe) (w 0x18960ea83be8c47 0x882313c2110195 0xad4135462981b6 0x18b604085808c57)) (q (w 0xd42317c0890375 0x25417b42cb8596 0x18ce03b852a8c63 0x12299c5330385) (w 0x157a31ac07f010a 0x64084455f8306 0x18e61eb852c8c6f 0x2f223ac30b08e9))) (q (q (w 0xab413941e183c2 0x78406442a5854a 0xba404082d083c3 0x8ee18e823a8c77) (w 0x107c04c811101f9 0x18f6218842d07ee 0x1762207c40f0149 0xd242ec463f85d2)) (q (w 0xe405546418c5e 0x191610485688c87 0x922323c0e70461 0x6c42c04287850e) (w 0x192e18585348c93 0x71e0e382010ad1 0x14b2326c2eb077d 0x744309464f87ba))))) (q (q (q (q (w 0xa3e147834283a3 0xea41d682910731 0x92600c82488733 0xe42309c31f05bd) (w 0xb9c31646518512 0x194e140827e8c5b 0x17ca317c1cf0c5d 0x36c24a45f38396)) (q (w 0x11b60bc846c892b 0x190232ac5210a31 0x14ca320c2e9039e 0xbd2299c5230a42) (w 0x14be12580a70a5e 0x196604a8657807e 0xd2c1a682850491 0xb6a124c3890c72))) (q (q (w 0x24612582bf0122 0xb6a32dc0950a85 0x22c2dd465d8496 0x25c0cf81c28117) (w 0x1260428048833f 0x16ee0e4808908b9 0x27404dc09b0009 0xa8c14f85008cbf)) (q (w 0xa3e147833e8cc3 0x142206ec0dd08b1 0x9b222cc50b07ae 0x36c2ac43f987f2) (w 0x416082834e8ab3 0x1186194832708c1 0xfe2304c1f10c11 0x2540e043f9846a)))) (q (q (q (w 0x44c2ce4663832e 0x199e1c0856a8ccb 0x96a326c36f0c99 0x161c0d246698496) (w 0x254299412b8256 0x70c1dc82f48b0f 0xd3431b834a8cd7 0x19be04b82d88cdb)) (q (w 0x169a338c0810165 0xe542b54027804e 0x19ce290865c8b4f 0x2da253c4a70449) (w 0x6c33546758086 0x15aa00dc095003a 0x760ad81770426 0x692335c09907e5))) (q (q (w 0x10fc10f859d023e 0x29a08fc4570856 0x167a017c02f0126 0x29c145800904ae) (w 0x9ec28e82f305b6 0x2615d82c5058e 0x1210fc3e107a9 0xe242ef4257808e)) (q (w 0x8241f082308517 0x5d40b7842c85e7 0xb1c13d83ec82df 0x7ec0d54175858a) (w 0x44c0e1427b81f2 0x1476089835c87db 0xcea0b7c19d02dd 0x3b426d459d81b2)))))) (q (q (q (q (q (w 0x23c32e45df81ce 0x19e610a84308cef 0x46a33dc07509bd 0x157c117467d808a) (w 0x18c0f080cc8cff 0xecc0d24063813a 0x7940f78430813b 0x27604e83c8819b)) (q (w 0x78604c824d05b5 0x4da0b2c1650409 0x4040e383730abe 0x8c40c48218838f) (w 0x157c2f141d183a2 0x4d20f2c20b0406 0x8dc1fc41ef86da 0x4b609680b885b7))) (q (q (w 0x15021b6c54f0cb9 0x155417a43f985d6 0x34c2d585c685eb 0x155606985ac8a9f) (w 0x154c20984830011 0x15a2241c443088e 0x4cc09b815f040a 0x40402b837302bf)) (q (w 0xdce04b82da840b 0xddc2b4c3e3077d 0x171e02280048b57 0x1a061f281f909f5) (w 0xdc41a882870699 0x40422e80850582 0xbbc1fd83be8d07 0xfee341837b00ae)))) (q (q (q (w 0xdca342c02d0a75 0x146c32e825b064e 0xaec0f0824b0a32 0x6d41e6834c83c3) (w 0x57e080815e8a37 0x8161fd82050d05 0xd441a68017050d 0xdc408080178376)) (q (w 0x93c2b942878582 0x16b21fdc329052a 0x8f431145738616 0x6dc341c351069a) (w 0x1a1e080837b0bde 0x153a333c37f0ccd 0x1b415d8511012a 0x2542b985168a9f))) (q (q (w 0xaec26f854f01c2 0x153e22e806d0d0e 0x132c18a80d10145 0x2540e3802d00aa) (w 0x1b415d851109ee 0x28c06f84ce8a23 0x13ec0e3802d00aa 0x137c288830d012a)) (q (w 0x1a1c22e806d0a9e 0x28e14382050576 0x189a0e3c3d907f1 0x25423e840f064a) (w 0x1ac03481b703c6 0x384186808d01ea 0x1b415d82c1043a 0x1a410b84fa80d3))))) (q (q (q (q (w 0x71c26f851308ba 0x28c0af804f00aa 0x814143837b0202 0x1a60a7823080ab) (w 0x13c2035c0ed0bc6 0x154c2df405580aa 0x1842046c65d08fe 0x5c411140a385da)) (q (w 0x13c40e6805481eb 0xaec03a855480ab 0xbbc2a0415f812a 0x8b41c78218838f) (w 0x3b40f2820587a6 0x104c2bc800883cb 0x2621a843d0a42 0x119402a42178a3e))) (q (q (w 0xa1e2ea82d68447 0x85e03b8095042d 0x292111c2230a2d 0x15d4304438f8976) (w 0xaec207c1970b42 0x148423181e088bb 0x4e20f0c47308ee 0x16e428c447782ba)) (q (w 0xa8c19d4511853a 0xac615883428a33 0x18ca2a7c2eb0bfd 0x147a2aac47b082a) (w 0x75c05145738976 0x15d60f882168147 0x11da0e3c1d7038d 0x11de33181c303fa)))) (q (q (q (w 0x2d22d0c2f1077d 0x85422445b9805a 0x84c33c44498426 0x80c10c867e8bab) (w 0x74607381d10416 0x17fe18680d50b59 0x189e11183d90a25 0x1522294c29d0a51)) (q (w 0xaec02a83c5081e 0xd02111c2230c4e 0x102c052434185da 0x144c05184de8c4f) (w 0xaec02a8223081e 0x13ea051c0550aea 0x47417b822303a2 0x2542ff440f89be))) (q (q (w 0x147a319c0770576 0xc04242843f0ade 0x1dc15d85c905b2 0x147c0f185c485b3) (w 0x11ec068843f0996 0x132e03b82c50b5a 0xc041ea81e3042d 0x25415d84cb0a3f)) (q (w 0x132e02a822303ca 0xfe4279851f0cb5 0x18cc03b84cb09ee 0x132e02a8223081e) (w 0x16b413980cf0bed 0x147e18083210632 0x33c0f185730a55 0xc9428f833f07aa)))))))) (q (q (q (q (q (q (q (w 0x1dc15d82eb05b2 0x196c18083d485b3 0x13cc10b81e300ee 0x13dc08e863105b2) (w 0x74c20782230c66 0x1542111c0550996 0x15dc16242d985de 0x75416c8504881f)) (q (w 0x14840b182868997 0x69c10c8435045e 0x8140f1820b0bce 0x44c2c5808f01ce) (w 0x132c274824b032e 0xaec26f81d500fa 0x134a0b1c4fb0446 0x15842a842878be6))) (q (q (w 0x75430a84cb89d6 0x178406785f88a3f 0x13740308205098a 0x5ac180837d0a7a) (w 0x8242b683d30b86 0x131626884d30396 0x812106c20d0431 0x13ac057c5c3015e)) (q (w 0x13ae28f81d505b2 0x75427582090995 0x13160b18223098a 0x132e0ea81b909e1) (w 0x132c275c20909e1 0x8341164287850e 0xcc410485df05e6 0x72c10485c305e2)))) (q (q (q (w 0x13c2106c25509a6 0x83427581d5015e 0x58c16084c5050e 0x2be1e2854909f6) (w 0xfb206fc0df0c85 0x1dc04a81970906 0xd34105863682c7 0xe24106c16b0696)) (q (w 0x43407c8138850f 0x70c0e082170872 0x2540cb84830012 0x9ec0cc413980ee) (w 0x37c2d481248333 0x1b403084cf0bb6 0x6dc30a816b01ee 0x4e427881cb0412))) (q (q (w 0x2bc11184e90226 0x120c0e140df87b6 0x141209cc095032e 0x13c40e5864d0cae) (w 0x44c04a80750272 0xf6c05782bb0a26 0x2be11184e901be 0x4e206fc2bb0bfd)) (q (w 0xbf417f413980ee 0x2bc27d41c1865a 0x25403a80de815f 0x24091843881bf) (w 0x48e03b80950272 0x4e626882ef09c5 0xbdc1b1828709b9 0xd7c0e581d303aa))))) (q (q (q (q (w 0x82431b421787b6 0x5ac1a5834d0416 0x88e1ed84dd0712 0x88c17782490a01) (w 0xefc08e836306ca 0x139a111c35f07b6 0x4e417783610492 0x137a09cc35f09a2)) (q (w 0xefc111813903a2 0x2bc1af82c1042e 0x13bc106413987b6 0xf141b1812309da) (w 0x74c0e583db06be 0x14520e8c1d309d2 0xf6c278820902d6 0x116a091c3630246))) (q (q (w 0x8441aa822d019e 0x69c33181c303c6 0x2540cb84830012 0x4e41ed81d100ee) (w 0x19142784009815e 0x744091800909d2 0x2627d80af0272 0x2be121810706a1)) (q (w 0xa2a091c55f0269 0x8f42b14135856a 0x7460a483ac8273 0x5ac336814f0699) (w 0x8261b483d70712 0x4540cf82130c79 0x3e407d842b0cca 0xaec162840f08f6)))) (q (q (q (w 0xd32106c113032e 0x3320e8c66d03a2 0x16441a840cd87ee 0x187c21d8233084e) (w 0xc041ea81e3034e 0xd8c1068113032e 0x240be82bb06de 0x85e10485150a0a)) (q (w 0x85c1ec845d0a25 0x13c4274807d0012 0x14542948008842f 0x69c04b80cc8447) (w 0x8dc0cb84010132 0x11fc21f8553058e 0x2415d82d7090a 0x12741ae40cd8496))) (q (q (w 0x3342408395021e 0x92c1b382bb05ae 0x10342b88198819b 0x13840558093021e) (w 0x5f401f80d30a5e 0x1814106403f83e2 0xc9401f84df05da 0x88c28982bb019a)) (q (w 0x13a403e80090a2a 0x24e0cb8608807f 0x96c1d08235070d 0x144a055c4630942) (w 0x241e285650a52 0x824278803f07b2 0xe4c2d3403f842e 0x43e2ad8224819b)))))) (q (q (q (q (q (w 0x3e40d2420d81c6 0x85e1f1854e834b 0x18a09ac3dd0269 0xda412440038006) (w 0xb341a283be80c7 0xf6418f83d105c2 0xe13880028447 0x151a0f2c3e103c9)) (q (w 0x130c2d6423d8aca 0x5941e9424981c2 0x144c09a82b5074e 0x14542b283890492) (w 0x5d209ac36f078a 0x109c0cf8129006a 0x104412885530a46 0x14ac22d840d0816))) (q (q (w 0x4d41b1817d01a6 0x2408982bb012a 0x146426741358a0a 0x1421485fd0aae) (w 0x6e407b807f024a 0x17d42284165836e 0x78c1e68225069a 0x2bc06d830d02ca)) (q (w 0xf641b1817d0a26 0xbbc0e782d9047a 0x14141b7813509be 0x2be0048113078a) (w 0x78409ac30d0a69 0xd942898165853a 0x2bc12a80630a2a 0x1a1409441e18582)))) (q (q (q (w 0x150c23d808f07ea 0x137c1b281130a6a 0x14c2124c2bb0cb2 0xf44147833f071a) (w 0x9c4180824884e3 0x7841ec82ed01d2 0x73c031851502fa 0x2bc12a865909be)) (q (w 0x2415d82c109d2 0xc9410b40af807e 0xbbc1df41e1819e 0x18a138c1cf0493) (w 0xdd4138427b8582 0x28c004428787ae 0xd6a057c0af0147 0xd8c092428b8912))) (q (q (w 0xb5e06980a4858f 0x122a179c4410815 0xa7415d83390caa 0xbd41db858a85ef) (w 0x19ec05742f5812a 0x3dc0f1858885fb 0x173c16c851b0372 0x5f4089836301b6)) (q (w 0x95403684e90a2a 0xa1e14381cf0012 0x144a17fc36f04d1 0xbf4057803f050e) (w 0x12441c180aa850f 0x1184194832705aa 0xfcc17b833b097a 0x26403d80db061a))))) (q (q (q (q (w 0xd9c14e83c500ce 0x19e00484e902fa 0xc3419d86730915 0x145414e806701b6) (w 0x2415d850504f6 0x19e05782870a26 0x3a429086770165 0x44c0be81250842)) (q (w 0xaec27485cf0a2a 0x6ec07b835f05da 0xbb41df82d900c6 0x1b416082fd039e) (w 0x2403383d9015e 0x6a2004c0a3007e 0x54169403f871e 0xc64190827280cf))) (q (q (w 0xe3412283528147 0x2be0b081408157 0x5020b0c2ad04d5 0x7d421841a9829e) (w 0x91413941e783ce 0x65c07c863c84f7 0xab615f866e850f 0x43e14e817d021d)) (q (w 0xafe04080870009 0x44202fc05f00c9 0x1e41fb41118132 0x73c32083be85a7) (w 0xbde18d82cc85ab 0x65c08982f30149 0x2c07e42fd812a 0x29425d860081fb)))) (q (q (q (w 0x1cc25c80a4861b 0xc660cb809501aa 0xbf603980d505f9 0x18e4164c2c90695) (w 0x14cc31343218712 0x9862578260868b 0x162c0e183b50515 0x74c17486108517)) (q (w 0xd56172854086a7 0xa2a16ac2e905a9 0x98217ac2f50772 0x25417a4383812a) (w 0xbd21c6c11305eb 0x17a1c7c1130496 0x198a021c0050086 0xba4312405f841e))) (q (q (w 0xe9e17485b2841f 0x17021dac5ed05ed 0xc7c1ea427b84f6 0xd941b18500879b) (w 0x13e41b084f287a3 0x10061dc865c87bb 0xfc21c7c365071d 0xc4419d43f1852e)) (q (w 0x14aa14bc2970623 0xb9c166440f81aa 0x5e42ea4429847e 0xc42218c2250442) (w 0x5cc11244418532 0xa9c13941f583ea 0xc140c542a7855e 0x3d2157c339066e))))))) (q (q (q (q (q (q (w 0x10bc21881e7042a 0x79e04b866a81eb 0xc4222dc0950c05 0x174002429b8536) (w 0xfdc0f3838480bb 0xc4610985d5085a 0xd721c2c0810b8d 0x6f624c8357037a)) (q (w 0x178c0c6c2010319 0x17a21abc5f10ba2 0x19a203ec07d0c0e 0x7fc18c435d86c2) (w 0x2a400380a488bb 0x45c12882f4800f 0x6960fe81a4822f 0x9b20fec1070b5d))) (q (q (w 0xf0433342518606 0xc4c0f683c904db 0x9b61e1826c88c7 0x197202fc19700bd) (w 0x102c2b885210a72 0xb5e03982d7081a 0x11fe18a82bb0b59 0xd2a240c3770af5)) (q (w 0x12161b483510c16 0x9261f283750491 0xfe61f381d307f1 0x164a244c317067d) (w 0xb94166449186de 0xcbc0748002859b 0xb0c22f835c8007 0xa0c2c9435d8576)))) (q (q (q (w 0x117e04382d08507 0xd3a24ec2550b9d 0xdf411f826b08de 0x114429384250796) (w 0x5f41b1846b089e 0x13a417583e30a2a 0x764045858088df 0xbac10e846f077e)) (q (w 0x7e406982530b9e 0xc5c18e82a504e6 0x94e26f830104aa 0x11be1e5854508d5) (w 0xb341a583e50ca1 0x1434172823f077e 0xb361d8836f058a 0x272071c0e302f5))) (q (q (w 0x9ca04ec5710a4e 0x5ee197833d04fe 0xd6c13fc3af0791 0x108c21085270932) (w 0x7fc12581130252 0xcfc180831f0a2e 0x133c2ed803d02f6 0x1454152850506ce)) (q (w 0xaac159827282f7 0xb540bd84f08557 0x1f20bdc2ab05da 0x97c093407d83fe) (w 0x44c32f80b5005a 0x8cc28283650496 0x3dc083863f0b02 0x40427482e9039e))))) (q (q (q (q (w 0x97e278850d0ace 0xefa080c10109e1 0xe3c28242ab8ba6 0x13a4168823f0567) (w 0xeec0d984df067b 0xeee17282b286b7 0x6b40d9835b0556 0x13a20d6c4e909be)) (q (w 0x112c20741b38776 0x6ce0d984de8557 0xe621adc3650a09 0xe6609d814902a6) (w 0x6cc26f81b10679 0x6c628684f104be 0xecc18986810791 0xe3c0e18547047a))) (q (q (w 0x102c29385230226 0x6e403680a5081a 0x5ba11ec0950a2a 0x70c0cf812507e6) (w 0xaac2918427006a 0x1b4052840b0822 0xd8c08b8113012a 0x13a4278823d0372)) (q (w 0x6c40d984df01ee 0x13c412f8101035a 0x97c26f80d50a1a 0x13a41c785ce822f) (w 0x13ec0e5861882df 0xefa0d6c16f01a6 0x5be0e583e702de 0x109c0fc845308d5)))) (q (q (q (w 0x44c1b1817d024a 0x88c2f785170a2a 0x6b427480f70c92 0x137c0d9816f09f6) (w 0x13a408b85130566 0x13c412f84df0202 0x7cc09541178a1a 0x145428b817d06ce)) (q (w 0xf9c1f183d909f6 0x5be1c784e88257 0xb8424e82530c41 0xc7c28b8317054a) (w 0x137c0b7850505be 0xf9c07685f6835b 0xc5c13981ad09f6 0x5bc28282df063a))) (q (q (w 0x13a20b7c4df05c2 0x5bc28984df05fa 0x6b608984b282df 0xe62033c01900cd) (w 0x12ec05441b186d2 0xf4a0d9c0950b36 0x21c0848347029e 0xf6c107834905a2)) (q (w 0x53c32341b985d2 0x174c04381090292 0x75417481a1041e 0x3340898358829f) (w 0x7b41d783c106fe 0x10fc26083c90796 0x7fc04e81ab0936 0x21c08481430626)))))) (q (q (q (q (q (w 0xd8c0d080f700da 0x16e4093409d89d2 0x119c089865f07ea 0x8cc125829d04b6) (w 0x3dc2c082d10a0a 0x75427482e906c6 0x50c008860e8287 0x53c1f28515013a)) (q (w 0x6e428b81d505d2 0x524034409d8342 0xf9c07985eb0212 0x144a034c1d505d2) (w 0x1a60d08069013a 0xba4043801905a1 0x7c407b859a813b 0xb1a0a1c06909f6))) (q (q (w 0x6c428a814f82fa 0x44c0a1843b084e 0x1a427d84e901ee 0x166a0a1c1a10212) (w 0x494211857103e2 0x13ec28a817d06c6 0x172092c4e90226 0x39405880650102)) (q (w 0x14c1ad812680bb 0x23c267805d005a 0x109c22781c301c6 0x10d421d85710a46) (w 0xe6c2b281f30b36 0xba42748113024a 0x5440a1819709f6 0x68407b81090292)))) (q (q (q (w 0x92c145405380d2 0x27402940658226 0xf402e84ce80a7 0x5240a8812b005a) (w 0x141408481430cbe 0x68407b82df00ce 0x14c28982e909d2 0xef4338405d832e)) (q (w 0xba40a1865f000a 0xc74139800301d2 0x14c289805d062e 0xd04154817a8007) (w 0x21c00880b9077a 0xc5c139832f0006 0x13a4074805d063a 0x5bc029851305d2))) (q (q (w 0x2dc1c280b28007 0x4405c40538cbe 0xba40748053010e 0xc0412e405d83ae) (w 0xa7c16782330496 0x1414040863b019e 0x15c0028053099e 0xb4022801100a2)) (q (w 0x197a028c1d705d2 0x6605a82d10032 0x88419383290039 0x113c19c829b044a) (w 0x68c21e85710aae 0x7607384fb03e2 0xc4c2a681dd0185 0x5dc2ea8565082e))))) (q (q (q (q (w 0x10f420d81970302 0x15c42278221044a 0x67a033c1f10356 0x894033816d0946) (w 0x113c2fe84cf01b6 0x6ac21a85710a46 0x197c10d84fb03e2 0x1b40408087000a)) (q (w 0x75c17480f70032 0xdc402e851300a2 0x33c00e84ce8033 0xa7400280530bfa) (w 0x14540368081010e 0xe9c28283770ba6 0x174289801906aa 0xc07b82e903ae))) (q (q (w 0x65c04a803e8033 0x137c03984df01ee 0x74c0c7806a803b 0x34c06884fb099e) (w 0x137c00e80d50a26 0x155c18985a2803b 0x48a01fc59b087a 0x6cc0e1802d0216)) (q (w 0xfc282837b012a 0x65c2cd84350a46 0x15e4166405183a6 0x15fc2d88505027a) (w 0x74c0cb803f00a2 0x3dc18981ff00e6 0xf9c28983db09be 0x7427d83e50a2a)))) (q (q (q (w 0x15241f3851301aa 0x6400e84df09f6 0xec432e403f8006 0x51c2b28041078e) (w 0xc44218840901ba 0x1bc00d83f70002 0x25405280a9000e 0x10d42908523032e)) (q (w 0x10fc260843d0826 0x113c110822502b6 0x3dc26f859b0ae2 0x137c00e80d3023a) (w 0x45c0018019007e 0x45c01f81f10a1a 0xc7415840018a1a 0x1e1f185dc8007))) (q (q (w 0x1a00cc24108bd 0x8fc248401b85da 0x5a40a0401d8476 0x77c1d683ab02ae) (w 0x1060f38460807f 0x5aa028c369041d 0xfca029c1870bce 0x14a018c0370062)) (q (w 0x8d4184403787be 0x16e0aa805a80a7 0x2ba009c0870025 0x1202ec1df0296) (w 0x41c00240678b5e 0x2426c406780ce 0x1be1ff850280d3 0xf2c0ad82790ad5))))))))) (q (q (q (q (q (q (q (q (w 0x5140ed82250442 0x2a61ec83cc813b 0xed2057c1d30901 0x17401f40b18636) (w 0x1761ef852c807f 0x7205ac3e906ad 0x2541a2401d85ca 0x1961b28064816f)) (q (w 0x14da061c07508fd 0x148c1f640dd83fe 0x65c04a840b01c7 0x2540cb80e281ef) (w 0x484241819e81c7 0x10d4239843902ea 0xbc053803501c6 0x25415d807701ee))) (q (q (w 0xd61968488805f 0xb7a071c4b10879 0x9d42cf40f7862e 0x45e1cd8564820f) (w 0x4860f4819d0b09 0x36c0fc83130925 0xee41b684708247 0xb0a092c065076e)) (q (w 0x1652093c30b0576 0x152a095c48d0762 0xe7a09ec327057a 0x27419d4143872a) (w 0x27606d831303f2 0x8ba08dc0210235 0x5161f2822d031a 0x6d20a4c46909e1)))) (q (q (q (w 0x5c41f7414b8596 0x92428241518ad6 0x17ea0aac1d50a2a 0x18740594157808e) (w 0x55c04d415b832e 0x17c410c814482d3 0x13c428a81cb07ca 0x5be18582c482d7)) (q (w 0xde405781670351 0x8c40ef803f04c6 0x74c0c88541045e 0x11da01fc37507ca) (w 0x10ac0cb8601012a 0x1dc325847b087e 0x2428b40af843a 0x5c628680af02cf))) (q (q (w 0x5d616080010b19 0x16042c680150909 0x5de1728375047e 0x145401f81a102e2) (w 0x11740b5417182d6 0x8c40f1831882f7 0x61e1f281d30322 0xea41d6829104e5)) (q (w 0xdc1c4831b0646 0xbc27e836900ba 0x61c017c4e307ca 0x5ac0b8817b0a06) (w 0x1f428b40378a2a 0x65c16080690576 0x1760aa803702d6 0x68402e817709b1))))) (q (q (q (q (w 0xdc26b803f02d6 0x9ca01bc51502aa 0x7441c5805d8bee 0xd0c17c83750342) (w 0xfe41f28217056a 0x1f626d84d70a7a 0x5d20b8c1d30b55 0x5ee282817586ea)) (q (w 0x1720c3c0770b91 0xf9415a834305f2 0x3720c6c21705d6 0x132403980d101c6) (w 0xeb40168195030e 0xa1414485170c56 0x2540c685cd063a 0x85c192819706ea))) (q (q (w 0xf9415a83430602 0x58c28340e385d6 0x38c27281a102ee 0x145401b807d007e) (w 0x1ba01fc15502d6 0x65c17084fd0012 0x110c2b880dc80df 0x140c071c1130386)) (q (w 0x138c0cb8095005e 0xfc27f806f02e2 0x14540aa803700fa 0x104c22d403782d6) (w 0xe24164403f887a 0x374281852d00c6 0xefc0678197007e 0xfe1f281d306ee)))) (q (q (q (w 0x1be0cb809501c5 0x1f601b803f09c6 0x140c01b803f005d 0x684104402f80fa) (w 0x33c03b847e807f 0x3b4283407d812a 0x2bc286407d80fa 0x6840bb851700fa)) (q (w 0xfe01b802f007e 0x192a03ec0090a19 0x143428980770aaa 0xd5403e851707f2) (w 0xbc01f83e503a6 0x55426f8037019e 0x143404a80c2805f 0x157406784df0a2e))) (q (q (w 0x157403e83e50396 0x141427881cb07ca 0x14540178155006e 0xde13e8238805f) (w 0xfe0658293018d 0x48203bc1f70865 0x26c05940af8426 0x30e0c0820c8137)) (q (w 0x31e04c824d05b9 0x1122065c197023d 0x65c21580cb0222 0x17f4024809a8197) (w 0x1984266409b81ca 0x111c20980a681bb 0x44601784f281c7 0x33208fc1cd09e1)))))) (q (q (q (q (q (w 0x3361ce83a104ee 0x48600486130a19 0x145a0a7c113029d 0x4120aac0090b7a) (w 0x72c2784105829a 0x58e16a84f0829b 0x5ae14a83290669 0x12aa09ec3030279)) (q (w 0x165a0b8c29906fe 0x1020bbc3c10606 0x192c029865d001a 0x122c2a98521024e) (w 0x13c2020c2bb091a 0x3fc27840538392 0x61e0e784f081ff 0x13c20c6c1b709e1))) (q (q (w 0x80427841958376 0x68e10384f0833b 0x13c2044c08909e1 0x1fc27841a9836a) (w 0x20e04184f080ff 0x13c2042c08509e1 0x6840ec41af835e 0x4260d081088363)) (q (w 0x13c20d0c53f09e1 0x176427841b38be2 0x18603084f0836b 0x13c2026c04d09e1) (w 0x18bc27841b78c6a 0x6ee2dd84f08373 0x13c2024c04909e1 0x9c42784017802e)))) (q (q (q (w 0x72e0fe84f08393 0x13c205ac0b509e1 0x19c27841cd8bae 0x5160a284f080cf) (w 0x13c20a5c14b09e1 0x26c278408b8116 0x38e07181c28137 0x19a0cdc19b08d5)) (q (w 0x734132826b0046 0x19e0f480768047 0x91a03bc30f02e1 0xbc27c4171810e) (w 0x5a40db80b2839b 0x14c073804d02ae 0x1260788048836f 0x73e09b867d0261))) (q (q (w 0xb4400a81530211 0x65200ac3510696 0xdc41a84109830e 0x7462e9810882a7) (w 0x424008836f00b1 0x461df80b9003e 0x2d2028c3e500a1 0x99c13940b581da)) (q (w 0x8fc07b831d054a 0x18b400280470852 0x3220ecc2e70032 0xbe417d85fd015a) (w 0xa401282b904e6 0x140ec8581051a 0xa0417380190c5a 0x1402382ff0852))))) (q (q (q (q (w 0x8fc17380190c5a 0xa6151859c804b 0x11c012836f04d5 0x6411f862d000a) (w 0x95c135402585ce 0x6431680048193 0xe940f741db85ce 0x6d400a81c703ae)) (q (w 0xac31680190192 0xdac173804704d2 0x560ed823f004a 0xaba00cc0950619) (w 0x2c0d540258866 0x2e20c85710182 0x57a015c46502cd 0x172023c167062a))) (q (q (w 0xdbc09c80ed0382 0xa3a02ec2eb07c2 0xb841f0831f01da 0x74c0f240c180fa) (w 0x304051864e8193 0x9bc170827a8273 0x89c01a415f8182 0x9cc1ea822305c2)) (q (w 0xc7c06083e102be 0xe3c06484e882bf 0x57c034805d09fa 0x28c10f40c98012) (w 0x20402141b58182 0xadc02d81850bca 0xb8c1a181710ca6 0x6d410185e700fa)))) (q (q (q (w 0x4e406480f30146 0x10e02e83e10182 0x16b202dc0d90955 0xda41a6405d8772) (w 0x40427440a38712 0x32609b84e88183 0x19d206ec4c701b9 0x49c0b340ef81de)) (q (w 0xf9c03080108203 0x46079805305da 0x186c176812d0211 0x4600880f300a6) (w 0xc4c1e5816b08c5 0x4260b1850c81e7 0x11f2093c0110a25 0x34216832903ce))) (q (q (w 0xf0c1368381026a 0x1664255855308ea 0xa415180d9091a 0xaec093830b099e) (w 0x13ac28b81e30212 0x184265814902b2 0x51428a402980a6 0x132c0d180530432)) (q (w 0x162014c0e70052 0x26c00f80b90026 0x8ac02982e9036e 0x1432009c0290996) (w 0x5a200fc1bb00aa 0x16617780b3009a 0x118425b81e70ce5 0x10411a823701e6))))))) (q (q (q (q (q (q (w 0x141414e825906ba 0x44c15d815900b2 0x4c28685150292 0x7c27483e50626) (w 0x13ac28b81e300a6 0x144c26580290456 0x100c23d40118022 0x5fc2e78155007a)) (q (w 0x154274811300da 0x442b3861b06be 0x3bc2e585048027 0xc5400984cf05b2) (w 0x1b400282ed07ce 0x159c0b3807f010a 0x1452009c0530022 0x4e00980530036))) (q (q (w 0x14c17780e702ad 0x44042807f000a 0x7e2b380108037 0x1b4289836102c9) (w 0x14140088013003e 0x6cc10c40118036 0x14c0738515028a 0xf9428a40138022)) (q (w 0x13a2008c0110026 0x1942744013808a 0x1194008401b832e 0xa608985a4803f) (w 0xfa00fc01f02cd 0x80c0408219017a 0x39c10280b30416 0x2ac139801b011e)))) (q (q (q (w 0x7c00880010a0a 0x83c17480b103aa 0xd4a01fc51707b6 0x5401f851707b6) (w 0x10600f850c807f 0xdc4274403f807e 0x104028851480a7 0x39c0ff815a80a3)) (q (w 0x65c08981c3011e 0x104174803f0022 0x13a421d844503aa 0x4ec0c481ce80ab) (w 0x54c122834d0722 0xfc1e2805506e2 0x7c0ea80410002 0x176a00fc0510736))) (q (q (w 0x204094800501de 0x86c00780b3005a 0xd8c00f84270736 0x104174811300a2) (w 0x3e07384e903aa 0x1414007808f0035 0x3e0208011002a 0x2e410d80870cbd)) (q (w 0x39c0ea804105d2 0x197c040860c8023 0x44022804b000a 0x3e02082e9001e) (w 0x59a008c13309d1 0x5d400e401b8b7e 0x2e03c800a803b 0x30a00fc25902cd))))) (q (q (q (q (w 0x3ec143403f8546 0x1160a381508083 0xefc028c1d709d1 0x1661bb84e880ab) (w 0x13a2030c0ff09d1 0x63c27440858306 0x26e0c884e8810f 0x13a2055c37b09d1)) (q (w 0x64c27440b183a6 0x15e02b84e8817b 0x13a2025c04b09d1 0x40c27440c38232) (w 0x13e02784e881b3 0x13a2073c11f09d1 0x4bc27440ef8262 0x3ee08e81b081e7))) (q (q (w 0x16e0ff831300b5 0x14402c82ed0ad1 0x53c109804081ff 0x109c0df819f022a) (w 0x65c21a843b0a46 0x9fc23840418226 0x10d421f84990982 0xdbc14180228207)) (q (w 0x7441df4109847e 0x15208ac1870112 0xe8c1a6411980a6 0xf3c0d0411d8192) (w 0x49e0be81c4823f 0x14c094c0c1002d 0x244018412d80a2 0x50403080c88063)))) (q (q (q (w 0x13d2030c0c30042 0x18407740438086 0xd4197827280c3 0x4c02580048123) (w 0x149c247816e8027 0xda025c30b0aa6 0x12c23a83cb001a 0x692006c30b0a4e)) (q (w 0x3640644037832e 0xefa025c04f0156 0xf9402c804f8162 0xd3c08283908187) (w 0x322025c0ab0096 0x892082c0ef0236 0x10040d3411b880a 0x103420585710a42))) (q (q (w 0x2142f340a7814e 0x1442042c22d045e 0x4ae14e83350256 0x3f405d83050189) (w 0x1e4005841f0356 0x84c0bc83f7085a 0xab40638417042a 0x14842188629044a)) (q (w 0x122c22b843f083a 0xa7419c8497091a 0x53a005c1f101b6 0x155c14b838701f2) (w 0x1154091811b084a 0x11ac0be836708a2 0x2ee0f880db053a 0x15ac2ea83c30929)))))) (q (q (q (q (q (w 0xafc05c40c5885e 0x9c07940b98bfa 0x4e04082bf0026 0x90c06c81610095) (w 0x92c01440278156 0xc4c2cc402986ca 0x25416b404b83fe 0x137c28284fb0103)) (q (w 0x14540958504818f 0xe0a06cc1ff0626 0x37401d824b06c2 0x137c28a8505099e) (w 0x144c06380cf01d6 0x137c22e85168077 0xdf4029834c81bb 0xca408d80bb01d7))) (q (q (w 0x133c01f8181064e 0x144c14e80cf01ca 0x7c4282851506c2 0x24000800f09f6) (w 0x1140a1403f8076 0xca41e1826d06fe 0xc4c09e804b0956 0xa741b081f101b2)) (q (w 0x141427d85170496 0x144c01f80458a2a 0xee067803b001e 0x149405882110109) (w 0x31c1ed838f012a 0x35403985050076 0x144c06e851309be 0x12e075811a807f)))) (q (q (q (w 0x4c2db408583e2 0x144042816d0302 0x13ec19383290176 0xba41b0829d001e) (w 0x4c087800a8027 0x400784fb03e2 0x1414004851500fa 0x11400784fb01b6)) (q (w 0x3c28984fb01b6 0x2e2004c03b007e 0x3942da805105d2 0x13ec2a4804e8017) (w 0x6b422080ab01ea 0x10542918455092e 0x25422d840b0826 0x4e0b3850d05ca))) (q (q (w 0x4c00ac01509bd 0xc9c19485150a1a 0x125c012401382ce 0x2dc292841502ba) (w 0x25422d81eb03f6 0x133a012c0730632 0x2e28684df0016 0xee27d800f09bd)) (q (w 0x940b380150a19 0x4e28a80090026 0x5606a80db0075 0x117401d40138026) (w 0xbbc0558054804b 0x1b42c7850c807f 0xff418981ff0336 0x137c01f851502fa))))) (q (q (q (q (w 0x8741e2845d07d6 0x540098009004a 0x4e055804e8013 0xefa004c0090a25) (w 0x2c427d401580a6 0x145c0b380430446 0x57c07d40258012 0x10c111809f004a)) (q (w 0x96004851702ce 0xb841f380b10029 0xaf41c9832a802b 0x19740de82dd090e) (w 0xf7412580a70062 0x148402f809509e6 0x7fc0398601086a 0xc400a850c8063))) (q (q (w 0x180421e85790036 0x560ff80730662 0x34411780870999 0x2c400c8211019e) (w 0x5427c805f07ce 0x1cc01281ff00de 0x137200ac03b0012 0x242007c4f9001e)) (q (w 0x6619f83430ca6 0x6e00a80810a09 0x96111805109bd 0x9403482ed0231) (w 0x2b400c402587b2 0xc7c111861701f6 0x1f41ec821d05c2 0x12a00cc517004a)))) (q (q (q (w 0x4150818101ae 0xd8416081f10016 0x94015850c804b 0x199c1098436804b) (w 0xf241e38307017e 0x14741d78393072a 0x32c24f84c108e2 0x6940d3807100f2)) (q (w 0x7c40cb81130082 0x6401283d10496 0x141400d80150012 0x48428b40158a2a) (w 0x4a00cc0150012 0x4e27d82eb07ce 0x54009806f0075 0x282009c0190012))) (q (q (w 0x16c40168413012a 0x8fc152830104d6 0x1cc06980f705be 0x76426f401b83fe) (w 0x2ac00482eb0036 0x6e0098019002a 0x197a012c5750a19 0x14402b853b004e)) (q (w 0x9417583c509be 0x6400a80090036 0x74004401b8026 0x2600c83c5002a) (w 0x145428680410125 0x2600d80130012 0x4e28686330a25 0x1a00ac3eb007d)))))))) (q (q (q (q (q (q (w 0x41200cc00901f6 0x6e03585e30276 0x254016810b01c5 0x1cc06480ef032e) (w 0x16404d80b10002 0x13d200ec4fb0012 0x16400d402582ea 0xb0404f80c305e2)) (q (w 0x2c41cd802f04aa 0x7427d80090136 0xf9431984f68037 0x2400e801b07c6) (w 0x2200ec0810037 0x74286802782f6 0xe3c00dc01b0aea 0x13cc3198024803b))) (q (q (w 0x241cd801d005e 0x2442568272804b 0xe1708003006a 0x13cc07d85ef09ed) (w 0xe6c012801d005e 0x9600d809f0012 0xc6004801d02f5 0x15d427e40138026)) (q (w 0x9401880130bde 0xe6c00e802f01f6 0x4e00d809f0012 0xefa00dc32702ed) (w 0x4c01d401d8642 0x137c1748054804b 0xc6009800900b2 0x16a01ac1170011)))) (q (q (q (w 0x4005829f0b06 0xc401a800900b2 0x145a005c50d0026 0xc600080090146) (w 0xdc0cc82d30ba9 0xc4c21b8103042a 0x26408981f301b6 0xd940cb8065012e)) (q (w 0x9400580310496 0x137a005c50d004e 0x4c289800901fe 0x3a407684d4804b) (w 0x241f180130006 0x6407480028027 0x241f18013043a 0x2c289802505c2))) (q (q (w 0x942001c02b0a1a 0x47c0d44009861e 0xba40c381150002 0x145c00180890582) (w 0x8404581948017 0x16404d80ef0192 0xb400840138182 0x4617a82610216)) (q (w 0x14c07383d70039 0x6bc05440198006 0x7600186170446 0x1632005c00b09bd) (w 0x8600180530182 0x62012c0390969 0x141200cc1750566 0xd8c01240218042))))) (q (q (q (q (w 0x145406a85db099e 0xdbc01182f7054e 0x141400182e5047e 0x8400c80950226) (w 0x8400e85128043 0xd8414e80108043 0x39c029851501aa 0x6404a838f0182)) (q (w 0x2c01080030496 0x145c00e85130a2e 0x4600180b48017 0xebc25283f10b31) (w 0x12640de8471072e 0x66125813d06ca 0x7600180830329 0x412009c0030025))) (q (q (w 0x91409f86230746 0x6341df8351069a 0xf1406080e700a6 0x422010c0030016) (w 0x8e001800b078a 0xd4412286230699 0x182012c00b078a 0xefc0c68229033a)) (q (w 0x48a013c00301ce 0x4140b680bd08f2 0xf140bd8513027e 0x84170814b0016) (w 0x39c02980c1043a 0x3040a580250006 0x39c029821d0042 0x40dc402b8006)))) (q (q (q (w 0x600182c109be 0xaca016c24b0249 0xc6000802b02ea 0x11ac19b81f70199) (w 0x161c226848b0952 0x854333817d0226 0x38404a83fb024e 0x24033811a806b)) (q (w 0x19c0c540098666 0xd4004846f097a 0xaca004c2150cce 0xac00080310046) (w 0x49c2be80088047 0x5f4070824f015e 0xf4428084ff071a 0xe3c01182e105ca))) (q (q (w 0x404a802b0016 0x4c27d40098062 0x4e001800901ce 0x5d4009838f0221) (w 0x2600080090736 0x7400280270041 0x14c07381cb0182 0x940a540138006)) (q (w 0x30407380530026 0x422009c0030012 0xc00583c505ca 0x4c00480010566) (w 0x11341d984068003 0x36c0fc84950442 0x12340b9800c8013 0x36c1858559094e)))))) (q (q (q (q (q (w 0x1ec083400b83f2 0xc2c15d81350586 0x12fc04e401382ce 0x4c23d857908ae) (w 0x7e400d830b0676 0x32009c0db02ce 0x125c246845703ea 0x7e400583290026)) (q (w 0x402005c16701b6 0xca416d801908e6 0xb400f8099012e 0x360b3801b0616) (w 0x11b410a82950189 0x4e06d80090246 0xa54009810d0189 0x48c23680770036))) (q (q (w 0x4e0be80db03f2 0xca4193803306e5 0x1444014802d06ba 0xd9c0b3830b0576) (w 0x1741794019853a 0x11640e4401b814a 0xdbc0b3800309b2 0x18c284401d8002)) (q (w 0x59c00e85170002 0x30402b811c803b 0x4286401f8006 0xdbc00f81c88043) (w 0x7e26f800301ce 0x7c12a800b0075 0xfac0e4400b8042 0xdbc017800b09ba)))) (q (q (q (w 0x741e2833104aa 0x4094400b8006 0x7e001818706d2 0x7e400482150019) (w 0x26089836501b6 0x8401d8505003e 0x3626f801d0016 0x137200fc053002d)) (q (w 0x4006800b025a 0x142428080090006 0x74005800d001e 0x1f428540098002) (w 0x82005c1670002 0x37c010400d808e 0x1682004c009001f 0x76001814d07ca))) (q (q (w 0x7e06080e7003d 0xe6c198801509bd 0x4c1e28009043a 0x24010800b0616) (w 0xc000801e8017 0x5f400c85048027 0x84004800b0026 0x632004c00f0076)) (q (w 0xc0a6400b8006 0x4e001807e801f 0x5a00ac0030099 0xc0c340178006) (w 0x7e00180488033 0x302010c00301cd 0x2428940038006 0xbb400c80068047))))) (q (q (q (q (w 0x3c00840078046 0x1e00384de8023 0x5c005c6830015 0x144001800100a6) (w 0x9e2fe8004804b 0x197c00280130165 0x1452002c157002a 0x11c2834007800e)) (q (w 0x7200ac0010012 0x5427b802f04aa 0x24000850f06d2 0x17ba00ac007013e) (w 0x8400b401d8042 0x7402c80030002 0x360068006803b 0xc5400d81e10b91))) (q (q (w 0x44c1c7811100ea 0x13d40b38095003a 0x5400680110002 0x11c284400d800e) (w 0x14c00b40118002 0x3c12a838f0006 0x4400084f9039a 0x2a003c007001a)) (q (w 0xe05580030042 0x2e1f3800f077d 0x403e802509bd 0x1412006c0070736) (w 0xaec0b38003011a 0x3403e850d012a 0xe003839b0002 0x3601e82a10051)))) (q (q (w 0xbb400c80e90009 0x2cc0098026800b 0x133c04780f1003e 0x14282800d005a) (w 0x5f400c82ed06c6 0x144c003803b09be 0x13ea002c0030012 0xbac1b7800b008e)) (w 0x14000850d0566 0x230006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2596469 : (runProg 5 (evenMask 217) (s2596469,get4 s2596469 0) p2596469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h51 h58 h59 h63 h64 h78 h79 h114 h123 h124 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3960 u63 63) u78 78) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u43 := (R (R (R Z4132 u63 63) u107 107) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2596469 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1527,Z3335,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z489,(R u101 Z1933 101),Z3721,Z489⟩,⟨(R u114 Z924 114),Z2329,Z4110,(R u114 Z924 114)⟩,⟨Z1202,Z2768,Z1202,Z1202⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1629 u28 28) u64 64),Z3508,(R u65 Z117 65)⟩,⟨(R Z586 u28 28),Z2030,Z3810,(R Z586 u28 28)⟩,⟨Z992,Z2369,Z992,Z992⟩,⟨Z1288,(R Z2885 u64 64),Z1288,Z1288⟩⟩,⟨⟨Z164,Z1753,Z3572,Z164⟩,⟨(R u14 Z692 14),Z2117,Z3879,(R u14 Z692 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2486,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u57 Z3111 57),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1843 u44 44),Z3654,(R u79 Z334 79)⟩,⟨Z796,(R u124 Z2261 124),Z4019,Z796⟩,⟨(R u85 Z1157 85),(R u51 Z2653 51),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u85 Z1487 85),Z3306,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1539,Z3352,(R u1 Z39 1)⟩,⟨Z501,(R u101 Z1939 101),Z3756,Z501⟩,⟨(R Z930 u81 81),Z2340,Z4120,(R Z930 u81 81)⟩,⟨Z1219,(R u114 Z2790 114),Z1219,Z1219⟩⟩,⟨⟨(R u65 Z129 65),Z1647,Z3514,(R u65 Z129 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z2045,Z3826,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1014 u28 28),(R u43 Z2387 43),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2907,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z178,(R Z1760 u97 97),Z3579,Z178⟩,⟨(R u79 Z772 79),Z2154,Z3907,(R u79 Z772 79)⟩,⟨(R u85 Z1103 85),(R u114 Z2583 114),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1432,(R (R Z3181 u58 58) u64 64),Z1432,Z1432⟩⟩,⟨⟨(R u65 Z434 65),Z1868,Z3661,(R u65 Z434 65)⟩,⟨(R u79 Z810 79),(R u124 Z2265 124),(R (R Z4033 u63 63) u127 127),(R u79 Z810 79)⟩,⟨(R u85 Z1170 85),(R u124 (R u114 Z2684 114) 124),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1504,Z3310,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,Z3436,(R u65 Z64 65)⟩,⟨(R u43 Z516 43),(R u101 Z1987 101),Z3761,(R u43 Z516 43)⟩,⟨(R u27 Z944 27),(R u14 Z2344 14),Z4139,(R u27 Z944 27)⟩,⟨Z1226,(R Z2803 u117 117),Z1226,Z1226⟩⟩,⟨⟨Z150,Z1658,Z3524,Z150⟩,⟨Z613,Z2051,Z3854,Z613⟩,⟨Z1037,Z2435,Z1037,Z1037⟩,⟨Z1328,(R u57 Z2924 57),Z1328,Z1328⟩⟩,⟨⟨Z184,(R u51 (R u43 Z1785 43) 51),Z3616,Z184⟩,⟨(R u14 Z788 14),(R (R Z2167 u105 105) u122 122),Z3922,(R u14 Z788 14)⟩,⟨(R u85 Z1108 85),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1437,(R (R Z3205 u122 122) u125 125),Z1437,Z1437⟩⟩,⟨⟨(R u14 Z465 14),(R u101 Z1895 101),Z3670,(R u14 Z465 14)⟩,⟨Z821,(R Z2271 u107 107),(R (R Z4049 u63 63) u127 127),Z821⟩,⟨Z1191,(R u124 (R u114 Z2688 114) 124),Z1191,Z1191⟩,⟨(R u14 Z1512 14),Z3319,(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u79 Z1582 79),Z3452,(R u65 Z71 65)⟩,⟨(R u43 (R u27 Z532 27) 43),Z2025,Z3784,(R u43 (R u27 Z532 27) 43)⟩,⟨Z968,Z2358,Z968,Z968⟩,⟨(R u57 Z1242 57),(R (R (R Z2858 u115 115) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z158,(R (R Z1735 u33 33) u50 50),Z3566,Z158⟩,⟨Z617,Z2061,Z3874,Z617⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2460 u44 44) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u57 Z2928 57),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z190,Z1830,Z3620,Z190⟩,⟨(R u14 Z792 14),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3929,(R u14 Z792 14)⟩,⟨Z1129,(R (R u51 Z2616 51) u59 59),Z1129,Z1129⟩,⟨(R Z1441 u91 91),(R u124 Z3302 124),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨(R u14 Z476 14),(R u37 Z1908 37),Z3713,(R u14 Z476 14)⟩,⟨Z894,(R u101 Z2304 101),Z4075,Z894⟩,⟨Z1197,Z2692,Z1197,Z1197⟩,⟨(R u14 Z1516 14),Z3327,(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1530,Z3337,(R u65 Z25 65)⟩,⟨Z495,(R u101 Z1934 101),Z3722,Z495⟩,⟨(R u114 Z925 114),Z2332,Z4112,(R u114 Z925 114)⟩,⟨Z1213,Z2769,Z1213,Z1213⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1631 u28 28) u64 64),Z3509,(R u65 Z118 65)⟩,⟨(R Z587 u44 44),Z2031,Z3816,(R Z587 u44 44)⟩,⟨Z993,Z2372,Z993,Z993⟩,⟨(R Z1309 u28 28),Z2900,(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩,⟨⟨Z172,(R u114 Z1754 114),Z3574,Z172⟩,⟨(R u14 Z694 14),(R (R Z2138 u44 44) u58 58),Z3881,(R u14 Z694 14)⟩,⟨Z1076,Z2487,Z1076,Z1076⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u57 Z3112 57),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z344 79),Z1862,Z3656,(R u79 Z344 79)⟩,⟨Z797,Z2262,Z4022,Z797⟩,⟨(R u85 Z1158 85),(R u51 Z2654 51),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1500,(R u124 Z3307 124),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1541,Z3432,(R u1 Z41 1)⟩,⟨Z505,(R u37 Z1969 37),Z3758,Z505⟩,⟨Z936,Z2341,Z4122,Z936⟩,⟨Z1222,(R u114 Z2791 114),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z130 65),Z1648,Z3515,(R u65 Z130 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z2046,Z3829,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1015 u28 28),(R (R Z2406 u15 15) u63 63),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2910,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z181,(R u51 (R u43 Z1773 43) 51),Z3610,Z181⟩,⟨(R u79 Z773 79),Z2158,Z3909,(R u79 Z773 79)⟩,⟨(R u85 Z1104 85),(R (R u114 (R Z2588 u113 113) 114) u122 122),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u124 Z1433 124),(R (R Z3184 u58 58) u64 64),(R u124 Z1433 124),(R u124 Z1433 124)⟩⟩,⟨⟨(R u65 Z437 65),Z1870,Z3663,(R u65 Z437 65)⟩,⟨(R u79 Z811 79),(R u124 Z2266 124),Z4038,(R u79 Z811 79)⟩,⟨Z1180,(R u114 Z2685 114),Z1180,Z1180⟩,⟨(R u14 Z1506 14),(R Z3314 u127 127),(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u27 Z1554 27),Z3437,(R u65 Z65 65)⟩,⟨(R u43 Z521 43),(R u101 Z1999 101),Z3762,(R u43 Z521 43)⟩,⟨(R u51 (R u27 Z945 27) 51),(R u14 Z2345 14),(R (R Z4140 u63 63) u127 127),(R u51 (R u27 Z945 27) 51)⟩,⟨Z1227,(R u51 Z2812 51),Z1227,Z1227⟩⟩,⟨⟨Z151,Z1712,Z3525,Z151⟩,⟨Z614,Z2052,Z3861,Z614⟩,⟨Z1039,Z2437,Z1039,Z1039⟩,⟨Z1331,(R u57 Z2925 57),Z1331,Z1331⟩⟩,⟨⟨Z185,Z1798,Z3617,Z185⟩,⟨(R u14 Z789 14),(R Z2169 u122 122),Z3923,(R u14 Z789 14)⟩,⟨(R u85 Z1109 85),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u124 Z1438 124),(R (R Z3206 u122 122) u125 125),(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨(R u14 Z471 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3707,(R u14 Z471 14)⟩,⟨Z822,(R u37 Z2278 37),Z4067,Z822⟩,⟨Z1193,(R u114 Z2689 114),Z1193,Z1193⟩,⟨Z1513,Z3321,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u79 Z1587 79),Z3456,(R u1 Z91 1)⟩,⟨(R u79 Z539 79),Z2026,Z3786,(R u79 Z539 79)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2361,(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R u57 Z1245 57),Z2859,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z159,Z1749,Z3568,Z159⟩,⟨(R (R Z644 u5 5) u15 15),(R u57 (R u43 Z2067 43) 57),Z3875,(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1060 85),(R (R Z2461 u44 44) u64 64),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u124 (R u123 Z3084 123) 124),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1839 u44 44),Z3632,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z793 14),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3931,(R u14 Z793 14)⟩,⟨(R u21 Z1131 21),(R (R u51 Z2618 51) u59 59),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),(R u124 Z3303 124),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u14 Z477 14),(R u37 Z1910 37),Z3715,(R u14 Z477 14)⟩,⟨Z897,(R u101 Z2311 101),(R (R Z4078 u63 63) u127 127),Z897⟩,⟨Z1199,(R u124 Z2693 124),Z1199,Z1199⟩,⟨(R u14 Z1517 14),Z3328,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1533,Z3339,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z499,(R u101 Z1936 101),Z3724,Z499⟩,⟨(R u114 Z928 114),(R u14 Z2333 14),(R (R Z4113 u63 63) u127 127),(R u114 Z928 114)⟩,⟨Z1216,(R (R Z2776 u50 50) u53 53),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1632 u28 28) u64 64),Z3510,(R u65 Z127 65)⟩,⟨(R (R Z588 u28 28) u44 44),Z2042,Z3820,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),Z2382,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2905,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z175,(R u114 Z1755 114),Z3577,Z175⟩,⟨(R u14 Z697 14),(R (R Z2140 u44 44) u58 58),Z3895,(R u14 Z697 14)⟩,⟨(R u21 Z1078 21),(R u114 Z2579 114),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z3158,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨Z400,Z1865,Z3658,Z400⟩,⟨(R u79 Z808 79),(R u124 Z2263 124),Z4025,(R u79 Z808 79)⟩,⟨(R u85 Z1159 85),(R u51 Z2657 51),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1501,(R u124 Z3308 124),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1544,Z3433,(R u1 Z44 1)⟩,⟨(R Z507 u78 78),(R u101 Z1985 101),Z3759,(R Z507 u78 78)⟩,⟨(R u27 Z941 27),(R u14 Z2342 14),(R (R Z4123 u63 63) u127 127),(R u27 Z941 27)⟩,⟨Z1223,(R u114 Z2796 114),Z1223,Z1223⟩⟩,⟨⟨Z141,Z1655,Z3521,Z141⟩,⟨Z603,Z2048,Z3830,Z603⟩,⟨Z1031,(R u79 Z2412 79),Z1031,Z1031⟩,⟨Z1325,Z2911,Z1325,Z1325⟩⟩,⟨⟨Z182,(R u43 Z1774 43),Z3614,Z182⟩,⟨(R u79 Z775 79),(R (R Z2164 u105 105) u122 122),Z3914,(R u79 Z775 79)⟩,⟨(R u85 Z1106 85),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u124 Z1435 124),Z3199,(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨Z459,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3665,Z459⟩,⟨(R u79 Z813 79),(R u124 Z2268 124),Z4046,(R u79 Z813 79)⟩,⟨Z1182,(R u114 Z2686 114),Z1182,Z1182⟩,⟨(R u14 Z1510 14),Z3317,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u27 Z1558 27),Z3439,(R u65 Z69 65)⟩,⟨(R u43 (R u27 Z522 27) 43),Z2019,Z3763,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u51 (R u27 Z954 27) 51),(R u14 Z2348 14),(R (R Z4164 u63 63) u127 127),(R u51 (R u27 Z954 27) 51)⟩,⟨Z1228,(R u51 Z2813 51),Z1228,Z1228⟩⟩,⟨⟨Z155,Z1723,Z3563,Z155⟩,⟨Z615,Z2054,Z3868,Z615⟩,⟨Z1040,(R (R Z2456 u44 44) u64 64),Z1040,Z1040⟩,⟨(R Z1335 u89 89),(R u57 Z2926 57),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨Z186,Z1818,Z3618,Z186⟩,⟨(R u14 Z790 14),(R u43 Z2188 43),Z3925,(R u14 Z790 14)⟩,⟨(R u85 Z1110 85),(R u51 Z2604 51),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u124 Z1439 124),(R (R Z3207 u122 122) u125 125),(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨(R u14 Z472 14),(R u37 Z1906 37),Z3708,(R u14 Z472 14)⟩,⟨(R Z829 u78 78),(R u37 Z2287 37),Z4068,(R Z829 u78 78)⟩,⟨Z1195,(R u124 Z2690 124),Z1195,Z1195⟩,⟨(R u14 Z1514 14),Z3322,(R u14 Z1514 14),(R u14 Z1514 14)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1606,Z3458,(R u1 Z92 1)⟩,⟨(R u79 Z543 79),Z2028,Z3789,(R u79 Z543 79)⟩,⟨Z989,Z2366,Z989,Z989⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2881 u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z160,(R u114 Z1750 114),Z3569,Z160⟩,⟨(R (R Z669 u69 69) u78 78),(R u57 (R u43 Z2076 43) 57),Z3876,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1062 85),Z2463,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u27 Z1358 27),(R u124 (R u123 Z3085 123) 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1840 u44 44),Z3639,(R u79 Z331 79)⟩,⟨Z794,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3936,Z794⟩,⟨(R u21 Z1140 21),(R (R u51 Z2619 51) u59 59),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u21 Z1467 21),Z3304,(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩,⟨⟨(R u14 Z478 14),(R u37 Z1911 37),Z3716,(R u14 Z478 14)⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z2317 101),Z4103,(R (R Z906 u17 17) u50 50)⟩,⟨Z1200,Z2753,Z1200,Z1200⟩,⟨Z1518,Z3331,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1537,Z3341,(R u1 Z37 1)⟩,⟨Z500,(R u101 Z1937 101),Z3753,Z500⟩,⟨(R u114 Z929 114),(R u14 Z2339 14),Z4115,(R u114 Z929 114)⟩,⟨Z1217,(R (R Z2778 u50 50) u53 53),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z128 65),Z1644,Z3512,(R u65 Z128 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z2044,Z3823,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1013 u28 28),(R u43 Z2383 43),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2906,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z176,(R u114 Z1758 114),Z3578,Z176⟩,⟨(R u79 Z771 79),(R (R Z2141 u44 44) u58 58),Z3906,(R u79 Z771 79)⟩,⟨(R u21 Z1080 21),(R u114 Z2580 114),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1431,(R (R Z3180 u58 58) u64 64),Z1431,Z1431⟩⟩,⟨⟨(R u1 Z408 1),Z1866,Z3660,(R u1 Z408 1)⟩,⟨(R u79 Z809 79),Z2264,Z4030,(R u79 Z809 79)⟩,⟨(R u85 Z1166 85),Z2666,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u14 Z1503 14),(R u124 Z3309 124),(R u14 Z1503 14),(R u14 Z1503 14)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1550 u78 78),Z3434,(R u65 Z63 65)⟩,⟨Z512,(R u101 Z1986 101),Z3760,Z512⟩,⟨(R u51 Z943 51),Z2343,Z4137,(R u51 Z943 51)⟩,⟨Z1225,(R u114 Z2797 114),Z1225,Z1225⟩⟩,⟨⟨Z149,Z1657,Z3522,Z149⟩,⟨Z604,Z2050,Z3832,Z604⟩,⟨Z1036,(R u79 Z2417 79),Z1036,Z1036⟩,⟨Z1326,(R u57 Z2923 57),Z1326,Z1326⟩⟩,⟨⟨Z183,(R u51 (R u43 Z1782 43) 51),Z3615,Z183⟩,⟨Z777,(R (R Z2166 u105 105) u122 122),(R (R Z3917 u63 63) u127 127),Z777⟩,⟨(R u85 Z1107 85),(R u114 (R Z2590 u113 113) 114),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u124 Z1436 124),Z3200,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z462,(R u101 Z1891 101),Z3668,Z462⟩,⟨Z820,(R u124 Z2269 124),Z4048,Z820⟩,⟨Z1189,(R u124 (R u114 Z2687 114) 124),Z1189,Z1189⟩,⟨Z1511,Z3318,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1577 u15 15) u63 63),Z3447,(R u65 Z70 65)⟩,⟨(R u43 (R u27 Z528 27) 43),Z2022,Z3764,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u51 (R u27 Z956 27) 51),Z2356,(R (R Z4167 u63 63) u127 127),(R u51 (R u27 Z956 27) 51)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2830 u53 53) u63 63),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z156,Z1727,Z3564,Z156⟩,⟨Z616,Z2060,Z3873,Z616⟩,⟨Z1041,(R (R Z2458 u44 44) u64 64),Z1041,Z1041⟩,⟨(R (R Z1336 u89 89) u122 122),(R u57 Z2927 57),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z187,Z1822,Z3619,Z187⟩,⟨(R u14 Z791 14),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3928,(R u14 Z791 14)⟩,⟨(R u85 Z1111 85),(R (R u51 Z2615 51) u59 59),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u124 Z1440 124),(R u124 Z3301 124),(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨Z475,(R u37 Z1907 37),Z3712,Z475⟩,⟨Z883,(R u37 Z2296 37),Z4070,Z883⟩,⟨Z1196,(R u124 Z2691 124),Z1196,Z1196⟩,⟨Z1515,Z3325,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1628 u28 28) u64 64),Z3491,(R u65 Z116 65)⟩,⟨Z565,Z2029,Z3792,Z565⟩,⟨Z990,Z2367,Z990,Z990⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2884 u64 64),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z161,(R u114 Z1752 114),Z3570,Z161⟩,⟨(R u14 Z684 14),(R u57 (R u43 Z2080 43) 57),Z3878,(R u14 Z684 14)⟩,⟨(R u85 Z1066 85),Z2484,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u124 (R Z3104 u122 122) 124),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z332,(R Z1842 u44 44),Z3653,Z332⟩,⟨Z795,Z2260,(R (R Z3939 u63 63) u127 127),Z795⟩,⟨(R u85 Z1156 85),Z2647,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u85 Z1475 85),Z3305,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z488,(R u101 Z1932 101),Z3718,Z488⟩,⟨Z920,(R (R Z2325 u105 105) u125 125),Z4105,Z920⟩,⟨Z1201,Z2767,Z1201,Z1201⟩,⟨(R u14 Z1519 14),Z3333,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2596469 ok2596469)
