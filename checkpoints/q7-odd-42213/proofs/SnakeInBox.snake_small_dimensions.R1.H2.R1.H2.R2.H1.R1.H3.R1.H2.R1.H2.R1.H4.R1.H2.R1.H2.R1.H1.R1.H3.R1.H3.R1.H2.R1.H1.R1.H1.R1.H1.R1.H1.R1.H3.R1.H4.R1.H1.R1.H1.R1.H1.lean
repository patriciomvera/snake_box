import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2579618 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 10551960982613844508686) (lf 13422649416) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 139100906021021) (lf 68725987057749)) (node (node (lf 84122371432583) (lf 3375445) (lf 84122371432583) (lf 84122371432583)) (lf 6912598055) (lf 811075) (lf 53332689952801)) (node (node (lf 29138736029715) (lf 105562780467216) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 1679555) (lf 69826438291535)) (node (node (lf 10330320810210796666888) (lf 2031651) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 99517816152213) (lf 15101206729) (lf 9372081034554964132026))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777241) (lf 16644751446) (lf 53328528777241) (lf 53328528777241)) (lf 4362592315) (lf 121510733455517)) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920688686960707141640) (lf 117111747289221) (lf 13060772241828601151522)) (node (node (lf 83418980732527781374738436) (lf 10201096216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 100344827939109294114897932) (lf 16040960177)) (node (node (lf 828750302635262088) (lf 138549740404776) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396149972701069334) (lf 14698569875) (lf 1720444884832075838))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454617) (lf 16912449643) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 9298154428528259072156)) (node (node (lf 918828892453707908) (lf 3244397) (lf 918828892453707908) (lf 918828892453707908)) (lf 483375) (lf 127008023060679) (lf 13208364209916567142438)) (node (node (lf 117110136348821) (lf 105563585773596) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783057) (lf 7449731143) (lf 2023635)) (node (node (lf 51131384569883) (lf 116561118134336) (lf 51131384569883) (lf 51131384569883)) (lf 4094124083) (lf 1540282755446358038) (lf 3252619))) (node (node (node (lf 13356032135) (lf 3260741) (lf 13356032135) (lf 13356032135)) (lf 10773132750418740527108) (lf 106115691389105) (lf 6376054863)) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315267629) (lf 12101424440460528091144) (lf 1958123)) (node (node (lf 5838659603) (lf 12886237248) (lf 5838659603) (lf 5838659603)) (lf 3557187603) (lf 53331750412305) (lf 16712122552)) (node (node (lf 121508719763613) (lf 15033983072) (lf 121508719763613) (lf 121508719763613)) (lf 35738221977629) (lf 16846135515) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 117661971955796) (lf 2214830105) (lf 2214830105)) (lf 106115557073053) (lf 68725987057693)) (node (node (lf 110511187370119) (lf 3539285) (lf 110511187370119) (lf 110511187370119)) (lf 127005338443943) (lf 1859779) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 116557896908816) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 1794255) (lf 13503584176538449985582)) (node (node (lf 1261025489527668744) (lf 17046683683) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103915996881045) (lf 8265082710607389065360) (lf 1711436586065559612))) (node (node (node (lf 78582687194285503361908741) (lf 3326251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35736342700049) (lf 15033262176) (lf 35736342700049) (lf 35736342700049)) (lf 532543) (lf 123709890928797)) (node (node (lf 15944059559941) (lf 3514795) (lf 15944059559941) (lf 15944059559941)) (lf 101716705222823) (lf 1630279) (lf 15839543460)) (node (node (lf 117108257235091) (lf 117657945423896) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 14027432077) (lf 130857723101360)) (node (node (lf 6107144219) (lf 13087703092) (lf 6107144219) (lf 6107144219)) (lf 101716973658265) (lf 1531274456545771540) (lf 140204578824415))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (node (lf 303139) (lf 17047683198) (lf 303139) (lf 303139)) (lf 139650863194286) (lf 69825498701915)) (node (node (lf 9961593105863934074886) (lf 3244399) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1417379) (lf 118211393151111) (lf 1071983720075411622)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686313) (lf 14966989007) (lf 2056371)) (node (node (lf 85837127663781805736280084) (lf 12885778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845873339) (lf 135804653068487) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 3408201) (lf 22541666164743) (lf 22541666164743)) (lf 12148088997) (lf 106115557171361) (lf 140202833862875)) (node (node (lf 1812127763) (lf 3441021) (lf 1812127763) (lf 1812127763)) (lf 7315234829) (lf 114912455614661) (lf 68726792233005)) (node (node (lf 712727) (lf 13422362659) (lf 712727) (lf 712727)) (lf 12148170899) (lf 12396576851988690042896) (lf 2056315)) (node (node (lf 8117414157133615939732) (lf 1925187) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 14967070875) (lf 3178773)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 2214797329) (lf 15772319828) (lf 2214797329) (lf 2214797329)) (lf 139100905971885) (lf 68725718491165)) (node (node (lf 92919001325701) (lf 3473751) (lf 92919001325701) (lf 92919001325701)) (lf 1035923583082487970) (lf 11953832472922519257092) (lf 123710025113761)) (node (node (lf 29138736029701) (lf 16644177936) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 5436448837) (lf 17114718415)) (node (node (lf 88520954912905) (lf 11274838056) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 5704933395) (lf 139104127525053))) (node (node (node (lf 13221568645) (lf 3309873) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 139653010145376) (lf 88521223381137) (lf 88521223381137)) (lf 8523358271) (lf 139103053717709)) (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222793) (lf 47833655336967) (lf 1892455)) (node (node (lf 86321931657349) (lf 15771828248) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 15906611405) (lf 1007699)) (node (node (lf 102265051635858) (lf 126455917625396) (lf 102265051635858) (lf 102265051635858)) (lf 136902151184553) (lf 121510330671253) (lf 1148555360443547838))) (node (node (node (lf 79187223900077411688054791) (lf 3375425) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1351843) (lf 35738356260897) (lf 6510338135)) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1532079) (lf 8486466157489704943750) (lf 57731273269289)) (node (node (lf 47830433718291) (lf 10469859356) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 16040714439) (lf 1126035161941164210)) (node (node (lf 88521223397525) (lf 139650862661696) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150620029082) (lf 1108003719927611542) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 3195211) (lf 40133852209157) (lf 40133852209157)) (lf 6641602578041397330052) (lf 869299194305118368) (lf 140202699612375)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 936859236700815496) (lf 1941709)) (node (node (lf 83573018345606) (lf 14362001443) (lf 83573018345606) (lf 83573018345606)) (lf 33538661720085) (lf 15101206735) (lf 8523833435)) (node (node (lf 4228128795) (lf 16912449603) (lf 4228128795) (lf 4228128795)) (lf 95507501207548606221221916) (lf 1810525) (lf 3424537)))) (node (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 6509830161) (lf 123159664394326) (lf 6509830161) (lf 6509830161)) (lf 9298023808194401697964) (lf 123709890978005)) (node (node (lf 110511187435657) (lf 3277149) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663461) (lf 14295834821) (lf 1013431976714698912)) (node (node (lf 46731190509573) (lf 10939990040) (lf 46731190509573) (lf 46731190509573)) (lf 12819226791) (lf 6241755205) (lf 140203773452463)) (node (node (lf 720660063086346376) (lf 123156577386536) (lf 720660063086346376) (lf 720660063086346376)) (lf 170428463464486) (lf 14698586323) (lf 1139548160517701820))) (node (node (node (lf 13221666949) (lf 3506485) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 138553901154406) (lf 123705863938193) (lf 123705863938193)) (lf 516143) (lf 9298167940976811344076)) (node (node (lf 95118293049477) (lf 3539303) (lf 95118293049477) (lf 95118293049477)) (lf 828755251310133384) (lf 98531217785703672605851654) (lf 61029808136231)) (node (node (lf 117108257235077) (lf 10469269532) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 5436465223) (lf 679987)) (node (node (lf 119859250946194) (lf 139650057355316) (lf 119859250946194) (lf 119859250946194)) (lf 1116998273120764072) (lf 990909030104334484) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3506497) (lf 13355786375) (lf 13355786375)) (lf 1351717) (lf 1441187619047702560) (lf 69825364451415)) (node (node (lf 6493974569610265067656) (lf 3539315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 44535120453641) (lf 909419)) (node (node (lf 1677910023) (lf 11274616867) (lf 1677910023) (lf 1677910023)) (lf 7084346957107568115856) (lf 8781650092566125265038) (lf 17114783975)) (node (node (lf 121506572230805) (lf 14228676692) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311931) (lf 6376104027) (lf 3490055))) (node (node (node (lf 40134926016521) (lf 3342667) (lf 40134926016521) (lf 40134926016521)) (lf 2751782919) (lf 1597507) (lf 1144036915530088654)) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (lf 15906349229) (lf 114362699776136) (lf 15906480301)) (node (node (lf 1253401) (lf 15435874339) (lf 1253401) (lf 1253401)) (lf 1387137825643986964) (lf 14027432137) (lf 16980598971)) (node (node (lf 6375858199) (lf 116561655005256) (lf 6375858199) (lf 6375858199)) (lf 106115557187741) (lf 68725718605909) (lf 3244315))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10551960982613844475918) (lf 16644636744) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 106115557138605) (lf 53332555767837)) (node (node (lf 92918464454791) (lf 3391829) (lf 92918464454791) (lf 92918464454791)) (lf 6912532487) (lf 1614019) (lf 1585320401457348688)) (node (node (lf 46730922074131) (lf 9664225296) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 1794253) (lf 69826438291503)) (node (node (lf 1261025489527685140) (lf 2031779) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447589) (lf 123709085524113) (lf 2072701))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 35736342732817) (lf 138552827412566) (lf 35736342732817) (lf 35736342732817)) (lf 4362592315) (lf 139103053766813)) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331929636) (lf 13758931077) (lf 1892579)) (node (node (lf 83418980840616371454885892) (lf 13087473688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452239) (lf 14027432133) (lf 15973843152)) (node (node (lf 1269787) (lf 139649252048936) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 1744981) (lf 1720444884831944766))) (node (node (node (lf 2617319431) (lf 3473719) (lf 2617319431) (lf 2617319431)) (node (lf 123708011454609) (lf 17046683755) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117039) (lf 9298167940976408625308)) (node (node (lf 1140973575) (lf 3309933) (lf 1140973575) (lf 1140973575)) (lf 876591) (lf 118210990497927) (lf 13208364209366475784230)) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (lf 12953460911) (lf 7449862223) (lf 2023603)) (node (node (lf 51129505521685) (lf 117660629778496) (lf 51129505521685) (lf 51129505521685)) (lf 8254890043) (lf 1540278906820018198) (lf 3260675))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 99517413531813) (lf 106115691389089) (lf 8523604055)) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (lf 4094009381) (lf 12101532526851584983048) (lf 1925347)) (node (node (lf 5838659603) (lf 548899) (lf 5838659603) (lf 5838659603)) (lf 483379) (lf 53331750395977) (lf 16712122552)) (node (node (lf 121508719730829) (lf 15435874371) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311925) (lf 14832853147) (lf 3457297)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 123159530176596) (lf 2214830097) (lf 2214830097)) (lf 139101174472877) (lf 68725718556749)) (node (node (lf 110512261111943) (lf 3359063) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 1613893) (lf 1585320401457250336)) (node (node (lf 15944596496389) (lf 117657408552976) (lf 15944596496389) (lf 15944596496389)) (lf 4228243471) (lf 1794243) (lf 17114718439)) (node (node (lf 88520954929301) (lf 17046986878) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571364) (lf 1728595) (lf 14020088513050138345532))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9463472261) (lf 9463472261)) (node (lf 53328528744465) (lf 15772418144) (lf 53328528744465) (lf 53328528744465)) (lf 8523358271) (lf 139103322218701)) (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (lf 101716705222821) (lf 47834058006599) (lf 15168209060)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (lf 26941189333009) (lf 14832738501) (lf 15973613744)) (node (node (lf 10404369013426366930962) (lf 116560312827956) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614280873) (lf 1531270608053633044) (lf 140203773386943))) (node (node (node (lf 2617434119) (lf 3277117) (lf 2617434119) (lf 2617434119)) (node (lf 319523) (lf 139654889193596) (lf 319523) (lf 319523)) (lf 139650796044462) (lf 6510338139)) (node (node (lf 113811198713999) (lf 3285391) (lf 113811198713999) (lf 113811198713999)) (lf 1532077) (lf 127008023044231) (lf 1108012517094375590)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 16040730831) (lf 1859795)) (node (node (lf 85837127663781805736280076) (lf 15772155968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819325083) (lf 1108007568553951430) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 3424585) (lf 40133852209159) (lf 40133852209159)) (lf 11342749829) (lf 106115288670369) (lf 123710025162959)) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 110514274869385) (lf 1639378441399517228)) (node (node (lf 5838659591) (lf 13423108168) (lf 5838659591) (lf 5838659591)) (lf 12550824083) (lf 12396644407632502292496) (lf 8523849851)) (node (node (lf 8117414157133615939724) (lf 1597547) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33538661785629) (lf 14698569883) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 4362346521) (lf 16644735060) (lf 4362346521) (lf 4362346521)) (lf 139100905971869) (lf 105180088500219139439820828)) (node (node (lf 110511187370117) (lf 3490135) (lf 110511187370117) (lf 110511187370117)) (lf 1035920284480454790) (lf 117111747322053) (lf 123709958095056)) (node (node (lf 46730922074117) (lf 139647641436176) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 6241787981) (lf 17114718383)) (node (node (lf 101715631349909) (lf 109962437656616) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 6107619411) (lf 139105000063196))) (node (node (node (lf 11074117765) (lf 3375413) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893785) (lf 15435915366) (lf 106113677893785) (lf 106113677893785)) (lf 516155) (lf 121510330736797)) (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 56629748359175) (lf 61029942616103)) (node (node (lf 99516339658901) (lf 16644243480) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 14832738445) (lf 1007667)) (node (node (lf 119857237680274) (lf 12080472116) (lf 119857237680274) (lf 119857237680274)) (lf 136902151184537) (lf 120960574963908) (lf 1148555359906676926))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (lf 1368227) (lf 35738221944865) (lf 69825498701903)) (node (node (lf 82209907429036952849072136) (lf 3359091) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925295) (lf 1646665) (lf 197919140266024)) (node (node (lf 1677910023) (lf 16644276252) (lf 1677910023) (lf 1677910023)) (lf 12953460905) (lf 13893165199) (lf 17114800375)) (node (node (lf 103914654638235) (lf 13422362691) (lf 103914654638235) (lf 103914654638235)) (lf 1548349) (lf 1108007568553853078) (lf 3514795))) (node (node (node (lf 40134925950981) (lf 3244363) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 869299194305052832) (lf 140202699579599)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 936859236700815496) (lf 1941677)) (node (node (lf 117657945956498) (lf 14362632278) (lf 117657945956498) (lf 117657945956498)) (lf 11363464594523139899412) (lf 123709085573265) (lf 8523833403)) (node (node (lf 6375858209) (lf 16913031292) (lf 6375858209) (lf 6375858209)) (lf 95509714830349899919622172) (lf 53332555817045) (lf 3473689)))) (node (node (node (node (lf 872488965) (lf 3506473) (lf 872488965) (lf 872488965)) (node (lf 6510092321) (lf 126458199326806) (lf 6510092321) (lf 6510092321)) (lf 9298023808194401632412) (lf 139103322218715)) (node (node (lf 110512261177481) (lf 3293533) (lf 110512261177481) (lf 110512261177481)) (lf 22542605918217) (lf 117111478853765) (lf 123709957996704)) (node (node (lf 46732801187861) (lf 92369177608216) (lf 46732801187861) (lf 46732801187861)) (lf 11745419407) (lf 7315497029) (lf 140203773255855)) (node (node (lf 828750302635278484) (lf 11275165736) (lf 828750302635278484) (lf 828750302635278484)) (lf 170428463464470) (lf 14295916691) (lf 139104060407996))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (lf 8523341871) (lf 8265136760400524181660)) (node (node (lf 112710479093893) (lf 3309929) (lf 112710479093893) (lf 112710479093893)) (lf 828759099802173576) (lf 118211393167559) (lf 13208364209916567371846)) (node (node (lf 117110136316053) (lf 10940022812) (lf 117110136316053) (lf 117110136316053)) (lf 11215908654132681342992) (lf 6376005711) (lf 1666398938913718322)) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (lf 1116994424494424216) (lf 120960574849172) (lf 3187075))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (lf 29140078370853) (lf 1441187619047604256) (lf 6376087639)) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 57729796874309) (lf 876643)) (node (node (lf 47830433718279) (lf 12080021539) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 1712209) (lf 17114783959)) (node (node (lf 121508719730843) (lf 14362001475) (lf 121508719730843) (lf 121508719730843)) (lf 33539064504349) (lf 6241869851) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 40134926082057) (lf 40134926082057)) (lf 6912548903) (lf 565315) (lf 1843297)) (node (node (lf 7748434236364146507923) (lf 83572547584016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218125) (lf 647245) (lf 16980484301)) (node (node (lf 18143619768341) (lf 15436374118) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 15101206733) (lf 17114816731)) (node (node (lf 6375858191) (lf 117661166649416) (lf 6375858191) (lf 6375858191)) (lf 139101174472891) (lf 51133398294557) (lf 3326235))))) (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 10551960982613441822734) (lf 138551887888456) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 106115557138589) (lf 68725987057741)) (node (node (lf 110510650499207) (lf 3424597) (lf 110510650499207) (lf 110510650499207)) (lf 88859811084653856798556166) (lf 1630403) (lf 12986944728738600452128)) (node (node (lf 29139004465171) (lf 13087408144) (lf 29139004465171) (lf 29139004465171)) (lf 3288719375) (lf 1925325) (lf 69826438094895)) (node (node (lf 1261021641035644936) (lf 16912449571) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916265447573) (lf 14027399313) (lf 1711436586065690716))) (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 53328528777233) (lf 139652339056726) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956091) (lf 123709890928845)) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940888539839889416) (lf 14295801989) (lf 15906414757)) (node (node (lf 86321931657363) (lf 109961363914776) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 14832771277) (lf 15973843120)) (node (node (lf 1946378259) (lf 105565196386356) (lf 1946378259) (lf 1946378259)) (lf 106115288703129) (lf 51132995510293) (lf 1720444884026638398))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 1008894837687255184) (lf 17047576702) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 105565935583406) (lf 1826911)) (node (node (lf 3154255887) (lf 3342701) (lf 3154255887) (lf 3154255887)) (lf 10994736881380318609442) (lf 127007083520135) (lf 1108016365720846534)) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702673) (lf 7449731087) (lf 2056419)) (node (node (lf 51131384602653) (lf 123158187999296) (lf 51131384602653) (lf 51131384602653)) (lf 12819341499) (lf 1540282755446259734) (lf 3293443))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (lf 11611218085) (lf 106115691323553) (lf 8523604047)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 12101532530700077023240) (lf 2056427)) (node (node (lf 188423) (lf 1335363) (lf 188423) (lf 188423)) (lf 417811) (lf 53331750395921) (lf 16712122552)) (node (node (lf 6936696433977169445004) (lf 15436636262) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221912093) (lf 14967070931) (lf 3358995)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 4362346525) (lf 126458065109076) (lf 4362346525) (lf 4362346525)) (lf 139101174472861) (lf 51132995575837)) (node (node (lf 84122371432581) (lf 3408215) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427527) (lf 46734412161093) (lf 1585320401323032608)) (node (node (lf 29139004497941) (lf 123154966773776) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 101715631349911) (lf 98967321215016) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571348) (lf 5839167571) (lf 1711436585126035516))) (node (node (node (lf 10000343173) (lf 3211569) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293657) (lf 16644833376) (lf 53330676293657) (lf 53330676293657)) (lf 4362592303) (lf 123709890863261)) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (lf 97318121808009) (lf 56630151028807) (lf 129757540286628)) (node (node (lf 117108525670547) (lf 126454038577176) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622097) (lf 15906480325) (lf 15839396016)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 12544200348022960848916) (lf 1148555360443678942))) (node (node (node (lf 4764917767) (lf 3309885) (lf 4764917767) (lf 4764917767)) (lf 417827) (lf 1581121) (lf 53332690001999)) (node (node (lf 113261375774854) (lf 3309935) (lf 113261375774854) (lf 113261375774854)) (lf 1925293) (lf 7896134315035445444742) (lf 1108016365720617126)) (node (node (lf 1677910035) (lf 123155772080156) (lf 1677910035) (lf 1677910035)) (lf 12953460909) (lf 14027448463) (lf 1859763)) (node (node (lf 85837127663780156267462668) (lf 16644571200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12550824091) (lf 999917328870719638) (lf 3449251))) (node (node (node (lf 40134925950983) (lf 3457353) (lf 40134925950983) (lf 40134925950983)) (lf 12148121765) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 114912455614601) (lf 1639370194860736556)) (node (node (lf 118207768879251) (lf 14227767331) (lf 118207768879251) (lf 118207768879251)) (lf 837768498751226002) (lf 123709085573321) (lf 8389615707)) (node (node (lf 8117414157133615890572) (lf 2031683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810925) (lf 16846119067) (lf 3375385)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 6509830169) (lf 138552693194836) (lf 6509830169) (lf 6509830169)) (lf 139100905906333) (lf 105181121531399715726917660)) (node (node (lf 110512261111941) (lf 3539287) (lf 110512261111941) (lf 110512261111941)) (lf 1035923583015338118) (lf 13758963909) (lf 1013431976714698912)) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (lf 11879702671) (lf 7315529805) (lf 16040714415)) (node (node (lf 101715094446217) (lf 116559507521576) (lf 101715094446217) (lf 101715094446217)) (lf 3422871575) (lf 5839151123) (lf 139105000063164))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 15772467302) (lf 123705863938201) (lf 123705863938201)) (lf 8523341883) (lf 139103053717661)) (node (node (lf 95118293082253) (lf 3457383) (lf 95118293082253) (lf 95118293082253)) (lf 828759099802173604) (lf 56630687948871) (lf 57731273252903)) (node (node (lf 117108525703317) (lf 138548666662936) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 119859250954395) (lf 16644472884) (lf 119859250954395) (lf 119859250954395)) (lf 136901614182553) (lf 120960574963860) (lf 1148553160883421374))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (lf 1466531) (lf 11806208975238779502624) (lf 6510338127)) (node (node (lf 79724190736521) (lf 3391859) (lf 79724190736521) (lf 79724190736521)) (lf 1532067) (lf 44535120453701) (lf 1621353597059530792)) (node (node (lf 204823) (lf 138548935098396) (lf 204823) (lf 204823)) (lf 11879653521) (lf 16040845519) (lf 16712130791)) (node (node (lf 121506840682651) (lf 13423370312) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026805) (lf 9076798001593970114710) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3260747) (lf 22541666230281) (lf 22541666230281)) (lf 3154452519) (lf 869299194036617376) (lf 1008928926708973774)) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (lf 15906218149) (lf 110514207752328) (lf 16980484301)) (node (node (lf 117657945956486) (lf 15033172003) (lf 117657945956486) (lf 117657945956486)) (lf 1387141674136125476) (lf 14027448465) (lf 17114833147)) (node (node (lf 4228079639) (lf 17046683715) (lf 4228079639) (lf 4228079639)) (lf 95509714816837451367415836) (lf 68725987057755) (lf 3490073)))) (node (node (node (node (lf 1409359877) (lf 3522857) (lf 1409359877) (lf 1409359877)) (node (lf 18143888220177) (lf 14362173526) (lf 18143888220177) (lf 18143888220177)) (lf 9298010295745849426076) (lf 123709890977949)) (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663433) (lf 13490495621) (lf 123709823778976)) (node (node (lf 46732801122309) (lf 98966247473176) (lf 46732801122309) (lf 46732801122309)) (lf 16040452263) (lf 5167947789) (lf 9372022478413690945710)) (node (node (lf 828746454143238280) (lf 15771959336) (lf 828746454143238280) (lf 828746454143238280)) (lf 170427658059798) (lf 14698602707) (lf 2089087))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677861009) (lf 2031723) (lf 106113677861009) (lf 106113677861009)) (lf 1040447) (lf 9298167940976811344028)) (node (node (lf 774704907479523460) (lf 3342697) (lf 774704907479523460) (lf 774704907479523460)) (lf 828759099802157192) (lf 127007486189767) (lf 13208364209916567371814)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 7449747535) (lf 2056439)) (node (node (lf 33537051025429) (lf 13087801408) (lf 33537051025429) (lf 33537051025429)) (lf 1116998273120665752) (lf 1761367) (lf 3195139))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (lf 29139809902597) (lf 1441187618913386528) (lf 8523604059)) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094042157) (lf 57729796874249) (lf 1007723)) (node (node (lf 5838675991) (lf 12080930868) (lf 5838675991) (lf 5838675991)) (lf 434227) (lf 53331750412361) (lf 16577781975)) (node (node (lf 103914654638229) (lf 14362894422) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860085) (lf 6376087635) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56627600613383) (lf 581699) (lf 53332690051153)) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (lf 8707709976289488437388) (lf 12175328519692063703106) (lf 16980484269)) (node (node (lf 13745439023113) (lf 1335403) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136010772) (lf 123709085556881) (lf 17114816699)) (node (node (lf 10551960966120767406094) (lf 123158724870216) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 103916399665309) (lf 68725718605853) (lf 3391773))))) (node (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 53332555702301)) (node (node (lf 92919001325703) (lf 3490133) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 1728707) (lf 1585320401457348640)) (node (node (lf 46731190509587) (lf 109960827043856) (lf 46731190509587) (lf 46731190509587)) (lf 7449485359) (lf 1695939) (lf 13503516619794991923246)) (node (node (lf 1261025489527685128) (lf 16912769148) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973625493) (lf 15101206673) (lf 1711436586065690684))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 4362592303) (lf 139103322218709)) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (lf 10920940892388331929608) (lf 7822338331541218279556) (lf 15839543492)) (node (node (lf 99516071190675) (lf 116558433779736) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 15906513101) (lf 130857723101360)) (node (node (lf 3959660571) (lf 12080144436) (lf 3959660571) (lf 3959660571)) (lf 136902151184565) (lf 1531274456545771588) (lf 14093884496544365527102))) (node (node (node (lf 1543626759) (lf 3522871) (lf 1543626759) (lf 1543626759)) (node (lf 1008911880453062800) (lf 16913465468) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 139650863194298) (lf 53332690034775)) (node (node (lf 5301739535) (lf 3211631) (lf 5301739535) (lf 5301739535)) (lf 1433773) (lf 127008023109831) (lf 1108016365720846502)) (node (node (lf 7822122132367603810436) (lf 109961632350236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 14027448519) (lf 2056403)) (node (node (lf 33537050976269) (lf 126456722931776) (lf 33537050976269) (lf 33537050976269)) (lf 12685107355) (lf 12617996332616565440534) (lf 3326211))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 13745036271623) (lf 13745036271623)) (lf 99517145063557) (lf 106115557171377) (lf 123710025195735)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 12101532530700077006856) (lf 1941613)) (node (node (lf 5838659591) (lf 1597603) (lf 5838659591) (lf 5838659591)) (lf 12550840499) (lf 53331750363153) (lf 2039992)) (node (node (lf 8117288054694580748428) (lf 876611) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311917) (lf 16846151899) (lf 3391763)))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1335431) (lf 1335431)) (node (lf 6509830173) (lf 14227955796) (lf 6509830173) (lf 6509830173)) (lf 103915996946589) (lf 68725718556701)) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (lf 783718705347707014) (lf 46734143692805) (lf 123710025212065)) (node (node (lf 46731190542357) (lf 126453501706256) (lf 46731190542357) (lf 46731190542357)) (lf 7449468943) (lf 1679437) (lf 16040911023)) (node (node (lf 101715094462601) (lf 105564391079976) (lf 101715094462601) (lf 101715094462601)) (lf 828761849185206420) (lf 6107603027) (lf 139105067049149))) (node (node (node (lf 11074084997) (lf 3244337) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293649) (lf 138553498501216) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956079) (lf 139103322218653)) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716168319113) (lf 56630687899719) (lf 15839297700)) (node (node (lf 117110136283283) (lf 10201423896) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 13758931085) (lf 1007715)) (node (node (lf 120407060603027) (lf 123157382692916) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 1531274456545656852) (lf 1148555360443678910))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (lf 811043) (lf 35738356260913) (lf 69825498701911)) (node (node (lf 26939175854089) (lf 3342703) (lf 26939175854089) (lf 26939175854089)) (lf 1433763) (lf 8486430125394151096454) (lf 9076870067985174806694)) (node (node (lf 1677910035) (lf 126454307012636) (lf 1677910035) (lf 1677910035)) (lf 11879686289) (lf 14966972615) (lf 1728691)) (node (node (lf 85837127663781805736230924) (lf 138551351017536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845856923) (lf 1108007568553951382) (lf 3457285))) (node (node (node (lf 22541666164741) (lf 3162443) (lf 22541666164741) (lf 22541666164741)) (lf 12148056197) (lf 869299194305118384) (lf 140202833862863)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 114362699792580) (lf 2072813)) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 14027448521) (lf 8389615675)) (node (node (lf 2214813719) (lf 2031811) (lf 2214813719) (lf 2214813719)) (lf 68723570810909) (lf 9224371956933029675162) (lf 3408153)))) (node (node (node (node (lf 873787397950718084) (lf 3424553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4362346513) (lf 139652204838996) (lf 4362346513) (lf 4362346513)) (lf 7084401006900703232156) (lf 105181121517887267174711324)) (node (node (lf 92919001391241) (lf 3178845) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 112713432342661) (lf 123709958095008)) (node (node (lf 29139004465157) (lf 10200834072) (lf 29139004465157) (lf 29139004465157)) (lf 16040468655) (lf 5436448781) (lf 140203773452495)) (node (node (lf 6789122479188201341064) (lf 117659019165736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228177943) (lf 14430150867) (lf 139104999932092))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 16644882534) (lf 106113677893777) (lf 106113677893777)) (lf 8523341883) (lf 139103053652125)) (node (node (lf 112710479126669) (lf 3506535) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 56630687883271) (lf 61029808365607)) (node (node (lf 99516071190661) (lf 139648178307096) (lf 99516071190661) (lf 99516071190661)) (lf 11215908654132681343016) (lf 1695823) (lf 811059)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 864792845361676440) (lf 117112082825364) (lf 9408965512754617893054))) (node (node (node (lf 11208302727) (lf 3473729) (lf 11208302727) (lf 11208302727)) (lf 1859747) (lf 1441187619047702576) (lf 8523620447)) (node (node (lf 97317584773257) (lf 3506547) (lf 97317584773257) (lf 97317584773257)) (lf 1053944579064430754) (lf 40136939708425) (lf 893035)) (node (node (lf 5838675991) (lf 139648446742556) (lf 5838675991) (lf 5838675991)) (lf 12953460881) (lf 14966972559) (lf 16712130775)) (node (node (lf 103914386186389) (lf 14227767363) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026781) (lf 1794139) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 869298094524989600) (lf 1144037465621479630)) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (lf 12684992653) (lf 114362699792520) (lf 16980484269)) (node (node (lf 117657878806662) (lf 15033720928) (lf 117657878806662) (lf 117657878806662)) (lf 1387141674136125460) (lf 123709085556937) (lf 16980599003)) (node (node (lf 6375858203) (lf 17047249022) (lf 6375858203) (lf 6375858203)) (lf 106115557187765) (lf 53332555816989) (lf 3522841)))) (node (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732825) (lf 15772336214) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 139103053766869)) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727649128487) (lf 14295867589) (lf 1859683)) (node (node (lf 83417800140907063963435012) (lf 105563317338136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226767) (lf 7315628109) (lf 16040960209)) (node (node (lf 828750302635278472) (lf 16644374568) (lf 828750302635278472) (lf 828750302635278472)) (lf 170428463366166) (lf 14430134419) (lf 1720444884832075870))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 123705863905425) (lf 2031851) (lf 123705863905425) (lf 123705863905425)) (lf 8523341871) (lf 9298167940976811278492)) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (lf 385069) (lf 113812943986823) (lf 13208337187768711561254)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 11879702697) (lf 6375989319) (lf 2023651)) (node (node (lf 51129237069845) (lf 109964048269376) (lf 51129237069845) (lf 51129237069845)) (lf 4228358203) (lf 1540282755446358086) (lf 3227907))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (lf 10773096719422698307588) (lf 106115691421881) (lf 69825364418639)) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702989) (lf 12101532530700077023300) (lf 1941739)) (node (node (lf 188435) (lf 12885426211) (lf 188435) (lf 188435)) (lf 3959857203) (lf 44535523123217) (lf 2040054)) (node (node (lf 103914654638221) (lf 15033172035) (lf 103914654638221) (lf 103914654638221)) (lf 35738221977645) (lf 14967087323) (lf 3244301))) (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154436103) (lf 680003) (lf 53332690051105)) (node (node (lf 15944596496403) (lf 10939924496) (lf 15944596496403) (lf 15944596496403)) (lf 1433647) (lf 1695949) (lf 1957999)) (node (node (lf 10330320810210796666888) (lf 1925283) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103915996995749) (lf 14027432081) (lf 16846119099)) (node (node (lf 10551960982613844508694) (lf 126457259802696) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 139100906021045) (lf 53332555767885) (lf 3440925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x834526c42908b1 0x1e6431a8952949f 0x2292528c3d307c2 0x29563f88a5391ba) (w 0x99c1c94a578d0e 0x1e8a52cc13d04cf 0x297621e8a5b8ed6 0x169a52fc58d0b81)) (q (w 0xb5a530c7850e62 0x1e8a220c4410886 0x222c2e24a638e62 0x61c532c7ed0fae) (w 0x1712534c65114cf 0x4541bb4a6b8ca2 0xe32537c35d14db 0x172a538c405074a))) (q (q (w 0x222a539c75b0ce6 0x1cdc1ce4a7591e2 0x1f4c45a88450d7e 0x171444888930fa2) (w 0x1f4625786d104f6 0x1fb453bc8f11079 0x60c53dc39b14f3 0x29fe08a8a7d86ba)) (q (w 0x2392540c65714b9 0x2a164518a8391ce 0xb1421d82750731 0x1f04405882304be) (w 0xc3dc87bf0f76 0x1d0c3a686c6950f 0x2a2e0ae81829513 0x2a363a087470f59)))) (q (q (q (w 0x1ddc547c6ef0f25 0x2a4e1e381b89523 0x1fb254ac1e703da 0x2a662e08a9794ea) (w 0xe6a54dc077030e 0x211454ec7a30e66 0x224c3e687d311ea 0xcd44cf4a9f911e)) (q (w 0x2a8604080871222 0x16d2551c7390b81 0x2a9e3c98aa58e8e 0x2aa60b4835d0735) (w 0x16a2555c7750f25 0x1d6c2e74aad8b1a 0x2ac647888ee955f 0x1e243d18ab391c6))) (q (q (w 0x170a55ac76b0cc6 0x2ae62c68ab782d2 0x5a43318a9f0b81 0x1d042e94abb8b1a) (w 0x19ac25d85cd8b9a 0x50c24d85b68ba7 0x2afe0868376957b 0x29aa560c73907c2)) (q (w 0xc6414a4a6b82ae 0x27341da898e9587 0x26dc55589b8958b 0x2b2637789b6958f) (w 0x1d92565c6ef1429 0x1cf43c94acd8756 0x1ff647387fc959f 0x2202568c7750f2d))))) (q (q (q (q (w 0x1ffa569c88b11e2 0x73c56ac83711ba 0x239c429437386e6 0x2b661d98ac495af) (w 0x267a438c8e110e1 0x2b165628ad9075e 0x228256cc40715a1 0x2b764778adb91e2)) (q (w 0x234c39d4adf8d16 0xeb44cf48d38fae 0x237441b4ae18752 0x2b961d5876695c7) (w 0x2b9e45a88d11121 0x220a574ca771065 0x2bb64518aeb91ce 0x222a577c6ef0d4d))) (q (q (w 0x13043654adb95b6 0x2bce45488a695e3 0x2bde3458af590b2 0x115457ccad71069) (w 0x2bf6579868895f7 0x24ca57fc4c10ba1 0x2b1448d891f0762 0x2c0e46e88849603)) (q (w 0x1e22582c7310f3d 0x2bb43424b0791d6 0x2c2e24985b29613 0x2b844c683b51369) (w 0x2c3e3ba8794961b 0x1e8a588c4c30b99 0x23c44284b138856 0x2c5e2c084f6962b)))) (q (q (q (w 0x252258cca7710a1 0xe3258dc93f0276 0xd1c16b4b1d8e86 0x28442208a16963f) (w 0x124c2dd4b2192de 0x2c961a984769647 0x1a72593c83d0731 0xd741bc4b298b02)) (q (w 0x1d4c3ab8a249657 0x26d409d8a12965b 0x2cc6377879a965f 0x2002599c7490f29) (w 0x227c43b48018fa6 0x2cd616284fd104e 0x1d8a59bc71305ad 0xda41c64b398eae))) (q (q (w 0x2cf61a9846e9677 0x1c9259fc4c3002d 0x1e5a5a0c6ef0e26 0x1f244144b43880e) (w 0x165c2da4829858a 0x2d1e53185be968b 0xb5a5a4c4130f2d 0x2b7452e4b4b8ef2)) (q (w 0x4d44d54b4d8d12 0x16d258dcb1b0266 0xbac16b4b4f8c6a 0x2d4e473883496a3) (w 0x27be4c189ef002d 0x18dc5aac6f50f35 0x2d66454883896af 0x16ac1bc8b5b910e)))))) (q (q (q (q (q (w 0x2d7e576868c96bb 0x16ba58acb1511dd 0x22a44434b5f96be 0x2d8e3a9876096c3) (w 0x2cfa5b2c6011269 0x8cc4e24b3f890a 0x94c15c4b67846a 0x199c5884b6984a2)) (q (w 0x2db617782d696d7 0x1e8a5b7c8f1115d 0x1bbc3914b718ee2 0x2dd6315869296e7) (w 0x16aa5bbc6ef0e49 0x209c1624b798e72 0x2dee3138ad0904f 0x14325bec62f1691))) (q (q (w 0x1a742a785df0a56 0x6bc2f74b7f8d36 0x1cf43cb4b818b42 0x18bc5c2c75f1707) (w 0x2e2653185c0970f 0x11da5c5c3530575 0x11625c6c233081a 0x2b8c4744b8f9632)) (q (w 0xfbc3c483771723 0x1e225c9c10d0c12 0x18243c44b959722 0x2e663198b22972f) (w 0xdda5cdc4990b6d 0x2640cc4b9d95f2 0xc9c103845c973f 0x2e8e25285b69743)))) (q (q (q (w 0xe645d2ca7711c5 0x2e9e3b5842b0f12 0x2ea629185270d4d 0xe625d5c49f0b65) (w 0x214422c4bad8856 0x10ac5c78398975f 0x2b5e56b88e49763 0x4c40d04bb388b2)) (q (w 0x205c46e8854976b 0x171c3ea8894976f 0x12643554bb9908e 0x1dfe3bf87509777) (w 0xdda5dec57909f1 0x1d543af4bbf8e72 0x2f0e3188baa9783 0x231a5e2c21b0d0d))) (q (q (w 0x21c638384fd10e2 0x1f4c47a8893168d 0xe6442088450f9a 0x223a5a3c42b0c9e) (w 0x16fc5e3c8f511ba 0x1ccc39c8b131793 0x116a5a3c64f168e 0x2f3610d8bcb8862)) (q (w 0x2294435c8dd10d5 0x1a2c5e7c4e5114b 0x2f4e3ba87ac97a3 0x23d4420c8dd1081) (w 0x2f5e3d1839917ab 0x2a025ecc1690739 0x23ea5edc7d711de 0x236c3df4bdd80f2))))) (q (q (q (q (w 0x2f86001882317bf 0x2f8e1298297051d 0x205a5f2c41105ad 0xffc5f24be791ba) (w 0x2fa62188a5a97cb 0x13f40018bdf10e5 0x1f2c472878897bf 0x2fb6542878897d7)) (q (w 0x20f41ce4bef8d1a 0xd741ba4bf18fae 0x2fd6472878697e7 0x21a25fbc64f0b7d) (w 0x2c9a434c88311ce 0xd741cc4b278fae 0x100420a82d697f3 0x2ff656e87a297f7))) (q (q (w 0x10c410d86570d16 0x1f1e3e487c697ff 0x238a3e4c36901f5 0x94c1474bdb97b6) (w 0x116a600c061051f 0x2bcc3414c038436 0x3016540865711ee 0x224a603ca7511c5)) (q (w 0x302e4228c099152 0x217e3dd885f0921 0x2cea606c4fd10de 0x114452d4b3b8256) (w 0x238c47a86870f12 0x223c3eb87cd1142 0x1dac2c685bf1116 0x10ac5fc488b8c02)))) (q (q (q (w 0x30462158bd6981f 0x304e301811b0b51 0x30561ae843d0731 0x1e2260bc6e70e49) (w 0x10f45eb4c198ed6 0x1a3260dc76b0cae 0x238c3c44c1d950a 0x2bd657a8458983f)) (q (w 0xec43b34c218d0e 0x1f3447487849847 0x11ca612c5a9110a 0x2ecc3c44c2787a6) (w 0x30ae57c84589853 0x2fb43434c2d86ee 0x1cac1778722985f 0x30ce56d86869863))) (q (q (w 0x2aa261acc0b0b89 0x30de44987d3108a 0x1e1a61cc77d05ad 0xf8c22e8c3b95ae) (w 0x30fe605839c987b 0x31060ae835d0b8a 0x29a2621c5470e55 0x2fd2534c21502ae)) (q (w 0x1f543fb4bf58f96 0x31161ae8c1a8fef 0x24fa623c7550ec1 0x2c0c4744c49821e) (w 0x122c3c285af1897 0x313635486ab0dce 0x1e24627c7310b51 0x1f4c474888718a3))))))) (q (q (q (q (q (q (w 0x1f4e41b88390f9a 0x1efe3e087bf0005 0x16a23e0c2591899 0x23a439c87cd110a) (w 0x20de3e9878906ee 0x21a62d7886909c1 0x221637382590d5d 0x16342d48ad317ed)) (q (w 0xc64188846e910f 0xc64188847298a7 0x295e52b818898ab 0x1a1a62bc55b0e55) (w 0xf4c3c44c598cae 0x317603a818698b7 0x1dfa62fc8a318b1 0xf8c41b4c618b3a))) (q (q (w 0x146c3c24c63822a 0x1eec45f86ec98cb 0x16ba633c4fd10de 0x294c40b4c6981fa) (w 0x20763ea881c902f 0x1382423c7d5108d 0xb5a529c68d114a 0x4545954c6b8512)) (q (w 0x1f563ea883a9657 0x1e2241dcbe10589 0x2f861e98bdb97b6 0x294a636c6e70f09) (w 0x1f4c1bb4a538ace 0x454638c73318df 0xb12631cc6307c6 0x1cdc1cc48239046)))) (q (q (q (w 0x16a4398878498e7 0x13f263ac88111c6 0xfdc16b487390e6 0x103c1fe82d698ef) (w 0x31ee398878898f3 0x1f2c44188e50b4e 0x2d7e3018b5e98fb 0x1fba63fc6ef0d51)) (q (w 0x624640c83511ce 0x220c5bc83789907 0xe32642c7cb106a 0x2ba45d64c8785e2) (w 0x322e08a83789913 0x32360aa843d14fd 0x1fcc436c8d110d9 0x312608a8c48991f))) (q (q (w 0x2c4a1b6c0f706d9 0x23bc5d68c918e66 0x2284477c7d7107a 0x3232649c22d0d16) (w 0x2c40f64c95842a 0x1f2c44185ae992f 0x326e37e87989933 0x1a3264ec85508b5)) (q (w 0x32860c48c9f94aa 0xe7a651c6fd0d51 0x29e40c44ca582aa 0x8b41108940994f) (w 0x32ae39987a29953 0x32b61cf8a79030d 0x169a657caeb0fdd 0x1ee40014cb18bfe))))) (q (q (q (q (w 0x10f465247bb8f76 0x1f2c44185a89967 0x32d653a88329107 0x1fcc40cc8d11031) (w 0xc42f87b8996f 0x2a2c54b85c28f73 0x32e62c6815d10bf 0x170a65dc2210d0d)) (q (w 0x5741ae8cbd987e 0x222e327888a997f 0x60a61cc6e51871 0x330e2d48cc1995e) (w 0xe72662ccaf0b51 0x1f5c41e8cc782aa 0x33260ac81868faf 0x21543f8c8dd0fe1))) (q (q (w 0x3336214839e9997 0x30ce3278c3317ed 0xa82667c7391759 0x1dd43d74cd184b2) (w 0x33561108c8c99a7 0x62266bcc8106f1 0xd741ce4cd980e2 0x3f42f885b499b7)) (q (w 0x16e424584e099bb 0x338654b818699bf 0x2892671c43108b1 0x193c6494ce58ca2) (w 0x1f3447a8a809927 0x129435547cd911e 0x339e21e8ab4911f 0x1c9a674c7390b85)))) (q (q (q (w 0x332c0c34ceb8d4a 0x1dac2158c2899db 0x33c60aa818699df 0xe32679c42908b5) (w 0x4440c44cf5880a 0x33e65c78bf899ef 0x1e2267dc0b501b9 0x33fe1bb8cfd8e66)) (q (w 0x1f2e3e5883511ca 0x3332472c3e319f1 0x2d641bb4cf982aa 0x2b6c3454b598fea) (w 0x323c0c34d018b8a 0x340e25285ba991f 0x16ca682c49909f1 0x20e467f4d078932))) (q (q (w 0x180c4434cff91d6 0x23c44094d098236 0x2aea41ec83d1a17 0x10a45fc4d0d887a) (w 0x34460b48cbc9a1f 0x1d9a5cec11b1739 0x46c6374d13876a 0x30ac1ba4c6f87de)) (q (w 0xfbc1078c2e9857 0x345e1da87649a2b 0x1d4268cc5970b9d 0x1a0a68dc3cf079a) (w 0x20fc6874d1d8ac6 0xf1c20c4d1f91ce 0x348604e81a08833 0x216422e4d23876a)))))) (q (q (q (q (q (w 0x229e34688a71152 0x170a692c33508b9 0x34a61d08d279816 0xe3a63bc40318ed) (w 0x2ba41bb4d2b84de 0x116c58c839e9a5b 0x20d668f88349a5f 0x347e355852d0d51)) (q (w 0x34c6087821f1971 0x16da699c213030d 0x87c22e4d358b2e 0x183c6374d3787d2) (w 0x34e63318b1298df 0x34ee1f7860f106d 0x34a269ecc4b0f11 0x1d9269fc43d02d2))) (q (q (w 0x149c3924d418766 0x5546564d438e56 0x6226a3c42b1a8b 0x1ec1534d49996e) (w 0x12bc33185c49a97 0x11c41a08c769a9b 0x183c5564d4f88ea 0xd2c2204d51821e)) (q (w 0xe2a6a9c47108ee 0xbbc3ca874905d6 0x34f669e85a89aab 0x2cd26abc60f0b51) (w 0x1b2a6acc1a70352 0x172a6adc7550d46 0x199c2e54d5d8cd6 0xbac1c94d5f8b3a)))) (q (q (q (w 0x198c5244d6188ee 0x297c56985a89ac7 0x1ec03a89069acb 0xfe420482d69acf) (w 0x331666281809ad3 0x2cd26b5c23b08ed 0x1afa6b6c7010e06 0x15c0cf4d6f8e6a)) (q (w 0x2ab456985c29ae3 0x29726b9c58d095e 0x1ce42e34d758cc6 0x35de42188910742) (w 0x1afa6bcc34308e9 0x224c39b88a9116e 0x35da449c5c31a52 0x22de21e81690cc6))) (q (q (w 0x18ac6bbc5770d39 0x22d646888b49af7 0x1a6a6bec5710d35 0x1a5a6bfc5710cd6) (w 0x22ba6c0c6670c3a 0x24c5da48af9a16 0x360e0628d589a17 0x69406180c51075)) (q (w 0x82c0ff8203034e 0x288c3318a4a818b 0x361e5ad85ac9b0b 0x36260cf802d0335) (w 0x170a6c5c1330725 0x16043954d8d9ade 0x36465e38a5e9b1f 0x364e016802f0725))))) (q (q (q (q (w 0x1e526cac6e70d59 0x163450d4d978dde 0xc4c5a84d99941a 0x198c6c88d7496a3) (w 0x355c4a94d9182d2 0x1b2a6cdc0fd0266 0xd9c5a84d9d80b2 0x367e23b838d0726)) (q (w 0xe2a6d0c13b0b6d 0x1d341c74da38e9a 0x369e2cb8da09b4b 0x1a726d4c3170f5d) (w 0x1f1c0014dab8a4e 0x73c0558d588f8f 0x1b1a6acc20b0392 0x19b42e64dad8eb2))) (q (q (w 0x1a8c3ae86ca9b5f 0x36ce03c84e69b63 0x16346dac4af1125 0x36de50b8a25140e) (w 0x1e926dcc4311569 0x321c1c74dbb962a 0x36f63368aae990f 0x36fe003800502ed)) (q (w 0x370647b8c090b8d 0x36e61f4860f1b71 0x38242dc85d10b5 0xcc0f64dc38b0e) (w 0x34e45e385c09b8b 0x371e3b58bc78cc6 0x5ca6e4cc390f5d 0x22ca0b9c175001a)))) (q (q (q (w 0x189c2da417591ba 0x237632286969167 0x372e20583fb05ad 0x10726e6c11b1aad) (w 0x1b126e7c2c705a2 0x16346b24dd18d46 0x374e01885b69acb 0x1e82404c85d1011)) (q (w 0x131458b4dd58ed6 0x34e63b58d389baf 0x1ed43d887131871 0x189c3778aa69bb3) (w 0x100c1a684769bb7 0x377e3a286ac9bbb 0x1b7c3ca4de18f26 0x11c41c68d9f0e92))) (q (q (w 0x1cf43da4d9f880e 0xda40bb47b38f66 0xa4e12982928f6b 0x1e02148c2530521) (w 0x1b8438e46e58dca 0x134624284d08e3b 0x1332267c485099d 0x120c25344cd890a)) (q (w 0xa561298294894f 0x2b0a138c25104e1 0x1d5c3af478184a6 0xdb61e6836c9587) (w 0x29c25a8c25116a1 0x1b5c3764a718266 0x1bae36b86ea8ddb 0x1242142c24b0509)))))))) (q (q (q (q (q (q (q (w 0x11f425c449188f6 0x1c2636c87088973 0x1a82383c6d90e0d 0x92412f46a18db6) (w 0x986124826084bf 0x33326a6c1571a99 0x10446aa4de382d2 0x2dfe2418b7e9aab)) (q (w 0x351a69dc11b1a75 0x182468a4d478426 0x35b636c8d6c9a2b 0xa543c249150d) (w 0x1ef400147c58f8a 0xe3e180028f7b 0x142014c7cf0051 0x1f9407540518fb2))) (q (q (w 0x3ae3f380ea8f87 0xb123e7c81f0589 0x209416247d99042 0x1f9643784fc858b) (w 0x13f23f3c87509f9 0x21e427e481f90ee 0x148643d852089fb 0x1cea350c8ad0d41)) (q (w 0x236439d482191aa 0x1cee46b873a904b 0x1f0a402c8f11009 0x239c07547c391e2) (w 0x1486473852081d7 0x1f8a410c8e71041 0x234401447e391a2 0x1fd645487f48053)))) (q (q (q (w 0x142403c8a9100d 0x217440140519152 0x1f3e46f87ce9007 0x1ef23f2c8df0fc9) (w 0x23843ec47bd91c2 0x203646d880c8fb3 0x218242ec8db10c9 0x232c00148619196)) (q (w 0xb1646582c48007 0x218a3f3c8cb0fcd 0x227c44d4863913e 0x1f1644f87c490cb) (w 0x1fea40fc89f103d 0x141c00b47fb909e 0x121e24380168a0f 0x5a241c483002d))) (q (q (w 0x11e400b484f93d6 0x1216242801688f3 0x5a244c489002d 0x142c00b45018a02) (w 0x21be4ea80168a17 0x5a43ac9d9002d 0x27cc00b4877937a 0x21ee4fb801690f3)) (q (w 0x5a44dc9dd002d 0x248c00b489f93ca 0x22b64f080169153 0x5a465c9a9002d) (w 0x251400b48d1920a 0x5600a850c802f 0x143246ac9670a19 0x44286400b8016))))) (q (q (q (q (w 0x14364bf88d48023 0x213a1b6c25506d9 0x259423c484f92fa 0x122612b848888f3) (w 0x21ba350c24f0d41 0x25bc43a486f92d6 0x21de4b0887690eb 0x21ea43cc98710f1)) (q (w 0x25cc44d487b9316 0x227e4bd889e9137 0x22b2454c9191151 0x257446548ad92ee) (w 0x234647f88d09197 0x115200bc93b002d 0x23562148aa91632 0x255246bc0891bad))) (q (q (w 0x341246cc3e107c6 0x544f748db8b02 0x237e51f800b0022 0x23862c0849d09f1) (w 0x239e21481690735 0x23e4478c8470735 0xd7421e8d7511ff 0x1bcc20d490582d2)) (q (w 0xe4c1c786a906ce 0x1c8a491c2691b4a 0x4249dc6f10af6 0x2aa24a2c6690cde) (w 0x106c1c64967887a 0x25f63a4877d190e 0x9a44bfc369071d 0x1ec419084449353)))) (q (q (q (w 0x1efa222c77517a6 0x17042e285950962 0x198432d881e937b 0x27661ae88e693ab) (w 0x27761f183e9127d 0x19bc4f0c5710d25 0x27ae2cd848293cb 0x27ce1b081a50f85)) (q (w 0x80a4fbc70b1511 0x80c06381ff1b06 0x23561f088d49513 0x321e1ae8d2d1551) (w 0x2a7c52f4d758852 0x375e22184749b07 0x3626f2cbb70545 0xe2a6f3c313063e))) (q (q (w 0x163c5ef4de9806e 0x32bc2d74bdf8b22 0x43c6f6c1891bd7 0x2de41bb4def8c06) (w 0x2d2a5bccb5315d6 0xbbe3cd879705de 0x20ea41bcc71106d 0x1ec25a5c27704fa)) (q (w 0xd0416b4c718eea 0x53c3df4df18696 0x2dc63248b709be7 0x6226fac7470ba1) (w 0x192c3434df78216 0x37ee01c81469bf3 0x1e8c2f887690f2d 0x9241514dfd8d06)))))) (q (q (q (q (q (w 0x2b743434dff8496 0x17cc3248b711c03 0x38161b2839a9c07 0x19243434e07829e) (w 0x31c2705c5f31c13 0x17cc6fc4e0d8eb6 0x38460a681829c1f 0x298c2d44e138206)) (q (w 0x228c4508aeb1562 0x19c446f4e158d0e 0x334c70685551c2f 0x1ce41cd4e198eb6) (w 0x1fb45758a770b52 0x386e0aa81830fde 0x212a70ec7790f2d 0x1faa1fac3f5058a))) (q (q (w 0x17dc70440038006 0x382613d86be8fd7 0x387e097814308f1 0x29ca710c1410b69) (w 0x18c45854e238976 0x389e07f87c49c4b 0x2c008801510ed 0x38ae39983989c53)) (q (w 0x21ea716c2790739 0x38be522800b0022 0x23e058808f01c1 0x37ca718c0691991) (w 0x1ec0c34df382b2 0x38d60aa839a9c67 0x23e471bc80903fd 0x211c5588a9c9c73)))) (q (q (q (w 0x1a3254ec8ab1142 0x1e1c5204e3b8c02 0xfc271ec6d70dba 0x3f42da4e3f9092) (w 0x390e36e87849c83 0x1eda722c76f0f11 0xc1c3d04e478eb6 0x11ec2d34e498606)) (q (w 0xc1c3d24e4b88fe 0x38ac7244e4d8606 0x20aa715c3030602 0x1f9443e4e4f8f9e) (w 0x10d41cc45698ad2 0x1d7426085ca90fb 0x21f61b1887c9ca3 0x2f92729c2ff0675))) (q (q (w 0x395612986e1063a 0xe7a72bc7370d7d 0x390a72cc3030602 0x9241524e438dae) (w 0xb743c64e5b8496 0x397e1ec8e449cbb 0x1afa001c0030245 0x44c0c44123809a)) (q (w 0x150c35d4e6180de 0x12c0914e638a7e 0x39963df882e8247 0x1caa733c41f0731) (w 0x6ac1004e698e16 0x39b603d82a49cd7 0x1e5a737c55d10e5 0x101c738c3910e92))))) (q (q (q (q (w 0x1b7436c879e9ce7 0x10943b987a29ceb 0x39e626086c49cef 0x165c2dc4e7b8e16) (w 0x39fe2c284f29cfb 0x194c345853d0f3d 0x3a0e21284589d03 0x622742c03b0905)) (q (w 0x108c22c4e8780f6 0xc147354e8987b2 0x3a2e07e83909cd7 0x3972746c0230549) (w 0x165c57f4e5d85c2 0x3a4614d839c9d1f 0x3a02749c14310f1 0x9447424e958e5e))) (q (q (w 0x38a64e58e289d0b 0x1e8a74bc8c90e0d 0x10b422d4e998ca6 0x3a763b987a09d37) (w 0x3a7e2db852b0c7d 0x2c3a750c71117a5 0x1212751c4110dee 0x14545304ea5802a)) (q (w 0x233c3834ea78a22 0x3aa62ad84f6919f 0x3aae3c286e70e59 0x3a0a756ca55030d) (w 0xcbc4134e8387b2 0x4444d4eaf8652 0x3ac650f80150016 0x229634588a509cd)))) (q (q (q (w 0x3ace22d8bb7054d 0x254a75ac3d31831 0x16144884eb787d2 0x3aee0978b9a9d73) (w 0x237c2bc849309e1 0x172c2e8867100aa 0x130c2cb875b1c46 0x3afe42d84589d7b)) (q (w 0x1a32760c5970ba9 0x39dc59a4bcf979e 0x1fc442a84589cef 0x332e66581889d87) (w 0x116a762cab10f49 0x188c46f4dbb9b76 0x1de43cc4ec78c6e 0x3b2e40382029d93))) (q (q (w 0x29dc5588c910735 0x3b362208dd89923 0x3b3e3f9886d09cd 0xd341a184411b91) (w 0x22be45782a49b93 0xa92768cab10f45 0x1c2c6a14ed384f6 0x394276ac70b1b92)) (q (w 0x29e46594e518b2e 0xc7416b4ed7830e 0x1d143bc86cb0d8a 0x3b663cd87970dee) (w 0x3b5a76dc55b0d09 0x130427b4ed782aa 0x15bc2bc88de9dbb 0x3b865ea8a809dbf))))))) (q (q (q (q (q (q (w 0x2ecc60c4ee39966 0x3b963bc87949767 0x1e52700ce0114b5 0x3b9e16b8be50dee) (w 0x38c47098e610f7d 0x3bae3b58c2e9dd3 0x22e2776c0111d09 0xfa46144eef908e)) (q (w 0x30ec22c4c298c12 0x194c324881e9877 0x194c32488729de3 0x180c0878e149de7) (w 0xa9c5db84549deb 0x291400a8e2e9def 0x3b1676288a09c5f 0x351277cc8f90f49))) (q (q (w 0x104c5ab4d458852 0x3bf63fa817e9df7 0x32dc0c34eff908a 0x15443db4cb7854e) (w 0x3c0e30086869e03 0x1a1a782c5650d19 0xd0c16b4f078c12 0x9441c54f09869a)) (q (w 0x1f5c3f64f0b84aa 0x3a8e75184409e1b 0x1a2a787c749071d 0x5a788c18914aa) (w 0xe4a789c1410286 0x130c7524f15880a 0x29dc1cd4ea58976 0x4bc2424f1790a2)))) (q (q (q (w 0x130c04284f69e33 0x3c4e0978f129e37 0xa3a648c42b1921 0x3c7636586c5063a) (w 0x1a2a64ec7f11939 0x13da78fc14b153a 0x13ba042c0850b0a 0xa9a790c4f70062)) (q (w 0x9ec6974817902e 0x3c9609785b69e47 0x1e32793c27b1d65 0x2bb42d44f2987a6) (w 0x37a41c64aed8d0e 0x3cae08788829bd3 0x1e7a796c59f090d 0x1e7a56ec68715ba))) (q (q (w 0x2dc0f64f2f8ed6 0x3cce38987ae9e63 0x3cd637a86311555 0x3cde32b84311b75) (w 0x3a6a79cc7530ebd 0xf4c7454f3b865a 0x61a745c4590306 0x392c4eb4f3d89b2)) (q (w 0x554214839a9e7f 0x398e731868a9e83 0x1bb424888631185 0x393e727833890c7) (w 0x3d0e21382810731 0x37cc7a2c2830739 0x3d1e41388230f8a 0x398c29e85390d75))))) (q (q (q (q (w 0x1c2646387088d77 0x1a2a463c33308b9 0x19c42e54e638caa 0x39ee3ad8e7a9e93) (w 0x133a7a5c3e30f0d 0x3cc0dc4f4d8aa2 0x190c281863c9e9f 0x8ac2b3868a8c7b)) (q (w 0x37c01580c08c87 0x1594344402b81ba 0x3d4e2b6869a9ea3 0x11227aac82111e5) (w 0x1342223c44705a2 0x100c6b044498a9e 0x189c2dd4d618882 0x52400680a29eaf))) (q (q (w 0x36266c4819b033e 0x3d663ac870b1b91 0x28a7adc059099d 0x161c2bd80110016) (w 0x367602b8d9c9ebb 0x1cb27afc6f10d5d 0x2a143444f618de2 0x3d8e39885c0950b)) (q (w 0x3d963438adb0b81 0x372c2378721161d 0x34527b3ccd30e26 0x23ca68ac6570ed6) (w 0x3da652d876b17d6 0x121a7b5c60907de 0x19447b24f6d8112 0x173c2a784ce9edf)))) (q (q (q (w 0x3dce3778b0e9ee3 0x3dd66ee844108e1 0x3dde0cd80550341 0x3de661787311ec9) (w 0x1e327bdcda50d55 0x1cfc3554c1d983a 0x1bcc13686a89efb 0x3e060b48d649eff)) (q (w 0x16e27c1c11b1ac9 0x1a8c3544f858d4a 0x3e2635186a69f0f 0x16ea7c5c5970ba1) (w 0x3a8c7b34f8d8932 0x3e3e25785c49ecf 0x10347c8c63515a1 0x2ff65fe86869f27))) (q (q (w 0x1d827cac15d0b81 0x1afa7cbc6ef159e 0x165c2d94f9995ce 0x3e763a98c709f37) (w 0x1cb27cfc3170f65 0x7040ff4fa18b02 0x3e963228a5e9f47 0x17d432385931ec9)) (q (w 0x397672e845c9f4f 0x160434d4fa987ce 0x17642ee85a89f57 0x92c12683988bbb) (w 0x3ebe0ae85c29f5b 0x161c27080771205 0x3ec623d847d0ab6 0x11dc23883cb16a1)))))) (q (q (q (q (q (w 0x3ed635187509f67 0x3ede3ab85cb099e 0x195c37f87ad13e9 0x201c13d81ff0d86) (w 0x210c4228991116a 0x10a40b8839b076a 0x52c240847d0436 0x3eee1ae83769f73)) (q (w 0x3cc2f681a31f71 0x172c26089e30b9e 0xd742f485eb0eae 0x3ef60b885ce9f73) (w 0x3efe3ab85eb0bd2 0x3ee47e0c69713bd 0x173c7df818d1f6e 0x17a42f585ed0a12))) (q (q (w 0xdbc1b687570bc6 0x17a42f585cf01e6 0x3cc2e74fb78eae 0x3ee63ab85e90bd6) (w 0x3f0e2d980390b69 0x26ec1d98fb91f79 0x1d5c2f485eb1f6e 0xeb47dc8fbe9f6f)) (q (w 0x37ba7dbcfb7134e 0x37ac0c14def8442 0x43c11086031bd7 0x3ef612086969f73) (w 0x7fa7dfcaeb0b4d 0x195c47c8809087a 0x8843464fc59502 0xaec1a889029f8f)))) (q (q (q (w 0x2ce27e4c06500ee 0x1fdc0c14fb79f6e 0x3f363008e4a9f97 0x3f3e1e98a6f134d) (w 0x3f463b18797074e 0x11e420983ab04cd 0x1ec0d789a71322 0x61c4a180fd022a)) (q (w 0x26ec1168fb91516 0x11ec7e689f11fa2 0x1fdc0ae85e30bda 0x223457588950faa) (w 0x11f423f89d31f5e 0xda4742426793b6 0x6c27dcc393071a 0x3ee420983c71352))) (q (q (w 0x16e44ec89a70756 0x60c03d80fd1322 0x178c2f5822d030e 0x22543fb884702ba) (w 0x11f423f89d31f5e 0x3f4e08681829fa3 0x10344d389430442 0x3f444dd8797080e)) (q (w 0x1fdc0ae85e30bda 0x11f423f8faf112a 0x1dac3d889f49fa3 0xd741cd8821083e) (w 0x5742f485ed0902 0x3ebc44a8847111a 0x60a7eac47d08fe 0x1ec4c84fd7845a))))) (q (q (q (q (w 0x11e27ecc3ab030e 0x1ec4c889a9094a 0x1fdc7ec8e1f030e 0x11f423f8faf112a) (w 0x387c2dc815d13a6 0x27c47ea89a7042a 0x17ac13389d71fa2 0x1382133c9db0bc6)) (q (w 0x81c03d86990ab6 0x11f41d58fd91322 0x178c2f4876108f6 0x21b444a87f702ba) (w 0x11f423f8faf1122 0x16d44eb44e193be 0x1a5a7e8c0fd022a 0x269c7e88183040e))) (q (q (w 0x1fdc13389df09c2 0x11f44e98faf112a 0x178c2f485eb08fe 0x1a4a133c9db02ba) (w 0x17a42f184e18b02 0x198c54f85c69fa3 0x3f6e0878cb89fab 0x3f7608786030b5d)) (q (w 0x16d47efc0ef08f1 0x17ae2f185eb1f86 0x3f86327842b153d 0x250c3cb8b491f9d) (w 0x275c7e68fdd13e2 0x22343ea8aeb0bd6 0x3f444ef8faf112a 0x11ec23f847d04ce)))) (q (q (q (w 0x99e4ed85e30bda 0xeb44dd89d9134d 0x225442387610766 0x248423f847d156e) (w 0x99e7db89db04ce 0x3f344408a75156d 0x37027e7c47f08fa 0x11f40b48d390cc6)) (q (w 0x11f47d74dc188fe 0x86c7e04fd188fe 0x225440481ff040e 0x11f40b486630b8e) (w 0x178c2f481a308fe 0x43c2d54fc18856 0x33d27f1c47b08fe 0x2aa44d383a7027a))) (q (q (w 0x250c0d78479087a 0x22344238aeb1fc6 0x33d64dd8fd1112a 0x250a7f1c60f1c95) (w 0x2d0c20689a71a12 0x2bac7e689f10f2e 0x3ef44ef8bf7111a 0x17ac4eb8cf51242)) (q (w 0x1d4c4fa8fc11376 0x3edc4ed82670e86 0x17a42f6847f08fa 0x2d6c1bb42678bc6) (w 0x33d638987b28bd7 0x3d92684c1391fbd 0x5a47dbc651041e 0x4fc24d85ba9f83))))))))) (q (q (q (q (q (q (q (q (w 0x316e62d83909fbf 0x2ade23f847d156d 0x274a7f2c5870d31 0x99c4f64fe78b02) (w 0x3fa625e86c484cf 0x6da7f5c7590e2e 0xe4a7f6c36706d2 0x1c2c3d64fef84d2)) (q (w 0x38dc44a4ff18eb2 0x2adc32881691c6f 0xf8c4698c1e9fe7 0x307e240847f06ba) (w 0x6ca05dc0bb1529 0x11f47ea4a95846a 0x171a7eac16908fe 0x38de23f847d1c6e))) (q (q (w 0x1eca7fac775151d 0x3fe63888ff78cde 0x392e55b8ad31c95 0x3fee00a800b08f1) (w 0x361c1bb4ffd8ae2 0x3ffe08d83769b0f 0x9c2800c75d0ba1 0x10343cd500385ea)) (q (w 0x2e32803c6ef200b 0x1d7457f500986a6 0x120423e8e0895ff 0x40362068796a017) (w 0xe4a7fec57b1ff9 0xe8c1c94fb39f66 0x130478e500f84d2 0x18d43cc4f1d8eba)))) (q (q (q (w 0x1dd42058794a023 0x4fc23c50138dfa 0x3ec47f3501581de 0x23c647888949f63) (w 0x1e5a7f3c5f115a1 0x1dd40d986351526 0x2fdc3278a9ea02f 0x406623f847d02ba)) (q (w 0x165c7e186350365 0x10ac23c901913b6 0x3d5a80bd01713ea 0xf1c0db9015094a) (w 0x189c7e187470f2e 0x18d4681501b88f2 0x405c49081b30272 0x405e23c901b13be))) (q (q (w 0x317a80dc6fb0f31 0x11ec23f85a715d6 0x239a62fc9bb0436 0x3ce44fa501d908e) (w 0x234a62fcc5f203f 0x4086240847f0ed2 0x1de40dc50238f2e 0x2a4c13390258f2e)) (q (w 0x405c4eb8c5f0be2 0x317e13389ed1376 0x6cc549862f2049 0x2a4e1338c5f13be) (w 0xe9c09e81d51f65 0x10343a4836d1686 0x317e1d38de886db 0x75423883cb0371))))) (q (q (q (q (w 0x37a62069025081a 0x45481088810b55 0x3ece1ae847b08fe 0x365a80bc40d2049) (w 0x405c31a89d71f66 0x269c6f483b31242 0x27a4206836d18be 0x27b4549847904ce)) (q (w 0x2a4e2b9869a86db 0x6ca6f4ca970305 0x1d9a1b6c26706da 0x37a45354fb38766) (w 0x2ce44d389db021a 0x554107847d071a 0x173c2a785d09bd3 0x40864ed8757202f))) (q (q (w 0x60c3f68a7514d6 0x37a41d389a7021a 0x83c7d9892102aa 0x37a623e862713be) (w 0x554104847b1bd5 0x9042384deb821e 0x18ec6f589210766 0x6b44a18de913ae)) (q (w 0x3cc07c80ef0796 0x14c400a85f101ee 0xc4c5b64de993d2 0x27a44b2847108ee) (w 0x2db411981b496db 0x7540da4deb8766 0x1d5c2e74b6d96da 0x11f4110885ea04b)))) (q (q (q (w 0x3264446485f88fe 0x277c31389d71fa2 0x17c423d810d10be 0x45465c485f82ba) (w 0x277c4eb8215204f 0x217c4a1862f0c6a 0xe9c4d3902108fa 0x37a46f5892116da)) (q (w 0x1e5c3ca8531002a 0x217e07980f913d2 0x10a40aa8a9d0d0d 0x405c00a4b6d845a) (w 0x1d5c07980f913d2 0x14c458786769bd3 0x3e42e7901b0c56 0x37a427f875701e6))) (q (q (w 0x37ae1d6838c9bd3 0x11fc23e8c33203d 0x72280dc5f10436 0x46c56ac37715aa) (w 0x37ac4d3835d07c2 0x275c1068fdb1242 0x277c31786271286 0x68c23e85f12036)) (q (w 0x276c3cb80ef01ee 0x217e42f89bb1bd2 0x37a6469883306ed 0x2d5280dc42b1fa9) (w 0x173c33580150c56 0x3e44f4901b13b6 0x153c33b4b5581e6 0x3f544ed85cf0ba2)))))) (q (q (q (q (q (w 0x3e42158b5513ea 0xe325aac9f501e6 0x18c45a24fd5874e 0x38d61ae8e34a037) (w 0x20fa810c3b31671 0x40844908e351042 0x40a61ae848108fe 0x171a815c8471551)) (q (w 0x5a43318c37986e 0x269c21e902913b6 0x27d45aa89bb1faa 0x217c39e87690eea) (w 0x3dc077847f08fa 0xf1c20681b481df 0x11fc08d8d8690bf 0x302455b4b5588f6))) (q (q (w 0x269c1ae88e7108a 0x26ec1e381b50826 0x361e56189da956f 0x3be077885f156e) (w 0x217e4298aeb1fb9 0xdb255bcd311285 0x3be4f6826701de 0xd741f7810d15a9)) (q (w 0x2b5629585b686db 0x34c62cb8e9f1689 0x26ea56acad50b69 0xaec7e4832708ba) (w 0x1947ec807b1322 0x3a7c2da4fc9830e 0x126c137803c9d3f 0x274c74f80f9090e)))) (q (q (q (w 0x216c4b282731f92 0x5743fb818700ca 0x225440181cb014e 0x276c23e847f1f5e) (w 0xdb44d38e1f1a62 0x8844f886090346 0x32f2053c94313be 0x2a0c0ae80a719fa)) (q (w 0x11f423f8faf111a 0x269c70f8d3113b6 0x277c304822106da 0x29e0d189f11286) (w 0xfa44dd8fed1fa9 0x269c70f80a707a6 0x27c430481a306da 0x29e4a189df0442))) (q (q (w 0x2344e98a531205 0x11ec23e80650126 0x3a7c07c81b28397 0x29e05389211a12) (w 0x2340e5822f1205 0x81c2148ff28397 0x294c0bb819894a7 0x11e480a81a30396)) (q (w 0x35020e5c59713b6 0x17c46814a538e82 0x405452989bb0396 0x40545d189ed08f2) (w 0x40545d141cb88f2 0x27b407780a708f2 0xc9c15b4a5384ce 0xdd422e827304b2))))) (q (q (q (q (w 0x269c1ae83e3197e 0x1ec3b289911fb2 0x61c03287d510b6 0x11fc7d788950fee) (w 0x2e8e0ae822d08fa 0x17c4346855b09f1 0x2e8c4e9849b0b76 0x1fdc450818700ca)) (q (w 0x5747d7889514ea 0x294c3a0859713b6 0x27c423f847d045a 0x72c4908479202a) (w 0x99c4f680ef014e 0x15543d74a5393be 0xe6c4fa841f0f62 0x223441088470ed6))) (q (q (w 0x269c7d7835d112a 0x276c62f800b02ba 0x1d3c2cb81db0c66 0x16dc2dd87410e8e) (w 0x120423f89e908fa 0x27c452989bb094a 0x72c4908479202a 0x99c4f680ef014e)) (q (w 0x19cc81241cb93be 0x294c7b789da94a7 0x55410a8fc513ea 0x294c4ed4ba388fe) (w 0x2ecc529cff313ea 0x26ec10d842907c6 0x2e8c490819b0766 0x16d42f880f30346)))) (q (q (q (w 0x3f145294ba381f2 0x26ec0aa82150852 0x269c6f58fd51242 0x76c0ea80151746) (w 0x3cc07b85b515aa 0x29c80a81cb01f2 0x27b413381a313d2 0x29e4ef80ef13e2)) (q (w 0x116207bc6d12015 0x294e1f181cb9e2e 0x1d5c1e783cb0f61 0x3d3c07c8aae879f) (w 0x2a044fa83cf0372 0x3f344408ab113b6 0x3e64eb89f113be 0x24841e7c2150d0d))) (q (q (w 0x18045e289bb2042 0x277c7e68aeb1146 0x275c07c864513e2 0xcd422d40f993b6) (w 0x317e21488e49747 0x29c4f6826701f1 0x29c4eb8fcf01de 0x29e07789f113be)) (q (w 0x376207cc9e91ff9 0x8d40da82cb0796 0x34264b280f90d36 0x307c2f880f90d25) (w 0x34c63b583ad134e 0x30da6f5c86d09c5 0x19b44ed842902d2 0x30de322847f08fa))))))) (q (q (q (q (q (q (w 0x27d43b58f5517d1 0x120423f8645186e 0x1d4c6844e1f86ba 0x269c70f8d3113ea) (w 0x27c40538767075a 0x342613389ed01de 0x26ea698c41f08e9 0x34264f68d091f66)) (q (w 0x33ba78bc35d1041 0x269c1d389bb07d2 0x7542f8894306da 0x68c34d8693040e) (w 0x11f40ae85c686db 0x10f471a4f4f88fe 0xd7441288471eab 0x20963b5848108fe))) (q (q (w 0x1d9a7e2cf4f1b0d 0x2fa44dd8fc9874e 0x269c7e28c0911ee 0x1a627e2c645104a) (w 0xd7439d4fcd8476 0x1cee3b5848108fe 0x1d9c7e280f906d9 0x3f1631285ba86db)) (q (w 0x27c44f6826706d9 0x342449080a701de 0x173a053c9ed203e 0x1732077c5cb00be) (w 0x18bc0d942678992 0x300e2148c0286db 0x34263ab859701dd 0x7fc7e7c8071089)))) (q (q (q (w 0x3f760aa8f410852 0x17427f6c355056d 0x10a44dd4ff380ba 0x5a4103823b1c6e) (w 0x3ff631a90069c6f 0x11ec23f81150b55 0x4056134838ea017 0x22ca814c7610e86)) (q (w 0x1cf43a08797070a 0xe16313875f0ece 0x1e54816c3830d51 0x1d9c39e873f205f) (w 0x26ea818c6ef0ebe 0xe9c5be8921156e 0x1d7c3b3873d075a 0x1d043af4ab788fa))) (q (q (w 0x6da81ac8b32067 0x376c59883c703ae 0x277c00686271522 0x75c8118880836f) (w 0x11fc07e81490b56 0x269c4eb835d08f6 0x15242bd801083af 0x376e34b869d0bd2)) (q (w 0x682811c47d1571 0x250c1da8087046a 0x3dc490811b1322 0x2bac45a900b0b56) (w 0x75c811888d1122 0x14006847b08fe 0x40c44d389d713be 0x75c2f1836c83af))))) (q (q (q (q (w 0x277c4f1800d036e 0x75e03b8186836f 0x392c4eb86290365 0x277c00685f10bc6) (w 0x27d43a98dd886db 0x26ec16583cb1b82 0x8d412085e90362 0x6ca0d8c965152a)) (q (w 0x68c32285e91c6e 0xf2c7d886928797 0x24847d7889110da 0x27c41b68ddb0362) (w 0x11fc4f4847d036e 0x6c64ed89df001a 0x27a46ed83cb09c1 0x6c44e989df001a))) (q (q (w 0x3f544d341b793b6 0x30246e0873b1376 0x19144a285c713ea 0x27c4008856d0d36) (w 0x18bc0ec862d03aa 0x6e40d983cd078e 0x27a423e81b70bc6 0x274c4ef800d08fe)) (q (w 0x6c64ed81690362 0x275a0dbc8471759 0x29a0eacab7070a 0x29e5e08ac30362) (w 0x24844c8827b197d 0xe9c1d983b1134e 0x2d1a0d8c47f08fa 0xed44c881d984f6)))) (q (q (q (w 0x26ec21590191242 0x1d7c3a989f50362 0x276c0d8c47d0ece 0x29c5e089e31586) (w 0xdb63278be8814f 0x2d3a1e3c5971c49 0xdda1e5c597026a 0x15bc27c43cd87de)) (q (w 0x1c8639084728e77 0x3ba54ac7110f65 0xe6a55bc73d0e8e 0x1e6a65fc1ff1f9e) (w 0x37044f84dab9b56 0x376e07e8b9a9b83 0x1a521e6c35d0799 0x12542784e258aee))) (q (q (w 0x3eaa725c5771c6f 0x29c4f64fb18cda 0x8ec20281e8814f 0x402e10984589f9f) (w 0x17c43c950198852 0xd4c39650238dde 0x3e600880f8a063 0x3ea7e5c1551f95)) (q (w 0x5b409383690b3e 0x174c5b58010a06f 0x40e6336869296d7 0x297281dc59b0b69) (w 0x447fd503d9562 0x3b963778ee49ff7 0x3e62b889e901f1 0x1ca24f4c9e91ff5)))))) (q (q (q (q (q (w 0x5bc1334ffb8626 0x238281fc66b04cf 0x392c5b548e18126 0x2dae044816f0986) (w 0x1aaa725c59b1735 0x5540c150418d46 0x199c33589e8a087 0x15242a587b2a08b)) (q (w 0x412624c84eea08f 0x2d5260fc76b183d 0x2ee44b3504b87de 0x1d1c3c9496782d2) (w 0x148c29385b31773 0x276c6dc89baa09b 0x27d434d8b390482 0x36e64f883ad16c6))) (q (q (w 0x412a827c2410d35 0x36e44d3904b86ba 0x18b44eb89f11286 0x1a4c2f886250c56) (w 0x412e82589f09b73 0x276c2df8ad31fc5 0x412c4d383ad1672 0x18b44eb89f11286)) (q (w 0x11f42f886250c56 0x2b4e6dc864508fe 0x140c27f8b390cf1 0x412e6dc83ad16c6) (w 0xcd44eb8b9d08a9 0xed40c989912036 0x30dc4f886791672 0x250c21483e11c3e)))) (q (q (q (w 0x8fc11a89bb1206 0xd7434e82070482 0x36e4569904b134e 0x23c20c9c50309fe) (w 0x2b4e1ae8f4f02ba 0x30dc4fa842b1b0e 0x2e7632289ed1242 0x264471a80751dfd)) (q (w 0x30de0aa8b390762 0x191461b8ad313b5 0x2d8c2348ad095a7 0x434569843d13ea) (w 0x90c11d89031286 0x1a741038b9d1376 0x64c490862b0d26 0x209480f4ad393da))) (q (q (w 0x248456989f113da 0x3cfa412c9ed0326 0x2642569c5f10c4a 0x8e44818ae500ea) (w 0x11f47ed8a671286 0x1d8a5cec20702ba 0x124c3a089d31fb2 0x60c07e85bb15aa)) (q (w 0x1a741038b9d13ae 0x22343fb8aeb15a6 0x24847a7815d112a 0x124e3228d870326) (w 0x220453a8fd11b0d 0x275c4a1810f0b5a 0x1a4c2f886250c5a 0x248441289a70926))))) (q (q (q (q (w 0x27b423d847f0326 0x8d411d83b68327 0x1d8e215839a8927 0x2b4e0ae882586ba) (w 0x27d25cec27b1829 0x11f4334896792ce 0x259a60ac64508fe 0x11f460a89e90cde)) (q (w 0x41144ed864508fe 0xe7c215901e92cf 0x5747a78895108e 0x264449089bb04f6) (w 0x269c1d583ad074e 0x191482289db12ce 0x276c0ea8dc092cf 0x26ec79c8ac313ea))) (q (q (w 0x329c66341d5874e 0x250c481810d00ea 0xedc249827b0486 0x269c1ae82071322) (w 0x307c4fa44939242 0x17c43138f3913e2 0x45465c8d869207 0xec44dd890313ae)) (q (w 0x27b423e89210926 0x275a249c9a7040e 0x250c48183e116aa 0x124c1d982351376) (w 0x269c1ae85f113da 0x259c349869b03aa 0x27b40c98bc113c6 0x3ba0c9c9ed0ece)))) (q (q (q (w 0x1d7c4f641d58b3a 0x22c45758fe28927 0x250c2c089d301ee 0x278c30c861d13ae) (w 0x1cf43a087550bde 0x124c0c989ed014e 0x3e207bc19301f2 0x17bc07c49038c36)) (q (w 0x1cf43a08903014e 0x64c07b89f10926 0x278c3aa8fb481ef 0xe7c1cd827b06b6) (w 0x10f42e38895108e 0x19a42f389f502d2 0x15244ed89e90bca 0x11f407b8645208a))) (q (q (w 0x3de0c989ed08fe 0x240e1d58c15134d 0x250c4d3876b1a75 0x18741d589f113ae) (w 0x17bc3b3861b0c32 0x26440c980a701f2 0x27d43a0873d01ee 0x29e4f684930ea6)) (q (w 0x15244f489030ecd 0x124c3ab89db014e 0x64c4f680f71322 0xdd2053c1930af6) (w 0x211c77c40f787c6 0x64e2cf8afe81f3 0xe6a249cadf0f49 0x9ec77145ef8296)))))))) (q (q (q (q (q (q (q (w 0x24863a08b9a9207 0x1d7c0d8875513c5 0x2b0c4ed80a713be 0x6c605b80e0814f) (w 0xe9c3b049438afe 0x26462098b3092cf 0x269e3ba84131b2d 0x1caa4ebc3d31b2d)) (q (w 0x152c39249df8ade 0x258c72749e38e5a 0x15bc824496393ce 0x1c5439249e78976) (w 0x2bfe113845893d3 0x6625aac7110e55 0x19443434c158112 0x30de26785ca983f))) (q (q (w 0x329e2028133201d 0x2d12053c0a713d9 0x12647cd4d878276 0x37062ce85ce9b73) (w 0x1a9a70fc74b0d4d 0x1d2c727c6ab2006 0x3cfe2c084f89df3 0x67a725c1291c95)) (q (w 0x189c2d94f4f8112 0x3f6609d838e9fa3 0x3f6e1348127071d 0x39ea750c66f1d41) (w 0xf8c22c4e7b8d46 0x400e0ae8b009fc7 0xe72807c1151515 0x5443a501b9546)))) (q (q (q (w 0x284650880110016 0x407e093813710e9 0x17342e784cb1e59 0x39441d4f2d8eba) (w 0xe647a1839d0842 0x2e9c33f8bd69077 0x4116215876b1762 0x412e13483670715)) (q (w 0x1c9258fc33d163d 0x1e6c5fd870f067e 0xa2419f82baa0a3 0x154402c84d0a0a7) (w 0x1b1282ac4ef09f2 0x176427e50578eb2 0x1d7474750598a3e 0x1c2c3ac86cc9d1f))) (q (q (w 0x417601d8270a0b7 0x1aa482fc6a705e2 0x2cc43c9874520c3 0x1dac56e50638dde) (w 0x2fec7644add8c02 0x4743e3506585ae 0x180463e50678212 0x4400a88a8a0d3)) (q (w 0x42835c9310016 0xe6a836c56d0aee 0x29d453b815d1546 0xbe41e282d6a0df) (w 0x3f4a838c7970f26 0xb41594fd38412 0x16747a45073806e 0xfbc5cb4f498eb6))))) (q (q (q (q (w 0xfb43c44b978ed6 0x159c10c868aa0eb 0x2c2e3128b0aa0ef 0x20340b58e2d04bd) (w 0x41e641388230f8a 0xfb41ba82e50f19 0x2e2283dca8316a6 0x41fe215907d8c9e)) (q (w 0x3de124824d01ed 0x42064228c0914bd 0x3d92841caa902d2 0x194410d858d0c02) (w 0x3b0e7618182a10b 0x421e03d84af14d1 0x93c12584af0d7d 0x9241258e6ca113))) (q (q (w 0x422e10684589cdb 0x1702846c2150305 0x1d40c44b05960a 0x424637a8b0ea11f) (w 0x3e1a849c6271b0d 0x22d435e50958dde 0x1d3c1c750979086 0x426e3b38980a133)) (q (w 0x365a84ecbc112f1 0x42863af909f8e7a 0x1cfc63f50a39302 0x428c1c190a58ebe) (w 0x2622851c9810ece 0x5741ce50a79e72 0x30fe61f85c0a153 0x2b3439f826918fd)))) (q (q (q (w 0x42b63288a5ea157 0x25c2490c9210ebd 0x9b465150af9586 0x42ce03d8d44a163) (w 0x334a85ac5971735 0x42e638590b78eb2 0x2ce273cc6a31cf1 0x2f543d050bb875a)) (q (w 0x42fe29684a6a17b 0x3132860cb6f0d79 0x90423a50c381fa 0x9342c68820a18b) (w 0xe1c5cd50c7849e 0x432636889691776 0x12a40328b1712d1 0x432435f8e5b2112))) (q (q (w 0x1cfc3a0875512f2 0x1dac863896d0ebe 0x25648518985049e 0x22d440c883f0756) (w 0x245c0ae839d1086 0x1d9c5618971075a 0x396e853824d0496 0x2f66126824b17b1)) (q (w 0x429e126824b2151 0x42a63b287431fb1 0x26243b5864f1821 0x25c4126824b1e72) (w 0x261472d89751586 0x3f244af4971a146 0x1804556497192e2 0x396e3ac87b09823)))))) (q (q (q (q (q (w 0x1a324b8c9711301 0x52c2ea50a38ace 0x3aee2cd8ebaa193 0x432e1d183f72095) (w 0x377463b84411af1 0xecc4c04d799eea 0x2d4c07b895f2136 0x256a6eec97112b6)) (q (w 0x1d827bac97101ee 0x39b44ac90cd8762 0x25a484489790eaa 0x22d440c89811736) (w 0x92c0ae839d1086 0x308c4c04e6d849a 0x1b4484e8980a19f 0x25a284ed0cf12b2))) (q (q (w 0x3f4736909d1736 0x245c7ba895f06f2 0x934410858b1bba 0x25c44ad824f0492) (w 0x307a6eecb5312da 0x1c444ef4c1f842a 0x262479c898093bf 0x2f626eecddd0ed6)) (q (w 0x257a6eecddd107e 0x25c44ad80f71a82 0x26243a9883f16a6 0x20fc86389810ed6) (w 0x429a07bcddd17b2 0x256c1248b2b15d2 0x245c6ee8bd992e2 0x12bc69f40f781ee)))) (q (q (q (w 0x245c1d9909a9a7f 0xdd26eec98117b2 0x1f547d68dff089e 0x422445c8847103a) (w 0x256c124824d0da2 0x42e44c4444f92e2 0x92c7d68c0f083e 0xdd26ffc97112b6)) (q (w 0x37fc41f8b5313ae 0x25c44ad8249049a 0x262441f8c0e9bff 0x92c3b487751042) (w 0x25c44ad824f049a 0x113c6ff8978849f 0x16346ee895f049e 0x13ba227c0f7130a))) (q (q (w 0x37f424584a90ab6 0x25d42d38b470c9e 0x24e43cb862f0be2 0xde41ba811b07a6) (w 0x2d4c5758af311f2 0x10ac41f8845108e 0x1d7c3a98989181e 0x934125844f12d2)) (q (w 0x257c12789810492 0x16344b8895b1bba 0xed44ac80f7130a 0x1d9c5ec89171302) (w 0x18bc3cb424f9302 0x1e5c31a8938889f 0xde41e9810d1273 0x924126873d06ea))))) (q (q (q (q (w 0x93c4b6897112b6 0x2d4c3af80f7130a 0xecc48b90a7107e 0xf8449c49178ece) (w 0x20fc5a9837507a6 0x1cf43a98989175a 0x256c124824d0496 0x2614127896d12e2)) (q (w 0x1d7c48b895f01ee 0x9263898dca81ef 0x1a7207bc0f71301 0x144c30b424b8a92) (w 0x14e43988bf6849b 0x156c345424f9d02 0x24e65ad85a8922f 0x25667d08ba10d39))) (q (q (w 0x256e3b588ed0f11 0x42ba4afc3e32089 0x180441b40f781ee 0x64e0b6819292d3) (w 0x1c94396854b0e39 0x25c601d84a692db 0x25d637a857b0e59 0x38324bcc62b1b55)) (q (w 0x161c34d4985883e 0x165c4594989847e 0x2e862068b56968f 0x3a7a07bc0f71301) (w 0x160c04749818272 0x1204350408f8472 0x1a862cb90248903 0x259a5ecc13b203d)))) (q (q (q (w 0x14948264dab8ea6 0x37f636b90589bbb 0x42a26ffc3a91fb5 0x187c5484e6d875a) (w 0x27ce08289f29523 0x25f246ac20d11a9 0x85c79d497d8eea 0x30a61138c289e77)) (q (w 0x3d7276ac7591da9 0x86c79b4f5d8ae2 0x3dd61098fdc9e6f 0x1b3277ac2211de9) (w 0x37fa364c6c90e7e 0x141476a46cd86d2 0x37fe2c08f5c8a0b 0x2442753c60b1d4d))) (q (q (w 0x27ba76ac99f0136 0x13f27aec99f0116 0x389a7d6c5f30bfe 0x2642713c0f70216) (w 0x1d1c7c24fdb8c5e 0x18d43cb879b1ce2 0x3bb2738c1410826 0x2f744924eed802a)) (q (w 0x3dc3dc4bdd9ace 0x16a45ad837c8f73 0x1e4c3ca85f107a6 0x3f7631789409f0b) (w 0x2d2280fcbc1138d 0x1aa2812c7770c46 0x41163778d970e8a 0x1d7a826cac31385))))))) (q (q (q (q (q (q (w 0x104c85050598e7a 0x426e296879aa113 0x3b64318861f1c51 0x1b24387870d17ca) (w 0x29dc53a901b04e6 0x271c25487ed0eaa 0x1ec3e88a67030e 0x422465489cb12c2)) (q (w 0x5741c289c50ca2 0x406a76ccac31386 0x60a80dca7714ea 0x9ec80d87ed1bb6) (w 0x1d7c3a08755138e 0x32a44c78ed9137e 0xe144e286512112 0x247c56189c302ba))) (q (q (w 0x26a609789a8870b 0x3eba1c2cae50709 0x376e2578185152e 0x1a7276cc15d00f6) (w 0x27142f8909d8b06 0x87465485a91202 0x1fdc5758183040e 0x25040878895111a)) (q (w 0x37b2480c15d0b1a 0x17c4032848b040e 0x1a4c27b84ef0d36 0x191432889c50b02) (w 0x24047d78a5f0952 0x25040878ed9137e 0x1634855898f2112 0x247c1c289c102ba)))) (q (q (q (w 0x25c21c2d04d203e 0x1a9c35489018a56 0x1d9a76cc6ef1f2e 0xe161c2904d875a) (w 0x2a5e0c18a9714bd 0x355a844c15d1ae5 0x1ccc39c87891896 0xce44b18e649897)) (q (w 0x31cc35e496381ee 0x39960ae818498e7 0x428637b84110f35 0x1702853c66d1311) (w 0x8ec34e50a982a2 0x522855c5810c52 0x170a857c00d000a 0x50c78c50c7895e))) (q (q (w 0x13f42fc85a69e33 0x433e07b87c70f72 0x43460b183650739 0x2bac3058c650b4d) (w 0x1fa408f4c659506 0x98208fc0f70f76 0x49c0cd426185b6 0x9040d050d382da)) (q (w 0x339632b8ce4a1ab 0x2e2256dcadb0b89 0x435e0b48663087a 0x4366107821911f9) (w 0x1a5a4afc35d12bd 0x5ac08f424b8496 0x1a6286dc15d02c6 0x1e2286ec57b0c5a))))) (q (q (q (q (w 0x8a446350df87ce 0x15402c85cc918f 0x1d742608d5ea1c3 0x10f40b4839ea1c7) (w 0x55c32d85c0a1cb 0x219e43384b8a1cf 0x34ca874c35f14d9 0x144c34350eb82ae)) (q (w 0x3dc06250ed8d16 0x356607b8d58818b 0x2d2a6b6c0f71ad9 0x3dc3dd4b4b81ee) (w 0x1ef607b87bc8f77 0x1f1a5efc0f717bd 0x3dc3df47c781ee 0x1f1607b87c48f7f))) (q (q (w 0x2a22413c0f7104d 0x3dc4144a8981ee 0x208e07b88229053 0x1f623e7c0f70f9d) (w 0x3dc16247d981ee 0x26f607b89bc858b 0x2cd273bc0f71ced 0x3dc7574b3581ee)) (q (w 0xfd607b83f49d5f 0xa774c0f71dd1 0x3dc6f9400381ee 0x3d1e07b8f469be7) (w 0x419a41dc0f71075 0x3dc83c506781ee 0x41e62ef867481ef 0x402a877c55d1669)))) (q (q (q (w 0x4c44f7500b8862 0x86c61650f1824a 0x43ce21886571956 0x93487ac7e71131) (w 0x80402387c6a1ef 0x45c0df810503fe 0x7fc0238200a1f3 0x42483381ab008f)) (q (w 0x1fec44b90f9049a 0x43b429e84fd0fca 0x201436c86870d16 0x93642c8af310a2) (w 0x2cd229ec7c5104d 0x932199c5690666 0x1dcc8798459014e 0x86c52d8b710f46))) (q (q (w 0x93632b84310f4a 0x23e2879d06709f9 0x10c41268ebf9d7e 0xbac393424d8436) (w 0x1eec3ed50f985ea 0x203a03fc07f0fb7 0x39aa87dc25f0f8a 0x1f143df88270ff2)) (q (w 0x43f63a98bd29cd7 0x43fe3a987551475 0x43c880c15d152d 0x2c00888aca207) (w 0x1c8a882ca2b002a 0x13f2883c6f50af2 0x108475751098f8e 0x3c1a885c45908ba)))))) (q (q (q (q (q (w 0x35a46b54f07844e 0x443611b84729ad7 0x1c0c21d90bd17f1 0x1bbc39650bd8502) (w 0x426e295909aa21f 0x1e543cd87770c75 0x9261248cd2a223 0x1e4a6cac74d1b29)) (q (w 0x4344a451138e92 0x90434e5115822a 0x31ae1298c6aa22f 0x43840cc51198d92) (w 0x225c309511b82de 0x133c2e646138fca 0x8c87d511d9e5a 0x36287dc37506ee))) (q (q (w 0x37c60468df10166 0x47a88fc2132201 0xc1c383411f81ca 0x448e58c8a4ea243) (w 0x3ffa892c4290736 0x12348844fff87c2 0x44a63008bc4a24f 0x126c2dd802d09e1)) (q (w 0xd740ae839aa257 0x3e563318f94a25b 0x1b12897c0590999 0x12e2898c6c700c2) (w 0x224a25cc87310ba 0x3b40d0485d82d2 0x17c46b95133833e 0x44de13d8bf8a26b)))) (q (q (q (w 0x8440c45139908e 0x329613d8ca4a277 0x417289ec27b1959 0xb3435386a91f92) (w 0x61a89fc6e30dbe 0x4540c251418422 0x451624585aea287 0x61289fd13f147d)) (q (w 0x1d4c3d751478fee 0x452e3fa8fd2a293 0x1a7289fc353227d 0x1d643d7514d8486) (w 0x29d455890d6a29f 0x45460ae901aa1af 0x219a8a9c15d0b89 0xe425348678f8e))) (q (q (w 0xe7439c8faea2ab 0x1aa482e86a6a2af 0x1b8c36f82cd22b3 0x35c602e8d70a2b7) (w 0x45760b681290339 0x17128afc3d30721 0x28fa8b0c64f1fc2 0x18a434c51639782)) (q (w 0x459e15586a8a2cb 0x20a28b4c115223d 0x115a8b5c3d507be 0x459c3b34af995f2) (w 0x1b8e51f86e30dbe 0xa0c38090671bf9 0x2c4c1bb87871832 0x2d4c5418bf90f42))))) (q (q (q (q (w 0x21444298a771562 0x1dac215835d08ae 0x4cc20d516d87c6 0x28aa8b7c38b071e) (w 0x1c8c2ad85871926 0x1b7c3708757143e 0x1d9c1d689310ebe 0x28d44e5827b22b6)) (q (w 0xb341ac899d22c6 0x318a166c2d3227e 0x1b8c16642d38c02 0x8b403d8eb2859b) (w 0x1b8e1f38b3486b3 0xb3451f493187b2 0x267642d8c02859b 0x36323edc7db00f9))) (q (q (w 0x28fa4e5c4b702d6 0xb361668a451e72 0x1e1250fc22d08b5 0x43aa515c76d0bf2) (w 0x9ec1cc4a3580f6 0x291672b8398947f 0x299a649c84716de 0x1d0c1c54d8d82ae)) (q (w 0x17447ad81989caf 0x3fce0308ff29eb7 0x1c9289fc061099d 0xb3636f86e1059a) (w 0x1e9236fcb8f2259 0x10ac7f08aa311fe 0x932370c64f02ba 0x1ae45eb4b8f87c6)))) (q (q (q (w 0x193c7f091611546 0x1b860ae842b0dc2 0xf8c1ae84291855 0x458e08a8b78a2b7) (w 0xe628b8c1350335 0x2a8c47f517386b6 0x2fa48baca9f11ff 0x67a8bbc42b02ba)) (q (w 0x10ac79351798102 0x16e02d84ce9e4f 0x454a8bdc03704e1 0xd8c1cc517d8c9e) (w 0x194c380879ea2ff 0x460e3e788bea303 0x3aba5a5cb4b0d7d 0x3abc22e51858f8a))) (q (q (w 0x1ac3de882ca30f 0x3a728c4c33900e2 0x3ba4411518b884a 0x463e1b783baa31b) (w 0x1efa8c8c5830d29 0x39e28c9c82304f2 0x56c3e34e798eba 0x8b47f1519582a2)) (q (w 0x32ee3048cbaa32f 0x455a8ccc5ff0d19 0x455e0ae80450086 0xa1614287d91021) (w 0x20462178425104d 0x40128cdc58d18c9 0x4fc68150058c5e 0x13ae27586ae9a07)))))))))) (q (q (q (q (q (q (q (w 0x1ca2666c27b1999 0x1cbc35e519d8b0e 0x5a455188e6a33f 0x181478251a18ca2) (w 0x468653a91a09e0b 0x272a8d1c16b0f7d 0xa641ba49cb8506 0x211c3ea845717f2)) (q (w 0x158459a429990b6 0x8cc8b84f3b9e76 0x46961178ba2a2e3 0x469e034815b0309) (w 0x1f9e3f388990c29 0x1e7a8d4c0690309 0x1e828d5c7990ed2 0x1dd44ab51ad8856))) (q (q (w 0x46be5988a8f0826 0x46c61528261054d 0x14fc00f84d71819 0x297c2ee85c3030a) (w 0x16342d485ab0a32 0xfcc162884a89af 0x1dac8cd84fc858b 0x1a5a425c6590cbe)) (q (w 0x13ba8d9c23b0c5e 0xe5446951b58b02 0x123c2559108872b 0x46e62038476a36f) (w 0x3a328ddc7752019 0x1b6c4694e8d803a 0xcac41148d38dba 0xe9412091b8a37b)))) (q (q (q (w 0x96c1ef837ca373 0xd7412d8a86a37f 0xfcc16e82a2950f 0x415a16ec42b072e) (w 0x12421f9c70b0d46 0x22643f288610956 0x124628c8615112e 0x21ca3f2c2351651)) (q (w 0x46f2430c60b0bf2 0x1bbc35743318662 0x3f767ee89c49133 0x108e211842d1045) (w 0x16a42d585190f71 0x6f60de8454885b 0x46f63dc85110d05 0x46da8e0c3a50725))) (q (q (w 0x2cda8dbc48d0962 0x1cfc6ec8bd3078a 0x2264353825105e2 0xb343ba8d970dde) (w 0x170c0b39066966f 0x163424691b709fa 0x59c2e151c38212 0x96c1f5837ca38b)) (q (w 0x170c0b187baa38f 0x146430a8491112e 0x225e385914e8c2b 0x1d64351870b0d8d) (w 0x1b0613d86c0a29f 0x1c8a8e2c4b12389 0x1d1435351c98aa2 0x38160b18e04a397))))) (q (q (q (q (w 0x9cc13d914f1471 0x473e37e8270a39b 0xb5a220c2cd0881 0xb345bf42d7859a) (w 0x2fee1668bfa96ff 0x31da63cc2cd18f1 0xb346b44c77859a 0x2d461668b509ad3)) (q (w 0x2f926e5c2cd1b95 0xb346a74be5859a 0x2e166800a9a9f 0xbba6a9c2cd1aa5) (w 0xb3400842ef859a 0x5616680148023 0x37224a2c2cd1289 0xb347734dc9859a))) (q (q (w 0x3b361668ecc9dcf 0x37fa6b0c2cd1ac1 0xb347b34dff859a 0x3c261668f089ecf) (w 0x3a8a6bcc2cd1af1 0xb347ac4ea3859a 0x3a961668ea49eb3 0x41c25b5c2cd16d5)) (q (w 0xb3458f5071859a 0x41461669050963f 0x4192836c2cd20d9 0xb347765065859a) (w 0x35ae1668d6a9ddb 0x37c288cc2cd2231 0xb346354df1859a 0x926166824898d7)))) (q (q (q (w 0x1f6c14e887d0661 0x232a14ec0a70f7e 0x109c41342cd8016 0x1f6e38590568663) (w 0x2cd243ec7cf1c7d 0x5443c4e3f8866 0x15dc2b68e2ea3a3 0x54008889ea3a7)) (q (w 0x100c22051d58016 0x476623a847723af 0xd1c63b844108e1 0x3cfa8ecd1d9067a) (w 0x36543c651db813a 0x3dea6cac3d3071e 0x1bcc2204f7b84d2 0x5400882cca3bb))) (q (q (w 0x11dc1a38440a3bf 0x36541c951e188e2 0x1b9c79483909b2b 0x3ca635586af0e9a) (w 0x478e25380910579 0x11d259ecea31679 0xfec751c441163e 0x2cf28f2d1e10816)) (q (w 0x2b4259ec4071e16 0x432c58f51e78c5e 0x1d0c1b38444a3d3 0x2c401e5015a02a) (w 0x47ae1f1878c807b 0x47428f6c73306e9 0x115a8e8c00b0022 0x47be1ba90fb05b6)))))) (q (q (q (q (q (w 0x47c61ea83df104d 0x26ba690c2351a41 0x1e228f9c92b022a 0x27458b51eda3da) (w 0x47de2458898a3eb 0x312448a811b1239 0x47ee11d91d8a3f3 0x7a2820c2692081)) (q (w 0x102475151fd81e6 0x61a751d1e107f2 0xd2416b406780ce 0x480615b91ff867e) (w 0x3fba901c1571fa5 0x15443d64fef8826 0x10b2902c4d10a9e 0x1c4c395442d804e))) (q (q (w 0x482618b8be4a40f 0x15e488387950e5a 0x4f445451078dea 0xde2905c9150256) (w 0x444a216c5ab085a 0x21842d351138df6 0x1c2c1a48724a41b 0x465429c84fca41f)) (q (w 0x44c3458e0b21da 0x14e623e864f02f6 0x46561a990551b1d 0x9a48658b1f0579) (w 0x484e2f88b30a423 0x1f1a893c48f224d 0xaca90ac1030226 0xae290bcbe50626)))) (q (q (q (w 0x15c434c52198516 0x48763df8860a437 0x16ac2d38109023a 0x2a3c37791caa43f) (w 0x97e171825ea397 0x24ca690c1331a41 0x431a910c953021e 0x43c49b4ae795ce)) (q (w 0x43c495522392ae 0x14e42df5225929a 0x16346048af314be 0x489e173887c8a73) (w 0x485a3f3c5190fcd 0x16346e352178712 0x2bac4518c1e9b8f 0x328a60fc6010b52))) (q (q (w 0x1c3c363522984ca 0x48b630e88dea457 0x1a6c34b90dd0ae2 0x15cc2be88dea45f) (w 0x19a431688dea463 0x48bc34e92338cde 0x48de11c92358b0e 0x16ac91cccaf1515)) (q (w 0x3cf4346523b8b1a 0x3cf60ae822d1f5e 0x2442851c22f2145 0x5a4856435186a2) (w 0x3e667cc8faea15b 0x5a4328821b1ec9 0x33066608d56a47b 0x24cc6ab821f2471))))) (q (q (q (q (w 0x48e64a9858d2442 0x1ca291fc5870d39 0x87c66152418e2a 0x490e49989532442) (w 0x49163278fe114bd 0x17c43018b4912a5 0x104c9108ec2a48f 0x3d92924c93307a6)) (q (w 0x492e499858d042a 0x1aa4296833f23c5 0xe4c6d28f7b18f2 0x34861348d210266) (w 0x8a42578ed51405 0x10a40328cad1126 0xad41398c6b146e 0xff4207833f057a))) (q (q (w 0x3dee4c1829718f2 0xad48f1c05713dd 0x29648ff812b057a 0x24cc7bd904b0726) (w 0x3dee13489831a42 0x135a926cd911491 0x211457587f51812 0x3dec4a9524f907e)) (q (w 0x28b42c685a30c1e 0x12bc8fa8a029ef7 0x48642e18061146e 0x22040438a750572) (w 0x248c09b8d9b13de 0x260c2c685a31a42 0x1134366878304d2 0x31f42458d949247)))) (q (q (q (w 0x3b0c42980fd1506 0xf4c21482132032 0x330a690c93304d2 0xe4c6cac0fd0426) (w 0x3dec49189331a42 0x5a451682690b1a 0x34860b490849247 0x476492649239246)) (q (w 0x254a7bdc9830482 0x28b43008ca71f6e 0x4842653c58d1ef6 0x29644c182971eba) (w 0x9a420283930256 0x260c8fd924c9ef7 0x1ab41b48dfaa10b 0xf4c1c98da30716))) (q (q (w 0x168c61287890dce 0x33140329210984b 0x1dac52491d9040e 0x355c5b088eb184a) (w 0x42144a992210c1e 0x24cc13489830b1a 0x1804328924a984b 0x27346538c25145a)) (q (w 0xe6a491c1691246 0x2d0c4e6842b249e 0xd6c3a48a491266 0xe2c56880fd0266) (w 0x2d0e31784130726 0x17c41c78749151d 0x47dc2d54c2584d2 0x198c52f888d15d6))))))) (q (q (q (q (q (q (w 0x9a42c68c2501fa 0x369463f4c25948e 0x431c51b4ca784d2 0x3f43318d649bf7) (w 0x30965238c25194e 0x19a446f862b2225 0x9a41c790150cde 0xacc90b8f9e994f)) (q (w 0x2f9437d8287128a 0x1dd41348ad10f26 0x15b425f84f69f3f 0x18ac6b988df1406) (w 0x28dc7cf85f10c36 0x4dc4f780872432 0x30945248ca701fa 0x291c1348983089a))) (q (q (w 0x2c7c8dc4c258d9a 0x260c61289cd2196 0xd6c1c54c25948e 0x493c21492490736) (w 0x48844998953043e 0x41cc18c82d6994f 0xda43ca81470dfa 0xe4c1c5846f0e92)) (q (w 0x273420390cb163e 0x168c5a18c25194e 0x291c1348983014e 0x30962098d8a9687) (w 0x3eda653c6fd05ad 0x163461289530c06 0x180c9214d8b84d2 0x491452489a712a6)))) (q (q (q (w 0x24427cfca470b1a 0xa1c32182b30106 0x296416b8a0313de 0x1e644a986fd1ef6) (w 0x29d42f886031142 0x2c7c4998a5f2496 0xda43a490cb1306 0x194413484070716)) (q (w 0x28b46c58f9f139a 0xb5a041ca471686 0x5a40414a599946 0x368c52c40839246) (w 0xaf41888be52096 0x31e41c949238572 0x2d8c5254a598266 0x20e3b380829687))) (q (q (w 0x248e1348b691245 0xe6a5b4d21509f9 0x451c44a4ca3907e 0x3dee14088289b17) (w 0x1aac3548039217d 0x3e7c39f87609f3f 0xe3a7dbc2692052 0x405639f87431f3e)) (q (w 0x224e25b82831125 0x52814c6011985 0x381a825c61d0c5a 0x224c44a9127108e) (w 0x41ce0ae858d218e 0x26d45b18d0d1371 0x49144d240838106 0x3f4880508582ba))))) (q (q (q (q (w 0x3fc411483910c8a 0x27dc63c8c391222 0xaa4155833f06aa 0x27343858d8f1862) (w 0x16041d589830746 0x381c021807e93ef 0x8a44238185073e 0x41bc88088950fda)) (q (w 0x1e12021c15d14be 0x1ac670407f91d6 0x5746e34c79a38a 0x43aa6e3c93319c3) (w 0x24442ad80771d9e 0x371c52492370d26 0x19142f889332472 0x198490e4ecf8b4a))) (q (q (w 0x29244fb8a371126 0x16347678a031b8e 0xe8c4e6923902ba 0xeac49981130206) (w 0x3fb2449c3ab145a 0x27de14b89111daa 0x32e26e3c2132475 0x27346e391b70426)) (q (w 0x3dea6e3c5f91266 0x13f402784b907ce 0x84c3308cb91d86 0x381c1cd83631b8e) (w 0x29c449924f073e 0x24cc1d189cd02ba 0x10a42fc860b0756 0x13e1d583a3139a)))) (q (q (q (w 0x48dc48882291535 0x8a474548939266 0xe6c139835b13ee 0x1fdc423885b073e) (w 0x5744498a030852 0xada4fbc2691266 0x115c11483271daa 0x16aa54dc29708b2)) (q (w 0x3a2e0c28dc7803e 0xf4c1c880fd0086 0xe6c139835b1536 0x216c14b858d073e) (w 0x2bac44a87f7108e 0x280c0ae8a5f111a 0x22544fb8a488087 0x16340278a5f22ee))) (q (q (w 0xe8c4e6923902ba 0x13e1d58a2d1266 0x9cc53a914f1bf5 0x43ac6568a490fda) (w 0x8e448880771a1a 0x27de0ae858d040e 0x48ba670cce11491 0x1914499923913ee)) (q (w 0x327664e818693ef 0x122c8399041146d 0xe8c4fb89cc9bf7 0x273421483ab145a) (w 0x316a4fbc3ab0746 0x292262dc35b0e66 0x16344fb91771126 0xe8c4e6923902ba)))))) (q (q (w 0x224e1d58a2d1266 0x9cc1ad915f1535 0x216c423839f0736 0x169c2458f2893ef) (w 0x9a44fb888911da 0x5742c68d9513ef 0xeac49983a3139a 0x13c4498a030852)) (q (w 0x13e1d583a3139a 0x1fdc53a88a31e79 0x224e444888115d6 0x280c4498dfb0b4d) (w 0x40a407e8fa713ee 0x16341168f650c9a 0x4fbc60102ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,128450877253388956818538501),(21,515044718053547161499015979150),(30,59243416400319521383055493),(33,2765538797134715987888347896565526782185816089),(35,10551960982613844508679),(39,30742068937134117585014618714945544277),(40,129659876868988179732037639),(45,1035941177416278159),(51,10330320810210796642311),(63,1927609368179474524),(65,55616823179208596810014772),(66,110514207334535),(71,8301940153461960220805),(83,67),(93,544759511306622050728527675525),(98,47522051017481406482645613344060481540),(117,126033542186047456325828627),(119,1108007568553951367),(123,421967749017640905964050751747907429482500),(124,1400689310483333182),(143,163423802254450953630540414980),(145,13208337187768711176199),(185,14362542231),(186,3449191),(201,1040449724912705683),(216,62871706577752443885592712),(219,1950128462002274342),(222,792301272474824569175759085589),(229,2398355985747843219478),(234,1108007568822427783),(235,10330505461644010897425),(236,38387195238940657773453353),(292,77078356160925530878091426),(293,123709823770784),(294,572010483352567861),(295,7748752081750438496603893685411872),(303,1315084628981489668),(304,1315079681783144452),(307,999917328669024391),(312,810742502202318980),(322,262474118076930293647676858374),(327,95668787273862),(328,126455515512999),(329,126455112851590),(330,126455515504774),(332,130868618329269356206637097),(334,421971238626510476397655052240007481835524),(354,307041168638452088749129302044),(358,65894058146388948185825332),(361,4612122914324849532953),(363,102266259734690),(366,3523920656794282556890347415876182774493970455),(375,9335043396581027332258),(408,14905446628856175214636),(409,144294679032498808326202026140991415001134),(424,1116998822339616784),(428,2109610781212689651809977171755033),(438,14093884498192760496193),(441,1866130252360779871084523250941964),(450,1139547607808778304),(458,15237560097920201842711),(483,1139528917520589001),(485,1139528917520195737),(486,1387177408263856148),(487,1585320401457348633),(505,17114652870),(506,307041168527758110209454997532),(524,9298023808193998979227),(529,1783483730917580844),(534,462835196014521889811231013078949565710342),(544,1148524020670759074),(546,9408979023552426016954),(547,17047224511),(548,1035950524204638342),(551,1139548159779242141),(572,80273342496835),(576,27112816739),(577,887298196832829572),(578,896305396087570564),(579,950348591616016516),(580,124804368744580),(584,168797668211071234015058216751266124759044),(585,38387453493361538668937248),(595,954875284611965060),(604,2150187984958800258232302042628102),(614,963883583378350214),(615,1035941177416278150),(616,1035945575865442438),(619,56831393532348856878730946588411346964),(624,123709958095049),(629,1062960026334036105),(638,15053020595190753755202),(640,923326993851793540),(642,1148544912331382946),(643,932334193106534532),(645,986377388634980484),(646,119860593524899),(656,126034501605920164077404172),(668,8701468188776658409987367395074069),(670,262463237744553761983627837444),(692,262470492148165809933201719312),(742,122060220711062),(745,1013428127551529110),(750,1531276106215890964),(757,1535760461839351828),(759,170434436251698),(777,2150173130585465956269840052797468),(778,31240980288446034972152814656628004286861194346500),(798,1135030266232471708),(801,12986944728737324933137),(848,1121518367436087446),(861,886471457437845056170932953120),(864,13208364209916567142441),(868,130857387475110),(870,99517144965267),(879,26296534932603932594405401),(880,38387896242242555199627289),(881,20771337592410081520240230993746149422),(882,1144052860663316666),(885,200119438647340),(886,200118431744044),(899,1648378493358686254),(900,1765480330611507246),(910,1144045712428351662),(912,8818611126460476784800),(925,113812943962248),(945,1396185707835703318),(959,9076816018191502762162),(960,126456656355462),(985,140203706269886),(986,963869838073323654),(988,22972247214609227875139588),(989,1751936540138848260),(990,1769950938648330244),(991,1787965337157812228),(992,68308921043734713537437716),(993,124824616366432827151122451),(994,1823994134176776196),(995,1842008532686258180),(996,7748447747163028619411),(997,15385147558008749203476),(998,188574768013409),(999,1751958533056086060),(1000,3800452665382795550742),(1001,11400650838089163833364),(1002,3547445),(1003,227052506890265),(1004,1769972931565568044),(1005,140203236540614),(1009,3481873),(1010,1013430875927584921),(1011,2515281263158786803703399991230492),(1013,12987079838376621506589),(1016,3449113),(1018,3514649),(1019,3547417),(1021,3350811),(1022,3416349),(1024,3514653),(1025,3547421),(1026,3383583),(1027,3514655),(1028,3547423),(1030,3252517),(1032,14905541226988472623148),(1035,13023869716791220813832),(1036,3481897),(1038,3547433),(1039,14942340130748496445506),(1040,1878068121400131634),(1041,1783483730447679532),(1042,1396185707835727894),(1043,1819512527466643500),(1044,1842030525603495980),(1050,169878909001766),(1051,4612100396326377136148),(1053,421967749342159461738097653846165642330116),(1054,2548009),(1056,3449143),(1059,3547447),(1061,8458775002182810373307018299220034),(1063,80273342496875),(1069,3547457),(1070,31435871731117794966093862),(1071,11843246591219194896409),(1072,119688268305299409180672066),(1073,4021732521227411881988),(1074,3318109),(1075,252563344724350999821138575364),(1076,227806659853984634505198206984),(1077,3449161),(1078,3481929),(1079,900800198816596040),(1080,274854729019115366590001463342),(1081,14610298737421724516418),(1082,954843394345042004),(1083,864771401797632064),(1084,1134987379439861884),(1085,1143994578694602878),(1086,262462633392378466706752110620),(1089,1878051627853299732),(1090,13154230309),(1091,38386973855493776128655380),(1093,38388006895679902000398401),(1095,124259109470341),(1097,844304426638347770053704294425),(1099,140204511649982),(1100,16980148388),(1101,963850593599782998),(1103,1035908187637710950),(1106,257520848090832965900827885576),(1107,29319845686888028388589600),(1108,684627416702812184),(1110,1008886589873487968),(1111,13245230641827243393032),(1113,1139534415078768788),(1114,3481959),(1115,1909596066832498726),(1123,11806208974138261053457),(1125,810728206269186100),(1127,1837529677708247086),(1128,657604719426961424),(1129,227056332455986),(1130,391848905266298909),(1131,1040455222470844551),(1132,1134992872366907445),(1133,123709353959560),(1134,123709823385695),(1135,136354073264332),(1136,123708548259973),(1138,4611978786491584528416),(1139,170430141308978),(1143,1860056471401144358),(1144,188570405322774),(1151,14131746243216962732054),(1152,995412079304810661),(1153,4686036001307006148633),(1154,69827377684533),(1163,1585381974309847072),(1168,136903493492884),(1169,1139511872942579848),(1176,2535563670948496279326200072478766),(1180,1391662868097286164),(1181,15973753037),(1185,7563957791726800871560),(1186,1148541615004549255),(1196,792352960068026378506765606972),(1197,1945624866401779772),(1199,4686035998006323879974),(1201,1176501089039917271056484411686916),(1203,136905708019893),(1204,4612122914324513988628),(1206,1144044063160664238),(1208,954875284611965093),(1210,139103322087600),(1212,1139534414541717664),(1214,77078282130749907755303060),(1215,828761848245551251),(1216,623989487689469876100127727749),(1218,1148557008100319295),(1220,123709957546129),(1224,139102986346653),(1230,238050777505840),(1235,140204712566941),(1236,959367887847760019),(1246,983027757818548728225922727940),(1253,13209409045030117236743),(1258,14942340133497879494722),(1259,16980590653),(1260,170430141308981),(1262,810733703222796349),(1263,140201625723056),(1264,123709958095055),(1265,15839387824),(1266,140202833838287),(1267,118211795869897),(1268,129756265054383),(1269,7859263343234412232836),(1271,136349240836228),(1273,15237379929192538488851),(1275,22655293826121113629732903336271084092002612527129),(1288,981901280825409620),(1295,11806353092076257017881),(1301,1711436585126027349),(1306,10330568534581466963993),(1311,1396172513494843433),(1314,108210298305266001851695142),(1318,175926223011872),(1319,175926223011869),(1320,626473226892776360596723966005),(1321,37781330218939061262090262),(1322,2892057),(1323,29319919527889374464344072),(1324,55617266207344130883035289),(1325,1720444885033271358),(1326,210015244755038),(1327,1540282755446382614),(1328,114860497212369227316109380),(1329,1720444882952806462),(1330,1265563178176659478),(1331,28412966809682178847457288),(1332,436896997308571656),(1333,1540284404713701401),(1334,11363577188362316300313),(1335,1387155418501259289),(1336,869294245831483545),(1337,1148536116574019782),(1338,3383639),(1339,3383607),(1340,2547993),(1341,154485544861718),(1342,2287634973514098982932),(1343,3136225744846726570006),(1344,210015244755041),(1345,3416445),(1346,14056855885013754445856),(1347,421971238626495623837709520239032994414596),(1348,389300641935232441916208542080816939974673),(1349,1261055726567235604),(1350,140203706269907),(1351,16980590812),(1352,16980336853),(1353,1013431975841890449),(1354,140202632405182),(1355,28412966877236173258014740),(1356,1265563178176757782),(1358,1589840493758890006),(1359,1544804497485185046),(1360,9150274186628532019249),(1361,1540282755446104086),(1362,138003474981012),(1363,1139540462862508180),(1364,170430141284405),(1365,140204713017564),(1366,1531274456680013844),(1367,1148539965200285846),(1368,3383679),(1369,3137917),(1370,4686035995259021279292),(1371,138003609215111),(1372,188022327517254),(1373,69824827531326),(1374,959382182841196677),(1375,11363464594523139842073),(1376,11363568183911840456729),(1377,2040023),(1378,101715093749800),(1379,8707854093673433104436),(1380,130304208502836),(1381,130306355986516),(1382,136905707921577),(1383,139104798736604),(1384,140204712886460),(1385,11437553330685716373529),(1386,117112082899092),(1387,3121473),(1388,1148557007965921461),(1389,1589822351347335190),(1390,38388006954232195318456352),(1391,1724931989905735712),(1392,101716973527080),(1393,3449141),(1394,16711590057),(1395,13245226163519336554518),(1396,2548021),(1397,3416405),(1398,29319919527918515347783700),(1399,16980394180),(1400,9076838540038265970854),(1401,3514721),(1402,1589806406750928928),(1403,1445708813008764960),(1404,1391648023146627120),(1405,11400380605617169367072),(1406,15827743316089871400992),(1407,11806353092076257116189),(1408,101709120864280),(1409,3449173),(1410,115465033918161135642271766),(1411,1927609368179343420),(1412,12581116359116990316576),(1413,1013427028241260745),(1414,101715093651496),(1415,140204713017532),(1416,999917328266346631),(1417,1720444884831944769),(1418,3137857),(1419,123708548628616),(1420,2629943),(1421,689132662241525788),(1422,1112492474403037332),(1423,869296994543542434),(1424,7822288786995836600404),(1425,990909029768831124),(1426,869298094524932256),(1427,227053312294950),(1428,123709823721632),(1429,1387155418031357977),(1430,136905774579798),(1431,1116976830227316788),(1432,16980345020),(1433,139104060145843),(1434,262470492037476332793191841836),(1435,140204712902852),(1436,16711868600),(1437,846777897163399315),(1438,9408978994412817653929),(1439,7933005284632488460420),(1440,140204712525999),(1441,1135044007644086396),(1442,120960709206164),(1443,1139534415213011092),(1444,1139548159443640477),(1445,3991977687542609296293890848450006720660520964),(1446,38388006895683750760939552),(1447,1139527817807241364),(1448,105015844151461),(1449,3416373),(1450,140201692881072),(1451,139101979771037),(1452,1265544484197122068),(1453,2793781),(1454,25692699239112873404039188),(1455,29319587432472643843104788),(1456,3514709),(1457,17114800312),(1458,9297843613625530097688),(1459,725165861937872960),(1460,2150158272886700134584116373004294),(1461,1013428127148482695),(1462,4685909895569302102041),(1463,3383655),(1464,1720444883154198590),(1465,16980492496),(1466,1139534415682732237),(1467,16980492464),(1468,15384967400829514850324),(1469,1148557008301629628),(1470,1139548159779184797),(1471,1013424278723928224),(1472,9224371956933029240979),(1473,139104798605500),(1474,139104932823228),(1475,1139547610023428253),(1476,115465033918152339079282710),(1477,869295894495019144),(1478,9334921797191997825177),(1479,572025878662881333),(1480,3121461),(1481,37783433305389451108917273),(1482,1391681012522254396),(1483,14020097521897922011165),(1484,959379434061930644),(1485,117112082866324),(1486,1396185710385864745),(1487,7416311777694326096017),(1488,139101979811997),(1489,11806208975237504303121),(1490,3121463),(1491,38388006873149807557754918),(1492,15168315597),(1493,120960574963917),(1494,1396185707835703334),(1495,1855518784765788192),(1496,4685765761686709780512),(1497,38388006873149807692054560),(1498,6789122481387425824901),(1499,2629929),(1500,139104060408019),(1501,124259109773476),(1502,112713432334472),(1503,1387154318989631508),(1504,2040039),(1505,139102516822221),(1506,1585320401457348673),(1507,4686022481711024578582),(1508,1724930340168548422),(1509,1441221704109391904),(1510,1441221706257014832),(1511,257520848017045989606123896840),(1512,257520848090832965900962103304),(1513,1148557009711120606),(1514,3137847),(1515,4686022485557972975654),(1516,815235655193903188),(1517,4686036011752367030332),(1518,900803498021822473),(1519,262468981064678267941168398340),(1520,6973441285742551375964),(1521,95668719894569),(1522,1139514621721690274),(1523,3449129),(1524,1720444885033271361),(1525,1878069772278267964),(1526,1589839396126556220),(1527,37783433305410893599178784),(1528,227052506890262),(1529,169328817643556),(1530,1878069772278399036),(1531,12618144956902162448454),(1532,170428463489062),(1533,1139514621251829917),(1534,38387896215219308503482400),(1535,572024229395562561),(1536,109413085282471),(1537,175928370536496),(1538,572025878663102544),(1539,3121495),(1540,3514711),(1541,2810167),(1542,262470492037476336092465086468),(1543,1396185707835727910),(1544,12544348973408069525524),(1545,12544222866021097578525),(1546,7416311777694326096007),(1547,15973351533),(1548,1711437685778513980),(1549,572025878662758438),(1550,37782916796576829731733536),(1551,37782510923167363691126804),(1552,29319919527907518889558048),(1553,16711688361),(1554,9334881263145278742681),(1555,869299193499615293),(1556,4612235510912603635741),(1557,19647332235247982129479712),(1558,19647332235247982129446932),(1559,37783433305411993916112928),(1560,15973613741),(1561,38386973855493775927328800),(1562,1400671166997774358),(1563,609136020754357694537387278470),(1564,1148555905367113890),(1565,37783433354935644885319712),(1566,37783433354935644281241632),(1567,3468379744108309430294),(1568,3468379737511440990233),(1569,130855776870576),(1570,572025878662783014),(1571,16711999672),(1572,810733700538114069),(1573,37782326446705681365180436),(1574,68310359903299754909147156),(1575,1531291499445788692),(1576,114860497212360430753120276),(1577,869298094524981415),(1578,869298093920936096),(1579,15973351505),(1580,1585336894333091872),(1581,114854631323416165593350195),(1582,10330361346455935041553),(1583,562985691106295840),(1584,9076816018191838306482),(1585,4612100396326712680473),(1586,15385147574503101579341),(1587,32947139699609123953328172),(1588,1531305793096949828),(1589,1040433780048076967),(1590,1711498158918287452),(1591,562996686222671901),(1592,1148557009710989502),(1593,108210298332288151586324518),(1594,15200680126069894455316),(1595,869298644079460514),(1596,26297162171426639578316807),(1597,1711436584052219964),(1598,15385147558010427047996),(1599,16980394148),(1600,2531609),(1601,1391629878721413128),(1602,15384967400829044949012),(1603,391847256468660244),(1604,1391682108208332838),(1605,11363577184513824161817),(1606,572003885477265433),(1607,1481701871268839432),(1608,1860056471401144342),(1609,130881457452319483045068838),(1610,572010484694687769),(1611,66497856775238581375606917),(1612,1878051627853185044),(1613,1139548159443697837),(1614,19647332181193240051105800),(1615,1265564827779727392),(1616,29319845686869884097691656),(1617,228702579736598),(1618,1396172513494769689),(1619,1139541010336301218),(1620,864776896871931929),(1621,1720444882952634419),(1622,2287567419519688425480),(1623,2793753),(1624,12544222866021097775172),(1625,170432825442329),(1626,2810165),(1627,257506036793998641153001570312),(1628,3210116313278843133972),(1629,12987070831177568067609),(1630,3210102802481169088534),(1631,3468267136524231065622),(1632,309510702520422038815782387732),(1633,27808430166941764950343700),(1634,227806659927586938473215590408),(1635,170427658059801),(1636,1261025489527570439),(1637,1445673074249859080),(1638,1396172513696096278),(1639,1396185709043785766),(1640,10921215611965601529864),(1641,1148557009711120574),(1642,4685909890618882236441),(1643,1265540635704983572),(1644,10330505461644010881029),(1645,170427859386390),(1646,117112081981461),(1647,6653175107998081659942345816719368),(1648,76775939693587300413349913),(1649,1441221704109490208),(1650,139652338819167),(1651,572025878327517244),(1652,1540278906014556182),(1653,1071971073745354917),(1654,1445673074249875464),(1655,4686035995257544867872),(1656,153933775577096),(1657,175926222913568),(1658,140202632265903),(1659,10330415389651463372805),(1660,170428664692761),(1661,62870636653085369849487502),(1662,1711436584052031539),(1663,15790975927630359339028),(1664,29319919505397767626555414),(1665,120960574529669),(1666,117111948648584),(1667,120960574963913),(1668,1121518367436087431),(1669,7416419867934143488133),(1670,8523538517),(1671,170428664815654),(1672,391858252256002086),(1673,16711491737),(1674,572025878662783005),(1675,136905707823257),(1676,1108007568553975958),(1677,1108009767241474203),(1678,12986944728738600427593),(1679,15168282788),(1680,563003285574426689),(1681,9187383865151929393300),(1682,11806208974137992675345),(1683,1400667318371532822),(1684,26297162157932335048474646),(1685,828761849185075333),(1686,1400652473018236948),(1687,2398355979149968146454),(1688,869295894964731967),(1689,1261043631469543432),(1690,118211795779732),(1691,11806479192864883712025),(1692,1720444885033214017),(1693,563017029335293981),(1694,37783433282889047305846804),(1695,38387195193901912921882662),(1696,136905708019865),(1697,15973589168),(1698,292754868647698440),(1699,571992889354297352),(1700,1337586683192967176),(1701,89464347903039054343880729),(1702,12618144960200697258009),(1703,58337681387915715420618897),(1704,12544348967910376710169),(1705,77076142290422957662797969),(1706,1139511872942645421),(1707,12544348966810663755796),(1708,386578382959305069783817540949021120692241),(1709,136904701427878),(1710,9076811512392852299974),(1711,1108009218089869510),(1712,631407757753825344061393076372),(1713,139654620504151),(1714,3468402264857574031380),(1715,900799093062967305),(1716,869298643609600157),(1717,68009198625294443101831325),(1718,314470321470415540720478142508),(1719,13208337187767704928294),(1720,828754151395762311),(1721,31133234447846165530722324),(1722,391848905736101908),(1723,1013430876196380832),(1724,9408708773487171616928),(1725,1139534414541824160),(1726,123709957988512),(1727,123709488226464),(1728,1013430327111319709),(1729,4685896380921659506710),(1730,1144052858179518559),(1731,990910129817165977),(1732,35228598825837343283764946502390300816),(1733,1544748417559986184),(1734,3468379737510031597576),(1735,130856984846512),(1736,69827377684565),(1737,846777897163235461),(1739,16980590780),(1740,1035945576267300947),(1741,841874186793285181288087199826),(1742,1108012517093875847),(1743,76471679362599595298521236),(1744,959382182505652377),(1745,1022420481855627428),(1746,1022418282630906004),(1747,968391031027835033),(1748,9408965512751396298927),(1749,140204444229813),(1750,1148548762367180966),(1751,1148541614467629206),(1752,127008023036070),(1753,99135754491495030840434705),(1754,257522661221316978011508359190),(1755,42207329826773288019196504456703557654),(1756,120960709206217),(1757,38387453479834795660148768),(1758,1148541614467727510),(1759,14362534021),(1760,1108007568822427798),(1761,8301827554674377588872),(1762,66497856797758229383905413),(1763,12544168821172140580869),(1764,9408947493955041632418),(1765,1139516821281816738),(1766,12544348966810663952413),(1767,1135011022027219100),(1768,135255904018630),(1769,959382179284066437),(1770,1720444885033402430),(1771,9408708773486836179104),(1772,9408947485158747242658),(1773,255041945254959759420305866760),(1774,139102516814029),(1775,138004548583588),(1776,1139540462862368932),(1777,170430141308966),(1778,11843278096073809510436),(1779,7047444454062500708488),(1780,36875853429412795251048468),(1781,15680200877151237996552),(1782,27808430103891370167140360),(1783,3579051193653321211912),(1784,3914965619491405717356738423931013),(1785,1787965337627713540),(1786,1130538760830238870),(1787,10330320812410021150725),(1788,1585320401323122720),(1790,15053034108739421585474),(1791,1013429776952918153),(1792,38388006895683750760792096),(1793,4685909893919564873760),(1794,170430141284371),(1795,170428463259667),(1796,13208337187768711561257),(1797,12987079838376621940768),(1798,1148557008100319422),(1799,1585320401255964704),(1800,1261025489527668755),(1801,1261054627055607827),(1802,314466089898014508338383159316),(1803,9408956492909435797708),(1804,9408979024651467980990),(1805,3394583749617892139028),(1806,139102986404027),(1807,15839420612),(1808,990909030104211613),(1809,1148536116574019785),(1810,8302034753246612496544),(1811,14942159953224739758086),(1812,981897982156210240),(1813,1720545490481061935),(1814,1396143375027191815),(1815,1144034165945630846),(1816,1261030437799796743),(1817,10330505466592283009046),(1818,170428463489049),(1819,936861435925414024),(1820,14130629332913497522198),(1821,12987070831176964505632),(1822,208924121587772),(1823,262470492037476332793527386156),(1824,120960574963733),(1825,208915598762076),(1826,1711436584052031547),(1827,9408965508355497582782),(1828,1720444884831576111),(1829,117111478493331),(1830,1720444882952527919),(1831,1017921280006226052),(1832,1040453574143418569),(1833,11216408561937858002960),(1834,1139542110049312935),(1835,1112492474403037348),(1836,170427591024662),(1837,1148555359436914878),(1838,940931148534558564588571697184),(1839,1711436584052072507),(1840,10330559509787811454981),(1841,1585320400517718048),(1842,1261055726097432584),(1843,170437120507942),(1844,140203236393136),(1845,214020291254243630300654520572190951057104303491694596),(1846,1121513417351659673),(1847,980480551227314684194674253890),(1848,139102516584605),(1849,9335043399330074755220),(1850,210015244607582),(1851,519972560299795235629690440237428496515116),(1852,130857387614409),(1853,140203236450505),(1854,990910129817288852),(1855,905332389907144840),(1856,115465402853049207104331808),(1857,11806488233050628382752),(1858,108312969494662),(1859,10330505466592283009044),(1860,1441220604597854240),(1861,841883854657747412419073966085),(1862,10920940888539839766533),(1863,1040449725718405270),(1864,11437206528223762104329),(1865,76170185763930494244798588),(1866,115465402853036562720612384),(1867,1783486482179801134),(1868,14093884496543492988990),(1869,1441187618108071968),(1870,1720444884026376251),(1871,76170591758968490734878868),(1872,1148557009711014095),(1873,77076142272400312816107677),(1874,65894390187793823386845316),(1875,14021056788617746849869),(1876,110514207260753),(1877,14020462341507165143132),(1878,1589788262325731336),(1879,14905446628855839596585),(1880,981902380337037398),(1881,257511175503540295367743766536),(1882,1711471770773463132),(1883,1116978477883990077),(1884,136353469243408),(1885,117111478722707),(1886,9408956488511255027847),(1887,1724914395572043808),(1888,9076798001594171441302),(1889,19647332235236435579551764),(1890,1589840494832894014),(1891,1139547059999326365),(1892,1139540462862303419),(1893,15827729787694776238094),(1894,9408947485158948569250),(1896,1860056473280430142),(1897,10920940922624901677064),(1898,1117003217700716560),(1899,571978045544669192),(1900,9335174021863291027640),(1901,12987449133546267705376),(1902,1040449725382860936),(1903,136354073288905),(1904,170982581968993),(1905,572025878662660121),(1906,16980082875),(1907,9335178503470605254818),(1908,119996218156275477900427289),(1909,38388006895683750760775712),(1910,981897982156251301),(1911,2941239),(1912,122408425186410819356295234),(1913,119688342092277903713206338),(1914,38386973864499874327928857),(1915,2109531549725444853037173026586632),(1916,950367285595668612),(1917,139101979713693),(1918,15827450544176243048456),(1919,11474018942780788867080),(1920,77078245480477032680317118),(1921,12987070831177568526368),(1922,12987070831176427241489),(1923,12987070831177568362525),(1924,106115355779234),(1925,103366442524835),(1926,154484739457049),(1927,1130504673687797908),(1928,29319919473846178935898120),(1929,959366236432547868),(1930,7121271974300132548756),(1931,1878068121400131637),(1932,7859209291242790887558),(1933,968388282584014983),(1934,8523413693780588822662),(1935,45641635600347819841929248),(1936,114362699792517),(1937,31132238211055851418157078),(1938,959382182505652371),(1939,314468205850118609733897420808),(1941,15384998935374231478297),(1942,8523395679379461947524),(1943,1720444885033402462),(1944,66498484090639526938181777),(1945,1148555360443285679),(1946,140204712829133),(1947,572017632325673008),(1948,2089209),(1949,435579043897361968613270922097335309008913),(1951,123708548612232),(1952,170428664791065),(1953,1396172513696170031),(1954,1396172512689307655),(1955,421967749342159459622477478531062644752388),(1956,140202431144134),(1957,14020088513050138124341),(1958,1076486768202145926),(1959,7416419867933875028103),(1960,106389051217826614702506001),(1961,1013431975842226336),(1962,170432825565209),(1963,1139534415078654100),(1964,1148544911525945506),(1965,40878426356972696075192227474720342164),(1966,9150490364358582894632),(1967,13758922916),(1968,13960323248),(1969,1540298698834763798),(1970,29319919527919614859411478),(1971,77078356160925530475372706),(1972,4686035996358868451388),(1973,38388006895683748747452445),(1974,63778253305456582278062212),(1975,3579082729299630096406),(1976,609136020496080754009288392838),(1977,17114833084),(1978,423374102456385561),(1979,828750302635262087),(1980,309514329740872988338164072470),(1982,16577495204),(1983,15168086189),(1984,423388948346871828),(1985,28413151353713248545513494),(1986,626473226449374387265144651796),(1987,15839584420),(1988,15839584452),(1989,1108003720128938134),(1990,120960574890132),(1991,12618036868861838041110),(1992,1148557007496118429),(1993,1148557007496159389),(1994,1540300897388216345),(1995,139104932823224),(1996,257522661627167870579594543129),(1997,120960709206212),(1998,1148557009912316094),(1999,1017930077441392789),(2000,129757473218736),(2001,708130115659372115452030590998),(2002,1540353673946374166),(2003,4612122917624860639254),(2004,114859759342597481028755488),(2005,123709957939360),(2006,123314344747336099095494722),(2007,1540278906820018201),(2008,1148541614467653792),(2009,16711688345),(2010,1126035162276708530),(2011,9187433421791871541417),(2012,7268863942938726662278),(2013,169328817643540),(2014,1013431976714576025),(2015,1878051627853299780),(2016,436899747228958749),(2017,120960574963845),(2018,1013427027905642644),(2019,12986944727638283100185),(2020,16711688373),(2021,238046415101972),(2022,8302034753246813757597),(2023,68010194790009567702106260),(2024,1139534415078768836),(2025,1261037034668236822),(2026,9187347846801680384148),(2027,10330613566177009647636),(2028,7859141737249454194841),(2029,139103321890973),(2030,9335047902374241239068),(2031,990909029500035205),(2032,12655038445049581412374),(2033,11806479192865823432736),(2034,1013431976714305681),(2035,140204712624221),(2036,9076870067985174880457),(2037,1148544913740783817),(2039,9334881263145614286996),(2040,140204511650014),(2041,1108003719927357575),(2042,17114833116),(2043,1148548761964372158),(2044,140202833731774),(2045,1071986467646464175),(2046,139102516682909),(2047,11363577191111095369757),(2048,1040449725517054102),(2049,833213764114645015),(2050,1139540463197888669),(2051,139102986444957),(2052,9334921797191528063129),(2053,1441221704109490201),(2054,1139548159443738781),(2055,10330568541177731350553),(2056,9335178530960543547549),(2057,140204712665261),(2058,9113646445497033334948),(2059,1108003719927685270),(2060,175926223011865),(2061,1860038328989302806),(2062,238050106417202),(2063,136902083395648),(2064,136903627645081),(2065,16980590685),(2066,139102919237789),(2067,3210116313280252477465),(2068,309514329408786528776199782420),(2069,238050106392629),(2070,1062973769558466741),(2071,9335178530961415938229),(2072,129756332302505),(2073,2040019),(2074,1139547610023633044),(2075,968373436022988947),(2076,1148541614803312848),(2077,120960574455955),(2078,227057674985566),(2079,1013428127551135879),(2081,153933775577108),(2082,16980082852),(2083,140201759989950),(2084,117111948648646),(2085,1013431426018943123),(2086,16711590041),(2087,1013431975909269657),(2088,76473265994280557752893597),(2089,1040432680737775752),(2090,8818579612809165349060),(2091,1148548762367180998),(2092,2056441),(2093,140203236311206),(2094,887308094182588581),(2095,8707881120222623891621),(2096,1062973769558425768),(2097,139102986338472),(2098,76473265944715673285705885),(2099,15089819494550180372486),(2100,15385147560759206117436),(2101,981897982155882520),(2102,1013429776953188487),(2103,1860038328989499417),(2104,9335178522162974015650),(2106,14020088513049064284205),(2107,1585320401457192977),(2108,1008928926910300366),(2109,15385147558008279416877),(2110,115465033918153988346724374),(2111,115465033918153988346748950),(2112,1400671166997897238),(2113,423386199433396277),(2114,475423381433378575594667016217),(2115,3800466176181677662233),(2116,31133234447846165530746900),(2117,1441187619047702557),(2118,1261061223655587860),(2119,10330361346455935025169),(2120,140204712763580),(2121,9335065929424987136153),(2122,16980435108),(2123,11474370266987869519910),(2124,950360688592978068),(2125,139101979844796),(2126,1013430875927609489),(2127,16980566204),(2128,139102986346669),(2129,12986944727637813633041),(2130,16980582564),(2131,1148541614467260561),(2132,12617996332616565071891),(2133,1013427027637182621),(2134,188022998622293),(2135,954862087519248519),(2136,139103388999853),(2137,2693517391279912386585),(2138,118211795820692),(2139,1148557009174192318),(2140,140204712976574),(2141,136903627546777),(2142,572024229797994543),(2144,15237506058024618049574),(2145,68310360011387797246804053),(2146,8301904132363334844569),(2147,12618036865013211799574),(2148,9076798001593970114583),(2150,136905708019881),(2151,3791296842547661555304992802129661419673665540),(2152,170430141087763),(2153,7932928713543084351635),(2154,8301904129062719357064),(2155,27717001303),(2156,85771571437601),(2157,26296571781038489540403204),(2158,1013431975707672733),(2159,14020088513049064382509),(2160,122060220211335),(2161,1040455223679312073),(2162,170432825843750),(2163,1540281106178916377),(2164,11363577188362718978073),(2165,1261055728781828104),(2166,1585320401457225760),(2167,17614238560735380151456110419145769004),(2168,1116979029519540358),(2169,2150158272886700134584118252052486),(2170,12876304794493026664514),(2171,20605184100368234344513846969725632540),(2172,130855843766437),(2173,6247145584145743035067464222392326),(2174,1148557009912447198),(2175,136905774579814),(2176,3468379745756368805908),(2177,3468379745756368838681),(2178,1008926177124515936),(2179,9335178513917307953314),(2180,262470492037476332790507159556),(2181,122113314174702019414401056),(2182,7121298999746992775313),(2183,16980246704),(2184,76473265962750964663812252),(2186,954848886466486293),(2187,1013430876397641881),(2188,8781690619463803961513),(2189,8191322730618124664967),(2190,549710364806472495737670254724),(2191,3468379745758583398420),(2192,1648378493358686257),(2193,170978420686877),(2194,292766964483596310),(2195,2150158272886700121074969509773318),(2196,12987070831177568526401),(2197,8117526773515532419205),(2198,1396163717401845785),(2199,963883583378350217),(2200,1108016365720846471),(2201,828750302635253896),(2202,66796951954847347794690068),(2203,1396172513494868009),(2204,1950115267661439017),(2205,1261021640901402632),(2206,31132127436007019819221000),(2207,1035941177416278183),(2208,1261021641035620360),(2209,10330559516384411435016),(2210,1531332181376016404),(2212,1148555360645005502),(2213,1932073379146440726),(2214,1013430876397641873),(2215,17114652838),(2216,1860038328989302809),(2217,1540282755446259737),(2218,954875284611965077),(2219,12618969110132251762695),(2220,1062973768954380456),(2221,562985691106279456),(2222,7933059319581075726472),(2223,815249400095998013),(2224,4685909891719535009814),(2225,15384967400829514850329),(2226,8302034749398522790045),(2227,1062973769289965737),(2228,3468379745758583627801),(2229,15089914069593136472110),(2230,314474552710761668426827472944),(2231,5111642645317146362009050959610009),(2232,7859182271293958594710),(2233,170436315299878),(2234,14130777969297078075414),(2235,4686035996358532931609),(2236,6789122479188201316487),(2237,810742502202318997),(2238,12618144956902162350105),(2239,170428463538214),(2240,14093884496543895789647),(2241,1643872141999194156),(2242,2150098845719447346883892655210500),(2243,1000352269719158943043914375200),(2244,12130544221903226470881691335905116169),(2245,1720444884026400827),(2246,46525129998359798723265975957856714777),(2247,1116994423688986677),(2248,8302034753246343725201),(2249,2150098843603384418182525842767876),(2250,569520428044771572128929030313),(2251,96718677692073663508422681),(2252,12986944723789992796192),(2253,15385147574503235821645),(2254,1071986468787191953),(2255,13208422760010325221414),(2256,1860157076916592705),(2257,14647106643978392584196),(2258,11806353092076256960529),(2259,10330568516986596392967),(2260,10330361342607443001351),(2261,945862663279975253389777682526),(2262,1720444884832075841),(2263,1139531664151527452),(2264,732948758678933967724783665156),(2265,1139534415682609309),(2266,123708548628676),(2267,2150158273491421285300415744196626),(2268,9335065917328211706009),(2269,1148557007965921437),(2270,58487999441028387955943192961319223300),(2271,11363487112520941248532),(2272,7121289988698641997972),(2273,465523892044420259741250120420371722575893),(2274,1540278906820042759),(2275,11363433064927097757716),(2276,129756332417223),(2277,16980345028),(2278,1148556451766411303),(2279,9335119953376042066052),(2280,1135026966690889852),(2281,9371959419221405409406),(2282,1035947774888738918),(2283,9408708777335999340706),(2284,77076142272406910355652768),(2285,1013420430231675033),(2286,1148548210060943522),(2287,981897982156111924),(2288,77076142290422958132576416),(2289,1116984526607818884),(2290,77078355922229801415622816),(2291,1148557008301424797),(2292,869294245764472994),(2293,14020088505352482988085),(2294,114859316620739711664037924),(2295,435612606275438937280907693534607654928390),(2296,14905446628856040955950),(2297,8264952076524132671509),(2298,1013420430365892761),(2300,810733705034899477),(2302,66497856775238581576958099),(2303,102266461036706),(2304,6862949995027451101320),(2305,1261055727976554521),(2306,77078245480481431196590214),(2307,140201692627119),(2308,9335128965523971645602),(2309,6678405983748827086872),(2310,8032676040055618502021884586524738),(2311,1148547662855119017),(2313,16980082781),(2314,15089819494548301324294),(2317,1013431976714690720),(2319,56494725384528362084999568864028565510),(2320,1116978479696093205),(2321,9371648634557662142485),(2322,8264843990133075779605),(2323,269902967459890680502558244892),(2324,139103388934313),(2325,1108012517094187174),(2326,9150598491985956929693),(2327,1117016417545486493),(2328,1117016417277452433),(2329,9408956494009484419229),(2330,9408956494005256036497),(2331,1148554259522101393),(2332,74959156884873874888106049),(2333,3210116312179331506196),(2334,436899747228958785),(2335,123709823385745),(2336,1062963875161702575),(2337,614065413200738163195948572694),(2338,4685909891720541642774),(2339,76473782579654369976492117),(2340,42041865872275714446252383196028338198),(2343,770030744179842629739735072788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579618,get4 s2579618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224c2d38c79224d 0x16341168f650c9a 0x3d1c433489382ba 0x3ebc62d8fa922ae) (w 0x1fdc53a88eb030e 0x22045b0885b108e 0x307254dc15d1112 0x144428d874d22be)) (q (w 0x169c2458c0d0d56 0x108421388931536 0x40c089864d13ee 0x3e9c8148f6501fa) (w 0x1634027822d0c02 0x5741d189cd014e 0x13e13483ab1266 0xd6c3518f9f0721))) (q (q (w 0x35cc1cd8413146e 0x16342d1924f2486 0x134c134893302ba 0x17c44c88a4693ef) (w 0x87c9248b309323 0x24cc0ae899112a6 0x490a4c8c5f1148e 0x5742c689911fb6)) (q (w 0x10a45168a471266 0x29247f38a469323 0x224a54dc15d248a 0x16347b286470206) (w 0x27dc499822d02ba 0x8b40ae92491536 0x224e4998a471322 0x9a444986510085)))) (q (q (q (w 0x13c21489331322 0x29c1d183ab139a 0x10e14b8083161a 0x13e5e9832120e1) (w 0x224e3af873d151d 0x2aec4da8f391371 0xec44d284290086 0x10e0218083136a)) (q (w 0x47d4120858116fd 0x21c2444083a3b6 0x1b344918c7f0122 0x1d645e946cd84d2) (w 0x416c51b49238e2e 0x3ebc86382730952 0x1fb42148a75195a 0x24441148077030e))) (q (q (w 0x28b42c68a03246e 0x2924499923902ba 0x27de316922c9323 0x2a6e389833f1b1d) (w 0x316e37884950d5d 0x31e6334866f11bd 0x1dd454d8be51b2d 0xea61d486cc9537)) (q (w 0x3eda366c5df0c75 0x9a472b4d958756 0x3b3e0d181fe9bf7 0x60a794d1c5243d) (w 0x151c2684f3d8426 0x1b227bdc4f509f2 0x493c8964fb78dfe 0x8d44ab4fe782ba))))) (q (q (q (q (w 0x348e07e811b1a46 0xdda7f6c57711bd 0x272c83350299546 0x302440f83770902) (w 0x212c410919b116a 0x211432f865916a6 0xe6c6c1883f1086 0xf8c2c6876b0856)) (q (w 0x2d8426b448186ba 0x20cc41c8a750fea 0x4540ae8a6f09af 0x272e2158aba9097) (w 0x193c60c8c0714bd 0x301e3288bc49577 0x3ffa820cc810305 0xc4414a4b5b96b6))) (q (q (w 0x42fe2c6923ca0e7 0x420a80ed01d1129 0x444e32890cb8852 0x2cd28a3c1692489) (w 0x1bb28afc60b0bf2 0x163460f5183a306 0x470c7944c1f822a 0x198432d8aeb1812)) (q (w 0x2aa4841883f108a 0xf8c2c68d750852 0xd745ad8dcc9e53 0x27344f68f2896b7) (w 0x420e0218a471e53 0x16048fa8b7f23b5 0x254c11a90831406 0x10c52389cd16b6)))) (q (q (q (w 0x420e4998a2d0b1a 0x108a8e1c6f30e51 0x2acc1b651c58f7e 0x3484523436d9832) (w 0x2642841c9cd2106 0x33843ce817909a6 0x2a8c3308c0c9323 0x29d41be8377004e)) (q (w 0x182c2fc8b5316f2 0x60c66187ef0fda 0xf8c4f6858d0426 0x10c4c88157022a) (w 0xb4c4e69083148e 0x291c02189cd2106 0x1cac2b8912e9323 0x1adc51b90532232))) (q (q (w 0x208447b83a10f4e 0x22544468c09108e 0x5a4163832114be 0x1dac331844b06ba) (w 0x134c2c685bd1492 0x11d420f8477078a 0x35cc51b4aa386a6 0x5a408d860f241e)) (q (w 0x3a8c220895305f2 0x90423b84751546 0x113414b8b011306 0x2c22551c3531266) (w 0x254c4888c130ace 0x2c261038233047a 0x5a4606cf8312a5 0x11dc23a84431ad2)))))) (q (q (q (q (q (w 0x364452486511612 0x16345518a2d0c02 0x113414b8b011306 0x28b2551c3531266) (w 0x20e50189330106 0x254c1d082331a61 0x359444a811b108e 0x19441ae816914be)) (q (w 0x2e2c13980830c02 0xd4c5518a03013a 0x24cc22682971602 0x20e4c88a470086) (w 0x24421d0c57b0d39 0x1a742c38a970422 0x17c430789530476 0x29240ab86631aca))) (q (q (w 0x8448804aa3822a 0x48bc91b86451222 0x183c1048cc29717 0x16345c58ce192a6) (w 0x33125c5c157022a 0x254c488860f00ee 0x2e2c103823b0486 0x4542c68aa302ae)) (q (w 0x2e2e1e98a6e9547 0x29ac66284d90d09 0x228c0ab8651042a 0x16a44408aeb14ea) (w 0x16345518a2d0c02 0x1e9a26cc043022a 0x297c60488f7087a 0x29243b581570cc6)))) (q (q (q (w 0x1a5c3d584729547 0x1c4c4c189f71ad2 0xd4c08a858d19c2 0x33044a94ce182ae) (w 0x55c67082070476 0x363c37f8aa313be 0x2a8e1a981150b1a 0x3aa2660c5790e59)) (q (w 0x331434284a900ca 0x55c328821514d6 0x22045758a751146 0x2a8c51686010b52) (w 0x291c2c684d91406 0x10c04181151322 0x22240f9902a8107 0x16342d48d651986))) (q (q (w 0x237a26cc157022a 0x332c22c49918cd2 0x247c0b484809547 0x198c8404481814e) (w 0x12040ae843d1552 0x4541f18d748903 0x10c240893713a2 0x20a240c0831a26)) (q (w 0x330a240c4811e72 0x17c44414ccb82ba 0x2d4c7ff4883907e 0x1fb453b89d899c3) (w 0x55c10981831a63 0x273c49a8d91822a 0x20c0218d130902 0x2ae680e8ab88903))))) (q (q (q (q (w 0x3a8e109842914fd 0x4782754cf39126d 0x35a423b501d9ad2 0x8cc80e502b8466) (w 0x110c19e8474a03b 0x94c15a501da03a 0x81c23b505384a2 0x420e7d98936a103)) (q (w 0x20e0418c230901 0x4072240cd13126d 0x12d4884501d8466 0x12a47db5119896e) (w 0x3386670883e9f6f 0x10b65a98aeb0859 0x46da897cd0d1491 0x9c24851e18be6))) (q (q (w 0xde42d585a90b86 0x2d4c5758c091ffe 0x16341cd883f108a 0x23c452f449186ba) (w 0x186c31588de8b87 0x47d62a588de91e3 0x2c0412091e51ac5 0x24cc4c18297139a)) (q (w 0xa0c25b8cbc9ac7 0x28b46bd8a02a3cb 0x304c8048952a3ef 0x163452f888d15d6) (w 0xcc62108330a013 0x254c31782350d2d 0x24cc04180430236 0x12428fdc645145a)))) (q (q (q (w 0x47ec248c65b0852 0x20c4f687830086 0x24e47ff51fb82d2 0x17c431789530236) (w 0x10c8fd90ca9273 0x103419e82eea3f7 0x7147d1520f971a 0x16ac24591ca9f47)) (q (w 0x163490789530236 0x297c4468aeb0086 0x2c044c1893302d2 0x47ec6b189cd052e) (w 0x3032907c083145a 0x5a490785f10c5e 0x10c51691fb1ac6 0x47fc4f44c0d8106))) (q (q (w 0x278a6b1c40117f6 0x1bbc6b18ee523fe 0x303488980429ac7 0x193c0b49008a3f7) (w 0x40264c1901d1492 0x46c30186511f01 0x2734580900912a6 0xa5c4998c0d23f6)) (q (w 0x447a606c0830086 0x14fc3f34f818cc6 0x3ffc640900e8fcf 0x29ba804c35d043e) (w 0x109c5a9882907be 0x330c3f78fad0842 0x8b47eb864d14fe 0x10c6c88c0ca01f))))))) (q (q (q (q (q (q (w 0x447e1f58a6ea03b 0x1a5a613c41f184d 0x17c43228a2d0476 0x2d4c88f8826a3f7) (w 0x1fbc4ea84330872 0x8247e9860d14fe 0x27b426c91fb12a6 0xb8c16244d982ba)) (q (w 0x2cac18481c5077e 0x211c3ea839d14de 0x297c6b285c3112a 0xd740ae84d92202) (w 0x303408a80830f06 0x71680e89cd0086 0xb1630182211985 0x8ac20f835108e5))) (q (q (w 0x194488085c3040e 0x5741628953081a 0x40744e681c506ba 0x10c2c68c0d022a) (w 0x6ac10241c58106 0x2c5c1578c7e840b 0x27560ab8f3c86a3 0x432a606cbfb0f2d)) (q (w 0x3ce42404f3d8c8a 0x48ea7e9c9cb038a 0x11443a286ab0916 0x2cac896879704b2) (w 0x212c26b924f07a6 0x255c08a80a70c5e 0x403a228c15d2012 0x45a408a80a70b1a)))) (q (q (q (w 0x1144518484b82ba 0x1f9c7d744519096 0x30242d585a90bba 0x44b441f884515d6) (w 0x11443a98c71083e 0x45a480486451096 0x272c0538fd3022a 0x20c3c180430b1a)) (q (w 0x94463f4083838a 0xa5c5808766838b 0x1e5c3ea8b8a8fcf 0x35942e085f1112a) (w 0x198c425c1150b1a 0x400c4e5c75f0e7a 0x10c3b387e7052e 0x44b444190709fa7))) (q (q (w 0x1eb43d8841f0642 0x1dd43a9884b0c8a 0x25848018fd313a2 0x1f9c08a87670762) (w 0x10e2c682970086 0x30fa3f3c25d150d 0x5ac8f2488382d2 0x3f4e3318c3e950f)) (q (w 0x113a804c31305dd 0x47842d5500f881a 0x29d45b08bf70b52 0x2fde2c688331072) (w 0x24b22e1c43d0b85 0x1d9c1d9901d9782 0x1f9c16e8374a0e3 0x20743ea9137086a))))) (q (q (q (q (w 0x169a16ec35d108e 0x29c2c685f1237a 0x222445590630c9e 0x1e0c3278c3f05ba) (w 0x21241b7811b04f6 0x2a1c053811d0f76 0xb76084858d06ba 0x103416e8b8723e5)) (q (w 0x371a16ec36f23f2 0xa9441c829d16c2 0x10d43f383790546 0x10b441f8815226e) (w 0xa7613d835d014e 0xb7414e81631fa5 0x9ec2c6835d150e 0xecc838827b1a7e))) (q (q (w 0x10c2c687671602 0x193c44142dd86ba 0x16341ae898f04f6 0x1a5c3228882885b) (w 0x10b44e28fdd16ce 0x16341ae811b1282 0x263c48f901f04f6 0x484a216c04305ba)) (q (w 0x12bc1bb888707a6 0x30fc0b1829d17ee 0xd7454380a70c9e 0x1852424c27b0b1a) (w 0xddc2d485ab0382 0x2d4c57580eb1812 0x30fc41f88450cb2 0x1634000816321a2)))) (q (q (q (w 0x34fc14e400186ba 0x9ec21688490002 0xb744c7901f150e 0x10c3c1858d06ba) (w 0x159c6d94001814e 0x706809844081d7 0x344214ec0011d51 0xa7216ec35d04f6)) (q (w 0x1554638429d9f66 0x2742216c7750f5e 0x414e86159e72 0xa7684f8d408003) (w 0x102c2038ac922b1 0x101c84f89669093 0x17c41774883923a 0x2b260b48db6910f))) (q (q (w 0x350439f88490539 0x402187831106 0x21261c289a4853b 0x3172000c001053a) (w 0x85454b429d8456 0x8ac847488382ae 0x2e1e08a8fe696cf 0x2cac3fb829b0309)) (q (w 0x297c26b8c3f112a 0x4542c6815d06ba 0x2fde6c58a5e89af 0x417262ec47b224d) (w 0x365c35386a90816 0x82454b4d118dde 0x170a54bc1570cc6 0x43c54b45c38cc6)))))) (q (q (q (q (q (w 0x220e3288882952f 0x362e0008d3f822a 0x1dd44dc84071fa9 0x101c6244db38e92) (w 0x10b48ef4db7881a 0x257462484410c46 0x14c437e89671372 0x3f46d987970f2a)) (q (w 0x177c8ef4c499b6e 0x404c2208c71085a 0x26e44ae909115a2 0x19448804db392ce) (w 0x1034203893f0442 0x34340008c491b66 0x3f44414c499b16 0x34fc4dc84071faa))) (q (q (w 0x462487430ea6 0x12a465c48839a1a 0x9ec51d8d5b03e6 0x19141ce8c7104e6) (w 0x2e1c20f84d7249e 0x34340ae835d014e 0x26e20f9c001022a 0x191488144d792ce)) (q (w 0x110449f8c710412 0x1dd44d7895d201e 0x426b901312ce 0x7ce0f988831a1a) (w 0x135e1ae924f0739 0x3f244dc493f82ba 0x403c4ab810f127e 0x43fc4fa8a3104f6)))) (q (q (q (w 0x40f9873d0ea6 0x2b420f9c8831a1a 0x16342d485f11716 0x60c3f78aeb16a6) (w 0x403c49e810f0412 0x24f64cc877502ae 0x1d4c49e89671319 0x343444181f31346)) (q (w 0x42120f9c0010086 0x1d4c4e88d8b070a 0x220e00081f30ebe 0x250249ec115127d) (w 0x24f44d28b7d152e 0x271c13d8883138a 0x1cf43a9875513a2 0x7cc4c789bb0ebe))) (q (q (w 0x24ba000c0430002 0x2caa021cd4102ae 0x20cc41f81851d22 0xd7446988210fda) (w 0x1b6c36e83b11336 0x24bc2c68761022a 0x10c4b389b31a82 0x1e9a021c0011392)) (q (w 0x23cc2e086bd072e 0x3c5c331888d1162 0x1b6c36c86dd0b1a 0x7cc7e489b283e7) (w 0x1d4c3aa8a431466 0x600089c90086 0xde2021c70d0d91 0x1bdc22041f38fce))))) (q (q (q (q (w 0xe161c283b6872f 0x34423f3cc810309 0x1cfc39e83a70762 0x9c2441c75f0ece) (w 0x1a9c354849d05e2 0x1b444df86ef1b2e 0x1cf458083b5075a 0x1d544e3891f0e7e)) (q (w 0x1d7c44180010ece 0xe1614b83848003 0x263c1d589cb1349 0x5e43a989d1070a) (w 0x1d7c441800102ba 0xe5c58740018ece 0x220e386872a870b 0x2b4429885df11bd))) (q (q (w 0x10b438c8dcb161e 0x404c2208c71216e 0x5a42e1493f9306 0x8cc30189528b87) (w 0x1d6449f498d9612 0x170e1ae85c2927f 0x263e51b893f1492 0x266e11981331b3d)) (q (w 0x254c301858d1f81 0x26ee4c1899b9336 0x3f418988871ac9 0x101c8dc8d9f08e2) (w 0x198c0b485c3136a 0x90449f8a491306 0x1aaa443c933145a 0x1c924e5c6a7239e)))) (q (q (q (w 0x3d6438590b9072e 0x263e000898e872f 0x221c4c183a51335 0x27ba443c933074a) (w 0x9bc355499b8112 0x221c51b49f5893a 0x221e000898f136a 0x1254776856f0e59)) (q (w 0x1aa435387771e12 0x2a5e7728f08931f 0x365c7728745131d 0x1c6485b498f8dde) (w 0x26ca38cc1c11b96 0x263a410c82106ba 0x26ce0008a031306 0x29244c18f091681))) (q (q (w 0x260c6e583fb0b86 0x44d98407136a 0x73c0568d589367 0x12bc2c682dc9613) (w 0x28b4328898c85bb 0x2c924c6c58d0482 0x263416e899f1602 0x449989b3110e)) (q (w 0x46e44dd8a2c9683 0xe944c18ee51e12 0x44998b41136a 0xb7616e89b49377) (w 0x2d0623a832116ed 0xb744cf8b01163e 0x101c6e589b5131a 0x26cc44389bb07f6)))))))) (q (q (q (q (q (q (q (w 0xb7600089831266 0x1362443c297231d 0x9ec49e44d98ca2 0x26368d99220927b) (w 0x26344ddc6511459 0x574425498d8c8a 0x443a26cca3d09b2 0x44437484b8b02)) (q (w 0x29ba58fc0150016 0x208212fcb2b04be 0xdf2410c6dd0db6 0x1c3c6e54b779902) (w 0x13644da4b878e4a 0x26343e844d98eea 0x57449f8a371bb6 0x24fe03d81790b1a))) (q (q (w 0x267c4c6c3a31679 0x452484d9127e 0xb7668689b305ba 0x1cb2021c4bd0085) (w 0x44e644d986aa 0x15bc441400185ba 0x220e049899a85bb 0x1c8a49fc70d1fd1)) (q (w 0x2c54655499b8e2a 0x10ac5d884591367 0x2e2e175872c967b 0x365a624c2f10d51) (w 0x1bbc39e873f20c2 0x350610f894c9a23 0x1aa26accd110ebd 0x3b7c5c5d1591716)))) (q (q (q (w 0x1e6c3ca86230e8a 0x9345244d8b8dde 0x3b7c4cd88de9b67 0x1d1454786370c46) (w 0x362c20a8bfb22b2 0x35d26c5c9830dde 0x362c4a9811b07c2 0x35644da8a030002)) (q (w 0x1ddc31187989b17 0x371e1398fb69b6f 0x25c26edc4af03b1 0x1d1435386a92136) (w 0x2748c6ef1b2e 0x28b44da8f17a226 0x1aa27e9cd591f6f 0x22243ea837d04b2))) (q (q (w 0x254c08d83e10b52 0x2cc43a285f10c5e 0x1bbc000858d1b2e 0x2a3c3a291589fbb) (w 0x3f74377862f082a 0x3f9e6ac89b51fa6 0x28dc36884af1695 0x96c12e8b6f1f0e)) (q (w 0xd7c7c2888104b2 0x1e3c2d4873706c2 0x28f42c685f11272 0x3f74377800113da) (w 0x1de4624841686c3 0x11341b08a8f0e8a 0x46c7ee86ef0002 0x3f4c7f389b512a6))))) (q (q (q (q (w 0xd866c58d59133e 0x329a49cc7c523e1 0x18dc3c94c498ef2 0x3e0400046378df6) (w 0x302e60585c0994f 0x1e6a6c5c069030d 0x2fec624c7971892 0x105e1e284169f03)) (q (w 0x3ffa7c2c2f10d59 0x10c43d24fd386ba 0x3f9e83787ec9fbb 0x1a5a7f4c62f1f01) (w 0x18bc84e49919322 0x83410b89531222 0x403e5168a03040e 0x7aa809c25b06e9))) (q (q (w 0x4c464b41eb85f6 0x26ce4d98c2c85f7 0xdda64bc5e90371 0x214c5588b531956) (w 0x407e218845710a2 0xd742158af906ed 0x417604089ee95f3 0x2f7a0e2c2570389)) (q (w 0x164c8734bdf88fe 0x11ee23d87b8a0c3 0x219a08fc0a7023d 0xe8c8ec47b988fa) (w 0x312e3078c4a90cf 0x12e26f8c0091be1 0x11f48db44b988fa 0x423e23e9118a0e3)))) (q (q (q (w 0x2a22751c1551d45 0x2f7c8674a898416 0x427e2098b3aa13b 0x39926f8c23d1be1) (w 0x17c48d74e6580f6 0xb161168cc3058a 0x1cf439192090f29 0x28c43af884b0b02)) (q (w 0x5744c586ef058a 0xb1650380010b1a 0xb16162904d126d 0x3b663b0873f1db1) (w 0x1b442de84291591 0x268c13d82c509a6 0xb1600085a31476 0xb12564c58d15d9))) (q (q (w 0xb161b08bc11e72 0x1b4442ec42910b9 0x40ba85bc27b095e 0x1254776502f8dde) (w 0x24fc7c48f870eee 0x1d543b086ef205e 0x81c46e493f8d46 0x1c8c18b82d691bb)) (q (w 0x1d142b790b10e5a 0x1e54772906b1ddb 0x24642098efb204a 0xb12817c6ef209a) (w 0x151c36242c59a1a 0x24ac6ed901ca163 0x290c22889b8a03b 0x11467548f390002)))))) (q (q (q (q (q (w 0x433e3b382c5076a 0x439e2b787150e55 0x2472881c5c3219d 0x433c65391031a26) (w 0xb161628ae5058a 0x329e11480770311 0x44da26cc58709b1 0x1d143cc50cf95d2)) (q (w 0x3fd46b18ec6a207 0xb147db51139306 0x5a424890ca9f6f 0x1e0c4da8fb70cf6) (w 0x416289ed147a 0x3ede10989328923 0x44662bb856d0015 0x2f9288fc2c5225d))) (q (q (w 0x15ec84d87230e1e 0x3e1c353826f094e 0x220284dc6ef0d46 0x1afa649c8891926) (w 0x491c6b251279dde 0x124488f81690eea 0xa7c22a5169858a 0x35941cf89531f46)) (q (w 0x216c423880916fa 0x45a48078895145a 0x10a43ba858d0b82 0x124488f81690002) (w 0x17c48a2429f858a 0x20fc7fa8b3715d6 0x3fc451b827b1bc6 0x1dd4000829f0c8a)))) (q (q (q (w 0x359214fc2c5223e 0x447c0b487752046 0x16bc24591b4966f 0x12a457586930be2) (w 0x16046f1885d107e 0x28dc13d8651145a 0xa7c59b86451fe2 0x1dd4000858d1406)) (q (w 0x28da14fc2c5223e 0x45a43e88a2d2136 0x12444c185a302d2 0x28da3e8c4d3058a) (w 0x1f443228ff1216e 0x1dd4000858d053e 0x28b214fc2c5223e 0x280c59b86511536))) (q (q (w 0x267c248911f1306 0x24ca3e8c2c5053e 0x3fd254dc15d0752 0x19147f88a37226a) (w 0x267c3e88a9b166e 0x1dd424882c5053e 0x87c0c1429fa23e 0x12465f887ec858b)) (q (w 0x66a3e8c25d06f1 0xc441474a9ba1e2 0x23c2147c04305ba 0x262491f80df0aae) (w 0xcd44888099047e 0xa3a16ec581064e 0x92c4c8428f91ae 0x2cde3378f529323))))) (q (q (q (q (w 0x280c8fb899111e2 0x26cc22c4991945a 0x89c11689149367 0x2fc686d924496fb) (w 0x43c08980a71c5e 0x29c5f889569f47 0xb5a5f8c10f0226 0x3b94776500f8e2a)) (q (w 0x3e8c776cd970dde 0x2fc42098efb204a 0x44427d1c36f0002 0x380c1e984fd0a1e) (w 0x89c59e84b50f8e 0x245413d81d90232 0x24fc377902f125a 0x491421580e502d6))) (q (q (w 0x24bc48d89370c9e 0x29c00085a31f46 0x40947769104927f 0x24fc91284131df6) (w 0x3bb60ae9244927f 0x24fc4bb898b1232 0x1cdc65e493f8002 0xd824bbc15d1f32)) (q (w 0x327249fc29f127e 0x3a4264ec0750452 0x2fc477dc4130b46 0x24da5f8c00106de) (w 0x2fc4492891b203a 0x3bec9124bf18002 0xa7c49f836117e2 0x24fc8268360927f)))) (q (q (q (w 0x194279493fa25e 0x3bee79c893e97e3 0x453a7ccc7530889 0x1eca7d1d0b90632) (w 0xc4c76f901d8bbe 0x1b4439287231406 0xc4c80e50238e26 0x1bbc88387250c76)) (q (w 0x2f9438989a7151e 0x21724d3c7751b2e 0x408c4d38a03095e 0x2f947d18a3704f6) (w 0x168c3778d97151e 0x260c00087750b1a 0x4076046819890bb 0x24fc1b0885d133d))) (q (q (w 0x302c872485d9df6 0x1a6249fc66302d2 0x1b446da4c0b8ae6 0x34349114db584f6) (w 0xd8442e829f1fb6 0x3bee79c8361209a 0x201c42881bd03fd 0x6f6106884514ee)) (q (w 0x80c2e380c70f71 0x8fc4028a751222 0x23c422a8b2910a2 0x28dc411828f07ca) (w 0x9ec13a83630f7e 0x6f487288e704f2 0x27b451e820d05ba 0x5a43318a03133e))))))) (q (q (q (q (q (q (w 0x55c5e341bd887a 0x2d248f387691492 0x18bc00089b50826 0x16344999221022a) (w 0xa3e77d885d053e 0x224442388b51489 0xc4c3d942dd912a 0x19bc2b887110e52)) (q (w 0x3fd458788f117ca 0x254a3dcc6ef1306 0x1ee45248fdb037a 0x224613d893e837b) (w 0x6f4269909b146e 0x46408387b91492 0x16342d18fdb12a6 0x267c4c1885d053e))) (q (q (w 0x41b08efb051e 0x4668378850820f 0x3e47a141bd943e 0x421207cc42b0e06) (w 0xa3e08a89b9022a 0x194400090cb1239 0xa3a1b0c29f23e6 0xa7c8f983611e72)) (q (w 0xb32147c001089a 0x19bc3348945002a 0x2b1c3a984450df6 0x343416887831372) (w 0x113408a895d1fd2 0x47e4147862f0002 0x170c49b428f853e 0x170c22842cd9e72)))) (q (q (q (w 0x41c689828f123a 0x28b2147c10715ca 0x3bb449942d19e2e 0xa3c1684361851e) (w 0x41d4836085a3 0xb444da8a2d020e 0x444c9104001851e 0x26d40008a490752)) (q (w 0xa3c083829f05a2 0x254c3178a8e8003 0x1dd414f80010236 0x26d414785c31492) (w 0x479c89742d1851e 0xa7c57092210826 0x41478107052e 0x3f47f7400185a2))) (q (q (w 0x41688107053e 0x48841d481068003 0xa3c168829f0002 0x193c73a85388003) (w 0x13a429184a6820f 0x2f943898722851f 0x1dd44d38d970b02 0x417c7c3429f8dde)) (q (w 0x18bc82842d18d46 0x24e21b0c1c50dde 0x387416b43a9823a 0x1c2c6d6444597ca) (w 0x114612982571316 0x4400a800b0911 0x27540ab8a988f73 0x54454c818290bb))))) (q (q (q (q (w 0x29940c141518b2a 0x272c01b8f569273 0x251635184991776 0xb4637782d11661) (w 0x2d3a4a2c9451405 0x60a4d3c12d0b36 0x1c645684a4594aa 0x272c01b8dc48e33)) (q (w 0x1a8c31a84991776 0x299601b85ba9397 0xbba54cc4a5111e 0x2442177c4730682) (w 0x189c34e82110b06 0x1a2a563c207145a 0x4fc0f6424f849e 0x18ac5084ae18162))) (q (q (w 0x1a8c5dd4b498c36 0x11c48048476978f 0x371683e8a489b5b 0x387630f863111bd) (w 0x2922189c31305ad 0x10c44d94e75a016 0x3c5e1d88c469df7 0x3fa6313862f1291)) (q (w 0x3fbe1eb83e5104d 0x45f480d8dc71609 0x402609689ee9b8f 0x239a80dcbc11399) (w 0x406c4ea87ed14ee 0xb6c22e502386ba 0x371a812c3df06fa 0x193c0ae8a751562)))) (q (q (q (w 0x211c47c87a29b8f 0x107c3b4912d0cc6 0x189c4c182ef0f2e 0x254a177c0011426) (w 0x2444177840d2406 0x1dc0ae8183040e 0xbbe78b815d030a 0xbbe17790d70fd9)) (q (w 0x1fb4331843d20dd 0xbbc5018ac70306 0x57433d8f171426 0x57484642ef8002) (w 0x1fb2563c2ef145a 0xbbc5168ac71b8e 0x60c53c912c85df 0x28b42168221083e))) (q (q (w 0x1c644a986271c3a 0xbbc52487591f26 0x408c78b89831426 0x1b7a177c00102ba) (w 0x26d2563c4290426 0xbbe1778dc79782 0x21143fa8e651289 0x25164cf80011426)) (q (w 0x42e45244f1793b2 0x29dc8968825083e 0x3c5c5168fd70fda 0xedc623815d139a) (w 0x10f48964c4785de 0x189c38c8a49128a 0x25164c180011426 0x10d42e0859503e5)))))) (q (q (q (q (q (w 0xe7413c80a70c9e 0x10b470e41f386ba 0x7cc52487590e32 0x29dc53a912d083e) (w 0x5743f787ed16a6 0x45098983147a 0x254c20689ca9e2f 0x399410382211406)) (q (w 0x25145168f170306 0x5740008a13133e 0x371c5e08c4705de 0x25162878b3485df) (w 0xbbe5e082ef1265 0x30324e5c3570e55 0x442664c0d8c6a 0x127c36586c70aa2))) (q (q (w 0x1de43bb85b918d6 0x341c351873d0e8e 0x3f92623c6270e8e 0x542414c6b8472) (w 0x127c6e3c50d0022 0x11fc2df4f17894a 0x150474b447d88fa 0x16fe2e28b05137a)) (q (w 0x3a5e03584b114cd 0x40143cb86fd188d 0x36b611d8dac988f 0x3a5a6c5c15b1b15) (w 0xc345314e9782b6 0x16fe2df8b050b82 0xb42531c15d20fd 0x23e45318a2d06c2)))) (q (q (q (w 0x209442288471812 0x284c4a989cd0c6a 0x26d40ae8001021a 0x96c07b42d185de) (w 0x18d42068c4681ef 0x211c47c8dc486c3 0x5743ce912d153e 0x311e516843d0c9e)) (q (w 0x450985bd06c2 0x36b62068dac86c3 0x260c5098635188e 0x254c1b083bb0002) (w 0xbbc08682d101fa 0x96c15042d1936a 0x3f845ea8b8886c3 0xeee327842b104a))) (q (q (w 0x16fe53a8ab10b7d 0x75a168cbc105a1 0x10947574c478452 0x3c5a6e2c45d08b2) (w 0xd7407b4fe58b32 0xd747a040f7814e 0xf4c4289018a047 0x19143cb89cd20de)) (q (w 0x3fc431a8f93083e 0x29244a987752172 0x284c177810d05a2 0x4062177cbc10002) (w 0x189c547502f90b6 0x26e43ba80011356 0x1162828c2ef05a2 0x1e5c4d283d30232))))) (q (q (q (q (w 0x8543ba895d0e32 0x107c82889af0ca2 0xb4417789b92172 0x19d42a783f28233) (w 0x41447f881190c3e 0x1dd400089ab0b7a 0x46616882ef1372 0x1964168c5930b81)) (q (w 0x1eec3f481208b27 0x59c4de4121814e 0x46449941678f7e 0x1a2c3f58e6e8233) (w 0x5a41dd4659a1da 0x4665e081188ceb 0x3f420b5c16b1c59 0x5428684870906))) (q (q (w 0x2a442bd80110016 0x1fa6313869d0496 0x372a467c829119d 0x38b623a84770632) (w 0x39be49b83b313a1 0x1bbc24c8e1f1735 0x187c2cc85b29c3f 0x7060e0842ca0a3)) (q (w 0x21743f78b531581 0x1ca242ec10d2406 0x32047dd505f8a92 0x60a83fc18320fb) (w 0x574110810d16b2 0x29d48144b5986ba 0x60c3f787ed16a6 0x44b48a58844a053)))) (q (q (q (w 0x30d4554508582d2 0x239a846c43d02d2 0x30d61ae8169186a 0x468284dc15d0539) (w 0x3e8c51b50b794ee 0x244403b8a029f47 0xb1c165844aa1af 0x37ee1d18dfaa1b7)) (q (w 0x92620584410491 0x3dd21c2c753070a 0x3dca073c36501ce 0x5142dc4f758492) (w 0x540058011090e 0x441637d8f170a1a 0x29dc53a81f320dd 0x7ce3f787ed16a6))) (q (q (w 0x40325bbcb770311 0x323c272500d8c6a 0x472c3bb8f16991f 0x1cd48935107951e) (w 0x399265eccbd073a 0x7ce0ae864f03e6 0x25de4bb87391979 0x16e2889c7470b65)) (q (w 0x490288fc6ad22f6 0xfee1fd8dcb1e12 0x3122893c6691fe1 0x27a416b4c499b96) (w 0x1d143bc922923fe 0x110c7fb49e98dde 0x4236331908ca26b 0x441a8a2c1572051))))))))) (q (q (q (q (q (q (q (q (w 0x452e0e28a8f13d2 0xd8c29e51698c4e 0x25de0ae8976a2f7 0x25da6fdc4071bf5) (w 0x92a8bec27b095e 0x1c6c89a518f8482 0x44d62b686928e37 0x1a4a8d0c0ed0289)) (q (w 0x34b489651af8aee 0x41bc3f690ea9a5b 0x335e66b8e64a367 0x2cc483187452059) (w 0x3e5e3778a8f1f2e 0x224a816c33511a9 0x2ee47e848938c4e 0x2ee63138f17220a))) (q (q (w 0x44831c50d090d 0x269c68187470c6e 0x189c78b8bb91fa2 0x2ee63138b84934f) (w 0x27562148fe713a9 0x248a7e8c0fd0309 0x198c8d949238cde 0x42842224fe78856)) (q (w 0x4286368917c888b 0x13f2882c3431b95 0x3aba8bec5630aba 0x3fbc88551b7903e) (w 0x158c303868ca217 0x472e194845aa37b 0x2e22885d10b084e 0x10f40b48a9f11fe)))) (q (q (q (w 0x42dc4508c0691ff 0x2e2621791ca953f 0x1d14205840722b1 0x45663778a8f1662) (w 0xe266f083890b71 0x2a2a1a2c34505ad 0x1da458945b98442 0x13c604c84f09517)) (q (w 0x2c4e24c91130f2d 0x23fa785cf0b12b9 0x5840b348ff8cc6 0x43d430b4161937a) (w 0x37de0378df682cf 0x93a87ac06f19ed 0x1172127cab114ea 0x11d2889c3e5065e))) (q (q (w 0x10fc3d251cb840e 0x47660118120a39f 0x468a8efc2db21f5 0x4043e351a382c6) (w 0x126427951e18222 0x479608c892c89e7 0x2c00884890d4d 0x37742a580151e2e)) (q (w 0xd4c81887251522 0x2c24350318dde 0x3e167c2911ea3cf 0x13ba7f7ce271fdd) (w 0x422a88fc4f900b2 0x15e4005508b87c2 0x165485451f38ade 0x464611c9190a153))))) (q (q (q (q (w 0x61a8fbc2af09f1 0x36740cc51f98412 0x389c66c87c49b3b 0x396072812099b3) (w 0x47ee19c87cf1055 0x5743708fe11ec5 0x109459a46e18c9e 0x89c11788fc9ec7)) (q (w 0x18e62f1863891fb 0x37427f0c5970b95 0x216c8054dd18e1a 0x3d2c1f191ff91da) (w 0x48265598f4aa407 0x120a907cf170b65 0x2efc2d452119e42 0x485e08a8182a427))) (q (q (w 0x486630483ef185d 0xf44784521d8442 0x1c7487c521f88de 0x489616384ff0af2) (w 0x4828c9c2752325 0x1efc43988610bfa 0x236c5025229814e 0x1bb2916ca2f142a)) (q (w 0x8bc345522f8a36 0x464c6f9839ca46f 0x48e61ae81010222 0x30063638c010d89) (w 0x183c1bb8b910f15 0x1e2a91dc3ef0236 0x17ac6e64c17982e 0x186c54745eb8236)))) (q (q (q (w 0x2ba45374dcd8eee 0x3384412523d9eaa 0x29344e84ce186ba 0x1bdc205879a949b) (w 0x26ac00089ac8817 0x26ae2a7912a8def 0x44d2920c4bb0b95 0x154439452438cd6)) (q (w 0x491e03a8184a48b 0x3d4a920c66b2481 0x1d48a04f538cd6 0x120c75291b4a493) (w 0x492e00880150016 0x5260a480a30341 0x1d742e5874b0d9d 0x2f4e3ad8bd28d9f))) (q (q (w 0x5b40a48d7f0015 0x18ac1208d8902de 0x23c20a4c61b0c5e 0x52412083b31afe) (w 0x362633588f08293 0x92c88b857b1421 0x493612086970cce 0x445c810857b11bd)) (q (w 0x90434b86670496 0x23c20a4c14924a3 0x362434d52538ae6 0x5226c4d0210482) (w 0x49442d1902124a6 0x5226c4d2511b12 0x189c5a4866b1526 0x49320a4cd890482)))))) (q (q (q (q (q (w 0x9046c481490fd2 0x2a4e3358a928293 0xe942038f0b152d 0x5260a4836f2372) (w 0x5241d7833d1681 0x9446f04b418482 0x445c6e585270a46 0x25e6120862b12f2)) (q (w 0x25e42868dcb1649 0x9041d78dcd1682 0x9046bf41498292 0x143492541498292) (w 0x5246bd8f5312f3 0x17420a4c2411b9a 0x141c46f875702e2 0x2c966e68ea50292))) (q (q (w 0x4433590e109ed 0x3a945928b41a0da 0x5c42e94b259b9a 0x121a6c4c00f0a1a) (w 0x36247528b251682 0x38da592cdcd0292 0x2d06261857700aa 0x1e4c6c4c73d1be9)) (q (w 0x18ac2618b410df6 0x29bc1718a889683 0x21145a988071916 0x232c1ae8f55107e) (w 0x9440aa843d1ce6 0x21ec43a88d1002e 0x2d0428088a9109e 0x90c11d8645028e)))) (q (q (q (w 0xf1c6bd85770d26 0x29c592850f0c56 0x5400581478292 0x2c96002817085c7) (w 0x17342e885e50ced 0x62400f85ae8bcb 0x2bac45587f70226 0x12643574b419146)) (q (w 0x1c5c26390569bc3 0x61c00e81829beb 0x39ce72f88229c6f 0x40861f98061229d) (w 0x415e78b86250b65 0x223a809c3ed2025 0x13f2925c26f1b4a 0x7c5ef524d8bea))) (q (q (w 0x6242d785a90082 0xcb42b4401f8306 0x49460a08b44865b 0x494e3a1874f0b95) (w 0x495624284870b95 0x932768ced110a1 0x35a4238525787c2 0xd7469652598476)) (q (w 0x29d456090c69a5b 0xb143f787ed16a6 0x16346614ac1821a 0x47a4159525b8c1e) (w 0x95c36551e98746 0x25cc3ae84c104a6 0x13bc7f992108d97 0x3fce260875d0326))))) (q (q (q (q (w 0x3eaa829c35320a5 0xb248b75211840e 0x45be16a825104aa 0xe3c8b7800117b1) (w 0x9440078255075a 0x47ba5eccac312e6 0x303c70291370506 0x23b442d88470faa)) (q (w 0x10ac3b5835d0f0e 0x227c3af87531316 0x1bbc4c383e31782 0x95c12886a90dce) (w 0x2b0c4b9887712ca 0x3c4c18bd91196 0x232e48c80130012 0x259612b82510d51))) (q (q (w 0x95c12886ef0d59 0x38163168e2497b3 0x2eea712c5910b51 0x2e5a8b7c25704a2) (w 0x151c26751ef9722 0x35de3128d76a4bb 0x3c2e4ae84071e15 0x260a6b9c1691ae5)) (q (w 0x497e46589191f66 0x1a6a930c6550d05 0x94468f52638cda 0x9ec663425784ae) (w 0x257478983909a3f 0x3a7621a8e9c9e27 0x25764ae83a51e15 0x3c2e1cd8b19143d)))) (q (q (q (w 0x16ea65accb51f5d 0x19b468c52658c52 0x499e1038cf29a33 0xf4c1f183e91e25) (w 0x3c4e128800f04aa 0x49a633386190d2d 0x94412a83a51fb1 0xe940998f14a4d7)) (q (w 0x3c5612889191196 0x1432928c62924a1 0x294a936c6250c32 0x1ac8bd4a5386ba) (w 0x61c71b8e070736 0x1f12420c7f11082 0x450a8bdc1030226 0x2d4423b514380f6))) (q (q (w 0x85490b4b5188e2 0x49be31485b2a42f 0x345e3aa8d170231 0x3ba938c66b01dd) (w 0x23fc52452738cce 0x45362c3914ca4eb 0x16da93bc1550539 0x4043de52798272)) (q (w 0x285c59b8a10a4f7 0x2cde31686290c3a 0x32d62c68cb514dd 0x34f293ecf191735) (w 0x1f4c1bd87330e72 0x34961178d248fa7 0x34f65a98a8323d9 0x26e22f5c3ef0bd5))))))) (q (q (q (q (q (q (w 0x9a44dc51eda09a 0x158c302868ca4ff 0x4a0e2638dd0a503 0xb1c17582f512d9) (w 0x25b68508a0685d7 0x2482942c7671491 0x43fa943c767070e 0x281c3af8b2d2142)) (q (w 0x49fc4d192872513 0x29244dc91ed126e 0x2b0c51251ed942e 0xd7413d839d02ba) (w 0x49fe4d18bc11476 0x2d4c1bc80fd1241 0x96493f883f06ba 0x9ec66d4921926e))) (q (q (w 0x268c490928899b7 0x335a490ca49126e 0xec5324cd786ba 0x49fe24c8ef894cb) (w 0x8dc070854d01b1 0x2fcc6408186a50f 0x1bc43534c8182ba 0x49fe93f8b9aa513)) (q (w 0xdbc1388bc105d5 0x4a361f18c2aa517 0x4a3e13d84af1979 0x214431a908b12ad) (w 0x239c9468a771496 0x165c512821b0852 0x4e401d8a650b6e 0x274412c835d2516)))) (q (q (q (w 0x299494548e79f66 0x239e4738a310c4e 0x29dc89b8bc11475 0xf8c5f988330852) (w 0x3ecc4e888e71496 0x292412c89a31242 0x239c6898a4891cf 0x19342ae8d009243)) (q (w 0xa0c248818694cb 0xc1c361528b80d6 0x210c7858735116a 0xa047a184271a52) (w 0xf4c5c246c382ba 0x2b0c51284290dbe 0x2e1631a89370426 0x2744806873d2199))) (q (q (w 0x24844738a49170a 0x2744109915a970b 0x9645c28a4b1846 0x248449b88e71492) (w 0x214c1048a4c970b 0x11341f0837d16a6 0x2742526c10d04b2 0x255c49b8a4d1846)) (q (w 0x47b44738921170a 0x3c5a473ca171492 0x3cb42e885df0a9e 0x1732490c75d0b2e) (w 0x3b4a526c5510aaa 0x1ac6644b8580f6 0x2a664c8730f7e 0x3572694c6330c42))))) (q (q (q (q (w 0xe826aec75d098e 0x3cc0f24ed38c4a 0xfbc1be40f381da 0x178c0dc4f0b821a) (w 0x166c79241b983da 0x456e1ee91929e4b 0x442a25cc53f0971 0x19c19c4e279c4e)) (q (w 0x1f643e2882d02b6 0x117422c8303104e 0x79c20c81ec80cf 0x10663338dc082b7) (w 0x47b61d183530569 0x49e2948c4c12369 0x18842da449b8936 0x2e6c3a586aaa4f3))) (q (q (w 0x129401e52938932 0x499609a9264a52b 0x4a5e01b80f10909 0xd7410f810d1859) (w 0x2fa42a187a0a533 0x4140258ab12452 0x72c30888510046 0x33bc22c928d185a)) (q (w 0x4a643b5835d1762 0x171a025c3e90856 0x22dc16e88b51ade 0x198c4d0827b0da2) (w 0x27aa16ec4af02d2 0x3ddc0d085b50062 0xc611a862924ca 0x287a2e3c2171745)))) (q (q (q (w 0x3abc74d48b78652 0x158c2ae881f166a 0x397c7d4868d1c1e 0x1fdc54188591156) (w 0x27ae30087ef0fea 0x1db43c290df0dd9 0x18042b1855d10e6 0x116a376ca831182)) (q (w 0x22ac42d8fa90846 0x397c75786ed0d1a 0x45f2211c6011506 0x108c451868d1c1e) (w 0x38cc0a987c50f8e 0x27ac7748e131cc2 0x3302211c601045a 0x5b42e846ed8df2))) (q (q (w 0x13fc284863e8df3 0x27ae3278eea9183 0x2e8e75284bb0015 0x17c43048b1b0b69) (w 0x127c7e24b1b8b46 0x34e45ea90e49983 0x3a6e2a385cc9adf 0x2ea6accd59136d)) (q (w 0x66205dc5030c5a 0x8fc91f45038262 0x3bae54e86889d4b 0xb5a7e2c07b1bdd) (w 0x2a7448b50df8642 0x247437089a4922f 0x26e43b38d130762 0x26b468b89b11e72)))))) (q (q (q (q (q (w 0x24766ac89b71586 0x5124d2cac31359 0x5d463949ad800a 0x224c37b4175908e) (w 0x2b0c48e89af136e 0x24761098bca8def 0x1cb439582f921bd 0xd0c38e42f9878a)) (q (w 0x20f465949af8e46 0x26c63228c2e907b 0x2b22639c64f1ac9 0x1da46174ac98c02) (w 0x2fb65f686829a2f 0x464a6accd6908e5 0x375c81550df86c6 0x9e42484dd78466))) (q (q (w 0x40ae39c8e3102b2 0x21f621a843b10f9 0x23d24d7c9af0e59 0x5d63d088f902ea) (w 0x5748bad17514b5 0x17b4372517d8c9e 0x39922f6cd1b0ea2 0x2ab2372cd51195e)) (q (w 0x3d82556ce65195e 0x372c54b4caf8af2 0xdac07d4a978686 0x173c2f387509a37) (w 0x1d42078c0ed01e2 0x16dc2f0892101ea 0x1d742cb80f10b6a 0x1d7494140f18d46)))) (q (q (q (w 0x179e3788f8881eb 0x291434649219e2e 0x3c600380f0948b 0x35467a481d5099d) (w 0x1efa732c6571fb9 0x13327eec07100d6 0xe72941c3f32042 0x4a6e39c85912326)) (q (w 0x29ca5a6c6571699 0x10ac43e4a73951a 0x152c2a38a7290fb 0x4a762f88a9e951b) (w 0x3d1294fc7571fc1 0x1d1c3cb41238246 0x7063ad81c09e8b 0x3db2950cba30b99))) (q (q (w 0xd5c8864f6d8126 0x1c443398bd2a21b 0x32c62468cb0a547 0x1a0e329855d0d05) (w 0x4002952c75b1d99 0x12fc27950018996 0xd5c8ce44f38116 0x374e09c8dd2a33b)) (q (w 0x382953c64b1669 0x1212954c23d06ae 0x4a7c68486a101da 0xf3e32b83ce81db) (w 0x75a4d6c00d1359 0x13c3d841d78456 0x3b45a2404f8eea 0x398a684c5971f86))))) (q (q (q (q (w 0x1efc4398e638aba 0x469294fc14d02a6 0x1dac90c52ab8856 0x46c5df8c12a433) (w 0x228c57588ab0faa 0x1c09880ba977f 0x14bc25340bb846a 0xed449a4035806a)) (q (w 0x44493d452f9342 0x93e327824ea4f7 0xbb61e282ed0625 0xc4e494810d1295) (w 0x1bae3e788bf0dd5 0x1336266854f1e01 0x22fe0a681532389 0x41243a084bf24f9))) (q (q (w 0x146423d4f018ebe 0x1dfa23dc5ab0b52 0x10441c845a18b42 0x84c676441184da) (w 0x4494477f923a 0x46c625491d924e 0x3c5c3534ced98de 0x49f62c685eaa38b)) (q (w 0x26d45238c6f12a5 0x45104c6f9426 0x18844d652ad9426 0x4abe2cc85b70b66) (w 0x4ac609481390a0d 0x4ace242848309e9 0x1e3418185151669 0x3ea472f845d08b2)))) (q (q (q (w 0x489e1df92268607 0x1efa549c2431525 0x42526c5cdf71b16 0x24063778f891202) (w 0x43ba68cc75b1a31 0x43b4343868b0bea 0x4ad69408b34a1df 0x13a95bc4cf0ba1)) (q (w 0xb843c352b98c5e 0x3cba95dc3e708ae 0x237a95eca5b061a 0x306295fc6190c4a) (w 0x10ac1f4845715ae 0x574693839e88af 0x189c5a44ad78b1a 0x349e1d38b389693))) (q (q (w 0x37c294bc251252d 0x8c417d4df18596 0x46be31291ae85f7 0x492a960c62f18d5) (w 0x904931524b8286 0x49ce2ce9272a4c7 0x2a3237cc59f0df1 0x7146b14a8d8ce6)) (q (w 0x27a60e289e89ac7 0x36b2716c2531c59 0x4fc94a4dad8c5e 0xbe617682f8a52b) (w 0x1baa539c67314e5 0xfbc67646eb8dae 0x489e36b922699db 0x3fca467c6d9119d)))))))) (q (q (q (q (q (q (q (w 0x12ac5324ff384a6 0x2e163688b8494cb 0x32724dec47d1379 0x11f40b04c9d866a) (w 0xe261c4879a82c3 0xcb223ec51321ed 0x1b4494742c38586 0x144e80b8f5a865b)) (q (w 0x4a2a7adc10f24b5 0x82c58450f782b2 0xb0e16183329613 0xc0a199c47f2535) (w 0xc5406643039c86 0x26da06dc0e101b6 0x34f218ac935022a 0x122c2d291eb110a))) (q (q (w 0x3eea23fc3e31506 0x1bcc7d048858236 0x4a2e1208faaa4b7 0x30022f3c4950bcd) (w 0x300639386c70622 0x2ca2893c77b224d 0x4a3e120928b0bbe 0x483624587bf2419)) (q (w 0x2fc2463c3e7118d 0x3d647344bf18916 0x30e418886c6a537 0x1562188c7590e8a) (w 0x343452545598ae2 0x438c24a8978a587 0x2b324bcd29101ea 0x17643c44acd8eae)))) (q (q (q (w 0x2c5480552918eda 0x56490a4b159a72 0x3f74962c189030e 0x46662b19198a58f) (w 0x1ac3e392151c21 0x2afa708d2c500e2 0x12743554abf87de 0xf041df839aa58b)) (q (w 0x1d743518af0877f 0x1bbc6ef8d968783 0x1d6c33680ee95e3 0x10ac75f91aca593) (w 0x4b481d4ebf843e 0x9a41478c00a077 0x1a8c3ae86c504de 0x38fa147cf891f0e))) (q (q (w 0xe742e0853f0612 0x29dc53a8faf225a 0x12e2184c15d06ba 0x170430585f904f6) (w 0x16a40b5839d1f5e 0x1fb45758a7714ea 0xd740ae858d0fde 0x356c4ff416b822a)) (q (w 0x3ebc139827b0952 0x163453b8a75073a 0x434229fc15d06ba 0x2cac23d829b249e) (w 0x1bc29f88331102 0x4540b591a7030a 0x5742c689d31402 0x170214dc001140a))))) (q (q (q (q (w 0x11ee0ae8faf0972 0x12e603781130309 0x338a29fc66b13c1 0x278621889d39da2) (w 0x2eaa600c5812091 0x28525d5c5970c4a 0x47445d58ce39d46 0x20e25d5c6670cd6)) (q (w 0x2a3434d4d5b9dfa 0x1a5c292869a9c7f 0x3bf65e08a389da3 0x72a7d7c35d1859) (w 0x18a44aa88d9043e 0x261c3508d090296 0xeac4db8bab06ba 0x3ce4525842b0a5e))) (q (q (w 0x26843b383b1139e 0x14bc1d589b719c6 0x26843b383b1139e 0x48b41578bba91b3) (w 0x21146048d4d140a 0x1cfc5258a3915a6 0x28543af8f391782 0xeac4db83b1139e)) (q (w 0x1d9c29788d91446 0x26dc75189a10cf6 0x14bc1d883ab139e 0x46ca297c9a10ece) (w 0x3f9a46cc42900f6 0xb7451c495580f6 0x10ac29782971782 0x26860b4832c85bb)))) (q (q (q (w 0x26de1d982dd139d 0x36140b4843d1b05 0x2eae79c8a4b1446 0x281491681951735) (w 0x2eac3af8741142a 0x292c33d8a23136e 0x26de56187671e72 0x2812281c0930a05)) (q (w 0x288a5d5ca392142 0xb7616e8ce39586 0xb7616e8f391495 0x3c04683861923a1) (w 0x1d7c2c087411616 0x28143b383b7130e 0xa5c4db844d05ba 0x48440c349878a5e))) (q (q (w 0x13dc52f80650c8a 0x211425487f51812 0x9ec0ae839f15ae 0x292c51c8a230856) (w 0x3ce45e08ac30b02 0x28544db89350a5e 0xb745024987930e 0x428467142dd930e)) (q (w 0x261e29789b7126a 0xe741ae8fc90ded 0x14bc13d82dd139e 0xc545cd8a148def) (w 0xb4727431581fa 0x28549168b9b0932 0xe9c18a924f140a 0x1cfc3a086f70ece)))))) (q (q (q (q (q (w 0x29045618a230ebe 0x14bc14b867b13e2 0xb744e789b7126a 0x24d40aa8987140a) (w 0x3cfa16ecefd136e 0x38145d1431596fe 0x166430c8d068a5f 0x1fdc455824e8def)) (q (w 0x3ce4523424f8fda 0x57413d84d6930f 0x261e4c392c289af 0x3aca4dbcf7d0ebd) (w 0x45488049f1866a 0x34263fb8ee899c7 0x34ba6c1d04d148d 0xbc84c4d85866a))) (q (q (w 0x28fa6e9c13b1ba6 0x164462e4a3f8e72 0x38162d785a90b1e 0x35e2774c16f1e9d) (w 0x167c6de4efd874a 0x1ec52b4dbd82da 0x3c0609a81a094af 0x26e27a7c22d1c75)) (q (w 0x193c8bb49b991fe 0xf641b181ca9fcf 0x29d4674839aa133 0x12842dd4ce994ee) (w 0x43463228d8c8943 0x3e824dccf391371 0xd3c1a251778562 0x14c48bb8f3e868b)))) (q (q (q (w 0x26e44d251778a56 0x115e3078456934b 0x33ba4dcd17b104d 0x195c5fe51a78c1e) (w 0x2eea8d9c4310436 0x47463a58ef9005e 0x229a908c76b2365 0x229e11383e90c12)) (q (w 0x1cdc39c8ae71c11 0x16342d34ae7865a 0x2b6c603522d8c02 0x10ac57f4adb8ca2) (w 0x26964d289b4980f 0x26d63b586012365 0x9c27e3c6091f8d 0x1254470922523b6))) (q (q (w 0x4b1c43951db98b6 0x1a2a709ce1309fa 0x398c70952c38aba 0x4072963ce0f2332) (w 0x854963501d8262 0x4b2e02b8294a58f 0x3ed2966c07109cd 0x154c02d52cf8eb2)) (q (w 0x154e2868ba280b7 0x379c06f85290181 0x35f2060c2c70682 0xfec3ca40df8cde) (w 0xfee54b884a8683 0x15c43d982ed0e51 0x18ac758866f0e22 0x2a3c3778d970c36))))) (q (q (q (q (w 0x2692294c77512e6 0x19bc90d4d7d9dfa 0xf3608d83cc9dfb 0x269290dc6f10d59) (w 0x189c5984c7798ee 0x4a6a969c40725a3 0x16048ca529b8b02 0xf8457d8376a32b)) (q (w 0x3ac257dc11b06ba 0x269296ac61b0c56 0x19bc7584407880e 0x4bc74952d78cd2) (w 0x49cc93880109d27 0x4b663518f7ea4e3 0x8c0af81650241 0xd749468c2d0396))) (q (q (w 0x19cc70b41218852 0x128631284a09c2f 0x2692800c16f2001 0xd9486f497d92fa) (w 0x304c3988beea1bf 0x1a344518aeb07de 0x261c50a52db8c02 0x3f244d252dd9446)) (q (w 0x20cc53b8f549f93 0x4b8630085a8a5bf 0x1cb24b4c11512d1 0xd5c2c2847323ba) (w 0x11043909148a3bb 0x1abc35586f30e8a 0x8ac03a8ded0916 0x265c4b991dd1216)))) (q (q (q (w 0x48bc2d7422b9846 0x20fc53b8aeb18ea 0x20a46f988c5073a 0x286c13d90bd1046) (w 0x28943b58c4d0d46 0xf7412c825d0456 0x3eec595901307a6 0x265c50e8601022a)) (q (w 0x3aaa115c35d1846 0x242c39883570b0a 0x2d844768b670b52 0x8ac41c87d50fea) (w 0x308c3008c1f132e 0x2c3a115c115014e 0xe141248cd30e42 0x25cc5128b2d0e43))) (q (q (w 0x44b9898e961f 0x103466a894a9657 0x4b740008b0f1656 0x23fc504422b8456) (w 0x1c863a98720961f 0x24241ce8a792135 0x11cc506835704f6 0x2422595c15d1782)) (q (w 0xa7407e81e5016a 0x1fd40c189490346 0x8543289085197e 0x107c220912d108a) (w 0x308c4ca896f1656 0x481a0d1c15d06ba 0x25244848d690b0a 0x2d4c3fa8abf053a))))))) (q (q (q (q (q (q (w 0x9ec1ce883f108a 0x68c2338bc1141a 0x2c3c50b872125ba 0x28244ca835d02ba) (w 0x1d9c611822b12de 0x168c4738bba8347 0x2eec01b8e4e8457 0x1d0414ec4991736)) (q (w 0x68c390c75f0e7e 0x68e7e48c2306de 0x68a587cf0d24ed 0x240c4ff41a39586) (w 0x27ea595c1a31326 0x2b0c4fd4c1fa2fa 0x2cae5e08b2a98eb 0x4524823877b163d))) (q (q (w 0x1cac6a186f30882 0x1d4c4b58dc90e4a 0x1fd42dc8c74997f 0x251c0868abf1072) (w 0x33561ae896b1ad2 0x11cc1ab8b0f120d 0x2c7a587c99306ba 0x2d42bf81ed0c42)) (q (w 0x27e45ee894701fa 0x29fc6568abf0306 0x5543968b530fea 0x1bcc41f8845042a) (w 0x107c2308441226e 0x1c4c3888cd5161e 0x2f044ff827b197e 0x264c1ae896b16c6)))) (q (q (q (w 0x68c7d98b2b140e 0x1d5c60f4b0f9f92 0x11d43b08a07083e 0x2c3c1d8835316c6) (w 0x2d644a34b0f8346 0x1d5c1e9840d13f6 0xec41a9876108ee 0x1cb42a58b1e9657)) (q (w 0x1bbc30f86310e4a 0xa6c4fc9159152e 0xa6e63a899312d6 0x68c5878a051656) (w 0x2b0c4cb41a39f92 0x2cae5618a08961f 0x2d668098b9120e9 0x393c245825d16b9))) (q (q (w 0x208c8d18019023a 0x42f461f843516b2 0x193c2c6860117ae 0x24a496e827b0ed6) (w 0x1d5c688892d1cde 0x1d7c5e08f390e7e 0x29c1b7844d0ece 0x168c1ae891b125e)) (q (w 0x3ecc0d18c231f92 0x10d639089268033 0x308c7e4836f0032 0x667d981a3124a) (w 0x16b43c583710541 0x210c5758a831032 0xc9c032848b107e 0x363c27b84ef21ca))))) (q (q (q (q (w 0x1bc483585550a9e 0x1cfc13d8b8b0dce 0x1dac5e0875f125a 0x249c48e858d05ba) (w 0x177c2f8891b06de 0x24a47d585810d3a 0x16b61b787208347 0x2f048358531135d)) (q (w 0x177c3ce81a31ea6 0x16b47d585810d3a 0x24ac4928ea91846 0x112402c8f3e8347) (w 0x24f22d6c58116fe 0x2cb450b89a31486 0x29c3af8f3921fe 0x3ce450347219846))) (q (q (w 0x1c8639081a29237 0x1d7c79c873f0455 0x64390822b9236 0x4122390cfb31f92) (w 0x3eac2c08bc10b5a 0x2d6608a8d649237 0x201c1088ecf07a1 0x2114484873d0e86)) (q (w 0xd5c2338f090ebe 0x1cac21e8f5508c2 0x2d644b78a110aaa 0x177c2f886450ece) (w 0x5747d585810d3a 0x356c55f44619236 0x24244a4810d043a 0x1cb4032835716b2)))) (q (q (q (w 0x14ac29882dd1e7e 0x11846bd86250c5a 0x3eac322835d02ba 0x11862c0869d0be2) (w 0x13fc2988bc1135d 0x5fa233c5810d3a 0x211448587f50422 0x5547aa835700ca)) (q (w 0x282439584f7022a 0x3ac448d85550a9e 0x177c3ce846108ce 0x2b0c7d585810d3a) (w 0xa7449e8a0a88c3 0xdbc3af873f0e82 0x289a233c9991452 0x2b0c50c84671782))) (q (q (w 0x68c6118461014e 0x1c847d98fc90032 0x31d447f87208033 0x195c70a40198032) (w 0x11867708f548347 0x2f740868c83157d 0x81c11d8243128e 0x410455f446786ba)) (q (w 0x554390c35d021a 0x24f684d8c749237 0x29dc5e08d1f13fd 0x8dc483893d0fda) (w 0xd74103891b128e 0x308c4c9846713fa 0xa6a233cfb30032 0xa6e2338a051846)))))) (q (q (q (q (q (w 0x34444c784690ec1 0x332a233c36f038a 0x45430089078b1a 0x1b9c91d491b840e) (w 0x286411d8fa11296 0xd743b5827b188a 0x1d5c5048b2d1436 0x20840b547558eaa)) (q (w 0x4542c681830fde 0x5ae0ab836f040e 0x4341f7843d1a59 0x282c50b823b1292) (w 0x23fc50b416b82d6 0x1d540b5891b1043 0x32344d1416b8ea6 0xa7496e816b132a))) (q (q (w 0x1cfc3a087570ea6 0xdbc103846b0ebe 0x6414d84670ece 0x5ae6b688ce8033) (w 0xa6e1038c8d1411 0x6214ec64f1591 0x13429e40199846 0x2ff41f683dd061a)) (q (w 0x2b747b28109023a 0xa74619876b13d6 0xa76300858d0c9e 0x10d47d980190599) (w 0x644928c2306de 0x2b0c49442cd9f66 0x3f247d98019059a 0xb368f78f0a8033)))) (q (q (q (w 0x1dec3388b81167d 0x10d61ee8fba861b 0x119e7aa8bd514b9 0x3702235c51b10c5) (w 0x2c8a3aac75b0ce2 0x12fc27748638c4a 0x24f653a90ac9237 0x3a7a4c9cfb91a69)) (q (w 0x7441e849958eaa 0x26662608f2083a3 0x1a72376c34d0dd9 0x3d82508c69b0bbe) (w 0x6e40f24ac986a6 0xb2c05c81b98812 0x2b7677389a48173 0x24d2591c64b09f9))) (q (q (w 0x18244a44b599b06 0x1dac9014b5d8c02 0x2e061ea90e896ff 0x2e2e5c491f11b89) (w 0x31f22d0c5a10029 0x454608447f88fe 0x128e251800a97ab 0x28625eec2dd145d)) (q (w 0xf8c58a4c1f8002 0x282458a8a169867 0x42a46c54c45924e 0x32fe2be869c9907) (w 0x20a266ac62f0f35 0x44a54d1f87ce 0x2bdc5e64d5b9292 0x8547194af78cae))))) (q (q (q (q (w 0x35ee1129218979b 0x30625f5cbeb1119 0x160418a4dc19722 0x17c43738958862b) (w 0x214c4768c191e96 0x1dac2c08b530faa 0x84c77d495987c6 0x372632b8a569b8b)) (q (w 0x1b22737c55b1a01 0x612755c70d098e 0x29d43fa847b22ae 0x20e430585f914ee) (w 0x4545378c631066 0x261c1f1858d02ba 0x17e4184447b8002 0x2ab43f6825b0c16))) (q (q (w 0x1634053914319ae 0x4540ae8001130e 0x460889868613 0x79631c81e4955b) (w 0xe4231ccaf3258d 0x121a608c369025e 0x3b3e0cc901d0102 0x287a168c64705a1)) (q (w 0xf8c7dd4a1f9d5e 0x2a0c42c8e5c9dc3 0x39761f387ef0fea 0x2fb2773c4212131) (w 0x4825f6c5f50eda 0x72a77dc3e30436 0x12c48794f0d840e 0x2ae46ba865b0cc2)))) (q (q (q (w 0x12c61ae80a72196 0x5a455cc4290395 0xf8c23f88369aeb 0x5941d4447f8c02) (w 0x1f54412837506f2 0xea61ae80a7108e 0x319a60fcc1f1415 0xe7a820c871057e)) (q (w 0x41ae053839b21be 0x3efa38bc7171fed 0x12c441f860b091a 0xa62258c58d13b2) (w 0x150c820429986ba 0x2fa43d085d90a3e 0x23e460c8e3d1e96 0x29c3b5829911da))) (q (q (w 0x264c4d24e3d87c6 0x29c1f6915a9327 0x10f41078bfc9e97 0x475c6a74bfd8cae) (w 0x4747a54fbf9aa6 0x24f44404f4b8212 0x166493c493d955a 0x1e0c2158e3c955b)) (q (w 0x3ed41bf87989c7b 0xdfe3bb861f0b32 0x34ba57bc21b15ed 0x89c5af4fb59d5e) (w 0x3fde31a894a96bf 0x372820d1191e41 0x41b48f343238646 0x418a2bbc5770ada)))))))))) (q (q (q (q (q (w 0x5748b050638016 0x21dc456889b08a2 0x252a836c4a9090a 0x1fb283ac9c307d2) (w 0x32443f6508599d2 0x32fe11c8cbea133 0x1b92699c1551a65 0x432465646e5821e)) (q (w 0x38c4730853ca137 0x1fdc7418b891c0e 0x10ac053885b108e 0x43261098cac9cc3) (w 0x2bac53b8ccf0b4d 0x418a667c7ef0fda 0x3f9c50450638022 0x437e2148e1aa197))) (q (q (w 0x439608181132139 0x209c1f88427116d 0x3b1434343f1909a 0x22de1f09298909b) (w 0x303a762c3d51859 0x29e48a14285850a 0x1682874c1551eaa 0x1b6c6f4436b86d6)) (q (w 0x45423d858d0dba 0x644df447b86ba 0x20e43fa90428b43 0x4047ee46db957e) (w 0xf4c8404de9830e 0x42062148a52a087 0x3eea88cc22d02aa 0x61a5c8c7871722)))) (q (q (q (w 0x7dc3e151499fba 0x97407b89bd0b2a 0x29c411923919ae 0xe7413a912d14ea) (w 0x3de1ae815d14ee 0x7de08687e7157d 0x165608683ef1721 0x3de1ae901301ed)) (q (w 0x11ec1ce86b50105 0x32d44198a7711a6 0x5741ae83e314de 0x20e2c68001130e) (w 0xdda23dc3ab1349 0xd740258c190386 0x2b944d241c387d2 0xddc69189368d6b))) (q (q (w 0x408a3e1c35d14de 0x1f0e79c87c315d2 0xd442d6868f151d 0x2b0c3af873d0e7e) (w 0x27021a8c7671782 0x1dac61e47e7988a 0x247c65a89c291a7 0x1f0e3e18936937b)) (q (w 0xf4c3f389bd11a6 0x480415b83d1064e 0xb7468986e70d4a 0x2b0c57289a506a2) (w 0x3c3af87430e7a 0x2c5c03084a91e7e 0x6479c84470116 0xf448b3872c87a3))))) (q (q (q (w 0x16043b380110bd2 0x3cfc24a875f0e7e 0x344c3e143d18116 0xb7457289a507c6) (w 0x1e7a3e1cf3906a2 0x31143e1876b2412 0x2694689864507c6 0x3ce41a882dd15ca)) (q (w 0x44044e043519586 0x3f41a8891f1386 0x542f4817301f6 0x1b9c29682cf0906) (w 0x363c7d086ff0e3a 0x2c5c2778f210562 0x3ce45e083d10892 0x160400c8d130c8a))) (w 0x1d0c3a08ac30ece 0x1738ebe 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,16711688264),(15,56497869158019043824780075127055523860),(20,128450877253388956818538501),(21,515044718053547161499015979150),(24,68009936495049693761577108),(26,116561655931021),(30,59243416400319521383055493),(33,127007486189734),(35,10551960982613844508679),(37,38388006936200201871032349),(39,9408979023552426246306),(40,129659876868988179732037639),(45,126457260597391),(51,239478005721006349672821270983615739864671376789094404),(63,1927609368179474524),(65,51080325995032463200919577),(66,110514207334535),(71,8301940153461960220805),(83,67),(92,58337054090517623159799941),(93,1013422626637553797),(96,3914977999496187675971710406951044),(98,47522051017481406482645613344060481540),(109,62871743399174749788635270),(111,140202833731744),(114,25388475337674377253666820),(115,423374100778622995),(117,99135754568056224505733137),(118,75263823593770421912248452),(119,1108007568553951367),(120,8523382168584002486419),(121,6936696433976968110220),(122,15503909071),(123,68627642574071256218776735125933989913),(124,4685936917165254262831),(131,1062268010808539364670174339093),(140,1139537711398584407),(143,15717068780757343856017412),(144,309510399661903950636539674648),(145,108210298305266003730644999),(163,628950012817067022547109953668),(164,1139534415212847257),(168,3468379716618840866835),(173,5111711971772587458231506138464396),(176,14648255077280830267396),(179,2515281262251981731506388558430236),(181,2576140869556192473976843096408108),(185,5050877131732381147541435014774816),(186,38387896273771601955635238),(201,1040449724912705683),(209,38386973855492675073212436),(216,62871706577752443885592712),(219,1950128462002274342),(220,477901076598062978133166014604),(222,29319919505389520752607257),(224,9408979006508989161634),(225,940927521831035338323912990749),(226,2072739),(229,2398355985747843219478),(232,619027450555939875047811031189),(234,1108007568822427783),(235,10330613570575056158737),(236,38387195238940657773453353),(242,41875225674209645930340890209701494924),(245,71636972226331059244212378),(249,2576128492271751832375075084115988),(251,37780887443024900887068680),(258,47525620721578902731620965680362438670),(277,136903492878408),(292,9408979023550479835298),(293,123709823770784),(294,572010483352567861),(295,10367642179909597126688),(299,1679523),(303,93098061391700600899706884),(304,1315079681783144452),(307,999917328669024391),(312,810742502202318980),(322,421971238626584757636342773433308958490630),(327,8781713155605829157045),(328,126455515512999),(329,126455112851590),(330,126455515504774),(332,15975173135897138208809),(333,64685353494019278463475737),(334,2576175536713696768907899732140064),(335,9408979004859318968482),(353,17614096561584327188257083269163991089),(354,10330469431197724491796),(358,38388006895661207014055961),(360,1540284404982276118),(361,4612122914324849532953),(363,102266259734690),(366,138555177050236),(369,5152358504997523792227912499404993),(373,139653413183653),(374,105016045478050),(375,76473081297118850762317849),(380,114362028630178),(381,8117414155484079988869),(385,517282369375186869726752533728843304239136),(388,32039744336102602649706521),(390,5172559208745083154613084496306308),(392,77078282337941328869294242),(393,7895909108658213396501),(394,1013420430432927880),(401,72240992360238508785410188),(406,3800421132487279058966),(408,1819512527936544812),(409,6287809446113082419602002656018436),(416,76473782525626025237815458),(418,102266460979345),(428,2109610781212689651809977171755033),(432,89462466222551896017911816),(437,9076816011044274528403),(438,38388006895682650913644604),(441,1866130252360779871084523250941964),(447,626472017524212373508851146917),(450,9408979025199747293346),(452,76473265944737116312862901),(458,15237560097920201842711),(459,1148557008704118946),(464,123709823754400),(468,8782597827190822239202303862407186),(477,4685909891719199367190),(479,170428396429334),(480,127008023060646),(483,1139528917520589001),(485,1139528917520195737),(486,1387177410411536413),(487,1585336894333091865),(504,549949476214243550384686752250905562939417),(505,17114652870),(506,307041168527758110209454997532),(509,1139534414273323170),(515,139101174472756),(517,139102986444973),(520,1139510223473844372),(523,7084410015749225414812),(524,1108009218089869462),(529,2535563673064374704558034179661849),(534,1148557009710866622),(538,1387177408666705940),(544,1148524020670759074),(546,1139531664151920802),(547,17047224511),(548,1035950524204638342),(551,1139548159779242141),(552,15503483006),(555,4686035991409254072349),(560,572025878662783001),(563,572025878461456409),(565,490931946432856068),(572,80273342496835),(573,136901614182452),(574,2515281262251981731508037960089628),(575,15385147560759206092853),(576,1144051205892194328),(577,887298196832829572),(578,896305396087570564),(579,950348591616016516),(580,124804368744580),(584,154484739457046),(585,38387453493361538668937248),(589,959382182840967301),(592,1013427027905249413),(593,119860593467525),(595,954875284611965060),(600,309517049565681171328236224565),(604,10330559509787341668357),(614,631424986976031819071848169606),(615,1035941177416278150),(616,1035945575865442438),(619,2150190459932442673652468245798932),(620,129757472956561),(624,123709958095049),(629,1062960026334036105),(632,7674750867053080682641),(633,7859249837935705792647),(638,15053020595190753755202),(640,923326993851793540),(641,7416311779893550694533),(642,1148544912331382946),(643,932334193106534532),(645,986377388634980484),(646,119860593524899),(649,4990042279903893536822650238845076),(656,126034501605920164077404172),(660,1148557008301637718),(663,4564091872093458728512109260570781),(668,8701468188776658409987367395074069),(670,262463237744553761983627837444),(671,123709823836367),(681,8043748803320638677191),(684,8781663611061588770958),(692,262470492148165809933201719312),(699,68010121084113462272213138),(713,1540300897656692758),(714,4612235516959112011801),(720,136902620020800),(726,69521536667094724982136992),(732,10330613578271906013204),(735,8376949633909195151592244694401028),(737,69824827531317),(739,1441187619047546897),(742,122060220711062),(745,1013428127551529110),(750,1531276106215890964),(754,76775866352537745550262422),(755,15503827145),(757,4612068869479248314397),(758,76776087812551869449257115),(759,170434436251698),(777,2150173130585465956269840052797468),(778,136902083592256),(795,139104999809181),(796,1062237182425375939430101565465),(798,1135030266232471708),(801,12986944728737324933137),(812,65803925514002631188525785215066701853),(826,572010484829003829),(833,12987079838376689000521),(848,1121518367436087446),(858,16711491636),(861,886471457437845056170932953120),(864,13208364209916567142441),(865,255044967753962747923567861785),(868,130857387475110),(869,127007083225174),(870,8265145769249046364316),(871,8781690632659889864870),(877,37780887443026550422970388),(879,26296534932603932594405401),(880,4685936918815998222361),(881,20771337592410081520240230993746149422),(882,37782141979272090424156185),(885,558506281070346284),(886,112713432309933),(891,123709756711113),(892,1108003719121936531),(899,1648378493358686254),(900,1765480330611507246),(907,1148544913673674942),(908,9408979015305954599074),(909,1148541613930717359),(910,1144045712428351662),(912,4611924726801770946582),(925,113812943962248),(938,140202431144086),(945,1396185707835703318),(959,4685765755087962161160),(960,126456656355462),(985,140203706269886),(986,963869838073323654),(988,124809201172684),(989,1751936540138848260),(990,1769950938648330244),(991,1787965337157812228),(992,68308921043734713537437716),(994,1823994134176776196),(995,1842008532686258180),(996,7748447747163028619411),(997,15385147558008749203476),(998,188574768013409),(999,1751958533056086060),(1000,11363433067675876753413),(1001,37782326446705681499455508),(1002,3547445),(1003,227052506890265),(1004,1769972931565568044),(1005,140203236540614),(1009,3481873),(1010,1013430875927584921),(1012,139103322153120),(1013,12987079838376621506589),(1016,3449113),(1018,3514649),(1019,3547417),(1021,3350811),(1022,3416349),(1024,3514653),(1025,3547421),(1026,3383583),(1027,3514655),(1028,3547423),(1030,3252517),(1032,14905541226988472623148),(1035,13023869716791220813832),(1036,3481897),(1038,3547433),(1039,14942340130748496445506),(1040,139652204519508),(1041,1783483730447679532),(1042,1396185707835727894),(1043,1819512527466643500),(1044,1842030525603495980),(1050,169878909001766),(1051,4612100396326377136148),(1053,421967749342159461738097653846165642330116),(1054,163285999861785),(1056,69952773394358380187920401386791182358),(1059,3547447),(1060,1139547607807819828),(1061,139103322054832),(1062,38387453493361539474243616),(1063,80273342496875),(1069,3547457),(1070,3468379734762661847065),(1071,11843246591219194896409),(1072,119688268305299409180672066),(1073,1013427027905683604),(1074,3318109),(1075,9408708771837098868896),(1076,227806659853984634505198206984),(1077,3449161),(1078,3481929),(1079,900800198816596040),(1080,274854729019115366590001463342),(1081,14610298737421724516418),(1082,954843394345042004),(1083,864771401797632064),(1084,1134987379439861884),(1085,1143994578694602878),(1086,38387305766268417840873500),(1089,1117003218775326857),(1090,1387155418501259293),(1091,1116994422614433833),(1093,38388006895679902000398401),(1095,124259109470341),(1096,572013783364026409),(1097,139104932864213),(1099,140204511649982),(1100,16980148388),(1101,963850593599782998),(1103,1035908187637710950),(1106,257520848090832965900827885576),(1107,4612122911576070422557),(1108,684627416702812184),(1110,1008886589873487968),(1111,13245230641827243393032),(1113,1139534415078768788),(1114,3481959),(1115,292768064196550681),(1119,262463238002884740209696759812),(1120,1135030266232430748),(1123,11806479192864682352657),(1125,12886237208),(1127,4095636594410358423596),(1128,657604719426961424),(1130,391848905266298909),(1131,1040455222470844551),(1132,3468379739161513762841),(1133,123709353959560),(1134,123709822853153),(1135,136354073264332),(1136,123708548259973),(1138,4611978786491584528416),(1139,139649050722388),(1143,1860056471401144358),(1144,1139547060267884750),(1150,702640713217089569),(1151,1040471),(1152,1139537714150539464),(1153,4686036001307006148633),(1154,69827377684533),(1155,3394592769461530599444),(1163,63171059984759941666963478),(1165,936862535437025415),(1166,1139528367697231896),(1168,1040451374985887949),(1169,1148557008704381135),(1176,2535563670948496279326200072478766),(1180,28412966809682178847457300),(1181,15973753037),(1182,53332153114644),(1183,69824827506726),(1185,7563957791726800871560),(1186,507587455961990950708201242668),(1194,4685864848026344169497),(1196,93397821505356625523253301),(1197,1945624866401779772),(1198,1139516819536814132),(1199,4686035998006323879974),(1201,1176501089039917271056484411686916),(1202,1933475),(1203,136905708019893),(1204,4612122914324513988633),(1206,76774168810668620150808601),(1208,954875284611965093),(1210,139103322087600),(1211,3837386685926659637273),(1212,127008694264009),(1214,77078282130749906077515828),(1215,828761848245551251),(1216,623989487689469876100127727749),(1218,1148557008100319295),(1219,138546787311701),(1220,123709957546129),(1222,1148557006153883817),(1223,1139521219596877986),(1224,9408979024647776108616),(1225,64987621964039613358063668),(1226,5172638438418754747518206948327572),(1228,1040449725382860933),(1229,129756332417199),(1230,238050777505840),(1232,463918595274326057),(1234,1474612),(1235,76472860107360295179419800),(1236,959367887847760019),(1237,67405731970289092424966277),(1238,810733705035423879),(1239,9372008965414309183681),(1240,67402226679026490905428000),(1241,314465182133603519358027694100),(1242,572025878663045185),(1243,16711712932),(1244,2150145887743171632728846970822662),(1245,136354475008087),(1253,130855843930257),(1257,38387896201692564689485856),(1258,423386198090915860),(1259,16980590653),(1260,170430141308981),(1262,810733703222796349),(1263,140201625723056),(1264,4686022485558174384160),(1265,15839387824),(1266,140202833838287),(1267,118211795869897),(1268,139105066934441),(1269,38388006895682650913603616),(1271,136349240836228),(1272,257511175503508768520681955336),(1273,15237379929192538488851),(1274,124258304303237),(1275,1117016417478754461),(1288,123709756670112),(1295,8194885793540530675556662273974297),(1301,1711436585126027349),(1306,10330568534581466963993),(1311,1396172514904227881),(1314,29319845686869884097708052),(1318,131406069620886),(1319,175926223011869),(1320,626473226892776360596723966005),(1321,4611978786491584479254),(1322,2892057),(1323,240188780772654411993527296020),(1324,55617266207344130883035289),(1325,1720444885033271358),(1326,210015244755038),(1327,1540282755446382614),(1328,114860497212369227316109380),(1329,115465033918153988346748953),(1330,3579060206902842753046),(1331,28412966809682178847457288),(1332,436896997308571656),(1333,1540284404713701401),(1334,11363577188362316300313),(1335,1387155418501259289),(1336,869294245831483545),(1337,1148548761293283526),(1338,3383639),(1339,3383607),(1340,2547993),(1341,154485544861718),(1342,2287634973514098982932),(1343,3136225744846726570006),(1344,210015244755041),(1345,3416445),(1346,14056855885013754445856),(1347,463918595878305799),(1348,47522051017484428944849675546773340177),(1349,1720513054888411201),(1350,140202162659535),(1351,16980590812),(1352,16980336853),(1353,1013428127551463569),(1354,140202632405182),(1355,139101174374562),(1356,124259579633797),(1357,74960189938588396257722502),(1358,1589840493758890006),(1359,53332488675393),(1360,9150274186628532019249),(1361,19647332235236435579535368),(1362,138003474981012),(1363,1139540462862508180),(1364,170430141284405),(1365,140204713017564),(1366,120410818715796),(1367,1148539965200285846),(1368,3383679),(1369,3137917),(1370,4686035995259021279292),(1371,138003609215111),(1372,292766964483620886),(1373,314474552489432276285918773270),(1374,959382182841196677),(1375,11363757328498918924313),(1376,255041944922882352690147565590),(1377,2040023),(1378,101715093749800),(1379,391848905736101913),(1380,114362968187049),(1381,130306355986516),(1382,136903627546793),(1383,139104798736604),(1384,140204712886460),(1385,11437553330685716373529),(1386,117112082899092),(1387,3210116313280856506393),(1388,1148557007965921461),(1389,3579082729298825060374),(1390,9335178503470135394356),(1391,1724931989905735712),(1392,66498779238544706290983045),(1393,3449141),(1394,16711590057),(1395,31435871731112847163596822),(1396,2548021),(1397,3416405),(1398,29319919527918515347783700),(1399,16980394180),(1400,139101375791268),(1401,3514721),(1402,1589806406750928928),(1403,572010484359241776),(1404,4685765761686911189012),(1405,25692072022792769380810781),(1406,15827743316089871400992),(1407,11806353092076257116189),(1408,101709120864280),(1409,3449173),(1410,115465033918161135642271766),(1411,1927609368179343420),(1412,47189744013587044282383003896950980625),(1413,1013427028241260745),(1414,101715093651496),(1415,136900472651816),(1416,999917328266346631),(1417,1139531666299625660),(1418,4686035992508765798425),(1419,123708548628616),(1420,2629943),(1421,64383048216109430539526196),(1422,1112492474403037332),(1423,981897982156275784),(1424,7822288786995836600404),(1425,123314344747337198137344066),(1426,83573018345605),(1427,227053312294950),(1428,123709823721632),(1429,136903425441876),(1430,136905774579798),(1431,1116976830227316788),(1432,16980345020),(1433,139104060145843),(1434,262470492037476332793191841836),(1435,68010231719514967267852372),(1436,16711868600),(1437,846777897163399315),(1438,4685896368825353682976),(1439,7933005284632488460420),(1440,13023815693936053395461),(1441,1135044007644086396),(1442,120960709206164),(1443,1139534415213011092),(1444,1139534415615606868),(1445,3991977687542609296293890848450006720660520964),(1446,4686035998008136040480),(1447,1139527817807241364),(1448,7121289991448763343008),(1449,3416373),(1450,140201692881072),(1451,139101979771037),(1452,138550612819992),(1453,4612068869480053645341),(1454,954848891298914397),(1455,29319587432472646057697300),(1456,3514709),(1457,17114800312),(1458,9297843613625530097688),(1459,10330613552982870097937),(1460,2150158272886700134584116373004294),(1461,1013428127148482695),(1462,4685909895569302102041),(1463,3383655),(1464,1720444883154198590),(1465,16980492496),(1466,1139534415682732237),(1467,18135842811238431282331656),(1468,15384967400829514850324),(1469,1148557008301629628),(1470,702645111263600673),(1471,4686036004053637832729),(1472,11363577191111498047513),(1473,139104798605500),(1474,10920936402532599889945),(1475,76473265994265715688210594),(1476,11806488200064071442464),(1477,1000352270494106844472881258528),(1478,9334921797191997825177),(1479,572025878662881333),(1480,4612235516959581970452),(1481,37783433305389451108917273),(1482,1391681012522254396),(1483,14020097521897922011165),(1484,959379434061930644),(1485,117112082866324),(1486,1396185710385864745),(1487,7416311777694326096017),(1488,139101979811997),(1489,8043748802220925706402),(1490,3121463),(1491,38388006873149807557754918),(1492,15168315597),(1493,76170813038783645434060825),(1494,1396185707835703334),(1495,1855518784765788192),(1496,4685765761686709780512),(1497,38388006873149807692054560),(1498,6789122481387425824901),(1499,2629929),(1500,1139547610023633084),(1501,124259109773476),(1502,112713432334472),(1503,13023838211936069525533),(1504,2040039),(1505,139102516822221),(1506,1585320401457348673),(1507,127007888842916),(1508,1724930340168548422),(1509,1441221704109391904),(1510,10330613570576129925142),(1511,257520848017045989606123896840),(1512,257520848090832965900962103304),(1513,1148557009174118615),(1514,102763306790158905553362969),(1515,4686022485557972975654),(1516,16980148387),(1517,4686036011752367030332),(1518,138555176222816),(1519,32039670540121858879045636),(1520,6973441285742551375964),(1521,95668719894569),(1522,1139514621721690274),(1523,3449129),(1524,1720444885033271361),(1525,1544803399852851260),(1526,4612122919274396909628),(1527,37783433305410893599178784),(1528,936859236699774985),(1529,169328817643556),(1530,1878069772278399036),(1531,28412966877232324765974536),(1532,170428463489062),(1533,1139514621251829917),(1534,572024229395660829),(1535,572024229395562561),(1536,123709353959622),(1537,175928370536496),(1538,572025878663102544),(1539,11806488217657465602077),(1540,3514711),(1541,8302034753246746378385),(1542,9335178518313542369437),(1543,1396185707835727910),(1544,959370086870974611),(1545,12544222866021097578525),(1546,7416311777694326096007),(1547,114856734306271119425634364),(1548,1711437685778513980),(1549,572025878662758438),(1550,37782916796576829731733536),(1551,1139533865390080096),(1552,29319919527907518889558048),(1553,16711688361),(1554,9334881263145278742681),(1555,869291495843684413),(1556,4612235510912603635741),(1557,19647332235247982129479712),(1558,19647332235247982129446932),(1559,37783433305411993916112928),(1560,15973613741),(1561,4686035992508765741081),(1562,423386198426787893),(1563,609136020754357694537387278470),(1564,1148555905367113890),(1565,37783433354935644885319712),(1567,3468379744108309430294),(1568,3468379737511440990233),(1569,130855776870576),(1571,10330505479785952755729),(1572,1139531664957227170),(1573,4612068857384486019092),(1574,68310359903299754909147156),(1575,1531291499445788692),(1576,114860497212360430753120276),(1577,869298094524981415),(1578,869298093920936096),(1579,15973351505),(1580,1585336894333091872),(1581,13758963876),(1582,262470492295739760873408970758),(1583,562985691106295840),(1584,9076816018191838306482),(1585,4612100396326712680473),(1586,15385147574503101579341),(1587,32947139699609123953328172),(1588,1531305793096949828),(1589,1013431976714281105),(1590,1711498158918287452),(1591,9298276022417515315250),(1592,1148557009710989502),(1593,38386973855493776128262164),(1594,136902620135496),(1595,869298643609600052),(1596,1148554259522642124),(1597,1711436584052219964),(1598,15385147558010427047996),(1599,16980394148),(1600,26296350424617603303677960),(1601,65969876568185734030741041998471602201),(1602,15384967400829044949012),(1603,391847256468660244),(1604,1391682108208332838),(1605,11363577184513824161817),(1606,572003885477265433),(1607,257515709381291294091886379016),(1608,1860056471401144342),(1609,12581147889260707692582),(1610,572010484694687769),(1611,122608030015634),(1612,1878051627853185044),(1613,1139548159443697837),(1614,2398355975300804952081),(1615,1265564827779727392),(1616,29319845686869884097691656),(1617,228702579736598),(1618,1396172513494769689),(1619,10330505479785952739345),(1620,864776896871931929),(1621,1720444882952634419),(1622,2287567419519688425480),(1623,13758963888),(1624,12544222866021097775177),(1625,170432825442329),(1626,3210116313280722411545),(1627,257506036793998641153001570312),(1628,3210116313278843133972),(1629,12987070831177568067609),(1630,31435871731111196553953302),(1631,1013430876196020369),(1632,123709353992340),(1633,27808430166941764950343700),(1634,227806659927586938473215590408),(1635,170427658059801),(1636,381133865048005235161358487813151174836228),(1637,27808503967456346931142676),(1638,1396172513696096278),(1639,84931724715300321275420710),(1640,10921215611965601529864),(1641,1148557009711120574),(1642,1139540463197847709),(1644,8215069157966257656968425051930630),(1645,1396172512890789910),(1646,117112081981461),(1647,6653175107998081659942345816719368),(1648,4685855836428237512726),(1649,3468379745757778149401),(1650,139652338819167),(1651,572025878327517244),(1652,1860034479557951510),(1653,1071971073745354917),(1654,68725181423645),(1655,4686035995257544867872),(1656,153933775577096),(1657,175926222913568),(1658,140202632265903),(1659,10330415389651463372805),(1660,170428664692761),(1661,62870636653085369849487502),(1662,1711436584052031539),(1663,15790975927630359339028),(1664,29319919505397767626555414),(1665,120960574529669),(1666,117111948648584),(1667,120960574963913),(1668,130880867070920388507861017),(1669,7416419867934143488133),(1670,8523538517),(1671,170428664815654),(1672,139104798277800),(1673,16711491737),(1674,572025878662783005),(1675,75864707303737255176667168),(1676,1148541614467752086),(1677,7748474768760792842387),(1678,12986944728738600427593),(1679,123617277219031559224901678),(1680,563003285574426689),(1682,11806353092076122742801),(1683,136903627645109),(1684,995412629462950021),(1685,828761849185075333),(1686,3210012724991264759828),(1687,2398355979149968146454),(1688,154487222706229),(1689,153935990169608),(1690,118211795779732),(1691,11806479192864883712025),(1692,1720444885033214017),(1693,563017029335293981),(1694,15385147558008749203492),(1695,436896998315434009),(1696,8264843959344669401113),(1697,15973589168),(1698,292754868647698440),(1699,571992889354297352),(1700,1337586683192967176),(1701,89464347903039054343880729),(1702,12618144960200697258009),(1703,58337681387915715420618897),(1704,631423777459952433327421112520),(1705,77076142290422957662797969),(1706,1139511872942645421),(1707,12544348966810663755796),(1708,58337681351883070110957725),(1709,1139528367697264668),(1710,1040455223410835663),(1711,1108009218089869510),(1712,631407757753825344061393076372),(1713,139102113833117),(1714,3468402264857574031380),(1715,900799093062967305),(1716,869298643609600157),(1717,68009198625294443101831325),(1718,314470321470415540720478142508),(1719,572025877991792678),(1720,828754151395762311),(1721,3800443658184346378260),(1722,391848905736077344),(1723,1013427027905683616),(1724,9408708773487171616928),(1725,38388006895683748143276049),(1726,9408708761391134351412),(1727,123709488226464),(1728,1013430327111319709),(1729,138550613057660),(1730,19647332149671341664157713),(1731,990910129817165977),(1732,138003139313814),(1733,8052809885368284702762095335383058),(1734,3468379737510031597576),(1735,130856984846512),(1736,391859901187923993),(1737,846777897163235461),(1738,1121512868871053481),(1739,16980590780),(1740,1035945576267300947),(1741,841874186793285181288087199826),(1742,609136323133138821465012076679),(1743,76471679362599595298521236),(1744,959382182505652377),(1745,1022420481855627428),(1746,1022418282630906004),(1747,968391031027835033),(1748,9408965512751396298927),(1749,140204444229813),(1750,9335065917328412917917),(1751,1148541614467629206),(1752,127008023036070),(1753,9372062935482716618805),(1754,31133049957880832490545174),(1755,1139540462795194525),(1756,120960709206217),(1757,38387453479834795660148768),(1758,1148541614467260563),(1759,14362534021),(1760,1391682112235208764),(1761,8301827554674377588872),(1762,38386863053417298377515028),(1763,981897982156251268),(1764,314466089824141939459355779092),(1765,1139516821281816738),(1766,16980386011),(1767,1135011022027219100),(1768,135255434059974),(1769,7859141737247776252037),(1770,1720444885033402430),(1771,77076142272404161106780313),(1772,9408947485158747242658),(1773,38387195238940657974779945),(1774,139102516814029),(1775,138004548583588),(1776,129756667912356),(1777,170430141308966),(1778,11843278096073809510436),(1779,7047444454062500708488),(1780,8052809881137044388154088483897365),(1781,15680200877151237996552),(1782,27808430103891370167140360),(1783,3579051193653321211912),(1784,7121222419309793493125),(1785,1787965337627713540),(1786,1148544913740849359),(1787,10330361346456203501573),(1788,1585320401323122720),(1789,1139546508364259497),(1790,15053034108739421585474),(1791,1013429776952918153),(1792,38388006895683750760792096),(1793,4685909893919564873760),(1794,841831266642862133021270769670),(1795,170428463259667),(1796,13208337187768711561257),(1797,12987079838376621940768),(1798,1148557008100319422),(1799,1585320401255964704),(1800,123622995615123215392964633),(1801,46525130010744942251767835077227315225),(1802,314466089898014508338383159316),(1803,1148554259388358860),(1804,9408979024651467980990),(1805,3394583749617892139028),(1806,1139547059999383758),(1807,139102516748436),(1808,990909030104211613),(1809,1148536116574019785),(1810,1531274456545263635),(1811,53171269930242353736233300007479058438),(1812,981897982156210240),(1813,1720545490481061935),(1814,9334921797191997907104),(1815,1144034165945630846),(1816,1261030437799796743),(1817,10330505466592283009046),(1818,170428463489049),(1819,1261025489527685125),(1820,14130629332913497522198),(1821,12987070831176964505632),(1822,4686036000755102949417),(1823,9408852909568250470560),(1824,120960574963733),(1825,208915598762076),(1826,1711436584052031547),(1827,9408965508355497582782),(1828,1720444884831576111),(1829,117111478493331),(1830,1720444882952527919),(1831,1017921280006226052),(1832,1040453574143418569),(1833,11216408561937858002960),(1834,1139542110049312935),(1835,1112492474403037348),(1836,170427591024662),(1837,1148555359436914878),(1838,10367633169960086642720),(1839,1711436584052072507),(1840,71947041447395284874866505534908137497),(1841,1585320400450560032),(1842,1720444884026662977),(1843,170437120507942),(1844,140203236393136),(1845,214020291254243630300654520572190951057104303491694596),(1846,1121513417351659673),(1847,63169953166600872457928726),(1848,139102516584605),(1849,980563363679048018061489979436),(1850,11807060257823269552153),(1851,519972560299795235629690440237428496515116),(1852,130857387614409),(1853,140203236450505),(1854,990910129817288852),(1855,905332389907144840),(1856,115465402853049207104331808),(1857,11806488233050628382752),(1858,108312969494662),(1859,10330505466592283009044),(1860,1441220604597854240),(1861,841883854657747412419073966085),(1862,10920940888539839766533),(1863,1040449725718405270),(1864,139102449631420),(1865,9298118379386046562428),(1866,115465402853036562720612384),(1867,3468379739159299039239),(1868,14093884496543492988990),(1869,999917328803684502),(1870,210015244632123),(1871,76170591758968490734878868),(1872,1148557009711014095),(1873,46733606690841),(1874,123709823328401),(1875,14021056788617746849869),(1876,136899399237656),(1877,127008023109798),(1878,1589788262325731336),(1879,14905446628855839596585),(1880,981902380337037398),(1881,257511175503540295367743766536),(1882,1711471770773463132),(1883,1116978477883990077),(1884,136353469243408),(1885,117111478722707),(1886,9408956488511255027847),(1887,38387896273750158592942105),(1888,9076798001594171441302),(1889,19647332235236435579551764),(1890,19647332230744382502076436),(1891,1139547059999326365),(1892,1139540462862303419),(1893,15827729787694776238094),(1894,9408947485158948569250),(1895,4279989567306056674019465418129553),(1896,123709957972128),(1897,123709353992352),(1898,1117003217700716560),(1899,571978045544669192),(1900,1139547609151111352),(1901,12987449133546267705376),(1902,1040449725382860936),(1903,136354073288905),(1904,1387177409069359124),(1905,572025878662660121),(1906,16980082875),(1907,562985691508899862),(1908,7933005276386017091719),(1909,314466089898014505589604089878),(1910,4685909891720541642777),(1911,2941239),(1912,122408425186410819356295234),(1913,119688342092277903713206338),(1914,38386973864499874327928857),(1915,2109531549725444853037173026586632),(1916,950367285595668612),(1917,37782510909645567746605080),(1918,1148541614803247264),(1919,11474018942780788867080),(1920,7859141725703172726920),(1921,12987070831177568526368),(1922,12987070831176427241489),(1923,12987070831177568362525),(1924,106115355779234),(1925,11363757328497979400217),(1926,5940144359799142105110),(1927,1130504673687797908),(1928,29319919473846178935898120),(1929,959356339216719933),(1930,99516742344728),(1931,119861063303365),(1932,7859209291242790887558),(1933,968388282584014983),(1934,8523413693780588822662),(1935,45641635600347819841929248),(1936,114362699792517),(1937,31132238211055851418157078),(1938,117111143178387),(1939,314468205850118609733897420808),(1940,614076292537053566372701347893),(1941,15384998935374231478297),(1942,8523395679379461947524),(1943,1720444885033402462),(1944,66498484090639526938181777),(1945,1148555360443285679),(1946,140204712829133),(1947,572017632325673008),(1948,2089209),(1949,435579043897361968613270922097335309008913),(1950,1004350551364214837),(1951,123708548612232),(1952,170428664791065),(1953,1396172513696170031),(1954,139102986592444),(1955,421967749342159459622477478531062644752388),(1956,140202431144134),(1957,309517049491786097645614063637),(1958,1076486768202145926),(1959,106390084249001693230407705),(1960,106389051217826614702506001),(1961,1013428127551529120),(1962,170432825565209),(1963,1139534415078654100),(1964,1148544911525945506),(1965,37782141979249549630447638),(1966,9150490364358582894632),(1967,13758922916),(1968,13960323248),(1969,21103644591356310488466182758950354988),(1970,29319919527919614859411478),(1971,77078356160925530475372706),(1972,4686035996358868451388),(1973,38388006895683748747452445),(1974,7785431311701242953865),(1975,3579082729299630096406),(1976,609136020496080754009288392838),(1977,17114833084),(1978,1148557009710751906),(1979,828750302635262087),(1980,309514329740872988338164072470),(1981,8486466154740724072582),(1982,16577495204),(1983,15168086189),(1984,1139531663682060445),(1985,28413151353713248545513494),(1986,4787208281858330549579497157853352),(1987,15839584420),(1988,15839584452),(1989,1108003720128938134),(1990,120960574890132),(1991,12618036868861838041110),(1992,1148557007496118429),(1993,1148557007496159389),(1994,1540300897388216345),(1995,139104932823208),(1996,9408979025201693458618),(1997,120960709206212),(1998,1148557009912316094),(1999,1017930077441392789),(2000,129757473218736),(2001,1148557009844822118),(2002,1540353673946374166),(2003,4612122917624860639254),(2004,114859759342597481028755488),(2005,123709957939360),(2006,123314344747336099095494722),(2007,2398355985748044546068),(2008,1148541614467653792),(2009,16711688345),(2010,8194355942810935578127153133518870),(2011,136349642924065),(2012,7268863942938726662278),(2013,169328817643540),(2014,1013431976714576025),(2015,77076142272406909885874321),(2016,436899747228958749),(2017,120960574963845),(2018,29319587400947447055491097),(2019,12987070831176628543513),(2020,16711688244),(2021,238046415101972),(2022,8302034753246813757597),(2023,68010194790009567702106260),(2024,1261089810957910024),(2025,1387155418836803613),(2026,9187347846801680384148),(2027,10330613566177009647636),(2028,7859141737249454194841),(2029,139103321890973),(2030,14647043593583743614985),(2031,990909029500035205),(2032,1108007568553976006),(2033,11806479192865823432736),(2034,117112150016197),(2035,4686035998007800373273),(2036,1139534415614607388),(2037,1148544913740783817),(2038,9150598490336890831049),(2039,2150098845719558013830939430526982),(2040,140204511650014),(2041,69823399128566814393819289),(2042,17114833116),(2043,9335047914476721061916),(2044,140202833731774),(2045,1071986467646464175),(2046,139102516682909),(2047,11363577191111095369757),(2048,1040449725516685447),(2049,833213764114645015),(2050,1139540463197888669),(2051,139102986444957),(2052,9150544413602230616196),(2053,1441221704109490201),(2054,1139548158973976733),(2055,1076474122878681250),(2056,9335178530960543547549),(2057,11363757328498919055401),(2058,9113646445497033334948),(2059,1108003719927685270),(2060,175926223011865),(2061,15503720512),(2062,5903665252851260727429),(2063,38386863053417298377703444),(2064,17114652807),(2066,96725429056282854917668884),(2067,3210116313280252477465),(2068,232759023736076107084845989908),(2069,373821311207809031),(2070,3210026231941050900497),(2071,238048629981209),(2072,139102516682921),(2073,2040019),(2074,1139547610023633044),(2075,968373436022988947),(2076,1148541614803312848),(2077,120960574529683),(2078,227057674985566),(2079,1013428127551135879),(2080,1013429776416292997),(2081,869295894963920929),(2082,16980082852),(2083,140201759989950),(2084,117111948648646),(2085,1013431426018943123),(2086,16711590041),(2087,1013431975909269657),(2088,139102919499972),(2089,106115221495971),(2090,8818579612809165349060),(2091,8302016735000147902669),(2092,2056441),(2093,140203236311206),(2094,9150274191577006022788),(2095,1071986468653228208),(2096,188022595969049),(2097,981900731069595794),(2098,76473265944715673285705885),(2099,15089819494550180372486),(2100,15385147560759206117436),(2101,93695662009124756369096708),(2102,4685791280266009736590368900677657),(2103,1860038328989499417),(2104,262470492369558262365773406226),(2105,126455716831366),(2106,7896071240446439505981),(2107,1585320401457192977),(2108,1008928926910300366),(2109,15385147558008279416877),(2110,154485410668564),(2111,2213847997219260776468),(2112,562985691106246678),(2113,1144051207502807064),(2114,1265559328745046038),(2115,3800466176181677662233),(2116,31133234447846165530746900),(2117,1441187619047645213),(2118,69824827408437),(2119,262474421489161483201370275844),(2120,140204712763580),(2121,9335065929424987136153),(2122,16980435108),(2123,11474370266987869519910),(2124,1265581320588238870),(2125,40878264097695866566059366890449608712),(2126,462804790350056340991316879557594156417028),(2127,1139511872942481555),(2128,463918595274252313),(2129,12986944727637813633041),(2130,16980582564),(2131,1148541614467260561),(2132,1540282755445891091),(2133,1013427027637182621),(2134,188022998622293),(2135,954862087519248519),(2136,9076870067985174896847),(2137,2693517391279912386585),(2138,118211795820692),(2139,227055661408321),(2140,140204712976574),(2141,136903627546777),(2142,572024229797994543),(2143,436899747228983361),(2144,15237506058024618049574),(2145,68310360011387797246804053),(2146,8301904132363334844569),(2147,12618036865013211799574),(2148,2398355973651537510408),(2149,529902414568618331010683641881),(2150,136905708019881),(2151,1391668913867497513),(2152,8227639708527095914504),(2153,7932928713543084351635),(2154,8301904129062719357064),(2155,1117002668414541833),(2156,85771571437601),(2157,17047216301),(2158,1013431975707672733),(2159,3394583751267159580692),(2160,122060220211335),(2161,1040455223679312073),(2162,462804790350056340991316879557594626301958),(2163,113812943798447),(2164,4685855840826284122137),(2165,1261055728781828104),(2166,1585320401457225760),(2167,479138343962291102634094280808997119688736),(2168,1116979029519540358),(2169,2150158272886700134584118252052486),(2170,10330415394599735599109),(2171,3800358069446904061959),(2172,130855843766437),(2173,6247145584145743035067464222392326),(2174,1148557009912447198),(2175,136905774579814),(2177,1139540463332327612),(2178,1139516821281841314),(2179,139102986608846),(2180,262470492037476332790507159556),(2181,122113314174702018139258909),(2182,869299194304897169),(2183,16980246704),(2184,76473265962750964663812252),(2185,11806208965891655467037),(2186,954848886466486293),(2187,1013430876397641881),(2188,563003284097769497),(2189,8191322730618124664967),(2190,549710364806472495737670254724),(2191,114362699776135),(2192,1648378493358686257),(2193,170978420686877),(2194,292766964483596310),(2195,140203236532443),(2196,12987070831177568526401),(2197,8117526773515532419205),(2199,139654620438613),(2200,1108016365720846471),(2201,828750302635253896),(2202,1013431976714690761),(2203,1396172513494868009),(2204,1950115267661439017),(2205,1261021640901402632),(2206,31132127436007019819221000),(2207,1035941177416278183),(2208,1261021641035620360),(2209,84627943648308485461057558),(2210,28412966764657727915630612),(2211,572010484829167681),(2212,983009018693486852242999001106),(2213,139102986608809),(2214,123709823656081),(2215,17114652838),(2216,1860038328989302809),(2217,1540282755446259737),(2218,954875284611965077),(2222,7933059319581075726472),(2223,2535563671855448907461402672087084),(2225,15384967400829514850329),(2226,8302034749398522790045),(2228,139103322153129),(2229,15089914069593136472110),(2230,314474552710761668426827472944),(2231,14295834787),(2232,7859182271293958594710),(2233,170436315299878),(2234,4686035996358532907030),(2235,8302030241400379351209),(2236,6789122479188201316487),(2237,14942245541958624911366),(2238,4686035998007800348697),(2239,170428463538214),(2240,14093884496543895789647),(2241,4021867631414518071340),(2242,2150098845719447346883892655210500),(2243,1000352269719158943043914375200),(2244,12130544221903226470881691335905116169),(2245,1720444884026400827),(2246,46525129998359798723265975957856714777),(2247,1013430876330533017),(2248,8302034753246343700625),(2249,262463237744544753136515039236),(2250,69521536626555181174628521),(2251,96718677692073663508422681),(2252,12986944723789791436832),(2253,15385147574503235821645),(2254,1071986468787331217),(2255,13208422760010325221414),(2256,6641530511650326749316),(2258,11806353092076256960529),(2259,38388006841624610166013981),(2260,10330361342607443001351),(2261,945862663279975253389777682526),(2262,1720444884832075841),(2263,1013431976244912329),(2264,732948758678933967724783665156),(2265,572024229395660865),(2266,123708548628676),(2267,2150158270771006118245676664365097),(2268,9335065917328211706009),(2269,1148557007965921437),(2270,12986944719391476154397),(2271,11363487112520941248532),(2272,7121289988698641997972),(2273,130855843791021),(2274,1062973771504853198),(2275,11363433064927097757716),(2276,129756332417223),(2277,869299194036617249),(2278,1148556451766411303),(2279,1720444884026638383),(2280,64383085325809398305849481),(2281,9371959419221405409406),(2282,1035947774888738918),(2284,25388807397082652290990086),(2285,76775276061225488578150553),(2287,51176616625321926943295184909249953798),(2288,15089733919008555704326),(2289,1116984526607818884),(2290,9334863232799689334808),(2292,58337349278960148035158152),(2293,14020088505352482988085),(2294,869294245227577508),(2296,14905446628856040955950),(2297,119860794826885),(2298,1117024113858846924),(2299,7674750865952830988453),(2300,1261023840260243464),(2301,32038674262801896899411984),(2302,66497856775238581576958099),(2303,1715941281379090457),(2306,77078245480481431196590214),(2309,6678405983748827086872),(2310,462816753787436183301046310123763551748100),(2311,990911779084845262),(2312,572025878663102529),(2313,102770058275970783923052564),(2314,15089819494548301324294),(2315,10330613577174004998166),(2317,124258572861604),(2318,37783433305411991298613273),(2319,619028357324096069213833412762),(2320,1116978479696093205),(2321,9371648634557662142485),(2322,9371981930072179581093),(2323,32945590051500394952376348),(2324,20771337599837721755763337266649415684),(2325,1108012517094187174),(2326,12544348973408069525572),(2327,200118431686700),(2328,1117016417277452433),(2329,9408956494009484419229),(2330,9408956494005256036497),(2331,12986944728737795022865),(2333,37783433354946639397535773),(2334,572003885947199513),(2335,123709823385745),(2336,9076811512392852299977),(2337,1013430876867518665),(2338,1062963875161890992),(2339,10330361342607443001361),(2340,1261030437330010129),(2341,117110337872005),(2342,1010196854899879905402200621122),(2343,770030744179842629739735072788),(2344,1013428127954018461),(2345,122060220711091),(2346,74357129229031411410845828),(2347,572010483352510493),(2348,68009198652320438912565405),(2349,123708548448429),(2350,1035942826683719814),(2351,1335320),(2352,1585320401323032655),(2353,9408852905719489896601),(2354,1013427027301343385),(2355,175932665503792),(2356,1013430327111753888),(2357,959372835650035865),(2358,1013431426489106595),(2359,1013427028241186973),(2360,9076811512392852275335),(2361,1108009218089869447),(2362,17047683159),(2363,1261061224729354257),(2365,14499438108649850052614),(2366,4612077878327770497053),(2367,7859218297892692459652),(2368,12987070831176427577376),(2369,1148544912935469256),(2370,17047158910),(2371,62569032400989367489888392),(2372,15168282820),(2373,1013431975439507609),(2374,37781330218939061262123040),(2375,1013430326172065945),(2376,1711436584253612092),(2377,117111478583444),(2378,7859051652060552429701),(2379,896314743211597958),(2381,9408879932814342496418),(2382,121502545141825),(2383,479135186863242090425314916847728757760004),(2384,67103426737414140121596054),(2385,140204712845519),(2386,9408839394919600980130),(2387,2150175607069564678944540112306220),(2388,7674714813513627435144),(2389,11806488217657465446417),(2390,139104865665236),(2391,8080633278769633886343),(2392,7859245309593845407878),(2393,7416320781044350500996),(2394,3925101313739088702876491449669232917922283552),(2395,609136020496080757307890385030),(2396,77078356160943125211398301),(2397,114859759342613973703311405),(2398,1720444885033271343),(2399,1117016417478811854),(2400,1139534415682314385),(2401,12986944728737727979552),(2402,124258304163973),(2403,871594416375427377095636434969),(2404,1148541614467727495),(2405,126455515504777),(2406,99135754491495030840303621),(2407,1148555359436816562),(2408,139103322153148),(2409,1139534415078629557),(2410,9335065932723589333078),(2411,9408852910117939150934),(2412,15503630509),(2413,37782510914157413711216669),(2414,138552828133500),(2415,169883069751321),(2416,12544348973407935283220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155458b82b11b1d 0x45dc6e342b18a9e 0x1a7450884ef1e42 0x2b0c0b982070b5a) (w 0x1d9c15885811782 0x112404588da82e7 0x2f040b98ac31802 0x2fa48b48bdc82e7)) (q (w 0x2694412884711f2 0x1d9c4fd83ab02ba 0x281c322867b1586 0x26fc68989251e72) (w 0x31d2158c01902e6 0x1d9c1d589a50106 0x644df8d13124a 0x5cc15882cf93f2))) (q (q (w 0x1a6c11a864082e7 0xac628484ff0d26 0x18a43a08e411a59 0x2b0c4a3875f13f6) (w 0x269416783e3116e 0xec44df842b0756 0x2c7a1a8cf39140e 0x37343498ddd0ae2)) (q (w 0x19ec1a88bdd0c4e 0xb3e3b382cf02e6 0xb3e1678d131249 0x344c3af87571239) (w 0xf46689891e86a3 0xd4416e83e31765 0xb74025891486a3 0x17c41a886270c52)))) (q (q (q (w 0x81c34989a50856 0x24bc7d5858115ca 0x308c0b983d11a26 0xd4679c8481059e) (w 0x27441a880830d69 0xb3a041cf391846 0x13a46af43d19e7e 0x29dc7a04481a3a6)) (q (w 0xf8c53784e99066 0x308c4e88dcd05ba 0x1f0e56689a506ba 0x12ec3e184951c5d) (w 0x285c3ab848109ee 0x20e0418a248903 0xb3c1a88a170902 0xf4424c83d11e72))) (q (q (w 0x29e47a043d1859e 0x52c08a835d02fe 0x2b342cf85cf134a 0x1940b980830eae) (w 0x8a404a808b10f6 0xd441e8809b1226 0x3ce41678c2313a2 0xeac097897e8107)) (q (w 0x1206314903a8757 0x52c0ae86a11449 0x1f0e83e817e8d43 0x255c1f0810d0d42) (w 0x239c1d589a50902 0x21ec1148083142e 0x25404d808b1226 0xd440b983d100ca))))) (q (q (q (q (w 0x3ce41678c2313a2 0xeae2f88c628107 0xdf439f85f10f81 0x16044ac875f0d26) (w 0x5cc16e876b07c6 0xd4408a8083059e 0x5541e98f0c87a3 0x356c317844f0d2e)) (q (w 0x1d5c215835d116e 0x5cc1e8875f0e7a 0x270a1e8c3510106 0x1a4c56185f1120e) (w 0xf447d58581040e 0xb3c6118173022a 0x294a1e8c6b506a2 0xf8436f444f8856))) (q (q (w 0x5742278bdd1fd2 0x160410386930856 0x19ec57289a51f56 0xf445958c231382) (w 0x20c1a882cf02e6 0xd742158c2c87a3 0x81c4ee8cee8903 0x1b9c8e48b168d43)) (q (w 0x23b40bf878b00ca 0x2afc41c87d50fea 0x38a41ae83ef021a 0x1a844e189412006) (w 0x17c43148619134a 0x138457291af040e 0x1dac7d587670b02 0x20c1a88c23052e)))) (q (q (q (w 0x5cc16783d11586 0xd4631384e08107 0x19ec1e8808317ba 0x316a041c2cf02e6) (w 0x5ce2bc849523ee 0x2692167c62d197d 0x259c4d243d1880a 0xe9e1d389a4880b)) (q (w 0x3ce44d188ff161d 0x1ad66b687a68d43 0x1c823e0d2052255 0x203c12f47218412) (w 0x211c5fc425f8f8a 0x203e82689a48fcf 0x4a92469c4a51a69 0x43cc70249078de6))) (q (q (w 0x8dc1ab81b09283 0x4d431985b48363 0x25fe09a8b9a92cf 0x268e03881110309) (w 0x26e614082831371 0x11c2350c6a1133d 0x49724dec475220a 0x2d467d80d900b2)) (q (w 0x4a4418140d980b6 0x2776106804a8607 0x1d7a55fd2511349 0x5044d24acd965a) (w 0x2b962bd8b748283 0x2c3e3778f171f11 0x1ebe3898ffb0f5d 0x4b0a58fcfdd19ed)))))) (q (q (q (q (q (w 0x127c2dd4b2b8c9a 0x4cc4d24bb38c66 0x30061f188368267 0x30f628486711aa1) (w 0x30ba1b4c3691349 0x32c23b6c76d0bea 0x1ccc6164c2f95d6 0x31161f08c29044e)) (q (w 0x2692250c1390941 0x2a3493143a5874a 0x32c60b78e8e98eb 0x314644488ed18a1) (w 0x183c6288803039d 0x103e20789a4997f 0x2692131c2631349 0x29c44d243ad875a))) (q (q (w 0xe2e1c589a494e3 0x26921c7c38f1349 0xfdc4d2438d871a 0x100e20189a487ef) (w 0x269209dc13b1349 0xe4c4d243918722 0x5161b781448727 0x269209ec13d1349)) (q (w 0x49c4d2412b8256 0x4be09789a4824f 0x269209bc1371349 0xe1c4d241438286) (w 0xe8e1d189a4870f 0x269220ec36f0839 0xd9c4d243818702 0xff61fe89a486cf)))) (q (q (q (w 0x26921ffc3ff1349 0x9b44d2426984d2 0x9be13789a484db 0xee21dbc36f076d) (w 0xdbc13843b986de 0xe0e1c189a484e3 0x2692209c4131349 0x36844d24cd79b26)) (q (w 0x33ee6d389a499ef 0x2692691cd551349 0x366c4d24be597ca 0x34ae69589a49a6b) (w 0x26926a7cd4f1349 0x36944d24d519b46 0x364e1b78dce9aab 0x26926cdcd9f1349))) (q (q (w 0x3aec4d247b58f6a 0x2af655e89a49b3f 0x269256ccad91349 0x35844d24da19caa) (w 0x368e7b389a49ac3 0x26926bccd791349 0x3f3c4d24da59faa 0x371e7dc89a49b4f)) (q (w 0x26926e7d0371349 0x424c4d24e29a176 0x39067ec89a49c5f 0x3be23e4c7c91349) (w 0x361c4d24e5586de 0x3aee7ed89a49b0f 0x2692736ce6d1349 0x39c44d24ef9a1a6))))) (q (q (q (q (w 0x26a64d489a49ce3 0x2692786cf191349 0xdbc8574dab9b56 0x395e72b89a49e33) (w 0x269279fd1b91349 0x219c4d24f67a416 0x2c7658e89a490cf 0x26924c6c98d1349)) (q (w 0x40544d24a5994b2 0x309661289a49f73 0x269259dcb3b1349 0x427c4d24d959b2a) (w 0x34461b78d109f9f 0x26924fac9f51349 0xdbc1774dfb9bf6 0xa7e14f89a485df))) (q (q (w 0x479220bc36f082d 0xdbc7c24fd586de 0xe261c489a49f0b 0x26924d3c36f134d) (w 0x492c4d24445888a 0x3f6e8f489a49fb3 0x2692727c36f1c9d 0xdbc08c4fdda4d6)) (q (w 0x3fee1b791a08233 0x56a801d1c11349 0x3c544d2415b86de 0x349e69389a49e2b) (w 0x269280ad1ed1349 0xdbc6374f259e4a 0x3dfe7bf89a498df 0x4aba208c4111349)))) (q (q (q (w 0xdbc4d6502386de 0x40de1b791da935b 0x2692147c28f1349 0x3c3c4d24d839b06) (w 0x41361b791d09e1f 0x26926e9cdd31349 0x30444d24b5996b2 0x3a4e74989a49823)) (q (w 0x26921b7c36f24fd 0x4b644d2507da5a6 0x3efe7df89a4a127 0x26921bfc37f1349) (w 0x1ce464549a59c42 0x15fc0704e218b56 0x284c5e08a0ca13f 0x42060b49080a15f))) (q (q (w 0x42ee50488ff1641 0x46a2869d12f1441 0x1a8c96250f382b2 0x44162038b30a203) (w 0x1f142198439104d 0xf6098803ca257 0x1d7a098c25b06f9 0xec41d38d119a22)) (q (w 0x455e7b98a24a25b 0x456639685230d5d 0xe9c1ae87d71065 0x286c1d8899704f6) (w 0x1bc48ac47d79782 0xddc66e878aa2b3 0x456c1b88184a2b7 0x2cb4354876b0dce))))))) (q (q (q (q (q (q (w 0x20fc541873f0e82 0x210c40c8b8504b2 0x1fd48a18a0900f6 0x9ec1ae839d108a) (w 0x44b451187d702aa 0x641d38bc11436 0x1f5e3af83b1132e 0x1d9a3e8c1110fa1)) (q (w 0x1dac5c9512d8fae 0x456e79c89329727 0x458685780011435 0x1d463be83670ea1) (w 0x459e1b383fd0721 0x6d28bbc23b12a5 0xfbc64341b58bc6 0x3fb434e51a18236))) (q (q (w 0x3fb67a989f71b02 0x1aaa8d1c597241d 0x22bc70451a99aaa 0x1d6c76048af84f6) (w 0x3a1e7438a029d83 0x2e4a68fc3d91a3d 0x3bfc7aa4b9386ba 0x177c29288de9dff)) (q (w 0x18245428b96a35f 0x40267ef9008950b 0x46e6334861d18d5 0x320a8e0c5971c45) (w 0x214442a8a750fe2 0x1fac8768e769907 0x1fdc1278ab11156 0x93e5c491130fda)))) (q (q (q (w 0x3fd20a8c0ff02a1 0x3c1c52386870be2 0x1fdc12788ab1492 0x27b451e8c831b16) (w 0x10a445b424f82a2 0x10642a985d0916f 0x154e920927102e2 0x4afa5d2cba50f11)) (q (w 0x320e6dc8ac313ce 0x203c5098d131a21 0x1cdc7044d8b9426 0x35f26dccb6f0732) (w 0x19c43d64e77847a 0xe42783c75b0ef6 0x2bc4295874922aa 0x101c5988d97131e))) (q (q (w 0x13ae27585caa2ab 0x1d0c3a783690aa5 0x261e00089868aa7 0x38fa8e4c743071d) (w 0xe947df4e3f8cda 0x31661078c589f7f 0x484a0dcc2cb0371 0x2fe2165cb5315d6)) (q (w 0x464c19991d183ea 0x7241748021034e 0x20e4400811b039e 0xe6a199c591110a) (w 0xe720f7c1ef03e2 0x1f7a0f8c27902ca 0x7c417480af0f7e 0x123410581ef039a))))) (q (q (q (q (w 0x1e2c2d78333091e 0x20fc2f587310b22 0xd74307811b0596 0x23b441c8b611002) (w 0xe72057c8850faa 0x92a0e6c35d23a2 0x7be27f85090c82 0x19b493185251f79)) (q (w 0x35fc478869c8667 0x1e2e24a92888bd7 0x1f7e044816f0331 0x116441283bf07e9) (w 0xefe215885b108e 0xfd61ae83e10395 0x16dc01b82f504e1 0x1cfc3a08f7d0d4e))) (q (q (w 0xf847fb8a22904b 0x20943af4f7d87c6 0x15bc25f9048904b 0x1a9c44d85310022) (w 0x16ec3a5859904de 0x12647928b9b2526 0xe1c4db44bf9412 0x282424c84bf0ece)) (q (w 0x1f5c1d98928897f 0x257e13d895e8faf 0x13e24dbc34308dd 0x1f5c3b34fbda3e6) (w 0x252c66a8a229fef 0x33561e983e107c6 0x20d61ae88351ffd 0x467a7ffcff71441)))) (q (q (q (w 0x3ce451248b5916a 0x293c58c8d0ea093 0x2f5c2f888dc9a1f 0x10ac3b58ba71762) (w 0x344451183e32092 0x9ec3b383ad06ba 0x270c4cb8bc11436 0x9ec2158174932f)) (q (w 0x28847ff8996a093 0x28824cbca211a26 0x89496d4fff9a26 0x28843eb8b62a3a3) (w 0x334c1768724a3a7 0x3ffc6888a2099a7 0x288c5c78acc9a23 0x28844cb8a191a22))) (q (q (w 0x2e248898f629a23 0x203a7b1c22715fe 0xe32688ca211a22 0x2d427ffc4130266) (w 0x1dac5ed51d786ce 0x3fde7fb89c297b7 0x210a688ca211a22 0xda41c648b5916a)) (q (w 0x474e8e989c2a3b7 0x34127becf7d1385 0x3416725916f1eda 0x33fa8eec5250c7d) (w 0xfbc107865115fa 0xfbc30487ca95fb 0x149c2a390628f97 0x1d2c24c86a709ea)))))) (q (q (q (q (q (w 0x392c8b78f6d0b32 0x2bf452345279a0a 0x121257eca2d12a6 0x33fe27c84ef0112) (w 0x122427a809d1c9d 0x33dc725916f090a 0x3416293849b0932 0x149c67b8d131049)) (q (w 0x3f457e4d138932 0x187c2618d131a22 0x3414044801109ea 0x17c45cd897f19ee) (w 0x160468385250ab6 0x149c24d8cff0ade 0x130e8b784991c96 0x18fc3dc86ef2389))) (q (q (w 0x8841f78c808a4f 0x28b44a98a210f73 0xabc3b38933148e 0x1942618bbb04b2) (w 0x193c6bd497f8b02 0x292452389531222 0x161438f87ad0ebe 0x291c3dc895295fb)) (q (w 0x96415787651266 0x1942618afd1bc2 0x2bf63af8a208f73 0x8744e28cef1461) (w 0x24ac00c8f3907de 0x28b4517894d121a 0x130c2698afd0f72 0x25fc39f85850b02)))) (q (q (q (w 0xb404f8ffb0b9a 0x177c30f85e11736 0x16142b785270b32 0x13d427785250b02) (w 0x8762f884c30932 0x12641e390510a4d 0xd4c13843c793ce 0x316c65786ed006e)) (q (w 0x2e6c016809e8f73 0x465434d904d0486 0x160426184990892 0x35c395497f91b6) (w 0x41345cd40d78d36 0x279e24c8095005a 0x1652517c2ad04e1 0x195c54245958ed6))) (q (q (w 0x28b44a98a490442 0x2b0c7838933148e 0x13e4357855b0e3e 0x126401680371f7a) (w 0x1c7e64190b50986 0x28b44a98b931491 0x3b45578933148e 0x130c8b7871f1ff6)) (q (w 0x3b62cb8c83216a 0xb3662d82590599 0x72462281f502fd 0x20e43ff89cd0fea) (w 0x3ce47858ae30f72 0x168c11082cd11ce 0x96485a80fd0be2 0x13e4032863f18b6))))) (q (q (q (q (w 0x320c1e385df23ba 0x9c20fac3ef0932 0x3ce43b2922502e6 0x7d4516417398b6) (w 0x5cc4998a4712a6 0x477462d84f9005e 0x3b42ef85c90c7e 0x126464184c1078e)) (q (w 0x1342076c21d0986 0x47aa0b9c4ff0bce 0x1f5439388ed0dce 0x27341388f0b055a) (w 0x23042a8897f21f2 0x3dec26884ed13ce 0x3b410e85f10932 0x9644a984c31266))) (q (q (w 0x4b3c47341f5948e 0x8845cd89eb252e 0x149c51685990bc2 0xfbc0fa84bd257e) (w 0x5cc2f885a3148e 0x254c2618933043a 0x1c9a0b9c0ed1442 0x15447bd90f9145e)) (q (w 0x38741778edf006e 0x5cc8288e1f0dde 0x130c499821d0932 0x27320b9c0ed1442) (w 0x1344460897f116e 0x254c0b98bc71132 0x87426184991266 0x20c412417381da)))) (q (q (q (w 0x23020fac49909a6 0x13b42a881f516e6 0x5cc5e08f7b09a2 0x3b624c821d01da) (w 0x22c3c588db0c7d 0x2e6c70f836f0e96 0x3b400289ad2046 0x512076c4c30932)) (q (w 0x16ec3a5859b1532 0x130c24c80ed0b66 0x22c39d801081db 0x166472a84870f16) (w 0x16cc681903b0e96 0x5ce076849922de 0x3954243856f09e5 0x12648b7859b20c6))) (q (q (w 0x442b7891a83eb 0xabc3b389ee843b 0x13bc5dd8585013e 0x4b4242848909ea) (w 0x130c8b781f51736 0x5cc3198621043a 0x3ef2096c49901da 0x5cc310812d13ce)) (q (w 0x141a076c49901da 0x1d2c831821d13ea 0x5045cc8b9b155a 0x12640768f2522de) (w 0x16cc2c08526825b 0x1404283848709de 0x3b4792916f090a 0x447a0b9c12d0932)))))))) (q (q (q (q (q (q (q (w 0x2af20fac21d0af2 0x5ca10ec9f50e96 0x3b410e849903ea 0x1a3452a85b882e7) (w 0x254c4998a2d0442 0x1bdc09684c315fa 0x156c2f88b9b01fa 0x142c39f80ef223e)) (q (w 0x177c792916f043a 0x166424c80ed0b66 0x7d639f875f02e6 0x8844998c9f16cd) (w 0x24cc5168911133e 0x9a41c3876712a6 0x156c2c281f51776 0x16cc07e85f1223e))) (q (q (w 0x1bdc2cc850b1736 0x3c94096821d02e6 0x130c24c916f01da 0x166c2cc906281db) (w 0x5ce0ae907e825b 0x28820fac28d2455 0x453c51b421d8ca2 0x2f92146c27304f6)) (q (w 0x31e434d42ad9336 0x29d43278b04855f 0x157c06842cd9562 0x199430940c7818e) (w 0x4b42da40d18cba 0x11602287c685df 0x48da1b7c26d0721 0x18cc79843c78ace)))) (q (q (q (w 0x12f63f5929e8933 0x1346214816907e9 0x1ccc1e98a6d0825 0x329a276c79f2356) (w 0xb6c5f944f3822a 0x122c12c8e208a03 0x142e08a86a70d52 0x149e040816f032d)) (q (w 0x319c8c185432315 0x3924180919e8aa3 0x166674286a88abf 0x16e621d827f17f1) (w 0x18f401a852b03c9 0x16ee42f8c0683cb 0x7e2d78511003d 0xc0e29d83e30605))) (q (q (w 0x2fea2e4cc690721 0x1bd45ab85e18f5e 0x1c4453945798af2 0x87c66546139746) (w 0x261c307858d021e 0x197648c83fa8c7b 0x49521fdc98b07f5 0x5428680110016)) (q (w 0x1d6c33692a316ea 0x14366e6858107f6 0x1d042cd87c1090d 0x37744318b0b135a) (w 0x372c6e6871b11be 0x2dec7c98ad90e32 0x1dd495689830c4e 0x14341fd81791e72))))) (q (q (q (q (w 0x26441d98b6287f7 0x134c33d915b0482 0x42618a168767 0xecc49b8149144a) (w 0x44cb43b387f6 0xfec2618d8a87f7 0x121c00c8932890f 0x1a3c2e5448789a6)) (q (w 0x1e543cd873d0e8e 0x121c0a4865c8a1b 0xb8e6e682e2890f 0x3bfa32ec0071649) (w 0x37ec88a84f700ca 0x1a3c04f84f68d1f 0x51c006859f2482 0x52c103823b0cba))) (q (q (w 0x15b42e98f531526 0x1e7437d82e30976 0x320c24381790766 0x1e3c00983408d1f) (w 0x490c32e850d028e 0x12ec2b685d31ea6 0x121c0bc83b30f3a 0x4b7c7dd41478d1e)) (q (w 0x1e6c1e98407222a 0x40140a382e30c56 0xecc3ce8c830d1e 0x649564147890e) (w 0x2c4a0a3c4d3028e 0xb8e0a38627080e 0x5121d9c6f7134d 0x15dc89a900d1356)))) (q (q (q (w 0x3e341d987470b36 0xb8c8b78d070dee 0x121c0bc81470c4e 0x81c1e9907e828f) (w 0x189c1258b3102aa 0x81c83f42e381fa 0xecc08689528767 0x5541e984690ece)) (q (w 0xb8c2da87470f2e 0xb8e313824b0476 0xece5018f8f1441 0x1d9c12584691771) (w 0x463c17189330c4e 0xebc350424b8c4e 0xebe561893285c7 0x14361258487923a))) (q (q (w 0x14340a483fb1b15 0x42844fc450d8496 0xec400086a10adb 0x51c95687670fae) (w 0x302a2bbc50d0496 0x8444a989110c5e 0x197664682070412 0x2924125850d1426)) (q (w 0x19ac56189830382 0x70432e8a488d1f 0x15de34785768cbb 0x433451d90e90d41) (w 0x25ec4ff87570382 0x14340a38bc11436 0x19ac32e468f8002 0x42bc34792ad1306)))))) (q (q (q (q (q (w 0x92e286824b0aee 0x143646f8bc123a9 0x42bc6c590a11239 0x3e122bbc00113f2) (w 0x1d143a387771e2e 0x15dc3778b31151e 0x15de35080011692 0x28844cb912d1251)) (q (w 0x92c0a385770cbb 0x308c88392ac8aef 0x92c0008b490aee 0x199c46f45778cba) (w 0xd0c4ba88de8cbb 0x260c4788c491b9a 0x92e2bb8ac30496 0x11c4691813b2175))) (q (q (w 0x25741d28f3f1b36 0x101c0a4824107f6 0x263441043438496 0x282485790a10d42) (w 0x27e41a189270496 0x349c50943fb828e 0x42c21fdc24b07f6 0x92c83e45778a96)) (q (w 0x10f470d43fb87f6 0x2924910868f8412 0x3aea37bc93312a6 0x92c88246fb8496) (w 0x7042f886f68e33 0x260c37d871911e2 0x92c1a183fb1a4e 0x10f403d913c8383)))) (q (q (q (w 0x101c6ca91570d42 0x2f0450d814713f6 0x36b46ad820902aa 0x4ab41d38343123a) (w 0x168c00089730496 0x13420a3c1c107f6 0x10cc55441c1841a 0x5bc5888a028687)) (q (w 0x55421e8a7c87f7 0x1f145c544d1842a 0x33743c446f7a1ea 0x43bc73192a68df7) (w 0x1c6e03c89f08e33 0x139c26f801d0089 0x53c0ac87ba803b 0x285c0008a24808b))) (q (q (w 0x139e6868a2089bf 0x7b2112c2251839 0x2a0c53041e583ca 0x128c7af471f95d6) (w 0x1ce466144a38016 0x1ce479588528e77 0x104c5d884591ab6 0x1e3e215822d07a6)) (q (w 0x365c2f887692365 0x1d9a3dcc2971f2e 0x1f0614b844d076e 0x3e5c96a85710559) (w 0x1f044b986ef208a 0x403a3ffc2971a22 0xab41758b731dca 0x4b543e087ff0ae2))))) (q (q (q (q (w 0x25cc3ce86ef1f2e 0xa5c0a389c31a22 0x14a451242eb9782 0x136448542eb85d6) (w 0x29bc41c87f509e6 0x45a45048d9519aa 0x1a8404184d30dde 0x24a40a389c305d6)) (q (w 0x34443e042eb9a22 0x1ec6a48b8489b3 0x28943c787b88a53 0x25cc07684bf053e) (w 0x34444948f970be2 0x9ec14b82eb1432 0x12fe5e08a1b09b2 0x1e3e74883831db1))) (q (q (w 0x1e3c31a8e271295 0x20643fa88571c62 0x27ec5c285291036 0x3e5c8528259097e) (w 0x276c50e829709b2 0x24a41168bc11436 0x12fe1758a191a22 0x60c8de80710979)) (q (w 0x12f63fa8af30312 0x12fc134c2690d41 0xf4c7be8b3089b3 0x1a823dcc4d9089a) (w 0xdf23ffc4bf2296 0x1ffc31a831309d2 0x96426c835d0f72 0xc4e8528d111252)))) (q (q (q (w 0x1ddc4f4878b1d61 0xf4c6cb8e910e8a 0x136618984bf0d42 0x3d8439f82ab0ec1) (w 0x14ac29288990d4e 0x122c2dd42ab8dde 0x1cfc59686a709d3 0x34444948a190ebe)) (q (w 0x188c75845bb9412 0xaac2dd894b1ac6 0xbac3779059151e 0x136418984bf0d42) (w 0x13fc284863a8557 0xaae1558ff685d7 0x2882189ce390f45 0x8fc59444bf8556))) (q (q (w 0xfdc0da8dce89b3 0x3f746e3848307a2 0x4ec1d28cfb1b0e 0x2c74203863e836b) (w 0x1648708f8b0bbe 0x3ddc0ce91710482 0x14ac09d83a502de 0x6d22ddcd8719f6)) (q (w 0x344467d85bb094a 0xaf615e86a0836b 0x400a31dce291459 0x344231fc13704de) (w 0x35843d847a38c76 0xd6c69547b98cda 0x10f43078ba50736 0x349c52489530ed6))))))) (q (q (q (q (q (q (w 0x1ee466b83d107a6 0x240178f0f2392 0x6846c1814b1426 0x349c1208d9b0336) (w 0xe9400481370f46 0x27ba09bc1b51a22 0x349c12081b59df2 0xf441c947b9874a)) (q (w 0x209609391da8fff 0x344409b87b90c75 0x18ee3a6838c826f 0x1a742988db1135d) (w 0x4402c8d711bfe 0x4384333866d0cd6 0x9040b7819f010e 0x344409b87a3074a))) (q (q (w 0x1e8e3a7838c826f 0x5e478a82331af9 0x4cc1e890028f73 0x218e1b4838e90bf) (w 0x1b2c95948c1824e 0x4ec2dd89928d97 0x180c5fe45bb874a 0x24667778e0891b7)) (q (w 0x2e343b488db12a5 0x260c1d28a971b2e 0x4dc52485bb1426 0x475c538491b9a22) (w 0x217e1d2823310be 0x1dac2dd88db1425 0x6d242fc85f12a6 0x217c6c141b59dd2)))) (q (q (q (w 0x292409b8d111236 0x254c3048bda90bf 0xf4c2038d8307a2 0x18245fe48db9492) (w 0x4dc46d885e9237 0x5b40b789ee90bf 0x3444714885e91b7 0x260c20192a490bf)) (q (w 0x182468b491d9c52 0x2474799820f0c8a 0x31dc6c189530882 0xf4c20383d10806) (w 0x38a44c1875b026e 0x209248ecd1110be 0x2b646c1495d874a 0x360a4b9c5f10c02))) (q (q (w 0x260c3ad83a51b46 0x8f48bc497f9c52 0x228c5758d34931b 0x38a44ae89ee9327) (w 0x3b7c27b463f8c7e 0x344c18a03167e 0x25760b78755000a 0x19142c589930d09)) (q (w 0x487a4c9c5cd0ba2 0x9b422089b71872 0x1d540d983a50702 0x18fc00687b902de) (w 0x217c7148983123a 0x122c90d41b39a22 0x3f6c350807910d2 0x12a4264806111be))))) (q (q (q (q (w 0x5bc4c185671326 0x6cc6a8895d01fa 0x25fc3ad83a50322 0x1d5473b8911040e) (w 0x284c4b9863f02de 0x35f409b891d0b76 0x344442f8e291306 0x1643d185d0826f)) (q (w 0x5bc09b8191833a 0x217c3ad891d0c7e 0x64209bc3a51a22 0x2674455419182de) (w 0x8bc0d9c5670d0a 0x2a8448886451406 0x22604090e10112 0x2c344e683350365))) (q (q (w 0xfa461041b3840e 0x244411889528703 0x10a410381b30702 0x1e2c50141b3939a) (w 0x17343228e170366 0x2240cc875b0322 0x3ed22ddc9cd02de 0x169c62e815f1dce)) (q (w 0x19543258c93103e 0x1b4413d81b30852 0x237c5018a370a1e 0x12a42648b3f0996) (w 0x1d2c6cb8d830b76 0x232c05387470b16 0x140068a3d02f2 0x6445868755007e)))) (q (q (q (w 0x2240cc82070eb6 0x24420d9c16f139a 0x254c42d8231234a 0x81c89483811156) (w 0x132e7b98d828703 0x2abc32284290701 0x2240cc84cb0366 0x2c340b78137139a)) (q (w 0x226688875b0322 0x165c56a8e17155d 0x204c39b8b268367 0x1e421482a3115e) (w 0x9ec4888259066a 0x28dc11f83910da2 0xfec88d874f0952 0x19b49648daf1e5a))) (q (q (w 0x144e681791196 0x1d6c0c88b0d02de 0x22430084ca8323 0x6cc5098191145a) (w 0x226688816f026e 0x2f4a0c8d22d130d 0x1ccc5fa41b39c2e 0xe0622c81cb10a6)) (q (w 0xe32265c7490719 0x36a423745bb874a 0x2c74136844105ae 0x400c12883a50996) (w 0x282a128c5bb06ce 0x434c50945bb8ca2 0x1d3e0b491748c7f 0xe947bb882513dd)))))) (q (q (q (q (q (w 0x36923d1d003005e 0x1e8c0d047b9a3ae 0x1e8e80183a50f72 0x254a3dcc8ff026d) (w 0x360a42fc76b1236 0x217c52448699b2e 0x1e8c1198251145a 0x1d841d284cb10d2)) (q (w 0x28c2128c3a5163a 0x1d8609b84cb91fe 0x9045a883670719 0x9461d2900304a2) (w 0x367c6be81ef0cf1 0x4dc2de81770026 0x4a2c12083d1080e 0x3e2451b438da51e))) (q (q (w 0x66a150c2a104f6 0x9047bb8251071a 0x3904590438d874a 0x4dc47f83a511ce) (w 0x3efc6a790d30806 0x16f40bb87b50026 0x3ddc7d98251026e 0x19e612083a50336)) (q (w 0x25bc47f8d7d142d 0x28a3d1c1370482 0xe9486a8dd31eee 0x35f486940a38482) (w 0x3ecc12087a31306 0x19e405181370b7a 0x44bc09b40a3871a 0x5dc4d48a12871b)))) (q (q (q (w 0x66c09b85bd074a 0xe3412083a51eee 0x219a0bbc0a31f66 0x28c7d981771306) (w 0xe945b140a38482 0x228462b868482ef 0x81c32290ad14ea 0x3c246be871319ea)) (q (w 0x260c5ae8c770882 0x100c1e88137145a 0x168c2038d8307ee 0x5de051825102ee) (w 0x16241c6c0ed1425 0x1c4c6a1872b208e 0x100c63b84411cee 0x36ac0bb80a304a2))) (q (q (w 0xfdc0bc925f1e12 0x3f744b7417784a2 0x18240b48f7887ef 0x2534105890c8cf3) (w 0x183c67347a3a1b2 0x255a3daca31129a 0x18046728f691f82 0x1ed63da858d0b7a)) (q (w 0x3394407874f1491 0xfdc6a78761083e 0x360c09b85bd074a 0x5dc0518251080e) (w 0x107c3da43f7847a 0xf4c1d2835708ea 0x9442038d8307a2 0xfdc11e81770146))))) (q (q (q (q (w 0x19e44ab43f7826e 0x4dc2de8ce50f72 0x101c6c183d107a6 0xfdc3d181770ec2) (w 0x28e12883d10146 0x497c6be83a52509 0x5de3dc824102f2 0x28c07e893d1459)) (q (w 0x2cbc09b81771f66 0x1a82051c0a31f66 0x7340e44087810e 0xfbc05741379002) (w 0x3842a680cc815f 0x8f4163834b1be2 0x15ec88b4177811a 0x23fc51d42518c5a))) (q (q (w 0x2a0c37d8fba8697 0x415c28643a596a6 0xc609a803087ef 0x20cc41c8a77026d) (w 0x1a8413d81379f76 0x3c5c2d991af1592 0x2a1452487551c2e 0x81c05183ef0c12)) (q (w 0x45c44a9819d01fa 0x280c2b39001146e 0x24440cf8241145a 0x19140b7898d1f66) (w 0x14b4555454d8a9e 0x16cc54886770022 0x153c2a68a471c3a 0x3ecc0b7819f0482)))) (q (q (q (w 0x153e54886768a9b 0x2a1452380630aae 0x254c7c5875b1492 0x28b4501856722e2) (w 0x19144c689110482 0x5bc0cf82070146 0x40c414840639f66 0x2a14523879118a6)) (q (w 0x28c50185671492 0x152454783411f66 0x2a1452380630a9e 0x3e2c6c4875b1492) (w 0x3c05186450a9a 0x40048b88953040e 0x9045168a030ace 0x26347d98911033e))) (q (q (w 0xae4350406382de 0x291c70e8a8e8523 0x292421e86571ed6 0x18c5578ab704ce) (w 0x3ecc0518953145a 0x5bc0cf824122e2 0x18c430f801080c7 0x18e26180628573)) (q (w 0xd062de81930d95 0x1c2c9418f591885 0x1d147f8454d87e6 0x3c222a7c6731bea) (w 0x19e639687950ef2 0x1174212832f1051 0x10965c4916b08b2 0x2aa40b48ecb1089))))))))) (q (q (q (q (q (q (q (q (w 0xd3417e46cb8ca2 0x1d3e22084728df7 0x3ecc1198ee921e1 0x39601180e48ec3) (w 0x1de610d82131255 0x1e565be8d411255 0x1e8e47d822d1219 0x1ed6114822f1255)) (q (w 0x1ee64a9821f1265 0x13c2414c58116e5 0x166457744f18b0a 0xfc22ccc4890dde) (w 0xf64626885322f6 0x1c7c71883e907ce 0x8b4677876b199e 0x2ce44b0887b076e))) (q (q (w 0x18044c180191e72 0x213c37380ed10ea 0x9ec45484d308f2 0x1a842448f1d113e) (w 0x3a14245859910f2 0xfc624189650906 0x42844bd8bc113dd 0x11e624186a110de)) (q (w 0x3eac395832724cd 0x2fa43d086450dfe 0x29dc423885111f2 0x21ec3b5842b073e) (w 0x227c4b0827b1e72 0x16044c18bc10032 0x226c0ae847909a6 0x27ba23cc4830d42)))) (q (q (q (w 0x46e400b47a19586 0x1940508f1703ee 0x1cac15b835d0e22 0x55c74284d3202a) (w 0x94c23c83531136 0x51c43c87a10906 0x25aa427d1171152 0x213e241884f01da)) (q (w 0x1c4434d84650e55 0x213c936866f1ff2 0xd4c15b44658906 0x497c0bc84790142) (w 0x3a1423285810b0e 0x21e43d0848304a6 0x11e443c4465828e 0x4052427c7a1028e))) (q (q (w 0x94c742884f120a 0x226c0a388790906 0x21ec241925f0f42 0x2e4423d425388ca) (w 0x3c4c3b580fd08f2 0x1d0443c86e70b6a 0x1d9c3af8c7f12ca 0x232c3d08e850912)) (q (w 0x1196241825312c2 0x5c20d85950721 0x18a42d888790dce 0x260c2328c7f12ca) (w 0x9541648e850912 0x120c12988cb05aa 0x262c79c89ee84a7 0x11e2129c48304a6))))) (q (q (q (q (w 0x95c25384d30106 0x21d44c1925f130e 0x120c3d0889b04a6 0x94e1d890528107) (w 0x8b43b5842b1875 0x1a8412989611e26 0x2f0492f889f0da2 0x259443786e71306)) (q (w 0x20c456848322de 0x12247428c7f10f2 0x11ec1f8889a8593 0x23cc475838f020e) (w 0x1c7c3c280fd022a 0x5e425386e7189a 0x122c92f82570d52 0x18043b5848304aa))) (q (q (w 0x21e404188ad10ea 0x41e2448e8518fe 0x262a12ac2c913de 0x260c12a82579e72) (w 0x8b484042558906 0x94c4b08083115a 0x120c92f8ac31136 0x12247428c7f10f2)) (q (w 0x4284561889a8107 0x497c44f80830d42 0x120c8b7886f1782 0x25dc13d86a08107) (w 0x497c12a876708f6 0x227c561889b095e 0x120c8b7886f1782 0x41c12b40838106)))) (q (q (q (w 0x20e4f784830106 0x3dd2083c87917b2 0x433435042538eb6 0x95e2cc887884ab) (w 0x4b5a083c013020d 0x15248d742c98cda 0xfc63da87a285ab 0x263a232c88b130d)) (q (w 0x8c480e41c5838a 0x120e5ea898688f3 0x30f22a4c4ff1241 0x15fc0d845958eb6) (w 0xf6046803c8363 0x261a2ccc443136d 0x3b414f47a3a336 0x1ed668a8986853f))) (q (q (w 0x460a427c49d1f79 0x84c67948678dae 0x5de002817690d3 0x319a438c6d910e1) (w 0xc7c06046d78dae 0xc7e8d089868183 0x14e22afc3070abd 0x3d6c4c345398c9e)) (q (w 0xa7614e898690f3 0x261a445c2311d9d 0x161c06b46e58dca 0xab63c882ac81af) (w 0x261a3c8c2e118cd 0x29c89544b18962 0xed61da86a0915f 0xd1c35048cb8ece)))))) (q (q (q (q (q (w 0xd261a486a0868f 0x1a82131c2630d41 0xd4c350433d867a 0xec61d886a086a7) (w 0x1a821d1c3a30d41 0xcfc350435586aa 0xaa615486a0867f 0x1a8204bc0970d41)) (q (w 0x274350409b8136 0x24604886a0813b 0x1a82045c08b0d41 0xa243504287850e) (w 0xa2e14586a08513 0x1a82132c2650d41 0x254350426b84d6 0x11ee23d86a0812b))) (q (q (w 0x1a8215ac2b50d41 0xaec35042b38566 0xade15b86a08577 0x9c2149c2970525) (w 0xa5c1de4271852e 0x27e14b809e877b 0xeda052c2970149 0xa5c1dc43b7852e)) (q (w 0x93e116824e852f 0xe640af83632309 0x37e21dcc429073e 0x9a435546a18bea) (w 0x1aac17a827091f7 0xb8c6eb490d8d4e 0x1d5c1da87649237 0x248604e84f4923b)))) (q (q (q (w 0x270249ec09b1cfd 0x8924aec9bf0986 0x2f8a112c3ef0c12 0x20c47d43198632) (w 0x232c4f749618912 0x20c48683ac92cb 0x1d9c4b289ef0912 0x1214362496593de)) (q (w 0x21ec244870b08a2 0x1b161f18cee890b 0x5144f790330b6d 0x49ba0a2c9650106) (w 0x27bc04181452066 0x259453588a8828b 0x645e0889f095e 0x11d448683b08b6f))) (q (q (w 0x234420f8357046e 0x228447b864314b6 0x5c2db8a751812 0x95c3b5864f243a) (w 0x259445484890106 0x5e3d0889b0032 0x21ec3a9890d04a9 0x20c43b89ef002e)) (q (w 0x5e0a288ad0912 0x9567f38f3910f5 0x22b400b89651152 0x1e8444d8257028a) (w 0x5163ac8484802f 0x32d200bc01713dd 0x642578cb92086 0x1e8444d83530762))))) (q (q (q (q (w 0x22a400b8875022a 0x12165e0889f12ca 0x22a400b8ea310e9 0x5e242887712ca) (w 0x5a06bc44901ad 0x122404189ef121a 0x13bc06b809e802f 0x160423d84f920aa)) (q (w 0x5c4b280830ece 0x5c4b040839782 0x6412a8876813f 0x22a412b809f2142) (w 0x27e5e0889f12ca 0x428406bc47b0ecd 0x27c456808310de 0x227c00b89651152))) (q (q (w 0x20e4f785bd1782 0x20e04187a11135 0x21ea04fce4923f5 0x8e46e14145828a) (w 0x95e058825586aa 0x1f12224c355213d 0x28ca242d17b1c4a 0x2db2244ca3d1782)) (q (w 0x194c7d645b78cae 0x271a3d0c68d0d16 0x21be5e0892d1f66 0x21d61a4833f05ad) (w 0x13fc4c192a11405 0x18048f544ff8a12 0x21de04e84f68a13 0x280c51084af22a5)))) (q (q (q (w 0x1976335865c90f7 0x127e378849f0d5d 0x15ec37883530e59 0x38402980dc9137) (w 0x29dc1a180f6913f 0x3de3f787ed16a6 0x14d4179803304e1 0x5043ff42f38d5a)) (q (w 0x15ec37882f28fff 0x18e043806285e7 0x3f7a27ac49d09e9 0x188418648a99a52) (w 0xc368e088a91e92 0xe4a454c1ad1a35 0x10a47d748ad87a6 0x1cdc7338e4691a3))) (q (q (w 0x2dbc3608e090dfe 0x1b22360c27b14ee 0x33ea262c4c50516 0x3dc47c544a5894a) (w 0x1a8c135888e8d93 0x258607689fc921b 0x2b3a4b5cfc31ff5 0x165c07782670572)) (q (w 0xae62aa905e81df 0x1bbc54b80ef0cee 0x165c171806281df 0x246648c913680c7) (w 0x469a4b7c4951779 0x9a41c7497387d2 0x25fe12c82b692f7 0x3e2a364c5970d91))))))) (q (q (q (q (q (q (w 0x25ea02cc05500b2 0xa424bdcb0d06d2 0x132a4c1c2bd20e6 0xcf416b44cb9e72) (w 0x2ce05981769317 0x45fa0bbc4cb1459 0x132e1978eaf0662 0x10be21787031ba9)) (q (w 0x9222a3c5472489 0x14943d7498d8eb6 0x1bd4848879317ca 0x188c02747938eea) (w 0x3c1a311c75b0ce2 0x3c08347af8e26 0x19c448341078012 0x1c2c262498f8022))) (q (q (w 0xb5c13182bc898b 0x4432131c28700ae 0x2a343954993883e 0x364c2cc49978e22) (w 0x2cc40e289009337 0x267654b86ef170e 0xaca4cfc0ed140d 0x20c56e828700b2)) (q (w 0xe2c0a1874906ce 0xe8c6088e570726 0x31fa02cc353080e 0xa2491549a78e8a) (w 0x4400a80829353 0x18ac30d89ab8016 0x31fc4ba89708c37 0xf243a288750d4e)))) (q (q (q (w 0x1e0c0838b31151e 0x51c4e043c98dde 0x1a9e1418e048c57 0x41c13482ad2089) (w 0x1bbc14741078f06 0x1bcc1a4872c92e3 0xac62b882b08693 0x30da4bac2690d5d)) (q (w 0x26be3ad866d2592 0x23864708b6b0105 0x234c04149b79b7a 0x165c9648dbd0316) (w 0xd220c5ce3f1a32 0x4ec3a580bd05e6 0x330437885b30a6a 0x15ec2508ea51e2e))) (q (q (w 0xc4205eced3046a 0xbce3858e691862 0x11da250d0a11471 0x43124edc2e30482) (w 0x4400b49e785c6 0x4372005c00b002a 0x165400540118476 0x2a00ac33318ea)) (q (w 0x19b47fc87b10ef6 0x8ec6ac400b8eb6 0x243c03b91408667 0x282487c9ff125a) (w 0x98c15a4287850e 0x1864334869884c7 0x350c2b889aa93d3 0x1c2c89383531cd2))))) (q (q (q (q (w 0x1ca429685b293e3 0x114478486250af6 0x1c5c3a3877d1356 0x1c2c893879d112e) (w 0x24007801688a3 0x3b4c4d5452d8026 0x15c430c89aa8c4b 0x9048278ed30d2e)) (q (w 0x35fc93486248c33 0x360412889aa8c4b 0x26aa128c2411afe 0x35dc7d5866f0cd2) (w 0x1a7429889aa93eb 0xad2298cf531422 0x263c005829508c6 0x19b495286ed05ea))) (q (q (w 0x277c7d0852d2536 0x16041a9872b0e26 0xbd61a6925a8017 0x14b637e82650d51) (w 0x5e0438091002d 0x7237ec1771431 0x172a00ec1090b4a 0x1ecc3a38ab71e9a)) (q (w 0x7924c7c75b0f62 0x41a42d783d301fa 0x1804575848b006a 0xaf4048808283cb) (w 0x29648b3833f04c6 0x9a458688c10266 0x28be2ae92609423 0x1dd495c86370591)))) (q (q (q (w 0x18de57289aa8593 0xac411a8ed11355 0x2d52158c66d0b2a 0x9a48ac89ab0ae2) (w 0x24007808294b3 0xd1c4c540098026 0x3e3d884730efa 0x26aa009c2331769)) (q (w 0x1dd495186230af2 0x187429745798eb6 0x26c8c8823909ee 0x1722297c0090b06) (w 0x1abc354848b0e9a 0x187430989aa8b07 0x19b427080090c5a 0x2a0c63d92e08b93))) (q (q (w 0xaf2309c60115d6 0x1844c1461d867e 0xcf492c40618522 0xaf219ec23b08ea) (w 0x4a9413286f309d6 0x32bc4d586710b3a 0x13ae3ad835313be 0x3ec22cec155242d)) (q (w 0x1614122400b8016 0x31dc389872b1b1e 0x9161e880a31af2 0x274490849d0681) (w 0xd061e0828b0982 0x26aa1e0c9011fe9 0x1d141798df50af6 0x18b6893866d1fe2)))))) (q (q (q (q (q (w 0x1c2c783854f1355 0x1e4c78389aa8a9f 0xd9c1c74793a546 0x9a44d48f9f05ae) (w 0x248600486a32126 0x1c7a4c5c3670715 0xaea52dc6e70916 0x512530c33f0512)) (q (w 0x26a47f582d706d6 0x424c13485e72202 0x13143ac879d0d46 0x1c2c6a1854e828b) (w 0x2482262c35306d7 0x453c52c81450552 0xaa689387590012 0x1b022f3c64b1281))) (q (q (w 0x173c2e687470952 0x1b0666d814b0eb6 0xb5a4a0c2311e61 0x10e441147518ea2) (w 0x26aa536d06b0866 0x29c63a3877b1aba 0x247a1b7c40f06dd 0x3182207c92d199a)) (q (w 0x4a0438c4a7386ce 0x5f440591b08e33 0x207a022ce8d008a 0x5f670791991cc6) (w 0x2a1683d846b0a11 0x1e3228dc51b10cd 0x18045419069245e 0x1e34012846a951b)))) (q (q (q (w 0x1804541861320d2 0x184c01290689533 0x1e1c3058866804b 0x3f40ad47878f12) (w 0x1bcc05a86fa9557 0x453c8108318956f 0x2af61ae90128633 0x1d6c7508dcd0c6d)) (q (w 0x1dec4d546378cda 0x19b43ad8ff90f62 0x41a472f851a9593 0xf8c54186010a12) (w 0x146e1ee8e448a13 0x2f9256cc8670f09 0x1d6c7b987930e26 0x45ec0a78fd68f27))) (q (q (w 0x396a56ec0a70f8a 0x1bc44d5877b0ce2 0x1c2c07a8319051e 0x24ee49d89aa95c7) (w 0x24ea14cc3e30531 0x462249dc70b224e 0x187c4d54aef80ee 0x3cd4951804f0c3f)) (q (w 0x1742ea4afd8eb6 0x9a415b4b05a27e 0x175402e80551617 0x9ac94a40558992) (w 0x25413582bc8993 0x9ae05b8448812b 0x1a8c84982890ea1 0x265a144c009229e))))) (q (q (q (q (w 0x1c443d6877d10ea 0x1d6c6418597135e 0x2431644498012 0x234a224c4490c5b) (w 0x5548fc47518272 0x4e609c8964932f 0x3f44b2cf171cf9 0x2c4e11889429623)) (q (w 0x2b562cb813b15a9 0x249258ec07b19e1 0x3a40d54b2181da 0x46b2074c2030402) (w 0x41920d5c6dd0db2 0x440c63f42038a5a 0x8cc171846c8dbb 0x19fc2128fac85c7))) (q (q (w 0x109427e446d8ca6 0x109632485630d02 0x19fe6b691cf1669 0x1b6036827d0549) (w 0x18e213ec35f1d89 0xd7e42a88590fe2 0x3e46dd856123f5 0x158621586530926)) (q (w 0x18e642d87d52049 0x36ec47c83010fcd 0x10ac32987050f4a 0x211c02082848603) (w 0x15044558a9d17a2 0x157424987a11ada 0x45ac8f88b351de2 0x12041ef842b04fa)))) (q (q (q (w 0xa0445a90bc850b 0x1a061ae8d6d1e86 0x2437786a30405 0x1346f588428407) (w 0x28da026c5b90082 0xa1417f86810406 0x28f4240827d07be 0x17cc2ff8ac313da)) (q (w 0x1e82101c42b0be2 0x2cd41d4855d1156 0xa161ea83df22d6 0x23e400e867d1c99) (w 0x210c4238d2f10da 0x419c2dc827f009a 0xdc414283011f5a 0x80c08485a5049a))) (q (q (w 0x17fc56189ed147a 0x158200ec42b0be6 0x1d742f2404d9ada 0x156c78f42038982) (w 0x13451b8edd0406 0x47c459a8ef10a6e 0xd744f68a3d0cf6 0xf7c04e842b0f3a)) (q (w 0x80c3408a368407 0x9341ef83d50682 0x24cc10d801d1406 0x17fc56189ed192a) (w 0x3fd4524401d8be6 0x17c4561801d0407 0x122c12c8898803b 0x2d4c08a8b7906fa)))))))) (q (q (q (q (q (q (q (w 0xdf622c885304ff 0x23e4182880901d1 0xafc381867f1b76 0x124a15fc65701d3) (w 0xea6329855d0e02 0x1aea2b0c7490f31 0x22ac45c88f91d2a 0x22f402686d28b4b)) (q (w 0x9f41ef916b166a 0xd744f68a3d0902 0xdc4142427d8856 0x28f413e8109049a) (w 0x1bbc832427d93da 0x2fec85e87691936 0x22ec369800905fe 0x17cc13e8301103e))) (q (q (w 0x86c4f68a3d0bfe 0x17c400e8ff51492 0x41943a2852c84fb 0x245fd86ef0f32) (w 0x22f402686d4850b 0x17fc2f9916b166a 0xf7c1ae89ed147a 0x3e2026c24d07aa)) (q (w 0x207c45d86d50cae 0xd74524804d0602 0x28f42ff85f30af2 0x280c00e821b13da) (w 0x26aa00ec00904fa 0x1c943a287151752 0x2b0c00e404d8e5a 0x13c79a8e16803b)))) (q (q (q (w 0x2bd213ec0090eb6 0xc0444e868b22d6 0x59c30b86530aba 0xc064f68a3d0856) (w 0xf1c1ef83d523f5 0x216c579845908b6 0x19245b888f911ee 0xc1e18388ce86e3)) (q (w 0x9345ff876914a1 0x158c13e8a490dde 0x7450980ed1406 0x10c41b843c78be2) (w 0x292451e828505fe 0x8b413e80ed1406 0x237a142c3cb1266 0xa1418043718a92))) (q (q (w 0x29240768a03078e 0x6ec3c185f104fa 0x284c1e58933045a 0x216200ecac3003a) (w 0xa161138c07097a 0x2922180c6ef0e4d 0x254c13e83c7a4ae 0x20a25eca130903)) (q (w 0x14b62cb81292002 0x17c44a986030979 0x48200ecac3003a 0x3bec523412187c6) (w 0x15260aa8ab8897b 0x180430491190979 0x3b0a00ec01d148e 0x2c7c6f944bd9bd2))))) (q (q (q (q (w 0x398c43984bd029a 0x215442c87f115e6 0x12f611683e3232e 0xc348048b9911bd) (w 0x242cb8ebd1c46 0x19f65888f108b73 0x2342340c1350b69 0x2b0c00e468b87c6)) (q (w 0x2cd43fd82be803b 0xf7c1ea83a91f5a 0x17fc2f9824d0862 0xdc607a8370857f) (w 0x180430491191df5 0x21947578af68d77 0x185e0b386170aba 0x158c249830715ed))) (q (q (w 0x28da183c43109f6 0xc1c30b85d706e2 0x28f412683df07aa 0x29242d1822d13da) (w 0x1aec523864504fa 0x3b400e8a030be2 0x291c2f8804e8927 0x28dc249875d0d76)) (q (w 0x175c1b844fb8012 0xf7c1ea83070c2e 0x13ec5248657049a 0x8b44f68a3d0d76) (w 0x124c7288a030b46 0x2292183c01d146e 0x11f630b847d0a32 0x124e42d87f70ded)))) (q (q (q (w 0xc4c47c8153029a 0x11f43b885db16e2 0x93421883d50752 0xc4e368807b045a) (w 0x17c4322827d1492 0x291c2d189ed147a 0xc1c00e8a030d76 0x17c43ad804e88fb)) (q (w 0x13ee00486bb148e 0x13ec52486570625 0x28f400e8a0308fa 0xc1c2d186bb13da) (w 0x96484a430781da 0x8b4501807b16ee 0x3a3a189c10d07c2 0x5e41898b4512d6))) (q (q (w 0x3d8a189c1bb0b2e 0x9f442c8a490b4a 0x1b440c487f50fee 0x27b451e8a0300f6) (w 0xc4c51b80ed045a 0x181c2fb83e1021a 0x291c00e85f1060e 0x1bbc28543078d76)) (q (w 0x2d4c57583138d46 0x4541168e870fde 0x13ee004857888fb 0x11f427d8c951491) (w 0x284c3018953146e 0x7435d8a47060e 0x35b423684ec88fb 0x1bbc5c091bf1492)))))) (q (q (q (q (q (w 0x2d4c55888591fea 0x3a1c3f787ed0fea 0x8b44f68a3d0be2 0x254c08a85ff0be6) (w 0x342441144ed8c06 0x3cdc732832911f2 0x9341ef83d51ada 0x13b427d8a49045a)) (q (w 0x291c4f68a3d003a 0x254c2ff85f30d76 0x11f41838a130c06 0x291c1e58480860f) (w 0x24cc35d85f11426 0xcd479b447d860e 0x2ea487c89110dfe 0x129c13883d31282))) (q (q (w 0x3e24524803b049a 0x1a8c84a8ff50dde 0x120607e85a3148e 0x20c0a589171e41) (w 0x64c3ae90010ba2 0x10c41e98f450982 0x292410d824d0cae 0x742f8848109f6)) (q (w 0xc1c49986bb148e 0xc1e23e860312a6 0x105464d846d1515 0x3214138885311e6) (w 0x964524848b0076 0x42547fa86ef1f12 0x27b451e801d0be2 0x180c4a986bb148e)))) (q (q (q (w 0xee51b830708fa 0x80a183c231173d 0x28f42f8821b057e 0x180c35d8a4713da) (w 0x23e215fc03b08fa 0xf546b68e652272 0x27b4126843107be 0xafc50184fb1492)) (q (w 0x17cc35d8a47003a 0x11f430189530bfe 0x303a00ecac30076 0xf8c80f403b84f6) (w 0x15cc2be89aa857f 0x3f4c21590ce882b 0x4b440ee862488db 0x147c06841dd968e))) (q (q (w 0x3edc2188b7f13a6 0xf8c49989ed147a 0x6ec0ee8a470ed6 0x2b0c00e8a2d1426) (w 0x15ec5388ff081a3 0x19b44f29039135e 0x165c2f880d11492 0x2b0c5168a131906)) (q (w 0x19b422440d1803a 0x458c429447d9492 0xcd429a84550916 0xf4c2f5891103be) (w 0x2d5c37a857b059e 0x14fc7db88df0862 0x3d820efc9331b9a 0x2d5c2bd840110ea))))) (q (q (q (q (w 0x246e6853f11be 0x3edc64641df83be 0xb3e561893301a2 0xb263ad85bd0591) (w 0x1a2c52344018012 0xb3c1648a488903 0x24561801d145a 0x34408a8fb70902)) (q (w 0x1972068cac31266 0xb262f586970af6 0x65406682c702b5 0x2dc4a1889f01ba) (w 0xd3c55582be819b 0x2a6a0adc44d064e 0x2dc0ad889f019a 0x274a066ca47089a))) (q (q (w 0x3340adc911042e 0x15ec3b5843111b6 0x19b432e8a490176 0x291c1f186450cd6) (w 0x8d434b82350592 0x56c04b826a8177 0x1974524876b0862 0xf8c11a86450cda)) (q (w 0x28b405d80d0819b 0x34656185f1003a 0x19143368dc51491 0x254c499810d07c2) (w 0x373429f89aa82b7 0x22dc499426b95ca 0x2b0c06882bf92a6 0xd3e4b585b4859f)))) (q (q (q (w 0x199c33580bd1425 0x2bea05ec26b0cba 0x1bd43968481864e 0x142e0a58ce089db) (w 0x1a4421884ed0179 0x9ac164865d040e 0x3442f880bd92a6 0x745618a2d059e)) (q (w 0x1e942a2922889db 0x20145588201008e 0x41408b81bf10a2 0x83421889b32116) (w 0x5e41f08a3d0c8a 0x13b45238611059e 0x11e56180d112a6 0x88c34a85871221))) (q (q (w 0x17c4023804b040e 0x291c00e8a2d147a 0x2b0c068895309da 0x26ac8938594808f) (w 0x40e44f285810af6 0x28b40238a4901a3 0x762f8801d1586 0x11e4e28601139d)) (q (w 0x2702082c3b10ecd 0x1bbc0264047808e 0x2d94493404d951e 0x4c61f68130837f) (w 0x742f890071399 0x2a3c3bb804c8403 0x1360048c4906a6 0x254c08684d11459))))))) (q (q (q (q (q (q (w 0x80656189330402 0x17c4100827d1491 0x385c95242cf9586 0x102e004840b1742) (w 0x254c10091bb1491 0x17c41678a130c06 0x2b0c00e89cd145a 0x8042308a468403)) (q (w 0xb3e5618a2d1266 0x13b62ae8adf2301 0x2c41fc8c9703cd 0x4fc003823715c2) (w 0x152c05a8588800f 0xd2439282fd093e 0xd4c20486f304ca 0xb5c0e8874e827f))) (q (q (w 0x1c4c3d4874d1ad2 0x1bc46a18965238a 0x110470b86710ce6 0xd4c2dc813f254a) (w 0x10e459a413f8012 0x478483f8a7d07ba 0x41fa0e8c15509fa 0x13f40e891e107da)) (q (w 0x6c486b41d182aa 0x157464741e780ca 0x55487b81d1095a 0x254a0e8c21506ba) (w 0x18045098609027e 0x17c45168201148e 0x744e682cf1492 0xc6451b413f9586)))) (q (q (q (w 0x28f444381d108de 0x280c499807b13da 0x4a941a684090b72 0x1ec33e41d18012) (w 0x180450985b91406 0x18244a982150be2 0x37402980a485fb 0xd5c00381b1016e)) (q (w 0x156c2b38911046e 0x385c338867305fa 0x17d430281d10c8a 0x16e4501801d139a) (w 0x18244a98933027e 0x180450982cf1492 0x17c45168201148e 0x3d646a140079586))) (q (q (w 0x1b4451b870b0a9e 0x4fc2dc8a03000e 0x284c4a982cf1492 0x80452386010c12) (w 0x17c45618a2d139a 0x468a003c009003a 0x4b32029c6670cd6 0x26b488e40a5891e)) (q (w 0x165c7e185b5069e 0x284c29f80dd8012 0x291c2f889530c1e 0x744e68007028e) (w 0x284c1088c8c827f 0x8ec63586251222 0x1c49985f1027e 0x2924269801d139a))))) (q (q (q (q (w 0x6c444d865c8363 0x6c6003801d139a 0x107c108815514fd 0x284c63583331222) (w 0x4a94224813f058e 0x17c426981b10cda 0x27341a980071266 0x45da09fc009003a)) (q (w 0x1604509869d0c1e 0x51c52385f11906 0x14fc02980dc8363 0x17c44a9860f1426) (w 0x27340d88147148e 0x32da06ec007003a 0x2cd413b832b1be6 0x29427284ad10c2))) (q (q (w 0x2d4c4368131086a 0x84474387ef0fe6 0x3f34635855b1222 0x1ec4f68a3d0be2) (w 0x182c2fc8933022a 0x37411d86251426 0x4fc3688147148e 0x744e681b11406)) (q (w 0x35b479740a5800e 0x2d4c5588131086a 0x27b474387ef0fda 0x74630585f9022a) (w 0xd5c05b83230e39 0x7441088911233a 0x1974524857b0de2 0x294322866b0cda)))) (q (q (q (w 0x284c0a38a47146e 0x4fc06e823b0c4a 0x27340d88a031266 0x2922052c007003a) (w 0x284c07a893b21d2 0x280c499823b0c4a 0x280c09f80dd014a 0x1c00e89cd0362)) (q (w 0x236c80b40079586 0x284c7e185b31e2e 0x1d1c3bb89530c06 0x1bbc547840d159e) (w 0x2964e685f11662 0x405c2e785e911bd 0x1c0528a46816f 0x1a02052ca2d003a))) (q (q (w 0x182450989530b2e 0x17c451680a50c02 0x14c34b40a5800e 0x183c50982410be2) (w 0x27340038149148e 0x254a06ec0a5003a 0x1c05280dd04a2 0x1e561801d139a)) (q (w 0x22144198a771739 0x3f2c455401d87a6 0x3872052c10d0442 0xd4c02686ef13c6) (w 0x1a342ad910e809b 0x29600380a50442 0x37624780711bdd 0x29209fc3d30389)))))) (q (q (q (q (q (w 0x291a052c95306a6 0x43411080a50db6 0x24cc516835d12a6 0x292420f8e18814b) (w 0x55410a84d114fa 0x4540268a128363 0x7445d081b083a3 0x6c64998a2d014a)) (q (w 0x26aa0e8cb951f75 0x3282100c6330c42 0x280c48890d70ace 0xf741f68822859f) (w 0x34c0fd868485fb 0x85450190d70ace 0x18cc4d540d39222 0x242dc91c1061a))) (q (q (w 0x37b4013848483f7 0xadc0fd80651426 0x9cc141833701a6 0xde4663882b04b2) (w 0x22ac88688270f9e 0x2d4c5758a770fc6 0x1fcc3fb841f0872 0xf741f687ef0fda)) (q (w 0x41fc0c18a7d07a6 0x11344f68a3d000e 0x55410a835d06a6 0x118452484c5146e) (w 0xb6c17e8bf2804f 0x38d40698439066e 0x2d4c53b87e31156 0x1fbc3f687f30fee)))) (q (q (q (w 0x55451e891103ae 0x350c70b40d39406 0x44346b48cf50e26 0x3b0215bc00906a6) (w 0x12640dc8e1701e6 0x110420480b501b2 0x20b40698237056e 0x280c87b927b0f7e)) (q (w 0x4440808a1303f6 0x1c01380fd022a 0xd741a9844d13da 0x29242628a37042a) (w 0x28b4499800908c2 0x9e0d88a47014a 0x9f2052c4310345 0x2bf2069d2a31c3a))) (q (q (w 0x22ac52386870c8a 0x1c3f787f70f96 0x28bc59140d98012 0x2bfa079c687237a) (w 0x22ac42d8639117e 0x1c40a687c701e6 0x36416281890082 0x28f400392571492)) (q (w 0x4341f0822d13da 0x19144c24041939a 0x495c343837d1492 0xf845df822d000e) (w 0x10450982d3148e 0x24cc01389cd12a6 0x16da020ca03145a 0x18d413e40f3800e))))) (q (q (w 0x1a1c181868c829b 0x1fdc54188591156 0x12f20d1c7ef0fea 0x1a1c94084290c96) (w 0x8b44f68a3d000e 0x22aa0d8c14d148e 0x291c1f181b1205e 0x27340798a49029a)) (q (w 0x15fc2f041b1945a 0x188c46f86f516ae 0x29243ad92a30eea 0xb4c1678a47192a) (w 0x1c0d88a13022a 0x280c51689cd045a 0x1b18012 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,207993875794555023565875363844),(3,14429167669),(4,163),(5,77077323003650212941439016),(7,5172623582533008652813464696520744),(8,1013431975707943069),(9,7121271961105254645893),(10,631418941572174998429397884981),(11,689131016530862120),(12,16711688264),(14,57126430913703445151424541),(15,56497869158019043824793587025449263124),(18,15385147560759206051845),(19,74961665925832063668625448),(20,128450877253388956818538501),(21,515044718053547161499015979150),(24,8301994201055870820505),(26,116561655931021),(29,11437553339481809395753),(30,7231862353554964619397),(32,614085967264447792976438403112),(33,127007486189734),(34,6003850754158260474279089695547413),(35,9298167936027263213632),(37,38388006936200201871032349),(38,1139547059462348840),(39,9408979023552426246306),(40,129659876868988179732037639),(41,1013432526470570197),(42,4990022472863265002272244128710696),(44,626462647500388965716274348072),(45,126457260597391),(48,8486398591398317195304),(49,7933059324528877953064),(51,239478005721006349672821270983615739864671376789094404),(54,89464348038160787060326407),(63,1927609368179474524),(65,9798992004),(66,110514207334535),(67,84121834545192),(68,631424380373024951038085087284),(69,110510113611816),(71,8301940153461960220805),(72,84121834528808),(74,905324691983474728),(75,84122371432488),(77,110510650499112),(78,110511187370024),(79,7748194942241065057763209997778960),(81,12953264180),(82,38386973855492675274539028),(83,67),(87,309517049491840147988773412893),(89,869289846107152517),(91,74962477582580656228229270),(92,58337054090517623159799941),(93,614086269680437691915061174325),(94,42041865961419186626150562867039445045),(96,477902587829124472164515381380),(98,47522051017481406482645613344060481540),(99,82209870648138796114214920),(102,41210631963679456762914054535006036008),(104,140202833838295),(105,1148557009845149909),(107,16710533160),(108,46694305980477348318807085912860893204),(109,62871743399174749788635270),(110,3579051196402100281349),(111,140202833731744),(114,25388807397082652425232390),(115,423374100778622995),(116,1728750012462785400515650242660890895220494952491670306844),(117,99135754568056224505733137),(118,1745097),(119,42208120870463834827391817792787521671),(120,8523382168584002486419),(121,7932671962178459705369),(122,15503909071),(123,695760084921348268584755077145),(124,4685936917165254262831),(130,16711688232),(131,9335047911177783246888),(140,1139537709519003701),(143,15717068780757343856017412),(144,37782031208724659899170840),(145,108210298305266003730644999),(147,84122639949876),(149,86321663205428),(150,117112150016204),(151,117107988783156),(152,11363757328498583478292),(153,86321931657268),(155,27807507699136989283721236),(156,959350843269857414),(157,117108257234996),(158,86321663090740),(159,139101711376445),(160,117108525670452),(161,117107988668468),(162,9408879919617584562216),(163,16980385985),(164,1139534415212847257),(166,9408979024651468054685),(168,3468379716619109343251),(173,614086269791118155807495561269),(176,14648255077280830267396),(179,2515281262251981731506388558430236),(181,2576140869556192473976843096408108),(185,3210003713942310035476),(186,38387896273771601955635238),(187,15033172055),(190,1002837821204430749560088313888),(197,9408852905719825555609),(200,1531277205459083332),(201,1040449724912705683),(209,695760084589329389408634708000),(213,210015244607553),(216,614085967264447812767983247385),(217,9408979024653011574988),(218,614083246664772770601980952628),(219,1950128462002274342),(222,29319919505389520752607257),(223,9298113859840010592280),(224,47833118318621),(225,940927521831035338323912990749),(226,139101711376572),(229,2398355985747843219478),(230,170427859386395),(232,4612235508163488948244),(234,1108007568822427783),(235,10330613570575056158737),(236,38387195238940657773453353),(238,1139534415213011101),(239,344406965955945976841462299991336267817013),(242,567632863249777280155096209878090454409301),(243,74960964882003268630421513),(245,71636972226331059244212378),(247,9298172439627897766044),(248,170427658084359),(249,2576128492271751832375075084115988),(250,1108012517094187143),(251,37780887443024900887068680),(253,9408956488511255027869),(256,121510330744989),(257,139104865714302),(258,47525620721578902731620965680362438670),(270,136353803935839),(274,37782916796570230849773585),(277,136903492878408),(290,631410175679274069262924529716),(292,9408979023550479835298),(293,139103321989173),(294,572010483352567861),(295,8052730660229118212312928069328921),(296,1013428126611644569),(297,1148557007630377122),(298,8301741978034784763944),(299,8301741978034516303912),(303,6247192627680624563893411040509956),(304,1315079681783144452),(305,460569311695856328558663598120),(306,11611185192),(307,999917328669024391),(308,11073388584),(309,1139534415682830551),(310,11611185204),(311,11074052148),(312,774709854475821097),(319,15385724014912761929753),(322,21103644608685959512247600496190365716),(323,495228912380657396922425835560),(324,9408947490107890761768),(325,127004801294376),(326,140204375875623),(327,8781713155605829156916),(328,828753601908244520),(329,126455045472297),(330,126455515504774),(331,1116998273119723561),(332,15975443353524182097961),(333,64685353494019278463475737),(334,314468810091766587698415312928),(335,1148557006690598964),(336,732935465365507164458017128456),(340,9408879932815079538728),(341,139104932773974),(342,76472712488368409553420340),(343,9408956494008477647008),(344,5172638440232512420829926620635289),(345,6789194543930004275240),(346,828759099600830504),(348,129757339050160),(349,828759099600601128),(350,828759099466383400),(351,1116978479695929397),(353,17614096561584327188257083269163991089),(356,9335169517714444837024),(357,15384998935372755279892),(358,15237582622516415488022),(359,614078711089628540780589293588),(360,1540284404982276118),(361,4612122914324849532953),(362,136354408931537),(363,102266259734690),(366,138555177050236),(369,58337681405927364815429672),(373,1008927826794635420),(374,105016045478050),(375,990909029835964564),(377,1148555909192614050),(378,123708548587693),(380,114362028630178),(381,8117414155484079988869),(384,139104194527408),(385,63144820480370397701593152072028954656),(387,7416298266895443984529),(388,32039744336102602649706521),(392,77078282337941328869294242),(393,102770059001130589956251673),(394,1013420430432927880),(396,140203236253737),(399,391859900986597405),(406,3800421132487279058966),(408,1819512527936544812),(409,68009198652316040866054301),(414,68009198652320438107217960),(415,11879702568),(416,1040449724912705576),(417,170430141259829),(418,102266460979345),(419,106114751766568),(420,13960060968),(421,139653412601943),(424,1139534415682773193),(425,12953460776),(426,11879456808),(428,2109610781212689651809977171755033),(431,97020208170713515693719577),(432,89462466222551896017911816),(435,12550823988),(436,12013690932),(437,140203236450480),(438,38388006895682650913644604),(439,801735851965055028),(440,1117019715812384981),(441,1866130252360779871084523250941964),(447,626472017524212373508851015732),(448,37782916652445147639054358),(449,103916265316404),(450,9408979025199747293346),(451,101715899752500),(452,76473265944737116312862772),(453,846777896962129972),(454,16644644948),(455,828760198978109492),(456,846774597487591476),(457,846777896022474804),(458,15237560097920201842711),(459,1148557008704118946),(464,123709823754400),(465,106115287646248),(466,126038375953625141144420405),(467,136902151184436),(468,38387195238936259928244256),(469,8154023877266649817113),(470,136901614051380),(471,14429650968),(472,136902151184424),(473,103372308125991632708026390),(474,136901614051368),(475,864792843481686057),(476,6287809440370020653111814417072132),(477,4685909891719199367190),(478,1116998273120534569),(479,71947041444919404058340413643203772438),(480,1148557008704274632),(483,9372062935482716561437),(484,9335065932173699252264),(485,1139528917520195737),(486,1387177410411536413),(487,1585336894333091865),(488,106115556941876),(504,1008889889078911009),(505,17114652870),(506,2398355981898344538134),(507,8302016735000147902566),(509,9150584977884982599752),(510,103916399468596),(511,139100906020916),(512,1148557008301645981),(513,106115557072948),(514,136905708019764),(515,139101174472756),(517,77078356169947575217561757),(519,93700237387182361523978262),(520,1139508573870653492),(521,139100905775156),(522,123709689569425),(523,7084410015748688412725),(524,1108009218089869462),(526,9298010295745312423989),(529,2535563673064374704558034179661849),(530,3568292112821534112499934936021202642653323305),(534,1148557009710866622),(535,14093884498193162969135),(544,1148524020670759074),(546,1139531663682060340),(547,17047224511),(548,9408852909568250519592),(551,4686035980413332357142),(552,9408879932815147802814),(555,4686035991409254072349),(560,572025878662783001),(562,4685909891720541683777),(563,572025878461456409),(565,490931946432856068),(566,38387195184885366476054557),(572,707149264204210309),(573,136901613223976),(574,9150598488687891169320),(575,15385147560759206092853),(576,53498103757207935801098269),(577,12544222867120810532889),(579,139102449238040),(580,876646),(584,154484739457046),(585,589390163151597349977310011418315700977670),(589,959382182840967301),(591,14295867556),(592,76170812696489731849265177),(593,119860593197189),(594,968391028141760564),(595,954875284611965060),(600,32039744336102603455168565),(604,10330559509787341668357),(606,170158797699029965600570773317827646890009),(607,16980295766),(609,14295834777),(612,7859020120265487065128),(613,122112945239820544485171238),(614,631424986976031819071848169606),(615,1035941177416278150),(619,2150190459932442673652468245798932),(620,1013430875927552145),(623,1144053407936053374),(624,123709958095049),(627,136353804181589),(628,487786762452263784792686043161),(629,77076954005713945317621800),(630,314473646016451016044577366048),(632,905332389907210385),(633,84627943648315083336130577),(634,110514207260805),(637,1148557007630442653),(638,15053020595190753755202),(639,9150584977888606601288),(640,1387141674136117293),(641,7416311779893550694533),(642,1148544912331382946),(643,932334193106534532),(644,1032479775274921298433243725868),(645,5571488714146567331869),(646,119860593524838),(649,4990042279903893536822650238845076),(653,1711436584052023349),(656,126034501605920164077404172),(659,64986551926765506207555719),(660,31132533264378840922398740),(662,8523364153081954738308),(663,68010268676076049458667560),(664,8744770119065946103968),(668,1062190941012775680964485652501),(670,262463237744553761983627837444),(675,129756265242800),(676,292766964483620889),(678,9408879926766961434786),(680,519972560360672176513188297011923326976044),(681,68010010372119423100321844),(684,8781663611061588770958),(687,115465624213968196416708655),(688,1139540462862303411),(692,262470492148165809933201719312),(694,64080447601123426092523545),(699,1108012517094465743),(705,102767402377213166832230452),(713,1540300897656692758),(714,1148544363515273416),(716,1148524020469530799),(718,1261061227682373657),(720,136902620020800),(726,69521536667094724982136992),(731,572010485164548121),(733,1008922871139590228),(735,8376949633909195151592244694401028),(737,69824827531317),(739,1441187619047546897),(740,1148541614467653789),(742,122060220711062),(745,1013428127551529110),(750,1531276106215890964),(754,76775866352537745550262422),(755,3791270979592596917580692225043878778885283846),(757,9335169517714109235360),(758,76776087812551869449257115),(759,170434436251698),(777,15385147560759206051860),(778,136902083592256),(780,1013431976244813977),(781,139103322218702),(782,828758549710569512),(783,1139532216055480524),(786,123709488275616),(789,1139534415010627648),(790,140203236532439),(795,140204712927447),(797,1022420481855356980),(798,391859901187727385),(799,139654621479124),(801,12986944728737324933137),(812,65803925514002631188525785215066701853),(814,1117016417613045964),(826,572010484829003829),(828,9335115465171255394466),(831,519972560299817519759766127567471764783148),(833,12987079838376689000521),(839,4685887372619134738452),(848,1585335794821455904),(851,6896281739663130883595462037004308),(858,519972560624336073418192845337930704044076),(864,8377402766209709143993090568527913),(865,255044967753962747923567861785),(866,4686035995257544810528),(868,74357424376964631934189702),(869,3579060197555651739662),(870,8265145769249046364316),(871,8781690632659889864870),(875,4021795574921199894572),(878,1139540462862303396),(879,26296534932603932594405401),(880,4685936918815998222361),(881,20771337592410081520240230993746149422),(882,3210116314928714588185),(885,558506281070346284),(886,112713432309933),(892,1108003719121936531),(893,8707732500884695056524),(894,15034138720),(899,1648378493358686254),(900,1765480330611507246),(907,1148544913673674942),(908,58488567378209362339718681320772436000),(909,257513593465923039463133675537),(910,1144045712428351662),(911,15385147566806989971524),(912,562979092425809942),(925,27808430027330176501858324),(935,77076142290418560287391904),(936,118211795427461),(938,140202431144086),(944,64987179264699843069812885),(945,1396185707835703318),(950,4612122919274396745760),(956,123155503390753),(959,4685765755087962161160),(960,126456656355462),(963,940872213290140359027742588972),(965,15168282825),(967,9335174014165904039988),(968,32947139699609123953328177),(969,1148557007630123060),(970,1008892088639037473),(977,1878068120661958733),(983,140202431144111),(985,140203706269886),(986,4685909891720541544477),(988,1116978479695929377),(989,1751936540138848260),(990,1769950938648330244),(991,1787965337157812228),(992,1121479874461474857),(993,18135842793220184280825864),(994,1823994134176776196),(995,1842008532686258180),(996,7748326147773932134452),(998,188574768013409),(1000,11363433067675876794373),(1001,37782326446705681499455508),(1002,3547445),(1003,1121513967912951894),(1004,1769972931565568044),(1005,140203236540614),(1007,7933005263191407755399),(1009,3481873),(1010,1013430875927584921),(1012,139103322153120),(1013,12987079838376621506589),(1016,3449113),(1018,3514649),(1019,3547417),(1021,3350811),(1022,3416349),(1023,7859182271294428389428),(1024,3514653),(1025,3547421),(1026,3383583),(1027,3514655),(1028,3547423),(1030,3252517),(1031,16711360564),(1032,14905541226988472623148),(1035,13023869716791220813832),(1036,3481897),(1038,3547433),(1039,14942340130748496445506),(1040,139652204519508),(1041,1783483730447679532),(1042,846777895284269108),(1043,1819512527466643500),(1044,139104194666697),(1050,382841706011475997),(1051,4612100396326377136148),(1053,421967749342159461738097653846165642330116),(1054,163285999861785),(1056,69952773394358380187920401386791182358),(1059,3547447),(1060,1139547607807819828),(1061,139103322054832),(1062,38387453493361539474243616),(1063,119860257423493),(1069,3547457),(1070,3468379734762661847065),(1071,1116978478018699361),(1072,119688268305299409180672066),(1073,828752501322965044),(1075,490934144717930540),(1076,175926222913561),(1077,3449161),(1078,3481929),(1079,136896043286552),(1080,33551455035463848864268334),(1081,14610298737421724516418),(1082,102266460979240),(1083,936859236700463144),(1084,3210116292387920879638),(1085,103372308125991632708026393),(1086,38387305766268417840873500),(1089,1117003218775326857),(1090,1387155418501259293),(1091,1116994422614433833),(1093,522459663867091640850098307217),(1095,124259109470341),(1096,572013783364026409),(1097,139104932864213),(1099,140204511649982),(1100,16980148388),(1101,123708817023016),(1107,4612122911576070422557),(1108,7748474770410060284051),(1110,828752501322260532),(1111,3910993494593413103620),(1113,1139534415078768788),(1120,828752501658509364),(1123,11806479192864682352657),(1125,16711360552),(1128,292766964684947476),(1129,118211795386501),(1130,391848905266298909),(1131,1040455222470844551),(1132,3468379739161513762841),(1133,1117010915356762244),(1134,123709822853153),(1135,136354073264332),(1136,1013428127148482706),(1138,4611978786491584528416),(1139,139649050722388),(1143,1860056471401144358),(1144,1139547060267884750),(1149,124257967702056),(1150,702640713217089569),(1151,1040471),(1152,1139537714150539464),(1153,4686036001307006148633),(1154,69827377684533),(1155,9408906952763778801826),(1158,127007888285736),(1159,84633293776101446645497878),(1164,31435871780650793260458025),(1165,77076142236367667170844712),(1166,136903627317288),(1168,74357461256934832571056168),(1169,1148557008704381135),(1176,2535563670948496279326200072478766),(1180,28412966809682178847457300),(1181,140203236532430),(1182,905332389907144744),(1183,69824827506726),(1185,7563957791726800871560),(1186,507587455961990950708201242668),(1194,4685864848026344169497),(1196,93397821505356625523253301),(1197,1945624866401779772),(1198,864775246732394560),(1199,38388006922706995980443689),(1200,123159597285448),(1201,1176501089039917271056484411686916),(1202,8117549295362765340820),(1203,959382183109435545),(1204,4612122914324513988633),(1206,76774168810668620150808601),(1207,13758963848),(1208,9335124485016370446388),(1209,4686035991409253941277),(1210,129755525840936),(1211,3837386685926659637273),(1212,127008694264009),(1213,689132116713570344),(1214,77078282130749906077515828),(1215,792724803009445925),(1216,623989487689469876100127727749),(1217,8486331026406911295528),(1219,8322211925),(1220,123709957546129),(1221,846779546632224820),(1222,9408979006508049604770),(1223,9408875427566387265726),(1224,9408979024647776108616),(1225,869298092712796223),(1226,5172638438418754747518206948327572),(1227,153933574250504),(1228,1040449725382860933),(1229,77078319028741654399123509),(1230,1139537713546404002),(1231,139652271947848),(1232,463918595274326057),(1233,10330505473188882989061),(1234,990909030104014900),(1235,16980598948),(1236,1108012517094187048),(1237,14631420108),(1239,77077507516134644034158792),(1240,67402226679026490905428000),(1242,572025878663045185),(1243,1148541614467653785),(1244,2150190459327278751536607739977749),(1245,136354475008087),(1246,9334921800491069620384),(1253,130855843930257),(1257,38387896201692564689485856),(1258,423386198090915860),(1259,16980590653),(1260,170430141308981),(1261,8301904131263286157352),(1262,4686036002954126204957),(1263,140201625723056),(1264,4686022485558174384160),(1267,8301904132362797785128),(1268,9408852907918848819360),(1269,38388006895682650913603616),(1271,136349240836228),(1272,1148544913673560104),(1273,15237379929192538488851),(1274,1148541614333436064),(1275,1117016417478754461),(1288,729669461564882984),(1295,8194885793540530675556662273974297),(1301,1711436585126027349),(1303,1585320401323024457),(1306,10330568534581466963993),(1311,1396172514904227881),(1314,29319845686869884097708052),(1318,131406069620886),(1319,175926223011869),(1321,4611978786491584479254),(1322,2892057),(1323,240188780772654411993527296020),(1324,9408852907366608699432),(1325,15385652018895737552981),(1326,210015244755038),(1327,1540282755446382614),(1328,1040432680737505320),(1329,115465033918153988346748953),(1330,3579060206902842753046),(1331,28412966809682178847457288),(1332,436896997308571656),(1333,1540284404713701401),(1334,119695093600579740726640644),(1335,1387155418501259289),(1337,9076816018191838306356),(1338,3383639),(1339,3383607),(1340,2547993),(1341,154485544861718),(1342,2287634973514098982932),(1344,210015244755041),(1345,3416445),(1346,4650222623862509807152185874222300039483899908),(1347,463918595878305799),(1348,47522051017484428944849675546773340177),(1350,126043946487514037456699436),(1351,16980590812),(1352,16980336853),(1353,1013428127551463569),(1354,140202632405182),(1355,139101174374562),(1356,126035128817739416782471212),(1358,1589840493758890006),(1359,53332488675393),(1360,9150274186628532019249),(1361,19647332235236435579535368),(1362,138003474981012),(1363,1139540462862508180),(1364,170430141284405),(1366,120410818715796),(1367,1148539965200285846),(1368,3383679),(1369,3137917),(1370,4686035995259021279292),(1371,7121289984300595519633),(1373,314474552489432276285918773270),(1374,1387177408263987241),(1375,1013428127953821748),(1376,255041944922882352690147565590),(1377,2040023),(1378,101715093749800),(1379,391848905736101913),(1380,1148541614467678398),(1381,130306355986516),(1382,16711139414),(1383,139104798736604),(1384,140204712886460),(1385,11437553330685716373529),(1386,968391031631585332),(1387,3210116313280856506393),(1388,940872213290171893021227204652),(1389,3579082729298825060374),(1390,1002816060207582238714305232900),(1393,9408879927317521399849),(1395,31435871731112847163596822),(1396,2548021),(1397,3416405),(1398,29319919527918515347783700),(1399,1480779323962796200058800211902473),(1400,139101375791268),(1401,3514721),(1403,572010484359241776),(1404,4685765761686911189012),(1405,25692072022792769380810781),(1407,11806353092076257116189),(1408,101709120864280),(1409,3449173),(1410,4990042282019698233650276585496711),(1411,1927609368179343420),(1412,47189744013587044282383003896950980625),(1413,792724803009544232),(1414,101715093651496),(1415,1139537713949221070),(1417,7563957790077264994440),(1418,4686035992508765798425),(1419,123708548628616),(1420,2629943),(1421,64383048216109430539526196),(1422,1261048030589878297),(1424,117108189495320),(1427,227053312294950),(1428,123709823721632),(1429,12986944724889437282336),(1432,16980345020),(1433,139104060145843),(1434,262470492037476332793191841836),(1435,68010231719514967267852372),(1436,16711868600),(1437,846777895552704564),(1438,4685896368825353682976),(1439,7933005284632488460420),(1440,13023815693936053395461),(1441,1135044007644086396),(1444,1139534415615606868),(1445,3991977687542609296293890848450006720660520964),(1446,4686035998008136040480),(1447,1139527817807241364),(1449,3416373),(1451,139101979771037),(1452,138546787024920),(1453,4612068869480053645341),(1454,954848891298914397),(1455,29319587432472646057697300),(1456,3514709),(1457,17114800312),(1460,2150158272886700134584116373004294),(1461,1013428127148482695),(1463,3383655),(1464,1720444883154198590),(1465,16980492496),(1473,139104798605500),(1474,10920936402532599889945),(1476,11806488200064071442464),(1479,572025878662881333),(1483,14020097521897922011165),(1487,7416311777694326096017),(1489,8043748802220925706402),(1491,38388006873149807557754918),(1493,76170813038783645434060825),(1494,1396185707835703334),(1495,1855518784765788192),(1497,117111746961556),(1499,2629929),(1501,124259109773476),(1503,13023838211936069525533),(1504,2040039),(1505,139102516822221),(1506,1585320401457348673),(1508,1724930340168548422),(1509,1441221704109391904),(1510,10330613570576129925142),(1511,257520848017045989606123896840),(1515,4686022485557972975654),(1518,138555176222816),(1519,32039670540121858879045636),(1520,6973441285742551375964),(1521,95668719894569),(1522,1139514621251829812),(1523,3449129),(1524,1720444885033271361),(1525,1544803399852851260),(1526,4612122919274396909628),(1527,37783433305410893599178784),(1528,936859236699774985),(1529,169328817643556),(1531,28412966877232324765974536),(1536,4612100396326712680468),(1537,175928370536496),(1538,572025878663102544),(1539,11806488217657465602077),(1540,3514711),(1542,9335178518313542369437),(1544,959370085729984564),(1545,12544222866021097578525),(1546,7416311777694326096007),(1547,114856734306271119425634364),(1548,1711437685778513980),(1549,572025878662758438),(1551,1139533865390080096),(1554,9334881253798960111668),(1555,869291495843684413),(1556,4612235510912603635741),(1557,19647332235247982129479712),(1558,19647332235247982129446932),(1559,15385021453372368724041),(1561,4686035992508765741081),(1562,423386198426787893),(1565,37783433354935644885319712),(1567,3468379744108309430294),(1568,3468379737511440990233),(1571,10330505479785952755729),(1573,4612068857384486019092),(1575,1531291499445788692),(1576,15938549880221713530900),(1578,869298093920936096),(1580,1585336894333091869),(1581,13758963876),(1582,262470492295739760873408970758),(1583,562985691106295840),(1585,4612100396326712680473),(1586,15385147574503101579341),(1589,1013431976714281105),(1590,1711498158918287452),(1591,9298276022415903858738),(1592,1148557009710989502),(1593,38386973855493776128262164),(1596,1148554259522642124),(1598,15385147558010427047996),(1599,16980394148),(1601,123709488275657),(1603,391847256468660244),(1604,1391682108208332838),(1605,11363577184513824161817),(1608,1860056471401144342),(1612,1878051627853185044),(1614,2398355975300804952081),(1616,29319845686869884097691656),(1617,228702579736598),(1618,1396172513494769689),(1620,864776896871931929),(1621,1720444882952634419),(1622,2287567419519688425480),(1623,13758963888),(1624,8523364153085175996551),(1625,170432825442329),(1627,257506036793998641153001570312),(1629,12987070831177568067609),(1630,31435871731111196553953302),(1631,37782068079683264107937804),(1632,123709353992340),(1633,27808430166941764950343700),(1634,227806659927586938473215590408),(1636,381133865048005235161358487813151174836228),(1640,10921215611965601529864),(1641,77078356160950272976724130),(1643,846777894210412596),(1644,8215069157966257656968425051930630),(1645,1396172512890789910),(1647,6653175107998081659942345816719368),(1649,3468379745757778149401),(1650,139652338819167),(1652,1860034479557951510),(1653,1071971073745354917),(1654,68725181423645),(1655,4686035995257544867872),(1658,140202632265903),(1660,170428664692761),(1661,968391031027605556),(1662,1711436584052031539),(1664,29319919505397767626555414),(1669,7416419867934143488133),(1670,8523538517),(1671,292766964684996637),(1672,14362550358),(1674,572025878662783005),(1676,1148541614467752086),(1678,12986944728738600427593),(1679,15089999660526313381934),(1680,563003285574426689),(1681,1139511872674177076),(1682,11806353092076122742801),(1683,136903627644980),(1685,828760197904244788),(1686,3210012724991264759828),(1687,2398355979149968146454),(1688,154487222706229),(1689,153935990169608),(1691,11806479192864883712025),(1692,1720444885033214017),(1693,563017029335293981),(1694,15385147558008749203492),(1695,436896998315434009),(1697,15973589168),(1698,292754868647698440),(1699,571992889354297352),(1701,89464347903039054343880729),(1702,12618144960200697258009),(1704,1022420481855488052),(1705,77076142290422957662797969),(1706,1022418281489924148),(1707,12544348966810663755796),(1709,1139528367697264668),(1710,1040455223410835663),(1711,1108009218089869510),(1714,3468402264857574031380),(1715,900799093062967305),(1716,869298643609600157),(1717,68009198625294443101831325),(1718,314470321470415540720478142508),(1719,572025877991792678),(1720,828754151395762311),(1721,3800443658184346378260),(1722,391848905736077344),(1727,123709488226464),(1728,1013430327111319709),(1729,138548733771828),(1730,19647332149671341664157713),(1731,990910129816936500),(1732,138003139313814),(1733,139102449246292),(1734,3468379737510031597576),(1735,130856984846512),(1736,391859901187923993),(1737,1135011021691519029),(1739,16980590780),(1740,1035945576267300947),(1742,609136323133138821465012076679),(1744,1139542110049198132),(1746,9187347846801478811700),(1747,68010194789996373361197108),(1749,140204444229684),(1753,9372062935482716618805),(1754,31133049957880832490545174),(1755,1139540462795194525),(1756,1022632168038130917407990292518),(1759,14362534021),(1760,1391682112235208764),(1764,314466089824141939459355779092),(1765,1139516821281816738),(1767,968358592548855860),(1768,135255434059974),(1770,1720444885033402430),(1771,77076142272404161106780313),(1772,9408947485158747242658),(1773,38387195238940657974779945),(1774,139102516814029),(1775,138004548583588),(1777,170430141308966),(1778,11843278096073809510436),(1779,7047444454062500708488),(1782,27808430103891370167140360),(1785,1787965337627713540),(1787,10330361346456203501573),(1790,15053034108739421585474),(1792,38388006895683750760792096),(1793,4685909893919564873760),(1794,841831266642862133021270769670),(1795,170428463259667),(1796,13208337187768711561257),(1797,12987079838376621940768),(1798,1148557008100319422),(1799,1585320401255964704),(1800,123622995615123215392964633),(1801,46525130010744942251767835077227315225),(1802,314466089898014508338383159316),(1803,1148554259388358860),(1805,3394583749617892139028),(1812,136903627317300),(1813,1720545490481061935),(1814,9334921797191997907104),(1815,9335065929424986906676),(1816,1261030437799796743),(1817,10330505466592283009046),(1819,1261025489527685125),(1821,12987070831176964505632),(1822,4686036000755102949417),(1824,7859141735599247138868),(1825,208915598762076),(1833,11216408561937858002960),(1836,170427591024662),(1838,10367633169960086642720),(1839,1711436584052072507),(1840,71947041447395284874866505534908137497),(1841,1585320400450560032),(1844,140203236393136),(1845,214020291254243630300654520572190951057104303491694596),(1846,1121513416210718772),(1847,63169953166600872457928726),(1848,139102516387892),(1849,980563363679048018061489979436),(1850,11807060257823269552153),(1852,130857387614409),(1853,140203236450505),(1856,115465402853049207104331808),(1857,11806488233050628382752),(1859,84633957858827069777190932),(1860,1441220604597854240),(1861,841883854657747412419073966085),(1864,139102449631420),(1865,9298118361792853803060),(1867,3468379739159299039239),(1868,14093884496543492988990),(1869,999917328803684502),(1870,210015244632123),(1871,76170591758968490734878868),(1873,46733606690841),(1875,14021056788617746849869),(1876,136899399237656),(1877,127008023109798),(1878,1589788262325731336),(1879,14905446628855839596585),(1881,257511175503540295367743766536),(1882,1711471770773463132),(1883,1116978477883990077),(1884,136353469243408),(1885,139103321694260),(1887,38387896273750158592942105),(1889,19647332235236435579551764),(1891,1139547059999326365),(1892,1139540462862303419),(1894,9408947485158948569250),(1896,123709957972128),(1897,123709353992352),(1898,1117003217700716560),(1899,571978045544669192),(1900,1139547609151111352),(1901,12987449133546267705376),(1903,136354073288905),(1904,1387177409069359124),(1905,572025878662660121),(1906,16980082875),(1907,562985691508899862),(1909,314466089898014505589604089878),(1910,4685909891720541642777),(1912,122408425186410819356295234),(1913,119688342092277903713206338),(1914,38386973864499874327928857),(1915,2109531549725444853037173026586632),(1918,1148541614803247264),(1920,7859141725703172726920),(1921,12987070831177568526368),(1922,12987070831176427241489),(1924,106115355779234),(1926,7859209280796557885492),(1931,119861063303365),(1932,954848892909838389),(1933,968388282584014983),(1937,31132238211055851418157078),(1938,117111142899764),(1939,314468205850118609733897420808),(1940,614076292537053566372701347893),(1942,8523395679379461947524),(1946,140204712829133),(1947,572017632325673008),(1948,2089209),(1949,435579043897361968613270922097335309008913),(1950,1004350551364214837),(1952,170428664791065),(1953,1396172513696170031),(1955,421967749342159459622477478531062644752388),(1956,140202431144134),(1957,309517049491786097645614063637),(1959,106390084249001693230407705),(1960,106389051217826614702506001),(1962,170432825565209),(1963,1139534415078654100),(1964,1148544911525945506),(1966,9150490364358582894632),(1968,13960323248),(1970,29319919527919614859411478),(1971,5608481308422950846488),(1973,38388006895683748747452445),(1975,3579082729299630096406),(1977,17114833084),(1980,309514329740872988338164072470),(1983,15168020532),(1984,1139531663682060445),(1985,28413151353713248545513494),(1987,15839584420),(1992,1148557007496118429),(1993,1148557007496159389),(1994,1540300897388216345),(1996,9408979025201693458618),(1997,120960709206212),(1998,1148557009912316094),(1999,1017930077441392789),(2000,129757473218736),(2001,1148557009844822118),(2002,1540353673946374166),(2003,4612122917624860639254),(2004,114859759342597481028755488),(2005,123709957939360),(2006,123314344747336099095494722),(2009,16711688345),(2011,136349642924065),(2012,9113646445497033195572),(2013,169328817643540),(2018,29319587400947447055491097),(2019,12987070831176628543513),(2020,16711688244),(2022,8302034753246813757597),(2023,1139511871331786804),(2024,1261089810957910024),(2025,1387155418836803613),(2026,9334737104521325355032),(2027,10330613566177009647636),(2028,117110337478708),(2032,1108007568553976006),(2033,11806479192865823432736),(2034,117112150016197),(2035,4686035998007800373273),(2036,1139534415614607388),(2038,9150598488687086141597),(2039,2150098845719558013830939430526982),(2040,140204511650014),(2041,69823399128566814393819289),(2042,17114833116),(2044,140202833731774),(2046,139102516682909),(2047,9334881261495541506100),(2048,1040449725516685447),(2053,1441221704109490201),(2056,9335178530960543547549),(2059,1108003719927685270),(2060,175926223011865),(2061,15503720512),(2064,17114652807),(2066,96725429056282854917668884),(2067,3210116313280252477465),(2068,232759023736076107084845989908),(2069,373821311207809031),(2070,3210026231941050900497),(2074,1139547610023633044),(2075,76775276061225488577929269),(2078,227057674985566),(2079,1013428127551135879),(2080,1013429776416292997),(2082,16980082852),(2084,38387896273771601955659817),(2085,1013431426018943123),(2093,140203236311206),(2094,9150274191577006022788),(2096,188022595969049),(2102,4685791280266009736590368900677657),(2103,1860038328989499417),(2104,262470492369558262365773406226),(2106,7896071240446439505981),(2107,1585320401457192977),(2108,1008928926910300366),(2109,15385147558008279416877),(2111,2213847997219260776468),(2112,562997786539630624),(2113,1144051207502807064),(2114,1265559328745046038),(2115,3800466176181677662233),(2116,31133234447846165530746900),(2118,69824827408437),(2119,262474421489161483201370275844),(2121,15503564852),(2122,16980435108),(2123,11474370266987869519910),(2124,1265581320588238870),(2125,40878264097695866566059366890449608712),(2126,462804790350056340991316879557594156417028),(2128,463918595274252313),(2129,12986944727637813633041),(2131,1148541614467260561),(2132,1540282755445891091),(2133,1013427027637182621),(2135,14227914836),(2137,2693517391279912386585),(2139,227055661408321),(2140,140204712976574),(2143,436899747228983361),(2144,15237506058024618049574),(2145,68310360011387797246804053),(2147,12618036865013211799574),(2148,2398355973651537510408),(2149,529902414568618331010683641881),(2152,8227639708527095914504),(2155,1117002668414541833),(2157,17047216301),(2159,3394583751267159580692),(2161,1040455223679312073),(2162,462804790350056340991316879557594626301958),(2163,113812943798447),(2165,1261055728781828104),(2166,1585320401457225760),(2168,1116979029519540358),(2169,1261030437329993735),(2171,3800358069446904061959),(2173,6247145584145743035067464222392326),(2174,1148557009912447198),(2175,136905774579814),(2180,262470492037476332790507159556),(2181,122113314174702018139258909),(2182,869299194304897169),(2184,76473265962750964663812252),(2185,11806208965891655467037),(2188,563003284097769497),(2192,1648378493358686257),(2193,170978420686877),(2194,292766964483596310),(2198,1121513967912140825),(2199,139654620438613),(2200,1108016365720846471),(2201,828750302635253896),(2203,1396172513494868009),(2205,1261021640901402632),(2209,84627943648308485461057558),(2210,28412966764657727915630612),(2211,572010484829167681),(2212,983009018693486852242999001106),(2214,123709823656081),(2216,1860038328989302809),(2218,9335007370531914924084),(2220,13758759076),(2222,7933059319581075726472),(2223,2535563671855448907461402672087084),(2224,1139537163924963430),(2226,8302034749398522790045),(2227,842263300809064500),(2230,314474552710761668426827472944),(2233,170436315299878),(2237,14942245541958624911366),(2238,4686035998007800348697),(2242,2150098845719447346883892655210500),(2243,1000352269719158943043914375200),(2246,46525129998359798723265975957856714777),(2247,1013430876330533017),(2249,262463237744544753136515039236),(2252,12986944723789791436832),(2258,11806353092076256960529),(2259,38388006841624610166013981),(2260,882806693041438772),(2262,1720444884832075841),(2264,732948758678933967724783665156),(2265,572024229395660865),(2266,123708548628676),(2267,2150158270771006118245676664365097),(2268,1148541614735728785),(2270,12986944719391476154397),(2273,130855843791021),(2275,11363433064927097757716),(2276,1112490274037334068),(2277,869299194036617249),(2278,1148556451766411303),(2280,37782510914157413711192081),(2281,140202094542912),(2284,25388807397082652290990086),(2287,51176616625321926943295184909249953798),(2288,15089733919008555704326),(2289,1116984526607818884),(2296,14905446628856040955950),(2298,1117024113858846924),(2302,66497856775238581576958099),(2303,1715941281379090457),(2310,462816753787436183301046310123763551748100),(2312,572025878663102529),(2314,15089819494548301324294),(2320,1116978479696093205),(2321,9371648634557662142485),(2323,32945590051500394952376348),(2324,20771337599837721755763337266649415684),(2328,1117016417277452433),(2329,9408956494009484419229),(2330,9408956494005256036497),(2333,37783433354946639397535773),(2334,572003885947199513),(2335,123709823385745),(2339,10330361342607443001361),(2340,1261030437330010129),(2342,1010196854899879905402200621122),(2343,770030744179842629739735072788),(2345,122060220711091),(2347,572010483352510493),(2349,123708548448429),(2350,1035942826683719814),(2354,1013427027301343385),(2356,1013430327111753888),(2361,1108009218089869447),(2362,17047683159),(2363,1261061224729354257),(2365,14499438108649850052614),(2366,4612077878327770497053),(2368,12987070831176427577376),(2369,1148544912935469256),(2371,62569032400989367489888392),(2374,37781330218939061262123040),(2375,1013430326172065945),(2381,9408879932814342496418),(2382,121502545141825),(2385,140204712845519),(2386,9408839394919600980130),(2388,7674714813513627435144),(2389,11806488217657465446417),(2390,139104865665236),(2392,7859245309593845407878),(2394,3925101313739088702876491449669232917922283552),(2395,609136020496080757307890385030),(2397,114859759342613973703311405),(2398,1720444885033271343),(2399,1117016417478811854),(2400,1139534415682314385),(2401,12986944728737727979552),(2403,871594416375427377095636434969),(2404,1148541614467727495),(2405,126455515504777),(2414,138552828133500),(2416,12544348973407935283220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2579618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291c9518ec71fe9 0x21cc0fc91488373 0x4a0451786a1097a 0x9f611681a30d0e) (w 0x24cc01381b10081 0x14ec5b0801e8083 0x1a1c34688390fde 0x284c5df8fd30596)) (q (w 0x8b451e800701da 0x7e08689cd07c2 0x7ec52480f31399 0x2922079c01f12a6) (w 0x291c052c4fb014a 0x3cc509811505a6 0x254c4e6822d000e 0x28b44998041003e))) (q (q (w 0xf3c5244027804e 0x6243fb80d91156 0x9c0038a0300f6 0x24cc0868a2d0442) (w 0x3722020c95301da 0x3660a68a49042a 0x1e14079d2810dad 0x2d4c54188ab0262)) (q (w 0x192432987ef0fee 0x1dac03d8a570312 0x102444384768263 0x8dc3228a49254a) (w 0xb3c52b813106ae 0x280c06c8a47042a 0x28b449989ed000e 0x3b40048041004e)))) (q (q (q (w 0x109452440d9939a 0x1a340a681318aba 0x68c42c88ab148e 0x295c0c487f50fee) (w 0x28f40038a0300f6 0x364076822d13da 0x1040138a2d1266 0x464c21c8cac81b3)) (q (w 0x41ec455851b0e32 0x38cc3f787f71506 0x404088835d02aa 0x3ff4523821500f6) (w 0x27b451e80071406 0x3ab41e741b1939a 0x3b40d842b7842a 0x54c24941b1945a))) (q (q (w 0x8b41e782b71156 0xb167449186856f 0x22ac0a9885b0f8a 0x68c1f1827d1c66) (w 0xadc524814d148e 0x28f40038a0300f6 0x291a0a6c22d13da 0x2d3c5248153971e)) (q (w 0x4040d8814d03f6 0x10406c80fd0222 0x9c51689330b2e 0x136c26a8b4a8083) (w 0x1a3451b87350b22 0xc4c8e385a907b6 0x2bac1658b6f1156 0x1fbc3f687f716a6))))) (q (q (q (q (w 0x280c7438fc501ba 0x88408a89ed147a 0x463206ccced148e 0x10dc21f87f707d6) (w 0x316477a88ab177e 0x292206ec2210cae 0x1c4e680dd04a6 0x33b452389ed147a)) (q (w 0x284c0138933145a 0x7a06ec0090082 0x1c06c80dd089a 0x1045098a2d004e) (w 0x1e14523401f9266 0x96412d8af10dae 0x1ce4398855d1916 0x16a42ee83d30d1a))) (q (q (w 0x2bac54182cb1156 0x1fdc245848d16a6 0x3a1c52b8ded0fde 0x280c03d811513da) (w 0x163c24686d681b3 0x2a0c2d485af0f0a 0x85406c40dd95d6 0x284c5168027000e)) (q (w 0x11aa06cc9330082 0x16bc3c287390fa2 0x2d4c5758a830b52 0x10340e2414d822a) (w 0x2bac627814c8347 0xfb42ce87ef022a 0x134c0d18a4712d2 0x9c00389cd01b2)))) (q (q (q (w 0x24cc0208a13145a 0x4c206cc01f12a6 0x22ac1e9868d1ee6 0x1fd43fb82cb10b2) (w 0x280c7438a570fde 0x8b408a89ed147a 0x291c05282d3148e 0x254c06c822d05a6)) (q (w 0x1045098115003e 0x9c5168933000e 0x1cb470b8906803f 0x2a52013c009195e) (w 0xae42e540418ce6 0x3b1c39e87470a8e 0x1bbc54b8b311b2e 0x742052c009081a))) (q (q (w 0x1a7206cca490ed6 0x2a4c93492bf2462 0x4343e141318486 0x435c89d414d87de) (w 0x56453d41a39222 0x123c007825f083e 0x16a42d783d30b22 0x1fbc5a98aeb0596)) (q (w 0x3e004811506ba 0x11c48a1841f14f5 0x24cc443835d02aa 0x6c41e982ca8363) (w 0x254c8a1823b0fde 0x27b451e80af02aa 0x24cc08a8147148e 0x6c60048440815f)))))) (q (q (q (q (q (w 0x35a20fdc00905ad 0x246e542538012 0x9f60048be484bf 0x354a15bc0091bb1) (w 0x2428342b98012 0xb5e0048504859f 0x3c2217ec0091d99 0x247ac430d8012)) (q (w 0xc8e0048ba28627 0x3c32195c0091e59 0x246b543378012 0xde60048396869f) (w 0xa7a1bec0091f01 0x241c2429f8012 0x9260048248870b 0x11121cbc0091819))) (q (q (w 0x246eb43db8012 0xbe600482f887bb 0x4a92078c00901e1 0x2402743eb8012) (w 0xfe60048a96809f 0xbb2204c0092561 0x2418842ed8012 0xd1600483448623)) (q (w 0x4a6a206c0091115 0x244de44258012 0x10de0049154886b 0x334a018c0090061) (w 0x24156443f8012 0x11060048b3e855b 0x1532222c0090e9d 0x2433c446b8012)))) (q (q (q (w 0x12160048a1088e3 0xcf2249c00909d5 0x24122433d8012 0xcce0048332848b) (w 0x21d224cc0091235 0x2413144bd8012 0xbce00482f284c7 0x2672262c0091319)) (q (w 0x2402c44d18012 0x3be00480ee80b3 0x1e4a0a2c0090289 0x33b450940098012) (w 0x13ae0aa814c89ab 0x2924336844918dd 0x4341f781d10ed6 0x51c523800712a6))) (q (q (w 0x24cc1ae801f139a 0x20fc33280dc8a0b 0x27b43b58f5508ce 0x454501883707da) (w 0x19412a40dd9426 0x68c0aa80b5030a 0x1d6c3368445001e 0x20dc1e980dd1492)) (q (w 0x8ec3128a13022a 0x291c4f680070a0a 0x27341a9801f028e 0x48ea007c9331406) (w 0x2c1ae8a490ed6 0x320c5098147148e 0x14c411d89530dce 0x3c2c083531f42))))) (q (q (q (q (w 0x254a005c01f139a 0x1894103823b09d6 0x27340a38a471266 0x2bc509400f803e) (w 0x7c4e68007001e 0x280c499800b00f6 0xf345748cda801f 0xd3401340af82aa)) (q (w 0x25e40578a36816b 0x2c0a38a471266 0x7c0078c831426 0x3fb2005c953139a) (w 0x3c00580af8476 0x24ca005c01f139a 0x254c1f087b90a92 0x284a007c35d0016))) (q (q (w 0x14c13540dd98c6 0xd5448840538c4e 0x1fbc2b884f30e5a 0x284c1e4827f11e2) (w 0x2c00f86ef00a6 0x33ba0d1ca031266 0x254c1f087b9000e 0x7c23e82558016)) (q (w 0x1c0d18a4701ba 0x2c4a983e11266 0x18bc0ee83c88347 0x34407e80d884ff) (w 0x1c2cb86290b6a 0x37400583e3003e 0x1c13f80d9948e 0x68c499800b003e)))) (q (q (q (w 0x3a1c16587ee81bb 0x56c13541a39426 0x56e00f800b0c4e 0x292468c814b0299) (w 0x68c0ad8a4704aa 0x254c3dc810d07c2 0x1ec005801f000e 0x3764998a0301ba)) (q (w 0x284c0ef84011491 0x2c00f862f03ba 0x1c06e80d901ba 0x306206cc9330016) (w 0x37652383e323fe 0x284c005862f03bd 0x3c2e48a491906 0x292406e801f01b2))) (q (q (w 0x2c06c800f0b92 0x2e0038933003e 0x236a007c0f10105 0x165c36485951302) (w 0x14b44ca401f8eb6 0x165c00f890d11b6 0x457424d8082803f 0x274509859700c6)) (q (w 0x1ddc2f1879881b3 0x3c633984fe81bb 0x29342e682d50e51 0x102446d8547154e) (w 0x3bc3a883f90dde 0x27345488bc311be 0x2c50985970f3a 0x3bc68a8a4681df))))))) (q (q (q (q (q (q (w 0xe62077ca2d12a6 0x20fc2ae8b610d4e 0x221416586851072 0x53608d835d177e) (w 0x147405587310d69 0x16bc60981a9034e 0x2bac55881c9039e 0x22ac45188a11006)) (q (w 0x83c08d85670d0a 0xdc060415b8cae 0x11dc0cb82b304be 0x8f404b8e2d086a) (w 0x1494238403786a6 0xf4c3778b312222 0x379a060c5a3139a 0x236c159825f0066))) (q (q (w 0xdc716843508ee 0xce1a9823d012e 0xcc48880c102b5 0x27344f68007087a) (w 0x2c5628a2d12a6 0x25c8e88910806f 0x12cc35f82bd09b6 0x304c70287350506)) (q (w 0x96458186830b5e 0x1f4c47488a31162 0x291c1f78b970c26 0x1c5628353006e) (w 0x46c4e6800b147a 0x2f7a01bca2d12a6 0x1cd409186bf095a 0x16bc609848f091a)))) (q (q (q (w 0x20fc458883916c2 0x46c1ae82cb110a 0x140c692b68183 0xc84138846f08e6) (w 0x377c394871d058e 0x14ac292873d0e8e 0x2cc46cb911105d6 0x291a091c3f90dde)) (q (w 0x3041e9812307de 0x168c01b827b0da2 0x28f4003879d01de 0x273450189530016) (w 0x7a01bca37145a 0x2c06989cd00c6 0x4da00fc0371492 0x165c0038e9f01fa))) (q (q (w 0x34c52383ef0b2a 0x9ec4a98a2d041e 0xdc5248a37003e 0x18e2628f72803f) (w 0xad415e80870529 0x2bcc76d8f6081df 0xfac41c86451c2e 0x3bc12c826506f6)) (q (w 0xd4c1ae800b000e 0x18c523899b07de 0x27340058ac5041e 0x291a031c9530236) (w 0x3041e983ef1ee6 0x284c031827b0da2 0x28dc01b8a49003e 0x280c4a98a3d000e))))) (q (q (q (q (w 0x168c268401f945a 0x284c5488370806f 0x3a01bc9cd006e 0x165c80083710ea2) (w 0x2ac0549192801f 0x1354007800a80c7 0x254c00f8037148e 0x284c69d8952803f)) (q (w 0x29243b582410c4a 0x7c0a48a47002a 0x3b4200ac9cd0016 0x1bfc4d587a70c8a) (w 0x9cc0a586c70832 0x1dac21e83990736 0x2ac4351893b1492 0x1d74442883314ee))) (q (q (w 0xfbc509801506ba 0x9045238d7f0c4a 0x2c4e6801f0292 0x34c1e3401592a6) (w 0x41ec29e401f92a6 0xa0442981170ede 0x2344614816502be 0x10a48928d0f149e)) (q (w 0xf844f68a3d000e 0x291a01bc22706ba 0x7e4a98037003e 0x383421486450299) (w 0x1bbc3578265082e 0x89c2268a3d1ee6 0xb2c4298c071492 0x2d842d7848b07c2)))) (q (q (q (w 0x1c5018fd31072 0x5400f8a130236 0xd74637403792a6 0x9ec36880c08247) (w 0x7c5098123006e 0xf845018a3d000e 0x292201bc01512a6 0x2c31b8627017a)) (q (w 0x291c4ee847c8183 0x4de4a98a3d0182 0x19ac4c48b091221 0x292405e88f10a6e) (w 0x27b451e80070c6e 0x526005895307c2 0x15ec57d83271ec1 0x2444320841f0446))) (q (q (w 0x429c2ca80d1131e 0x291c4ee8a490cda 0x29dc4008f430292 0x46c7e988331072) (w 0x254c51e81371426 0xdc516801506ba 0x26ba068c00b146e 0x291c4ee8a490316)) (q (w 0x254c51e85970182 0x28dc01b8a2d002a 0x19b436040c18016 0x11b44198a4914ee) (w 0x1b440608a131fa6 0x254c01b8a2d01a2 0xde51b80151406 0x6cc20f84811a85)))))) (q (q (q (q (q (w 0x34c38590b91426 0x89c01b83e11b66 0x30600a8953145a 0x3f40e5814b1329) (w 0xf842cb842911a2 0x291c0258a4906ba 0x254c5168227147a 0x12e00a80c10246)) (q (w 0x306005800f006d 0x2f2068c9dd148d 0x291c75580bd91e2 0x23b45d68c1904e6) (w 0x3f4c41987d514ee 0x29241ae80c11426 0x2c00380370c5a 0x12c4a9801507c2))) (q (q (w 0xde1068cee802b 0x3c6441382ff0529 0x57c0d3819d0f8a 0x2a240e4814b02ca) (w 0x2b405488051002 0xdcc41988390156 0x244409f835d06f6 0x36401985a30236)) (q (w 0x1c21e8f6b148e 0x96415d8a3d13da 0x254c1078353057a 0x5404e8a490cae) (w 0x5e458084930016 0xce4e6800b002a 0x712025c0ed0029 0x254c0258a13003a)))) (q (q (q (w 0x28dc52489cd002a 0x284a00eca2d0066 0x23b43ea80ed110a 0x7452383ef172e) (w 0x2924516801512a6 0x2ae26281c4803b 0x316c4b7802f04e1 0x1043aa88df0dda)) (q (w 0x44dc66d841f0296 0x291c1e6883314ee 0x740258a130156 0x544a989cd0066) (w 0xce200eca37145a 0x208c41687bf0152 0xa0c22a82df0fb2 0x73421481a7034a))) (q (q (w 0x73c1ae8f4307c2 0x29dc40088530392 0x3f4c419883916a6 0x1c00f8a130236) (w 0x89c1f08a3d13da 0x28b400e8a3712a6 0x7c41a8a12805f 0x74017895304f6)) (q (w 0x27ba00eca2d146e 0x64c65885970936 0x10f47b58a4709a2 0x28b4524865712a6) (w 0x2c00a801d139a 0x28b44a98a4924ae 0x1d2c76f8ff2803f 0xbe3ed905b1e92))))) (q (q (q (q (w 0x5400e84c1003e 0x40dc46f401d8016 0x2c120928f1afe 0x2f200fc015003a) (w 0x254c005850b0ba6 0x5400e8c831426 0x292400f89cd01a2 0x2c4db8953147a)) (q (w 0x27ba00fc015003a 0x7c0c988d71332 0x2c00a801d0b02 0x66c0928016802b) (w 0x5c009401d833e 0x4e00e816d11b6 0x284c1e58121148d 0x540dd800b02f2))) (q (q (w 0x8cc00940178436 0x5e4580800b002a 0x291a009c9cd0016 0xd7460d801d814a) (w 0x273451b801504f6 0x3b1c205401f8026 0x12b42f34033a546 0x1394342848d0966)) (q (w 0x2bac4368af301d6 0x1b4441f8843108a 0x10610c856700f2 0xa9455e825d115d) (w 0x1a14455881d0faa 0x336c0f881f902be 0x159c10c8041226e 0xd7413d86d100f2)))) (q (q (q (w 0x12e05c82fc8083 0x144c70b816d11b6 0x8cc09a859712ce 0x167c20640a98eb6) (w 0x99c46f40ab8a26 0x43c40ca8b131c2e 0x2c4c70b82fc815b 0x2ac46d818f0166)) (q (w 0x24441ab83dd015a 0x16540548a130082 0x29243ad8033148e 0x27341198013003e) (w 0x2c51e89ed000e 0x7e5018a37002a 0x228c3818c2f1669 0xf7c1ea83a90e62))) (q (q (w 0x46cc7018687109a 0x86c32b824d0862 0xf2c0a940339426 0xcc020c0150016) (w 0x280c51e89ed000e 0xce00f8a371492 0x214c140907b0a11 0xd74214845911ca)) (q (w 0x2a60dc83e30436 0x2b669e825b1519 0x230c05688530589 0x7a056c3e30436) (w 0x5400380a9002e 0x28b4019801f146e 0x5400e89cc802f 0xd745168a491836)))))))) (q (q (q (q (q (q (q (w 0x7651b801304f6 0x543b0819512dd 0x1c4c0fd401f8016 0xc346a186ed0067) (w 0x1f7c4f7859f1152 0x1d5428188df003e 0x2c11984d301e2 0x5c00a801d139a)) (q (w 0x213c338804a803f 0x5bc46d90f10126 0x743ad801f02da 0x5c00a89cd0466) (w 0x1bbc6db401d8016 0x15bc25d8876803f 0x5940af87be8097 0x9341e9801e8153))) (q (q (w 0x173a00fcb8f148e 0x125c4f7859f1706 0x237c33b84f907f6 0xf4c269801f1dbe) (w 0x291c0258ec7049a 0x2c04e8015171e 0x3cea00fca2d1492 0x23e4488856516e2)) (q (w 0xefc17d868910a2 0x52c46d8a9d1922 0xf545238ec7003e 0x2e3c07c83d307be) (w 0x29242158657049a 0x6ec51e89ed000e 0x28b400a821b06ba 0x39ca00fc00b0096)))) (q (q (q (w 0x214c0548a8320f6 0x3f8c61680230502 0xf8c94688e514a6 0x7c21484fb148e) (w 0x27b4003835d0436 0x7e5168015147a 0x44cc27b8d0b0881 0x244404c85850462)) (q (w 0x2eb453b88512556 0x541ae827b052e 0x19fa011c44d0016 0x2ac45798b711ea2) (w 0x3cdc42888590e02 0x195c10d83350b8e 0x8c524404b8862 0x28dc00b801f145a))) (q (q (w 0x9ec62f4023803a 0x3c43aa88de8153 0x291c10d80a88167 0x7400f802309f6) (w 0x28dc00a8a2d002e 0xf8c6e08ee0802f 0x40fc4fb82c9148e 0x1c0cc80fd21e2)) (q (w 0x760058015046a 0x7200fc62f0591 0x244404b825711b6 0x4c00386c5042e) (w 0x2c11a801f148e 0x1124158401d802a 0x291c066801d1492 0x5c11a8013003e))))) (q (q (q (q (w 0x5a011c00b002a 0x2a6005801504a2 0x306447688470075 0x291c15883e31492) (w 0x273405d801f0c52 0x28dc00380230152 0x2c00a8017046a 0x5c12889cc803f)) (q (w 0x2922011c00b002a 0x7c2e4801d803a 0x342a01dc015002e 0x27dc2e988db052e) (w 0x8c226803b0176 0x2c00b8235003e 0x195c7754017802a 0x20247358c02803f))) (q (q (w 0x474084816510b6 0x2a741ef83d51156 0x93470186871c2a 0x28f44f68a490cae) (w 0x350a011c4290436 0x42e40d98b5705da 0x8c509403b8e16 0x6ec0038a490082)) (q (w 0x392020c013002a 0x214c529816508fe 0x10a461684591856 0xec52383e30436) (w 0x540dd81790082 0x2c516801306ba 0xf2c2684013802e 0x2c00a80170077)))) (q (q (q (w 0x2c00780168083 0x38147a587888153 0x15744798aeb1506 0x3014540876b04f2) (w 0xdaa05cc35d1836 0x2e452480bd8626 0x291c00b8a3d000e 0x27340548a130082)) (q (w 0x1065018a2d0026 0x284c0dd879d0045 0x11fc451817c8047 0x29241e08a47015a) (w 0x280c51e89ed0046 0x1c0548a130436 0x4c5168017002a 0x18b400e40138082))) (q (q (w 0x2f8a00ec013002e 0x99c2ac86cf0636 0x27dc38684c70cd6 0x9444e6801d0176) (w 0x5c00a800b0026 0x211c2f785e48027 0x2a0413988f90086 0x10f4260875d1836)) (q (w 0x7c2ad8998803b 0x37442f2814b11b6 0x291c01d89cd0436 0x29241ae843d003a) (w 0x13043ae8015000e 0x28b40058013002e 0x56260802e800f 0x438c46b904113dd)))))) (q (q (q (q (q (w 0x64c2608015000e 0x1e00580170026 0x2e13b855f054d 0x7441d2817b1945) (w 0xd743b586c50856 0x5bc80b401387c6 0xa644ad4015859e 0x301a00bc42b07c6)) (q (w 0x2b0c003401d87c2 0xad496582bc800f 0x8e4448e04803f 0x8b450a83e30a91) (w 0x1cbc5eb402f86ba 0x38f451c403b9232 0x10e47f8a208083 0x872054ca49000e))) (q (q (w 0x478481440ad800e 0x2e674b8a6509fa 0x3eea05dc3d3158d 0x1fb45a98ce9184e) (w 0x190a060c1850fde 0x2922066c1d714aa 0x29d47d240d188d6 0x29bc4fb88330d2e)) (q (w 0x11cc19983d321ce 0x49f44a9835302ba 0x28840768a1306ba 0x51c5238933000e) (w 0x145c2ae910881a7 0x73c34281a9034a 0x291c1f786090392 0x6040358071009a)))) (q (q (q (w 0x273451e89ed021a 0x1944499821502ae 0x2fca06cc0071442 0x3d1c52383ed12fe) (w 0xa0403281011f26 0x60c4d18a4904e6 0x42341a18c4114d2 0x55c51e89ed06ba)) (q (w 0x12bc3288933042a 0x27341a980071442 0x421c50980d912a6 0x200c57588a10906) (w 0x29d442387f70faa 0x28dc43d8895111a 0x280c51086511266 0x118406840d9800e))) (q (q (w 0x288408c8a471266 0x34606c89cd000e 0x24cc10a8ce30719 0x3440038a210ca2) (w 0x3f44368cde81a3 0x435c0c380c10fe6 0x4594635812d0ab6 0x29243148efd0022)) (q (w 0x8ec50184af211a 0x28840ab872112a6 0x24cc0a38a47000e 0x460688a2d139a) (w 0x30663c81e721a1 0x30400890271425 0x280c257908d1492 0x28840ab872112a6))))) (q (q (q (q (w 0x28b40a38a47000e 0x4649989cd01a2 0x4410892351221 0x292439089530476) (w 0x291c4998157211a 0x27340688a2d028e 0x280c0038a21095e 0x464e68353146e)) (q (w 0x1c1c160830f0409 0x1e9c0b087f91192 0x23e44d190612152 0x211c3f688071812) (w 0x3d54255906f108a 0x55c8468721087a 0x2924060c6630ed6 0x288400886b113e2))) (q (q (w 0x51c5238933000e 0x280c4e680d1145a 0xc4c221834e8023 0x284c4a98a4908a2) (w 0xc2439080c1146e 0x55c51e88872142 0x291c49980071442 0x27340688a2d028e)) (q (w 0x3f32008c0111406 0x1cac4ef87ab13ee 0x8ec2c0835301a6 0x135c0688a2d139a) (w 0x284c08a85c31492 0x27b439089532156 0x1c5108157147a 0x28b40a38a471266)))) (q (q (q (w 0x28dc00889cd01a2 0x8241f7902881a7 0x284a06cc157021a 0x3644a990ab0b86) (w 0x34c2128a490cc6 0x24cc0038a210022 0x3445168147148e 0x155c95f4011939a)) (q (w 0x1cb46ee91f481a3 0x322069ca910e4a 0x176c0fe81ff0616 0x299456d90ed02ce) (w 0x3263288a3d13da 0xf8c7d390ed0171 0x202445087e10192 0x225453a807724f6))) (q (q (w 0x29a474b8ce31272 0x55c328885d14d6 0x28f44f68a37095e 0x8b40038a031442) (w 0x1de4998011145a 0x5747bc86050171 0x280c5108a3d13da 0x441f1822d0eda)) (q (w 0x291c3288933000e 0x1c51080770232 0x198c1014077945a 0x291c03b92ad0c4e) (w 0x39d205cc0071442 0x1f1417f8c7923e2 0x4b0411c83551286 0x1c4080837d10b6))))))) (q (q (q (q (q (q (w 0x254c44a806521ae 0x21ec74b8a671272 0x27b47db815710ba 0x189c4998011147a) (w 0x28dc2578077255a 0x1c5108a470232 0x3632064c0b91406 0x2e4064807b1f6e)) (q (w 0x291c08c8a37095e 0x1c50180111442 0x4340b940b99266 0x1c51089530f72) (w 0x4405c83e31266 0x24cc69890ea8193 0x3660038a210022 0x435c2c382390d35))) (q (q (w 0x1dc49980c901b2 0x2c5451040d98c8a 0x2e41f18933000e 0xfcc51b40b98022) (w 0x55c53384a9095e 0x288405c8a491f6e 0x24cc0038a030022 0x250c15740d981b2)) (q (w 0x2e452480c90472 0x435c03d858706aa 0x280c03b80d900ca 0xd4495640779266) (w 0x32607692ac8173 0x4206cc1731441 0x2e44dd40e5857e 0x2e63228a21148e)))) (q (q (q (w 0x2e449982d30719 0x3ae008800700ee 0x2e41f180d91265 0x366008800700ee) (w 0x362078c62909c1 0x3c45098933022a 0x191407280eb145a 0xeac34c40d980ee)) (q (w 0x4400380b9040e 0x28b40788a130b02 0x1dc32280e501d6 0x291a05cc0d91266) (w 0x32603b80070192 0x1c5108fb72289 0x3241f180b91266 0x4541c640118022))) (q (q (w 0x4603b89330022 0x1c956804d1399 0xfe437780d2809b 0x2e600392ad00ef) (w 0x3261ae827b1979 0x2e64e680b9148d 0x4af42a08d1d10e1 0x2bcc1d985c50b26)) (q (w 0x23ac53a8ab1059a 0x27b43048b9711c6 0x2884524864f1406 0xbdc0d840d9800e) (w 0x8f415c92a908ea 0x1a142ad85671222 0x28dc1d98a751142 0x396501835308d6))))) (q (q (q (q (w 0x28dc398870b182d 0x2a0c53a83b30b82 0x159c34288a31142 0x36407280971222) (w 0xd4c0088609041e 0x1c51086511406 0xa2c8fe89ee81b3 0x298415d8dbf04a6)) (q (w 0xd4c3e683b3146e 0x8cc09a81970ca2 0x78c94340e59442 0x86420f891105c6) (w 0x17c410089eb156a 0x396510835301ca 0x21c2075c3530931 0x12bc55882cd257a))) (q (q (w 0x299468088a10c0a 0x86483b8bed17de 0x3c63b586510ace 0x25c0728d0d1425) (w 0x3ac52480f11222 0x27b450180d912a6 0x25e00880071442 0x3663008beb14bd)) (q (w 0x29244a987b50719 0x284a072c0071442 0x3941198f0101b2 0x2743288a490ed6) (w 0x1c5108011012e 0x3b47c18a1281b3 0x36407589530c12 0x288456280970ca2)))) (q (q (q (w 0x2e44e68011000e 0x180455d8a48812f 0x3962358a3681b3 0x1c510835d065a) (w 0x288493a80f19406 0x1b4406440f9800e 0x1c5108a03095e 0x2af454c838c8193)) (q (w 0x134c66d883f16a6 0x254a086ca3701f2 0x118c83c85e903d6 0x3fc411281b108be) (w 0x1b9c3bd8911112e 0x1c9446f855b0b0a 0xc4c16b8e6913be 0x43447f8a490e16))) (q (q (w 0x3e433d80071442 0x30fc2c6838c821b 0xd740038a2104f6 0x254c11289108233) (w 0xf742ad85850dce 0x1c2c1898e690e4a 0x46451b41218022 0x3e408680a90242)) (q (w 0x273405c8097015a 0x1c0b48a20812f 0x9ec01d4097812e 0xee1ae84af0da2) (w 0x322056cbc90f3d 0xde40268a3702d2 0x27340038a21148e 0x324072404d8152)))))) (q (q (q (q (q (w 0xfbc4a980eb02d2 0x1c51080a9009a 0x13604b89cd0022 0x1c52392ad01da) (w 0x28844828a488173 0x30fa064c0b9000e 0x18040b48d651e96 0xd740768a130b1a)) (q (w 0x254c06480eb0ca2 0x25c02680b907de 0x1c5108a3d139a 0x4a409c404d8022) (w 0x236046905c812f 0x2e62b3833515ed 0x1c51081c10099 0x2b441e98d748193))) (q (q (w 0x39651092ad0c6a 0x2a40729081148d 0x1c06489531442 0x13410d804d06ba) (w 0x14445818190809b 0x108418182c311d2 0x228c7f1845d0d1a 0x261c1f1860110a6)) (q (w 0x31f2064c64d0c8e 0x4741f18a83150a 0x261a072c6011802 0xc2075ca131a42) (w 0x6c207cca2d158a 0x44bc24c833d068e 0xf1486d841c821b 0xd4c4ed814713ce)))) (q (q (q (w 0x27340268a2d0022 0x4644f880ee8233 0x2b146c9841d05e2 0x276c4f383c5028e) (w 0x134516801106a6 0x43450940ef939a 0x273456280ef01f2 0x28b400880071442)) (q (w 0x148c63c40ef809a 0x12c207cc6970d3a 0x436509898707c6 0x3bc00381c11441) (w 0x34e407c8a488233 0x291c4ec884711f2 0x8d431492650fd2 0x1c510811912a6))) (q (q (w 0x3bc0268a2d0022 0x28f4501810d0233 0x43607780071442 0xc7c4a982350629) (w 0x21dc21481191426 0x3bc0868581013a 0x28b400880071442 0x3e493240ef809a)) (q (w 0x34401540f98c52 0xd5c2c3914d2386 0x3143d389110dfe 0x2d4c40388f9157a) (w 0x20fc4228847022e 0x5a421e8aa9190e 0x18643b583ef0c8a 0x9040a38ed3148e))))) (q (q (q (q (w 0x1c5108a3d13da 0x440268a2d01de 0x40b4488402b92a6 0x440038a21047e) (w 0x316077804d145a 0x3f404b8aa115f1 0xf84062819f0336 0x254c01589cd052e)) (q (w 0xbba04bc01101de 0x66c14b8ed3231e 0x25c11a8629026a 0x440268a2d01de) (w 0x2d4c54181c2812f 0x1d8c3f4883f148e 0x254c01589cd018a 0xd740268a2d147a))) (q (q (w 0x463c55688de8057 0x4d431482351da6 0x34414b803081a3 0x3bc04b814b0056) (w 0xae008804d145a 0x9047698c790c31 0x31e44c489108063 0x23547698335012f)) (q (w 0x3bc0038a21018a 0x1345168031139a 0x8d407c40318022 0xac524803112a6) (w 0xae0268a2d0022 0x5a405480f101dd 0x261c79480071442 0x288451e802b1426)))) (q (q (q (w 0x1052015ca03000e 0xc634b869d0cd2 0x2622062c6ff1ba9 0x34611f8ed318f2) (w 0x20041ce8063039d 0x20e42198a7713e6 0x183c1e6831f1066 0xfbc509858d0236)) (q (w 0x9040a38a4713ea 0xd740b488d5139a 0x1c5108a3d13da 0x13451680ef0022) (w 0xcd410580a90056 0x440778241139a 0x18e4a9804d145a 0x19bc49d85ad2369))) (q (q (w 0x2ca463c852b1f56 0x2a400380631f56 0x18e0268a2d0056 0x13c478c805f1829) (w 0x31e4299852b01b6 0x13644c4899103de 0x244404c823f01a2 0xac2c084d300c6)) (q (w 0x13451680a90022 0x1f949198faa80bf 0x2a402f8063846a 0x440268a2d0056) (w 0xae0ae886e8023 0x1c8b084c31fa9 0x2742026c0111782 0x13451c405fa106))))))))) (q (q (q (q (q (q (q (q (w 0x24d2026c0111782 0x3ecc4e040a98986 0x344449440db924e 0x3c61558a2281df) (w 0x289a07cc4af1869 0x2a4502410da142 0x18142b18bce8153 0x4661ae89a0822f)) (q (w 0x44003912d1385 0x4864b68a3a8237 0x20ec265807d06c1 0x20fc40a87dd1a4a) (w 0x3943e287bd10a6 0x16341ae8a8704f6 0x47408482d307c6 0x39608c886e80fb))) (q (q (w 0x3b82091cf39142d 0x4961ae827b1912 0x4400381051385 0x4b632984ec8253) (w 0x440788b8f0251 0x23745f44135800e 0x17c442988f308b2 0x1d042158013074a)) (q (w 0x1dac09a8a190ebe 0x4a400880f107c6 0x4456680071412 0x4a61db87668027) (w 0x5e408d844d0022 0xb1c00f40138026 0x474c91e8a24826b 0x11da09bc013000e)))) (q (q (q (w 0x168c09b83d30536 0xd4c3eb91d3144a 0x4c00880071386 0x46a009c0131d46) (w 0x5e400880130f82 0x46e257908c8027 0x270209bc15d14f9 0x107c8e5413981da)) (q (w 0x26fa09fcd2d02e6 0x414008414981da 0x53618a84f6820b 0x3ce44e8811b0291) (w 0x2f0408289c1138e 0x29f2082c0110026 0x11dc2378207083e 0x55c08a813f07a6))) (q (q (w 0x4c00883530762 0x4c2e18614822b 0x41608281150022 0x298c5e08d4d144d) (w 0x2114604884711f2 0x44082801315a6 0x23e45318a0b12c2 0x2b4c42288471812)) (q (w 0x3e4208ac013020a 0xfd436f894f07a6 0x458451d822d0852 0x2f040038a271472) (w 0x4fe009815d0022 0x28c41168ce51271 0x57409f84af000e 0x26aa0a4c1050026))))) (q (q (q (q (w 0xb64520877b128a 0xadc7ce87b10e22 0x1914323864d0f66 0x24e420f8421084e) (w 0x44053822d026e 0x1e5a0a9c01302ba 0x25343ba86350176 0x12bc0a4815317ba)) (q (w 0x4c0ae813f1582 0x2a3a05dc011020a 0x255c31a8149934e 0x5745608a4b11ce) (w 0x2b1a0abc1050026 0x56e009895123e2 0xcfc3228e6f0e55 0x18d41cb804f0e26))) (q (q (w 0x1b0c87b87c502b6 0x2b04257835d045a 0x1dd4082801302ba 0x13c3228c3482b7) (w 0x12bc0ad894d0c6a 0x414009815d1582 0x2f743288c3482b7 0x444080815702b6)) (q (w 0x4fc25780a70176 0x4140098011022a 0x2ec3a981568177 0x4408a813f0246) (w 0x8ac00840bb820a 0x19148768b3482af 0x22ac63882d1204a 0x109c5a98a7510b2)))) (q (q (q (w 0x1fdc25a841f0842 0x4dc3f787ed0fea 0x5740538fd702a6 0x443a9822d0026) (w 0x258c0678186826f 0xf5461a8049060a 0x1b2c0de87ed07be 0x16ec21490b70a92)) (q (w 0x8b409b81110202 0x28545078a0b142e 0x41409f80bb02ae 0x4c08a815d06ba) (w 0x5e43bc81728093 0x446408240bb87c6 0x33a441990fa819f 0x43dc257815d0662))) (q (q (w 0xb6c22a413786ba 0x29dc5a9885106ea 0x4dc7a08429107e 0x4441ae90f70f8a) (w 0x289c3bc8a290202 0x29c0bc80bb019e 0xf8c0088bc10026 0x4479c899f020a)) (q (w 0x2ec0178a0a8177 0x45408280490f06 0x13c388861e805f 0x12679a875321fa) (w 0x13e3af8627159d 0x45841e48ac11fd1 0x2f0400386ef009e 0x4c0ae81050022)))))) (q (q (q (q (q (w 0xe9441f404f89a6 0xf8c569876b0177 0x8a491f8912819f 0x16d407e8173040e) (w 0x43fc56089570c52 0x1d7c79c8741019e 0xf8c009815d0022 0x140422a4115820a)) (q (w 0x10a467488511066 0x44408087c5026e 0x5741ae90f720fe 0x84c2578a0f07c6) (w 0x13c5ee8115141a 0x445e080a7020a 0x13e009802f0cf6 0x406008889305b9))) (q (q (w 0x440808f391041 0x281a080c013005e 0x1d0406788e71776 0x4c3af8f390e7e) (w 0x48a067c1050022 0x414009815d089e 0x13c08080cf0022 0x30cc59b8948822b)) (q (w 0x454103821f0d3a 0x40406789f90b02 0xbc0098105009e 0xbe00981051b22) (w 0x38cc08885bf0fd9 0x2f04519802b03e6 0x193c053802f0022 0x4c01790870026)))) (q (q (q (w 0x34fc09c404f842a 0x440278019137e 0x92c4e3404f8026 0x42840088bc1144e) (w 0x1282067c02f0026 0x4c02780cf0182 0x428401780111782 0x4a2027c013005e)) (q (w 0x4402780c18032 0x1f02027c02f02f2 0x44017804f02f2 0x10b483c8ad0809f) (w 0x4061c280490492 0x4c51980f7005d 0x2f3407bc0111782 0x34fc50681010942))) (q (q (w 0x271c51d90ff0056 0xbc0088bc1000e 0x421c33d8013009e 0x243a080c02f0026) (w 0x3dc314823b0062 0xc240fb8a0d129e 0x28ec0158a2706ba 0x13c0bc8a33138e)) (q (w 0x33c250807b09a6 0x445e080130202 0xbc00990a1005e 0x2f045b18a3a8057) (w 0x11341db804f0022 0x42840bc802f0056 0x44060802f0026 0x307a009c02f02f2))))) (q (q (q (q (w 0x2b2015c0010c56 0xbe32f8701096a 0xd741bb91d917e5 0x21bc08d805e8063) (w 0x44003801301de 0x3e45e0834a809f 0x3bc0278ce50022 0x42027c0070026)) (q (w 0x1c00980ef01ca 0x4479c804e815b 0x33e327899e809f 0x4400988cb1641) (w 0x270207bc04f01cb 0x6407b8a170cea 0x4c077804f0022 0x3de0088f39000e))) (q (q (w 0x1c00980cf01dd 0x3060608010819f 0x3e6008801912b9 0x445e0804d13fd) (w 0x136003801301de 0x214400e89d70061 0x20fc53b876916a6 0x2eb425b8bd702c6)) (q (w 0x267c0ec842b0776 0x4c077835d009e 0x13407b827b000e 0x3dc06780c101f2) (w 0x13c00980a9009e 0x247c4af8936803b 0x4c0088bc1125a 0xc6008801912ba)))) (q (q (q (w 0x1065e080411475 0x257c4cf404d8022 0x743c18031009a 0x4479c80f7009e) (w 0x1bfc2c28722803b 0x4aac3d28acb1212 0x29dc423885111f2 0x193c215895f175a)) (q (w 0xd7400380ef142e 0x2f04506801304f6 0x27044fc8f390022 0x13c00c80f7003a) (w 0x423449b401d8022 0x232c4968f39095e 0x1c00980ef1782 0x224c5ee40318022))) (q (q (w 0x13e00386fd0022 0xec2f888dd11c9 0xf8c1ae842b174e 0x464026403b84f6) (w 0x1c00980ef015a 0x74018804f0f06 0x302054c0111e72 0x1d0405d40ad81f2)) (q (w 0x267c3af876b175a 0x9ec1f1835d0022 0x2b40728783009a 0x2a400e80e5009e) (w 0x48a027c0111e72 0x2f0450680db0076 0x249c465800701de 0x1a4a01dc0110026))))))) (q (q (q (q (q (q (w 0x1dac2f88bd70c8a 0x2a61ae842b002e 0xec4fc85810246 0x232c6c5827b17ba) (w 0x13c50680db124e 0x445e0801d0dfa 0x3ba00ec0070026 0xee00380310232)) (q (w 0x13e008801310de 0x2b60088f390099 0x405680130075 0x74018804f01de) (w 0x642018c0070026 0x23a449e8b030916 0xa7460c84a907e2 0x29c37e860108ca))) (q (q (w 0x247c1f18925125e 0x261c00880310032 0x1c00980ef003a 0x42454391de8077) (w 0x3b845f9835d22da 0x1634053803b12b2 0xf8c4928bc1125a 0x440188019123e)) (q (w 0x4c077801d130e 0x440098ea9000e 0x17a01dc0310182 0x3bc0088f390b86) (w 0x13e00e80070026 0xf8c018824d140d 0x1c00980ef130e 0x11fc06440ad803a)))) (q (q (q (w 0x674103814b1eca 0x29c056809d0342 0x441da80310b1a 0x180460080fd0076) (w 0x1c00980ef130e 0xdb452140ad803a 0x261c1f18601015a 0x1c00980ef003a)) (q (w 0xec00883b516c6 0x74000804c815b 0x136003801301de 0x13400b8a4300f9) (w 0x2b46008031014e 0x4c07789870c02 0x13c79c801d000e 0x4c07781770022))) (q (q (w 0x4020404d800e 0x1c00980ef003a 0x13c008803b1196 0x47430592288083) (w 0x49400b8a870212 0x4401d88cb06ba 0x1dac027858d005e 0x4c077801d130e)) (q (w 0xc45008a07000e 0x3cf47d540178082 0x261c5ad8957046a 0x4c077801d0b1a) (w 0x13400b804f000e 0x9ec05440318076 0x10400b85810062 0x4c077801d130e))))) (q (q (q (q (w 0xec02688cb000e 0x4479c804f0022 0x4625f8a22800f 0x26aa009d1d31449) (w 0x4b0c40f40178cce 0x768de87eb1de2 0x3d45874031844e 0x106318861e8077)) (q (w 0x13694183190e2d 0x1caa027c6052499 0x19ac00b407d86a6 0x5e04d852f12de) (w 0x15c433782f31fe1 0x64c041409b9276 0x155473c40938126 0x140b7832b0bca))) (q (q (w 0x13d2054c4c10eba 0x24c0c980830982 0x3f9445940938152 0x20404140a99eae) (w 0x3b4c4f489aa8103 0x355463f40ad81be 0x2ee0038269161a 0x2c344bd91c90029)) (q (w 0x12942cb813b04d2 0x1be40414015800e 0x3063ae9001098e 0xc9c064cde51805) (w 0x96448885750e4e 0xf941eb83910096 0x28f432b8b3d07a6 0x89c50186d104f6)))) (q (q (q (w 0x273451b80a7000e 0x236c80b8a4d0e86 0x2456189531492 0x130c051813b0dde) (w 0x30400a85f10796 0x165c2528d870082 0x2b0c7178a2d000e 0x12e0038d83000e)) (q (w 0x30600384132021 0x2ee003813b0175 0x3fd2067c007101d 0x23fc0678a49253a) (w 0x248c51b40db9a22 0x5a42148a491b6a 0x22cc501858b11fe 0x36c37e90350152))) (q (q (w 0x3444261813b0176 0x21244e640a9800e 0x28c6c1804b0152 0x1c539404b800e) (w 0x23ec78b81fb0153 0x1a8c84980f51352 0x41b205dc0070eba 0x1d6448682890b36)) (q (w 0x36e003902107e6 0x15c74988630105 0xd4c7ec82b5057a 0x273c00383a304d2) (w 0x1e642d8839081bf 0xdfc84a40e5800e 0x1c377875d0076 0x18d455280c08077)))))) (q (q (q (q (q (w 0x166003805881ef 0x3e6003847b0ec9 0x291a080c07b1a8d 0x1d5c07c41059586) (w 0x44602589330213 0x332208acac31405 0x1fc45798b71237a 0x216407f810b1562)) (q (w 0x2bfc142885110aa 0x304072895307a6 0x28dc3a2874d0752 0x1bbc05d897518fe) (w 0x28f44e6822d0856 0x3b408a80a704d2 0x2b0c0048a49000e 0x50c46940c1800e))) (q (q (w 0x414060811081cb 0x1c13480588183 0x28b202cc1050182 0x2b0c02c805380a6) (w 0x12c1d74059820a 0x44613d8ed68183 0x3044e6822d00f6 0xec51b80091492)) (q (w 0x1640768a03020a 0x2b0c0828053000e 0x254c110811080a7 0xec5248e71146e) (w 0x28b4501807b0012 0x24cc00380ed028e 0x14c02c81050096 0xee00380531a4e)))) (q (q (q (w 0x14e00382690291 0x12f202cc03b0085 0x1bbc7b980d307fe 0x1645248a47000e) (w 0x1c0a080f680b3 0x20443b989d28183 0x62466c88231fde 0x216c3fb91131712)) (q (w 0x93c0a886591156 0x27b451e864f1d2e 0x3e8a069c22d00f6 0x29247b9827d2142) (w 0x1bbc060895301a6 0x24cc00380ed1406 0x291c01d8a210096 0x2dca02cc059139a))) (q (q (w 0xe2478b85710e2a 0x2a3c1ed87470eee 0x16451686270dde 0x291c03b8007148e) (w 0x28e43708b4280b3 0x1c23d8bdd1782 0x24d401d80f101be 0x2eaa03bc0590096)) (q (w 0x1640788bc101da 0x1dc02589350076 0x30600380d680ef 0x1bf41d38ddb123d) (w 0x24b459088930ece 0x3c400380c11782 0xec03b80590096 0x10fc2aa804081a7))))) (q (q (q (q (w 0x1bbc7b98ff50092 0x34c49b80418ea6 0x12603b80590096 0x27f2069c0c100b1) (w 0x3b9206fc9ff0dc2 0x38ca07bc00707fe 0x434327815d2132 0xe9c424879501be)) (q (w 0x2f0407687671ce2 0x12c06980071126 0x16401d80f10092 0x104090404b80ee) (w 0x12c5e080ed0182 0x16407880770092 0x177c0ea403b8076 0x472446089ab0106))) (q (q (w 0x2c3400a8d87094a 0x127c49980158276 0x9a400a404184d2 0x1040774015800e) (w 0x2b5400a4041800e 0x90c1434015800e 0x3f6415a801f057a 0x9a405d83530c4a)) (q (w 0x1c1d1801501da 0x12147bf841a802b 0x23fc0204049800e 0x8bc04689108083) (w 0x76c677819901f6 0x1d0c1c883d303c2 0x361c09d8201202e 0x12e00385971636)))) (q (q (q (w 0x1661f4822719dd 0x1a9439182d51d35 0x1644a982010096 0x9ec36881750dfe) (w 0x280c46d800f146e 0x361c21584c30ed6 0x165c58d84a519f6 0x10468880070076)) (q (w 0xfa401b400f939a 0x28b455f8953006f 0x1c01d8d870be2 0x3e4e6800f1a22) (w 0x1061ad82590721 0x3e49988ff001d 0x1c00780a31265 0xe4c1b38048801f))) (q (q (w 0x9a45868e411aaa 0x28c09d803b0f06 0x236c5574049800e 0x165c56a84a51c2e) (w 0x116a025c00701de 0x43b47448b2b236e 0x86c7d388511142 0x29c37e90b70ca2)) (q (w 0x16621481690b7a 0x27342e380d11221 0x28da03bc0070146 0x378c13d80d1809a) (w 0x16f403b885114ee 0x273402c8a490852 0x130c51e8a030146 0x36e202cc0070076)))))))) (q (q (q (q (q (q (w 0x9bc447407794ee 0x16402540d3800e 0x24cc00780491492 0xda4097838e801f) (w 0x1c1d187fe8093 0x16600380e48097 0x306a06fc155001d 0xc585836504e6)) (q (w 0x60c71b806500d6 0xec2d180df030e 0x8b40768a03014e 0x5048b384bd001e) (w 0x396003826912a6 0x2dc474192bb2569 0x2ac442c88ab085e 0x1fb43fa87f71506))) (q (q (w 0x28f405380e50fde 0x1dac116812d0856 0xec50180bb146e 0x24c2072c0ed001e) (w 0x10bc5b884592502 0x1fdc55888591156 0x1dac09687ed0fea 0x10ac61480e481f7)) (q (w 0x396516803b0ed6 0x3944e6804b10bd 0x1c1348a2d0076 0x27bc02a8b048097) (w 0xc2648b0b01c6 0x38dc032806b21ae 0x29c2d181870306 0x165c0768a03001e)))) (q (q (q (w 0x5048b384bd0176 0x156003826912a6 0x1a8473182810dc5 0x4a040538cf92032) (w 0x29dc42c88ab045a 0x1543f687f50fee 0x280c51e80df1dce 0x1d6c05d8a3701da)) (q (w 0xec134849f1c2e 0x156003800f045a 0x3c139912319f1 0x2c2a035c03b07d2) (w 0x1c03290d706aa 0x8b406f818681c7 0x3b402a806b01c6 0x109c433406b801e))) (q (q (w 0x1e3457f92810842 0x397454188591156 0x1ac3f787f50fee 0x8b402a860907d2) (w 0x3b40078a030076 0xd4c09a82fc80ab 0x385c02a89cd0746 0x2ec0258a490eb6)) (q (w 0x1c5168269093e 0xb9417480288097 0x1f1c071848b01fa 0xa0c7cd85b50aa2) (w 0x17f43088dfd04e6 0x33bc1c0839f0be2 0x29dc5588e0702aa 0x1c04381885110ae))))) (q (q (q (q (w 0x10ac75f845913a6 0x3b451e80a70ed6 0x3c0bc87b90b2e 0xec00a89cd07d2) (w 0x28dc0258abf12a6 0x560038a210176 0x27bc92e82f91821 0x2b243ad92c91fc2)) (q (w 0x2ec32e80151492 0x165c0768269093e 0x1c510804b00b2 0x3a5c0388002802b) (w 0x194453489d501ce 0x168c003822d014e 0x2cd2001ca2d1406 0x38c0c381171cba))) (q (q (w 0x29c4bb82730502 0x29947d38ee7147a 0x280c257815d045a 0x19c170878c8053) (w 0x22ac451885b1506 0x137407f8fc7114e 0x29c0c38e371fae 0x18240ae822d1dce)) (q (w 0x3cc3c6404b87d2 0x1fdc72e8a831156 0xfa4014804b0fde 0x28dc25780030c12) (w 0x16f451e80a701b6 0x3e9c7f38a49089a 0x574116803b14ca 0x3b4501800f002a)))) (q (q (q (w 0x1c0244003945a 0xaf48f182b48053 0xe8c01483531fb2 0x1264e6800704d2) (w 0x421462340038006 0x31e463589110852 0x280c31488ff1492 0x33a45d7404b82ba)) (q (w 0x5740258eb700ab 0x280c25781791f6e 0x3c07680150076 0xc134849f0852) (w 0x26c93a404b800e 0xc00a804b146e 0x145436b40038092 0x7ec0fa8082802b))) (q (q (w 0x25940f480a9035e 0x424c0a083d10402 0x1d7407a86a301a6 0x4a047784049800e) (w 0x29dc4778af30996 0x62402288131036 0x1b4479380fb195a 0x8b403d80a704f6)) (q (w 0x3512025c0070856 0x280c02cc07b04f6 0x28b411680ed0006 0x19e003800f157e) (w 0x19c51b8aad06e1 0x2e12033c0070282 0x29dc40c839d0082 0x1c13d87ed0fe6)))))) (q (q (q (q (q (w 0x1ec0aa8215030e 0xf4455f8a2d0282 0x332020c00712a6 0x244452481550cae) (w 0x28dc0248237017a 0xc03389cd0082 0x254c55f8a2d1406 0x10600380ed001e)) (q (w 0x9ec11090b31405 0x4a047798cba8093 0x1146f9881b15e6 0x1ec05381891bee) (w 0x1c368827b0442 0x159c418833a80cf 0xa9c346801d05b6 0x2064455800b170a))) (q (q (w 0x1fcc3fb8b6f1562 0x88403d80a70fda 0x61a005c6d104f6 0x88403d800b00ce) (w 0x12b4384400b8c12 0xb6c70486bd0fb2 0x20641ce8b850e6e 0x10e42198a7716de)) (q (w 0x32b465b87ed0fe6 0x1240058155132e 0x88403d8a3d0076 0x1b4413d800f0082) (w 0x2e00180ed1406 0xc643bd86710f6d 0x763ae83710e16 0x10401d81bb10bd)))) (q (q (q (w 0x7452440499442 0xc0058a370092 0x1e4461d400b9442 0x3acc2a186110bb2) (w 0x10ac8248cef167a 0x9ec05383e9043e 0x12cc028401d8ed6 0x46c440587bb0186)) (q (w 0x1fd40bf80ff0216 0x32cc42188451032 0x1894488820702aa 0x9ec03d80a70262) (w 0x744e680070da2 0x280c368807b147a 0x304423483bc8093 0x20645c282590052))) (q (q (w 0x3fe420f839f1086 0x1c13d8179015a 0x3f840a5817124ba 0x19b468c92c9135e) (w 0x1ac40248a490eb6 0xc00781790076 0x1042cb80ed1406 0x106510800b145a)) (q (w 0x16d493983371abd 0x1d746ae92bf07ee 0x2c5168041146e 0x2e0038a210b2e) (w 0xa4792831119d5 0xef42bb906d099a 0x1d6481083f30632 0x34c47f8a4908d6))))) (q (w 0x28dc35190930e1a 0x26ac50180032142 0x16f433d8bb3155a 0x3b400781790016) (w 0x14c0070282 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,16644743208),(3,53),(4,140204712845364),(5,16644743254),(7,16644743192),(8,14362312790),(9,117656200593472),(10,4021795576570601553964),(11,8302003217600638754856),(12,16711688264),(14,21104029996760720141283564827399364616),(15,8486331033006531444776),(17,1069612233871372103602709626886),(18,15385147560759206051845),(19,77078171553881452409528496),(20,136353737318497),(21,9335016388171966111808),(23,4686022490507453284431),(24,8215247437653889348809568935223325),(25,140203773083820),(26,116561655931021),(27,572025878327336989),(29,1745020),(30,7231862353554964619397),(33,16644751487),(34,6003850754158260474279089695547413),(35,9298167936027263213632),(37,2576175536713918174866183383490585),(38,9408879932815214968873),(39,123315045764145496264917058),(41,16980344872),(42,26296719413556568553422870),(44,3800358077693845307417),(45,126457260597391),(47,1144051203006005272),(48,8486398591398317195304),(49,9408956494008007499929),(54,89464348038160787060326407),(59,124825428261887042562367526),(62,130855843930152),(63,1927609368179474524),(64,689131017068421252),(65,9798992004),(66,110514207334535),(67,84121834545192),(68,631424380373024951038085087284),(69,110510113611816),(70,1116976830026489993),(71,8301940153461960220805),(72,84121834528808),(73,9371986444118107168921),(74,905324691983474728),(75,9408956494008208793616),(77,17114652897),(78,110511187370024),(79,7748194942241065057763209997778960),(81,12953264180),(82,1139547059596566685),(83,67),(84,1108009767845683387),(85,40878426356969672063349077488035856529),(87,9150598488687086411933),(89,9408956488510650630216),(90,77078171553881452409528493),(91,74962477582580656228229270),(92,4685909884022617874449),(96,2039848),(98,1720506457818898494),(99,82209870648138796114214920),(100,31435650271091025005297700),(103,2039961),(104,77078171598920747150262313),(105,15168348293),(107,16710533160),(108,628948497969912202083290284054),(110,1139540462795194523),(113,9150485871747561365513),(116,1728750012462785400515650242660890895220494952491670306844),(117,1117009262330699841),(118,1745097),(119,14362001432),(120,136903559970902),(122,15503909071),(123,2072763),(124,16712122408),(128,4685801793231903834137),(131,9335047911177783246888),(132,16711868456),(143,15717068780757343856017412),(144,76775275948592059533041689),(145,136903425769556),(147,84122639949876),(149,86321663205428),(150,38387896242242554662821920),(153,86321931657268),(158,86321663090740),(160,117108525670452),(162,1148544912061792296),(163,16980385985),(164,16980344996),(166,1013424278857842824),(181,2576140869556192473976843096408108),(213,210015244607553),(216,140200686117036),(218,614083246664772770601980952628),(219,1950128462002274342),(223,9298113859840010592280),(226,139101711376572),(229,2398355985747843219478),(242,567632863249777280155096209878090454409301),(253,12483674284),(290,77076437460848885408071732),(304,1315079681783144452),(305,56221839806623085169639464),(308,11073388584),(310,11611185204),(311,11074052148),(318,139100905914420),(326,140204375875623),(327,8781713155605829156916),(328,828753601908244520),(329,126455045472297),(335,140204712730676),(336,732935465365507164458017128456),(340,9408879932815079538728),(342,9335047911177784369204),(344,5172638440232512420829926620635289),(346,828759099600830504),(350,828759099466383400),(353,17614096561584327188257083269163991089),(373,1008927826794635420),(378,123708548587693),(384,139104194527408),(387,7416298266895443984529),(396,140203236253737),(401,981902929958609095),(408,1819512527936544812),(411,959376132037197876),(415,11879702568),(416,1040449724912705576),(418,12483698833),(420,13960060968),(425,12953460776),(426,11879456808),(428,2109610781212689651809977171755033),(431,97020208170713515693719577),(435,12550823988),(436,12013690932),(439,801735851965055028),(449,103916265316404),(451,101715899752500),(453,846777896962129972),(455,828760198978109492),(456,846774597487591476),(457,846777896022474804),(458,15237560097920201842711),(464,123709823754400),(465,106115287646248),(467,136902151184436),(468,38387195238936259928244256),(470,136901614051380),(471,14429650968),(476,6287809440370020653111814417072132),(478,1116998273120534569),(487,1585336894333091865),(488,106115556941876),(501,1148539965200146604),(505,17114652870),(510,103916399468596),(511,139100906020916),(513,106115557072948),(514,136905708019764),(515,139101174472756),(519,93700237387182361523978262),(520,1139508573870653492),(521,139100905775156),(529,2535563673064374704558034179661849),(535,14093884498193162969135),(539,1139527266910634036),(544,968384434159108228),(547,17047224511),(555,4686035991409254072349),(565,1148544912935420097),(572,707149264204210309),(573,136901613223976),(578,86321930862632),(579,139102449238040),(580,876646),(584,154484739457046),(593,119860593197189),(595,954875284611965060),(604,10330559509787341668357),(606,12483698728),(607,16980295766),(613,122112945239820544485171238),(614,631424986976031819071848169606),(615,1035941177416278150),(616,139103724798145),(623,1144053407936053374),(624,123709958095049),(627,136353804181589),(628,487786762452263784792686043161),(638,15053020595190753755202),(646,119860593524838),(656,126034501605920164077404172),(659,64986551926765506207555719),(660,31132533264378840922398740),(668,1062190941012775680964485652501),(681,68010010372119423100321844),(688,1139540462862303411),(692,262470492148165809933201719312),(694,64080447601123426092523545),(705,102767402377213166832230452),(716,1148524020469530799),(720,136902620020800),(731,572010485164548121),(739,1441187619047546897),(740,1148541614467653789),(742,122060220711062),(745,1013428127551529110),(757,9335169517714109235360),(758,76776087812551869449257115),(777,15385147560759206051860),(778,136902083592256),(781,139103322218702),(782,828758549710569512),(797,1022420481855356980),(798,391859901187727385),(799,139654621479124),(814,1117016417613045964),(833,12987079838376689000521),(839,4685887372619134738452),(870,8265145769249046364316),(875,4021795574921199894572),(878,1139540462862303396),(880,4685936918815998222361),(882,3210116314928714588185),(885,558506281070346284),(893,8707732500884695056524),(894,15034138720),(908,58488567378209362339718681320772436000),(909,257513593465923039463133675537),(911,15385147566806989971524),(925,27808430027330176501858324),(956,123155503390753),(959,4685765755087962161160),(960,126456656355462),(963,940872213290140359027742588972),(965,15168282825),(967,9335174014165904039988),(977,1878068120661958733),(983,140202431144111),(988,1116978479695929377),(991,1787965337157812228),(994,1823994134176776196),(995,1842008532686258180),(996,7748326147773932134452),(1009,3481873),(1016,3449113),(1018,3514649),(1019,3547417),(1021,3350811),(1022,3416349),(1030,3252517),(1031,16711360564),(1035,13023869716791220813832),(1036,3481897),(1038,3547433),(1039,14942340130748496445506),(1041,1783483730447679532),(1042,846777895284269108),(1043,1819512527466643500),(1044,139104194666697),(1054,163285999861785),(1056,69952773394358380187920401386791182358),(1059,3547447),(1060,1139547607807819828),(1061,139103322054832),(1069,3547457),(1071,1116978478018699361),(1072,119688268305299409180672066),(1075,490934144717930540),(1076,175926222913561),(1077,3449161),(1084,3210116292387920879638),(1086,38387305766268417840873500),(1089,1117003218775326857),(1096,572013783364026409),(1100,16980148388),(1101,123708817023016),(1110,828752501322260532),(1120,828752501658509364),(1123,11806479192864682352657),(1125,16711360552),(1132,3468379739161513762841),(1133,1117010915356762244),(1136,1013428127148482706),(1139,139649050722388),(1150,702640713217089569),(1151,1040471),(1152,1139537714150539464),(1153,4686036001307006148633),(1166,136903627317288),(1168,74357461256934832571056168),(1183,69824827506726),(1194,4685864848026344169497),(1207,13758963848),(1208,9335124485016370446388),(1209,4686035991409253941277),(1210,129755525840936),(1212,127008694264009),(1214,77078282130749906077515828),(1217,8486331026406911295528),(1219,8322211925),(1221,846779546632224820),(1223,9408875427566387265726),(1225,869298092712796223),(1234,990909030104014900),(1236,1108012517094187048),(1237,14631420108),(1240,67402226679026490905428000),(1242,572025878663045185),(1243,1148541614467653785),(1244,2150190459327278751536607739977749),(1253,130855843930257),(1264,4686022485558174384160),(1275,1117016417478754461),(1295,8194885793540530675556662273974297),(1301,1711436585126027349),(1306,10330568534581466963993),(1311,1396172514904227881),(1314,29319845686869884097708052),(1319,175926223011869),(1323,240188780772654411993527296020),(1324,9408852907366608699432),(1325,15385652018895737552981),(1326,210015244755038),(1327,1540282755446382614),(1334,119695093600579740726640644),(1339,3383607),(1340,2547993),(1344,210015244755041),(1345,3416445),(1350,126043946487514037456699436),(1356,126035128817739416782471212),(1359,53332488675393),(1361,19647332235236435579535368),(1368,3383679),(1369,3137917),(1371,7121289984300595519633),(1377,2040023),(1381,130306355986516),(1382,16711139414),(1387,3210116313280856506393),(1388,940872213290171893021227204652),(1390,1002816060207582238714305232900),(1393,9408879927317521399849),(1395,31435871731112847163596822),(1397,3416405),(1398,29319919527918515347783700),(1399,1480779323962796200058800211902473),(1401,3514721),(1407,11806353092076257116189),(1409,3449173),(1411,1927609368179343420),(1413,792724803009544232),(1414,101715093651496),(1419,123708548628616),(1420,2629943),(1422,1261048030589878297),(1427,227053312294950),(1432,16980345020),(1433,139104060145843),(1434,262470492037476332793191841836),(1436,16711868600),(1437,846777895552704564),(1438,4685896368825353682976),(1440,13023815693936053395461),(1444,1139534415615606868),(1446,4686035998008136040480),(1452,138546787024920),(1454,954848891298914397),(1455,29319587432472646057697300),(1457,17114800312),(1460,2150158272886700134584116373004294),(1461,1013428127148482695),(1463,3383655),(1464,1720444883154198590),(1474,10920936402532599889945),(1476,11806488200064071442464),(1487,7416311777694326096017),(1494,1396185707835703334),(1499,2629929),(1504,2040039),(1506,1585320401457348673),(1509,1441221704109391904),(1515,4686022485557972975654),(1519,32039670540121858879045636),(1520,6973441285742551375964),(1521,95668719894569),(1523,3449129),(1524,1720444885033271361),(1528,936859236699774985),(1531,28412966877232324765974536),(1537,175928370536496),(1539,11806488217657465602077),(1540,3514711),(1551,1139533865390080096),(1554,9334881253798960111668),(1556,4612235510912603635741),(1565,37783433354935644885319712),(1571,10330505479785952755729),(1573,4612068857384486019092),(1576,15938549880221713530900),(1578,869298093920936096),(1580,1585336894333091869),(1581,13758963876),(1582,262470492295739760873408970758),(1586,15385147574503101579341),(1589,1013431976714281105),(1590,1711498158918287452),(1593,38386973855493776128262164),(1599,16980394148),(1608,1860056471401144342),(1612,1878051627853185044),(1614,2398355975300804952081),(1616,29319845686869884097691656),(1618,1396172513494769689),(1620,864776896871931929),(1621,1720444882952634419),(1622,2287567419519688425480),(1623,13758963888),(1625,170432825442329),(1627,257506036793998641153001570312),(1631,37782068079683264107937804),(1632,123709353992340),(1633,27808430166941764950343700),(1634,227806659927586938473215590408),(1640,10921215611965601529864),(1643,846777894210412596),(1652,1860034479557951510),(1655,4686035995257544867872),(1658,140202632265903),(1660,170428664692761),(1662,1711436584052031539),(1670,8523538517),(1672,14362550358),(1679,15089999660526313381934),(1681,1139511872674177076),(1685,828760197904244788),(1687,2398355979149968146454),(1689,153935990169608),(1691,11806479192864883712025),(1698,292754868647698440),(1699,571992889354297352),(1701,89464347903039054343880729),(1704,1022420481855488052),(1706,1022418281489924148),(1707,12544348966810663755796),(1709,1139528367697264668),(1714,3468402264857574031380),(1715,900799093062967305),(1718,314470321470415540720478142508),(1719,572025877991792678),(1720,828754151395762311),(1721,3800443658184346378260),(1728,1013430327111319709),(1730,19647332149671341664157713),(1732,138003139313814),(1735,130856984846512),(1739,16980590780),(1740,1035945576267300947),(1742,609136323133138821465012076679),(1744,1139542110049198132),(1746,9187347846801478811700),(1747,68010194789996373361197108),(1749,140204444229684),(1767,968358592548855860),(1770,1720444885033402430),(1775,138004548583588),(1777,170430141308966),(1782,27808430103891370167140360),(1792,38388006895683750760792096),(1793,4685909893919564873760),(1794,841831266642862133021270769670),(1795,170428463259667),(1796,13208337187768711561257),(1797,12987079838376621940768),(1799,1585320401255964704),(1800,123622995615123215392964633),(1801,46525130010744942251767835077227315225),(1803,1148554259388358860),(1805,3394583749617892139028),(1812,136903627317300),(1813,1720545490481061935),(1816,1261030437799796743),(1817,10330505466592283009046),(1821,12987070831176964505632),(1825,208915598762076),(1833,11216408561937858002960),(1836,170427591024662),(1838,10367633169960086642720),(1839,1711436584052072507),(1840,71947041447395284874866505534908137497),(1846,1121513416210718772),(1853,140203236450505),(1856,115465402853049207104331808),(1859,84633957858827069777190932),(1860,1441220604597854240),(1861,841883854657747412419073966085),(1864,139102449631420),(1868,14093884496543492988990),(1870,210015244632123),(1875,14021056788617746849869),(1879,14905446628855839596585),(1881,257511175503540295367743766536),(1882,1711471770773463132),(1884,136353469243408),(1885,139103321694260),(1889,19647332235236435579551764),(1892,1139540462862303419),(1898,1117003217700716560),(1899,571978045544669192),(1900,1139547609151111352),(1905,572025878662660121),(1907,562985691508899862),(1910,4685909891720541642777),(1912,122408425186410819356295234),(1915,2109531549725444853037173026586632),(1921,12987070831177568526368),(1922,12987070831176427241489),(1933,968388282584014983),(1937,31132238211055851418157078),(1948,2089209),(1952,170428664791065),(1953,1396172513696170031),(1955,421967749342159459622477478531062644752388),(1959,106390084249001693230407705),(1966,9150490364358582894632),(1971,5608481308422950846488),(1975,3579082729299630096406),(1983,15168020532),(1987,15839584420),(1994,1540300897388216345),(1996,9408979025201693458618),(1999,1017930077441392789),(2004,114859759342597481028755488),(2005,123709957939360),(2006,123314344747336099095494722),(2011,136349642924065),(2012,9113646445497033195572),(2020,16711688244),(2023,1139511871331786804),(2024,1261089810957910024),(2044,140202833731774),(2047,9334881261495541506100),(2053,1441221704109490201),(2060,175926223011865),(2061,15503720512),(2064,17114652807),(2069,373821311207809031),(2078,227057674985566),(2082,16980082852),(2084,38387896273771601955659817),(2085,1013431426018943123),(2103,1860038328989499417),(2104,262470492369558262365773406226),(2106,7896071240446439505981),(2116,31133234447846165530746900),(2119,262474421489161483201370275844),(2121,15503564852),(2122,16980435108),(2123,11474370266987869519910),(2125,40878264097695866566059366890449608712),(2126,462804790350056340991316879557594156417028),(2128,463918595274252313),(2129,12986944727637813633041),(2131,1148541614467260561),(2135,14227914836),(2143,436899747228983361),(2144,15237506058024618049574),(2145,68310360011387797246804053),(2147,12618036865013211799574),(2148,2398355973651537510408),(2149,529902414568618331010683641881),(2155,1117002668414541833),(2159,3394583751267159580692),(2162,462804790350056340991316879557594626301958),(2169,1261030437329993735),(2175,136905774579814),(2181,122113314174702018139258909),(2182,869299194304897169),(2185,11806208965891655467037),(2192,1648378493358686257),(2199,139654620438613),(2200,1108016365720846471),(2211,572010484829167681),(2216,1860038328989302809),(2220,13758759076),(2223,2535563671855448907461402672087084),(2227,842263300809064500),(2233,170436315299878),(2237,14942245541958624911366),(2238,4686035998007800348697),(2242,2150098845719447346883892655210500),(2252,12986944723789791436832),(2258,11806353092076256960529),(2259,38388006841624610166013981),(2260,882806693041438772),(2262,1720444884832075841),(2264,732948758678933967724783665156),(2265,572024229395660865),(2268,1148541614735728785),(2278,1148556451766411303),(2310,462816753787436183301046310123763551748100),(2312,572025878663102529),(2314,15089819494548301324294),(2320,1116978479696093205),(2321,9371648634557662142485),(2323,32945590051500394952376348),(2339,10330361342607443001361),(2340,1261030437330010129),(2343,770030744179842629739735072788),(2345,122060220711091),(2349,123708548448429),(2350,1035942826683719814),(2363,1261061224729354257),(2368,12987070831176427577376),(2389,11806488217657465446417),(2390,139104865665236),(2397,114859759342613973703311405),(2403,871594416375427377095636434969),(2414,138552828133500),(2416,12544348973407935283220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2579618 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16f402689551491 0x428451b8029145a 0x280c001800f0016 0x1c344d5404181da) (w 0x161c635872b0bd2 0x369c0f680bf06ae 0x1044e683d10476 0x28dc351909301a6)) (q (w 0xc007800b2142 0x330431480ed1406 0x1c0a08029145a 0x10647f800a8053) (w 0xef419b897d0999 0x1d6481083f30632 0x5e40208a4908d6 0x2c8508a370b7a))) (q (q (w 0x3b45018003001e 0x219a001c0070052 0x2782005c7850a2a 0x3a468f400f8cae) (w 0x17d402783d90ff6 0x10c48d9800f0c0a 0xa007c76b0cae 0x38a449b40299586)) (q (w 0x3ba020c0071e72 0x1b6482440498052 0x12e3b586d10096 0x13600380d70005) (w 0x18a43af87411349 0x744a5804b1432 0x27ec512807b0da2 0x287401d80ed1e72)))) (q (q (q (w 0x1c0018bc11436 0x760248029009a 0xc0148fc91385 0x23fc00ec007003a) (w 0x24dc4738e6c8053 0x1c00185a31e72 0x5a42578ae68077 0xee014803a8093)) (q (w 0x482024c6d10091 0xa401d80ed1e72 0xc5e0801d009a 0x1c58689328007) (w 0x3d9c2ad8b5e803b 0x36840938301124e 0xcfc13182b50106 0x9f41ff80fd0072))) (q (q (w 0x25d46a88d550916 0x9a400186ef18fe 0x91c6b84029800e 0x1841488983010a) (w 0x12141348341013a 0x26c42ea4039800e 0xe3c1e98f9f0e96 0x12f447e83670716)) (q (w 0x5bc15e806106aa 0x3ee44908b5d010e 0x1134242803904d2 0x1c3b580030cf6) (w 0x20c04889828077 0x12c01d8a488097 0x230401c8fb91242 0x19ec22682690006))))) (q (q (q (q (w 0xa45ac8933000e 0xee00380ef003a 0xe3c45180fd0c25 0x12f448883672146) (w 0x12c04382bd06aa 0xe41f48a031242 0x180424288c112a6 0xec3ad8a131266)) (q (w 0xc00e802916b2 0x3bc134844d0cf6 0x26d4524401d800e 0x1c0018b591426) (w 0x89c018910a8053 0xa9403983b88073 0x13676481fa8077 0x4254849870f0706))) (q (q (w 0x1bbc001890112e2 0x373c220404f800e 0x127446d80b70ba2 0x316c44c873f0e96) (w 0x32aa028c00718fe 0x29dc5588bad0cae 0x19e48892ab10a2 0x9bc46d842b060e)) (q (w 0x1f22035c00700a2 0x1104191859f01ba 0x2642c2896f09ee 0x236c03380070dde) (w 0x14413783870706 0x19ec0498a3704f6 0x19e0038a490856 0x4cc2098b330721)))) (q (q (q (w 0x22aa038c0070dde 0x3164039c733036e 0x123464c4085a366 0x442c01c881f1146) (w 0x10ac1138e030c06 0x254c30180848123 0x9ec0018a1300e2 0x1e6439e80aa80e3)) (q (w 0x1cc343409d8462 0x244404e85f12366 0x280c10d86570172 0xe1c3778a3704f6) (w 0x1c413788db0706 0x1c524804f146e 0x12342b1852080e7 0x207c37588a3038e))) (q (q (w 0xe45c4809107ae 0x180c603910b2226 0xe621582271c06 0x2bcc15180310995) (w 0x215442c8a7717ce 0x89c1d4803910a2 0x1c412c807312a6 0x280c51b827b0da2)) (q (w 0x29242158067009e 0xa43c18a13147a 0xa600e80a70006 0x13e2018c4d30165) (w 0x34bc24e83351d72 0xe60a588db031e 0xcd48d28bb70541 0x96403280991222)))))) (q (q (q (q (q (w 0x1bc462d896f092a 0x86c21480390062 0xcd440b90a28073 0x79401e404f80f2) (w 0xda41cc8083107e 0x19ec1c8808906b6 0x8c409980031426 0x33f41cc403d800e)) (q (w 0x21444298a771506 0x10a401e83d308b2 0xc50986010436 0x2c9a01ec0070012) (w 0x293c61488510e66 0x254c033c3e90852 0x2aa039c03d00e3 0xe1c46d80710462))) (q (q (w 0x13c488807304de 0x9ec01c8a030da2 0x2d645718601146e 0xa43ad80091426) (w 0xa6003801d0006 0x13201cc44109ed 0x236a026c70f04fa 0x316c8d48031093a)) (q (w 0x74c3e44073800e 0x1e2c441874b0c76 0x236c0da8031033a 0x254c099807304de) (w 0x39ec51b827b00ce 0x48445244031800e 0xc50986010062 0x2924099806a8063)))) (q (q (q (w 0x240498a3704f6 0x1102035c0070cf6 0x16141e984f7104a 0x195c1238b3d0132) (w 0x1c103844d0cf6 0x28dc0da827b00d6 0x144524809304de 0x19ec0188b590012)) (q (w 0x215c22c4031800e 0xa9410d84291032 0x65c412806507a6 0x9bc29388db0106) (w 0x4cc01e823104b2 0x13c48892111492 0xc50986011406 0x9ec3688071000e))) (q (q (w 0x48445248ae3146e 0xc45018b590c02 0xc00e80291426 0x8c4293403d800e) (w 0x9ec368804f1222 0x20c2f88901146e 0x3ffc7e7826f0ac2 0x280c0998c250826)) (q (w 0x13e00386ef0006 0x24524827b0109 0x254c0018a130c06 0x132027c007009e) (w 0x28dc48089712126 0xc401e86ef009e 0x1c00e80030052 0x71200ec9331442))))) (q (q (q (q (w 0x28c4e64029880e 0x1c00e80319266 0x21c30e827c803b 0x425463f804b1aa2) (w 0xf600382691182 0x1c7bf874d06dd 0x7400180ea809b 0x448200ec0070062)) (q (w 0xf0c74e827b1d02 0x2f2c22c8eaf0996 0x2334116842b0356 0x1a3432480148063) (w 0x20a00ace810d0e 0x1c1e88b3b19ae 0x1467058e12809f 0x291c37784130db9))) (q (q (w 0xc50985f10c02 0x160a035c00704d2 0x1c5758a8318da 0x27c2b2816a80e3) (w 0x2f2c7a791ad1c56 0x214c41f88a311e6 0x3804701865300e2 0x10ac1e983d907ce)) (q (w 0x1dac134822d19de 0x35448614073800e 0xf441d180858726 0x284c3b58073139a) (w 0x1ac1348a3d0006 0xa0c6974089800e 0x386c27e82c3242a 0x5542148e0f1dce)))) (q (q (q (w 0x8b43438f4f0a76 0x284c51e8f050123 0x28dc0358003045a 0x2245248a03028a) (w 0x1c7c41f4093800e 0x24467c85150a22 0x3b541aa8b0b04e6 0x51451b80931222)) (q (w 0x29240358a3d1406 0xc5098f4f0112 0x396459a4091800e 0x1fb472e8e8914ee) (w 0x4b1c1af8e0f08b6 0x3d3c29d81550852 0x24411692810d0e 0x1ac51e80031426))) (q (q (w 0x3d1c08192e08123 0x1c439987311e86 0x2a640a283d3146e 0x2bac1348a3d1406) (w 0xc5098a831cbe 0x1ccc7a04093800e 0x231454683d300e2 0x2a0c7d480931c22)) (q (w 0x2d0442d88470fee 0x8b404888ab1146 0xc509806b04d2 0x22600380891492) (w 0xaf4027808b1f3d 0xd4c1d183931aa2 0x1c134800307a2 0x242db8a48809f))))))) (q (q (q (q (q (q (w 0x261c5238a210117 0x1ac02789cd0112 0x1ae00380031426 0x291c37784130f35) (w 0xc50985f10c02 0x543c24089800e 0x398445588ed11f2 0x8b43b58cef07ce)) (q (w 0x2160038084802b 0x292414680751a89 0x3a9a048c01d045a 0x20fc2b48aeb1506) (w 0x3d3c1168cf91c1e 0x1a1c29d80910127 0x2924146822d1e9e 0x284c51e8089002a))) (q (q (w 0x29c00e806b0006 0xcc450f409189a6 0x38c456e8e5f1f52 0x2d0442d87f71506) (w 0x26611688ab1146 0x26404884231405 0x22451e80031426 0x24600e80a700d6)) (q (w 0xc2045c0070115 0x1fd453b8ab110b2 0x46640288ef10fda 0xc611686870d06) (w 0x261c523808b1441 0xc50980890122 0x2cc45234051803a 0xc50985f10c02)))) (q (q (q (w 0x489c29c807e8113 0x45f406c8c730876 0x1dac3ce8a3d02ba 0x2241e7407f800e) (w 0x22e00389cd07a2 0x156c51080b507d5 0x1a1c71d86450ca2 0x2ada048c0031426)) (q (w 0x159c1f5891104da 0x19143288a031442 0x8543438e3b0122 0xc509808b1492) (w 0x291c4e683d10112 0x28fc51b408b800e 0x1bfc36b828f18ca 0x21f45b88dd51d32))) (q (q (w 0x1e2451086e705ce 0x28f43b5807f0f0a 0x27341e880890376 0x211c0018a13148e) (w 0x2ac44518a831156 0x1ac028808b1142 0x1fe00380a7003a 0x49dc65289931221)) (q (w 0x1c1e88e7b146e 0x5742c68f6e8123 0x280a04ec2151442 0x85404e8091163a) (w 0x211c3fb807f1492 0xc509808b1156 0x22400e80a700d6 0x1c02889cd07a2))))) (q (q (q (q (w 0xc05292ac80d7 0x316c40c8cd080ff 0x1d493b8e170fe6 0xd5c1a6891107d6) (w 0x1aa03ac28d064e 0x14602889cd00fe 0xc50986030b6d 0x53c00d8f4680d7)) (q (w 0x28dc213842105be 0x2bfc69b81830312 0x214c41f87ef1cf6 0x184c65f8c4b1442) (w 0xa7c52383e90c7a 0x88451e80031426 0x24510407f800e 0xc5098987148e))) (q (q (w 0x3a1c5774089800e 0x62421382df029e 0x1fbc57f8d370306 0xfa43098cbf10a6) (w 0x292403f8a030112 0x8840018a1300d6 0xa6003802880d7 0xa403fc85f148d)) (q (w 0x254c053806b139a 0x740bc80512442 0x28da014c0031426 0x134412c82690a52) (w 0x1fc0038003086e 0x273411080291406 0xc509922100d6 0x74028895302f2)))) (q (q (q (w 0x9142cc4029814e 0x5141a983a3003e 0x9a03fc00704d2 0x55403a8a450ab6) (w 0x28840ae8878804f 0x884301807f004e 0x5e4910806b139a 0x29c00e805112a6)) (q (w 0xc50980291492 0x33d470b8a20804f 0x28dc00f87812112 0xad47dc80571242) (w 0xd4c1d19159057a 0x280c0018a1304d2 0x40ac7024075800e 0x1fbc29d8aeb1aae))) (q (q (w 0x3a1c03d8a571942 0x2240138a0300ea 0x180c51e80291492 0x488403589cd0442) (w 0x254c0bc80031426 0x76053801d00a2 0x9e0c1873b0921 0xa63558a5b0d51)) (q (w 0x1c028c80f124d 0x261c56180ee80d7 0x1ae00e800300d6 0x146003800300a1) (w 0x33c48f9147126d 0x11ec59c8b6301de 0x17a03ac007003a 0x344430088ff153e)))))) (q (q (q (q (q (w 0x1441d68e2916c6 0x17e003801d00d6 0x216c5418b890015 0x2a045a688f911e6) (w 0xf643b586010436 0x1de4677400b87ce 0x180433d80410016 0x134c00c891f00a2)) (q (w 0x2c85f80ee8017 0x6403a805f123e 0x74028860109a6 0x484448f400b80d6) (w 0x34340778757080a 0x249c3c181bf003a 0x1c035800300be 0xe4441f91728083))) (q (q (w 0x300a014c0070052 0x216c423881d0076 0x1c64455881d00da 0x1b4413d80c90652) (w 0xa201dc3e707b2 0x1c2014c0031f3e 0x2f1457688a30e62 0x1bfc860888080db)) (q (w 0x191432a87ad1c0a 0x3f47b3803f00da 0x1d143a6869f0722 0xf4c01d82590052) (w 0x249c3c181bf125e 0x2494368827b0006 0xa600384290436 0x184c2078165023d)))) (q (q (q (w 0x21444298a77004a 0x86c214802908b2 0x247c0018927125a 0x2452012c1bb000e) (w 0x247c13d802500ce 0x1d4c5b18dab08f6 0x17c4968041126e 0x1ac00e8bc1014e)) (q (w 0x137a005c0070016 0x2b0c14f80f10dc2 0xc85789c1142a 0x9600384d30032) (w 0x944c38ac301e1 0x426a012c00b003a 0x1450b84cf0856 0x1b3450484a71f32))) (q (q (w 0x1cfc3a582eb0a56 0x32a413d90a100f6 0x31fc0a486af1382 0x1e3c203841308f6) (w 0x28547488ed901ee 0x19ec8578acb13f2 0x1600380031782 0xa600383fd1315)) (q (w 0x144c3810901e1 0x281c27489468077 0x241e984130d5e 0x281474886ef0f1e) (w 0x1c4c380f10006 0x384453c84ca807f 0x8b42ff8fad103e 0x22ac40e80448083))))) (q (q (q (q (w 0x317402080311bda 0x32b41ac814f02b2 0x290413d86d10752 0x8b4701807b1472) (w 0xc2020c0070856 0x43c42c895115e6 0xf4c2f88aa308b2 0x3a443c781490826)) (q (w 0xc5e0842b0082 0x1c01f807b045a 0x488c2458dec8063 0x52420986af0be2) (w 0x292c74886ef0f1e 0x10600381790006 0x10400491cd1a89 0x3c401f807b0062))) (q (q (w 0xec1168005130e 0x21244e74031800e 0x3c43ab84050062 0x940038005130e) (w 0x1600e800b014e 0x2d8c59c90cb142d 0x240c003800308f6 0x27040918003215e)) (q (w 0x287403940258006 0x20a018c6011dda 0xe3c04a826306d2 0x330c01480fd097a) (w 0x57431e858d12ae 0x2d8c59c8031144a 0x94300826908f6 0x1c11684d30032)))) (q (q (q (w 0x390c55981aa8053 0x24a00ac601002a 0x14ec0aa8429193a 0x180404c8f031e9e) (w 0x28ec018c27b045a 0xa400a8bc11486 0x3ce42698019004a 0xf4c29c8b06802b)) (q (w 0x193c0ae80851aca 0x2ce44e889c30ed6 0x1804134847b16c6 0x2742014c0071392) (w 0xa413d8f391dc6 0x2f0400a89c7004a 0x21200ac4d30032 0x29c00a402587a6))) (q (q (w 0x56002801d0016 0xc5078609001d 0x285c3b5812d2422 0x42bc116847b16c6) (w 0x164003800313f2 0x8b400190af13f2 0x28040398a06801f 0x9467740298c02)) (q (w 0x3f445640258ed6 0xd7c2148e1b2032 0x945218007045a 0x9a423d8b630052) (w 0x1c0078601045a 0x280401889fe8053 0xc600780291782 0x108c6a2827b0911)))))))) (q (q (q (q (q (q (q (w 0xa4018807b045a 0x1c7e4400f801e 0x1dac5f080848053 0x9a423d8b6313a2) (w 0xa44e08783008e 0x1c001867b003a 0x2c0c8798e048063 0x1e2462888e90fee)) (q (w 0xb6c4068a6c8077 0x29dc40c8b852362 0x32dc3f687f30226 0x1ec0aa8e33004e) (w 0x85400386d104f6 0x27244e380470062 0x29c00785a11382 0xa400287831782))) (q (q (w 0x19ec00e800b002a 0x14450940058006 0x2c3401e400b8006 0x15c4083400f800e) (w 0x3c49580530c36 0xe3a007c007000a 0x1c1d34015800e 0xa60038402803b)) (q (w 0x49a018c0070721 0x1c1b4403d800e 0x1060038366807f 0x9ba022c00704d9) (w 0x1c6914047800e 0x1660038d2a80a3 0x373a02fc0071b49 0x1c75d4067800e)))) (q (q (q (w 0x1b6003826080d7 0x2cea039c0071f71 0x1c2084075800e 0x216003828e80ff) (w 0x1012045c00716b1 0x1c8494091800e 0x256003812a8127 0xf4204cc0070265)) (q (w 0x1c09e409d800e 0x2960038552813f 0xab2055c00722cd 0x1c23d40ad800e) (w 0x2d600382688167 0x2c32051c0070145 0x1c1d140b7800e 0x2ee00388c08173))) (q (q (w 0x296205ec0070909 0x1c4ba40bf800e 0x32600381068187 0xdba004c0070011) (w 0x1c15440cd800e 0x2ec5b5804a800f 0x22a069c0b5016e 0x2b0c516400f801e)) (q (w 0xc0358c1f01af 0x7ea06cc08b000a 0xc5c01f803d00fe 0x212c41488e101ee) (w 0x17aa03fcac3145a 0x36e561823f0b0e 0x38246cb84a91b11 0x11540a5873707a6))))) (q (q (q (q (w 0x2dbc42b839f0732 0xa9c409881914ee 0x36c488833500f2 0x254c50186d1041a) (w 0x9ec215807f145a 0x261c0088ac301b2 0x3c04580050016 0x28c0088ac3139a)) (q (w 0xc243800b130e 0x24524400f8116 0x22c4c380111586 0x28b2004c00f0016) (w 0x1742007c6fd123a 0x34c0398f9f0e96 0xa4402e80610006 0x2dc05d804b010e))) (q (q (w 0x35cc5014011816a 0x3bc4a9860f162e 0x3f400788cb0022 0x18425e8041002a) (w 0x2ec0258087057a 0x1ac400280b7017a 0x304499400f816a 0x3e004800b001e)) (q (w 0x4600280d70df9 0x171c322903d10a1 0xc1c82589110d2a 0x5b42e9803d046a) (w 0x5605189cd0856 0xcd41038b9f1221 0x183c1f4845719de 0x2734524801512a6)))) (q (q (q (w 0x1604470803d02da 0x5656180a3136e 0x2640cc84790101 0x10610b871a807b) (w 0x2c4055834501c1 0x23401e88db008e 0x4aec3c3403d8132 0x23cc1b1885b1506)) (q (w 0x29745eb83d311f2 0x1734825864503da 0xc9402d80d50196 0x6b40cc81fb068a) (w 0x19c0b68293019a 0x161c01e800d007e 0x280c22380411222 0x2734215876b0f3a))) (q (q (w 0x26411a80a31586 0xde3078036801b 0x1bfc381800d12a6 0x9ec358876b2092) (w 0x280c36880a3139a 0x3bda006cac3002a 0xcd4111807907d2 0x263c4888953083e)) (q (w 0x2924853866d0562 0x273450186d1001a 0x1ac40018ac3002a 0x36051827b0f06) (w 0x56077827b1add 0xc9c19a8caf012d 0x254c1f4820d08aa 0x378c53b885100c6)))))) (q (q (q (q (q (w 0xf60678a490852 0x10606780491405 0x3abc41f8a831cbd 0x9ec03b40498996) (w 0x5401e80408097 0x4400680ef04f6 0x360058009001e 0x28c00680cf1399)) (q (w 0x247a00ac3af001b 0x3ce400e89371ade 0x24a4499827b0ece 0x24007800d002a) (w 0x289c5e08a2c8013 0x7ea006c009000a 0xc04980850e1e 0x3dc5618a37001f))) (q (q (w 0x22c4c386ef097e 0x20c46d8d9c802b 0x3604251403d8eba 0x10607a8235008e) (w 0xfc033859f0bd9 0x8d404c8041007a 0x26c524803712a6 0x28dc4e686a30eba)) (q (w 0xde05187831586 0x33c51b809b225d 0x2c00a803701de 0x2f8a005c00d0012) (w 0x36363913118aa 0x2c4968bc11265 0x2c6465240098012 0x347c005c42b2016)))) (q (q (q (w 0x17e4381870109fa 0x96403840158c16 0x20643c48b8507a6 0xde41f88431506) (w 0x319442b92bb15b1 0xf640a88191506 0x14c5a485710191 0x2b201fc003142a)) (q (w 0x14c822861b0ae2 0x445618a47016a 0x2547ae80388083 0x3143934039813e) (w 0x30ec42886e71562 0xc425e83d308b2 0x244411480390156 0x160462d8017014a))) (q (q (w 0x2b0c3b580b502f2 0x13f468f9018802f 0x2102018c7030e02 0x5541098cb30502) (w 0x211c54192bb0856 0x375447c88f311ea 0x29c30585f90062 0xc5098a3d0ed6)) (q (w 0x10421580171406 0xc60088ac30012 0x40c57789b91a8d 0x386c4348e8907ce) (w 0xe6215821319de 0x1dac5418eb500e1 0x238c1ca8c4680a7 0x1b9c43f8a2b0ad6))))) (q (q (q (q (w 0x317406187c717be 0x1394245848f091a 0x1ae435b80e309c6 0x29c13982830d66) (w 0x284c0048a3d000a 0xe202dca030006 0x280c51e80a7085e 0x10456180031426)) (q (w 0xc402988f30012 0x104509842b002e 0x2b0c0018009016a 0x16c65940318022) (w 0x1fc47038dd50e02 0x215453b8ab110d6 0x10ac00b803110a2 0x2b0c00480410ed6))) (q (q (w 0x1ee44b940178022 0x284c00b803192a6 0x2b0c00481790006 0x842d540178082) (w 0x209c4dc80c70f8a 0x55477388c722be 0x8a46a282830502 0x1fcc3f187ef15d6)) (q (w 0x3d0439c87f510b2 0x381c69987ed14ee 0x244469987ed14ee 0x28f42f88c6b21ae) (w 0x280c0018a130cda 0x2fa010cac30b92 0x2ac25e81fb0f5e 0x386a01cc0b5009a)))) (q (q (q (w 0xe421480fd0042 0xc50981791f6e 0x183c86f40219586 0x844a992210f72) (w 0xc00b8a131492 0x2b0c0048179014e 0x143200bc0410022 0x3e1c0fd86f10152)) (q (w 0x24c07a875d1352 0x8605a8a370d46 0x329200bcac3002e 0xc5c0fd4039908e) (w 0x3dc414884b00a2 0x17ec3068d6c8083 0xd8c702832f0d7a 0x2eb425682a70e6e))) (q (q (w 0x2dbc025881902b2 0x1fcc6568aeb14ee 0x1ec36887ef0fda 0x1ee40208a031d0e) (w 0x291c03589532442 0xc13d8a13147a 0x113456183bd014e 0x3a020c42b02f2)) (q (w 0x28dc52386ef01ee 0x2922007cac30082 0x3e561800f0112 0x244478d808f0105) (w 0xf4c193833500ea 0x554109800b1e46 0x113456183bd0856 0x8a005c58102f2))))))) (q (q (q (q (q (q (w 0x1240ac8e6122f6 0x10ac7598cad065e 0x114c6a5402380f6 0x1ce41b1803b007a) (w 0x10ac1cf8bad02f6 0x404501403b8ed6 0x284c018827b0016 0x2b0c00b800f0006)) (q (w 0x2e00481790022 0x1fb48af86651921 0x34cc7738275065e 0x84c0aa8d470efe) (w 0xc5098a3d014e 0x25e4501807b001e 0x314898403d9586 0x1d4730808311f2))) (q (q (w 0x941e983e7008e 0x3edc351842b19de 0x2c51b875d007a 0xc5098a3d0062) (w 0x5e42268ac3077a 0x240088017001e 0x69403491848017 0x5fc22a801b034e)) (q (w 0x1fd442881cf0392 0x20fc4228a770ffa 0xfa40aa8429194a 0x254c91087b90be2) (w 0x25e42e484e1146e 0x28f40018a1302f2 0x351200dc66d1586 0x1ec012c1791f6e)))) (q (q (q (w 0x2924146801b1406 0x2b0c00b800f0016 0x2e0048011014e 0x212c21583271e45) (w 0x42bc85089f90246 0x574000821f007e 0x1ac25f8d5b255a 0x4392000c00325ba)) (q (w 0x20fc9278aeb0f46 0x57456b839f096e 0xc060863e801f 0x1cc07c40178f3a) (w 0x6e05a80030166 0x5a018c4e71425 0xc9c69740178016 0x1bfc7d5872b040e))) (q (q (w 0x23e45f48dd50c8a 0x9ec0ae839f108e 0x160421590af1412 0x3e13d800e807b) (w 0x23e201fc00b0085 0xe62158be90072 0x8e40aa8d851215 0x10ac01c86451f56)) (q (w 0x469c4a5403984f6 0x1134109803920ea 0x343450d40399a1a 0xf401f8bc10072) (w 0x4400580010006 0x282201cc0170012 0xec011403d8ada 0x1c0c3808015006e))))) (q (q (q (q (w 0x28744fd86d12092 0xf413d876b014e 0x3a00ac0030012 0x1634850802f1402) (w 0x29c001803d002a 0x3e3b5842b0012 0x3c50d8d0d215d 0x5c01c80311782)) (q (w 0x4400580010006 0x3a2c3df400f8012 0xd8c95d88231372 0x211c703839b0e66) (w 0x238c3f68881112a 0x5748378a5f10a2 0x5614182810b1a 0x72c92783e71371))) (q (q (w 0x5e0ae8ee70736 0xa044dc915f1985 0x44c374908e8047 0xf9c7618c3b00aa) (w 0x57432d86610046 0x5c39983650b1a 0x5747738429002a 0x363c0558032802b)) (q (w 0x34bc927832701fa 0x10a40ae8015073e 0xd2451b89531f6e 0x288452480070c7a) (w 0x16040608a13147a 0x2d400081790006 0xd548dc80be802b 0x22543fb8c471222)))) (q (q (q (w 0x18f451b8953218e 0x29240ae858d000e 0x6c5098a211406 0x169a003c003002a) (w 0x1efc430802517e2 0x493c57581130206 0x12a425a84b7107e 0x28dc2148ad7073e)) (q (w 0x5742c6828d0136 0x284c51e8a211492 0x160400380010006 0x44c081920c802b) (w 0x20fc92784ef15d6 0xe7c25484b5096e 0x10a42c6815d15ae 0x3ce487f8a4304f6))) (q (q (w 0x543af8acd0246 0x1c00080030b02 0x292485080d0802b 0x432200bca211406) (w 0x1ec13d842902aa 0x6e5e089fb1436 0x1eb4395877d0689 0x143c32289ab0e22)) (q (w 0x161c8dc909d14be 0x1bc5758c090206 0x493c25a84b71ace 0x2b5c656883f108a) (w 0x251c2148213194a 0xf48508a010c7a 0x574053800304f6 0x16ac3058b688047)))))) (q (q (q (q (q (w 0x9e470390710b4e 0x196c5758a7719d2 0x1fbc3f68cad0cc2 0x28d4214821311b2) (w 0x366485789ff00f6 0x4843a980230912 0x5c5e0801b02ba 0x40078007002a)) (q (w 0x2405380030016 0xc7415a40018022 0x2e41a9807d003e 0x494c0168058800f) (w 0x16042c3925d0142 0xaf432e800700ae 0xd4c44d86b1056a 0x2d44e680210172))) (q (q (w 0x2b0c000800902f2 0x90c0a640078022 0x491c0bf891100ca 0x2bc4a992210412) (w 0x55465988450fea 0x25e42c08a3704f6 0x2b0c0018a1302f2 0x112c4178e528017)) (q (w 0xb6c88680ab101a 0x2747e8825900da 0x24445c282a70972 0x84440c87f512a6) (w 0x3b5c42188450412 0x284c3ce81551966 0x1b4413d807b0006 0x44e6800b1406)))) (q (q (q (w 0x1c0088ac30012 0x2a41d0850c8017 0x27dc006870f03f6 0x24c351809d0476) (w 0x2b0c51b875d01ea 0x4884307868e801b 0x5e4005800d12a6 0x51c5238009000e)) (q (w 0xc5098001139a 0x3292005c0111586 0x1eb420f86ff212e 0x377c368869f0f62) (w 0x496c01a8a030d5a 0x1bcc01486fb146e 0xfac0228093069a 0x29243ad828d0cda))) (q (q (w 0x2b0c00389cd0016 0x400880090006 0x163444880c0800f 0xc4e089cd1386) (w 0x183c1048cc48017 0x254c910858d00ca 0x28845098169057a 0x30405c8353009e)) (q (w 0x51c96e8179016a 0x163449f400d8006 0x134c00c8a211426 0x4284501400f8006) (w 0x20f45c240159442 0x24400c807304b2 0x9ec0078015003a 0x1c001800b001a))))) (q (q (q (q (w 0x2e00480110002 0x272a007d01b138d 0x1e9c48886ff0b0e 0x30243f688f72492) (w 0x10f43318f9520de 0x1dac510858d02ba 0xc857814725ba 0x2fdc07e805e802b)) (q (w 0x5744a78663013a 0x286c3a1807b0dca 0x545e080910032 0x2c857800f001a) (w 0x4400080070006 0x18544e6400b8012 0x49248a887ec802b 0x443434b89110c8a))) (q (q (w 0x57404e823b13ee 0x183c10480268037 0x5e400d89532442 0x6c47fc8a1302ba) (w 0x645018a4905ea 0x54006827b2142 0xac96e80090022 0x14000800b0026)) (q (w 0x2922001c003000e 0x134c00c8a370136 0x5c87f8090800b 0xc0078005001a) (w 0x2400080070016 0x22 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h108 h114 h116 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2579618 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z748 15),Z4108,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1536,Z2341⟩,⟨⟨Z172,Z3707,Z172,Z172⟩,(R u27 Z954 27),(R u37 (R u1 Z1678 1) 37),Z2444⟩,⟨⟨Z462,Z3903,Z462,Z462⟩,(R u21 Z1130 21),(R u101 Z1890 101),Z2823⟩,⟨⟨(R Z587 u44 44),(R Z4011 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1322,(R u120 Z2054 120),Z3155⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z790,(R Z4130 u60 60),Z790,Z790⟩,(R u27 Z1554 27),Z2362⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,(R Z1010 u28 28),Z1756,(R Z2511 u50 50)⟩,⟨⟨Z481,Z3926,Z481,Z481⟩,(R u85 Z1170 85),Z1931,(R u120 Z2889 120)⟩,⟨⟨(R Z617 u108 108),Z4032,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R u27 Z1367 27) u59 59),(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z822,Z4158,Z822,Z822⟩,Z1583,Z2380⟩,⟨⟨(R Z298 u69 69),Z3813,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1050 21),Z1799,(R Z2619 u59 59)⟩,⟨⟨Z504,Z3946,Z504,Z504⟩,Z1216,(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨⟨Z681,Z4068,Z681,Z681⟩,(R u21 Z1452 21),(R (R Z2193 u44 44) u59 59),Z3322⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z908 u50 50),Z1637,(R u15 Z2400 15)⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,(R u21 Z1080 21),(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u15 Z525 15),Z3988,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u57 Z1245 57),Z2020,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z713,Z4086,Z713,Z713⟩,Z1512,(R u101 Z2310 101),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z778 15),Z4114,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1540,Z2345⟩,⟨⟨Z176,Z3715,Z176,Z176⟩,Z969,(R u101 (R u65 Z1704 65) 101),(R Z2459 u64 64)⟩,⟨⟨Z469,Z3907,Z469,Z469⟩,(R u21 Z1140 21),(R u101 Z1895 101),(R Z2830 u56 56)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4015,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1331,Z2059,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z61,Z3525,Z61,Z61⟩,⟨Z794,Z4135,Z794,Z794⟩,(R u27 (R u15 Z1559 15) 27),Z2368⟩,⟨⟨Z258,Z3763,Z258,Z258⟩,Z1020,Z1765,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z489,Z3930,Z489,Z489⟩,Z1187,(R u101 Z1935 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u15 Z622 15),Z4037,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1434,(R (R Z2140 u44 44) u58 58),Z3251⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1604 u79 79) u91 91),Z2385⟩,⟨⟨(R Z323 u5 5),Z3821,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1061 85),Z1809,(R Z2643 u116 116)⟩,⟨⟨Z510,Z3950,Z510,Z510⟩,(R u120 Z1221 120),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z694,Z4073,Z694,Z694⟩,(R u85 Z1482 85),Z2213,Z3328⟩⟩,⟨⟨⟨Z149,Z3653,Z149,Z149⟩,(R u114 Z924 114),Z1644,Z2411⟩,⟨⟨(R u1 Z417 1),Z3876,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1086 21),Z1845,Z2773⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z3993,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,(R u121 Z1271 121),(R Z2034 u56 56),Z3105⟩,⟨⟨Z720,Z4092,Z720,Z720⟩,Z1516,(R u101 Z2317 101),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z782 15),Z4119,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1544,Z2349⟩,⟨⟨Z181,Z3721,Z181,Z181⟩,(R Z984 u91 91),(R Z1735 u50 50),Z2470⟩,⟨⟨Z473,(R Z3915 u60 60),Z473,Z473⟩,(R u85 Z1156 85),(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨⟨Z602,Z4020,Z602,Z602⟩,(R Z1339 u122 122),(R u57 Z2074 57),Z3204⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z814,Z4140,Z814,Z814⟩,(R u15 Z1563 15),Z2372⟩,⟨⟨Z284,Z3786,Z284,Z284⟩,Z1032,Z1774,Z2594⟩,⟨⟨Z496,Z3935,Z496,Z496⟩,Z1194,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4043,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1438,Z2161,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z113,Z3614,Z113,Z113⟩,(R u85 (R u65 Z862 65) 85),Z1609,(R u15 Z2389 15)⟩,⟨⟨Z375,Z3830,Z375,Z375⟩,(R u85 Z1066 85),Z1817,Z2657⟩,⟨⟨Z516,Z3955,Z516,Z516⟩,Z1225,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z698,Z4078,Z698,Z698⟩,Z1496,(R Z2220 u108 108),Z3335⟩⟩,⟨⟨⟨Z156,Z3663,Z156,Z156⟩,Z930,(R Z1655 u128 128),Z2420⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1107 85),(R Z1866 u108 108),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z3997,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1305,(R u120 Z2045 120),(R u57 Z3117 57)⟩,⟨⟨(R u15 Z727 15),Z4099,(R u15 Z727 15),(R u15 Z727 15)⟩,Z1521,Z2329,Z3434⟩⟩⟩,⟨⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨(R u15 Z786 15),Z4124,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1548,Z2356⟩,⟨⟨Z185,Z3746,Z185,Z185⟩,Z990,(R u114 Z1752 114),(R Z2485 u128 128)⟩,⟨⟨Z477,Z3921,Z477,Z477⟩,(R u85 Z1166 85),(R u37 Z1910 37),Z2850⟩,⟨⟨(R Z613 u108 108),Z4025,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u121 Z2096 121),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z818,Z4152,Z818,Z818⟩,(R u27 (R u15 Z1570 15) 27),Z2376⟩,⟨⟨Z290,Z3792,Z290,Z290⟩,(R Z1039 u116 116),Z1788,Z2613⟩,⟨⟨Z500,Z3941,Z500,Z500⟩,(R Z1205 u56 56),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4049,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1442 u91 91),(R Z2168 u122 122),Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R u65 Z118 65),(R u65 Z118 65)⟩,Z883,(R (R Z1629 u28 28) u64 64),Z2394⟩,⟨⟨Z400,Z3841,Z400,Z400⟩,Z1076,Z1825,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u27 Z520 27),Z3981,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1229,Z2009,(R u121 Z3036 121)⟩,⟨⟨Z704,Z4082,Z704,Z704⟩,Z1504,(R u37 Z2278 37),Z3347⟩⟩,⟨⟨⟨Z160,Z3670,Z160,Z160⟩,(R u27 Z944 27),Z1659,(R Z2434 u79 79)⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1111 85),(R (R Z1870 u108 108) u116 116),(R u120 Z2795 120)⟩,⟨⟨Z565,Z4003,Z565,Z565⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2049 120),(R u121 Z3138 121)⟩,⟨⟨(R u15 Z743 15),Z4103,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1529,Z2335,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3458,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u15 Z749 15),(R Z4111 u60 60),(R u15 Z749 15),(R u15 Z749 15)⟩,Z1537,Z2342⟩,⟨⟨Z173,Z3708,Z173,Z173⟩,(R u27 Z956 27),(R u101 (R u65 Z1692 65) 101),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z463,Z3904,Z463,Z463⟩,(R u21 Z1131 21),(R u101 Z1891 101),Z2824⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4012 u60 60),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1325,Z2055,Z3158⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z791,Z4131,Z791,Z791⟩,(R u15 Z1556 15),Z2365⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,(R Z1011 u28 28),(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z484,Z3927,Z484,Z484⟩,(R u85 Z1171 85),(R u101 Z1932 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z618,Z4033,Z618,Z618⟩,Z1431,Z2117,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z823,Z4160,Z823,Z823⟩,Z1588,Z2381⟩,⟨⟨(R u15 Z305 15),Z3816,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1052 21),Z1800,(R Z2620 u59 59)⟩,⟨⟨Z505,Z3947,Z505,Z505⟩,(R u120 Z1217 120),(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨⟨Z684,Z4069,Z684,Z684⟩,(R u21 Z1456 21),(R (R Z2194 u44 44) u59 59),Z3323⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,Z920,Z1638,(R u15 Z2401 15)⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,(R u21 Z1081 21),(R Z1842 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u27 Z528 27),Z3989,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u57 (R u27 Z1248 27) 57),Z2022,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z717,Z4089,Z717,Z717⟩,Z1513,(R u101 Z2311 101),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z779 15),Z4115,(R u15 Z779 15),(R u15 Z779 15)⟩,Z1541,Z2346⟩,⟨⟨Z177,Z3716,Z177,Z177⟩,Z972,Z1712,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z470,Z3908,Z470,Z470⟩,(R u21 Z1143 21),(R u101 Z1898 101),(R u120 Z2837 120)⟩,⟨⟨Z592,Z4016,Z592,Z592⟩,(R Z1336 u122 122),Z2064,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z795,Z4136,Z795,Z795⟩,(R u27 Z1560 27),Z2369⟩,⟨⟨Z261,Z3764,Z261,Z261⟩,Z1026,Z1770,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z491,Z3931,Z491,Z491⟩,Z1188,(R u101 Z1936 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4039,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1435,(R (R Z2141 u44 44) u58 58),Z3257⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3602,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4167,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1605 u79 79) u91 91),(R u15 Z2386 15)⟩,⟨⟨Z336,Z3823,Z336,Z336⟩,(R u85 Z1062 85),Z1811,(R Z2644 u116 116)⟩,⟨⟨Z512,Z3951,Z512,Z512⟩,Z1222,(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z695,Z4074,Z695,Z695⟩,(R u85 Z1487 85),(R Z2217 u108 108),Z3331⟩⟩,⟨⟨⟨Z150,Z3654,Z150,Z150⟩,(R u114 Z925 114),Z1649,Z2413⟩,⟨⟨Z429,Z3878,Z429,Z429⟩,(R u85 Z1103 85),Z1848,(R (R Z2775 u50 50) u56 56)⟩,⟨⟨(R u27 Z532 27),Z3994,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u121 Z1280 121),(R Z2035 u56 56),(R u57 Z3106 57)⟩,⟨⟨Z721,Z4093,Z721,Z721⟩,Z1517,(R u101 Z2320 101),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z783 15),(R Z4121 u60 60),(R u15 Z783 15),(R u15 Z783 15)⟩,Z1545,Z2351⟩,⟨⟨Z182,Z3722,Z182,Z182⟩,(R Z986 u91 91),Z1749,(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z474,Z3917,Z474,Z474⟩,(R u85 Z1157 85),(R u37 Z1907 37),(R u120 Z2841 120)⟩,⟨⟨Z603,Z4022,Z603,Z603⟩,(R Z1340 u122 122),(R u57 Z2076 57),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z815,Z4148,Z815,Z815⟩,(R u27 (R u15 Z1565 15) 27),Z2373⟩,⟨⟨Z285,Z3787,Z285,Z285⟩,Z1036,Z1775,Z2601⟩,⟨⟨Z497,(R Z3937 u60 60),Z497,Z497⟩,Z1196,(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4044,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1439,(R (R Z2164 u108 108) u122 122),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R u65 Z868 65) 85),Z1620,Z2390⟩,⟨⟨Z378,Z3833,Z378,Z378⟩,(R u85 Z1068 85),Z1818,(R (R (R Z2669 u50 50) u56 56) u60 60)⟩,⟨⟨(R u15 Z517 15),(R Z3958 u60 60),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R u121 Z3026 121)⟩,⟨⟨Z700,Z4079,Z700,Z700⟩,Z1500,(R Z2221 u108 108),Z3337⟩⟩,⟨⟨⟨Z157,Z3665,Z157,Z157⟩,Z936,(R Z1656 u128 128),Z2425⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1108 85),(R Z1867 u116 116),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z3998,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R Z1309 u28 28),Z2046,(R u57 Z3118 57)⟩,⟨⟨(R u15 Z734 15),Z4100,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1524,Z2330,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3514,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z787 15),Z4126,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1550,Z2358⟩,⟨⟨Z186,Z3747,Z186,Z186⟩,Z992,Z1753,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,(R u85 Z1167 85),(R u37 Z1911 37),Z2852⟩,⟨⟨(R Z614 u108 108),Z4028,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u121 Z2100 121),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z819,Z4153,Z819,Z819⟩,(R u27 Z1571 27),Z2377⟩,⟨⟨Z291,Z3799,Z291,Z291⟩,(R Z1040 u116 116),Z1796,(R Z2615 u59 59)⟩,⟨⟨Z501,Z3942,Z501,Z501⟩,(R Z1206 u56 56),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z671,Z4065,Z671,Z671⟩,(R Z1444 u91 91),(R (R Z2169 u108 108) u122 122),Z3318⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,Z894,(R (R Z1631 u28 28) u64 64),(R u15 Z2395 15)⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,(R u21 Z1077 21),Z1830,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z521,Z3983,Z521,Z521⟩,Z1235,Z2011,(R u121 Z3037 121)⟩,⟨⟨Z707,Z4083,Z707,Z707⟩,Z1506,(R u37 Z2285 37),Z3351⟩⟩,⟨⟨⟨Z161,Z3672,Z161,Z161⟩,(R u27 Z945 27),(R u37 (R u1 Z1666 1) 37),Z2435⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u114 Z2796 114)⟩,⟨⟨Z566,Z4004,Z566,Z566⟩,(R Z1313 u58 58),(R u120 Z2051 120),(R u121 Z3143 121)⟩,⟨⟨(R u15 Z744 15),Z4104,(R u15 Z744 15),(R u15 Z744 15)⟩,Z1530,Z2336,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z750 15),Z4112,(R u15 Z750 15),(R u15 Z750 15)⟩,Z1538,Z2343⟩,⟨⟨Z174,Z3710,Z174,Z174⟩,Z959,(R u101 (R u65 Z1698 65) 101),(R Z2457 u44 44)⟩,⟨⟨Z465,Z3905,Z465,Z465⟩,(R u21 Z1132 21),(R u101 Z1892 101),Z2826⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4013,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1326,(R u120 Z2056 120),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z792,Z4132,Z792,Z792⟩,Z1557,Z2366⟩,⟨⟨Z191,Z3760,Z191,Z191⟩,(R Z1013 u28 28),(R u114 Z1758 114),(R u114 Z2586 114)⟩,⟨⟨Z486,Z3928,Z486,Z486⟩,Z1180,(R u101 Z1933 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u15 Z619 15),Z4035,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1432,Z2135,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z825 u79 79),Z4161,(R Z825 u79 79),(R Z825 u79 79)⟩,(R (R Z1600 u79 79) u91 91),Z2382⟩,⟨⟨(R u15 Z308 15),Z3817,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 (R Z1059 u5 5) 21),Z1801,(R Z2641 u116 116)⟩,⟨⟨Z506,Z3948,Z506,Z506⟩,(R u120 Z1218 120),(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨⟨Z687,Z4070,Z687,Z687⟩,(R u85 Z1475 85),(R (R Z2195 u44 44) u59 59),Z3325⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,(R u114 Z922 114),Z1640,(R u15 Z2402 15)⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1083 21),(R Z1843 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z3991,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,(R u57 (R u27 Z1251 27) 57),Z2026,(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z718,Z4090,Z718,Z718⟩,Z1514,(R u101 Z2313 101),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z780 15),Z4117,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1542,Z2347⟩,⟨⟨Z178,Z3718,Z178,Z178⟩,Z981,Z1723,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z471,Z3909,Z471,Z471⟩,(R u21 Z1144 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨⟨Z597,Z4017,Z597,Z597⟩,(R Z1337 u122 122),(R u57 Z2067 57),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z796,(R Z4138 u60 60),Z796,Z796⟩,(R u15 Z1561 15),Z2370⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,Z1027,Z1771,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z492,Z3933,Z492,Z492⟩,Z1190,(R u101 Z1937 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z650,Z4040,Z650,Z650⟩,Z1436,(R Z2142 u58 58),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3603,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R u1 Z847 1) 21),Z1606,Z2387⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3824,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1064 85),Z1813,(R Z2645 u116 116)⟩,⟨⟨(R u15 Z513 15),Z3952,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u120 Z1223 120),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨⟨Z696,(R Z4076 u60 60),Z696,Z696⟩,(R u85 Z1490 85),(R Z2218 u108 108),Z3333⟩⟩,⟨⟨⟨Z151,Z3656,Z151,Z151⟩,(R u114 Z927 114),Z1653,Z2414⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1104 85),Z1851,(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z542,Z3995,Z542,Z542⟩,(R Z1282 u91 91),Z2042,(R u57 Z3111 57)⟩,⟨⟨Z723,(R Z4097 u60 60),Z723,Z723⟩,Z1518,(R u101 Z2322 101),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z784 15),Z4122,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1546,Z2353⟩,⟨⟨Z183,Z3724,Z183,Z183⟩,(R Z988 u91 91),(R u114 Z1750 114),(R Z2483 u108 108)⟩,⟨⟨Z475,Z3918,Z475,Z475⟩,(R u85 Z1158 85),(R u37 Z1908 37),(R u120 Z2842 120)⟩,⟨⟨Z605,Z4023,Z605,Z605⟩,(R u27 Z1355 27),(R u57 Z2080 57),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z816,Z4149,Z816,Z816⟩,(R u27 Z1566 27),Z2374⟩,⟨⟨Z287,Z3789,Z287,Z287⟩,(R Z1037 u116 116),Z1782,Z2604⟩,⟨⟨Z498,Z3938,Z498,Z498⟩,Z1199,Z1957,(R u57 Z2926 57)⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z4047 u60 60),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1440,(R (R Z2166 u108 108) u122 122),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R u65 Z873 65) 85),(R Z1627 u28 28),(R u15 Z2391 15)⟩,⟨⟨Z380,Z3835,Z380,Z380⟩,(R u85 Z1069 85),Z1819,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z3959,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R u121 Z3027 121)⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,Z1501,Z2222,Z3339⟩⟩,⟨⟨⟨Z158,Z3666,Z158,Z158⟩,(R u27 Z941 27),(R Z1657 u128 128),(R Z2430 u79 79)⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1109 85),(R (R Z1868 u108 108) u116 116),(R u120 Z2793 120)⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z3999,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R (R Z1310 u28 28) u58 58),(R u120 Z2047 120),(R u121 Z3132 121)⟩,⟨⟨(R u15 Z736 15),Z4101,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1525,Z2332,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z788,Z4127,Z788,Z788⟩,Z1551,Z2359⟩,⟨⟨Z187,Z3749,Z187,Z187⟩,Z995,(R u114 Z1754 114),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z479,Z3923,Z479,Z479⟩,(R u85 Z1168 85),(R u37 Z1912 37),Z2858⟩,⟨⟨(R Z615 u108 108),Z4029,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u121 Z2102 121),Z3211⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨Z820,(R Z4156 u60 60),Z820,Z820⟩,(R u27 (R u15 Z1572 15) 27),Z2378⟩,⟨⟨(R Z294 u69 69),Z3800,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1041 u116 116),Z1797,(R Z2616 u59 59)⟩,⟨⟨Z502,Z3943,Z502,Z502⟩,Z1213,(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨Z677,Z4066,Z677,Z677⟩,(R Z1445 u91 91),Z2170,Z3319⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,Z897,(R (R Z1632 u28 28) u64 64),(R u15 Z2398 15)⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,(R u21 Z1078 21),Z1837,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u27 Z522 27),Z3984,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u57 (R u27 Z1239 27) 57),Z2016,(R u121 Z3039 121)⟩,⟨⟨Z709,Z4084,Z709,Z709⟩,Z1507,(R u37 Z2287 37),Z3352⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,Z946,(R u37 (R u1 Z1672 1) 37),Z2437⟩,⟨⟨Z459,Z3896,Z459,Z459⟩,Z1128,(R u37 (R Z1888 u5 5) 37),(R u114 Z2797 114)⟩,⟨⟨Z567,Z4007,Z567,Z567⟩,(R (R Z1314 u28 28) u58 58),Z2052,(R u121 Z3144 121)⟩,⟨⟨(R u15 Z746 15),Z4105,(R u15 Z746 15),(R u15 Z746 15)⟩,Z1532,Z2339,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,Z4113,Z777,Z777⟩,Z1539,Z2344⟩,⟨⟨Z175,Z3713,Z175,Z175⟩,Z968,(R u101 (R u65 Z1703 65) 101),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z466,Z3906,Z466,Z466⟩,(R u21 Z1133 21),(R u101 Z1894 101),(R Z2829 u56 56)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4014,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1328,(R u120 Z2057 120),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z793,Z4134,Z793,Z793⟩,(R u27 Z1558 27),Z2367⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,(R Z1014 u28 28),Z1760,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z488,Z3929,Z488,Z488⟩,Z1182,(R u101 Z1934 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u15 Z621 15),Z4036,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1433,(R (R Z2138 u44 44) u58 58),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z827 u79 79),(R Z4165 u60 60),(R Z827 u79 79),(R Z827 u79 79)⟩,(R (R Z1602 u79 79) u91 91),Z2383⟩,⟨⟨(R u15 Z309 15),Z3820,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1060 85),Z1808,(R Z2642 u116 116)⟩,⟨⟨Z507,Z3949,Z507,Z507⟩,Z1219,(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z688,Z4072,Z688,Z688⟩,(R u85 Z1481 85),(R Z2196 u59 59),Z3327⟩⟩,⟨⟨⟨Z146,Z3651,Z146,Z146⟩,Z923,Z1643,Z2409⟩,⟨⟨(R u1 Z411 1),Z3875,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1085 21),(R Z1844 u44 44),Z2753⟩,⟨⟨(R u15 Z530 15),Z3992,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u121 Z1268 121),Z2029,(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z719,Z4091,Z719,Z719⟩,Z1515,(R u101 Z2316 101),Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z781 15),Z4118,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1543,Z2348⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,(R Z983 u91 91),Z1727,Z2465⟩,⟨⟨Z472,Z3911,Z472,Z472⟩,(R u21 Z1145 21),Z1905,(R u120 Z2839 120)⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,(R Z1338 u122 122),(R u57 Z2070 57),Z3194⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z797,Z4139,Z797,Z797⟩,Z1562,Z2371⟩,⟨⟨(R Z270 u5 5),Z3784,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1029,Z1773,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z495,Z3934,Z495,Z495⟩,Z1193,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z651,Z4041,Z651,Z651⟩,Z1437,(R (R Z2143 u44 44) u58 58),(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R u1 Z849 1) 21),Z1608,Z2388⟩,⟨⟨Z359,Z3825,Z359,Z359⟩,(R u85 Z1065 85),Z1814,Z2646⟩,⟨⟨(R u27 Z515 27),Z3954,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u120 Z1224 120),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z697,Z4077,Z697,Z697⟩,(R u85 Z1493 85),(R Z2219 u108 108),Z3334⟩⟩,⟨⟨⟨Z155,Z3661,Z155,Z155⟩,(R u114 Z929 114),(R Z1654 u128 128),Z2416⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1106 85),(R (R Z1865 u108 108) u116 116),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,Z1288,(R u120 Z2043 120),(R u57 Z3112 57)⟩,⟨⟨(R u15 Z725 15),(R Z4098 u60 60),(R u15 Z725 15),(R u15 Z725 15)⟩,Z1519,Z2325,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3510,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u15 Z785 15),Z4123,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1547,Z2354⟩,⟨⟨Z184,Z3742,Z184,Z184⟩,Z989,Z1751,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z476,Z3920,Z476,Z476⟩,(R u85 Z1159 85),(R u37 Z1909 37),Z2849⟩,⟨⟨Z612,Z4024,Z612,Z612⟩,(R u27 Z1358 27),(R u121 Z2093 121),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z817,(R Z4151 u60 60),Z817,Z817⟩,(R u15 Z1569 15),Z2375⟩,⟨⟨Z288,Z3791,Z288,Z288⟩,(R Z1038 u116 116),Z1785,Z2607⟩,⟨⟨Z499,Z3939,Z499,Z499⟩,(R Z1204 u56 56),Z1958,(R u57 Z2927 57)⟩,⟨⟨(R Z669 u69 69),Z4048,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1441 u91 91),(R (R Z2167 u108 108) u122 122),Z3263⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R u65 Z875 65) 85),(R (R Z1628 u28 28) u64 64),(R u15 Z2392 15)⟩,⟨⟨Z396,Z3840,Z396,Z396⟩,(R u85 (R Z1075 u69 69) 85),Z1822,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u15 Z519 15),Z3960,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u120 Z1228 120),(R u101 Z1999 101),(R u121 Z3028 121)⟩,⟨⟨Z703,Z4081,Z703,Z703⟩,Z1503,Z2276,Z3341⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,Z943,(R Z1658 u128 128),(R Z2432 u79 79)⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1110 85),(R (R Z1869 u108 108) u116 116),(R u120 Z2794 120)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4000,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R (R Z1311 u28 28) u58 58),Z2048,(R u121 Z3137 121)⟩,⟨⟨(R u15 Z740 15),Z4102,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1527,Z2333,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z789,Z4128,Z789,Z789⟩,Z1553,Z2361⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,Z996,(R u114 Z1755 114),Z2488⟩,⟨⟨Z480,Z3925,Z480,Z480⟩,(R u85 Z1169 85),(R u37 Z1913 37),(R u120 Z2888 120)⟩,⟨⟨(R Z616 u108 108),(R Z4031 u60 60),(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z821,(R Z4157 u60 60),Z821,Z821⟩,(R u15 Z1573 15),Z2379⟩,⟨⟨(R Z296 u69 69),Z3810,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1044 21),Z1798,(R Z2618 u59 59)⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,(R u120 Z1215 120),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨⟨Z678,Z4067,Z678,Z678⟩,(R u21 Z1449 21),(R (R Z2191 u44 44) u59 59),Z3321⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z906 u50 50),Z1633,Z2399⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,(R u21 Z1079 21),(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z3987,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,(R u57 Z1242 57),Z2018,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z711,Z4085,Z711,Z711⟩,Z1511,(R u101 Z2304 101),Z3375⟩⟩,⟨⟨⟨Z164,Z3696,Z164,Z164⟩,(R u27 Z953 27),(R u37 (R u1 Z1677 1) 37),Z2439⟩,⟨⟨Z460,Z3899,Z460,Z460⟩,Z1129,(R u101 Z1889 101),Z2806⟩,⟨⟨(R Z586 u28 28),Z4008,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1319,(R u120 Z2053 120),(R u121 Z3150 121)⟩,⟨⟨(R u15 Z747 15),Z4107,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1533,Z2340,Z3454⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
