import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2611941 : Store4 := (node (node (node (node (node (lf 57349) (lf 139101174472885) (lf 3539287) (lf 57349)) (node (lf 29138736029701) (lf 14832738445) (lf 29138736029701) (lf 29138736029701)) (node (lf 6509830161) (lf 1843297) (lf 6509830161) (lf 6509830161)) (node (lf 35737416622097) (lf 3227907) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 1105927) (lf 1441187619047702576) (lf 3309933) (lf 1105927)) (node (lf 117108257235077) (lf 1008921229322190992) (lf 117108257235077) (lf 117108257235077)) (node (lf 123705863905425) (lf 196819561267238) (lf 123705863905425) (lf 123705863905425)) (node (lf 33538661720085) (lf 3424537) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 10268778631) (lf 14295801989) (lf 3359103) (lf 10268778631)) (node (lf 10330320810210796666888) (lf 22951903254) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2751782919) (lf 202317119488048) (lf 2751782919) (lf 2751782919)) (node (lf 12416622745) (lf 3326251) (lf 12416622745) (lf 12416622745))) (node (node (lf 7674566190327676371080) (lf 1044949476048404616) (lf 1474612) (lf 7674566190327676371080)) (node (lf 33537050976269) (lf 68725987057693) (lf 33537050976269) (lf 33537050976269)) (node (lf 12483674284) (lf 141304224653533) (lf 12483674284) (lf 12483674284)) (node (lf 33539064504349) (lf 3162443) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 1204359) (lf 139100905971885) (lf 3375457) (lf 1204359)) (node (lf 46732801187861) (lf 5436465223) (lf 46732801187861) (lf 46732801187861)) (node (lf 53328528777233) (lf 193520556703776) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362477609) (lf 3326211) (lf 4362477609) (lf 4362477609))) (node (node (lf 13355786375) (lf 1441187618913386528) (lf 3457393) (lf 13355786375)) (node (lf 117110136283269) (lf 1744981) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140078370853) (lf 1908905) (lf 29140078370853) (lf 29140078370853)) (node (lf 1387141674136010772) (lf 3244315) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 10268778629) (lf 647239) (lf 3473791) (lf 10268778629)) (node (lf 1261025489527685128) (lf 15101272217) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1384489) (lf 1007667) (lf 1384489) (lf 1384489)) (node (lf 106115288703145) (lf 3506485) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1204243) (lf 181425459019852) (lf 1835104) (lf 1204243)) (node (lf 121506572181645) (lf 105181121517887267174711324) (lf 121506572181645) (lf 121506572181645)) (node (lf 15906250925) (lf 139104060407996) (lf 15906250925) (lf 15906250925)) (node (lf 35738221912093) (lf 3342667) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 4630585349) (lf 4362592303) (lf 3490145) (lf 4630585349)) (node (lf 99516071190675) (lf 1712209) (lf 99516071190675) (lf 99516071190675)) (node (lf 53330676293657) (lf 9445746396616225063072) (lf 53330676293657) (lf 53330676293657)) (node (lf 106114751783057) (lf 3383707) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1122313) (lf 9445602264933595545760) (lf 3449251) (lf 1122313)) (node (lf 1677910035) (lf 121510599237781) (lf 1677910035) (lf 1677910035)) (node (lf 99517145063557) (lf 1639378441399271468) (lf 99517145063557) (lf 99517145063557)) (node (lf 103366442524836) (lf 3424553) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 11342651529) (lf 15638143175) (lf 123154966773776) (lf 11342651529)) (node (lf 7969714099905612644488) (lf 68725987057755) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 10920940892388331913224) (lf 8389615707) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 864792845361676440) (lf 3408193) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 1220629) (lf 6241787981) (lf 1220629) (lf 1220629)) (node (lf 1288063580436119566) (lf 123709890928845) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 15906349229) (lf 3129406) (lf 15906349229) (lf 15906349229)) (node (lf 95509714830349899919622172) (lf 3473749) (lf 95509714830349899919622172) (lf 95509714830349899919622172)))) (node (node (node (lf 10000375941) (lf 12953575611) (lf 3408231) (lf 10000375941)) (node (lf 86321931657349) (lf 15101206735) (lf 86321931657349) (lf 86321931657349)) (node (lf 123705863938201) (lf 15839297700) (lf 123705863938201) (lf 123705863938201)) (node (lf 797232803100295312) (lf 3522835) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 22541666164741) (lf 178125984538628) (lf 3416479) (lf 22541666164741)) (node (lf 188423) (lf 118761551593620) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 7315529777) (lf 12148056197) (lf 12148056197)) (node (lf 846777897163456660) (lf 3162411) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 918828892453707908) (lf 15638077577) (lf 116558702215196) (lf 918828892453707908)) (node (lf 1946378259) (lf 68725987057749) (lf 1946378259) (lf 1946378259)) (node (lf 8560118005452542083208) (lf 2072701) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 104466222637210) (lf 3522881) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 46732801122323) (lf 7315628109) (lf 46732801122323) (lf 46732801122323)) (node (lf 6509830173) (lf 139103053717709) (lf 6509830173) (lf 6509830173)) (node (lf 12819226791) (lf 17249042624) (lf 12819226791) (lf 12819226791)) (node (lf 139101174472891) (lf 3408215) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 141838207991812) (lf 106115557073053) (lf 3277149) (lf 141838207991812)) (node (lf 46730922074117) (lf 15906480269) (lf 46730922074117) (lf 46730922074117)) (node (lf 6510092321) (lf 53332555735073) (lf 6510092321) (lf 6510092321)) (node (lf 35737416605737) (lf 3252619) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 4764917767) (lf 1441187619047702560) (lf 3285391) (lf 4764917767)) (node (lf 117110136316053) (lf 696403) (lf 117110136316053) (lf 117110136316053)) (node (lf 123708011454617) (lf 196819158614054) (lf 123708011454617) (lf 123708011454617)) (node (lf 1387141674136125476) (lf 3473689) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 11342520455) (lf 1613957) (lf 3383707) (lf 11342520455)) (node (lf 10330320810210796666888) (lf 22951804950) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11745435815) (lf 1657384043480219696) (lf 11745435815) (lf 11745435815)) (node (lf 12953526441) (lf 3375413) (lf 12953526441) (lf 12953526441))) (node (node (lf 7674638247921714299016) (lf 1044953874094915720) (lf 116561118134336) (lf 7674638247921714299016)) (node (lf 51129237020685) (lf 51132995575837) (lf 51129237020685) (lf 51129237020685)) (node (lf 7315267629) (lf 139104127525053) (lf 7315267629) (lf 7315267629)) (node (lf 35738221977645) (lf 3244363) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 9798992004) (lf 139100905971869) (lf 3408225) (lf 9798992004)) (node (lf 46732801122309) (lf 14027448519) (lf 46732801122309) (lf 46732801122309)) (node (lf 53330676293661) (lf 1585320401323032608) (lf 53330676293661) (lf 53330676293661)) (node (lf 3288670225) (lf 3350935) (lf 3288670225) (lf 3288670225))) (node (node (lf 13355835527) (lf 141300197744817) (lf 3482023) (lf 13355835527)) (node (lf 6641530511650192507012) (lf 1531274456545771588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29139809902597) (lf 1941613) (lf 29139809902597) (lf 29139809902597)) (node (lf 103916265447589) (lf 3359007) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 11342520453) (lf 581639) (lf 3506559) (lf 11342520453)) (node (lf 1261025489527668744) (lf 6241869851) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 10920940892388331929636) (lf 811059) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115288703129) (lf 3522869) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 82814444134824463330082835) (lf 1695949) (lf 2064508) (lf 82814444134824463330082835)) (node (lf 8117288054694580748428) (lf 123709890978005) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992677) (lf 3129466) (lf 12684992677) (lf 12684992677)) (node (lf 68723839311901) (lf 3375445) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 4630814725) (lf 4362592303) (lf 3514795) (lf 4630814725)) (node (lf 117108257235091) (lf 6510223439) (lf 117108257235091) (lf 117108257235091)) (node (lf 53330676293649) (lf 15906709669) (lf 53330676293649) (lf 53330676293649)) (node (lf 106114751766697) (lf 3457297) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 13745036271623) (lf 9445602264933327044768) (lf 3187075) (lf 13745036271623)) (node (lf 204823) (lf 119311307415701) (lf 204823) (lf 204823)) (node (lf 12148088997) (lf 16980484301) (lf 12148088997) (lf 12148088997)) (node (lf 103366442524820) (lf 3457321) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 86321394720901) (lf 15637995657) (lf 1179664) (lf 86321394720901)) (node (lf 7969822190145161576596) (lf 53332555816989) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318121824393) (lf 8389615675) (lf 97318121824393) (lf 97318121824393)) (node (lf 4228358203) (lf 3440961) (lf 4228358203) (lf 4228358203))) (node (node (lf 15944596496403) (lf 7315529805) (lf 15944596496403) (lf 15944596496403)) (node (lf 1318945) (lf 139103322218709) (lf 1318945) (lf 1318945)) (node (lf 15906218125) (lf 25636585534) (lf 15906218125) (lf 15906218125)) (node (lf 95509714816837451367415836) (lf 3490133) (lf 95509714816837451367415836) (lf 95509714816837451367415836)))) (node (node (node (lf 11074117765) (lf 12953575599) (lf 3457383) (lf 11074117765)) (node (lf 99516339658901) (lf 14027448465) (lf 99516339658901) (lf 99516339658901)) (node (lf 106113677893777) (lf 129757942939812) (lf 106113677893777) (lf 106113677893777)) (node (lf 3959857203) (lf 3277077) (lf 3959857203) (lf 3959857203))) (node (node (lf 22541666230281) (lf 14295867589) (lf 3441021) (lf 22541666230281)) (node (lf 10268893331) (lf 120960574849172) (lf 10268893331) (lf 10268893331)) (node (lf 810742502202318980) (lf 202317388120144) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 104465954029718) (lf 3244331) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 3154255887) (lf 15638143113) (lf 123155772080156) (lf 3154255887)) (node (lf 10404369013426366930962) (lf 53332555767837) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8560118009301034123400) (lf 1711436586065690716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1548349) (lf 3547567) (lf 1548349) (lf 1548349))) (node (node (lf 15944596496389) (lf 14832771277) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362346521) (lf 121510330736797) (lf 4362346521) (lf 4362346521)) (node (lf 1450033) (lf 17248813248) (lf 1450033) (lf 1450033)) (node (lf 139100906021045) (lf 3424599) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 139101174472877) (lf 3293533) (lf 1106053)) (node (lf 46732801155093) (lf 8707854109071898083468) (lf 46732801155093) (lf 46732801155093)) (node (lf 35736342732825) (lf 193520556802080) (lf 35736342732825) (lf 35736342732825)) (node (lf 3288703017) (lf 3260675) (lf 3288703017) (lf 3288703017))) (node (node (lf 10134560903) (lf 11806208975238779502624) (lf 3375473) (lf 10134560903)) (node (lf 117108525670533) (lf 745555) (lf 117108525670533) (lf 117108525670533)) (node (lf 123708011454609) (lf 1908841) (lf 123708011454609) (lf 123708011454609)) (node (lf 1387141674136125460) (lf 3490073) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 9731907717) (lf 14295801989) (lf 3408255) (lf 9731907717)) (node (lf 1261025489527685140) (lf 15101272277) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11342766215) (lf 1007715) (lf 11342766215) (lf 11342766215)) (node (lf 12953526425) (lf 3391797) (lf 12953526425) (lf 12953526425))) (node (node (lf 7674638256168252850312) (lf 1044953874766020744) (lf 1572928) (lf 7674638256168252850312)) (node (lf 51131384569877) (lf 68725718556701) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685025453) (lf 140754468831420) (lf 12685025453) (lf 12685025453)) (node (lf 35738221977629) (lf 3260747) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1089541) (lf 1564735) (lf 3440993) (lf 1089541)) (node (lf 83418980840616371454885892) (lf 14966989007) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35736342700049) (lf 141302345375905) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362477585) (lf 3416479) (lf 4362477585) (lf 4362477585))) (node (node (lf 13355901063) (lf 7121298999747529801888) (lf 3539313) (lf 13355901063)) (node (lf 7822122132367603810436) (lf 1531274456545771540) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1315079681447600132) (lf 8389501005) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 103916265447573) (lf 3309861) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 10268844169) (lf 13893165191) (lf 3539327) (lf 10268844169)) (node (lf 119307280507017) (lf 1810525) (lf 119307280507017) (lf 119307280507017)) (node (lf 89464347790445215167578120) (lf 679987) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 101716973658265) (lf 3277117) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 10134659219) (lf 1794255) (lf 10134659219) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 139103053766869) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11611185293) (lf 25636585534) (lf 11611185293) (lf 11611185293)) (node (lf 33538661785629) (lf 3391829) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 10000343173) (lf 532543) (lf 3539297) (lf 10000343173)) (node (lf 117108525670547) (lf 6510223437) (lf 117108525670547) (lf 117108525670547)) (node (lf 88521223381137) (lf 15839592644) (lf 88521223381137) (lf 88521223381137)) (node (lf 106114751766673) (lf 3522833) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 22541666164743) (lf 9445602263833815416992) (lf 3375485) (lf 22541666164743)) (node (lf 1677910023) (lf 120960776315076) (lf 1677910023) (lf 1677910023)) (node (lf 11342749829) (lf 16980484269) (lf 11342749829) (lf 11342749829)) (node (lf 101167217803412) (lf 3506473) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 95118293082253) (lf 15638143185) (lf 1245208) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 51133398294557) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6789194545579406164104) (lf 1007707) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819341499) (lf 3473729) (lf 12819341499) (lf 12819341499))) (node (node (lf 29138736029715) (lf 6241755205) (lf 29138736029715) (lf 29138736029715)) (node (lf 2214830105) (lf 123709890928797) (lf 2214830105) (lf 2214830105)) (node (lf 11879702695) (lf 141304224555201) (lf 11879702695) (lf 11879702695)) (node (lf 106115557187765) (lf 3539285) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 11074183301) (lf 1581121) (lf 3506535) (lf 11074183301)) (node (lf 117108525703317) (lf 15101206733) (lf 117108525703317) (lf 117108525703317)) (node (lf 123708011454621) (lf 196819561496646) (lf 123708011454621) (lf 123708011454621)) (node (lf 3557187603) (lf 3375385) (lf 3557187603) (lf 3557187603))) (node (node (lf 9731907719) (lf 1679557) (lf 3506557) (lf 9731907719)) (node (lf 10268893319) (lf 990910679573102740) (lf 10268893319) (lf 10268893319)) (node (lf 1368103) (lf 202317388120112) (lf 1368103) (lf 1368103)) (node (lf 12953526453) (lf 3260715) (lf 12953526453) (lf 12953526453))) (node (node (lf 82209907429036952849055752) (lf 1044953874766020804) (lf 1277980) (lf 82209907429036952849055752)) (node (lf 119859250946194) (lf 68725987057741) (lf 119859250946194) (lf 119859250946194)) (node (lf 8560118009301034107016) (lf 1711436586065559612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738222026805) (lf 3178821) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 29139004497941) (lf 15906513101) (lf 29139004497941) (lf 29139004497941)) (node (lf 6509830169) (lf 139103053717661) (lf 6509830169) (lf 6509830169)) (node (lf 35737416622121) (lf 3162371) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115557138605) (lf 3473751) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1204357) (lf 139101174472861) (lf 3318163) (lf 1204357)) (node (lf 46731190509573) (lf 1695823) (lf 46731190509573) (lf 46731190509573)) (node (lf 35736342732817) (lf 1585320401323032608) (lf 35736342732817) (lf 35736342732817)) (node (lf 35737416572945) (lf 3293443) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 11208302727) (lf 1441187619047604256) (lf 3441009) (lf 11208302727)) (node (lf 117110136348821) (lf 679955) (lf 117110136348821) (lf 117110136348821)) (node (lf 1351717) (lf 860201) (lf 1351717) (lf 1351717)) (node (lf 1387137825643986964) (lf 3522841) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 92919001325701) (lf 1630279) (lf 3441023) (lf 92919001325701)) (node (lf 1261021641035644936) (lf 14564368537) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 95668787273862) (lf 1007699) (lf 95668787273862) (lf 95668787273862)) (node (lf 12416524441) (lf 3473717) (lf 12416524441) (lf 12416524441))) (node (node (lf 7674638256168252833928) (lf 1044953874766004360) (lf 1736788) (lf 7674638256168252833928)) (node (lf 51131384569869) (lf 105181121531399715726917660) (lf 51131384569869) (lf 51131384569869)) (node (lf 11879686285) (lf 140754468700348) (lf 11879686285) (lf 11879686285)) (node (lf 68723839311925) (lf 3293515) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1409359877) (lf 4362592315) (lf 3473761) (lf 1409359877)) (node (lf 86321931657363) (lf 13893165199) (lf 86321931657363) (lf 86321931657363)) (node (lf 53328528744465) (lf 9445746397716005191840) (lf 53328528744465) (lf 53328528744465)) (node (lf 106114751783081) (lf 3547567) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13356032135) (lf 9445602264933595545776) (lf 3252619) (lf 13356032135)) (node (lf 1237015) (lf 1531270608053633044) (lf 1237015) (lf 1237015)) (node (lf 99517413531813) (lf 8389500973) (lf 99517413531813) (lf 99517413531813)) (node (lf 103915996881045) (lf 3375401) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 11342585993) (lf 13826056326) (lf 85771570872336) (lf 11342585993)) (node (lf 6789122479188201341064) (lf 53332555817045) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 10920940892388331929608) (lf 1024123) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 106115288604825) (lf 3375425) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 10403094675) (lf 14631420108) (lf 10403094675) (lf 10403094675)) (node (lf 4228128791) (lf 121510733455517) (lf 4228128791) (lf 4228128791)) (node (lf 15906218149) (lf 25636585534) (lf 15906218149) (lf 15906218149)) (node (lf 68723570810909) (lf 3424597) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 11074084997) (lf 516155) (lf 3359079) (lf 11074084997)) (node (lf 117110136283283) (lf 6510223377) (lf 117110136283283) (lf 117110136283283)) (node (lf 106113677893785) (lf 15570862244) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751733905) (lf 3391763) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13745036271621) (lf 1613893) (lf 3391869) (lf 13745036271621)) (node (lf 188435) (lf 120960776315028) (lf 188435) (lf 188435)) (node (lf 12148121765) (lf 138554371571884) (lf 12148121765) (lf 12148121765)) (node (lf 103366241058964) (lf 3522857) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 918828891648401540) (lf 14564335753) (lf 98966515908636) (lf 918828891648401540)) (node (lf 7969822190145161560200) (lf 53332555767885) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560118009301034123428) (lf 1007675) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12685107355) (lf 3506497) (lf 12685107355) (lf 12685107355))) (node (node (lf 46731190509587) (lf 7315497029) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362346525) (lf 139103322218653) (lf 4362346525) (lf 4362346525)) (node (lf 12819243183) (lf 17249042656) (lf 12819243183) (lf 12819243183)) (node (lf 106115557187741) (lf 3359063) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 7231862348606289805445) (lf 35738356260897) (lf 3178861) (lf 7231862348606289805445)) (node (lf 99516071190661) (lf 15101206673) (lf 99516071190661) (lf 99516071190661)) (node (lf 106113677861009) (lf 196819561496614) (lf 106113677861009) (lf 106113677861009)) (node (lf 1482805) (lf 3408153) (lf 1482805) (lf 1482805))) (node (node (lf 92919001325703) (lf 1745093) (lf 3539325) (lf 92919001325703)) (node (lf 18143619768341) (lf 22951903302) (lf 18143619768341) (lf 18143619768341)) (node (lf 3154452519) (lf 202317387923504) (lf 3154452519) (lf 3154452519)) (node (lf 12416622761) (lf 3309867) (lf 12416622761) (lf 12416622761))) (node (node (lf 114910844690577) (lf 972891882010476680) (lf 1376296) (lf 114910844690577)) (node (lf 1286173) (lf 53332555702301) (lf 1286173) (lf 1286173)) (node (lf 163831125229612) (lf 1711436585126035516) (lf 163831125229612) (lf 163831125229612)) (node (lf 35738222026781) (lf 3342661) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 46731190542357) (lf 15906611405) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362346513) (lf 9298167940976811278492) (lf 4362346513) (lf 4362346513)) (node (lf 3288719401) (lf 3187075) (lf 3288719401) (lf 3288719401)) (node (lf 106115557138589) (lf 3490135) (lf 106115557138589) (lf 106115557138589))))))
set_option maxRecDepth 65536 in
private def p2611941 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1032236c249057d 0xdba206c3a10862 0xa8c160446f869e 0x11ce1a3836e88e3) (w 0xe741c883f70585 0x6ca23ac0c90723 0xfda23bc1ff0396 0x10e421b44798886)) (q (w 0x6da23ec40b08f7 0x75c06e447f8266 0xe7206ec0eb01da 0x75e16080eb88f2) (w 0x1102240c34d0581 0xdbc21a84838886 0xb0a242c34f06ba 0xb1c23344878166))) (q (q (w 0x122e16484688913 0x110c1f5448d88aa 0x10e41e8448f87ee 0x11940e7845e8923) (w 0x124e2218408839f 0x123c15744958882 0x10ac1fe4497857e 0x10e41f644998836)) (q (w 0xfda24ec40b0937 0x127e15f84938926 0xf5c250c4130821 0x129624883c48947) (w 0x1152253c4a1060d 0x10c41f744a9839e 0x12ae1a3836a87df 0xf3a11dc23b0569)))) (q (q (q (w 0x64c0b044ad8886 0x12be22184248327 0x12c623080a308cd 0x9a41df840707cd) (w 0x25c0d944b382be 0x57c1c583c0896b 0x12de0a281ba8783 0xada25cc20b06cd)) (q (w 0x10e41e242b785fa 0xfcc20983c88977 0x82c0d944bd834e 0x13060a181ba897f) (w 0x89c261c4ad0881 0xfce20983f2898b 0xdba20bc443082d 0xd3415744c786aa))) (q (q (w 0xefe1df815e869b 0xdb2220c4af0881 0x8fc15c436d8986 0x132602680d4895f) (w 0x132e0bc81750459 0x35a248c491086d 0x8fc18b44cd8132 0x13460c48228899f)) (q (w 0xfea269c1030609 0x135622383fb8862 0xc1dd842f0701 0xc5c0b78336885f) (w 0x5bc0ae44d7862a 0x5820b4c33702d2 0x10c41d842098412 0x7ec10443b1884e))))) (q (q (q (q (w 0xe3421b835c83f7 0x109e23e835c8413 0xe2223ec3330629 0x11e421a43898716) (w 0x136620983fe8717 0xdfe1bf83dd0471 0xab21eec26907c2 0xd721f0c2db0112)) (q (w 0x127c18244db869e 0x137624e8304893f 0xc12213c4270609 0x2cc23a44df8926) (w 0xe3c1d3447581fa 0x138614b8308874f 0x10ea22bc07f08ad 0xe0400143ef87de))) (q (q (w 0x123c15f43818706 0x8ba1c1c2a3055a 0xeda0bcc17902ea 0xe3c1e543b7871e) (w 0xf2e217815e871f 0x9a21ddc3bb02bd 0x7d40b043e387c6 0xaac1a3835c885f)) (q (w 0x10ee1c683ed086e 0x103c214c42b0851 0x1396185834309c7 0x139e1e28439073d) (w 0xaba22bc08508ad 0xd241b744e9846e 0xe341f682ac89d7 0xece21583b287db)))) (q (q (q (w 0xdfc1be44ed8746 0xb6c182437d8006 0xe8621883a086ff 0xdaa218c2a3057d) (w 0x12b41fb44ef8692 0x12b6122831687ef 0xd72278c0810195 0x10dc279c1a50692)) (q (w 0xc221c6c38d078a 0xaf21e2c2c30926 0x8fc15a4245848a 0x10f41e484f2886f) (w 0x13d602880d689e7 0x104420983d70451 0x61c11444118616 0x10be0fe842e89ef))) (q (q (w 0xcf227cc1390369 0x13f61b584fb8882 0x13fe0f581050451 0xd72280c21506dd) (w 0x13b406543ef87de 0xc741a283728a07 0xb941f782ac86e7 0xb9415643ef869e)) (q (w 0x110622083408a0b 0x123e238848f0559 0xffc19084130839 0x7dc101816087ff) (w 0x80e0b680ec83ef 0x27c06b80170369 0x8d410d81f6883b 0xffc15f45078466)))))) (q (q (q (q (q (w 0x1426172835c87ff 0x133220dc42b0835 0x8640b044cd8092 0x28e05182b88a17) (w 0xa286c28300b1 0x85424243898712 0x143e2618370890b 0x144e10a8511844a)) (q (w 0x145609e820d0375 0x12160f582e50909 0x6ea1ecc3db07b1 0x1354160451782ea) (w 0xfba26ac34f0a02 0x58228cc07f0546 0x8ca102c20503f2 0x123a28bc21b0a2e))) (q (q (w 0xd3c280448f8546 0x140410a84c48a03 0x11de04d8476898b 0xa1c3c3870005) (w 0xe5c0354003870a 0x1ae1cc806a870b 0x57a1cbc3b902bd 0xf94134415f877a)) (q (w 0xee61f382688733 0xeaa134c3e904d1 0x10e41c243ab8886 0xe4e2158392870b) (w 0xe521d2c4130749 0xf6c035439587b6 0xe5e219839680d7 0x57a001c4230005)))) (q (q (q (w 0x108c1cc415f8846 0xef620384048733 0xee21c3c407070d 0x66c1e543b9880e) (w 0x6a40d2812b033a 0xf961c683d087b7 0xf9e05e80bb0015 0x6d21f4c1330369)) (q (w 0xec41a144058262 0xec14b81510763 0x65428544078316 0x65611a82310322) (w 0x644119c21b0465 0x6c2209c195040a 0xd340d24423803a 0xf2a1a6c4bb0936))) (q (q (w 0x9a21e5c13f0282 0x32a215c293052a 0xf4005443380f6 0x10841984439808a) (w 0x125418243b98772 0xc12210c2cf098e 0x6f40d84443859e 0x120c23982ac898f)) (q (w 0xc1420584090936 0x57e0af83cc88e7 0xc1cd41f383e6 0xe6e16983048007) (w 0x8ea1e6c24d04bd 0x85c1b7423b85f2 0x14061bb8234842f 0x23228dc1bd0365))))) (q (q (q (q (w 0x80428d40038006 0x6f410081b0811b 0x83c1ab836e8a3b 0x32c27681508a3f) (w 0x84610882268a43 0xefa291c40d0191 0x88a292c17d0306 0x147c259452787b2)) (q (w 0x143e28782268a3f 0x14a60ff80a70a35 0xc12295c34f084d 0x13b406444a38946) (w 0x14b616c830489db 0xc1a297c40d0611 0x25c15c44e389c6 0x127624e82ac8a63))) (q (q (w 0x108c0d94533860a 0xc1424a836a8847 0x14d61a7836a892b 0x84229bc2150a1d) (w 0x42c1bf41818302 0x13f61a784fc8423 0x6414080e900b1 0x66030806502ce)) (q (w 0x16618284930581 0x1860c6829709c9 0x162032c21506e1 0x19a074c427068e) (w 0x2a427c405580aa 0xb0c24c831c80cf 0xc7616284368503 0x162092c1250825)))) (q (q (q (w 0x312209c2d1054a 0x404270442780fa 0x9160528244886f 0x138224cc1330371) (w 0x5cc19b4539821e 0x14f60b883368a77 0xcfa29fc1890681 0x24c257433f8852)) (q (w 0x2f402080d48127 0x150e0c482208a83 0x3522a2c2f30569 0x4ea2a3c2c900a2) (w 0x6fc1f4416d82da 0xace15983168a93 0x6c22a5c04504bd 0x924218454d8266))) (q (q (w 0x64e0c781928863 0xb6c1f080f909b9 0x12561a7849489bb 0x22c1c4454f85b2) (w 0xb6421d455180f2 0xa6414e826e8877 0xa7607a84268533 0x32a213c04d019d)) (q (w 0x2a42024553874a 0x4c400a8158880b 0xaee11f82ba8263 0x32a2aac4ab0581) (w 0x7d42a645578076 0xb1c25741f58392 0x156e07e83048ab3 0x33a27ac2c909e9))))))) (q (q (q (q (q (q (w 0x144068455d80a2 0xa3614683108abf 0xafa2b0c27105d1 0x158e1b58289068e) (w 0xdda2b2c1c501a5 0xa0c29d45678602 0x24e16380928507 0x4920c0c0ff0301)) (q (w 0x13c229412586ea 0x10c005404f88be 0xa7c188453b88be 0x3140758470853f) (w 0xc4605882c081d7 0x117200fc283003d 0x404227428385c2 0xa34187444f81f2))) (q (q (w 0xd040b183b8851b 0x11041b841638676 0xcee120854a861f 0xb02220c35506d5) (w 0x9c4182454b8166 0x23c00545698612 0xfc0a2815a8ad7 0x23c04c800a8adb)) (q (w 0x15be1cc8402811f 0x149c22645618ac2 0x196081821500ca 0x9a2293c2cf0a65) (w 0x5c407645718712 0x2cc075417182e6 0x6c22bac0fb0ae7 0x70427c4577837e)))) (q (q (q (w 0xb6426944f9813e 0x10160df840489a7 0x35e06a806d01ad 0x12ca063c3a7018d) (w 0x13bc0d2432f865e 0xf7400981a88967 0x13be04c80ce8027 0x8822bcc0850ae9)) (q (w 0x4ac0a844a5894a 0x15f608882268af7 0x51a2bfc3cb0295 0x34a0a3c02702a6) (w 0x128c1144153813a 0x130e26182208947 0x10aa2c0c1270631 0xb46182830905a2))) (q (q (w 0x160e05880b50711 0x15222c2c42b0611 0x83c1df458780e2 0xd1418f420f8426) (w 0x11c277431f86d6 0xdfe07c837e808f 0xdc20a9c11702a5 0x100c17344ef841e)) (q (w 0x7405643998732 0x54200ec08d0a3a 0x441be44038076 0x57e0af81f08b13) (w 0x2a0f8c21f09d5 0x70425f458b8082 0x14541b844bf8136 0xb240694515863e))))) (q (q (q (q (w 0x8e61ef82388b1b 0x6a21efc0710119 0x85a2c7c12903c6 0x74c1b7421786ae) (w 0x9d41be41d386ae 0xcc21abc2ad055e 0x7742bf427984f2 0x9dc1a1436f83c6)) (q (w 0xc6400d816c84ef 0x10ac13b826882db 0x164609583dc84ef 0x164e09481ed0351) (w 0x4ea2cac0bd0015 0x4fc0a54597866a 0x1ae06c806a8b33 0x8d411882190325))) (q (q (w 0x8140c9823281b3 0xd7a10cc0d903f2 0xd240d1423383ce 0x157e164855e8693) (w 0x15da1a4c34906b9 0x2f425b459b8266 0xa76059829c896f 0x3622cec1ff0b35)) (q (w 0x167e0e1811d040e 0x12622d0c1230431 0x674035420b8416 0x160c144826880d7) (w 0x20c18484430ad2 0x4f418f4083817e 0x9a61ba859e817f 0x7d4194819302b9)))) (q (q (q (w 0x86c28541f58266 0x110e16485408513 0x12660fd817702a9 0x9241b583550731) (w 0xe6608c855e86ab 0x364283818f03ed 0x11522a0c1170a17 0x13522afc45d00fe)) (q (w 0x20c15f44d5815e 0xa8c26c84a108e2 0x161e2c384608107 0x8542cfc44b06e1) (w 0x2bc2d1c47109b2 0x106c22585148b4b 0x11c42d3c3fd09b2 0x26c22a85a50166))) (q (q (w 0xb6c24e45a58a92 0x126224ec2a30422 0x1214235859b035e 0x2c01f84b7028a) (w 0x167a24cc09f0122 0x854059847109b2 0x11742a4849908aa 0x2f405644998b4a)) (q (w 0x1192056c06d000a 0x136a2cec4990b3a 0x10f423f859f83b6 0x11ac172850507e6) (w 0x167c2cd447f811a 0xb9428283f3087a 0x2c04f801d08d6 0x11fc154806d015a)))))) (q (q (q (q (q (w 0x76151846508ba 0x7f421782890981 0x764037800a815b 0x13040dd8161028a) (w 0x108c2bb812f0512 0x117423f801d015a 0x12642ce82a308ca 0x124c270401d8b0e)) (q (w 0x112c18f406f88e2 0x2b61fe84d90836 0x1182097c2db091d 0x1b40dd401d803a) (w 0x55c0ac81770a76 0x15240a483290262 0x166c0fd81430266 0x6fc230413188d6))) (q (q (w 0x16200ec01d02af 0x3f402c41d98206 0x5d40fd854c83fb 0xca40aec15902ba) (w 0x5720bac13300a2 0x634289415d8266 0x31e063840083f7 0xb9614982490789)) (q (w 0xdca197c32d065d 0xff426c841b0896 0x142a1b9c249057e 0x93413743f3823a) (w 0x464242845c8847 0xa2c127447f8a8e 0xa02127c26304ce 0x8741bc42818492)))) (q (q (q (w 0x4d4121831a86f3 0x12040d244858652 0xe7c1ce84bb08f2 0x124e05980fb018a) (w 0x4d4121801f0909 0xf0c23c8470803f 0x2f4121824e890b 0x93e028832907ce)) (q (w 0x1c4044839908b9 0x136c1c584708733 0x18608980608717 0x127224cc4e70189) (w 0x112c1b5449d8112 0x2bc260c47109b2 0x11940918547069e 0xde40a481cf08d2))) (q (q (w 0xde61a784c0839f 0xde200fc04b003d 0x73c22a804b8166 0x14d20e7c56708d6) (w 0xab41f583798906 0xc2a260c2d90546 0x138608784db852e 0xc24008829307b9)) (q (w 0x102415780fd0186 0xb5c16783a70936 0x123c20083f908f2 0x135423f401188e2) (w 0x11a423582a3038e 0x8e21eec46508aa 0x8cc0458551065a 0x126c23d843b055a))))) (q (q (q (q (w 0x134c0ec840b0172 0x76616c81e70546 0x74235846507ba 0x11ac0f384928467) (w 0x742328233010a 0x8e62a0845c8467 0x11740ed808907dd 0x48c23583f301b2)) (q (w 0x52425482a308d2 0x8e206cc455043a 0x52425482a309ba 0x7406c8455043a) (w 0x11aa06cc233039e 0x15c206cc0d90096 0x7ea0e7c24b0492 0x48422e845303ca))) (q (q (w 0xa5c1a041fb8232 0x8e6164824e8467 0x99c1238237092d 0xe642a3830d04ca) (w 0x14415182c90472 0x2fc0ac424f8652 0x106c22583e7026a 0x2bc23883fd09b2)) (q (w 0xdea05fc32900a2 0x8ac2b64135849e 0x11c2b54159896e 0x1452023c1170aba) (w 0xf841f584170906 0xa8c0ac804708ba 0x137422e426588d2 0x2fc1328134861b)))) (q (q (q (w 0x115400e8329049e 0x161205fc455038e 0x78c10f83c10a4e 0xef427741358546) (w 0x78c259426585ce 0x112c157827504ca 0xfe426c81050936 0x11c424780eb090a)) (q (w 0x72132c0850546 0x11a41ba84650af2 0x421ccc0bf01b2 0x4605982a3010a) (w 0x2fe00e80bf0732 0x36c1e783ab01e1 0xefc1d4805b0302 0x77421083870702))) (q (q (w 0x19410a80b903c6 0x1174079811508a6 0x16e0458079093a 0x114c0f2818d0a21) (w 0x3cc08c812108ba 0x168c05782150a8e 0x742348455038e 0x119425485a081b7)) (q (w 0x3640a4846901b6 0x157206dc455017e 0x16e057807100b6 0xd9c166805908e6) (w 0x40c032821503b6 0x2fc06c801d0546 0x3c622a81c701b6 0x114c24d840b09b5)))))))) (q (q (q (q (q (q (q (w 0x3cc08f83e105b6 0xa8c2a0821908ba 0x3c423284a9022b 0x740a4845501b6) (w 0x15e406dc0bf01b2 0xdc1be40f1803a 0x126c06182af0066 0x10041fc83a700d6)) (q (w 0xa8c247847105c6 0x36c00e80b3010a 0x494229826908ba 0x70c05f821901e6) (w 0x11a406c80f108ca 0x46c03784528067 0xde0e1821901e6 0x2cc01b812f08b9))) (q (q (w 0x3c42328033010a 0x36400e80bf01b6 0xce25e82ac803b 0x120c16080af0a29) (w 0x3aa01bc479082e 0x155a037c0b301fa 0x31c23840bf821e 0x2cc07a80ea8187)) (q (w 0x3662c983da818f 0xc5400d836101d9 0x71422a40db862e 0x3c621b845281d7) (w 0x36a087c1170619 0xc5a06dc2430132 0x11a2092c3150b2e 0x64c0ad412f8246)))) (q (q (q (w 0x5ec11984528303 0xdc11a8195084a 0xd920c9c2a3021e 0x48c1188289066a) (w 0x1154075819308d2 0x47c0bc81988327 0xa2411782310376 0x147404f83e7026e)) (q (w 0x3ac0c98461011a 0x4ba0bcc455003a 0x5d42308219022a 0x5e4193845f0952) (w 0x36c1f3411588aa 0x1c427440db8b4e 0x51c14880cf04c2 0x6ec0bd84cb0682))) (q (q (w 0xb341b4412f845a 0xa2419a8071055a 0x91c057812f084e 0xfac06d82bf0582) (w 0x36e1518037084a 0x123c155855104ed 0x8b414082cd02f6 0x504106834501da)) (q (w 0x11041b5809900a6 0x112c1f3831f06e2 0xff426c85a70836 0x43c00e845f08e2) (w 0xfac1f0845d084a 0x532029c2a3006e 0x8b40dd817b027a 0x8ac02a8288825f))))) (q (q (q (q (w 0xb5c2c4812b025e 0x95415682af06ae 0x2dc21380d500e2 0x36c02980af0172) (w 0x117421b8453009a 0xebc1f5840907c2 0x1154151810f006e 0x7422f837508d2)) (q (w 0x120c18f405381d6 0x10241bf4055882e 0x118425f803708ba 0x115415180eb00a6) (w 0x3c2029c37508d2 0xdc4106822d032e 0x11e426c84090896 0x2de1518469021e))) (q (q (w 0xb0405780470619 0x5d42308159016e 0xc94193845f0952 0x4541ba846900a6) (w 0xc8a023c2a308aa 0xd2c0cd83cb039e 0x164c0d2806b0836 0x10041fe82e305aa)) (q (w 0x11c42478485001a 0x48c28b80af07ce 0x115415184dd08d2 0x7422f80eb0112) (w 0x81c22e820503b6 0x36023820108c2 0x117c02881430301 0x3419280eb064e)))) (q (q (q (w 0x11c102845503f2 0xdd426e8468801b 0xa8c22e8461001a 0x360238201040e) (w 0x81c22e8457018d 0x44230401d8402 0x461ba8469001a 0xd9a023c3df00dd)) (q (w 0x1184042848f059a 0x15ca029c00d0166 0x4dc144823101e6 0x6f400683df0a3a) (w 0x11c008805380a6 0x14c1ba8469001a 0x4400e800c8023 0x4627381a8801b))) (q (q (w 0x119200ec23d08f9 0x163c1ed400d801a 0x120c0f88532808f 0xcc15182ad07d6) (w 0xab41fa838f0352 0xe3c1ed40338546 0x123c1fa81290046 0xa8c15680330706)) (q (w 0x14e2c180c48067 0x1ae05a80350185 0xb04165838507f1 0x674058848f04ca) (w 0x163c10983da80df 0x92c1ff40b78442 0xcfa05cc3270282 0x107c215840f04f2)))))) (q (q (q (q (q (w 0xf0409a85270a66 0xa8c109821f072e 0x340ee81e306b2 0x111418183ec8187) (w 0xc9c1b8830f0a1e 0xa8c03740c78312 0xee2037c00d06b2 0x36e29f833d04e6)) (q (w 0xf2a075c0350191 0x163c06d40f18162 0xfd41f8838f0852 0x11b400940db8312) (w 0xf4423c84bb069a 0xa8c2938229079e 0x114c17b829e8027 0x3dc07f848d08ba))) (q (q (w 0x43e23480f301f6 0x58a08ac1a106dd 0x11e421483030862 0xb3c1e183c70026) (w 0x30c019804705ae 0xc9c05c80c70426 0x340c483590546 0xce25281a88027)) (q (w 0xfac1ab80390af5 0x1bc0358037075e 0x874151845503a2 0x118400680130312) (w 0x36a035c45f064e 0x120c15f84410492 0x1be19383eb08f2 0xb9c19884fb0881)))) (q (q (q (w 0x83c1cb83bd083e 0x4fc0a740c38426 0x97c20f8031072e 0xafc19e82470662) (w 0xa441db83fb0852 0xc3c22684470892 0x8dc13a80c306e2 0x77403782af055a)) (q (w 0xd6415181e503c6 0x30e193800d0312 0x11e42418355057d 0xf3c1e180b6818f) (w 0xabc1568275018e 0xd6415180b900de 0xca05bc00d0312 0x114a019c3730b22))) (q (q (w 0xa44083825f009a 0xafc29f8229048e 0x12ec23c842907a2 0x84c02383c3078e) (w 0x8dc13a82d50066 0x2e403782af055a 0x340c483590546 0x122c06180b7064e)) (q (w 0x118422f801300d6 0x12ec27581a28027 0x8841e783d10906 0x1541d74033842a) (w 0x78c0ee81150796 0xdc2023c3270312 0x2e41c3820f0986 0x11c01981290312))))) (q (q (q (q (w 0xa8c009808b00f2 0x117c006818908c2 0xce152854a8027 0x5d2023c1c903e9) (w 0x6fc0984055839a 0x1be05981fc80d7 0x1e622a85750019 0x76c166837b06cd)) (q (w 0x11a4081806508e6 0x1960068215043a 0x151c127810f03f5 0x3418081c70472) (w 0x1e4009846100ca 0x22e07d845480cb 0x1ac22f81890a1d 0x117407b821506b2))) (q (q (w 0x340328079097e 0x1ae09581a680cb 0x5f40c181d303e5 0x854088857d0446) (w 0x1fc04183d70896 0x1941ac8455010a 0x89203cc00d08be 0xe1c10a82170a4a)) (q (w 0x1641ec84830046 0x76c20a8409093e 0x1dc108810b05b6 0x12fc22e81b3010e) (w 0x19403882a30382 0x11a403c8013001a 0xc4130402388be 0x12e423040778192)))) (q (q (q (w 0x11542af808505ee 0x144a03cc02300ca 0x6cc22e81db01ee 0x340c481c1097e) (w 0x1e422f806500e2 0xfdc23840798026 0x2cc07d8215044e 0xdd4232818908aa)) (q (w 0x1fe011807908be 0x4e03f84bf0025 0x117410a80f70a1d 0xdd423281890026) (w 0x4e011807908be 0x8e0428455038e 0x115203cc06508c2 0x168c234808500b6))) (q (q (w 0x34032846100f2 0x6fc009400d8026 0x1c41f4800d00b7 0x36006801300ca) (w 0x46427a802300c9 0x21422a808908ba 0x1940388013001a 0x8e02d800d88c2)) (q (w 0x4c03280710415 0x157a011c023001a 0x194006802300aa 0x75c062400d8026) (w 0x2c424c81a68027 0x2c40094023833a 0xe440624013854e 0x16e04a82b680ab))))))) (q (q (q (q (q (q (w 0x196184840d0189 0x156a03cc0fd0166 0xe24215407f881a 0x2162b183088107) (w 0x9ba03fc07f0189 0x582043c2ed05f2 0xb342ad408982ee 0x1741ca8414816f)) (q (w 0x30e05a80ea8173 0xb02063c52f0191 0xbb415a40db854a 0xe7423c848081d7) (w 0x4600880ca81f7 0xc2a087c2c70475 0x5f4113411585be 0xd1c01b41298426))) (q (q (w 0xb1c15a403786d6 0x934131412f847e 0x45614a81148263 0x160a09ac56f05d1) (w 0xe421941478072 0x120c23c8084829b 0x7a40c18228810b 0x586211825e82b3)) (q (w 0xc2418282d30855 0x144194826682c7 0xda0bac23f058e 0x8fc13040378906) (w 0xca40ae41778652 0x5e619484ce82bb 0x98c145810f04dd 0xb1c028817501d6)))) (q (q (q (w 0x1d400940eb847e 0x2d412582c2821f 0x606153831082fb 0x58a0c1c18b0805) (w 0x3c06241938712 0xd4419740c98192 0x79c2a1419786a6 0x4440c485208333)) (q (w 0x63408682288223 0x4360868556831b 0xaea0cdc2eb0639 0x5ac10140b7816e) (w 0x13120b5c1710632 0x5c130417181fe 0xc540b7827d0276 0x28415c419d89ae))) (q (q (w 0xd7c24884d08143 0x4160f581050343 0xd22089c11309ed 0x5420d1c4bb08f6) (w 0x6440fb41a589da 0x1f40f781a88323 0x7ac08382288353 0x28612080a0820f)) (q (w 0x6fe135826d05fd 0x5c204cc09901a1 0x140554171830e 0x141c0c88194800b) (w 0x65604a82ba8323 0x2a002c0090009 0x260368015004a 0x1b60ea81650111))))) (q (q (q (q (w 0x2a044c16d0509 0x4e40054165895a 0x4dc263416582ca 0x11420b6c289085e) (w 0x3423340ff81fe 0xad417780048387 0x61c08340058572 0x5340618380820f)) (q (w 0xbac178826e830f 0x5b610d816c8393 0x1582011c0750045 0x12404c407584e2) (w 0xe9c20a80848093 0x64c0014085873a 0x3140a380ca8007 0x51e08f84c88133))) (q (q (w 0x42c0f582e10821 0x746152849e839b 0x11820b9c1730a19 0x80423041d5885e) (w 0x6e615981b883af 0x126024858b01a1 0x97a068c1bd08c1 0x97a0dec02f004e)) (q (w 0x940dd41dd805a 0x14a423041e3804e 0xb64170845883cb 0x7ce26f82c283e3) (w 0x60e0c583b10305 0x11aa0fac181030d 0x7de0ed82010a56 0x4120fcc38905a1)))) (q (q (q (w 0x25c0db41fb85c2 0x806038807883fb 0x2fe05f840d09c1 0x1182101c2fd0489) (w 0x2742ac41ff83fe 0x29e0538460840b 0x118204dc09b08c1 0x6d423041cb8396)) (q (w 0x6ce0d98460836b 0x2aa0dbc1b708c1 0x24423040ab833e 0x25e04b84608123) (w 0x118204fc09f08c1 0x2a423041ad835a 0x7060e084608153 0x1182099c13308c1))) (q (q (w 0x4e42304137826e 0x4ee0cf813a8273 0x11820d5c1ab08c1 0x6c423041af835e) (w 0x28e05184608363 0x1182103c41d08c1 0x146c230408d811a 0x83e2a484608417)) (q (w 0x1182108c40508c1 0x11dc230421389f2 0x11e0238460842f 0x49210cc59b08c1) (w 0x5742304125833e 0x6760cf819c82bb 0x118210dc53108c1 0x5b4230421d896a)))))) (q (q (q (q (q (w 0x5960b2846082db 0x12044c19f0111 0x19c2304005833e 0x67e0dc846080cf) (w 0x11820dcc1fd08c1 0xbec13741f783ee 0x20403541fd85de 0x87e0f581a080d7)) (q (w 0x88601e833b0015 0x592111c3e509a1 0x86c12e82670052 0x2c05482b8844b) (w 0xe840fa42298436 0x7d61e783d308f2 0x10541cd85690a3d 0xe741d380850906))) (q (q (w 0x4a042c12902b2 0x2140c3401380e6 0x11aa039c01303ea 0x7bc284400d801a) (w 0x4a61f38564810b 0x82c22e80f903ed 0x6c02b4187842e 0xca4099831a8037)) (q (w 0x42e085822280af 0x7bc07c84a709e5 0xb840f7810a81f3 0x44c0d183d08217) (w 0x7bc170838c8227 0x62c27183408347 0x11a4229845d0212 0xa640b0410988be)))) (q (q (q (w 0x4bc11f819b05e2 0x284049800b0082 0xa6c1e64161858e 0x97c015801883eb) (w 0x35402f815a8033 0xb401782a1038e 0x5d413181bf04f6 0x584020832901d6)) (q (w 0xb1c05080930016 0xae11f8205025e 0x11a422e80f908d5 0xa2c043807100bf) (w 0x58416684af0146 0xa4411f8205058e 0x21c02f40eb825e 0x42207cc291059a))) (q (q (w 0x98c19280f90536 0x1c4051829101d6 0x58402082cd095e 0xb1c05080930016) (w 0xac11f8205025e 0x114c08f801881d7 0x42c232805f052e 0x117422f808708d6)) (q (w 0x3ac12f824d08d2 0x2c02081610056 0x81411f80a30126 0xb1c25780710142) (w 0x2a00cc12f059a 0xae1078211012e 0x105412383a700ed 0x1172020c30503e6))))) (q (q (q (q (w 0x2cc020405f814e 0x8fc17a82b48083 0x117203bc469058a 0x6422a807701ea) (w 0x24e04a84ae80ef 0x25623c84830aa9 0x6422a80fd00ed 0x95c020846880ef)) (q (w 0x24c16682f504b6 0x11401e800b032a 0x1dc00c8455047e 0x2cc291855a8083) (w 0xb3403b801908aa 0x28601882f508d2 0x11aa051c29700f1 0xa341ba80eb8a6a))) (q (q (w 0x120c0518469058a 0x1dc03880c1073a 0x28405984530062 0x30600c84550082) (w 0x96c0b5801b099d 0x65406082bd01ba 0x9ac020823f0142 0x7f415d401b84da)) (q (w 0x67426740a18036 0x11aa00ec23f003a 0x224195833309fa 0x8fc00e832504b2) (w 0x62c00580430052 0x29429d804108a6 0x29c00d81fd032a 0x49426b401d8142)))) (q (q (q (w 0x74137800504b6 0x10c0538019047e 0x65405080a50016 0x44a002c01b03fa) (w 0x684229832b0b02 0xca4129845f0442 0x11ac26b81e704b2 0xbd417d82fd08d2)) (q (w 0x119403b823f059a 0x6e11f82b50126 0x7617d82fd09ad 0x4ec0a4853b032a) (w 0x133c18a801702de 0x5e11f801b04b6 0xaec12d823f0039 0x29c2578017014e))) (q (q (w 0x2cc0634017802e 0xc403b801908aa 0x11a408d8453052e 0x1600b8005023a) (w 0x1204027806b039d 0x2cc23a80a30066 0x5405580690062 0x4541ce84790976)) (q (w 0x32c1cf83a7082a 0x117403e803100ee 0x5e00c8455000a 0x13c27082cd0575) (w 0x49200dc01908aa 0x8fc00384af04b6 0x114a003c01b0292 0x5c00385390872))))))))) (q (q (q (q (q (q (q (w 0x68c23583a7082a 0xc403b80cb073e 0x1154002845d00fa 0x10c01540078032) (w 0x38c270401788be 0xe4c250810d00ba 0xf4c1ea83d70742 0x138200dc2970312)) (q (w 0xa5c07280e10172 0x39c1c9805c803b 0x7406580bf0746 0x62414b801b031a) (w 0x2d425080028037 0x5440d2807b076a 0x6e409383270222 0x11940c484550552))) (q (q (w 0x30c001401d80d2 0xe84250814d0196 0x76c26883d307ae 0xf40058069003a) (w 0x5c00d8453008a 0xc403b82a908ca 0x6422a800508ba 0x2dc22a4003800e)) (q (w 0x3aa00bc0710032 0x5c2048483011a 0x5e001800700e2 0xc2c1af833902a1) (w 0x6d41708327024e 0x76c04680d108d6 0x78c0058097043a 0x10540b680d100ce)))) (q (q (q (w 0xe8c1d3847b0766 0x1dc00b80cb073e 0x1154002845d0062 0xe00180070032) (w 0x117c1948133062d 0xe11f80070006 0x1e0b680d10375 0x87c1e881970411)) (q (w 0x53c09f810703d6 0x72423582870a06 0x1422e82cd05e6 0xc940c5800708ca) (w 0x66c14c823f044a 0x115403b8031058a 0xc7400184690032 0xf4012802708a6))) (q (q (w 0x54055853b0016 0x11a4002801900e2 0x11a416284af0006 0x154c27940158006) (w 0x115403e803100ee 0x7bc15a82cd0032 0x1422e854508d6 0xb1411f80150436)) (q (w 0x3a2001c00308d2 0x2340ed846b05c2 0x64a002c0b30366 0xe74204817d029a) (w 0xc9c01b80ad0026 0xa640de82288027 0x4c23482c50336 0x117c11f8007027a))))) (q (q (q (q (w 0xc02381e508ba 0x4e00c845500ee 0x66c14c81dd0451 0x56001823f058a) (w 0x1c406280370739 0x2bc00a8469000a 0x79422e83270026 0x117c03b801908aa)) (q (w 0x8a2002c003008e 0xa6412f81c9049a 0xb14001823f0336 0x11aa00ac31d0027) (w 0x117c1b3845d03f6 0x4cc0d780a70656 0xc5c15d831506f6 0x119411f82b504a2))) (q (q (w 0x115400a8469000a 0x7ac25140178032 0xda423582e10037 0x11940c484690626) (w 0x2640b140258362 0xf4c1eb83a10942 0x117c01281db09a2 0x1423280770652)) (q (w 0x6422a801508d2 0xaec053845d00e2 0x9e0d78316804b 0x3140a581df01e1) (w 0xe9c1db815909a2 0xd0c01c842d07b2 0xda4093832b0222 0x7342358027033e)))) (q (q (q (w 0x11a42328189064e 0x9e053845d00e2 0x15c0ae827d02d1 0x9c22f4029847e) (w 0x9413082910052 0x6422a823f0576 0x54002800300ee 0x5e11f82b5002e)) (q (w 0x1dc0d981db0945 0x11940c48017059a 0x9600a8469000a 0x7d4043801b08d5) (w 0x2fc22e800b08a6 0x29c05480970562 0x1dc11f802500e2 0xb3400a84690006))) (q (q (w 0x62400c8455002e 0x5a2002c00508ca 0xca402b815d04fe 0x8fc00b800508be) (w 0x4c400540058006 0x6dc0dc80a90562 0x5e200ac363010e 0x1c23240178266)) (q (w 0x98c082802d005e 0x2a4158800b08ba 0x14f40db81b9014e 0x115411f801508d6) (w 0x117c16680030032 0x5613f832b002e 0xa6c22983270305 0x6e12682610522)))))) (q (q (q (q (q (w 0x114c01d80d10039 0x117c00280770536 0x11a400c8455002e 0xe404140258026) (w 0x5ec00e84e5006a 0x101c229806301a2 0x91c14781d1064e 0x594034802504c2)) (q (w 0xbf422e81730036 0x4dc0d58337010e 0x8fc00a81270272 0xc03b801908aa) (w 0x4c23482cd000a 0x9fc195801708be 0x2a00ac23f062a 0x1254234401b83ea))) (q (q (w 0x4c03b846b059a 0xedc2cc83ba803b 0x128c20a81df03d2 0x11940c4830500e6) (w 0x7417e845d01a2 0x1dc00c8455024e 0x4c23482cd000a 0x54192801708be)) (q (w 0x2a4158801a803b 0xd8c04381b70372 0x7ec02f81b68037 0x114c00d846b0a7a) (w 0xb34195827f00c2 0x8fc06884650632 0x5c22f80050006 0x115400e8015064a)))) (q (q (q (w 0x4e00984690032 0x11ac1b4832b0679 0xe9421483d709fe 0x11940c483270746) (w 0x4b40ef857e802b 0xf5c1da815909a2 0x58a00bc189064e 0xe1c1d680170942)) (q (w 0x53406280990162 0x34422f8465002a 0x1174005802102ae 0x29c0548097035a) (w 0x1154002807700e2 0x4c15d80130032 0x5618e8468800b 0x362002c013000a))) (q (q (w 0xc841c78141027e 0xe341ae8419087e 0x11ac03e81ef069e 0xb3417a82f308ba) (w 0xca4123845f002a 0xa64133825f064a 0x8fc23482c50336 0x14001801908aa)) (q (w 0xd6c1a3806e8027 0x1dc24a4015865a 0x5e166846b0026 0x20a00dc3790869) (w 0x2cc23a83c5006a 0x128406481f8803b 0x7c22f4025874a 0x92c005801d014a))))) (q (q (q (q (w 0x2cc20980210002 0x6422a801308d6 0x600b819500ee 0x1541e2800f0105) (w 0x52007c0b308ea 0x3ec0d3401585ba 0x540e780810192 0x4012843d001e)) (q (w 0x2cc20981a908ba 0x6422a80130046 0x5e03b800508d6 0x11e400ec17d0049) (w 0x8c00b83c30792 0x2cc002846b00ee 0x5e009801908aa 0x7ca00ec4d90039))) (q (q (w 0x1dc12580010506 0x6422a80b308d6 0xa440bb40018026 0x204095807908be) (w 0x40078381048e 0x7421e801507c6 0xb9420980050006 0x4c23580770166)) (q (w 0x43c00b801908aa 0x6422a800500ee 0x3e04080548003 0x91c0bb829100c9) (w 0x2040018077001e 0x6422a80050026 0x3e00c84550166 0x61424181d302bd)))) (q (q (q (w 0x1484088839d02fe 0xe4095801109e2 0x37c007845f064e 0x4c040835900ee) (w 0x6422a8001000a 0x10541e08162801f 0xe9c0f681e102fe 0x4ac0a680110a42)) (q (w 0x20422f83270072 0x12ac15f401188aa 0xc241488177048e 0xe9c23c8483082a) (w 0x4c0018077073a 0x3c22e8011053a 0x1dc002801308aa 0x1f403f40038032))) (q (q (w 0x416682fd08ba 0x115403b80050026 0x110409a400f8032 0x102426c85690896) (w 0xb9404a82c100b2 0x1f402981628023 0x1154001800500ee 0x10241ce80130032)) (q (w 0xa940598010800b 0xc14184829300ea 0x1dc1548409000a 0x1154000801306b2) (w 0x80415d40058032 0x121c0c081cf052a 0x4c001800f01b6 0x6422a800508f2))))))) (q (q (q (q (q (w 0xe00c84550166 0x117a002c21908bd 0x2440da400f8266 0x11a40f881868023) (w 0x82c0ff81d708d6 0x122c06940138032 0x72c180821307ce 0x110a009c0130246)) (q (w 0x24400581230396 0x11a200ac013013e 0x1c4258800d0982 0x117a009c0150026) (w 0xd3c0424015807e 0x6607b845c802f 0x26c0e080f30b19 0x84c005401d8032))) (q (q (w 0x2a00fc0bb017a 0x2ec06681c1040e 0x76079801d017a 0x3cc00e801f019d) (w 0x660e080190136 0x109a00ec10301fd 0x40c00e845b0136 0x70400c801f01ee)) (q (w 0x3200cc08b01e6 0x14b4006401d8a32 0x8608d8190803f 0x117a011c54f0019) (w 0x14422f4025831e 0xa60e3845e804f 0x117a015c15708bd 0x51422f402d8286)))) (q (q (q (w 0xc60aa845e805f 0x78c018817b0a25 0x165406a4033805e 0x3c0da403581ae) (w 0xd62668034806f 0xb2408c80270052 0x66400c8226804f 0x11ac00181c28053)) (q (w 0x402584668073 0x601c835908aa 0xb641c5403b838a 0x12240a9845c807b) (w 0xf4233403f88ce 0x119201ec0390006 0xb8401f403b8076 0x113c295403f85b2))) (q (q (w 0xfc163814702a6 0x8a020c001015e 0x11bc020846701de 0xfc1ae84350906) (w 0x11940008039069e 0x8e01d803d015e 0x119c166809d01d9 0x112c250801f060e)) (q (w 0xa5c080846f02ce 0x8c4229820d0512 0xddc0e285010042 0x45c1ac81db0602) (w 0x8c01c81ef08ba 0xa200fc00108ca 0x861a7818906da 0xc23381d90019))))) (q (q (q (q (w 0x6c00b401f803e 0x11740018467001a 0x7c2348027001b 0xf9c02440178002) (w 0x70c101805b013a 0x133404781288037 0x5c423281c50886 0x3408c801b08d6)) (q (w 0x11a400082c9002e 0x11aa011c453003e 0x11a400082c90036 0x854010401b803e) (w 0x6c01a81c508ca 0x1341648017001a 0x7c23480230242 0x5e0ea800d8002))) (q (q (w 0x7fa00dc00d0425 0x34003401f801a 0x3e006800e800f 0x62009c00d0025) (w 0x340154019801a 0x4600680108043 0xda002c00d0009 0xc233400d801a)) (q (w 0x6c008800a8047 0xc2005c021001e 0x54017803300da 0x76c010800f0016) (w 0x8a005c019000a 0x2008c0390096 0x2400340018016 0x5c012802d0062)))) (q (w 0x14007800308c6 0xe0008021001a 0x7c22a801d08b9 0x140ed84650026) (w 0x14da000c0030002 0x600081890032 0x1154000801308c9 0x22))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2611941 : (runProg 5 (evenMask 217) (s2611941,get4 s2611941 0) p2611941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h56 h58 h59 h60 h64 h91 h100 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have good : Claims4 f s2611941 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1539,Z3724,(R u1 Z3 1)⟩,⟨Z473,(R u101 Z1940 101),Z473,Z473⟩,⟨(R u15 Z786 15),Z2435,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1190,Z3321,Z1190,Z1190⟩⟩,⟨⟨Z88,(R (R Z1628 u28 28) u64 64),Z3816,Z88⟩,⟨Z500,(R Z2061 u120 120),Z500,Z500⟩,⟨Z821,(R (R (R u51 Z2619 51) u55 55) u59 59),Z821,Z821⟩,⟨Z1305,Z3434,Z1305,Z1305⟩⟩,⟨⟨(R u100 Z176 100),(R u100 Z1753 100),Z3880,(R u100 Z176 100)⟩,⟨(R Z586 u28 28),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u51 Z946 51),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u91 Z1423 91),Z3525,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨Z401,(R u100 Z1867 100),(R (R Z4047 u60 60) u124 124),Z401⟩,⟨Z688,Z2345,Z688,Z688⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3198,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1506,Z3661,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1544,Z3758,(R u65 Z25 65)⟩,⟨Z478,(R u37 Z1959 37),Z478,Z478⟩,⟨Z792,(R (R (R Z2460 u44 44) u47 47) u64 64),Z792,Z792⟩,⟨(R u56 Z1200 56),Z3327,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1632 u28 28) u64 64),Z3829,(R u65 Z118 65)⟩,⟨Z505,Z2117,Z505,Z505⟩,⟨Z894,(R u114 (R u100 Z2689 100) 114),Z894,Z894⟩,⟨(R (R Z1314 u28 28) u58 58),Z3445,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z182 100),(R u51 (R u43 Z1782 43) 51),Z3884,(R u100 Z182 100)⟩,⟨(R (R Z590 u28 28) u44 44),(R u100 Z2267 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z989,(R u57 Z2925 57),Z989,Z989⟩,⟨Z1431,Z3569,Z1431,Z1431⟩⟩,⟨⟨Z406,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z4138 u60 60) u124 124),Z406⟩,⟨Z715,Z2354,Z715,Z715⟩,⟨(R u85 Z1106 85),(R (R Z3209 u122 122) u125 125),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1514,Z3670,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u15 Z1561 15),Z3762,(R u1 Z39 1)⟩,⟨Z488,Z2011,Z488,Z488⟩,⟨Z796,Z2487,Z796,Z796⟩,⟨Z1216,Z3341,Z1216,Z1216⟩⟩,⟨⟨Z141,Z1655,Z3861,Z141⟩,⟨(R u43 Z516 43),Z2156,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z923,(R (R Z2778 u50 50) u53 53),Z923,Z923⟩,⟨(R (R Z1336 u89 89) u122 122),Z3510,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u100 Z187 100),(R u100 Z1852 100),Z3909,(R u100 Z187 100)⟩,⟨Z613,Z2332,Z613,Z613⟩,⟨(R Z1015 u28 28),(R u57 Z3111 57),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1446 u124 124),Z3615,(R Z1446 u124 124),(R Z1446 u124 124)⟩⟩,⟨⟨Z459,(R u37 Z1907 37),Z459,Z459⟩,⟨(R (R u15 Z748 15) u47 47),Z2366,(R (R u15 Z748 15) u47 47),(R (R u15 Z748 15) u47 47)⟩,⟨(R u85 Z1111 85),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1524,Z3712,Z1524,Z1524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u91 Z1580 91),Z3786,(R u65 Z66 65)⟩,⟨Z496,(R u100 Z2042 100),Z496,Z496⟩,⟨Z816,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z816,Z816⟩,⟨(R Z1231 u120 120),Z3410,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z155,(R (R (R Z1735 u33 33) u36 36) u50 50),Z3875,Z155⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z2167 u105 105) u122 122),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨(R u114 Z929 114),(R u56 Z2875 56),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R Z1340 u122 122),Z3517,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R Z298 u69 69),(R u100 Z1863 100),Z3950,(R Z298 u69 69)⟩,⟨(R u15 Z619 15),Z2341,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1039,Z3158,Z1039,Z1039⟩,⟨(R (R Z1496 u89 89) u125 125),Z3619,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z469,(R u37 Z1913 37),Z469,Z469⟩,⟨(R u15 Z781 15),Z2372,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u85 Z1166 85),(R (R (R Z3312 u120 120) u124 124) u127 127),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1530,Z3718,Z1530,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1540,Z3746,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z474,(R u101 Z1941 101),Z474,Z474⟩,⟨(R u15 Z787 15),Z2450,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1193,Z3322,Z1193,Z1193⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1629 u28 28) u64 64),Z3823,(R u1 Z103 1)⟩,⟨Z501,(R u57 (R u43 Z2067 43) 57),Z501,Z501⟩,⟨Z822,(R (R (R u51 Z2620 51) u55 55) u59 59),Z822,Z822⟩,⟨(R (R Z1310 u28 28) u58 58),Z3436,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z177 100),(R u114 (R u100 Z1754 100) 114),Z3881,(R u100 Z177 100)⟩,⟨(R Z587 u44 44),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z967 91),(R (R u56 Z2885 56) u64 64),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1425 91),Z3563,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨Z402,(R u100 Z1868 100),Z4068,Z402⟩,⟨Z689,Z2347,Z689,Z689⟩,⟨(R u21 Z1080 21),Z3204,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1511,Z3665,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1545,Z3759,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z479,(R u101 Z1985 101),Z479,Z479⟩,⟨Z793,(R (R Z2461 u44 44) u64 64),Z793,Z793⟩,⟨(R u56 Z1201 56),Z3328,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R u65 Z127 65),Z1641,Z3830,(R u65 Z127 65)⟩,⟨Z506,(R (R Z2138 u44 44) u58 58),Z506,Z506⟩,⟨Z897,Z2753,Z897,Z897⟩,⟨Z1325,Z3460,Z1325,Z1325⟩⟩,⟨⟨(R u100 Z183 100),(R u51 (R u43 Z1785 43) 51),Z3885,(R u100 Z183 100)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z2285 37),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),(R u57 Z2927 57),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1432,Z3570,Z1432,Z1432⟩⟩,⟨⟨Z429,(R u101 Z1889 101),(R (R Z4165 u60 60) u124 124),Z429⟩,⟨Z719,Z2356,Z719,Z719⟩,⟨(R u85 Z1107 85),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1516,Z3707,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z1562 63),Z3763,(R u1 Z45 1)⟩,⟨Z489,(R u56 Z2019 56),Z489,Z489⟩,⟨Z797,(R u114 Z2580 114),Z797,Z797⟩,⟨Z1219,Z3395,Z1219,Z1219⟩⟩,⟨⟨Z146,Z1657,Z3866,Z146⟩,⟨(R u43 (R u15 Z519 15) 43),Z2158,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u114 Z924 114),(R u114 Z2796 114),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3512,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z284,(R u100 Z1854 100),(R (R Z3915 u60 60) u124 124),Z284⟩,⟨Z614,Z2333,Z614,Z614⟩,⟨Z1021,(R u57 Z3112 57),Z1021,Z1021⟩,⟨(R u21 Z1449 21),Z3616,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z460,(R u37 Z1908 37),Z460,Z460⟩,⟨Z777,Z2367,Z777,Z777⟩,⟨(R u85 Z1112 85),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1525,Z3713,Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u91 Z1584 91),Z3789,(R u65 Z67 65)⟩,⟨Z497,(R u100 Z2044 100),Z497,Z497⟩,⟨Z817,(R (R u114 Z2593 114) u122 122),Z817,Z817⟩,⟨(R u57 Z1242 57),Z3417,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z158,(R u100 Z1749 100),Z3876,Z158⟩,⟨(R u91 Z541 91),(R (R Z2168 u105 105) u122 122),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z930 u81 81),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z3521,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨(R u15 Z308 15),(R u100 Z1864 100),Z3952,(R u15 Z308 15)⟩,⟨(R Z643 u5 5),Z2342,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1040,(R (R Z3179 u58 58) u64 64),Z1040,Z1040⟩,⟨Z1500,Z3620,Z1500,Z1500⟩⟩,⟨⟨Z470,(R u101 Z1933 101),Z470,Z470⟩,⟨(R u15 Z783 15),Z2373,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1182,(R (R (R Z3315 u120 120) u124 124) u127 127),Z1182,Z1182⟩,⟨Z1533,Z3719,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1541,Z3747,(R u65 Z19 65)⟩,⟨Z475,Z1957,Z475,Z475⟩,⟨Z789,(R (R (R Z2458 u44 44) u47 47) u64 64),Z789,Z789⟩,⟨(R u56 Z1195 56),Z3323,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1630 u64 64),Z3826,(R u65 Z116 65)⟩,⟨Z503,(R u57 (R u43 Z2076 43) 57),Z503,Z503⟩,⟨Z823,Z2647,Z823,Z823⟩,⟨(R (R Z1311 u28 28) u58 58),Z3437,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u100 Z180 100),(R u114 Z1758 114),Z3882,(R u100 Z180 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R u100 Z2260 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u91 Z970 91),(R u57 Z2923 57),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1426 91),Z3564,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨Z404,(R u100 Z1869 100),(R (R Z4076 u60 60) u124 124),Z404⟩,⟨Z690,Z2348,Z690,Z690⟩,⟨(R u85 Z1104 85),(R (R Z3206 u122 122) u125 125),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1512,Z3666,Z1512,Z1512⟩⟩⟩,⟨⟨⟨Z35,Z1553,Z3760,Z35⟩,⟨Z484,(R u101 Z1986 101),Z484,Z484⟩,⟨Z794,Z2481,Z794,Z794⟩,⟨(R u56 Z1202 56),Z3331,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z129 65),Z1653,Z3832,(R u65 Z129 65)⟩,⟨Z507,(R (R Z2140 u44 44) u58 58),Z507,Z507⟩,⟨(R (R Z908 u17 17) u50 50),(R u56 Z2767 56),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1326,Z3495,Z1326,Z1326⟩⟩,⟨⟨(R u100 Z185 100),(R u100 Z1798 100),Z3886,(R u100 Z185 100)⟩,⟨Z600,Z2329,Z600,Z600⟩,⟨Z1012,(R u57 Z2928 57),Z1012,Z1012⟩,⟨Z1434,Z3602,Z1434,Z1434⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1895 101),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z723,Z2361,Z723,Z723⟩,⟨(R u85 Z1108 85),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1517,Z3708,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 (R u15 Z1563 15) 63),Z3764,(R u65 Z63 65)⟩,⟨Z492,(R u56 Z2025 56),Z492,Z492⟩,⟨Z814,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z814,Z814⟩,⟨Z1222,Z3399,Z1222,Z1222⟩⟩,⟨⟨Z149,Z1658,Z3873,Z149⟩,⟨(R u43 Z521 43),(R (R Z2164 u105 105) u122 122),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u114 Z925 114),(R u114 Z2797 114),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3514,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z287,(R u100 Z1861 100),(R (R Z3937 u60 60) u124 124),Z287⟩,⟨Z616,Z2336,Z616,Z616⟩,⟨Z1036,(R u63 (R u57 Z3117 57) 63),Z1036,Z1036⟩,⟨(R u85 Z1475 85),Z3617,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z462,(R u37 Z1910 37),Z462,Z462⟩,⟨(R u15 Z778 15),Z2368,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u85 Z1156 85),Z3306,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1527,Z3715,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1606,Z3791,(R u65 Z69 65)⟩,⟨Z498,(R u100 Z2048 100),Z498,Z498⟩,⟨Z819,(R (R (R u51 Z2615 51) u55 55) u59 59),Z819,Z819⟩,⟨(R u57 Z1245 57),Z3432,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z174 100),(R u114 (R u100 Z1750 100) 114),Z3878,(R u100 Z174 100)⟩,⟨(R u91 Z546 91),(R Z2169 u122 122),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z936,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z936,Z936⟩,⟨(R u91 Z1421 91),Z3522,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨Z379,(R u100 Z1865 100),(R (R Z3958 u60 60) u124 124),Z379⟩,⟨(R (R Z670 u69 69) u79 79),Z2343,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨Z1041,(R (R Z3181 u58 58) u64 64),Z1041,Z1041⟩,⟨Z1501,Z3632,Z1501,Z1501⟩⟩,⟨⟨Z471,(R u101 Z1934 101),Z471,Z471⟩,⟨(R u15 Z784 15),Z2374,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1187,Z3317,Z1187,Z1187⟩,⟨Z1537,Z3721,Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1542,Z3756,(R u65 Z21 65)⟩,⟨Z477,Z1958,Z477,Z477⟩,⟨Z791,(R (R Z2459 u47 47) u64 64),Z791,Z791⟩,⟨Z1199,Z3325,Z1199,Z1199⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1631 u28 28) u64 64),Z3828,(R u65 Z117 65)⟩,⟨Z504,(R u57 (R u43 Z2080 43) 57),Z504,Z504⟩,⟨Z883,(R u56 (R u51 Z2654 51) 56),Z883,Z883⟩,⟨(R (R Z1312 u28 28) u58 58),Z3439,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z181,Z1765,Z3883,Z181⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z2264 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z985 u81 81) u115 115),(R u57 Z2924 57),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u91 Z1428 91),Z3568,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨Z405,(R u100 Z1870 100),(R (R Z4121 u60 60) u124 124),Z405⟩,⟨Z691,Z2353,Z691,Z691⟩,⟨(R u85 Z1105 85),(R (R Z3207 u122 122) u125 125),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1513,Z3668,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z1557 63),Z3761,(R u1 Z37 1)⟩,⟨Z486,(R u101 Z1997 101),Z486,Z486⟩,⟨Z795,Z2484,Z795,Z795⟩,⟨Z1213,Z3339,Z1213,Z1213⟩⟩,⟨⟨(R u65 Z130 65),Z1654,Z3854,(R u65 Z130 65)⟩,⟨Z512,(R (R Z2141 u44 44) u58 58),Z512,Z512⟩,⟨Z920,(R u56 Z2768 56),Z920,Z920⟩,⟨Z1331,Z3508,Z1331,Z1331⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1817 u97 97) u107 107) u115 115),Z3896,(R u100 Z186 100)⟩,⟨Z612,Z2330,Z612,Z612⟩,⟨(R Z1014 u28 28),(R u63 (R u57 Z3106 57) 63),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1437,Z3614,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z437 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u15 Z730 15),Z2362,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u85 Z1109 85),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1519,Z3710,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 (R u15 Z1569 15) 63),Z3784,(R u65 Z64 65)⟩,⟨Z495,(R u56 Z2031 56),Z495,Z495⟩,⟨Z815,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z815,Z815⟩,⟨Z1225,Z3403,Z1225,Z1225⟩⟩,⟨⟨Z152,Z1712,Z3874,Z152⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z2166 u105 105) u122 122),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u114 Z927 114),(R (R Z2803 u117 117) u120 120),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3515,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R Z296 u69 69),(R u100 Z1862 100),Z3944,(R Z296 u69 69)⟩,⟨Z617,Z2340,Z617,Z617⟩,⟨Z1037,(R u63 (R u57 Z3118 57) 63),Z1037,Z1037⟩,⟨(R u85 Z1481 85),Z3618,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z466,(R u37 Z1911 37),Z466,Z466⟩,⟨(R u15 Z780 15),Z2371,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u85 Z1157 85),(R (R (R Z3311 u120 120) u124 124) u127 127),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1529,Z3716,Z1529,Z1529⟩⟩⟩,⟨⟨⟨Z87,Z1609,Z3810,Z87⟩,⟨Z499,(R u100 Z2055 100),Z499,Z499⟩,⟨Z820,(R (R (R u51 Z2616 51) u55 55) u59 59),Z820,Z820⟩,⟨Z1288,Z3433,Z1288,Z1288⟩⟩,⟨⟨Z175,(R u114 (R u100 Z1752 100) 114),Z3879,Z175⟩,⟨Z566,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z566,Z566⟩,⟨(R u51 Z943 51),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u91 Z1422 91),Z3524,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨Z399,(R u100 Z1866 100),(R (R Z4031 u60 60) u124 124),Z399⟩,⟨Z671,Z2344,Z671,Z671⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3184 u58 58) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1503,Z3641,Z1503,Z1503⟩⟩,⟨⟨Z472,(R u101 Z1939 101),Z472,Z472⟩,⟨(R u15 Z785 15),Z2379,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u56 Z1189 56),Z3318,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1538,Z3722,Z1538,Z1538⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2611941 ok2611941)
