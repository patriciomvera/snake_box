import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (lf 57349) (lf 4058562945784431820814) (lf 62127843385361) (lf 811059)) (node (lf 13490069641) (lf 34088551759894) (lf 119311441764553) (lf 139654621692128)) (node (lf 118207768879239) (lf 106115691323553) (lf 69825364418639) (lf 3342667)) (node (lf 12148056197) (lf 468414498119122952) (lf 57731273498697) (lf 123157382692916))) (node (node (lf 10000343173) (lf 62126769446929) (lf 1728595) (lf 16712130775)) (node (lf 10134659219) (lf 1548349) (lf 123709622395033) (lf 3211529)) (node (lf 17593863929864) (lf 46734412128261) (lf 53332622835744) (lf 3309933)) (node (lf 12282290311) (lf 1695949) (lf 13429734148748914294828) (lf 117660629778496))) (node (node (lf 11208302727) (lf 3959857203) (lf 50583239802900) (lf 17114816731)) (node (lf 5704458261) (lf 499757) (lf 14832853147) (lf 3309863)) (node (lf 4093911061) (lf 1630279) (lf 59930430971973) (lf 125353990062096)) (node (lf 11812503688) (lf 15906480325) (lf 140203907735783) (lf 123159530176596))) (node (node (lf 40133852274697) (lf 29140413874196) (lf 51682885648454) (lf 69826371108926)) (node (lf 954846693886673028) (lf 11732696719070832541742) (lf 6510321741) (lf 3309887)) (node (lf 106113677861009) (lf 127007083520135) (lf 61029808136231) (lf 139648178307096)) (node (lf 12685025453) (lf 14966972615) (lf 62129722695729) (lf 139653010145376)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 123709085573321) (lf 2023651)) (node (lf 113261375774854) (lf 1107989974220161174) (lf 136904298930391) (lf 1144050660901912768)) (node (lf 819738705199775878) (lf 12953559217) (lf 123710025195735) (lf 3162451)) (node (lf 125906229502117) (lf 119310502125705) (lf 66528037642341) (lf 139650057355316))) (node (node (lf 11074183301) (lf 11879702673) (lf 6107619411) (lf 17114783927)) (node (lf 14161207443) (lf 4094124085) (lf 8265118743802991411352) (lf 3211543)) (node (lf 119307280507017) (lf 11953940565911115702276) (lf 15101272225) (lf 3285391)) (node (lf 127005338427527) (lf 1679437) (lf 131957301805228) (lf 131954281152576))) (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 121510599237781) (lf 7315628093)) (node (lf 3556941829) (lf 105565801365676) (lf 9224371956933029675162) (lf 3244331)) (node (lf 6241624085) (lf 47833655336967) (lf 468429893160960036) (lf 139647641436176)) (node (lf 1433773) (lf 1695823) (lf 140203907735727) (lf 136353669906516))) (node (node (lf 9731907719) (lf 103366241173668) (lf 119311441748167) (lf 140204578824383)) (node (lf 47830433718291) (lf 140200686117047) (lf 761941) (lf 3227973)) (node (lf 123156108083344) (lf 963883583378350214) (lf 495453140528185382) (lf 1638472)) (node (lf 15906218149) (lf 16040714383) (lf 508967238012370992) (lf 139653278580836)))) (node (node (node (lf 1089541) (lf 16040452239) (lf 132505178579145) (lf 2056403)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 136903762043033) (lf 3195139)) (node (lf 18143619768341) (lf 1613893) (lf 140202699579599) (lf 3318163)) (node (lf 1368103) (lf 7969930299079227113608) (lf 13282196222757368004680) (lf 117659958689846))) (node (node (lf 1105927) (lf 16174686381) (lf 14698586323) (lf 2039929)) (node (lf 1677893651) (lf 4362575925) (lf 6376104027) (lf 3178789)) (node (lf 972865490711134356) (lf 117111478853765) (lf 6913040483) (lf 3219847)) (node (lf 11208532105) (lf 6241755205) (lf 62129856897071) (lf 117661166649416))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 990910679573217428) (lf 7248511036)) (node (lf 99516071190675) (lf 69823350956091) (lf 6510321755) (lf 3178801)) (node (lf 6509830169) (lf 12027664488512367419398) (lf 129757741858980) (lf 109961363914776)) (node (lf 1417261) (lf 6375989319) (lf 140203773255855) (lf 126458199326806))) (node (node (lf 13490004103) (lf 103366241058964) (lf 135804653068439) (lf 17114800321)) (node (lf 47832446984211) (lf 1144019871287689390) (lf 123160135155916) (lf 3227975)) (node (lf 29140078338053) (lf 44535120453701) (lf 1108016365720846534) (lf 1867876)) (node (lf 3288719399) (lf 62127843434569) (lf 16175177905) (lf 136355548954736)))) (node (node (node (lf 2483200005) (lf 62126769446959) (lf 132505178546321) (lf 1728691)) (node (lf 5570207763) (lf 16845873339) (lf 136903762026697) (lf 3293443)) (node (lf 144128933447761928) (lf 55531042054213) (lf 53332689952801) (lf 3342691)) (node (lf 1324114368627269638) (lf 972891882211803272) (lf 7584194637) (lf 131953610063926))) (node (node (lf 2617434119) (lf 132504104607889) (lf 981902380739747986) (lf 1007707)) (node (lf 5704425491) (lf 532541) (lf 8255168603) (lf 3326245)) (node (lf 14631002258) (lf 125908377182341) (lf 1876069) (lf 105562780467216)) (node (lf 11812520100) (lf 14027432133) (lf 69826438291503) (lf 131954818023496))) (node (node (lf 40133852209159) (lf 1482805) (lf 1761367) (lf 69826438225983)) (node (lf 117108257235077) (lf 69823216705591) (lf 53332555767885) (lf 3227955)) (node (lf 35736342700049) (lf 127007486189767) (lf 1892455) (lf 125354526933016)) (node (lf 4094009381) (lf 7449731087) (lf 62129856946281) (lf 125359358771296))) (node (node (lf 110511187370117) (lf 34638307581975) (lf 9076770979996205891734) (lf 16712081633)) (node (lf 10256777044238822162438) (lf 292768064666468384) (lf 53332690001999) (lf 3195211)) (node (lf 1315106069726666756) (lf 57729259986953) (lf 1108016365720617126) (lf 2080894)) (node (lf 3154436111) (lf 62128917192781) (lf 1007715) (lf 3154436111))))) (node (node (node (node (lf 155653) (lf 11879702695) (lf 62128917192721) (lf 679987)) (node (lf 13490135177) (lf 105015642742935) (lf 136903762043093) (lf 139654621692096)) (node (lf 118209782161559) (lf 12953575601) (lf 12913153249393756520526) (lf 3178833)) (node (lf 15369412773) (lf 468418346611163144) (lf 66528037642343) (lf 125356405981236))) (node (node (lf 11074084997) (lf 11215908654132681342992) (lf 5839167571) (lf 16712130743)) (node (lf 10403094675) (lf 35738222026805) (lf 136904298930329) (lf 3227913)) (node (lf 88520954929301) (lf 55531042021381) (lf 53332488618016) (lf 3342701)) (node (lf 15503646887) (lf 1794253) (lf 132507057823949) (lf 123158187999296))) (node (node (lf 13355786375) (lf 3557187603) (lf 46734747664404) (lf 17114816699)) (node (lf 29138736029701) (lf 106115557187765) (lf 14967070931) (lf 3326247)) (node (lf 6241394709) (lf 47834058006599) (lf 59930162274341) (lf 126453501706256)) (node (lf 385069) (lf 13758931085) (lf 132507192058063) (lf 125358553464916))) (node (node (lf 9739988966106397196292) (lf 270245118056103956) (lf 51682885648406) (lf 17114816751)) (node (lf 954862087049461892) (lf 106115691405495) (lf 794717) (lf 3326271)) (node (lf 123705863905425) (lf 127008023109831) (lf 495453140528414790) (lf 1474612)) (node (lf 15906250925) (lf 16040714439) (lf 62129722499121) (lf 126459138850916)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 132505178595529) (lf 2023635)) (node (lf 114910844690577) (lf 1107986125593821334) (lf 123709622509721) (lf 136355549806784)) (node (lf 963853893275631750) (lf 12953559201) (lf 123710025162959) (lf 3227987)) (node (lf 125905692565637) (lf 119310502109321) (lf 62129454227529) (lf 105565330604086))) (node (node (lf 13221666949) (lf 16174686383) (lf 5839151123) (lf 16577781975)) (node (lf 12013756563) (lf 4094124085) (lf 9150593986187843240088) (lf 3227927)) (node (lf 119307817394313) (lf 117111747322053) (lf 15101206689) (lf 3342703)) (node (lf 127005875298439) (lf 5436448837) (lf 1957999) (lf 136352327729216))) (node (node (lf 11208417415) (lf 12282405043) (lf 119311307415701) (lf 8188166236)) (node (lf 5704425477) (lf 105565801316524) (lf 1810525) (lf 3260715)) (node (lf 1318945) (lf 56629748359175) (lf 486445941139210276) (lf 1245208)) (node (lf 1532077) (lf 5436465223) (lf 140203773452495) (lf 139652204838996))) (node (node (lf 110510650499207) (lf 103366241173652) (lf 122610110881943) (lf 9408965512754617893054)) (node (lf 30238247673863) (lf 140200686117039) (lf 761933) (lf 3293509)) (node (lf 123158188531864) (lf 1035941177416278150) (lf 131407143526599) (lf 1736788)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 508966138500743216) (lf 131956831289446)))) (node (node (node (lf 1409359877) (lf 8781505959783715618958) (lf 114912724066449) (lf 2056371)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 123709622493385) (lf 3227907)) (node (lf 13745439023113) (lf 46734412161093) (lf 1144037465621479630) (lf 3162467)) (node (lf 56628540203047) (lf 936859236700815496) (lf 1941613) (lf 123157516910646))) (node (node (lf 1543577607) (lf 12953460881) (lf 14295916691) (lf 16712122584)) (node (lf 29138736029715) (lf 4362575925) (lf 6241869907) (lf 3195173)) (node (lf 972861642219094152) (lf 125907571875973) (lf 194620404039779) (lf 83572547584016)) (node (lf 11879637129) (lf 7315497029) (lf 69826572574799) (lf 123158724870216))) (node (node (lf 1122313) (lf 12282388627) (lf 972894631594852500) (lf 2089087)) (node (lf 117108257235091) (lf 35738356211759) (lf 6241869909) (lf 3211569)) (node (lf 4362346513) (lf 12027736546106405347334) (lf 125909249589412) (lf 116558433779736)) (node (lf 3288703013) (lf 7449731143) (lf 1080995317645164718) (lf 131955757547606))) (node (node (lf 84122371432581) (lf 1499191) (lf 9076798002144061571270) (lf 17114734817)) (node (lf 47832446984199) (lf 1581121) (lf 1826911) (lf 3293511)) (node (lf 55528894341157) (lf 57729259987013) (lf 1108016365720846502) (lf 1884262)) (node (lf 4228259887) (lf 62128917192783) (lf 132507057660081) (lf 139654083887216)))) (node (node (node (lf 4630683653) (lf 62125695688721) (lf 8855446076609906966672) (lf 1126035161941164210)) (node (lf 1812127763) (lf 12819325083) (lf 119311307448473) (lf 3326211)) (node (lf 17593863946260) (lf 46734143692805) (lf 53332555735073) (lf 3228009)) (node (lf 12282355879) (lf 745549) (lf 7584194605) (lf 139650191573046))) (node (node (lf 4764917767) (lf 8855301943827497320592) (lf 1744981) (lf 1007675)) (node (lf 46732801122323) (lf 4094074925) (lf 4501428942933745877018) (lf 3162407)) (node (lf 14631256219) (lf 954875284611965060) (lf 59930162520133) (lf 109960827043856)) (node (lf 96768164659336) (lf 14832771277) (lf 13503521126143398363182) (lf 136352864600136))) (node (node (lf 13745036271621) (lf 33538661720085) (lf 52232641470535) (lf 69827176546398)) (node (lf 117110136316053) (lf 69823216672815) (lf 6510321749) (lf 3309875)) (node (lf 53328528744465) (lf 113812943986823) (lf 61029808365639) (lf 126454038577176)) (node (lf 7315234853) (lf 4058707078566841466894) (lf 62129856946257) (lf 126458870415456))) (node (node (lf 13490004101) (lf 34088551858214) (lf 9076798002144061472918) (lf 16712081601)) (node (lf 100615582834835) (lf 35738289045536) (lf 69825498701911) (lf 3244363)) (node (lf 12148121765) (lf 57729796874309) (lf 9076870067985174806694) (lf 100067638165556)) (node (lf 7449468967) (lf 53331750395921) (lf 1007699) (lf 7449468967))))) (node (node (node (node (lf 155655) (lf 12819243183) (lf 101553901283135817486237712) (lf 67076786634802)) (node (lf 7379382255801213173892) (lf 855784546461073558) (lf 119311441764505) (lf 139654621561024)) (node (lf 118209782145171) (lf 12953575585) (lf 12913288357932669026382) (lf 3244369)) (node (lf 15369281669) (lf 468418346611146760) (lf 62129454243913) (lf 131953475846196))) (node (node (lf 13221568645) (lf 11216124826914795126800) (lf 6107603027) (lf 17114783975)) (node (lf 12013707411) (lf 4362575931) (lf 136903761928345) (lf 3326217)) (node (lf 119307280507029) (lf 11953868503918762827780) (lf 15101321377) (lf 3211631)) (node (lf 15503515783) (lf 1794255) (lf 132507057823917) (lf 125357211287616))) (node (node (lf 10134610055) (lf 3959873587) (lf 50583239688212) (lf 16846119099)) (node (lf 46730922074117) (lf 106115557138605) (lf 16846151899) (lf 3162411)) (node (lf 4093911053) (lf 56630151028807) (lf 486445941139456068) (lf 131951059927056)) (node (lf 483375) (lf 15906611405) (lf 132507192058031) (lf 126458065109076))) (node (node (lf 9740205138888510980100) (lf 32988905898004) (lf 47834259308566) (lf 17114783983)) (node (lf 1237015) (lf 140200686117051) (lf 6241820749) (lf 3350935)) (node (lf 123708011454617) (lf 118211393151111) (lf 495453140528414758) (lf 1490998)) (node (lf 12684992677) (lf 13893165199) (lf 508967238281003088) (lf 131956697071716)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 114912858284177) (lf 2023603)) (node (lf 7674566190327676371080) (lf 1107989974220062870) (lf 136903762043081) (lf 3162371)) (node (lf 963870385950048390) (lf 12953460897) (lf 140202833862871) (lf 3277139)) (node (lf 125906229436549) (lf 119311039013001) (lf 66527500738633) (lf 109963377180726))) (node (node (lf 13221798021) (lf 12953460909) (lf 12470404365078758055954) (lf 16577781943)) (node (lf 7748434236364146507923) (lf 499771) (lf 9150593986187843141784) (lf 3277079)) (node (lf 720660063086346376) (lf 125907840344261) (lf 8302034753247350751392) (lf 3252619)) (node (lf 1035927981531652230) (lf 6241787981) (lf 69826572574823) (lf 139650862661696))) (node (node (lf 13355901063) (lf 12550840499) (lf 121510330671253) (lf 8188166204)) (node (lf 5704687637) (lf 1564735) (lf 53332555817045) (lf 3309867)) (node (lf 2214797329) (lf 56630687948871) (lf 130307497681061) (lf 100065759117336)) (node (lf 1532079) (lf 6376005711) (lf 140203773452463) (lf 123159664394326))) (node (node (lf 10268778631) (lf 99517749035156) (lf 119311441649815) (lf 17114800369)) (node (lf 47830433718279) (lf 140200551866551) (lf 123709890978005) (lf 3342661)) (node (lf 123158188531856) (lf 1035945575865442438) (lf 127008828350631) (lf 1753174)) (node (lf 15906218125) (lf 1712209) (lf 16175194349) (lf 136354877866086)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 132506252353737) (lf 1859795)) (node (lf 1204243) (lf 4501284810151336230938) (lf 136904298930389) (lf 3252619)) (node (lf 18143619768329) (lf 55530505183301) (lf 1843297) (lf 3228003)) (node (lf 56628540137479) (lf 972888033719779464) (lf 7584194661) (lf 125356540198966))) (node (node (lf 2617319431) (lf 16174817457) (lf 14698602707) (lf 2056315)) (node (lf 46730922074131) (lf 4362575917) (lf 8255152219) (lf 3227941)) (node (lf 972865490711134344) (lf 125908377247941) (lf 15504023779) (lf 1179664)) (node (lf 11879620745) (lf 7315628109) (lf 69826572574767) (lf 125357748158536))) (node (node (lf 13745036271623) (lf 12550824083) (lf 990909030104334484) (lf 69827243663455)) (node (lf 117110136283283) (lf 69823350956087) (lf 6241869909) (lf 3244337)) (node (lf 6509830161) (lf 12027736550504854511622) (lf 1062975421309026468) (lf 117657945423896)) (node (lf 4094042157) (lf 5302181903) (lf 1144046262788145326) (lf 136353804124246))) (node (node (lf 9731907717) (lf 34638307680295) (lf 8191327264458147414166) (lf 17114734785)) (node (lf 10256632912558071889926) (lf 35738289143856) (lf 53332690034775) (lf 3342663)) (node (lf 55528894275589) (lf 40136939708425) (lf 1071983720075411622) (lf 1966192)) (node (lf 7449485359) (lf 53331750395977) (lf 16174948529) (lf 139654620758136)))) (node (node (node (lf 4630814725) (lf 35737416605713) (lf 8855446076609906933904) (lf 17114800375)) (node (lf 3422740499) (lf 12550824091) (lf 136903762026649) (lf 3350935)) (node (lf 13745371906056) (lf 55530236715013) (lf 53332622934096) (lf 3178861)) (node (lf 11745419399) (lf 745551) (lf 7315693645) (lf 109964048269376))) (node (node (lf 4765048839) (lf 1466419) (lf 51132995510293) (lf 8523833435)) (node (lf 1677893637) (lf 4094074925) (lf 14967087323) (lf 3211559)) (node (lf 4093911067) (lf 1026932878649892996) (lf 59930162520101) (lf 117657408552976)) (node (lf 11141415048) (lf 15906513101) (lf 13503584177088541343790) (lf 139651399532616))) (node (node (lf 40133315338245) (lf 32988906012708) (lf 52232641470487) (lf 69827176546366)) (node (lf 117110136283269) (lf 11732417495893935570990) (lf 6510321749) (lf 3211583)) (node (lf 53330676293657) (lf 127008023060679) (lf 61029808365607) (lf 131951596797976)) (node (lf 7315365933) (lf 14027448519) (lf 62129856946225) (lf 131956428636256))) (node (node (lf 10268844169) (lf 34088551858198) (lf 9076798001593970114710) (lf 16711950529)) (node (lf 118207768879251) (lf 35738154827808) (lf 69825498701903) (lf 3260747)) (node (lf 11611185285) (lf 468418346611163204) (lf 62129454243941) (lf 105565196386356)) (node (lf 4228243471) (lf 62128917192777) (lf 1007667) (lf 4228243471))))) (node (node (node (node (lf 141838207991812) (lf 16040468655) (lf 101553901350691461298487312) (lf 2056439)) (node (lf 112161729912964) (lf 1107989974220161190) (lf 123709622509769) (lf 139654084690112)) (node (lf 118209782145159) (lf 106115557105825) (lf 12913288357382577635406) (lf 3293521)) (node (lf 99517413499013) (lf 110514274869385) (lf 66527500755017) (lf 136351522422836))) (node (node (lf 11074117765) (lf 12953460911) (lf 5704933395) (lf 17114783959)) (node (lf 12013723795) (lf 4362575931) (lf 9150593986187843240136) (lf 3162391)) (node (lf 119307817394327) (lf 11953940561512800755716) (lf 15101304993) (lf 3244399)) (node (lf 127005875364007) (lf 14631420108) (lf 130307497500845) (lf 126456722931776))) (node (node (lf 11208351879) (lf 3691405331) (lf 121510599237843) (lf 8255283293)) (node (lf 46732801155093) (lf 105565801365684) (lf 16846119067) (lf 3195179)) (node (lf 6241624097) (lf 56630687899719) (lf 486445941139456036) (lf 136349106503696)) (node (lf 163831125229612) (lf 15906480269) (lf 140203907735759) (lf 131955623329876))) (node (node (lf 84122371432583) (lf 103915996881045) (lf 51682885550102) (lf 17114718399)) (node (lf 30238247673875) (lf 106115691372719) (lf 6241820749) (lf 3178821)) (node (lf 105563922038928) (lf 127008023044231) (lf 468430992672604198) (lf 1572928)) (node (lf 11611185293) (lf 16040845519) (lf 508967238281003056) (lf 136354743648356)))) (node (node (node (lf 9798992004) (lf 16040583343) (lf 123709085556937) (lf 2056419)) (node (lf 7674638247921714299016) (lf 9076653868811560468630) (lf 119311441666201) (lf 3187075)) (node (lf 1253401) (lf 869299194305052832) (lf 140202699612375) (lf 3211615)) (node (lf 1026919682631049348) (lf 972891882211819716) (lf 66528037642313) (lf 116560447045686))) (node (node (lf 7231862348606289805445) (lf 11879686289) (lf 14430150867) (lf 16577650871)) (node (lf 1220629) (lf 35738221977645) (lf 9150593986187708924056) (lf 3326231)) (node (lf 7969714099905612644488) (lf 125908377215173) (lf 1859683) (lf 3187075)) (node (lf 11879637157) (lf 7315529805) (lf 62129856897103) (lf 116561655005256))) (node (node (lf 13356032135) (lf 12148170899) (lf 990910679573217476) (lf 8188035132)) (node (lf 46732801122309) (lf 35738356244535) (lf 6510321755) (lf 3326251)) (node (lf 4362346521) (lf 56630687883271) (lf 129757741859012) (lf 105563317338136)) (node (lf 12483674284) (lf 7449747535) (lf 131407143362735) (lf 125358687682646))) (node (node (lf 110511187370119) (lf 846776247694688404) (lf 122609976533143) (lf 17114800353)) (node (lf 47832447000599) (lf 140200551833775) (lf 123709890928845) (lf 3211591)) (node (lf 1351717) (lf 1646665) (lf 131407143297191) (lf 1835104)) (node (lf 1433647) (lf 53331750412361) (lf 16175194289) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 35737416622097) (lf 123709085524113) (lf 1859763)) (node (lf 1543675923) (lf 12819341499) (lf 123709622493337) (lf 3260675)) (node (lf 18143619751945) (lf 42336097181701) (lf 53332690051105) (lf 3309923)) (node (lf 1324087980348203014) (lf 972891882211819656) (lf 62129722662989) (lf 126456051843126))) (node (node (lf 4764803079) (lf 16174686353) (lf 14430134419) (lf 1040507)) (node (lf 3556941843) (lf 4362575917) (lf 6376087635) (lf 3309861)) (node (lf 972865490711117960) (lf 117111747289221) (lf 15436906723) (lf 100065222246416)) (node (lf 96768164659336) (lf 3984911095072614285324) (lf 69826438291535) (lf 126457259802696))) (node (node (lf 40133315338247) (lf 837769598330101906) (lf 990910679573102740) (lf 69827243663423)) (node (lf 99516071190661) (lf 69823350956079) (lf 761947) (lf 3326257)) (node (lf 6510092321) (lf 118211393167559) (lf 129757741613220) (lf 123155503644696)) (node (lf 7315267629) (lf 7449862223) (lf 1974385) (lf 139652339056726))) (node (node (lf 10268778629) (lf 34638307680279) (lf 9076798002144061571222) (lf 17114603713)) (node (lf 10256777027746147745798) (lf 35738289143840) (lf 69825498701915) (lf 3162443)) (node (lf 1315079681447600132) (lf 44535120453641) (lf 1108012517094375590) (lf 2031736)) (node (lf 4228243495) (lf 62127843418185) (lf 1085498367919390896) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 62126769446957) (lf 8855446076609772716176) (lf 16712130791)) (node (lf 5570224147) (lf 9224227824150620029082) (lf 136904298930377) (lf 3178761)) (node (lf 17593863946248) (lf 55531042086981) (lf 53332622934048) (lf 3244397)) (node (lf 15503581351) (lf 181425459019852) (lf 7315693613) (lf 116561118134336))) (node (node (lf 10134560903) (lf 3691421747) (lf 50583239802948) (lf 8523833403)) (node (lf 3556974613) (lf 499765) (lf 16846135515) (lf 3227943)) (node (lf 6241345557) (lf 1026937276964839556) (lf 55531981545509) (lf 123154966773776)) (node (lf 11812520072) (lf 14832738501) (lf 13503584176538181550126) (lf 117661971955796))) (node (node (lf 40133852209157) (lf 32988906012692) (lf 52232641372183) (lf 69827176415294)) (node (lf 810731505810817156) (lf 11732696719620923932718) (lf 6510321741) (lf 3277119)) (node (lf 53330676293649) (lf 118210990497927) (lf 56631493189671) (lf 136349643374616)) (node (lf 11879686309) (lf 16040730831) (lf 62129722695761) (lf 136354475212896))) (node (node (lf 110511187435657) (lf 30239925518358) (lf 123709622509781) (lf 16175079617)) (node (lf 100615582834823) (lf 12953575613) (lf 69825364451415) (lf 3293515)) (node (lf 15369347237) (lf 360328107062231048) (lf 66527500755045) (lf 109963242962996)) (node (lf 7449600047) (lf 53331750363153) (lf 811091) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e623fbc34708c1 0xa323fcc7970b06 0xa22142c2850c1a 0x18dc32f428d8496) (w 0x1ff621184628ff7 0x1ffe32585fb087d 0x165418c858b0a95 0xb9417581ce9003)) (q (w 0xbae2fd865e85cb 0x8fc401c0c704bd 0x189c2888472900b 0x20263588178900f) (w 0x202e003868d0d1e 0x1834406c6170ae5 0x2046077811a901f 0x9f2409c5ad0cb9))) (q (q (w 0x180c23148158bfa 0x206611f827c902f 0x11da40dc4230881 0x35c007481d8c4e) (w 0x182c23d481f81a2 0x142c1ab847588ea 0x2086198845288f7 0x2fc12f482381ba)) (q (w 0x209e2988562904b 0x20a624e84a50f5d 0x20a43dd849b0f91 0x1d4424c87529053) (w 0x1eca414c8290ebe 0x1eea415c4a50946 0x1f7e41587df0942 0x1d7c3a8849f0ead)))) (q (q (q (w 0x36c22847df8fbe 0x20b639886f89057 0x4d4417c1650edd 0x5943b348318f46) (w 0x20c609a88311067 0x152241ac5ff08c1 0xd742bb48378bfe 0x20ee1ae84789073)) (q (w 0x196a41ec6370cb5 0x2106230883f8bf6 0x110a421c32b089d 0x12843b748458846) (w 0x18dc32e48478ed2 0x212e16a865e9093 0x15fc3ec484d8c6e 0x21460bd81ce909f))) (q (q (w 0x73a354c6a901ed 0x8fc1304853845a 0x7f40fc827a90ab 0x7f6195845683f3) (w 0x1f2242bc6230c65 0x1bfa3c3c78701b6 0x71c1cf86cd0e22 0x17262e481ce90b3)) (q (w 0x9aa42dc1a10515 0x3a42ec0d5049e 0xf64420485f81aa 0xd7c00743d587aa) (w 0x71c34e86ce87b3 0x210621784508d9f 0xba4430c6290511 0x2196300854890c7))))) (q (q (q (q (w 0x1982355c72d0d55 0x92c13548678b5a 0xe541dc839690d3 0x1abe34e86ae90d7) (w 0x1d62436c1df039d 0x3a437c75d0b12 0x18b42bc487184a6 0x66c14248738346)) (q (w 0x21de17681ce90eb 0x197a43cc2350381 0x1864145487b8c7a 0x18a4145487d8c16) (w 0x2206301844290ff 0xe9a366c6cd038d 0x5ec0e04883877e 0x3f40074885845a))) (q (q (w 0x89c0df48878202 0x93408681cf0096 0x1db2444c885014e 0x3ec007488b910e) (w 0x1482447c0ff111b 0x8d40df489189f6 0x2256447879a9127 0x225e27182bf0c9d)) (q (w 0x194242fc0dd10bd 0x19b43eb48998b2a 0x194431b85950fa6 0x14c1cc489b8c9e) (w 0x1fc09a489d87da 0x228631b864e913f 0x228e3cf86710f95 0x154a452c3c10b51)))) (q (q (q (w 0x191430d48a7865e 0x22a624c86328c8b 0x22ae1cf882d0e49 0x17f442548ad8b76) (w 0x22c630f8632915f 0x16a2459c72d0d25 0x22d62a7855303d2 0x7a60f181e90381)) (q (w 0x22cc37d48b78b52 0x9b2459c39f000e 0x8fc12e48b990a2 0x22f639686fa9177) (w 0x9b245fc5f90a8d 0x13ec23048c18496 0x231603a81c09187 0xbea463c24d039d))) (q (q (w 0x180413d48c985aa 0x233611f827a9197 0x1a6a044c20b0111 0x93c056420b8d3a) (w 0x78c2f888a48d37 0x60c2a881c10aa6 0x229605784448d3b 0x93430d829904d1)) (q (w 0x233e0e08231039e 0x10fc468c5ff0a89 0x2356128861a91a7 0x235e21f83110a9d) (w 0x118246cc251039d 0x18dc32548db8846 0x237e16a88cc91bb 0x23863d283190f39)))))) (q (q (q (q (q (w 0x1e62471c15d0a3d 0x148a472c7950b2a 0x190c0e748e787fa 0x23ae077846691d3) (w 0x166c32648ed89f6 0x23c62ee864c91df 0x148a479c319087d 0x164c32548f587da)) (q (w 0x193a47cc55111ef 0x1b240e348fb8566 0x1c34986950d93 0x1a54349800691fb) (w 0x192c2fd84408d27 0x148a47fc4db0d2b 0x240e0ad89018806 0x241613086030881))) (q (q (w 0x1ee2483c2a10c9d 0x1912484c7b50b2a 0xc643c14645886a 0x1b3c395490b8efe) (w 0x1c943988690921b 0x3ac27e85bb000e 0x243e140884b0cba 0x24463ca83190f19)) (q (w 0xbea489c3b30c95 0x314487865d03ea 0x57426d86370882 0x180c14080e70bae) (w 0xbcc343819104f6 0x2442487c5150ca6 0x68c3bd49158346 0x243c48a85530306)))) (q (q (q (w 0x136c47d83110ab2 0x2364144490f8c6e 0x60c3bd4915834e 0x18cc2a9846d122a) (w 0x15b430f854f0b4a 0x11b431949158622 0x24544858911051a 0x23ec48782cd05aa)) (q (w 0xd7431b856d0c3e 0x194c179868709b6 0x92c134490f8a2a 0x9ec301843e922b) (w 0x6440d1877b05aa 0x18dc26d88fb121e 0x6bc0d988ce921f 0x233e127800e8367))) (q (q (w 0x136c0d988f50bed 0x18cc234815d033e 0x15b42b7861f121e 0x145432982f30d0e) (w 0x23d60cf81ce8367 0x18dc3a588f70365 0x19ec3c241b389b6 0x1e0e3c1877d0b2a)) (q (w 0x136c31b88f70a9d 0x1d8c063844491ef 0x23de47b831109b6 0x1ee4487c5950c95) (w 0x1dc248bc6370f6a 0x111448b89198632 0x245e26d80c70cf6 0x31c48b88e10889))))) (q (q (q (q (w 0x1e0c32548e189b6 0x18dc2b688f711c2 0x6cc3a584db06ba 0x1e0e0c489148367) (w 0x94470c3c10675 0x1a742a8855311ef 0x10ec2b689178306 0x97a0d9c1b306ba)) (q (w 0xacc063891b8bfa 0x8fc12f48fb91f6 0x111248fc2b3123b 0x186a490c5530622) (w 0x73c21b864304aa 0x24840c2817f001e 0x248e02785150d0e 0x23ec491866d0f59))) (q (q (w 0x1e12491c4db018e 0x1e240ae866d11ce 0x136c491877f0efa 0x24840b789048efb) (w 0x1df43388789018e 0x187c0d98917033e 0xd7421d874b0ada 0xc6422241b389b6)) (q (w 0x1dfe1fe837c8efb 0x5743c4c4db11cd 0x248e2fc85449243 0xe7a492c67b0ecd) (w 0xb0c0e746fb8df6 0x111448c8768924f 0x3040d984db06ba 0x60446741b38e96)))) (q (q (q (w 0x22e248cc27104d6 0x1d2214cc6130532 0x17ec32748b987fe 0x1d9a495c43f1253) (w 0x574473492d82ba 0x22de01288b6925f 0x982498c1e504d5 0x8540e04933818e)) (q (w 0x2ac12b493580a6 0xff4201873a8157 0x24de2fe865e84af 0x1a36347868d000d) (w 0x1102347c16f0381 0x3bc232493989ba 0x24f6054861a9277 0x147a49fc4dd0a3d))) (q (q (w 0x13ec46d494182a2 0x251607284669287 0x19424a3c637121d 0xb3414649498572) (w 0x304220494b81ca 0x1d9a4a6c42309b6 0x25343b6494f8ce2 0x2546279851e929b)) (q (w 0x6ce3a581b31299 0x1f3c2c985fb11ad 0x226e44d86510c9e 0x46a46bc251053d) (w 0xb44486494d815e 0x196c32f81ff0b76 0x255602f812092a7 0x255e1ae84990f7d))))))) (q (q (q (q (q (q (w 0xbaa4acc23f04fd 0x13ec46184671296 0x256e029811e9297 0x257605784cb08a1) (w 0x93c22a8025001d 0x78413681c10c32 0x257e42f891902f6 0x6044b0c433001d)) (q (w 0x231c42f826d0c36 0xe841d284f112be 0xa64241849906d2 0x187c0cf89190c66) (w 0x1454027885f0ada 0x1194301827e918f 0x258e19c855292bf 0x257a4b2c60308c9))) (q (q (w 0x239c3d7496781de 0x19b43e3896712ae 0x1e3c31988a10f96 0xd0427182b90346) (w 0x6cc46381910c3e 0x252a4b4c74b02ba 0x25a4451861f0682 0x192a4a5c1b3118e)) (q (w 0x245c3e1859509c6 0x228c31b856d12ae 0x19ec3e3861f0c66 0x6cc46389690f3e) (w 0x252c475878e922f 0x25a4451891709f6 0x6cc3a58341118e 0x231e06181208367)))) (q (q (q (w 0x187c475c4830c65 0x252e2fe864e922f 0xafc12f495784be 0x1d2c4b5c0bf12d3) (w 0x25aa4b6c765047e 0x8f4144496f847e 0x10cc129861a92e3 0x25d627d851e92e7)) (q (w 0x6cc0d1896d0ec5 0x25b626e881a8367 0x1cc0464977819a 0x25ee24e863292f3) (w 0x187c4bec4910c65 0x18ca4c0c1b312ff 0x33412f4983894a 0xd044618778930b))) (q (q (w 0x1de24c3c76d0846 0x25f43b649899142 0x263648685ba9317 0xd0430f89431315) (w 0x25ec3b5498b8366 0x26460d9861f131f 0x10bc23b498b9316 0x166c15e864c9327)) (q (w 0x262e4c58778932b 0x20b61cf882d0e1d 0xacc44d45078a0e 0x3a44dc4db0f42) (w 0x20c09b499780ee 0x266e07284649333 0x262c33889771135 0x88439b456d8ada))))) (q (q (q (q (w 0x15b62b689909137 0x1dc24c5c5fb08c1 0xff428e499d8b2a 0x187c4be856c933f) (w 0x1de22b6c7630366 0x268e46d89a189f6 0x261a493c2c5124d 0x79416449879302)) (q (w 0x7041278996934b 0x253c4c349a784da 0x6cc30f897b0ed6 0x26a627188e6930f) (w 0x268c3b649ab82ae 0x7844d349a38cda 0x19ac14b81cf03ca 0x67c14c89a30d0e))) (q (q (w 0x261c17989191322 0x18cc252836907c2 0x187c4c0856d103e 0x14542b7804f0682) (w 0x72c16541b38366 0x55428f41e5858e 0x128c31942c789c6 0x15b615982fc8597)) (q (w 0xbf248cc42f08a5 0x1dba4c0c2b9029e 0x26463bc89878cde 0x13a440d49a38366) (w 0x158a4d6c0cd134f 0x26c623289af8bfe 0xe0a4d9c0c1134d 0x16b432d49b58802)))) (q (q (q (w 0x26e62748440936f 0x26ee0e481cb05e1 0x26f600580090215 0x11ca4dfc5cd039d) (w 0x142423949c18a16 0x10dc23c49c3886a 0x3a4e2c62f020a 0x14c42b249c7820a)) (q (w 0x272e24f86329393 0x18dc4e6c4e90c9d 0x134027828a939f 0x274e0b7827093a3) (w 0x21624eac3e30ba9 0x159a4ebc5b70b72 0x14d42b949d98bfe 0x2776020813493b7))) (q (q (w 0x35c09b802304d9 0x27862fc856293bf 0x15ea4f1c5950c99 0x16542a549e58682) (w 0x4c24f4c31913cf 0x26924f5c1350042 0x2696136826b052e 0x119a4f6c9d908c9)) (q (w 0xba414349ef868e 0x11fc4c949f18c52 0x84011827093e7 0x27de05789d293eb) (w 0x21b24fcc34708c9 0x10c2bb486d840a 0x27f606d845293f7 0xe124ffc61704d1)))))) (q (q (q (q (q (w 0x185c1364a018802 0x281621789fc9407 0x11d2105c20b000d 0x143423a4a078a12) (w 0x282e0d5828a9413 0x21da178c29705e1 0x73416442ef85de 0x21de2748650839b)) (q (w 0xa1a506c18d04d9 0x8241454a0f841a 0xbc4104c24b051a 0x24c413642f1851a) (w 0x2846286881c9263 0x284e00580090219 0x28560c882cd0509 0x4da4e9c2a113a5))) (q (q (w 0x10042f545278a4e 0x2866177828c942f 0xd1c50dc5310acd 0x92c178826a943b) (w 0x28663148a1885e3 0x287e17486290519 0x382510c415072d 0xa1a511c00d0012)) (q (w 0x14d42b84a258096 0x28a61b08a20944f 0x22f61cf88bd0dd1 0x16542cc8a2b864e) (w 0x92c127810c945b 0x11e0238088945f 0xa32044c48708f5 0xa74055447b8c46)))) (q (q (q (w 0xa7631088ea8157 0x9aa475c4851409 0x187c4e54a058c1a 0x28762c08a1c9463) (w 0x1a1eac50107a9 0x1a4400346998d32 0x1e34b80068d23 0x71a34bc6c5038d)) (q (w 0x1b2c0e346c58d8e 0x1b1e36c8248838f 0xe7a124c6db0491 0x1be41cf46cb8dee) (w 0x1b6e37e839e8db3 0xe7a37bc6ff073d 0x1c2c216439f8e02 0x1bf6386842c8df3))) (q (q (w 0x14ca216c7090859 0x1c6429946ff8e2a 0x1c2638b85328e03 0x1a9a299c7130a65) (w 0x1cbc35d46a78e5e 0x1a5e39786968d77 0x10b2365c72f0d95 0x1cbc299442d8e5e)) (q (w 0x1ace39886b28a67 0x1b12348c7310d21 0x1cc436c46c58e62 0x1a8e39686a28db3) (w 0x1afa35ac72d0d69 0x1cb437446bf8e5a 0x1bc639686f08dd3 0x1b1a385c72d0e35))))) (q (q (q (q (w 0x1cb437c46c78e5a 0x1bfe39686fe8df3 0x71a003c729000d 0x1ca436d41c78e52) (w 0x1bae38886ea8db7 0x1c1a379c7110de5 0x1c4434c47078e22 0x1bde38886f68d33)) (q (w 0x1ae2371c6e50dc5 0x1b9436146b98dca 0x1a9637286a48d87 0x222236bc6e50dad) (w 0x164c2aa46e58496 0x132c30a870d8ca2 0x3a388c45708a6 0x90447e47138662))) (q (q (w 0xcbc1cc47158486 0x18b42bb4717882a 0xa1a38dc1a30e33 0x16941644729934a) (w 0x9c41368551049a 0x8ea396c1831406 0xb24135472f840a 0x1cc630986431262)) (q (w 0x22260c1824f04d9 0x285a519c2ef10c1 0x1a4a51ac2210b2a 0x118c233842b0692) (w 0x1fa418c87bc946f 0x28ee11082fa9473 0x9b251ec0ff001d 0x29061258a3f8302)))) (q (q (q (w 0x290e3f485890fe5 0x29163b8858d0ed1 0x291e2c4858f0f69 0x29262bf85890fd5) (w 0x21b2525c1a1001d 0x6fc0de828705da 0x68c31485c1101e 0x285e2c78a1685db)) (q (w 0x1972526c1a30ae5 0xa41344a4f8b56 0xc96373832494a3 0x294e2a385f90c95) (w 0x295621384251165 0xe1252bc0c10889 0x137452b4a5987fa 0x9c40b7854894b7))) (q (q (w 0x111421f80af0bfe 0x2206440825e94bb 0xc3a52fc0e70d25 0x13dc43d4a61859a) (w 0xfcc1fc839e90f7 0x298e2cb85e487e7 0x3e4532c0070d59 0x29a6123827c94cf)) (q (w 0x13dc28f4a6b81ce 0x1de2537c4cd14db 0x9f2538c76505d2 0x14ec3024a738c06) (w 0x13462688a6c8a77 0x201a536c35b0721 0x2c434c480786ae 0x14c42d6856294eb)))))))) (q (q (q (q (q (q (q (w 0x29e62fe827a94ef 0x148a53dc5930bc9 0x3ac52f4a7d87f2 0x29fe26d852294bf) (w 0x1a02540c63713c5 0x294a541c30f05d2 0x1b7a542c59509b6 0xa4416fc2df038e)) (q (w 0x2a260578450950f 0xab4545c63b0c9d 0x2a3e313866a951b 0x19724e3c107138d) (w 0x29e4548c1f303ea 0x1c0a53cc1f303e2 0x2a4e20287038d96 0x2a56315835d08e5))) (q (q (w 0x2a5e217848108ed 0xa0236bc6d7073d 0x194254cc1f303e2 0xc7c4694a9b83aa) (w 0xa9c5454a9d8b3a 0x2a8601d8566953f 0x2a8e0fa81f11391 0x2952552c5310a8d)) (q (w 0x2a9e2208445063e 0x2a82554c3d70ac5 0x1a4c36a4aa18072 0x2ab629885449557) (w 0x1c8a557c3ef0df5 0x18fc32f4ab18d9e 0xd742b84ab385a2 0x2ade2988aa0956b)))) (q (q (q (w 0x196a55cc42f08a9 0x2aee27e8521079e 0x2af62cf81d50c99 0x181255fc2d105ed) (w 0x193229ec6470a7a 0xb40074ac19246 0x167c45f8abc9587 0x2a6e0eb8a9a957b)) (q (w 0x2b1621784811075 0x1012563c62f0519 0x18fc32e47058e0a 0x114c1df84f09593) (w 0xeac1d787fe9597 0x1bdc39085a0959b 0x2b462e08572959f 0xbea55fc2a7157d))) (q (q (w 0x69c2b94ad385ae 0x1b7c1704ad58b8a 0x2b5e15088a085c3 0x11e256cc60f0cd5) (w 0x2b6e317835f020e 0x9f256ec425087d 0xc741c048af915e 0x2b862ce864a95bf)) (q (w 0x2a56240842f1529 0xe5a571c34108e9 0xefc19e4ae586ba 0x354573c45108a6) (w 0xf3428f4ae98016 0x1144441845295d7 0x2bb615c864e9107 0x13dc37b4aef89c6))))) (q (q (q (q (w 0x13dc37d4af189fa 0x120c2284af389fa 0x16542f54af5885e 0xfee1fd852295ef) (w 0x9b257cc4e30a3d 0xa844954afb8c26 0x16544694afd94ba 0xd5c1d348d389b6)) (q (w 0x2c06217882295ff 0xe52581c2b705f9 0x22ba435c86b067e 0x10641cb48af85aa) (w 0x941c7406b80d6 0x3542294b05872e 0x2946528826a960f 0x11d2584c5ad0ee5))) (q (q (w 0x3a585c35f020e 0xf7c2ea4b0d886e 0x2c4602c811e961f 0x2aa2589caa305f5) (w 0x16742a24aa9868a 0xf41a84b15862a 0xc9c3758720962f 0x77400d8b198b42)) (q (w 0xc7c3ff4b1b8882 0x2bac2914b1d8b3a 0x2c7e02981ba95d7 0x2c86169819304f5) (w 0x297c591c19504fd 0x2c9636686c90d32 0x2c9e1e783cb0ac5 0x1a60348075001d)))) (q (q (q (w 0xbf203ac7250b79 0x66c1434b29843a 0x2cb62c986509657 0x5da597c50f08e5) (w 0x3142224b3183b6 0x16ac2b24b338646 0x193c31a85f90cd6 0x15c44d18572966b)) (q (w 0x19324d1c61d0ca6 0x13b41d34b378566 0xda259dc4ef1673 0x11be02683e108de) (w 0x2cf600386ad01e9 0x244049801f010d 0x24e0ab893e803f 0x20f259fc2d505ed))) (q (q (w 0x16542f34b418b5a 0x1e406b81369687 0x2bf618c8afc968b 0x2b02505c62d1415) (w 0x10c1b54b478b2a 0x2d2623b84790a16 0x22624fdc04113f5 0x40c23b4b4b8566)) (q (w 0x2d3e1fe8520969b 0x2d46081887d08f1 0xdaa5a9c06f001d 0x11e423b8b5587c2) (w 0x16bc1a2856296af 0x4c401f813696b3 0x2d76501855296b7 0x2d7e34686e7064d)))))) (q (q (q (q (q (w 0xa140c889d90fed 0x1fec4f782cd01ca 0x15424ecc3470b0e 0x15ca5b0c5a50312) (w 0x15420d9c5710366 0x163457e4b638a6a 0x2d9621187f695fb 0x283a5b3c5350a9d)) (q (w 0x10bc23c4a0f841e 0x188c512847a96d3 0xc6452b447b8496 0x187c29a81b2944b) (w 0x3a4076820a8367 0x1bec1cf8a3714af 0xf561ea83da96d7 0x1bea1edc5b30686))) (q (q (w 0x10bc2274b6d8d6a 0x2dc6246863296df 0x113a5b9c3190a91 0x28025bac493065e) (w 0x1844da4b7780c2 0x14c42be8546936b 0x133c27a851e96f3 0xadc54d82fc96f7)) (q (w 0x12c425b84409537 0x2dfe29a861a96fb 0x2e06227802b08a1 0x2b0a5c1c1510a45) (w 0x2b0e138826b049e 0x2e160a880bf0235 0x19725c3c15d0235 0xae445048f191e2)))) (q (q (q (w 0x20aa5c5c4e91713 0x60c1384b8d892e 0x2e463158478971f 0x20ea5c9c0830265) (w 0xcbc229483b8c56 0x2e5e35a8178972b 0x11e25ccc535114d 0x11da5cdc47707c2)) (q (w 0x114a5cec6210906 0x11421dfc451077e 0x8540dd4acb9596 0x14445ce4b9f82de) (w 0x2e8e15982f69743 0x11da5d2c4ef08ad 0x11d25d3c473009a 0x120c5d34ba986ca))) (q (q (w 0x11e25d5c621085e 0x18408f4bad8096 0x2ec627d884c975f 0x97c0b780af0e21) (w 0x1b40df471184ba 0x2ed6158825e9767 0xbda5dbc1a50ae5 0x8fc4b44bb9829e)) (q (w 0x2eee2d6884892d3 0x34412784370159 0x54c17e40ad81fa 0x2ea60808ba8977b) (w 0x2e520f6c1ed0b51 0x14d42a94bbf8866 0x2f0e16a82f49783 0x23ba5e2c083072d))))) (q (q (q (q (w 0xb5413e48ef856e 0x2f26077823f178f 0x2e9a5e5c1eb0b51 0x18845b84bcd886a) (w 0x2f3e21b883a96e3 0x6e2412c23f1049 0x5bc2ab4bd18322 0x2f561ac839697a7)) (q (w 0x11ca5ebc15705ed 0xe9425e8bd986d6 0x10fa5edc3bf09e2 0x17cc0e04bdd89b6) (w 0x36c242884097bf 0x2dbe1978b6e9083 0x13cc5f0c43508ed 0x2f9620a839897c7))) (q (q (w 0x2efa5f3c1a30379 0x18bc1474be981a6 0x2fb60fd85bc97d7 0xa125f7c1910acd) (w 0x20c1cc4bf185d2 0x2fd60d1828a97e7 0x2d425fbc0db04d9 0x2d4631780410086)) (q (w 0x25ea5fcc3a30a25 0x18bc4c94bfb8c46 0x2ff611e825e9327 0x2ffe0c180d104d9) (w 0x2302600c0830269 0x112c2a94c038306 0x301640b827e8897 0x11d423b83671619)))) (q (q (q (w 0x25c47e4b0d8c56 0x9ec590827f059e 0x302610385d4980f 0x302e0c1824d04d1) (w 0xa1a429c22710a5 0x187c4c14c0d8c5a 0x30462118464981f 0xe641f1804306d9)) (q (w 0x18942b84c13871e 0xed4258839e982b 0x2b163158ac4982f 0x15e246ac62d11a9) (w 0x216260cc5c10c4a 0x65a60dc2d905b6 0x30762b1856703f6 0x151260fc5350e35))) (q (q (w 0xec41be4c218b2a 0x308e2cc83f70c96 0x30961c181150a41 0x1d2a5acc58516b1) (w 0x33c1054c2782ba 0x136c4954c298176 0x10cc06a869a9857 0x102420783a68d37)) (q (w 0x161c2c787ea8813 0x3bc40b827c881f 0x641058c16902f 0x974327825f0c9a) (w 0x1c5638a825e982f 0x2cbe3138435165d 0x193a616c637112d 0x13bc4214c2f857a))))))) (q (q (q (q (q (q (w 0x2e5e5cb86c89863 0x174a619c1db0ca1 0x972108c21107d2 0x1192619c2bd1866) (w 0x30d6079827f007a 0x27f2595c2e71655 0x132c4504c37893a 0x28fe06e8a3e9873)) (q (w 0x2c0242dc10710b5 0xae417b4b018902 0x840de4c3b829e 0x16545294c3d8302) (w 0x21d61738874987f 0x276a620c49b1045 0x20fc23141a7834e 0x276e30c826c907f))) (q (q (w 0x310e21784811729 0x15ae30d856b08f9 0xdf255ac5351569 0x5ec0dc4c458766) (w 0x25ec3068bf6988f 0x18dc27d865a9893 0x313627185229897 0x302a627c3ff0a45)) (q (w 0x5340904c0b8586 0x15cc1f1836898a3 0x31562d585e498a7 0x1c6a62bc32f08a9) (w 0x5f40e04c5998a6 0x31761de854e98b7 0xa1a4d1c5c11345 0x12844cc4c5f84a2)))) (q (q (q (w 0x4b404184a69333 0x136453e44a78262 0x4be041812e94fb 0x69a630c63d0c09) (w 0x1dc09b41a78c5a 0x2f3e07e8bce98c7 0x2e720f6c3c703d9 0x12045b743c7885e)) (q (w 0x2e7624d8be896df 0x1c5a5e7c48f179d 0x15fc50d47178926 0x2ade2bf8ab69437) (w 0x216a5d0c42f1741 0x15f453b485b8c5e 0x28d62c58a3494ef 0x2c72552c57f1549))) (q (q (w 0xeb45704b1d89ca 0x2fa62c48c2095c3 0x2c0a55ec1d31579 0x14041ed4b03843e) (w 0x15ae315856a87b7 0x107620f83a10839 0x107e2ba86090af1 0x2ba22bac24f17fd)) (q (w 0x139454e45798866 0x2b362728acc953b 0x21aa1edc3f107b5 0x3a574c3950056) (w 0x13641cf4bff80e2 0x2f453a44d9899a 0x82c380860494eb 0xd241a380f104ee))))) (q (q (q (q (w 0xc6c23084630ff6 0x108c21f84230632 0x31960ba82609843 0x1c82633c42311e5) (w 0x3a423247078e0e 0x31a61a387218856 0x7d40f988cb0ac9 0x31ae036800e9197)) (q (w 0x14c4636c3470ac5 0x31c6077811c98df 0x118a639c5ff0881 0x6840de4c7581d2) (w 0x240714c7780da 0xd3445940e3801a 0x1b64387850498f3 0xc542cb854498f7))) (q (q (w 0x134c21f4c7d8bfe 0x31fe1058b5f073e 0x91e078824704fd 0x32062728913087d) (w 0xd0c46d83cd0705 0x3f4068813091b7 0x125c0b281369907 0x249c0cf8bda990b)) (q (w 0x4cc1838a13036e 0x1dc00481371702 0x604138824b0c1a 0x28fc30c8c4101b6) (w 0x31061a3837c97b7 0x9c403b83070381 0x148a643c0db0302 0x322627183ff02aa)))) (q (q (q (w 0x284a106c20d036d 0x321c0968a3f0496 0x36c03b8bdb090a 0x3c02581bc947f) (w 0x11525edc26d049e 0x26843b64c87867a 0x322e27186509343 0x1dc43ba84e3187d)) (q (w 0x1f942c687b8987f 0x1ddc61f8a47948e 0x138c33a8988987f 0x2f6c0b78c3f0542) (w 0x127424d8a3f01b6 0x214c0db4bdb8252 0x15d40c1800f0096 0xb0c51f812917b6))) (q (q (w 0x6dc0ce892697b7 0x3c036812d060e 0x28fc06d85750306 0x6745d9457597b6) (w 0x28fc4298927001e 0x13046434c3f8586 0x10cc34d813b0746 0x126c51f80db187e)) (q (w 0xe8e2ba8bdb0586 0x15d633286630c35 0x93c331cbb3001d 0x199611380db04d6) (w 0x9ac127819d001d 0xe8c51f866501b6 0x5ec135824d039e 0x1dbc06d83a304e2)))))) (q (q (q (q (q (w 0x19960ce81b68747 0x198a34dc8bf13c5 0x6d409b4663947e 0x20c2bc4307860e) (w 0xc1c0c181bf0cc6 0x73a183c0db0746 0x3c03688530cca 0x9b416282c3049e)) (q (w 0x198e51f80db04e2 0x198c0d8830b026d 0x28ba332c3a301b6 0x19941358ac311d6) (w 0x36c0d881330096 0x1b920d8c6630746 0x3c03681330202 0x28fc135824f0746))) (q (q (w 0x198c0d8830701b6 0xc1e0aa87348363 0xe8e20183ff0f71 0x1104222831b14a9) (w 0x14721ffc6490b32 0x17a2259c4b3096e 0x27c2331c1f103f6 0x12dc37e46658346)) (q (w 0x1b960ac8b28896f 0x9f413d803901ed 0x354444857881ef 0xfc02184748dfb) (w 0x18ac1ae89c2917f 0x18f427f865a9387 0x28fe40a865c945f 0x2b0e27f850110b1)))) (q (q (q (w 0x200a594c58d06f9 0x185422a48038482 0x14841d6851e9767 0x1d7c24287d497b7) (w 0x120c24e8754987f 0x1b040cc4c3f987e 0x12f42894c878d32 0x1f3c5cc87d0991b)) (q (w 0x87442c4c8f8f62 0x32462908bdb1526 0x2932649c80f0515 0x20c0e04a4d8a6a) (w 0x194346869e992b 0x326603e8134992f 0x326e36486bf032d 0x17a264ec48d10ad))) (q (q (w 0x1b409a4c9f87fa 0x328e447800f1943 0x1fba5b9c53116e5 0x2be2652c61d0c3e) (w 0x27d44674ca782ae 0xff451548cf84d2 0x64c16d88cc9953 0x18bc08284769957)) (q (w 0x1ec0074cad886e 0x6fc01181b8995f 0x182c08182888047 0x40c4c94cb18c32) (w 0x97c00c880a9327 0x62c2ab480b84ba 0x196c1e685e48317 0xd0c2304cb38b66))))) (q (q (q (q (w 0xd9c2bb4cb58a02 0x1bea65bc62b034a 0x16ea65cc4f909ea 0x66c46c4cbb83ea) (w 0x32fe1428a33197b 0x330627480cd12ad 0x2612661c2ef0cd5 0xc4c45949858562)) (q (w 0x2fd63168bf4998b 0xcc406c849b08ad 0x3326077827c998f 0x18b45264ccb847e) (w 0x333e4d087fa999b 0x2152668c04306d1 0x1bc41a94cd3815e 0x40c1454cd58df6))) (q (q (w 0x18dc27d8c2099af 0x4d405081369843 0x2eac2178bd899b3 0x2b8c2b44cdb8c42) (w 0x33762cd885895c7 0x321266fc6590501 0x36409b4ce181b2 0x33961a0841e99c7)) (q (w 0x2512673c0ef1809 0x24ea4a2c28f0682 0x1812674c27f0c06 0x3c42314ceb8856) (w 0x277602589dc99db 0x33be07e80d30265 0x3a678c1030269 0x22ba051c02b0146)))) (q (q (q (w 0x22ca457c4fb01de 0x24dc13d4cf3879a 0x3bc539893a99eb 0x21f643e847699ef) (w 0x151a67cc24b050d 0x1fda67dc1d903ba 0x136c47d4cfd85d6 0x1aa634886a899ff)) (q (w 0x340616680e5051d 0x27b61a780f313d9 0x1b22681c15d05f5 0x192a682c1770d6a) (w 0x9a2683c63909a6 0x13c5d64d098c1a 0x342e027836a975b 0x972686c1af0aad))) (q (q (w 0x16c442c4d0f82de 0x344e31b864c9a23 0x119a68ac3191089 0xff41a38585184a) (w 0x345e16a8bba984b 0x346660e86990d81 0xff468dc4fb0a39 0x347e06388809a3b)) (q (w 0x110a690c0670269 0x39c08d4d238632 0x349e26d8afc9a4b 0x18124ecc4fb13b1) (w 0x2cc42a24d29813e 0x90412e4b318a92 0x34b62db865a9a57 0xc644404d2f89fa))))))))) (q (q (q (q (q (q (q (q (w 0x13fc4594d31818e 0x34d62698adc9a67 0x13fc2304d378632 0x299a69cc3470852) (w 0x1c0c2034d3b8486 0xe141d88522880f 0x164555470387ea 0x1b3a555c22500be)) (q (w 0x121c2964d3d83f6 0x18e4258864a9a7f 0x1ff4088881a9a83 0x148426783f29a87) (w 0xaac3264d458a3e 0x75442c4d478c76 0x352e02683689a93 0x17926a6c21f05e9))) (q (q (w 0x2e8a6a7c5e903ae 0xd46744d5182ba 0x1af26a9c0ef006e 0xb3417b4d558d8a) (w 0x356637280649aaf 0x166432583ad0bc9 0x35566aa81989ab7 0x357616b82d10d99)) (q (w 0x115a6afc4231901 0xf4c1cf4d61804a 0xe1e1c385569ac7 0x15926b2c1910501) (w 0x16b44db8d678bf2 0xfee26f83fa9ad3 0x1a4a6b5c1ff0bd1 0x6544f64d6d81e6)))) (q (q (q (w 0x7dc0ff856493db 0x35c606c81329adf 0x2e4a07bca6501ed 0xfb41c84a65891e) (w 0x35d60ee85ea9ae7 0x20da600c48f1801 0x33c34948378632 0xf5c1e685e89aef)) (q (w 0xbec0a082f49af3 0x273615c89cc9af7 0x295c105834f08c9 0x35fe1e9883c9afb) (w 0x1926c0c50108c2 0x53c0904d8382b2 0x134c31c864e9b0b 0xf2c26686fa9b0f))) (q (q (w 0x14842308bdb0a3e 0x167c3264d898846 0x1a940a680649b17 0xc641918d53073e) (w 0x20446388b7d0762 0x24ec1e884410886 0x363607787fd0846 0x19726c7c63b0c99)) (q (w 0x31543354d9185aa 0x5c1ba8a2a98ab 0x364e232811d07a2 0x364a6cac0170241) (w 0x110c1d887fd16fa 0x9926cbc4230882 0x18a43f74d998c92 0xb726cdc28b0c5a))))) (q (q (q (q (w 0x1a641244d9d83fe 0x367e0ae85228493 0x197c33084b51ac5 0x360a25ac6991aba) (w 0x47408d8d63806e 0x1a963528a5708ca 0x363a6c1c2b71b15 0xd0c4594d8b854e)) (q (w 0x82c25a4da18636 0x1abc00180f4896b 0x13341d884d91456 0x35a450a886689b3) (w 0x368e0d585769ad3 0x369617182e7039d 0x139c4594da78512 0x21fa273c0cb09aa))) (q (q (w 0x58c39a4da98496 0x36b6189839e9b57 0x2cf26d7c63d073d 0x36ce04b8db18196) (w 0x36d631f82910cbd 0x30562e085351829 0x18126dbc6f70e11 0x18a41474db98e12)) (q (w 0x139426986fa9b77 0x34ae1558d2a9b7b 0x110422183b116bd 0x36b66d6843e9b7f) (w 0x192a6e0c3b30ca1 0xe0c1934dc38bfa 0xc4c1a48da09b8b 0xe7c1d985ea9b8f)))) (q (q (q (w 0x3c42324dc987e6 0x189429a8ad09b97 0xf4407a846495a3 0x30a4003839f0d5a) (w 0x1e05d80cf0846 0x195632a85ad1b71 0x139a356c88f1431 0x3c45344db98172)) (q (w 0x3736009838494d3 0x373e0a4814305ed 0x2cf26e8c2450c09 0x249c1384dd3812e) (w 0x374631d8dd09bab 0x1b326ebc0e513f1 0x274c3284dd985a6 0x14ea6edca5313a7))) (q (q (w 0x306c63d453b8c8e 0x37766dc84428c8f 0x31ec1e883d7104d 0x377e211843f063e) (w 0x92436081c5032d 0x209c2b2834f0d32 0x71629886050a62 0x32c05c834f0d25)) (q (w 0x2a7422086fb08ca 0x31c3b14a9d8846 0x108c3a584411bc3 0x379633a87749bc7) (w 0x37946edc5951bb5 0x379c057881a9bcf 0x37a611f8c349bcf 0x379c6f5c0cd0ec5)))))) (q (q (q (q (q (w 0x379e3bc87671036 0x266a6f6c08317c9 0x20c51081330682 0x29f4654499b8942) (w 0x60c5ae4ca98a46 0x2f74188877116bb 0x37c6060874a9bdf 0x1d826f9c0c10ead)) (q (w 0x66c4934df58182 0x37866f0874a9bef 0x37e60bf85a50aa1 0x31526f7c4231bdd) (w 0xbfc30686130b26 0x2e3c501826d0aaa 0x32a428c87710306 0x13d421f83110036))) (q (q (w 0x2bc279842309f2 0x10fc188870c8aab 0x60c5c78a030542 0x19dc21185550fb2) (w 0x379c6f58de5015e 0x5fc2d285568aab 0x280c150870c98ab 0xe0a386c183171e)) (q (w 0x15543bc4ca98066 0x7022aac7671036 0x17243354de582fe 0x2a626f3c613049a) (w 0x29a417d869301e6 0x2a6c3664deb85a6 0x1a2c6f3826a9bf7 0x379e50282f30c62)))) (q (q (q (w 0x75461a82450d9d 0x29a417d82f70d26 0xe7c6f58de7059a 0x13cc1d585191972) (w 0x10fc27a84f90a2a 0x10641cc4de78846 0x23cc39987510102 0x367c291875902be)) (q (w 0x28aa6fec43f0622 0x1d926ffc7b71392 0x5ec6fe8de710d2 0xc44057827116ba) (w 0x206c211843f0036 0x116425582f30d16 0x379e28a843b0c62 0x1d341cc8a5712b5))) (q (q (w 0x37ea4adc3111222 0x6c6f582f7059e 0x10fc1d586f71036 0x304c6ff4e018846) (w 0x119433583710b56 0x66c0d180e50532 0x116414382890322 0x92c1d583ed0622)) (q (w 0x38044ad8d570c52 0xeac28c8cb9073e 0x379c6fe82a107da 0x13e42798de316ba) (w 0x6c18880af09ea 0x1a2c40d8423087e 0x18c422c84ab05e6 0x37ea14cc5150876))))) (q (q (q (q (w 0x1d946f58371953e 0x2a8460e44ab8036 0xd04298846512b7 0x20c17683930ee6) (w 0x9cc6f788f30ed2 0x32e437b86bf0956 0x13e41f683ab0a32 0xc4440d80af09ea)) (q (w 0x18c43458423087e 0xa6614c82f30a2a 0xa64255c1570a45 0x7cc17b42998aaa) (w 0xacc1b8c37105fa 0xeac28c86f70ec6 0x108c21f84f509f2 0x304e15986508a33))) (q (q (w 0x14642554d578ef6 0x1e5214cc5550532 0x17f412e44ab8e1a 0x116414c89a08a33) (w 0x1d9449d874a8533 0x108c14c8c7b07a2 0x12e457685548e1b 0x266c3cc470d8e1a)) (q (w 0x12ac29c8ddb1222 0xc4440d80af0f26 0x1cea255c423087e 0x4b446d899900fa) (w 0x54c0a58063094e 0x1a3434c869f06e2 0x39404b80f30572 0x116421d83d108ca)))) (q (q (q (w 0x10fc00d80af0c62 0xdc6087881b0846 0xdc463d82b91b0d 0x1c3414c85550956) (w 0x10fc1d9894886e3 0xdc62aa83710846 0x5bc2a185570f29 0x164c32785fd04ba)) (q (w 0xc443bd8d570566 0x108c2aa8371087e 0x9742a1880a8957 0x8fc60982b31866) (w 0x10fc22080bb1bd2 0xdc425587630846 0xabc36643718aaa 0x19cc3ae44ab8546))) (q (q (w 0x1d5c3b087591bb6 0x377c3b9470d9806 0x2fd43768383064e 0x11940728a570226) (w 0xa6463d83d1079a 0x206c211843f0036 0x1f923bdc3710496 0x330c33985ab0bca)) (q (w 0x18a4150827102f6 0x1fa43ec86510c6a 0xc7c1d583b31abe 0x13cc601870d0ef6) (w 0x10fc40d80af0532 0x1f6a386c3710846 0x1f7404182ed153a 0x1dee21188f30f66))))))) (q (q (q (q (q (q (w 0x128446dc0830729 0x2526211843f0622 0x1dec4a486730f71 0xa641a083d108be) (w 0x376c21188f30e1a 0x1dee1b8881b015e 0x1f6c3db899b0fd5 0x2fd443f81911436)) (q (w 0xa643bd846501ca 0x108c479870d0496 0x206c05783711bb6 0x1ef44cd87f28ef7) (w 0x23cc6ed877b0fc2 0x206c05782990846 0x2bc60187710e1a 0x9aa386c3711036))) (q (q (w 0x1c3425c864f0542 0x206c05783710496 0x1d5c06387808973 0x1dee25c8de28e1b) (w 0x150c43fc5190c9d 0x22624a4cc130566 0x242c4cd87850572 0x252429c84230f02)) (q (w 0x242e25c87628f0b 0x1adc01986eb1b89 0xf441e6817908ca 0x17f463d8c3304ba) (w 0xecc3278d87000e 0x1e144858c130566 0x6c25c877b021e 0x108c40d80af087e)))) (q (q (q (w 0xdc413982990aaa 0xa661a48464800f 0x3944238b930ed1 0x12846f6437188ca) (w 0x155629885488973 0xd6620683590725 0xa62206c31f0ee1 0x100c399429981e6)) (q (w 0x13a4003477b8a46 0x1e1615382f6800f 0x1ab2485c1831781 0x4ca356c17b0302) (w 0x73a4a4c0830942 0x3782115c22b0462 0x3bc6cb499b84b2 0x60c48a4a9d9b1a))) (q (q (w 0x30762988c1c95db 0x1d9a6abc0e50ff9 0x2cf26c6c0e5143e 0x147c00d803b1a86) (w 0x206c04b843f08c2 0x1c26e84230ffa 0x1d2c07787fc9a87 0x350e0038d431b8b)) (q (w 0x129a60ec6bd1839 0x206c057851f0296 0x145431884590876 0x32fe1778cbe9bbf) (w 0x13743fe80e51bbd 0x350e0038d431bbf 0x1e063c08c030fb1 0x1ff43b28d8d0ec5))))) (q (q (q (q (w 0x36360038dc5000e 0x27c40cd86ad1ba9 0x2bc33b84a68d5b 0x18c422c843b1036) (w 0x1ff40728767105e 0x1c6a18d8d09d2 0x363655182f89a87 0x118401d80c11ba5)) (q (w 0x108c21f8dd38036 0x13a400387fd1036 0x36ca6e2c0071b8a 0x36ce2118441021e) (w 0xb4c6bd81f104f5 0x2d7c2cf86c91b66 0xecc2fe86391b42 0xae434986510c9e))) (q (q (w 0x10fc54f80970196 0x108c230803b0882 0x1dc26bdc4e90ffa 0x37126d0c76911e6) (w 0x1e0038d431af6 0x108c1a18dc71bb9 0x29c443044d589aa 0x1a430c0e50ece)) (q (w 0x94c5fa4007935a 0x1e003877894e3 0xbea6a1c24b17e9 0x1c6a6bdc2d30432) (w 0x37165fa8db38c2e 0x29a46eac1f70331 0x1c41ca4247848e 0x378e0d18c0c9bbb)))) (q (q (q (w 0x3a6f3c9b30e95 0x156c3844de98142 0x363c149853b0c0a 0x14ee31b865b1b6a) (w 0x371c302855b19a9 0x1bdc3708d9c8ab7 0x108c230865b07a6 0x3c413b855a9b1f)) (q (w 0xf4c37b853b1b1e 0x110c230865b0076 0x206c3fe84e509a6 0x1c21186370ff6) (w 0x14ee11581be84ef 0x1dbc4cc84e91b41 0x156e4178423171e 0x156c6c7c2a1139d))) (q (q (w 0x36b22adc00709f6 0x156a6cecdb90416 0x7022adc9a7015e 0x36860c18c0b10a6) (w 0x36722adc55b1bcd 0x1d9a6cec0cb0172 0x20ba2adc7630ab6 0x6844494dad9bbe)) (q (w 0x156c6d68de69bbf 0x9c40da830e9b5b 0xb34072812d1b1e 0x36b400387fb0ffa) (w 0x6da6d6cde70ab6 0x9da6f3c19d00da 0x1d9c2ad8dad015e 0x135421f42778ec6)))))) (q (q (q (q (q (w 0x1a44379832106a6 0x66435e86c10db2 0xa042b081fb007a 0x13562118465147e) (w 0x37322adc31b1989 0xd4c2dd844307ee 0x1a44379872b0642 0x1af436086c30db2)) (q (w 0xf4c2b081fb0332 0x3c43308cf50c7a 0x118401d82d51096 0x66600387fd0846) (w 0x108c21e83230d49 0x2d4062820a8643 0xc861908d928d87 0xe7a425c3191b2d))) (q (q (w 0x110c40d83b10642 0x108c003850109fe 0x1d2c6f884431096 0x3652190c2770846) (w 0xec41cf86a5029e 0x1a9640d84430ab6 0x1a92425cc030ee1 0x1d2c07480ed0182)) (q (w 0x13fc13b84230642 0x1352190c0070a02 0xb54534850109fe 0x2bc4d344d5800e) (w 0x33162da865c8d4b 0x22363b9888d1a85 0xd2423280330701 0xc41a7888c99eb)))) (q (q (q (w 0x1d941b8ca4106e2 0x108c21e8db919ea 0xc84003850109f6 0xc644258764911b) (w 0x108c446843f1097 0x82c206839e99eb 0x1d942118c0306e2 0x10fc00d80b919ea)) (q (w 0x13fc27d8423111a 0x2e619080070a02 0x1dbc3b4888f1291 0x212c3b283719482) (w 0x13ec21180b90886 0x2e63528321000e 0x108c2ad8d9d0885 0x9dc00382d514d2))) (q (q (w 0x25243ec440d81e6 0x33d65ae888d8f6a 0x36e421f8311063e 0x108c065820b073e) (w 0x33d2065c0f301ca 0xec41cf820b0646 0x32c40d84430622 0xb5453484fb0846)) (q (w 0x135420680f301ca 0x140419080b904ee 0x36aa065c00709fe 0x4d43ba814b1476) (w 0x1da442384b90106 0x2bc22183110ede 0x1354072840d0196 0x140419080b905aa))))) (q (q (q (q (w 0x9dc21184fb09fe 0xec6d840b9800e 0x108c3fe809708c2 0x1e4a065c0b9021e) (w 0x212c22143218f02 0x103635284230196 0xc8460189490f19 0x25244884321911a)) (q (w 0xc8429c83710f26 0x33ec17c432181ca 0x19842dc89d71922 0x65c4e442f98a62) (w 0xbe20cbc2d70cae 0x14c4302819710ce 0xec407a84d9013a 0x1aac35f8cd5099a))) (q (q (w 0x52c2908d890796 0xc8428a84cd094e 0x32c40d84430762 0x2acc31884590876) (w 0x108c230803b01ca 0x1c13b80b90ffa 0x32e352840d021e 0x3d63a68d430eb5)) (q (w 0x110c21f809709cd 0x32d423087fd0076 0x31820cbc0070846 0x371c52b82490e02) (w 0x65c074831b0632 0x394559834701ea 0x1ff421184610076 0x32c00382770172)))) (q (q (q (w 0x108c6f8844281eb 0x108c6e941978196 0x92605c81970ffa 0xbe600b8d850e95) (w 0x1a8415a8d591b09 0xec34884b5167a 0xbe2190c42308c2 0x206c1d883210196)) (q (w 0x2e43fe80f50492 0x1e0cb800704ee 0x1ff400380e90e95 0x2e40cc80b90196) (w 0x2932003c76304ee 0x2e63168c1f13aa 0xe24065c2510a75 0x3d60d18dc517ea))) (q (q (w 0xbd20cbc1db04b9 0x26546ae865d0bba 0x66631b82b30c9a 0x92632e8cbb05e9) (w 0x1a13bca9105e9 0x16d42f34007935a 0x1b1436e82dc85f3 0xdc60bc82608643)) (q (w 0x103612f81d902f1 0x1ca225ac3ad06f9 0x314c2bb44b98496 0x13564ea8572899b) (w 0x200426cc6790ee9 0x272c0b787710ed2 0x1d8c31188c11806 0x3043af44e78eee)))))))) (q (q (q (q (q (q (q (w 0x1c05784e68a77 0x174a273c4fb0ede 0x186c3358439074a 0xbe0f6802e8caf) (w 0x14dc30d80a9001d 0xbc444a8df48153 0x195a0f6c0af04e6 0x283c0d18537127a)) (q (w 0xbbc66184b90cda 0x6040f687311432 0x1ddc31188c11262 0x116421d824b1806) (w 0x13cc17980af000e 0x1dda25cc4e70ec6 0x355c17844e7800e 0xbcc05786230ca6))) (q (q (w 0x275225cc4b909ce 0x2fd44078285041e 0x12e625c87628caf 0x11ec14381a30151) (w 0x7b43988a1905de 0x188c46089310302 0x1c1258c030eee 0x12e43b182f3015e)) (q (w 0x37c431182ca8153 0x7b627d87770ede 0x92c4988da705e1 0x7b43bb86231aae) (w 0x7b63b18653015e 0x1fd43d586ad0a75 0x1d3a23dc24b015e 0x1eb450c80c1111e)))) (q (q (q (w 0x14ee59589268973 0x9ac49881810972 0x92c23d86231182 0x2a40f68763015e) (w 0x136c4ba40a9800e 0x11ee01f81be83db 0x28400480ff01c1 0x2a605489a681c3)) (q (w 0x6fa25cc24b0a75 0x8c407a853b99a2 0x83c4ea83e3039e 0xa14407871b0c66) (w 0x188c14582510c2e 0x8c627d87fc81eb 0x110a356c5c50ae5 0x313a36ec271015e))) (q (q (w 0xebc1be470182be 0x1e060a7811a8e53 0x1da421184e911e5 0x206e491890e8ffb) (w 0x6fa423c4db1841 0x1dc63542298452 0xb2433d85a89097 0x154412681eb0782)) (q (w 0x2e3c501826d0aa6 0x1542433c7710306 0x1a94433488d91c2 0x32e23fec4e70ffa) (w 0xcfc1cc48678d26 0x2ba402781ac912b 0x32540de826d0406 0x187c30684a50106))))) (q (q (q (q (w 0xf7444a493d9306 0x1dca44ac86b0742 0xe6418885490a62 0x14ae30f84a50a56) (w 0x14c43ed88c31949 0x17d41cc83110a92 0x1294211852b0d0e 0x14ae186861f0c3a)) (q (w 0x14ac3d28b8b0fd1 0x6fc09a830d0c3a 0x22541b6804f009a 0x5bc0c0886b0682) (w 0x182430f869d127a 0x1ff44c18083094a 0x139c05484590876 0x2bc68a87688a57))) (q (q (w 0x1e5c53b87988beb 0x1f9468b87a48ffb 0x1e2a44ac6790cfa 0x332249ec67d1716) (w 0x28663d4875d05aa 0x9b4150823d1502 0x6440de4a3b84e2 0x1e72595c05314ef)) (q (w 0x28ec0578d151716 0x19e429580a9127a 0x1e9249ec4e70cfa 0x139c33e893d1716) (w 0x28ee07789f8927b 0x165436e82a110ed 0x108c3378a390fe6 0x139c49e87710cf2)))) (q (q (q (w 0x24f62d68c4a8dbb 0x10ec36e84a90c65 0x1b7629584e708b2 0x1b7430685f504d9) (w 0x1d6451d87e28beb 0x17d421187b50f2a 0x139c05486dd0c3e 0x20043cc45f58a56)) (q (w 0x20065b9875a8dbb 0x286217cca9105f1 0xe7a432c31910ca 0x279c43246c38d86) (w 0x14ac273867d0632 0x19bc4f487f290cb 0x2a436e84e710ca 0x294a36ec5f502de))) (q (q (w 0x24ea432c9e7087a 0x3bc08d811d1ac6 0x36f435184430646 0x213428088650c96) (w 0x108c31b867d0f3a 0x1a8c33787bc8d47 0x1e343a887b91212 0x14ac27380a90dba)) (q (w 0x19e43b885f502de 0x30422146a389ce 0x187c0b784231002 0xb5452746dd8632) (w 0x139c36e86329003 0x116435184a90bea 0x1ee236ec52b0876 0x8c43de866d150a)))))) (q (q (q (q (q (w 0x1e343a887b301de 0x5bc27380a90dba 0x8c629586a30bea 0x19c43f2892f0f49) (w 0x211c26d87e90cda 0x1ed43ca87d90eb2 0x139c05486a30462 0x53c40842318a56)) (q (w 0x1a8e27d89ee8beb 0x242c34e88f70aa1 0x16a236ec1830a6a 0x15440f583c10cf2) (w 0x60c50182710aa6 0x154401588e0908f 0x16b463648658aa6 0x1d843ad875d11c3))) (q (q (w 0x24264e787ee91ef 0x24ec3cd88e10f31 0x108c47b8909068e 0x1e3468b87bc91ef) (w 0x23dc3db87b90f3a 0x27fc33c82a10cfa 0x19bc42388650a5e 0x211e21d86dd0306)) (q (w 0x1824306886504d9 0x18cc42384a891ef 0x10ec118818311ee 0x14ac27380a908b2) (w 0x8540b78bd08463 0x16545a18b790aca 0x1d6c3ae85ad0a62 0x712423c7590ec2)))) (q (q (q (w 0x71621180b5018a 0x1c403d8095001d 0xc4419183950d26 0x71432584431b7a) (w 0x16b41a0834f069a 0x1e6447287fd0c6e 0x211c3b987950f36 0x19e424f84230a56)) (q (w 0x139c118866f1462 0x13a432540a98152 0x19e43ba86370b2a 0x9b40b78b78838b) (w 0x17d42ca80af0647 0x19bc0e287f30f5a 0x19f44e5860d0cf2 0x71444a87e8838b))) (q (q (w 0x19e442387730152 0x8c4295866f1462 0x14ac3a540a989ce 0x9c41268850838b) (w 0x3040e2452b84d6 0x13e41a68466838b 0x108c0e289388beb 0x1fba054c0a90ede)) (q (w 0x1fea0e2c7a70ce2 0xe2c34e47fd89f6 0x60c5ae8a030d3b 0x64c2b248478c66) (w 0x166466e48518b62 0x9b43068846912b 0x2bc4b648478306 0x8c435288469213))))) (q (q (q (q (w 0x2a63b180a909ce 0x1972118c5ab14f5 0x198c64344e783f6 0x211e19d88b48d4b) (w 0x27a62d1832d0aad 0x203c1f1822b0a75 0x68c5fa8dc504a2 0x28ee280884c9433)) (q (w 0x278a13bc2d704ed 0x248e2ca83191246 0x293e159891b166d 0x472054c9ad0151) (w 0xacc5404a7b80b2 0x2d0e2d5841e967b 0x155a5aec5cb06d1 0xccc01781850666))) (q (q (w 0x68c266402f830a 0x2dce25188b0899b 0x203a5e8c6090aa5 0x68c5fa82850cce) (w 0x313e0af89009843 0x3a629ccff0e95 0x14c0904c6193a2 0x6f410181ac9923)) (q (w 0x134c42c4c958382 0xafc4e74ca589ca 0x32ee29f8442939f 0x2a1a530c2a114c1) (w 0x332c664c27f03ee 0x2ac655885a099ab 0xc0e429830318bd 0x28f2266c6230999)))) (q (q (q (w 0x1d9251ec13519b2 0xe240df4cd981de 0x1dba66ec1a30e36 0xd3c63c4cf58cf2) (w 0x350e0ca88fc98f3 0x203a5a1c3411685 0x26fe6068251137e 0x37621efc3df074d)) (q (w 0x541324d57859e 0x358e04081c09ab3 0x1dba657c071195d 0x127c3b44d858cfa) (w 0xccc0c685529b13 0x36561288c0c9b27 0x1dc26cbc853037d 0x16243ec4d9d8b12))) (q (q (w 0x17342b94dad8fba 0x36e6068826a9b63 0x371e19981851781 0x15da103c207034d) (w 0x90c6df44d589aa 0x2a766f98a9c9b7f 0x37363f285830fc5 0x68c10385cf0a75)) (q (w 0x81e38d80b9199a 0x18940e788f51b61 0x173e3168c928a77 0x275a649c1911685) (w 0x36c632f865b05a2 0x12aa6e9c6f71ab9 0x17340d34dd98432 0x34462d78d10834f))))))) (q (q (q (q (q (q (w 0x2ad24e1c4871385 0x12144c94ab58c56 0x31f62c58c7c9327 0xd62677c48519dd) (w 0x18b456a43598102 0x330e3148cc295ab 0x21f266dc48319b5 0x64c465487d8c5e)) (q (w 0x218613988609197 0x2b22123c005048d 0x295463f4deb85b2 0x31be2c08c6e98ff) (w 0x2182660c2bf1981 0x16246ed48618ca6 0x37b625488569bb7 0x2a26f7c35b0725))) (q (q (w 0x1840904df18b16 0x5bc1304df582b2 0x28641f18d4a9bf7 0x16fa50ccccd183e) (w 0x14c1c945bf921a 0x3043ae490d823e 0x87c10c86ce9a97 0x182430b82889bfb)) (q (w 0x1fa42bf87ee9bff 0x213e42787da9c03 0x16ac14782cd0cc1 0x3942bb841f0c2e) (w 0x18b446184630682 0x15fc3db48c389f6 0x161c3f14e038b1a 0x3732701ce030f6a)))) (q (q (q (w 0xbbc4df4a499492 0x83c05c49bf8346 0x37362c187728173 0x1eda702c5830ee9) (w 0x982703c7b90b06 0xa422b4e098486 0x383619c89631c17 0xbdc12f82cd12e1)) (q (w 0x383e11e828e92e3 0x357417b8dd905f5 0x76c0e985ea9bb3 0x68c61080f49c23) (w 0x1334026871a81eb 0xb860e382e0899b 0x3162102c205039d 0xbda62cc1a30c5a))) (q (q (w 0x8f40a787811a02 0x3572680c2b104be 0x6144b14e13843e 0x203c4a24e158a6a) (w 0x196c16685ab083e 0x13ec46185fb05d6 0x2e466648c38c5a 0xa9415a86cc8173)) (q (w 0xbdc70982fc928b 0xc541fb83b69c27 0x18f425d43b78b2e 0x1b3225dc4ff0852) (w 0x12aa15dc2a90576 0x70e6ec8e130386 0x12ae1778251051d 0x30322cbc24104bd))))) (q (q (q (q (w 0x16ac166857b0c2e 0x119c41f82eb0682 0x11822bdc62d08c6 0x198417585ab13ca) (w 0x16ac6728cf693cb 0x3bc6b280ef147e 0x105e20b8398947f 0x3552672c42b190d)) (q (w 0x7dc6a981d90522 0x332c13f8c71123a 0x3596077823f10aa 0x3014649cc93107d) (w 0xb6c6724dd991da 0x3bc40b8c0508c6 0x9940e982fc99cb 0x3bc6ec4e13855e))) (q (q (w 0xf42334dd989f6 0x1dd42c585489c2f 0x38662c785e48a93 0xe9a70dc043037d) (w 0x68c4614e1d866a 0xca270fc7651187 0x39450a46e78dce 0x38861d58380942b)) (q (w 0x3392588c0ed1621 0x33960778c051c2e 0x1bea70bc9fb001d 0x28dc2148c7d0686) (w 0x118a51bc46308ce 0x388e27f8c7d8852 0x2aba676c42b19d9 0x2abe5ed852109a2)))) (q (q (q (w 0x3a538c0fb14e1 0x38960698bdb81b2 0xf7a397c9bb0e5d 0x2e0444743df8772) (w 0x9cc66c8b849c4f 0x182c30c82869c53 0x38b60a68bae9c57 0xe02717cc8704fd)) (q (w 0x103c7034b1f963e 0x381e05080de881f 0x1b32718c3470fb5 0x5443ad4e3385b2) (w 0x138627085229c6b 0x5444084e3787ea 0x5560aa87329c73 0x38ee4db85fb0fed))) (q (q (w 0x38f6197849b089d 0xbf417b821f1aad 0x39061fc84e09c7f 0x390e2d7834d104d) (w 0x391632d81ff0b75 0x2432175c5fb05d6 0x2472486c34108be 0x28ba723c1470286)) (q (w 0x230c3b94e498b5a 0x39360ab87669c97 0x1bdc71f8d7b1289 0x394606d87629c9f) (w 0x1d8a5c7cb8f0ec5 0x85417e41b18362 0xcbc24d8bf29ca7 0x35b60788d6c97e7)))))) (q (q (q (q (q (w 0x9fc16982cf1aa9 0x7ec03a4e559032 0x1d66378a1d0db2 0xca2637c9451c7d) (w 0x395e1c1837d002e 0x1a84348842b1b95 0xdf41c1801700c6 0x393a031c34713da)) (q (w 0x2cc10546a19c82 0x1bcc3604dcb8186 0x393e19783928d83 0x396600a80170a95) (w 0x1e3272dc57f0ee1 0x153a72ec7990b1e 0x1da21dcc3bd0772 0x160c3ae4e5f8b1e))) (q (q (w 0x397c3ba4e618eb6 0x1e9c2c3879c9cbf 0x340605f8d009cc7 0x39963f785870f79) (w 0x399e3ad85870ea1 0x39a63d485830f4d 0x36526accd590241 0x1e926cacd9705c6)) (q (w 0x1bb2735c7a90b12 0x29d44a24e6d94ae 0xe64021838e9cdf 0x29ce53989f89ce3) (w 0x1b2434c8d6d1645 0x31aa6b6c2cf1aae 0x27ae4f5813501a6 0x31d256fc05f15bd)))) (q (q (q (w 0x29d46374c6b8856 0x346263ac14f0f02 0x26c268cc34718d2 0x15a2739c0ed069e) (w 0x119a73ac9b104f2 0x3bc67b89b10cb2 0xc5c02f83809cef 0x141463d870f0d22)) (q (w 0x26c4233842907ae 0xd1c07789ed1276 0x60c3b1450598d2 0x39e605787808e1f) (w 0x255653a89550d31 0x33e60d1862d19f1 0x39ee11286970da1 0x39f631f82d90cbd))) (q (q (w 0x39fe2c5831911a5 0x3a06286848708e5 0x28326b8c0791ae1 0x136c3274a0d81ba) (w 0x10bc23f84729d07 0xb3427986609d0b 0x2d2243ec28510fa 0x39408e4b49886e)) (q (w 0x289e2e18a269d0f 0x1bea744c593166d 0x20d2745c69309ae 0x226241acb27079a) (w 0x27441b44b2789c6 0x15dc14585c308da 0x64c4e445c38ae6 0x3a36063812093a3))))) (q (q (q (q (w 0xcc02f823f1a75 0x34ee08d812104be 0x5663b381590e69 0x11ca747c04f051d) (w 0xef41d34e9186ae 0x2140df43bd87ba 0x121c7484e938046 0x281c1d34e918a16)) (q (w 0x3a063138e80940f 0x2a1a74ac0090211 0x144a74bc2b90582 0x130e23a84790986) (w 0x144e27e85b30cc1 0x3102330c32f0aad 0x16544054c418b0a 0x2d0c2304e998b36))) (q (q (w 0x4c08d4b43907a 0xd3c4b34e9b823e 0x2a7c3644e9d832a 0xcc5534e9f9536) (w 0x2a9e599811b0242 0x4dc3b4807f0e69 0x30540278ad080ff 0x63450189629d43)) (q (w 0x3a96267839e9d47 0x1104019801714a9 0x295608d8121088a 0x47c01a80370acd) (w 0x2a6417d4ab7956e 0x91401a88fc9d4f 0x9f41408e9b023e 0x11ca47eca6b1d4e)))) (q (q (q (w 0x298a754c60d0c32 0x13ec71d43f987f2 0x3aae0be81b694c7 0x155a756c0a10215) (w 0x97c0b785fd1d12 0x265a744c2b304ca 0x29c40d181bd18ee 0x31de05f8780932f)) (q (w 0xbd2757c2b304b9 0xec425a4eb18566 0x16542f18e56896b 0x140e41685028bc7) (w 0x115c416c4cb0ca1 0x264c5aa84789d67 0x1214217862f0206 0xc442a18eb296ab))) (q (q (w 0x3ad61df833c9d67 0x3da75bc5b70a05 0x3ae611f80bb019e 0x89275dc3d110b1) (w 0x2ec6bb46d58daa 0x6541a585689aef 0x3af62138440832b 0x110275fc2a11871)) (q (w 0x16643ff4ec19252 0x42423e47ff8626 0x159458b85629d87 0x159628689f28ac7) (w 0x2f0a58bc4e91d81 0x23c631b82d511e2 0x2f0e310848908e5 0x1a623ffc4e50ffd)))))))))) (q (q (q (q (q (q (w 0x114a762c0b5018a 0x1bc42b14ec788fe 0x3b2e23f844e9d93 0x243a766c4db0a39) (w 0x5cc28c4ecf8bf6 0x255a768c995057a 0x2162769c2bf017e 0x135c15682c105f2)) (q (w 0x35042304ed589d6 0x13d428e4ed78852 0x142c5d34ed987fa 0x3b762848ba69db7) (w 0x22d276fc5fb08c9 0x20f262ec38f18ba 0x1932770cd790b66 0x3b8e36788950582))) (q (q (w 0x114a772c5fb11e5 0x12c4f84ee781b2 0x278a774c24b143e 0x18dc46e8cb31daa) (w 0x3b943254ed58b2a 0x3bae06d826a9dcb 0x3632776c0b30d21 0x2c4a6c6c5311ade)) (q (w 0x98a589c5311ade 0x20dc21f42639296 0x127475a8c36906f 0x135c2758858986f) (w 0x39c4aa8c6e9d6b 0xab41608eb498df 0x17c02c8d189d6b 0x3bbe30f88a89a33)))) (q (q (q (w 0x382a513c363144d 0x168c2a7402d805a 0x3bc627c84669c17 0x369a779c8511129) (w 0xf8470e48d991b2 0x10bc5868479097a 0xf9c2394da78c56 0x270277ac62b0ae2)) (q (w 0xb24e0c62b06c6 0x75c17e4ef79676 0x3ac08f4ef983ba 0x27ac0984efb80b2) (w 0x1c6629a871893d7 0x68c6cb82511bc5 0x2fc15f82649b2f 0x2c1e2198b069dfb))) (q (q (w 0x3bfe160859b0ca1 0x20b662b82a11059 0x9f2757c23f1d5d 0xeac1944cc99992) (w 0x2ef615c8bbc9e03 0x6e2781c50917c1 0xcc47734f05846a 0x10cc06a84509dcf)) (q (w 0xa4052800e9e0f 0x3c2e15c8b3e9e13 0x3c3626d8acd0a45 0x3c3e1d083a509e1) (w 0x26da5d2c3351749 0x1bc436c8af30c7a 0x11b432b463d8dde 0x3c4600480de8caf))))) (q (q (q (q (w 0x22da462c2331189 0x6142a885530782 0x16542be8aac916f 0x18f631e85629e27) (w 0x29423b84c50c35 0x29c30d40a58142 0x114422984bf1b4e 0x14d4315842f014a)) (q (w 0x29e3158a26814b 0x29223bc5a316cd 0x2f341b544bf8016 0x16434944c5965e) (w 0x12142394a2780be 0x18bc5a64b2f885e 0x30547508368969b 0x369e0ef89be982b))) (q (q (w 0x2fa264cc1631931 0x2a845914f158a62 0x371e6e3800e9647 0x2d4a40ac8151b21) (w 0xe845fc407980f2 0x3916722865e97f3 0xd5278bc15d05f9 0xd561be8385006e)) (q (w 0x32da600c1011801 0xd9c5c84f198a6a 0x2cfe0ae8b3e9723 0x18bc12981050515) (w 0x1c41ad8e4e9e37 0x358606c8d609c9f 0xcf278eccfb1a09 0x37a41e34f1f97f2)))) (q (q (q (w 0x13bc1d343c79756 0x152e0ec854a9757 0x36d442c82b705b9 0x18dc32f883d03fe) (w 0x3c42370c6f70dc2 0x28c2644db5801a 0x75417d40a3889e 0x57416a88fd167e)) (q (w 0x2ebe0ad8bae9bd3 0x2bd2557caf3155d 0x10bc2418b81078e 0x17262e48cc295eb) (w 0x23a788ca270df5 0x83c2ea4087810e 0xcc44e38ac49e43 0x16544688d229e47))) (q (q (w 0x30c77648d18632 0x19ac30982869a47 0x2c8c74c4eed8c52 0x2dc32786510bf2) (w 0xafc11f8583123a 0x20d61e588349e4b 0x81614b81e10409 0x30f44604f27836e)) (q (w 0x2152460c1810346 0x30f646380c3002a 0x256a794c0bf0ea9 0x256e23384610bfe) (w 0xd8631683611b45 0x3c0c68963001d 0x18b41b38da2831b 0x3694493878292c7)))))) (q (q (q (q (q (w 0x282e0838a0a8f07 0x92c4988a3305e1 0x186c334828e85e3 0x24c61778c5e8cd3) (w 0x73a519ce1d0a9d 0x2f040d3817f0956 0x317e70e84ab8c5a 0x9442a8817f0a75)) (q (w 0x18b425586690782 0x317c21c8ccd0a6a 0xe9c0d58367009a 0x36d422941ab801e) (w 0x12c445644398862 0x19740fa85dd07ae 0x2cdc1da82f50cbe 0x12ae15988a10c6e))) (q (q (w 0x21b22eec2b31581 0x35c232fc1bf04a2 0x10441cc46698936 0xebc42c486d8656) (w 0xbf417b865103e6 0x257a62fca9b153e 0x37524afc037006a 0x3142360c3530d82)) (q (w 0x21943964c51817e 0x22aa396c5350306 0x22843268249076a 0x18dc32784b10c6e) (w 0x92642487fb07ae 0x22ae50d8bed104d 0x9fa2b2c6270ac9 0x1a4a5f6c27d1baa)))) (q (q (q (w 0x35c66de80b5018a 0x1a6446e83170e51 0x16e44eb86cd096a 0xbd40eb864c862f) (w 0x157413d4729856e 0xc5c22e82451ba2 0x1fec5348a7309fe 0xc5a22ec9ed068e)) (q (w 0x196467687f70852 0xd1c4f6845d05b2 0x168418e837c862f 0x117637b83db079e) (w 0x12d446e83af1889 0xf3c65486928abb 0x10a4215885908ba 0x1c8c41e846708c2))) (q (q (w 0x1b3436786c91586 0x1fec0ff883c88bb 0x32a60778280988b 0x3a8a676c62112f9) (w 0x124c6184da381ba 0x10d621a8edc9863 0x1e0a6dec42f1d8d 0xd8c77a42e785ce)) (q (w 0x23862c288e08f07 0x30da360c03d0d81 0xd0c7784c3781b6 0x20de18c88369ba3) (w 0x3a9a704c0b31c11 0x18b42e14ea385a6 0x3a9e2c48ed48b87 0x2ada2f0c5e10bc5))))) (q (q (q (q (w 0x55c35045e38afe 0x2ade72d87728d43 0xb8c6d28853188d 0x1e5a171c1a319f2) (w 0x1dca623c78d0b0e 0x5f46d24cf99c0a 0x21fc2c98bd29c0b 0xacc188843d1826)) (q (w 0x11940728948887b 0x10fc18883950682 0x108c4d384e9015e 0x371a4a4c0830942) (w 0x25243a549a784a6 0x23d478249499366 0x14d45b081831816 0x2f4e6d28de291eb))) (q (q (w 0xb340728e0f0c09 0x108c31b88491822 0x11de19684769b8f 0x361c6838b1b15b9) (w 0x2c6e211839b09a6 0x2b72372c2b70dc9 0x134c6838b1b0a82 0x940e04541800e)) (q (w 0x2c6e4a4876895bb 0x163c707c6730ee9 0x181258dc0071636 0x60c4464db79b6e) (w 0x1a446c5351216 0x16ac6e34e5b9cbe 0x307c666862d0682 0x156c61488449b8f)))) (q (q (q (w 0x13fc6e3878d073e 0x108c5a18d5f1b02 0xc412186010bfa 0x28643cd4dc7834a) (w 0x116450c4ec788b2 0x3b5627f86f69433 0x18143848cb51686 0x28643c686371abe)) (q (w 0x396c2118ec71b8e 0x28660d285390ab2 0x1c245a18d811da9 0x108c31b8d5f0c0a) (w 0x8fc0d285390ab2 0x1de44a48b1b1432 0x10ec44687631636 0x1c52280091292))) (w 0x29140034a199292 0x30bc2d04b439292 0x30a4745872311ba 0x30a631b80cf0176))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(15,62871669684270893737582734),(17,11812520069),(22,990910679572848773),(23,8855468590206104436869),(35,13825794191),(49,257522661221307970811783741456),(52,9799082121),(53,8892303531561723240583),(58,2555860939762476901350322098241609),(60,110511187443849),(63,7969714099905477804048),(67,515044718053547153251739172996),(68,1013428127551529110),(73,53332622876737),(81,5071152112789361040432389019574406),(82,571997517233665424539738333316),(83,1085494519158989007),(84,6980034645),(85,100067639189659),(86,968373436022988947),(92,9372026980363983642807),(101,1085468127524077704),(112,954863736451145863),(113,116560313360519),(122,1121523315171057814),(123,212944427136656475319624056836),(151,7969898751338826875028),(170,684626314707345432),(172,105562780213273),(197,1062975419295572101),(198,8449626716384896630918),(202,4058752127207096115207),(203,490925348289396781),(204,1819524076029878325),(211,1148544913941913775),(213,5172586446448372684998147017162884),(216,1008923427472613428),(217,1121527164602982497),(225,14905541230836763238432),(226,1121522759509000256),(227,220455974060076),(230,105565801275564),(242,12886450356),(244,15906218120),(246,572010484829167648),(252,30239925592079),(254,8117540287063462060180),(258,12819341489),(259,628946084029577268026895040695),(260,1107986125795221654),(261,224851335888900),(262,1076457079710187656),(264,131957436235919),(276,96218408689800),(277,16174760113),(280,1076490610653593680),(291,1324114371378864147),(292,4685977453959947206716),(299,900799097895395409),(305,414364154623983636),(315,572024227247915055),(322,104465886920854),(326,1107989974220185750),(332,391858252457369607),(334,16711868629),(349,222105442885678),(355,6510329873),(357,136905708282009),(367,4648867771589467684908),(368,4648863265240792809516),(369,127006546518197),(370,140200686117036),(371,1031430430359216309),(373,110621398472192531379150926),(374,1148550411634270344),(375,140200551833772),(376,9076662876011016405140),(380,4686022496006420889647),(385,1107991623487594662),(387,9664471073),(395,314470321507367581710836752428),(400,2361467000100808409132),(401,54710461045047085262233701),(402,14315051745353585434628),(426,807168341448901064183173947460),(428,1040445326866546833),(432,1040455772226904199),(440,88255274419400942658158596),(451,8707894637619850805385),(463,224306412503116),(465,1080973868241920017),(475,4169419074803425943564),(476,125909249695949),(478,130306759336135),(479,972894631594926228),(483,9187478466036428349572),(490,38387453479846891496267846),(492,968384434159108228),(493,572019280922140745),(495,131406270963909),(505,1837530776884428881),(508,4169459613798752854093),(509,53331481591825),(511,279807395243378254210039709702),(515,33853465129440271045066768),(516,123709689569481),(518,88255274419400942188396548),(519,1080990367828877417),(523,8302007721202883371144),(526,1080987069898621072),(527,130857387475110),(534,14351972260597132320786),(538,9076811514592278274183),(540,66196658576715274691739783),(542,8448991629664814800917),(549,8449626718586067517589),(558,21103705473250162626593763159357898796),(567,122608969900183),(570,999917878962077846),(571,1085494519158907081),(573,96768164552839),(595,614085967227608350223638904980),(597,572013232131653685),(601,53332421533776),(602,468425493705203782),(603,14757823148216879308818),(604,1107991623890297013),(605,572007736318550042),(607,69823915677937673894011027),(609,628947897159993720095716720790),(610,5172623584951930333818784113606856),(614,75264155684703896891482263),(616,69825498669088),(618,76775866424604137023193254),(620,16711950448),(624,53331683287072),(627,572024227046481959),(641,3542202753600629358668),(642,311992325771687482215172071449),(643,4649007398023202455628),(649,572019281593229374),(652,67623992074276),(659,8302030247444471775368),(661,103366241140884),(665,213861857525859),(669,1148544913740611756),(670,4021845122763840700453),(672,4464616519029595217992),(676,8854892072823918460964),(677,3984965149812410785837),(682,468430992873914404),(685,27203967239142594794635270),(686,572014332448677958),(689,807170154911494033511581073480),(690,1148541614467752086),(693,619042261483807790925434208406),(694,35737685065760),(698,1148549311787319474),(700,8412688192242479177875),(701,69822218338743175975985174),(715,32989308690452),(735,38085258954455229361668140),(737,596756922740541749735519043750),(740,77078245457959033134047404),(743,1071983717189468310),(750,3984965149812410818613),(752,802219301633099083632540696625),(753,36573806527539157284364295),(762,463924093772226582),(798,172882219972599780439410026393037781434440),(802,9076816018191838306482),(803,237713202851774116047855476780),(810,1000293939306824141793743487026),(811,628946084029523218783045869734),(815,7047480493306289627272),(816,1062975420436652196),(817,508963937866604583),(818,1148544911525994674),(820,959377231817392261),(838,213856219611140),(839,11812274213),(840,216055242866692),(841,218254266122244),(842,59379802611732),(843,213858904293420),(844,222652312633348),(845,4169450606599497809956),(846,8449626718585262481589),(848,4169401059305471877175),(849,4685936918815998287894),(850,279805884713302022934367354884),(851,3186967),(852,3172948079714691497988),(853,3252503),(854,9076883578784056729766),(855,3350807),(857,3219749),(858,3252517),(860,3350821),(861,3186983),(863,3252519),(864,3763487111394867273767),(865,27203967239144241109311494),(866,216057927548972),(867,14646976032994075500562),(868,217707194990636),(869,213861052039244),(870,222105241501740),(871,224854020571180),(874,14610325736477352624144),(875,167681563672652),(876,216060075294796),(877,220458121805900),(878,1040457422232682677),(880,38386863166017186210226230),(881,3350847),(882,35737148006417),(883,14315123807345938309124),(884,3252549),(885,3318085),(888,3252551),(889,3318087),(891,222657145061452),(892,14647120165776485146642),(893,217709342736460),(894,972894630923640979),(895,218259904036963),(896,436899746289295377),(897,3837359658831538552840),(898,119687788577355255106830352),(899,2990417),(900,222108194734179),(901,3252585),(902,8264952076524132671509),(903,15369281588),(904,69218973125751839574630450),(905,959377234770149510),(906,18135842856281024290144260),(907,8892362091552025682056),(908,1040457421293019302),(909,127008761233591),(912,47833453633555),(916,67074571878445),(918,72846304058984337912627381),(919,9372026958920956649616),(920,1148555906575147156),(957,45944494316609227370790936),(958,454914145604149268),(959,4169432588350818664516),(960,35735805804564),(961,8523413694331284504783),(962,35738289135648),(963,9150274193224595308596),(964,508960089911664672),(1007,977347096280104984),(1019,463922444504809545),(1020,8855473083358559150134),(1021,8523595838),(1022,69825498636350),(1023,62128111853641),(1024,1076430138117726263),(1025,382838957635182617),(1026,382838957366747161),(1027,9408812373322977894601),(1028,1747451633954234372),(1029,30225359338372845508116486),(1030,1108016365720461478),(1031,130857387319462),(1032,391843406298685460),(1033,572024230469492798),(1034,4685968426419525967894),(1035,423386197889835033),(1036,34088551882774),(1037,4169450606599498072132),(1038,9408839395470833500310),(1039,99516071190662),(1040,7969952822025367224453),(1041,7969952822025367494789),(1042,32989040255001),(1043,495453140528439366),(1044,977347095474798616),(1045,8117540287063797440665),(1046,69218862431779355872100460),(1047,106113677860960),(1048,7969682573058013659200),(1049,123705863905344),(1050,468430991934496847),(1051,3837377681477190885412),(1052,9076838540038265970854),(1053,8523368657784919367830),(1054,8523726942),(1055,572017632124526614),(1056,990910129817165977),(1057,8117540287063797637321),(1058,47834460618772),(1059,72543998803593587167133828),(1060,8523726910),(1061,10268852361),(1062,69825297129527),(1063,8486529217774857560160),(1064,4169432591651031146543),(1065,12953534641),(1066,30240126828564),(1067,16711876791),(1068,3320765255823988736044),(1069,118209782366343),(1070,117110606307475),(1071,117110136283270),(1072,1148518522239320087),(1073,1148524020133937302),(1074,8449626715836416032917),(1075,29319956398883712532529156),(1076,103366375415956),(1077,68916741666347340694356100),(1078,8892303538159263228040),(1079,8855464059666629992472),(1080,100617327526020),(1081,130857387475127),(1082,106115154436246),(1083,7248453692),(1084,132504104501384),(1085,69825498669118),(1086,65289927183391671882604654),(1087,50581561843748),(1088,382843355748802580),(1089,8043753310768959438996),(1090,106115020202120),(1091,118207768879236),(1092,125906229297299),(1093,84122774044758),(1094,8523427202930136490116),(1095,100615582834820),(1096,572010484829126688),(1097,132504104517768),(1098,4169455102501000265774),(1099,8188076085),(1100,62129185718332),(1101,6715263423303387627569),(1102,972888033584619529),(1103,7969898751338826875025),(1104,8523579452),(1105,1121512863904202816),(1106,81919790981188),(1107,1031448573777617060),(1108,136905708183753),(1109,7423673912400549873440004898406470),(1110,33854018585810625662386222),(1111,4685909891719199383577),(1112,16711999704),(1113,3320765255821304053764),(1114,1080989819818574020),(1115,131956765114501),(1116,9371594577066536345673),(1117,32989040255012),(1118,178676679950412),(1119,999917878961578119),(1120,127005875413125),(1121,1040432127760146519),(1122,106113879122053),(1123,238708374114467845),(1124,571992890495336480),(1125,468430989786751023),(1126,34088551882790),(1127,846776246754943110),(1128,4169432590550647250964),(1129,4169432590551452655684),(1130,9224412492627606724791),(1131,9224227824150620070042),(1132,9076667379610174193814),(1133,972888033719779481),(1134,8523710556),(1135,571992890495377446),(1136,4685981958111545188425),(1137,436900847075991577),(1138,1080989267109191734),(1139,508960090381426720),(1140,140204578291884),(1141,968391031027835033),(1142,4685909891719534927897),(1143,67077793128493),(1144,572019279445590071),(1145,454914145604223049),(1146,1085494519158808757),(1147,9113723013288842141860),(1148,1031448570488635484),(1149,414377899324776473),(1150,19647332212725034982252566),(1151,59380138156052),(1152,508960090381090833),(1153,508960090381033489),(1154,414377898519330836),(1155,12684574812),(1156,81920126541909),(1157,127008962543797),(1158,515043812096705396166329892889),(1159,67077793423452),(1160,8412616117598292582454),(1161,67076383940677),(1162,103366375415972),(1163,136904701567189),(1164,972895731307806868),(1165,67623992074260),(1166,32989040254996),(1167,35737819324436),(1168,4169401056556357263385),(1169,4169432590550647251004),(1170,16712081472),(1171,106115557138606),(1172,6174695484),(1173,50583239688252),(1174,105559626096665),(1175,4169401060404647960601),(1176,9408947465916823994534),(1177,382835108740366361),(1178,11006255113),(1179,69825297104947),(1180,53332018872340),(1181,391858252256043033),(1182,572019281996030039),(1183,53332622876704),(1184,53332622934041),(1185,572010484829167686),(1186,222105711386670),(1187,69826572492892),(1188,123708547719253),(1189,6174507059),(1190,81915763957782),(1191,17114800192),(1192,122602056810528),(1193,314473646348514927369418973228),(1194,14942191480071398768646),(1195,50581561843732),(1196,30240126844950),(1197,88859885128365020432351286),(1198,972894631594008597),(1199,391843405627465735),(1200,117112149426308),(1201,1040455773166428295),(1202,47833453846550),(1203,391851654179504153),(1204,3691421716),(1205,3557179417),(1206,53332153114644),(1207,3691421721),(1208,609121813218970453612662358036),(1209,9224480046622218576019),(1210,572010485164728352),(1211,53332153114677),(1212,62870046267194771252543621),(1213,136905708183705),(1214,136905708200089),(1215,136904701567129),(1216,4362469401),(1217,136905708085401),(1218,46733606690866),(1219,17114800224),(1220,17046405180),(1221,67626274054214),(1222,33854018585804027250196524),(1223,136905707692116),(1224,16711139424),(1225,999917329071923353),(1226,67077793030189),(1227,127005875273881),(1228,1013420427815624852),(1229,83568588398613),(1230,15301746797),(1231,508960090515800137),(1232,139652338819167),(1233,1148554810352263394),(1234,864796143963750548),(1235,8523427196881681670278),(1236,62128917127200),(1237,62128917127233),(1238,5839167541),(1239,495453140528291910),(1240,4058752127208035762198),(1241,5839167513),(1242,4169432575156477435921),(1243,572024230469492830),(1244,5704925204),(1245,139650863194285),(1246,117657945956485),(1247,140203236188332),(1248,8523409190731657134287),(1249,1040455223679312073),(1250,972895730301067411),(1251,118209782145156),(1252,495453140528439334),(1253,136905708282057),(1254,8187977793),(1255,8523522101),(1256,4058752127208975163439),(1257,815232903663026213),(1258,1144046262788087982),(1259,38387490413869084560539692),(1260,55313042265356193239851081),(1261,116010624778388),(1262,972869339471618183),(1263,7969808689242353901701),(1264,554003234286264390),(1265,67077793423420),(1266,609136323133165828765366542398),(1267,508963939276062756),(1268,1085493418036633764),(1269,972894628239057046),(1270,468430991934283783),(1271,463922444504735766),(1272,1148524020133937318),(1273,9076811516241478590614),(1274,103366240837765),(1275,103366240018453),(1276,463918595878494230),(1277,1108012517093875847),(1278,7969952822025031950489),(1279,124807187701924),(1280,4169432575156343152648),(1281,124806717800596),(1282,135802303979668),(1283,68010047315149916877668502),(1284,9408852906269715513494),(1285,1040449723704950919),(1286,1031441424804364421),(1287,1108016912255041711),(1288,9408852906269715611798),(1289,117659959222405),(1290,100609542119447),(1291,4464621031974131597329),(1292,8523409146195126968405),(1293,544992186539229222),(1294,463926292795432998),(1295,1148524020133961878),(1296,8892344072204908544136),(1297,116558434312327),(1298,454914145604149273),(1299,1787969185918369801),(1300,72846304040972138493051015),(1301,30226466255621554296102916),(1302,34156176199688195116933124),(1303,69826371084375),(1304,136904701649097),(1305,8707894651365021622478),(1306,508962288129548305),(1307,34155881069802362142638084),(1308,9371972920119111884869),(1309,572004986733994039),(1310,7969817686545534091396),(1311,8522967767039405907993),(1312,100617461858437),(1313,9372026978707803414633),(1314,125357748330601),(1315,1080989268317249641),(1316,1080990369707925609),(1317,100616522317956),(1318,1108016365720871095),(1319,59377990410260),(1320,103366241173637),(1321,486445941139406884),(1322,27808430148951556166459412),(1323,1842020078028251140),(1324,4169432588350818648072),(1325,53332018757657),(1326,56826191711672146827321412),(1327,1787959290313760772),(1328,869291495843684413),(1329,4685981958111478079561),(1330,968384431072133268),(1331,3173083187703512612868),(1332,47832917008403),(1333,34088551653395),(1334,65289669037080275546341511),(1335,572010485097603104),(1336,127005875183763),(1337,3800421132488084480022),(1338,222652782518278),(1339,11006967847),(1340,69822679752751),(1341,328776518169952263),(1342,508960089911697440),(1343,53332018855968),(1344,69826572492860),(1345,614090803299736137216784990368),(1346,4169432590551452655652),(1347,4648867771589669011500),(1348,990910679573217301),(1349,6174507067),(1350,753723),(1351,9408965508355497582782),(1352,69827176046639),(1353,33853243727977340482420752),(1354,1040453574143418569),(1355,9076798001594171465878),(1356,30239858483222),(1357,50581897322528),(1358,67705454141011040175317017),(1359,6174548027),(1360,468430992672219143),(1361,468430992873758767),(1362,544994935452770340),(1363,30528771529027800646492180),(1364,3837386691975651647561),(1365,2271810629665761341908344792809481),(1366,486445941273698372),(1367,14610393316862055751712),(1368,33853944789819433645621292),(1369,69825297129531),(1370,1071983720276877513),(1371,126459139006569),(1372,990910129817288852),(1373,572024229395554336),(1374,57181383041069),(1375,69823350923296),(1376,486445941139210300),(1377,38386900045993434027507756),(1378,1040449725718405270),(1379,968378385771700374),(1380,69826370846779),(1381,8265123248502197600404),(1382,5704917069),(1383,33853944789827131569438764),(1384,1148550411634647206),(1385,571992890025566240),(1386,1085494518957400239),(1387,12684615772),(1388,9408947493957323702462),(1389,7969961829224622252167),(1390,108313707839621),(1391,3837377671030823395333),(1392,67076987953229),(1393,549710667369743584149977751590),(1394,8523368657784785150088),(1395,68916741670855888258367620),(1396,68916741666347340694462600),(1397,53332488609824),(1398,125906699346101),(1399,8188076097),(1400,1824027674583752780),(1401,1783495277937418316),(1402,1121518367771648213),(1403,508963939276161072),(1404,6510329888),(1405,138000857333908),(1406,6678266345769281429577),(1407,981902929958609095),(1408,968391031363379333),(1409,62126769414176),(1410,972891882211819653),(1411,972894630655205523),(1412,126452360945775),(1413,8191327264457543311495),(1414,8523395679932774531204),(1415,1144046262788169902),(1416,391853301903335431),(1417,3837386693622905561120),(1418,468429893161033801),(1419,5704744980),(1420,277331515718200808123054522372),(1421,1148541608158486613),(1422,6778691661),(1423,53198861120723673651134532),(1424,463906499438460975),(1425,3837386691972967055367),(1426,2089231806845254059076751080964100),(1427,62129185759292),(1428,4464566973385440542788),(1429,11006173193),(1430,15905554492),(1431,9076798001594171441305),(1432,88255422209552704338296836),(1433,454914145603756037),(1434,5172623582532897584992720542728230),(1435,67077457584181),(1436,1013431426489106636),(1437,123709890928846),(1438,572019281861550133),(1439,4685909879624235933721),(1440,69826572509278),(1441,1026944418219483221),(1442,7969898762884168753285),(1443,508963939276062780),(1444,4990042282926429514364092131991689),(1445,508962289404616757),(1446,8191327264458147291289),(1447,508960090515644448),(1448,7969961814377993674887),(1449,905307647540011140),(1450,69521167687169556727668870),(1451,609136020532996765652469596294),(1452,508963389319012425),(1453,972865490711117959),(1454,77077839584549018143350918),(1455,30225949719762040749342724),(1456,1085493419445756077),(1457,129757876101284),(1458,463922444504834121),(1459,129757876101316),(1460,9076770979996407218326),(1461,232759931426677612220204130308),(1462,161084493905996),(1463,1031445275377049801),(1464,16711868617),(1465,136904701649049),(1466,8449622216635707965641),(1467,4169432575156343218193),(1468,508966138433806372),(1469,53332421566496),(1470,52232909922324),(1471,9224480049372071608498),(1472,990910679573217413),(1473,53332488618009),(1474,53329870921750),(1475,436884899660742676),(1476,8523579457),(1477,8523522113),(1478,8302025742199402438809),(1479,125906699059252),(1480,8523368657784918950023),(1481,972888030699503764),(1482,8449581680390569533588),(1483,3689610048812018343940),(1484,1040457422299799716),(1485,9076770979996205965462),(1486,1031441426146336915),(1487,91268592312357),(1488,9408960992110882447510),(1489,35738289086496),(1490,8449622214436684669076),(1491,9076798002144061571207),(1492,8191327264457945718919),(1493,1013431426824708302),(1494,9076770979996205637767),(1495,436889297707253777),(1496,572010484829003831),(1497,1022438075987951764),(1498,35737685082132),(1499,1108016365720846471),(1500,35738289143833),(1501,69826572509246),(1502,4362469393),(1503,8449581680389965119635),(1504,127008962543780),(1505,9187491980683735875782),(1506,972891882211819673),(1507,571992890495352854),(1508,4685864843627626668057),(1509,131957301805245),(1510,9076798003793396162695),(1511,1040449724912705683),(1512,135805055565988),(1513,1040437629077045420),(1514,8523368653936427344008),(1515,53330676531260),(1516,4990042282019735149658621567631494),(1517,959350843269857414),(1518,53332018872388),(1519,1085497816351277192),(1520,9076798003793396162710),(1521,9076784491345178968159),(1522,8892344072204908527752),(1523,127005875273864),(1524,544997684097597508),(1525,7932955736241568268438),(1526,10847144912743133528070),(1527,752158319288533062),(1528,1148524020133838998),(1529,1031441426616492185),(1530,127005875388566),(1531,959366238378950809),(1532,139653010940109),(1533,136903493345433),(1534,98410317651988),(1535,110510717608068),(1536,968384431541919879),(1537,125906363785364),(1538,423386197419933718),(1539,2089249138005804045390101610545156),(1540,1144046262788145329),(1541,125907034923189),(1542,1040435979809603750),(1543,136904701452441),(1544,47834460635158),(1545,59379802447925),(1546,77077913371533560258347208),(1547,302086084451810955135031590918),(1548,1148550411634393254),(1549,38386715538020300621275180),(1550,118478567708927282362368006),(1551,127008962560183),(1552,140203236188310),(1553,4501514517922796085318),(1554,34155954870293305093595161),(1555,83569393803297),(1556,2576143348458843857203694242275334),(1557,53332018757692),(1558,8523620405),(1559,67076383744045),(1560,1013427028241260745),(1561,50581092057133),(1562,391858251249369095),(1563,616563056195096252048049643652),(1564,14832099388),(1565,4362584089),(1566,247727118711201797),(1567,977398225181523992),(1568,4169428079254102941764),(1569,1031442526463664276),(1570,8523595823),(1571,8486403093895547002934),(1572,1121513417351659673),(1573,69826371133527),(1574,6510215200),(1575,508960090381361169),(1576,29138735996936),(1577,684600475379048501),(1578,132506520682669),(1579,8449599694789079015572),(1580,8523413693230766022790),(1581,96768634192005),(1582,72543998803595785989046468),(1583,27808614629904193870594080),(1584,9076694401208206639236),(1585,972865490711117957),(1586,454892702778163205),(1587,454914145738465353),(1588,463918595274121235),(1589,51682885181459),(1590,4058752127208774099017),(1591,2292093044105448341195183530106886),(1592,391843405828882440),(1593,54432000286740),(1594,34154552728566126377877510),(1595,35737684877334),(1596,31133160660864922755940356),(1597,4649011904371877331020),(1598,51683154124822),(1599,247613700408777254503784169476),(1600,67075914219597),(1601,7969961813278951940243),(1602,8301994206003069091976),(1603,3763342978061292322820),(1604,6510157841),(1605,7248551996),(1606,1144037465621504206),(1607,64685390401004481809137736),(1608,75318694191124),(1609,69820151979125755559075862),(1610,1035927980860309638),(1611,2656412220204165152772),(1612,1013428673683046545),(1613,2140065532221906542598),(1614,136903627710647),(1615,4169459613798484222000),(1616,972865490711134343),(1617,7969817686545534173316),(1618,3431477246563149266988),(1619,6510329921),(1620,391847256132993049),(1621,572013781216305199),(1622,999917878961954963),(1623,13490077833),(1624,968389931113570457),(1625,4686022496006420889679),(1627,127008761372807),(1628,1783478785128718412),(1629,3726688205987186515988),(1630,100617327837351),(1631,140200014872726),(1632,696373),(1633,9408965508355497320620),(1634,572024230469156911),(1635,990909029500002437),(1636,38083524775852071021019158),(1637,391847256133115929),(1638,130857387729079),(1639,1144031961619898430),(1640,963883583378350217),(1641,81917307691044),(1642,20937105661722705870220209271324483606),(1643,9076766458802244731033),(1644,100061396803607),(1645,75264118773201901591314632),(1646,8523413694880100573360),(1647,4685972946511357853718),(1648,8301994206003068993669),(1649,7969952794534355206277),(1650,38387158331941710465277956),(1651,423386197419933721),(1652,3210048751038498021398),(1653,549493036447842323),(1654,16711868569),(1655,968391028141875336),(1656,7969961814378463568008),(1657,28715308994614063085436932),(1658,16712081504),(1659,391851654649405465),(1660,131956831363177),(1661,468429893160902701),(1662,4685936917166730846270),(1663,436895897461628953),(1664,9076622334260735811609),(1665,436884902143983641),(1666,2140056525022651785220),(1667,7248502869),(1668,135802303979684),(1669,1035941177416278183),(1670,1062975419295604903),(1671,90713736257586),(1672,34156250045217882449068076),(1673,8523710524),(1674,454911396825079828),(1675,572019281995767863),(1676,257522661627167865630718369801),(1677,572010485164728400),(1678,4685981954812607651913),(1679,382843355748802585),(1680,7969714099905612619911),(1681,1769943792292634630),(1682,247715573369307155),(1683,6678266345769616973897),(1684,549493033964593171),(1685,3959857188),(1686,572024229798330447),(1687,572024229798355023),(1688,3726625148993857298457),(1689,314465485176787228646323568644),(1690,6107603012),(1691,55531444805705),(1692,572013783632502857),(1693,25994598616594405698773012),(1694,1842033274382549031),(1695,68010268698601747599925408),(1696,7248535643),(1697,255033179546521786635035754500),(1698,1837530776884461600),(1699,7248240693),(1700,27203708975711765798461486),(1701,1080947480969519125),(1702,508942496182009901),(1703,508967238012370989),(1704,436884902144024601),(1705,391843405828792327),(1706,3763397025106856566790),(1707,1819489987813892140),(1708,2213847997219260760069),(1709,549501284328996941),(1710,1819524072808636460),(1711,67076048461901),(1712,8117540287059971874949),(1713,110512731095185),(1714,3763527634444456501268),(1715,554003234286264358),(1716,55313890842610679671480414),(1717,4169432579004298559535),(1718,17115575176317557277088818839498670084),(1719,468430992672546863),(1720,3431477246560934469638),(1721,7969898772232433369169),(1722,4169432579004164341805),(1723,1787975784867209222),(1724,508963938873499696),(1725,508942495712141344),(1726,123616465476733266517180420),(1727,69825297244231),(1728,69824827506767),(1729,67076987822125),(1730,16711688288),(1731,6107603004),(1732,136904298930248),(1733,7248289851),(1734,31435871794158843229233184),(1735,12684615765),(1736,572024230267854903),(1737,1031448572972146821),(1738,1040437629076947080),(1739,1040437629546848392),(1740,490943490231140372),(1741,6752310062980900307046),(1742,125352446664809),(1743,436899746759057433),(1744,125907034873992),(1745,125908377051269),(1746,106115691372716),(1747,1148544910854856869),(1748,1148518522441482390),(1749,123705863905296),(1750,8855464099249048592480),(1751,1837538475210555468),(1752,314473646016437503046470606892),(1753,127006882062515),(1754,98966248267911),(1755,302088200883787143912926838834),(1756,846776247694598291),(1757,9408695262138332397718),(1758,1013428127954141332),(1759,2028451434957481429006789376000004),(1760,50582702825532),(1761,7248511027),(1762,127006882062486),(1764,1010193228048634083570570797104),(1765,1842001386330562566),(1766,126451958292585),(1767,51131653275669),(1768,436896997912944662),(1769,38386715538020300755558444),(1770,1324114369768120326),(1771,680100174420918345),(1772,8522967772538641768473),(1773,6678387953955746127964),(1774,972888033719779463),(1775,1085473625350406279),(1776,98966247743509),(1777,127006345191602),(1778,125905893957768),(1779,792729752691744903),(1780,4685909879623900143638),(1781,69826370822199),(1782,75263897376242569917685912),(1783,7674777890300112208007),(1784,508962289069236297),(1785,1008889885857849365),(1786,328798508603834385),(1787,869298644213735591),(1788,132506520928429),(1789,90713266470932),(1790,1842034374364053553),(1791,124807321936022),(1792,9371981942711529709673),(1793,1035953272043544681),(1794,869299743725232261),(1795,810731505945059460),(1796,29139474259987),(1797,1085493419445952708),(1798,8449626720235536687237),(1799,17114603632),(1800,508963937866588197),(1801,292763115857379348),(1802,127008962683013),(1803,9076838540033634934916),(1804,4464621033075992297545),(1805,109413219483783),(1806,1031444175731146949),(1807,1040401339421220918),(1808,3837287601237500936200),(1809,69825095983126),(1810,117108257235078),(1811,66498890031626628768145559),(1812,436896996302168089),(1813,116011228913830),(1814,40133852315665),(1815,252556392589118862280223670276),(1816,8486511133005321936967),(1817,14905541203348301398060),(1818,1035911484024823841),(1819,53331481927712),(1820,436896996301938708),(1821,4685981958111276752969),(1822,8449599694789079015577),(1823,14905478154053365456928),(1824,62128917159968),(1825,4169432591651232735311),(1826,110621398517234025747955790),(1827,51130982113313),(1828,572019281995980887),(1829,824228557643063383),(1830,12885696545),(1831,8449568166842707026055),(1832,117108257234996),(1833,97311141625888),(1834,252559415088166880182555295750),(1835,802216581217963559589350285382),(1836,486445941138726917),(1837,1080973869852581973),(1838,8855337975369738035254),(1839,131954818097257),(1840,8855473066865884733464),(1841,8486403099393105141824),(1842,9371981927318366920809),(1843,8486403077402872586264),(1844,8855473088856117289024),(1845,8855464081656862548032),(1846,1463717709329129476),(1847,2398351474449956642822),(1848,972891882211803271),(1849,4058752127208035393543),(1850,33249297426088228964261943),(1851,38387232159450402956697625),(1852,81917978550294),(1853,4132331908230449299472),(1854,69825297080375),(1855,508962289740324937),(1856,9408852905719624179910),(1857,67076719550524),(1858,9076811516241478590662),(1859,83014805782536),(1860,1031432071169875988),(1861,3431445720263561363460),(1862,382835107532316680),(1863,74356280566225577106915463),(1864,9076811512392852299977),(1865,7379490354287904686214),(1866,819738705199775877),(1867,69273460908078),(1868,34156176064566460923658246),(1869,17593863946245),(1870,463918594066161671),(1871,1783476034336047136),(1872,1148550411634647175),(1873,292764215503224854),(1874,1837521980522872908),(1875,69827109462117),(1876,999917878962077875),(1877,792728653314195589),(1878,963853893275656326),(1879,35737819324452),(1880,35738289086512),(1881,65289853238753650522161189),(1882,51132525682734),(1883,314470321470442572765213671500),(1884,212951378718396210410770571270),(1885,28715308972093318854197292),(1886,50583239294995),(1887,14832607359),(1888,50583239622676),(1889,4990022472863264961743147158880390),(1890,1824004580007124998),(1892,982957640490018032547256713288),(1893,8302025743299115630788),(1894,53332622876752),(1895,62129185718355),(1896,62129185398829),(1897,6174449689),(1899,59379735519302),(1900,4169401060405856100425),(1901,74357239914028594649227399),(1903,67625804152854),(1904,572019282062991408),(1905,123617166570106059395383342),(1906,486444291267928137),(1907,7969952822025367265413),(1908,1148524020133961863),(1909,959370086871089305),(1910,9408911456361728368806),(1911,136904701550793),(1913,2292182187577074751467756854919223),(1915,8302007727800624390277),(1916,59927746158624),(1917,328793011515498503),(1918,3557064729),(1919,7584055341),(1920,11953940565911451246596),(1921,9076811514592278274198),(1923,990910679572979859),(1924,98417364869254),(1925,69823350890528),(1926,53332018831392),(1927,15034196175),(1928,27203708975718360653381641),(1929,62129320009796),(1930,544997684231839812),(1931,436884902009765913),(1932,127008962699399),(1933,118209782268051),(1934,2109620692288642715478819879559172),(1935,76775202269755489650253956),(1936,1144046262788145343),(1937,8523364153085176357047),(1938,4464621029226627653685),(1939,860291443818004616),(1940,963853888912793621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30446db809d0ab5 0x2114220837309a6 0x1c2c68d5f0846 0xe7c27f8e44813b) (w 0x31643b243738e56 0x14d450c894908b2 0x1da421182991686 0x18dc04e42999292)) (q (w 0x1de204ec4231b02 0x30a43b148459636 0x10ec396809d813a 0x360429c85590bae) (w 0x1cb631b8d5f0846 0x15642eb88f50139 0x357c2118d810a72 0x2d0c14c872d0c6e))) (q (q (w 0x1da442289491cb6 0x36bc1b9409d9292 0x161c04e87728533 0x2764a48769000e) (w 0xaf468981db1175 0xe7c31b8ee286e7 0x7260e481cc8e5b 0x73631c84b10c9d)) (q (w 0x1e82258c1d30a8d 0x21163d5879f013a 0x7fc2ed83cf1319 0x1fec41e851d13ae) (w 0x2526080800e91eb 0x20e631585351071 0x2e9a50cc0d704e1 0x35fa58dc6270a1a)))) (q (q (q (w 0x50c4504b4387a2 0xf3441e4c118282 0x37e40e743cf879e 0x358a614c61704a2) (w 0x7fc2b44cb58466 0x3c041c04d5f83ee 0xce46de4d638706 0x10c42768b749aff)) (q (w 0x302c42981b896eb 0x158441f4daf8306 0x68c66e85c29b6f 0x365e05c8d968b87) (w 0x35b26dec1850381 0x1241094d6d9642 0x257a024c1a9083e 0x102458241a98066))) (q (q (w 0x35124afc9c30427 0x2c16349820b1972 0x371e21884ed1719 0x92c06b80d118c1) (w 0x4c463188869d8f 0x1094213855a910f 0x284276ac4450882 0x284624580fd086e)) (q (w 0x1a82692ca751a49 0x48402d82250a26 0x1a5c34c8a750da2 0x232443d8a79128a) (w 0xa9415a80eb01ce 0xb540ae8b3f1bd2 0xad62bf8aac81cf 0x3652191c5950645))))) (q (q (q (q (w 0xfcc27046a18346 0x351427c84f5073e 0x167c67d8d1287e7 0x147c09e88a089c3) (w 0x4f627d84cf0976 0x1caa25dc4fb1889 0x38841c14cfb9a7a 0x1c9439386d9144e)) (q (w 0x8845de4d3d8b7a 0x227e0b0889e8443 0x29fa192c6cb0649 0x3b5c4594bbd82ba) (w 0x351610c8d029167 0x115a4b2c96504f9 0xae45934337866e 0x31360ab8c4c964f))) (q (q (w 0x3656610846d183d 0x174e2e988e90cd5 0x1c8c1cf85a11a0d 0x388677c8d129bd3) (w 0x14d46cb89fb18b1 0xd9c6e24c598c5a 0x3c6c011800f020e 0x3382083c1a3046a)) (q (w 0x5fc4cb4d619ac2 0x214012818a9b2f 0x2f9c11781e3070e 0x26fc0bf8d970372) (w 0x62e0d18c1f009a 0xff41c3c4e31705 0x73c47488d49707 0x11f42b7866a91ab)))) (q (q (q (w 0x365e1f785208adf 0x148a6e2c4cb1711 0x7d42b44c5f98be 0x7d66af82fb03e2) (w 0x3b5e06c80770265 0x137c28e83af0c95 0x3b8e03d8dbc9dbb 0xc9a778c2d30d2d)) (q (w 0x225277acb7d0036 0x1040d64f0189ee 0x29ea0d6c1b90382 0x17c7174a7b81d6) (w 0xe0c54c86030352 0xd0c6bc84650e42 0x337c6734e2f81de 0x93c6dc4cdf81de))) (q (q (w 0x3c1642581c09b73 0x1d8a795c9270ec5 0xec44894c0b9816 0x151618e85449227) (w 0x10d621a8edb074d 0xa5276dc53516c1 0xa5631f824505b2 0x112e4ff844b04e1)) (q (w 0x2b3a796c60b05e1 0x19741eb8859198a 0x62c05c4f2f8ff6 0x2e60d18c0d17ea) (w 0xcda0c5cf230729 0x4045c8433789de 0x1cc639887629723 0x1dd2791c24b17ed)))))) (q (q (q (q (q (w 0x15844764f318cf6 0x3cd605f82649e67 0x297a669c16f19a5 0x29e41004f37987a) (w 0x7e42dc81930403 0xaac5454f3985b6 0xece1d98b189517 0x206413f81f71a85)) (q (w 0x143c5f04d43847e 0x13bc0fe4f3b8c4e 0x36e25080db03fb 0x2d146418c01001d) (w 0xeac0758cf28943 0x4842138425002e 0x296c49f811b0a46 0x54426e80c11272))) (q (q (w 0x2a9e5758aa694b7 0xa7a250c48f0941 0x23a60e782e511d2 0x2bae06880fd14c9) (w 0x5a25a2cdf71b5d 0x252a462c181118a 0x252e4b582bf09c6 0x33aa600c2e31491)) (q (w 0x1041c84ceb8486 0xafc6894cf3809e 0x27d64fa87629b5f 0x1f2a482c0c71209) (w 0x1daa6fbc7d7013a 0x19fc3ba4f3d813a 0x10401f82849e7f 0x27147818afe9e83)))) (q (q (q (w 0x3d0e3178487020a 0x9920fec49303f9 0xaf46898f4583b6 0x2d165a28aec9e8f) (w 0xab44eb8ec915e5 0x148c4508ae10582 0x1f443e785310afe 0x13f427b84fb0c6e)) (q (w 0x3c462830e95e7 0x92c42d8ac7020a 0xb344eb865c918b 0x231457082c1055a) (w 0x1dcc3b885231142 0xb8c5a28af315ae 0x54431b810f046a 0x1c1c2d042e389ee))) (q (q (w 0x25021d7c3af080a 0x1d8c79f877505c6 0x10160388dde85c7 0x23d2171c4e305c5) (w 0xab409e88dd1dba 0x138c31b88a10582 0x1c1e40f8a64827b 0x2c2c6798bf9067d)) (q (w 0x40c145848f0e0e 0x2862462c24b0c5e 0x102c2614187830e 0x123c38388c506be) (w 0x3bac0c3862f0206 0xa3446c892705ce 0x92c31781030412 0xc1c57c42e78ca6))))) (q (q (q (q (w 0x1fec53088a08e0f 0x147c0a583070472 0xb9c32989a109c6 0x3cfc3b487630e96) (w 0x315a11cc2e30eea 0x8e43b742e38996 0x19d43bc42399e7e 0x8e63ba823905cf)) (q (w 0x472462c021001d 0x1a7444648f581f2 0x170a34ec5351216 0x14d456a85ef1852) (w 0x97c059880a8b87 0x133626680f48bdf 0x307c2668d950cad 0x195e29a81a310ae))) (q (q (w 0x215a2e1c5c310ad 0xd844d344918922 0x33342e186570172 0x2f9a05cc5350eca) (w 0xf8c1c48c091b4e 0x187c38d857319ba 0x26ec6f143618346 0xcfc1ac45c38c2e)) (q (w 0xc0c2e1823b137a 0x199c2ea83a10346 0x8ee30b8a0f1bc6 0x1c1a19fcbd30d0d) (w 0x6fc040876f1342 0x22a40d186670476 0x3d45188c0f0c3e 0xd8430b8de3193a)))) (q (q (q (w 0x26fc19f40f590ae 0xe245f381bf03be 0xd8430b80f510e6 0x3d60d188571462) (w 0x185c38d846d0999 0x3084333828703bf 0x8ee42b81a30c3e 0x187c14381df0509)) (q (w 0x1a1a0efc8570346 0x2f0c4e380230606 0x3c841f381a30c3e 0x1c6c30b8bf50c2a) (w 0x8ec0ef820f13aa 0x152219fc0b901ea 0x37c43d243598632 0xd863d4879d0f42))) (q (q (w 0x5bc3b883590ed1 0x1254297876b04d2 0x68c18182050d0e 0x275438d86170c3e) (w 0x215c0ef823b041e 0x3ac21acc0b901ea 0x3d410a81df059a 0xd843cf43898ec6)) (q (w 0x1a1c24a83590712 0x215c0d1861f0606 0xcfc05c80f50476 0x79c1828090867f) (w 0xa5c29540919376 0x28404881cf031e 0x6fc01f8085001e 0x68c19f80230372))))))) (q (q (q (q (q (q (w 0x2fd479083e9161e 0x83c4ea871b0c2e 0x2e407a823b03be 0x1cbc01389788047) (w 0x3fc35081bf001e 0x265c53881270252 0x1c6c30b8bf50046 0x3c844ea8b0f07d2)) (q (w 0x215c0d1823b041e 0x8e05c80f503be 0x6fc013808d0e5d 0x49c0948c610d42) (w 0x9e0d1899714e2 0xd843cf84950d0d 0x42c05088690712 0x187c0d1830310ae))) (q (q (w 0x9c07a81df040a 0x11b41b483dd07ca 0x3d442b81df009a 0x14a40b540858c3e) (w 0x3a4c0488bd3003e 0x187c01380850372 0xf741d081df0346 0x215c236836907ca)) (q (w 0x115200fc04d01ea 0xcf453884a91e1e 0xda41d08857001e 0x5f44cb402781ea) (w 0x2840134085937a 0x330c3378085001e 0x11b43078615003e 0x173c407846f009a)))) (q (q (q (w 0x215c01188730ae6 0x2e430f81a301ea 0x1654772401f8eca 0x9e57881c28047) (w 0x2bd4042c4f30a41 0x24615b86ce811b 0x1a6a05cc4e91449 0x19e400f40f58b2a)) (q (w 0xd0c22e410b8ede 0x14546f6412792a6 0x7a094c7650216 0x12443b2416b924a) (w 0x10ec09441df8eda 0x2304505800e8253 0x1d940d18f1b0496 0x79c629876283cf))) (q (q (w 0x77c094816b0216 0x77e14e876a8253 0x42a094c1290eda 0x4a609487651186) (w 0x136c4d08c270a3d 0x2dc47778c0f0ed6 0x5ac00f866d0216 0x3a0c3b5410b8252)) (q (w 0x20ea094c6370566 0x42c3bc416b938e 0x1ab200fc01f0cda 0x354137410b833e) (w 0x13d463e41e7849e 0x8ee2ca881a841f 0x113a14bc5ed0aa1 0x112a181c42f0906))))) (q (q (q (q (w 0x15445e083351796 0xb4c6a2433f8a6a 0xd660ae83f30d9e 0xbf21b0c66d0ee9) (w 0x57415b8361043e 0xda61678784843f 0x87c00f815d06b2 0x1de43b3866d0eea)) (q (w 0x1a7210fc7790ce2 0x119a1acc535116e 0x1472079c0f30692 0xf7c1cb4389899e) (w 0x1d2a1cbc395083e 0x346a1eec61f131e 0x18dc32580a90bbe 0xf7426d86710ef2))) (q (q (w 0xf7e6c28f310eda 0x37821f2c4d90edd 0x24741ee88b10946 0x1dbc3b182b3003e) (w 0x1d546f8875887cf 0x22c416583590fbe 0x10ec30f863107ce 0x1dbc1f285d707ba)) (q (w 0xb2c5b9874e8597 0x1472165c3df0ede 0x21fc0bc86b51972 0x136c1598957019e) (w 0x166c2ca85990bbe 0xacc26d86510152 0xacc450877906c2 0x1dc21f2c3dd09b6)))) (q (q (q (w 0xd6426d87690046 0x22843bc866d06c2 0x1d8c1ee84db0876 0xb2c45884a507ca) (w 0x1db41ef87670572 0xb2e01c8eb88047 0x9ea011c0230e95 0xb2e11f827d0596)) (q (w 0x1d2a1eec00b1d29 0x2c32011c02312fe 0x3f458643df9292 0x136c4a343df87be) (w 0x2b0475980f487cb 0x9ac3b143e78b2a 0x16544e98a8487d3 0xa84615441f89b6))) (q (q (w 0x11be26d8a5d08db 0xe5a248c0ef0ed9 0x7a1cbc03f0096 0x19e425444cd9b22) (w 0xd644588023021e 0x1332254c8b10ec6 0xd643b144cd8c6e 0x64465445219162)) (q (w 0xb5426685ab0ae6 0x1f3429089a30ef2 0x187c254849f0f46 0x14d44588023003e) (w 0x12a424686dc8953 0x1dba254c8b10ec6 0x22c2266c8b10912 0x35c447945219b12)))))) (q (q (q (q (q (w 0xd241a184231a2a 0x3bc23285210046 0x148600f80230846 0x23444f382a113ed) (w 0x14a62c583191246 0x14843d886790fa6 0x1486458849f0ec6 0x18141228cc50d9d)) (q (w 0x23bc37b839f0e12 0x213451d84ff1902 0x1f943bc863705aa 0x7c2ac86790cde) (w 0x14843d287cf0846 0x148626684a90ede 0xe7c35c88ef02ed 0x162c3008b150a8e))) (q (q (w 0x162c2a285950c6e 0x13fc13e86010b2a 0x1de416a884d0a02 0x1ebc33c866f0f8e) (w 0x1efc3e1849f01de 0x1334290879f0f82 0x22c4011801f0952 0x1e8c24487a08953)) (q (w 0xb541508bb88a43 0x125400f80230f46 0x2eda2a2c8b10952 0x14ac06e800f1002) (w 0x1e8c085854510ba 0x19b43bc8637003e 0x1d8c45884a9092a 0x1514135452b8c3e)))) (q (q (q (w 0x1de429586171cf2 0x3bc3d187630cda 0x7c01184830f9a 0x22c425484950fba) (w 0x47c02c8c7484d7 0x1f3407784990f66 0x53c135801f0906 0x12a424a87a30046)) (q (w 0x8c61d82d31162 0x22c424a87a3003e 0x1dd2135cd850952 0xd643b5877107ca) (w 0x1de433d826b1162 0x1f4a1f2c7630ce2 0x8c1f284831706 0xf9633d826b1162))) (q (q (w 0x544254c4e312e9 0x8c1f2852b843e 0xe8c3a243e584d6 0x60c14b81b28747) (w 0xa5e3b1826b0a6a 0x1e942a2c63715dd 0x151c26e8a248a8f 0x15262a2879e8a8f)) (q (w 0x120c6ec85450f41 0x19b43bc85470a92 0xf94458801f052e 0x1df214bc26b0046) (w 0x1a1a2a2cd4b09ba 0xf9413585478a2a 0xcfc1ac4549852e 0x60e3b188b10306))))) (q (q (q (q (w 0x1e843e98b270f9d 0x2c9c49087c2867f 0x1f942a287c686b3 0xcfc241810f06b2) (w 0x8c329821f0306 0x9ac1f282970a92 0x2e43cf43599162 0xcfc24183590f4a)) (q (w 0x1524329821f0306 0x9ac4588023052e 0x16cc44a40b987ca 0x9ac29580228307) (w 0x22c4246876c84d7 0x2e605c876904d6 0x239a135c2b11049 0x17c463429782a2))) (q (q (w 0xf44360827c867f 0x8fc2ac846508c6 0x8c07780b906de 0x31c49c4359803e) (w 0x127c01187cd0f7e 0x2e4458848d0932 0x3bc1ac827e87cb 0x7c05c823f07ca)) (q (w 0x243c79843598046 0x1efc26d8cff0f42 0x127c05c80230f9a 0x17ec458848d0932) (w 0x108c3b543e586b2 0x22c424c835907ca 0x87c2d58c4a86b3 0x127c3e087c30366)))) (q (q (q (w 0x8c1ac88b10932 0x1c2c2c880a8843f 0x201415e82ab0d92 0x87c665827f03ee) (w 0x8fc2ac863101de 0x2e41b78023003e 0x22c4246876d06b2 0x87e798879c8153)) (q (w 0x2e40118cff0ecd 0x136c063877c86b3 0x28cc1e2830287cb 0x3c0528e1d074e) (w 0x120c2178e150f06 0x14ea052cf190a6a 0x1a1c2d3857504aa 0x95629a85ed108e))) (q (q (w 0x10dc12a8d0f0aa1 0x7c05c823f001e 0x95629a8f190152 0x6142a885ed116d) (w 0x29412a81b30a6a 0x2e43b382b30a2a 0x132c04640a58366 0x8c05c815d1696)) (q (w 0xd843b8876907fa 0x2a400f82d50ef2 0x1d9c052876b1aa2 0x23605c802306b2) (w 0x1dc401183e50171 0x2a43b489170ed6 0x18dc6fd88f8814b 0x31c26d86710ef2)))))))) (q (q (q (q (q (q (q (w 0x8c05c801f047e 0x245c3b580a50a6a 0x64460c408d811a 0x1db404684cc814b) (w 0x2a6513811e811b 0x2320d9c6cb0dcd 0x264212ac0230a56 0x9546c287671792)) (q (w 0x8c04680b9003e 0x8e15f864c803f 0x23615e81970c99 0x3c2c450814304bd) (w 0x344205cc2b9047e 0x50e2f385eb075a 0x1dca0cbc66f0ef1 0x345c3b24255803e))) (q (q (w 0x251c26f863c86b3 0x18dc2be85311a5e 0x108c5ee43ad8b5a 0xf961678ef0878b) (w 0x3a4224fce1d089d 0x395a266c621085e 0x2502295c5950b32 0x167437d453b89f6)) (q (w 0x32461a86931016 0x19442fd8639016e 0xafc619864f123a 0xf2c4c54545847e) (w 0xf2e15f85450c9e 0x218a2a4ca991ad5 0x29443b1457584a6 0x169e30884528b23)))) (q (q (q (w 0x170e02f80c30239 0x1b822e7ca750d99 0x1cb22efc7fb1836 0x37ac6ad850105b6) (w 0x18dc517883d1092 0x17fc65d89328bdb 0x3572308c0c70c02 0xb5440a461f9c42)) (q (w 0xc8e19187628c7b 0x365a32bcc691e21 0xacc4ab466789f2 0xe9428784c48d37) (w 0x93e1278762898b 0xcda34ec4cf0a3d 0x34ca19bc49701b2 0x1a862ae84670e42))) (q (q (w 0x1ab62da8a910bd1 0xaac1208a810bdd 0x25aa360c637132a 0x1b0436486930486) (w 0x265435083770d5a 0x163c1ed80590c6e 0xd1c2c38e7686ef 0x53c05f8e128d43)) (q (w 0x2cdc0e985188d97 0x14661578ef905fa 0x1b7648983f70709 0x1d8a0bdc17b0ec5) (w 0x9b43b1426984d2 0xa36146876284db 0x1d8a161c2c30ec5 0x9bc3b142c5858a))))) (q (q (q (q (w 0x9c6138876284df 0x1d8a06fc25901bd 0x3543b140d181a2 0x35e06b876281ab) (w 0x1d8a06ec0dd0ec5 0x92c3b141818302 0x93612687628497 0x63a0c4c1890ec5)) (q (w 0x9640f2418f84b2 0x99e133876283cb 0x1d8a370c82b0ec5 0x24543b146e7910a) (w 0x2ae12c80aa8e0f 0x1d8a384ca1f0ec5 0x23ac3b1470b93fa 0x1cbe4d287628e43))) (q (q (w 0x1d8a104c2090ec5 0x27fc3b1474593be 0x1f7e50187628f07 0x1d8a400ca410ec5) (w 0x2b1c3b1480f9112 0x15e62bc8762902b 0x1d8a40dc8230ec5 0x2e343b1482390be)) (q (w 0x2b60568762904b 0x1d8a40fc81f0ec5 0x2c043b1482b97ee 0x211e60187629077) (w 0x1d8a420c8410ec5 0x31243b14857940a 0x218e641876290bf 0x1d8a434cafd0ec5)))) (q (q (q (w 0x96407146fd8dfa 0x21ce467876281c7 0x1d8a442cd090ec5 0x36a43b148899a4e) (w 0x22566ed8762911b 0x1d8a386c2590e19 0x36843b144b98972 0x22de57687629163)) (q (w 0x1d8a460c8f70ec5 0x3bac3b148c39b26 0x233e6d18762918f 0x1d8a468c2591c0d) (w 0x3c1c3b148eb986e 0x23de583876291df 0x1d8a42ec85d0ec5 0xbc43b1490b9dd2))) (q (q (w 0x6360c6876285e3 0x10e2487cb610ec5 0x9646da443984b2 0x2456506876284b3) (w 0x1d8a48bcdc70ec5 0x276c3b1492395f6 0x25067638762924f 0x1d8a4a4cf230ec5)) (q (w 0x30043b144a18942 0x25e6796876292a7 0x1d8a225c44b0ec5 0x61c3b141e783ce) (w 0x25fe6dc8762830f 0x1d8a4c5caeb0ec5 0x3b6c3b140db81b6 0x107e20f8762931f)))))) (q (q (q (q (q (w 0x1d8a237c46f0ec5 0x180c49945298a52 0x1d8e00b80150886 0x19743fd83d70a05) (w 0x2d0c1c149918c6e 0x297c08e4997879e 0x81e29a82069347 0x35041488a911a91)) (q (w 0x21246898cb30bce 0x179e31b8d5b107a 0x14722a2c4e30a89 0x138c2a284f90796) (w 0x1d744378b468797 0x93430d45458eb2 0x8843a0486f8c86 0x269e2438ae4934b))) (q (q (w 0x127e23f842f093d 0x208c0c686151729 0x23dc1c783990086 0x26f63ef85529377) (w 0x2424dfc24d039d 0x2ffc1c84091854e 0x201a153c00f06be 0x30c2403c42f0902)) (q (w 0x2e0400749d3885e 0x2756243842f15b6 0x3d0a4cec99d1b5d 0x210a4e9c9d513a6) (w 0x1dca421c487085e 0x27043b949d59386 0xe9a4edc42f090e 0x10bc61889db13aa)))) (q (q (q (w 0x27cc050810893ab 0x22405183a693b7 0x121c3038b8111a2 0x1aa051c843085e) (w 0x3c303c48706be 0x1054296867f02ce 0x121c477883b09e6 0x1dd478a877093bf)) (q (w 0x277c57a877713cf 0x10bc243844f0622 0x277e27989d516de 0x277c12c80a313b5) (w 0x11e24edc9d309e6 0x10d40848f0315fe 0x2245034435890e 0x59a4efc35f090e))) (q (q (w 0x1054296867f0c0e 0x2d043bc4167890e 0x277c23881670eea 0x10d43138b81001e) (w 0x27544e9842f090e 0x2f820b3c9db1086 0x2241d385090146 0x121c00688ef0142)) (q (w 0x277a051c1671086 0x331c069800f0202 0x121c22880a31086 0xaac6a140a3885e) (w 0x9840b98175123a 0x1dc43a580bf047e 0x59c769874c82cf 0xfa4150898882cf))))) (q (q (q (q (w 0x142c07281671d52 0x132c04a8aff100e 0x3f40508c43090e 0x3d0c27683a70112) (w 0x27043b980a309de 0x13bc27683a7090e 0x1faa0b3c42f0146 0x5ce3f787e3128e)) (q (w 0x251c3f3832f18b9 0x5d640387f10fea 0xe461c888bf1189 0x10d6217832f172a) (w 0x5d21c8c44d0721 0x114c188843513ce 0x10d41c88173085e 0x142c4e08e910c12))) (q (q (w 0x102457f84cd100e 0x132c2178487074e 0x59c05184ef09da 0x42401f8a2082e7) (w 0xd5c044817302ce 0x10bc748862f090e 0xe44410800e8113 0x2245d48357085e)) (q (w 0x59c05184870a16 0x13bc1d38173082a 0x3ada044c0a309da 0x228442487fb09ae) (w 0x28c27588a08147 0x324c23340a38572 0x3bc51f8659180a 0x5ce0eb84b082cf)))) (q (q (q (w 0x8ec546801d1a09 0x21220bac59514a6 0x183413643919836 0xcb61968e0a886b) (w 0x193c59b83b50b41 0x2aec42c444d8566 0x11c6387855688a7 0x12c61cd8b191a0d)) (q (w 0x2022266c23d04d9 0x94c42543e587ca 0xacc21e8c2a8a5b 0x233221ec4db0d36) (w 0x2e5a303c1fb03fe 0x30cc328863b0b2a 0x17f4326460d8c9e 0x19661dd84f08c9b))) (q (q (w 0x1f9e15f84e312ad 0xcbc2a783bd0729 0x1e421886150936 0xe9a03ccbf3173a) (w 0x2dd4277840914da 0x3c0378e3d065e 0x126c03c8ee7173a 0x4d404581be877b)) (q (w 0xeec026804f0836 0x1bc5f983951e1e 0x3b9c5ce800f077a 0xcbc03c8e3d0936) (w 0x22e5a9839880df 0x132c3b783070a45 0x22c20c841507da 0x1e471e8b9d1dce))))))) (q (q (q (q (q (q (w 0x1be197849b00de 0x1f5203cc94b0ea9 0x31443ab408b8c66 0x55429143bb8e7e) (w 0x10641dd806f1296 0xe3c02983ed082a 0x132c037832f072a 0xe5605787e6871f)) (q (w 0x11dc2788431172a 0xe3c22c8f0f06da 0x227409043bb8a2a 0x310a1dec1510a46) (w 0xef43aa43ed872a 0xcbc1dd83ed1e52 0x3bf21ddc4cb00de 0xdb45cc83bd82de))) (q (q (w 0xe3c03787571e1e 0x564090438f8776 0x2efc05780530102 0xe3c38b867f001e) (w 0xe3c38b807b0e96 0x164c011438f80de 0x18243f0854f0c6e 0x10bc1978a97103a)) (q (w 0xef44f440238112 0x234401184bd09e2 0x1bc3ab8c4300f6 0xef61dd838f0112) (w 0x8e62180a10045 0xa4050cbdf0aad 0x196425e8023001e 0x310c04483bd0732)))) (q (q (q (w 0x8e19783bb071e 0x1c4196871709e1 0x96421c8b950c2a 0x8e037832f0046) (w 0x18542198e0d01bd 0xcbc011844f08ae 0x102c727402380de 0xa621983a7001e)) (q (w 0x37e46186151035 0x96666c84910f21 0x13c23885f3037d 0x37c0078e710086) (w 0x3774197802311ee 0x8c47b80df001e 0x30b43874023865e 0x21fc05782e28087))) (q (q (w 0x37e19782b31d12 0x37c171c6750ecd 0x10c3bc870f02de 0x8c197838d0142) (w 0x28621883a68087 0x3c42a81a10f25 0x224c0e08ee302de 0xe3e74487a3046a)) (q (w 0xeee03780bf0ead 0x10c1c6832f071e 0x124c208840b0142 0x2f7c238438f8046) (w 0xe34197838f0e1e 0x1a3c77e438f8046 0xeec74487a3046a 0x124c0378757065e))))) (q (q (q (q (w 0x164c41643bb8046 0x1c3c23880d503ce 0xe3c1c6832f0776 0x104420580a10086) (w 0x1c46f740438046 0xf846618c94871b 0xe362e3838d0726 0xe3e01184930edd)) (q (w 0xe4c020803f051d 0xe4e0268e8e851f 0x155a1ddc24f0c35 0x23720c4c5a50312) (w 0x164c1c783bd89c6 0x23b46db8ce487db 0x104627d80ef19ce 0x10443e88cab1649))) (q (q (w 0x177a208c23f0186 0x13ec2148d2f1dba 0x26420887550eb6 0x18dc1b98d2b0c0a) (w 0x11c411f885504ba 0xe3c011848100de 0x5bc2a7852f16ce 0x26619783ed0aae)) (q (w 0x370c49d85171219 0x3bc673827f0c06 0x10463048ad887db 0x106e0b78eaf0e1d) (w 0x10e601184810ed9 0x6ea238c4910e95 0x2e1c3b38053046a 0x9f223bc0af023a)))) (q (q (q (w 0x132c6e186511d2e 0x6440c984771766 0x11c43a5877307da 0x26402185570b26) (w 0x12041c784390a6a 0xfb6197806f0046 0xb8e1f6841b05c5 0x26617180990ef1)) (q (w 0x1c3a014c4310051 0x10e404c88a70796 0x79446b4099871e 0x12f426086750b92) (w 0x155a0f2c2ef0c82 0x1bc3a542e3965a 0x16ac625876c87db 0x8d446e85930bee))) (q (q (w 0x10c01184810ef2 0x106e2658675071e 0xa1a06fc0df0f15 0x15443344399a1a) (w 0x3a6c28f83cd1526 0x83c7048523023e 0xe9c1d4807902a2 0x37fc2fb80e50b8e)) (q (w 0x37c17781e50872 0x182430b816f0d0a 0x1bc1b7854f0aae 0x10c24984810bae) (w 0x315422384cb0132 0x106c1c783ed065e 0x192a02ac0230932 0x98203cc4cb0c6a)))))) (q (q (q (q (q (w 0x153430d823d017e 0x164c223816f00f2 0x1e601183ed00aa 0x1e431488dd0ef1) (w 0x111c265809901be 0x1542c9841b0046 0x56428f407982de 0x171c0408cc309e6)) (q (w 0x132c0f283a7071a 0x24b428f40df8c1e 0x132c24080df1342 0x37c609878a81bf) (w 0x168c03c8b99114e 0xfb420d80550b26 0x10c011832f18aa 0x1562658099071e))) (q (q (w 0x8c02a8449108d 0x1d9202ac0990eca 0xe4c14740798132 0x37e1ca838e8133) (w 0x229c19681850051 0xcbc06f8bb318ae 0x1e4423802980aa 0xbbc667877880ab)) (q (w 0x164c1de40df859a 0x18a42a7877902b3 0x26441141e58c12 0x62402180df03ca) (w 0x154240824b065e 0x8c03c8029071e 0xa606a800e8047 0x9c2021c0d504d9)))) (q (q (q (w 0x271c40a40559796 0x310c41d802880f3 0x2dd420489ba8053 0x278204cc32f0926) (w 0x37e328864f0bb6 0x16bc1a689af08c1 0x13ec41f418989f2 0x4f627d813c83cb)) (q (w 0xf9a147c61f05ed 0x3bc16e432d8542 0xa6421486e308c6 0x2afc2294299915a) (w 0xbf426f84cf03ae 0x228459b815d04ee 0x3b320ebc6370566 0xff470c438d87fa))) (q (q (w 0xe4e1f885e4871f 0xe560638d991209 0x359a165c0c70595 0xea62d686ad0cc6) (w 0x5e4212831316d9 0x24142208445003a 0xe440c43bd818e 0x17f461943ed919a)) (q (w 0x109616a8bd68837 0x28aa21cca791289 0x10fc22083ab018a 0x11141d58a54887f) (w 0x111e452826e8757 0x9ba224c5bd0ac5 0x7742a54453815e 0x1186324844483bb))))) (q (q (q (q (w 0x11c62748cc110d1 0x9c223bce510ed5 0x16ac1f544918302 0x12660c0800e87d7) (w 0x3952260c3ed1aa9 0x1611f8005012e 0x35b413c842b13f1 0xb44478978812f)) (q (w 0x14be4a48e51104a 0x139e16d84e71199 0xf3c2db850107a9 0x152e29a8df887ab) (w 0x15363a9838d0ea1 0x2e5a2b1c95d0c9d 0x22ec064813f052a 0x22841b984e7123a))) (q (q (w 0x12aa09fc2bf0c6e 0xdcc71945a585aa 0x136c3c745bd85b6 0x172626d876a8b8f) (w 0x15da2efcd470d99 0x1e422f9c57316ba 0x17de3c9878f013a 0x318a307c35d1d01)) (q (w 0x2aba30dc48b02ca 0x46c71b805f14be 0x1dc447461f8242 0x2445488ad28d0b) (w 0x134437b839f051e 0xa3e31b815f07f6 0x1dba347c0d70921 0x186e3b680d70c36)))) (q (q (q (w 0x122c0b28863001d 0x186e3b6861b0ede 0x3282371c13911d1 0x4043b781650916) (w 0x9b230dc76d0c36 0x1cfe0688717849e 0xe8a0c3c2c5030d 0x834335425784ae)) (q (w 0x248c2358f2b0612 0x1dc631849105ca 0x40400781870302 0xdaa0c3c62701fa) (w 0x19ac23e85cd0ba2 0xc1c28f420d8c4e 0x131c09d43a389e6 0x3cac17f83a3041a))) (q (q (w 0x3c05684370586 0xb94187413b8942 0x4ec138817b036a 0x4b4036807700fa) (w 0x14da096c4e3030e 0x934313886f0ad6 0x844028413b8c86 0x4ec30a8469196e)) (q (w 0x14632186270cd6 0x14209cc50f0271 0x4e41268269035e 0x302c1268643053e) (w 0xb92028c30f10a6 0xc246f341398dce 0x4e40288f2b04ce 0x3c080806d026a))))))))) (q (q (q (q (q (q (q (q (w 0x14609680d701a2 0x11d2096c2570a45 0x4b209cc3d912a2 0x48c09c412d8296) (w 0x123c4c5814b01ae 0x3c18584908273 0x262c09c8a650202 0x138c0288161025a)) (q (w 0x4b61ec886a80a3 0x20c43c88b10302 0x14209cc98b091e 0x1463b6861b0cea) (w 0x1fa43e588f30f79 0x1dc209dc8a11252 0x138c3b4876b10d2 0x6c409c88790e1e))) (q (q (w 0x61e30d876d0a2a 0x4e43b48c890e69 0x1db403e85150362 0x1a0209cc1870c36) (w 0x14409c86310a2a 0xeb43db40518c36 0x61e31086328273 0x1db40288ced0eed)) (q (w 0x6be081820880a3 0x34820dac3d908f1 0x172444a420982c2 0x8363e087c30f8e) (w 0x17243ba88950ee1 0x83610680071b5a 0x832108c6710eed 0x19dc33a81b1171e)))) (q (q (q (w 0x1dda108c21100a2 0x144531826784aa 0x215c4c18768853f 0x1de43b7829f0eee) (w 0x83214fc2110eea 0x2e3c028829f0362 0xbfe79e8776853f 0x19f40368c8500a2)) (q (w 0x12441f4824f001e 0x52c0f6429f853e 0x1fec166830f00a2 0x268411a81b10ed6) (w 0xa7c3b7805108b2 0x19fc10887790422 0x5944cc4211853e 0xe8e04e8776853f))) (q (q (w 0x116408686fd05fd 0x5945ad813100a2 0xbfa14fc29f0cfa 0x19f4028829f092e) (w 0xeb6183876e853f 0x432234c29f0edd 0x834387880f1bce 0x14422c81b1094e)) (q (w 0x19c41858309053e 0x1ddc10886751e56 0x138c4c4410d8ce2 0x11a408682110542) (w 0x21d4400888e821b 0x43608682111e56 0x4347288f3d00a1 0x19f41d187868363))))) (q (q (q (q (w 0x6c60d8810d00a2 0x1a106c4770219 0x25b43b742118b06 0x6c4106810d015e) (w 0x33b43b6405180a2 0x6c65b88768821b 0x432106ca630ed1 0x4365a08d8509f6)) (q (w 0x1e3214fc5631239 0x952185c79500de 0x1de2086cf31021a 0x43608683a38ce2) (w 0x1e32234c2bf1915 0xf643c987371912 0x189c5d68b6917e2 0x6da235c00f0202))) (q (q (w 0x3694180847782fe 0xcf409a8765050a 0x2fe41ec8c8d089e 0x2e9c5d68b691736) (w 0x4d40b2820908d6 0x826677800f0202 0x826104862f0ec9 0x144180c0af12d1)) (q (w 0x82610481010266 0x33a219ecbcf001d 0x15c42b983410322 0xd04052446b81de) (w 0xb3467b8281014b 0x1704077846b0822 0x212c17644118c4a 0xa4456442ed94e2)))) (q (q (q (w 0x11ae1eb898c8523 0x12462fe89371b22 0xbdc36581f30e29 0x48408d82fd0066) (w 0x2c5a253c0bf0562 0x7c3e844c78182 0x158e0bd81c08a1f 0x1db22b5c1530e69)) (q (w 0x53c3a542ff85fe 0x1706613876e8ae3 0x1dac2e8c09d0ed9 0x128c24582fe8bfb) (w 0x1cc39a42ff892e 0x4dc07d800f02a6 0x1ce0a5813116b6 0x38409a80670ad5))) (q (q (w 0xbfc0398e51103e 0x55c3b740678296 0x92c42d406780ce 0x19e033857080e7) (w 0x1da2070c0890ed5 0x17c1bb42ff9152 0x2a8408e437788be 0xc4c37d8ed5144e)) (q (w 0x11145be8b59084e 0xc4e2c78c730882 0x114a213cd9f0e99 0x136c61584450542) (w 0x128e028874a88a7 0x336a0e2c01f0389 0x15f4721456b803e 0x131631384c48ae3)))))) (q (q (q (q (q (w 0x2742024c5c50091 0x16d40c145c58b72 0x14be028852e8307 0x22aa2f9c6250be5) (w 0x18942b7461b8afe 0x9de31b82768adf 0x17821a6c34d07a9 0x161c18b43d58b32)) (q (w 0x17860628762862f 0x154a2f1c5310bc5 0x123c46d46438e1e 0x1a0612588c68cd7) (w 0x20dc615825b0ef9 0x347a12dc31909b6 0x31c1ca854308c2 0x11860d18284872b))) (q (q (w 0x39ea365cf470641 0x7ec24846e79522 0x124613e8281048a 0x148c1e681cd18bd) (w 0x2bc1508ec08dfb 0x1d563498e9e8e2b 0x1caa3b1c5e31626 0x1d430d84291afa)) (q (w 0xa6203acc69068e 0x23b476e8e7d07a6 0x2ec43fe84bb1896 0x124214cc63709f6) (w 0x18dc16a8d911b06 0x205c1a38dd487a7 0x1afc0798c0508ce 0x12460778e230df6)))) (q (q (q (w 0x101a25dc58d09c1 0xca42c7837f1c5a 0x2fb400084bb1ac6 0x9f45138c1b0d42) (w 0x17fc215842308b6 0x1bec37486bf0c06 0x124427d80ef1c46 0x47400a826084fb)) (q (w 0x3c6c007437f8186 0x180c6df440780ee 0x110c1d883268857 0x12ee20a89a6864f) (w 0x13860de8e051819 0x129a3bec62f19ad 0x129e05f82b11ab2 0x37fc14289731495))) (q (q (w 0x53c25347878c46 0x3b1475e8698894f 0x1d6c08687a68fcf 0x182c04547f1803e) (w 0x13bc3ea8495089e 0x10bc765408b866a 0x1f4c2c787b08c17 0xee400785a31ce2)) (q (w 0x1854219854f1c1a 0x1f4a1dcc335089e 0x161c2c787d1182a 0x22c1dc84930f62) (w 0x13bc19a860b0742 0xe4e2d783928117 0x1bec37683f11cad 0x17c02c8a270416))))) (q (q (q (q (w 0x24ec2af89588773 0x1242219c5ff01de 0x166c15685b51586 0x228446e85ed0b32) (w 0x1d9472f87750ed2 0x157e33b877889df 0x1cb437b82450ca9 0x13ac753849104fa)) (q (w 0x16d42d9876909de 0x397c71187750bda 0x1db433f855f0eca 0x9f633e877704b2) (w 0x4fa277c67d0eed 0x1de409fc7751d4e 0x13bc33f874b00a2 0x2d8a13ec67704fa))) (q (q (w 0x9f43b245a382de 0x135c275872c84fb 0x34c098460b9142 0x195603b8ce081a7) (w 0x328a069c0fb01a5 0x59424b80d31ac2 0xafc32784cb0ed6 0x9f43b68637013a)) (q (w 0x34c32a8ca28ddb 0x1bb46fb849701a7 0x195633b827d02ca 0x117430082ab182d) (w 0x26542f38e731ab6 0x16b45a0834711c2 0x1da46348637069a 0x1564207874b0eea)))) (q (q (q (w 0x303430b84d488bb 0x2c243ba44d58c5a 0xd1c6af46ed9092 0x19fc22e88490ed2) (w 0x103c2d6876d0e5b 0x1dcc33f86550abe 0x11742dc872c8ffb 0x103c3fe87d30fd6)) (q (w 0x11762af86550cfe 0x25aa2afc0010d81 0x31143fd83210482 0x1b7232ac637132a) (w 0xdde31b855d06ee 0x2b0c695855f02f1 0x1ae47538637132a 0x397c3a58377073e))) (q (q (w 0x13fc3b483db0bae 0x11740d184d48dbb 0x139c6628765059a 0x6643b386dd03de) (w 0x26841bb876f0dee 0x397c329845909fe 0xf6c31b874b0bae 0x157c42c41998ed2)) (q (w 0xdde31b899516d6 0xf6c1bb85991b5d 0x741c24377988a 0x2cdc06182650bb6) (w 0xc8451386930566 0x19521c2c9950d92 0x124407683851566 0x31ac1bb839b1c46))))))) (q (q (q (q (q (q (w 0x66441e8c450ff6 0x1d2c3b4863707b6 0x27920ccc5d71cbe 0xa1414582cd0c2e) (w 0x18b40d1857b01ca 0x125c41780d286ef 0x9dc168860a870b 0xe143b382b30956)) (q (w 0xddc4d0876b0ede 0xe161ed84590ca6 0xe142eb813f0ec9 0x1da42eb8e5b0332) (w 0x2854376413f8ee6 0x1da41a389b10ad2 0x160c2d685590bae 0x17b43b24199827e))) (q (q (w 0x66409f85830b5a 0x66600c8178827f 0xaac1208d2b04be 0x6e21c2c6b30d8a) (w 0x2eb45ab4185830a 0x40c31782851962 0xf6e03682088737 0x47222ec2af1a99)) (q (w 0x2e4a01bc0370076 0x68c3be44918206 0xe9c288847489ab 0x18ca288cf3b15fe) (w 0x246c728455f8c3a 0x15ee1f389e3015e 0xe6402383c3011d 0x104c1d08237037e)))) (q (q (q (w 0x144409a816d011f 0x8dc0e043a18106 0x48c30c81b48787 0x25fc138826901ae) (w 0x3fc0d08bf0836b 0x247405783e681ff 0x38543ec8dad0827 0x4cc00781030f26)) (q (w 0x1f7415f8e2519de 0x62e1ae818a8a23 0x1f6203cc2e900f1 0x2b8a2edc4cb16de) (w 0x35a443e84f30322 0x2d44104460b8b5a 0xf6a104c42f0012 0x1382004c009085e))) (q (q (w 0x89c0c781cf04a2 0x68c0df81bd045a 0x32e065877c831f 0x35521edc3390e41) (w 0x338c51e44e183f6 0xf861f08d0a8cab 0xf6236ec70f10bd 0x68c20346ed886e)) (q (w 0x15e640785788e43 0x197e142865f0515 0x6fa396c3930df5 0x1dc755477d8346) (w 0x94c46a800f045a 0x3fc0d186170c32 0x6c42a47fd8cca 0x351c16f4809803a))))) (q (q (q (q (w 0x165a407c5951da2 0xf4423145978556 0x173440643d188ca 0x18943fe86650346) (w 0x15d607d857488cb 0x24c204bc275012d 0x197c0de42758c52 0x1c60d080710cbf)) (q (w 0x1ff614382050371 0x16e616b85b91091 0x289a406c6231151 0x35bc75d481598d2) (w 0x275c32e8827107a 0x1eca32ec6370a62 0x160c2c387dd0046 0x73a40bc7db109e))) (q (q (w 0x158e0ce80410ac6 0xf864e283e11959 0x1dc0958407001e 0x3944ac412b80da) (w 0x6dc00781911dae 0x2f6240dc48519de 0x2086313850d1636 0x2b7c1c1883500e9)) (q (w 0x161c1a38d19162a 0x33ec30d40758a62 0x2ce230dca1b104e 0x20964118451077e) (w 0x34a2b1c5630371 0xbc2069c49702ca 0x328a07dc0fb01a2 0x292a3a2c24b0e8a)))) (q (q (q (w 0x3ec178888d01ae 0x18c434548278c52 0x20b66fe839e8d17 0x1bf241ac1d51ae9) (w 0x136c41bc51f0572 0x5e435a871e907f 0x210e0ab883e8e3f 0x3ec09281230e89)) (q (w 0x3ee3148847104e 0x26f4138831108d9 0x1d8c1d941238e1e 0x34d468380b5018a) (w 0x114c1bd83ae824b 0x7c413d823d1b86 0x1b3c16982fb042e 0x2a6c29183cd1bd2))) (q (q (w 0x136c54f851f1e1a 0xdee421876a83e3 0x1d9a1d7c5f91645 0x1c5409143b386f6) (w 0x1dba091c4db116e 0x192463943b38766 0x222a1c9cb590726 0x2bc09b813100ee)) (q (w 0x2741108b171b56 0xecc3ba82b90916 0x11b6263874a88a7 0x19263b288b70ee1) (w 0xffc76a8d070285 0x11b20a1ca7b0726 0xecc2e884530572 0xecc339876b0ece)))))) (q (q (q (q (q (w 0xffe38f844c8767 0x142226c1fb1935 0x3a6439644539982 0x361c48e80bb1aee) (w 0xebc741446d847e 0xeca1d7c23f08da 0x296c3b7445388a6 0x70411686e288db)) (q (w 0x4140c089f50336 0x12e4384807913e2 0xe32082c6270496 0x1dd44cd84db0626) (w 0x1dcc3a5876f0ed2 0x13141d98765020a 0x4163188453095e 0x31cc5be83931de5))) (q (q (w 0x652371c4db11fe 0x350c3548a870c0e 0x1b8c05d80cf0596 0x15343ff83af0556) (w 0x8fc26d8c330eba 0xfbc554851c8177 0x2ec06383bd18e6 0x8fc26d825b1866)) (q (w 0x50c4658ca48177 0x29ec1c982bd1daa 0x1d5c38688050b2e 0x2d7a05dc0bb0fba) (w 0x166440485ff1646 0x3af42228441072a 0x1d4426d80c70d2a 0x8fc05d87b30eea)))) (q (q (q (w 0xfa41508d868177 0xd2c1a28ea90ab6 0x45c52c83830682 0x13cc18980af016a) (w 0x136c1fe838d11ce 0x1da43b7874b0eea 0x116417986530176 0x4143b98631095e)) (q (w 0x19d41d9840f08a6 0x219413840bb8766 0x19dc05d40cf8f06 0x215205dc76b0766) (w 0x202452c80150026 0x416003876c8027 0x3c1208bc0bb081e 0x311c131857502de))) (q (q (w 0x136c06683cb057e 0x33600382350ede 0x25b43ed85870f65 0x1c0668e67018e) (w 0x2ec1d981170eda 0x33605d85fd0ed6 0x45e1d98675022d 0x22dc0c88a1d0f85)) (q (w 0x18a412584b913e2 0xe0c48986568287 0xd1c1fe81891882 0x96c1eb8d3c84b7) (w 0x31a41078edf08ce 0x3bc4b381931362 0xd1c2c381430f1e 0x1f143df87c10ea6))))) (q (q (q (q (w 0x2ec32981170f5e 0x19dc1d980cd00a2 0x3946a140bb8766 0x45e6ab82fa819b) (w 0x1daa0a1cf370235 0x2ac452742639982 0xffc69542cb8b2e 0xb2c06182e10c76)) (q (w 0xe14369822507f6 0x146478b82f703e6 0x1122165c2b302ba 0x136c37e43138e56) (w 0x6c5164345927e 0x30ac6c38b170ca2 0x147c29183cd0572 0xe360a587930b8e))) (q (q (w 0xe34039881f0921 0xe361b7848f0942 0xbc137824f001d 0x1e5463f870f0062) (w 0x2bc05a80c50ec6 0x1cdc1d582a10102 0x29f448183cd0dfa 0x171c0ae8a7f127e)) (q (w 0x175c1b7874d0f26 0xc6033883e805f 0x1dba062c2b9098d 0x2ec1c6802f0062) (w 0xc43cb402f84c6 0xbe131802f0fb6 0x40407e84991929 0x2bc15c8ec08063)))) (q (q (q (w 0x20c24780310266 0xeac0928506871b 0x24fc1e68acd1536 0xe343a6842702ba) (w 0x1c1b787930b8e 0x12444a08ae8824b 0x189c041848f01f6 0x2ccc05a8754871b)) (q (w 0x1dc41d58b130bc6 0x148c28f83cd0e96 0x1dbc03384db0246 0x2ec3298125071a) (w 0x1d9c3b9802f04c6 0x48e52d874a805f 0x136c250814b106d 0x216477a8d34824b))) (q (q (w 0x148c74f83cd0dd2 0x35ec53e851f1606 0xdbc2e084db153e 0x214478e4393824a) (w 0xe562988be9003a 0x57435a8d7b1d3d 0x7415b875b02ee 0x1654328839511a6)) (q (w 0x2a7c0928393150a 0x98c05d876f09b6 0xa847294125805e 0x12840da81c10296) (w 0x2b3a0dac083091e 0x2a6c47f83cd16fa 0x2bc786851f0a46 0xc409a81330296)))))))) (q (q (q (q (q (q (q (w 0x136c1398083091e 0x6c25842b78e96 0xf3428383ab1a6a 0x2ef449f8f0d1536) (w 0xdbc32982b702ba 0x207200dc4db000e 0xc434784750dda 0xc4a15bc083091e)) (q (w 0x2c4c74f86cf0de2 0xa8415b875b0a62 0x2a6c27983cd0dfa 0x1c1b7851f0a46) (w 0x9cc32984db153e 0x123c0188134856f 0xadc0a585c10106 0x1dca09ac01b04e6))) (q (q (w 0x2ccc55380b50ec6 0x136c00d813502ba 0xc601883a08037 0x1dba05ac083091e) (w 0x98c05d81250036 0x2d43a7401b805e 0x41400d8766805f 0x2d615c88768037)) (q (w 0x1284092c2211b55 0x98c00d80bb0e96 0xc4430b8446826b 0xade2c985570aa2) (w 0x383c3b380c50269 0x2ea00dc1050036 0x1c3c7348627036a 0x4d6131801b1492)))) (q (q (q (w 0x39820dacdcd0035 0xc209ac01b026a 0xc6041848f071a 0x24e15c86fd0125) (w 0xc43ab85c1107d 0xc613180bb026a 0xc43a7838d005d 0xbe13180bb026a)) (q (w 0x2adc38781f10edd 0x213a018c10f0b82 0x1d94018853914b6 0xbf449a81208063) (w 0x22dc42382a1015e 0xc455b81358e1e 0x6d4017810f0b82 0x24e2017c2630036))) (q (q (w 0x1d9a018c4db1252 0x19cc67c402f805e 0xb8a017c02f0036 0xae40dac92b0622) (w 0x292438784e905c7 0x10fa189c01b04c6 0x108c2a0893f079a 0x1e4426d815d177a)) (q (w 0x5740f8438d8f26 0x9a415081b48727 0x7042e4822b049a 0xe5638780830ede) (w 0x7c63ab81f10e99 0xe341c98a9d0f99 0x1c3c1ca85c103e2 0x7c62eb836f0a72))))) (q (q (q (q (w 0x7c60f8837b109d 0x4d43ab82a10689 0x3ee03380fb116e 0x3ec42785c90125) (w 0x2ec18981f100ce 0x1d9c017801b04c6 0x6e3b5802f0ba2 0x3c9a017c4eb0649)) (q (w 0x13c64a40938506 0x5543bd404f837a 0x240c52d873681f7 0xada07dc5c901f6) (w 0x131c34a81358542 0x3ec3ab8df309d2 0x2ec3ba870f196a 0x2ee00d8cc100a2))) (q (q (w 0x107c2fd80af1271 0x136c47287950c96 0x33043ba84a314b6 0x2ee05d876f0036) (w 0x1fe47308a5b0fb5 0x1443ba80bb0b06 0x24e205dc01b1982 0x2bc2e486491d9e)) (q (w 0x5d42d889c881f7 0x1f6427484c70582 0x9c407d87db0eae 0x22dc0c0819112a6) (w 0x92c25c8079050e 0x1dd405d827305d2 0x189c00d8cc100a2 0x22da07dc01b0cee)))) (q (q (q (w 0x330405d86290972 0x2ee00d80fb0ba2 0x3ec05d8a490209 0xaf45cb40bb8ed6) (w 0x3ee48e88550b2e 0x1d92082c1511c81 0x19d405d415588da 0x1c8432f401b8036)) (q (w 0x14d44b181a30206 0x7c60d18d008177 0x17cc4fd804d0cbd 0x68c31285350e32) (w 0xf941f6880a8507 0x19ac199833c856f 0xc4e41c81a506ba 0x84c21b8397001d))) (q (q (w 0x270c1ae860f1412 0x39fc3ac4213890e 0x1a92192c7510eba 0x1992199c01307fa) (w 0x1342f9433d9b66 0x68c1748285067a 0x1d4219ec6650c2e 0x13521a2c75d0b1e)) (q (w 0xf0402a437b8496 0x1c3c2a8855310ca 0x93413640558a6a 0x1c3c0858865039e) (w 0x1d9a1c6c535131e 0x19921c9c76f1086 0x296c25143958496 0x33041c983950eca)))))) (q (q (q (q (q (w 0x1521c9c76f0036 0x6c66083930426 0x1e2c47280b480ab 0x1d2c0628766816b) (w 0x330402a80b506f6 0x3942b740558036 0x64413d827f059a 0x6ec11e86130c32)) (q (w 0x7ac19d802504de 0x21941e085a903c6 0x14d438785510aa6 0x14a43ba40b58036) (w 0x2d410987710ed2 0x6c286821300aa 0x2743b683931982 0x19dc1c986730726))) (q (q (w 0x66202ac76b0726 0x362c69585970b2a 0x146410c86b90d9e 0xacc0ae8f1707e6) (w 0x1afc1238692816b 0x38dc65c8b4e8333 0x7ae1e08bca8377 0x73a109c835150d)) (q (w 0x934322421990de 0x1e2c028874c84f7 0xa36081828c8677 0xf621bdc9a30d91) (w 0x184555439399de 0x23dc32c82a6872b 0x1204217883b089e 0x1d2a153c3a70656)))) (q (q (q (w 0x68432f432b9326 0x19a41c98478872f 0x120421781030106 0x329c27186fc8727) (w 0x12c23e43a18572 0x35fc3ca43ab9a16 0x15ec5088e25001e 0x10bc58d87990e9a)) (q (w 0x18d414f43af88fe 0xebc40c82cd151e 0x39423f842f0566 0x189c74283e30aca) (w 0xa7e02a832b00aa 0xc4419c8f130f49 0x20641668a8f0b4e 0x2844712800f0f16))) (q (q (w 0x1ea43d3874f16aa 0x39458d840f053e 0x10bc41083e30aca 0x189c02a8e8508fe) (w 0x1d7415080de853f 0xce40078a1103ce 0x114426589190e1e 0x10bc23f8b1b1046)) (q (w 0x15540ed861a81bf 0x1d421d7cf13056a 0x37c007837d1422 0x194c1d787710672) (w 0x132c54f89190622 0x11fc58d882308a2 0x103c3b98055085e 0x11fc21788210792))))) (q (q (q (q (w 0x20044e340df80aa 0x3c1ed87a4875f 0x1ea43a7823b1422 0x2464265831101be) (w 0xd0414f882308a2 0x1a2c23f8b1b1d0a 0x103c02a842f0c4e 0x2cbc004836a81bf)) (q (w 0x189c02a874b090a 0x3894565429f81be 0x15421784850012 0x37c14f874b074a) (w 0x174a06fc0df0cee 0xa7e116822705ca 0xdae1b58d0b1c35 0xdac23e83ab08f5))) (q (q (w 0x327c20e83ea874b 0xfc0df82150466 0xd9423e804b008a 0x103c02a842f0c4e) (w 0x12e42c88078808b 0x31dc3b340798496 0x1542b280df01ca 0x18e448342338d16)) (q (w 0x93c38783b904de 0xf740848ae7012a 0xdf41c083f70476 0x2464188810f0876) (w 0x10bc23f84510996 0x1dd43b4840f075e 0x3a141a082331046 0x1a2c2b2847f1636)))) (q (q (q (w 0x37c02a842f0c4e 0x37c4a5876e812b 0x1dc2119c0950cee 0xa840b7870f01ea) (w 0x354127885d04da 0xdac1d28ec28683 0x1542178627053e 0xb141728a8e86cb)) (q (w 0x11f4138892307c6 0x3c08480dd0302 0x189c1a08365008a 0x37c087840f085e) (w 0x15404a82330cee 0x11604a86770ede 0x1dd203cc62700f1 0x2541198079008a))) (q (q (w 0x239423440458ed2 0x1543a6806f00f3 0x1d6c2718f24812b 0x194c407877081bf) (w 0x25640fb877505e6 0x15403780e51032 0x1a2c3ba809501be 0x3945c280550112)) (q (w 0x11402a8627152e 0x3c9420985da812b 0x205c3ed8793057e 0x2243ba8481012a) (w 0x398204ac04500aa 0x6440df40df9296 0x1d6c15f84e3166a 0x1dbc174829f1296))))))) (q (q (q (q (w 0x224345899300f6 0x189c54b8095138e 0x37c02a8045100e 0x22404a89930ede) (w 0xeea03dc04500aa 0xa41ec86410a6e 0x11cc03d883b054e 0x2242408807174e)) (q (w 0x1542178627008a 0x1ee0ab83a0808b 0x29ac46683ed0665 0xb4186881a812b) (w 0x95c03c85230996 0x38542178b91152a 0x1dc09b81610296 0x121402283df01b2))) (q (q (w 0xf7c03b851100aa 0x15421784851722 0x154a03cc68b008a 0x37e70e8ab919a6) (w 0x1dbc03c894b0e95 0x42624283de80f3 0x190426480ab16fd 0x154217862701be)) (q (w 0x17743ca40ab8a6a 0x256206fc78b11ca 0x115c18880df14ee 0x385477b83a709da) (w 0xf7c425833701b2 0x11fc4e086771422 0x15940728045085e 0x1d6206cc05500f2)))) (q (q (q (w 0x2cec15980ab0826 0x11fc4e0875d0e9e 0x15403c8045085e 0x1d9a055c0d90eca) (w 0x19dc3b280ab04d6 0x12fc00740ab80f2 0x291c0458e15074e 0x11fc58d89c10156)) (q (w 0x2a54217845900f2 0xcac03cc055008a 0xd9c438408b80aa 0x189c4e3847d1b76) (w 0x189c68040ab8346 0x11403c808b0346 0x289c1c0408b8ece 0x1d7444c875881b3))) (q (q (w 0xeb454182a1023e 0x9455c84cb02d2 0x6dc02980690042 0x39446a822d02fa) (w 0xa1430b8e150b9a 0x19940558f1b1dda 0x10bc318808b05d2 0x1e44c980450346)) (w 0x2180aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,30830006724629745713192979),(3,66527433515093),(4,7969961830873352577159),(9,34155991763769905492959237),(13,140203169316985),(15,2040039),(16,77077876446516367223365685),(17,132506520821961),(19,314470925711986937148620578848),(20,8449577176790337634356),(22,990910679572848773),(23,28110846098318650516217860),(24,53332018692116),(27,39034340671495),(33,959364588171845684),(34,9408920467961177366649),(35,13825794191),(36,8892371079507343696007),(39,1035937327917334664),(40,12953264180),(42,17114497145),(49,257522661221307970811783741456),(51,100609676443681),(53,8892303531561723240583),(55,125908377215129),(56,1107996021533884551),(57,118209782014004),(58,2555883225403340968844076329123865),(60,77077876437505317463334965),(61,794689),(63,7969714099905477804048),(66,122602056712224),(67,515044718053547153251739172996),(68,123709488275657),(70,67073766473773),(71,8892303533760947822728),(72,224854490456110),(73,7047507517102942773384),(74,2292169807571997514323423371108377),(75,2089303612808252278287980057387012),(76,1031448024021803060),(78,123703179010133),(80,117112150016204),(81,4685936918266175299646),(82,1148550411633352743),(83,1085494519158989007),(84,14647043574892045975570),(86,968358592548855860),(90,4169401057655331921945),(92,69823350890549),(93,9076838541687533265049),(98,5704785945),(101,8892299018064343801992),(102,373889023844109959390608637956),(103,8449563658843757772852),(104,84122639949876),(105,1013427027100229785),(106,117107988783156),(107,84122639835188),(108,119989724848320537444950034),(109,8301994212603360124980),(110,117107988668468),(112,123709488177236),(113,116558232870965),(115,572010483352526873),(121,423386198628032519),(122,508963939275997220),(123,212944427136656475319624056836),(125,3689596541861561008132),(127,1148524020133732487),(130,62128917159961),(131,1085494518219284663),(132,8523395679382884524164),(133,1108018014988288175),(134,16711688345),(139,14905261975772888137760),(145,83569393967159),(146,1013398437112979521),(147,95043827664779390999753114497966447920022712966561836),(148,954832946501001269),(149,69521167628613414246621321),(150,564565947841447420656262119556),(151,7969898751338826875028),(154,69217054195936639607873588),(156,569512869048237614924298895432),(157,9371972926721147764796),(158,8523620439),(159,7379269653164534194229),(161,14646962521644095184916),(170,123157516820505),(172,15905841249),(179,8522967780235223162905),(181,69823436044574059461533828),(185,468429893160804397),(186,34155991781794749161521196),(189,11611185204),(192,11074052148),(193,4685981962510329921594),(194,125905893900421),(195,16711876823),(196,4169432591650964299855),(197,69823436044575708728975496),(198,8449626716382547722292),(199,8523422688884007436341),(202,4058752127207096115207),(203,16711950462),(204,14647174209519822618628),(211,1148544913941913775),(212,47832446869511),(213,5172586446448372684998147017162884),(214,1035927981665927332),(215,9076766458802043297844),(216,16711868488),(217,30226466282644251840389124),(218,1031414480796033084),(221,14610330266468010762272),(225,14905541230836763238432),(226,136897654210624),(227,220455974060076),(228,12886450351),(230,6376087612),(235,572010483352510489),(238,468429891147636781),(239,16711868500),(242,572017632325853206),(243,959370085729984564),(244,15906218120),(245,131957301747901),(246,572010484829167648),(248,9076838516388698431513),(250,3837386676580475330592),(252,30239925592079),(254,1013427027905683604),(256,38387453335714109019439118),(258,12819341489),(259,76775645023141755545518263),(260,65289927318514506325500039),(261,224851335888900),(262,7379269648765816676439),(263,53332421566486),(264,544997684231725141),(265,311995045891603033039141576750),(268,77078097816445851171913780),(271,1121506265894813760),(272,7583834129),(276,96218408689800),(277,16174760113),(280,1076490610653593680),(284,7121267437711665987636),(285,508963939276259396),(291,1324114371378864147),(292,4685977453959947206716),(293,12282388532),(294,12550823988),(295,12013690932),(298,2039910),(300,117659958190103),(301,2474733777530254063821882286219289),(305,1736757),(307,983142),(308,103366039732276),(310,97867541938228),(311,846774597487591476),(312,103365100077108),(314,1148520721599004838),(315,69823350931503),(317,9076816018191838306356),(318,1013427577325887670),(321,9408879935014238224567),(322,104465886920854),(326,9076766462650870865972),(327,572010484225024017),(328,69826370838587),(330,571990141984759834),(331,508960090381426713),(332,38387527302857481381142553),(334,16711868629),(346,544994935452770372),(347,16616668452505115169720554950204997636),(349,222105442885678),(353,106115557187636),(355,6510329873),(357,311994743512650738534988554265),(367,4648867771589467684908),(368,4648863265240792809516),(369,1031414480796033089),(371,16174817406),(373,110621398472192531379150926),(374,1148550411634270361),(375,140200551833772),(376,9076662876008936013876),(380,4686022496006420889647),(383,136905708183624),(384,9999671349),(385,1121517267924459716),(387,9664471073),(389,7859132714651801419830),(393,1040457422434017433),(395,314473344080171035315707240492),(400,2361467000100808409132),(401,6567707485114771218484),(402,72543961792978856905973784),(403,802215372033894032627111985156),(406,65289853423427076720754789),(409,18777455063629803637305957958277021702),(413,819690320177823768),(414,9408879926766961434807),(415,328791912003870725),(418,8855337958877063618584),(422,69825901289551),(426,807168341448901064183173947460),(428,819724958753939521),(432,17114800240),(436,35738087776288),(440,88255274419400942658158596),(441,69822679785517),(443,1040432127760121943),(445,143617668984422439949571260420),(447,238718269719232517),(450,1769969632695140396),(451,6510215193),(452,53332622925904),(454,74357830277400644480991284),(455,4464621033075992436809),(456,38387453461827544915828780),(457,9076766475296462790809),(458,277320633504121257557170995209),(459,1107986123714527367),(461,69521204589664903871520921),(463,224306412503116),(465,16711688318),(468,4685981958661636489263),(475,4169419074803425943564),(479,972894631594926228),(481,132502158188680),(482,53332153114692),(483,9187478466036428349572),(485,53332152868917),(487,8523489359),(488,47834259382294),(489,38387527302859678928003094),(490,97927160843884165281136689),(492,968384434159108228),(493,8449577176787116400692),(494,100065759912069),(496,69521204589664903401627795),(499,65289853238760249941073980),(502,34088551882759),(505,1837530776884404256),(508,4169459613798752854093),(511,302091223198223574549978718212),(514,1085478024068391047),(515,7932924201696649879686),(516,123709689569481),(518,88255274419400942188396548),(519,1080990367828877417),(520,77077913371529703443587097),(521,534854476440611348308944150581),(523,8302007721202883371144),(525,67626139557933),(530,572010483352567863),(533,247613700187312731283102154756),(534,14351972260597132320786),(537,3800475183379724541977),(538,135800693096500),(540,14905541204448215752753),(542,1031377646686576693),(549,8449586183988720205876),(550,4095438422831675006982),(558,508942496181952557),(560,127006345191574),(562,1148544911525994649),(564,7248551989),(565,33854018585813373099032620),(567,3837377684225969913908),(568,66527232172105),(571,1031421083302281352),(591,69219305198682468769243342),(593,12952436760),(595,4362510361),(596,69825498636320),(597,572013232131653685),(601,53332421533776),(602,468425493705203782),(603,14757823148216879308818),(604,1107991623890296884),(605,8892371098751414640776),(608,252558508504491642501588156455),(609,628947897159993720095716720790),(610,9408875425917187055816),(614,90169886015539),(616,69825498669088),(620,16711950448),(624,4095636583414302564358),(627,572024226576769071),(631,15101075576),(641,3542202753600629358668),(642,311992325771687482215172071449),(647,136903559790678),(649,572019281593229374),(652,35737685041184),(656,9187455935386055524416),(659,8302030247444471775368),(660,508962288934920244),(661,802219301633189160023604404294),(662,100617327681673),(663,68010194893609953062494260),(665,213861857525859),(669,572010485164728345),(670,4021845122763840700453),(674,72543961576789030415597592),(675,139654084427873),(676,34155991687203214269472790),(677,132506655170733),(686,572014332448677958),(687,17114800344),(689,837766298721116212),(693,9187478466036428816584),(694,35737685065760),(696,508963389520404559),(698,1148524020133732499),(700,7969952816524252307508),(701,65289853261278248077926460),(712,103366039478324),(715,3959857172),(721,129757876101157),(722,572013232131596341),(732,69825901109295),(734,1819524072674353205),(735,38085258954455229361668140),(736,123155503390753),(737,328791911534084101),(738,4685941425715099918383),(740,14227873885),(743,2140029502324100734982),(751,1819513626642726956),(752,382835107062423557),(755,572019282465882216),(758,4685981961960238538807),(759,30225359338372845508173830),(761,77077544414125840653402246),(762,463924093772226582),(763,7896161326732369723446),(771,61026586763311),(773,534855083486272505822936105063),(774,279802256386195085714495152132),(776,454917993894682649),(783,38386973769907787465433108),(798,572017630178107414),(801,125909249589300),(803,237713202851774116047855476780),(806,7248248883),(810,7969952807179208827016),(814,314468205850280762412575965228),(815,1107986124788383880),(816,1062975420436652196),(817,508963937866604583),(818,1148544911525994674),(819,436896997912944672),(832,959370087005102132),(834,100615582834825),(837,131956429291641),(838,213856219611140),(839,103364361756724),(840,216055242866692),(841,218254266122244),(843,213858904293420),(844,222652312633348),(845,50581897388052),(846,53332622925856),(848,38387859348748909282779161),(849,4685936918815998287894),(851,3186967),(853,3252503),(854,4686022496006152257583),(855,3350807),(857,3219749),(858,3252517),(860,3350821),(861,3186983),(864,4685981933919268970502),(865,27203967239144241109311494),(866,216057927548972),(867,14646976032994075500562),(868,217707194990636),(869,314456115116151415647334940692),(870,222105241501740),(871,224854020571180),(874,14610325736477352624144),(875,167681563672652),(876,216060075294796),(877,220458121805900),(878,1121522215592075316),(880,8117540287063797211188),(882,35737148006417),(883,38387896282753508818911248),(884,3252549),(885,3318085),(889,3318087),(891,222657145061452),(892,14647120165776485146642),(893,217709342736460),(895,218259904036963),(896,436899746289295377),(897,3837359658831538552840),(898,119687788577355255106830352),(899,103366375276596),(901,7969952822025031721012),(903,15369281588),(904,69218973125751839574630450),(905,959377234770149510),(907,90169886793780),(909,127008761233591),(912,8523364136589280223366),(916,67074571878445),(919,864796143762178100),(920,1148555906574876724),(927,90170222338100),(958,127005875372168),(959,4169432588350818664516),(960,35735805804564),(961,124807187562548),(962,35738289135648),(963,75567051163834217292546180),(964,508960089911664672),(1007,124805576818740),(1011,14942277077601376845828),(1016,136896043286552),(1019,463922444504809545),(1021,8523595838),(1022,9076649365211933098148),(1025,382838957635182617),(1029,30225359338372845508116486),(1030,136903493492919),(1032,391843406298685460),(1033,572024230469492798),(1034,14647178713120658104329),(1035,8486511197329034125408),(1036,34088551882774),(1039,84122639843380),(1041,117107988676660),(1042,68010047306144916779876404),(1044,977347095474798616),(1045,959364588171894836),(1046,34155475169369098644045873),(1047,106113677860960),(1048,7969682573058013659200),(1049,123705863905344),(1050,508963937866719277),(1054,8523726942),(1056,990910129816936500),(1058,9150598488138068787264),(1059,125906363514932),(1060,8523726910),(1061,10268852361),(1062,69825297129527),(1064,4169432591651031146543),(1066,30240126828564),(1068,3320765255823988736044),(1070,117110606028852),(1072,1148518522239320087),(1074,8449626715836416032917),(1078,8892303538159263228040),(1081,846766899094143028),(1085,69825498669118),(1088,382843355748802580),(1089,8043753310768959438996),(1090,135802303840308),(1091,972895727750684820),(1092,4464566982732094709812),(1095,100615582834820),(1096,572010484829126688),(1097,132504104517768),(1098,5460781243502124826676),(1099,8188076085),(1101,6715263423303387627569),(1103,7969898769480768733329),(1104,8523579452),(1105,1121512863904202816),(1108,136905708183753),(1111,4685909891719199383577),(1113,267421345500253145117245882372),(1114,1080989819818574020),(1115,125906699345972),(1116,9371594577066536345673),(1117,32989040255012),(1118,178676679950412),(1120,9113723013288842002484),(1123,959370086669557812),(1124,571992890495336480),(1125,468430989786751023),(1127,125908376657972),(1130,77077544414123640489361580),(1132,9076667379610174193814),(1134,8523710556),(1135,571992890495377446),(1137,436900847075991577),(1138,1080989267109191734),(1139,508960090381426720),(1141,616563056195096252046170423348),(1142,4685909891719534927897),(1143,990910679572701236),(1144,572019279445590071),(1146,688320655740154108318809391110),(1148,1031448570488635484),(1149,414377899324776473),(1150,19647332212725034982252566),(1152,508960090381090833),(1156,81920126541909),(1157,1148524020133584948),(1159,1085493419445690420),(1160,8412616117598292582454),(1161,8187912261),(1162,1031441424602669108),(1163,1013430326977044532),(1166,32989040254996),(1167,35737819324436),(1168,4169401056556357263385),(1170,16712081472),(1171,116009483796532),(1175,4169401060404647960601),(1177,382835108740366361),(1179,69825297104947),(1180,53332018872340),(1181,391858252256043033),(1182,572019281996030039),(1183,53332622876704),(1185,572010484829167686),(1187,69826572492892),(1189,6509994009),(1190,81915763957782),(1191,17114800192),(1192,122602056810528),(1194,14942191480071398768646),(1196,30240126844950),(1197,88859885128365020432351286),(1199,69823768090473734640025733),(1200,117112149426308),(1201,1040455773166428295),(1202,391851654649405462),(1203,391851654179504153),(1204,3691421716),(1205,3557179417),(1207,3691421721),(1208,609121813218970453612662358036),(1209,9224480046622218576019),(1210,572010485164728352),(1211,53332153114677),(1213,136905708183705),(1214,136905708200089),(1215,103364361871412),(1216,4362469401),(1217,136905708085401),(1218,46733606690866),(1219,17114800224),(1223,1085494519158644788),(1224,4685905389770248912958),(1225,999917329071923353),(1226,67077793030189),(1227,572014332582895624),(1230,125352849317941),(1231,508960090515800137),(1232,139652338819167),(1234,1026899887461793857),(1235,8523409190181431484552),(1236,62128917127200),(1237,62128917127233),(1238,5839167541),(1240,4058752127208035762198),(1241,5839167513),(1242,4169432575156477435921),(1243,572024230469492830),(1244,5704925204),(1246,1031432077814431796),(1247,98417969037364),(1248,8523409190731657134287),(1249,1040455223679312073),(1251,118209782145156),(1252,495453140528439334),(1253,136905708282057),(1254,8187977793),(1255,8523522101),(1259,38387490413869084560539692),(1260,55313042265356193239851081),(1262,972869339471618183),(1269,972894628239057046),(1270,468430991934283783),(1271,463922444504735766),(1274,103363288014900),(1276,463918595878494230),(1280,4169432575156343152648),(1289,117659959222405),(1291,4464621031974131597329),(1294,463926292795432998),(1297,116558434312327),(1298,454914145604149273),(1299,1787969185918369801),(1300,72846304040972138493051015),(1306,508962288129548305),(1307,34155881069802362142638084),(1308,9371972920119111884869),(1311,8522967767039405907993),(1313,9372026978707803414633),(1314,125357748330601),(1315,1080989268317249641),(1316,1080990369707925609),(1318,1108016365720871095),(1319,59377990410260),(1321,486445941139406884),(1323,1842020078028251140),(1324,4169432588350818648072),(1325,53332018651161),(1327,1787959290313760772),(1329,4685981958111478079561),(1331,3173083187703512612868),(1332,47832917008403),(1335,572010485097603104),(1337,3800421132488084480022),(1338,222652782518278),(1340,69822679752751),(1341,328793011045695495),(1342,508960089911697440),(1344,69826572492860),(1348,990910679573217301),(1349,6174498869),(1352,69827176046639),(1353,33853243727977340482420752),(1354,1040453574143418569),(1359,6174548027),(1361,468430992873758767),(1362,544994935452770340),(1364,3837386691975651647561),(1366,486445941273698372),(1367,14610393316862055751712),(1368,33853944789819433645621292),(1370,1071983720276877513),(1371,126459139006569),(1373,572024229395554336),(1374,57181383041069),(1375,69823350923296),(1376,486445941139210300),(1377,38386900045993434027507756),(1378,1040449725718405270),(1384,1148550411634647206),(1390,108313707839621),(1395,68916741670855888258367620),(1396,68916741666347340694462600),(1400,1824027674583752780),(1402,1121518367771648213),(1403,508963939276161072),(1404,6510329888),(1407,981902929958609095),(1409,62126769414176),(1410,279803768539697356875224891396),(1416,391853301903335431),(1418,468429893161033801),(1421,9408852906269715611783),(1422,6778691661),(1423,53198861120723673651134532),(1424,463906499438460975),(1426,2089231806845254059076751080964100),(1428,4464566973385440542788),(1429,11006173193),(1432,88255422209552704338296836),(1438,572019281861550133),(1439,4685909879624235933721),(1440,69826572509278),(1441,8523472967),(1444,4990042282926429514364092131991689),(1446,8191327264458147291289),(1447,508960090515644448),(1448,7969961814377993674887),(1450,69521167687169556727668870),(1452,508963389319012425),(1457,129757876101284),(1458,463922444504834121),(1461,232759931426677612220204130308),(1464,16711868617),(1467,4169432575156343218193),(1468,508966138433806372),(1469,53332421566496),(1472,990910679573217413),(1473,62128917127193),(1475,436884899660742676),(1476,8523579457),(1477,8523522113),(1480,8523368657784918974599),(1483,3689610048812018343940),(1484,1040457422299799716),(1485,9076770979996205965462),(1487,91268592312357),(1488,9408960992110882447510),(1489,35738289086496),(1490,8449622214436684669076),(1493,1013431426824708302),(1495,436889297707253777),(1498,35737685082132),(1500,35738289143833),(1501,69826572509246),(1502,436895898468360217),(1506,972891882211819673),(1507,571992890495352854),(1509,131957301805245),(1510,9076798003793396162695),(1512,135805055565988),(1514,8523368653936427344008),(1515,53330676531260),(1517,959350843269857414),(1521,9076784491345178968159),(1522,8892344072204908527752),(1524,544997684097597508),(1525,7932955736241568268438),(1527,752158319288533062),(1533,136903493345433),(1534,98410317651988),(1538,423386197419933718),(1539,2089249138005804045390101610545156),(1540,1144046262788145329),(1542,1040435979809603750),(1544,8523096085),(1550,118478567708927282362368006),(1551,127008962560183),(1553,4501514517922796085318),(1554,34155954870293305093595161),(1558,8523620405),(1559,67076383744045),(1561,50581092057133),(1564,14832099388),(1566,247727118711201797),(1567,977398225181523992),(1568,4169428079254102941764),(1570,8523595823),(1571,8486403093895547002934),(1574,6510215233),(1575,508960090381361169),(1580,628946084029577261428885692599),(1581,96768634192005),(1586,454892702778163205),(1587,454914145738465353),(1588,463918595274121235),(1589,51682885181459),(1590,4058752127208774099017),(1591,2292093044105448341195183530106886),(1592,391843405828882440),(1594,34154552728566126377877510),(1595,35737684877334),(1596,31133160660864922755940356),(1597,4649011904371877331020),(1603,3763342978061292322820),(1604,6510157841),(1606,1144037465621504206),(1607,64685390401004481809137736),(1608,75318694191124),(1610,1035927980860309638),(1611,2656412220204165152772),(1612,1013428673683046545),(1615,4169459613798484222000),(1619,6510329921),(1621,572013781216305199),(1622,999917878961954963),(1623,13490077833),(1625,4686022496006420889679),(1626,110513871945873),(1628,1783478785128718412),(1630,100617327837351),(1631,140200014872726),(1635,990909029500002437),(1636,38083524775852071021019158),(1637,391847256133115929),(1638,130857387729079),(1640,963883583378350217),(1642,20937105661722705870220209271324483606),(1644,100061396803607),(1647,4685972942113311342617),(1651,423386197419933721),(1653,549493036447866899),(1654,16711868569),(1655,968391028141875336),(1656,7969961814378463568008),(1658,16712081504),(1659,391851654649405465),(1660,131956831363177),(1662,4685936917166730846270),(1663,436895897461628953),(1665,436884902143983641),(1673,8523710524),(1678,4685981954812607651913),(1681,1769943792292634630),(1682,14942110415278106107910),(1684,549493033964593171),(1685,3959857188),(1686,572024229798330447),(1687,572024229798355023),(1688,3726625148993857298457),(1691,55531444805705),(1692,572013783632502857),(1693,25994598616594405698773012),(1694,171520924371698959144977193805692927156242),(1695,68010268698601747599925408),(1696,7248535643),(1697,255033179546553311831286497284),(1699,7248240693),(1703,508967238012370989),(1704,436884902144024601),(1705,391843405828792327),(1706,3763397025106856566790),(1709,549501284328996941),(1710,1819524072808636460),(1711,468430990793498671),(1713,802216581217963555740656402436),(1714,3763527634444456501268),(1718,2089303610390326816050881071562756),(1719,468430992672546863),(1721,7969898772232433369169),(1723,1787975784867209222),(1724,508963938873499696),(1725,508942495712141344),(1728,69824827506767),(1729,67076987822125),(1734,31435871794158843229233184),(1735,12684615765),(1736,572024230267854903),(1739,436900846203641888),(1741,6752310062980900307046),(1742,125352446664809),(1751,8523710517),(1752,314473646016437503046470606892),(1758,125905893654661),(1760,50582702825532),(1762,14832099393),(1764,1010193228048634083570570797104),(1765,1842001386330562566),(1767,51131653275669),(1768,436896997912944662),(1769,38386715538020300755558444),(1771,680100174420918345),(1774,972888033719779463),(1778,125905893957768),(1781,69826370822199),(1786,328798508603834385),(1792,9371981942711529709673),(1793,1035953272043544681),(1799,17114603632),(1800,508963937866588197),(1802,127008962683013),(1803,9076838540033634934916),(1806,1031444175731146949),(1807,1040401339421220918),(1810,117108257235078),(1811,66498890031626628768145559),(1812,436896996302168089),(1813,116011228913830),(1815,18777455063629199691017588994174541849),(1816,8486511133005321936967),(1818,1035911484024823841),(1819,53331481927712),(1820,436896996301938708),(1821,4685981958111276752969),(1823,14905478154053365456928),(1826,110621398517234025747955790),(1827,51130982113313),(1828,572019281995980887),(1829,824228557643063383),(1830,12885696545),(1832,117108257234996),(1833,97311141625888),(1836,486445941138726917),(1838,8855337975369738035254),(1839,131954818097257),(1841,8486403099393105141824),(1842,9371981927318366920809),(1845,8855464081656862548032),(1846,1463717709329129476),(1847,2398351474449956642822),(1849,4058752127208035393543),(1850,33249297426088228964261943),(1855,508962289740324937),(1857,67076719550524),(1859,83014805782536),(1861,3431445720263561363460),(1862,382835107532316680),(1869,17593863946245),(1870,463918594066161671),(1872,1148550411634647175),(1873,292764215503224854),(1874,1837521980522872908),(1875,69827109462117),(1878,963853893275656326),(1879,35737819324452),(1881,65289853238753650522161189),(1882,51132525682734),(1887,14832607359),(1894,53332622876752),(1896,62129185398829),(1897,6174449689),(1900,4169401060405856100425),(1903,67625804152854),(1904,572019282062991408),(1910,9408911456361728368806),(1916,59927746158624),(1917,328793011515498503),(1918,3557064729),(1919,7584055341),(1920,314470926154717812563137478702),(1921,9076811514592278274198),(1924,98417364869254),(1926,53332018831392),(1927,15034196175),(1929,62129320009796),(1931,436884902009765913),(1933,118209782268051),(1935,76775202269755489650253956),(1943,2576168109980266115307515287126060),(1944,16711688304),(1945,314470321470447071964445335577),(1946,32988905898009),(1948,572013781216280623),(1950,123709286195287),(1951,15101075568),(1952,104465886683271),(1954,490925348289355796),(1955,69822545502228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc3b381f10e95 0x11403c89930042 0x1a2a010c62700aa 0x31d2012c0210946) (w 0x2e0c3b4406998de 0x1dbc02a8045152a 0x2092012c775004a 0x10bc23f8b1b1382)) (q (w 0x1540228021004a 0x9652f89588043 0x19d4022c07b0ecd 0x255203cc76f0042) (w 0x67c10c408b9a4a 0x2ae5688535131e 0x86010867300f1 0x22a03cc54905bd))) (q (q (w 0x2f6c09b40df9df6 0x1ec3b7416999de 0xc1c03e8168833f 0xefa0b4c4850296) (w 0x7c621784851ca2 0x2be20fbc08310d9 0x5a210cc02109e6 0x39343a584850012)) (q (w 0x862004c0550432 0x14343b7800902a2 0x2bc45a740098042 0x5a600487788043) (w 0x68c0658f1b1095 0x86622e8d548197 0xa54409809b0665 0xe416a863f0546)))) (q (q (q (w 0x26e11f8bc711be 0x37ac16c85ad0129 0x1dcc31580ba8467 0x1da42c38765148a) (w 0x95e61681688177 0xa2414281d11979 0xa56081874a84d7 0x77a14fc2d50ec9)) (q (w 0x35720efc77709b6 0x1dba135c2cd04d6 0xc6c1ff41df83be 0x77c2448186854f) (w 0x136c3d141df8eee 0x136c3a942c58f3e 0xb9600e832885bf 0xc365138a5f023d))) (q (q (w 0xc6e284850b093d 0xd8c0078c090309 0x1c6c4b18f1b0ae6 0x61631785350346) (w 0x802194c4e90ed5 0x7e616d81f90cc6 0x80615582bd0d91 0x257a195c03d0705)) (q (w 0x8245aa433386ba 0x2dc06480f68413 0xd5c5e240c9847e 0x1dba07bc48f0816) (w 0x1ddc2448337985a 0x5744a743418ef2 0x77c3bb834111ce 0xd5e3b4874b0eea))))) (q (q (q (q (w 0x1f0433888fb0a41 0x77c22c83570eae 0xd043bb84890906 0x1f8a0c3c777030e) (w 0x1f021a0c5850b16 0x2eac18d435791f6 0x4343b3431b8a16 0x18844be818686c7)) (q (w 0x4045cd41878eee 0x2dc40c34365801e 0x20420b41878eee 0xdae67f876a86cf) (w 0xe863bb8925030d 0x2b9c44183dd1741 0x7c24184c5085e 0xd5c14e836a874b))) (q (q (w 0x77c3a58679053a 0x77e1d081870eee 0x1de21b5ccff0f89 0xd8c310897b0252) (w 0x61c0ef866d19ea 0xb9406c41298eee 0x1ba44b58efd0486 0xb7206cc4eb0df6)) (q (w 0x2dac061891d0b2e 0x1b6c36f8c450ff6 0x1fec6228320830f 0x2a465c41df89fe) (w 0x37441cf40a98a2e 0x3bc48e80f31b96 0x3bc11f8cd481e7 0x32bc0c742dd857a)))) (q (q (q (w 0x46a0c7c66504a6 0x2c446e8839f1b96 0xd8e6758b2485cb 0x34c413281db054d) (w 0x76e1598a4f1102 0x46c52b80170885 0xe7c21180c71d1a 0x22f2153c8fb09ca)) (q (w 0x17ac2f4852b0b5e 0xa2c296865e8743 0x16a21d5c62d0346 0xeb60e08551045a) (w 0x1de412a820d0ee9 0x1ddc094876d0ede 0xebe094876c841b 0x5440ab86710e9d))) (q (q (w 0x1ddc10687751352 0x43472689a8841b 0x1da43ba8777041a 0x4343b0420d8ede) (w 0x20343b543b38f5a 0x38a44ba879a8773 0x24f41d943bb89c6 0x228a1ddc3bb0fe2)) (q (w 0x4343cf43bd9152 0x25dc1de43bf8ea6 0xeec32983bd8c3a 0x1a1a1ddc7770eea) (w 0x20a42af43cd85e6 0x252c4bb877706de 0xebc10683bb079a 0x24f41de83b28777)))))) (q (q (q (q (q (w 0x55c3ba87770fe2 0xebc10683bb02a2 0x1ddc4bb83b88777 0x1dbc1dd83af041a) (w 0x188c24a8632841b 0x1d9c277820c8773 0x1ea4086875c8777 0x26b41dc876a877b)) (q (w 0x9521dcc3af0eee 0x8343bb819706b2 0x1f432a43598776 0xee41ac43bb82c6) (w 0x2242106c775041a 0x1e721acc3fd02ba 0x1f6a086c751021a 0x157c343436b86d6))) (q (q (w 0x3ccc60243b9894a 0x1dda0f2c4fb03ca 0x31da1e6c20d124a 0x1d941e683af01de) (w 0x184c008878687bb 0x4613582890d32 0xb3417280e501d2 0x354434e8b1109be)) (q (w 0x7c3ed84fb12ea 0x2ff4144426b8c46 0x2b72172c11b01ca 0x115411581cf02fa) (w 0x1864128819b0f0e 0x39414482850c26 0xb3417280af0d46 0x188c4ba8d510996)))) (q (q (q (w 0x19e41ee826b0566 0xebc3bb83cd041a 0x1ddc10686790ede 0x76e06381da82fb) (w 0x8342eb817d0ed6 0xdaa0bec637079a 0x94600f87b7101a 0x30c0598c7908cd)) (q (w 0x25d426f869d170e 0x3b4008426b89f6 0x188c13580e501d2 0x19e41ee817d04a2) (w 0x35441668777041a 0x33fc3b583af079a 0xd341534011879a 0x20343e0835709a6))) (q (q (w 0x5f412880110f66 0x8343bb8679079a 0x43c2e083af07ba 0x1ddc1068679079a) (w 0x3a609489a08023 0x1ddc33680110ef1 0x8c3f44011841a 0x34b20bec66d0f7a)) (q (w 0x7ec2b342518a02 0x13ec16a8cfc83f7 0x2fec3b281290eda 0x1de43bb80110e96) (w 0x1dac1e6877704aa 0x9ae008874a84ab 0x1ddc106866d04a9 0x1d44406874c84ab))))) (q (q (q (q (w 0xf344268778854f 0x2fec3b240e981d2 0x9543bb80e9054e 0x1ddc336876b0022) (w 0x19e41064011841a 0x4600887770ede 0x1db413389a116c9 0x83433680110252)) (q (w 0x8343bb8cf50eee 0x95618f83c481d3 0x44074843d0f69 0x7b421e87e8854f) (w 0x129404181370296 0x2bc1358777054e 0x4a43b684db0d36 0x8343bb866d0022))) (q (q (w 0x1c12135c76f079a 0x3b3434d815f1aee 0x13ec12881ed069e 0x3a42eb86371286) (w 0x1dbc1e6825509b6 0x1db4008826b041a 0x19b413387790252 0x1ddc33c8777041a)) (q (w 0x2fc3a54011841a 0x2e5a074c23f04be 0xcac13f412985b6 0x1b2452f8a270d26) (w 0x8cc1fe809505b6 0x8cc09441ed847e 0x4a63ba80950026 0x4a2106c1510c3d)))) (q (q (q (w 0xdbc13081d91cbe 0x7b2094c011047e 0x2cc06183fd106a 0x4a43ba858f03db) (w 0x4a63b787790022 0x804012cd550049 0x8ce31b82ab09ce 0x163410681ed0ee9)) (q (w 0x327a0f6c0110252 0x254109860703e6 0x16340f687f307fa 0x1b220f6c0110252) (w 0x7641194025804a 0x8fc53d826118ca 0x4a40f687e1017e 0x5240a085228253))) (q (q (w 0x8671b80208283 0x5144cf83b715e1 0x7e20a2c021028e 0xaea0f6c23f0c0e) (w 0x4a43a54145828a 0x3bec01240e981d2 0x74c0f982cf0253 0x30f417e88bb05ee)) (q (w 0x232453c84c083f3 0x84e0ae82d511be 0x1fcc77d8d7b0049 0x7e415782a30426) (w 0x1f820fcc15d187a 0x8620fcc1f90b4a 0x26c46f81ed07da 0x1d5c3b083fd05aa))))))) (q (q (q (q (q (q (w 0x3a40fc83450eba 0x327a04dc01106de 0x442c386071196 0x8fc05b825e81d3) (w 0x9840a2817883db 0x1b2435a8013047e 0xff46a781ed0282 0x37ac36486931bd6)) (q (w 0x16b40748d4f032a 0x1d5c3b083fd0026 0x26c2c3896f0eba 0xdc07c40138022) (w 0x289c27d811d0706 0xff412f8243126e 0x88c6e4409b8d56 0x289c3818a5902b6))) (q (q (w 0x144c37b809b0166 0x1a5c19086d110f6 0x26e36486cd0d9e 0x150c5d782230bd5) (w 0x1b4c1fe835514ce 0x642f786910dde 0x3a612f80b304ba 0x14cc30284b30859)) (q (w 0x1b5a0a0c1790d62 0x17ac30282230966 0x2ebc18a85430a7e 0x16452c83830076) (w 0x64059814101d2 0x904401825d04be 0xee1fe809b0c7e 0x3a62d984fd0cb5)))) (q (q (q (w 0x34741c484df030d 0x18fc074803b09f6 0xe7a01dc3fd0136 0x6410585ef07f2) (w 0x51612f80b304ba 0xff401d86370d59 0xec7088f348077 0x544010403b87fa)) (q (w 0x20d415480218d9a 0x56e2da83fd0076 0x18dc42486ad0641 0xec41a815b0522) (w 0xee009877507fa 0x39743d4818518b1 0xdbc2c7840f148e 0xee00880130076))) (q (q (w 0x13f437983b106a9 0xd645a781c3004e 0x1dd40ae83fd125e 0x56c2c7877482b7) (w 0xee3bc80110076 0x56e1a580590705 0x26dc69784f70289 0xea404d863f0482)) (q (w 0xff40ad85ad1a9e 0x8204dc0110b0e 0xea46a7809b0522 0x442c383fd0b5a) (w 0xed401340218eea 0x16b44978b4f071e 0x843ba815d0022 0x1dbc009803b0ef2))))) (q (q (q (q (w 0x2a43b640138e96 0x239c12c811b0166 0x4c0048e37169e 0x30cc03c40218022) (w 0x163c11f809501de 0x44545815d07fa 0x137c16e80f2804f 0x9c28b899f099e)) (q (w 0x840ae876d0eca 0x4400980090ca6 0x44004876c8043 0x1dcc19e8766804f) (w 0x4c0048027016a 0x1dd4010801106de 0x6ec08a8ede8043 0xe0c27a881504b6))) (q (q (w 0x442c383fd184a 0x13e469e403b868e 0x1db401d877480f3 0x4401080130012) (w 0x135c06c40138ede 0x4c3a540219da6 0xee2678ed88027 0x2a8c1ea8abd0bbd)) (q (w 0x1bdc1d081b30dd2 0x5e1c180170df6 0x14d452682310a9d 0xafc69d40958c5a) (w 0x35e4281409b817e 0x60c190883d1522 0x165c2cc84d71322 0x18dc05f8daf1da6)))) (q (q (q (w 0x163c31b89950153 0x1de428a896f0022 0x29ec15e8024816b 0x53c05a40d9923a) (w 0xdea04dc0130136 0x25bc05440b58b2e 0x9e013809a8153 0xdbc008813f0ef1)) (q (w 0x3d1c6af83208137 0x9a079c5971776 0x39b46b1409b8136 0x4c33b809a822b) (w 0x1e5c5b187948027 0x1d0c6fa87a6828b 0x1e2c6fa873682b7 0x2ddc18880948307))) (q (q (w 0x25639c87a50802 0x9942c985a30e81 0x2541598a4f1bea 0x16fa04ac0110b1e) (w 0x285c2f283430436 0x293c39c8401136a 0x60c04a85951da2 0x35942cb858f02b6)) (q (w 0x5bc0a240958022 0x293c13285930b2a 0x11da0adc78b0566 0x6ac21888d5045e) (w 0x69c2e58cd1001a 0x38545268c1f0be6 0x360d186250a6a 0x1d9a0c1c64d04bd)))))) (q (q (q (q (q (w 0x343b88595149e 0x4c04a877302b6 0x9c22c836f1aca 0x4404d80550ca6) (w 0x44c08a400d817e 0x16545ac80208027 0x2fc4b581830c02 0x441a3858f000e)) (q (w 0x1dd40068027057e 0x21646af8848801b 0x34e42ae8f4713ae 0x165c1a38587069a) (w 0x9e05f80218022 0x42006c00d0e95 0x26e3b6809582d2 0x44e3c880090f35))) (q (q (w 0xe4208ac1070ecd 0x2aec72285bb09ee 0x5020c2c6371c6e 0x228406180b30a36) (w 0x8fc31b891d1176 0xe74175414186e6 0x3620c3c6f9096e 0x18140c380030166)) (q (w 0xaac10081c70dfe 0xe1439281850282 0x18dc2738373047e 0x1c9c691814281b3) (w 0xdcc0c28efb0e4a 0x8320a0c63709ce 0xf3c72241118222 0x50e2ae838315e2)))) (q (q (q (w 0x50a06cc43b01b1 0x1b3c02c803d0e56 0x256416c85bd1aaa 0x16340a081111032) (w 0x44273837301b2 0x4a201ec2630c6e 0xf43b740d9987a 0x344a01ec00d0bae)) (q (w 0x1d92088c2bd0b3e 0x4543b6403d807a 0xf43b781d70ee6 0x25bc3b2403d801a) (w 0x4a633f8766822b 0x3a1a0a0c03d001a 0x8f41218beb144e 0x2a247a3825f0d92))) (q (q (w 0x68c25582cd05a2 0x9dc3b9842f08fe 0x50e15988a10996 0x1daa0c2c63703b5) (w 0x1db42eb81850286 0xf400681150282 0x212423587fa807b 0x5067a385970642)) (q (w 0x45401e8e4b0edd 0xf6253800d0252 0x1e8208ac1690ed9 0x26a0a1c7ad0012) (w 0xb4c06c4185807a 0x3c5c0e98d51059e 0x3660ae82b31d5e 0x61e3e680090fc1))))) (q (q (q (q (w 0xf400682e70ecd 0xe5422d83808357 0x2cc759853d16d6 0x351c545833f015e) (w 0xb8412085971a56 0x38dc16581f30b1a 0x3c5c5bd86670a32 0xacc0ae80d91aa2)) (q (w 0x1de402a876f0022 0x175c1b78631095a 0x116401e8011001a 0x1de2059c1ab030a) (w 0x340598673007a 0x3433f8336807b 0x2ce253809b0ece 0x1a3437580591ac5))) (q (q (w 0x113206cc6b10d6e 0x31b42b389f90072 0x5e413086010c06 0xe600883470b0e) (w 0x24742e181d91a85 0x165c63480ef10aa 0x31b42268566830b 0x99413082bd0c02)) (q (w 0x402f8381003a 0x442cb83470b0e 0xaf47a2818280bf 0x17c06c80390357) (w 0xd1c2cb818500ea 0x446348587000e 0x34f201cc0270bae 0x26c46af84291552)))) (q (q (q (w 0x332c219893b13de 0x31a41a3858701de 0x7ec69e405f8022 0x26c42ff842907ae) (w 0xd1c2c389ef13f2 0x307203ac01118d2 0x1d407680131a46 0x9c01c80c300be)) (q (w 0x161c00383470bae 0xf400680b30022 0x2bc46cb86f6801b 0x1d2a009ce3709a2) (w 0x55c009400d801a 0x2b0c2c681268027 0xe42013c6371562 0xd1c2ae834d062e))) (q (q (w 0xe600885871a72 0x3a2c63683d70fed 0x5c425a85f90bf6 0x22ec0788c33011a) (w 0x161c1a3823f13da 0x1b5201ec2bd0022 0x2e8c17a869302a6 0x64603809714d2)) (q (w 0x27b4590891f1d5e 0xacc0088587047e 0x1bdc6ae8dce80bf 0x157469c88a10042) (w 0x442c38347069a 0x37041be40758566 0x82059c3f509be 0x3b7c04640219822)))))))) (q (q (q (q (q (q (q (w 0xf61a3823f007a 0x9dc16883b5004d 0x9e1248d131142 0x1e5c3c88ab50f29) (w 0x2ad43a0408d8f1a 0x30e39d873d0e86 0x90c000801511e9 0x2fc132825f02f2)) (q (w 0x3b607c837e81b3 0x1f644e18409134d 0x23466687cf0f6a 0x333404087b481e3) (w 0x23604680f10186 0x1e32001c00301d9 0x1e4a061c79d020e 0x1d92076c7a3020e))) (q (q (w 0x120408e80530316 0x5aa078cac501ca 0x73a07cc71b0c2a 0x68c0c78275034e) (w 0x10ac2068932820f 0x27c1934127818e 0x1adc34686eb0fce 0xcc06381270d62)) (q (w 0x31c08d81210bc2 0x297c01a8958813f 0x8042cb8025016a 0x3c43b64025923a) (w 0x2d62cb86ca806b 0x41c0c7817f1731 0x41e02a87ca81e3 0x30ba093c4df1d49)))) (q (q (q (w 0x139c012416b8836 0x1dcc01a8768804b 0x30f40124035801a 0x34a2012c1ab0c6e) (w 0x17843088a670486 0x9401a876b013e 0x18dc08d81210066 0x96008800d022a)) (q (w 0xf242ea808d0ee5 0x20f405a850303de 0x17642cc84d71092 0x2a40a68d131142) (w 0x194c15f8ea712de 0x175c00881150356 0xce012800d1296 0x1c8c35386b901b1))) (q (q (w 0x1eda01ac5a10e3a 0x34fa046c7b10186 0x13cc04680ed082a 0x135c4c881ff107a) (w 0x22840a083b50996 0x45415f896f1a26 0x443b687750ee6 0x252c012814b0066)) (q (w 0x3843b64025801a 0x252c00687690ede 0xd42012c025018e 0x1bcc13c85691686) (w 0x3ec2de800106fe 0x5e2000c23f1e72 0x98435986af0006 0xd4430086ef0dea))))) (q (q (q (q (w 0x2d45a180371ade 0x2eec0d5800101e6 0x160c2d685e70b2a 0x600881150022) (w 0x13ac01a857f0cb9 0x25a44508d1309ae 0x442cb81ab057e 0x2fc00881150002)) (q (w 0x42000c00d004a 0x11843f14003827e 0x17da012c1450cc2 0x39401287c508c2) (w 0x1ad40bc8015023a 0x18dc79786fb059a 0x13ac6c0859302de 0x22846898a810c06))) (q (q (w 0x116415f896b1dfa 0x6ac2cb8d6503be 0x1dbc0018011013a 0x1e4c07880548007) (w 0x1f6c3d987a30fc2 0x19dc3de40158022 0x19dc3f440258f3a 0x5bc2c985950cc2)) (q (w 0x1d9c15f8efd0306 0x5404e8107004a 0xe0088d650006 0x1dbc00acf3f0ecd) (w 0x3405f80030067 0xd8a001c0011296 0x32ac1b982d906fe 0x8fc66580ef0866)))) (q (q (q (w 0xdfc1b840358c6e 0x3cc6b7845f0c02 0x1b0435a8dcb0d9e 0x39cc2ca86fb073e) (w 0x2d044ca85e71ab6 0x160c5dd8e490b5a 0xd4008834d0c6e 0x244c2ce8aac806b)) (q (w 0xce01a8032806f 0x21841e88c7b08c5 0x8f430184d709d6 0x1e3401ac96b1da6) (w 0xd4472408d8f7a 0x165404686610fd2 0x3bf40c1816f0b26 0x84408385d7057e))) (q (q (w 0x236019896f0022 0x543f080350f25 0x2fc019896f011a 0x252c00680010006) (w 0x1543bc4001894e 0x6000874a8007 0x32bc5f28a290e25 0x2bc527400d8926)) (q (w 0x56159859507ce 0x385408485090635 0xd604184ba8067 0x32c046c5a50ec9) (w 0x3245da409f8002 0xfb411f8001021e 0x27c04a40a985aa 0x1dcc3b687750252)))))) (q (q (q (q (q (w 0x2d0c1e78b28813f 0x267404f876e816b 0xada04fc76d012a 0x2d8c2d481d1000a) (w 0x2e9445d816f0032 0x14e4159891d015e 0x1611f8001092e 0x27c01989cf0ed5)) (q (w 0x2543b980010eda 0xeaa019c76f0eda 0x1d9404ac001111e 0x389a005c00d0016) (w 0x40d183ab1c56 0x1e340888026801b 0xb34265800d0f2a 0xacc00584ab1142))) (q (q (w 0xcc000876f092e 0x2743b587750022 0x2e00880330ede 0x6f401682bf1871) (w 0x68c1d5888f00ee 0x36000876f092e 0x1dbc006867f0f15 0x1e6406987a8801b)) (q (w 0x36000876f001a 0x68c1d586851125 0x343e385f7108a 0x27422c86310016) (w 0x4401980010ede 0x1dbc2d281288017 0x42005c7750016 0x34c3b3400d9b3a)))) (q (q (q (w 0x27e3b2802d8002 0x1de2005c99d0015 0x1de205fc00105da 0x1dbc00580c38ce6) (w 0x28d43b440c78eea 0x247a064c7350ee2 0x543b840cb815e 0x41c24b80c7001a)) (q (w 0x1dbc008809d0016 0x27c006c0010066 0x2c008809d020e 0x1eb2063c0330ede) (w 0x39aa06cc6730cfe 0x3b60088a430cee 0x1fcc078c2bf0825 0x41c07684970fd2))) (q (q (w 0x43b78011013a 0x125c07887a481e7 0x3cc3ba86770002 0x3406380d901da) (w 0x1dbc04e800b020e 0x252005c0110066 0x36005808d1c2a 0x3600681290edd)) (q (w 0x44006813f0ee9 0x4019800b00de 0x2361418206801b 0x52c0b1889b05f9) (w 0x280439b40958002 0x3b60988000818f 0x4dc029807d018d 0x2e9445a8311012a))))) (q (q (q (q (w 0x1e64159815b015e 0x14d429c830b1cba 0x23400882f3092e 0x1bc3b7800d0186) (w 0x401984590016 0x2540618004812b 0x163b7800b001a 0x15da04ac9eb0001)) (q (w 0x1e6a026c1a5009a 0x364046878b0cee 0x1bc3b7800d000a 0x401984590016) (w 0x3c64198000818f 0x1344ac81910be5 0x189418080ed01ca 0x1bc24b85350f5a))) (q (q (w 0x31c078827d0002 0x3400280d9011a 0x43b7845900de 0x2743b5800b0066) (w 0x1dcc00880330ede 0x40c3908132800b 0x10bc5c88e250eca 0x2e000876d090a)) (q (w 0x11643b280bf0119 0x15640028e1f0016 0x2e7c57b400d8016 0xacc1fe80f500fa) (w 0x1da43b887750192 0x68c0088a470002 0x15640028765017e 0x2cf4013408d801a)))) (q (q (q (w 0x1e543c682b30222 0x3404684fb06ee 0x440058559000a 0x52c10a856c8017) (w 0x1d940d18655037e 0x2c00080830936 0x361e580048017 0x4408a800b0ab2)) (q (w 0x2c2ac85a4804f 0x26a005c767004e 0x1de2013c559001a 0x9c005876508ca) (w 0x225c002400b8002 0x98c00586370ab2 0x183404b8dce8017 0xf44f6805f180e))) (q (q (w 0xacc11f8b210b0e 0x44757891f0032 0xf2c00287670ed2 0xf2c13e876e804f) (w 0x9e3b68273004e 0x4bc0b58a9f0199 0x2dc000814b1c8e 0x35b202fc2b3123a)) (q (w 0x17c17e8ba303a6 0x247445d8019016e 0x424d823f0196 0x9c00687670566) (w 0x19fc33b80f2801b 0x4013806f0ede 0x1db41e5800d05e6 0x19543428094801b))))))) (q (q (q (q (q (q (w 0x3acc58f40198002 0x97c12e80af02de 0x202c02b8380804f 0x97c38880b70622) (w 0x17e005877280af 0x9c14286031bad 0x15b417b8215059a 0x6443b280190296)) (q (w 0x424b82b3143a 0xa4c02b4027868e 0x7d43b8873505c2 0x640a5851905ee) (w 0xd1c01387650776 0x1da400084970566 0x103c3398e64804f 0x17c022876f004e))) (q (q (w 0x34008800b0ece 0x1160068764804f 0x30c3ba80151349 0x1dbc24d83bb00de) (w 0x114013876700f6 0x19cc52440158002 0x1ec3b780151c02 0x9c03780110016)) (q (w 0xb9c00ac7670002 0x16ac5f78eec804f 0x27e44d884f30bfe 0x3943b4834713de) (w 0x316a02bc05f05d2 0x3c02b8cbf045a 0x407f85751096 0x5c2cc846880af)))) (q (q (q (w 0xec1fe81890efe 0x1fbc3de87f3068e 0x10ec005802700ae 0x5402280d30ede) (w 0x36f400740178002 0x8d407f85751096 0x5c701840f1cca 0x540058011008a)) (q (w 0xdb46b940178002 0x331c2658f0f0a46 0x3fc2ba800f0662 0x34c3b780830016) (w 0x424d80190296 0x26841638748804f 0x126c00c8161004e 0x5c3b280d30ede))) (q (q (w 0x1db40008015001a 0xe200acc2d001b 0x1e2c3ce8017807a 0xe600280b9004f) (w 0x344c03a80211df1 0x9c15980390f1a 0x560068015000a 0x256c35e8d390db1)) (q (w 0x20f41a385b70aba 0xf2c3cb8c470f1a 0x86005801109f6 0x1dbc04f80170ed1) (w 0xbcc0068021000a 0x2e43b34015802a 0x1d9200bc765001a 0x26743ba40218796))))) (q (q (q (q (w 0x5c010876f0cfe 0x400a806f001a 0x444ec8768802b 0x1cd410e8074802f) (w 0xeec01682fd0ed2 0x125c00c82bf0296 0x17c00b876f0002 0x12a200bc015001a)) (q (w 0x424d80190296 0x84016876e8043 0x9e00a8017001a 0x167426b8ac31b61) (w 0x228410b821d05a2 0x18dc17e82f71a26 0xafc01387350ee2 0x84002876f0776))) (q (q (w 0x126c03780190296 0x400a800d002e 0x6c3bc40058eda 0x30b4008800b000a) (w 0x3479e876e801b 0x163b68011000a 0x1d9a006c01102d2 0x1422c800d0152)) (q (w 0x95c002400d8eca 0x122c3b740158022 0x25a40578886802f 0x5c000882f000a) (w 0x3400a80050002 0x2f8c57f400d8eca 0x5b4261893f011e 0x4400480f70ed6)))) (q (q (q (w 0x52c31783930206 0x4247808319e2 0x5628a8005001a 0x2c3e2860b0f8d) (w 0x18bc1c9848f0206 0x5e0008005001a 0x13cc5a684211271 0x52c00a8017127e)) (q (w 0x20c09980af19e2 0x140068103091e 0xac44b840158002 0x52c05780151062) (w 0x123c0418cf10266 0x400681030c5e 0x4ac1cb4015800a 0x98c242809516aa))) (q (q (w 0x34081862f0016 0x212a00bc0050002 0x40c317800b1692 0x660028001001a) (w 0x4cc0a580af12e1 0x34081862f19e2 0x5a00dc0050002 0x121400d4015802a)) (q (w 0x94c4c2884b0f96 0x240068001047a 0x6e1588011000a 0x61c3a4848b1931) (w 0xb3417b8bd702a6 0x50c158801b0512 0x440048459002a 0x400681030c5e)))))) (q (q (q (q (q (w 0x37940434015800a 0x8dc20c808f1b7a 0x3dc023816d156e 0x197c67880110016) (w 0x18bc00081030106 0x33e40068015000a 0x540058011002e 0x3c2928cac802f)) (q (w 0x33c409983990056 0x3c0c04180710812 0x3431780010206 0x4400b80bb000a) (w 0x14000800d04e6 0x12141314015802a 0x540028001002f 0x3c241828288802b))) (q (q (w 0x33c431782350382 0x6e08180830266 0x1dac39a84dd1201 0xc1c071801b0eea) (w 0x20c1c9889f0266 0x3400081030c5e 0x98a010c015000a 0x4010c0210412)) (q (w 0x5400680050016 0x6e202801a804f 0x6c1cd830519e1 0x14000800b0fba) (w 0x101a015c015001a 0xac5a8884b07c2 0xcc30587dd0036 0x40c0058459004e)))) (q (q (q (w 0x540028001001a 0x33c40418018804f 0x34002800102ca 0x843f04019802a) (w 0x2c0008019004e 0x3400880050012 0x40028017002a 0x23641168de4802f)) (q (w 0x6c32f8a490336 0x44005848f0106 0x400681030c5e 0x4600b8015000a) (w 0x4413184850411 0x34002800b0002 0x1bc3b84001802a 0x10d41b240058ed2))) (q (q (w 0x1bc728870f0af2 0x41ed842f090a 0x3600086dc8017 0x38740e7800104f5) (w 0x263c053810b0c86 0x46000862b0a6a 0x39d4634820f1a79 0x161c1a38cf705a6)) (q (w 0x2aa00ac0ef1ba2 0x3a843128e1512c2 0x1c5c00740178002 0x70402080199046) (w 0x1c3c11a88cf0372 0x217470b401b8002 0x190c1e08bcb075a 0x18ac29a8b631c2a))))) (q (q (q (q (w 0x3772010c0010e1e 0xcbc014848106be 0x2cac1c140278002 0x2f44454402992ce) (w 0xae000870f065e 0x38ec1a388ed0f31 0x2d3c3f5402d89f6 0xb627d8151005a)) (q (w 0xce3d988af0f19 0xa62c283fd0051 0xe9c00784bd1799 0x21041ed84350e7e) (w 0x1c3c728800b090a 0x2e00081f10002 0xe6000890f0591 0x1b40db804b0265))) (q (q (w 0xb2419c81e1001e 0x9b439f870b049a 0x394424b8271124e 0x154201ec0010e1e) (w 0xa842c980458f06 0x12e00084a2808f 0x154a02bc0010131 0x43878b6303d6)) (q (w 0x1629c800480bf 0x20ac12680390ee9 0x394438787df04e2 0x6ca038c00100a2) (w 0x18c059838300ba 0xff41a381891882 0x14038803b0ee6 0x1bc21d8539081e)))) (q (q (q (w 0xf43b782a10eda 0x93401c805f0016 0x1f7c13880511056 0x1ddc0008e510e1e) (w 0x1e1437340058e96 0x340c0ae8729051e 0x1da2005c63705aa 0x9c3dc40398046)) (q (w 0x3c0201dc0390fa6 0x18dc3d985e701d2 0x19842c985e6807b 0x2d0416c82db007a) (w 0x43878bbb0b5a 0x39c010879c807b 0x323c01387b30f6e 0x175c3878539007a))) (q (q (w 0x397a01ec0010076 0xf42c18c8f004e 0xec2eb870f0a72 0x1d9a013c1150002) (w 0x10a005c0050016 0x67400c403b849e 0x8d446781b9035a 0x438782730016)) (q (w 0x18dc69787750017 0x2aea00cc76f0ab2 0x43c008800b1c6a 0x2e00c8637000a) (w 0x1fac07380210f51 0x2e00c80050016 0x2c3ed80110fb9 0x5645b1400b8032))))))))) (q (q (q (q (q (q (q (q (w 0x6400587cd0fa2 0x2e08a80010e1e 0x2c0138b830edd 0x79414c400b800a) (w 0x1dd2008c76f01de 0x66437d40198072 0x199c08f8e9b00b2 0x83c00a815d1c6e)) (q (w 0x357c03c401581de 0x31a453989ef1cea 0x5c73187a7068e 0x3bc10787ad0f52) (w 0x56008801506de 0x31c413f80af0999 0x7040dc80530322 0x4077870f046a))) (q (q (w 0x6400a87750043 0x1f6a00ac0050016 0x1ecc00b88170a0a 0x543f087dd0046) (w 0x4600580050022 0x47c0588d531609 0x5440828e39017a 0x44002800b01de)) (q (w 0xb5408a400b8ede 0x143b382b91772 0x1ee2008c00b1e7e 0x138200ac03900ae) (w 0x1ca414082450692 0xb546c88bc712ca 0x30c07786370d42 0x1240e74017802a)))) (q (q (q (w 0x51c40840198456 0x64126826f015e 0x344c15081e7001e 0x28fc2c982cd11ba) (w 0x1e9c5b18e150a96 0x66000870f0d42 0x5c00c86730f59 0x443ba80150042)) (q (w 0x1da2008c00b000a 0xae4478401580ae 0x6606f8e3e802f 0x26fa00bc0170229) (w 0xc3c1348227045a 0x3b8432381cd0542 0x1b4c0a5814d0446 0x166c36686c50116))) (q (q (w 0xb6c16c82cd0bce 0x42c786371ab6 0x16b45a081950ece 0x163c28a870f1776) (w 0x5e0008017002a 0x344c17c8cb31d69 0x1dcc5b1859311ba 0x542c78637002e)) (q (w 0x5e08a80010e1e 0x1da415c814f0031 0x59c2f6401980ae 0x542c786a10ee6) (w 0x78c2b14015802e 0x79c2d4818d0396 0x2d8c02f86430782 0x42eb870f0a6a))))) (q (q (q (q (w 0x10a42d78c7a8043 0x27e473a8edf1846 0x3bc1a389ef14e6 0x19dc3d340238b1e) (w 0x9401080230fde 0x15c00b8019002a 0x1400585150022 0x401d40058eee)) (q (w 0x44c6e286e08017 0x46000874d0676 0x3d02002c0050ec9 0x6840dc81bd040a) (w 0x22dc0058915001e 0x56000824b0e1e 0xa743b64005800a 0x17c40d64017800a))) (q (q (w 0x154419a81c91796 0x18cc442860917a2 0x4002801f0e1e 0xcd45e585508033) (w 0x8600089bd0fbe 0x8e18482c30ac5 0x960008633110a 0x112c013c2a10849)) (q (w 0x1424a876f0e1e 0x26ac3ae40398002 0x1dbc01c87610cda 0xac006874d0ea2) (w 0x141798019092a 0x1400685c08073 0xcc71889648077 0xce07782d5167e)))) (q (q (q (w 0x6b411b88b91899 0x19b40be87e10392 0x1254225801f0a72 0x1438782f30032) (w 0x2534010403d8002 0x7c0778033007a 0xe4150802b002e 0x1c3c22584950076)) (q (w 0x400282f30032 0xce27d8ca68043 0xcc01e8b830f31 0xe4010878d0f26) (w 0x5c0158019092a 0xbf2010c2f3000a 0x1d3a01cc1270122 0x84002800d0036))) (q (q (w 0x19c453183b28077 0x34015874f0ea2 0xec1de80050fe2 0x360108005002e) (w 0x19b43d381e50f59 0x3bc010801f0036 0x6e0028017001a 0x1e7433881e50f79)) (q (w 0x5c00680ef0042 0x6201dc0050056 0x1c3c005800f004a 0x660008005119e) (w 0xa43d486710fe5 0x7c01d8347005a 0x6c00b800d0042 0x9600080050e1e)))))) (q (q (q (q (q (w 0x940e2802d0f6d 0x84002801f0056 0x3600d8017001a 0x125400780230f45) (w 0x64005844b119e 0x3400080050e1e 0x1600a87650042 0x2772006c13511b9)) (q (w 0x6f464a806b02da 0x1c3c1898083009e 0x11f200ac48f0002 0x9b4432861512a2) (w 0x13c1158157049a 0x138c03681010382 0x5438788c1071a 0x4002851505e6))) (q (q (w 0x3c03b8c94802f 0x6e17187ca8033 0x23041c680170031 0x1c3c002873f002a) (w 0x5e000851505e6 0xb7c46e80470369 0x1400b87530ec2 0x5e000876d0e1e)) (q (w 0x70411b87010e8d 0x1eec1c6801900da 0x1d7c26d873f002a 0x5c02a86270f92) (w 0x1c3c1798515000a 0xbcc34480010eda 0x1543bb40178a2a 0x5e00b80050043)))) (q (q (q (w 0x1d2c00080510029 0x3474140158a2a 0x1454002879f058a 0x1ce2006c0010c6e) (w 0x64644806d0786 0xe34028873f0f3a 0x4002870f1182 0xa8402088728047)) (q (w 0x8d445081c10372 0x1c3c01182df0e9e 0x5600a8001000a 0x40a180510ec1) (w 0x8c00a876c8047 0x1a2200ac00500aa 0x1402a851500a2 0x1d2c0008017002a))) (q (q (w 0x1d7c02887aa802b 0x400b80150047 0x1724019801a802b 0x5400280550e1e) (w 0x11200ac7770002 0x1c3c0e081e103d2 0x1c3c00640178002 0x1402880550f5a)) (q (w 0x8c00a874b0002 0x1daa006c001002a 0x1d9452d8015800a 0x1e0c47c400d801a) (w 0x2284150801b8002 0x1c3c33687790c6e 0x34000801509b6 0x1c3c00d40238eea))))) (q (q (q (q (w 0x14067401b8002 0x7a416440258002 0x26f412685510716 0x1c3c13682710fbe) (w 0xee43a540298002 0x8c17985d70a2a 0x2bc018402b801a 0x80c0e7824d04da)) (q (w 0x1b40e08017037a 0x1c3c00f873f0032 0x1d4200bc001001a 0x94150801711ce) (w 0x426d80230e1e 0x393200bc0150056 0x1c3c012401985e6 0x6400b40258002))) (q (q (w 0x402883b8802f 0x1416285228033 0x6408683fd00a2 0x5c00685150bae) (w 0x14472680010046 0x151a00bc74b0002 0x324464a401985e6 0x18cc01480af1446)) (q (w 0x1438780190c3a 0xbcc08785d7003e 0x34011801702ba 0x394c0d640198002) (w 0x1c3c01282a10392 0x574179800d003e 0x6600080170032 0x2dc43df85c90a75)))) (q (q (q (w 0xae00286710f96 0x140158b830f5d 0xe1a015c0050f3e 0x1e8465a873d0806) (w 0x45b8870f127a 0xc64d987d6805b 0x288c08c80531929 0x54401480ef0182)) (q (w 0x187433886330f42 0x43c00f80050062 0x640158b710e1e 0x40068023002e) (w 0x18dc6c7801a8053 0x6401584db0052 0x6e00680170046 0xa60a887890f39))) (q (q (w 0x9415085c91141 0xa5c3de4025800a 0x9426d80290ce2 0x8c00c801b0056) (w 0x1e3200dc017001a 0x19c43cd802d1706 0x5c00f87970046 0x3400c801b0f16)) (q (w 0x5e0008268801b 0x9c200cc00104d9 0x4068401b8002 0x9600080d48047) (w 0x372014c00101ad 0x4127402b8002 0xc60008176805b 0x932019c0010495))))))) (q (q (q (q (q (q (w 0x4370403b8002 0x1060008706807b 0x1cba021c00113e9 0x43c140458002) (w 0x1260008730808f 0x164202bc0010d8d 0x405640598002 0x17e000884080bb)) (q (w 0x2252031c0011111 0x4463406b8002 0x1c600088ea80df 0x217203ac00111dd) (w 0x448540798002 0x22e00082f0810f 0x208a046c0011661 0x4191408f8002))) (q (q (w 0x256000881e8123 0x36a04bc0010471 0x448b40998002 0x27e000846e8137) (w 0x14a2053c0011ca1 0x40ba40a98002 0x2b6000870e8157 0x25fa028c00100a1)) (q (w 0x40c040b38002 0x19e0008066816f 0x5ea05cc0010a5d 0x40d740bb8002) (w 0x306000873e817f 0x211a061c001116d 0x434040c78002 0x32e000868e8193)))) (q (q (q (w 0x12e2039c00100e5 0x40f840cd8002 0x6000828c819f 0x2162006c00d0edd) (w 0x18603086e5132e 0x164c15080470aa1 0x14194864b0c9e 0x1f52056c0ad0c6e)) (q (w 0x41c3e440d18a1e 0x2b4002800281a7 0x65c00640038eee 0x1d9a002c0ad0006) (w 0x17ec4e6400d819a 0x31c05780151372 0x188c0064015800a 0x1406180150006))) (q (q (w 0x1d9c6e2805e8007 0x163b5876d0e96 0x143b380e70ec9 0x10e417d40058ede) (w 0xb540ab801317ae 0x89402d8120801b 0x3ac52f86d11cde 0xa9447e86c90d2e)) (q (w 0x232417b8a7903aa 0xc34557401385aa 0x2c41068e37017a 0x1640074015841a) (w 0x2dc00c405980f2 0x94045405b8056 0x1cc02d89c7001e 0x14012c62f0066))))) (q (q (q (q (w 0x4b2002c76d0ed6 0x20c24780cb0166 0x343b4408b8006 0x1d2c21d80270116) (w 0x2ba2006c0050eca 0x4cc011802907b2 0x9e001848f0106 0xa669b8b1d1321)) (q (w 0x140aa800d0edd 0x254099400d8ece 0x1cc081848f0106 0xa6c05d81ce8117) (w 0x3c011805d0036 0x172409d405d8196 0x2fc045805d0542 0x194c039874b0002))) (q (q (w 0x6001862f0876 0x2a4a02ec067127d 0x3c34147894700c6 0x13f43b884db177a) (w 0xc0338a6f00ba 0x1dbc00680050002 0x63b687770ece 0x23c00780b70035)) (q (w 0x33402c400580f2 0x36019862f00e6 0x563b481510029 0x1b343b98ab70b89) (w 0xab42ce8a950dee 0x13cc27b84fd0582 0x147c45088dd0ee2 0xc2718151002a)))) (q (q (q (w 0x3a006c00d0eca 0x343b54015816e 0x363b780010096 0x3400080510245) (w 0x17604b876480b3 0x17400189470ee1 0x1dc202ec43b0b92 0x16402e800300c6)) (q (w 0x1db43b78001001a 0xc3b840018eee 0x1662c0809e801b 0x87a02ec5c91711) (w 0x1e943cf874f144a 0x18cc2e4848d00ba 0x175c310829d19da 0x1763b680030002))) (q (q (w 0x1f0c3da89210fc9 0x17434340638006 0x2e2c3e0405d8ca6 0x1e8c00087cd053a) (w 0x3c7c57a405d80ba 0x10bc3298b810606 0x3c3c2b540738906 0x4e43da407995ea)) (q (w 0x1ce0018072812b 0x194c0398f0f1919 0x1e60008b7100f2 0xefa04ac0030129) (w 0xc02882f3064a 0x7c03c80951706 0x174798867b16e2 0x2a43e040798002)))))) (q (q (q (q (q (w 0x1ecc4a384cb00e6 0x2dc479880790fb2 0x1db4001800100ba 0x2841ad800e8003) (w 0x331c5e2803d00ea 0x201ec49b03ee 0x18645734001827a 0x6000876e80bb)) (q (w 0x52009c14f0025 0x9c1af804f01fa 0x22420a8bc50106 0x15fc01b40158916) (w 0x428a80a2804f 0xae4124403785aa 0x4201bc2d5006e 0x463c8842f08fe))) (q (q (w 0xbcc00880250ed9 0x52008c0370002 0x11c43b44015806a 0x9cc00a800d0ed6) (w 0xb3401440158002 0x22c31782890ed2 0x1d9414a876b0066 0x3400a80010a2a)) (q (w 0x1d2c3ba876d0022 0x426c87768023 0x1443b340118022 0x463a58011002b) (w 0xd606280e10001 0x1b9c27584d700c1 0x26044508277157e 0x360c3c682b9029e)))) (q (q (q (w 0x1daa027c00d0c6e 0x96179804f004a 0xa469b80b51ba5 0x428a878d1222) (w 0xc58e86371b06 0xb5c05a8858809f 0x1da401483191a6e 0x18dc6c180010a2a)) (q (w 0x13c0338abf163a 0xdc0068035004a 0xd7407c40118022 0x1d9455b84870666) (w 0xc01b80110002 0x460018011148a 0x963b3867f0001 0x1df2008c76d0022))) (q (q (w 0x47c17d8053042a 0xb3414580e500ce 0xcc31681a3050e 0x1ddc00887748053) (w 0x463ba80010cf2 0x52c0a9831700fd 0x1ca442482f70492 0x125c05382b90c6e)) (q (w 0x404e82d50ed6 0x3afc06440358022 0x1dac00084970172 0x404e80350eca) (w 0x1d2a01ac74b0022 0x563bb8035002a 0x337c1e9856119ed 0x343b2863d05aa))))) (q (q (q (q (w 0xd63b3801119b2 0x10a463580570c09 0xd3442c8ac30d92 0x1dcc29880270b72) (w 0xd40338029157e 0x18dc6c1801305e6 0x54012800d0022 0x19e400040118eee)) (q (w 0x149c01e40118022 0x124c20a80a70106 0x4600887748027 0x1a0a00ac6231395) (w 0xbcc00885d70ca6 0x445dd8772804b 0x96012801f053e 0x64414382cd1775))) (q (q (w 0x3a9c00840279392 0x1d9a014c777001a 0xa4000867d004a 0x1606680048003) (w 0xcc2d6857d004d 0x4400080290c46 0xa400f800d0ee6 0x172008c1150003)) (q (w 0x96001806f0196 0x13c2013c0110eed 0x30fc067805f098a 0x4dc09287748053) (w 0x1d2c05380830026 0x15ec70740138926 0x125c01287790542 0x1d2c000857f014e)))) (q (q (q (w 0x34c03d876f0026 0x342bf8027000e 0x5cc2e740138002 0x26043c08d8d06d2) (w 0x15fc29882b9029e 0x4c3b280ef1d3a 0x9e3bb8027001a 0x23c007804912e5)) (q (w 0xde0008778806b 0x11201ac6290069 0xa2c14380e5129a 0xdc31480350342) (w 0x156429b82f300b6 0x4c01380670066 0x1c08a40138006 0x4c06980551c02))) (q (q (w 0x1e00180010ab2 0xbbc05d80930081 0x6841458287007e 0x18a4019805b006a) (w 0x1e00387768027 0x88418883670e65 0x124c339875d0a8a 0x15415c807b0ede)) (q (w 0x2f543b940278006 0x26404d83a70812 0x9c0cf849b0106 0x2f52013c055000e) (w 0xda01ac3a70812 0xf9c7074027804e 0x29c24b8771148a 0x1d2c00180550572)))))))) (q (q (q (q (q (q (w 0xdc013807b0ede 0x339c0528466804f 0xf6077841109e6 0x1f92020cd4118f5) (w 0x2343f18069007a 0xf441a9837906ea 0x9fc30086031276 0x1a4464386b70dde)) (q (w 0x3a6c05881a914ea 0x53c3c0811f1d46 0xdc008800701de 0x1ddc3b28003004e) (w 0x20c0fe8034804f 0xd604d8497014e 0x14dc3f7801300a9 0x10a01ec0030002))) (q (q (w 0xcc05b81bd0ffa 0x23a021c1a30c5a 0x5c00c8093007e 0xdc02a82ef0176) (w 0xf40d18d9b181a 0x9c019800705e6 0x24c06540198002 0x271a01ec88f00ee)) (q (w 0x1fb40d18d9b0086 0x24a021c0010066 0x2c00b800f007e 0x134756400b8066) (w 0x10c314801b008e 0x1fd417780bb007a 0x1fb40d18d9b181a 0x1c00c80270066)))) (q (q (q (w 0xbbc05d87fd0002 0x1fb431481a3181a 0x9c01980190fea 0x4ca003c001000e) (w 0x1db200bc0a7093a 0x19bc318801f0052 0x1da200cc61d1152 0x284c038842113f2)) (q (w 0x1dcc001845901ca 0x187400f88a90032 0x1c00b8007006e 0x39fc3b740178ed6) (w 0x19b43b48775001a 0xdc30e89830cde 0x3d200bc017000e 0x1f1c3e187af0b02))) (q (q (w 0x1ee200cc0030f8a 0xc3da87b70122 0xc63387e4804f 0x1d040af88e68053) (w 0x136c01380291cfe 0x1dbc150816f0032 0x8c05980c10eda 0x3c676897b005a)) (q (w 0x5c03b806d00fa 0x187400f866f1306 0xc00380370cda 0x67411440178e96) (w 0x2ec05b81cf001e 0x73a007c03b005a 0x6f40e0819d03c2 0xec007801b192a))))) (q (q (q (q (w 0xe2007c01f0122 0x187417f4019905a 0xe92011c007006e 0x8c3b540278006) (w 0xac04283c68047 0x5741b7810f004e 0xdc336877507fa 0x1db40118007002e)) (q (w 0xda400c892e804f 0x2c544b3819302ba 0x7c1a08531068e 0x3bc5bd8dd1000e) (w 0xc00b815d0046 0x1dd400f800d0ee6 0x9c00380370cda 0x1c01b89870eca))) (q (q (w 0xd8401b40198ed6 0x6c40034023800e 0x1b0a014c76d004f 0x2dec74e84410bea) (w 0x136c014842301de 0x8c00b815d14fa 0x1bdc08b40298032 0x2dec27c8369105a)) (q (w 0x18c401480d111c6 0x29f426d8b03000e 0x8c00b815d004e 0x242400740238032) (w 0x313c3c887370102 0x1e5c3cc878d16e2 0x136c00f80230f2a 0x1c01b866d0032)))) (q (q (q (w 0x1643f5400f8006 0x10ec0318e7f0632 0xdc336800f06de 0x6400b8007003e) (w 0x3c4c38036801f 0x4c3b5400f800e 0x7c29b82f3006e 0x5e001800f000e)) (q (w 0x3e0038015001d 0x1fca00ac679000d 0x3c51c80151e26 0x7c3f787e90fc2) (w 0x400b807b000e 0x1ec00389870006 0x19d4007c767000f 0xc200ac775006e))) (q (q (w 0x3bfc52986b9003a 0x54427183f30476 0x12c00685890b2a 0x1ddc00a800f0022) (w 0x1c33987a2801b 0xdc00687750cea 0x5677f80aa8023 0x7400a84d7005d)) (q (w 0x15c47898851154a 0x6a00ac5950a62 0xf9c5bc82a102de 0x29c01a87a70b2a) (w 0x1e9424985d71cd6 0xf9a00bc003000e 0x66057806b0292 0x325c34f86bb048d)))))) (q (q (q (w 0x5340d48e5900ca 0x5400c881118e2 0x165424980170e9e 0x1e2c3d2879d1cd6) (w 0x34c00387a30f42 0x2400885d7001a 0x560008003006e 0x5433b800d0edd)) (q (w 0xc744594015806e 0xad474e8347162a 0x163c298857118d2 0x180466440178b2a) (w 0x16545608be903ba 0xfc471740198002 0x6c18a80408037 0x6600c831d146e))) (q (w 0x29c24b832d0049 0x3bc00b80188037 0x1e942ca801b0e9e 0x1c3d187a10f16) (w 0xdc004800d01a6 0x4400a858f06de 0x3c0030002 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,229),(2,1108002619275010182),(3,1116998272918954068),(5,7859173263545417785476),(6,2031713),(7,192),(9,1148542164089176247),(16,17114792148),(25,1499315),(27,254),(45,14295646341),(67,140200686051463),(93,1417381),(105,136353669955668),(375,140200551833772),(465,16711688318),(1542,1040435979809603750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0xdc00386770edd 0x2a003c777001a 0x303414582ef0176 0xcc02d86290346) (w 0x4c04380048013 0x1c31480090a6e 0x4001803701a6 0xc21d80208007)) (q (w 0xe8c0074003806e 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h116 h122 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1154 u151 151),Z2030,(R u57 Z2927 57)⟩,⟨(R u84 Z186 84),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2251,(R u128 (R Z3311 u126 126) 128)⟩,⟨Z547,Z1640,Z2399,Z3670⟩,⟨(R u84 Z923 84),(R (R Z1842 u44 44) u164 164),Z2650,Z4041⟩⟩,⟨⟨(R u65 Z63 65),Z1202,Z2064,(R u121 Z3028 121)⟩,⟨(R u65 Z434 65),Z1500,Z2267,Z3352⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1730,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u84 Z970 84),(R u101 Z1889 101),(R Z2776 u53 53),Z4069⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u14 Z472 14),(R u62 (R u14 Z1520 14) 62),(R u101 Z2311 101),Z3505⟩,⟨(R u14 Z683 14),Z1765,Z2553,Z3910⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u101 Z1937 101),Z2837,Z4115⟩⟩,⟨⟨Z159,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z507 u78 78),(R Z1579 u15 15),(R u14 Z2344 14),Z3611⟩,⟨Z820,Z1801,Z2613,Z3939⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2872,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),Z2042,(R u121 Z2936 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1390 u92 92),Z2255,(R u128 Z3315 128)⟩,⟨(R Z559 u79 79),(R u128 Z1647 128),Z2409,Z3697⟩,⟨Z927,Z1853,Z2658,Z4049⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1214 84),(R u57 Z2076 57),(R u121 Z3038 121)⟩,⟨(R u65 Z447 65),(R u14 Z1506 14),Z2271,Z3424⟩,⟨Z600,(R Z1737 u33 33),(R u128 Z2480 128),Z3823⟩,⟨Z981,Z1905,(R (R Z2803 u117 117) u126 126),Z4075⟩⟩,⟨⟨(R u65 Z127 65),(R Z1256 u17 17),Z2156,(R u62 Z3178 62)⟩,⟨(R u14 Z476 14),(R (R Z1550 u78 78) u126 126),Z2325,Z3521⟩,⟨(R u14 Z690 14),Z1774,(R (R Z2565 u58 58) u178 178),Z3917⟩,⟨(R u85 Z1060 85),Z1958,Z2841,Z4121⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1336 u92 92) u122 122),Z2198,Z3252⟩,⟨Z516,Z1586,(R u62 (R u14 Z2348 14) 62),Z3635⟩,⟨(R (R Z825 u78 78) u79 79),(R Z1813 u97 97),(R (R Z2619 u59 59) u179 179),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R (R Z2884 u64 64) u184 184),Z4147⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1171 85),Z2049,(R u121 Z2940 121)⟩,⟨Z403,(R u21 Z1449 21),Z2259,Z3319⟩,⟨Z566,Z1712,Z2425,Z3756⟩,⟨Z936,Z1866,(R Z2671 u20 20),Z4055⟩⟩,⟨⟨Z88,(R u84 Z1221 84),(R u121 Z2096 121),Z3052⟩,⟨(R u14 Z460 14),(R u14 Z1512 14),(R u37 Z2278 37),Z3488⟩,⟨(R Z614 u92 92),Z1753,(R u57 Z2490 57),Z3868⟩,⟨(R u84 Z1018 84),(R u37 Z1910 37),Z2813,Z4104⟩⟩,⟨⟨Z139,(R u121 Z1274 121),(R Z2166 u122 122),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z488,Z1557,(R u14 Z2333 14),Z3545⟩,⟨(R u14 Z790 14),(R Z1787 u33 33),(R (R Z2589 u116 116) u122 122),Z3928⟩,⟨Z1076,(R u37 Z1969 37),Z2852,Z4126⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1340 u92 92) u122 122),Z2215,(R u128 Z3297 128)⟩,⟨Z528,(R Z1603 u79 79),(R (R Z2379 u78 78) u126 126),Z3645⟩,⟨Z900,Z1819,(R Z2641 u116 116),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u21 Z1130 21),Z2017,(R u128 Z2900 128),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1191,Z2056,(R u121 Z2944 121)⟩,⟨(R u1 Z415 1),(R u85 Z1482 85),Z2263,Z3325⟩,⟨(R (R Z587 u44 44) u140 140),Z1726,Z2444,Z3774⟩,⟨(R (R Z959 u17 17) u20 20),(R Z1870 u116 116),(R u62 Z2767 62),Z4061⟩⟩,⟨⟨(R u1 Z102 1),Z1228,(R Z2112 u97 97),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u14 Z466 14),(R u62 (R u14 Z1516 14) 62),(R u37 Z2290 37),Z3496⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1758,Z2541,Z3903⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u101 Z1932 101),Z2824,Z4110⟩⟩,⟨⟨Z150,Z1288,Z2170,Z3231⟩,⟨Z500,Z1566,Z2340,Z3557⟩,⟨Z794,Z1797,Z2594,Z3932⟩,⟨(R u21 Z1081 21),(R u37 Z1974 37),Z2860,Z4133⟩⟩,⟨⟨Z182,Z1358,Z2220,(R u128 Z3307 128)⟩,⟨(R Z538 u15 15),(R (R Z1630 u64 64) u160 160),Z2387,Z3663⟩,⟨(R (R Z906 u17 17) u20 20),Z1828,(R Z2645 u116 116),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u21 Z1141 21),Z2025,(R u57 Z2923 57),(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1156 85),Z2031,(R u57 Z2928 57)⟩,⟨(R u84 Z187 84),Z1384,Z2252,(R u128 (R Z3312 u126 126) 128)⟩,⟨Z548,(R u128 Z1641 128),(R Z2404 u15 15),Z3689⟩,⟨(R u84 Z924 84),(R (R Z1843 u44 44) u164 164),Z2652,Z4042⟩⟩,⟨⟨(R u65 Z64 65),(R Z1203 u20 20),(R u57 Z2067 57),(R u121 Z3029 121)⟩,⟨(R u65 Z437 65),Z1501,Z2268,Z3353⟩,⟨Z592,Z1732,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u84 Z971 84),(R u101 Z1891 101),Z2791,Z4070⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z473,Z1527,(R u101 Z2313 101),Z3506⟩,⟨(R u14 Z684 14),Z1770,Z2560,Z3911⟩,⟨(R u21 Z1044 21),(R u101 Z1938 101),Z2838,Z4116⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1313 u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3239 128)⟩,⟨(R Z510 u78 78),Z1580,(R u62 (R u14 Z2345 14) 62),Z3612⟩,⟨Z821,Z1808,(R (R Z2615 u59 59) u179 179),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z2875,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),Z2043,(R u121 Z2937 121)⟩,⟨Z399,(R Z1391 u92 92),Z2256,(R u128 (R Z3316 u126 126) 128)⟩,⟨(R Z560 u79 79),(R u128 Z1648 128),Z2413,Z3701⟩,⟨Z928,Z1859,Z2659,Z4050⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1215 84),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨(R u65 Z449 65),(R u62 Z1507 62),Z2272,Z3425⟩,⟨Z609,Z1749,(R u128 Z2481 128),Z3825⟩,⟨Z982,(R u37 Z1906 37),Z2806,Z4076⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2158,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u14 Z477 14),(R (R Z1552 u78 78) u126 126),Z2329,Z3522⟩,⟨Z777,Z1775,(R (R Z2567 u58 58) u178 178),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z2849,Z4123⟩⟩,⟨⟨Z174,(R (R Z1337 u92 92) u122 122),Z2203,Z3263⟩,⟨Z520,Z1588,(R u62 (R u14 Z2349 14) 62),Z3639⟩,⟨(R (R Z826 u78 78) u79 79),(R Z1814 u97 97),Z2632,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u85 Z1111 85),Z2009,(R (R Z2885 u64 64) u184 184),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1180,Z2050,(R u121 Z2941 121)⟩,⟨Z404,(R u21 Z1458 21),Z2260,Z3321⟩,⟨Z567,Z1723,(R Z2432 u79 79),Z3765⟩,⟨Z954,(R Z1867 u116 116),Z2753,Z4056⟩⟩,⟨⟨(R u1 Z90 1),(R u84 Z1225 84),(R u121 Z2100 121),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨Z462,(R u62 Z1513 62),(R u37 Z2281 37),Z3489⟩,⟨(R Z615 u92 92),Z1754,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3895⟩,⟨(R u84 Z1021 84),(R u37 Z1911 37),Z2814,Z4105⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R Z2167 u122 122),Z3211⟩,⟨Z489,Z1558,(R u62 Z2335 62),Z3546⟩,⟨(R u14 Z791 14),(R Z1788 u33 33),(R (R Z2591 u116 116) u122 122),Z3929⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),(R Z2855 u117 117),Z4129⟩⟩,⟨⟨Z178,Z1341,Z2217,(R u128 Z3298 128)⟩,⟨Z532,Z1606,Z2382,Z3649⟩,⟨Z901,Z1821,(R Z2642 u116 116),(R (R Z3974 u15 15) u79 79)⟩,⟨(R u21 Z1131 21),Z2019,Z2901,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1192,Z2061,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z417 1),(R u85 Z1487 85),Z2264,Z3327⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1727,Z2450,Z3795⟩,⟨(R u84 Z967 84),(R u37 Z1875 37),(R u62 Z2768 62),Z4064⟩⟩,⟨⟨(R u1 Z103 1),Z1232,Z2117,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z469,(R u14 Z1517 14),(R Z2299 u173 173),Z3498⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1760 u97 97),Z2547,Z3906⟩,⟨(R (R u84 Z1038 84) u116 116),(R u101 Z1933 101),(R Z2829 u53 53),Z4111⟩⟩,⟨⟨Z152,Z1305,Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z501,Z1571,(R u62 Z2341 62),Z3560⟩,⟨Z795,Z1798,Z2606,Z3933⟩,⟨(R u21 Z1083 21),(R Z1983 u167 167),Z2862,Z4134⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2221,(R u128 Z3308 128)⟩,⟨Z541,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2388,Z3665⟩,⟨(R u84 Z920 84),Z1830,Z2646,Z4034⟩,⟨(R u21 Z1142 21),Z2026,(R u57 Z2924 57),(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1157 85),Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z189,(R Z1388 u92 92),Z2253,(R u128 (R Z3313 u126 126) 128)⟩,⟨Z554,(R u128 Z1642 128),(R Z2406 u15 15),Z3691⟩,⟨(R u84 Z925 84),(R (R Z1844 u44 44) u164 164),Z2653,Z4046⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u20 20),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨(R u65 Z440 65),(R u14 Z1503 14),Z2269,Z3359⟩,⟨Z595,(R Z1734 u33 33),(R u128 Z2471 128),Z3820⟩,⟨(R u84 Z972 84),(R u101 Z1895 101),Z2792,Z4071⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1248 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z474,Z1537,(R u101 Z2316 101),Z3517⟩,⟨(R u14 Z685 14),Z1771,(R (R Z2562 u58 58) u178 178),Z3914⟩,⟨(R u21 Z1050 21),(R u101 Z1939 101),Z2839,Z4117⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3242 128)⟩,⟨Z512,Z1583,(R u62 Z2346 62),Z3613⟩,⟨Z822,Z1809,(R (R Z2616 u59 59) u179 179),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),(R (R Z2880 u64 64) u184 184),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),Z2044,(R u121 Z2938 121)⟩,⟨Z401,(R Z1392 u92 92),Z2257,Z3317⟩,⟨(R Z564 u79 79),(R u128 Z1652 128),Z2414,Z3703⟩,⟨Z929,Z1862,Z2661,Z4053⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1219 84),(R Z2086 u33 33),(R u121 Z3040 121)⟩,⟨Z455,(R u62 (R u14 Z1510 14) 62),Z2274,Z3427⟩,⟨(R Z612 u92 92),Z1750,Z2483,Z3854⟩,⟨(R Z988 u81 81),(R u37 Z1907 37),Z2811,Z4078⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2161,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u14 Z478 14),Z1553,Z2330,Z3524⟩,⟨(R u14 Z788 14),Z1782,Z2574,Z3924⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),Z2850,Z4124⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1338 u92 92) u122 122),Z2205,(R u128 Z3295 128)⟩,⟨Z521,Z1592,Z2356,Z3641⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1817 u97 97),Z2636,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u85 Z1112 85),Z2011,(R u128 Z2887 128),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,Z2054,(R u121 Z2942 121)⟩,⟨Z406,(R Z1470 u157 157),Z2261,Z3322⟩,⟨Z570,Z1724,Z2435,Z3769⟩,⟨Z956,(R Z1868 u116 116),(R u62 Z2764 62),Z4057⟩⟩,⟨⟨(R u1 Z91 1),(R u84 Z1226 84),(R u121 Z2102 121),Z3105⟩,⟨Z463,(R u14 Z1514 14),(R u37 Z2284 37),Z3491⟩,⟨(R Z616 u92 92),Z1755,(R u121 Z2516 121),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u84 Z1027 84),(R u37 Z1913 37),Z2815,Z4106⟩⟩,⟨⟨Z146,(R u121 Z1280 121),(R Z2168 u122 122),Z3225⟩,⟨Z495,Z1560,(R u14 Z2336 14),Z3547⟩,⟨(R u14 Z792 14),(R Z1791 u33 33),(R Z2592 u122 122),Z3930⟩,⟨(R u21 Z1078 21),(R u37 Z1971 37),(R Z2856 u117 117),Z4130⟩⟩,⟨⟨(R u84 Z179 84),Z1352,Z2218,(R u128 Z3299 128)⟩,⟨(R Z533 u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2383,Z3651⟩,⟨Z903,Z1822,(R Z2643 u116 116),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u21 Z1133 21),Z2022,(R u128 Z2905 128),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1196,Z2062,(R u121 Z3026 121)⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),Z2265,Z3328⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1728,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u84 Z968 84),(R u37 Z1879 37),(R u62 Z2770 62),Z4067⟩⟩,⟨⟨(R u1 Z104 1),Z1235,Z2135,(R u57 Z3117 57)⟩,⟨(R u14 Z470 14),(R u62 Z1518 62),(R u101 Z2304 101),Z3500⟩,⟨(R u14 Z674 14),(R Z1761 u97 97),Z2548,Z3908⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u101 Z1934 101),(R Z2830 u53 53),Z4113⟩⟩,⟨⟨Z154,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z505,(R Z1574 u15 15),(R u14 Z2342 14),Z3608⟩,⟨Z796,Z1799,Z2607,Z3936⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),Z2863,Z4137⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2222,(R u128 Z3309 128)⟩,⟨Z542,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2390,Z3666⟩,⟨(R u84 Z921 84),(R (R Z1839 u44 44) u164 164),Z2648,Z4035⟩,⟨(R u21 Z1143 21),Z2028,(R u57 Z2925 57),(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1159 85),Z2035,(R u121 Z2935 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1389 u92 92),Z2254,(R u128 (R Z3314 u126 126) 128)⟩,⟨Z558,Z1646,(R Z2408 u15 15),Z3694⟩,⟨Z926,Z1848,Z2655,Z4047⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1213 84),(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨(R u65 Z446 65),(R u62 Z1504 62),Z2270,Z3422⟩,⟨Z598,(R Z1735 u33 33),(R u128 Z2477 128),Z3821⟩,⟨Z980,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2798,Z4072⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2144,(R u62 Z3166 62)⟩,⟨Z475,(R (R Z1549 u78 78) u126 126),(R u101 Z2322 101),Z3519⟩,⟨(R u14 Z687 14),Z1773,(R (R Z2563 u58 58) u178 178),Z3915⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1941 101),Z2840,Z4120⟩⟩,⟨⟨Z172,Z1331,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3246 128)⟩,⟨Z515,Z1584,(R u14 Z2347 14),Z3632⟩,⟨(R (R Z824 u78 78) u79 79),Z1811,(R (R Z2618 u59 59) u179 179),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u85 Z1108 85),(R u101 Z1998 101),(R (R Z2881 u64 64) u184 184),Z4145⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1170 85),Z2048,(R u121 Z2939 121)⟩,⟨Z402,Z1393,Z2258,Z3318⟩,⟨Z565,(R Z1653 u92 92),Z2420,Z3752⟩,⟨(R Z934 u81 81),(R Z1865 u116 116),Z2664,Z4054⟩⟩,⟨⟨Z87,(R u84 Z1220 84),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨Z459,Z1511,Z2275,Z3430⟩,⟨Z613,Z1752,Z2488,Z3866⟩,⟨(R u84 Z1016 84),(R u37 Z1908 37),Z2812,Z4103⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),(R Z2164 u122 122),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z479,Z1554,(R u62 Z2332 62),Z3525⟩,⟨(R u14 Z789 14),Z1785,(R (R Z2588 u116 116) u122 122),Z3925⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1961 37),Z2851,Z4125⟩⟩,⟨⟨Z176,(R Z1339 u122 122),Z2214,(R u128 Z3296 128)⟩,⟨Z522,Z1597,Z2366,Z3644⟩,⟨Z883,Z1818,Z2639,(R (R Z3972 u15 15) u79 79)⟩,⟨Z1129,Z2016,(R u128 Z2894 128),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1190,Z2055,(R u121 Z2943 121)⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2262,Z3323⟩,⟨Z576,Z1725,Z2439,Z3773⟩,⟨(R (R Z957 u17 17) u20 20),(R Z1869 u116 116),Z2765,Z4058⟩⟩,⟨⟨(R u1 Z92 1),(R u84 Z1227 84),(R u121 Z2106 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u14 Z465 14),(R u62 Z1515 62),(R u37 Z2287 37),Z3495⟩,⟨(R Z617 u92 92),Z1756,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3902⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z1931 u166 166),Z2823,Z4107⟩⟩,⟨⟨Z148,(R Z1282 u81 81),(R Z2169 u122 122),Z3226⟩,⟨Z499,Z1562,(R u62 (R u14 Z2339 14) 62),Z3551⟩,⟨(R u14 Z793 14),Z1796,(R (R Z2593 u116 116) u122 122),Z3931⟩,⟨(R u21 Z1080 21),(R u37 Z1972 37),Z2859,Z4132⟩⟩,⟨⟨(R u84 Z181 84),Z1353,Z2219,(R u128 Z3300 128)⟩,⟨(R Z534 u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2385,Z3661⟩,⟨(R (R Z904 u17 17) u20 20),Z1825,(R Z2644 u116 116),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u21 Z1140 21),Z2023,(R Z2908 u116 116),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1197,Z2063,(R u121 Z3027 121)⟩,⟨(R u1 Z421 1),Z1496,Z2266,Z3351⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1729,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3813⟩,⟨(R u84 Z969 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u62 Z2771 62),Z4068⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u14 Z471 14),(R u62 (R u14 Z1519 14) 62),(R u101 Z2310 101),Z3501⟩,⟨(R u14 Z678 14),(R Z1763 u97 97),Z2551,Z3909⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u101 Z1936 101),(R Z2832 u53 53),Z4114⟩⟩,⟨⟨Z156,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z506 u78 78),(R Z1577 u15 15),(R u62 Z2343 62),Z3610⟩,⟨Z797,Z1800,Z2610,Z3937⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2871,Z4138⟩⟩,⟨⟨Z185,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2250,(R u128 Z3310 128)⟩,⟨Z546,(R u128 Z1636 128),Z2394,Z3668⟩,⟨(R u84 Z922 84),(R (R Z1840 u44 44) u164 164),Z2649,Z4038⟩,⟨(R u21 Z1144 21),Z2029,(R u57 Z2926 57),(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
