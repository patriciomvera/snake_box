import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2721055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939924496) (lf 57349) (lf 57349)) (lf 3020201997) (lf 15906480269) (lf 69826572574823)) (node (node (lf 1384585) (lf 16107462768) (lf 1384585) (lf 1384585)) (lf 3557187603) (lf 121510330671253) (lf 2056371)) (node (node (lf 1252047976952643590) (lf 139650862661696) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 35738356211759) (lf 123709890978005) (lf 9445881521099734106302)) (node (node (lf 303139) (lf 16108052592) (lf 303139) (lf 303139)) (lf 56630687948871) (lf 57731139018789) (lf 3227943))) (node (node (node (lf 1335443) (lf 16912613392) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 16040714439) (lf 140203773452495)) (node (node (lf 13892706439) (lf 15436415078) (lf 13892706439) (lf 13892706439)) (lf 1098981675319574692) (lf 9076798002144061571270) (lf 16712130791)) (node (node (lf 118757994446996) (lf 16107724912) (lf 118757994446996) (lf 118757994446996)) (lf 35738356260897) (lf 69825498701903) (lf 141304224751841)) (node (lf 99517145063557) (lf 14564253893) (lf 61029808365639) (lf 3227973))) (node (node (node (lf 13221798021) (lf 1925148) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 5570224147) (lf 12080472116) (lf 5570224147) (lf 5570224147)) (lf 4228341811) (lf 15101272277) (lf 8523833403)) (node (node (lf 51131384569877) (lf 139652204838996) (lf 51131384569877) (lf 51131384569877)) (lf 141300197630113) (lf 17114587355) (lf 3187075)) (node (lf 127004935774343) (lf 876623) (lf 9076870067985174806694) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 1597603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 102157552558725185994768402) (lf 1007667)) (node (node (lf 46732801122309) (lf 16107044918) (lf 46732801122309) (lf 46732801122309)) (lf 33538661785629) (lf 14967087323) (lf 9445872513900345131196)) (node (node (lf 35736342732817) (lf 16913268832) (lf 35736342732817) (lf 35736342732817)) (lf 1613893) (lf 123709890896033) (lf 3227925)) (node (lf 876591) (lf 6241787981) (lf 62129722662957) (lf 3342701)))) (node (node (node (node (lf 286727) (lf 105562780467216) (lf 286727) (lf 286727)) (lf 3984766962290204639244) (lf 6376005711) (lf 69826572574767)) (node (node (lf 9887797121270329483268) (lf 2064547) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 9002984002601856041108) (lf 9224480056518695862450)) (node (node (lf 1761431) (lf 14362894422) (lf 1761431) (lf 1761431)) (lf 69823216672815) (lf 139103322218709) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 2064619) (lf 1351843) (lf 1351843)) (lf 14430101703) (lf 468429893160960036) (lf 3195179))) (node (node (node (lf 2483200005) (lf 1376284) (lf 2483200005) (lf 2483200005)) (lf 3154436111) (lf 8781650092566125265038) (lf 9372026984762366017742)) (node (node (lf 114908697059465) (lf 16644374648) (lf 114908697059465) (lf 114908697059465)) (lf 1098981675319459988) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 1269787) (lf 2064579) (lf 1269787) (lf 1269787)) (lf 35738289143856) (lf 12913288357382577635406) (lf 141304224555201)) (node (lf 125906229502117) (lf 14027366537) (lf 495453140528414790) (lf 3211591))) (node (node (node (lf 4764917767) (lf 17046683676) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 132506252353741) (lf 132507191877809)) (node (node (lf 14161191059) (lf 16912908340) (lf 14161191059) (lf 14161191059)) (lf 12685107355) (lf 1777877) (lf 16980599003)) (node (node (lf 12819112091) (lf 14362173526) (lf 12819112091) (lf 12819112091)) (lf 9445602264933595480224) (lf 17114587343) (lf 3260675)) (node (lf 1035923583015338118) (lf 1695949) (lf 66528037642341) (lf 3277149))) (node (node (node (lf 9731907719) (lf 14362632278) (lf 9731907719) (lf 9731907719)) (lf 106114751766673) (lf 14698602707) (lf 67076786634802)) (node (node (lf 12147925139) (lf 12885450816) (lf 12147925139) (lf 12147925139)) (lf 139101174472891) (lf 16846119067) (lf 9445872510601273245884)) (node (node (lf 1297071879269613584) (lf 15772450916) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 11953868503918561476612) (lf 8302034753247350751392) (lf 3227927)) (node (lf 1925293) (lf 5167947789) (lf 139104396091621) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 5302181903) (lf 110621361578709332567638062)) (node (node (lf 112161729937549) (lf 1376310) (lf 112161729937549) (lf 112161729937549)) (lf 33538661720085) (lf 52232641470535) (lf 16712114357)) (node (node (lf 10805764245) (lf 15302418532) (lf 10805764245) (lf 10805764245)) (lf 12953575599) (lf 1135030266232520916) (lf 141304359002305)) (node (node (lf 1351717) (lf 16913399920) (lf 1351717) (lf 1351717)) (lf 14430036103) (lf 1099008066820260004) (lf 3326251))) (node (node (node (lf 10000343173) (lf 548892) (lf 10000343173) (lf 10000343173)) (lf 4058562945784431820814) (lf 53331750395921) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 105565196386356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34088551858214) (lf 136903762043093) (lf 1153058410315284696)) (node (node (lf 14698373275) (lf 123159530176596) (lf 14698373275) (lf 14698373275)) (lf 35738154827808) (lf 123710025162959) (lf 141303419248833)) (node (lf 8412526040113556504708) (lf 118760544960648) (lf 495452590436827174) (lf 3162443))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 132506252353681) (lf 1153054011731837136)) (node (node (lf 7748434236364146507923) (lf 1597494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227824150620029082) (lf 16711950553) (lf 16846119099)) (node (node (lf 14966841495) (lf 16913186902) (lf 14966841495) (lf 14966841495)) (lf 565315) (lf 53332690051105) (lf 3350935)) (node (lf 97318121808009) (lf 1695939) (lf 876643) (lf 3211615))) (node (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 132504104607913) (lf 1744981) (lf 2007251)) (node (node (lf 14295408773) (lf 123158187999296) (lf 14295408773) (lf 14295408773)) (lf 139101174472877) (lf 53332555816989) (lf 69826438225983)) (node (node (lf 1843361) (lf 139653278580836) (lf 1843361) (lf 1843361)) (lf 13758931077) (lf 9445746396616225063072) (lf 3162395)) (node (lf 1532067) (lf 14027432133) (lf 139104396091565) (lf 3162491)))) (node (node (node (node (lf 1597573) (lf 9664552976) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 14966989007) (lf 132507192058031)) (node (node (lf 11745239183) (lf 14228455508) (lf 11745239183) (lf 11745239183)) (lf 32988905898004) (lf 47834259308566) (lf 16443547861)) (node (node (lf 14563942549) (lf 1925187) (lf 14563942549) (lf 14563942549)) (lf 17114325167) (lf 53332690034775) (lf 141304358904033)) (node (node (lf 10773348923200854310916) (lf 17047715966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 127007486173319) (lf 1099008066820014244) (lf 3277119))) (node (node (node (lf 11074117765) (lf 15033171996) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 12396716465226540220432) (lf 508967238281003088)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 279253416822489110) (lf 15101272279) (lf 140754200477912)) (node (node (lf 33537319477269) (lf 15772319828) (lf 33537319477269) (lf 33537319477269)) (lf 141300197744817) (lf 15101321423) (lf 9482770506746634698944)) (node (lf 10846928735012479320070) (lf 745549) (lf 1108016365720846502) (lf 3293515))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 6107603027) (lf 1153054011731607728)) (node (node (lf 46732801122323) (lf 15301640246) (lf 46732801122323) (lf 46732801122323)) (lf 33539064504349) (lf 6241869907) (lf 141304224522429)) (node (node (lf 999903581619568782) (lf 15033262176) (lf 999903581619568782) (lf 999903581619568782)) (lf 1614019) (lf 53332622934048) (lf 3244301)) (node (lf 92919873962120) (lf 1925339) (lf 1925347) (lf 3309923))) (node (node (node (lf 11342520453) (lf 1925155) (lf 11342520453) (lf 11342520453)) (lf 8855301943827497320592) (lf 46734747664404) (lf 2023635)) (node (node (lf 1237015) (lf 15772155968) (lf 1237015) (lf 1237015)) (lf 1135011022429913260) (lf 53332555702301) (lf 69826371108926)) (node (node (lf 12953329809) (lf 136354877866086) (lf 12953329809) (lf 12953329809)) (lf 125908377247941) (lf 15504023779) (lf 3178789)) (node (lf 3288703013) (lf 15906480325) (lf 8855504637150434525356) (lf 3309947))))) (node (node (node (node (node (lf 155653) (lf 11275468816) (lf 155653) (lf 155653)) (lf 7315234853) (lf 8707854109071898083468) (lf 62129856897103)) (node (node (lf 24740957921293) (lf 16643981347) (lf 24740957921293) (lf 24740957921293)) (lf 3959873587) (lf 9003002018649834406084) (lf 1859795)) (node (node (lf 1237139) (lf 14227767363) (lf 1237139) (lf 1237139)) (lf 69823350956087) (lf 139103322218715) (lf 9445881521099733975230)) (node (node (lf 319523) (lf 16643981419) (lf 319523) (lf 319523)) (lf 56630687883271) (lf 59930162274341) (lf 3309863))) (node (node (node (lf 1597587) (lf 139647641436176) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 13893165199) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 1376363) (lf 927837190414786694) (lf 927837190414786694)) (lf 1098981675319574676) (lf 8191327264458147414166) (lf 16712130775)) (node (node (lf 118757323341960) (lf 16643981379) (lf 118757323341960) (lf 118757323341960)) (lf 35738356162593) (lf 69825364451415) (lf 141304224751809)) (node (lf 125906229469349) (lf 14564335815) (lf 61029808365607) (lf 3260741))) (node (node (node (lf 7231862348606289805445) (lf 16107044892) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452239) (lf 15101206733) (lf 132507192107185)) (node (node (lf 3025491222364862709779) (lf 15772057652) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228341787) (lf 136904298930389) (lf 8255135803)) (node (node (lf 2213753419977885646860) (lf 123159664394326) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 869299194305052832) (lf 140202699579599) (lf 3195139)) (node (lf 127005338427527) (lf 745539) (lf 62129454243941) (lf 3277139))) (node (node (node (lf 145136138895364) (lf 14227767331) (lf 145136138895364) (lf 145136138895364)) (lf 106114751766697) (lf 14430150867) (lf 811091)) (node (node (lf 10182836931262867980292) (lf 16643981366) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11658630518499585654812) (lf 14832853147) (lf 9445872513900345000124)) (node (node (lf 53328528777233) (lf 139653010145376) (lf 53328528777233) (lf 53328528777233)) (lf 55531042086981) (lf 141302345441489) (lf 3277077)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 62129722466349) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 9664225296) (lf 548871) (lf 548871)) (lf 11879686309) (lf 7449747535) (lf 69826438291535)) (node (node (lf 95117487743109) (lf 17046683683) (lf 95117487743109) (lf 95117487743109)) (lf 12550824083) (lf 9003002017000365523092) (lf 16980582645)) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (lf 11732696719620923932718) (lf 139103322218701) (lf 141304359002361)) (node (node (lf 1368227) (lf 17046683755) (lf 1368227) (lf 1368227)) (lf 15503843527) (lf 486444291670442020) (lf 3244331))) (node (node (node (lf 4630683653) (lf 12080021532) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 114910844690577) (lf 2064552) (lf 114910844690577) (lf 114910844690577)) (lf 34638307680279) (lf 9076798001593970114710) (lf 2039929)) (node (node (lf 1270064576834273307) (lf 17046683715) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 35738289143840) (lf 123710025195735) (lf 141303956250849)) (node (lf 125906229436549) (lf 118761216065732) (lf 495453140528414758) (lf 3227975))) (node (node (node (lf 4765048839) (lf 1376291) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 16175079633) (lf 141303419347121)) (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 16711885013) (lf 16980598971)) (node (node (lf 14966595739) (lf 15772336214) (lf 14966595739) (lf 14966595739)) (lf 1153027620231053472) (lf 9371954918371161194702) (lf 3293443)) (node (lf 97318121824421) (lf 1679555) (lf 1925227) (lf 3293533))) (node (node (node (lf 11342520455) (lf 15033172003) (lf 11342520455) (lf 11342520455)) (lf 132504104607917) (lf 14430134419) (lf 2023669)) (node (node (lf 14295408787) (lf 13087801408) (lf 14295408787) (lf 14295408787)) (lf 139100906021045) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 1297089471455658000) (lf 131956697071716) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 11953940561512599404548) (lf 9445746397716005191840) (lf 3277079)) (node (lf 1433763) (lf 7315628109) (lf 132507057823949) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 7449862223) (lf 110621361574202983892762670)) (node (node (lf 112161729912964) (lf 12886278208) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012708) (lf 52232641372183) (lf 16980549861)) (node (node (lf 10134659209) (lf 15435874371) (lf 10134659209) (lf 10134659209)) (lf 140200686117039) (lf 1135030266232520908) (lf 141304358969585)) (node (node (lf 29140078338053) (lf 139654083887216) (lf 29140078338053) (lf 29140078338053)) (lf 15503777927) (lf 1062975421309026468) (lf 3211569))) (node (node (node (lf 11074084997) (lf 1597468) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 62127843418129) (lf 62129856946257)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34088551858198) (lf 14564384981) (lf 140754200477940)) (node (node (lf 119859250946194) (lf 125358553464916) (lf 119859250946194) (lf 119859250946194)) (lf 106115691421873) (lf 140202833862871) (lf 9482770506747171700960)) (node (lf 1368103) (lf 118761216065672) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 13355786375) (lf 442403) (lf 13355786375) (lf 13355786375)) (lf 11215908654132681342992) (lf 8855446076609906966672) (lf 1153054011731837104)) (node (node (lf 1220629) (lf 14227767350) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 2040025) (lf 141304224768221)) (node (node (lf 855771900466610318) (lf 139652339056726) (lf 855771900466610318) (lf 855771900466610318)) (lf 581699) (lf 53332689952801) (lf 3178761)) (node (lf 792726454291169416) (lf 1794255) (lf 1007723) (lf 3293535))) (node (node (node (lf 9731907717) (lf 15435874339) (lf 9731907717) (lf 9731907717)) (lf 132503030800529) (lf 51132995510293) (lf 2007219)) (node (node (lf 14295670933) (lf 125357211287616) (lf 14295670933) (lf 14295670933)) (lf 139100905971885) (lf 51133398294557) (lf 69827176546398)) (node (node (lf 12953329809) (lf 15435915366) (lf 12953329809) (lf 12953329809)) (lf 15369674949) (lf 1859683) (lf 3293467)) (node (lf 1925307) (lf 14832771277) (lf 132507057627309) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 15771762704) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 16040730831) (lf 140203907735759)) (node (node (lf 13892722831) (lf 14362673238) (lf 13892722831) (lf 13892722831)) (lf 99517816152213) (lf 51682885550102) (lf 16443547829)) (node (node (lf 14563844233) (lf 1597547) (lf 14563844233) (lf 14563844233)) (lf 1144019871287689390) (lf 69825498701915) (lf 141304358904001)) (node (lf 10773348927598900822020) (lf 127008023044231) (lf 1892455) (lf 3326271))) (node (node (node (lf 13221601413) (lf 15301640220) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 15101206735) (lf 508967238281003056)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 16711885015) (lf 140754200461528)) (node (node (lf 51129505521685) (lf 131955623329876) (lf 51129505521685) (lf 51129505521685)) (lf 106115557105825) (lf 17114603743) (lf 9482770504547611443392)) (node (lf 10847144907794593103878) (lf 876621) (lf 1071983720075411622) (lf 3342667))) (node (node (node (lf 11208417415) (lf 548899) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 5704933395) (lf 1153054011597390000)) (node (node (lf 29139004465157) (lf 15435874358) (lf 29139004465157) (lf 29139004465157)) (lf 35738221977645) (lf 8255152219) (lf 139104664395965)) (node (node (lf 999903581619536014) (lf 15772418144) (lf 999903581619536014) (lf 999903581619536014)) (lf 1630403) (lf 53332622835744) (lf 3326221)) (node (lf 96768366002312) (lf 1053962173398220994) (lf 2056427) (lf 3342691))) (node (node (node (lf 11342585993) (lf 1335403) (lf 11342585993) (lf 11342585993)) (lf 1466419) (lf 414377900465750036) (lf 2023603)) (node (node (lf 47832446984211) (lf 131954281152576) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 51132995575837) (lf 572024230268092478)) (node (node (lf 15100813457) (lf 16913317990) (lf 15100813457) (lf 15100813457)) (lf 125908377182341) (lf 1876069) (lf 3227941)) (node (lf 4094042157) (lf 13758931085) (lf 9298240007368015970476) (lf 3342715))))) (node (node (node (node (node (lf 548869) (lf 98965710602256) (lf 548869) (lf 548869)) (lf 4094009357) (lf 1695823) (lf 62129856897071)) (node (node (lf 9887652997286160605188) (lf 16644333688) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3691405331) (lf 8117540287063797563540) (lf 1859763)) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (lf 69823350956079) (lf 139103053766869) (lf 9445881521099197104318)) (node (node (lf 417827) (lf 16644923512) (lf 417827) (lf 417827)) (lf 12027664488512300269574) (lf 486445941139456068) (lf 3326247))) (node (node (node (lf 873787397950718084) (lf 286748) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 16040845519) (lf 131407143362735)) (node (node (lf 1771031555610981269512) (lf 1925288) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1098977826827436180) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 118757994446984) (lf 16644595832) (lf 118757994446984) (lf 118757994446984)) (lf 35738221944865) (lf 69825364418639) (lf 141304224686305)) (node (lf 125905424130181) (lf 14564253833) (lf 56631493189671) (lf 3293509))) (node (node (node (lf 1105927) (lf 16643981340) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 16174948557) (lf 141303419363537)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 8254906427) (lf 15101272277) (lf 13946306040904549089338)) (node (node (lf 3394471143134332141580) (lf 125358687682646) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 1153027620231151792) (lf 14967038159) (lf 3227907)) (node (lf 783718705347707014) (lf 876635) (lf 66527500755045) (lf 3178845))) (node (node (node (lf 9731907719) (lf 14228414548) (lf 9731907719) (lf 9731907719)) (lf 97318390276241) (lf 14698586323) (lf 811059)) (node (node (lf 10182981046450943836164) (lf 2064438) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11658617006051033448476) (lf 14967070875) (lf 9445872513899808129212)) (node (node (lf 53330676293661) (lf 126459138850916) (lf 53330676293661) (lf 53330676293661)) (lf 46734412128261) (lf 141302345375905) (lf 3326229)) (node (lf 1433773) (lf 6241755205) (lf 13429734148749316948012) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 13087408144) (lf 286739) (lf 286739)) (lf 12685025453) (lf 6375989319) (lf 69826438291503)) (node (node (lf 112711552868493) (lf 17046986878) (lf 112711552868493) (lf 112711552868493)) (lf 837768498751226002) (lf 9003002018649834291348) (lf 16712114405)) (node (node (lf 14429642899) (lf 15033983072) (lf 14429642899) (lf 14429642899)) (lf 12953575611) (lf 139103053717709) (lf 141304359002353)) (node (node (lf 1466531) (lf 17047576702) (lf 1466531) (lf 1466531)) (lf 13893165191) (lf 486445941139210276) (lf 3260715))) (node (node (node (lf 4630814725) (lf 442396) (lf 4630814725) (lf 4630814725)) (lf 4228243471) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 6493974569610265067656) (lf 17047027838) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 30239992635415) (lf 123709622509781) (lf 141303956299993)) (node (node (lf 12550627475) (lf 17047249022) (lf 12550627475) (lf 12550627475)) (lf 292768064666468384) (lf 140202833862875) (lf 141303956250817)) (node (lf 6641602578041397330052) (lf 972891882010476680) (lf 468430992672604198) (lf 3293511))) (node (node (node (lf 9597689991) (lf 1376419) (lf 9597689991) (lf 9597689991)) (lf 35737416605713) (lf 15101206673) (lf 132507057660081)) (node (node (lf 12013723795) (lf 12885426230) (lf 12013723795) (lf 12013723795)) (lf 12550824091) (lf 16711950553) (lf 17114816731)) (node (node (lf 12819112087) (lf 131955757547606) (lf 12819112087) (lf 12819112087)) (lf 1153027620096835744) (lf 1843297) (lf 3318163)) (node (lf 92919941079177) (lf 1794253) (lf 893035) (lf 3342685))) (node (node (node (lf 1122439) (lf 15033720928) (lf 1122439) (lf 1122439)) (lf 132503030833297) (lf 14698569875) (lf 2056437)) (node (node (lf 117110136283283) (lf 116561118134336) (lf 117110136283283) (lf 117110136283283)) (lf 106115557138605) (lf 1810525) (lf 69827243663455)) (node (node (lf 1319057) (lf 136354743648356) (lf 1319057) (lf 1319057)) (lf 14295867589) (lf 9445746397716005126304) (lf 3293463)) (node (lf 1532079) (lf 6241755149) (lf 132507057823917) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 125353990062096) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 7449731087) (lf 140203907735783)) (node (node (lf 1216014783430647814) (lf 1376323) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 32988906012692) (lf 51682885648454) (lf 16980549845)) (node (node (lf 10805764233) (lf 15436636262) (lf 10805764233) (lf 10805764233)) (lf 17114341567) (lf 1135030266232471756) (lf 141304358969569)) (node (node (lf 55528894341157) (lf 16913465464) (lf 55528894341157) (lf 55528894341157)) (lf 127008023109831) (lf 1099004218327990436) (lf 3326257))) (node (node (node (lf 13221568645) (lf 14227767324) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 30239925518358) (lf 15101272279) (lf 1153058410315284696)) (node (node (lf 33537319477275) (lf 126458065109076) (lf 33537319477275) (lf 33537319477275)) (lf 141300197744829) (lf 15101321431) (lf 9482770506747171700928)) (node (lf 56628540203047) (lf 118761216049288) (lf 135805189808295) (lf 3244363))) (node (node (node (lf 10134610055) (lf 1335350) (lf 10134610055) (lf 10134610055)) (lf 11216124826914795126800) (lf 1728595) (lf 1085498367919390896)) (node (node (lf 29139004465171) (lf 14362001462) (lf 29139004465171) (lf 29139004465171)) (lf 35738222026805) (lf 1794139) (lf 141304224653533)) (node (node (lf 999887088542466190) (lf 125359358771296) (lf 999887088542466190) (lf 999887088542466190)) (lf 680003) (lf 53332555735073) (lf 3211529)) (node (lf 96768366002340) (lf 1925327) (lf 1941739) (lf 3318163))) (node (node (node (lf 11342520453) (lf 15436374118) (lf 11342520453) (lf 11342520453)) (lf 132504104607889) (lf 50583239802948) (lf 2056439)) (node (node (lf 117110136283269) (lf 126456722931776) (lf 117110136283269) (lf 117110136283269)) (lf 864795044787683500) (lf 53332555767885) (lf 69827176546366)) (node (node (lf 15100813457) (lf 15772467302) (lf 15100813457) (lf 15100813457)) (lf 14295801989) (lf 6913040483) (lf 3326235)) (node (lf 1053944579064430754) (lf 15906513101) (lf 139104127590605) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 14027448463) (lf 140203907735727)) (node (node (lf 113811198713999) (lf 15033761888) (lf 113811198713999) (lf 113811198713999)) (lf 103915996881045) (lf 122610110881991) (lf 16443416757)) (node (node (lf 87970997764232) (lf 1925315) (lf 87970997764232) (lf 87970997764232)) (lf 1581121) (lf 53332690001999) (lf 141304358772929)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 61029942616135) (lf 3350935))) (node (node (node (lf 11074183301) (lf 15435874332) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 16174948559) (lf 508967238012370992)) (node (node (lf 3422724115) (lf 125356405981236) (lf 3422724115) (lf 3422724115)) (lf 4228358203) (lf 1777879) (lf 2056315)) (node (node (lf 51131384602653) (lf 136353669906516) (lf 51131384602653) (lf 51131384602653)) (lf 141300197728433) (lf 140202699612375) (lf 9482761497348356702400)) (node (lf 96218610196615) (lf 647235) (lf 1108012517094375590) (lf 3178833))) (node (node (node (lf 13355901063) (lf 1597475) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 6107619411) (lf 1007715)) (node (node (lf 46731190509573) (lf 876598) (lf 46731190509573) (lf 46731190509573)) (lf 35738221977629) (lf 6376087635) (lf 139104127525053)) (node (node (lf 999903581216882830) (lf 131956428636256) (lf 999903581216882830) (lf 999903581216882830)) (lf 1728707) (lf 53332488618016) (lf 3244303)) (node (lf 96768365985928) (lf 1679437) (lf 1941613) (lf 3178861))) (node (node (node (lf 1187977) (lf 1925283) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 50583239688212) (lf 2056419)) (node (node (lf 47832446984199) (lf 136352327729216) (lf 47832446984199) (lf 47832446984199)) (lf 35738356244535) (lf 12839366271999406604316) (lf 141304358887647)) (node (node (lf 15101075617) (lf 139653412798566) (lf 15101075617) (lf 15101075617)) (lf 8412670172895966150788) (lf 59930162520133) (lf 3260709)) (node (lf 7315267629) (lf 15906611405) (lf 9298226494919463764140) (lf 9663905808))))) (node (node (node (node (node (lf 155655) (lf 9664118800) (lf 155655) (lf 155655)) (lf 7315365933) (lf 5436465223) (lf 69826572574799)) (node (node (lf 9887797112474236461060) (lf 2064419) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12550840499) (lf 9003002018649834406036) (lf 1728691)) (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 69823216705591) (lf 123709890928845) (lf 9445881518900173848766)) (node (node (lf 811043) (lf 2064491) (lf 811043) (lf 811043)) (lf 12027736546106338197510) (lf 486445941139456036) (lf 3162411))) (node (node (node (lf 1089541) (lf 1335324) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 16040714383) (lf 140203773255855)) (node (node (lf 2951695233922430500872) (lf 16107503728) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 9002857884217955877012) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 118757994430600) (lf 2064451) (lf 118757994430600) (lf 118757994430600)) (lf 292768064666468384) (lf 12913288357932669026382) (lf 141304224686273)) (node (lf 99517413499013) (lf 14564335813) (lf 61029808136231) (lf 3342661))) (node (node (node (lf 2617434119) (lf 2064412) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 14027432081) (lf 141303419363505)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 12819341499) (lf 16711885013) (lf 17114833147)) (node (node (lf 10805797015) (lf 126458199326806) (lf 10805797015) (lf 10805797015)) (lf 1153027620231151776) (lf 17114587351) (lf 3252619)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 66528037642343) (lf 3244381))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833321) (lf 14295916691) (lf 679987)) (node (node (lf 10182981059645083369476) (lf 17046683702) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106115557187765) (lf 14698569883) (lf 9335178535360133824700)) (node (node (lf 53330676293649) (lf 15301697636) (lf 53330676293649) (lf 53330676293649)) (lf 55531042021381) (lf 9445746397716005191888) (lf 3211543)) (node (lf 1532077) (lf 7315497029) (lf 13429720636300764741676) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 116557896908816) (lf 548883) (lf 548883)) (lf 11879686285) (lf 7449731143) (lf 110620845065368920025317422)) (node (node (lf 94567664820356) (lf 12080971828) (lf 94567664820356) (lf 94567664820356)) (lf 1482805) (lf 1761367) (lf 16712114389)) (node (node (lf 14429642887) (lf 15301640259) (lf 14429642887) (lf 14429642887)) (lf 140200686117051) (lf 1008927827197329612) (lf 141304359002337)) (node (node (lf 1859747) (lf 136355548954736) (lf 1859747) (lf 1859747)) (lf 15503909063) (lf 1099008066820260036) (lf 3309867))) (node (node (node (lf 9463472261) (lf 12885426204) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 62128917192781) (lf 9372022478413690945710)) (node (node (lf 7674566190327676371080) (lf 12080037940) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307581975) (lf 14564384981) (lf 141303956283609)) (node (node (lf 14698111123) (lf 117661971955796) (lf 14698111123) (lf 14698111123)) (lf 35738289045536) (lf 15101321435) (lf 141303956119745)) (node (lf 8412490009117514285188) (lf 114362498449544) (lf 495453140528185382) (lf 3342663))) (node (node (node (lf 10134560903) (lf 12080021539) (lf 10134560903) (lf 10134560903)) (lf 62126769446957) (lf 16174948497) (lf 141303419117745)) (node (node (lf 14161240211) (lf 548918) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 1843417) (lf 17114816699)) (node (node (lf 12819030159) (lf 136353804124246) (lf 12819030159) (lf 12819030159)) (lf 1597507) (lf 53332690051153) (lf 3326211)) (node (lf 97318121824393) (lf 1925325) (lf 909419) (lf 3162463))) (node (node (node (lf 11342520455) (lf 15301640227) (lf 11342520455) (lf 11342520455)) (lf 106114751733905) (lf 8043744303020015894674) (lf 2007267)) (node (node (lf 12147925125) (lf 117660629778496) (lf 12147925125) (lf 12147925125)) (lf 139101174472885) (lf 53332555817045) (lf 69827243532351)) (node (node (lf 1581217) (lf 16913301604) (lf 1581217) (lf 1581217)) (lf 15369609413) (lf 9445746397715736690848) (lf 3326231)) (node (lf 1925295) (lf 3984911095072614285324) (lf 139104396091597) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 126453501706256) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 14027448519) (lf 132507192058063)) (node (node (lf 9731956871) (lf 1597608) (lf 9731956871) (lf 9731956871)) (lf 29140413874196) (lf 51682885648406) (lf 16980549813)) (node (node (lf 14563860617) (lf 876611) (lf 14563860617) (lf 14563860617)) (lf 17114325179) (lf 1826911) (lf 141304358969537)) (node (node (lf 55528894275589) (lf 139654620758136) (lf 55528894275589) (lf 55528894275589)) (lf 118211393151111) (lf 9003074083391570215076) (lf 3277117))) (node (node (node (lf 10000375941) (lf 14362001436) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 12396644407632502292496) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 116560312827956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34088551759894) (lf 136904298930391) (lf 136905708437720)) (node (node (lf 51131384569883) (lf 14227955796) (lf 51131384569883) (lf 51131384569883)) (lf 106115691323553) (lf 140202833862863) (lf 9482770506747171569856)) (node (lf 56628540137479) (lf 647245) (lf 1108016365720846534) (lf 3260747))) (node (node (node (lf 11208351879) (lf 12885426211) (lf 11208351879) (lf 11208351879)) (lf 106114751783081) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 46731190509587) (lf 15033172022) (lf 46731190509587) (lf 46731190509587)) (lf 35738222026781) (lf 6376104027) (lf 141304224653501)) (node (node (lf 999903581619568790) (lf 126458870415456) (lf 999903581619568790) (lf 999903581619568790)) (lf 811075) (lf 53332622934096) (lf 3178765)) (node (lf 792726454291169416) (lf 1794243) (lf 1958123) (lf 3342687))) (node (node (node (lf 1122437) (lf 876579) (lf 1122437) (lf 1122437)) (lf 8855301943827497320616) (lf 50583239802900) (lf 2023651)) (node (node (lf 954862087049461892) (lf 12885778496) (lf 954862087049461892) (lf 954862087049461892)) (lf 1135012671898730668) (lf 53332555767837) (lf 69827176415294)) (node (node (lf 15101075617) (lf 131956831289446) (lf 15101075617) (lf 15101075617)) (lf 15369543813) (lf 106993846205060452603936802) (lf 3244321)) (node (lf 1417261) (lf 14832738501) (lf 139104127590573) (lf 3277179)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 14966972615) (lf 132507191861423)) (node (node (lf 11745222791) (lf 15302197348) (lf 11745222791) (lf 11745222791)) (lf 846776247694688404) (lf 122609976631495) (lf 17114800375)) (node (node (lf 972865490509791368) (lf 16107044931) (lf 972865490509791368) (lf 972865490509791368)) (lf 35738356260913) (lf 69825498701911) (lf 141304224751857)) (node (lf 125905692598437) (lf 14027382981) (lf 57731273252903) (lf 3178821))) (node (node (node (lf 13221666949) (lf 876572) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 14027448465) (lf 508966138500743216)) (node (node (lf 3422740499) (lf 126455917625396) (lf 3422740499) (lf 3422740499)) (lf 8254890043) (lf 16711885015) (lf 8523833435)) (node (node (lf 33537050976269) (lf 16913170516) (lf 33537050976269) (lf 33537050976269)) (lf 141300197728417) (lf 14967070935) (lf 3162371)) (node (lf 127005338443943) (lf 745551) (lf 1108016365720617126) (lf 3260753))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 5839151123) (lf 1007699)) (node (node (lf 46732801187861) (lf 1925174) (lf 46732801187861) (lf 46732801187861)) (lf 35738221912093) (lf 8255168603) (lf 9445872513900345131228)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 141302345474257) (lf 3178773)) (node (lf 483373) (lf 5436448837) (lf 62129722662989) (lf 3309933))) (node (node (node (lf 11342585993) (lf 16107044899) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 121510599237781) (lf 2056403)) (node (node (lf 1252030384766599174) (lf 16913006656) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 69823350956091) (lf 12839352759550854397980) (lf 9445881521099734106334)) (node (node (lf 1335331) (lf 16107044971) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 55531981545509) (lf 3211559)) (node (lf 4094009381) (lf 14832738445) (lf 1957999) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1252362c5d30d89 0x23824cdc3810a3a 0xaa24cec8db0b8e 0x125a14fc29f0ce6) (w 0xc4c0fa467388ae 0x197c37b430f861e 0x1ba433686e4933f 0x1a9c2a184a08dcb)) (q (w 0x164c33785988dd3 0x1d043bc81988b27 0x16e22ccc0110e7e 0x1bd24d0c67b0d0a) (w 0x19fc37f49a38c02 0x198415949a58cf2 0x14e429783da934f 0x26ae33384969353))) (q (q (w 0x121624686710909 0x1a5436f867f090d 0x26b613e82b2891b 0x26be34a86c70dbd) (w 0x12924d8c45708ed 0x26d608489b38d4e 0x26de08181070049 0x128e25186790951)) (q (w 0x12224dcc5310712 0x26f607a89bb86ea 0x231446485e91179 0x1c8c39088f0937f) (w 0x258439788fe9383 0x19d436f472f9382 0x27160b881249387 0xc36186831103e9)))) (q (q (q (w 0x16a24e3c16f0249 0x131c45b49c98aea 0x132449e49cb918e 0x133c4af49cd89a6) (w 0x132445b49cf89a6 0x1b1c38886e293a3 0x2756079848693a7 0x275e4af817711f9)) (q (w 0x276638b870b11fd 0x27644cc87231201 0x1aec33586b893b3 0x276e3fa87b28d77) (w 0x1b8a4eec17d1139 0x1a5c4e949df8d8e 0x115c24a49e185de 0x279634586b093c7))) (q (q (w 0x1aea4f3c71d0ad5 0xbcc37149e98e16 0x7d24f5c70f0d8e 0x132449849ed8632) (w 0x171c31e49ef899e 0x133c25e894293e3 0x5c44e388f093e7 0xe4403049f5824a)) (q (w 0x27e618a870293ef 0x26544cb871111f9 0x132447649fb93b2 0x27fe1c785bc93fb) (w 0x1292500c38f094d 0x197c3794a038a6a 0x120a503c495140b 0x115c23c4a0986da))))) (q (q (q (q (w 0x98c0ce81dc9417 0x283e26788f0941b 0x1b82508c4cf12c5 0xe442544a138d8e) (w 0x2752254c6a70a8e 0x25a40fa49d58d3a 0x28560c4819d0346 0x234a50bc3910945)) (q (w 0xc0c37b4a198992 0x287638789de9437 0x20ba50fc5c512a9 0x1d9c07f4a21938e) (w 0x20ac07988349447 0x289e33d82a2944b 0xa5a514c26303e9 0x8a41584a2b84fa))) (q (q (w 0xdb42424229845a 0x28be138834c945b 0x20e2518c44b0ae1 0x17743734a33899e) (w 0x1a8c4a94a3589da 0x3cc4474a378d3e 0x1a2c4644a399132 0x3cc4694a3b8d22)) (q (w 0x3cc49e4a3d915e 0x17a43724a3f918e 0x1d363a6876c9483 0x1db634586951279) (w 0x2502521c695116d 0x290a522c8cb01e6 0x3cc49d4a438d2e 0x18044f84a47918a)))) (q (q (q (w 0x1e3c3ea87b89493 0x7d2525c1e3078e 0xbc42eb8a4d8c3a 0x1a2c4634a4f85d2) (w 0xa241514a518d2e 0x10545034a5381da 0x9c41a244118822 0x281e1c88024882b)) (q (w 0xd2a52ac7230d75 0x1e4252bc16f062a 0x129a3c8c1e30ea2 0x118c2434a598ce2) (w 0x29764cf849494b7 0xbbc0ce830f0689 0x298636581f494bf 0x1da24dac5471369))) (q (q (w 0x180437c47698fde 0xec41f883b294c7 0x1dbe3a8876e94cb 0x92533c20b03e9) (w 0x253a492c885124a 0x129a534c4bd09a6 0x1c2c3594a6b8722 0x5f44584a6d8d3e)) (q (w 0xd6c5034a6f9176 0x250c0be88ee940f 0x29ce13881dc94e3 0x29d60c4818b03b1) (w 0x128a53bc52b142d 0x29ee1c88a798a6a 0x1bda53ec0f91389 0x17a43284a7f8d7e)))))) (q (q (q (q (q (w 0x2a0e36484ea9503 0xc9a542c16f0239 0x199c23c432785ba 0x1e3e3c781e2950f) (w 0x2a2634a85091439 0x2a2e0b8853b0add 0xf6a546c1c103b5 0x15c420f84e107ee)) (q (w 0x17fc37c4a8f8ade 0x2a4e138834a9523 0x26da54ac99f092d 0x2a5e08488691212) (w 0x26de4828865136d 0x2a660ee82170ca5 0x23ba54dc27103b5 0x2a7616e89510e46))) (q (q (w 0xac254fc07d023d 0xfe42fd4aa18606 0x2a96272854a9547 0x1ada553c3730b29) (w 0x2aae3478aa9898e 0x2aa2556c6670529 0x286a554c68f0d42 0x2ac65508aaf8cc2)) (q (w 0x1d12559c6c70dfd 0x443c58ab58fde 0x84410b81dc956f 0xbcc0fa4ab98bf6) (w 0x2ad43da4abb85d6 0xa4a55ac3c70022 0x1fbc3da4abd84fa 0x2b0628f8494957f)))) (q (q (q (w 0x163a561c1670ab9 0x1b2c3444ac58bea 0x19941584ac78516 0x2b2e13e82b09593) (w 0x56c0aa82cb0635 0x1d3e3a8874e959b 0x1654108864b1545 0x192e0d1859103ba)) (q (w 0x1d4623a86630b09 0x2a8e23a83610b1d 0x1bda567c37f13c5 0x2b2a568c2fb0d7a) (w 0x145c24a4ad38606 0x13dc06f847695ab 0x2b661bf8ac095af 0x1bfa56dc6910d65))) (q (q (w 0x1a2c3594add8a8e 0x105c2f983da95bf 0x2b861ad86590ca6 0x2b8e32c82110ca1) (w 0x7d2572c4c70d61 0x10d42ad4ae78d9e 0x2bae215855c95d3 0x1d163a387450021)) (q (w 0x163a3a3c4350ab9 0x8cc1a24aed8d1a 0x199c23b4aef8472 0xfd42fe4af1852e) (w 0x1fb22fec6530cb2 0x91c1974af38f22 0x2bde0df81f495eb 0xa5255bcab703c5))))) (q (q (q (q (w 0xa2c3444af98cc2 0x1e2e3c581e295f7 0x7d23dac7b5078d 0x1c4c4c84afd85ce) (w 0x1c7c4c94aff8e16 0x7d257fcaff1332 0x11ac5634b0184ca 0x2c0e27b847c958f)) (q (w 0x1642582c2130545 0x198437b4b078bee 0x1d0439f80109613 0x1d0627b84768e7f) (w 0x278a585c4f70ab1 0x145c2ac4b0d8a3e 0x2b9e2ed8ae6961f 0xd0a588c46d0d11))) (q (q (w 0x13dc4174b1382e6 0xcbc31a855c962b 0x2c663638700962f 0x20b258dc2fb056d) (w 0x2b5c4174b1d89ee 0x183c17f8af2963f 0x2bce37986f7045e 0x224a590c27d0569)) (q (w 0x1a8435b4b238e46 0x1652593c68b164b 0x1fcc3b84b2986f6 0x2cae07c815a8ee3) (w 0x22b2596c0d30915 0x1c22597c89b0a3e 0x134c35b4b31862e 0x28ec59ac6a11667)))) (q (q (q (w 0x37c27b89b0966f 0x2cee07c811c9673 0x2d259ec4bf0d6d 0x134c35c4b3f80f6) (w 0x2d0626986ba8d73 0x9f40d982fb0561 0x4925a2c8e51687 0x2b3a5a3c07d02da)) (q (w 0x25445a287090a2e 0x2b3c5868998959f 0x1a3c49f838f12a2 0x2cdc59a866d0d16) (w 0x2b3e2d9837f0d42 0x1f4259bc0d308ed 0x276e29483c713b6 0x2cc25a2c165106d))) (q (q (w 0x8ec0514b318d9e 0x2d2604081268477 0x5943fe4b4b89a6 0x3e424c4b4d82ce) (w 0x2d46128832c969f 0x20ba5a9cad71085 0x9441984b559672 0x2d6634886b696af)) (q (w 0x2bf25adc1651055 0x9cc59f4afd85da 0x1ae635086b8967f 0x21225aec5350ad1) (w 0x1c844cc4b5f81be 0x2d8635c8acf12c6 0xa525b1c4630911 0x1c544b04b6581a6))))))) (q (q (q (q (q (q (w 0x2b3c35c8b610e16 0x19641fa86528d73 0x1a3c25886b696c3 0x16a432e86fa96cf) (w 0x2da633185a88df7 0xd2c1a3825d15f9 0xd1c2fb830e96d7 0x2db636382ef0dc2)) (q (w 0x1b84340820b0541 0x26405a4b6f8422 0x2dce30086f296e3 0x1ad25bac4b50761) (w 0x7d25bbc68f0986 0x14c42504b798c46 0x11a429584a096f7 0xd34105829e96fb))) (q (q (w 0xbbc4c48afc96ff 0x2e0e06982a29703 0x1ada5c2c5750b55 0x6bc1504b87899a) (w 0x18b25c4c1e7050e 0x18345254b8b8842 0x198c2d64b8d8c16 0x2e460288124971f)) (q (w 0x3bc09380330549 0x2e5632e85a89727 0x142c5cbc4430ae1 0x22d446189a89733) (w 0xd34135830c9353 0x14d42b74b9b868e 0x4940188120973b 0x2e8634686b6973f)))) (q (q (q (w 0x8cc1a54ba38d42 0x2e961768afd061a 0xd1c1a682690619 0x97404c8244974f) (w 0xbb457e8ba5061a 0x2e3c24c4245974e 0xc4019829e971f 0x2ea62f486e0974b)) (q (w 0x4925d5c6e11311 0x8d45334bad8972 0x2ebe02985bc94cf 0xa8c154828714cd) (w 0x3cc24442a9869a 0x2dc619e8b7094cf 0x2ec633786850541 0x16425d9c6a50b79))) (q (q (w 0x1a141524bb59762 0x118c5334bb78cde 0x112c32c4bb98d3a 0x1d3e3a780109777) (w 0x128a5dec6a50b71 0x14cc2514bbf8a56 0x2f0e04c815a9783 0xa925e2c3930765)) (q (w 0x14cc4d94b05960a 0x2f26300863a978f 0x1b9a5e5c5750b59 0x2f3e2ee8bcd8d7a) (w 0x1c02214c09b0851 0xdcc0d74bd195ce 0xeca5e9c2a50912 0x15c0564bd58896))))) (q (q (q (q (w 0xc341a54bd780a2 0x14242434bd982ee 0x17ac1b7858e97b7 0xbc417481f497bb) (w 0x7940f682f897bf 0x2f862bc85b685f3 0x49c5f1c0350911 0x2f9633c866b01e2)) (q (w 0x2b9a5f3c4cd0d75 0x2fa638387030c3a 0xdac1e38abf0f41 0x2cc44f68be8957f) (w 0x165a4f6c6a50c2a 0x2fb636f8beb8cfa 0x2b9c0fa83170e05 0x1a042ea86e097df))) (q (q (w 0xbbc1a382a30552 0x1c1433a87068553 0x8ee02b823a8e0b 0x18ba146c18d0519) (w 0x175c314462f8bae 0xe761ad839c8c53 0x11ba315c5d70c55 0xd641be446f86ba)) (q (w 0x1c1e25a89b886fb 0x7220e2c18b0389 0x62c0e341c98316 0x18b62eb862c838f) (w 0x17ea2fcc5d50bf1 0x6240d745fb8baa 0x6b60c481ac835f 0x2d9a0d8c1890361)))) (q (q (q (w 0x12cc5dc49b98d46 0x2e2e2eb8b8a96cf 0x179a5dcc72b17cd 0x17342f245e78b9a) (w 0x6e60c181b88bcb 0x11820ddc1830375 0xd441b5446186aa 0xe161a9838486d7)) (q (w 0x18421c3c353070d 0xd441b446118b9e 0x184e2e7861286d3 0x15da307c5cf0c1d) (w 0x6040cc45778ba2 0x66e0c0819a8333 0x12a24f5c69713d5 0x1bc54644a9821e))) (q (q (w 0x2a9e34c8aa6951b 0x2ca2583c693160d 0x1a845c34b298d32 0x299e34e8a6697e3) (w 0x2dba5f6c69317d9 0x99c54c4b6f85e6 0x2a3e1ac8a8e9533 0x2ae2570c1e915c1)) (q (w 0x7c45c44ab98baa 0x2e260b98ba683e3 0x2e32208c5250821 0x5cc1224b8d8b9e) (w 0x297e0c48a5e848b 0x2db2325c6910c95 0x6042cc4b6d8d26 0x1d2e3a580108b33)))))) (q (q (q (q (q (w 0x423a1c7430021 0x1e1c0f140118e92 0x1e1e3c481e28e93 0xf1a0f1c78d03c5) (w 0x1ecc1e347898f62 0x1ec63db83c68f1b 0xf1a3d9c7b9078d 0x1f0c23043c78f76)) (q (w 0x1ede3ed857688c3 0x1b122bbc7d90aed 0x1fec36247b98fee 0x1f0e3fc86c48f77) (w 0x1f3a362c7f10d89 0x1fcc3a447cf8fe6 0x1e263f987888e93 0x1d0a362c7f30d89))) (q (q (w 0x1fd43c347438fea 0x1e363fa878c8f0f 0x1dea3b0c7ef0ec1 0x1fbc3c0477b8fde) (w 0x1e863f787a08f03 0x1df23d5c7ef0f55 0x1fa43f3477d8fd2 0x1e8e3f487a28fb3)) (q (w 0x423dfc7e90f7d 0x1fa40f140118fd2 0x1ec63f487b083c7 0x1e923b9c7d50ee5) (w 0x1f543d647a58faa 0x1f2e3ea87ca8f5b 0x1d2a3e9c7d50fa5 0x1f543d9474b8faa)))) (q (q (q (w 0x1e6e3ce879a8f67 0x1e123bac79d0ee9 0x1e743b247858f3a 0x1d6e3ce875a8ecb) (w 0x923cac79d0f29 0xf44012479d923a 0xd761ae802487a3 0x921acc3590049)) (q (w 0x246c01247d590ba 0xd3e1a780248fb7 0x921adc35b0049 0xf2c012435f86be) (w 0xf5e1eb80248797 0x923f3c8970049 0x241401247e99222 0x1fc647580248fdf))) (q (q (w 0x923f9c9290049 0x248401247f5925a 0x1fe648480248fef 0x923fdc8d10049) (w 0x2434012485d922a 0x22d645a8024912f 0x92406c80d0049 0x8c1ed40259066)) (q (w 0x20ce43083da8047 0xf6a00cc01907b5 0x21f4419401f803e 0x1e7643e879c87b7) (w 0x1f6a3eac17f0fa9 0x217c1a747db90f6 0xd7e0c7835e869f 0x15da3dbc1870f6d))))) (q (q (q (q (w 0x21343f34577830e 0x1fa643887e88fcf 0x1fc23f7c8650fdd 0x22243f947f190b2) (w 0x1fd644687f48fe7 0x1fe23fbc8810fed 0x21543fd47f990d2 0x20ce43a885c8ff7)) (q (w 0x22d242ec86d112d 0x2004406486190a2 0x9641380249003 0x2db2406c69716dd) (w 0xdd41ae48978e22 0x1424243848508ce 0xb7442348b58d2a 0xa0413f8ab691a3))) (q (q (w 0x112c1b983b491d7 0x2c1401981ae920b 0x8c4924909854a 0x24364c28019003e) (w 0xbd2488c2dd0661 0x1b7c32d86cb04ce 0x245634985e90dca 0x17e448dc21b0dc5)) (q (w 0x12141fc867f123b 0x14242468695090e 0x76410581b0891b 0xa52490c1c1151a) (w 0xa24152492984fa 0xd84244492d8346 0x3c43f34b6d88aa 0xf9c5254b6f81d6)))) (q (q (q (w 0x161c2c485cd03fa 0x2fce30a8652974f 0x2fd64628601117d 0xa925fbc251065d) (w 0x172445e4bf98342 0x17244704bfb918a 0x17244c84bfd91b2 0x17244bb4bff92de)) (q (w 0x247436f4c018b8a 0x27542338358923b 0xfe448e4c03890a 0x1a544d786c70906) (w 0xd842c24c058a12 0x17b40df8ae6980f 0x18545f987010b72 0xa82604c5790d4a))) (q (q (w 0x7c41438c0b807a 0x203411a81f503e3 0x3036154834d068e 0x2ad622d84591569) (w 0xff4607c2170bf1 0x1b8437182a11823 0x2982609c6750cf6 0x298637286e30422)) (q (w 0x303260ac6c70e05 0x6ba606c2ef0d2e 0xa84151803d042e 0x305e37286e30d02) (w 0x7c614381f10545 0x9a6134825d03e9 0x29fa60cc2fb0685 0x10bc1e34a7f8a36)))))))) (q (q (q (q (q (q (q (w 0x19fc2534c1b885a 0x157451a863e983b 0x17342e7863a946b 0x1ecc3ef85e6983f) (w 0x308e14282b29843 0x11d2612c0d308f1 0x146c2ac4c2789de 0x3052615c4ef1853)) (q (w 0x3052616c6a70a8e 0x1b2c3714c2f8d4e 0x30ce04d80b29863 0xb9617281e30f2d) (w 0x1c442a38315185d 0x30a62788c28986b 0x16321fdc3fb0125 0xb7c1984c3786c2))) (q (q (w 0x30ee25784869873 0x30f607680f5069d 0x1b8a61fc38d0759 0xe243744c4187fa) (w 0xff4282890c9887 0x31163638a130dc6 0x2432623c50d1411 0x16a2624c5450a7e)) (q (w 0x1fc2625c5750c02 0x313600c801f0046 0xac25e7cbcf0de5 0x7c3fa4c4f8cc2) (w 0x2da628c98d0032 0x1c4460a4c5380e6 0x315e276847698ab 0x177431c4c598dce)))) (q (q (q (w 0x317618a834898b7 0x18e262fc42f0ab9 0x21ba630c5cd0b9e 0x318e0c081870b0e) (w 0x1e62632c10f142d 0x1e6615e830b03c6 0x1572633c0d3090d 0x43c53546378c6e)) (q (w 0x31a6141866894d7 0x26f2635c5450945 0x43c49249bd8d3a 0x89437a4c6d821a) (w 0xd4423a4c6f8446 0x1c445094c7186aa 0x1e243ee85e498e7 0x1f7e3d987de98eb))) (q (q (w 0x7f463ac5cd18e9 0x8846278c6e98ef 0x1e243de4c4f8446 0xe3c2504c798872) (w 0x1d3c3d34c7b8d52 0x31f61a8802b06d2 0x31fe23184af0949 0x161a640c70d1565)) (q (w 0x8f455d4c838ba2 0xada642c18b0bae 0x19a2643c2230442 0xd8c3a84c898aea) (w 0x323602485ac9917 0x323e11282211709 0x2ad2648c5750b0d 0x31c423b847d06c6))))) (q (q (q (q (w 0x103420985a8956b 0x325617788469927 0xda2646c0471919 0x151c4cc4c9787be) (w 0x326e2ba85849933 0x32761df83b90871 0x2394466872711c1 0xf941f5858c993f)) (q (w 0x30ee2318c3a8b1b 0x32862e985cf0de5 0x328e17f86c10ded 0x261c47b89e11315) (w 0x1c3438888fa994b 0x24043938992994f 0x11cc63e4ca9994e 0x23fc38d89989957))) (q (q (w 0x1612654cca91322 0x1a7449f4cad87d6 0x32c62278654995f 0x1854659c38f0b6d) (w 0x32de2ba8c8c996b 0x1bca65cc44f075d 0x32ee290855b0816 0xd62641c5cd1905)) (q (w 0x7c3f44cbd8082 0x1c2265fc0190046 0x12bc5004cc18c2a 0x1a5c6574cc388c6) (w 0xbbc4448b80995f 0x32f60c48cbc998b 0x512663c5170945 0x23e46264cc98112)))) (q (q (q (w 0xf7c1f18750989b 0x331e1bf8cc69997 0x33362e685d10b09 0x240a667c6c10de9) (w 0xfdc2894cd198fe 0x186c5594cd38912 0xbcc2f88a1299ab 0xd642444cd78d2e)) (q (w 0x277e38689de99b3 0x8c1ad4cdb8d2e 0x301e603848a99bb 0x335a66fc6150b71) (w 0x7c3fc4ce18e1a 0x338e4a580230032 0x185425586830b6d 0x19f43844ce5871e))) (q (q (w 0x3b45828bd299cf 0x2f4e4de869d0512 0x128a674c45908e9 0xaca636cc6d1892) (w 0xc3c5e84aaf955e 0x2f4638d826b04be 0x31ea675c3150e09 0xeca676c4af08c6)) (q (w 0x1b2c3704cef871e 0x2acc1208bee99e3 0x16fa679ccd7185e 0x17c43704cf58c32) (w 0x32f267bc1f51576 0xc645f44cf9803e 0x148428d87b299f7 0x148428d87b499fb)))))) (q (q (q (q (q (w 0x309e22c8c2699ff 0x31464c6802318a1 0x3132680c5471255 0x284a681c53f0a8a) (w 0x13b42ac4d058e16 0x2dac1208afc9a0f 0x9160b98b89048a 0x2bf627a84310ab9)) (q (w 0x2dae135825f03e9 0x34260c681890541 0xd1266bccd7061d 0x1a0c2de4d0b96d6) (w 0xe4466e4d0d8956 0x7c3fb4cdd8712 0x26f2687c9810046 0xdc41da4d1188c6))) (q (q (w 0xe242a284a09a27 0x29941be83b09a2b 0x2abe1818aae9a2f 0x16f42db823d0389) (w 0x1a422783b29a33 0xecc01a83aa9a37 0x347e1be83aa9a3b 0x18aa605cc0b0545)) (q (w 0x30bc5598d218482 0x34966208d049a47 0xeb2693c04f0759 0x1ce0398371088e) (w 0x1c02694c46b06b9 0x98457381f5062e 0x14344d7426184da 0x264059426d8bde)))) (q (q (q (w 0x187418c870095cf 0x98613086589a57 0x18b2685c1f11a15 0x323c1974d2d8836) (w 0x34be6388902991f 0x156a698c5470e11 0x12c1c24c939926 0xc040da82b09a67)) (q (w 0x34de0db82b49a6b 0x34e620584070b51 0xbc0594c939926 0x9341984d3b816a) (w 0x34fe0d981da9a7b 0x7726a0c53d0941 0x1a9c65a4d438342 0x16dc35c85b8996b))) (q (q (w 0x1ad26a2c69f0dd6 0x14426a3c6a3097e 0x6ba288c515079a 0xbbc151451586e6) (w 0x443b580fe9a93 0x353639686ba9a97 0x24a6a7c4c70d75 0xbe05980b5005e)) (q (w 0x15ba6a8c1651615 0x355629c8d538876 0x55c0aa823f0145 0x355e1e9852f047f) (w 0xe724f2c72113c9 0xffc0494d598846 0x2bc05a820f006e 0x83e34784888127))))) (q (q (q (q (w 0x3a41ffc06d0fcd 0x49a6adc121024a 0x2dfa6aec07701de 0x2dfe38e830f05da) (w 0x1b7a154c6970551 0x11bc3444d5f8e4a 0x3586284848488df 0x2f426b1c5e90dbd)) (q (w 0x4ca5e8c6a50c2a 0x4245014d658592 0x1445d74a038972 0x359e2f5865a975f) (w 0x1f9a6b4c0df1051 0x17244534d6b820a 0x1c4458c4d6d913e 0x35c603881269adf))) (q (q (w 0x35ce345871f0d69 0xd726bac7130d75 0x41c0924d7780da 0x35ee032816d1af3) (w 0x31926bec1030fcd 0x13c0934d7f8a2e 0xdd428a4d818242 0x360e5db85948a2b)) (q (w 0x361639f879f06d5 0x229a0d7cb05035d 0x36264508d878b8e 0x16e26c5c69d0545) (w 0x1642567c5b7159e 0x1c4c3594d8d8af2 0x1c4e23184a68d67 0x18ea28ac5150909)))) (q (q (q (w 0xf242874d8f848e 0x364e23184829b23 0xd0a6cac69f1829 0x120a6cbc17304d2) (w 0x14526ccc4c106e6 0x170c2c345158982 0x112c2b74d9b8aea 0x11f26cfc4b51b3b)) (q (w 0x137423b436586ca 0x61415844dd89ae 0x1ca44934da18306 0x3696181892a9b47) (w 0x369e241803f090d 0x4242524da98d1e 0x139427384bb1b57 0xa2465e4dad8d46))) (q (q (w 0x2fda6d7c29f0546 0x131c6d44db18606 0x36d6063834e9b67 0x1a3c2638db3090e) (w 0x249a6d9c4e309ce 0x2ce44814adf95be 0x1c844934db79b66 0x20c46db890b1b73)) (q (w 0x9f43344db79166 0x36f61ab83551b77 0x24aa6dfc4f71061 0x249c3858dc19582) (w 0x1ad46dc890b1b87 0x36b4483835506a6 0xd4c6e18ade9b8b 0x2b7e6d6890706aa))))))) (q (q (q (q (q (q (w 0x15aa6e2c4d31b89 0x139427181711b6e 0x2b7c4858dc50d22 0x2b7e6d6890709a6) (w 0x1c8426881710ad5 0x36de1a98b0d1216 0x36da6e2c51f1aa1 0x36de49384e309ca)) (q (w 0x24ac6db8db31205 0x36b44838adf0d3e 0x36b630e870495bf 0x36ce382824302b5) (w 0x3e4495831302de 0x12cc48384991582 0xd4c14a80d3090e 0x36d26dbc27d06aa))) (q (q (w 0x1c446e04db581e2 0x121c2598db7120e 0x20c456b89031b6a 0x217c1a982d317be) (w 0x241a6dbc3551232 0x121c2598dc79582 0x37261aa83531b6a 0x240c6e5cad71061)) (q (w 0x36dc4e9892b1b92 0x138c27284e706aa 0x6ac2fc4db7924e 0xa7c1448217069e) (w 0x3bc1a74dcd8546 0x1b9c3938dcd01d2 0x36dc45982ef0dc6 0x249c27184e9079a)))) (q (q (q (w 0xd441aa84789b6f 0x373406f88309b9b 0x374648188b31b9f 0x36dc6e9c6950d2e) (w 0x133c2b54db7924e 0x5f427184e51bab 0x376626289d49baf 0x36dc4858da31bad)) (q (w 0x12d42b34db7919e 0x372c4594dd78896 0xd5434a86971206 0x36fc6974dcb924e) (w 0x121a6eec9031bb7 0x37746da8ddf8992 0x372e6e584e309ce 0x9f414a82dd1061))) (q (q (w 0x34c61e8de19166 0x378e0f187b8987b 0xc0418182fd03f2 0x59419582930662) (w 0xf0c48b885b05ba 0x36941954de584fa 0x379e0b288309b4b 0x244a61ecc3d1bbd)) (q (w 0xc0c2e2892b13da 0x246442f832b0b0a 0x17a4487835706a2 0x1b7c169821b0bba) (w 0x139427487250dc6 0x17242c249ed89c6 0x36926f4c35706a2 0x1b9c36f82d30e1e))))) (q (q (q (q (w 0x241c29384949b4b 0x24ac3c88c2f0fae 0xc0418182fd049e 0x1b5c195833105f6) (w 0xd541de835305a6 0x37ae1e1891710b6 0x2d401b8563023d 0x4bc04c834f015a)) (q (w 0x126407c807b02f6 0x15a201bc35506a6 0x241c22684b502ea 0x4c440581f5006e) (w 0xcbc1238251112a 0x2874371892b0606 0x37a448785f71bd6 0x246442f8da50bba))) (q (q (w 0x247c27184e509d2 0x249c6e5890b13da 0x31c409d8478806f 0x11342b484c51206) (w 0xd5441881611016 0x57c27184e506a2 0x27b622685688ac7 0x372c4858563006d)) (q (w 0x158e0b88dd4806f 0x233c4938dd3006d 0x36dc4748adf1246 0x244c3528cc0806f) (w 0xd4c48f86110b62 0x2b7e4958357077a 0x377a660c07d1015 0x1a5436387090cf2)))) (q (q (q (w 0xd541a98b4e9b4b 0x20c16f81429b6f 0x1ee43af81e301ce 0xaac3348de50d8a) (w 0x216c1aa83530932 0xd5c0078005122e 0xc0409480838786 0x20a073c2fd0606)) (q (w 0x20e17e83030602 0x16da0a1c6951879 0x30f635286210716 0x50a073c0e71061) (w 0x246406780230a1a 0x1c4264811e8287 0x56c04d8143069e 0xbec073880b02da))) (q (q (w 0x240c6da89271b6e 0xd4c56a883102ca 0xb6c198407186aa 0x78c0718adf049e) (w 0x1b143dc875f0fb2 0x145c15582af0cd2 0x278c24c84f70aa2 0x282c49386c71a5e)) (q (w 0xbf4495807108e2 0xd4c17d83010606 0x1448b885b06aa 0xf0c1ab8351001e) (w 0xa1c1448132800b 0x20c416e88b30546 0x1a546da832b05a6 0x39e0d1829e80e3)))))) (q (q (q (q (q (w 0x50e35286150dfd 0x1b161aa83531581 0x379c00280711bb9 0x249c467803711d2) (w 0x2254073890e800b 0x1b9c48f85dd1bd2 0x1f66363869719b6 0xb5433482211bc5)) (q (w 0x1f64459827d1596 0x34bc23c84ed01a6 0xd5437580711206 0xd5c1a8891710b6) (w 0xcac0fd82d30786 0x1e2a038c927065e 0x26b416a81010ed2 0x3c005891710b6))) (q (q (w 0x240c2318dc88ed3 0xa8a56ac4ed09ee 0x9ec56a8d2f1b6a 0xb943b581010566) (w 0x2c48b885b03c6 0x1a5c1698907001e 0x7ec62787691166 0x2e493832b065e)) (q (w 0xd5c1aa82bf18d1 0x2e195800b001f 0x2b5623184b31369 0x2e00580711255) (w 0x3344038cdbf18e1 0x24ac68086a70212 0x242c6f3800b0606 0x242c002890711d2)))) (q (q (q (w 0x15a2002c037119e 0x110c00c400b8856 0x42429a87070ad2 0x2b7e48c834f0972) (w 0x2252634c6a91965 0x32c08f8cd18102 0x2b7e25c8adf018e 0x37264878de9123d)) (q (w 0x126256fc17115bd 0x240a6e5c35506a6 0x47c06980f11416 0x374e1a884cf00ee) (w 0x374a6efc0751129 0x241c0b88dcb01f2 0x374e01b800515be 0x149c33487d30f85))) (q (q (w 0xcac18182fd0556 0x282c69781410276 0xd5c1a88355077a 0xaae24a89030786) (w 0xef62a6835506a6 0x20c41de84c50241 0x3e46e9834f018e 0x5c456f89071b96)) (q (w 0x233c01b88e9000a 0xf0e0e585b8877b 0x1f4e0118019069d 0xef456fc509124d) (w 0xb7414a4005800a 0x9f46f1c0df1ba7 0x240c2768c709bd7 0x161de80051bdb))))) (q (q (q (q (w 0x24b21dec3730911 0x1324090492d8d36 0x2a126f7c0cb02de 0xd541a98b4f1bbe) (w 0x37b46da8def069e 0x377c0934b4f800a 0x5bc5a789070966 0x37b46da8def069e)) (q (w 0x85c0d64b4f800a 0x37b62d48912842f 0x34bc2678dbf1215 0x9c452b4dbf9206) (w 0x13246df4def8e36 0x37c60b781209b7f 0x48a6f9c16f024d 0x32c6f84df58102))) (q (q (w 0x36d42428375069e 0x2046f94db59b7e 0x34be27b8d2e9bef 0x240c0be8ddb1215) (w 0x32c6ef834e9bb7 0x28026efc121024e 0x36fc6ef4a018d52 0x145a78db51bb6)) (q (w 0xd546da8903184a 0x165a7800506a2 0x12141f884190fa5 0x5f426285710ad6) (w 0x14ec3824b4f9232 0x377e2a487049b6b 0x347468f4df98c36 0x1b1c17886e09a3f)))) (q (q (q (w 0x19a26fdc5f70d26 0x37f61ab83550d7a 0x2a9a6ffc77b0331 0x1a545ed4e018af2) (w 0x34942a480189c07 0x79c0f682c917de 0x1a2c48c885f0266 0x79e363870b0d3e)) (q (w 0x36a433f8d650dc5 0x1a2c39084c30a12 0x3e40914d25869e 0x381e16e832a9c0b) (w 0x3c465e82a71166 0x118c6e34e09869e 0x24ac1818e09041e 0x4cc0f381650592))) (q (q (w 0x242c07884cb1062 0x1a2c1aa83531a4a 0x37c23d41e7869e 0x22ca107c35106aa) (w 0xb24107c20f1816 0x1a2c418813309ee 0x371e3638d2a9a4b 0x79c4818d25069d)) (q (w 0xdc002892311d2 0x13b41074d25919e 0x20c409982cf0dc6 0x349448587211aca) (w 0xdc46781e71206 0xd3c00289230d16 0xb3409941e791d2 0xd1a0f3c03703ce))))))))) (q (q (q (q (q (q (q (q (w 0xb24165820f82de 0xdc0f387230266 0x48201bc0051246 0x31c25f84a50296) (w 0x33e35180cb019e 0x56a0f3c16d153d 0x1ec08e42cd8632 0x1c2c6ca42cf82da)) (q (w 0x3656362892a9a4b 0x52c0a4890b1a4a 0x31c269812102e2 0x1a84358414b8196) (w 0x52c06789068d63 0x52e181832a819f 0x1449180cf006d 0x121c1fb8488800b))) (q (q (w 0x33e6698486806f 0x75a669c79304a9 0x144934d25848e 0x14d424a8906800b) (w 0x38261aa83530a2e 0x382e250805d0949 0x1ada1cbc3970945 0x383e3458e0d8d46)) (q (w 0x1a2c708c6a31679 0x18b270ac9271c27 0x16f42db81c3084a 0x386620c801e9c2f) (w 0x129a70dc5e90b21 0x13344854e1d80b6 0x388629c85669c3f 0x388e0b8810702b5)))) (q (q (q (w 0x389637f8d210e05 0x36e435d4e278d3e 0x163a6dcc90b1c3e 0xd4c6e14e1f86e6) (w 0x241c6dc8b4106aa 0x1c444934db99c2a 0x370e47486c51256 0x121434386d90545)) (q (w 0x385626480f314ce 0x249a041c083065d 0x20c128891f0e1a 0x79c0af880b1062) (w 0x3e4362892b023e 0x38a626484711b96 0x38a406980f31bc1 0x233c6e181291bba))) (q (q (w 0xef26e1c00500da 0x35fc2ac43bd8d32 0x12bc231848709da 0x37862a2801e9aff) (w 0x12bc623c695188d 0x13a40994e2988c6 0x1da417244e98d96 0x313c00781fb09ee)) (q (w 0x216c197832b18e2 0x35fa007c303122e 0xcac16e88b301e6 0x1a5441889030606) (w 0x379c483800f1206 0x153418e8737001f 0x309408f42e59256 0x1b40b7835106aa))))) (q (q (q (q (w 0x37823b4c10b097a 0xe4471484a309ca 0x1da448184b3184b 0x1da6474810b1232) (w 0x249a6bfc30d0685 0xb9648382e50ed2 0x128a3b4c10b1849 0x42c1c884bd1a02)) (q (w 0x370c48382e50dd6 0xb964678db9000a 0x24642598769124d 0x36fc036811e8ed3) (w 0x240c23c8ddb01a6 0x42c1a883550ed2 0x123c00789268ed3 0x3c56a892a801f))) (q (q (w 0x146ee876911d2 0x1ac44a400f919e 0x1434050801e8ed3 0xc54371815b09c6) (w 0xb7449388e90d2a 0x36f414a86bd05a6 0x3cc459883104fa 0x41c48c811f01a6)) (q (w 0x68c16e88b2984b 0xabc48781d70656 0x16a42d885c50366 0x247c44a86151226) (w 0x17fc041824704a2 0x23a438288311016 0x57c0b7814902da 0x240c0948357184a)))) (q (q (q (w 0x2b0449587691b96 0xd541a984950a2e 0x139c27184868107 0x240c26480828253) (w 0x14007890700e2 0xb944678db91246 0x1c62a28c64801f 0x4cc17a84e71bb1)) (q (w 0x1b8c36f82c90436 0xc7434a850909d2 0x5260b0832e8107 0x113440582e584a2) (w 0xd4c24a85170ad2 0xe4c1d844e786aa 0x13140b884e68b63 0x1c94495891f0606))) (q (q (w 0x1400d80830e1e 0x242c2848831119e 0x36dc0ad4083801e 0xc4404f84e502ee) (w 0x1b8c1648bdf0266 0x1a5404188e90e52 0x242c48c885f0a12 0x1400d84e9001e)) (q (w 0x139e3498d628107 0x13a60be87291ba9 0x7c16580a11c45 0x13a4271850b0266) (w 0x24641a989e30a2e 0xaac6e544e98036 0x13a4474835506a6 0x20c48589031062)))))) (q (q (q (q (q (w 0x20e00788cf000a 0xe4c2bc81c11765 0x15ac1fc8e188557 0x15aa274c6df0ae2) (w 0x24a23b4c72902fa 0x42c53d480b85ba 0x20c4838a7b8972 0x249c007890b000a)) (q (w 0x3e6e58906800b 0xeb2041c1070239 0x196a5d9c44306de 0x68c1524c2584e2) (w 0x358e11b86509a03 0x3cc6e1c3730909 0xa2423580d09bb7 0x7a6eec10501d2))) (q (q (w 0x159a53bc70714ee 0x2041da4de18a66 0x38663658b6a9bcf 0x33c23e9c01f0fa5) (w 0x24643e94cf18bd2 0x388e11a86568fa7 0x29da1cbc10b072d 0x1b408583911766)) (q (w 0x2ece10e85fa94ef 0xef2715c0f9023d 0x15e42ca4e2d88ce 0x38c629c85689c5f) (w 0xdb400f843b02e2 0x249c2848d61116a 0x38ce48c885f08ca 0x1a747198bdb124d)))) (q (q (q (w 0x38d62958a829c67 0x38ce26780f31c65 0x34c7198dcd1205 0x5c466881269b9b) (w 0x3a6e6cdcd099e 0x2ea2007c10901f2 0x37346e84ba98d26 0x38ce18183289ba3)) (q (w 0x1c1271bcdcf1205 0x2d3a71cc4190836 0x2f6c232817d09d2 0xb4c14a80d3090a) (w 0x246449386950dc6 0x1f4a274c6bd04fa 0x5c42b585390a5e 0xa54069848507e2))) (q (q (w 0x9f427488e905ba 0x5c42b844e99b7a 0x8fa274c4e9169f 0x47c026841d0152) (w 0x38242b4800f02aa 0xb7414a80d302e2 0x142748da311d2 0x20c46e8827d099e)) (q (w 0x2b7c4678dcd1166 0x2041d9400f9ba2 0x120c33f86de809b 0x107634a83f107ea) (w 0x16fa274c0770759 0xaca56fc6a9071e 0x17ea6d1c27d0606 0x3ac1a745fb8436))))) (q (q (q (q (w 0xd541a984949b9b 0x10d466083b29ba3 0x11ac5004cc18856 0x12ec3518b589c13) (w 0x242604089089c77 0x196271ec71f0d75 0x390630f8e3f887a 0x390e32d841b0ca5)) (q (w 0x33ca6e3c70d1b8d 0xb4c1954cf38e1a 0x391e28b855a9c8b 0x312c48986a91a29) (w 0x310c49583530b92 0xec2724cdb91246 0x3c407583d100da 0x39244878373077a))) (q (q (w 0x118c259885f0712 0x10f41b983aa9c93 0x6442c94e4b8712 0x393e0b289109c9b) (w 0xe2421e8cd10765 0x1f4c2598e49123e 0x1942668c50d0a0a 0xef2724c70d0c36)) (q (w 0xe340198e519b9a 0x164c1d583b50d06 0x394e26483730b1e 0x20472ac38b0765) (w 0x248c2e288951226 0x17a47294e579b72 0x24aa72cc43d0d2a 0x161456085dd1c92)))) (q (q (q (w 0x10f472c890f1cae 0xd541a9891f0992 0x3c485835706a2 0x395e0b2832a9c93) (w 0x396617d831511d2 0x39640ae84270e09 0x242c00286e105a6 0x37b272cc6c7001e)) (q (w 0x157466086330716 0x396438888e902ca 0x372c495851701f2 0x37a42ee8ac1092a) (w 0xd5c1aa83530b92 0x36e4491800f1216 0xcc0368dcc9983 0x105c34183b1077a))) (q (q (w 0x1324729858f0b26 0x26947284dcd86e6 0x106420d806d00ee 0xdcc26483ab0762) (w 0x1dc0d68aa69bd3 0xed453386770102 0x108420b89a50dfe 0x13243638de9083e)) (q (w 0x1a546e685f706e6 0x243c6e686d51b82 0x13b41aa83531982 0x241c72484c90d2a) (w 0x14143e9883119a2 0x249c007890b0a1a 0x1ac03a834e883f 0x107c23a89028fa7))))))) (q (q (q (q (q (q (w 0x107e1a8835509da 0x376a660c1c103b1 0x5bc0ab4cd18992 0x20c46f288e9062a) (w 0x125449580f90a2e 0xd4c6de8ac11b96 0x242c467800506aa 0x2aec3ec4dbd801e)) (q (w 0x217c0798da50486 0x249c6dc89231232 0x34bc48147d9883e 0x574007890b0fb2) (w 0x17dc6e447d9800a 0x7d43738cdb0bba 0x1f6418c83171576 0x217c1a984950a2e))) (q (q (w 0x248c20f83551232 0x36f445986971b72 0x20c46db89270d8e 0x1f66007890b1b2a) (w 0xd5c1a885c50b09 0x33bc32681dc90bf 0x172448f8081097a 0x161444a89130322)) (q (w 0xd5c1a8885f0b16 0x36e449187d9120e 0x1a5452d464d8bba 0x20c40698ad71206) (w 0x242c1aa82d31252 0x1f644838927001e 0xd56467841f1b7e 0xd5437386951c6d)))) (q (q (q (w 0x249c13e8dfd083e 0x34ba1aac64d119e 0x3e007890b08e2 0x48a326c0f31875) (w 0x377444a87d30212 0x241c1aa88b3000a 0xe4468b485f8fb2 0x12f442f80ef069e)) (q (w 0x377432688950fa6 0x243c1aa88b30d2e 0x241c493841f000a 0x3c41840058fb2) (w 0xdcc6c9400f9206 0x19365d8859486ab 0x1a4c25e8355001d 0x1f644838005124e))) (q (q (w 0x14fc2524005883e 0x11a4252400f88d2 0x1f4e341858e883f 0x1a0c2ca82170b1d) (w 0x112c1da42178ce2 0x20c60758e2c8fb3 0x18fa42fc06d0249 0xbec19448cf8bba)) (q (w 0x17a438686de921f 0x16b252dc6930d8e 0x1a2c35b4d2f8366 0x365604089c49b27) (w 0xa926d2c44b1bcd 0x4826dbc0f30d3a 0x1a6c1524db982e2 0x68c07482a49b7b))))) (q (q (q (q (w 0x2040924dbf8d36 0x48a6e4c4cf1b83 0x14dc66a49099212 0x372e4d582b499ab) (w 0x7c00c80230fdd 0x3bc3f74dcd9272 0xe6c6944ddb81d2 0x34a635484a3094a)) (q (w 0xad417e80bb156d 0x18b255bc2b11a6a 0xa1c1504ddd846e 0x95c5144de58346) (w 0x6fc12d81da9453 0x37b62698d929bd3 0x115c24c4dfd8d42 0xfc240837c9c5b))) (q (q (w 0x392635285b69c6f 0x39461f584d7078d 0x16fa661c6a91985 0x292a729c6150d4a) (w 0x6b272cc3070612 0x8cc0ec4e5b8082 0x397655d829d03ba 0x16a42d6822b0371)) (q (w 0x10a621f84289cbf 0x398606c80e10e9d 0x38d628184691c69 0x7a165c2cb0265) (w 0x7d2731c43b0886 0x1b8c36f821b058e 0x260400c8d0e9ccb 0x23ae47582949a1f)))) (q (q (q (w 0x35021aac69906a9 0x5526a0c6a708d2 0x13240934e678596 0x472735c0811cd3) (w 0xb46a54e6d80fa 0xa5414c827d0502 0x141c5044d4b88e6 0x37fe6ff878a9413)) (q (w 0x18aa737c4df0f75 0x1262121c243084e 0x39c607e82b50096 0x2a52739c407070d) (w 0x1f0a54ac3030a3e 0x147c3394e758f66 0x39e60af811e9cef 0x39ee128807d0ffd))) (q (q (w 0x39f60c281830569 0x1ad273fc37f0935 0xbec19546b5899a 0x3a0e2658a669d03) (w 0x2fe2742c0d31361 0x3442743c69d01ea 0x2040ee4d11895e 0x3a407787d49d13)) (q (w 0x3a3626489bc9d17 0x3a3e3848517092d 0x125a3f2c7ab0fc9 0x60c5504a05940a) (w 0x1a1c1524e91830a 0x20453e82b49d27 0x214c0c281831096 0x142c2fc86e094fb)))))) (q (q (q (q (q (w 0x2aec7458dae9d2b 0x2ec40408e5c9d2f 0x5fc2f48591176e 0x39760d1869710f2) (w 0x16540df81c11d2d 0x29f274bc57903b2 0x6fc0ea4a7d899e 0x68c6f281f51452)) (q (w 0x21fc2e3884b10e6 0x21e40bf85e90bee 0x125a74cc2ef0d2e 0x6a45834e9b8a3e) (w 0xd1c406830c8353 0x21e40bf816f069a 0x12bc1de4e9d85de 0x1a9458c4e9f88c6))) (q (q (w 0x59c3ff4ea18c2a 0x3a8e215844f0ab6 0x19442ee85e918c5 0x16b42ff84931d46) (w 0x318e0c381830b56 0x318c2e28e5d10dd 0x21ac61688671096 0xad417d888b14fa)) (q (w 0x60c4298b411106 0x9c46854c63830a 0x5fc17783451752 0x215a685c69710f2) (w 0x1b1c17d8d0b18c6 0x318e4298da11116 0x3a8472ec2fb1b41 0x214c4458c6310e6)))) (q (q (q (w 0x342c70c834498c7 0x3974177887902fe 0x3a4442b4d0b90a6 0x318e4298c631a16) (w 0x21bc04081a31d2d 0x171c2e4884b10e6 0x220c34b887902fe 0x342e631887f1682)) (q (w 0x214c7488e9d10ad 0x59431b83309c33 0xbbc2768857104a 0x177450986df05a6) (w 0x1a5c0c381810b0e 0x29f44358c6310fe 0x386444586c71a16 0x6f474582ce8c6f))) (q (q (w 0x39ec12881d30ffe 0x20940b28331048e 0x21e40bf82d31576 0x318c43f8a7d10d6) (w 0x6140c182b501f2 0x212c31b886f0346 0x26c44314c6390a6 0x1b8c06980f309da)) (q (w 0x30b44338c6301ce 0x1b1c42582fb0d2e 0x214c6d08e191116 0x28a2433c63710de) (w 0x215c17783451bca 0x212c31b886f10ce 0x21e40bf8da105f6 0x306a31bc8530d2e))))) (q (q (q (q (w 0x594080855d0ede 0x13dc23b84591362 0x34c0798863104a 0x21dc42d800d0012) (w 0x1c3443f8a7d10d6 0x1c4442b88531cfa 0xb4c37340098c6e 0xcc427688678bba)) (q (w 0x10d40b3855d0c7e 0x68c5da4c2d84a2 0x3e400482ce976b 0x30b43ff884b1cfa) (w 0x215c386887f10a6 0x21ac31b86c70e22 0x32ca004c69714fa 0x3a444294c638af2))) (q (q (w 0x342e0b18ae89967 0xd0c13788250ffe 0xbbc53e886b02de 0x386631b872710fe) (w 0x212a230c7b108c1 0x368417d86f11c32 0x244458e9110ae 0x10d43ff4e1990a6)) (q (w 0x39ee123826f0c7a 0x57c0b98ae90ffd 0x39ee73d884a9cfb 0x19a272ece5d10a5) (w 0x1bbc27b83eb08c2 0x10d46d086390aba 0x1ffc28d851f0a42 0x57c0b98e7d104a)))) (q (q (q (w 0x386473d8e5d0686 0x215c177872710fe 0x614004888b1d22 0x21dc42d8187001a) (w 0x18dc53e886b10a6 0x36659888a8013 0x212c4378e991769 0x1c8c43f88830b92)) (q (w 0x18dc34b82ef0e4e 0x188c0df89a0830f 0x5fc6f282a103ea 0x2c1c36b81a310f2) (w 0x21bc2bc81a30b22 0x171c2e4884b10e6 0x1c34385887f1106 0x240c38857001a))) (q (q (w 0x2dca004c6370d2e 0x130c35d400d8a2e 0x2aac33d8db6830f 0x18de38b8ada88c3) (w 0x2aaa004c009110d 0x1a9438147ff8d3e 0x4245cf8d2890b7 0x424500486b82e2)) (q (w 0x33d2439c4bd10df 0x3cc7354877837e 0x119c5e9487f82fa 0x1c6c30a85fc9107) (w 0x221e0b78d7e8bfb 0x222e34d82e71bc9 0x38fa53ec5ff0c71 0xe4c2de4bb58c36)))))))) (q (q (q (q (q (q (q (w 0x18546a24bd38382 0x33d63968b409967 0xa4a518c4cf1461 0x215e42b882505ba) (w 0x6140c080df052d 0x2d226bfc009109e 0x35fc4124b49899e 0x35fe040811c904b)) (q (w 0xa5a62fc4f518bd 0x244278181030a 0x38fe06982989c33 0x34272ec61d17bd) (w 0x1f541458467025a 0xd0c03a806b1452 0x5bc43c817f023a 0x34c14982d31096))) (q (q (w 0x218c0c081851c32 0x4b6004884f104a 0x215a0bfc081023d 0xad417d80f9025a) (w 0x6040c281831b42 0x264298009109e 0x1562096c4190ae1 0x1afc33441818a3e)) (q (w 0x6161f084fe8307 0x32ec203865f1581 0x2096215855a8fab 0xec2425c4bb0d75) (w 0x1a3459e484f86fe 0x215e03a812690a7 0x26ea431c1051c11 0x12f4500487988c6)))) (q (q (q (w 0x368617d8c149977 0x118c34a84ad17b5 0x15de1ab857697b7 0x2eca1abc3570f6d) (w 0xfdc71b47b78802 0x34163458d049767 0x3a826fdc7111bf5 0x3cc6ed4e098e1a)) (q (w 0xd5625783549bb7 0x18da418c4c91061 0x12f443146378d3e 0x2416260890490c7) (w 0x2e125e5c5c51795 0x171465b4e198b8a 0x2b3e3508ace9c6f 0x366259ec6a11679))) (q (q (w 0xfcc20e4d998d32 0x33c63498cf0883b 0x3942725c4af1c95 0x1a6c6f24e518b9a) (w 0x289e3358a269bcb 0x312a45ac4c11169 0x1a9c6724c4b8b86 0x32462e28c9099cb)) (q (w 0x29da441c0211105 0x1c4452f4a77897a 0x2486009892094bf 0x304a602c70f1809) (w 0x3cc6014c138cd6 0x311634a8c449807 0x348a610c5cd1841 0x1a5c60b4d238d4e))))) (q (q (q (q (w 0x335e38d8cd6982f 0x33da70ac69d1c29 0x19dc2df4cf78d2e 0xa246df45bb8b76) (w 0x248603789208b7f 0x33ca665c3e11995 0xfc68b4cf38d4e 0x171440b4dbf8762)) (q (w 0x13d41e34817902a 0x8c67c4e7b89de 0x39f60cb829699f3 0x2aca6c2c0091b09) (w 0x315c36f4e8b8e1e 0x3a5e38f8d4e9d23 0x2c0274cc71f1681 0x37940ec81dd0466))) (q (q (w 0x2b242d54b018346 0x216a564c2250446 0x32fa42dc6c70e22 0xbcc3724cbf92d2) (w 0x13042b34e9d8be2 0x1f442934ea18896 0x177c2c24ea38f1a 0x1a9c23484aa9d4b)) (q (w 0x3aa6099815c9d4f 0x3aae07d82850569 0x38a756c22b0c25 0x3abe004873f0ebe) (w 0x4826b8c0ef1ae1 0x36da758c10501d2 0x6be079869d035e 0x3ace262817d024d)))) (q (q (q (w 0x3ad674386871d19 0xf5c1ac85130915 0x3cc5424eb78796 0x3ae631185ba950b) (w 0x74a75dc6230e11 0x40c42e4ebd837a 0x5bc7354ebf820e 0xcec0e881269d83)) (q (w 0x3b1604081da9d87 0x3b0e07984c91d86 0x1ac5148ebd03e9 0xa240678eb707b2) (w 0xbbc173818d0d0e 0x1a7414f82a505da 0x3ade2648eb501e6 0x132407981cd1be5))) (q (q (w 0x5bc6c041cd9d6e 0x1a1c144848906b2 0x3ad4079869d0546 0x3b0c75b81890992) (w 0x2de20e6ceb7039a 0x2de635285c10bae 0x16242c282030bc9 0x8c4004eb58cc6)) (q (w 0x3ade40d801f0032 0x3aba096c12d0ad5 0x18f275ec0fb01fa 0x3082761c2210456) (w 0x3b1e31c863d03fa 0xacc15880470201 0x16c02f84a29d93 0x13c02984a29d97)))))) (q (q (q (q (q (w 0x14d40868d289d9b 0x292a00ac021002a 0x16242c383e70bc2 0xe3c5be4ecf8012) (w 0x148c3794b7d8d52 0x269c37a4ed18d7e 0x3b563d783869da7 0x292a62bcc570ad1)) (q (w 0x3b5e00485230a4a 0x3b6648e85f70dbd 0x3b6e2ad83e10ab1 0x2bca6b9c6a31ae5) (w 0x245c64af38012 0x2e9e0048ba6971b 0x4239fc0090e7d 0x243a140118012))) (q (q (w 0x1d3e004874e8e87 0x1d2a3a2c0090e89 0x243c7474b8012 0x1e4600487908f1f) (w 0x1d223c5c0090f15 0x243c347498012 0x78e00481e28f0f 0x292a55ac0091569)) (q (w 0x246554a4b8012 0x31f60048c7c9957 0x2ada3ccc0090f31 0x2472c4ab78012) (w 0x352e0048d4a9cb3 0x3982475c00911d5 0x246ff4e618012 0x132c259894e8013)))) (q (q (q (w 0x1adc35088da9bff 0x3b7e25f892e9dbb 0x24ea770c5df0c7d 0x3e424b4ee38996) (w 0x1d2c3c181ba9dcb 0x23642e288da9dcf 0x3bae3d887c89dd3 0x662776c74b0f1d)) (q (w 0x9345254eef8ef2 0x3b7a779cc791de3 0xf1a76fc6ab1bfe 0xf9c2f24ef59cc2) (w 0x1e2c3c081b88bcb 0x3be629286f89def 0x19a455a84db1ce9 0x39d628f86f8956b))) (q (q (w 0x217277dc06b0249 0x256c0118019003e 0x17bc22286509dfb 0x3c063a783c69dff) (w 0x3c0e22585e90cb5 0x75272ece5d1add 0x2bda782c1db0066 0x3c1e2dd8af78316)) (q (w 0x42c7658ecd13ed 0xa54014859893ef 0x102431c4f098526 0x288a785c6070de6) (w 0x7b417a4a238e86 0xe6c2de4f0d83ca 0x2a7a787c6a90382 0x2ec7574a9f897a))))) (q (q (q (q (w 0x147428c87b49e23 0x3c5626484849e27 0x252a78bc37501e2 0x3e428b85350ce6) (w 0x252a78cc15302b2 0x17642eb8c691362 0x3c7606f88409e37 0x262278fc3151319)) (q (w 0x3c6c790c4ed0dca 0xccc78e83390baa 0x176c34986e09e37 0x17547904f238baa) (w 0x175434c8e1e9e43 0x1a543704e1f8bb2 0x3c964c485d50bb6 0xce41998f1b1272))) (q (q (w 0x3c9e70f89689e37 0x16dc0e583a10b25 0x17642ea85d70b72 0x72c1d085ba9e53) (w 0x3ca433585910b1e 0xe862ec85d50bae 0xa8c6d7868714cd 0x36be34e80f31b02)) (q (w 0xf0e2ec85d70785 0x175c2dc805f0b6d 0x3cae33d8f298bb2 0xa8c34480c90f39) (w 0x3262ec85db1816 0x324796c6971311 0x3c6c46183331e52 0x1ed43d583868193)))) (q (q (q (w 0x3243358baa9e5f 0xccc19c85d50bb6 0x6ea5d5cf2b0193 0x7142dc4f2b8456) (w 0x1e74077829f0786 0x32433d82891756 0x7bc2eb8f1b1186 0x1b82064c3330bb2)) (q (w 0x2eae2ea85db0d2e 0x262278dc4d31309 0x3cc619c83331756 0x49407c89ad11bd) (w 0xcdc17d88a500d6 0x11da799cf311186 0x370278ec4571e3a 0x24e478e8ce3020a))) (q (q (w 0x1b94370869509da 0xf641ea83cf0bb6 0xce419b89890baa 0x1e7479888c30666) (w 0x3140934f1d9e66 0x3c744524f33824a 0x49c01e81d89e3b 0x7bc0e4833700ea)) (q (w 0x22940648f1d0026 0x29fc1c18ef4866f 0x32fc1b18f1f161a 0x262479184751336) (w 0xbec48c85cb1362 0xf5477e8f2108ae 0x24e426783d9079e 0x12f46714ef59e4a))))))) (q (q (q (q (q (q (w 0xf641ea83cf1dea 0x3244ba83330672 0x32619b8f311186 0x58c199c4f70ab9) (w 0x494085879c866f 0x1a8c4294ef59e66 0x3c76075879c90a7 0x3ace03b80f11d65)) (q (w 0x34c06f8e6b1271 0x3c8e28489389e3f 0x3c7e4208f1f1251 0x1b8446f82d30676) (w 0x17543888d6f0cd6 0x176c2eb80c9114a 0x1c445d54f259312 0x3cc60f78989198a))) (q (q (w 0x24e2792cf251186 0x27c279ac6731c3e 0x3cde3948efd086a 0x133c1a386db0ae1) (w 0x10ac21a895b02fa 0x24a446f46db93e2 0x10d44ad8b4901a6 0xcec66288c313e2)) (q (w 0x91c36d86e105a6 0x3242ea81ef0bb6 0xf641ea826f1d6e 0x26044c48601079e) (w 0x3c944c688a504e2 0x9bc75b82471e6e 0x18041e783d907aa 0x9c44c08f25131a)))) (q (q (q (w 0x143a36dc989114a 0xf641e784cd098e 0x1c8c36f86bb1d6f 0x262436d89850d16) (w 0x2d2236dc5d50bb6 0x21fc0e64f2581e6 0x19ec33582a490ff 0x3b563a78ed49e6f)) (q (w 0x164c2c7866b0785 0x3c821e1c5d90baa 0x34c09383410676 0xf0c1b0847908ea) (w 0x387c49c80810742 0x2eaa19dc6db12ea 0xe864c481ef198a 0xf0e2c88e5b0b1d))) (q (q (w 0xcec4a584571271 0x17642eb8c691c3e 0x24e219dc6db12ea 0x47473580f91c5a) (w 0xdfc0d8803d02de 0xa3c0f485bb03b2 0x1764634894b0102 0x31c0994e5b8bae)) (q (w 0x5bc0a9811d1e73 0x237c13e82b501f2 0x24840518e5b0366 0x7bc137833b0102) (w 0x1b6c4ba80c903e6 0x229414783d507b2 0x396e22f86688677 0x35ba79dc0fb092d))))) (q (q (q (q (w 0x13b42ae4d6f8d4a 0x278c43f89389e7b 0x3ca428b837f038a 0x1a943848e490b72) (w 0x17640f785d70bb6 0x145c59584989e7f 0x8ec49c89e308ae 0xdfc0e2826f10fe)) (q (w 0x7bc2dc85b71e52 0x17640b7833b1186 0x1b6c4ba85d707aa 0x3bc3ce487f8192) (w 0xe4c5a48b2b81d2 0x17402c8ea89e83 0x40c0904f438036 0x35743ce8f4581d2))) (q (q (w 0xf640f98f43099e 0x15c7544f4782de 0x3592754c01b00b6 0x3cdc150815901d2) (w 0x71413781cb0476 0xf540f981ef1d52 0xcec46180c907b2 0x71633d866b02de)) (q (w 0x13245f281cd035d 0x3bf458689391c3e 0x7142dd837f1e8e 0xf3c1ea83d902de) (w 0x230c79f898d0bae 0x32436d89750676 0xd6a0d7c87f0cf6 0x6ba0e2cd5d1e8a)))) (q (q (q (w 0x252c0e284cf0a96 0x175c2dc86a50d52 0x17641ec83d510fa 0x6be0b786db12ea) (w 0x16d41c7887f1295 0x6be36d8975035e 0x230a0e2c0e90265 0x3d0a0d7c1af0676)) (q (w 0xf640f989e30a2e 0xe6c4a5837f0192 0x32636d8975035e 0x14c19d8a851185) (w 0x32449c81af00ba 0x17642eb85b680a7 0x32602986db12ea 0x32433d8cc50545))) (q (q (w 0xcec461869d01e6 0x1b9c4c440c983de 0xa8c069847709da 0x1aa44a58457198a) (w 0x7bc2ed866b0cf6 0x143c37341af8baa 0x26241d087290d2e 0x17541ec83cf0bb6)) (q (w 0x230c0d785b68477 0x25d42ec85d70676 0x32449c80530db6 0x32602d8b9080a7) (w 0x6be1d9844d04f1 0xcee02e80591599 0xe6e01f80c706b5 0x1b7a1e7c1651081)))))) (q (q (q (q (q (w 0x16d62ea85db0d2a 0x7bc4b48a150b21 0x1b6e2ec85d503e6 0xc0c43fc3cf065d) (w 0x256c123898d11be 0xac250ac05311f2 0xbec43f4a859612 0x256c50a86a50e12)) (q (w 0x23e412385d70bb6 0x3a2c4c4487f80a6 0x285643f85d70d4a 0x3e414f8f3902ad) (w 0xcbc15b82d302be 0x263418d83031c66 0x7bc0d981cb142a 0x229412383d903e6))) (q (q (w 0x3d0250ac05311f2 0x2634181832f02be 0x28542dc85bb0d4a 0x229412385d90bae) (w 0x21fe02988f910fe 0xca450ac2dd1081 0x2e4602988f9048e 0xc0c4c686a50e11)) (q (w 0x2f962eb85db05f6 0x2f9443f8b911185 0x21fe46f805311f2 0x1a944c6830314b9) (w 0x3aa62eb85ba94bb 0x6cc7248ab11319 0x17642eb88df1d52 0x21fc28b805311f2)))) (q (q (q (w 0x3aa60788f1c9563 0x3e449c84c90246 0xdfc28b8dcb13c6 0xe4c0d981cf1296) (w 0x2ac446f887f071e 0x29742dc4f1d914a 0xe3c4a588df1e3a 0x21fc28b8ab106fe)) (q (w 0x14c47c85d90bae 0x29765ea81ae90ff 0x81c69c8d351495 0x198432e86bf07c6) (w 0x268c5e4863d199e 0x24642e585c70c02 0xc0c43f8975048e 0x2102558c05311f2))) (q (q (w 0x2604139881b02c2 0xc0c719832f1562 0x237c02988f9048e 0x262422b8c589563) (w 0xa8c06980f31272 0x316616985d50bb6 0x1e7278ec64f075d 0x74408e81070206)) (q (w 0x3cde6db80f31d0e 0x26040c885191d9d 0x1c3c38681d912b6 0x145c1c087050102) (w 0x175c4c486731c5a 0xbf42ba89190b96 0xbec79b89390602 0x57c43f89750b8a))))) (q (q (q (q (w 0x91c36d8c590662 0x19ec02988f911be 0x2ac44c686a71296 0x13dc4ad4f398cd6) (w 0x34c26784771082 0x3e4040811d024a 0x3cdc49c84571e72 0x91c62c833102be)) (q (w 0x2634353894b0cf6 0x19ac02988f91562 0x3cdc62c83289e6f 0x1a9c4a5867b048e) (w 0x23e43358ab1131a 0x137c3dc4f3780a6 0x1d1422f84970cd2 0x15d448c82b5036e))) (q (q (w 0x3ce62e581e30f16 0x3ce407e82af156d 0xa5417e8195032e 0x24642e583290526) (w 0x25d413e8d35048e 0x3ce602988f910fe 0x3cfe02988f9142a 0x16440c88a150525)) (q (w 0x230c13e8f3f12d2 0x1a9c4a588df1e6e 0x17543358ab1131a 0x2ac602988f90bb2) (w 0x644149827d11bd 0x3cfe02e839c9e6f 0x16447a0c6931311 0x17642ea8a151e6e)))) (q (q (q (w 0x1e7279bc05311f2 0x26027a2c10b020a 0x91c215864f0c7e 0x14c50a88f89e8f) (w 0x206c2158ac29e93 0x17542eb82730ca2 0x26327a5c05311f2 0x237c698c3031a62)) (q (w 0x3d3617d85d70bb6 0x3d3e4c68e3311bd 0x91c7a48f4d0651 0x3d3602988f91562) (w 0x14c47c830311bd 0x3d2479c88de9ea3 0x3d344a58b911ea2 0x1e725c8cf3712d2))) (q (q (w 0xcc279bc1030342 0x23e41238f39879e 0x1c2429d895b00a6 0x243c55885d70bb6) (w 0x3d3c02988f9048e 0x243e02988f9048e 0x1b6e4b4869b0db5 0x762796cf2d1185)) (q (w 0x156c4ad4f4d8322 0x263438485170a76 0x176c17d83030642 0xa6c0ec4f4f8bae) (w 0xacc0af80f9023a 0x14c47c8247065e 0x3cb446f8c5904f6 0x2e44461894b121e)))))))))) (q (q (q (q (q (w 0xdfc22e84948537 0x1c241d787b30a2e 0x1e3c4c6842b1a72 0xbec17e83031e9e) (w 0xd841f382070536 0x176c7a685890b0e 0x15d448c85cb0bae 0x237c62c827b1a6a)) (q (w 0x1b6c2e2890f1e5a 0x2e44461887f12ea 0x252c02988f91562 0x2e94037879c8537) (w 0xb4c62c82890536 0x230c4a5890f1e5a 0xbec698429b9722 0x161a487c5d70bb6))) (q (q (w 0x256a5c8c1ff040e 0x4240af8165175a 0xcbc02988f91082 0x14c47c8247121e) (w 0x2e9614d8ab111be 0x5845d6c07b1035 0x237c487832f1082 0x91c558829b174a)) (q (w 0x263214dc05311f2 0x243e48783030d4e 0x161a558c5c51e4d 0xb6c3c84ba58322) (w 0x34c673d8c5985aa 0x262269cc29b1e35 0xf43ce4f278e42 0x5b46bd81271e66)))) (q (q (q (w 0x1c7c13c807b03b2 0x1aec02981ef03d2 0x262469c829b130a 0x1d40d081d88537) (w 0x3cb603e83b29a73 0x3cb27a6c74f0f5d 0x3f45c74f2d897a 0xa6c4524b8f8706)) (q (w 0x175c17d8db48537 0x3d3e08484a29b6b 0xa827a8c15f0249 0x71a7a9c66b0cf6) (w 0x38720e3c051039e 0x72c2c841cf80be 0x387614d85d90baa 0xdfc52e4f558d32))) (q (q (w 0x14c0f484c11796 0xa6c0f781c70366 0x3d544b4887f12ea 0x1e443f64a5d914a) (w 0xaf45c8822f0c22 0x59c3188331065e 0x7bc0f4881b04f2 0x103c2ba82470b96)) (q (w 0x29744ad8bcb170a 0x25a4558805311f2 0x21fc4ba88a51eaa 0x19a213cc29b0366) (w 0xb1416085290922 0x1e34525832d0fa2 0x156c51a84d705a6 0x24642e585db0aba))))) (q (q (w 0x2e14302840f048e 0x177c2f083b30856 0xd844c486950b0a 0x7bc0e384c90762) (w 0x29744ad8bcb06fe 0x6cc558805311f2 0x9e413989810536 0x22947aa89690aea)) (w 0x13cc87f12ea 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,32040223829836485148057604),(5,8302034753247350358097),(6,1004372544080191591),(7,1108005919353659542),(8,1805979735667294212),(10,1040455223477985427),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,80273342496796),(23,62871669684270893737582734),(27,9002984002601856114836),(38,118761216065705),(41,15772164273),(56,118761685901447),(57,972890232742617221),(65,87970863448199),(73,66800826099900788803485832),(100,118758464290951),(103,623995532539951399431013286036),(115,1031427680908943508),(148,9002997515050206584980),(150,9445746396616225054880),(161,9445881521099398504670),(164,292768063861006353),(165,571992890830938144),(191,972870438983221396),(192,572010485164728352),(193,572011034853392434),(194,12839352759550854438940),(195,140754200305877),(204,1315106069726666756),(205,1315106070263537668),(212,1139536614974202029),(214,810742502202318980),(215,4868335443183379357502656243662984),(216,1026919682631049348),(220,1324087980348203014),(221,1324114368627269638),(226,981886985496125589),(227,1035925232752582793),(228,126455515504774),(230,1008923427472842921),(231,9076770979996205637767),(241,1806001728584532012),(243,118757323341969),(248,9003038032051945513128),(263,140750441922748),(267,8449559153044570308740),(276,30239925592079),(285,1058462473618161845),(287,67102983767830900373586054),(289,131957436235919),(290,9445786914167115235473),(304,5192928282312693481399285265481873),(308,8633945523490613641361),(310,9445881522748665798861),(316,8670929078679354941472),(326,102266662445202),(333,15772033190),(335,103366241058964),(340,77380587377131808972079252),(341,1148544913941799047),(357,119859586490514),(358,9408839372927153651854),(359,92918800089233),(370,508942496181755921),(380,138551150149807),(390,1053948428495978658),(391,9408893426020367302818),(403,2398355981899418304541),(409,436895898468089885),(411,436895898468065297),(413,76774980796219570276008071),(423,80273342496835),(426,125908847091925),(427,224307217989731),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(434,414377900129812485),(436,1459212463857246212),(437,1459221259950268420),(446,1026937276964839556),(450,1468220762757849094),(451,1468229558850871302),(459,999917878962151559),(461,7342691439533838475398),(462,1035945575865442438),(464,140753260519605),(478,1031443076219551892),(481,73753182891143742128226472),(483,15053020595190753755202),(485,923326993851793540),(487,129199126356001),(488,932334193106534532),(491,986377388634980484),(493,119860593524899),(509,108313439215748),(511,92368775749764),(520,69824827482127),(522,9445818439365111021737),(526,9445872495206566863053),(527,9076798003793396162710),(532,1071978770998018193),(560,136903493329060),(567,5071211541165059919798140304507026),(578,990910679573102740),(582,633901773527669425848832401556),(593,999917878962077846),(596,140202229817479),(622,52232909922324),(627,9445872513900143747292),(628,972891882010476677),(648,138553499295956),(650,68010194880076613185478804),(689,140752589668572),(699,222108194734179),(710,468429892825489444),(713,129757741613220),(716,30225580658762184805892100),(728,1040450274332835975),(730,1153060608600146133),(733,130857387475110),(735,125906229469331),(754,1639371844329447468),(755,1639370194458083372),(764,1080994217999302828),(765,1135039063399170237),(766,5172638443557390538229873284350124),(775,13503521126143398363182),(777,13503584176538181550126),(788,1144046262788341966),(789,1080995317645164718),(790,1144046262788145326),(791,1144045712428351662),(795,140204444229813),(805,5213203265182545509298726564601992),(806,9003042540049686503588),(825,51682885672982),(856,1153058410180960472),(857,1148554810687914225),(858,1153058410315284705),(860,1121523314164293758),(861,17181909208),(866,69825498636355),(877,129204764352612),(882,1153060608667254972),(884,9408812373322977894598),(893,38387453524891684802445374),(898,1153061708313116862),(899,123709488226454),(905,9076770979996407218326),(919,141303955062848),(927,1751936540138848260),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,508960090381090833),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(935,1842008532686258180),(936,3984965149814021595204),(941,3350797),(944,3252501),(946,3350805),(948,9335065933273747882177),(950,139104663568468),(951,3350807),(952,3186971),(953,3318043),(954,3350811),(957,3252517),(958,3285285),(960,3252519),(962,3350823),(963,1769972931565568044),(964,14352044320389790793794),(965,1783483730447679532),(966,14499618272979467206722),(967,1819512527466643500),(968,1842030525603495980),(970,3350833),(972,38085074315869460290191404),(973,3350847),(974,129202415255684),(976,3252549),(977,3285317),(978,3318085),(981,3252551),(982,3318087),(984,14794766178158820032578),(985,14942340130748496445506),(986,14610298737421724516418),(987,138554573168781),(988,1801509128435875898),(989,1837537925454839866),(991,3285329),(993,1819523526945357882),(997,3318109),(999,3187039),(1001,1099008066820137156),(1002,4685909891720273322016),(1004,1085491219751534728),(1005,80273342496875),(1007,13466600604851732316226),(1010,3006791),(1011,92368775725188),(1012,1026900988382969956),(1015,954843394345042004),(1016,864771401797632064),(1017,138548264091780),(1018,1143994578694602878),(1019,1080944183911415920),(1020,963850593599782998),(1021,80273342496822),(1023,17114800341),(1024,657604719426961424),(1029,292764215905853460),(1030,1153060604975915181),(1035,8486529173794392449040),(1042,114905475432480),(1048,15369674899),(1049,1035908187637710950),(1061,17181909207),(1063,118760410251335),(1065,16711983319),(1067,972870438983204997),(1069,9408979015306088816830),(1070,1008886589873487968),(1071,118757994446983),(1072,810728206269186100),(1073,15503909011),(1075,9335178535359059173437),(1077,8523409194030259167394),(1079,127008090284242),(1081,15503909074),(1083,9076883578782177681577),(1084,9002984003701568602245),(1087,15772475569),(1089,972894629648466067),(1091,8633945524590058242210),(1093,1031430430090764457),(1099,631425893227742222419611631776),(1114,9335065928322052685958),(1127,1067415241073754160),(1128,138542827675701),(1141,2150098844208105591415719610859524),(1154,1085493419378909320),(1156,73752887684667028473561236),(1158,1117012568181407864),(1159,1058464114294644791),(1160,292763116058705949),(1162,5192923329040936262423042153939113),(1165,77380587633871627382128813),(1166,633901773896676373164203933900),(1168,1040456870329131143),(1170,1116972980930379896),(1172,32989040254996),(1174,1031423831812767891),(1229,463924093772251215),(1230,1080990362527146038),(1231,69825297276990),(1232,130857387319462),(1233,572024230469492798),(1234,1153061708313116883),(1235,67624126308374),(1236,1013432525396541492),(1237,51682885394454),(1238,34088551882774),(1239,9445881522748330311893),(1240,50583374045204),(1241,9408839395470833500310),(1242,140202229817554),(1243,116558367064148),(1244,16711868629),(1245,9002984002601855647877),(1246,972894631594729605),(1247,1067452075250319412),(1248,1157564209166024768),(1249,9445872512251077689564),(1250,123709554868360),(1251,118760209039496),(1252,495453140528439366),(1253,977380083239649332),(1254,14563606612),(1255,14563606624),(1256,119309091897396),(1257,9408979022452780179644),(1258,990910679573217461),(1259,1116981226327769152),(1260,141303955308608),(1261,311992929939422362203222278210),(1262,106114147688544),(1263,9408979022454189686972),(1264,1148557007965921461),(1265,51682885673030),(1266,1139547611433017560),(1267,77077323035185857238147232),(1268,140204713124056),(1269,9408979012007419617453),(1270,8302034753247350358161),(1271,14563410004),(1272,4464621033075656753200),(1273,14563410006),(1274,972859992011702336),(1275,999917878961619079),(1276,9445881521099733975233),(1277,141295700869184),(1278,119309897203776),(1279,1108012517094514854),(1280,1040450275608510614),(1281,135255031472338),(1282,572017632124526614),(1283,968383332164452484),(1284,9003024536647971258573),(1285,47834460618772),(1286,869294245496037512),(1287,119309897302080),(1288,139652540383328),(1289,9445881522748867313852),(1290,129196978839605),(1291,999917878961684615),(1292,14563311670),(1293,572024229194113079),(1294,9408979022453115945148),(1295,8412724170455587283040),(1296,972859992011440156),(1297,2435213424755130548228),(1298,81919253839900),(1299,135802303979668),(1300,8633945523490613698722),(1301,30240126828564),(1302,990910679573176468),(1303,9445818439364976648352),(1304,1153054010859290784),(1305,14563409948),(1307,136905774579798),(1308,92368976642100),(1309,16712114228),(1310,81919253856308),(1311,1116974629257904180),(1312,9445872508951536042172),(1313,139104663273524),(1314,1143996227424780340),(1315,1080945831702069300),(1316,4686017992406457778224),(1317,262470492037476332793191841836),(1318,77077913407565104177053858),(1319,77078356138432821710004386),(1320,139104663568436),(1321,1098995419684708499),(1322,139104932790465),(1323,140754602696880),(1324,9076901584935490994326),(1325,1148557009375502556),(1327,631425893227580086235621040293),(1328,5192923329947815094563755007525026),(1329,572019281996005438),(1330,118761014739080),(1331,972894631594852533),(1332,14563606614),(1333,1108004270019068039),(1334,140204713124084),(1335,810736450055700532),(1336,963858837386477632),(1337,1085473624411111560),(1338,11342733448),(1339,1053968221987332231),(1340,1013428677844189334),(1341,15101255815),(1342,1076422440597127248),(1343,69825498669118),(1344,9445872508952140095696),(1345,9335052421375286984858),(1346,572008833883758630),(1347,46733808001044),(1348,1148557008301629628),(1349,1153061707440652496),(1350,127005405552775),(1351,633896030576569881606447734944),(1352,131400163115070),(1353,9445818439365110866080),(1354,4685909891719199383574),(1355,10134519894),(1356,9445818464102981640328),(1357,1085473624411127944),(1358,77682671352606235182931997),(1359,968361890882420881),(1360,571992890495352870),(1361,73753182891143736221933650),(1362,9371954918370892693659),(1363,125909249728676),(1364,16711999701),(1365,16712122581),(1366,45633759518740),(1367,572008834085085206),(1368,1058463018541457511),(1369,9445881522749001547998),(1370,94294077202159563629329497809289752055072775804600324),(1371,144296838723723621971026709771024144056324),(1372,9298240007366002417800),(1373,9335106447525834768546),(1374,32989040255012),(1375,262473514794756239832709087236),(1376,572010484829143110),(1377,436899746759057425),(1378,9335151505515361181892),(1379,76473634987712128721838227),(1380,3837386668333064380454),(1381,34088551882790),(1382,76774980764684476340158606),(1383,1121527164602957921),(1384,138001528119390),(1385,571992890495377446),(1386,17114521813),(1387,436895898602479645),(1388,896286151345365074),(1389,140754200477877),(1390,9445881521099734106327),(1391,130857387614374),(1392,77380144857956366622785709),(1393,1153054011731607725),(1394,1153058410315284693),(1395,7674638264415596716172),(1396,508960090515308561),(1397,114905475416096),(1398,1121526064957112516),(1399,1153027620096827559),(1400,414377898519330836),(1401,2576168110887181895000463889670188),(1402,97311141642272),(1403,8634116660276118233255),(1404,67623992074260),(1405,75566940623001156505264275),(1406,436895898266763281),(1407,141303955308656),(1408,579425156325521922339992903816),(1409,436895897662758932),(1410,1098977826827509908),(1411,1139536614974136484),(1412,69825297104947),(1413,436900846605959197),(1414,572010484829167686),(1415,122602056810528),(1416,75566940623001157109170323),(1417,869299194305052817),(1418,864744461010903104),(1419,34156250018197383458308128),(1420,9445881522749001547966),(1421,105007051751446),(1422,53332555767862),(1423,7083986620203070390325),(1424,30240126844950),(1425,1157564209166614592),(1426,136905574113496),(1427,139104932913368),(1428,1031448573777313925),(1429,129204764188806),(1430,9003002017000365522965),(1431,1144031964371361887),(1432,1148553160883421371),(1433,16712122612),(1434,16712106215),(1435,81919790981202),(1436,436896998315434013),(1437,87970863448087),(1438,136905574113495),(1439,8892267485169968095374),(1440,2097401),(1441,105014568083509),(1442,963823652343128097),(1443,14496743569),(1444,123706400833684),(1445,136900540366996),(1446,79171347292193),(1447,1153045214430691536),(1448,4169256928723025002513),(1449,8854941611870869143605),(1450,7083986621302783344693),(1451,508942496047562769),(1452,136905708208309),(1453,810701263603138593),(1454,8302025743849005645984),(1455,1143983580289343509),(1456,1153054011731583152),(1457,9002984003701568995476),(1458,81917643235378),(1459,118211795779765),(1460,495453140528291910),(1461,8892384591956164354210),(1462,9002984002597694365765),(1463,117109263868038),(1464,636364051456599911014700556424),(1465,572024230469492830),(1466,1013428126947508360),(1467,1153058410315129045),(1468,631419243840446821342454792354),(1469,74357239914028594649227462),(1470,1040455223679320279),(1471,5172593872878760172897590335242388),(1472,869298644079460514),(1473,1098981675319574549),(1474,495453140528439334),(1475,136905708437729),(1476,9445786914167584997521),(1477,1144046262788087982),(1478,314470321470415540720478142508),(1479,3837386685925653004295),(1480,468429893160902701),(1481,9002983985007522218117),(1482,554003234286264390),(1483,9445746396616225038496),(1484,9445872500154570481824),(1485,77380144839928223479644320),(1486,9445746394417134698656),(1487,118757994446981),(1488,136905708314840),(1489,136904701681880),(1490,743153319124181090),(1491,17282012711237326575327518455906025508),(1492,9445872513900143747260),(1493,1153060608599883957),(1494,129203958784016),(1495,1108012517093875847),(1496,124807187701924),(1497,125359158239381),(1498,1153061708514320560),(1499,124806717800596),(1500,16712081633),(1501,1153054011731746992),(1502,1148548762367180966),(1503,8302021240249378193558),(1504,9408852906269715513494),(1505,8191210148874247389329),(1506,1040450275138142343),(1507,9408852906269715611798),(1508,4685981960860727042096),(1509,544992186539229222),(1510,9335151509363249086587),(1511,626471412470813050467133530206),(1512,77077913385045457242562722),(1513,1108012517094137991),(1514,1085491219751551112),(1515,6494006103054195196039),(1516,77379886544978794094362786),(1517,1139534415213011092),(1518,1099010815599329485),(1519,9335106449725394895010),(1520,1108016365720871110),(1521,73752444949314401467441285),(1522,8671010168207565119543),(1523,17181909217),(1524,633902378211998707192077582498),(1525,9261364533069014925476),(1526,77380587570812985120686244),(1527,633902378211967181993612247202),(1528,136905574113505),(1529,9445881516151260635312),(1530,8855473082259450224692),(1531,508942496181780497),(1532,9002826357370692731013),(1533,8855464075059792781364),(1534,1080989263015518262),(1535,1135039062794510441),(1536,1080990362527146085),(1537,66498890031610684440100996),(1538,631425893449098665299034153170),(1539,4949452701291341344346171952111714),(1540,5192928280801167231442936556495010),(1541,1098981675319574661),(1542,5192923326925279062997258722361504),(1543,1080994217999302821),(1544,1080994217999442085),(1545,77380587620358628872519861),(1546,9445881522749001416894),(1547,77380587534779238151790760),(1548,869298093987987519),(1549,123314603042287727034376258),(1550,9261373529272213880982),(1551,62129588469808),(1552,32946918338680239438708780),(1553,34088551628819),(1554,9445818463005819019433),(1555,53332421550148),(1556,572010485097168925),(1557,572010485097603104),(1558,626473226744648405331644784657),(1559,9445881522747390746814),(1560,9445872510600199241915),(1561,7674777876553801015436),(1562,140204712845505),(1563,887268507200036900),(1564,292760367078309917),(1565,1098999269787607188),(1566,140203236540623),(1567,7969930302377627287687),(1568,77380587633871627382005948),(1569,1148536666665402575),(1570,633902378470284644474674446456),(1571,1139529467276443853),(1572,1117015317564457080),(1573,572019281996062790),(1574,981897982156210240),(1575,69822679752751),(1576,1144034165945630846),(1577,7674638256168252833925),(1578,9408979023552426025150),(1579,557140121031340012155456602132),(1580,15089914069593136472110),(1581,1067415241476603984),(1582,9445881489759759892640),(1583,508960089911697440),(1584,62129588469840),(1585,1108016365720871127),(1586,122060287959175),(1587,9003002018649834405909),(1588,130857387704535),(1589,972895730905170070),(1590,74961370777932934717407352),(1591,69827176046639),(1592,6174711875),(1593,9408979022453853921468),(1594,33853944744784538091667500),(1595,33853944744784538091667505),(1596,277330608654923736974124138512),(1597,1040453574210543826),(1598,3099395315889445421062),(1599,1108007568553975958),(1600,9408979023553701462238),(1601,58830852235300),(1602,1139542110049312935),(1603,30239858483222),(1604,549495786166698034),(1605,3984965149814021595213),(1606,468430992672219143),(1607,31435871794158843363450912),(1608,544994935452770340),(1609,3837386691975785865248),(1610,106115557138460),(1611,1459212464192790532),(1612,138553432137854),(1613,486445941273698372),(1614,1513271053555212304),(1615,141294760886326),(1616,8523702366),(1617,69825297129531),(1618,990891432280416320),(1619,1157565308946219072),(1620,141295700803648),(1621,3431436709216217350150),(1622,3837377684776262672452),(1623,16443154516),(1624,1085498367919128721),(1625,1148554810352263394),(1626,1148550411634622679),(1627,468430992873545735),(1628,1085476375001964680),(1629,127008023134358),(1630,108312969494662),(1631,1026940575633997924),(1632,1040424433662099591),(1633,127008023158934),(1634,106115557138606),(1635,972895727079120967),(1636,44531004028663239178086170507977293828),(1637,468429892288651341),(1638,58830852235332),(1639,69826370846779),(1640,125908847075509),(1641,14462751783887676211216),(1642,77380661434359820882550991),(1643,631425893486019157450353451170),(1644,4949442797771027124376360593703044),(1645,9408979020803512697013),(1646,70730204196258027511496836),(1647,9408947495606859612326),(1648,1148557009375109293),(1649,981902380337037398),(1650,9408924972110560551062),(1651,9408947493957323702462),(1652,50583642480708),(1653,1153061708313116865),(1654,127008492937429),(1655,1040450275608494216),(1656,9445872508951535780027),(1657,631425893486019173394882666658),(1658,16712081601),(1659,5192923331761462141452026243301538),(1660,8634058124478226407589),(1661,633902378211998707191070949538),(1662,122408425186410819356295234),(1663,119688342092277903713206338),(1664,9003042531802678108308),(1665,1004420928095387712),(1666,1148557009912430780),(1667,121502545199136),(1668,134153036538019),(1669,508960090515283985),(1670,74357461301979076122427542),(1671,1080983771162443888),(1672,118211795656837),(1673,972891882479747205),(1674,1108004270019068111),(1675,8412688191692588777604),(1676,9076838540037124849798),(1677,1085486270740832391),(1678,118761216065669),(1679,8412688191693260423366),(1680,1080995317645164735),(1681,633902378470248625024578281678),(1682,761199607497687089),(1683,7969930297429825085575),(1684,69823657410009289765077124),(1685,9445881521099734130863),(1686,1144046262788169902),(1687,752158319288533062),(1688,17614238568164229386743457245607403566),(1689,1468220762757849127),(1690,463906499438460975),(1691,463901001544548359),(1692,99517145071749),(1693,7674638256168252850309),(1694,292766964148076561),(1695,96768365756455),(1696,1148538315999994054),(1697,815248300919816325),(1698,1148554810150936802),(1699,140754200461527),(1700,9335151485721131761812),(1701,230282539526695494737429979142),(1702,136905372664001),(1703,17181909205),(1704,436900846606229533),(1705,9445746397715736682656),(1706,1153045214162182304),(1707,68010157747887788702957702),(1708,1035945575395221638),(1709,7969808683744795738244),(1710,118759403815045),(1711,76473782561672966145056988),(1712,9335065929974743072916),(1713,9445818463005818888367),(1714,119859452272786),(1715,9445818459157528420528),(1716,92364681420821),(1717,968366288995926148),(1718,1080989266169765993),(1719,9408979019154983493822),(1720,972877036052947077),(1721,1139547611097399511),(1722,140204444623064),(1723,950348591616041092),(1724,118757994332295),(1725,14496702599),(1726,92369111269508),(1727,92919471194260),(1728,118757994430599),(1729,9003042540049216602260),(1730,30225949706249592599789572),(1731,1080956277666685031),(1732,1080990365681393769),(1733,959370086871089300),(1734,1099008066954502308),(1735,797199263834407016),(1736,1008927827197329615),(1737,139104933036248),(1738,123709555024022),(1739,70729281746455554384216209),(1740,1031448024491663570),(1741,508966138433806372),(1742,9445818456959444779168),(1743,9445818456959444770976),(1744,9445881522749001416767),(1745,571992890495377430),(1746,1085491219751534761),(1747,9003002018649834406021),(1748,9187469459386929922181),(1749,1108007568621101266),(1750,9445881516150320775343),(1751,972894630118334624),(1752,4685981937217938128913),(1753,77380661294717441678770326),(1754,1153061708111814719),(1755,117110136520868),(1756,123709554868372),(1757,549493036112338997),(1758,1031423832416878740),(1759,8412688191692588884104),(1760,118758598508694),(1761,1031445275444158612),(1762,4685909891720541642781),(1763,1148557009711145135),(1764,123706400833686),(1765,423386197419933718),(1766,981901280825409620),(1767,5704802357),(1768,6308945987),(1769,292763116192899092),(1770,1153045214564941984),(1771,9445818456959444811991),(1772,1013430876733325493),(1773,99515802632276),(1774,1144046262788145329),(1775,1153061708312993982),(1776,77380661308244735987212496),(1777,382841706011574301),(1778,1031427681311695017),(1779,118761216049321),(1780,1085494515534733448),(1781,382841706145816605),(1782,16980582646),(1783,140203907358889),(1784,118760209039508),(1785,118760209023112),(1786,118758598426772),(1787,118760209195156),(1788,1153061708514320574),(1789,1148557008569901229),(1790,16980582631),(1791,119311306784854),(1792,127008962683044),(1793,9335065929974743187604),(1794,118757189025815),(1795,292768064196575261),(1796,1148557009375518910),(1797,9076798002144061571207),(1798,136905573990615),(1799,139104932790487),(1800,16712106199),(1801,16980582615),(1802,1157564206750924981),(1803,628947897750357090497287733383),(1804,544996034964398118),(1805,9335151512112632447140),(1806,1099007517064044713),(1807,15772459221),(1808,9445746396616225063119),(1809,77380144857966262831538351),(1810,633902378359595187678180262094),(1811,633902378359608698477062373582),(1812,139102651064525),(1813,972865490375475223),(1814,47834460635158),(1815,1099005318040944804),(1816,8302025743848535875744),(1817,571992890830938160),(1818,1139534415481462938),(1819,544992186538844167),(1820,1153061706366836926),(1821,16711868597),(1822,139104932995288),(1823,81917643235364),(1824,1153054009650970799),(1825,1153054011597381808),(1826,103908211408928),(1827,122602056712224),(1828,1148548762367180998),(1829,1085493418707820751),(1830,129757741613093),(1831,436884901540003869),(1832,15053034108739421585474),(1833,1148550411634393254),(1834,1040450275138723976),(1835,436884902144081949),(1836,2576128490155799620174094440783916),(1837,549493036447842323),(1838,5172640920948884651417298712109218),(1839,88859885128367218314625030),(1840,15089819494550180372486),(1841,1053966022494265479),(1842,5192923331761572821935160869372066),(1843,67103426629303556386209934),(1844,117108726988936),(1845,117109331067028),(1846,87970997764241),(1847,1837537925454880826),(1848,391858251249369095),(1849,1468229559052197894),(1850,572017632325853246),(1851,572010484829167638),(1852,972859992817336353),(1853,123314344747336099095494722),(1854,454892702778163205),(1855,109407715909654),(1856,105007723020320),(1857,1121513419298078901),(1858,81919790997589),(1859,959366238378991749),(1860,11812544676),(1861,9408979023553500029150),(1862,117112082702469),(1863,631424986976139899957829845014),(1864,633901773896676370955582980116),(1865,1098994319703179412),(1866,42540427933790804778689814218281549996),(1867,139104932995285),(1868,16980582641),(1869,572010484829143062),(1870,9445872508950931742893),(1871,125908511531156),(1872,9445818456959444811989),(1873,311992929976338370547801489474),(1874,4169432590551519699012),(1875,9408839397120100843670),(1876,129206911672454),(1877,47832447107091),(1878,13503584176538181550119),(1879,19949194611137382822494212),(1880,972895729160028307),(1881,123709353894021),(1882,110016382124033657992216644),(1883,136904970051801),(1884,1148544911861473446),(1885,77078245480481981489201327),(1886,215421516141055859897210675204),(1887,123155436830816),(1888,117110941753492),(1889,508963937866604583),(1890,11812544678),(1891,2292184663457042605729569818902594),(1892,10256777048639016419346),(1893,999917878961823879),(1894,999917878961578119),(1895,153825244228829027910474014717492913881124),(1896,69826371084375),(1897,572017629976780822),(1898,30830486412040401280090116),(1899,2576128491667288936085707345477676),(1900,633901773896676373163666931885),(1901,53332622811168),(1902,1121530462130192438),(1903,136903760986196),(1904,4169432590550311739440),(1905,1121528263174127700),(1906,83019436843090),(1907,30830043577577798159613956),(1908,1035953266741813302),(1909,12876304794493026664514),(1910,262463237744553761983627837444),(1911,1747451633954234372),(1912,17614096554156082120668583234478915601),(1913,152464114477142015958780054190553332850734),(1914,8670942610371239805060),(1915,32038674285319895036256262),(1916,572017631654699070),(1917,972870438983221383),(1918,1008926177124515936),(1919,1153060609002946765),(1920,262470492037476332790507159556),(1921,9445872508951536083120),(1922,96768366002309),(1923,71939720383737310022566057),(1924,247607957346947703477347958790),(1925,4686022496006420889679),(1926,105565801316527),(1927,1040455773166313607),(1928,19949194611138482535448580),(1929,119687567288493311217205314),(1930,120960574849172),(1931,14765695109),(1932,71032693792964533778759765),(1933,15772360824),(1934,9482711930261711757448),(1935,8670730910945472077877),(1936,140753260478557),(1937,1139539913442304084),(1938,1013427026294808736),(1939,141303956201697),(1940,135255702691975),(1941,1324119320187691014),(1942,118211460251793),(1943,262474119257666047147430658054),(1944,140203504705717),(1945,118757994422408),(1946,1058471812822392854),(1947,8670784959095850066054),(1948,1058399243108581424),(1949,423386199232012307),(1950,121502545084448),(1951,1035945575865442455),(1952,16443597029),(1953,8191336262859966857351),(1954,129207045906564),(1955,9482684914709985853544),(1956,129204495032373),(1957,77380144844423025738391644),(1958,1472713363241877508),(1959,122060287959238),(1960,118757323243553),(1961,135802303979684),(1962,1058471820809085097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e47a8805b0391 0x7bc43f81c70992 0xfac63a42798536 0x15742ad820309ae) (w 0xd8421585890b0a 0x13240b383b10766 0x15d40f781c71232 0x206c5e5837f0c16)) (q (w 0x2e14300898104e6 0x6cc558805311f2 0x9e47aa89690536 0xb06452887f12ea) (w 0xb044ad84c117a9 0x2f2c300837f1302 0x2ac44b48279170a 0x71c0d988a51eaa))) (q (q (w 0x21fc4ba81ef0536 0x2f2c1bf8bd484f3 0xa6c0e381b312ea 0x3872160c1ef10fe) (w 0x22944b4832d9e82 0xcb619688a48923 0x14c0f482c1035d 0x2f2c1bf81ef038e)) (q (w 0xa6c0d9887f12ea 0x6be4ad8491099e 0x3d1c4c08f211e95 0x25a42e282470c7e) (w 0x6bc43f8975065a 0x181452542c18856 0x124648c85cb18ea 0x6bc1238f491e71)))) (q (q (q (w 0x6ba294c05311f2 0x184602988f9079e 0x2e4415e84ef0921 0x1844198832f0aba) (w 0xf9c1b083af0856 0x71c1238c910b12 0x15d413c893903de 0x2f2c1bf8b85081e)) (q (w 0x14c47c81af0b8a 0x21fc4ba832d12d2 0xeba248c29b0366 0x71c1b085830582) (w 0x25a45e5837f03de 0x6cc43f8975065a 0x12f44a542c18536 0x71c6df82c11416))) (q (q (w 0xdfc13c893903de 0x25d419689691796 0x34c24881b310fe 0x72c29488c3053e) (w 0xb4c79c41c78536 0x23e40d78247038e 0xcc20d7c8a500a6 0x14c47c81c7848e)) (q (w 0x14c47c83cf05a6 0x6bc5f3898484f3 0xb060d789851e4e 0x3d4c35b81af1e35) (w 0xb044ad869104f2 0x6bc4c2829b0396 0x2624682898c8397 0xcc419782d30606))))) (q (q (q (q (w 0x6bc4c282470baa 0x11ba029c05311f2 0x1abc35684cb097e 0xa34029815f0192) (w 0x7bc2ed81c90036 0x21fc2ec83d903e6 0x72c14d81af130a 0x6bc4c28b4111be)) (q (w 0x326169833080a7 0x1b7a029c0531149 0x176c4c4868b1d6e 0x26220d7c6bb0baa) (w 0xa8a0e5c1af0e46 0xc0c37c427981e6 0x180446f828d8a3e 0x17642eb8acf12ea))) (q (q (w 0x1c2c4c6871f1302 0x1c844ad81cb11f2 0x38444a541af835e 0x6be4c4868b035e) (w 0xa620e5c1b315a5 0x19477a429b8322 0x5e47588d710f3a 0x1a1c36c89d48583)) (q (w 0x177c525432d853e 0xf40d6446f8bc2 0x14a616982948923 0x1bca308c7271311) (w 0x1d2a356c5210c16 0x1a5461d46af9c6e 0x21fe3a187928fa3 0x2d7251ac2ff199d)))) (q (q (q (w 0x1c3c6da4a5d896a 0x16d628485b496bb 0xa5427682d30dc9 0x7f431c4bcb88ee) (w 0x34161b08a0a9877 0x210211dccc50475 0x35c6217855d09f2 0x1dfa6dac2c30255)) (q (w 0x1e3a70ec1bb0f0e 0x268a75bc30505fe 0x5841954ef5972a 0x1ca41d04f1b9036) (w 0x26c479143a19312 0xb4c09c813d0dce 0x17542ed832f0652 0x4cc04b8f189e43))) (q (q (w 0x13140748b2b1272 0xf640f989c5059e 0x2fe278cc07b02e2 0xacc595879d04f6) (w 0x3c6407c8103020e 0x3c8412888a51036 0x23e44c488410d2e 0x7bc0f9831b0742)) (q (w 0x23e446f83030dd6 0xb4c78d4bf98742 0x1c9432b8bab08a2 0x17542eb8bf91302) (w 0x237c181884100a6 0x11461d088f91312 0xcec0748a9f0145 0x2b340ab84a30266)))))) (q (q (q (q (q (w 0xf5408481710a6a 0x7bc0f9831b07b2 0x11444a584b90742 0x38dc71641338dd6) (w 0x47403580a28677 0x7141ea81ef059e 0xc6c1ec8acd02ae 0x482051c1ef03e6)) (q (w 0x112c32b4157899e 0x14c2ea85d70e4a 0x133c4ad41c59312 0x9445d6811e8743) (w 0x3e44948e3301a6 0x285413e83030566 0x7144c081710742 0x22944ad81331186))) (q (q (w 0x2f2a0e2c8f911be 0xe8613e85d508ae 0x114609989291185 0x1b8433586711405) (w 0xe844a5845105a6 0x24e446f884101be 0x17542ed87290b6a 0x7144c481331186)) (q (w 0xb944c0413392b6 0x2a2c226844b1036 0x23e43878b5d1082 0x26344ad84cf1312) (w 0x1c7452b41c58266 0x256c02981c50743 0xa4a099c133131a 0x206a0e2cf0903f2)))) (q (q (q (w 0x10ac227855b02ce 0x17542eb86550266 0x16d64c0845180a6 0x3b6c1978ef11035) (w 0x2b040af816d081e 0x1be453f80a30456 0xc0c07c8a85133e 0xc7465188df155e)) (q (w 0x15342a589190b96 0x147c24783d907aa 0x28e4528133131a 0x28c47c81cd0475) (w 0x4cc2a681ef114a 0x8ee32e85aa8147 0xa4a1eac60116e6 0x1e1c3a182db0326))) (q (q (w 0x8ac2d381bb0efe 0x3f44cf86f91582 0x2abc569830301f6 0x328c48c85cb04fa) (w 0x263446f81330a3e 0x3c7a2a5c0a31186 0x256e029834305a6 0x256c17d8d3f1595)) (q (w 0x237c0b7808100a6 0x23e445280a31186 0x393c09940a38a96 0xabc73f8b788a97) (w 0x7cc43e81e90366 0x175c65841e98bb2 0x4ca43ec0530baa 0x13c4420495b879e))))) (q (q (q (q (w 0x156c2ac842d1496 0x4cc6b889190b96 0x147428c8a4a9407 0x88c12782fd1406) (w 0x24642e583310656 0x280e09988df1ae2 0x2cac1678f37053d 0x157421580b5012e)) (q (w 0x280c16986e709da 0x206c0b6807b12b6 0x176c34b8c2d114a 0x4cc46180530baa) (w 0x41c6a1879c8bb7 0x26042ed89889407 0x1c3432945db91f2 0x2a7e02985d50bae))) (q (q (w 0x2622501c1031405 0x3cc405185db153e 0x1d122edc0a31186 0x3aac6e58a9f81fa) (w 0x25a40ca878e959b 0x117c1c18f350e96 0x7a424b849b12ea 0x28c48c85cb055e)) (q (w 0x9f414a82930052 0x309a0f4c5db11be 0x3942178c1b1b0a 0x6543af854b0c7e) (w 0x1cfc3a7824f0406 0x372c56680fd0f16 0xbf418081e91d56 0xa4c01489190b96)))) (q (q (q (w 0x237c13e8133052a 0xd8c1f741e98bb6 0x1ed473d8c1b0bbe 0x115c334899b0d86) (w 0x6ec04280e50aea 0x1dfc3ab875f0f1e 0x1cfc3a7874b0e8a 0x3f407d8f090e86)) (q (w 0x93c128824b02ca 0xca41958acb0566 0xa448c85cb03d2 0x9f409982950526) (w 0x28542da85db11be 0x14c52b40858bb6 0xfbe388898883d3 0x28c04288f903d2))) (q (q (w 0x117c6448198810b 0x78c3a5877b0f72 0x24642e5878f0f16 0xcc42a9863e83d3) (w 0x2e3a2a5c24f0406 0x25d40f485b5836e 0x1bac17e830117ca 0xa428c85170146)) (q (w 0xa4c4c0854b052a 0x176c04288f904fa 0x3920f4c13311be 0x3c4c3af85df1916) (w 0x3ec3a2873f1e12 0xacc0b2855101fa 0x26042a581e90656 0x23e404289190b96))))))) (q (q (q (q (q (q (w 0x4cc14a82930052 0x7a62ed88df04fa 0xbec382870d1311 0x9522a5c5170bae) (w 0x59c07e80fb10fe 0x2b2c159822103f2 0x18c42a583290656 0xa54149802903d2)) (q (w 0x237c13e80a31232 0x4cc47c80850bb6 0x7a62ed88f9142a 0x956113822f0b55) (w 0x7a418a83ef0e09 0x175c05180850a2e 0x28e4ad832a810b 0x1daa0f4c4bd0245))) (q (q (w 0x28a008cec90022 0x237c042894b121e 0x58c42040a391f2 0x184432b43ef8266) (w 0x156c21584351302 0x14c2ea85d707de 0x12f416043ef8266 0x2144a583ef1036)) (q (w 0x24e2051c0a30583 0xfbe2ac884109ee 0x34c2a5c4bd1be9 0x6cc03a81d28b97) (w 0x42c08282b50f3a 0x6442e5805301f2 0x237c13e89290526 0x230c45280851296)))) (q (q (q (w 0x2c2c42040a38146 0xfba2e5c13302be 0xf3e09980f3079e 0xa7c0d08f450a95) (w 0xb4c042894b079e 0xf3e46188a50146 0x23e41e78a150145 0x3702160c2c1079f)) (q (w 0x252c2e583ef897a 0x271a2edc8a5010a 0x176c49c84b30102 0xf3c45280851296) (w 0xbec2e583428bb7 0x28c16980530566 0x237c13e80f9079e 0x28e16088c30bb6))) (q (q (w 0x3aa44c486951375 0x28c49c84630966 0x176c08581050f3a 0x2b5a051c0851296) (w 0x552160cde30cce 0xe441d643cf80b2 0x11f40358361097a 0x2144a580d31656)) (q (w 0x252c2ae842b0a96 0x23e40b288a5010a 0x172e099884109ee 0x21042e582c11185) (w 0x252a2e5c13311f2 0x5bc452808507de 0x5bc1f745cb8b96 0x1846754854a8bb7))))) (q (q (q (q (w 0x1ac7a189c70635 0x12cc25189b30c22 0x22942e5893908c6 0x252c1ec81f303de) (w 0x4240518517010a 0x3ca2042c0851296 0x17244c040a38d4a 0x230c21586db0caa)) (q (w 0x59427b82c10aba 0x21402985d50bae 0x229409981af130a 0x5bc6bf41ef9082) (w 0x25d45468b2b03e7 0x261402986db0b8a 0x23e44528085035e 0x2b5c461431b83de))) (q (q (w 0xc6c09984571082 0x176c452431b9296 0x7be0f788f90636 0x22940f780531405) (w 0x230c59088de8637 0x14c0ed81b30636 0x20445281ef01f2 0x3aa424241ef914a)) (q (w 0x392405184ed073e 0x147c0b3898d0aba 0x21f4228842b1036 0x25a42e489810caa) (w 0x17542eb84c91c3e 0x2ac44ba80530bb2 0x4cc04281ef1272 0x28e4a581af130a)))) (q (q (q (w 0x14c5468ea91d81 0x6bc4c28ab112ea 0x229405188f9010a 0x25d463481ef1272) (w 0x2140f789391562 0x175c2ec81af130a 0x104c204863c80a7 0x28e0248f10810b)) (q (w 0x4ce19781390651 0x1d3a0d7cf4d1ce5 0x1c3c60a41ef81fa 0xf666c284748637) (w 0x11d2228ceb71df1 0x19a22e5c363195a 0xe0c19d45d589b6 0x1ec43e484fc8677))) (q (q (w 0x17661df84fc8baf 0x1ed22edce730929 0x3b6c2ac840709de 0x184622b855b092a) (w 0x20ba36dcccb0ab9 0xc5442d475785de 0x206e31c897e8f3b 0x1c22420c3030de9)) (q (w 0xf946c2485b94fa 0x15e43528d1890fb 0xe0c29188a1115a 0x22546c28abf008a) (w 0x10341bf889f1146 0x22961ef855c90ff 0x1e5a461c2dd0531 0xa62171c2e303c6)))))) (q (q (q (q (q (w 0x20a23cbc2db032a 0x1c9451848df95ae 0xeaa487c17111f3 0x2a442dd49198896) (w 0xbbc394834c9273 0x252c1d089989297 0xc07f43a182fa 0x1473d8abf0ede)) (q (w 0xd1a4adc4ef07ca 0x3c024b4c6e315a2 0x25d606e84f309f6 0x26062e985d10cd1) (w 0x2616203840f0c71 0x1bdc20786bf078d 0x182437c49898df2 0x280e04b8060931b))) (q (q (w 0x1b0636082bd0ded 0x285630a85791c91 0x164a53ec5770cd1 0xedc2ec4a918bd2) (w 0x11dc43e84788bb3 0xedc2ec83d890fb 0x136c15f87ba87b3 0x1a4c36e859689b7)) (q (w 0x1d3c3e683d89563 0x256116809487b3 0x258c45d89e112c1 0xac41628668845b) (w 0x2b4665288c0959b 0x22f44648a5b1189 0xac0514b2b9196 0x115c3398475092a)))) (q (q (q (w 0x331414f40a3800a 0x1c3c386895c96bb 0xb4c14d8bec96f3 0x29325d5c5e91482) (w 0x19dc5f48ab3058e 0x2a442c781890426 0x1b1c5d485e90d26 0x133c6ce4a4d80a6)) (q (w 0x2f2e0b88725175b 0x2f96392872711e1 0x306c1e383e70c7d 0x2fe6394896297d3) (w 0x309e388870f11e1 0x2fe66138bf91201 0x2312613c0fb0185 0x29f2634c8bb0e4a))) (q (q (w 0x194253ec6ed0c02 0x5c45d64c898842 0x19f42c74bad9086 0x329633b858e9917) (w 0x23820abc17102ad 0x25d2656c8d70e4a 0x188c745497581ae 0x3ec6114cb18d4a)) (q (w 0x5f45bf83469847 0x17dc0d64d3f80a6 0x36762bc858e9ae3 0x22f445f89bf0d26) (w 0xc3e029830e9c3f 0x2a3a0fac05303e9 0x14c1864a8f80a6 0x297e0298a5e861b))))) (q (q (q (q (w 0x225a325c0530c95 0x14c5cd489780a6 0x2e260298b889737 0x2f7a5ecc05317b1) (w 0x14c55d4bdf80a6 0x2fbe0298bee9577 0x303200cc0530031 0x14c5304c0d80a6)) (q (w 0x9a6029826894c3 0x8a00fc053003d 0x14c679402380a6 0x33de0298cf699e7) (w 0x9125bfc05316fd 0x14c5b5424580a6 0x986029826096d7 0x2f4266bc05319ad))) (q (q (w 0x14c66e4bd180a6 0x29de0298a7699bb 0x39926cbc0531b2d 0x14c5144e3780a6) (w 0x393e0298e629453 0x221a580c0531601 0x14c67c488780a6 0x17f602985fc99f3)) (q (w 0x2bda731c0531e0d 0x14c72e4af780a6 0x2b361418acc80a7 0x1d3c0b288a5078d) (w 0x229601580051d5e 0x397600280bb1445 0x484732c1030fe5 0xd2c11b8b809cff)))) (q (q (q (w 0x1c1438e817d1a7e 0x3aa600c88609a7f 0x3032760c3010f1d 0x8b44784ef19a12) (w 0x3c1e07487f0845b 0x1b7c22584430bf1 0x1c3c36389eb0ace 0x8c3fd4f118d2e)) (q (w 0x1f44e24f198032 0x10ec6284f1b899e 0x7c4194c518886 0xd1a78fc0190046) (w 0x95c6624f219702 0xb9c5144f23868e 0xc5438e834b068e 0x3ca61bf84989e4f))) (q (q (w 0x6fc3a28b8f12f5 0x32540e980d70366 0x6845ae829f04ae 0x35fc08181070fe6) (w 0xd8c789816f0102 0x115c069847506ce 0x26c445588e5000a 0x2dfc38e8d3e96bb)) (q (w 0x34fa5bfc84d113a 0x1c747914b8f862a 0x2dfc4b083a1062a 0x145c5ae8e8502de) (w 0x2d766b4888e8743 0x23945bfc27d1ce1 0xd8c1e388c91cc2 0xe84002845708ea)))))))) (q (q (q (q (q (q (q (w 0x34fe4d885190a3a 0x2d74791cb4912c1 0x34c69f816f0742 0x3f424c43a19362) (w 0x22c406f882e9a7f 0x5c45a488929e63 0x3cd64d888f101a6 0x39821d0c3a111fd)) (q (w 0xe844cc4f3796fe 0xd34176830e8743 0xc3c1a34f398696 0x3ce412b82631702) (w 0xd4462f8abe9e73 0x68c34d8d829e83 0x8c00f8ea89e87 0xd34131830e9e8b))) (q (q (w 0x1d43fb4f47868e 0x8f46bf81d3020e 0xc3c3818709067e 0xbb45c0867b0d02) (w 0x1a6c0738a29054a 0x22042df888b0346 0x21c2176c51712d6 0x36f60c681891b7a)) (q (w 0x19ec34085dd10b5 0x2edc1528597066a 0x25bc0d1869b01ce 0x3d040af85531e72) (w 0x146423a83610056 0x36f428b84570a3a 0x1c745c7485b81a6 0x2e3c42d8960971f)))) (q (q (q (w 0x216e28b80d31b7a 0x34c42d8def05d9 0x216e06f884685db 0x398478481f917d1) (w 0x115c13e8b7f0526 0x216c4644b8f81b2 0xbb61d088ab05da 0xe860cf85ed0b25)) (q (w 0xd2a2f6cb5f1195 0xbb44cc43118622 0x36f60be8b4885db 0x8400b801d0ff5) (w 0x23fc17689b09bdf 0xedc1dc852685db 0x28a27a0cd851e73 0xa7c1518a5f050e))) (q (q (w 0x297e34b82ef1a12 0x295c7a382e91451 0x1c44428816f1e8f 0x335e66b84149e93) (w 0x3d2e00c80230fcd 0x28a41a54f4d9c9e 0x3d1e3888f469ea3 0xbbc684871119ad)) (q (w 0x29bc7a34cd78d2e 0xaa45ae4f5590a2 0x21340b7847701a6 0x297a5aec71108ae) (w 0x740124f579d0a 0x5bc7a38021002e 0x3d6406f89b09eb3 0xbb45ae8f571e92))))) (q (q (q (q (w 0x41c0d087f496bb 0xa8c6bf829f0512 0x22b434b82ef1d0a 0x67c0ee4f5782de) (w 0x3d5c2f64f5b910e 0x1b2c74a4f579362 0x20345148a611116 0xbbc4a58a2f04ae)) (q (w 0x2d747ab494b8d2e 0x1d1c6544b5d85da 0x34ae6958bee9d2b 0x2aec7abc3191b59) (w 0x34ac33d82a31ebb 0x3d7e34b86c719c2 0x3a547af874711f5 0x21640af816d1012))) (q (q (w 0x32140e94e959202 0x19ec18c8e8f046e 0x68414f82a51576 0x40c08387f100ea) (w 0x1a5c74a8d7f01f2 0x3cc448086c710b2 0x26c4449845701a6 0x3a5618c81f49d1f)) (q (w 0x2d7417685171d1d 0x17e46e38bee85db 0x1b8c33d819d07fa 0x39c151829f1426) (w 0x56a747c6970d8e 0x28608380a11cce 0xbb65ae82ed1e69 0x321a5aec4571e6d)))) (q (q (q (w 0x308c197874501fa 0x3f44524c878602 0xebc1bf84990176 0x115c45588e50102) (w 0x32e2733c28f06c2 0x1f0c3344cb980f6 0xbf40dd85a50f87 0xa146118eab0602)) (q (w 0x1d843c080e3000e 0x146428e8f130f66 0x205279ac1650056 0x32e61b083631972) (w 0x3cde46482c1108d 0x59475e8f350931 0x3d861bf83ae9e6b 0x10ac7334f638932))) (q (q (w 0x26c422b84750aba 0x146428e88e51e6a 0x115c23a802b18e2 0x31c614782ed1362) (w 0x31c41b18f4312dd 0x11d41b089b101a6 0xbb479b88ab08ae 0x2fa41928b8e98e3)) (q (w 0x55c44e432596ba 0x2e3e0af8d7e82af 0x12c3a48301056d 0x2fa60718eaf0ebe) (w 0x22ac733c1711691 0x22ac73389609e6b 0x31c64d880d318e2 0xca20bfc4cf02fd)))))) (q (q (q (q (q (w 0x3cde1498f0903f2 0x6ea7b2c0f902fd 0xad41808f678b4a 0x1e3a7b4c4930566) (w 0xec27b5c2d505b6 0x3dbe2678f6d8102 0x3dc6267808117a9 0x87c2c385e10f15)) (q (w 0xa8c1528abb0322 0x19a43a2827b0506 0x1a5c22b85750676 0x3da417e87c28677) (w 0x1c05e8c230932 0x2f600280e31d7a 0x2e4419881f9174d 0x39c433282831496))) (q (q (w 0x59406b8c87114a 0xac1478891017a 0x146428e87b31362 0xd8c78987810ec2) (w 0x1422b82ed08ea 0x2e463868f5e8f87 0x201c21a8a7511c2 0x3d8424c80f9059e)) (q (w 0x20b40b2855d0856 0x11d41b080d30102 0xcc27b0c4571362 0xa941698191174e) (w 0x9ec33282830546 0x35c64388a51ce2 0x1a5c14780bd02ca 0x26c401580d318e2)))) (q (q (q (w 0x1d8428c851d0f66 0x11d41b18f130f02 0x2e9e002845705da 0x1f0c5d38f6111cd) (w 0x1f0e1768c710a2e 0x5942ae83df157d 0x14740028829174f 0x115c23a802b0a32)) (q (w 0x321e3e182ed1362 0x3d861b08f4311b1 0x18fc4218f431971 0xf9c2ae81670646) (w 0x34c6118abf07be 0x3af424c837f06c2 0x11d40158005051e 0x82265cc4571362))) (q (q (w 0x2fa42ae82d30646 0xf9c1f4819b0546 0x9ec14182b707be 0x39c40258abf0efa) (w 0x32e407188a50ec6 0x1a5c1478ebd0932 0x11d401580d3000a 0x3d845d389b108ae)) (q (w 0x11d401587c3190e 0x147428c89b101a6 0x1463882ed08ae 0x2a2c6aa8f4c81c7) (w 0x140c28584cf02e2 0x1c3c2678f110337 0x31c428b88ad113a 0x3ca41d6428381c6))))) (q (q (q (q (w 0x3c44091856101f2 0x239c26780811692 0xfa61b0845711ae 0xb3c04282511025) (w 0x3384695456192ba 0x255c2b086a50e1a 0x145c3638e6710da 0x258c5088d948ec7)) (q (w 0x1f0e7af895c8efb 0x272407c87630ef9 0x115c20684130932 0x2aec57b8eb88ec7) (w 0x9ec1518b0505d6 0x1a5c76a89571ce2 0x1f0a582c86d06fe 0x2c1419d8be996f2))) (q (q (w 0x115c436883901ae 0xa9219dc0d3000a 0xcea0c6c18d0312 0x258a19dc0d31cce) (w 0x4fc0524b059cce 0x2fdc12880950662 0xb3c0af881317d2 0x1a5c069818d1afe)) (q (w 0x1d743a980631cce 0x3af407e87450e7e 0xcec24c80f90176 0x34c002828f08ae) (w 0x1a5c0c687c2812b 0x137c04a8b04814b 0x34c1f487631d46 0x1463882ed0a2e)))) (q (q (q (w 0xd8c1b3828301c6 0x133c6d240958af6 0x25604a89b0827f 0x11d2141c5750b11) (w 0x305204ac457012a 0xa9455d867b0632 0x68c34b818d01ce 0x23643878e850677)) (q (w 0xfa6473889111ae 0x1d7643f8d3f1b09 0x200c0bd844d0add 0xf7c1f3863f04a2) (w 0x133c52688a70eba 0x227c1b080050a2e 0x90c0ad475d8e1e 0x7d435283170e0a))) (q (q (w 0xc646d9476397de 0x21fe18c87048f87 0x227441480d70eb9 0x1d760158457115a) (w 0xcec5db86d70b2d 0xcee34b81a301ce 0x2c1619d8e6712a9 0x2c144b881a31b05)) (q (w 0x34c34b85170eba 0xfa423b847506c2 0x145c22b80e3012a 0x293204acc7105da) (w 0xc6475d40e38e1a 0xb0441643e98d4a 0x2f2526c8af0ebb 0xf1c3b0878116ba))))))) (q (q (q (q (q (q (w 0x147422b8f130f66 0x10ac7b147618a32 0x22942ae808101fa 0x2d740b280d7111e) (w 0x141b183c70ec2 0x11dc23a802b06c2 0x146428e8457012a 0xb0441d40d785da)) (q (w 0x25452680d7117a 0x2e9c41540d785da 0x38c42148a58056 0x1d841ef855d064a) (w 0x35c2bd88a50582 0x145c28e8519149a 0xac1b0800518e2 0xbb404a847708ea))) (q (q (w 0x37c41640d788ae 0x25423b88af064b 0x2b343c5476188ae 0x92c127857d0376) (w 0x104c04286391392 0x18ea452c40d0812 0xc041258acb0456 0xa4c16a82db0f16)) (q (w 0x137c334857d0afe 0x229613e88a51d46 0x140c08181071d51 0x35542b5817f1732) (w 0x22ec38784cf02e2 0x2eb2526c517111e 0x3ce43c1870f114a 0x1d2c3a2883b1072)))) (q (q (q (w 0x2dfc06f80d90fae 0x31c428b8a4d16ba 0x11d401580d3000a 0x115c176809508ee) (w 0x22ea176c76101ae 0x229604a80d702e2 0x1d8a526c5ff0e09 0x22945a447638f86)) (q (w 0x11dc069888f1176 0x229606b8457012a 0x34aa566c1711071 0x25742f483a1194a) (w 0x21b434986c716f2 0x3643eb8f40960b 0x15ec4528b5d16fe 0x1406b876105da))) (q (q (w 0x115c23b84750056 0x2542f6847681af 0x229a04ac0d708ae 0x5b43fe40d78e1a) (w 0x1d864f0882e85db 0xbb46168b911085 0x1d8434b86c7031a 0x41c0138024914b)) (q (w 0x20a46bf80bd0206 0x211c3b088a5105a 0x13b428b845701a6 0x13d426b87b309ee) (w 0x1473d87650f0a 0x2ad205ec51d012a 0xcac7388f6905fa 0xa7c15282d304f6))))) (q (q (q (q (w 0xd9c24c80250342 0x20ec07c8103020e 0x13d4452833b1afe 0x20a441686970f0a) (w 0x11e41b088470ec2 0x1473d851708ae 0x13dc27685510a3a 0x3d7466d433b812a)) (q (w 0x2f5c0e947658e1a 0x91c373819d043a 0xc5c1978abb03ea 0x25c0ad82fb0632) (w 0x210c61682ed0ffa 0x74083806b0eca 0xcec07480ef004a 0x1b1c34b87611052))) (q (q (w 0x13b428b80bd108e 0x2f604a855109ee 0x20e219dcf231155 0x11e406988291cce) (w 0x135c22b8ea307ca 0x1d8605e8005012a 0x2712452cd7f1139 0x3bc012806b1466)) (q (w 0x20a441c8e6701d2 0x1d842068e2d01f2 0xb3455d4761817a 0x1b9c42e816d012e) (w 0x177407480ef1026 0x21431c856104a2 0x1a5c4ae8e2d01f2 0x258411687650d8e)))) (q (q (q (w 0x103428b889d10da 0x2aea116c4130812 0x1b8c0c682cd8f86 0x104e36386970e1e) (w 0x1d9438789eb0ec5 0x3cd22b0c84d1156 0x103424c80f90826 0x2712209c51708ae)) (q (w 0x1fcc0358ab5899e 0x126407c8561174f 0x3bc0748517081a 0xb325d6c4570826) (w 0x1b8c2b5811b14ea 0x2eb436386970e1e 0x126407c85610826 0x3a8c206822d02e2))) (q (q (w 0x145c22b876109f6 0x2f404a84d709da 0x68c71740bd800a 0x27844448f26845b) (w 0x2042678122859b 0x1d8627b882a8827 0x2eb605e80951176 0x158a5ebc4d71d45)) (q (w 0x145c4648bad0e1e 0x2f605e809509da 0x2eb612d826703e9 0x36d46134be983ae) (w 0x11e401687451846 0x2dfc13e8b5d052e 0x20b43bac77508ae 0x147473d84f50f6a)))))) (q (q (q (q (q (w 0x135c05e84f7000a 0x321e46b8c71812a 0xf943eb8e6108f1 0x1f5e26b8ea30a4e) (w 0x17643e687750f8d 0x115c5bf84d70fae 0x3d1a3e3c0050eeb 0x378c47887d782de)) (q (w 0x2584643827d0f8e 0x254638889d10da 0x5f441747c7817a 0x321e5078dc098e3) (w 0x3752652c0d302fd 0x27b265cc8e50e1e 0x338640189ed899e 0x2392695c1710f8d))) (q (q (w 0x34fe42a88cd1e8e 0x13b428b8d2b1971 0x49265cc7c7012a 0x3e46e44d2b899e) (w 0x8040fc80a69b07 0x2b340bf81568403 0x36567b3866882af 0x1f1c2a687750129)) (q (w 0x1dd605e8cb9000a 0x1de4334857f0331 0x309c3a7873f0f76 0xb416c813705c2) (w 0x37c515829508f2 0x2dfc13e80050eea 0x135c22b80bd1972 0x13dc42440bd812a)))) (q (q (q (w 0x1dd604a80bd09af 0x13ec3ba892b17ad 0x25605e80951092 0x103424c80f90ef9) (w 0x2f44568457012a 0x38472e40958eea 0x125402489b1017b 0x28a3bac67308ae)) (q (w 0x115c23b855902ca 0x34c5c785588147 0x10d440447c79362 0x32e60b1882897af) (w 0x15640b78e6d1006 0x115c23b80d31126 0x36ce27b88289b4b 0x25433980f91b4a))) (q (q (w 0x19cc07c87c69b4b 0x15fc26d86688f8f 0xb443e8db58e9e 0x13dc7ac88469bab) (w 0x3a1604a8da50f8e 0x1b8432d82371575 0x1a5c2f784451dfe 0x15042a48c4c9d47)) (q (w 0x2eb430e86569d53 0x1b841f982eb1576 0x1a5c36385ef0dbe 0x369404a87c69d73) (w 0x11e46ea8a2a9b4b 0x36926eac27d1252 0x36d26d2ce85162a 0x11e414b82951cfa))))) (q (q (q (q (w 0x65412782089b6b 0x1b0c3c582db0bc2 0x34d42ba80870cd2 0xf1c13e87590872) (w 0x1d146c287c11daa 0x39841ef84070eea 0x5940b380bb0056 0x26c42ab84750146)) (q (w 0x125402480050ab2 0x182043c67308ae 0x9204fc1bd013e 0x28e00c8023003e) (w 0x3ae43b285410a92 0x20ea104c8270e1a 0x39ec3a783671602 0x1840e0883d1336))) (q (q (w 0x9404f80971576 0x34c07480ef08f2 0xbb43fe8d7f00f6 0x1a5c1048843185a) (w 0x1b1c414882b104e 0x1441680fb108e 0x1254024837f01f2 0x13dc276867308ae)) (q (w 0x18604a8da5010e 0x92c19181bb1595 0x13dc42344398c7a 0x2546d280870eb3) (w 0x1f060b38ae88eeb 0x2c0624a80490179 0x2d0e7298b431c11 0x2546d28b1d010d)))) (q (q (q (w 0x2d0c21c88429d0b 0x266c203840f107a 0x1d0c73d86110efe 0x37540708e610e8a) (w 0x1843ba8e8501f6 0xdfc024808709ee 0x146d28673092a 0x19ca030c09508ae)) (q (w 0x1f0c7904439812a 0x1c7407c853b062a 0x224c447867302fa 0x35fa308c84d113a) (w 0x5bc4d8877581a6 0x36960b88c868f87 0x19cc07c87c311e2 0x13b40be82cc8f87))) (q (q (w 0xb3627689e112c2 0x23c421c80f91b49 0x18430887c3059a 0x3d5446442cd812a) (w 0x25430882cd1162 0x3e420942cd80c2 0x15042a48efc8873 0x2de44ae80a51d72)) (q (w 0x30e43c540a590da 0x9445fb830105fa 0x1d140af8813014a 0x34c01588a5059e) (w 0x3f423b84751072 0x19cc07c88d701f6 0x1422b889d12c2 0x5c40cd85608c23))))))))) (q (q (q (q (q (q (q (q (w 0x66e455870f0a76 0x5c474782f30ec5 0x1a5c0c6870f0a76 0x1c3c0c6853b1ebe) (w 0x104c0cd42f38d2e 0x19cc07c847701a6 0x18416684570c22 0xd8409f419b812a)) (q (w 0x11dc0b88ca48ac3 0x223c45d867301f2 0x25403084570336 0x18461b387448337) (w 0x39c23c878b12aa 0xcc4169814105be 0x2fdc128830105fa 0xb3c052815f1026))) (q (q (w 0x235c0028457114a 0x68c3264141913a 0x1ed43a2836712aa 0x1b9c4ae85dd130a) (w 0x1ac04f8abb19b6 0x3bc23c885d06c2 0x13cc0a080d301d2 0x125441c837f09f6)) (q (w 0x19cc07c80fb01fa 0x2584363869711ae 0x1422b889d10da 0x1d943b1414189da) (w 0x1c3c4f5853b02e2 0x104c326c84d1156 0x2e9a3e1c4ed01f2 0x19343e180e901de)))) (q (q (q (w 0x27a3e1c4ed01f2 0x22043fb8abb00d6 0x349431f4ba781f2 0x1d8c08d842b0316) (w 0x14ec0b8856b0ada 0xa7423c8561174e 0xbcc06980e901de 0x27ac36f8a1d0bba)) (q (w 0x1f0c36386970e1e 0x3e424a837f0c9a 0xb3422b81410ce6 0x66c276809500c2) (w 0x1c3c29d85628237 0x13b408d88bb1192 0x21f208dc0610336 0x50614b8db5005a))) (q (q (w 0x23c40b78f4712c1 0x11da0cdc86d113a 0x235a0a0c4790282 0x1b0c3c742cd80c2) (w 0x15d469a83c70cd2 0xafc3c742f38702 0x160c12586690526 0x103c4c2863d0afa)) (q (w 0x9f41798ed51ce6 0xa4a15fc7af0e96 0x25722b0c2db032a 0xbcc4ab8b43057e) (w 0xdfc22b83630ac2 0x3843a58e6104fa 0x150477e42bf9216 0x158e4ae8b05087a))))) (q (q (q (q (w 0x18fc2d3824f156d 0x3b541d785630c72 0xf641ee83df07ce 0xd8415f89551b0a) (w 0xdfc44e890b08ae 0x38413e8de312c2 0x15d42e582f2857f 0xbce13e84570ac2)) (q (w 0x1b1c4ae8b7909cd 0x3c2416a878e87b3 0x16842ea84fc8ac7 0x80c31f863b07c2) (w 0x158c16d824f0526 0x34d4179895507b2 0x11d427685d91daa 0x227422b8081057e))) (q (q (w 0x1d2c13e8de312c2 0x242c73087cd01c2 0xb3413e80fb0282 0x66c33984950092) (w 0x18404a84571216 0x5fc41441418236 0x34c04a867301f2 0x50408d80df18e2)) (q (w 0x22440b88d3e8337 0x7fc6da85988407 0xa5423b8479005a 0x2dfc33980fb1456) (w 0x115c0cd820304fa 0x140a0811b012a 0x5ae053816a8337 0x184c75683011595)))) (q (q (q (w 0x34c06f81568407 0x50404a867301f2 0x352a0abc0610236 0x1240028acd05ba) (w 0xafe22b847908ee 0x2e64166c01f1e95 0xf6600f8f1885e7 0x125415f8d831121)) (q (w 0x1840a080950ce6 0x46c0cd845702ae 0xb416d859880c3 0x3ec51582951b6a) (w 0x11dc23c806104fa 0x19cc24a804902ae 0x115c08d80050336 0x28446e04061812a))) (q (q (w 0x15340be867301f2 0x5060b789008237 0x35fc06984d71361 0x258c33980f90282) (w 0x46c03088ad012a 0x18445680951202 0x1df426b80868237 0x46c33980f9115a)) (q (w 0xcba030c061012a 0x2442043c3010496 0x1a5c6a4409584a2 0x1b43f382891156) (w 0x3e40b7811d00ee 0x34c447851f0ce6 0x35746c08d7c8237 0x5f40a0c4cf0242)))))) (q (q (q (q (q (w 0x223c069811b113a 0x115c6d984768237 0x66e3b488aa82af 0x133c22b847709da) (w 0x19cc07c8d5a857f 0x133c6ae82bf0a2e 0x46c0ab889d02fa 0x89c0dd411b911e)) (q (w 0x224a0abceab1846 0x161a08dc0610236 0x235a15fc1910bba 0x1ca44a544d782ee) (w 0x235c42a88e50afb 0x1bbc1848d948b0f 0x22922ccc2b3056a 0xa7c0d08dbd1d7e))) (q (q (w 0x1756030851f02de 0x175419dc2ef0675 0x147c0b780d30bab 0x5bc2ea45d980c2) (w 0x3b3a2eac0610a3e 0xaec2ba8e19036a 0x6740d181f512aa 0x6cc15c42bb8322)) (q (w 0x28a41a181d305f6 0xaec150827b050e 0xdfc797809f0c02 0x147c29285230932) (w 0x28a40ee409f808a 0x2e6a15cc1a31116 0x3ec30842bb97ca 0x13ec3da809f08f2)))) (q (q (q (w 0x255415d895d1362 0x11403581070572 0x258441c885d0d2e 0x1494291800508ae) (w 0x1764030851f02de 0x27e2ea80ef01d2 0x1ac08384cf13e9 0x147c0b7857d0fe6)) (q (w 0x175407780e900c2 0x2584177809e8bab 0x27e030851f0baa 0x222466286971a11) (w 0x5bc2c3809f03d6 0x27e030851f0236 0x23c2041c06b0105 0x7ae030851f1cce))) (q (q (w 0x3bc3f88107190d 0x23c40b881eb01d2 0x18428f811b013e 0xd34131830c813f) (w 0x28a45ec41eb841e 0x1ca40f582f105d2 0x29bc45888c9041f 0x147c04f88511176)) (q (w 0x261204fc11b00c2 0x1d143da840f179e 0xae441d826386ce 0x1ac421882d01f6) (w 0x25a423c80250e4e 0x3a407780490d2e 0x2b04423882701a6 0x13dc07c8c951afe))))) (q (q (q (q (w 0x19cc27684f509de 0x1403084570f8e 0xa7c0e883428b0f 0x62407c811d061a) (w 0xcec339829f033a 0x46c04f816f0b0e 0x257413189548677 0x11e424a82bb0572)) (q (w 0x3ec27684fb09e6 0x18422b86731362 0x11434b8839000a 0x21b442e88d700d6) (w 0x98e2c389610b0e 0x3e43f9806b1a55 0x1a5c684857c8577 0x13cc15d867289e7))) (q (q (w 0x1ac0e9426384c6 0x22243f98a29037a 0xbbc1738cc5053a 0x34c07480ef04c6) (w 0x27c08d816f0676 0x23c458a87c684c7 0x1f1a19dc1710577 0xcec08d44f389ee)) (q (w 0x321a19dc263013e 0xaec2a6867301f2 0x27c08d82630676 0xaee279882a84c7) (w 0xaec45d433b94de 0x83c131809f0236 0x2144458833b1192 0x27e08d809f04c6)))) (q (q (q (w 0x147c44e81710281 0x133c42f411b80c2 0x3a407787e7020e 0x147c44e81710236) (w 0x1eb41c3411b80c2 0x98e0dd87830283 0xadc2d3822b0096 0x149422b84991da6)) (q (w 0x20a215dc0610606 0x8ac131433b9b8a 0x1be4542840f0b4e 0x115c24a80490606) (w 0x2244131c0610ce6 0x1bd208dc09f0236 0x2d2446b44f38c12 0x161e46b817109f7))) (q (q (w 0x175608d80610a3e 0x21742ecc1711b91 0x2042678d788c23 0x3bc46b87fb02e2) (w 0x18428f85d501d2 0x2b346bf45d58236 0x2552326c0dd0c27 0x2e3c19544138826)) (q (w 0xd8c20980e705a6 0x3af41e3897508ea 0x1422b864d0e9e 0x104a073c0fd01f2) (w 0xf1c3a783671e86 0x26c423c836107ca 0x46c28f845701ce 0x3f407c83031846))))))) (q (q (q (q (q (q (w 0x142ea809f0576 0x39e03085230a4a 0x7644ab85731a5d 0x1a6c0d18cc10b2a) (w 0x18440358ab512aa 0xf1c3a7836706c2 0x3bc4d8847907ca 0x3f407380d301d2)) (q (w 0xaec61180f90926 0x149400285d50606 0x27c22b851f0a46 0x235a073c11b00c2) (w 0x104e33980f90bb2 0x104c2eacdc51059 0x18404f80e70236 0x104e2ba85ca8237))) (q (q (w 0x27c07382630235 0x13f208dc8af01cf 0x20143e48bf702c2 0x112c22687b1118a) (w 0x26c423c8c5707ca 0x133c0b8817f01a6 0x149415d88bb01f2 0x98c28b851f0a46)) (q (w 0x22cc447811b0606 0x18422b809f01ce 0x39e10788cc813f 0x47208dc171041d) (w 0x83e06980df159a 0x5c423c80d309f5 0x18428f845711ae 0xaec6b484788577)))) (q (q (q (w 0xca215dc09f08ae 0x1e5c75b8ed718de 0x201c0b0809489f7 0x27c09f89ed11c2) (w 0x235c0b883610a2e 0xf9429285d709da 0x147c15d83510a46 0x2154073409580c2)) (q (w 0x34c2c340e782e2 0x239407380951362 0x256030851f11ae 0xdaa073c6090c75) (w 0x198413f802d09f6 0x27c16e8de30532 0x1e243cf87b308e6 0x184291852507ca))) (q (q (w 0x147c1f285d706a2 0xd4403085250a46 0x11ce6b484768577 0x38da04ac0951121) (w 0x12451144fb90ee 0x11e424a80d901c2 0x27c22b8dcf0ce6 0x1a4c6454587812a)) (q (w 0x7522e5c4e70bd2 0x1ed2308cf050362 0x12520dcc1b90f02 0x25422b84cf109e) (w 0x161e040858706c2 0x161e2c38b1d11ad 0x11dc04a8b010ce5 0x224404f858708ae))))) (q (q (q (q (w 0x19a42d28386812b 0xacc3c186ef0f5a 0x14942498599056a 0x8a40b5832e8b0f) (w 0x158a0b5c303189e 0x6ec2098f3705b6 0x1d4c3bf806302d6 0x1d2c1f083ed0eee)) (q (w 0x175c3a2873f0e86 0x2b4c002847901c2 0xaec13e8de30606 0x126407d85250a46) (w 0x18413e8b7f0b0e 0x5ae04a8457013e 0xa5c1f2802d1e01 0x3cac37c42bb88f2))) (q (q (w 0xc244c443e19596 0x7fc3a787450f16 0xaea1f6c6c1005a 0x3e407d8081041e) (w 0x148c29285870932 0x115c5bf827d0a3e 0x25404f8061000a 0xa541f283ec841f)) (q (w 0x1413e8479052e 0x8140fd80a68577 0x29c1008292814f 0xc1c2ad878b02d2) (w 0x262420384110612 0x1413e84f51cf6 0x184c053c77713c6 0x1d1439f875300c6)))) (q (q (q (w 0x34c06f80e116ba 0x19cc07c80fb0576 0x2dfc10789e304c6 0x27c030800508ae) (w 0x29f431c4169812a 0x126407c86128403 0x18413e851f0b0e 0x11dc5bf80df01a6)) (q (w 0x27c04a845702d2 0x83e0698612840b 0xdac1e385750305 0x155c20383df1ce6) (w 0x278c33980f9041e 0x2d743d387af040a 0x11d423b80df01c2 0x115c5bf827d02d2))) (q (q (w 0x25404f8061000a 0x224c267819a82d3 0x227428b84ed02d6 0x5ae0b480610a3e) (w 0xf9c5e58201114d 0xf1c455836307be 0x3640708b5d0e96 0x22740b5847508ee)) (q (w 0x145c28f85230a4a 0x1422b8b7f04fa 0x5a404a809f00c2 0x2dfc6b482ba82d7) (w 0x19cc07d89e308ae 0x25404f806102d6 0x115c0b4847302d2 0x2dac1a44061813e)))))) (q (q (q (q (q (w 0x27e06f820e812b 0x23dc0bb857d130d 0x1bd428f830312b2 0x173c2e9887b0de6) (w 0x230446e80611146 0x2374030416980c2 0x259c0698d0082d7 0x36120c1cccd08f2)) (q (w 0x34c01582a5174a 0x149c3e787bc8337 0x18e4128854f086e 0x17343b2897f183e) (w 0xf141dd83c110f6 0x13b428b898b0b9e 0x60c0cd89b10403 0xeec2e689870d2e))) (q (q (w 0x5a446088a3122e 0x174c334828504f6 0x115c0b580610ba2 0x60c34d89668337) (w 0x2aec5c14183999a 0x1a5c10083e908ee 0xe0c4b989870d8e 0x21ec0cd80fd0932)) (q (w 0x145c0b581691316 0x17442e9866904f6 0x66e03088c108ae 0x261c2768b3714bd) (w 0x115c0cd88f715a2 0x5a44c588c11146 0x1a5c116416980c2 0x3b541b3898712ce)))) (q (q (q (w 0x60c2d5836112e6 0x19a413d82ad092a 0x115c33980fb01fa 0x17442e783c10ba6) (w 0x23040b58169122e 0x23720b4c0611146 0x115c2e9866904fa 0x18603081690ba2)) (q (w 0x2f9a0b4c27d1301 0x1edc021416b8e2a 0x60e1bb81a50b26 0x37020cdc3e50bad) (w 0x67c583420189a6 0x40c0838924840b 0x8b612d81dc841f 0x98e12d81bd03b5))) (q (q (w 0x273c0b88d5d041d 0x257c156c5d90a9a 0x684107436780c2 0xf0616783bb853e) (w 0x195a1e2c12f1aad 0x2aec36e825b0c3e 0x1c3459b8f5e87db 0x147c4cb8517110a)) (q (w 0x211427b84570ab2 0x56c6a1820e8823 0x1d1c40f809904b2 0x263c4428abb0632) (w 0x2cdc1e042598102 0x263c12c8747103e 0x5b43a3881e84b3 0x35fa12cc98f04b2))))) (q (q (q (q (w 0x9621ddcb370776 0x145c28f89970822 0x59427b84570ab2 0x243212cc061108a) (w 0x13dc1dd43c18a82 0x13dc42243bb908a 0x265412c83668823 0x275c2be425980c2)) (q (w 0xd9e47e888512be 0x147c0af84110ab1 0x335c3938997145e 0x304c4fc441385de) (w 0x147c4cb89fb0d8e 0x15ec20986730a2e 0x26541b388fd05de 0x10de06987408827))) (q (q (w 0xbbc1b3816f0775 0x115c4ca825911fa 0x1c94273425980c2 0xeee3008b9486cf) (w 0x7d2239c6d70b21 0x2aec6f28bb1160e 0x14960ec81dd0466 0x1fea293c1a30102)) (q (w 0x41c4e245638206 0x39fa2bec7f300d6 0x1fca2c3c1710106 0x1fa22ccc07500d6) (w 0x41c4fa45d18206 0x184e1be83b48baf 0x8cc6df805f0391 0x20474481d9054a)))) (q (q (q (w 0x2ccc350867b09a6 0x105c309461f8d22 0xed2309cd170792 0x25842c4856506c2) (w 0x26644bd8dc50aea 0xd0442388ff12de 0x17c02e81db024a 0x68468b8613073a)) (q (w 0x1aec325861f0322 0x134c33b869f0d42 0x123c2388b330102 0x2d3a1a0c2590d22) (w 0x159648e86df07ea 0x1492325cddd0b6d 0x2572292c1a314ea 0x19364ab89631896))) (q (q (w 0x2c34360c7411091 0x1c7c39084570c9a 0x25c456089548c9b 0x17448480d30c9a) (w 0x345c309837f073a 0x1aec30f87210342 0x37f433d869f0a4a 0xd04599808109a6)) (q (w 0x1a4422b848f08e2 0x12c76a425984b2 0x19360fc863a8683 0x34b41e4837d075d) (w 0xe4c2dd82371bba 0xdf603781c1151a 0x1b0e34f870b15b5 0xa7c143819d03e9)))))))) (q (q (q (q (q (q (w 0x191c2dd46d78546 0x1b760e08a8d0726 0x17ea38ac75908ed 0x3d4c2ca859106de) (w 0x1a445c38bb90cee 0x6d42d545fb8346 0x2f9a302c6050d23 0x5ec40247478e42)) (q (w 0x1d6608188608ea7 0x1d1c3b1c2591191 0x1dde0308259118e 0x29b23bec5ff1d8d) (w 0x371441547818d16 0x1e7e1818a628f07 0x22fc39188c51162 0x134c6fe86bb1c7a))) (q (q (w 0x231c3c088cb0a3e 0x22ec3b188af00c2 0xf3a12cc2590eee 0x8ac37a43cf80ba) (w 0x1dde31387088ec7 0xd7a3d8ccfb17dd 0x149470d807500d6 0x3a2a3dac1a30b7e)) (q (w 0x164a3dbc6210d4a 0xf023dec5eb06de 0x8e438243c18a92 0x2aec5d6861d03b6) (w 0xf043e1ce8f05d6 0x2044428eb901a6 0x104422b8477131e 0x1f3618b8bac8f8f)))) (q (q (q (w 0x3d4a3e7c4e10a1d 0x1a7c359481f8346 0x21de2f8830c8d67 0x3d12452c38d003d) (w 0x265248bc5030a16 0x92c073494b80c2 0x5c442b858692eb 0x1344472827d16ca)) (q (w 0x26c61bf84948b0f 0x39922c3c58704b1 0x23442c349d7820e 0x105c1ce458784b2) (w 0x16ea4f1c3b1076a 0x161c4a549eb8bfe 0x27e606f883a8b0f 0x90e0ad82430e11))) (q (q (w 0x28460d283770b25 0x211a517c1070fe9 0x37c4224a5f9bc6 0x19ac33b859494db) (w 0x2ad60d2837714fb 0x1fd22b1c1070ac5 0xd0255bc1070206 0x126433982b5081a)) (q (w 0x2b5c423434188ae 0x258412c8ad188ae 0x8cc0e445878b0e 0x2c060ee81d90467) (w 0x18f2582c1b30569 0x2652583c42b048e 0x161e2c380610e5e 0x288258ac2d31831))))) (q (q (q (q (w 0x288626980811672 0x161e12c8ad10b0d 0x112c7b88a8f027d 0x115c56b8844966f) (w 0x2d3e03082591693 0x15c22edc5db0aad 0x111432d4b838892 0x2e96296890c972b)) (q (w 0x161e4a5858717cd 0x252e0c4818b03a9 0x235a1d2c3a503b5 0x2b444b04ba797ce) (w 0x161e12c858715a3 0x27aa5e5c1b71dd9 0x371442249eb86fe 0x11e25ecc95f179f))) (q (q (w 0x21f614b887d005a 0x2afa60cc16717ed 0x11dc0018c1f89ea 0x1de261cc87d08f2) (w 0x664277812b0ee2 0x3ec06182db05aa 0xa5414b84770006 0x115c56b827d10fa)) (q (w 0x1dc604d80b48187 0xa5414b82db0331 0x60008c1e98af 0xf8260fc09903e9) (w 0x2b4c58686f90b4e 0x181c3e5845087c3 0x21120cdc19b09fa 0x964471827d1bc6)))) (q (q (q (w 0x142c486445180c2 0x46c47e44fd8a06 0x140c48647cb910a 0x273c5cc856b1aaa) (w 0x11443e54b0d82e2 0x2d3c030858712be 0x257c4e78b9888a3 0x3554297890c8f97)) (q (w 0x2f3e5e78996969f 0x2c62638c2fd1d81 0x321e35286230632 0xbc4174830d1ea1) (w 0x257a64ac16f03d6 0x19f470d4b0d961a 0x2d3a652c69306ce 0x5c44e78b0d0f96))) (q (q (w 0x17dc5094b0d92be 0x11042248cf8969f 0x329448a85cb0d92 0x322c36f444986ce) (w 0x172e34985f506de 0x245615e81ff05c5 0x772652c7411089 0x37c41c4cc580fe)) (q (w 0x11442c3872104b2 0x336c6e9883899b7 0x1cbc46b825904fa 0x336e22885870e42) (w 0x96467dcad71091 0x1c2c66d851f08ae 0x210a680c4510b0e 0x175466d4d258e3e)))))) (q (q (q (q (q (w 0x161c2288723119a 0x11442c3870b11ce 0x40c08387f09a57 0x340668086729a5b) (w 0x336c6e28d250b0d 0xbb41004d2588a2 0x3e42288d251832 0xc0c66d8dc51a02)) (q (w 0x340407c8a211a56 0x33ec66d845104b2 0x161c385825908ae 0x38ba2c3ccdb08a2) (w 0x114266dc19106c2 0x1ac2680c5871682 0x18cc4e446b1899a 0x34966f588488c67))) (q (q (w 0x34ae0c48e1b1101 0x2d02697c30d068d 0x1e0442445878b0e 0x350e59c882c9a7f) (w 0xc3a6a4c23514c1 0x109460a4d4b9bf6 0xd326abc6c70e02 0xbbc4474d5b82de)) (q (w 0x35f6406830c9ad3 0x494090806d1e0d 0x2d026c0cd5d1a5a 0x2fba2c3c5871646) (w 0x305418c8abb169e 0x2d3e0bb8d2e9647 0x22825f7c5f1061d 0xd126c1c875192a)))) (q (q (q (w 0x2d02370c6e110ee 0x3a6447d48778e46 0x84c0d64d958b86 0x22c46968a209b4b) (w 0x2d042938ab51382 0x161c6ca88f31126 0x21dc35088f510b2 0x185c32c45879bda)) (q (w 0x270630b865090ef 0x22141a38d7d0699 0x58c2ac4a2185de 0x35f622888a8956b) (w 0x16526cac58700c2 0x22a26b8c58f1ae2 0x36d62c38885192a 0x2d226b8c6931ae1))) (q (q (w 0x1ca45864dbd8b0e 0x36f62c38dbd12be 0x18547048bef0ca5 0x5bc5104bd197a2) (w 0x2fbe0408a0c9443 0x37061bb81ab0b29 0x24926e4c05b0b79 0x375607780e906fa)) (q (w 0x37546bf80f90825 0x5bc454852712da 0x11c451087270e22 0x36f44638979110a) (w 0xbc418644138b0e 0x176c73087ae9443 0x16da6bfc45708ee 0x1b8c321866b0cde))))) (q (w 0xbec35e815f0692 0x101c77c86f30ab6 0x13bc3728f2f081e 0x1246bf84ed09ea) (w 0x147c560867306fe 0x390c67c464388ae 0x163c3648b6b06de 0xdbd8b22))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614299425298978950484433854215503879),(2,67),(4,32040223829836485148057604),(5,8302034753247350358097),(6,1004372544080191591),(7,1108005919353659542),(8,212945636320753039272520499204),(10,1040455223477985427),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,80273342496796),(23,62871669684270893737582734),(27,9002984002601856114836),(38,118761216065705),(41,631425893670518123384773517474),(48,66527433515093),(56,118761685901447),(57,972890232742617221),(65,92919471177863),(66,508963938873499696),(67,508942495712141344),(73,66800826099900788803485832),(74,633898145016045481903791554720),(79,6235675089640196841493),(80,8191336267255999774855),(81,119860593524764),(82,631425892858591154966952280160),(83,305338019613641851797367761088729762696118304388644872),(94,3136189716049103593478),(97,16617317556470261567914671784855764998),(100,103908211294240),(103,623995532539951399431013286036),(107,1157565308946677872),(113,9408979020804116955332),(115,4685981960860726591535),(141,1139534413736255650),(148,9002997515050206584980),(150,9445746396616225054880),(153,292768063861006357),(159,132506252247209),(160,1824013929413140486),(161,9445881521099398504670),(164,292768063861006353),(165,571992890830938144),(171,10847144930335655092230),(180,58829375463477),(181,17114800353),(191,1013402835629555860),(192,572010485164728352),(193,76171182104294251924881541),(194,12839352759550854438940),(195,140754200305877),(198,134152566628500),(204,1315106069726666756),(205,11601929382713435090363521270331090715364286627868),(212,1139536614974202029),(214,810742502202318980),(215,30830597092504843537399812),(216,1026919682631049348),(220,2150158270771006118239628545024006),(221,1324114368627269638),(226,247607957346947703477683503110),(227,97311141625888),(228,126455515504774),(229,752170961121763381),(230,1008923427472842921),(231,9076770979996205637767),(241,1806001728584532012),(243,118757323341969),(244,118207567528072),(245,9445602263832808669344),(247,123615875086332472095555588),(248,9003038032051945513128),(249,106114214707348),(250,102266259734690),(256,136900540366998),(257,906210194015852816455990435893),(258,1139536614974136489),(260,77078356138422375544070172),(263,136349576364152),(267,8449559153044570308740),(276,30239925592079),(278,1085463728806461576),(281,126455716831366),(285,554003234286264358),(287,67102983767830900373586054),(289,5172633493308612027649046307143830),(290,1153027619626958993),(298,468430992672546863),(300,761165517469425716),(304,633902378211998715989378482321),(305,1085463728806232199),(308,869296994543485073),(310,9445881522748665798861),(316,1098995419684708530),(321,468430992873914404),(326,4685968444013389815863),(333,90713736257556),(335,103366241058964),(340,77380587377131808972079252),(341,1148544913941799047),(342,1117016414794096760),(348,8449478080004202184840),(349,1416241615450584472436519970618014293609824262),(351,1067443828376248418),(352,436895897461628957),(357,119859586490514),(358,119860593524904),(359,92918800089233),(369,32038895677780574146494492),(370,508942496181755921),(374,10804756496),(377,633901772974222062692798365856),(380,138551150149807),(390,106115691282594),(391,1148524020670759074),(392,1153027619291521184),(397,9408979023552627589310),(402,46732868493333),(403,2398355981899418304541),(406,636377652720728892674422374548),(409,436895898468089885),(411,436895898468065297),(413,6198678019251238510657),(416,2069021206831414924164520474722308),(423,80273342496835),(426,125908847091925),(427,224307217989731),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(434,414377900129812485),(435,9335178533710396661980),(436,1459212463857246212),(437,1459221259950268420),(446,628946084029572756727665844356),(450,1468220762757849094),(451,1468229558850871302),(459,999917878962151559),(461,7342691439533838475398),(462,1035945575865442438),(464,1085493417432424617),(466,977390532358906022),(477,4686026999605779816518),(478,1031443076219551892),(480,1148554259388268664),(481,73753182891143742128226472),(482,68010157747885589478375558),(483,15053020595190753755202),(485,923326993851793540),(487,999908529421893767),(488,932334193106534532),(490,4685981958661636603942),(491,986377388634980484),(492,119860593524790),(493,119860593524899),(496,400193166961083209151281384770185281839110),(500,1148555359436914863),(502,42540427911500931567403969048862859426),(503,118208842694806),(509,108313439215748),(511,92368775749764),(520,1116958684795871317),(521,76471679074325783403733056),(522,9445818439365111021737),(526,9445872495206566863053),(527,9076798003793396162710),(532,1071978770998018193),(539,671089676497076253),(540,123706400735255),(548,5192923329040936284947637360558249),(552,1116985623300464725),(560,136903493329060),(567,2292182188181463838263381710028846),(569,77682819061745439835922596),(578,990910679573102740),(582,633901773527669425848832401556),(584,810742502202318997),(593,999917878962077846),(596,140202229817479),(619,106113677393974),(621,1837537925454864445),(622,52232909922324),(627,9445872513900143747292),(628,972891882010476677),(633,572024230469156911),(637,2854839792710608697070301688453991274625966242),(638,9335169517714511872120),(648,138553499295956),(650,68010194880076613185478804),(658,1139536611954204808),(659,1139536611954204834),(660,103907406004244),(677,118208842612884),(688,454899300049502253),(689,10134519862),(690,5192923331761572848961158962184408),(699,222108194734179),(702,9298172441824370770052),(707,1139547600761561152),(710,468429892825489444),(713,129757741613220),(716,138549807693961),(728,1040450274332835975),(730,468430991934283783),(733,130857387475110),(735,125906229469331),(741,1153060608197492941),(744,1026903737162039396),(746,4685909891720541642806),(747,972852295363199040),(748,15100878998),(749,807167736801559851526183862278),(754,1639371844329447468),(755,1639370194458083372),(758,1144013269855019029),(764,1080994217999302828),(765,9298280535366011625641),(766,631425591254550762235765325996),(770,4169432591651031146543),(775,13503521126143398363182),(776,8412526042313049579686),(777,8412688191693192757380),(783,9187505485982777811108),(788,1144046262788341966),(789,1080995317645164718),(790,1144046262788145326),(791,1144045712428351662),(793,34156176262752335741722694),(795,140204444229813),(801,191585055290430651598601315640892408292098160080732213),(805,628947897750357090496146882737),(806,4169459615997977010213),(825,51682885672982),(840,4058752127208773836847),(854,572024229798355023),(855,1002768005627685544232784904196),(856,1153058410180960481),(857,140204444647665),(858,1153058410315284705),(860,1121523314164293758),(861,17181909208),(864,9371513496329519775764),(865,140204713124021),(866,69825498636355),(875,73751411787511295856885908),(877,31435797989182994966487072),(878,1157557610888896647),(880,5192923331761572853445514652680354),(882,1153060608667254972),(884,9408812373322977894598),(893,38387453524891684802445374),(898,1153061708313116862),(899,123709488226454),(905,9076770979996407218326),(906,1134960438116237332),(919,141303955062848),(927,1751936540138848260),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,16980582625),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(935,1842008532686258180),(936,3984965149814021595204),(937,1013408883009814544),(939,1139514621720789020),(940,810730955048255540),(941,3350797),(942,436895897461637173),(944,810701265482457140),(945,572024227046481959),(946,77078356138423477673042082),(948,9335065933273747882177),(950,139104663568468),(951,3350807),(952,7674777876553801015432),(953,3318043),(954,92919471194133),(955,77078245480477032680243375),(957,3252517),(958,4847775701157388791428572875685954),(960,17114833145),(961,54406347792550033403420724),(962,3350823),(963,1769972931565568044),(964,14352044320389790793794),(965,1783483730447679532),(966,14499618272979467206722),(967,1819512527466643500),(968,1842030525603495980),(970,3350833),(971,454899300049461268),(972,38085074315869460290191404),(973,3350847),(974,1148557008704356545),(975,4685981958111276572727),(976,3252549),(977,3285317),(978,3318085),(981,3252551),(982,3318087),(984,77380661402831873436385442),(985,14942340130748496445506),(986,9335151512112632078505),(987,9408979015306290381007),(988,1801509128435875898),(989,1837537925454839866),(990,132506520756388),(991,3285329),(992,508960090515578897),(993,42540468506036744959083746163982237832),(995,348491518001470333473431450287600055279701),(997,77380587624842982482444384),(998,9408924950117307719842),(999,1008928926910283980),(1000,1139531666433941652),(1001,1099008066820137156),(1002,4685909891720273322016),(1003,1148557006153785506),(1004,1085491219751534728),(1005,80273342496875),(1007,13466600604851732316226),(1010,3006791),(1011,92368775725188),(1012,1026900988382969956),(1015,954843394345042004),(1016,864771401797632064),(1017,138548264091780),(1018,1143994578694602878),(1019,1080944183911415920),(1020,963850593599782998),(1021,80273342496822),(1023,17114800341),(1024,657604719426961424),(1029,292764215905853460),(1030,1153060604975915181),(1035,8486529173794392449040),(1037,8854932610720404930640),(1039,1112515014659842217),(1042,114905475432480),(1048,15369674899),(1049,1035908187637710950),(1056,572024230267854903),(1061,17181909207),(1063,118760410251335),(1065,16711983319),(1067,972870438983204997),(1069,138544169787413),(1070,1008886589873487968),(1071,118757994446983),(1072,810728206269186100),(1073,15503909011),(1075,9335178535359059173437),(1077,8523409194030259167394),(1079,127008090284242),(1081,15503909074),(1083,9445818460257040064688),(1084,9002984003701568602245),(1086,2028451434957260068077355105665030),(1087,1153061708313116847),(1089,972894629648466067),(1091,869298093988085922),(1093,1031430430090764457),(1099,77078356084364336608592032),(1106,119860459266183),(1114,9335065928322052685958),(1121,292763115253374996),(1127,1067415241073754160),(1128,138542827675701),(1135,756658069417115701),(1141,2150098844208105591415719610859524),(1148,1139543211977179296),(1154,1085493419378909320),(1156,73752887684667028473561236),(1158,1117012568181407864),(1159,139104395993308),(1160,292763116058705949),(1162,32038895686789422668619804),(1163,9335065932723052249140),(1164,1085491219751551172),(1165,77380587633871627382128813),(1166,633901773896676373164203933900),(1168,1040456870329131143),(1170,1116972980930379896),(1172,32989040254996),(1174,1031423831812767891),(1180,8523287566048020906046),(1189,11812544675),(1197,17614299425298978765985462970919084038),(1204,5192923329947298464132500059840606),(1210,4685981960860726730799),(1216,7181320242),(1218,508966138500735047),(1220,1010197459362776192571587182654),(1222,572019281391763503),(1229,463924093772251215),(1230,1080990362527146038),(1231,69825297276990),(1232,130857387319462),(1233,572024230469492798),(1234,1153061708313116883),(1235,67624126308374),(1236,1013432525396541492),(1237,51682885394454),(1238,34088551882774),(1239,9445881522748330311893),(1240,109407715909714),(1241,9408839395470833500310),(1242,140202229817554),(1243,116558367064148),(1244,16711868629),(1245,9002984002601855647877),(1246,972894631594729605),(1247,1067452075250319412),(1248,9445818463007362646223),(1249,9445872512251077689564),(1250,123709554868360),(1251,118760209039496),(1252,495453140528439366),(1253,977380083239649332),(1254,14563606612),(1255,14563606624),(1256,119309091897396),(1257,9408979022452780179644),(1258,990910679573217461),(1259,16912670852),(1260,141303955308608),(1261,311992929939422362203222278210),(1262,106114147688544),(1263,9408979022454189686972),(1264,1148557007965921461),(1265,8486475169086804394118),(1266,1139547611433017560),(1267,77077323035185857238147232),(1268,140204713124056),(1269,127004733988935),(1270,1013431976714305681),(1271,14563410004),(1272,4464621033075656753200),(1273,14563410006),(1274,972859992011702336),(1275,999917878961619079),(1276,1026875696326549525),(1277,141295700869184),(1278,119309897203776),(1279,1108012517094514854),(1280,1040450275608510614),(1281,7305658333200229924999),(1282,572017632124526614),(1283,968383332164452484),(1284,9003024536647971258573),(1285,47834460618772),(1286,869294245496037512),(1287,119309897302080),(1288,129757741392005),(1289,9445881522748867313852),(1290,1148550411634647238),(1291,999917878961684615),(1292,14563311670),(1293,572024229194113079),(1294,9408979022453115945148),(1295,8412724170455587283040),(1296,1139516821416157346),(1297,2435213424755130548228),(1298,81919253839900),(1299,135802303979668),(1300,869296994543542434),(1301,30240126828564),(1302,990910679573176468),(1303,1143997328278978686),(1304,1153054010859290784),(1305,14563409948),(1306,69826370871355),(1307,136905774579798),(1308,92368976642100),(1309,16712114228),(1310,81919253856308),(1311,1116974629257904180),(1312,9445872508951536042172),(1313,139104663273524),(1314,1143996227424780340),(1315,1080945831702069300),(1316,4686017992406457778224),(1317,262470492037476332793191841836),(1318,1153061707239112815),(1319,77078356138432821710004386),(1320,139104663568436),(1321,1098995419684708499),(1322,139104932790465),(1323,140754602696880),(1324,9076901584935490994326),(1325,1148557009375502556),(1326,1013430876867526816),(1327,1134953839704055858),(1328,633901773675207329297907171490),(1329,572019281996005438),(1330,118761014739080),(1331,972894631594852533),(1332,14563606614),(1333,1108004270019068039),(1334,1116958683990237205),(1335,810736450055700532),(1336,963858837386477632),(1337,1085473624411111560),(1338,11342733448),(1339,125909182636167),(1340,1013428677844189334),(1341,15101255815),(1342,135805055565988),(1343,69825498669118),(1344,9445872508952140095696),(1345,9335052421375286984858),(1346,572008833883758630),(1347,46733808001044),(1348,1148557008301629628),(1349,1153061707440652496),(1350,127005405552775),(1351,77379554463061318557016224),(1352,1139543212245418148),(1353,9445818439365110866080),(1354,4685909891719199383574),(1355,10134519894),(1356,9445818464102981640328),(1357,1085473624411127944),(1358,77682671352606235182931997),(1359,119989097627488584571437060),(1360,571992890495352870),(1361,73753182891143736221933650),(1362,9371954918370892693659),(1363,125909249728676),(1364,16711999701),(1365,16712122581),(1366,45633759518740),(1367,572008834085085206),(1368,76473007717346079250292900),(1369,9445881522749001547998),(1370,436900847075696657),(1371,139648111247486),(1372,9298240007366002417800),(1373,1139514621721690274),(1374,32989040255012),(1375,262473514794756239832709087236),(1376,572010484829143110),(1377,436899746759057425),(1378,9335151505515361181892),(1379,76473634987712128721838227),(1380,3837386668333064380454),(1381,34088551882790),(1382,10805313564),(1383,1121527164602957921),(1384,1135030257238843445),(1385,571992890495377446),(1386,17114521813),(1387,436895898602479645),(1388,896286151345365074),(1389,140754200477877),(1390,9445881521099734106327),(1391,130857387614374),(1392,77380144857956366622785709),(1393,1153054011731607725),(1394,1153058410315284693),(1395,7674638264415596716172),(1396,508960090515308561),(1397,114905475416096),(1398,1121526064957112516),(1399,1153027620096827559),(1400,414377898519330836),(1401,2576168110887181895000463889670188),(1402,97311141642272),(1403,1040433780048076967),(1404,67623992074260),(1405,75566940623001156505264275),(1406,436895898266763281),(1407,141303955308656),(1408,1035920834034729094),(1409,436895897662758932),(1410,91812912316438),(1411,941349636483694696),(1412,69825297104947),(1413,436900846605959197),(1414,1153060609471742048),(1415,122602056810528),(1416,75566940623001157109170323),(1417,869299194305052817),(1418,869291495843684413),(1419,34156250018197383458308128),(1420,9445881522749001547966),(1421,105007051751446),(1422,53332555767862),(1423,7083986620203070390325),(1424,30240126844950),(1425,5192928284428498160184473341567138),(1426,136905574113496),(1427,139104932913368),(1428,1031448573777313925),(1429,8117378109641878962228),(1430,9003002017000365522965),(1431,1144031964371361887),(1432,1148553160883421371),(1433,16712122612),(1434,16712106215),(1435,9445818456959041740960),(1436,436896998315434013),(1437,87970863448087),(1438,136905574113495),(1439,8892267485169968095374),(1440,2097401),(1441,77078356138428423997939765),(1442,963823652343128097),(1443,14496743569),(1444,9150125545847375175733),(1445,136900540366996),(1446,79171347292193),(1447,9445746381770938744994),(1448,4169256928723025002513),(1449,8854941611870869143605),(1450,7083986621302783344693),(1451,508942496047562769),(1452,136905708208309),(1453,810701263603138593),(1454,123615875171906914477318165),(1455,1143983580289343509),(1456,1153054011731583152),(1457,9002984003701568995476),(1458,81917643235378),(1459,118211795779765),(1460,495453140528291910),(1461,1085473625552068770),(1462,9002984002597694365765),(1463,117109263868038),(1464,636364051456599911014700556424),(1465,572024230469492830),(1466,1013428126947508360),(1467,1153058410315129045),(1468,1157565308946219104),(1469,74357239914028594649227462),(1470,1040455223679320279),(1471,391858251249393671),(1472,869298644079460514),(1473,77380144799410672119685280),(1474,495453140528439334),(1475,136905708437729),(1476,1153027620096721041),(1477,1144046262788087982),(1478,314470321470415540720478142508),(1479,92918800089121),(1480,77078356138423475055640724),(1481,9002983985007522218117),(1482,1153054011597365424),(1483,9445746396616225038496),(1484,9445872500154570481824),(1485,9445818439364976591008),(1486,9445746394417134698656),(1487,118757994446981),(1488,136905708314840),(1489,136904701681880),(1490,77078171598925695356076152),(1491,140754199248950),(1492,9445872513900143747260),(1493,633901773564567414845756317716),(1494,1085469776657326242),(1495,1108012517093875847),(1496,124807187701924),(1497,125359158239381),(1498,1153061708514320560),(1499,124806717800596),(1500,16712081633),(1501,1153054011731746992),(1502,1148548762367180966),(1503,8302021240249378193558),(1504,9408852906269715513494),(1505,8191210148874247389329),(1506,1040450275138142343),(1507,9408852906269715611798),(1508,4685981960860727042096),(1509,17614360195764928077432756408097587204),(1510,9335151509363249086587),(1511,76775939671074799969017921),(1512,77380661434357071432130722),(1513,1108012517094137991),(1514,1085491219751551112),(1515,7084198304779726364736),(1516,74961665529475159923793985),(1517,1139534415213011092),(1518,1099010815599329485),(1519,1139516821281816738),(1520,1108016365720871110),(1521,73752444949314401467441285),(1522,1157564208629153856),(1523,17181909217),(1524,72844643581776435227148424),(1525,9261364533069014925476),(1526,77380587570812985120686244),(1527,106115020202153),(1528,136905574113505),(1529,9445881516151260635312),(1530,8855473082259450224692),(1531,508942496181780497),(1532,1157564200911634496),(1533,8855464075059792781364),(1534,1080989263015518262),(1535,1135039062794510441),(1536,1080990362527146085),(1537,66498890031610684440100996),(1538,631425893449098665299034153170),(1539,4949452701291341344346171952111714),(1540,5192928280801167231442936556495010),(1541,1098981675319574661),(1542,633901773084789917900367741088),(1543,1080994217999302821),(1544,1080994217999442085),(1545,77380587620358628872519861),(1546,9445881522749001416894),(1547,77380587534779238151790760),(1548,508960088569397265),(1549,123314603042287727034376258),(1550,9261373529272213880982),(1551,837764099563724943),(1552,32946918338680239438708780),(1553,47832917008403),(1554,9445818463005819019433),(1555,26297162090371741957390355),(1556,572010485097168925),(1557,572010485097603104),(1558,626473226744648405331644784657),(1559,9445881522747390746814),(1560,9445872510600199241915),(1561,7674777876553801015436),(1562,140204712845505),(1563,887268507200036900),(1564,1182075624587606478117804563396240571059306502),(1565,4169459613797343174701),(1566,140203236540623),(1567,7969930302377627287687),(1568,77380587633871627382005948),(1569,1148536666665402575),(1570,633902378470284644474674446456),(1571,1139529467276443853),(1572,1117015317564457080),(1573,572019281996062790),(1574,981897982156210240),(1575,69822679752751),(1576,1144038015041675390),(1577,7674638256168252833925),(1578,9408979023552426025150),(1579,88255274473445787856699396),(1580,15089914069593136472110),(1581,1067415241476603984),(1582,9445881489759759892640),(1583,508960089911697440),(1584,62129588469840),(1585,1108016365720871127),(1586,122060287959175),(1587,9003002018649834405909),(1588,9482765963555997745204),(1589,972895730905170070),(1590,74961370777932934717407352),(1591,69827176046639),(1592,14905446628856175190060),(1593,9408979022453853921468),(1594,33853944744784538091667500),(1595,33853944744784538091667505),(1596,277330608654923736974124138512),(1597,1040453574210543826),(1598,3099395315889445421062),(1599,1108007568553975958),(1600,9408979023553701462238),(1601,58830852235300),(1602,1139542110049312935),(1603,1153061709319823535),(1604,9445818463005819134151),(1605,1130537662728151236),(1606,468430992672219143),(1607,31435871794158843363450912),(1608,544994935452770340),(1609,3837386691975785865248),(1610,1153060605781156002),(1611,1459212464192790532),(1612,138553432137854),(1613,486445941273698372),(1614,1513271053555212304),(1615,141294760886326),(1616,8523702366),(1617,69825297129531),(1618,9150125545847240933396),(1619,1157565308946219072),(1620,141295700803648),(1621,3431436709216217350150),(1622,1157564199972110390),(1623,16443154516),(1624,9408979015306290380975),(1625,1148554810352263394),(1626,1148550411634622679),(1627,468430992873545735),(1628,92365486563345),(1629,127008023134358),(1630,108312969494662),(1631,1026940575633997924),(1632,1040424433662099591),(1633,127008023158934),(1634,96768365985937),(1635,972895727079120967),(1636,44531004028663239178086170507977293828),(1637,468429892288651341),(1638,58830852235332),(1639,69826370846779),(1640,125908847075509),(1641,14462751783887676211216),(1642,77380661434359820882550991),(1643,9408979020801700700329),(1644,4949442797771027124376360593703044),(1645,1099005318039904293),(1646,8043748802220791185540),(1647,9408947495606859612326),(1648,8302034753244129132560),(1649,981902380337037398),(1650,9408924972110560551062),(1651,9408947493957323702462),(1652,50583642480708),(1653,1153061708313116865),(1654,127008492937429),(1655,1040450275608494216),(1656,9445872508951535780027),(1657,77078356138423477337497762),(1658,16712081601),(1659,633901773896662832675353378978),(1660,981897982156251301),(1661,9371513496329519775797),(1662,122408425186410819356295234),(1663,119688342092277903713206338),(1664,92915712581717),(1665,1004420928095387712),(1666,108307734503444),(1667,121502545199136),(1668,134153036538019),(1669,508960090515283985),(1670,74357461301979076122427542),(1671,1080983771162443888),(1672,118211795656837),(1673,972891882479747205),(1674,1108004270019068111),(1675,8412688191692588777604),(1676,9076838540037124849798),(1677,1085486270740832391),(1678,118761216065669),(1679,8412688191693260423366),(1680,1080995317645164735),(1681,633902378470248625024578281678),(1682,9371513489731107610677),(1683,7969930297429825085575),(1684,69823657410009289765077124),(1685,9335151505515360837744),(1686,105563250786368),(1687,9445602263833009995936),(1688,17614238568164229386743457245607403566),(1689,1468220762757849127),(1690,463906499438460975),(1691,463901001544548359),(1692,99517145071749),(1693,7674638256168252850309),(1694,292766964148076561),(1695,139104932053020),(1696,1148538315999994054),(1697,436896998315442229),(1698,1148554810150936802),(1699,140754200461527),(1700,633901773675207330947912835234),(1701,9408979014204631015586),(1702,136905372664001),(1703,17181909205),(1704,436900846606229533),(1705,9445746397715736682656),(1706,1153045214162182304),(1707,9445881522749001294014),(1708,1035945575395221638),(1709,140750441906352),(1710,118759403815045),(1711,76473782561672966145056988),(1712,9335065929974743072916),(1713,9445818463005818888367),(1714,119859452272786),(1715,9445818459157528420528),(1716,1139516821281767476),(1717,968366288995926148),(1718,1080989266169765993),(1719,9408979019154983493822),(1720,76473007717332334281031812),(1721,1139547611097399511),(1722,140204444623064),(1723,950348591616041092),(1724,118757994332295),(1725,14496702599),(1726,1116958685265584213),(1727,2069045968353243100729199479398406),(1728,972883084776308800),(1729,1153060608264380518),(1730,30225949706249592599789572),(1731,1080956277666685031),(1732,1080990365681393769),(1733,959370086871089300),(1734,1099008066954502308),(1735,797199263834407016),(1736,1008927827197329615),(1737,139104933036248),(1738,1139467886168547392),(1739,7121298999747663904913),(1740,1031448024491663570),(1741,508966138433806372),(1742,1099008066954502340),(1743,9445818456959444770976),(1744,9445881522749001416767),(1745,571992890495377430),(1746,851279296895164548),(1747,9003002018649834406021),(1748,9187469459386929922181),(1749,1108007568621101266),(1750,9445881516150320775343),(1751,972894630118334624),(1752,4685981937217938128913),(1753,92365487054933),(1754,77380587377098268833652800),(1755,117110136520868),(1756,123709554868372),(1757,549493036112338997),(1758,348491185653896682653205249326093979566242),(1759,8412688191692588884104),(1760,1099004218327867525),(1761,1031445275444158612),(1762,4685909891720541642781),(1763,1148557009711145135),(1764,9076838540037124710535),(1765,423386197419933718),(1766,981901280825409620),(1767,5704802357),(1768,6308945987),(1769,292763116192899092),(1771,9445818456959444811991),(1772,1013430876733325493),(1773,99515802632276),(1774,1144046262788145329),(1775,1153061708312993982),(1776,77380661308244735987212496),(1777,382841706011574301),(1779,118761216049321),(1780,1085494515534733448),(1781,382841706145816605),(1783,1335350),(1784,118760209039508),(1785,118760209023112),(1786,118758598426772),(1787,118760209195156),(1788,1153061708514320574),(1790,16980582631),(1791,119311306784854),(1792,127008962683044),(1793,9335065929974743187604),(1794,118757189025815),(1795,292768064196575261),(1796,1148557009375518910),(1797,9076798002144061571207),(1798,136905573990615),(1799,139104932790487),(1800,16712106199),(1801,16980582615),(1802,1157564206750924981),(1803,628947897750357090497287733383),(1805,9335151512112632447140),(1806,32040297616812779986280454),(1807,76471790025011701868167220),(1808,9445746396616225063119),(1809,77380144857966262831538351),(1810,633902378359595187678180262094),(1811,633902378359608698477062373582),(1812,139102651064525),(1813,972865490375475223),(1814,47834460635158),(1815,1099005318040944804),(1816,8302025743848535875744),(1817,571992890830938160),(1818,1139534415481462938),(1819,633901773896676362166604251298),(1820,1153061706366836926),(1821,16711868597),(1822,139104932995288),(1823,81917643235364),(1824,1153054009650970799),(1826,103908211408928),(1827,122602056712224),(1828,1148548762367180998),(1829,1085493418707820751),(1830,129757741613093),(1831,123709689569415),(1832,15053034108739421585474),(1833,1148550411634393254),(1834,1040450275138723976),(1835,436884902144081949),(1836,2576128490155799620174094440783916),(1837,549493036447842323),(1838,243207025671061508),(1839,88859885128367218314625030),(1840,15089819494550180372486),(1841,8781690619463803961513),(1844,117108726988936),(1845,117109331067028),(1846,87970997764241),(1847,1837537925454880826),(1848,391858251249369095),(1849,1468229559052197894),(1850,572017632325853246),(1851,572010484829167638),(1852,972859992817336353),(1853,123314344747336099095494722),(1854,454892702778163205),(1856,105007723020320),(1857,1121513419298078901),(1859,959366238378991749),(1860,11812544676),(1861,9408979023553500029150),(1862,117112082702469),(1864,633901773896676370955582980116),(1865,1098994319703179412),(1866,1148522920823586978),(1867,139104932995285),(1868,16980582641),(1869,572010484829143062),(1870,9445872508950931742893),(1871,125908511531156),(1872,9445818456959444811989),(1873,77380587633869975966884002),(1874,4169432590551519699012),(1875,9408839397120100843670),(1876,1148540514217754688),(1877,47832447107091),(1879,19949194611137382822494212),(1880,972895729160028307),(1881,123709353894021),(1882,110016382124033657992216644),(1883,14905541226988472623148),(1887,123155436830816),(1889,508963937866604583),(1890,11812544678),(1892,10256777048639016419346),(1893,999917878961823879),(1894,999917878961578119),(1895,153825244228829027910474014717492913881124),(1896,69826371084375),(1897,572017629976780822),(1898,30830486412040401280090116),(1900,633901773896676373163666931885),(1901,53332622811168),(1902,1121530462130192438),(1903,136903760986196),(1904,4169432590550311739440),(1905,1121528263174127700),(1906,83019436843090),(1907,30830043577577798159613956),(1908,1035953266741813302),(1909,12876304794493026664514),(1910,262463237744553761983627837444),(1911,1747451633954234372),(1912,5192923329947593612037680822288544),(1913,152464114477142015958780054190553332850734),(1914,38387564232378275183771710),(1915,32038674285319895036256262),(1916,572017631654699070),(1917,972870438983221383),(1918,1008926177124515936),(1919,1153060609002946765),(1921,9445872508951536083120),(1922,96768366002309),(1924,247607957346947703477347958790),(1925,4686022496006420889679),(1926,105565801316527),(1927,1040455773166313607),(1929,119687567288493311217205314),(1930,120960574849172),(1931,14765695109),(1933,15100723345),(1934,9482711930261711757448),(1935,1035947774888738918),(1938,1013427026294808736),(1942,118211460251793),(1943,262474119257666047147430658054),(1944,864790090206412821),(1945,118757994422408),(1947,2028404388097684947838993942331398),(1949,423386199232012307),(1950,121502545084448),(1951,1035945575865442455),(1953,1031432078955454612),(1954,981897982156111924),(1955,9408978994411810865312),(1956,9408978994412549120052),(1959,122060287959238),(1961,135802303979684),(1963,1153061708514443439),(1964,1148557006153785372),(1965,69218124462923470450475144),(1970,1013402835629539351),(1973,14905446628856040955950),(1974,118760544960681),(1975,123708347285673),(1976,132506252263593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x375632c844b1139 0x9ae1358b4f1139 0x386a4eec9dd0699 0x9ac4ee4b4f8d26) (w 0x9ae42680050c86 0x18644148ad71ba9 0x9ac1748bdf16d6 0x192a135c457109a)) (q (w 0x1b8c1a4866b0cde 0x156c17d86bd02be 0x103c2038ef90de6 0x13d42778f2f080a) (w 0xdfc0248d7f09da 0x115c28f8ac10ce6 0x140c37146438dd6 0x2e646aa82cd0d92))) (q (q (w 0x35b4349889d099e 0x9ac002864302de 0x1652321cd950826 0xa6e50583610536) (w 0x190c169882901be 0x9ac6b686930af2 0x3252135c4131b2a 0x9ac321c08114ea)) (q (w 0x29d451481da84d7 0x33c433e8dbc8c97 0x36f62f486931752 0x22b2135c26b1b05) (w 0x37964268dd597a2 0x8c00c83591ae1 0x30546ab84e1003e 0x284c1fe884d1a96)))) (q (q (q (w 0x15e445686a513a6 0x37b66f28d6d0d26 0x2f7c6b7c6231add 0x35b4456884d1a96) (w 0x25526f2cded1bca 0x29d26f6c95d0b92 0x188c2dc4dfb8102 0xa3c3218de49c33)) (q (w 0x104c6ca826b1b06 0x13b40c089dc84d7 0x7c460b815f16d6 0x213444786971de2) (w 0x2776135884d1b7a 0x5bc2bc81a91a5d 0x1a4c4478d091ada 0x104c6ca89dd1ada))) (q (q (w 0x6a61358d6904d6 0x8145148af703a9 0x9ae2bc888b0346 0x6a66c186430351) (w 0x35b4456816f112d 0x379434b8d091baa 0x190c4508de505de 0x6a62098d950352)) (q (w 0x3252445c8811929 0x1240d7489790ea 0x19cc2ab80bb01ba 0x147c22b84771582) (w 0x227441481af89ee 0x1438888ad0e52 0x69471749dd8352 0x2d4c4ae4c1786ee))))) (q (q (q (q (w 0xaea697c45716a7 0x35fc07c80fb0eea 0x9f47388ac10ce6 0x20ea15dc51f08ae) (w 0x34bc2e489551672 0xaee0b782ba8eeb 0x21f414a8137184d 0x9f422b80df08ee)) (q (w 0x4dc15d8838826f 0x1ca422b827d1ce2 0x350c46b42bb8af6 0x1c9c3ba87290576) (w 0x2ad440242bb8e52 0x22ec27b8f5b04de 0x22ec040851f1056 0x1ca439382bb17f6))) (q (q (w 0x2fe467d88ca8577 0xaee38884570576 0x3a43fb85c90fd1 0xdf660582a306fa) (w 0xdf41438af70c95 0x1a5c1358081141a 0x104c00284710576 0x37ec0d487110e4e)) (q (w 0x20f2135cd9513ba 0x259415c88bf1672 0x37ec60089570102 0xba457b8ec48577) (w 0xaec13582f1067a 0x1c9c2098d9513ba 0x228a0d4c1a90e52 0x9ae0d4887b192a)))) (q (q (q (w 0x25644c5851f1941 0x6a413587290e22 0x1ca45a4895e8353 0x22a44b68527118e) (w 0x1c9c4c78d7d0b86 0x6a42c388851b6a 0x229c6de889e84d7 0x34ba15dc643109a)) (q (w 0x149c46287270e52 0x1c9c453888112d6 0x1842e385c50576 0x194a15dc1a904d6) (w 0x17a41bec64b047a 0x20ec514808117be 0xba44148843104e 0x227c781889c8827))) (q (q (w 0x1dd65b58b39192a 0xba43ba8c95114d 0x1fa66fd884c8eeb 0x171c15d84130eea) (w 0x6a413580610b8a 0x2f7c514837c8827 0x223c46289bf0102 0xbbc174841310a2)) (q (w 0x1842e285c70576 0x25721bec1a904d6 0x1ca442188c515ae 0x1842e3837d0e4e) (w 0x115c15d82ef04d6 0x19f455141a98352 0x17a45208ba909da 0xc3c6b7426b8d26)))))) (q (q (q (q (q (w 0x25215dcbdf05e2 0x17144504095861a 0x28ac2c08a0a86fb 0x171c4b2441380c2) (w 0x33c45b5458192d6 0x18e03180a68eeb 0x2cda053c1a91e61 0x21ee4788a0f02e2)) (q (w 0x23cc053c0a70825 0x23f4458845704d6 0x176a4dfc1a90b0e 0x1ebc28f875500c6) (w 0x2d7404f87430e8a 0x115c5bf80e101b2 0x282c66d8a2a80c7 0x4dc69680630eab))) (q (q (w 0x23d43498b7f182e 0x23ec2e485c711e6 0x23dc4748457137e 0x23f403088931162) (w 0x6a446681a90b0e 0x23f405388b0937f 0x6a446681a90b0e 0x115c58f887a814f)) (q (w 0x21ee0d488931162 0x34b409b80630529 0x23a422b827d16fe 0x305c466889311ee) (w 0x21ec47d85c711ea 0x23f403088931162 0x1a4c4df82d30b0e 0x18e0d480a711e6)))) (q (q (q (w 0x1a940fa8af71c31 0x27761b78ac4937f 0xa2c344846d189a 0x81461e89bf141f) (w 0x1a942bc8c170fe2 0x23cc47a86930556 0x21ec47d85c90b8e 0x224c03189010d8e)) (q (w 0x6a447e806110b2 0x2ecc1d740638b0e 0x2a342dd864914c2 0x3a43f883930382) (w 0x2046f486d701de 0x1926449869710b2 0x196a43bc43d10ed 0x21dc62684450bde))) (q (q (w 0x216436486cb175a 0x23d42bd864890ef 0x23f403080630b8a 0x23c2324c1a90b0e) (w 0x186412d8bbb035e 0x23a43248abb0eae 0x23d4449806310b2 0x161c47e80610b8a)) (q (w 0x3aa40a146198352 0x21dc75186191202 0x21642e2889311ea 0x161c0d488fd00c2) (w 0xea45f4461980c6 0x96c329865b190a 0x19f45d48abb05d6 0x224c0d18a910b22))))) (q (q (q (q (w 0x216430c88f30bd2 0xea603186970352 0x164644988590a4d 0x186647d85c911e6) (w 0x23f403080630752 0xd02031c5870352 0x2d5445843a981f2 0x19260d4806317ca)) (q (w 0x38406c83a9013d 0x1534466827d0eaa 0x23d447486eb0e76 0x18447d88930b8e) (w 0x283c3f8409f91fa 0x1a941558c3d137e 0x81404f89010d8e 0x224c47a8579182e))) (q (q (w 0x1a4c32488fb0b8e 0x216445880a711e6 0x161c0d488fd00c2 0x1b743f8409f80c6) (w 0x37a436b80ef01d2 0x23d444988590102 0x23f403088f30b8a 0x29c0d78756814f)) (q (w 0x18447488f30b8a 0x27c34b858711fa 0x18c3188ca917ca 0x6a404f85910352) (w 0x23f4030809f0c32 0x7d2031c5870352 0x10f47a2409f862e 0x6a60d989ea814f)))) (q (q (q (w 0x16ea0d7c3171d29 0x57c74043a98366 0x16463158b188b0f 0x11e230cc74b1ed5) (w 0x661c84770002 0x39e2315c79f1141 0xcec031464981f2 0x150478f46dd913a)) (q (w 0x21ee1fa891c90ef 0xbd22c8cd570b21 0x21ec36f4a0f858e 0x28a65d2856a90f7) (w 0x165255ac1670661 0x1dc1bb811f007a 0xee01d83fa958b 0x3a9a1fdc4b516f9))) (q (q (w 0x1aa46314b1f8a7a 0x2d561f28caa9693 0x27da5bec70f19a9 0x5ec4f649f7897a) (w 0x1a3634686b493db 0x370235ac18f1a55 0x1c947814ba58d36 0x2fe62a38cf29777)) (q (w 0x2f22605c0051d5d 0xd446c24bc98b8e 0x318e3548d0c9873 0x3b52511c0051445) (w 0xa146134c8586a6 0xf1600d83c4984f 0x60a2fdc7470bf5 0x133c59b418380f2))))))) (q (q (q (q (q (q (w 0x2f4638d8bd0966f 0x2afa36bcd090dad 0x14d4435435186a2 0x2afe1a98f2e90d7) (w 0x7aa050c01b0141 0x173423741eb82de 0x2b260da8ac888df 0x333a003c00702ad)) (q (w 0xd4c4c44157860e 0x26266508af2860f 0xd02579cc831d9d 0x1c840c34341800a) (w 0x1ad634986b4830f 0x1ed2613c45f184d 0x12e443547b58d26 0x2861e980a090d7))) (q (q (w 0x22b2183cca1060d 0x32c471b4cab8f02 0xc5c67b4cb1982a 0x1b1c438831919ab) (w 0x2c8e29d8b2299b7 0x33c64ab8dc51079 0x33ce29785030acd 0x227267dc1711aa9)) (q (w 0x2d1c401433b8676 0x227473b8c1901f2 0x3a644538b410e42 0x18c26988910606) (w 0x105c2db4b479956 0x258c56b8d3e9957 0x115c3c088cb0e8e 0x235c2ea80629a13)))) (q (q (q (w 0x15343908ba68bab 0x34363b08558974f 0x17566848ba70ba9 0x1c7c1768c191085) (w 0x371407c8b410402 0x80603183031cee 0xe745d3cd7b08a5 0xed457684170bea)) (q (w 0x11e44aa83610762 0x25740408d010b86 0x1adc390867712ae 0x273c5928e3d0d76) (w 0x1a2c22b848f0402 0x8065a38d090baa 0x236447085c304b1 0x37ec26985271dba))) (q (q (w 0x804345828f1d32 0x1d0469f45d5968e 0x115c361874712c6 0x68c5a746c38402) (w 0x3a646e2884295db 0x298c6784d0180c6 0x340428f854d1bfa 0x170c4aa4d0180c6)) (q (w 0x255c4ae82590a4e 0x38f435d872110da 0xc0c68089cf164a 0x80414785d50d86) (w 0x8065a380630d16 0x33cc179cd5505e5 0x140c2b245d582e2 0x5c417946c38d92))))) (q (q (q (q (w 0x2d1e1fb86de85e7 0x186c5da87cd0e09 0x18c40588448f9b 0x340610088e3118e) (w 0x13b41b08c8b0dcd 0x342610088a89917 0x181e30386011909 0x2f623f2c7e50c1d)) (q (w 0x34040318d09055a 0x625ecc201132e 0x3822642c4430876 0x1c343638c8719aa) (w 0x31066208a12990f 0x10a62a486210851 0x2c364af870f1619 0x2c32168c13105a1))) (q (q (w 0x8045ec8457194a 0x28a60968a288403 0x28a427e85371aa5 0x13f64af870f0f96) (w 0x112c2f48c890739 0x79c40147cb97aa 0x229c73b8c1901f2 0x34c45688910606)) (q (w 0x22740318e9909a6 0x7c2514c8a90402 0x28a2586c69705d6 0xc643bb4a298f02) (w 0x138438247778a92 0x3a8c329850f046a 0x2aec30e84e70bd2 0x2f6638686c71752)))) (q (q (q (w 0x28a63a38a291151 0x322645f80df1079 0x22a2652c2350e09 0xe2c2144a299452) (w 0x1c2c2f682008853 0x39dc5664d019682 0x3e45a580df1a02 0x34c51480810246)) (q (w 0x232a680c4d30402 0x3e468088bb1d36 0x134c040870b0246 0x80406984571682) (w 0xd62680c7471452 0x24b4292837700de 0x3cfc68b492d9e86 0x48c30f81a10c26))) (q (q (w 0x134c6fe80810a4e 0x11c4247868b031a 0x340410080d31452 0x80453688c68c3f) (w 0x1c343e34a6d8c3e 0x29b430f863112be 0x257c0318bcf1452 0x37144cb47c78c3e)) (q (w 0x1b5e55d86d6979f 0x1b1c2ac851707d2 0x21140b284f7179e 0x24b44b685c312f2) (w 0x29b434b87c7131e 0x18c442820101a6 0x187c4af8a2908a2 0x187c5368a29055a)))))) (q (q (q (q (q (w 0xab61be889e8403 0x115c5058c8b08ed 0x2f41908af886fb 0x103c2ad86f30df2) (w 0x125c5608049080e 0x2afa1f4c4570a3e 0x1246bf84f509de 0x2b041f48457092e)) (q (w 0xb32203c4570a3e 0x6a437c44518a5a 0x187e28f8ac1150a 0x22eac4cf0ba9) (w 0x3b443798661017a 0xfa433980490b3a 0x18422b851f1582 0x2aec30e86508003))) (q (q (w 0x1c345ec8ba90896 0x101a2cec5e90d8e 0xa6a203c51f1942 0xd4214dc0df05ba) (w 0xac20483df0a32 0x11d423b855d1616 0x115c41484f702ca 0x228c6b6857b00c6)) (q (w 0x22743878b228f8f 0x140c297856a910b 0x133c0b882f3125b 0x13b436a8aa29453) (w 0x10ec7184a6d8d26 0x14bc1728ce09547 0x29b44538aa3059a 0x5c426788291452)))) (q (q (q (w 0x2ec0b28c0a85cb 0x11dc6bf85590056 0x19bc71b84ed08ea 0x1247298e490472) (w 0x125c24a835306fe 0x166c426806308ae 0x50c28b86151c12 0x18415686c70e1a)) (q (w 0x2df422843538402 0x1a9477f8353113a 0x1b1c38686150286 0xd4e1008061055a) (w 0x20a2228c3030c3d 0x18c448827d1bc6 0x1c9422585d494db 0xd4e1a988ad0dba))) (q (q (w 0x2ec02483df1871 0x145c24b84950aae 0x11d4015836101c6 0x22b452d84ed08ee) (w 0xd4c2bd8457113a 0x1b7618188908bab 0xcee031833b0ba9 0x140c285861b0599)) (q (w 0x22b42258a5b0ca2 0xcec1a987250bd2 0x363410983c28bab 0xb240ac42138af2) (w 0x7d421282fb02be 0x18bc21383290662 0x1944123820d046e 0x2134109844b1776))))) (q (q (q (q (w 0x1bac39285e90d26 0x358c5dd415985a6 0x9ac0ac8abb0896 0x17a419d87250baa) (w 0x2134031845706a6 0x84e536888e82b3 0x373c22b8451080d 0xcee1c9835a8653)) (q (w 0x80403081590f8d 0x22b4352888506a7 0x1a4c6c388a1109a 0x80403081591ada) (w 0xc0c17242138426 0x84c1a9889d1122 0x1a4c450857913ba 0x115c0ac8d6d1b0e))) (q (q (w 0x566100806100c6 0x232c47385ed0825 0x2b844df421392e2 0xc5c7248541175a) (w 0x1c3470486150286 0x62c2dc42e58d8e 0x84c30a86a505ca 0x2fca1a9c1590402)) (q (w 0xc5c5d681f50be2 0x84c3868e091b8e 0x63c33b81590402 0x17144be421386a6) (w 0x171445f435392e2 0x322420943c3917a 0xf0c203c5c511b6 0x255a2eac20100c2)))) (q (q (q (w 0x101c03045ed943e 0x4dc41d44078402 0x115c20388d916fe 0x18410983c31b9e) (w 0x5c459b41378402 0x11d4728858a8427 0xa441e3865d06c6 0x3b4437c8ef90dea)) (q (w 0x3b9c627822b1c66 0x2dfc61180e11cc2 0x235c1818ad30826 0x166c22b832912b2) (w 0x114445d4407800a 0x114446c458b915e 0x115c2c5840712aa 0x101e1008063026e))) (q (q (w 0x1f1e392821302b1 0x17562ea8407880e 0x4560859f15a5 0x115c4b2896712aa) (w 0xf0c2ea8dcf00c2 0x18c09b8061080e 0x36ea000c7c70402 0x11d4149835709b6)) (q (w 0x282c473827d16ba 0x4de2cd84571256 0x2b0424b80491445 0x38441c851f08a2) (w 0x4dc505829b01b2 0x6442bd806308ae 0x17a42c783611b1a 0x18c435a82e50d26)))))))) (q (q (q (q (q (q (q (w 0x232a09bc1590af2 0x115c17281370b16 0x15e431886b500c6 0x270209bc00102b2) (w 0x140c2858cf90896 0x163c09b87250892 0x18c18e85791b1a 0x42f4869302b2)) (q (w 0x266c5ae8e7a826f 0x296c4c5897d11ce 0x115c505847509da 0xb9600281370002) (w 0xa4c06c80e10c31 0x9f45158b7f1a6a 0x115c4c5897d11ce 0x2af44164407800a))) (q (q (w 0x101c3868a1305a6 0xb941b08a910322 0x42f486931672 0x20e2172c063026e) (w 0x235c203c27d1bc6 0x196a172c06305ca 0x136e198824715d6 0x13b4169882b02ca)) (q (w 0x2cac45d870d1426 0x15ec03182e51196 0x18c400085e90d26 0x11dc4ad847885cb) (w 0x328424b8049017a 0x115c28f8ac107d2 0x2a4205ec0630af6 0xb4c1b082990322)))) (q (q (q (w 0x1a4c22b837d08f2 0x8ac773437d8bd2 0xc0c56986f90b3e 0x2b0405e8aaf0092) (w 0x373c03084570a3e 0x3cda05ec20100c6 0x9f45bf81b50c32 0x256446b830315a6)) (q (w 0x36407080bd12ae 0x15ec22b8dcf06fa 0x18c17281370002 0xb943c188ba817b) (w 0x239a05ec0bd00c6 0x3a42172c0631a4a 0x1c942f486930d8e 0x20445287ca87d3))) (q (q (w 0xfa406f8a331ee2 0xb9452d85030a16 0x40ac8457091e 0x2f4392854d026e) (w 0x9f45bf8f36826f 0xb4c41682e58606 0xdf406f80d904d6 0x18c22b81371b9e)) (q (w 0x2f439280010af6 0x245c2108f70826f 0x4dc22586510892 0x42f480bd0e4a) (w 0x60ac8063063a 0x2f622b86c112c5 0x1254276837f09f5 0x1a5c0ac845708ee))))) (q (q (q (q (w 0x145c3528e090002 0x4de363870d0286 0x9ae0c5818f0b71 0x2f430a86a5026e) (w 0x2046f486d6817b 0x5640008697111a 0x1b5a05ec0bd01a6 0x321c00041378d2e)) (q (w 0x2f430a86a504d6 0x13b427b8208817b 0x205c03d87c28413 0x15742ab81670a2e) (w 0x96c30e86590856 0x11dc069818d026e 0xd4c38685ed0412 0x18c0308457017a))) (q (q (w 0x434b81590402 0x115c228882c817b 0x3c7453042099b8a 0x3a442e8a8d0726) (w 0x37a455d813701de 0xd8423b84ed0102 0x115c104886d1416 0x2f4000869702b2)) (q (w 0x2046f4420980c6 0x5640c6826b826e 0x82406980010d2e 0x33c42e2883a8413) (w 0x1842f680631b8a 0x1ed410480bd0402 0x7d2000c00102b2 0x2f634b8abb1862)))) (q (q (q (w 0x82643885c510e9 0x63c44686151779 0x1c94109437d8316 0x63e380008427) (w 0x7c011801906bd 0x1126600858087d3 0x115c2098b7f0185 0x104e2e488428187)) (q (w 0x115c23b84f71076 0x11e610080610002 0x213a27dc0f90bb1 0x16065058e2d06c2) (w 0x11e46f684cf09f6 0x80400080610102 0x1724438447982b2 0x17245a9459f9102))) (q (q (w 0x40308bfb08ae 0x27e423c45d58402 0x40308bfb0baa 0x2b347b245d58402) (w 0x17541a0c54d0682 0x3640708bfd04fa 0x166c0ac8bfb01be 0x80403080010892)) (q (w 0x2e3a2eac47901a6 0xb4c716833101f2 0x398c4d0837f0546 0x6fc0ed8247046e) (w 0x1a5c09b81e503da 0x11e4069859f0baa 0x18403184490102 0x7b600081590402)))))) (q (q (q (q (q (w 0x11e646285c7117d 0x17564ab85c712b9 0x1a241ec846d0ff5 0x1b1c3528c3d0556) (w 0xa5c13d832911ce 0x6442cd80631456 0x17d40ac8e2f034a 0x15e450583610b1e)) (q (w 0x13dc41581ed0d26 0x2bea30cc45708ee 0xaac1ec87fb08da 0x1b1c3528c3d137e) (w 0xca460b89dd11ce 0x166c349806310aa 0x7b40ac8579040a 0x77c16a8f088653))) (q (q (w 0x13bc1b58ce883bf 0x77c236c7bb0772 0x2d743d383571b76 0xca4228827d16fe) (w 0x15ec22b80d901c2 0x166c031800503da 0x2c4401143298c32 0x30f415588610516)) (q (w 0x1a944df8c1713ba 0x21442c588cb0d8e 0x814031869308ae 0xa2e0f681590af2) (w 0xa2c14d83291071 0x18c0f686930af2 0x1eec2b98dba8517 0x30e40c883b90b2a)))) (q (q (q (w 0x11d4172829306c2 0x266c69a8e7b1ed6 0x15ec13e81df08ae 0x30c06c80e10e96) (w 0xc0c28f83e08557 0xaac1ab8dbb08da 0x77c3a187a70efe 0x30c06c80e116ba)) (q (w 0x9f44c08b7f0af6 0x11e44ce85d508ae 0x18c03080050516 0x7b434980010402) (w 0x1240a08eb68187 0x148c33984951612 0x2874473819b077e 0xa6414b82d305b6))) (q (q (w 0x13b41f28e2f0322 0x11dc1b088e111ba 0x422b8a0b0eaa 0x166c00280c30a9a) (w 0x7b42bc86930536 0x9f41a0414180c6 0x5642cd80c3105a 0x7b42bc86930536)) (q (w 0x38406c80d300c6 0x5c41e241418282 0x3e422688610046 0x16041da83930716) (w 0xd8426780811ede 0x1d620cdcc171416 0x34c0b8817f020e 0x50460b89dd0336))))) (q (q (q (q (w 0x7b434981590af2 0x1e9463841418186 0xb6c1f28c2306d6 0x24a423b887d005a) (w 0x26045bf8a0b1456 0x368a0cdc45704fa 0x171c42141df81f2 0x36407083410517)) (q (w 0x9f46f1819b01a6 0x1840a08479133a 0x7b42bd800102b2 0x80403180050186) (w 0x18e6fd85268003 0x600081ed02b2 0x65c47540c39132 0x12520a0c7970532))) (q (q (w 0x1eb43d98e7309b2 0x66e20e89a882b3 0x35820f6c6c90dbd 0x2a9c2608d71007a) (w 0xb3214dc57906e6 0x274a155c5050a1a 0x97453042e58576 0x246c4d743298692)) (q (w 0x156a1a0c6950d8e 0x147c1e383578faa 0x32a427884f90e9e 0xefe421891f12fe) (w 0x155c2ed845d1835 0x1c943868962878b 0x114618284f287c3 0x11b6281850b1b99)))) (q (q (q (w 0x136633283690b11 0x26c0ad84190169 0xd1c6a4834c8a47 0x1414286890c8b03) (w 0x8d611a81f48b17 0x28a2eac2dd1059 0x341a2edc5050a1a 0x93c75b46198a3e)) (q (w 0x1b0616e88488ccb 0x1b5e2bc81a51651 0x5023aac5091069 0xb7c3c747599ed6) (w 0x1994198478385ae 0xb843c746658656 0x19fc6af479785b2 0x32c23d3c5ef188e))) (q (q (w 0x1b1c352870f0a76 0x19e0338a028a77 0x28123dac27f0529 0xc546ab41a98352) (w 0xa640fc83308f8f 0x267c30f47cb85b6 0x12c24d461f8a3e 0x1702427c0fd056a)) (q (w 0x13046e1487d8836 0x7c0118358910b 0xde61bd837907b6 0x39121bdc37506b1) (w 0x14347a248a585f6 0x92c77348eb8a0a 0x368c7198ad301fa 0x24ae22e84969237))))))) (q (q (q (q (q (q (w 0x3940998c4f0375 0x1cfc3a1875f0efe 0x4ce5698303000a 0x1439f875f01c9) (w 0x6ee22f8f3a81cb 0x39472e845f092d 0x6cc4f58ac08ebf 0x147c550899f0df2)) (q (w 0x1984228495b8606 0x2596128880288a3 0x21724c0c0d50e95 0x924cdc0eb01e2) (w 0x2ba4dfc7fb1016 0x202c47049c1812e 0x1b44e249eb9086 0x34c07580f1137e))) (q (q (w 0x27e62628db9098a 0x1da4169851712d1 0x1fc4494817d0e52 0x16024b4c7fb0fea) (w 0x24a416988930e52 0x74092806b1122 0x142434a896902e2 0x3ac06989f9098a)) (q (w 0x4b41bc458181e2 0xd43f88729091a 0x119c6b08509023e 0x1b42628e0308ca) (w 0x16040b884c5023e 0x25940a4403593f2 0x4946bd806b100a 0x451288c5098a)))) (q (q (q (w 0xc0c07580f110c2 0x5260b888cb115e 0x1ca43b4819b0ae1 0x14240a488b114de) (w 0x13146dc8035098a 0x3c408389be806b 0x1fd20a4c0d301d6 0x16da0cdc7fb1b46)) (q (w 0xfc40cd80190836 0x126428b837f0ad2 0x3e42848171092e 0x1a0c22a86791ac2) (w 0x524701846508ce 0x106c00f4149898a 0x41c0a4419b87e2 0x14a41a34149806a))) (q (q (w 0x1ca43b4827d02a2 0x44408387f10ff6 0x142406980eb01e2 0x6cc43e4151898a) (w 0xfc413e82b50032 0x1da42b488cd1a5a 0x125c24c851706fe 0x3584284817101f2)) (q (w 0x119434184550cf2 0x5240a884c51c06 0x3c5c4304149806a 0x5242848103020e) (w 0xb7441c4035806a 0x34c0a8c9290293 0x24a406d891a8a53 0x16066d180fb05ba))))) (q (q (q (q (w 0x2574002859b1072 0x3bec44e476992c6 0x5bc4cd810713de 0x246e00089ee90fb) (w 0x246c000887d1be1 0x217442b889c92d3 0x5bc48d89690206 0x215e00088f110fa)) (q (w 0x21f442b80831139 0x235c3b488f102de 0xd600080351176 0x5c439285091461) (w 0x4ca42bc0350ed3 0x9f449482930052 0x308c07e81490267 0x166c00083031b46))) (q (q (w 0x17c404a485d91ae 0x25637186e50d96 0x21f606a80db0e95 0x2f944788c951139) (w 0x215c4b1886d10ba 0x1da445d485d806a 0x20d201ac03510ba 0x3f4099885d85ba)) (q (w 0x25041818c231b46 0x22dc46980010b36 0x1e5a099c001006a 0x219408d491b90fa) (w 0x4cc47688990002 0xd600080351262 0xd2c1a6823917bd 0x4ce07584868237)))) (q (q (q (w 0x17a41b987d30779 0x36c73e47d38d2a 0x1414232848292d3 0x3ac3fb49f98d2a) (w 0x1e6617087989407 0x15044e98a4f0e09 0x9b434a82cd0556 0x325450fc3151bf2)) (q (w 0x34c4944a238fd2 0x1b8c09882f49467 0x19e428284eb0682 0x1a546fc8703189a) (w 0x293e363826d1d52 0x284c106843d0cad 0x7d462685f10c36 0x293c71b83170a0a))) (q (q (w 0x288c42c8ea91eae 0x9b4363828f0d2a 0x29860408a9a8caf 0x125c14a845518cd) (w 0x223464a4a6d9356 0x9c44a58c9494df 0x54c552815a9297 0x3d5a291c0990a46)) (q (w 0x21447a281f50a82 0x37e417782f105d2 0x335c50f4a9b862a 0x274c2828f4507b6) (w 0x1a541368df91536 0x6741504a9b862a 0x1054370830d0d02 0x303220ac2ef04e2)))))) (q (q (q (q (q (w 0xc5c6fc46e182de 0x2a9667b8c4d1547 0x14e178830f00a5 0x38da2eac5d51199) (w 0x139a55fc6c70632 0xfe42424ae18d92 0x1b1c34a89af123a 0x2be633f848295d7)) (q (w 0x1a5424580d31755 0x165c248848a95f7 0x2c462a48f568923 0x3bf42ba8465180d) (w 0x2afc7048df912ae 0x9b443686950a52 0x2fa2591c9af0bba 0x38dc16381b10472))) (q (q (w 0x17b470480811e2e 0x1b1c371834110da 0x22ec46b8b230d2a 0x29211cc8f112aa) (w 0x296318823901e6 0x2eb40fa85f10ca5 0x21b45888df9062e 0x141477e89630c36)) (q (w 0x2964b1826d014a 0x8e6282850d1df9 0x207a18bc4c9188d 0x3cc575465385de) (w 0x120a40fc509098a 0x10741ed801f06b2 0x1b0c33f80f101d6 0x5f42b2848d0ae2)))) (q (q (q (w 0x15962848695098a 0x4b6262817d0259 0x18940e183990b81 0x16d406a8c7c8387) (w 0x15d42c280011252 0x21ec2628a8a8733 0x170628486950d8e 0x1592312c43b0acd)) (q (w 0x2d92361c509025a 0x1a54371848705a6 0x2ca62208e209647 0x164259bc3db06b9) (w 0x28741a08a0f1e1a 0x15ba59cc5090d2a 0x1eda220c4410a72 0x3a7405e47b78a6e))) (q (q (w 0x2d4e12f8bde817b 0x27e6fc8b11013d 0x3c7a43bc54910ed 0x3d5c2828cf71546) (w 0x21d445f88770eca 0x1d92551c26d0d8e 0x32fc2828b5d8a82 0x1e0a5b2ccdb1bf2)) (q (w 0x13e42ae4b7d843e 0x2eae3c18330971f 0x224c4268a1f1159 0x47c2338d76943f) (w 0x34c07c8bbd890e 0x254169892914da 0x5bc26486951e2e 0x9d403e8770812b))))) (q (q (q (q (w 0x1dc621e81631006 0x25427682ab0ab2 0x147c426882902de 0x287c449888f1122) (w 0x25642688930dc2 0x278442c8ea90ec9 0x3d5c55246e184da 0x1b1c37085051d52)) (q (w 0xa3c54d885904da 0x132478b8bbc8dc3 0x41c08183588ecb 0x3c5c2648765090a) (w 0x25604a889c9537 0x2c8c6fc84650599 0x9b43638695157e 0xbec72b4aa5909a))) (q (q (w 0x20a46fc82dd177b 0x13245524bcf8556 0x224413e88ad179e 0x2c4466a4aa5812a) (w 0x2d72588c6c71bf2 0x9b458882cd0556 0x2a9442688ad111e 0x103c3f28386954b)) (q (w 0xac456085a70456 0x3f44cf86f91612 0xe1e28f8a950606 0x20a2207c6311122) (w 0x2a562ac87e582ca 0x25604a840f1549 0x2272552c1651075 0xdcc2484095812a)))) (q (q (q (w 0x19f433f82f105de 0x17a434a84e71482 0x15640af87708923 0x147c24884ed0556) (w 0x2544498829143e 0x2cc10c802e8923 0x1dc616481528433 0x139c33f837315f5)) (q (w 0x2fb414e848a943f 0x17a444783730d2a 0x287c52084e70cfe 0x5947408df889cf) (w 0xb4c45682ab1052 0x284c4564a1f89ce 0x287e2f48695143e 0x13b450f851f1529))) (q (q (w 0x2c442ed44e789ce 0x594424882b104e 0x2542738490943f 0xe644484095913a) (w 0x223c17288291142 0x227c4268893115a 0x17746b682d30d2a 0xe6610d85f907ba)) (q (w 0x58c401826915cd 0x224c1748bdf1052 0x2ca248c15f109a 0x200c134809902e6) (w 0x224c57482e917be 0xfd428f884d114e 0xe6410d85f90802 0x17e41fa84010922))))))))) (q (q (q (q (q (q (q (q (w 0xc5c16640b38436 0x2cc36f867f0d92 0xbbc44940b38d2a 0xba059c0950166) (w 0x10ac134809d02f2 0xf24574855b1006 0x10fc0174399909a 0x58c4018269013a)) (q (w 0x2f7c414839902be 0x2134453889305e2 0x1b2c456851f0792 0x1a541e4891d0d8e) (w 0x377a059c0950166 0xba1ccc3130c4e 0x10ac4018269013a 0x15642ab815f02c6))) (q (q (w 0xbc45ef8399165e 0x224c155882905d2 0x1434276848f109a 0x3172059c0b3013b) (w 0x5cc619426982be 0x157421584351006 0x17e4108821d04d2 0x274c1fe84ed0556)) (q (w 0x84645386951426 0x2ba210ec1790651 0x1a5410e88031972 0x1bdc17d88a7109a) (w 0x22b434a86e30d7a 0x8762478211165e 0x20a40b18b891005 0x2cbc10e84ed0ab2)))) (q (q (q (w 0x123c42688930422 0xeb2059c0950166 0x132403e84551362 0x31c44484211862e) (w 0x24741ee821d8f66 0x10b4278821c8653 0x228c4538829049e 0x15642ad8edb112a)) (q (w 0x2cc16983310656 0x1b1c194421d812a 0x228c45388ad049e 0x87428e8519112a) (w 0x2cc34a83310656 0x2cc3f282d3012a 0x292c17e8890843b 0x228c453824f085e))) (q (q (w 0x1464194c223112a 0xcac2ac855d0a3a 0x13b43f282d30662 0x87604a80b3043a) (w 0x199431a8ed10f65 0x3b6c3ea88a70662 0x147c65086c50ab6 0x2cc169821d0fca)) (q (w 0x92c3c1421d812a 0x1ecc638832f0656 0x157428c842f1122 0x10140fb81650ab2) (w 0x13b415585f91052 0x1b1c50986e307fa 0x229c45188950d2a 0x1af450d889083ef))))) (q (q (q (q (w 0xe662ac84ed0dc6 0x7dc4568b2f0fca 0x2cc10e8695091e 0x2cb449440b3812a) (w 0x1a5458c88910cf2 0x7e471f848a83ef 0x18ec166825308ca 0x1e540fb85ff0c4e)) (q (w 0x13c421a8c1b06e6 0x225434a85590ab6 0x224c4268d4b1146 0x26bc2fa85dd043e) (w 0x3543268f0883ef 0x24a42da85ff0526 0x145c448870504fa 0x2744d785dd03ee))) (q (q (w 0x20a444788a11b0e 0x2f7c1778d4b0576 0x21344538893115a 0x7de169857b112a) (w 0x7da10ec7571055 0x2a6a0fbc0b3012a 0x27415dc92901a6 0x224c177888f1122)) (q (w 0x57c1698695109a 0x6ec07241f783ee 0x8c1af8ab08803 0x141400f801906f2) (w 0x363c1a444918a1a 0x200c38281730bfe 0x15742ac84350a2e 0x18ec2a48a4c89cf)))) (q (q (q (w 0x361c2738269048e 0xaac6ab86a51142 0x284c4e985dd09da 0x229c44988ad1a96) (w 0x2540fb8695109a 0x6b45f641f78166 0x5cc10c8d3b0bea 0x200c1b9825d0132)) (q (w 0x147c2ad8ae90856 0x274178884d17be 0xc4204ec89305de 0x57c0b1880304ba) (w 0x224c5ef8829013a 0x3b9204ec84d114e 0x25404e41ad88aa 0x200a04ec1f70166))) (q (q (w 0x21344538b8915d2 0x132424142698a3e 0x25413442f186e6 0x1b8a134c09d03ee) (w 0x2b02188c69515f2 0xdfc1dec3bd08aa 0x1f404d83ad0126 0x155c21584351006)) (q (w 0x132418884ed0556 0xc460af851f06e6 0x229a0e1c1c3003d 0x7dc05980950622) (w 0x2764498269013a 0xb320fbc095114d 0x27e43f383ad071a 0x20c478b807d0422)))))) (q (q (q (q (q (w 0x13b421583730992 0x26ba108c5590ab6 0x22842768d8718b6 0xca435285ff0aba) (w 0x147428c87030e0a 0xcac17d82110a2e 0x22b4363833112ca 0xc4617d8d5684d3)) (q (w 0x274059809504d1 0x2592134c1f705a6 0xb4c28f83310422 0x7dc04e80b304d2) (w 0x3292134c09d0fca 0xba13bc277046e 0x1574215827702da 0x20a40b285490136))) (q (q (w 0x17d427682ab1006 0x284c3718c2d0bee 0xc7434a88ad0d8e 0x9a404e80b3012a) (w 0x30f415541f783ee 0x1b1c45086e30af2 0x1a540fb88ad1b0e 0x25613480b3012a)) (q (w 0x1f9428f86950731 0x227404e8269012a 0x27642682ba812b 0x1d2c3cb83091319) (w 0x27454d80d31cfa 0x9f442781bb02de 0x228c426889f112a 0x123c59788ad1126)))) (q (q (q (w 0x24c093409d9122 0x1324401809b00fa 0x1564215843502be 0x27427682ab0aae) (w 0x123c3888b2f0d2a 0x2544498727114e 0x177461b409d8a9a 0x1a1c0c886e70916)) (q (w 0x28e413c829f0d02 0x224c44782ef0d2a 0x57c2648dae8167 0xbbc05984ed0ab2) (w 0x227c000809d111e 0x35b42478711165e 0x153404a88930e4e 0x5b454d409d9052))) (q (q (w 0x213449480d30167 0x200c447889105ba 0x1c344538695185a 0x7de363854d012a) (w 0xcc4195824f18e1 0x200c42680b284d3 0x7dc0798695185a 0x1b1c3868d6d114e)) (q (w 0x2742a68095115a 0x1bac207873a8167 0x153404a86ab0166 0x1e0a059c09d063a) (w 0xcc419788910602 0x1f404d80b5048e 0x10bc40187b302da 0x1c346b688a7185a))))) (q (q (q (q (w 0x101428c8b2f0856 0x1b4c15585590aba 0x1a5424780b309da 0x228c44a854d012a) (w 0x2e3a04ec09d02ca 0x27441440b3885e 0x7de77584fe813b 0x6b43b242778b1a)) (q (w 0x218213cc4c9090e 0x9e407582bb9af6 0x3c5c264880510a2 0x223452282788653) (w 0x196032811c871b 0x7ba1ccc7111091 0x213a0f7cdd10376 0x37443a781ef1356))) (q (q (w 0xe044e441ef8376 0x209c13c44058c06 0x84440142798d2a 0x1c44597809d15d2) (w 0x224c39388a7091e 0x35c2108c54d012a 0x103e1b98cd11e2e 0x267c379822f0c1d)) (q (w 0x1c444c5448b8cbe 0x1b5420744e791ee 0x22841b985790b1e 0x1c9c45344ff8d2a) (w 0x10fc166458d9126 0x2dbc1de45f9888e 0x17e41d68d7b06fe 0xdcc0b1880300fa)))) (q (q (q (w 0x22b44fc88290992 0x224c38883730992 0x84404e854d012a 0xef634185968423) (w 0x165e28c84f10ab1 0x3c5c1788cd1042d 0xdcc2ac84ed042f 0x153406b80948c1f)) (q (w 0x34c4618a4481af 0x1cec54887d30322 0x19362648373063a 0x200c03e85f90769) (w 0x193436380d7185a 0x13244fc860f0a3e 0x1aac34a800106e6 0x84404e854d012a))) (q (q (w 0x85e1b9821681af 0x24c01c83bd0911 0x26c03e8025015e 0x176c3fe843f0142) (w 0x30b417682170daa 0x2124363870d1086 0x20c430785170a3e 0x1a5406b83730992)) (q (w 0x84404e854d012a 0x3c52049c2110fca 0x59430740a186e6 0x84404e86951052) (w 0x35e3868b2e815f 0x2bc06b8d8709fd 0x254247809d0126 0x1c9c51140938a9a))))))) (q (q (q (q (q (q (w 0x1c9c0498a6f013b 0x35e3938c94815f 0x84604987271295 0x58c400826f14ad) (w 0x5c00e888d104e 0x74a10bcc950042 0xef6040880104de 0x6240c58881086a)) (q (w 0x13fe0108017003a 0x85c307c55b192a 0x24a2326c0930422 0x306a09dc13d0276) (w 0x4f62ad855909e2 0x3ccc332c0f1145d 0x4f40af8e6b024a 0x1324040896903de))) (q (q (w 0xe644b888cb04fa 0x19343888ca909ce 0x15340e6831d000a 0x209c64a43998126) (w 0x6240c583bc89cf 0x32540108017003a 0x844273860f02c6 0x25a41df40178126)) (q (w 0x39a00ec96b1086 0x64c3cb8c21189e 0x36c4b48a2b1252 0x30a409e87b303de) (w 0x3b6c1ab827d1942 0x3ccc6bd80248043 0x1ff426480811e2e 0x74574802102de)))) (q (q (q (w 0xc74002855909da 0x8613e884f0376 0x3ccc6bd80f10fed 0x58c2648e6b103a) (w 0x39e0af88430102 0x306c1e286011da1 0x64e2ab8ca10f5e 0x20540c8826f1989)) (q (w 0x7bc06d89691456 0x140b1813b0326 0x920c9c27d109e 0x49407883bd820e) (w 0x13240408e6b1e66 0x840af80e70326 0x5c1cc80930422 0x2ba427683288043))) (q (q (w 0x3c443041938ab2 0x27447358f331af6 0x64c0b1880500f6 0x8441588c502de) (w 0x73434a80010422 0x1362010c0930a9a 0x65414c829301b6 0xa6657488068327)) (q (w 0x327a194c0f11405 0x1543fd4399863a 0x286478b8f33024a 0x9bc03d8179016a) (w 0x10ac27683990532 0x158a02ac55b0ab2 0x204735812501e2 0x15414cc15f1432))))) (q (q (q (q (w 0x840498001002e 0x20f455f8e08802f 0x2402010c849104e 0x33343c740558cae) (w 0x7e417e874b1e12 0xcac5aa80290446 0x9f449482930662 0x1b8c36388488733)) (q (w 0x1541cc82d305ba 0x1434a827d109e 0xefe2ac84ed0376 0x20478b82631805) (w 0x22f205ec0bd0992 0x115433189d50b0a 0xecc1b0837f092a 0x17742648081076a))) (q (q (w 0x223405e44d9935e 0x24c1df84d91196 0x13b42ad842b002e 0x65c39f40bd8ab2) (w 0x27542c487dd1196 0x3f422a86631d6a 0xd841bf849b092a 0x132404083b50766)) (q (w 0x13b405e870d12e2 0x156c2ac8edb0856 0x6ec31880050126 0x5945078a4e817b) (w 0x24a4149802901ca 0x41a086e305a6 0x1b1c13e828f0d2a 0x139e04d8b3e877f)))) (q (q (q (w 0x139a307c6e11161 0xefc2ed87fd087a 0x21241dfc15f0126 0x5c02a816502ce) (w 0x9f442780bd0376 0x32a40b2884889cf 0x39aa326c6310e1a 0x183c32bc165144a)) (q (w 0x183e0af80930002 0x183c4808a1f0719 0x2f40af864d09ce 0x2f600b86950002) (w 0x202469680f3059d 0x1f7c75a438d9162 0xd841bf849508ba 0x27f404083b50766))) (q (q (w 0x3b6c215838711e6 0x24c00083570ab6 0x32843188017000a 0x14143b244e7817a) (w 0xd646268d2d01d6 0x26c04b837506da 0x20242278b3f076a 0x27f4040882f02c6)) (q (w 0x139c0af838710b2 0x24c34a8001017a 0x3a2204dc631002e 0x236a05ecc910322) (w 0x2f2273c8e71c12 0x142ba8c9318ee 0x236427382470c62 0xb74488832b05f6)))))) (q (q (q (q (q (w 0x26c46680930b2e 0x325a05ecedb002e 0x1e246418ccd032e 0x1f243d185751926) (w 0x1320c2c1850f8a 0x117424a837f1432 0x140498001030a 0x156c2158edb0ab2)) (q (w 0x1a543868020809b 0x1342ac884909da 0x8604d80bd11b2 0x84026c1651059) (w 0x8600b809b119a 0x96c386861d0cb1 0x3cc0c6813711ce 0x1c3426c40bd8d2a))) (q (q (w 0x10ac27680bd1196 0x195a05ec55b0ab2 0x8405e818582be 0x5c0498001119a) (w 0x88c77940218136 0x30a416e89110656 0x3dac69e8c9c817b 0x1dac3a687870f7e)) (q (w 0x16844c444d98ece 0x2ec05f87cb0cd2 0xc1402484d901fe 0x29fc7688497092a) (w 0x2f40fb845d0d7e 0x18c400288cd1946 0x15642ad83571942 0x3bcc5d540499db6)))) (q (q (q (w 0x3cc0c68137043e 0x1a5461487b3115e 0xd5c6508631000a 0x2334651855b1db6) (w 0x5c04d80010092 0x26c41680210126 0x12602688cc8043 0x8600b809b0042)) (q (w 0x22044628a47026d 0x39f40f7813c8137 0x9f454d80d3105e 0x10d4404838d02da) (w 0x23dc47988fb1e2e 0x14049869510b2 0x13b42ad8021002e 0x31c457a40bd8ab2))) (q (q (w 0x65c04b874b016a 0x26fc41d883f0ffa 0x9e406980eb1456 0x10d417680811e2e) (w 0xe6416e82db1086 0x14049827d109e 0x13b42ad842b0042 0x2fe05e81bb0ab2)) (q (w 0x3fe09b8b7d04d1 0x4f64408a471535 0x1ecc13480870f05 0x39ac07988c104f3) (w 0x1a54000813d085a 0x41c091413d800a 0x291c2648f171806 0xe364408081118a))))) (q (q (q (q (w 0x3cc3d9818d01fd 0x10b421a88051032 0x165c09e816d071a 0x1404986950002) (w 0x15642768edb0ab6 0x4f61768e6a81ff 0x3fc5128843086a 0x24c00080bd017e)) (q (w 0x48a05ec55b0042 0x13240408487035a 0x3fe2648df4817f 0x13240408e0514d9) (w 0x9fc46e8a4a835b 0x93c0d680d3052a 0xb74488832b0446 0x28f405f41ad800a))) (q (q (w 0x165c470842d035a 0x13b405e88cd105a 0x42ad85591db6 0x8400b80930d2a) (w 0x99401d83b4817b 0x155c21589c1016a 0x22c43f8813b012e 0x39ac07980f101d6)) (q (w 0x58c4fe88090102 0xf4201dc15f02ca 0x209c1ba8103020e 0x115424384890bb6) (w 0x20408f80f9092e 0x2fe04986950992 0x3b0c69a85550789 0x1d2c56587af0eb2)))) (q (q (q (w 0x11473e832103de 0x20ec41f827d1252 0x3c40758a25137e 0x210c41780bf01a6) (w 0x24c00081bb0076 0x57c0108017000a 0x5c05e8049017a 0x863938c24802f)) (q (w 0x12616e80db1251 0x844fe83731bcd 0x13241da40218bd2 0x2fe04080bd86e6) (w 0x7be2ad81ad8856 0xe6600b83218126 0x20144188f170575 0x4ee276813b13a2))) (q (q (w 0x4ec0d6c1ad0aad 0xe640b1803b039a 0x5c049854d0002 0x4ee38882168077) (w 0x20478b83bd138d 0x6b210bc4c91062 0x10fc05141ad89da 0x132405f844713f2)) (q (w 0x59c15dc7fd06e6 0xc840d68217105e 0x5e00b80930076 0x5c1cc80010531) (w 0x34b409140178126 0x22c40408f1701e6 0x2afc527403b93fa 0x6b642c86950e1a)))))))) (q (q (q (q (q (w 0x222a10bc0fb153d 0x3d2446542999952 0x173c40d4399839a 0x1e0c13443bd8b9a) (w 0x13b416984da878b 0x1b1c52d870d1752 0xa6447d445d8bd2 0x13663888cea8533)) (q (w 0x136e3888def1929 0x139e47a81651079 0x155647a88750fad 0x1b1c386814309cd) (w 0xa3c04e81ac89cf 0x26bc12388ce835b 0xd722d0c71114ae 0x121c3a78467008a))) (q (q (w 0x1e6449480d301aa 0x85c15a82b3044e 0x13e478983c712d2 0x9f428c851d0a3e) (w 0x216478b882f09da 0x31842d089fd11e6 0x157427681ad0532 0x1404986950002)) (q (w 0x1520d6c0170a3e 0x3d1a2d0c70d015e 0x332227fc16f09fe 0x1e6418581930586) (w 0x85c15a82b3044e 0x1d6c3d0882f12d2 0x23dc60d8f130f36 0x10d421784ff11e6)))) (q (q (q (w 0x1400081ad0a9e 0x168414c827d0a32 0x64e04980170a3e 0x4d43cb8c270e95) (w 0x94c77041359252 0x1d3c0ca8793078e 0x4e406a82930e86 0x16d42ba8605026a)) (q (w 0x6b613e896918c2 0x1fc40e0839300cd 0x3c5c54d8d2d01d6 0x10fc72a430b90b2) (w 0x14142868c4d0c1f 0x20240d685550616 0x23cc417808102c6 0x57c2a9813b13fa))) (q (q (w 0x1434a80010326 0x168414c85190a3a 0x64e04980170a3e 0x136427f80b30ef9) (w 0x27720d6c0051eb2 0x3134178830b8d06 0xec42ae841709da 0x2fc1b9842b13f2)) (q (w 0x40d689fd0102 0x146428e85170d2a 0x24c00b851f0532 0x10fc62641ad8af6) (w 0xdcc40489f9088e 0x20bc4fe8163017e 0x16840c981ad0276 0x5c28f80930002))))) (q (q (q (q (w 0x5b45eb855c8277 0x3604276829902be 0x216401d80f31722 0x4ec1cc88b10992) (w 0x145c049854d0002 0x368209dc0170a3e 0xb4c591832b0cf2 0x1a5438689df0992)) (q (w 0x1e420c9c27d0d8e 0xf1c18082fd03f2 0xb7427c832b0526 0x1a0d6c27d1222) (w 0x1f8c3f687430f0a 0x198c2ba8b7f0406 0xfac13b8585032e 0x18e441d81f707ca))) (q (q (w 0x6b442181f707d6 0x140008193077a 0x146428e851f0a2e 0x1574276813b002e) (w 0x210c61682ba800f 0x1c22e83bd035a 0x1404986950aba 0x1b1c00b85190a3a)) (q (w 0x132466c40078276 0x8c00f80190cf2 0xbec6fc8c1507b6 0x1a54494832b01a6) (w 0x1f320cbc70d04da 0x65c16e85db104e 0x24c38681930a0a 0x64e09d80170a2e)))) (q (q (q (w 0x3bcc3c3843119a5 0x2db2101c97f032f 0x259c0b48ccd0992 0x7e4101842f1496) (w 0xa4c069830105fa 0x244416e89290656 0x9a213bc27d000a 0x20fc1ccc7b31ed6)) (q (w 0x14421842f010e 0xf9405f827687cb 0x1a54003842b0326 0x5c28c851d0126) (w 0x158455240078276 0x169433487b903c6 0x308c0b4849905fa 0xefc22f80fb1d56))) (q (q (w 0x59c0b285190a3e 0x1c342738d350b6a 0x5c28b8007063a 0x24c15d813b04fa) (w 0x4ec003816702ca 0xbf4237863e81f7 0x1d2a0b4c3230602 0x47c06987591cfa)) (q (w 0x308c76180f901fa 0x2a940b48acb0566 0x9f400284c90102 0x59442183bd02be) (w 0x5940b380fb0576 0x147404980070aa6 0x1e09d80170a32 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,67),(3,5172640910970818835498182698786869),(4,32040223829836485148057604),(5,8302034753247350358097),(6,1004372544080191591),(7,1108005919353659542),(8,212945636320753039272520499204),(10,1040455223477985427),(11,76472416948593431595958359),(12,119860593524869),(14,23478046449407581589884554110533419515124841070598),(15,119860593524871),(16,626470506108602367346888835136),(17,119860593524883),(18,80273342496796),(23,62871669684270893737582734),(26,9372085527155850346583),(27,9002984002601856114836),(29,66498779256564047703179316),(36,292764215905853445),(38,53330676465697),(41,77078356160951919358484642),(42,633901773564495341853858070581),(48,66527433515093),(49,139103590326441),(50,720658413684662407),(51,7305671852795540676743),(56,118761685901447),(57,972890232742617221),(65,92919471177863),(66,508963938873499696),(67,508942495712141344),(73,9335011860384760733783),(74,77380587516760990008942679),(77,76473413311499927296835636),(78,1148557009375371457),(79,9445881516149313994914),(80,125908847075476),(81,119860593524764),(82,348491185451032967396647962663733271928928),(83,8892312543159427432500),(87,626470505518216439912437915735),(89,508960089374457885),(94,125908377272456),(95,125908377272489),(97,139102449369175),(100,103908211294240),(103,623995532539951399431013286036),(107,1139543209829277858),(113,9408979020804116955332),(114,3099179116718851145732),(115,8855396515017464225825),(127,117109330985108),(141,77380587377129060528570528),(148,9002997515050206584980),(150,9445746396616023728321),(153,9003002018649834406035),(154,144294180267707292733884661246957566607364),(155,9334867748498441519252),(157,5172640910970818835498182698860599),(158,959359639294803984),(159,132506252247209),(160,2150185501824687082370019671310342),(161,9445881521099398504670),(164,1008859097451700277),(165,571992890830938144),(168,8264573726323926016020),(171,69826370822199),(172,551275048751903001356574278560723528859654),(181,17114800353),(191,1013402835629555860),(192,572010485164728352),(193,9298240002965606924421),(194,64381535330871265087356961),(195,139104932864213),(198,134152566628500),(203,1248986026960004440160805156375748569702187052),(204,1315106069726666756),(205,1076480171736342663),(212,69820151979125755559075862),(214,144295842350413746536595255555466306256925),(215,140200551743650),(216,1026919682631049348),(220,2150158270771006118239628545024006),(221,51682885427219),(225,74357461319995124302078087),(226,247607957346947703477683503110),(227,97311141625888),(228,126455515504774),(229,752170961121763381),(230,1008923427472842921),(231,9076770979996205637767),(239,680113367083835445),(243,118757323341969),(244,118207567528072),(245,1153027620096778402),(246,9445872510601273245915),(247,8449568145394847432736),(248,9003038032051945513128),(249,106114214707348),(250,102266259734690),(251,262471399174598936929398964252),(256,139096274690133),(257,2676241886442770423742214246815822068522008620),(258,1139536614974136489),(260,1035953269560516713),(263,136349576364152),(264,76473450380641654927007831),(265,139104395993257),(267,14647106643980540108804),(268,62871669742819887916654734),(270,1139514613868953628),(276,30239925592079),(278,1085463728806461576),(281,126455716831366),(282,860289795288826018),(284,9335061429123894853728),(285,554003234286264358),(287,67102983767830900373586054),(289,5172633493308612027649046307143830),(290,1153027619626958993),(298,468430992672546863),(300,761165517469425716),(304,633902378211998715989378482321),(305,1085463728806232199),(308,122105677222655503660146720),(309,76473450461699854371668116),(310,9445881522748665798861),(316,18777495598732707710884520402922766365),(321,468430992873914404),(325,1080930438069674012),(326,4685968444013389815863),(332,9335133458124791218240),(333,76473081517835373134643368),(335,103366241058964),(340,77380587377131808972079252),(341,1139532216055480488),(342,1035953269896061033),(348,8449478080004202184840),(349,9335083942721030946832),(351,1067443828376248418),(352,436895897461628957),(357,119859586490514),(358,119860593524904),(359,92918800089233),(360,9224358429639392583858),(369,32038895677780574146494492),(370,77078356151939224357576866),(374,10804756496),(376,1099004217925476562),(377,9445872500154704789672),(380,138551150149807),(387,15053115172981817532478),(389,1139544861512982733),(390,106115691282594),(391,1148524020670759074),(392,9445881522749001293887),(395,139102516822221),(397,9408979023552627589310),(400,626466878740433320907012497440),(402,46732868493333),(403,2398355981899418304541),(404,1080981018557595760),(406,636377652720728892674422374548),(409,436895898468089885),(411,436895898468065297),(413,1040440926202380420),(416,9445881522747256512685),(423,80273342496835),(424,32040223973969267557703684),(425,9371981942711529709673),(426,125908847091925),(427,4685909895568966672416),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(434,414377900129812485),(435,9335178533710396661980),(436,1459212463857246212),(437,1459221259950268420),(444,1031444175731146949),(445,959375033398083718),(446,132506654630014),(450,1468220762757849094),(451,4685977451212644556855),(454,72543666703629819564425268),(459,999917878962151559),(460,153825243944818341567565991140744711487520),(461,7342691439533838475398),(462,1035945575865442438),(464,1085493417432424617),(466,977390532358906022),(468,130857387474983),(477,4686026999605779816518),(480,1148554259388268664),(481,8486529193585601749044),(482,1000289707807993883234538881053),(483,15053020595190753755202),(485,923326993851793540),(487,999908529421893767),(488,932334193106534532),(490,4685981958661636603942),(491,986377388634980484),(492,119860593524790),(493,119860593524899),(496,1157564208629399648),(500,124809201172684),(502,42540427911500931567403969048862859426),(503,118208842694806),(509,127008694296791),(511,92368775749764),(512,232759024621528827622867386372),(514,4169432591651232735311),(515,8264573737319713398837),(519,9335083949871280595112),(520,1116958684795871317),(521,1080930438069657628),(522,633901773675301907639129415842),(526,9445872495206566863053),(527,9076798003793396162710),(532,140203236384913),(539,671089676497076253),(540,123706400735255),(544,9445818456959042052256),(548,1080990369707925609),(552,572019279445516335),(558,77078356138427317708398624),(560,136903493329060),(566,9335065932723455115348),(567,279807395833728110513388732462),(569,77682819061745439835922596),(572,8855473082259047522356),(578,990910679573102740),(581,110621398472192531379150926),(582,633901773527669425848832401556),(584,76473007694823683738017956),(593,999917878962077846),(596,140202229817479),(619,106113677393974),(621,1148557006153785398),(622,52232909922324),(628,972891882010476677),(633,572024230469156911),(637,15100878871),(638,77078356169945372502720608),(648,138553499295956),(650,68010194880076613185478804),(657,42207532655818064223487422742362464392),(658,1139536611954204808),(659,1139536611954204834),(660,8264812434147277987893),(669,77078356151939224693342370),(677,118208842612884),(688,454899300049502253),(689,10134519862),(690,633901773527669425848631017665),(699,222108194734179),(702,9298172441824370770052),(704,2576145824943459070698610758164509),(707,105014165512252),(709,9335169515514951745656),(710,1157564203730337856),(712,633902378470275652120437309614),(713,129757741613220),(715,436899197472735261),(716,138549807693961),(718,77078356138427325426868386),(719,1080989265834221673),(720,42374274412025396205998375667814105141),(728,1040450274332835975),(730,468430991934283783),(733,130857387475110),(735,125906229469331),(736,77380661434356521475252437),(741,1153060608197492941),(744,1026903737162039396),(746,105557210349621),(747,972852295363199040),(748,15100878998),(754,1639371844329447468),(755,1639370194458083372),(758,8486529217774857560160),(764,119860794556561),(765,1121522216397611177),(766,631425591254550762235765325996),(770,4169432591651031146543),(771,38387564236863727164506116),(775,1040450275071107208),(776,8412526042313049579686),(777,8412688191693192757380),(780,995365343147515936),(783,8522967772538641825847),(786,9445746397716005191887),(788,1144046262788341966),(789,69519433305869225346736183),(790,1144046262788145326),(791,1144045712428351662),(793,34156176262752335741722694),(795,140204444229813),(801,140754468479145),(804,972858892499558423),(805,869296994006646920),(806,9482765997092041924641),(809,9335165016312028504233),(818,9371905339188210450558),(825,51682885672982),(838,1153058410315161825),(840,4058752127208773836847),(854,572024229798355023),(855,1002768005627685544232784904196),(856,1153058410180960481),(857,140204444647665),(858,139103590178928),(860,1121523314164293758),(861,17181909208),(864,1143983578947231797),(865,77380587588826834210037953),(875,1040457422299537541),(877,31435797989182994966487072),(878,92367500091455),(882,1153060608667254972),(884,9408812373322977894598),(893,38387453524891684802445374),(898,1153061708313116862),(899,123709488226454),(905,9076770979996407218326),(906,1134960438116237332),(919,141303955062848),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,16980582625),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(936,3984965149814021595204),(937,1013408883009814544),(938,1139534415614607388),(940,8194355953691415560143200380420102),(941,3350797),(942,436895897461637173),(943,232759024621524324023240015876),(944,810701265482457140),(945,572024227046481959),(948,139104395993301),(950,139104663568468),(951,3350807),(952,7010614031154278482062),(953,3318043),(954,633901773564567400001813487778),(955,1148555360443424943),(957,3252517),(960,17114833145),(961,14905446628856040898589),(963,1769972931565568044),(965,1783483730447679532),(966,14499618272979467206722),(967,1819512527466643500),(968,1842030525603495980),(974,1148557008704356545),(975,4685981958111276572727),(976,3252549),(978,3318085),(979,626471413245742985883552489677),(981,3252551),(982,3318087),(984,77380661402831873436385442),(985,14942340130748496445506),(986,32989308690452),(987,1148557008704381135),(989,1837537925454839866),(990,132506520756388),(992,508960090515578897),(993,42540468506036744959083746163982237832),(995,9445881522749001294017),(997,292763115857379348),(998,77380661380303428932411554),(999,1008928926910283980),(1000,1139531666433941652),(1001,9335137994715808047252),(1003,1148557006153785506),(1004,1085491219751534728),(1005,80273342496875),(1010,92365486825505),(1011,92368775725188),(1012,163),(1015,954843394345042004),(1016,864771401797632064),(1017,138548264091780),(1018,1143994578694602878),(1019,1080944183911415920),(1020,963850593599782998),(1021,80273342496822),(1023,17114800341),(1029,292764215905853460),(1030,1153060604975915181),(1035,8486529173794392449040),(1039,633902378470248623925267964085),(1042,114905475432480),(1048,15369674899),(1049,1035908187637710950),(1056,572024230267854903),(1061,17181909207),(1063,423386197420032007),(1065,16711983319),(1067,628950013038472994024095219799),(1069,138544169787413),(1070,954809304853487669),(1071,118757994446983),(1072,810728206269186100),(1073,15503909011),(1075,9335178535359059173437),(1077,127008694263970),(1079,127008090284242),(1081,15503909074),(1083,1148544363783618662),(1084,9002984003701568602245),(1085,633901773896676373164203933905),(1086,14942159966419147726854),(1087,1153061708313116847),(1089,972894629648466067),(1090,1031448024491663508),(1091,869298093988085922),(1093,9445872508399363891312),(1099,9445872502901805752422),(1106,105016044560416),(1114,9335065928322052685958),(1121,292763115253374996),(1128,138542827675701),(1135,756658069417115701),(1141,9335047913926496256052),(1148,1139543211977179296),(1154,1085493419378909320),(1156,73752887684667028473561236),(1158,1117012568181407864),(1159,139104395993308),(1160,292763116058705949),(1162,32038895686789422668619804),(1163,9335065932723052249140),(1164,1085491219751551172),(1165,262463237855265752723526688774),(1166,633901773896676373164203933900),(1168,1040456870329131143),(1170,1116972980930379896),(1172,32989040254996),(1173,51683154124822),(1174,9445872500154771898528),(1180,8523287566048020906046),(1197,69820151992636554038665266),(1204,454892702778236933),(1210,4685981960860726730799),(1216,122406174444905658178387972),(1218,508966138500735047),(1229,1008923424519667808),(1230,1080990362527146038),(1231,69825297276990),(1232,130857387319462),(1233,572024230469492798),(1234,1153061708313116883),(1235,67624126308374),(1236,1013432525396541492),(1237,51682885394454),(1238,34088551882774),(1239,9445881522748330311893),(1241,9408839395470833500310),(1242,140202229817554),(1243,116558367064148),(1244,16711868629),(1245,9002984002601855647877),(1246,972894631594729605),(1247,5387052824445386661908),(1249,9445872512251077689564),(1250,123709554868360),(1251,118760209039496),(1252,495453140528439366),(1253,977380083239649332),(1254,14563606612),(1255,14563606624),(1257,9408979022452780179644),(1258,990910679573217461),(1259,16912670852),(1260,141303955308608),(1261,311992929939422362203222278210),(1262,1139544861513105613),(1263,9408979022454189686972),(1264,1148557007965921461),(1265,8486475169086804394118),(1266,1139547611433017560),(1267,77077323035185857238147232),(1268,140204713124056),(1269,1080925487582584852),(1270,123709958094993),(1271,14563410004),(1272,4464621033075656753200),(1273,14563410006),(1274,972859992011702336),(1275,122060220252295),(1276,1139531116745236676),(1277,141295700869184),(1278,119309897203776),(1279,1108012517094514854),(1280,1040450275608510614),(1282,572017632124526614),(1283,968383332164452484),(1284,9003024536647971258573),(1285,47834460618772),(1286,869294245496037512),(1287,864796144500637868),(1288,129757741392005),(1290,1148550411634647238),(1291,999917878961684615),(1294,9408979022453115945148),(1296,1139516821416157346),(1298,81919253839900),(1299,135802303979668),(1300,140754468741288),(1301,30240126828564),(1302,990910679573176468),(1304,1153054010859290784),(1305,81917643251765),(1306,69826370871355),(1307,136905774579798),(1308,92368976642100),(1309,16712114228),(1310,81919253856308),(1311,1116974629257904180),(1313,139104663273524),(1314,1143996227424780340),(1315,1080945831702069300),(1316,4686017992406457778224),(1317,262470492037476332793191841836),(1320,139104663568436),(1321,1098995419684708499),(1322,139104932790465),(1323,140754602696880),(1324,9076901584935490994326),(1325,1148557009375502556),(1326,1013430876867526816),(1327,1134953839704055858),(1328,132504104542374),(1329,572019281996005438),(1330,118761014739080),(1331,972894631594852533),(1332,14563606614),(1333,1108004270019068039),(1336,963858837386477632),(1337,1085473624411111560),(1338,11342733448),(1339,125909182636167),(1340,1013428677844189334),(1341,15101255815),(1342,135805055565988),(1343,69825498669118),(1344,9445872508952140095696),(1345,9335052421375286984858),(1346,572008833883758630),(1347,46733808001044),(1348,1148557008301629628),(1349,1153061707440652496),(1350,127005405552775),(1351,77379554463061318557016224),(1352,1139543212245418148),(1353,9445818439365110866080),(1355,10134519894),(1356,9445818464102981640328),(1357,9003002016997144002708),(1358,77682671352606235182931997),(1360,571992890495352870),(1361,633902378470253128623600746548),(1362,1026875697131954209),(1363,125909249728676),(1364,16711999701),(1365,16712122581),(1366,45633759518740),(1367,572008834085085206),(1369,9445881522749001547998),(1370,436884902009765905),(1371,139648111247486),(1372,9298240007366002417800),(1373,1139514621721690274),(1374,32989040255012),(1376,572010484829143110),(1377,436899746759057425),(1378,73752924623210412411895941),(1379,76473634987712128721838227),(1380,468430989786751023),(1381,34088551882790),(1382,10805313564),(1383,1121527164602957921),(1384,1135030257238843445),(1385,571992890495377446),(1386,17114521813),(1387,436895898602479645),(1388,896286151345365074),(1389,140754200477877),(1390,9445881521099734106327),(1391,130857387614374),(1392,9445872508951536042203),(1393,1153054011731607725),(1394,1153058410315284693),(1397,5192928284428276727193046584303764),(1398,9335137994716478873769),(1399,1153027620096827559),(1400,414377898519330836),(1401,18777455061154226417482989511427604516),(1403,1040433780048076967),(1406,436895898266763281),(1407,141303955308656),(1408,1035920834034729094),(1409,436895897662758932),(1410,91812912316438),(1411,941349636483694696),(1413,436900846605959197),(1414,1139536062601142440),(1415,122602056810528),(1417,869299194305052817),(1418,869291495843684413),(1419,34156250018197383458308128),(1421,105007051751446),(1422,53332555767862),(1423,1148538315932745878),(1424,30240126844950),(1425,5192923331760687297150982501605426),(1426,136905574113496),(1427,139104932913368),(1428,9445818456959310561487),(1429,8117378109641878962228),(1431,1144031964371361887),(1432,1148553160883421371),(1433,16712122612),(1434,16712106215),(1435,65894242622850078675615876),(1436,42540468506038256780661758275484123316),(1437,87970863448087),(1438,136905574113495),(1439,8892267485169968095374),(1440,2097401),(1441,77078356138428423997939765),(1442,963823652343128097),(1443,77380587633871627314897093),(1444,130857387729111),(1445,136900540366996),(1446,79171347292193),(1447,1139543212245663908),(1448,4169256928723025002513),(1449,9335137974922786513058),(1451,508942496047562769),(1452,136905708208309),(1453,810701263603138593),(1455,1143983580289343509),(1456,1153054011731583152),(1457,9002984003701568995476),(1458,42540468506036745180588809479301382244),(1459,118211795779765),(1460,495453140528291910),(1461,1085473625552068770),(1463,117109263868038),(1464,636364051456599911014700556424),(1465,572024230469492830),(1466,1013428126947508360),(1467,1153058410315129045),(1468,1157565308946219104),(1469,74357239914028594649227462),(1471,391858251249393671),(1472,869298644079460514),(1473,77380144799410672119685280),(1474,495453140528439334),(1475,136905708437729),(1477,1144046262788087982),(1478,314470321470415540720478142508),(1479,436893149487693853),(1480,77078356138423475055640724),(1481,9002983985007522218117),(1482,1153054011597365424),(1483,9445746396616225038496),(1484,9445872500154570481824),(1485,9445818439364976591008),(1486,9445746394417134698656),(1487,118757994446981),(1488,136905708314840),(1489,136904701681880),(1490,125909249466501),(1491,72543814291115204664721543),(1492,9445872513900143747260),(1494,1085469776657326242),(1495,1108012517093875847),(1496,124807187701924),(1497,125359158239381),(1498,1153061708514320560),(1499,124806717800596),(1500,16712081633),(1501,1139543212245655728),(1502,860240859504279581),(1503,8302021240249378193558),(1504,9408852906269715513494),(1505,8191210148874247389329),(1506,1040450275138142343),(1507,9408852906269715611798),(1508,4686017992406793510960),(1509,17614360195764928077432756408097587204),(1510,9335151509363249086587),(1512,9408979020804250935458),(1513,1108012517094137991),(1514,1085491219751551112),(1517,1139534415213011092),(1518,1099010815599329485),(1519,1139516821281816738),(1520,1108016365720871110),(1521,73752444949314401467441285),(1522,1157564208629153856),(1523,17181909217),(1525,9261364533069014925476),(1527,106115020202153),(1528,136905574113505),(1530,8855473082259450224692),(1531,508942496181780497),(1532,9408979020803177095330),(1533,8855464075059792781364),(1534,1080989263015518262),(1535,1135039062794510441),(1537,66498890031610684440100996),(1538,631425893449098665299034153170),(1540,5192928280801167231442936556495010),(1543,1080994217999302821),(1544,1080994217999442085),(1545,77380587620358628872519861),(1546,9445881522749001416894),(1547,1099005318040723589),(1548,508960088569397265),(1550,9261373529272213880982),(1551,837764099563724943),(1552,32946918338680239438708780),(1555,391843405895991315),(1556,572010485097168925),(1557,572010485097603104),(1558,626473226744648405331644784657),(1559,9445881522747390746814),(1562,140204712845505),(1565,4169459613797343174701),(1566,140203236540623),(1567,7969930302377627287687),(1568,77380661434362020106969276),(1569,1148536666665402575),(1570,633902378470284644474674446456),(1571,1139529467276443853),(1572,1117015317564457080),(1573,572019281996062790),(1574,981897982156210240),(1575,69822679752751),(1576,1144038015041675390),(1577,7674638256168252833925),(1578,9408979023552426025150),(1579,88255274473445787856699396),(1580,15089914069593136472110),(1583,508960089911697440),(1585,8523395679381877997718),(1586,122060287959175),(1588,9482765963555997745204),(1589,972895730905170070),(1590,74961370777932934717407352),(1591,69827176046639),(1592,14905446628856175190060),(1593,9408979022453853921468),(1594,33853944744784538091667500),(1596,277330608654923736974124138512),(1597,1040453574210543826),(1599,1108007568553975958),(1600,9408979023553701462238),(1602,123709689569413),(1603,9408979020804250837154),(1606,468430992672219143),(1607,31435871794158843363450912),(1608,544994935452770340),(1609,3837386691975785865248),(1612,138553432137854),(1613,486445941273698372),(1616,8523702366),(1619,1157565308946219072),(1620,141295700803648),(1621,9076870067985174896847),(1622,1157564199972110390),(1623,16443154516),(1625,1148554810352263394),(1626,1148550411634622679),(1627,468430992873545735),(1629,127008023134358),(1630,108312969494662),(1631,1026940575633997924),(1632,1040424433662099591),(1633,127008023158934),(1635,972895727079120967),(1637,468429892288651341),(1639,69826370846779),(1640,125908847075509),(1646,8043748802220791185540),(1647,9408947495606859612326),(1649,981902380337037398),(1650,9408924972110560551062),(1651,9408947493957323702462),(1654,127008492937429),(1655,1040450275608494216),(1657,9445872500154771898576),(1658,16712081601),(1661,140752589619407),(1662,122408425186410819356295234),(1663,119688342092277903713206338),(1665,1004420928095387712),(1666,108307734503444),(1667,121502545199136),(1669,508960090515283985),(1670,6641264767382044704800),(1671,1080983771162443888),(1672,118211795656837),(1673,972891882479747205),(1674,1108004270019068111),(1675,8412688191692588777604),(1676,9076838540037124849798),(1677,1085486270740832391),(1678,118761216065669),(1679,8412688191693260423366),(1680,1080995317645164735),(1681,633902378470248625024578281678),(1683,7969930297429825085575),(1684,69823657410009289765077124),(1686,105563250786368),(1688,17614238568164229386743457245607403566),(1689,1468220762757849127),(1690,463906499438460975),(1691,463901001544548359),(1692,99517145071749),(1696,1148538315999994054),(1698,1148554810150936802),(1699,140754200461527),(1701,9408979014204631015586),(1702,136905372664001),(1703,17181909205),(1704,436900846606229533),(1705,9445746397715736682656),(1706,1153045214162182304),(1708,1035945575395221638),(1709,140750441906352),(1710,118759403815045),(1712,9335065929974743072916),(1714,119859452272786),(1715,9445818459157528420528),(1717,968366288995926148),(1718,1080989266169765993),(1720,76473007717332334281031812),(1721,1139547611097399511),(1722,140204444623064),(1723,950348591616041092),(1724,118757994332295),(1725,14496702599),(1732,1080990365681393769),(1733,959370086871089300),(1734,1099008066954502308),(1736,1008927827197329615),(1737,139104933036248),(1739,7121298999747663904913),(1740,1031448024491663570),(1741,508966138433806372),(1742,1099008066954502340),(1743,9445818456959444770976),(1745,571992890495377430),(1746,851279296895164548),(1747,9003002018649834406021),(1748,9187469459386929922181),(1749,1108007568621101266),(1750,9445881516150320775343),(1752,4685981937217938128913),(1753,92365487054933),(1755,117110136520868),(1756,123709554868372),(1757,549493036112338997),(1758,77380587593330981445533858),(1759,8412688191692588884104),(1762,4685909891720541642781),(1764,9076838540037124710535),(1765,423386197419933718),(1766,981901280825409620),(1769,292763116192899092),(1771,9445818456959444811991),(1772,1013430876733325493),(1773,99515802632276),(1774,1144046262788145329),(1776,77380661308244735987212496),(1777,382841706011574301),(1780,1085494515534733448),(1781,382841706145816605),(1785,118760209023112),(1787,118760209195156),(1788,1153061708514320574),(1789,1384611),(1790,16980582631),(1791,119311306784854),(1792,127008962683044),(1793,9335065929974743187604),(1795,292768064196575261),(1796,1148557009375518910),(1797,9076798002144061571207),(1798,136905573990615),(1799,139104932790487),(1800,16712106199),(1801,16980582615),(1802,1157564206750924981),(1803,628947897750357090497287733383),(1806,32040297616812779986280454),(1807,76471790025011701868167220),(1809,77380144857966262831538351),(1810,633902378359595187678180262094),(1811,633902378359608698477062373582),(1812,139102651064525),(1813,972865490375475223),(1814,47834460635158),(1817,571992890830938160),(1818,1139534415481462938),(1819,633901773896676362166604251298),(1820,1153061706366836926),(1821,16711868597),(1822,139104932995288),(1824,1153054009650970799),(1827,122602056712224),(1828,1148548762367180998),(1829,1085493418707820751),(1830,129757741613093),(1831,123709689569415),(1832,15053034108739421585474),(1835,436884902144081949),(1836,2576128490155799620174094440783916),(1837,549493036447842323),(1839,88859885128367218314625030),(1840,15089819494550180372486),(1844,117108726988936),(1845,117109331067028),(1846,87970997764241),(1847,1837537925454880826),(1850,572017632325853246),(1853,123314344747336099095494722),(1854,454892702778163205),(1857,1121513419298078901),(1859,959366238378991749),(1861,9408979023553500029150),(1862,117112082702469),(1865,1098994319703179412),(1867,139104932995285),(1871,125908511531156),(1872,9445818456959444811989),(1874,4169432590551519699012),(1877,47832447107091),(1880,972895729160028307),(1881,123709353894021),(1887,123155436830816),(1889,508963937866604583),(1890,11812544678),(1892,10256777048639016419346),(1893,999917878961823879),(1894,999917878961578119),(1896,69826371084375),(1897,572017629976780822),(1900,633901773896676373163666931885),(1901,53332622811168),(1903,136903760986196),(1905,1121528263174127700),(1907,30830043577577798159613956),(1908,1035953266741813302),(1910,262463237744553761983627837444),(1911,1747451633954234372),(1913,152464114477142015958780054190553332850734),(1914,38387564232378275183771710),(1915,32038674285319895036256262),(1918,1008926177124515936),(1919,1153060609002946765),(1922,96768366002309),(1925,4686022496006420889679),(1926,105565801316527),(1927,1040455773166313607),(1931,14765695109),(1933,15100723345),(1935,1035947774888738918),(1938,1013427026294808736),(1942,118211460251793),(1945,118757994422408),(1950,121502545084448),(1951,1035945575865442455),(1954,981897982156111924),(1955,9408978994411810865312),(1959,122060287959238),(1961,135802303979684),(1963,1153061708514443439),(1973,14905446628856040955950),(1974,118760544960681),(1975,123708347285673),(1976,132506252263593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27541bf89c91655 0x17fc32086790766 0xcac17d8705182a 0x1a544ef89af05a6) (w 0x3ee264870d0c62 0x1c343e187cd1e89 0xed42408a750102 0x13b4282855d0856)) (q (w 0x2a8c264808101f6 0x1b1c386814304da 0x1fdc33d8e8681f7 0x343c08181070eee) (w 0x26c282850d0246 0x1b1c462838d148e 0x3cc0b68e6a8137 0x9e20b4c8c11032))) (q (q (w 0x289409e41938166 0x26c61681690326 0x407d84c90102 0x145c00280930d2a) (w 0x5c28c851d0a3e 0x614003813b0d8e 0x24c000813b000e 0x3ccc3328e6a800f)) (q (w 0x204264816f138e 0xbf40fc81968137 0xcac149855d0602 0x9f448882dd035a) (w 0x8b207dc1650326 0x64c3fa89930342 0x4dc0918103020e 0x59407d88cb148a)))) (q (q (q (w 0x20404d89011092 0x1c4c5888d0992 0x147c00280930002 0x1e00b85190a3a) (w 0x7d207dc4db1199 0x119427581310682 0x21543e683d90a0a 0x1b1c386826d1eae)) (q (w 0x22427681448277 0xa4c06980291536 0x1d6c13f82c3052a 0x201c1e38a4b02da) (w 0x238461680b3049e 0xcac11188dd10aa 0x1434a891105ba 0x147409d882d0d8e))) (q (q (w 0x145c00380fb0a32 0x3a1a044c093002e 0xdd44578a670d0e 0x20451e81230ac6) (w 0x3ec02680890992 0x239c00380930002 0x1e00b851f000e 0x1f3200bc431171d)) (q (w 0x165c0c9404d8e1a 0x1c9c20a4089800a 0x1bac04e829881f7 0x4ee04980070b8e) (w 0x1c2e380af1325 0x166c0f78448815f 0x1fc44fc801e827b 0xdcc078843d088a))))) (q (q (q (q (w 0x23cc3e980211062 0x409e821113fa 0x8600385c50126 0x2402057c13b015d) (w 0x2bc45888fb0b42 0x1c2e380210a3e 0x2be68382e48043 0x132420e8e3908a5)) (q (w 0x1c4422480bf1a96 0x1a540578f4702f2 0x27400380930a9a 0x225a04ec0931bf6) (w 0x1c4404e85170f3a 0x7204ec0210126 0x156c2ac842b017e 0x9f444581bb109e))) (q (q (w 0x84404988c511c2 0x271c20b8f3e803b 0x132404080bf0762 0x2be247844906e6) (w 0x271c73580f10ba1 0x2484264808102de 0xdcc19d83b08277 0x1b5c26480811062)) (q (w 0x1724049813b028b 0x746fd80af000e 0x7610880070126 0x27400e851f0135) (w 0x1c3402a401d8126 0x51447940558dd6 0x2b6204dc8590b92 0x2043f583b30916)))) (q (q (q (w 0x3b6c21589fd02b2 0xd5c427855b0ab2 0x23ec02a89010a3e 0x23d4466827d0136) (w 0x8400e88f71162 0x1400380930002 0x213c0e28330803b 0x3ba4169827d0376)) (q (w 0x15642768a5b13be 0x862e2859b000a 0x27628284651645 0x824264804d197e) (w 0x9b42e2859b0d8e 0x1174774827d0e1a 0x24c34a80210a2e 0x862cd801d000e))) (q (q (w 0x2cac28280a7017d 0x1bac04980210786 0x1c2e285c70b36 0x282010c70d04da) (w 0x15744f584ed01a6 0x11e422480bf0856 0x24c2cd85c70042 0x3c7a010c01d000e)) (q (w 0x132443b87cd013a 0x236c45f887504fa 0x1c3413686c70126 0x91c4128658809b) (w 0x50c17d8517065e 0x1c3402686151c12 0xe62026c6c7003a 0x3c7c28e851907ba)))))) (q (q (q (q (q (w 0xec44fc84170ab6 0x2fc1b980870856 0x11244bb84c90102 0x24c46d88bf12e6) (w 0x21e00e8005000e 0xe4c1ac84670265 0x20478b83b3076a 0x13b405f859f0992)) (q (w 0x1a542ad85590856 0x2e3a04ec0070126 0xc0417e8a4b0406 0x158416e83310656) (w 0x9f44bf896b1086 0x259c044883a8143 0x1c5fe80a10b92 0x163a044c01d000a))) (q (q (w 0x512050c3f507e2 0x224053ce010312 0x24c04e851d0a32 0x21440a28bfa8113) (w 0x134043c0870112 0x8600380930042 0x166c1a983871dd1 0x28cc3e9404d8b8e)) (q (w 0x239c42484c905ba 0x7402683210a3e 0xe1c4654089800e 0x171c00e8089115e) (w 0x147c09e4089800e 0x24c2e380891326 0x25f2044c021000e 0x2c1204ec8db070e)))) (q (q (q (w 0x6443c581d7042e 0xa4c123830105fa 0x25a416e83310656 0x25c42b080811092) (w 0x24c13e895b1316 0x1fec2328132815f 0xdb41c9838b07b2 0x13b41da83b31e2e)) (q (w 0x2042ad85590856 0x2bc473851f0992 0x140498695013a 0x2be00e80890042) (w 0x24c05780a70139 0x18c40448021003a 0x4ce181861e815f 0x2bc45788cb117e))) (q (q (w 0x21c0448021003a 0x7600380930112 0x860d183731521 0x84479887101f5) (w 0x1c2e280930d2a 0x9b44388b64810f 0x106455940898e1a 0x124433b83ed0c36)) (q (w 0x2bb435a8a5b1752 0x1c3436386310346 0x1c2e280930112 0x24c010804c8113) (w 0x740448087000e 0x1360e688f48043 0x21e0798dfb04d5 0x74049854d009a))))) (q (q (q (q (w 0x1c34551404d8042 0x2241be8c868113 0x272044c28f0dd6 0x21c049409d8c62) (w 0x8400e8089013a 0x26c47d4021809a 0xd6a044c1cd009b 0x8dc2dd83930206)) (q (w 0x48c0df8d3903b6 0x3cc2648081026e 0x24c224859f0137 0x63c293409d800e) (w 0x24c04e81a3154e 0x298200ec01d0042 0x8613887270236 0x27647a85c511e5))) (q (q (w 0x1c04982090042 0x27e421e8c4c815f 0x132405f8021062e 0x1a0c1b986310d6a) (w 0x17a434a83730b1e 0x74049815f015e 0x866fd8020815f 0x3b9c0698e2b1b95)) (q (w 0xc244178969026a 0x147c30f884f0376 0x23cc02a827d1202 0x20401088f71162) (w 0x57c00280930992 0x29c057859b003a 0x860578093010e 0x8442a80d71199)))) (q (q (q (w 0x1646ac40218126 0x2042278b3f0766 0x24a02ac8170992 0x59c02a81650576) (w 0x24c003801d02be 0x98202ac021091e 0x1ff43528615089e 0xe1c326837d1092)) (q (w 0x20b40b381650c62 0x15400e802102ca 0x7c18583168043 0x27e41d88417073a) (w 0x1a542648081017e 0xa2c41e405586e6 0x2be02a8448810f 0x840038093091e))) (q (q (w 0x4ec2e480e681af 0x24c2a68089009a 0x1c01080d7003a 0x13604980d7014e) (w 0x29c0b284131549 0x8400e804d015e 0x1e2478093000e 0x7647d85c711e9)) (q (w 0x860c4818f154d 0x224a026c0071139 0x1a543d3408982ee 0xb32049c4c10a12) (w 0x24c3928b2919e6 0x13428484c10896 0x10744968f1e8127 0x5f409684c50ae2))))))) (q (q (q (q (q (q (w 0x312c45640af8a12 0x27e206bc8a7113e 0x2e64166856506e6 0x1424394817d025a) (w 0x19e459c40e78982 0x3ee3878c05103e 0xb740a084510529 0x2a6c41480d31472)) (q (w 0x22b406b838302e2 0x1a54000889f01f6 0x229c451884d112a 0x39c44984c10a12) (w 0x35e0498007113a 0x20a416e89291121 0x3344442888f01a6 0x24c073889301ae))) (q (q (w 0x24e003889d0a12 0x228206bc88d1535 0x175c4cd40938126 0x20400388f11be6) (w 0x46e04980e78992 0x1ca4361412d8ed2 0x20242198638826b 0xb640338a4b08de)) (q (w 0xa5c14a87f1032a 0x9f430280d301d6 0x34b4466817f105e 0x3b441bf81b302e2) (w 0x3c5c2028c4b170a 0x18042ba88f70a12 0x4d448088f311f6 0x131409a80fb0076)))) (q (q (q (w 0x142400280930002 0xee09684490236 0x18e476185df0371 0x20e40af8e0680cf) (w 0x3e44f78081023e 0x41818da30a52 0x1c46b811b800e 0x8e40d08c02825b)) (q (w 0x2047208263045a 0x3cc09b825b13de 0x409688bb10da 0x1c18e80a5000e) (w 0x98c081837a825b 0x20409b81231c2a 0x46c45d89ef01e6 0x1c1f0886d0002))) (q (q (w 0x46e003812d11ae 0x31c413486490565 0x12449480d50e96 0x1584096c83905ba) (w 0x25744ac852904fa 0x152443f41358992 0x4dc57582390c4e 0x132409a88bb01e6)) (q (w 0x1408d886d0102 0x25542da80930076 0x3b4a09bc0070bda 0xc0c37c813b8926) (w 0x4dc4b186011896 0x24c01d811b12ba 0x1c46b800712aa 0x27bc040812c826f))))) (q (q (q (q (w 0x4294827d0ac2 0x1408d895d12b2 0x46e00389550b6a 0x16240c8832d1b6d) (w 0x3cc4f78e1506c2 0x15d4000811b1176 0x4dc46b800712aa 0x24c01d80070bda)) (q (w 0x1d2c10b8d368237 0x4b617e8c710f16 0x4de625849314c5 0x35c069880b1091) (w 0x4dc4f540d78d2a 0x368c07c817f01a6 0x14240b880d70606 0x4ec53140d78ed2))) (q (q (w 0x5c479241379896 0x4f618188cb0277 0x57c0bd8bf71045 0x5064c988cb1e4a) (w 0x4ec4628bf5026d 0x3ec06b813d0282 0xec18e80930ed2 0x16a206bc11b098a)) (q (w 0x1bd437c865d0926 0x25c430083031da6 0x35c3b480fb12d6 0xec08d831d098a) (w 0x4de3b4811a81af 0xc7426280fb11cd 0x4dc06b811b0076 0x3bdc0fc8bc881f7)))) (q (q (q (w 0x3b441c1846f15e6 0x18046258405170a 0xc142ba88e111ba 0x2c033413d85fe) (w 0x2e1476883830a2e 0x312c531840502e2 0x4f447088dd0c02 0x2e46c8509098a)) (q (w 0x3ea033c24f1791 0xec06b81370016 0x1122005c11b000a 0x2e08d800b0ed2) (w 0xee21e84450031 0x24c005848f00a9 0x23d439480ae8017 0x2be005800712ae))) (q (q (w 0x84c06bc70f0b81 0x1c4ab809312fa 0x160441e40fb8016 0x236c057800b1226) (w 0x255c07d876912ee 0x22fa057c00b000e 0x255c04980af0276 0x24c02a80070016)) (q (w 0x1a1468c400b891e 0x39c02640938cf6 0x39e1378b12815f 0x3f411c83110565) (w 0x242c052813515d6 0x9f44b186a5063a 0x2bc45d89550a52 0x1c040800113de)))))) (q (q (q (q (q (w 0x8e2052c04d0016 0x58454d88130c1e 0x3ee436869502be 0x1d2c0eb80fd1609) (w 0x3ec4888269048e 0x27bc04080a516f2 0x1344ac890b0002 0x124005852912c6)) (q (w 0xa4c0c8892901aa 0x22ec05782dd04fa 0x20e400388d7000e 0x1bac01a4049800e) (w 0x126003800b0092 0x2c003886d0135 0x215a024c049009a 0x2c003876901ae))) (q (q (w 0x19e45e940078092 0x303c153409b8d06 0x70c55d40a58dce 0x1da4052884d116a) (w 0x1a1c341846506da 0x37646b086790cfe 0x2c34a84c501e6 0x29602480070a12)) (q (w 0x380c04d818d1169 0x29407984c10d2a 0x1e024800b000e 0x252024c0bb01c9) (w 0x163c14d840f0daa 0x29c2bc869506e6 0x13204ac0070016 0x136003800b014e)))) (q (q (q (w 0xd7472783930755 0x14546cc89f901da 0x6ac02685090982 0x163c05385f7012a) (w 0x15e470083730312 0x1e34a800b000e 0x22b2005c2d31799 0x12d4250404d8dba)) (q (w 0x145c37c40958a66 0x29630b8be08137 0xd62057c6710941 0x2ab423b40d79a3a) (w 0x2584395899081f7 0x14bc28085688237 0x24fc482896e826b 0x1c3c691413792c2))) (q (q (w 0x21ec5d289248277 0x21ea09ec44b14f6 0x140c364844b1b32 0x3b6409e82f48283) (w 0x107c33586770dc6 0x38d40a3812f0262 0x15ac0bb86c9079a 0x4f628185670896)) (q (w 0x24f43b684650281 0x409e894e828b 0x4f62818567028a 0x25344088db111a9) (w 0x1a343518a3711de 0x140c345844b10f6 0xc0c5a841458d92 0x23b4407893b1282))))) (q (q (q (q (w 0x1a3433c814111a6 0x1ac42258e2710f6 0x1b8c16981450402 0x1b241e9813d0d16) (w 0x5d40bb856702be 0x1b8a09ec5030ad6 0x244452140c98192 0x112c49d82510192)) (q (w 0x1c41a88ed101e 0x32628186c90002 0xf5a0a0cb571299 0x107c53e81890356) (w 0x51653d84a3073e 0x51447781411021 0x4f4064844b10f6 0xb4c2b3817502be))) (q (q (w 0x4c417a8147025e 0x1b7c10d856b02ee 0x51636485030dc6 0x20440a0c44b0281) (w 0xb4c0a28e3511de 0x4f406486c90dc6 0x15ac0ba815f02ee 0x5020a2c5030ace)) (q (w 0x20dc40888b905ba 0x13ac0a384a511de 0x51433586710d2e 0x5dc0ba813d0192) (w 0x15ac0af85670d92 0x19c471b40c98a06 0x22dc00088b8827b 0x51600388988283)))) (q (q (q (w 0x43f741478002 0x51c44d4159800e 0x5a61c484a0828f 0x226a0bdc5310c49) (w 0x12d40b4417f8002 0x14c46a941698a62 0x2e641668185896a 0xd6466e8918831b)) (q (w 0x7c01180191a1e 0x5fc44c41ad896a 0x338c0008dcc82ff 0x6ee34184a08373) (w 0x351a0e1c6a71d15 0x19ac4e141c58d16 0x7be29580c883c7 0x2ba100c0df1251))) (q (q (w 0x7bc0c640af8cd6 0x3dbc0be87290972 0x8c1ed835919ba 0x7bc5cc8019003e) (w 0x1ca40be81850972 0x2563538094831b 0x1b7a101c6751839 0x78e10181e314b2)) (q (w 0x82631083951c91 0x84635385330635 0x1b9437386c70e75 0x88e03e88048427) (w 0x8b61bc85070905 0x31e211bc4010ebd 0x128211cc2490496 0x234a124c35b06ba)))))))) (q (q (q (q (q (q (q (w 0x23ba125c8d50002 0x1f842f3426180c2 0x1c49842638f22 0x63c2de426b8002) (w 0x21a4354838f0316 0x150c29e8f44831f 0xeac0e780d684ef 0xe3c3548863097a)) (q (w 0x22e4003814081af 0x9fe25c856e839f 0x3b4a0e1c5330385 0xa6607c828b8606) (w 0xa6e363870d1751 0x9f406c80e10021 0xaee22d8ec8854f 0x364161c45b08ed))) (q (q (w 0x8fc211815485cb 0x141c5cb423f8946 0x1c74299827e85eb 0x16ac69985a884ff) (w 0xc460bb8b9c8617 0xf6a18dc5010ad5 0x2972190c5070a02 0x42453c4323889a)) (q (w 0x1fa41ad832d8972 0x3bf40b280a28677 0xf2c1e883d70676 0xc0c3fa40a38fd2) (w 0x12aa19dc6a70ff6 0x12aa1abca970a8e 0x12ec4f44379952e 0x9416e886086f7)))) (q (q (q (w 0xd6c1ab437d96ce 0x1fa4353848f06ba 0xd6c08484a686af 0xe0e25e87e906ba) (w 0xe0c3548a631065 0xe0e1ab87f50a2e 0x128c07c8aaf0ff5 0x1fd43f4835b097a)) (q (w 0x3bf21c3c38306ae 0x292c3f784b918be 0x10341be824f0946 0x16a4195832f01f2) (w 0x197426f8d350566 0x18044d18ccf0cc2 0xd641a787db0b8e 0xf441e580a306b6))) (q (q (w 0xe1c1c187e907ae 0xde2051c3570fea 0x93e247835d06b6 0x20cc05186a31219) (w 0xe0c12786a90ff6 0x1fa41eb83d10796 0x2a5c25e84a68147 0xd741ad80a30676)) (q (w 0x2a5a051c48f0fd2 0xfbc3f3424f891e 0xf440518c4d02de 0x93c3f483cb07ae) (w 0xc2c3318474849f 0xd641d8433b87ce 0x8f4316434f86b6 0xc2a1abc5bd0b6e))))) (q (q (q (q (w 0x5643f943798f56 0x93c67184c7124a 0x1fa41e583d107ae 0xd6c1ac8f6c82b3) (w 0x5660ac87e90fce 0x93c0ac81b90fe5 0x1fa41e583d107ae 0x93e2988e0a82b3)) (q (w 0x279a1bec52b1c15 0xc4c17b438382fa 0x32217bc2c703ca 0x3c424443138e1e) (w 0xe360798d8a870f 0xe6603580750ff1 0xef66f180df150d 0xefe2ba8255191d))) (q (q (w 0xf86687801902b1 0xf962218e4f0046 0x3fa1f6c38b1a3d 0x291445681a1156e) (w 0x2921f8c8cb1282 0x10455b40a5872a 0x2402200c1230912 0x2adc42489c71186)) (q (w 0x19e420080d301e2 0x132c34781911556 0x100645689970102 0x1fd2097c12f09d5) (w 0xfc2202c10d021e 0x239a1f8c9410802 0x64452284019456 0x103e4a08e9f01a6)))) (q (q (q (w 0x1282200c0d30801 0x104e35485b7084a 0x105621084250945 0x2dea20ecdc91a31) (w 0xa0a210c6a9072a 0x644500897d06a6 0x10141b0897108c6 0x250420784af0082)) (q (w 0x1a544cc440587e2 0x1004522440f8912 0x10142318191081e 0x141c5c144019282) (w 0x25042578400880b 0x81c0fe83308803 0xb4636882d0881f 0x254c211c0071331))) (q (q (w 0xfc61f889410802 0x2462200c52b083d 0xdd41c34431871e 0xed42218ab8870f) (w 0x35ca219c3771422 0x1664455444d8976 0x49409080eb08a3 0x119e0c384d102e2)) (q (w 0x3c407587f3020e 0x1664093446f830e 0x11bc233810302e2 0x61c455818709a2) (w 0x119e2f98b94830f 0x114a237c105094d 0xe2400c448b8832 0x2b1c57b449199ba)))))) (q (q (q (q (q (w 0x1aa410289ff10c2 0x1a4c2bc8c171e1e 0x8165fd888f08f2 0xd5c1e4841b07d9) (w 0x294470843ed8b6e 0x18c40a08205118e 0x18c467684788927 0x10641f98f448933)) (q (w 0x14047a244d189c2 0x136e082886089b3 0x27a446444e78216 0x13e623886ab1396) (w 0x15ba27fc24103e9 0x50228ac415029a 0xdee27c88c906f6 0x1e3467f86bf16e5))) (q (q (w 0x1e2a27cc7a90f56 0x28ec599437986f2 0x232423881410d46 0x14fc24884a68283) (w 0x149e2318e2918fe 0x2182294c71f15c9 0x345408688eb1b52 0x1a8c428852714d6)) (q (w 0x272c45b88c908c6 0x2472293c6ab0282 0x311c6cc89a91d42 0x14245bb86750cf2) (w 0x22dc51d88c90e42 0x155635581411396 0x232435589cb1c79 0xa3445845638282)))) (q (q (q (w 0x158c5fa8d4f0e46 0x22e455485551176 0x50445b88af0a4e 0x5061bd88cb1192) (w 0x34a4087810d0491 0x1be42a8832e8493 0x196410d84fe851b 0x3d121bdc2c70cb6)) (q (w 0x7e46cd44ff82f6 0x22fa293c5e11792 0x15461bf838f1896 0x1a84567866f0d6d) (w 0x158e0f286108aab 0x231a2b2c4f90615 0x11146b345818282 0x97c5ef87748b0b))) (q (q (w 0xfec1b68f4484bf 0x162623184210862 0xd547258a0909b1 0x118c2c483c30d32) (w 0x8b47a244d9895a 0x1aa4052422d8d32 0x16262f58d9c814b 0x33b41c784d10755)) (q (w 0x58c79e83548b33 0x10ac22788051056 0x166423c888f017e 0x33ba05fc37306aa) (w 0x14fc7a245998102 0x33b42cc84450832 0x2fc5fd83c3111e 0x14ac11640bf895e))))) (q (q (q (q (w 0x11e45fd84990842 0x22ec25684d9118a 0x26ca05fc463017e 0x91c32a422d84ee) (w 0x11e625e8f4e8843 0x126620b81cf09a2 0x55405484bd0249 0x57c0b188050212)) (q (w 0x1344276842b0aba 0x3d1441584e3039e 0x126448b88bb07e6 0x5560b1855c8153) (w 0x1ba20a1c71b0285 0x2a44644499934a 0x105c24c40a98b02 0x180477a44998836))) (q (q (w 0x134628b8f4e895b 0x157226ccc8d1a6d 0x139c65d45818ec2 0x1c9c5ef8dbc8b3f) (w 0x387c020859e8b43 0x15ec34985e91b1a 0x814249859b08d2 0x50446381cf017e)) (q (w 0x13dc26885568b3f 0x2041d988bb0856 0x22dc41584bd1ee2 0x8141c7888f017e) (w 0x50446383c3039e 0x16965708f448787 0x161432d8e410152 0x2144393825f0b42)))) (q (q (q (w 0x73c10283c30bd2 0x16922e0c141118e 0x161432d80a9087a 0x73c10283c30bd2) (w 0x16022d2c141118e 0x10ac227880502ce 0x2eec45d85c11162 0x2fc45b83c3040a)) (q (w 0x17260a088c7039e 0x18bc11e8ec5111d 0x172432a83d30b3e 0x8142d2870d0bd2) (w 0x50446383c3039e 0x174625e84a28b3f 0x12442ff828b01f2 0x167c7a2842510a2))) (q (q (w 0x22bc2f485c90caa 0x8142d2870d1196 0x50446383c3039e 0x12aa2cfc5c11162) (w 0x1be428b84a5074a 0x22bc145830301f2 0x15e4317823d111e 0xf244ee86770d06)) (q (w 0x172432a85ff0b3e 0x1a4c2d2870d1196 0x73c10283c30bd2 0x17044588141118e) (w 0x14fc2a28f44874b 0x17a4508888e8b3f 0x231c0e782050786 0x59c19745a58282))))))) (q (q (q (q (q (q (w 0x31a425a81ee8b93 0x50446381cf1176 0xc0c22e88ca8baf 0x59e0b388af0b92) (w 0x10943838ecd09b5 0x21442488f450766 0x194428584b50896 0x31a42eb844b06ce)) (q (w 0x169405f84931176 0x17a44478bad0d96 0x73c10288510786 0x59c1d28141118e) (w 0x91c4478273100a 0xf0c2e088b1074a 0x50446381cf040a 0xd9c3838916817f))) (q (q (w 0x8160a088c7039e 0x22c410281671175 0x9c427388050d96 0x21445088273175a) (w 0x17a40a088c7039e 0x1c9c12f4167848e 0xd5472588ea840b 0x97e0a088c7039e)) (q (w 0x22ba0b3c167111d 0x2d6c45d43678606 0xf0e0b38bbb074b 0x59c5dd88bb1a1a) (w 0x22ba249c25f116e 0xd42273c65f1082 0x11d423b83df0056 0x153c32a85ff09ce)))) (q (q (q (w 0x160429088c10856 0x117446584931856 0x22ec2f4857b0786 0x97c45b81671776) (w 0x3d1405481ec84bf 0x16842c2865b1c82 0x59c12f88b10e4e 0x59e34988510bd2)) (q (w 0x114c084859f1785 0xcfc5ef83350e52 0xf3436486e70dbe 0x231c0e7885107a6) (w 0x7b605488b10282 0x11e212fcbf51195 0x21447a284910832 0xcd60a088c7039e))) (q (q (w 0x201437383370439 0x110c223867d1176 0x1a4c0f6833513ba 0xd5445b842b02ce) (w 0x50446381cf0152 0x17fc5a48bf483db 0x42465d825e843b 0x2fc0e78639186a)) (q (w 0x59c0a088c7118a 0x50446381cf08d2 0x17741fa83351162 0x13fa0f6c42b03da) (w 0x12d439481ef0b96 0x97e0a088c7039e 0xcd60e7859f08f1 0x21442488141118e))))) (q (q (q (q (w 0xcfe0a088c7039e 0x23c0d9807f0c95 0x232c17486010b56 0x1b9c45f8da5033e) (w 0x15e42c987110072 0x172c201867d0ae6 0x23142fa89dd06de 0xe634980bf02ce)) (q (w 0x9740b980990431 0x23e458885117be 0x2a0c0178131183d 0x18ec123859f02e6) (w 0x232c2ee85f7043a 0x214404789d30dce 0x22c405f8167118a 0x231c0e784690d26))) (q (q (w 0x20aa017c6c90282 0xbc4028435066e 0x97c45d8039067e 0x231c0e78355116e) (w 0x22c40b388c50282 0x4244e3402f83da 0x23e25e807d0073 0x22c42ae8163100a)) (q (w 0xbc41581cf09da 0x22c2017c141118e 0x50446381cf011e 0x23140178435100a) (w 0x4340ac402f82ce 0xecc68e84a300d2 0x23e0a088c7039e 0x22ec25a87290621)))) (q (q (q (w 0x231c0e781ed005e 0x79a017c8b10282 0x305c0ac40998212 0x1a2402d80cd0126) (w 0x27747a28469163e 0x2d242bc85bd0c42 0x59c4628693071e 0x50446381cf0d4e)) (q (w 0x13bc4ed40938d8e 0x231c25e81ce819b 0x317c06641318282 0x18d445b855b0aba) (w 0xbec36a832f06aa 0x17d413b87091566 0x1a9c24788c11166 0x1b1c0e188bb0c06))) (q (q (w 0x2d2445f821d1196 0x231401781cf0bfe 0x3360a088c702ce 0x13b438488a50dcd) (w 0x1b1c2ad855d0a2e 0x1c242768b0e82e7 0xcbc16982fb0426 0x3340b986350662)) (q (w 0x1b1c353831d0d26 0x87446581c31176 0x231401781cf0bfe 0x2d6c0a088c702ce) (w 0x87446581c31176 0x59c01781cf0bfe 0x23aa066c141118e 0x73c23183551886)))))) (q (q (q (q (q (w 0x5ce0988141118e 0x59458585171b55 0x5cc45b86a71056 0x50446381cf005e) (w 0x10fc04741738262 0x214413b8f450922 0x1a4c61688050262 0x59c462802f0d8e)) (q (w 0x73c0b98469017e 0x1a0c4ee8141118e 0x16a2047c69302e6 0x115433184a106fe) (w 0x57c5fb875282e7 0x1c3c17d8d21030a 0x23c45d81c30422 0x59c462802f039e))) (q (q (w 0x23e0a088c70126 0xe3c2bc823d0b79 0x24e314862d0d52 0x67e2518299115d) (w 0x12b20f6c3670df1 0xdfc1c788bf06ce 0x232c0f68517033e 0xbc09880cd011e)) (q (w 0x231c0e78167118a 0x73a017c0bf0282 0x12f40a088c7033e 0x145c0a088c7039e) (w 0xbc45e81cf0aa2 0x3bda047c141118e 0x23c0f640cd8096 0x17fc1d48a84811f)))) (q (q (q (w 0x73c0478bf5071e 0x231c31888af0606 0xe3c2e841318282 0x18c40e7808f17ea) (w 0x4c428b8141118e 0x3e41d482b68263 0x17fc45783030262 0x18c40478bf5071e)) (q (w 0x23e0a088c7039e 0x5044638109039d 0x12bc714822c8263 0x50446381cf08c6) (w 0x67e299813a82cf 0x2d1a0f6c9c9117d 0x19c424f83ad07f2 0x22fc1bf89c88433))) (q (q (w 0x22f405f8cbb094e 0x73c25e86a7005e 0x231c04788cb0262 0x2a443d421d8282) (w 0x8b603b8d768153 0x73c37e80a90431 0x1b1c0178141118e 0xe3c0f640a98ce2)) (q (w 0x8b405484a306fe 0x87423584691e8a 0x2fc42885ff082a 0x12f4318802f117a) (w 0x23c4658131039e 0x2c5a054c141118e 0x22fc4e4882b09ee 0x128c17d837f071e))))) (q (q (q (q (w 0xbc45e80bf0e12 0x73c25e86c70d4e 0x232c0988167116e 0x2a40a088c7011e) (w 0x23c2a388ca8153 0x50446381cf0152 0x245c120813c8153 0x8443878707178e)) (q (w 0x12f405488bb0386 0x50446381cf10a2 0x4c404788cb0d8e 0xe3c09d83a48153) (w 0x12f42a384a30712 0x23c46581310152 0x18c40a088c7039e 0x4241f7888e811f))) (q (q (w 0x50446381cf02de 0x23e04780a99162 0x320209dc8eb1b4d 0x5c67e413d8d4e) (w 0x5e0b088c11166 0x112c25a89170acd 0x231c0e788bb18d2 0x59e04788c50282)) (q (w 0x230419580170f05 0xe2428b816702c6 0xe3c45f860d0de2 0x5e0a088c7039e) (w 0x120c248839b1505 0x22dc52184631c52 0x231c0e7839110a2 0x5c05441ed8282)))) (q (q (q (w 0x4f446540179056 0x231c0e785ff002e 0x145c04788c50282 0xbc45e80bf1392) (w 0x73c1c788bf06fe 0x1f4200bc141118e 0x22dc27684af03da 0x59c0b18b0b0ab2)) (q (w 0x50446381cf0712 0x22dc0b18b0a8153 0x167c29a8e291176 0x73c41580170152) (w 0x5e4028141118e 0x1fc32a82bf03ad 0x17fc0d9888f04e6 0xdfc05f89c90b5a))) (q (q (w 0x73c1c788bf0aea 0xbc45e8141118e 0x23c4628017089e 0xf2429a8166802f) (w 0x50446381cf1176 0x5ec2848d1e80ff 0x5c017807f1e8a 0x2314634844b0bae)) (q (w 0x73c45d84b5011e 0x134203fc141118e 0x5c6a880a9897a 0x1fc0e78e29116e) (w 0x136a05fc141118e 0x20aa0b3c4a318ca 0x14fc0b340bf817e 0x231c00b833482cf))))))))) (q (q (q (q (q (q (q (q (w 0x2fe05f817b8282 0x128c0f185ef0b3d 0x23140a088c7039e 0x20120ebc017011e) (w 0x20ac0398b0b02c6 0x73c09884a30b3e 0x504463807f002e 0x290c231813a80e7)) (q (w 0x231c0e78073116e 0x2ecc0eb40738282 0x88c084811f075a 0x20ac585815f02c6) (w 0x3d142228e29116e 0x5c0e7807302ce 0x231405f88b10e4e 0x231c017807f011e))) (q (q (w 0x231c0e784bd0282 0x231c0e780a90282 0x5ea00bc0170282 0x4f200bc0170792) (w 0x2f8a017c61b0a86 0x5c464407381e2 0x1fe35484a4802f 0x13aa047c7310809)) (q (w 0x3892054c4830736 0x1c3413640bf8d9a 0x38dc1208ab28263 0x1c3409dc6c70e06) (w 0x37fc243413d8d2a 0xb1c106823482cf 0x19bc3358cde82f7 0x4de09b8990839f)))) (q (q (q (w 0x253a0ebc1590fed 0x4d20f1c93d0002 0x11141da413582e2 0x192106c36d03db) (w 0xa240ac4065820e 0xa7c34d81ab0546 0x866284846c8357 0x294a0e2c7230389)) (q (w 0x14b4189421d8d3a 0x9062678cfa8447 0xbc2041c16f0105 0x1304504425d8d32) (w 0x9b60be827e84bf 0xc8a13bc46906f9 0x11ac237417582ea 0xa6625a843084ff))) (q (q (w 0x126215bc68b0a51 0x173413142bf8a86 0xb1e1ca841284c7 0xdea124c6a90491) (w 0x273c27e417b82f6 0x156053805485d3 0x35a053c3db0359 0x133c17940d78316)) (q (w 0x6b60f082388317 0x10ca0f0c4bd0241 0x6b4779423980f2 0xbc635083ec835b) (w 0x64a153c005054d 0x17144b7419382ca 0x34141d842f392f6 0xc4e06981d700ba))))) (q (q (q (q (w 0x49c189823917fd 0x404081251e66 0x22ac0be84cf00c2 0x171c4bd43138002) (w 0x403083239322 0xcde00088aa866b 0x16fc5d28cc102b1 0x446489910346)) (q (w 0xcd42bc83370102 0x37c49488e4866b 0xcd447f884711a2 0x1845ff80010626) (w 0x34c21c43138002 0xdfc1b08a0b1c5a 0x4fe1898f71027e 0x22aa189c36f0b11))) (q (q (w 0x29a09fc001027e 0xa6405283fb06de 0x449940a58c62 0x23b409f88ee8533) (w 0x15e44ff433591fa 0x3bc14f433f8d52 0x17a45f58ba886ab 0x24d21b3c6930e4e)) (q (w 0x39a21bdc001000e 0x22aa1bec07d01e6 0x14bc18d4145828a 0xe6e15f856e8637) (w 0x9f40be8a5f11fd 0x1fcc01e8b00874b 0x44c0628dbf00ba 0x31639786ba807b)))) (q (q (q (w 0x15342e1811b17cd 0x3146d189988237 0x28ec2a684cd02d6 0x31645584fb11ca) (w 0x15f20b5c5d91155 0x8e446483a51e66 0x24fc04084cd0bf6 0xe9412c4239830e)) (q (w 0x25bc01e811b1696 0x13340c3893f0472 0x1cac5f888e512f6 0x22ac4a8816b17ce) (w 0x1a8c5c3403d818a 0x1f6201ec0c5007a 0x14046cc40c5951e 0xb14737411b88ca))) (q (q (w 0x26625e809882d7 0x61e01e813f1329 0x24a433980d31675 0x23940b781eb05a6) (w 0x147c44482b91192 0x2ffc0c389611332 0x265403088ab0102 0x23fc09988e48473)) (q (w 0x61c4b083230472 0x8e64cc899500c2 0x25841d2cdc5108d 0x28aa1d4c999030e) (w 0xae40c888c910b6 0x22ac138808103ba 0x2654030888905e6 0x5bc54988aa8787)))))) (q (q (q (q (q (w 0x61c4b0861f05f6 0xea447f88e50786 0x7ca11cc9990472 0x115c33980f9086e) (w 0x1cdc45589990a3e 0x61c4b088470472 0x258422b87148473 0x15da1d4c0d3030e)) (q (w 0x11d41b18dbb1a6a 0x39ec1e387bb0f16 0xb5416d87450e96 0x2af406c80e11cc2) (w 0x9f449389871456 0x6440ce88c916fe 0x2cc40fa8bad03ba 0x115c44485170a32))) (q (q (w 0x1a940c389610dd6 0xbcc6f482390c2a 0x26540308bff0102 0x25846a8884681b3) (w 0xd421e1c8ff030e 0x11d456180dd07be 0x208442384f70e82 0x115c07c82cf859e)) (q (w 0x15ec4c385190752 0x61c4b0851d01b2 0xb3a1a8c8ff0786 0x14641d48457130e) (w 0xf0c28e80d90af6 0xb3e47f818712c2 0x6945808a150305 0xb3c4eb810700ea)))) (q (q (q (w 0x3641a88e2d06fe 0xea411c83c30a3a 0x23940c3896111fe 0x72417c8aee81b3) (w 0x298415c871b00b6 0x222419182f30102 0x1c6c18a8c08834b 0x60c4eb42cf84e2)) (q (w 0x6941d48889059e 0x2654030823901b2 0x20454c85fc8307 0x2ffc138871b0c2a) (w 0x265403081a50306 0x3640f980d90472 0x4b206cc8ab0752 0x1504381412d9a6a))) (q (q (w 0x61c56841838d9a 0x8e667a80d8834b 0xae44bd85c312dd 0x26444448081166a) (w 0x3640a08a3b0472 0x50645581a504b2 0x50439c869f1665 0x69406c8a3b030e)) (q (w 0x8e45a080d88473 0x5041d288fe8473 0x28ec11c86b31332 0x61c4b080d9034a) (w 0x3a1c34389bc81b3 0x24fc26480ff13ae 0x2e4a0a0c8ab01b2 0x28aa039c0730d0e))))) (q (q (q (q (w 0x12aa0c3cabd1236 0x11a4354853f083a 0x42c08287f2834b 0x3fc44184508473) (w 0x2542167c0f30246 0xb3c07981090282 0x57c19841418992 0x1960b68064859f)) (q (w 0x3644a881090a95 0x208217cc141127e 0x35ec4b088ff0f82 0xfbc4c8817102de) (w 0x1fcc1c884a30a2e 0x3bc11c84bd01d2 0x50449f80d912a2 0x13dc21585568647))) (q (q (w 0xc8c5ea89610766 0x128c28b88470102 0x12f407487f30722 0x3644a880ef0472) (w 0x50617c8141127e 0x217a11cc6711d25 0x2f1a17cc10b097a 0xc8e25c810508d6)) (q (w 0xde21a8c1411155 0x171464d43a5946a 0x39643b78ec88753 0x199c22c845b078e) (w 0xf1e1fa85928787 0x16ba1e6c6c70e79 0x1d22112c221044a 0xac1b543018602)))) (q (q (q (w 0xaee33382ba86d7 0x2a4a1edc4bd0071 0xf4c05f43ed8e36 0x39b407487f8817f) (w 0x2dc0a780970116 0x91419c830d016a 0x39c44d40b590d2 0xbbc03e80b5016f)) (q (w 0x10ac0af8d5111de 0x15640b188110aae 0x39620a7c94309ee 0x267c37982e10816) (w 0x197c22c83df1252 0x155c06f8ad708fa 0x2dc45c043d389ee 0x20dc0a7835087bf))) (q (q (w 0x365c14382d0829f 0xfbe177835085a3 0xb441868a0d1135 0xb4603e886907de) (w 0x35ec79981591299 0x253c5348cf51aba 0x2a5a0acc07d02de 0x5bc78d84cf1aba)) (q (w 0x39c586835087f3 0x4c43481ab1b2e 0x69c18641ab81de 0x25341f783550356) (w 0xf7c1a141a790d2 0x91413a844f016a 0x6ae0b7807d10d2 0x54c2728d65016d))))))) (q (q (q (q (q (q (w 0xb440dc40b782b6 0x1ccc056808d087e 0xc5419c830d016a 0x3a43fc8097016e) (w 0x6ac0d38a971cda 0xdf40ac86ab07f2 0x21a4122816f00fa 0x8140f88b6a811b)) (q (w 0x25e13882ef0d2e 0x21a417787271ab6 0x2d63928a80815b 0x2de5cc892d19c5) (w 0x16a20a9cb81002d 0x142c6714159881a 0xbbc00b415b8a06 0x14b429b8ce2834f))) (q (q (w 0x76c58383b28357 0x16ac62581b306fe 0x170c300889b0102 0x1c0a041f18aea) (w 0x9dc127801e8283 0x91627b893e840b 0xb14377879102d5 0x93e003829882d7)) (q (w 0x1ca13ac3bb16e5 0x1ce34e8117022a 0x33d45a087231321 0x45e0368d78822b) (w 0x45c13bc10303ad 0x254406c893e8533 0xbbc04b834c858b 0xb4629e80be812f)))) (q (q (q (w 0xb1206cc00101b1 0x441a430d8976 0x29ec0eb4343906e 0x6d45648230869b) (w 0xd5618482290c1a 0x18340da8c4f0461 0x24ea0dac3090452 0x229a114c0070002)) (q (w 0x37dc45340ff81fe 0x21ca118c4bd01a6 0x2f2a1becad708aa 0x9f44d682b5044e) (w 0x145c1e98992844f 0x25fc25384a30d4e 0xeee56b8455123e 0xf7e0da86ad1495))) (q (q (w 0x25dc1ef8c351325 0x2b5c32f845906fa 0x24a40ff884305b2 0x25fc1ee82311456) (w 0x8a44a6827d123e 0x1a9c65382d08463 0x107c53e896a87bb 0xf4c1ef851706c6)) (q (w 0xeec24883dd1326 0xb44bb822701f2 0x7fc16c837d06c2 0x197c22d84590322) (w 0x2b5c515892908fa 0x25fc3f480df09ee 0x253425e827d123e 0xc7411888430452))))) (q (q (q (q (w 0xca443c81d68463 0xdf625e810b020a 0x219c49440ff81fe 0xdcc240896b0752) (w 0x34c4bb869506c2 0xeb420c8d0e8777 0x128c10183bb13f2 0x3fc194806d0722)) (q (w 0x1a54714837d1986 0x253425e82311276 0x14f420f40ff8452 0x3fc4c842038d4e) (w 0x264207fc115131e 0x2642118c95d031a 0xdf64a683298452 0x41c4e342318462))) (q (q (w 0x3fc11843bb80da 0x28b207fc115131e 0xbe40eb42318a0e 0x263a17ccd5d1d62) (w 0x43438343298652 0x7cc041827687bb 0x9de14f81a10107 0xdf608a837d131d)) (q (w 0xbe21efcd5d0531 0x15721f7c4bd02de 0xfbc00b43f98812 0x3fe1be80ff07df) (w 0xa7a17cc4bd05f1 0xbbc63989e11822 0xae604082b886fb 0x2382201cd8900c1)))) (q (q (q (w 0xa0472d40ff81fe 0x10161c78d1c8503 0x12d422587310621 0x102e1b08e4c8623) (w 0x104e41b813f1069 0x8c220cc3590755 0x50445542318982 0x12aa0a0c951058a)) (q (w 0xc41e844318922 0x7de76d81f68063 0x250a1bdc37b128d 0x93c4a2426b84d6) (w 0x131c25d824a8867 0xc36263830c886f 0x10e639084b703dd 0x250a228c03d12c1))) (q (q (w 0x10dc47244578002 0x10dc59388e4886f 0x12ec1c782f0886f 0x2bc35d86fd05e3) (w 0x12ec1c785550cde 0x11be554846d967a 0x31223cc17f1155 0x2b6c00b40c58896)) (q (w 0x1cb438f88fe8927 0x127e06c89528933 0x127c237863115fd 0x1fd2237c49f1096) (w 0x34741d9806f002a 0x11bc4b183fb18a2 0x22b424f838f0976 0x1a8424f84bb1742)))))) (q (q (q (q (q (w 0x1bc555894080df 0x1464495406f8d42 0x12ae1288ab488df 0xec42dd819b0765) (w 0x3f4014874a899b 0xa4c14a856118e2 0x1456582b51d56 0x37f449f40fd84fa)) (q (w 0x1a2c16242b59552 0x134c15a8471164a 0x37c54e829489a3 0xa9e02382a689b7) (w 0xc0c6d18ad3052e 0x38ec26844e584fa 0xc0c04d84a089cf 0xacc15382b089df))) (q (q (w 0x6cc63142a784fa 0x13ee6d18ad301f2 0x7640c888d10525 0x1ae408281d700ea) (w 0x351437e84a1094a 0x9f4350806f1966 0x1aec3458671086e 0x2cf43378f0f097e)) (q (w 0x37742d9856280df 0x72c2dc44fd9716 0x5c350835709fa 0x10dc375866f1746) (w 0x19bc56784508397 0x34a227ecb3d0d16 0x3c141ad81050136 0x17fc32384ef0b66)))) (q (q (q (w 0x1bc18181cb09fa 0x19bc3388f0f058e 0x5c25f8b3d0d76 0x134421b86a109ce) (w 0x19142cc406f8fd2 0x134425f85550d76 0x2e8c15a847108da 0x23c204dc4d1097e)) (q (w 0x26c03787e910d6 0x1c5c178406f89a2 0x2e8c337806f1a9a 0x134425f8b3d0d76) (w 0x24c2037c2b508e2 0x28c0dc409b88ae 0x142400c801f0046 0x42463540a38a16))) (q (q (w 0xad65d78bc48397 0x4ea037c06f1155 0x37f403742c78e16 0xbc66428d1c80df) (w 0x10de1c98baf0761 0x133222bc019166d 0xf82027c04f00b6 0x128a1f0c023003e)) (q (w 0x107420a446d883a 0x6ec2364395872a 0x23b400088ee8377 0x107600f8456882b) (w 0x14ea22bc4bb1135 0x250a236c7b702b6 0xd62266c93101b2 0x120c6d384eb018e))))) (q (q (q (q (w 0x139e55582c489a3 0x67c0e182bf0a29 0x1d1c01e44ef8a66 0x27140b883de89fb) (w 0x1c8406443df802e 0x11ac08684a489ff 0x1a8c4f2803c8a2b 0x214c39182c48a53)) (q (w 0x214c20a452f8d76 0x1aea297c52f11fe 0x383420a454b8e72 0x75a2a8c8ff0d16) (w 0xf840868a6500f2 0x345453584a70a7e 0x1a8c35b8671015e 0x1aec3918d4d058a))) (q (q (w 0x154408a8c4b06fe 0x1aec391806f12f6 0x1c8c297896f0aa2 0x7c203cc5510d76) (w 0x1aec39c8e0f0002 0xc7431886eb09fa 0xbf4180452f80f2 0x2fe35380be8603)) (q (w 0x141434a80a9090d 0x2fe400b40a98d92 0x23c22082cc8aa3 0x23e18e80890636) (w 0x30a1e7c3cf0739 0x29544558457098e 0xbec4d640c39156 0x115e23884788883)))) (q (q (q (w 0x30c4548c35028d 0x23a0a3c8ad1156 0x226c09f88990982 0xc4406188a90e62) (w 0x226c06c8144811f 0x22a40a2889a8623 0xcde44d83370186 0xe5c2518d1d1ad5)) (q (w 0x10f419b84bd0712 0x30c45483110a8a 0xe2425e81ca8623 0x72e1c481ca866f) (w 0x11dc0af80d303c1 0x269c07c8db30ab2 0x227437b899f1122 0xd1a1cbc147011e))) (q (q (w 0x57c1a5c34b16a6 0x21342c68db30ab2 0xbec4558631063a 0xe5e047889d072e) (w 0x1e343a180dd06c9 0x37622d82bb0ece 0x36ec06982a9002d 0x6dc0b780dd08ee)) (q (w 0x16346d988911052 0x228c44a85a31156 0x123c318831d109a 0x23c44e851b0c16) (w 0x51c1cb86ed0de2 0x45c75887e681bb 0x5c25e816f1aba 0xaee4488acb0553)))))))) (q (q (q (q (q (q (w 0x51c1cb86f101ba 0x155c21580d681bb 0x20a427b82bb0de2 0x16dc56f86830366) (w 0x374450838f0d52 0x51c047889d0bfe 0x32ec11683da81bb 0x227a15dc10910c6)) (q (w 0x22441b38e5906c6 0xd840c881ff05a6 0x2bc414a86ad0dea 0x199c32f845908fa) (w 0xaa456b80df1156 0x228c44a82bb1142 0x13dc06e8147109a 0x11e4414808f113a))) (q (q (w 0x3194268408f88e2 0x1f4416686c90a7e 0x226c23184af1c52 0x22ac0a282ab0d2a) (w 0xc440478899109a 0x128a06ec0c31152 0x12bc0e54145821a 0xe3c25e81ba8397)) (q (w 0x2d2404984250d52 0x30c4548d6d1b12 0x6ee0a386eb01ba 0x395c19782250f05) (w 0x1bc45442258de2 0x388c38042bb9142 0x151c3d843118c3a 0xd9e26e89da86cb)))) (q (q (q (w 0x3c166849118d5 0x15141664397909a 0xa261448016884b 0x13463048c6f0c79) (w 0x15564c38007126d 0x2b022abc2410431 0x158e73a899f0b4e 0xce45318a8d06f5)) (q (w 0x203a19cc48f05f6 0x376c19c80e71a16 0x41778277106a 0x1ca404d851f0c62) (w 0x3e44d542ef891e 0xb4c5ef82950a46 0x342c40780e704de 0x443280d3106a))) (q (q (w 0x20404d851f0dd6 0x123c003801702de 0x117c427860681cf 0x125c4d58a0511a6) (w 0x20c07c80270936 0x9e28f863103e6 0x298c469861f06f5 0xbbc01380e705f6)) (q (w 0x1ca404d851f0002 0xafa013c48f000e 0x5a041c26d0e3a 0xa8400b40e7833a) (w 0x7ce1528016833b 0x5a150c2a3002d 0x3cc00b42a385ce 0xa7e14f801681e7))))) (q (q (q (q (w 0x5a07bc28f01ed 0x3b400b40e981d2 0x3be077801681db 0x5a07ac0f5002d) (w 0x1a7400b42a58d2e 0xb9e34d8016857f 0x5a0d0c1a1002d 0xbac00b4287850e)) (q (w 0x68e0d1801685d7 0x5a0d8c28f0361 0x275400b429d853a 0xce65ac801685df) (w 0x5a22fca67002d 0x203400b449796ce 0x15ce55d80168a47 0x5a2bbcbb1002d))) (q (q (w 0x304c00b457d976e 0x162665780168b03 0x5a2c6c9e1002d 0x376c00b45999aba) (w 0x168648480168b3f 0x5a2d2cd11002d 0x16fc00b45a79d1a 0x118623080168b5b)) (q (w 0x5a0e6c1cd002d 0x18dc00b45af9d62 0x16f67a980168b67 0x5a2dfc28f1e19) (w 0x289c00b45c19722 0x18e03180168b93 0x35c2292c525002d 0x321c00b45cb851e)))) (q (q (q (w 0x174632980168b9b 0x283a2cec59d002d 0xa3c01a45d7851e 0xa3e1c68016806b) (w 0x5a1c6ce83002d 0xd4400b421d843a 0x8e611c801686a3 0x5a13bc277002d)) (q (w 0x53c00b42f985f2 0x25e04b8016829f 0x5a056c0ad002d 0x50400b408d811a) (w 0x1ce03980168283 0x5a2eccbef002d 0xdf400b42b98572 0x24f40378934802f))) (q (q (w 0x56c3948d5486fb 0x15b22edc54d13e6 0x2da2b6c43b0a72 0x1ca42ed856d099e) (w 0x15b616280b782ee 0x1a9438483cd0e09 0x16e45b083e8879b 0xdf4000894687d3)) (q (w 0x1c3c25a84ee8bb7 0x10ec1f244ef8422 0xf941fd80be87cb 0x2fe299856f1b3e) (w 0x3d3a2efc51f07a9 0x1a0c61e45e18a8e 0x179e1c786a90942 0x29e053863107c1)))))) (q (q (q (q (q (w 0x17ae1c88d270e25 0x3c5c07587e906b5 0x3ac3f483ca8be7 0x97c33585eb1e2e) (w 0x12d4221836d08c6 0x2efc00f42318462 0xdb61c884b50e0e 0xd64389811316e9)) (q (w 0x118c25a82050be6 0x1fa40758f170462 0xd64085836c8227 0x1fa4089866b0906) (w 0x118c25a8f1701d6 0x1f443f941138462 0x19ac102848506ea 0x8c42318113090e))) (q (q (w 0x32c2754205896a 0x814011852b083e 0x121c335866d02d2 0x118c25a82310226) (w 0x14041ee80228197 0xc2089c0cb0a0e 0xc624083ad1d9a 0xd320b4c0ff11f5)) (q (w 0x2bc018848906ea 0xf841f284910a62 0x140423184b50fd2 0x81608980cb0a0e) (w 0x118c01889bb07a1 0x2222018c389015e 0x14c453d80310a12 0x12d406581130896)))) (q (q (q (w 0xd6c20c4031840a 0xc400f83210032 0x141c08982050896 0xc625a80cb0a02) (w 0x2be281850b0921 0x32e6e581a90935 0x8d2089c2831265 0x10c41d18b6115c6)) (q (w 0x269436686cf094a 0x6a635387050dfe 0x1c8c24985d10b01 0x9c4a04205834e) (w 0x81449e81eb0fae 0x24bc0d388651276 0x1c9c0b78096804f 0x2264013c865004e))) (q (q (w 0xe541ab4097891e 0x25c1f7892e83d7 0x1b3429e86fe812f 0x1c12542058d4e) (w 0x235211ac48f0463 0xc8646b88d30062 0xc8411ac23511c9 0x2e6406483e0869b)) (q (w 0x9c4064c4b5030a 0x135c29a8bdf0692 0x235c05b872910aa 0xd3447280d91122) (w 0x87c1828309119a 0x19ec0f940b785f6 0x14cc1cd41858cd6 0x9b41f98382843f))))) (q (q (q (w 0xf9c1e1426d8a66 0x2e6a1a4c47708fa 0xd2e393834b1442 0x38f2180c3011ddd) (w 0x25121a6c94f14d2 0x27a44a9852f00c6 0x253c037894714d2 0x18e1a6894d08e2)) (q (w 0x29a435d84db106d 0x2544031827d129e 0x1540f8894480c7 0x3a5c4f4894d12a6) (w 0x2544031892f1dbe 0x23544a7806f128e 0x8bc56540559136 0x3d1c4a840638456))) (q (q (w 0x7c644d895310d2 0x2542117c2890541 0x226c2d683990a4a 0xc541f6889a869b) (w 0xdb64a688ef02de 0x20c4010822d0179 0xfd420b841c817b 0xdcc34c858f0762)) (q (w 0x8b423286830992 0x2f605e88310042 0x141c7278c3f07c1 0x1b412e83730236) (w 0x2f41c3883103ae 0x8dc6990992 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(2,67),(3,139102516093015),(4,32040223829836485148057604),(5,9335151509363248554045),(6,1004372544080191591),(7,1108005919353659542),(8,212945636320753039272520499204),(10,1040455223477985427),(11,631425893596726662731962417204),(12,119860593524869),(14,8855473088856117289024),(15,119860593524871),(16,15369674915),(17,119860593524883),(18,80273342496796),(19,76472454251958078204969012),(23,1148557009375387855),(24,15101255893),(26,9372085527150213128245),(27,9002984002601856114836),(28,118761685786760),(29,132505782591621),(30,16913473761),(36,3099179117818564100100),(38,139649251549247),(39,8523377665533124206727),(41,77078356160951919358484642),(42,14362280022),(48,66527433515093),(49,61026586763311),(50,9933299847),(51,38387859393796452441923629),(55,2040039),(56,118761685901447),(57,959349742952816692),(60,9187451442786443714624),(63,8523395679932775022742),(65,9408852906269715587265),(66,508963938873499696),(67,1080990362527146012),(68,123706333732928),(70,963876432860856372),(71,132504104534101),(73,9372026984762030350542),(74,1148541614467727558),(75,9335133481768787279924),(76,14429618321),(77,1139533865390080096),(78,8486529200182671515712),(79,9445881516149313994914),(80,1099004218328096973),(81,76472860120873842840051777),(82,1085494519159070935),(83,1013429777355882700),(84,5131999341297973902823682334802054),(86,9335137986467926294580),(87,9335065932723656384674),(89,508960089374457885),(90,9335137999664482885840),(91,572023679572500527),(94,15369674963),(95,9445881507353825304736),(97,16711688360),(98,77380144799408471955210376),(100,77380587588825184741286048),(101,8522967770889374326806),(102,32039153918684608174850087),(103,623995532539951399431013286036),(107,1040449725517136039),(108,712789),(110,16174817448),(113,9408979020804116955332),(114,3099179116718851145732),(115,95119098552372),(116,10000425012),(118,117107988783156),(119,10000310324),(121,14295408692),(122,117107988668468),(123,954845044417790005),(125,414377898989232148),(126,262473816915472123455556984870),(127,16107708528),(137,68916593605952107541200932),(138,16711688304),(139,14496825479),(141,131956765106389),(148,9002997515050206584980),(150,144296839149656702550584573363150118862852),(151,9224371956933029675155),(152,1148557009375371469),(153,8522967772538641850423),(154,1013430327178862800),(155,9297771564278299230292),(157,633902378470275654318923940002),(158,631425893670518139329705582754),(159,123703179010133),(160,138552827387956),(161,9408965510005369061569),(162,999917878962077843),(163,12953387134),(164,1008859097451700277),(165,571992890830938144),(167,8265105167024954974260),(168,8264573726323926016020),(169,869298643609600052),(170,436899746758762513),(171,69826370822199),(172,4058752127208774164559),(173,9335065932723589333078),(179,73752592523266991143714902),(180,16107044928),(181,4538376475924081524780),(185,609133602681357481412095959123),(186,123709823836305),(189,9445818447611515347106),(191,139102583947432),(192,572010485164728352),(193,1153061708849963198),(194,135800693096500),(195,262463237633904823839481896966),(197,1153060607929041064),(198,139103322169537),(199,15503482966),(201,2292174757820739149429402396712989),(203,1248986026960004440160805156375748569702187052),(204,1315106069726666756),(205,1076480171736342663),(206,1098981675118133300),(207,77078356133924276428005582),(208,92919806599220),(209,125905424130100),(210,8523413695980551848104),(211,139101174472756),(212,5192928280801425454348516537417878),(213,9408852910117939150934),(214,18611342099260499994968268333807779889),(215,140200551743650),(216,1026915284114505781),(218,572013781216280623),(220,9335034403677772824780),(221,118210453373033),(225,1148557009174143191),(226,139104932782273),(227,97311141625888),(228,126455515504774),(229,14430150863),(230,1008923427472744500),(231,1148552611329007782),(235,131951194325124),(239,680113367083835445),(240,118208238633108),(241,1139547059529613432),(243,118757323341969),(244,118207567528072),(245,42207978933217037973738365563770028200),(246,1085486271211012232),(247,9445872500154771898583),(248,963876433867817046),(249,1098976176620339252),(250,102266259734690),(251,17614238570642527759756376763237924892),(256,382838957366747165),(257,1148538315999994006),(258,1153061708313092311),(260,1148544913740849359),(262,1085486271747956872),(263,136349576364152),(264,1148557008301646014),(265,5132063721736688662495436910100668),(267,14647106643980540108804),(268,1139534415615606868),(270,117110606028852),(271,77380661308242536896782496),(273,1148557008301678808),(274,4504923411990770345786010889291210364274606109),(275,17614360195764928077464281604348329988),(276,1139542655241158743),(279,1098981673104728116),(280,1139528361589792822),(281,126455716831366),(282,8120885302),(283,28412966872730374338822148),(284,116009483796532),(285,554003234286264358),(287,549710667369788644338594611334),(288,17181712591),(289,5172633493308612027649046307143830),(290,1135023660840230941),(292,8523395679932774629508),(293,139102583947318),(295,1139536058171293783),(298,468430992672546863),(300,761165517469425716),(302,125908847075538),(303,1099002018432434381),(304,7896071221203576725568),(305,4021840609816753848364),(308,122105677222655503660146720),(309,1139533865389334624),(310,9408852906269715570881),(314,4685981958661636603974),(315,8855306453474102902836),(316,18777495598732707710884520402922766365),(319,1108004270018969747),(320,549493036447866899),(321,468430992873914404),(323,12550823988),(324,12013690932),(325,572017630178107414),(326,38387453493360987906490416),(327,117110606282804),(332,1080982668563374212),(333,1148557009375502524),(334,103914923008052),(335,103365100077108),(336,1098981675118002228),(337,106115557187636),(338,16980549684),(339,3173222820734921252885),(340,118210453372980),(341,1139532216055480488),(342,1035953269896061033),(346,9076838540038333137031),(347,1139547611433148629),(348,1031430428882649140),(349,11275272294),(351,16443416628),(352,436895897461628957),(353,50583239294995),(354,16913187028),(355,631425893781221133864861925538),(357,119859586490514),(358,119860593524904),(359,88515048603696),(360,77380661402831324217827543),(369,32038895677780574146494492),(370,50583239565331),(371,16443547700),(372,9408979024647776305248),(373,139100906020916),(374,10804756496),(375,990910679573217332),(376,1013429777422925957),(377,1135033565236371561),(378,9445746394417000456352),(379,1148556456263917743),(380,131955825049652),(384,262473513872351470606270898180),(387,15053115172981817532478),(389,98531513050719486512644174),(390,16913473753),(391,1148524020670759074),(392,633902378359595188228338614447),(393,1099010815733571789),(395,139102516822221),(397,9445746396066469290144),(400,52782330183734),(401,140202833797267),(402,46732868493333),(403,2398355981899418304541),(404,136355548889175),(406,15101255878),(409,436895898468089885),(410,9150598488138068787264),(411,1761487),(412,136905708208180),(413,54168272163194087940543309825207550029),(415,127008962699430),(416,9445881522747256512685),(417,139102583947292),(420,172881555277442533867509609379641036210196),(421,1139543209829220512),(422,125908443381812),(423,7969723103255637049476),(424,2064436),(425,9371981942711529709673),(426,4685941425712012869679),(427,76775866424604137023455430),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(434,77380661402831872966623394),(435,2555846082063600412712607599312916),(436,1459212463857246212),(437,1459221259950268437),(438,1148535560240545856),(444,18279035134983241956655650267629731884),(445,1139537163924217958),(446,116556286443604),(450,1468220762757849094),(451,1098997070630109317),(454,1121513419298078772),(459,9076770979995802992790),(462,1035945575865442438),(464,1085493417432424617),(466,172881721430971722681350956225606350913580),(468,544994935452770372),(477,14497095815),(478,382843356084346909),(479,3837386693622905561120),(480,1148554259388268664),(481,21103644581454906052675932435790618668),(482,1000289707807993883234538881053),(483,1031439227391869092),(485,923326993851793540),(486,5172628539734992374234409397125310),(487,69521425946093487897444506),(488,932334193106534532),(489,2576128492272010140842450311618589),(490,4685981958661636603942),(491,986377388634980484),(492,119860593524790),(493,14429986952),(495,1080987620123672628),(496,131956026753228),(498,131956496613585),(500,5192905997880718358037614736834726),(503,131955825319988),(504,139649050722388),(508,436901396831920160),(509,127008694296791),(511,92368775749764),(512,9076811514592278274198),(513,8855473075661977608277),(514,1040450275608494213),(515,8264573737319713398837),(517,129757740572709),(519,59927746158624),(520,1116958684795871317),(521,1013427578130604060),(522,1139528367697559616),(527,9076798003793396162710),(528,1085498367919390769),(529,1144031411797172311),(530,1004422578101125288),(532,140203236384913),(537,1139536064412590180),(539,9076838540038333038727),(540,1139547610023682263),(544,105007051874326),(548,1080990369707925609),(550,139104932995287),(552,16913473632),(555,14362673237),(558,77078356138427317708398624),(559,972894631594852404),(560,136903493189684),(563,1153054009516753069),(566,631425893596686128687458041942),(567,53332421566486),(569,77682819061745439835922596),(572,14363033768),(581,8855446084306689687696),(582,633901773527669425848832401556),(584,981902929958592674),(587,118211795779636),(588,141303956250688),(591,139652339056725),(593,999917878962077846),(596,140202229817479),(597,508960088569380881),(598,4685981958661636407358),(614,123159665344608),(616,4686022496006152257583),(620,3837386691972967055367),(622,52232909922324),(626,38386567995586860485615652),(627,138555177222358),(628,972891882010476677),(631,9408979020254428274903),(633,572024230469156911),(636,6632662411320140293001569326694466),(637,571995401465826033167269027893),(638,2040033),(639,9335174021314206458072),(648,138553499295956),(650,1108007568621101203),(657,1153060604707446836),(659,4686017992406457950253),(660,136904298922199),(669,77078356151939224693342370),(677,76776087826070365852598464),(680,9408979020803176939572),(682,66527634841684),(683,1153060607929065556),(688,454899300049502253),(689,38387195238944507204976679),(690,1416251146015577968656245512340924377781076034),(694,1013427578131193942),(697,1139514621251829812),(699,124807187562548),(702,124805576818740),(704,77380587620358628872519732),(706,1153054011127603376),(707,105014165512252),(708,16442359860),(709,9335169515514951745656),(710,1148557007965921332),(712,633902378470275652120437309614),(713,129757741613220),(715,436899197472735261),(716,118757994307636),(718,77078356138427325426712628),(719,81922609545268),(720,73752887684665377327054900),(722,118211795263540),(723,117112082309172),(727,972895727750635572),(728,1040450274332835975),(729,140204444229684),(730,468430991934283783),(733,130857387475110),(734,135802303840308),(735,105565801275445),(736,77078356138423473780457524),(740,135802303709236),(741,76473007717332333475430453),(742,9408979020804250681396),(746,105557210349621),(747,864796144500572213),(748,106114483298356),(749,9335088446873300566118),(751,38387564205356127261220902),(752,140202229817542),(754,1639371844329447468),(755,9408879931166081867983),(758,8486529217774857560160),(764,119860794556561),(770,4169432591651031146543),(777,8412688191693192757380),(780,995365343147515936),(783,8522967772538641825847),(789,69519433305869225346736183),(793,34156176262752335741722694),(801,140754468479145),(840,4058752127208773836847),(855,1002768005627685544232784904196),(861,17181909208),(864,1143983578947231797),(877,31435797989182994966487072),(878,92367500091455),(882,1153060608667254972),(893,38387453524891684802445374),(899,123709488226454),(928,436895898602283028),(929,1769950938648330244),(930,1787965337157812228),(931,16980582625),(932,1751958533056086060),(933,1823994134176776196),(934,3318039),(936,3984965149814021595204),(938,1139534415614607388),(940,8194355953691415560143200380420102),(942,436895897461637173),(945,572024227046481959),(950,139104663568468),(952,7010614031154278482062),(953,3318043),(957,3252517),(960,17114833145),(963,1769972931565568044),(965,1783483730447679532),(967,1819512527466643500),(968,1842030525603495980),(975,4685981958111276572727),(976,3252549),(978,3318085),(982,3318087),(985,14942340130748496445506),(986,32989308690452),(987,1148557008704381135),(990,132506520756388),(992,508960090515578897),(995,9445881522749001294017),(997,292763115857379348),(999,1008928926910283980),(1000,1139531666433941652),(1004,1085491219751534728),(1010,92365486825505),(1011,92368775725188),(1012,163),(1016,864771401797632064),(1017,138548264091780),(1018,1143994578694602878),(1020,963850593599782998),(1021,80273342496822),(1023,17114800341),(1029,292764215905853460),(1048,15369674899),(1056,572024230267854903),(1061,17181909207),(1063,423386197420032007),(1065,16711983319),(1070,954809304853487669),(1071,118757994446983),(1073,15503909011),(1079,127008090284242),(1086,14942159966419147726854),(1091,869298093988085922),(1128,138542827675701),(1135,756658069417115701),(1148,1139543211977179296),(1158,1117012568181407864),(1159,139104395993308),(1160,292763116058705949),(1162,32038895686789422668619804),(1170,1116972980930379896),(1172,32989040254996),(1174,9445872500154771898528),(1180,8523287566048020906046),(1204,454892702778236933),(1210,4685981960860726730799),(1216,122406174444905658178387972),(1218,508966138500735047),(1230,1080990362527146038),(1232,130857387319462),(1238,34088551882774),(1241,9408839395470833500310),(1242,140202229817554),(1243,116558367064148),(1244,16711868629),(1247,5387052824445386661908),(1251,118760209039496),(1252,495453140528439366),(1254,14563606612),(1260,141303955308608),(1261,311992929939422362203222278210),(1263,9408979022454189686972),(1265,8486475169086804394118),(1268,140204713124056),(1270,123709958094993),(1271,14563410004),(1272,4464621033075656753200),(1274,972859992011702336),(1275,122060220252295),(1276,1139531116745236676),(1277,141295700869184),(1282,572017632124526614),(1283,968383332164452484),(1291,999917878961684615),(1294,9408979022453115945148),(1300,140754468741288),(1301,30240126828564),(1304,1153054010859290784),(1305,81917643251765),(1306,69826370871355),(1309,16712114228),(1311,1116974629257904180),(1315,1080945831702069300),(1316,4686017992406457778224),(1317,262470492037476332793191841836),(1323,140754602696880),(1325,1148557009375502556),(1326,1013430876867526816),(1328,132504104542374),(1329,572019281996005438),(1330,118761014739080),(1332,14563606614),(1333,1108004270019068039),(1336,963858837386477632),(1337,1085473624411111560),(1339,125909182636167),(1341,15101255815),(1343,69825498669118),(1345,9335052421375286984858),(1346,572008833883758630),(1348,1148557008301629628),(1349,1153061707440652496),(1355,10134519894),(1357,9003002016997144002708),(1360,571992890495352870),(1365,16712122581),(1369,9445881522749001547998),(1374,32989040255012),(1378,73752924623210412411895941),(1381,34088551882790),(1382,10805313564),(1385,571992890495377446),(1386,17114521813),(1387,436895898602479645),(1390,9445881521099734106327),(1391,130857387614374),(1393,1153054011731607725),(1400,414377898519330836),(1401,18777455061154226417482989511427604516),(1406,436895898266763281),(1409,436895897662758932),(1413,436900846605959197),(1418,869291495843684413),(1421,105007051751446),(1422,53332555767862),(1424,30240126844950),(1431,1144031964371361887),(1440,2097401),(1441,77078356138428423997939765),(1442,963823652343128097),(1444,130857387729111),(1446,79171347292193),(1447,1139543212245663908),(1455,1143983580289343509),(1456,1153054011731583152),(1457,9002984003701568995476),(1460,495453140528291910),(1463,117109263868038),(1465,572024230469492830),(1478,314470321470415540720478142508),(1487,118757994446981),(1488,136905708314840),(1491,72543814291115204664721543),(1497,125359158239381),(1498,1153061708514320560),(1500,16712081633),(1502,860240859504279581),(1504,9408852906269715513494),(1508,4686017992406793510960),(1512,9408979020804250935458),(1514,1085491219751551112),(1517,1139534415213011092),(1518,1099010815599329485),(1519,1139516821281816738),(1522,1157564208629153856),(1548,508960088569397265),(1552,32946918338680239438708780),(1555,391843405895991315),(1556,572010485097168925),(1558,626473226744648405331644784657),(1559,9445881522747390746814),(1562,140204712845505),(1565,4169459613797343174701),(1566,140203236540623),(1567,7969930302377627287687),(1568,77380661434362020106969276),(1570,633902378470284644474674446456),(1571,1139529467276443853),(1572,1117015317564457080),(1573,572019281996062790),(1574,981897982156210240),(1575,69822679752751),(1577,7674638256168252833925),(1578,9408979023552426025150),(1579,88255274473445787856699396),(1580,15089914069593136472110),(1583,508960089911697440),(1586,122060287959175),(1590,74961370777932934717407352),(1591,69827176046639),(1592,14905446628856175190060),(1593,9408979022453853921468),(1594,33853944744784538091667500),(1597,1040453574210543826),(1608,544994935452770340),(1609,3837386691975785865248),(1612,138553432137854),(1616,8523702366),(1620,141295700803648),(1621,9076870067985174896847),(1622,1157564199972110390),(1626,1148550411634622679),(1627,468430992873545735),(1629,127008023134358),(1630,108312969494662),(1633,127008023158934),(1635,972895727079120967),(1637,468429892288651341),(1639,69826370846779),(1650,9408924972110560551062),(1651,9408947493957323702462),(1662,122408425186410819356295234),(1663,119688342092277903713206338),(1665,1004420928095387712),(1669,508960090515283985),(1673,972891882479747205),(1674,1108004270019068111),(1675,8412688191692588777604),(1676,9076838540037124849798),(1677,1085486270740832391),(1678,118761216065669),(1679,8412688191693260423366),(1681,633902378470248625024578281678),(1688,17614238568164229386743457245607403566),(1689,1468220762757849127),(1690,463906499438460975),(1696,1148538315999994054),(1701,9408979014204631015586),(1703,17181909205),(1704,436900846606229533),(1718,1080989266169765993),(1722,140204444623064),(1725,14496702599),(1732,1080990365681393769),(1736,1008927827197329615),(1737,139104933036248),(1743,9445818456959444770976),(1745,571992890495377430),(1747,9003002018649834406021),(1749,1108007568621101266),(1750,9445881516150320775343),(1753,92365487054933),(1756,123709554868372),(1759,8412688191692588884104),(1769,292763116192899092),(1771,9445818456959444811991),(1776,77380661308244735987212496),(1777,382841706011574301),(1781,382841706145816605),(1788,1153061708514320574),(1791,119311306784854),(1796,1148557009375518910),(1800,16712106199),(1801,16980582615),(1803,628947897750357090497287733383),(1806,32040297616812779986280454),(1812,139102651064525),(1817,571992890830938160),(1819,633901773896676362166604251298),(1822,139104932995288),(1827,122602056712224),(1832,15053034108739421585474),(1835,436884902144081949),(1839,88859885128367218314625030),(1854,454892702778163205),(1867,139104932995285),(1872,9445818456959444811989),(1874,4169432590551519699012),(1881,123709353894021),(1887,123155436830816),(1889,508963937866604583),(1892,10256777048639016419346),(1893,999917878961823879),(1905,1121528263174127700),(1908,1035953266741813302),(1910,262463237744553761983627837444),(1919,1153060609002946765),(1925,4686022496006420889679),(1931,14765695109),(1942,118211460251793),(1963,1153061708514443439),(1973,14905446628856040955950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9a116c43f187d 0x20c40eb811b082e 0xfcc34c84c9070e 0x1b41d880bd04ba) (w 0x13241c3883103ae 0xed41b980bd0d32 0xdcc41881d700da 0x2f42648699070e)) (q (w 0xeac036835a8237 0xc9c4774383876a 0xc9c4fa4395906e 0xfc41ca81811072) (w 0x57c0ed81d9048e 0x5741e782fb035e 0x117c23883a114c2 0x138c270844b09da))) (q (q (w 0xe0c21e83f3003e 0x844188699070e 0x17c02e80bd04ba 0x46c1d8839100b2) (w 0xdcc264806d0b62 0x15740af83ce80bb 0x138c1c8805d113a 0x7c2d883b109c2)) (q (w 0xfcc21584ed00da 0xe0c21e844b04ba 0x844188699070e 0xdcc26480bd0236) (w 0x144c04085ca80bb 0xd6c1eb835f0762 0xe0c1f9844b00ba 0x117c12e83870236)))) (q (q (q (w 0x8441884c9017a 0x9aa010c3730d32 0x9ac4b0405d8a12 0x2f600388aa80db) (w 0x152408dc67719cd 0x6062ff842082bb 0x7ca12ec2d30541 0x1a411642a181da)) (q (w 0xe045b4849480d3 0x2812116c51d0c06 0x1092193c51f0c02 0x72c15543818a7e) (w 0x72e05e889b1156 0x1f441c08c6516dd 0x22ac2578c470396 0x2f605e889b08c6))) (q (q (w 0xe041f080a90941 0xadc6238d1514d6 0x1a8c2588463109a 0x72e45580bd1152) (w 0x2f4454872b1d41 0xade1f285668557 0x1c8428484ff0556 0x2f445484c3007a)) (q (w 0x22a44f488aa807b 0x2f445484c7017a 0x1bc53188a08557 0x22740e58b2f115a) (w 0x224c155804d007a 0xf605e88a90186 0xf40e5ce97114d 0xf605e88a91156))))) (q (q (q (q (w 0x18aa155c69f058d 0x145c061889300de 0x224405e88a9007a 0x22b43858d4e807b) (w 0x72c05e88a9007a 0xf645580bd1152 0x261421784f90709 0x2f62e386010c72)) (q (w 0x177437388df034d 0x12c0c6889d017a 0x2dcc13a86bd0cbe 0x30c45485c707aa) (w 0xf444c88951146 0x13437c404b9136 0x1ed205ec6010dd6 0x214c45441cb85aa))) (q (q (w 0x12c05e889284eb 0x226406c88ab0d26 0x3544414404b807a 0xe0601e8899058f) (w 0x375a1c1c03d08f1 0xe0444e87250a6a 0x12c45383831156 0xe660478892872b)) (q (w 0x226402588a7072a 0x4241cb404b807a 0xe044494395897a 0x4ea1c0c04b028e) (w 0x1a4c38786a70a66 0x22ac01e884d02fe 0x12c4568381113a 0x4ee0fc8abc8097)))) (q (q (q (w 0x109c68c8e1713ed 0x1aa45a4838f0126 0x2264047857902fe 0x22ac0a386eb007a) (w 0x2264163889c8703 0x22841c08893007a 0xad468c42c78096 0xfec25a80a507ca)) (q (w 0x2961c786a90af2 0x6e354801b1a31 0xec01983c708a5 0x34741d885f90836) (w 0x66c15a439786ee 0x6c1cb87e7086e 0xe3c5a486a90af2 0x294163401b814a))) (q (q (w 0x12e02588a10706 0x2961c785790349 0x6e05284bd0035 0x296375804d0959) (w 0x18042688ec30475 0x69618488908337 0x26606980991005 0x19d433e8bdd0729)) (q (w 0x22ac34985e90dce 0x12841bf80a4858f 0x84c33a867f096a 0x29618e88a70dce) (w 0x12b43d48d330475 0xc7c20487870dea 0x2f2431c897500ce 0x228c51a80a50bba)))))) (q (q (q (q (q (w 0xb4c355848f0a2e 0xc2a052c8a70c02 0x1bd43c3865d0f52 0x88411d4213999e) (w 0x63444e422198de 0x1e1c3c98253086a 0x10241108213057a 0x228c5e4863903f6)) (q (w 0x224c30088ab091e 0x69409c82e283f7 0x317c27a83e708fa 0xaf428d85211842) (w 0x1af439486f5113a 0x177410386e70dca 0x1804052889303f6 0x228c16982c7114e))) (q (q (w 0x2264025857b112a 0x1a4c00d88a1007a 0x394419d40a59156 0x1e1c3c882630f52) (w 0x6960ab88908273 0x2274044c08914b9 0x18e4129842b086a 0x1e1c09c87931792)) (q (w 0x22643008895034a 0x134451848f007a 0x1bac24788a30426 0x69413141398c02) (w 0x4e41db84090c72 0x30ec04241398c02 0xdac23b40858812 0x15943d0866308ea)))) (q (q (q (w 0x696300854f19fe 0x227452e82cf0111 0x7f44f8842b034a 0x123c44a88a30bc6) (w 0xf444c8601010a 0x227421781a483fb 0x18e4033842b0112 0x2254451808503fa)) (q (w 0x180401e8899091e 0x137c05b86f480cf 0x2f241f18c21034a 0x4e40cd82210812) (w 0x2254451860100ce 0x19e01e8899091e 0xcaa042c7251bad 0x224c3758553009a))) (q (q (w 0x1572044c8a701ba 0x2243f280b79b66 0x3744498085113a 0x15ec0528067114e) (w 0x6c450804b0a2e 0x19e455803d1132 0x1bd2042c0851155 0x224a044c32f0302)) (q (w 0x29603381bb0dba 0x294195800b0111 0x22ac2f486930856 0x145c042889d0fca) (w 0x36240dd88930096 0x1f9405b801b00ce 0x6ec4498085113a 0xf444c80671b12))))) (q (q (q (q (w 0x2e00d804b0a2e 0x9d200dc6a31b55 0x284248400b8016 0x165401983b1076a) (w 0xddc23486830ce2 0x31941ae4033909a 0x145c426846b0066 0x2c45689b50096)) (q (w 0xf444c8457097a 0x2b2c02389ac8017 0x11e1818e568067 0xb7c16b8c4f032d) (w 0x1340238193065e 0x1bac44a88a31122 0x226458585211852 0x1574025c165007a))) (q (q (w 0x13b4414816500cf 0x26426e40858016 0x16744538193086a 0x157420488911bd6) (w 0x14440b2817f1616 0x225442688a31052 0x22b42a6800b09da 0x21601e8899010a)) (q (w 0x180432f800d02e5 0x51c04788a711be 0x224c0dd803d1132 0x7aa006c4bd010a) (w 0x23c2bc8b49071e 0x51c375803d1132 0x228400682a88113 0x12f404288930112)))) (q (q (q (w 0x14841a481fa801b 0x37c10083d305c2 0x228444883ef1052 0x2254451800d0d52) (w 0x23c453800b09da 0x226406188a9028e 0x224c44d81bb007a 0xe04201400d810a)) (q (w 0x30c04788a9001a 0xf444c80851126 0xf406c8898801b 0x1f9c1bb84e8810b) (w 0xb3421d8707020a 0x21342858503015e 0x227453b84b50016 0x22ac042889b001a))) (q (q (w 0xe3c25e85e08017 0x9fc1ff8d16801b 0x22625e800b007a 0x347a047c44d1155) (w 0xe241e4800b007a 0x35b42e182ba8133 0x286453800b113e 0x226c39084390315)) (q (w 0xaaa052c8ab010a 0xb443458d231b22 0x151c351806f0e16 0x22ac042889b109a) (w 0x13453140b7807a 0x22840618893115a 0x3bc2d0404d80de 0x6c343846b06ba))))))) (q (q (q (q (q (q (w 0x13428b8c650212 0x213444880b71bd6 0x226c25d88a70016 0x224c01e8899010a) (w 0x22ac34588290186 0x199c6f1401b814a 0x23c00d404d88f6 0x22200dc0851136)) (q (w 0xab4354838f080a 0x22a4042889b0016 0x28a445540898036 0x26d403388ac811f) (w 0x226c23a8455097a 0xf444c84f7010a 0x892052c82902ca 0x17fc0d488ad19fa))) (q (q (w 0xdfc1c788a11392 0x12f404481090946 0x35442ae85170856 0x227c44a884d1146) (w 0x13dc042889b0016 0x20a40b2803d1132 0x2941b1808f113a 0xf444c800b113e)) (q (w 0x22641cc808f113a 0xe6444c4089807a 0x1c94455408f807a 0x13dc03340a58112) (w 0x2264052889d02ca 0x19e414808f007a 0x19c456870d1155 0x18cc3a840678112)))) (q (q (q (w 0xed4796836106fe 0x227c01e88991142 0x28421588a70016 0x226c25e807d00ce) (w 0x12c456407d810a 0x10d4401807d001a 0x226427b81650aba 0x21444d8829007a)) (q (w 0xe92006c067114e 0xefc6258601081a 0x228c2ba80bd0a4e 0x229c042800b113e) (w 0x6c45480670142 0x12e1c7832c8037 0x3444e801b1142 0x5d200dc0851136))) (q (q (w 0x584401832d015e 0x21444d884d0036 0x20a4455800d113a 0x226c20d80988037) (w 0x28c2b3407d810a 0x1c3c111807d07ca 0x22b429988ab0386 0x227425a88a70036)) (q (w 0x19c042889b001a 0x1c3c11182b6801b 0x28a00dc4b50a66 0x37c1f7407d8a06) (w 0x63444e84f708fa 0x21444d803d1132 0x19c00688931156 0x95427940899052))))) (q (q (q (q (w 0x3c2c65d8a4b1142 0x160c32f845508b2 0x2b5c16c82e10afe 0x42406f80fb15e2) (w 0x63444e84f707de 0x28445580851136 0x224c0a388a3112a 0x20a403388a7001a)) (q (w 0xf4044889906c6 0x15b2005c00b113e 0xf92006c4710002 0x1ca45188571125a) (w 0x1ca42ab817d099e 0x2a006c18d001a 0x106c655403d84ae 0x2160198e1c80cf))) (q (q (w 0x1b1c2c885bf0dc5 0x23e35383648113 0x42c2478a69142d 0xc243b18aca8133) (w 0x28e12288468143 0x254a052cb1d11a5 0x55205bc9410002 0x4fc46a40bd886a)) (q (w 0x252061c8d711a6 0x1ec0054095871e 0x203c000881080f7 0x4e6355805481bb) (w 0x51e363870f0dbd 0x243a026c0df0099 0x1c94120415582b6 0x734005415582aa)))) (q (q (q (w 0x56c199892e82b7 0x49c0398a9682b7 0x56a039c0f30242 0x234408843502c6) (w 0x2544056894d0a9a 0x1314039408d906e 0x2344a18a710ada 0x6840054073863a)) (q (w 0x2b60ee800a811b 0x2a0adc0e70015 0x42c42f406b80d6 0x704005410b82de) (w 0x16341fe8c7282c3 0x2a0b9c2a5034e 0xa240f941758346 0x63c1a7417d81d2))) (q (q (w 0x2c04083da82ff 0x8ba039c0730303 0x281c253418b81d2 0x3bc03b8122831f) (w 0x64e0e9800a80ef 0x221a0cbc1bf0015 0x624073827704e2 0x25b2073c00b053e)) (q (w 0x69c1a841898042 0xa7444340e781ce 0x5a42ec827114e6 0x2c04080e7063a) (w 0x171c030419b8fd2 0x68e12c80728343 0x16cc269807912e1 0x6840d185c312da)))))) (q (q (q (q (q (w 0x39c0798073063a 0x66c3f4800b0572 0x66c01383508337 0x39c079848f0016) (w 0x364039402780e6 0x2c0e08a6080e7 0x1cc04b83508337 0x25e31880e701e6)) (q (w 0x24d404b819b148d 0x39c07980730b3e 0x1e40054027804e 0x36402a84bf08e2) (w 0x212a039c31d0d56 0x15418e807313b2 0x24fa039c6ab01b2 0x1ce0e280731372))) (q (q (w 0xe1c0b78299138d 0x2c55580810cf2 0xb14265868f0e5a 0x1cc1628d4f00e6) (w 0x1cc391864280e7 0x8446c40738016 0x25e0ec800a80f3 0x12f4247886302fd)) (q (w 0x82433e814281cf 0x1a9c56e41438a86 0x2a4248417f8d8e 0x2a61c884631c52) (w 0x122041c4b90105 0x26b401980498052 0x68e04d83508337 0x31020d2c0d9106d)))) (q (q (q (w 0x8c446a41a98d8e 0x20425e834e8377 0x7063f48358837f 0x2a0e1c7191bc1) (w 0x1fe43f481bf837e 0x1fcc0398925000e 0x9f40698dd2838b 0x12cc3fd8b63004a)) (q (w 0x1fc43f986950382 0x3a5c4864025838a 0x75c01287f9000e 0x1fa41e583d707a2) (w 0x1c49240258fe6 0x9424b838d0ff2 0x1fa41ae87f30382 0x940df81b8804b))) (q (q (w 0x1fa41e883cb07ae 0x3642aa40258fe6 0x6fe22583e48373 0x176a0d5c5330355) (w 0x1a9c16841c186f6 0x5ae2e9816a838b 0x179a0e6c4c105e9 0x13241c341d38a86)) (q (w 0x2fe25a80be83b3 0x16720eec4b904d9 0x367c06441eb8042 0x5e15280168193) (w 0xf32070c0e11cf9 0x99400541fb80de 0x81e133800a83fb 0x2a104c26f0015))))) (q (q (q (q (w 0x9cc005422184e2 0x8be12d800a844b 0x2a0e8c1d10015 0x1d400540818102) (w 0x6f60de800a80eb 0x2a0eac1d50015 0x2041d8400b83b6 0x8447641db897a)) (q (w 0x134c68b423191e6 0x18e03186908477 0x18543f4835b0b6d 0x75e3fa835f03ae) (w 0x22e04581fd18a5 0x7ee18c862303f5 0x45447f844d11dd 0x29a4251411582d2))) (q (q (w 0x1cc47a41fd8212 0xc0cc424580de 0x1d343a481010ef2 0xa5c7b582d505b6) (w 0xa9c15981b7052a 0x47a080c27d0562 0x2041d9411f8102 0x6de29a892e8333)) (q (w 0x92129c06b0049 0x3474012425581d6 0x15e4049841b056a 0x24e1c786a91692) (w 0x95e08381030049 0x16ea12cc69f1741 0x34212dc39302c2 0x76409481d70206)))) (q (q (q (w 0x16e44d08683019e 0x96c35286eb039e 0x1a1c0c740cf8c2a 0xa7c0ce80ef0222) (w 0x2044fa40d18316 0x4461b781ec8207 0x4a65318cc70959 0x63e077808d053d)) (q (w 0x6c20e7c46b140d 0x17c0c980b1042a 0x113c68d822500b2 0x54447840598026) (w 0x8cc04b40b180e6 0x81c0564151815a 0x67408c877083af 0x15c0fa828703e6))) (q (q (w 0x1040a84057837a 0x1bc247801313c6 0x1182020c4d30102 0x34c040823b0162) (w 0xdcc04d87388233 0xec4327811904b2 0x16c02f81230766 0x25c05688d702a2)) (q (w 0x1aec040807300de 0x364498405b89a6 0x6c40d141198042 0xe7402f800b0416) (w 0x2040378d170c26 0x48a0d1c05b09a6 0x2c20f6c0f31d7e 0x724083812301a6)))))))) (q (q (q (q (q (q (q (w 0x6c40f2820b0016 0x235c08c81a303da 0x16c269808100de 0x1b2020c48f0082) (w 0x1044af805b891e 0xb40158a2a8083 0x2c601085ec805b 0xed4083c49d075d)) (q (w 0x14e35380528233 0x1b7c2b983f30621 0xa9436385ef0352 0x74408381108347) (w 0xfdc1f985850f7a 0x3132083c0210f9e 0xdbc1cf83a71a82 0x41c61780e302f6))) (q (q (w 0xa6c52d802f00a6 0x12f408289b280a7 0x23a071c46b0a7a 0xfcc082c65b040e) (w 0x1fa40718c4d0bde 0x412071c025005e 0x4ba082c5ef088a 0x38c0828c4d0a7a)) (q (w 0x94235802f0d8e 0x30ba071cc350fd2 0x4162a380f90882 0xec1b880750231) (w 0x6401d8d12820f 0x1a9c03a84bd083e 0x41c00c4119805e 0x5fa083c02f0a7a)))) (q (q (q (w 0x804417412f8c2a 0x5ee37282d3119a 0x1fa40bd85f1011d 0x1d14031878a82f7) (w 0x65407d82c305b2 0x15d413e8a2b01c2 0x13b441788cd01be 0x23dc474804502f6)) (q (w 0x23cc09788f5013a 0x96a029c7e900a6 0x56c05640638c2a 0x1460de805103ea) (w 0x29e2858503014d 0x2f02097c00d11d9 0x6c05784b5029a 0x2fe05f82110fd2))) (q (q (w 0x5420a6c1750b25 0x2041c887d9197a 0xc8c22584b50332 0x7140ee83e082f7) (w 0x1440ea40838106 0x7c00c802480a3 0xc6c29c80198046 0x15ac28081be803f)) (q (w 0x62011c4c10ade 0x73401185370a5a 0x1ac03a8024832b 0x6c613088ec8353) (w 0x23520e2c0411285 0x89a0e4c8d300c2 0xbf463883010d5e 0x8442c3821e83a3))))) (q (q (q (q (w 0x30b20cfc70f033e 0x1d7446b41d58ce2 0x111c04541dd919a 0xb2c0d780f7047e) (w 0x80c121849108d6 0x151c2f089b5023e 0x211c36384a90212 0x12f435387e91bd6)) (q (w 0x181426c8eec8117 0x198c17082d9005a 0x2b5c10082c308fa 0x23ec41780df09ee) (w 0x3de13e88f711ea 0xbb44da86c703a9 0x37ac0458843108e 0x77400284bd01ee))) (q (q (w 0x22c20388f08117 0x81c233408b83ba 0x178404782030922 0x23e38684bd0212) (w 0x3de3f48deb108e 0x38c08281070231 0x3dc47f8ca900a6 0x22c31881dd0dd6)) (q (w 0x746f5808680a7 0x4241018018810f 0x444045c4bd066e 0x23c25e808105e6) (w 0x77402980870fd2 0x21e38780be80a7 0xef4416408f91ca 0x12d404787d906c2)))) (q (q (q (w 0x2344494408f8102 0x37ac0438846817f 0x2b342b740e3811e 0x37ac071844b0e32) (w 0x12d4299854d011e 0x6fc52e408f80a6 0x29e01780a681c7 0x14c0bd808711fd)) (q (w 0x21744764053811e 0x3540fc81d0810f 0x20d40b289111cae 0x21c4948abd0052) (w 0x23b4481893711a6 0x21e02989351262 0x21c25a819f127d 0x6a047c05311da))) (q (q (w 0x23c16e893f0eaa 0x6e043805311da 0x112c0e180a7127d 0x14c04384b50036) (w 0x14e06c894c8037 0x14c2e381c112f5 0x1b416081a480a7 0x104a047c01b010f)) (q (w 0x6fc1da8361077a 0x20416284cf0446 0x88c0df8a8a814f 0x41638784cf01ef) (w 0x23e00d80a7011d 0x23c053c4150589 0x21f46e9408f8036 0x16d441a8165078a)))))) (q (q (q (q (q (w 0x24ec469827d1a6a 0x41e49a8903126e 0x41c22e81651069 0xa02083c93f1266) (w 0x66c11b80e502d6 0x3964948abd0052 0x85c613846f0255 0x1dcc13e8e7d0e96)) (q (w 0xee401583688233 0x4641488af30226 0xb547b5878b0f4a 0x15ec481893701ca) (w 0x16d469a822d0aea 0x2602015c27d0ac2 0x5941e28dd312d2 0x9f469a85b50056))) (q (q (w 0x24c4481893711a6 0x44c2f28c908057 0x1e2c3f081190522 0x39416a8f6b18b2) (w 0x15d42bd8903126e 0x9f42b085b51a6a 0x25a44c08c7081cb 0x46616e8e571ba6)) (q (w 0x9f42da856101ca 0x24dc083802b11a6 0x24bc49889351206 0x6e047801b11da) (w 0x6c0478105127d 0x395c17d81828037 0x2d3c33b88350a1e 0x234c55e81910f7a)))) (q (q (q (w 0x1c3414d8a5b05a6 0x24ec476893f1262 0x186c10c402b9266 0x112c49f8a5b016a) (w 0x171449d89330056 0x23c49a801b0b8e 0xae0ad81d68037 0x17844da8077039d)) (q (w 0x1fa400d84bd0212 0x57c16981c680ef 0x12f417c80d1015a 0xd8c752408f8102) (w 0x9ec12e8330816b 0xc2c06986690c6a 0x1eb422c84dd09be 0x13dc1e282790aba))) (q (q (w 0x25246498837029e 0x2d40e48605120e 0xa941a689450aea 0x2d1403089430362) (w 0xb1403081b11286 0x1dc03089470036 0x332c0698366816b 0x13dc28b855d0b82)) (q (w 0x1bac6498837029e 0x250c483894910d2 0x1841a689450aea 0x2d141628061128e) (w 0x25340d889430036 0x2d60308077016a 0x1fa400d855109dd 0x34605a801b06a2))))) (q (q (q (q (w 0x2d406881050589 0x1fa4353808e816b 0x11241738175003a 0xd42047c01b016a) (w 0x6c3f4808f0aa2 0xdec2e3894c811f 0x14c05a40d18002 0x17144a24053811e)) (q (w 0x1fa4000837b03d6 0x2d400d8053058a 0x5942cb4001811e 0x14c13c88d280a7) (w 0x24c40b2822d0166 0x24bc481893711da 0x24d449d85c700ee 0xf7a047c001106a))) (q (q (w 0x20404780b5899e 0xf9c63a408f8036 0x240c6488113081e 0x26dc02b8d1681cb) (w 0x20404b805f10ca 0x3940c881510026 0x117412785751926 0x594029893f054a)) (q (w 0x24d443281af106a 0x2040158631125e 0x24c4476801b011e 0x24fa009c0770002) (w 0x4c2e2893303d6 0x23c49a88650036 0x17c0a840138002 0x17141414057812e)))) (q (q (q (w 0x15c0c881751266 0x133c3ec819906c2 0x449a80130896 0x600d8081011e) (w 0x1c0401e823d0015 0x1c443638d4b0b22 0x60400040138fd2 0x204427b80bc8037)) (q (w 0x17e0f88179106e 0x68400dc01b038a 0x1de00080ff0dd6 0x204353801312f5) (w 0x4c06c89468027 0x6a009c00100ee 0x1bac009844900c2 0x15b2009c00101fe))) (q (q (w 0x4c38e813f0106 0x4fc2b640138002 0x82403d80ac8037 0x1de097893e80c3) (w 0x295c1a3803d17bd 0x24fc388831502de 0x4e00080130fd2 0xf638d822114ad)) (q (w 0x62000c0010026 0x36b45b080138a82 0x2ed40a982f70c3a 0x39a041c1a70e36) (w 0xe3c04081db06ee 0xf82047c33f02c2 0x12f46a081d314ca 0x4072c38f0102))))))) (q (q (q (q (q (q (w 0x4140538087020b 0x11ac027835c810f 0xe3c04a8bc105e2 0x104a027c4b507f6) (w 0x1534061827d1bc6 0x21c3f48001009e 0x1aac043804f066a 0x5fa043c0010fd2)) (q (w 0x29e47280958e1a 0x2c8464c80f919c9 0x6cc37580a7012a 0x4043861515be) (w 0x39c6a0803a812b 0x18c04084bd01ae 0x1a0c1c7861515be 0xe2c0094063996a))) (q (q (w 0x2acc77f88d51686 0x1a9406c82c50e1a 0x25404380010c2a 0x2534375805e8027) (w 0x41400980d91286 0x8140a1801880bf 0x2f4416286150e36 0x88438d861516c2)) (q (w 0x4c00087e900be 0x6c3f4804e80bf 0x4e000801300be 0x1c340d182050031) (w 0x41430a88e5005e 0x4c00086a50fd2 0xbe143819c8037 0x13dc6a883f904f1)))) (q (q (q (w 0x2c6a027cc5f000a 0x151c672811b01f2 0x17e56f8cb50366 0x21e11781970015) (w 0x6c082861500bd 0x62c1e5401b8002 0x1942b983e1031e 0x137406981fb0852)) (q (w 0x145c027881109aa 0x53c27b8165017a 0xa944a4894d106e 0x36416288ef0376) (w 0x6c00980010fd2 0xb1202fc01b00da 0x6c00987e90b9a 0x9a02fc00100be))) (q (q (w 0x11b202fc05f0026 0x4c00087e9054a 0x6c162805f027e 0x10b428e855a8027) (w 0x59402980b304f2 0x24dc46988350037 0x414497893b1206 0x14e00988ed1262)) (q (w 0x10d40b18e4718a9 0x295c104880f062a 0x43528711106a 0x14c009893b1262) (w 0xfa2029c013127e 0x150456582070366 0x2acc17d81af0a92 0x1854352870d1c12))))) (q (q (q (q (w 0x14c00087e9127e 0x3da02fc01311a6 0x17c387854d13de 0x17e009893f0026) (w 0xa943db807d0a75 0x24ec02f80010fd2 0x4c49f801300a6 0x14e009805300ee)) (q (w 0x17c02985cd127d 0x4e00987e90002 0x14e14b840b08f9 0x17e142845b0cd1) (w 0x4a032c5050031 0x3c4012406d95aa 0x12cc079803680fb 0x83201bc2bf08c6))) (q (q (w 0x2ec62b40958102 0x5bc1a540a78e8a 0x210446e40c38fd2 0x1d0a06bc5d30b9e) (w 0xa9c3b3847d005a 0x9f400280331d92 0x5bc58a40e785ca 0xa5448a829681ef)) (q (w 0x31240548c6c820b 0x118c2578e291b4e 0x41e49e876d0fd2 0x44e4bc85c30311) (w 0x13b442284f7020d 0x46e1768124820f 0x2654083ce13020d 0x1a8c55580a28257)))) (q (q (q (w 0x62051c1070256 0x77c09441078a7e 0x364c228412b8606 0x4be05184bf0d46) (w 0x238a0a1c44b14b9 0x2f6c49e41539016 0x21140a980d301be 0x2654051812f12be)) (q (w 0x123c08a40a3825e 0x344ca41158c62 0x54e25b8528825f 0x59c6d3810b04a9) (w 0x24f43b684631bfe 0x23f42768411091e 0x42e4ca895f0146 0x23f4085818d1329))) (q (q (w 0x2aac476410b8146 0x1cc47886a309ee 0x28c41780a30216 0x42c0a9810b00e6) (w 0x42e30283788147 0x620a9cdeb1279 0x157c1da400f801e 0x5863f4830e82b7)) (q (w 0x15ca0b3c7e903e9 0x1fa41eb416b8fd2 0x5ee3f4849082f3 0x2a6a0bfc7e91c6d) (w 0x1fa412441838fd2 0x4f63f4813c8313 0x281a057c7e9015d 0x1fa404f418b8fd2)))))) (q (q (q (q (q (w 0x2a63f480a8813f 0x142041c7e90105 0xb6400440518fd2 0x80414b80a105c2) (w 0xe2004c27d01be 0xe625e88fd0102 0x44c0958ad5132d 0x54c4bc84bd131e)) (q (w 0x286422803911c6 0x2045328c4903f9 0x2841c784bd091e 0x35406d80108143) (w 0xb740a5401184fa 0x44e42280db82ca 0x24920a5c8e3132e 0x22c28a84451a26))) (q (q (w 0x1a9c25e85470952 0xe40a580a10102 0x22e097803992be 0x2043ec83610099) (w 0x211425e80a10146 0x23f401c8031127a 0xe240cc40398116 0x2122026c4bd087a)) (q (w 0x1ce2045cb5f1606 0x1a2c425807309fa 0x26d435184bb0d6e 0x12ec35186b70ce2) (w 0x234402340a18072 0x1134023c999108e 0x113447240a3822a 0x35d422684510146)))) (q (q (q (w 0xe601c80a1097e 0x28638e81770329 0x83a051c0d91279 0x5bc4e3812701e2) (w 0x78c26488fd0102 0x44c078c039132a 0x3ac03e4113932e 0x3ae08988e280fb)) (q (w 0x59c48682c91505 0x5fc1a086791bf2 0x11c43b689df027a 0x1c347ab81310d8e) (w 0x14640b282788227 0x1ecc13441158a3a 0x248c0598114825f 0x238c01c894f1306))) (q (q (w 0x10b4097411581e2 0x1564059855b09e2 0x260c491811505ba 0x21144c780f111c6) (w 0x10f4571809e8167 0x1c34089858b0c36 0x132404a83c1132a 0x49a04fc0eb0166)) (q (w 0x3ae6bd80b380fa 0x3c404f81651089 0x27c0f18994813f 0x734486409f8072) (w 0x133c0b8831b0482 0x142451981828227 0x11c408987350eda 0xc74422817105ba))))) (q (q (q (q (w 0x253c051809f12be 0x3c647180f10072 0x257c0b882e91329 0x2652078c09f01e2) (w 0x6640b880c50e4a 0x133c07880810896 0x3aa04fc09f12be 0x5b4062c07b0996)) (q (w 0x27c01c813881d7 0x2040e380ac81e3 0xfc4039890105ba 0x912089c0d90a3e) (w 0x27c037897d01b6 0x177c1578a62822b 0x8c42e18127864e 0x1aec39189d9025f))) (q (q (w 0x4f604f80d9139a 0x36c4a080eb1045 0x36404f813d0956 0x1cc480413d822a) (w 0x1aec391812e8297 0x45409e82dd0296 0x45606c89cd013e 0x44c08a80730a95)) (q (w 0x45606c89cd013e 0x23343e080eb100d 0x36408a88d300e6 0x3ae078809f0226) (w 0x5a44c980db11c1 0x31440440eb81d6 0x3160af8723082a 0x1aea089c07311fd)))) (q (q (q (w 0x58c4e68113018a 0x36401c80eb02ca 0x139a062c09f01e2 0x25ba075c69f13d2) (w 0x273407541138042 0x31406c809f0072 0x1e0449f40c581e2 0x3540968e5681e3)) (q (w 0x1f0407c811a822b 0x204424851f1b46 0x1cc41784d301d6 0x20b404f8039106e) (w 0xe40e280c51086 0x11443a3809e80e7 0x1ce04f80730a9a 0x1a64fc80690031))) (q (q (w 0x26a062c1f70ab1 0x26e2288e971772 0x2d040398499013d 0x38f403940eb813e) (w 0x11e0758047013e 0x1cc0238e3d11c9 0x27c6ba89cd013e 0x1ca023c9cd00e6)) (q (w 0x11c01c809f0136 0xe601c805501b2 0x20da023c37b12f5 0x236a02ac847000e) (w 0x3447740738d52 0x16a406685aa801b 0x3600689508137 0x27e4be806d128d))))))))) (q (q (q (q (q (q (q (q (w 0x239a066c36d12a5 0x23ba075c8d500da 0x258a08dc90100da 0x262a097c94300da) (w 0x239209ec94900da 0x7fc515414b8376 0x4ec71941539252 0x1434032413b85b6)) (q (w 0x36006894280cb 0x2b4a03bc0771261 0x20da042c303010a 0x25120afc84900da) (w 0x3220b1c97100da 0x1b44c9417f8e4a 0xc449d4183929a 0x6cc28b8938832b))) (q (q (w 0x6661818ad309f6 0x57661e862102b9 0x2da0cdc1b91291 0x19740ac419d8026) (w 0x35c42082130df2 0x182c1c241598606 0x1e3c3d6809b1cbe 0x24c204dc7870efe)) (q (w 0xc44a040b18162 0x2220cfc06d12c6 0x4c412f86790bae 0x86c0df85670356) (w 0x51c50e82230e1e 0x1a5402e84c112a6 0x67c0ce826b000e 0x73400f405d8072)))) (q (q (q (w 0x41a00fc4c10046 0x4c4a040238a8a 0x41e0bb801e8113 0x7a00ac0150125) (w 0x15b447740938e6a 0x1c40a280248263 0x1941ba817b0a8a 0x12bc3e884890a0a)) (q (w 0xd5a038c69508c6 0x6243418d1d00ce 0x19e1c786a918f6 0x520a2c13b02b1) (w 0x5544a84015896a 0x5564a68147838a 0x9f400280111ba5 0x552008c3030066))) (q (q (w 0x4441e41778096 0x5ee01c809f11b6 0x62647a818d12f5 0x5540bb818d82f6) (w 0x6861c7819882ef 0xe44ab88d7025e 0x23c406189608347 0x5540bb895d0346)) (q (w 0x2354008883682ab 0x3aa0d1c00d02ef 0x123416980d31252 0x18c44a8870f1512) (w 0x68c4a98013098a 0x5560aa81c50072 0x5ee0aa804b02f5 0x5ec0c4804b02a9))))) (q (q (q (q (w 0x37ac0af417b82aa 0x5540d088d68313 0xe40bd812f12ae 0x6840c088f08343) (w 0x4c20aac15502f6 0x8400941318042 0xe4098817712a6 0x634025813182aa)) (q (w 0x624075404b8262 0x71404789568263 0x4d2025c1550096 0x2541c58019098a) (w 0x1314040844b17aa 0x24a09ac04b0082 0xe437586ab063a 0x4d40b4815582e2))) (q (q (w 0xe40258041000e 0x123c01a82c4826b 0x4d401ac6eb0096 0x1c0aa8040826b) (w 0x55631880390096 0x18c437586ab0125 0x40a049c1710072 0x5c40498eb30532)) (q (w 0x131401c80070c62 0x4d40aa804b0082 0xdd40ad4035806a 0x492049c4c51e2e) (w 0x5c400f809304ae 0xe409f8089098a 0xd4040804b0082 0xd606980be803f)))) (q (q (q (w 0x7c24780470071 0x424661401f8096 0x201a05fc8d50127 0x8d405f410383ce) (w 0x12414a40bf8072 0x15401c40498526 0x12cc231807e826b 0x8ac37c8517026a)) (q (w 0x35c02482d5010a 0x36c09d8aa10066 0x166c00f89ad01f2 0x2fc181827d08e2) (w 0x34c0f3881080ff 0x2a5c488892904a2 0x382403281831e2e 0x254c264803902ba))) (q (q (w 0xb740b28bbd05ba 0x24c05f859b003e 0x24c4a8803902be 0x34c0d980ce80cb) (w 0x6c6e980fd1322 0x9f42a6800505ba 0x261c4cc81130992 0x1c05f859b003e)) (q (w 0x1c423803900ca 0x19603f803900ca 0xe403fc00711fd 0x6441848186817f) (w 0x213c00280610c3e 0x7c28f8ca104fa 0xeec05940cf8b36 0x5bc26480810167)))))) (q (q (q (q (q (w 0x2fe03280bf01fb 0x2fc032809311dd 0x13240b780b280cb 0x19607e80648127) (w 0x214123822b0519 0x39c0c881cb0326 0x6cc49784e5054e 0xc0c09d8aa10c3e)) (q (w 0xb140cd8415016e 0x4c2cd801f0102 0x21601c827d00ca 0xd84009808b1281) (w 0x194042838f03b6 0x22e01c859b003e 0x347c01d846910dd 0x12f40408d1714ca))) (q (q (w 0x194042838f011e 0x66468180668077 0xe3c25e80390026 0xe3c532808b0076) (w 0x19404284bd0102 0x4c24f89408077 0x2b2a033c03900ca 0x6440d98abd01ee)) (q (w 0x2e11080ad0016 0x4140678d0b01b9 0x3e40b7811d01a6 0x147c30f80cb0612) (w 0x2c07f831d04fa 0x166c00f808100ce 0x66c03282c50076 0x18406e40678072)))) (q (q (q (w 0x13dc14b80bd0322 0x2c07f827d01be 0xec2cd801f0102 0x194033892f058a) (w 0x60403282c50686 0x194162401f8076 0xee032801f0496 0x12f40848337001d)) (q (w 0x2041c78a65001f 0xec0398061897a 0x25ec00fc59b003e 0x374c4b481148077) (w 0x1584002884711a2 0x26b2032c8ff04fa 0x3e44b480d5025a 0x234408f88471252))) (q (q (w 0x158403281c502e2 0x66c47f8113006a 0x132413e80050076 0x2040498039000e) (w 0x158400281188077 0x254402e805504fa 0x13644a4847111de 0x840b185c50aea)) (q (w 0x7c01d809f04fa 0x52c04080930072 0x36e40e2403b8072 0xd46d1806501f2) (w 0x44c0cd84c911fe 0x24c01c80070296 0xec00f8081008e 0x4402a40358072))))) (q (q (q (q (w 0xee01c80350076 0x20401d809311dd 0xd601c814b006a 0xd400080d91281) (w 0x2a1201dc039003e 0xc0c28f80558ac6 0x34c6e9834280bb 0x9f46d180f9023e)) (q (w 0x174135817113de 0x3640a584150072 0xe400f82c5008e 0x49a02ec03b006a) (w 0x147c061893b0b8e 0x11c06c814b00ee 0xec02e831d058a 0xee01a801f0072))) (q (q (w 0x2e3467e83070df5 0x72c3ac84f518b2 0xa9c08080e71252 0x2524497800514fe) (w 0x251c13e81b50276 0xec4a983030066 0xe400f80350002 0x25343008158808f)) (q (w 0x6d409d8047028e 0x44a9894704fa 0xd401d8039003e 0x11c2e28100808f) (w 0x251c4a4892f036a 0xec4a9830304fa 0xe400f80350002 0xb12023c0390296)))) (q (q (q (w 0x42a02ec0350686 0x1d040a985210cc6 0x55c02e80df07a6 0x14061894d0c02) (w 0x2524497800112a6 0xb1420a801f128e 0xd401d8047001a 0x20400540018072)) (q (w 0x24bc00f800101a2 0xec02382c5082a 0xe40a58039006a 0xc0465b874a8003) (w 0xbf40fc878f044e 0x59472b80d50662 0x34d44c5800502be 0x24a4014897d04fa))) (q (q (w 0x1b408d86c1157a 0x424780eb003e 0x4238819f0072 0x2a4251400b8072) (w 0x12cc08483171a06 0x3647f800108c6 0x42478011108d 0x1645a640298016)) (q (w 0x1bb40ec80c5137e 0x15d433481450c16 0x3040d480a70af6 0x3b2405c80030176) (w 0x1e2c421874d0ef6 0x20f40da812b1ed6 0x12416a80290d2a 0x4ec6d1803314fe))))))) (q (q (q (q (q (q (w 0x11c413e83030022 0x35c00284630966 0x123c005801f001a 0x34c08140038002) (w 0x26a014c7cb049a 0x1c42ba807d008a 0xbfc0148079062e 0x59472b8331060a)) (q (w 0x2394084882d0baa 0x3406b800311b6 0x118c259801f091e 0x23c2001c00b0002) (w 0xc40a4400d8062 0x446d180330092 0x123c238827d0606 0xc00683210002))) (q (q (w 0x2c2388001091e 0x39c69889288007 0x5143058835054e 0x9f406b8005036a) (w 0x4181848f0022 0x7c0018011107a 0x234a005c001091e 0x2e001800b0eba)) (q (w 0x123c00581311281 0xe4001800100da 0x22006c82f0017 0x197c1e1802d06c6) (w 0x2b5c0a9852108fa 0x3406f83d309ee 0x240447b848f000a 0x23b4466800100da)))) (q (q (q (w 0x2601c80030016 0xd8c23d83eb0751 0x116c02f86bf1496 0x4047b580e10e96) (w 0x168c41a89290396 0x7840ac80d30c16 0x4ec06b8003000a 0x12c13e835515a6)) (q (w 0x368c07c83030066 0xe40088009159a 0x2922005c001091e 0x201c656842b04a2) (w 0x2bc4f680c90ad2 0xe419681710a6a 0x235c25c848f0096 0x2400588e50002))) (q (q (w 0x2b1462588f28017 0x5e447d866b0cee 0x38c47c80c70802 0x2bc0f089ed047e) (w 0x5c408484b914f6 0x23fc196837f0a6a 0x24025800b11e2 0x46a004c001091e)) (q (w 0x244a080eb0312 0x123c001803900da 0x8441d40038002 0x6d406b81008013) (w 0xe42e28009106a 0x123c06d830304fa 0x7c06d883d0002 0x2bc0a140098006))))) (q (q (q (q (w 0x211c41c8843065a 0xe4001804b0b8e 0x2e5668001091e 0x171c2e28201026d) (w 0x424780390096 0x2c2006c08105ba 0x4601c801f1bd6 0x6540db817102fd)) (q (w 0x446f58031091e 0x123c02585c7001a 0x2400580390002 0x175407d40098006) (w 0x8446980a5064a 0x7c01c80031dd2 0x235c65681ee8017 0x44402683d90016))) (q (q (w 0x26742e384bd0102 0x2446d88e51dd2 0xc000801f0072 0x13dc06f80528013) (w 0x8c42f4827d105e 0x7404e88f50b8a 0x7ba005c039003e 0x6400588f117ca)) (q (w 0x12f4040804d0222 0x233447f809d003a 0xe4000801f0012 0x378c0af40098006) (w 0x9f401c8001091e 0x46c1a980211282 0x7c001800901d6 0xe4000806d091e)))) (q (q (q (w 0xc0c080008007 0xe71480708003 0xc0c14580f90251 0x41a640098c02) (w 0x414482a08017 0xcf41518050801b 0x435b86bb0b7a 0x14407480248023)) (q (w 0x5ac175803f045e 0x2d3c0a685770afa 0x6600081750bd2 0x76012807502a1) (w 0x7e000801906a1 0x59a014c0ab0915 0x148c0de816b005e 0x403580ad012e))) (q (q (w 0x25c0cb816a805b 0x9400e8075031e 0xb6000817d005a 0x3b2c1d98a650051) (w 0x74056809700ae 0x5f4047808105f2 0x12f4000817505ce 0x2c00f854d0053)) (q (w 0x1aa4189800e805f 0xb12018c00105ce 0x123c01082e7005a 0x7c39d800102ea) (w 0x4c18e802f0a9a 0x8405140338042 0x23b2019c033005e 0x4010802701b2)))))) (q (q (q (q (q (w 0x16f2017c033005e 0xce433b817508e6 0x41738b4109a6 0xbe017800106a2) (w 0x24ea019c0d90271 0xa7a01ac021003e 0x407440398002 0xfe00080ec8077)) (q (w 0x3d2022c00101dd 0x451d40478002 0x12e00082be8093 0xa1a026c00105cd) (w 0x40d340518002 0x15e00082ee80a7 0x5aa02cc001147d 0x42c0405d8002))) (q (q (w 0x196000858880bf 0x1662033c0010b19 0x42d040718002 0x1d600085a480e7) (w 0x16ba03bc0010b4d 0x42d940798002 0x22e00085bc810b 0xa3a047c0010b91)) (q (w 0x410e40938002 0x27600082388137 0xd4204fc001029d 0x417c40a38002) (w 0x29e0008140814b 0x167a00bc001002d 0x407940a98002 0x2b600081848157)))) (q (q (q (w 0x9a057c00102e9 0x40b940278002 0x236000808c8163 0x63a059c00102f9) (w 0x404140b78002 0xae000802a8107 0x2d205cc0010671 0x401b40b58002)) (q (w 0x2cc53b801c8003 0x644ae80af009a 0x28c2cd802f0016 0x482005c03501b2) (w 0x1c412b80250076 0xc40e24019822e 0x2c017895712ba 0x4fc00a894c803b))) (q (q (w 0x25dc037898f0026 0xd4005801d003e 0x18c4014400b8042 0xbc26640158016) (w 0x2d200ac021002a 0x5400586310102 0xb1401981e28017 0x76044893c802b)) (q (w 0x7e020812f12bd 0x56162819d0029 0x1d42578c650049 0x3c33d80728043) (w 0x2ac00084b30212 0x2a2000c00b0096 0x2040918dbf0722 0x4084800b097a))))) (q (q (q (q (w 0x2341ba80428003 0xac0b682570122 0x20404a80190246 0x2534007c0ab0992) (w 0x82000c001125e 0xc714803f0046 0x2652010c8e50007 0xc47640238006)) (q (w 0x2582014c8ef11fe 0xbe4a189310006 0x330c224800912f5 0x2c31884af0006) (w 0x1d401240038042 0x4001810f021a 0x18c405240038046 0xc0c60c880f02da))) (q (q (w 0xe000800311a6 0x20440b684c90031 0x235449783031832 0xa401780010006) (w 0xe35480608003 0xec022818b1b7d 0x2c25e80810246 0x26000810908e2)) (q (w 0x2c0a010c4f50db5 0x1ec0b6811d01a6 0xa602280248047 0x2bf454b80231021) (w 0xb5c0d680b706c6 0x1484197855d05a6 0x13dc0b2804f1cae 0x241c4a28837013e)))) (q (q (q (w 0x250c1818a7f1292 0x2400088ef0016 0xe2000c00911aa 0x260128047011a) (w 0x22000c0270001 0x12470840098136 0x409c80010047 0x105418180548003)) (q (w 0x3c000851f091e 0x3e00083290146 0x1740b380510125 0x25e404080870056) (w 0x96000800f000e 0x123c20a81331269 0x28c00780250002 0x263a007c00101b2))) (q (q (w 0x4051800f0452 0x411a88e2801f 0x1b6402b400f801e 0x2aac5a08679011e) (w 0xbe4e68e3c804b 0x19e455540318d56 0x3b8c0b2861900ae 0x28c01888fb1086)) (q (w 0x4247800f0066 0xb14017893a8063 0x3c01986ab0062 0x23f2007c001091e) (w 0x29c4ca402f80fe 0xd60a588e28063 0x83a007c027001d 0x204091802d011a)))))))) (q (q (q (q (q (w 0x2ac06c8065139a 0x1bac00786310e76 0xb600080a3000e 0xb1449b801b0685) (w 0x123c002802d11da 0x6e00080d9001e 0x2c4b6843312dd 0x123c00d8034805b)) (q (w 0x2ac012401b8002 0x9600d80a30996 0xdf4476851f0f3d 0x3c00d86ab0066) (w 0x234c0128001091e 0x4247801b0066 0x2007c027004a 0x94a000c00f0082))) (q (q (w 0x42403c8125173e 0x62007c4b902e2 0x9c47e401982e2 0x426780188037) (w 0x25c4036802c8003 0x66000800b12da 0x96046809d00ed 0x2042648123152e)) (q (w 0x94107402d8156 0x16404084c90246 0xb4003802588e2 0x2040f440358146) (w 0x324c4ed84dd01a6 0x57c0b28d510042 0x17140078109003e 0x542ba8005027a)))) (q (q (q (w 0xd400c801d01b2 0x145401440058002 0x29a404c80810246 0x265c35385470212) (w 0x7400a80d9000a 0x25f2002c001006a 0x44a980050006 0x7400084228007)) (q (w 0xe000800301b2 0x3e001802d0025 0x3c00980070145 0x18c4bc40038006) (w 0x44a78997000a 0x140728978801f 0xc0078997129e 0xc012400f8002))) (q (q (w 0x6400a837c8033 0x3c001848f000a 0x8c01940038002 0x22c0de805c800b) (w 0x2aac0d48151012e 0x2664024800d00de 0x25041f880010006 0xc3ff800d8002)) (q (w 0x14006800301e2 0x1c05340038006 0xc0138900800b 0xc01740078002) (w 0x33401e8001003a 0xc0b4800700da 0xac0b0400d8002 0x20c004834500d6))))) (q (q (q (w 0x3447e871b0442 0x74003800302d2 0xbc477400d8002 0x1c036801d0006) (w 0x1a4408400f8002 0x13b423f8bb3017a 0x2c4033815f0012 0x18c40188053002e)) (q (w 0x4005800700da 0x4007800d003a 0x74003806d000a 0x17c3e340058002) (w 0x27ec4ca8053188a 0x2c00188fd000e 0x3431880050002 0x4ba002c001003a))) (q (q (w 0x284000800500b6 0x4003801d001e 0x1c74083801c8013 0xc47e800512be) (w 0x160008009000e 0x11c400980030035 0xc32002c007000a 0x240434f80b90f02)) (q (w 0xe0008003000a 0x131c056801100f9 0x1244a083f11556 0x40028003010a) (w 0x1c042849e800f 0x400280030046 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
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
  intro h20 h28 h44 h58 h59 h62 h64 h76 h78 h79 h91 h92 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3899,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1082 21),(R u101 Z1941 101),Z2811⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4010,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 Z1245 57),Z2161,(R u121 Z2941 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4078,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1558,Z2356,Z3259⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4155,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1782,Z2557,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3916 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z2849⟩,⟨⟨(R u79 Z344 79),(R Z4027 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1336 u92 92),Z2217,(R u121 Z3027 121)⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4096,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,Z1609,Z2390,Z3302⟩,⟨Z923,(R u100 Z1846 100),Z2606,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3956 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2045,Z2888⟩,⟨⟨(R u1 Z421 1),Z4044,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1458 21),(R u100 Z2260 100),(R u57 Z3118 57)⟩,⟨⟨Z690,Z4123,Z690,Z690⟩,Z1652,(R u79 Z2424 79),Z3318⟩,⟨Z972,(R u37 Z1880 37),Z2646,Z3696⟩⟩,⟨⟨⟨Z139,Z3992,Z139,Z139⟩,Z1218,Z2086,(R u57 Z2925 57)⟩,⟨⟨Z479,(R Z4061 u91 91),Z479,Z479⟩,Z1517,(R u101 Z2304 101),Z3206⟩,⟨⟨Z791,(R Z4139 u62 62),Z791,Z791⟩,Z1712,Z2476,Z3415⟩,⟨(R u21 Z1052 21),(R u37 Z1907 37),Z2766,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3903,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1102 u150 150),(R u37 Z1960 37),Z2815⟩,⟨⟨(R Z270 u5 5),(R Z4014 u62 62),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),Z2167,(R u121 Z2945 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4084,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1571,Z2367,Z3263⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4159 u62 62),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u100 Z1796 100),(R (R Z2565 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3943 u20 20) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1141 21),Z2009,Z2853⟩,⟨⟨Z386,(R Z4031 u20 20),Z386,Z386⟩,(R Z1340 u92 92),Z2221,(R u121 Z3039 121)⟩,⟨⟨Z618,(R Z4100 u62 62),Z618,Z618⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2408 u15 15),Z3306⟩,⟨Z927,(R u100 Z1857 100),(R (R Z2615 u59 59) u179 179),Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3960 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,Z2051,Z2895⟩,⟨⟨(R u65 Z441 65),(R Z4048 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1481 85),(R u100 (R u76 Z2264 76) 100),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z753 79),Z4127,(R u79 Z753 79),(R u79 Z753 79)⟩,Z1656,(R u79 Z2428 79),Z3323⟩,⟨(R Z988 u91 91),(R u101 Z1889 101),Z2658,Z3746⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3998,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1222,(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z488 76),Z4065,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1530,(R u101 Z2322 101),Z3210⟩,⟨⟨(R (R Z798 u12 12) u15 15),Z4143,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,(R Z1734 u36 36),Z2483,Z3425⟩,⟨(R u85 Z1064 85),(R u37 Z1912 37),Z2790,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u37 Z1971 37),Z2830⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z4018 u20 20) u91 91),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1305,Z2181,(R u121 Z2976 121)⟩,⟨⟨(R u76 Z592 76),Z4088,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u79 Z1587 79),(R Z2378 u78 78),Z3294⟩,⟨⟨Z883,(R Z4163 u62 62),Z883,Z883⟩,(R u100 Z1800 100),(R Z2589 u116 116),Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3947 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1154 u151 151),Z2026,Z2859⟩,⟨⟨Z402,Z4035,Z402,Z402⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2252,(R Z3099 u116 116)⟩,⟨⟨(R u79 Z660 79),Z4115,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2413,Z3310⟩,⟨Z934,(R (R u100 Z1868 100) u116 116),(R (R Z2620 u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,Z2057,(R Z2906 u116 116)⟩,⟨⟨Z455,(R Z4052 u91 91),Z455,Z455⟩,Z1496,(R u76 Z2268 76),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z769 79),(R Z4131 u62 62),(R u79 Z769 79),(R u79 Z769 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2439,Z3328⟩,⟨Z1027,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3752⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4002,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1226,Z2117,(R u121 Z2933 121)⟩,⟨⟨(R u76 Z500 76),Z4070,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1541,Z2333,Z3231⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4147,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,(R u100 Z1751 100),Z2487,Z3441⟩,⟨(R u85 Z1069 85),(R u101 Z1932 101),Z2794,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2839⟩,⟨⟨(R u79 Z334 79),(R Z4023 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z604 76),Z4092,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u79 Z1599 79),Z2383,Z3298⟩,⟨⟨(R Z906 u20 20),(R Z4167 u62 62),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1810,(R Z2593 u116 116),Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3952 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R Z2034 u36 36),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,(R (R Z1367 u59 59) u155 155),(R u76 Z2256 76),(R (R Z3103 u92 92) u116 116)⟩,⟨⟨Z683,Z4119,Z683,Z683⟩,Z1641,(R u79 Z2417 79),Z3314⟩,⟨(R Z957 u20 20),(R u37 Z1875 37),(R Z2642 u116 116),Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R u57 Z2070 57),(R Z2910 u116 116)⟩,⟨⟨Z469,(R Z4057 u91 91),Z469,Z469⟩,Z1506,(R u37 Z2281 37),Z3200⟩,⟨⟨(R u79 Z774 79),Z4135,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3375⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101),Z3773⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4006,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1232,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,(R Z1551 u78 78),Z2344,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u76 Z820 76),Z4151,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1755,(R u121 Z2516 121),Z3488⟩,⟨(R u21 Z1077 21),(R u101 Z1937 101),Z2802,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3900 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),Z1957,Z2812⟩,⟨⟨Z261,Z4011,Z261,Z261⟩,(R u57 Z1248 57),Z2164,(R u121 Z2942 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4081,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1560,Z2358,Z3260⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4156,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1785,Z2560,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3917,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1131 21),(R u101 Z1997 101),Z2850⟩,⟨⟨(R Z349 u69 69),(R Z4028 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1337 u92 92),Z2218,(R u121 Z3028 121)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4097,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1614,Z2394,Z3303⟩,⟨Z924,(R u100 Z1849 100),Z2607,Z3637⟩⟩,⟨⟨⟨Z87,(R Z3957 u78 78),Z87,Z87⟩,(R u85 Z1171 85),(R u100 Z2048 100),Z2889⟩,⟨⟨(R Z429 u137 137),Z4045,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1461 21),Z2261,(R u57 Z3124 57)⟩,⟨⟨(R Z692 u142 142),Z4124,(R Z692 u142 142),(R Z692 u142 142)⟩,(R Z1653 u92 92),Z2425,Z3319⟩,⟨Z981,(R u37 Z1882 37),Z2648,Z3703⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3995,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1219,(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨(R Z480 u12 12),(R Z4062 u91 91),(R Z480 u12 12),(R Z480 u12 12)⟩,(R Z1524 u62 62),(R u101 Z2311 101),Z3207⟩,⟨⟨Z792,Z4140,Z792,Z792⟩,Z1729,Z2478,Z3417⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),Z2769,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3904,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1103 85),(R u37 Z1961 37),Z2823⟩,⟨⟨Z285,Z4015,Z285,Z285⟩,(R u121 Z1280 121),Z2168,(R u121 Z2973 121)⟩,⟨⟨(R u76 Z547 76),Z4085,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1577 u15 15),Z2369,Z3291⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4160,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u100 Z1797 100),(R (R Z2566 u58 58) u178 178),Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3944 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),Z2011,Z2855⟩,⟨⟨Z399,(R (R Z4032 u20 20) u62 62),Z399,Z399⟩,Z1353,Z2222,Z3052⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4101,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2409,Z3307⟩,⟨Z929,(R (R u100 Z1865 100) u116 116),(R (R Z2616 u59 59) u179 179),Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3981 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R u100 Z2054 100),Z2900⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),(R u76 Z2265 76),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z754 79),Z4128,(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z1657 u92 92),Z2429,Z3325⟩,⟨Z1016,(R u101 Z1890 101),Z2700,Z3747⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3999,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1223,(R u121 Z2106 121),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z489 76),Z4066,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1533,Z2325,Z3211⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4144,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,(R Z1735 u36 36),Z2484,Z3427⟩,⟨(R u85 Z1065 85),(R u37 Z1913 37),Z2791,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),Z2832⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4019 u20 20),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z593 76),Z4089,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1588,(R Z2379 u78 78),Z3295⟩,⟨⟨Z900,Z4164,Z900,Z900⟩,(R u100 Z1801 100),(R Z2590 u116 116),Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3948 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),Z2027,Z2862⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u76 Z2253 76),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4116,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1634,Z2414,Z3311⟩,⟨Z936,(R (R u100 Z1869 100) u116 116),Z2639,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3985 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1203 u20 20),Z2061,(R Z2907 u116 116)⟩,⟨⟨Z459,(R Z4054 u91 91),Z459,Z459⟩,Z1500,(R u100 (R u76 Z2269 76) 100),Z3187⟩,⟨⟨(R u79 Z771 79),Z4132,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2444,Z3351⟩,⟨(R Z1036 u92 92),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3755⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4003,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1227,Z2135,(R u121 Z2934 121)⟩,⟨⟨(R u76 Z501 76),Z4071,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1544,Z2336,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z811 79),Z4148,(R u79 Z811 79),(R u79 Z811 79)⟩,(R u100 Z1752 100),Z2488,Z3447⟩,⟨(R u85 Z1073 85),(R u101 Z1933 101),Z2795,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2840⟩,⟨⟨(R u79 Z335 79),(R Z4024 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1322,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z606 76),Z4093,(R u76 Z606 76),(R u76 Z606 76)⟩,(R Z1601 u91 91),Z2385,Z3299⟩,⟨(R Z907 u20 20),Z1811,Z2594,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3953 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u100 Z2042 100),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1447,(R u100 Z2257 100),(R (R Z3104 u92 92) u116 116)⟩,⟨⟨Z684,Z4120,Z684,Z684⟩,Z1646,(R u79 Z2418 79),Z3315⟩,⟨(R Z959 u20 20),(R u37 Z1876 37),(R Z2643 u116 116),Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3989,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,(R u57 Z2074 57),(R Z2911 u116 116)⟩,⟨⟨Z476,(R Z4058 u91 91),Z476,Z476⟩,Z1511,(R u37 Z2284 37),Z3203⟩,⟨⟨(R u79 Z775 79),Z4136,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3380⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101),Z3774⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4007,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1235,(R (R Z2142 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z528,Z4075,Z528,Z528⟩,Z1553,Z2347,(R (R Z3237 u59 59) u191 191)⟩,⟨⟨(R u76 Z821 76),(R Z4152 u62 62),(R u76 Z821 76),(R u76 Z821 76)⟩,Z1758,Z2541,Z3491⟩,⟨(R u21 Z1078 21),(R u101 Z1938 101),Z2803,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3901,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1084 21),Z1958,Z2813⟩,⟨⟨(R Z268 u5 5),Z4012,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u57 Z1251 57),Z2165,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z542 76),Z4082,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1562,Z2361,Z3261⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4157,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1787 u36 36),(R (R Z2562 u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3941 u78 78),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z2851⟩,⟨⟨(R Z374 u136 136),(R Z4029 u20 20),(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1338 u92 92),Z2219,(R u121 Z3036 121)⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4098,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,Z1620,Z2399,Z3304⟩,⟨Z925,(R u100 Z1853 100),Z2610,Z3639⟩⟩,⟨⟨⟨Z88,(R Z3958 u78 78),Z88,Z88⟩,Z1180,(R u100 Z2049 100),Z2893⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1462 21),(R u76 Z2262 76),(R Z3129 u62 62)⟩,⟨⟨(R Z695 u142 142),Z4125,(R Z695 u142 142),(R Z695 u142 142)⟩,(R Z1654 u92 92),(R u79 Z2426 79),Z3321⟩,⟨(R Z983 u91 91),(R u37 Z1885 37),Z2649,Z3742⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3996,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1220,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨(R Z481 u12 12),(R (R Z4063 u62 62) u91 91),(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1525 u62 62),(R u101 Z2317 101),Z3208⟩,⟨⟨Z793,Z4141,Z793,Z793⟩,Z1730,Z2481,Z3420⟩,⟨(R u85 Z1060 85),(R u37 Z1910 37),(R Z2777 u62 62),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3905,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2824⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,(R Z1282 u91 91),Z2169,(R u121 Z2974 121)⟩,⟨⟨(R u79 Z551 79),Z4086,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u79 Z1582 79),Z2372,Z3292⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4161,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u100 Z1798 100),(R (R Z2567 u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3945 u78 78) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1143 21),Z2019,Z2856⟩,⟨⟨Z400,(R Z4033 u20 20),Z400,Z400⟩,Z1355,Z2250,Z3084⟩,⟨⟨(R u79 Z656 79),Z4102,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1630 u64 64) u160 160),Z2411,Z3308⟩,⟨Z930,(R u100 Z1866 100),(R (R Z2618 u59 59) u179 179),Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3982 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1196,(R u100 Z2055 100),Z2901⟩,⟨⟨(R u65 Z446 65),(R Z4050 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1490 85),(R u100 Z2266 100),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z756 79),Z4129,(R u79 Z756 79),(R u79 Z756 79)⟩,(R Z1658 u92 92),Z2435,Z3326⟩,⟨Z1018,(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),Z3749⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4000,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1224,(R u121 Z2109 121),(R u121 Z2931 121)⟩,⟨⟨Z495,Z4068,Z495,Z495⟩,Z1537,Z2329,Z3225⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4145,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,(R u100 Z1749 100),Z2485,Z3428⟩,⟨(R u85 Z1066 85),(R u37 Z1914 37),Z2792,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u37 Z1974 37),Z2837⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4020 u20 20),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z596 76),Z4090,(R u76 Z596 76),(R u76 Z596 76)⟩,(R u79 Z1589 79),(R Z2381 u78 78),Z3296⟩,⟨⟨Z901,(R Z4165 u62 62),Z901,Z901⟩,Z1808,(R Z2591 u116 116),Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3950 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z2031,Z2869⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u100 Z2254 100),(R Z3101 u92 92)⟩,⟨⟨Z674,Z4117,Z674,Z674⟩,Z1636,(R u79 Z2415 79),Z3312⟩,⟨Z954,(R (R u100 Z1870 100) u116 116),Z2640,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3986 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1205 u20 20),Z2064,(R Z2908 u116 116)⟩,⟨⟨Z465,(R Z4055 u91 91),Z465,Z465⟩,Z1501,Z2276,Z3198⟩,⟨⟨(R u79 Z772 79),Z4133,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u37 (R u1 Z1677 1) 37),Z2450,Z3352⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101),Z3756⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4004,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1228,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z505,Z4072,Z505,Z505⟩,(R Z1547 u78 78),Z2340,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z812 79),Z4149,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u100 Z1753 100),(R u57 Z2490 57),Z3449⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2796,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2841⟩,⟨⟨Z336,(R Z4025 u20 20),Z336,Z336⟩,Z1331,Z2201,(R u121 Z2982 121)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4094,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1606,Z2387,Z3300⟩,⟨Z920,Z1817,Z2600,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3954 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R u100 Z2043 100),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z414 1),Z4042,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1449 21),(R u100 (R u76 Z2258 76) 100),Z3105⟩,⟨⟨Z687,Z4121,Z687,Z687⟩,Z1647,Z2420,Z3316⟩,⟨Z968,(R u37 Z1878 37),(R Z2644 u116 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨Z477,(R Z4059 u91 91),Z477,Z477⟩,Z1512,(R u37 Z2287 37),Z3204⟩,⟨⟨(R u79 Z776 79),Z4137,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3385⟩,⟨(R (R Z1041 u92 92) u116 116),Z1905,Z2753,Z3810⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4008,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u57 Z1239 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨Z532,Z4076,Z532,Z532⟩,Z1554,(R Z2353 u62 62),Z3245⟩,⟨⟨(R u76 Z822 76),Z4153,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1763,Z2547,Z3493⟩,⟨(R u21 Z1080 21),(R u101 Z1939 101),Z2804,(R Z3896 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3902 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u37 Z1959 37),Z2814⟩,⟨⟨(R Z269 u5 5),(R Z4013 u62 62),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1268 121),Z2166,(R u121 Z2944 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4083,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1566,Z2366,Z3262⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4158 u62 62),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1788 u36 36),(R (R Z2563 u58 58) u178 178),Z3517⟩⟩,⟨⟨⟨Z35,(R Z3942 u78 78),Z35,Z35⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z2852⟩,⟨⟨(R Z376 u136 136),(R Z4030 u20 20),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1339,Z2220,(R u121 Z3037 121)⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4099 u62 62),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,(R (R Z1627 u28 28) u160 160),(R Z2406 u15 15),Z3305⟩,⟨Z926,(R u100 Z1855 100),Z2613,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3959 u62 62) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u100 Z2050 100),Z2894⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1475 85),(R u100 Z2263 100),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z751 79),Z4126,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z1655 u92 92),(R u79 Z2427 79),Z3322⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),Z2652,Z3745⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,Z1221,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R Z483 u12 12),(R Z4064 u91 91),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1527,(R u101 Z2320 101),Z3209⟩,⟨⟨Z797,Z4142,Z797,Z797⟩,Z1732,Z2482,Z3424⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),(R Z2778 u62 62),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1105 85),(R u37 Z1970 37),Z2829⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4017 u20 20),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1288,Z2170,(R u121 Z2975 121)⟩,⟨⟨(R u79 Z556 79),Z4087,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1583,(R Z2377 u78 78),Z3293⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4162,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u100 Z1799 100),(R Z2588 u116 116),Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3946 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),Z2025,Z2858⟩,⟨⟨Z401,(R Z4034 u91 91),Z401,Z401⟩,Z1358,(R u100 Z2251 100),Z3090⟩,⟨⟨(R u79 Z657 79),Z4114,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3309⟩,⟨Z932,(R (R u100 Z1867 100) u116 116),(R (R Z2619 u59 59) u179 179),Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3983,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1197,(R u100 Z2056 100),Z2905⟩,⟨⟨(R u65 Z450 65),(R Z4051 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),(R u100 (R u76 Z2267 76) 100),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z767 79),Z4130,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1659,Z2437,Z3327⟩,⟨Z1021,(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),Z3750⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4001,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1225,Z2112,(R u121 Z2932 121)⟩,⟨⟨(R u76 Z499 76),Z4069,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1539,Z2330,Z3227⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R Z4146 u62 62),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,(R u100 Z1750 100),Z2486,Z3430⟩,⟨(R u85 Z1068 85),(R Z1931 u166 166),Z2793,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2838⟩,⟨⟨(R u79 Z331 79),(R Z4021 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z600 76),Z4091,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u79 Z1595 79),Z2382,Z3297⟩,⟨⟨Z903,Z4166,Z903,Z903⟩,Z1809,Z2592,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3951 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1159 85),(R Z2033 u36 36),Z2875⟩,⟨⟨Z405,Z4039,Z405,Z405⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2255,(R (R Z3102 u92 92) u116 116)⟩,⟨⟨Z681,Z4118,Z681,Z681⟩,Z1640,Z2416,Z3313⟩,⟨Z956,(R u37 Z1873 37),(R Z2641 u116 116),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1213,(R u57 Z2067 57),Z2909⟩,⟨⟨Z466,(R Z4056 u91 91),Z466,Z466⟩,Z1503,(R u37 Z2278 37),Z3199⟩,⟨⟨(R u79 Z773 79),Z4134,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3372⟩,⟨(R Z1038 u116 116),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101),Z3757⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4005,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1230,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R Z510 u78 78),Z4073,(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1550 u78 78),Z2342,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u79 Z813 79),Z4150,(R u79 Z813 79),(R u79 Z813 79)⟩,(R u100 Z1754 100),Z2511,Z3471⟩,⟨Z1076,(R u101 Z1936 101),Z2797,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1129,(R u101 Z1995 101),Z2842⟩,⟨⟨(R u79 Z343 79),(R Z4026 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1335 u92 92),Z2207,(R u121 Z3026 121)⟩,⟨⟨(R u76 Z613 76),Z4095,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1608,Z2388,Z3301⟩,⟨Z922,(R u100 Z1845 100),Z2604,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3955 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),(R u100 Z2044 100),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4043,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1456 21),(R u76 Z2259 76),(R u57 Z3117 57)⟩,⟨⟨Z688,(R Z4122 u62 62),Z688,Z688⟩,Z1648,(R u79 Z2421 79),Z3317⟩,⟨Z969,(R u37 Z1879 37),(R Z2645 u116 116),Z3692⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨⟨Z478,(R Z4060 u91 91),Z478,Z478⟩,Z1514,(R u37 Z2290 37),Z3205⟩,⟨⟨Z777,Z4138,Z777,Z777⟩,(R u101 (R u65 Z1704 65) 101),Z2475,Z3412⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),Z2765,Z3816⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4009,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1242 57),Z2156,(R u121 Z2940 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4077 u62 62),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1557,(R Z2354 u62 62),Z3258⟩,⟨⟨Z830,Z4154,Z830,Z830⟩,Z1765,Z2551,Z3500⟩,⟨(R u21 Z1081 21),(R u101 Z1940 101),Z2806,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
