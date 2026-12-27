import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912810108) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 1925339) (lf 16980599003)) (node (node (lf 1171471) (lf 136354743648356) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 1540282755446358086) (lf 3178789)) (node (lf 17044108140551) (lf 12550824091) (lf 1859683) (lf 3391845)) (node (lf 981871590655615122) (lf 11806208975238779502624) (lf 139104127590605) (lf 117657945423896))) (node (node (node (lf 9463472261) (lf 116560447045686) (lf 9463472261) (lf 9463472261)) (lf 1044928033423917192) (lf 6376005711) (lf 16980590828)) (node (lf 82814444134824463330082835) (lf 3959857203) (lf 136903762043033) (lf 3522869)) (node (lf 87421443301511) (lf 106115557187765) (lf 1062975421309026468) (lf 3359091)) (node (lf 103364630364300) (lf 1859779) (lf 16040927441) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 136352327729216) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 14027448465) (lf 3162371)) (node (lf 46731190542357) (lf 103915996995733) (lf 51133398294557) (lf 3162443)) (node (lf 7896026205551489900678) (lf 7084401006900703232156) (lf 7047274597) (lf 3416479)) (node (lf 35736342749201) (lf 5839118407) (lf 2056439) (lf 125354929586206))) (node (node (node (lf 84122371432581) (lf 117661971955796) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 14698569875) (lf 3195157)) (node (lf 99516339658901) (lf 1107989974220161190) (lf 14966972575) (lf 3473751)) (node (lf 118757524668552) (lf 106115691372719) (lf 876643) (lf 116557896908816)) (node (lf 99517145063557) (lf 1477237857751449668) (lf 2023639) (lf 876579)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 6241755205) (lf 16846119099)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 11879702673) (lf 12617996332616565440534) (lf 3260711)) (node (lf 47830433718279) (lf 35738222026805) (lf 1053968771944571074) (lf 3539301)) (node (lf 1286173) (lf 12953567420) (lf 1957999) (lf 15771828248))) (node (node (node (lf 11074117765) (lf 12214689846) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 14027448519) (lf 16980476092)) (node (lf 10403111059) (lf 12282405043) (lf 16711884953) (lf 3522871)) (node (lf 118207768879239) (lf 139100906021045) (lf 13208364209916567371846) (lf 3375481)) (node (lf 52228882915351) (lf 6778691653) (lf 130857723298000) (lf 15771861020))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 1712273) (lf 3252619)) (node (lf 46731190509573) (lf 99517749035156) (lf 12839492372788972978204) (lf 3293515)) (node (lf 10330320810210796666888) (lf 9298010295745849426076) (lf 128108608659625) (lf 3383707)) (node (lf 35736342700049) (lf 6912794631) (lf 2056419) (lf 136350046027806))) (node (node (node (lf 756683911430455428) (lf 15772319828) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702671) (lf 1531274456545771588) (lf 3408153)) (node (lf 117110136316053) (lf 9076653868811560468630) (lf 14967070879) (lf 3244381)) (node (lf 50029859676187) (lf 12953575599) (lf 1925347) (lf 136349106503696)) (node (lf 125906229502117) (lf 1477237857751433224) (lf 16577650871) (lf 12080971828)))) (node (node (node (node (lf 106662426886276) (lf 126455917625396) (lf 106662426886276) (lf 106662426886276)) (lf 1035927981531652230) (lf 14027432133) (lf 8389615677)) (node (node (lf 927837191354310790) (lf 16912449643) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 9076798002144061571222) (lf 3260715)) (node (lf 47830836371463) (lf 35738221977629) (lf 13134568226422340206660) (lf 3506535)) (node (lf 51131384602653) (lf 1597507) (lf 16040911023) (lf 10469269532))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 16040714439) (lf 137455464202430)) (node (lf 1220629) (lf 12282388627) (lf 8255152219) (lf 3375425)) (node (lf 118209782145171) (lf 139101174472885) (lf 13208364209366475784230) (lf 3506553)) (node (lf 855771350710796430) (lf 55531042021381) (lf 129757943038128) (lf 11275583518))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 5704933395) (lf 3350935)) (node (lf 83418980840616371454885892) (lf 30239992635415) (lf 1576312102422429726) (lf 3391829)) (node (lf 1261025489527668744) (lf 35738356211759) (lf 16712016101) (lf 83572547584016)) (node (lf 811043) (lf 118211393151111) (lf 1859763) (lf 12214255651))) (node (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 1531274456545656852) (lf 3244315)) (node (lf 117110136283269) (lf 8254890043) (lf 14966972575) (lf 3277151)) (node (lf 102815008792731) (lf 12819325087) (lf 68726792429613) (lf 10200834072)) (node (lf 1026919682631049348) (lf 12175328519692063703106) (lf 16712122600) (lf 1597608)))) (node (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (lf 128104447385737) (lf 15906480269) (lf 8389369917)) (node (lf 936845489248256136) (lf 11879653521) (lf 14564384981) (lf 3375413)) (node (lf 84023517438318590189256710) (lf 33538661785629) (lf 130307766132933) (lf 3211631)) (node (lf 103914386186381) (lf 811075) (lf 16040911055) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 125357211287616) (lf 2617434119) (lf 2617434119)) (lf 128655344124076) (lf 1712209) (lf 1126035162746568894)) (node (lf 46731190509587) (lf 1387141674136125476) (lf 14698569883) (lf 3375433)) (node (lf 118209782145159) (lf 103915996946589) (lf 9076843046387410583718) (lf 3277179)) (node (lf 18144022470681) (lf 954875284410613892) (lf 811091) (lf 10603749406))) (node (node (node (lf 1677795333) (lf 16643981379) (lf 1677795333) (lf 1677795333)) (lf 15906218125) (lf 14698586323) (lf 3383707)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 14967038159) (lf 3539285)) (node (lf 84122707067016) (lf 11732417495893935505438) (lf 1117020816129425576) (lf 100065222246416)) (node (lf 10773132750418740527108) (lf 1035945575395639430) (lf 16712130791) (lf 14227767331))) (node (node (node (lf 95118293049477) (lf 138552827412566) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 117112082825364) (lf 3359007)) (node (lf 1237015) (lf 12685107355) (lf 1818840) (lf 3514795)) (node (lf 102815008776339) (lf 12819226783) (lf 15906676909) (lf 105563317338136)) (node (lf 10846928735012479320070) (lf 1695939) (lf 8389615707) (lf 15436415078))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100067638165556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 1053962173398220994) (lf 16980598971)) (node (node (lf 43432789811215) (lf 138553766936676) (lf 43432789811215) (lf 43432789811215)) (lf 11879702697) (lf 1540282755446358038) (lf 3227941)) (node (lf 30238650343447) (lf 16845856923) (lf 6913040483) (lf 3424613)) (node (lf 981886983952629915) (lf 106115691421873) (lf 139104127590573) (lf 125354526933016))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 7449747535) (lf 139105000063164)) (node (lf 10134659219) (lf 3557187603) (lf 16711885013) (lf 3359031)) (node (lf 100615985504407) (lf 106115557187741) (lf 1062977070777794724) (lf 3391859)) (node (lf 846763051944411276) (lf 1613893) (lf 16040927409) (lf 125354795368476))) (node (node (node (lf 10134560903) (lf 138551351017536) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 1712333) (lf 3187075)) (node (lf 29138736029701) (lf 103915996881045) (lf 68725718556749) (lf 3195211)) (node (lf 7896026205551422750854) (lf 9298023808194401697964) (lf 8121032807) (lf 3441021)) (node (lf 18143888220177) (lf 6912860231) (lf 2023651) (lf 126454441230366))) (node (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 8043744303020015894674) (lf 3277077)) (node (lf 117108525703317) (lf 1107989974220161174) (lf 1826975) (lf 3490135)) (node (lf 1269787) (lf 106115691372703) (lf 1007723) (lf 117657408552976)) (node (lf 125906229469349) (lf 1477224662940811272) (lf 2023607) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 7315497029) (lf 2072701)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766697) (lf 122609976533143) (lf 3309863)) (node (lf 47832447000599) (lf 33539064504349) (lf 1876069) (lf 3359079)) (node (lf 51129237069845) (lf 106115624304816) (lf 1648378493627121710) (lf 136349643374616))) (node (node (node (lf 13221601413) (lf 15772074038) (lf 13221601413) (lf 13221601413)) (lf 483363) (lf 14966989007) (lf 16577716415)) (node (lf 14161207443) (lf 12550840499) (lf 1117012018962530456) (lf 3277117)) (node (lf 118209782161559) (lf 139100906021021) (lf 13208364209916567371814) (lf 3408249)) (node (lf 86440483642843358226989070) (lf 5704818693) (lf 130857723297968) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 1728595) (lf 3260675)) (node (lf 46732801187861) (lf 846776247694688404) (lf 1826911) (lf 3342667)) (node (lf 1261025489527685140) (lf 9298023808193998979228) (lf 16712016103) (lf 3178881)) (node (lf 303139) (lf 56630687948871) (lf 2056403) (lf 138549069316126))) (node (node (node (lf 756688309476966532) (lf 136353669906516) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040468655) (lf 1531274456545771540) (lf 3473689)) (node (lf 99516339626117) (lf 1531963) (lf 14967038159) (lf 3277149)) (node (lf 10404369013426501156891) (lf 12953575583) (lf 2056427) (lf 138548129792016)) (node (lf 125906229436549) (lf 647245) (lf 2039929) (lf 12215189558)))) (node (node (node (node (lf 1089541) (lf 12080472116) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 15906513101) (lf 68727732019293)) (node (node (lf 792713258540826760) (lf 16913358972) (lf 792713258540826760) (lf 792713258540826760)) (lf 12953460909) (lf 9076770979996205891734) (lf 3309867)) (node (lf 47832447049751) (lf 68723839311925) (lf 13134568226422340206628) (lf 3539303)) (node (lf 85837127663781805736280084) (lf 565315) (lf 1958095) (lf 11275567132))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 16040845519) (lf 137455464071358)) (node (lf 15944596496403) (lf 1482805) (lf 6376087635) (lf 3506497)) (node (lf 100615985488007) (lf 106115557073053) (lf 131407143297191) (lf 3539321)) (node (lf 999886538786652302) (lf 125908377247941) (lf 1007715) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 6107619411) (lf 3416479)) (node (lf 86321931657363) (lf 1396149973036711974) (lf 14967070935) (lf 3424597)) (node (lf 84122774184073) (lf 35738356211743) (lf 15638241449) (lf 86871082516496)) (node (lf 1351717) (lf 127008023044231) (lf 1728691) (lf 12885426211))) (node (node (node (lf 95118293082253) (lf 14362173526) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 118761551708356) (lf 3326235)) (node (lf 6641530511650192507012) (lf 4228341787) (lf 14967054545) (lf 3293535)) (node (lf 120407194837147) (lf 105015642808479) (lf 13429720636300764741676) (lf 11275534360)) (node (lf 1368103) (lf 1695949) (lf 16712122584) (lf 14228455508)))) (node (node (node (node (lf 2483200005) (lf 105565330604086) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 1062963875027648652) (lf 68726792364093)) (node (lf 936845489248239752) (lf 12953460881) (lf 136903762043093) (lf 3391797)) (node (lf 87421443301523) (lf 68723570810925) (lf 1062977070778040516) (lf 3285391)) (node (lf 846763051944411276) (lf 1614019) (lf 16040911023) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 5436465169) (lf 8389599297)) (node (lf 46732801122323) (lf 1387141674136125460) (lf 16846119067) (lf 3408201)) (node (lf 6715326495144419672198) (lf 139100905971885) (lf 9076870068535266164902) (lf 3309947)) (node (lf 35736342749213) (lf 1026932878448541828) (lf 811059) (lf 13087522846))) (node (node (node (lf 1677860873) (lf 16644595832) (lf 1677860873) (lf 1677860873)) (lf 8707709976289488437388) (lf 14295916691) (lf 3244301)) (node (lf 117108525670547) (lf 11437260579116744491030) (lf 1827031) (lf 3359063)) (node (lf 972861642219094152) (lf 106115691405495) (lf 1925227) (lf 105562780467216)) (node (lf 10773348923200854310916) (lf 4765294601) (lf 16712130775) (lf 14362001443))) (node (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605713) (lf 118761551593620) (lf 3440927)) (node (lf 17044108140563) (lf 16845873339) (lf 1818832) (lf 3309923)) (node (lf 120407194820755) (lf 7084410014100092207262) (lf 16980484301) (lf 10201096216)) (node (lf 10847144907794593103878) (lf 1794255) (lf 8389615675) (lf 1376363))))) (node (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 1679437) (lf 2056411)) (node (node (lf 43433863667727) (lf 15435915366) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783057) (lf 1540278906820018198) (lf 3309861)) (node (lf 47830836387863) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 981886983818403986) (lf 106115624304816) (lf 139104127393965) (lf 126454038577176))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 6375989319) (lf 16980590780)) (node (lf 10403094675) (lf 3959873587) (lf 14564368537) (lf 3408183)) (node (lf 118208171548823) (lf 139101174472891) (lf 1892455) (lf 3506547)) (node (lf 103364630315148) (lf 5704884293) (lf 15906709713) (lf 126454307012636))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 7315234829) (lf 14027432081) (lf 3195139)) (node (lf 46730922074117) (lf 103366241173668) (lf 51132995575837) (lf 3244363)) (node (lf 1253401) (lf 9298023808194401697948) (lf 8121032805) (lf 3506557)) (node (lf 35736342732825) (lf 6912925767) (lf 2023635) (lf 10604077086))) (node (node (node (lf 92919001391241) (lf 126458065109076) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 1744981) (lf 3277079)) (node (lf 99516071190661) (lf 1107986125593821334) (lf 14967070935) (lf 3539287)) (node (lf 17044376608787) (lf 12953575607) (lf 1941739) (lf 126453501706256)) (node (lf 125905424130181) (lf 1477237857080344584) (lf 16577781975) (lf 16643981347)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 819750800968704134) (lf 7315628109) (lf 8389615725)) (node (node (lf 783713206245908614) (lf 16643981419) (lf 783713206245908614) (lf 783713206245908614)) (lf 97318390276241) (lf 9076798002144061571270) (lf 3162411)) (node (lf 47830836371475) (lf 68723570860085) (lf 55531981545509) (lf 3408231)) (node (lf 51131384569883) (lf 12953567408) (lf 1958119) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 136351656640566) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 16040730831) (lf 16040845503)) (node (lf 14161240211) (lf 12148170899) (lf 1794139) (lf 3277119)) (node (lf 100615985488019) (lf 106115557138605) (lf 13208337187768711561254) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 6778560517) (lf 130857723101360) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 15301640259) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 5839167571) (lf 3293443)) (node (lf 46732801122309) (lf 103366241058964) (lf 52232909938719) (lf 3178833)) (node (lf 1261021641035644936) (lf 1564735) (lf 15638257833) (lf 3211649)) (node (lf 319523) (lf 56630687883271) (lf 2056371) (lf 1376291))) (node (node (node (lf 1155085) (lf 138552693194836) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 1531270608053633044) (lf 3490073)) (node (lf 117108525670533) (lf 4228358203) (lf 122609976598687) (lf 3342685)) (node (lf 10404369013426366930962) (lf 105015911309471) (lf 1941613) (lf 85772107743256)) (node (lf 810742502202318980) (lf 745549) (lf 25233924200) (lf 12886278208)))) (node (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 92919941079177) (lf 15906480325) (lf 68727731888189)) (node (node (lf 936828446616682632) (lf 138555109113976) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879686289) (lf 9076798002144061472918) (lf 3326251)) (node (lf 47832446984199) (lf 68723839311917) (lf 13134550210374361710628) (lf 3195245)) (node (lf 85837127663781805736230924) (lf 581699) (lf 1958063) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 116561118134336) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 16040714383) (lf 137454927200446)) (node (lf 29138736029715) (lf 29140480991253) (lf 8255168603) (lf 3522881)) (node (lf 118208171532423) (lf 139101174472877) (lf 9076870068535266394310) (lf 3187075)) (node (lf 999903581552459926) (lf 125907840311429) (lf 1007699) (lf 100066161770526))) (node (node (node (lf 1140924423) (lf 1925187) (lf 1140924423) (lf 1140924423)) (lf 12684992653) (lf 5839151123) (lf 3547567)) (node (lf 99516071190675) (lf 1396149973036711958) (lf 1827035) (lf 3473749)) (node (lf 119307280507017) (lf 34638576148511) (lf 136904835899561) (lf 11275468816)) (node (lf 55528894341157) (lf 963883583311200390) (lf 1126035161941164210) (lf 548899))) (node (node (node (lf 112710479126669) (lf 15772336214) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 118761551708308) (lf 3440925)) (node (lf 7822122132367603810436) (lf 8254906427) (lf 14899937488) (lf 3318163)) (node (lf 120407060603027) (lf 12819292335) (lf 16980484325) (lf 98966247473176)) (node (lf 56628540203047) (lf 1679555) (lf 16712007896) (lf 14362673238)))) (node (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 1695823) (lf 14020088513050138345532)) (node (lf 1812111379) (lf 1466419) (lf 16711885015) (lf 3473717)) (node (lf 100615582834835) (lf 68723570810909) (lf 1062977070778040484) (lf 3342703)) (node (lf 86321998758028) (lf 1630403) (lf 16040960209) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 12885778496) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 1513254010252525584) (lf 25770819648)) (node (lf 15944596496389) (lf 1387137825643986964) (lf 1126021967331868826) (lf 3457353)) (node (lf 7895918115861830975622) (lf 139100905971869) (lf 1908841) (lf 3342715)) (node (lf 18144022437905) (lf 1026937276495052932) (lf 679987) (lf 116558836432926))) (node (node (node (lf 92918464454791) (lf 16912449603) (lf 92918464454791) (lf 92918464454791)) (lf 1433647) (lf 14698602707) (lf 3490067)) (node (lf 117110136283283) (lf 105015642742935) (lf 14967038111) (lf 3408215)) (node (lf 118757524684948) (lf 106115691405471) (lf 893035) (lf 9664225296)) (node (lf 99517413531813) (lf 7047012361) (lf 16712130743) (lf 15301640227))) (node (node (node (lf 112711552966797) (lf 15301697636) (lf 112711552966797) (lf 112711552966797)) (lf 1369121227842879504) (lf 1761367) (lf 3490079)) (node (lf 30238247673875) (lf 12819325083) (lf 14899937488) (lf 3342691)) (node (lf 120409073901723) (lf 1581121) (lf 16980484269) (lf 13087473688)) (node (lf 100617059377319) (lf 1925327) (lf 13946297033705294348346) (lf 1925288))))) (node (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 6241787981) (lf 2056379)) (node (node (lf 96216999387271) (lf 15772467302) (lf 96216999387271) (lf 96216999387271)) (lf 12953460911) (lf 1540282755446259734) (lf 3211559)) (node (lf 30238247673863) (lf 1548349) (lf 15504023779) (lf 3506533)) (node (lf 981886983952621714) (lf 106115624304816) (lf 9298226494919463764140) (lf 10201423896))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 385059) (lf 7449862223) (lf 139105000063164)) (node (lf 14161191059) (lf 3691405331) (lf 136903762026649) (lf 3506487)) (node (lf 100615582834823) (lf 103916399665309) (lf 56631493189671) (lf 3252619)) (node (lf 1302559) (lf 6778626117) (lf 15906513073) (lf 10469859356))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 14027432081) (lf 3227907)) (node (lf 46732801155093) (lf 103366241173652) (lf 68725718556701) (lf 3260747)) (node (lf 18143619751945) (lf 9298023808194401632412) (lf 15638257893) (lf 3539325)) (node (lf 35736342732817) (lf 5839052807) (lf 2023603) (lf 15771877406))) (node (node (node (lf 684626317392527492) (lf 14227955796) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 51132995510293) (lf 3375385)) (node (lf 117108257235077) (lf 1107989974220062870) (lf 122610245099679) (lf 3178845)) (node (lf 32437673631771) (lf 106115691307167) (lf 1958123) (lf 15771762704)) (node (lf 99517413499013) (lf 1477237857751449608) (lf 16577781943) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 1035923583082487942) (lf 7315496973) (lf 8389615709)) (node (node (lf 927837190414786694) (lf 16644923512) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686313) (lf 8191327264458147414166) (lf 3244331)) (node (lf 47832446984211) (lf 35738221977645) (lf 59930162274341) (lf 3457383)) (node (lf 51129505521685) (lf 12953551024) (lf 16040911055) (lf 86871887822876))) (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 14966972615) (lf 137455464202462)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 6376104027) (lf 3350935)) (node (lf 118208171532435) (lf 106115557138589) (lf 13208364209916567142438) (lf 3473785)) (node (lf 122608365592731) (lf 55531042086981) (lf 130857454665904) (lf 10603487262))) (node (node (node (lf 13355901063) (lf 15302418532) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 6107603027) (lf 3326211)) (node (lf 83417800140907063963435012) (lf 1499191) (lf 52232641437727) (lf 3375445)) (node (lf 1261025489527685128) (lf 35738356244535) (lf 136904835915945) (lf 3342721)) (node (lf 417827) (lf 127008023109831) (lf 1859795) (lf 12080021539))) (node (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 12544200348022960848916) (lf 3522841)) (node (lf 117110136348821) (lf 4094124083) (lf 14967038111) (lf 3211615)) (node (lf 87421711769747) (lf 12819325111) (lf 68726792429645) (lf 86871619387416)) (node (lf 1026915284316102788) (lf 745551) (lf 136905708339416) (lf 1376323)))) (node (node (node (node (lf 2483101701) (lf 136351522422836) (lf 2483101701) (lf 2483101701)) (lf 128104447402121) (lf 13758931085) (lf 8389501021)) (node (lf 936845489248256140) (lf 12953460905) (lf 9076798001593970114710) (lf 3309873)) (node (lf 84022336846697872777953286) (lf 68723839311901) (lf 13134568226422339960868) (lf 3162479)) (node (lf 103914386186389) (lf 680003) (lf 16040714415) (lf 100066027552796))) (node (node (node (lf 4764803079) (lf 117660629778496) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 8781650092566125265038) (lf 135255903944894)) (node (lf 46730922074131) (lf 33538661720085) (lf 14967070875) (lf 3547567)) (node (lf 118209782210711) (lf 139101174472861) (lf 9076870068535266394278) (lf 3219847)) (node (lf 999903581552427150) (lf 125908377182341) (lf 1007667) (lf 105563719991326))) (node (node (node (lf 1677795335) (lf 1597547) (lf 1677795335) (lf 1677795335)) (lf 15906349229) (lf 14430150867) (lf 3358983)) (node (lf 117108257235091) (lf 1396146124410372118) (lf 14967070879) (lf 3490133)) (node (lf 119307280490633) (lf 34638307647519) (lf 16712016041) (lf 98965710602256)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 2040055) (lf 1597475))) (node (node (node (lf 112711552868493) (lf 136353804124246) (lf 112711552868493) (lf 112711552868493)) (lf 16040452239) (lf 972894631594852500) (lf 3522845)) (node (lf 7822230220957683957892) (lf 12819341499) (lf 14899937488) (lf 3342687)) (node (lf 120409073885339) (lf 12819292319) (lf 15906676941) (lf 100065759117336)) (node (lf 56628540137479) (lf 1794253) (lf 2056315) (lf 15302197348)))) (node (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 5436465223) (lf 139105067180221)) (node (lf 3422724115) (lf 3691421747) (lf 14564384921) (lf 3506485)) (node (lf 118207768879251) (lf 95509714830349899919622172) (lf 1044961022799544484) (lf 3482023)) (node (lf 103364630364308) (lf 1728707) (lf 16040960177) (lf 116558702215196))) (node (node (node (lf 79187223900077411688054791) (lf 15772155968) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315267629) (lf 1712335) (lf 25770786880)) (node (lf 29139004497941) (lf 1387141674136010772) (lf 68725718605909) (lf 3490121)) (node (lf 7896026205551489900690) (lf 139100905906333) (lf 66527500755045) (lf 3391869)) (node (lf 35736342749209) (lf 1630279) (lf 1666398938913718322) (lf 117658348077086))) (node (node (node (lf 92919001325703) (lf 16913031292) (lf 92919001325703) (lf 92919001325703)) (lf 4228243495) (lf 14430134419) (lf 3178773)) (node (lf 86321931657349) (lf 855784546461073558) (lf 1827023) (lf 3424599)) (node (lf 118757524684936) (lf 12953575611) (lf 909419) (lf 13087408144)) (node (lf 125905692598437) (lf 7046995977) (lf 2023655) (lf 15435874339))) (node (node (node (lf 918828891648401540) (lf 15772450916) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783081) (lf 52232641372183) (lf 3522847)) (node (lf 47830433718291) (lf 16845889723) (lf 1769680) (lf 3375461)) (node (lf 837756402579759250) (lf 35738356260897) (lf 15906480301) (lf 116558433779736)) (node (lf 96218610196615) (lf 1794243) (lf 2072827) (lf 16644374648))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb9a2fec5630bf9 0xb3216fc2df0b8e 0xb9e07581e70672 0xb3244bc2a905c5) (w 0x120a44cc0eb03c2 0x9440cd489b889a 0xda411c489d849e 0x1d04380489f86be)) (q (w 0x196436d84869143 0xaea451c14f0cce 0x1232452c29f018e 0x1b6a453c5e109d6) (w 0x22ae35c88a98e92 0x199c351c7490d45 0x52c457c2d5115b 0x1cfa458c0c7053e))) (q (q (w 0x1a040ed473f8e82 0x22ce00186410c86 0x14da45ac277011d 0x52a45bc5c70ba2) (w 0x172c31748b98216 0xbc1dd48bb8b8a 0x188423984750aea 0x61a45ec4590c02)) (q (w 0x22fe0ce81a505f2 0x120c460c8a90ccd 0x120a461c05b029e 0x172c23a48c58b7a) (w 0xa7c16a48c78c42 0x1882465c1131193 0x113423548cd8bfe 0x23462f08490919f)))) (q (q (q (w 0x1134469c1130909 0x123c2e2849491ab 0x125605f82ba891f 0x1a2246bc5bd0622) (w 0x15d440746898e36 0x15d443148d99032 0x170431048db90da 0xd741b3823891bb)) (q (w 0xd9e281852886bb 0x11d246fc5ff0c49 0x1d2436748e181d2 0x15d446648e38db6) (w 0x239e25287f291cb 0x11b2474c33111bd 0x113424088eb91c6 0x196439085be91db))) (q (q (w 0x23be27184f88e43 0x23c62ff833b0c49 0x1b82479c3790471 0x1a6247ac70f0e3e) (w 0x23e616988f78d46 0x145247dc37705bd 0xddc17148fd8b72 0x1d0436848ff8bc6)) (q (w 0x240e47f881a9203 0x1242482c72d0da5 0x17fc311490789ba 0x242e0ee82389213) (w 0x24363ca80e90f3d 0xe3a487c28b0471 0xa7c15e4911852e 0x24562ba86289227))))) (q (q (q (q (w 0xfc434986f50d91 0x176c2f94917845a 0x246e10182e49233 0xe1a48ec5dd0be5) (w 0x774166491f852e 0x248e19886249243 0x1a52492c36b0719 0x244a34ac22d0ca2)) (q (w 0x1d0439548f991f2 0x115c23a49278d36 0x23e614f88f89253 0xb7a495c5e305c5) (w 0xdac0db492d8406 0x24c619e8624925f 0x1ec2499c6030471 0x38c40549358226))) (q (q (w 0x8e2486c90d01c2 0x1d0434d4937848e 0x216e42d80109273 0x1a7a49dc57b0c51) (w 0x24fe36b893d8df2 0x1b524a0c46d057a 0x11b44a1c7050e3e 0xcf416349458a2a)) (q (w 0x25260fe82de928f 0x1b5a4a5c36f0471 0x175c2f846d78df2 0x78c14b8224929b) (w 0x25462b68628929f 0x11b44a9c9010e55 0x255e126823892ab 0x1c2a4acc4dd091d)))) (q (q (q (w 0x257637f895b8e92 0x16aa4afc6010979 0x178c17249618aea 0x25962de846c92c7) (w 0x17ca349c6930459 0x10542d449678bae 0x11840ba84bc92d3 0x1964385852892d7)) (q (w 0x25b614b838c8cb3 0x1a92497c4e3125d 0xa7c34d82d50ca6 0x1eec008496f9226) (w 0x25c62f482e48f77 0xe3a4a3c2a9128d 0x1cb43a14973866e 0x122432a86e492eb))) (q (q (w 0x18242ea49778d52 0x25e62de82ba8c13 0x191a4bdc5ff0c5d 0xcec11c497d8e4e) (w 0x25f4362497f8652 0xb224bec3f10006 0xaa4164490b9216 0x1b443a086ba9303)) (q (w 0x12f24c2c3e11307 0xa7c169498782e6 0xcac19f82389313 0x193e328864e9317) (w 0x1c0423485b90a21 0x8e2328c6530da2 0x1be43714653849e 0x251a4c6c6a70e03)))))) (q (q (q (q (q (w 0xabc11c498f81b2 0x251e07589469323 0x17c24c9c6010ba9 0xd6c1c449958bb2) (w 0x26661d48838932f 0x12024cdc3070715 0x15fc201499d889a 0xe742d785ab0852)) (q (w 0x16bc12685a8933f 0x126e24d85ee9343 0x17be2d489a10b0d 0xb5a4d1c6070471) (w 0xa7c24389a5931a 0x1be435f49a78216 0x19be32a866e8d7f 0xe3c1c6833306b9))) (q (q (w 0x26ae1d484689353 0x1d0a4d6c0c10f29 0x191c0014743920a 0x9941c346478c92) (w 0x16f4235464984da 0x10e42d44905857a 0x16bc2098586935f 0x5c40da49b18b56)) (q (w 0x182622e86089367 0x20924dac3a9101d 0xaa416249b78752 0x26ee17f85d49373) (w 0x8e2354c6550d51 0x31c48949bd8402 0x195632a86a0937f 0x8b2350c1e91371)))) (q (q (q (w 0x1b141f8468f8d1e 0x270619082388d8b 0x270e19c83270471 0x242a4e2c83f0f32) (w 0x242e2b585cd05f6 0x271e30284e9130d 0x19a24e4c05302a1 0x1aea34dc69b0e82)) (q (w 0xb416349cb9142 0x273e012806a939b 0xaf24e8c24f058d 0x1c7c35e49d3818e) (w 0x26b24eac66b0d7b 0x260c23649ad818e 0x275e02d87549307 0x19a24ecc5830a39))) (q (q (w 0x190400149db9202 0x22a434c46418c86 0x230646084848c87 0x2776226810b1172) (w 0x18c24d2c9a50909 0x15ac4d149df86ca 0x11ac4ed814a9347 0x278e4ed846a93c3)) (q (w 0x27960e581cf13a5 0xb624f3c2050fd9 0x17fc31849e986a6 0x27b608287b493d7) (w 0x11e44f7c3a307c5 0x27ce1db851e93e3 0xaea4fac5bd0909 0x53a49ec66d127a))))) (q (q (q (q (w 0xedc23d49d593aa 0x116c15885d493ef 0x27ee1b8863893f3 0x1ae24f3c9e71035) (w 0x19404c49fd8e92 0x2806058846a93ff 0x1e624fdc60713f5 0x26342424a03863a)) (q (w 0xcb44e042db85b6 0x281612783469383 0xd2a4ffc29913fd 0x17d21a2c3450462) (w 0x23dc15d434b8952 0x13de21484f6940f 0x16aa504c7490dfd 0x242505c5af0826))) (q (q (w 0x16e42944a0d84de 0x3043cb4a0f890a 0x284e26388ce9423 0x17142394a158182) (w 0x246250bc4a30be6 0x91c1624919893a 0x286612686230b9a 0x52250dc4c708d5)) (q (w 0x128c2f94a1d93b6 0x17642a585f0943f 0x1c0e4ba87029443 0x25d615489cd1371) (w 0x273622e84d30919 0xb32511c13110b5 0x18ca512c38f048e 0x289e2f4836509b6)))) (q (q (q (w 0x28a644d88e308d5 0x28ae19888931381 0xc8e19183330471 0x692516c4e30c65) (w 0x28be1c7824b8496 0x11b24f1c9e30291 0x240c3db4a319332 0xb12481c0f9020a)) (q (w 0x28ce11882ab03de 0xb9251ac7410e19 0xb3251bc04f00a2 0x16e42964a3983a6) (w 0x28f601881ee9477 0x14da455c8ab07c9 0x1140af4a3f8a0e 0x233c47184849483))) (q (q (w 0xb22467c44d078a 0x290e0728161004a 0x14b2522c2870719 0x1b8c2dd86f90e22) (w 0xe3c1b083228dc7 0xc8c4cb4a47871a 0x291c14982870472 0x121437182da932f)) (q (w 0x11bc3a1861c85b7 0x1d0e4a185108dc7 0x188a0b4c1690325 0xa4c1ae49438ada) (w 0x1c3a524c389071e 0x28d4368470f8e3e 0x292e21f84fc946b 0x293621f84d909f9))))))) (q (q (q (q (q (q (w 0xb8c1328127041d 0x3e41724a4f85c2 0x11a430b851694a3 0x1c12529c6cf0dfe) (w 0x8c0ae47058e3e 0xbdc502471f82be 0xe32502c2c9058e 0x17341634a5584ca)) (q (w 0x17344a1851694af 0x250e16682c703a6 0xd6c1b082930471 0x121252cc389071e) (w 0x22a43944a3b9476 0x29761ad823894b7 0xb8252fc1710609 0x67a530c5e306ca))) (q (q (w 0x254c2354a6382e2 0x29962ba862292a7 0x1b6a533c49f02bd 0xea424285151412) (w 0x24da504c503078a 0x286c3d5493784ce 0x24da534c0b101c2 0xe3c16382cd0556)) (q (w 0x29b62e882c494d7 0x13fa537c5d10591 0x193c0014a718826 0x29ce269848e8c9f) (w 0xe2253ac4db091d 0xa1c4e04a77869a 0x29ee10582e494f3 0xe3c1c683611381)))) (q (q (q (w 0x29fe1e282da94fb 0x19d424081a90325 0x1b4c3a0872d0dba 0xdd44a546758da2) (w 0x1b4e11a83468da3 0x18c24a5c1eb0591 0x62c0d64a818b12 0x1b3c33d846d08d2)) (q (w 0x1b6c36f87490e5a 0x19ee22683a90906 0x18c436dc27105c1 0x1b7e2f185ff06ea) (w 0xaa444b826d05c9 0x170430182390e5b 0x2a16281852a9507 0xb22543c5e7112d))) (q (q (w 0x136c46849d193a2 0x260e4c183e491a3 0xb7a35ac6b70d69 0x1b4444b4a8984ca) (w 0x2a36224809a9517 0xf14547c5030a59 0x2a2e2f18a8a9523 0x2a4e1b285e3112d)) (q (w 0x2a5615486df12fd 0x11c254bc9a30c61 0x2c09f4a1d943a 0xd741c6413f8282) (w 0x1c2c4fe83e48283 0x27f602682e08e17 0x13e254cc26b1345 0xc9411c4a9b8996))))) (q (q (q (q (w 0x32c50d4a9d866a 0x8bc11a8348953f 0x2a7413589ea9543 0x2a9628385349547) (w 0x2a261b08a890719 0x11da514c44d1451 0xf142404aa7804e 0x19fe35b867e9553)) (q (w 0x18dc31985951345 0xb541a686329557 0xb22556c5b70bee 0x174c2be8575147a) (w 0x1294470847b118e 0x48c47f48e181d2 0x23cc5554a3d8552 0x23ce2ef858d13f6))) (q (q (w 0x2abe3e58113105d 0x29e653e8a7914b1 0x29f61968293071d 0x2ac631085c90a41) (w 0x268c11c83710c65 0x17342b286229567 0xcc41c482c714d6 0x18d42e0863694d7)) (q (w 0x1f0c08988268c6b 0x2ad61d488828c6f 0xa6014825103dd 0x283245ac4351169) (w 0xe741eb4a0d8092 0x14261d0850887af 0x118a1eac39d07a9 0xe6c1dc4463873e)))) (q (q (q (w 0xeee1cd83ba8773 0xf621dec39b0779 0x15942c343d9873a 0x2ade2ee88968b0f) (w 0x17c224dc5db0935 0x15742b94ab98bba 0x7e60e681f88ae7 0x7620fdc1cd03f5)) (q (w 0x157c2c541d98396 0x14162b085048b17 0x2a420edc1cb03b5 0x44c4f44a918a82) (w 0x286619d8a1893d3 0x240a119c233133d 0xffc45e49038216 0x267e415889e917b))) (q (q (w 0xa459c1cb1165 0x1914001464d8c9a 0xe32580028c8b 0x28201fc657007d) (w 0x1a3411640a18cba 0x8b6348822c8c97 0xfc232bc6c107e1 0x1b1c1f8465d8d86)) (q (w 0x1a4636483f08d1b 0x14121f8c6cb07e1 0x1bec28246c18dfa 0x1b0e39185be8a0b) (w 0x17f22dfc7250b7d 0x1cf42fe46c78e72 0x17f639d85fc8d93 0xfa33cc7490cf1)))))) (q (q (q (q (q (w 0x1d04361403f8e92 0x19b637c866c8d87 0x28233ec6f90cf9 0x1adc33b40a18df2) (w 0x1ade39a87168cef 0x195a325c7350c95 0x1cdc33046578e6a 0x1b2e39b87148cc3)) (q (w 0x1972322c7370c89 0x1c9c341465d8e6e 0xe38d80028d07 0x1a32116c71b0459) (w 0x1bd4379468d8e36 0x193637a864c8de7 0x19ca348c6f50d21 0xfe400846738d5e))) (q (q (w 0xe7e1cf801087f3 0x421cdc39b0021 0x215c00846af8fae 0xe461c880108deb) (w 0x421cec39d0021 0xfd400843a18742 0xffe1ff801087eb 0x4237cc7f10021)) (q (w 0x211c00846fb909e 0x1c5641980108dfb 0x4238bc85f0021 0x207c008471b9096) (w 0x1c9642980108e47 0x42393c77d0021 0x1d7c00847359012 0x463ce80108e6f)))) (q (q (q (w 0x100a007c00f0805 0x3420140098012 0x100e0e886c0801b 0x22f2282c1d10a09) (w 0xe0c55146c187ee 0x1ce61998a2e8707 0x1c5239dc5411411 0x1eb239ec127023a)) (q (w 0x7ba3a0c3110626 0x1d2616489d1004a 0x24006800f10b5 0x4741cd475f911e) (w 0x47442d477d824e 0x44c16a479d824e 0x179c29c47d786a6 0x1aa416a47f1840a))) (q (q (w 0x180c14783409013 0x15d431486210b62 0x15e41a3481f8aa6 0xb34164851d0556) (w 0x20ce2a981e314de 0xc7454f8675119d 0x131c1e2844d0196 0x15dc22185a88ceb)) (q (w 0x135426f800c908f 0x27441a382c69097 0xaea427c5cd0c0e 0x1b444954853924e) (w 0x32c4aa85ec90af 0x22f61e2881090bf 0x15344aac58d0b55 0x18cc13a837a9413))))) (q (q (q (q (w 0x1a42517c5ff12f6 0xb22551c4cf099a 0x2af61548abb83c2 0x218a55fc5451049) (w 0x137c5254ac18a8a 0x2b0e22d839a9497 0x220a562c545101d 0xdbc49b4ac78a8a)) (q (w 0x22dc111822105c2 0x8142f1858d0a9a 0x16342a688b69593 0xa7c50388ca9597) (w 0x8044d14a0786a6 0x282431885370af2 0x154c28385df0b1a 0x16341028536959b))) (q (q (w 0x2b3e2f185530a0e 0x18d454cc2491531 0xe34568c3890c66 0x2b4e2f084ef06d6) (w 0x2a741c183690719 0xa141488a5c8707 0xe3252ec38f0712 0xe0c1c44ad586c2)) (q (w 0x2b5e01682c48707 0x99c11c8a330556 0x29ac1c783891432 0x2b6601481a49467) (w 0x113c4be4adb859a 0x3042384add88a2 0x2b864ed847095bf 0x259415d4ae382a2)))) (q (q (q (w 0x24ca4b2c9391202 0x9363148625049a 0x28ca499c5ff0c65 0x94c0f74a338662) (w 0x173416282c7005a 0x8e2572c6290c4a 0x191a142c291050a 0xaac52f429181fa)) (q (w 0x139c22e898694bf 0x2ba573c60109cf 0x5bc156845f025e 0xa9c16a412f81b2) (w 0x24ca575c0fd15d3 0x24ca576c5e109de 0xdac3da4aef8bc2 0x3ec0a54af186ca))) (q (q (w 0x16f416a40fb816e 0x2404351846b15e7 0x40c0a586690cce 0x2bde301862495eb) (w 0xe42331c0030cc5 0x193257cc0dd01e2 0x3c38a40b38166 0xe2a57dc009001a)) (q (w 0xd8c1c24afd86d6 0x74428987dc95ff 0x41c1484b018396 0x2c0e08182d48523) (w 0x11a2511c1391445 0x2422582c3970726 0xaa41634b078afa 0x2c2e1bb89329613)))))))) (q (q (q (q (q (q (q (w 0xd941c3832d1555 0x15bc1d78650961b 0x34633180d0961f 0x1cba331c03b0a59) (w 0x17b4289872f8e0a 0x109c2944b118a06 0x198e01c86629627 0x53c58ac66f0e65)) (q (w 0x16342d74b178bda 0x2c6e28185109633 0x144258ec3311371 0x163431a440d881a) (w 0x2c862b68620963f 0x7ba591c0310735 0x3437d4b258afa 0x1cc2593c009001e))) (q (q (w 0x20fc57d4b298d7e 0x15742b0851095f7 0x2cae08182d68abb 0x25a596c59312f5) (w 0xba2045c08b0882 0xa4c1c5444183e6 0x2cc61b58b2f9556 0x14da599c33d0599)) (q (w 0x2c3259ac5910412 0x2b462f1836515a2 0x3c004800d0e35 0x1b443194b0d90ea) (w 0x189a59bc5ff11e2 0x227c55546278c06 0x19ac35e83e89673 0xa1c44f8a969677)))) (q (q (q (w 0xeb41f24a978526 0x2cfe300875e967b 0x2aca5a0c0dd08e9 0x23c4577897b04ea) (w 0x26e44ba81ee9687 0x25d62c8853a83df 0x8e44bf857d0c45 0x2c8e0068b22968b)) (q (w 0x14da5a3c0090775 0x172429a4b498b92 0x1aa43894b4b8c5e 0x2d3e1bc8aaa969b) (w 0xb625a8c3391386 0x40c16cc14f115a 0x2d4e450855c915b 0x1ee2456c3531159))) (q (q (w 0x4dc47f4b5589de 0xa4c143823896af 0x2d6e2cd863496b3 0x2d7619689c1113e) (w 0x2d7e07c83bf092d 0x66a5b0c8a10a21 0x14225b1c2cb0052 0x2b5c16345098ad2)) (q (w 0x2d5e1548b5695af 0x23325b2c5930bdd 0xde43184b678af6 0x2a540f74b698b2a) (w 0x3bc4e182c683df 0x188c12989b896d7 0x7be2ff8a9503de 0x188c56b8b250589))))) (q (q (q (q (w 0x286a592c5c10b8e 0xf0c5894b6d8182 0xe9c2b785109627 0x40c1a982d4874f) (w 0x2dc620a83ba96df 0xb4a5b9c211043d 0xb5a5bac35103ea 0x19341488b7783ee)) (q (w 0x14a2148c6930d1e 0xf82211c423083e 0x1c642c54b79877e 0x7f41ba82e08e33) (w 0xe541c983e096f7 0x2dfe0fe82e096fb 0xf52121c24303b1 0x122e027842f0916))) (q (q (w 0x17ca5c0c0a9030d 0x1fda250c5db0942 0x199408b4b838aa2 0x9cc0474b858006) (w 0xfec26b81b50366 0x15d417f8622811f 0xe3c1338a190472 0x289250cc7fd0662)) (q (w 0x27aa512c89f065a 0x18ec4004b878bc6 0x2e2e254891c9713 0xe0a5c6c5750c41) (w 0xe225c7c3650bc6 0x1ff41988a331432 0x1d263a481609433 0x17ca519c5e714f5)))) (q (q (q (w 0x16e43714a7b8952 0x16d430e45b38b66 0x1c1c36b846e8dc7 0x16cc30e85110b6a) (w 0x16ce21483d488df 0x16ac1c68579113d 0x177c2c68a968b6b 0x2e462548966952f)) (q (w 0x124c26c804707ad 0x4944834b938922 0x16342da4907893e 0x2e5606587928b6b) (w 0x5825cbc0090df1 0x227c1c4406180c2 0x44c44d4b9994fa 0x2e762a187f89737))) (q (q (w 0x2e7e0ae804302c1 0x18e25d0ca6f0a3d 0x132c3194ba3916a 0x2e8e2e68ba2974b) (w 0x2e9e2bc81e90a39 0x1fda5d4c8a91135 0x141c28e4bab8aea 0x2ebe2a885f0975b)) (q (w 0x124a36dc2750db5 0x36437c4bb188ae 0x2ed60f98a909767 0xaa42ee89fd156d) (w 0x2ade1d48ade93fb 0x83a56fc3c5090d 0xcdc46f4bb7809a 0x15d446e8bae9773)))))) (q (q (q (q (q (w 0x2eee47a852c91bb 0x268a5dec3a308e5 0x1b4431a86330db6 0x2f061d48944977f) (w 0x20025e1c5030a82 0x256c5074bc591d2 0x2ea43334a0f9152 0x1a8619c86a09753)) (q (w 0x252a5e3ca210ff1 0x4e45d84bc981d6 0x2ece0758bb29763 0x2f2e25784b308d5) (w 0x2f360e681cf05a5 0x1d725e7c10b0909 0x10e422483e300b6 0x24da3aec393072a))) (q (q (w 0x2f461c7838905fa 0x21725e9c6a30e51 0xbc23a4bd58c4a 0x2b840a54bd788e6) (w 0x2f6e25b84f897b3 0x2fc0a54bdd893a 0x128c57c847497bf 0x2f8e21c84fa97c3)) (q (w 0xe4c1ca8be587c6 0x2f9c0a3846c97cf 0x1af436e89010726 0xe541cb8bcf0dc2) (w 0xa745b78830828f 0x78444c82c9065e 0x5cc0ba87b90722 0x1fbc0a580c10f36)))) (q (q (q (w 0x2f9e25c8be1108a 0x11b25f4c53d0be1 0x51c5f38beb8162 0x12e41c98be1108a) (w 0x19bc354810b096e 0x2f3c36e89010dca 0x11d20a3c395072e 0x2c406388450946)) (q (w 0x128c236884497c3 0x51c4038be109f2 0xe545e786dd1202 0x12dc25c8393072e) (w 0x2941c841479092 0x2f9e2ab87ee97c3 0x12a43bd4bed8be2 0x2f6c40e8bdd028e))) (q (q (w 0xe5c1ca8bce828f 0x2f762638b0497b7 0x18d25f7c93f0575 0x2fce1b48bf18b2a) (w 0x2fd631a8277036d 0x22d25f0c0e717c1 0x24bc1b586350892 0x121446a80f90f72)) (q (w 0x22d61cb83951152 0x5cc0ba814302b1 0x14c05880cb0f36 0x1ae436783e308da) (w 0x211427d8439116a 0x13e424f84a51092 0x12dc1c98397072a 0x253c42648b5903a))))) (q (q (q (q (w 0x14f42a280530fde 0xe4c1ca83e107c6 0x21745ee879a87c7 0x2c43dc8a6b02e6) (w 0x2404454846d11aa 0x21141f186bb0d72 0x10e424f84a51092 0xe5c1ca84fb09f2)) (q (w 0x22d440384b70726 0xf8e40e814710b2 0x69403c8bf30471 0x5d40bb832f0722) (w 0x11b405880c10f36 0xe4c1cb88550d9e 0x178459c4177896e 0xe4407581a500f2))) (q (q (w 0x12dc42a8175065e 0x1ee40dc8af480f3 0x1784319834d06d6 0x217245ac0c1098e) (w 0x1e43cd88b51246 0x2f6c42484b70976 0xb3203cc1771152 0x213442881e316ba)) (q (w 0x17b42a285430fde 0x21245e788a90e52 0x211457c84750932 0xe5c42a839500f2) (w 0x214203cc4b70972 0x2ab42ef81778a86 0x1b9436e86a90d86 0xe5c1ca810b179e)))) (q (q (q (w 0x13e245ac29f0732 0x17b24a7c4b70932 0x2d764548a6b8e52 0xe5c1ca8bcf116a) (w 0x201c25b894f1092 0x20741f1877b00f2 0x229245ac14710b2 0x1b3c32a87210c22)) (q (w 0x2114063846d0db2 0xe641c98397116a 0x1dec03c8807053e 0x51c42c881d07c6) (w 0x253e2a2884c916b 0x22945eec3070c49 0x31c23686d90caa 0x3ca5f9c393072e))) (q (q (w 0x11d423980a5005e 0x2f3c4244bf78972 0x22a45fb8bf98932 0x1e6c05f82bb0d32) (w 0x21143128307066e 0xe5445a885d17e6 0x201c14f84bb072e 0x20741f1877b00f2)) (q (w 0x1e6a03cc14710b2 0x1e6a1f1c2bb017e 0x3b414f82bb0622 0x29457c8391100e) (w 0x151428848b58162 0xe4c2b68575109a 0x1cbc2884af98732 0x177c428853f0bda))))))) (q (q (q (q (q (q (w 0xe641c985950c5e 0x15d411c872f909a 0x188417c82570ada 0x12dc25d88550c4a) (w 0x13ea5fdc85d17ef 0x2fec42c4bfd8892 0x18ec42c4bfb828e 0xe5c1ca88d297ff)) (q (w 0x20c431d8bfa91a7 0x1e60a3885900f2 0x2d120a3c1eb0595 0x2fee2ff885517e2) (w 0x18ba600c1e30599 0x2172601c5df0b1a 0x136427b4c058c76 0x22fe03d88be89ef))) (q (q (w 0x21541c881810012 0x123405484f7180f 0x241c24f84db11a2 0x293460344f78bc2) (w 0x241e26e84f891a3 0x127c27b845f11a2 0x37c483818089ef 0x127c27b80a50722)) (q (w 0x13de5ff885c8303 0x1fba468c00f180d 0x10fc004490780c6 0x2ffe42a84fb0886) (w 0xe5c1ca84810996 0x301e03c81811092 0x13ec221843f001d 0x21541ca84810996)))) (q (q (q (w 0x21246038391072e 0x2342603c0790302 0x13fc52584e30886 0x1882468c85509f2) (w 0x2174604c5ff15f2 0x301c36e88a10c76 0x137c31a4c079062 0x2c12606c5931817)) (q (w 0xe42582c8d311c6 0x10fc607c00f0012 0x304e17e83889823 0xb3260ac18505f2) (w 0x32c15d4bd197a2 0xbe41978184982f 0x2ca659485ec9833 0x2f9260dc3370c51))) (q (q (w 0x3e4265815900a6 0xe5442484850902 0x1ca44548393072e 0x25ca5f2c7310d7e) (w 0x127c5f24c1d852e 0xe5c422846d0162 0x2f9639589010726 0x2f9260fc2971249)) (q (w 0x3e40ae4be5894a 0x22a41cb8395090a 0x2122610cbe10e52 0x2f945f08c211252) (w 0x2a448383909253 0x1892483c15d02c2 0x2f944834c21866e 0x2404494884517d6))))) (q (q (q (q (w 0x24a61c983970e56 0x1fba0c0c0790301 0x2fae17e82f9123e 0x11ec208842b181d) (w 0x215425284ff09f2 0x10cc0074be197c2 0x16c42d781870aee 0x6be17e84f3035e)) (q (w 0x13ec607c4431821 0x213414b838d035e 0x14f442a85450fde 0x132c05888ec835f) (w 0xe540d784f9120e 0x17b45f088450726 0x1e449481811092 0x9fc0a04181980e))) (q (q (w 0xcbc19689c10306 0x6be42a8bd105f2 0x1fba476cb5d179d 0x18d20d7c079035e) (w 0xc0456b490789c6 0xe4460c80eb030a 0x6be03c81af014a 0xaec2fb861117a9)) (q (w 0x1b6436786550e42 0x65c076884508da 0x2c41cc8393072e 0x294403829f182a) (w 0x1e40528391103a 0x15144764301835e 0x2344476c4991092 0x23464268397072a)))) (q (q (q (w 0x23b61cb839511d9 0x6043bd807911a1 0x17b2180c301103a 0x11b4480872b0a8a) (w 0x21341808845018e 0x6043bd8393072e 0x125a180c1af100e 0x2e0405688d187ae)) (q (w 0xdac2c9858d030e 0x136c2f086330c5e 0x40c1a682d49253 0x1dec57e87b90716) (w 0x2f5640e8807053e 0x2f54183833307c5 0x1b0c39086a50d32 0x8c414989290bee))) (q (q (w 0x21542f084db1672 0x6043bd8399072e 0x6bc403881d053e 0x2b340bb43e380f2) (w 0x17b41a687ef052e 0x22a4354872905aa 0x21245e7810b0dca 0x1dec1cb839507c6)) (q (w 0x201c40e829f0302 0x20c20d7c301035e 0x24c2180c1af180a 0xbe446f43e38bfe) (w 0xde45fd41838306 0x60c0bc84e3168a 0x1b920bcc8550bfe 0xf8c0bc41839012)))))) (q (q (q (q (q (w 0x11d20bcc30100f2 0x1a9c422870117f2 0x6fc0818b6f1162 0xe540b787b906a6) (w 0xa7c05680a5072e 0x211424c84749013 0x1b5c5e7846d1092 0xaec34c869f1152)) (q (w 0x20243cd8311017e 0x2941c98397072a 0x5e4403829f015a 0x20c440e81810ef6) (w 0x23b442640ad835e 0x195445a8479076e 0x12644248bcf0dca 0x5e61cb839517ae))) (q (q (w 0x20264768b8d1099 0x22d44048af9118d 0x1b9436e86551142 0x172c22b8849179e) (w 0xe441cb839502f2 0x22d626d8bfe82f3 0x30440389310f35 0x1b74480846d018e)) (q (w 0x17fc45a8849179e 0x22d61c98397072a 0x2112463c44309fd 0x1dec03c8179116a) (w 0x6bc418881d0302 0x1e605683910602 0xe641cb85f70e41 0x694010815a815b)))) (q (q (q (w 0x17fc5b4402181be 0x1c220bcc5d702b7 0x10bc24941818caa 0x12a40ae41af8922) (w 0xe3c13389568603 0x121245ac8550712 0x2772476c397072a 0x304c45a4929818e)) (q (w 0x255e14f8b02916b 0x18ca57cc06502b1 0x303a181c30305fa 0x25dc4654bd590aa) (w 0x1ee442483530226 0xe5c1ca84e309b6 0x2f9c2fa49778996 0x2fe65f3834a97c3))) (q (q (w 0x2fb25fdc6bf07c9 0x1e603c88590bae 0x1174319836b030d 0x12425ffc3030b96) (w 0x17c2603c48d009e 0x19f43534c0f8bb6 0x40c5b78353035a 0x2f9e5f38c0e8cfb)) (q (w 0x1472608c42b0019 0xee428f4c138aea 0x2fb62ec8bec982b 0xe4c1cb80c708d9) (w 0x78c39d884c9833 0x17c42e382c903a6 0xe5c23680b10aae 0x201c3f7810b0726))))) (q (q (q (q (w 0x2f6c36e89011832 0x12a43bd84a3108a 0x308e2a885f497b7 0xeea5edcbdb17c1) (w 0x325f0c5750af6 0x13fc25b842b0886 0x2f6c4284c2589f2 0x309e02d814e97b7)) (q (w 0x2f9c5f68bdb1091 0xa7c15d4bdb903a 0x2fb602f822297cf 0x6121e8c3d1092d) (w 0xaea614c6030976 0x17c3f74c2b863a 0x30be02f8158985b 0x1cbe2b685750e5d))) (q (q (w 0x189417c8bf70309 0x216403c800b1852 0x25dc397418597b6 0x24c4310898b100e) (w 0x61442a85ff11be 0x1cbe40e8bdb10b2 0x20c419b88b50c51 0x30420c2c1850e5e)) (q (w 0x1cbe27f84f9082a 0x25dc422880909e9 0x1d7449888071832 0x1af436e89010bfe) (w 0xe541cb8bcf0dc2 0x25de2e58624916b 0x2d0a5f9cbf3100d 0x24c45f94b438bc2)))) (q (q (q (w 0x29c43144bf38bfe 0x2fde24f84f894e3 0x13da608c29f0d85 0x57a27bcbdb030a) (w 0x23b44244c298252 0x2b32476c0f90252 0xa5c426885106d6 0x1cac2f685450a86)) (q (w 0xe5c1c9846d1202 0x1b3c45488d30f72 0x1fbc1c9839708da 0x1294422849f1092) (w 0xe3413f832291a7 0x1e6c39c889f0712 0x4843dc8b05098e 0x211446980b102b2))) (q (q (w 0x215424f84a51092 0x30aa39ccc2d0fde 0x38c403879b053e 0x2404236884501d2) (w 0x2c437286dd0caa 0x1ce40af816111da 0x1ce61c98397185a 0x30923dccbeb030d)) (q (w 0x178418148d390aa 0x234c03c48ed89b6 0x1ee625b87b891a7 0x214435c85430cb1) (w 0x13ec2c4858d0eba 0x17840c384bb0c5e 0x12ee1cc839511da 0x1b8427d86bd0eb9))))))))) (q (q (q (q (q (q (q (q (w 0xe5425d8849179e 0x21643bd87b9072e 0x16340bb85ec8977 0x138c1b586350e52) (w 0x12644248bcf1152 0x125a0bbc397072a 0x17844978bff0096 0x5dc2558b55026a)) (q (w 0x1ce425d81a70ef6 0x234c005885d10b2 0x2f6c0c284f71062 0x67a025c81d00f2) (w 0x22d442e4079865e 0x5de24c88490c76 0x211431d8bf310b9 0x20220bbc81d02ee))) (q (q (w 0x61631d885d0bfe 0x1b5442e87051811 0x2114060846d0c76 0xe5c0bb879b030a) (w 0x1e6a0bbc81d0726 0x2c4060880700f2 0xe4c1cb846d1832 0xa5c58c4079908a)) (q (w 0x14f42a187ef10a2 0x1ca40c2c75d0bda 0x2f3c37088a90d7a 0xe5c1ca84991092) (w 0x1af439581848977 0x12ec03c86d51202 0x5dc418881d0096 0x5de198891080f3)))) (q (q (q (w 0x214414b88550b69 0x15142a1884d0fde 0x6165f285ed0a7a 0x12ee5be84cb17c5) (w 0x1cc445486bf133a 0x21241ca85ed0e52 0x1dec2528845093e 0x67441944f780f2)) (q (w 0x15d41dc80e50056 0x78c28f851d082a 0x2b434c82b88b6b 0xc1c28e862103a6) (w 0x301414f89150aea 0x150c42885070a7a 0x20c427b8545109a 0x207403c877b030a))) (q (q (w 0x2b42da8806815b 0x14f40c284a50096 0x150c42885070fde 0x1dec27b8545109a) (w 0x345ea404b80f2 0x13e4221843f09aa 0x12e025885509fe 0x89411082830421)) (q (w 0x2b626d84f480f3 0x257a0c2c5750c4d 0x2fbc23644f789a6 0x135430284bc8c4f) (w 0x10ac21686348cb3 0x11cc2e586208857 0x1d7620884130e73 0x17d23cdc45d180d))))) (q (q (q (q (w 0x2f6c42c47b98aae 0xc4c15c404b8096 0x207603a809a9013 0xcf448a4851888e) (w 0x234e2ab85f0916b 0x16ba476c5970b55 0x18c1c8492f8b26 0xf5c246495f80be)) (q (w 0x2d56070819e960b 0xb925bec45d0921 0x8145c94bd58562 0x257c158845f05ca) (w 0x257e025812b0bd2 0x293a5c9c2050441 0x2a5c5ac8297055e 0x21542f18365071a))) (q (q (w 0x296c2424a4f8096 0x296e1cb83950bda 0x21725edc5dd175d 0x293c418863b11ca) (w 0x2f8e130858a949f 0xddc47f85cd0c65 0x21645ed804a97cb 0x2c842884a4f949e)) (q (w 0x2fce15a86c297d7 0x2fe442c8a4f129d 0x1fbc4af815e929f 0xf924afc04b0256) (w 0xe4c1ca80531652 0x57c4a78bf910b2 0x2ca407c8a5a9653 0x21644a7895f1092)))) (q (q (q (w 0x12ec240494f97f2 0x1ca439888a90d7e 0x127c4248397072a 0x2fe442c894f0a8a) (w 0x15142f68a4f109a 0x293c4268bf910b2 0x213610282e48977 0xaea4a7c0e90591)) (q (w 0x354164495f853a 0x136c3174a4f83c6 0x2ca626f8b2c94b7 0x2be2308175015d) (w 0xba20bac1f30a61 0x2602230c5e306ee 0x10fc5b24b2d83c6 0x3c37e4b6587e6))) (q (q (w 0x2fe6434800d0012 0x270c52fc37114bd 0xa5414482391346 0x2ffe03a819c8513) (w 0x30160f182ab0589 0x16aa487c27f121d 0x18a44c585910506 0x80414182229813)) (q (w 0x30962f382e09833 0x14ea615c5df0a69 0x30b62c6853b8bbe 0x7e20f6c03103d9) (w 0x7e6294852d04c2 0x193a618c5070fe1 0x1c9a619c0bb019a 0x1e24004800d001e)))))) (q (q (q (q (q (w 0x13de22e84f6986b 0x30de2e585c51459 0xb525c3c6d1170d 0x1a8c0858c39918a) (w 0xbdc11c4c3b9152 0x18943108257187b 0x2f7e0dc8bde987f 0xb601680230435)) (q (w 0x2e12620c5e11399 0xafc14f82a3003e 0x123a5c2c4670576 0x30c2247c12b093e) (w 0xf42424c318a92 0x1ca435488a905ae 0x2022621c1150e66 0x226a404c1cb039e))) (q (q (w 0x44c622c6a70e02 0x2c542f64c479196 0x113439d4c498296 0x2a4447a84868e77) (w 0x92410d4c4b878a 0x313e2ee88d2989b 0xf142964c518f9a 0x1aba629c1d1039a)) (q (w 0x2d0423b8bb101e2 0x3c455d44778bd2 0x246e09c891a9577 0x1f92247c4db091d) (w 0xea428a4bb18c76 0x315e0e881cb18ab 0x14f462885ed0fc9 0x115c24c847698b3)))) (q (q (q (w 0xe8c3ec87db077e 0x145462b8a910a5a 0x154c2a687dd0fbe 0x14f40e881cb039a) (w 0x1ca44ad872b1142 0x2af223bc7cd18b2 0x4743574c5981ca 0x18ec3e94c5b824e)) (q (w 0x316662c8c5a98bb 0x316e4e08c5d0fcd 0x1f8c4c081dd1515 0x3943574c5d98b2) (w 0x80c62e8c5f81aa 0xaa42f18c5905ca 0x8e428489ba98b3 0x26ee3f181dd03c6))) (q (q (w 0x317615482f70589 0x316a58acb1502a1 0x317411c82c50676 0x1cb43f180a71376) (w 0xaa41728205112e 0x2b5a4ddcc510fca 0x89462e82390492 0x26ec35781e10046)) (q (w 0xb9439688970406 0x26ee23b82a90fc6 0x316e0f080230441 0x10c11081dd0da1) (w 0x1f8c16e8c5b0d5e 0x1f9a62ec0a308ee 0x148c2ba8c618c76 0x714624853f0fba))))) (q (q (q (q (w 0x318c14b87d298c7 0x3ac0118791044a 0x1abc3ef81e1005e 0x3174170804d040a) (w 0xaa44dd80f90146 0x1dc423b8c510fca 0x11de2f180b118b2 0x1f943f1897f18c1)) (q (w 0x11dc15482c718a2 0x26ee15485e316f6 0xaa43f189c1058d 0x11de4dd87d308ee) (w 0x1f4c23b81fd14c1 0x28fa23bc2a91376 0x11dc3e649bb8412 0x28fe224809888ef))) (q (q (w 0x1f8c31d8a590fa5 0x3c00486ae94b3 0x12843f24b7b9096 0x78c2ba8bac98a3) (w 0x15142a187dd0fbe 0x31763e68c598a7a 0x31862f084db1265 0x29aa631cbcd069a)) (q (w 0x31746318a6b8d46 0x314662884770fa2 0x1f62632c53d18a5 0x154447087dd18ae) (w 0x1c34450853d0aae 0x17d42ec87df18ca 0x238662887db0be6 0xb5a628c0f902bd)))) (q (q (q (w 0x73c0e685ed17a6 0x17c62f815c98cb 0x1f42628c0f918a2 0x23843f2847718ca) (w 0x1f92628c7cd18a2 0x1f3462888e118b2 0x3400786ae91c3 0x28b262fc00918a3)) (q (w 0x314c1a687df0bbe 0x1b0c4ad8bcd0bee 0x1cac39487af0d52 0x31942f681130e66) (w 0x316422681d1039e 0x1f9423b87d10f9a 0x1f6c25287d90952 0x1f6a470c8e1093e))) (q (q (w 0x73463182d70216 0x31742f64c59839e 0x1dc462c86a30e52 0x316623b87d111c2) (w 0x253262ec9110f99 0x31643f28c638a7a 0x31644a687e498cb 0x31a608582d698cf)) (q (w 0x14543ec83a3142d 0x22843808bcf089a 0x2a441e2870d0e22 0x24643ee87df0fb6) (w 0x319c3e685550a9e 0x1dc462c87e518ca 0x7440e581cd11c2 0x2bb223bc4770fa2))))))) (q (q (q (q (q (q (w 0x2cac5e687af069a 0x27aa470c1cf039a 0xee250bc58d0bbe 0x155c3e64aed882a) (w 0x253262cc5f11657 0x11343614c659656 0x1f7a633c1d1039e 0x31ae2c4858d0a62)) (q (w 0x1f9c5d8cc651761 0x8044ba447788ee 0x31b60e1815092eb 0x29f44e0889f1489) (w 0x1f4c3f18a459732 0xd944b6447788ee 0x30be0938c2e9733 0xae41838c5d0fa5))) (q (q (w 0x1f3c49c81cb1012 0x1f3a62ec1cf08ee 0x3162404c4771012 0x316662987df0bb2) (w 0xf52308c6110571 0x30ac29b843f040e 0x177c2c68a970b5e 0x1f74283863b0fa6)) (q (w 0x150c2a287df0f9a 0x31be29e847d0fc6 0x31c662e872b0bda 0x1f9462e870d18b1) (w 0x7346344c5998e2 0x2ae43e84c69839e 0x1f9462e86a518d2 0x317662c853d18e2)))) (q (q (q (w 0x31743b884a70be9 0x31c43f28c590a7a 0x257462b44a78fb2 0x1f743ef8a9112bb) (w 0x14f40e685510a96 0x2cae595834a8a97 0x1a341e08ba50901 0x11a42ef86ad074a)) (q (w 0x314c30a83590fbe 0x202415c85f70bf2 0x240463388a912b6 0x1ccc39587290caa) (w 0xd340898c6f0bda 0x2cac3f28bcd05ae 0x89c0e581cf039a 0x1f3c3f087d50456))) (q (q (w 0x89e253844d08ee 0x1f92115c5570695 0x184463343599656 0x73c11386a51272) (w 0x129c23b87cf0396 0xae41838a58844f 0x11dc3e781cb039e 0x1f4a308c2270fa2)) (q (w 0x2a7c3c8863b132e 0x1f8c308869f0dae 0x1f4422684770f9e 0x89e1ac84a7044e) (w 0x72c4df88f718d1 0x11aa1acc4770f9e 0x1a7c39086d70c1e 0x1dc406389e50d32))))) (q (q (q (q (w 0x73c253844d044e 0x89e23b87cf03a2 0x17dc3f38b8d0fb9 0x29944a88b00894f) (w 0x195445082b9060e 0x73c2f687330e56 0x1f3c11387e70396 0x1514253461188ee)) (q (w 0x1c842fb82270c22 0x1f9422681d1039e 0x29942a287dc894f 0xae42f683070bfe) (w 0x73c25386990e52 0x1f3c11387e70396 0x314a253c7e508ee 0x15543ef87dd12ba))) (q (q (w 0x17742f8853d0a9e 0xae2308c7d10f9a 0x1f3c0e581cf17ba 0x152c2fa46ad88ee) (w 0xd643b884a70952 0x11e21acc4a70c22 0x135c62f44a78b96 0x13fc27c875d09c2)) (q (w 0x2a722a5c7e3094a 0x152c3f346118b2a 0x1ebc1ac87d9044e 0x73c0e682d70226) (w 0x25dc23a454b8ee2 0x2c4183875d894a 0x1a9449c89130572 0x1f640e581cf0a96)))) (q (q (q (w 0x1f3c11387e706b2 0x11ca1acc77108ee 0x172c30086af0e5e 0x18a431280e701ae) (w 0x12943f183070eba 0x13543f18b7a8a97 0x2e1c49984330af6 0x237c46682570da2)) (q (w 0x1f9c357c7e30bc6 0xd661ac87d1044e 0x1f42397c5e71375 0x1a643518c690d5e) (w 0x73c46f83070572 0x1f3c11387e70396 0x13e2113c35908ee 0x84628435989b6))) (q (q (w 0x89c3ed87e309a6 0x1abe03181608043 0x315a3aec7e318bd 0x1ebe63287e50a8a) (w 0x3e409582d70fa1 0x89c3ed81cf039a 0x136453880208f9b 0x17042e587910922)) (q (w 0x152c3ec86ad0196 0xc1c15e82270fb6 0x11dc3e781cb0572 0x1a9449c8021839e) (w 0x11dc3e781cd1312 0x18bc4ad8c6a8923 0x29d426d8699077e 0x1f442f485ff0042)))))) (q (q (q (q (q (w 0x1f6c0e881cd0922 0x31843ed4021844e 0x86010834d044e 0x18043c88b81033d) (w 0x1f6435680cb0c06 0xae405883070a96 0x1f343528939057a 0x72c0e78021024a)) (q (w 0x11dc3e782270fb6 0x8611387db093e 0x2c1a248c0310771 0x2bbc1ba86d11316) (w 0x89c3ed87e309b6 0x238447b86ac8a97 0x1f6c2a587d10bfe 0x152e0108771044e))) (q (q (w 0x1ab62bd84430b61 0x1f7c29883dd0a55 0x1f4c0e281510b1a 0x162447c87d1144e) (w 0x136c499862f069a 0x1a644ad81d1039a 0x2fc15e869f0cda 0x843b8854b0f22)) (q (w 0x72c23b87cf039e 0x17fc11387db0bc2 0x73e39585ec8043 0x1f9a298c3371275) (w 0xf5a010cbb10042 0x1e6c317854b8b1a 0x110c3ae86051882 0x127c3aec4fd149a)))) (q (q (q (w 0x89c3ed85e109b6 0x136c2f0875c8f23 0x23e23aec2270fb6 0x289c31987d1069a) (w 0x11dc3e781cb039a 0x89c3ed84db0bc2 0x1f7c29e852a8f9b 0x93c2c4858d0a3a)) (q (w 0x7440e6838b0c6a 0x1f8c59c85790526 0x1f4c11387db0bc2 0x23e43e841d18042) (w 0x17240e8834d06ca 0x1c143d787dd0f9a 0x279434c869d12b6 0x1d7424c87d9018e))) (q (q (w 0x1f6c0e581cd09b6 0x1dc401087d3044e 0x8623b87cf0f22 0x1dea0e5c307071d) (w 0xe6428241cd8976 0x89e1cc840283a3 0x246a1ccc53f151d 0x153460c44038bd2)) (q (w 0x12ee1978b5488ef 0x213a282c54d12e9 0x14fc588469d8bfe 0xff61fe8b648ebb) (w 0x19f23b8c5e3166d 0x178c5df467d837e 0x1e462a68c088ef7 0x2eba2dac5530b69))))) (q (q (q (q (w 0xab452747af8bae 0x1f3e22d8b408f9b 0x2c723e8c4c3161d 0x2f405947d383ba) (w 0x3c59140b38042 0xcf452b8930817b 0x11b23ecc0ef0fab 0x259439547db97e6)) (q (w 0x214c2f647dd8bda 0x1f860eb82bc8fbf 0x17523f1c6011261 0x105431447e58a12) (w 0x202621c83e68fcf 0xf1422a80ff0909 0xaf40c08514909f 0x214e25584f88303))) (q (q (w 0x52a470c5e31615 0x39439e48f79752 0x246e1e2852891f3 0x21fc593495d8a06) (w 0x95c61f8aaa92eb 0x25d426a897b0b2a 0x2ca446f86210af6 0x1f2a4bbc5ff10fe)) (q (w 0x20643c6882f147a 0x2c00280f69377 0x3fc1e5897c93cb 0xf2e010889b0902) (w 0x25f632e86ef09a1 0x125a513c3c50909 0x33a527c5e108ba 0x197e01086410cbe)))) (q (q (q (w 0xf044ce842107cd 0x186072806094af 0x296608f80d502b9 0x58253acb5d1135) (w 0xeec23c4a8f894a 0x18e62cd86389603 0x197a585c1ff0435 0x2c3e085810f022a)) (q (w 0x2c462f084db092d 0x11ca58ec44309f5 0xdac5164b238932 0x9cc12a8c3c964f) (w 0x6d40d9819d033e 0xb4c01c8118833b 0x160c310411985aa 0x2cae2e784788367))) (q (q (w 0x41459bc1bf029d 0x1946328872a9683 0xa320c0210c81 0x8432240038042) (w 0x2b760108adc8c8b 0x191a327c0210c9d 0x8432646478042 0x1a4e01086928c9b)) (q (w 0x1a3a34ac0210d29 0x84325468f8042 0x8b6010822c8c97 0x34248bc021122d) (w 0x8414840d18042 0x2d560108b848523 0x88a010c0211865 0x1dda5b2c05f0406)))))))) (q (q (q (q (q (q (q (w 0x37c42d4b7b989e 0x1e741724b8181a6 0x8145c988b700c6 0x1a2c0fd4b858bce) (w 0x2e9645b82e49727 0x8e25d4c02107e1 0x173430182e503fa 0x175c4bd4bb18b82)) (q (w 0x2f062818bc0977f 0xfc25e6c10b11ed 0x232c3b74bdd8c9e 0xd341b2836b0eee) (w 0x184630889ea97e7 0x9611180250439 0x1e7a604c5cd0c41 0x13fa60cc0c7017e))) (q (q (w 0x95c0d24c33893e 0x26f429d4c3d84b2 0x152e214854a98a3 0xf141e38021044d) (w 0x6fc08288f6844f 0x8bc11a834091ef 0x215c0fe899098a7 0x3944a5499185be)) (q (w 0x31661888c1698af 0x2e462ec3a517b9 0x113450984690192 0x213262fc3c70782) (w 0x42c16a484d8bce 0xa5c3fe4c65853e 0x1954480890498cf 0xf52482c7330e56)))) (q (q (q (w 0x151c29b4c69808e 0x15942b5862298d7 0x57c05181608c47 0x31c60de815098df) (w 0x11a2639c1bd029d 0x175c3184c759202 0xb845db82e298ef 0x2a3e0738a8e976f)) (q (w 0x31e634f866d17bd 0x8dc4498a2b0c45 0x188e1e283e0846f 0xee2515c5df0c61) (w 0x7b428d4c7b805e 0x37c0ac4c7d8a3a 0x120e087848298ff 0x1b12026c04d1481))) (q (q (w 0x191c32f84c1098a 0x15942b586209483 0x2bce5798bce9903 0x22a439986a90216) (w 0x153c4ca4c838e52 0x265622b8b228a9f 0x1ff2642c45717ad 0xadc2384c878a9a)) (q (w 0x322615482e0856f 0x159c2b585e114b5 0x18ec640889294b7 0x319e633883f1127) (w 0x3206633894d111d 0x28ee1e681151475 0x322e2f183771459 0x319c44785570ff9))))) (q (q (q (q (w 0x154c3fe4c679902 0x296e52d88749903 0x319c2b285670b55 0x323e4548a26991b) (w 0x7e60fc864d0d15 0x3232648c0c712c9 0x272c1f04c938aae 0x324c3fe49cb8a22)) (q (w 0x15ac2f189de8ffb 0xd3463249df8ace 0x159c64385aa9927 0xa42643cc670aca) (w 0x26544344c95816a 0xf1443a83a30752 0x21d4640887e90eb 0x1cc435f83e707d2))) (q (q (w 0x10e42d5853d0bda 0x16c3fe888f110e 0x159c2d684490ece 0x1e246438c670aca) (w 0x145412185108acb 0x31c1d489648487 0x1d9e06387dc8acf 0x42607f81090c9d)) (q (w 0x5aa3c4c03d0c9d 0xd8c1c6416b85e6 0x3b607689f685e7 0x20fc3fe8893111d) (w 0x22a462f84848fbb 0x1cac39484cd1202 0x21542ad85ed14ea 0x131c22687fd111e)))) (q (q (q (w 0x44c11b84a510d2 0x277c41589250f8e 0x319c1c7832f0f52 0x18ac27c42378aca) (w 0x3a416084630baa 0x15a4200856b01aa 0x2a6c53a42c18aca 0x21a2200c7fd111e)) (q (w 0x5740a184010f9e 0x44c11b82c1173e 0x24941c6838f0f8e 0x319c3ee89df1056) (w 0x1f1a0a1c47d0aca 0x8de1a6836b1196 0x8da160c4490b59 0x277c415838d14d6))) (q (q (w 0x319c0a188150fba 0x50e52d87fd111e 0x50e0a1853d1919 0x1a3a11bc06318fd) (w 0x7dc51d4401869e 0x97c131852a88c7 0x464001866484c7 0x7cc0e9821a8233)) (q (w 0x15961d488fc8ab7 0x31222b4c4e311c1 0x12122b5c1bf020a 0x18ae084864f079a) (w 0x6dc024826f041d 0x11a2107c46106ee 0x83a137c3af081a 0x1bac264420f89c6)))))) (q (q (q (q (q (w 0x177c4bd43af8d1a 0x13223d4c58d0dd7 0x138c5fe43ef87de 0x1f761d4846c8f8f) (w 0x1cac48087fd889a 0xddc31a48158bda 0x20fe2c684e31057 0x3043c983e31711)) (q (w 0x2a4c3cc4855902a 0x248c40048698f2e 0x21fe1988ae490eb 0xb340148bd10335) (w 0x1e4c0a1850b065e 0x1fb440a80b10182 0x23a4417402990aa 0xcbc1b28388902b))) (q (q (w 0x221e3d1882510ab 0x2ecc4e181470df1 0x6d4105820902de 0xddc23084e3041e) (w 0x1ec401487f70f26 0x1fac15480f90ad6 0x7140a18a750216 0x19bc24083db02a2)) (q (w 0x11b439488a90e66 0x17b43958901089a 0x5cc0b78b96828f 0x1d540da820b088a) (w 0x16c1bb8461041e 0x108425583e709fa 0x17ac08483f1083a 0x1fbc0a2847d08ca)))) (q (q (q (w 0x102439886bf0ff6 0x132c226846b08da 0x17b439589011796 0x11fc07c856b0f62) (w 0x42c3f582a9028e 0x113423683ab0286 0x51e2f6872b1202 0xf6e24283db0299)) (q (w 0x1e4c50d85691001 0xf6c08587eb028e 0x1ccc337856b0f62 0x113423687291152) (w 0x51e2f6872b1202 0x12411c81710361 0xb7c3508bb304ca 0x1ec4584836315fe))) (q (q (w 0x3e408581050fd6 0x11b20d8c143065e 0x21d21edc44d07b6 0x1e4c44b8a1b0b82) (w 0x1fac3d881b106c6 0xf6c07c810b020a 0x1fdc22681470fda 0x2404399866f0052)) (q (w 0x17b439488a90e56 0x1fac2b48b88828f 0x4140d887ed0f62 0x1e4c01487f70216) (w 0x1be2014c1470182 0x17ac429414783d6 0x5140d8c47d08ca 0x22a4014889b0996))))) (q (q (q (q (w 0x1eca014c5ed0e52 0x186c15f446191fe 0x1ecc2b4881890eb 0x8b4355488f9006) (w 0xccc555422d863e 0xf041f8431f9662 0x1f7a084c3950212 0x23fc400829d0626)) (q (w 0x1fa406387ed0ad2 0x1ec408587eb01f2 0x1aae0148a75020a 0x1fa4449c0c70fb9) (w 0x17b43958901089a 0x15d460d48fd8052 0x130425f87931002 0x1fdc20487fb0212))) (q (q (w 0x93432482e88213 0x50c312838b0b82 0x248c30c88009247 0x274c15f829d060e) (w 0xd8c47e8109003e 0x4143f587b10d56 0x29d424080f90216 0x1ca445487330caa)) (q (w 0x1fa4063846b08da 0x17b43958901089a 0x132c42940298052 0x11f423280290213) (w 0x1e32014c5eb028a 0x1aae3ba876d07c6 0x210c40d88f11515 0xce456d48fd8286)))) (q (q (q (w 0x2064472880e9247 0xeac1e08bdc93bf 0x239449887a293ef 0x50c5414a3b8bfe) (w 0x2a0e105853894b7 0xb8c1ad83610471 0x13145ee4adb8286 0xfa2572c0c90982)) (q (w 0x1e5a57fc4fb0872 0x258a598c5ff1262 0x2e5e4178b898552 0x2ece2b185610e41) (w 0x30aa5e5c8e5136d 0x2f762a3858d0a0e 0x317e41285690f81 0x132437383c10cad))) (q (q (w 0x1a440e844c98812 0x185439083c1078a 0x206a348c4090992 0x2e1a633c797066e) (w 0x50c3684b878286 0x130c25f86c48da3 0x1e9c4cb883c98ff 0x20e2640c1431052)) (q (w 0x50c41287a3132e 0xfbe1f583ee990f 0xbc625882f10d91 0xea44d5855d15c9) (w 0xb4c17a8720991b 0x11341e08c8c85eb 0x21a64348794991b 0x239441288e10f81))))))) (q (q (q (q (q (q (w 0xe941e389f691c3 0x12140888020992f 0x11341d28c9707e2 0x133c2668c998176) (w 0x178c1b289329937 0x20bc4cb87ac993b 0x193a64fc1431086 0x43c0504ca18546)) (q (w 0x328e2c68a2a8143 0x177c283858d18d5 0x178c1b2863298d7 0x133c08b8484994b) (w 0xc1f88665084a 0x3340e6844d0042 0x180c32940038176 0x18a43108ab118a6))) (q (q (w 0x45e0a1880f11b2 0x2a2c08e81270e2d 0x20bc154894b13a2 0x50c40c878d1106) (w 0x50c3b888288ca7 0x2ac62e4851a8ccb 0x25ea05cc0b915c9 0x25fc572c5df0b36)) (q (w 0x32a62a3851a994f 0x20ea574c10f15d1 0x50c47488df194e 0x50c5128388994f) (w 0x32a62838ca89957 0x8e244fc143113d 0x50c1ae42398286 0x26a60a189a886bb)))) (q (q (q (w 0x262a4d8c1431361 0x50c4e1498b8286 0x27060a189c09387 0x17ba191c1430645) (w 0x50c52345ef8286 0x29260a18a48948f 0x29e2479c14311e5 0x50c49b4a798286)) (q (w 0x5060a18140926f 0x25fa54ec1431539 0x50c559497f8286 0x2a560a18a949567) (w 0x215a545c1431515 0x50c56448578286 0x260a180089593 0x93252ec14314b9))) (q (q (w 0x50c142424d8286 0x360a1800c850b 0x212a007c143001d 0x50c3b8484b8286) (w 0x2d0e0a18b428ee3 0x2ce25a2c1431689 0x50c5a84b398286 0x2d1e0a18b4696a3)) (q (w 0x28925b5c14316d5 0x50c1c14a258286 0x2d660a18b588707 0x29120f7c14303dd) (w 0x50c54b4a458286 0x2e3e0a18b8e952f 0x1dea4cbc143132d 0x50c5e8477b8286))))) (q (q (q (q (w 0x30fe0a18c3e97a3 0x1e42487c143121d 0x50c14447918286 0x6760a1819c8513) (w 0x314205ec1430179 0x50c4de4c518286 0x18460a18610937b 0x2ec24c8c1431321)) (q (w 0xa9439041438286 0xbd615282f49763 0x32ac1c6826b1381 0x17ee2fd8bb084d7) (w 0x9ae512826b0c69 0x28960ac80f9144d 0x1e3a5d8c0090e69 0xe22655c797147a))) (q (q (w 0x2e42364cad865e 0x240078722995f 0x178c36886329963 0x1e343b887769967) (w 0x2ff43ac4cb58eea 0x32e60078716996f 0x24007800d0e49 0x18d41bc897e9977)) (q (w 0x188446f84fb0b3a 0x1dca65fc5ff197b 0x16345a540298052 0xe22660c5df0a9a) (w 0xdac6564cc39382 0x33161978910995b 0x210c3e58cad0f59 0x77419689b8998f)))) (q (q (q (w 0x30b2664c2a90ef6 0x33361028ccb8a9a 0x17b20d8c4cb0361 0x1de4063895392a6) (w 0x9fc1914ccf900a 0x334e48081ce99a3 0x26aa621c29f1885 0x11342f6872b1202)) (q (w 0x307e60f87b299ab 0x335e212842107c1 0x16242c6895d1075 0x18bc2e389d099b3) (w 0x8e40ee82cd1216 0x336431a837906e2 0x11344d586cf12b6 0x310c010490b8fda))) (q (q (w 0x9ac4808a0099b7 0x280622685ed0e56 0xe341c7832d113d 0x270444f8388865b) (w 0xcb6196827f0516 0xe341c78333113d 0x238c5134cdd852e 0x181c145834891c7)) (q (w 0x33864e886d099bf 0x2e860f185531741 0x227a671c1fd1381 0x345d84ce58af2) (w 0x15e428e4ce7801e 0x2802674c55303be 0x168c28d4a018996 0x16541918afd0b3e)))))) (q (q (q (q (q (w 0xdac18f86350b86 0x168c64d87b08b47 0xe8c0a281cd0996 0x28043f480cb0f26) (w 0x2404454846b08d2 0x1fdc2f6872b0e52 0x168e0d88cd5089a 0x874504805f0421)) (q (w 0x77c2bc8a01844a 0xa5c4078553113e 0x2802675c36906ca 0x1e8c0ef85790aa6) (w 0xd9414b8323113e 0xe3467580cb06d2 0x168c5228297071e 0x148a2d1ccd50362))) (q (q (w 0x154c0ef8a018af2 0x1ccc35488ca99db 0xa5c675838c99df 0x168c4a94cf1865a) (w 0xc1c30e45a3889a 0x17442b68aad0596 0x154c28f85230b86 0x1cfc23483a303c6)) (q (w 0x1ccc39586a91202 0x2cb440d810b0bda 0x1de442184cb0162 0x20e42268ccf0fda) (w 0x11344a98cd50b46 0x178c0918be4955b 0x66c17b834297cb 0x1c5403f816f036a)))) (q (q (q (w 0x18c032805f01f2 0x23cc41d8a25144e 0x326c3cc87b7163a 0x11345d088050196) (w 0x33b405888310996 0x240445484690746 0x1fb4226872b0e52 0x168c66a8aad1072)) (q (w 0x17342ca862e944b 0x20cc16489c30b8e 0x2aaa556c1e31802 0x892667c5e30da2) (w 0x17b2679c3b900c6 0x2e8c0db4a25944a 0x48c1bb88ff15f2 0x134257cc5e3185e))) (q (q (w 0x14721f5c3eb07da 0x18cc31a85c30b3e 0x8e44d18c0505ee 0x88411281ff051e) (w 0x2ab4072871500be 0xfb62a987cd03c6 0x28962268a2512a5 0x243a1c2c90f0709)) (q (w 0x3c37c4aad864a 0x243c1c64ba38012 0x244419a8325113e 0xe241ad890e99eb) (w 0x243c56a4cf7871e 0x2b5667b8325153a 0x2fc267ccb691565 0xb1c4bf8bf186f2))))) (q (q (q (q (w 0x17fc4788cf90b8e 0x33f654a8b0899f7 0x33fe2e382ab145d 0x33fc0ee815b1565) (w 0x33f416382cd0b8e 0x340639d883882b7 0x6dc0e981e301f2 0x177c13b82c91076)) (q (w 0xde449986350b8e 0x78c680883a836f 0x44c16485df03a6 0x6dc3db8cff145e) (w 0x206c0ad832912fe 0x2c43f684cb19fa 0x2bec209862082b7 0xde461b842b138e))) (q (q (w 0x323c41d41b78bfe 0x17b408985df0e52 0x32cc3db881b145e 0xcac19f898b036e) (w 0x32c3cc84fb11be 0x132c226815b100a 0x289422689530bfe 0x31c3bb415b8b46)) (q (w 0x336a195c803036f 0x16342f745a3889a 0x2ba43c48484944b 0xfc41a9811313d2) (w 0x14c52b478992fa 0x109424280f902b2 0x3465c4a57889a 0x2e8455a4c378012)))) (q (q (q (w 0x11ac23480b10746 0x20042f6872b1202 0x32ce0ad844d0c76 0xd44293c52703f5) (w 0xd4623f82d505ae 0x67c0da83710685 0x121461b80f902e6 0x11343c489f7083a)) (q (w 0x1f5c3e5837d0996 0x8e265cc819053e 0x18d466dc37906e2 0x32e42568c370b26) (w 0xfac58e8ab519da 0x1eb437b87d70f96 0x2ec2d18c43053e 0x200441788190196))) (q (q (w 0x2c41d1801d0c76 0x2404454846b08d2 0x1ccc39587290d52 0x11340258cb30bda) (w 0x1e4a256c15b0996 0x18ec0ad4cb9862e 0x1c5c4e188989a03 0x4cc0968d0383fa)) (q (w 0x178c1bb88ff05c2 0x33344454d058552 0x254a666c3bf078a 0x326c3e549538162) (w 0x2c4063878d15f2 0x2404454846b08d2 0x17b440c872b0e52 0x3404400885d1966)))))))))) (q (q (q (q (w 0x12b6265844d095a 0x154c659c5750a45 0x1cac48084690746 0x11343c181e30bda) (w 0x340666a8029095a 0x12b2683c29d0d85 0x240423580c11476 0x340422685ed0e56)) (q (w 0x27443bd4a3b99aa 0x1cac480846b0162 0x17f43614d018bda 0x2ba42428351069e) (w 0x33c5878001013e 0xf1c2424001839a 0x133c2668788813f 0xd462818514819f))) (q (q (w 0xb242ef81d3104e 0x33ec1948cff145e 0xde449949439286 0xb244bf85c719fe) (w 0x882684c1e31802 0x29942a9897f03fe 0x3424072872300be 0x20942ff81e30f9a)) (q (w 0x2fd2685c37d0fd6 0x289c43d4bf586f2 0x289c1bc89349a1b 0x1ea42ca87f90c6a) (w 0x1fdc2ff8a6512fe 0x21ec0898a26926b 0x25dc67d85df0f82 0x11ac05889351a12)))) (q (q (w 0x1cac39489011152 0x113466a8d0b0bda 0x12b40ad837d0996 0x113468049359476) (w 0x24d626589350552 0x26b43b680cb0ee9 0x203c063878292ef 0x177c1bc8638935b)) (q (w 0x24045e584688c73 0x12b422685ed0e56 0x109c1b381fa9477 0x25f411482f5084a) (w 0x256c39084b50bfa 0x2298d16 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1405453433161567403618038835503057864085781818637491826454923952955396),(1,3813571724458719117348580249998586405498036230),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(16,15089819494550180372486),(18,1044931881915957381),(20,6198790622437203173461),(22,792726454291046533),(31,124824173590529663033212935),(37,1491011),(38,118758464233607),(48,972877035583185029),(60,70126183859670450447646854),(69,932341890560434316),(71,8080390061297998364806),(79,1540278906819624967),(80,1062178850868946647605405974547),(86,14497276112),(87,8080475631340185878675),(89,14942159953224739758086),(92,262471398990104467994314973190),(94,981897982156251301),(103,3813849396697916509386137252962443995298127876),(104,207993875794555023565875363844),(118,1031443076219117701),(125,10330559504839942021139),(132,1117010369560379487),(139,626456904327923993936141254708),(140,421964425521710937570674693505602948218884),(151,968373436358566035),(159,963870386419859607),(160,106114684649631),(161,9335183005420361162902),(163,8449424029661579591814),(173,299613529878632474078278754368),(180,703177750965524787600768081940),(181,10404369016175280226331),(186,13208620918393862373446),(187,139101174407337),(188,139104932454559),(192,257522057164172478927826354196),(193,1544768760739938326),(194,139103590383803),(206,8191070527389791600788),(215,9076770979996205965462),(216,684613670189850709),(217,139105000005805),(219,6715299436706505596949),(229,12953452605),(230,548888),(231,27918278760),(232,222108194734179),(236,1315079681447600132),(237,1315106069726666756),(246,887308094182588581),(247,1139536062332706984),(252,59485062437019034444379789088444694532),(253,1324114368627269638),(263,8486326530506013008022),(275,247617931981227830882779701269),(276,20742020878492500217039850788232435005932741470007455587221510),(277,16711491737),(278,307041168638452088749129302044),(281,8781695134059420057773),(283,761194658957279365),(284,12483674284),(289,881501563393400308432514744324),(293,846774048335831188),(294,139100838830254),(305,13208337187768711503919),(309,122058744176788),(311,881516070503235683983752314957),(322,106115355779217),(324,815248850004713617),(328,3456759802610970293228846808983953707041439748),(347,102762089250996398223433765),(352,130857722839185),(364,18740379517029239962648584),(365,2109625640725028670359478737354774),(367,104465886920854),(371,99517413433477),(376,1837536825943236669),(377,106115154444447),(384,136899466543252),(385,135254829916315),(399,9076797989497999712413),(401,106115557081245),(405,6715425574331791884309),(406,12953493673),(418,1135012671898681500),(421,16712007833),(424,13134550211474074664996),(428,1769687),(430,106115691282591),(435,13208364209916567396422),(449,139104731275454),(450,869299194305134761),(456,80273342496835),(460,13208413748962578186278),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,13134644787616005505101),(471,307041169708493860410606764060),(476,116561924366468),(477,125358017388676),(478,125358554259588),(485,31240779577655527425639675988981227375052806209540),(488,74357129229057803783684231),(490,117661570228358),(491,126457663250566),(492,126458200121478),(493,846853755896435892686703214612),(497,16980025501),(501,192420910833694),(502,623990998994223755442051555392),(503,1567320846287626268),(504,15053020595190753755202),(506,112709740839044),(508,113809252466820),(510,138554036224207),(511,120406322233476),(512,119687567144360528807575596),(513,968374537145360519),(518,107598235323386772811522116),(529,13208337187768711651407),(533,14027448510),(544,9076653868811560337447),(560,6752319076777224208414),(561,108211478896886720403791879),(567,63140865368410444705342629295335899156),(571,127005338443912),(577,12617996332616565317651),(581,14966907031),(583,118210789040281),(584,116561924366501),(586,11363464594523139842073),(589,136904768676053),(592,16711868569),(595,138003005079700),(598,623958353717053171302341992533),(605,869294244422172825),(612,2515281262251981745013338680082460),(627,1126020317795573917),(635,139102919516314),(642,1108012515215138985),(644,15436906723),(659,10847131410740076142598),(664,139101979811997),(669,1071984270166769830),(677,131405666902150),(679,16711999657),(685,792726452276879397),(686,1603340298196131908),(690,13134550210373489418276),(691,15385039467769401614361),(692,16980041887),(693,36573843357958767911313428),(697,1639370194458083372),(707,1135037413527748780),(709,201218077605934),(721,1012748896604056054748563283989),(729,117661771554950),(730,567044850123796670350619787417),(735,1927607717301207090),(759,9298230997419579539660),(765,15237573608719084118071),(772,9076816018191838306482),(776,1139545958608519357),(785,12101532543345400348740),(787,25692699239116721896177684),(789,8296352310013454361379438493581316),(794,15973728446),(795,8486322015906839584791),(796,1126026915335233695),(800,1751936540138848260),(801,2810165),(802,1769950938648330244),(803,1787965337157812228),(804,106115489980583),(805,1751958533056086060),(806,1823994134176776196),(807,1842008532686258180),(808,113945243463828613737652292),(809,76167787430468789033402392),(810,3547445),(811,14352044320389790793794),(812,14698561690),(814,14499618272979467206722),(815,163423802254450952530827460612),(816,3219733),(817,13208337187768711176199),(818,1139532763662999606),(822,3514649),(823,3547417),(825,3350811),(826,309516142871316449359024087069),(827,3547421),(828,3383583),(829,2048756128993477166661839752503318),(830,28412155085398837223964697),(831,3547423),(833,3252517),(836,3285287),(838,14794766178158820032578),(839,1783483730447679532),(840,37726193089227854568617791851014900403923786809372),(841,1819512527466643500),(842,1842030525603495980),(845,2531609),(846,1130509071734243476),(848,1031424932129906845),(849,3383607),(852,3547447),(853,684615316571127832),(854,139103791849648),(855,972870438513442949),(858,3547457),(859,3187055),(862,3481929),(863,3514697),(864,139102919524565),(865,1878068121400131634),(866,14610298737421724516418),(867,1801508028924248122),(868,1837536825943212090),(869,3219821),(872,12819292332),(873,9298023808193663434908),(875,3514709),(877,1108016912255041711),(879,139100503294127),(881,14020088505352483135548),(885,139104194715870),(889,3318111),(890,80273342496875),(892,92368775725188),(893,1026900988382969956),(894,954843394345042004),(896,3514711),(897,3121509),(898,3481957),(901,1616849445528829960),(903,3481959),(906,864771401797632064),(907,1134987379439861884),(908,215511728767022),(909,963850593599782998),(911,118757524684933),(912,1860053722890649650),(913,819735405523927094),(914,1035908187637710950),(915,684627416702812184),(918,1107986125795221654),(919,8781695141208258961583),(922,810728206269186100),(923,657604719426961424),(924,1139540462594072772),(925,3800484190580992409622),(926,7084373967159050666048),(927,3416445),(928,1134992872366907445),(929,12581165904211053658180),(932,68916741526723105849024660),(942,544994935452770340),(943,1117012568181407864),(947,36573843348953219870400537),(952,139103120580789),(957,122058073063596),(958,887309742174822532),(964,31243054257749332105750846401447707109431297105924),(968,1139540463600345245),(973,9076798003793396162695),(974,9150409303414520447096),(980,16980435166),(983,2040037),(988,16711876777),(989,711649014467035166),(995,1302673),(998,1031423831812808851),(999,118761551470739),(1000,15385147564608570695757),(1001,9334921796642577686697),(1002,139100368904340),(1003,11437373174605322534943),(1004,139102516584605),(1005,8458606640825314068308624958464037),(1006,1531279404348096532),(1007,4464580473187864035348),(1008,11363649242107861958661),(1009,139102919237789),(1010,9224480048822248685746),(1011,139101979844796),(1016,8560329705973257527465),(1022,1531279404482338836),(1028,1477295583722520584),(1034,869294795788353590),(1038,7674768869354344947848),(1039,76473007636265341965115548),(1045,130856783372447),(1049,76170776109298042581254292),(1055,15503646879),(1059,130857454837965),(1061,14966947975),(1062,1040432131183288470),(1063,1540287703248216083),(1064,923334691171475592),(1065,1117014767741599896),(1066,106115154485405),(1067,100617260728470),(1069,1116972980930379896),(1071,36573843348960916988665885),(1076,5756059726129482072092),(1082,93091900287288364071419924),(1087,1139536063003795624),(1091,8412584591852151685148),(1095,810716106271916062),(1097,12544240880419607060505),(1099,1107989974220185750),(1100,846776247090651269),(1101,1540282755446382614),(1102,779213455781740692),(1103,12953575596),(1104,3416421),(1105,28412966809682178847457288),(1106,11363577188362450542617),(1107,972895731106570438),(1108,3383639),(1109,1544791851490902024),(1110,19647073881740212246355976),(1111,1265545583842967574),(1112,25691961310803128658108438),(1113,30225580658762184805892100),(1114,139103590326429),(1115,1071984270166614182),(1116,10330568524683647590420),(1117,15973728467),(1118,1035926876180766772),(1119,65894021045722573658275973),(1120,1265559329550417942),(1121,28412966863725374375903249),(1122,1540282755446104086),(1123,1769677),(1124,1396149973036736534),(1125,11437373172956055117855),(1126,2072812),(1127,3800443658184345960468),(1128,609136020754357694537386868870),(1129,16712122537),(1130,12617964806318856790047),(1131,11363568183911840456729),(1132,1067452076055625780),(1133,1067469668241670228),(1134,16980582629),(1135,2072764),(1136,1139532758226747422),(1137,1535784103621312534),(1138,2072805),(1139,119308287156308),(1140,16980123829),(1141,1544781406935744532),(1142,1062977069301235887),(1143,1769631),(1144,16980025517),(1145,127008492585119),(1146,2941271),(1147,28412966877254315602550804),(1148,58035191665068833410031680),(1149,100616455315606),(1150,7084364958308715986998),(1151,100617260621974),(1152,3416405),(1153,7084351412871190749207),(1154,13909259409475521249300),(1155,15973466271),(1156,16980476092),(1157,302202646969202041463964143853484093644864),(1158,689132662241525788),(1159,106115355779241),(1160,12953551017),(1161,1387138925356941332),(1162,16980418748),(1163,262470492037476332793191841836),(1164,2040023),(1165,13208364209916567371863),(1166,16711876791),(1167,106115624304809),(1168,846776247359185044),(1169,8412530544263140974740),(1170,12953452703),(1171,3088693),(1172,26297272838392929216364569),(1173,104465887019158),(1174,855784545856962695),(1175,127557309161648),(1176,139104999612573),(1177,139104731513022),(1178,448170868138529172266666352725),(1179,105015844151461),(1180,3416373),(1181,16980222140),(1182,1265544484197122068),(1183,2793781),(1184,25692699239112873404039188),(1185,484604131833953425934885624433206889054262),(1186,257522057164249056065618214932),(1187,1139511323186667653),(1188,855784546259771542),(1189,1031423832416747653),(1190,2040040),(1191,959366238378950809),(1192,16980082797),(1193,5497674726701137567826),(1194,129757943226544),(1195,11437260579116945760281),(1196,972895730300870806),(1197,3383655),(1198,13208364209916567396439),(1199,1387207095547764756),(1200,1139541563179573424),(1201,100617260679318),(1202,15384967400829514850324),(1203,2040024),(1204,1071984268623323333),(1205,1126021967331434643),(1206,12953567401),(1207,2287643992258964013076),(1208,968374537145335958),(1209,139101174366365),(1210,1026940575633997924),(1211,810733705034899477),(1212,1387154318989631508),(1213,139104731644126),(1214,32040039506528530462162974),(1215,139100905971886),(1216,100617461989524),(1217,31435207625806546081054728),(1218,1535784652907266116),(1219,9224371956382669463709),(1220,1396149973036736550),(1221,139100905914525),(1222,2810167),(1223,1139511323186667667),(1224,855784546058444950),(1225,9335160511064878760114),(1226,14430150852),(1227,12953510045),(1228,1026926273861558336),(1229,106115624206397),(1230,1540282755446382662),(1231,869299743658180662),(1232,130857454665901),(1233,16845750444),(1234,26297162157928486757777430),(1235,28412966809694825110355993),(1236,106114684543133),(1237,1531279404817883218),(1238,8412526029114077519893),(1239,130857723297873),(1240,9298230997419579277484),(1241,8191210155471250104470),(1242,1026919676791791668),(1243,1026920776303419446),(1244,103366375415972),(1245,9297717489193711812632),(1246,1040433780048076967),(1247,11363577185613537116185),(1248,106115557138606),(1249,103915996954781),(1250,7084401004151520624668),(1251,120410617405597),(1252,1261083214357930004),(1253,32644834507279763107266628),(1254,1108005919353659590),(1255,756695457309204614),(1256,99517749108884),(1257,11363577184513824161817),(1258,1481701871268839432),(1259,92368640614409),(1260,9335097462319832473764),(1261,2793753),(1262,26297272838392927807021076),(1263,98964368818228),(1264,27808430166941764950343700),(1265,227806659927586938473215590408),(1266,954862087519248519),(1267,1040437078246555702),(1268,11437373174605322436639),(1269,139104731644094),(1270,6715326459403781218327),(1271,1477288985042141192),(1272,99139776467212283572437000),(1273,8560320698775009263749),(1274,1540278906014556182),(1275,17614096576441723279861470218716069894),(1276,9224480046622218576019),(1277,1108016365116547231),(1278,1121500773102297223),(1279,936841641494454414),(1280,1044961020786090148),(1281,7084252354570109820981),(1282,76169411045732989051043988),(1283,26296534923593984560586772),(1284,129757875667113),(1285,130857454641328),(1286,113260906135695),(1287,124825649627337670324174870),(1288,6715317451105014849557),(1289,12544348967910376710164),(1290,12544348967910376710169),(1291,16980435134),(1292,139101174407336),(1293,12544348966810663755796),(1294,227806659411078104409348145160),(1295,16712122581),(1296,2040039),(1297,9150553435095270719608),(1298,9298203975272059502796),(1299,1540287703248683030),(1300,3468402264857574031380),(1301,137454927274174),(1302,137455463809183),(1303,76473634888614243275817118),(1304,102767107247278954608328724),(1305,1040432131183132807),(1306,2941269),(1307,1107994922022486151),(1308,103366240927781),(1309,3691698161394482649632478012809270),(1310,100617461948569),(1311,96766755192968),(1312,144295177574126863061208438789530416365572),(1313,972877037260972165),(1314,1581237),(1315,106115154444445),(1316,12953551007),(1317,1769679),(1318,14497276111),(1319,999919528229519510),(1320,1107986125593821207),(1321,1020100375140393981307286749220),(1322,106115624198311),(1323,6937396219361515799382271613116495),(1324,972895729159970963),(1325,9335183005420965167254),(1326,106115490046097),(1327,9224218816401206665373),(1328,106115154460838),(1329,846779544954445972),(1330,139105000005820),(1331,118207768871048),(1332,6896633338210592205112012689809490),(1333,20871848040),(1334,124807187701924),(1335,124806717800596),(1336,139102718107836),(1337,986407080079966358),(1338,4464580491881843695638),(1339,12953550911),(1340,12953510069),(1341,16712122521),(1342,12953493677),(1343,257522661221316971963724644374),(1344,137455463809135),(1345,74357498236005667501957255),(1346,13208364209916567396390),(1347,1040435979809628310),(1348,106115154436246),(1349,100617462055062),(1350,96766755176584),(1351,117108257128581),(1352,1612345298226176038),(1353,106115154485398),(1354,139100905988277),(1355,15503728817),(1356,138004749852849),(1357,1769567),(1358,139101174472878),(1359,12544348966810663952413),(1360,1135011022027219100),(1361,122407650373614628820762655),(1362,9076870068535266418886),(1363,7969952822021810364549),(1364,1540287703718486098),(1365,135254829940908),(1366,1139516821281841321),(1367,9297978755151536250903),(1368,1130533264413204676),(1369,1108007565802176671),(1370,1135032458745126981),(1371,12544240884268098887705),(1372,16712007863),(1373,959366238378991749),(1374,824258248953725061),(1375,1026920778719633462),(1376,1026937271394050132),(1377,959382732328190084),(1378,1026919679208005684),(1379,1135032458745421929),(1380,127005875314824),(1381,127005606879398),(1382,1040457420756091049),(1383,127008962437289),(1384,122058744193205),(1385,14429986975),(1386,139101174423721),(1387,103366241173637),(1388,8412562066711552172180),(1389,9076667379610442629270),(1390,262468981064678267941168398340),(1391,1540287703718486038),(1392,1265562078530797588),(1393,27808430103891370167140360),(1394,139103724880047),(1395,1139531116677685405),(1396,1396163717401862163),(1397,1396149973036507155),(1398,130306356584580),(1399,139103120842942),(1400,106115690315806),(1401,846844681832268996679970267158),(1402,227806659189820762165157765140),(1403,16980082875),(1404,8191178620378253828244),(1405,981897982156210240),(1406,106115489988767),(1407,1477302730548084744),(1408,8412674679794597789828),(1409,11437260579116744433689),(1410,609136020754362200886062203014),(1411,16980082861),(1412,103366375415956),(1413,6494042136800291520647),(1414,981902380337037398),(1415,215421516141055859897210675204),(1416,118211594469526),(1417,13208337187768711766095),(1418,1697874653382606856),(1419,4464580457792821968904),(1420,127558852673712),(1421,13134568226422474448964),(1422,1818829),(1423,15503966398),(1424,16980590701),(1425,118211795894468),(1426,9335165015761937146024),(1427,137455463833759),(1428,16980558031),(1429,124808865546388),(1430,1031424932129874068),(1431,1108007567077392572),(1432,1139510773430009884),(1433,1139510222534189204),(1434,9076843046387410460847),(1435,10330469432297236119560),(1436,135254829965484),(1437,1265568675265019912),(1438,12101532542244747280389),(1439,9335183041156771053688),(1440,10330568530181138620424),(1441,1139532765945307295),(1442,1139548157161939118),(1443,1026940575633998021),(1444,9261373541367982907558),(1445,9076870068535266361542),(1446,2941239),(1447,1108007565869285535),(1448,9076797987298372477085),(1449,1878059875465732164),(1450,419243330046222858619203263263967698673670),(1451,118209782390943),(1452,12953534641),(1453,127008492732591),(1454,23019331688),(1455,9076798001593969074199),(1456,15385071003414905503812),(1457,564557484106178380711255556244),(1458,8560113505701406646407),(1459,2072781),(1460,137455463686303),(1461,959366238379032733),(1462,12544348966810663755801),(1463,11437274089915626545177),(1464,130307430326404),(1465,4706088535477877643381044008779910),(1466,11437445232199360462895),(1467,11437445226701466550279),(1468,1477290086164463684),(1469,1121489226148790296),(1470,9076798003793396162710),(1471,9076653868811560542377),(1472,9150292209824074612856),(1473,136904835399780),(1474,5030626911290534863811967796322424),(1475,139104194322604),(1476,100617462005910),(1477,16711606425),(1478,16980590821),(1479,16980123831),(1480,2039961),(1481,1819510327638024198),(1482,756690505009897493),(1483,9297974255951700525110),(1484,12953510057),(1485,12617996332616766644255),(1486,126455112474729),(1487,118757524668551),(1488,1031432078955454612),(1489,981897982156013702),(1490,74357719601440899416244374),(1491,1044961022799421613),(1492,2150158272886700134584118252052486),(1493,139104127090788),(1494,1062977070912282788),(1495,16712122597),(1496,65894058146388948185825332),(1497,227056332455986),(1498,1612380482732597335),(1499,74357424264358147099312296),(1500,16980123805),(1501,12654934865557425012774),(1502,118761551708229),(1503,139104932970718),(1504,31435871794169839821815828),(1505,3800484189481279455252),(1506,106115020161148),(1507,16711483494),(1508,1031423832416821381),(1509,1139510766987681846),(1510,28412966877248818111520788),(1511,12617964804669589348377),(1512,869298094323490964),(1513,3088695),(1514,1107986124788383891),(1515,118761551708293),(1516,27808430103891370167156756),(1517,16711983287),(1518,15504023750),(1519,10330415389101976133654),(1520,139104127328388),(1521,201218077605927),(1522,122058072907929),(1523,1387141674270367764),(1524,16712122473),(1525,107603733124160381808033860),(1526,8560081976655523029127),(1527,1535760461839351828),(1528,14899601567),(1529,93698872323617310477033496),(1530,122057536037014),(1531,14899929241),(1532,981901280825409620),(1533,1932101419444764680),(1534,1818769),(1535,923324245609709713),(1536,1031427680908943508),(1537,16779108574),(1538,1031427681311695017),(1539,9076798002144061571207),(1540,16980476083),(1541,15973605566),(1542,1695934),(1543,16712007895),(1544,15385134050509878386741),(1545,1139538264443338916),(1546,70126147164364328817426564),(1547,11363577188362316300317),(1548,954848886466486293),(1549,139104060186781),(1550,139101174309021),(1551,869293695470829598),(1552,139104999710877),(1553,16711983320),(1554,1040435979809603750),(1555,1261025489527685137),(1556,972895727280783495),(1557,1071984270166999238),(1558,127558852591782),(1559,824251650810216583),(1560,1040457421293019305),(1561,14430109849),(1562,981897982155882520),(1563,1135026966690889852),(1564,103374594981762692249214998),(1565,15237433991081979469849),(1566,130303739011220),(1567,139104999694510),(1568,120411020517574),(1569,13909236889828251312135),(1570,1400671166997897238),(1571,28412966877252667945951263),(1572,4464580457792821968916),(1573,3800484194429417340950),(1574,6973648475517619568776),(1575,16711606441),(1576,71939646596761015184359593),(1577,864795044384989340),(1578,13134550210374361849892),(1579,1031423832416788613),(1580,11363577191111095369757),(1581,8560104494653659848837),(1582,2150158272886700103058918511525892),(1583,1139536056761630750),(1584,16980304062),(1585,2039913),(1586,11437373172956055117849),(1587,9334903781686459678748),(1588,117661570228361),(1589,15504023718),(1590,10330307299411780313096),(1591,118757524660360),(1592,10330316306611035054088),(1593,10330316306611169271816),(1594,1878051627853299780),(1595,137455665529022),(1596,11400326545377130127382),(1597,116561924366485),(1598,71335183677961894102401192),(1599,119688268305299409180672066),(1600,58828167495708),(1601,13909236883231651323929),(1602,118761685950597),(1603,1026875694917271580),(1604,1107989974220185766),(1605,16778715295),(1606,3969995446639476079504802337517716697757401094),(1607,1860043276791988246),(1608,15384967400829514850329),(1609,11437841561061196996633),(1610,28317776302989068642130713966038496449290116964356),(1611,262470492369558261266127536146),(1612,465523892044420259741250102404323073056789),(1613,56826646990458045380758837843357589525),(1614,139103120662711),(1615,1134975280113696796),(1616,15089733919010300411908),(1617,16779108542),(1618,137453853221047),(1619,1139532763662958656),(1620,129757876101316),(1621,6678424000340991131676),(1622,106115020087453),(1623,56494339986559451681841626718876704774),(1624,8043708269823003770934),(1625,1139538264443093156),(1626,8191038984043746459672),(1627,122058004938768),(1628,756690507694350397),(1629,1035947774888738918),(1630,1139548159577858207),(1631,139103120564383),(1632,127008492798121),(1633,106115624247470),(1634,106115020169373),(1635,9297974232856184209436),(1636,999905232430735529),(1637,127006881947814),(1638,9297983264798477574215),(1639,14899667116),(1640,869298643810984093),(1641,22885113960),(1643,1477237858758156356),(1644,108207679263924854140362816),(1645,12819202207),(1646,12953395357),(1647,623997647016306968279257522332),(1648,860288146289868948),(1649,7121294493398921978023),(1650,130307497402559),(1651,981897982156111924),(1652,125909249401001),(1653,58337718263382866656002100),(1654,125907236135081),(1655,13909236878833135034399),(1656,869287647083528244),(1657,574468258824014910867908100249),(1658,16980123817),(1659,106115490046121),(1660,1126035161672417439),(1661,1139532763663425684),(1662,139100503318676),(1663,76472749309785218502516894),(1665,5111620360884728485261663620087932),(1666,76169078959297067660583036),(1667,1878099459092267090),(1668,626466879072794516542411055252),(1670,103371644106200397292126230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae417ac30711bd 0x12b430582290a1a 0x1bdc1f587290caa 0x74621864d0b46) (w 0x11ac05d804b08d2 0x1f5c226872b1202 0x1ccc3548a3b053e 0x343200ec15b0bda)) (q (w 0x262c5fa863901f2 0x1f5c00e87c111be 0x1aa426589b5053e 0x11a439488a90e66) (w 0x24d42f6872b1202 0x12b42ff844d02b6 0x26ac3d1401d9476 0x11a400e89b50196))) (q (q (w 0x17b4395890108d6 0x18d200ec44d126a 0x45404f415b8b12 0x12b4472801c8453) (w 0x1b444c58b06803b 0x1cac480846b12ee 0x113449983750bda 0x28d44ae43eb8bc6)) (q (w 0x142c22689b508d2 0x182c4ef858d1022 0x26ac47044b58b12 0x22a423584691936) (w 0x17b439587291202 0xb3c226897b096a 0xfac0a281cd0bc6 0x132c2568935003a)))) (q (q (q (w 0xfae4c588de803b 0x12b647483e30f31 0x12d63e58d050f59 0x17f63da8cad1035) (w 0x17f231cc63b0ef1 0x2cc43cb89bb0c76 0x20ba2fec1b1028a 0x1ed42fe84c7197e)) (q (w 0x331a2fec01d0996 0x541f444ad895a 0x1afc23680010d17 0x1cc435489011152) (w 0x17b4399872b0e52 0x1bcc3308689095a 0x101c20486ef0de2 0x11344be84d10986))) (q (q (w 0x514025801d095e 0x1fb2000c1b10bfa 0xfb441c44ad84d6 0x185c522801b0a2e) (w 0x22844548485161e 0x119c1f086bb0d72 0x113407084ad0c16 0x12ec1978bd08037)) (q (w 0x261451844bb81c2 0x6c25d83ed1332 0x182c22680e1095a 0x1e4c19687988037) (w 0x169c291401b8036 0x145e2a984fb044a 0x1094265863b0035 0xeac1f0401b8842))))) (q (q (q (q (w 0x121408a810f0c82 0x1ca439888a90d7e 0x6c1f786e70bda 0x113400084250842) (w 0x17f40d8804b003a 0x6e5e287ec8003 0x210c1f083a919e1 0x20e22fec6e10d7a)) (q (w 0x23a46538d0906ce 0x6c370870f0bfa 0x9ae13588428bfb 0x18943db8bf512fd) (w 0x3e413585ff11d2 0x9ae22685fd090a 0x2fd22fec32d1085 0x1edc38a897f0242))) (q (q (w 0x17f42ff88e90c4a 0x6c13580d501ca 0x200465f87b084d7 0x2ad40f185168bfb) (w 0x132c2fe871700be 0x11b41d180e501aa 0x1cc435f8a570162 0x240422687291152)) (q (w 0x196228bc5ed0e56 0x5fc517800d0b8a 0xca44bf8bf50f76 0x188431284fb0826) (w 0x35407285170bfe 0x1afc24280f914ae 0x17b439487311152 0x1084213826b06fa)))) (q (q (q (w 0x13144be841d084a 0x11340008189098e 0x12c00e84af0996 0x18ec25640018362) (w 0x131c265879301c2 0x107631d879884d7 0x20ec1e285031395 0x266457d86051806)) (q (w 0xfb458e843f1072 0x182c27d84390c2e 0x132c135863b0976 0x1072256c01d0362) (w 0x9ac256841d865a 0x9ae0d8801d098e 0x2094256c1d30e75 0x10aa28bcd090592))) (q (q (w 0x86c006842b84ce 0x17f632c81ff0826 0x44428180b91289 0x145c41289b703a6) (w 0x12c2268d090592 0x33fc59887eb099e 0xca451785df104e 0x132c0d3801d11be)) (q (w 0x13ec02f85fc8a2f 0x394161872302fe 0x28bc2e2851701aa 0x624310832912fe) (w 0x20542ff8b3111be 0x6c426587eb105e 0x145e1358001034e 0x11b447283b10fed)))))) (q (q (q (q (q (w 0x131401e80cf0172 0x22a43c989e9090a 0x1ca449886a91202 0x17b42ff87330e56) (w 0x7422688010036 0x20e200dc113099e 0x329c68482c9095a 0x2bec215821a895b)) (q (w 0x12ec1f188428857 0x1eb447487988bfb 0x1a2c32f45fd8bfa 0x2ba42368485007a) (w 0x240445486bf13d2 0x1cac39487310d52 0x17f41a985ed0e66 0x11341d784070812))) (q (q (w 0xf608981450096 0x1c5432c81ff0855 0xb0c0ab85c502fe 0x12b451780d501ca) (w 0x13e4209832912fe 0x188446f8cff09f6 0x55e19688430bfe 0x12140648c9708d9)) (q (w 0x240445480cf15d2 0x1ccc39587290d52 0x13140ab83530bda 0x44c00d803d0312) (w 0x69c267826b0a2e 0x113402581b10002 0x600e84af0996 0x3843bd86a11245)))) (q (q (q (w 0x6e15480290f26 0x1c5201ec63b0f6d 0x1b445bf40c98c76 0x178c1548339138a) (w 0x774147821a82af 0xb84101871484d7 0x94454586d10152 0xaa40d2819f059a)) (q (w 0x2482128c8990bc6 0x104e1ba86d11386 0x4f44e180a9033d 0x225c170820303fa) (w 0x4f615485e30826 0x942215c1c10ea1 0x12ec31d825182ae 0x313416644ad81c2))) (q (q (w 0x145e10189628977 0x12ee0ee80630975 0x107232fc1270a2d 0x131c00d81b1095a) (w 0x6e000801d0996 0x4f220ec7711001 0x3324421856b0162 0x6241f18d05096a)) (q (w 0x2a5446f413d88fa 0x23fa256c7ad07c7 0x15ac3e58c4901f2 0xcb442181c51086) (w 0x4f425680c10ee2 0x107415482cf196a 0x178c16e8632827b 0xb8408e8d02895b))))) (q (q (q (q (w 0x3842098c2f112e 0x1c5a25ac5e30552 0xb8408e86d10976 0x12ee2f182a912c6) (w 0x564388805317f5 0x222c2568a91078a 0xea425d81f3040a 0xb3c3298c2f0d3a)) (q (w 0x1c5a256c4b5028a 0x12b406a80e50cbe 0x107409e8771065a 0x132c00082a90036) (w 0x6e44f838c8003 0x337409ec63b1009 0x7426387950fd2 0x33d4402441d8002))) (q (q (w 0x3e45fa87b2895b 0x204445e8a2711aa 0x11b225ac44d15ca 0x12bc3c480b90756) (w 0x2e6262844d0452 0x335c1d183a9022d 0xdf440387950172 0x1cac48087330d52)) (q (w 0x1ca445487310d7e 0x20643f484ad0bda 0xfac000801d083a 0x17b439488a9096a) (w 0x4265841d1032 0x18cc1ba83ea8173 0x12b62f181178bfe 0x17fc3198375187d)))) (q (q (q (w 0x178c20e8819096b 0x132c00080b91006 0x2e6093892c8003 0x1076141828f0471) (w 0x191c574816b0141 0x168c15e846d003e 0x1cc42268c43053e 0x240439986550d52)) (q (w 0x2f7a0b5c6730e56 0x2be43e544bb820a 0x33d43cc465f9002 0x37c38b46618f5a) (w 0x23fc32f80b90562 0x20043e5812306ee 0x1bdc010846c8cbf 0x12bc4be84d10812))) (q (q (w 0x1bb40b586e889a3 0x310c25784d107de 0x5ae3958901089a 0x19ce3b68cdd0ef1) (w 0x1a2608281b91891 0x1fac3cb8cdd1035 0x1e4c4cb87ec8d17 0x34c06f87148d43)) (q (w 0x1edc1bb8af90172 0x2f943c740b999ba 0x2e634586a10172 0xf841f280550879) (w 0xf1c24286e10d7a 0x113423380210222 0x1562618145039a 0xe8c6678ced1331))))))) (q (q (q (q (q (q (w 0x1af4311883a887b 0x11b430286d51806 0x110c21f843d15f6 0x1a8422684fb0872) (w 0x337402a843d8d16 0x15634586a10172 0x33dc6528cdf0719 0x1543cc862386ca)) (q (w 0x130c1f886570d9a 0xacc00e84af0c16 0x133c0a281cd0002 0x1a2c35084cb0172) (w 0x12b43cc40558362 0x1a2c02a8c9f193a 0x2e631d80558996 0xfa41f0803709a1))) (q (q (w 0x1afc395890119ae 0x2f2c41740378e62 0xfac57288268d9b 0x10e436683e1078a) (w 0x132c05c882f09f6 0x1b9e2f687310d7e 0x328204fc111013d 0xc23682bb0756)) (q (w 0x133c1f8844d013e 0x12b432f4003839a 0x178c08b88008223 0xf842568ccc822f) (w 0xebc2038409022e 0x1b9c05c8111099e 0x5140e684af0996 0x6c42f687310d7e)))) (q (q (q (w 0x2c44af40b9803a 0x4460918af911fe 0x1eb208bcc030f49 0x1e5c2f1863b096a) (w 0x15626580550172 0xc440a280030f61 0x1cac48087330caa 0x2e62f687291152)) (q (w 0x20043f585690f61 0x206c67a882e880f 0x1fac64e87ec8cbf 0x188c42146e79002) (w 0x1b9c32f85e3096a 0x40c482b30996 0x12d600e8055098e 0x20043f585690171))) (q (q (w 0x3e442687c28173 0x109421384850a52 0x1b34088800312fa 0x316414e85bb0172) (w 0x195448088a912b6 0x17b4399872b0e52 0x131425a831110be 0x5140e68055098e)) (q (w 0x12bc265844d0362 0xaea001c001003a 0x195401b84670c32 0xd5c5c940378e66) (w 0x232c55182d7144e 0x13ec21c80370226 0x1aa414f844d1886 0x17b439488a90e66))))) (q (q (q (q (w 0xc167804b0986 0xde265801d0002 0x1b2434385270e41 0x33405d85a30c8a) (w 0xd5c1aa840908da 0x232c1d782d7090a 0xdc0b584cf0226 0x1134621801d095e)) (q (w 0x1aa4167804b053e 0x22a439589010e66 0x400185ed0e52 0x1c8428681da806f) (w 0x193c32086c90d02 0xc2c0c683190142 0x244c15d846d003e 0x240401b80cb098e))) (q (q (w 0x1cac39487310caa 0x310c14f804b0e66 0x400182cf0bda 0x600e84af089a) (w 0x8e2001c1e31371 0x33da00ec37306da 0x2ab41794037866e 0x2860b8838480ab)) (q (w 0x240a05cc2790701 0x42c53a41119526 0x29d407c8a9282d7 0x6363f487eb0fda) (w 0x210c40d8cfd1009 0xbce5cc865e8363 0x2002185c6d11321 0xdb63f587ed171e)))) (q (q (q (w 0x1c821b9c57d1199 0xbc6327850d05e2 0xbc21c2c57b0c41 0x11b415e82bb0fc2) (w 0x10960ee89b885e3 0x24007800d0021 0x2a141578440884f 0x16242ca87f90472)) (q (w 0x1fdc3688b87142e 0x11062f188e506e6 0x20e225ac1890d15 0x2012293c80f110e) (w 0x28443bb452999ba 0xe1c6718a608b47 0x1e64311c365052e 0x33144cc464f8552))) (q (q (w 0x2c425a8529165a 0x30431187788d93 0x25dc2d182a90c9e 0x11a451480290d92) (w 0x444d86dd1202 0xaa40884623889a 0x19cc294811181f2 0x200a327c189096a)) (q (w 0x1de2364c81b065a 0x44607c8a930222 0x11843d985cd1459 0x1dd4402810506ca) (w 0x3e436485e30222 0x294a230c0290c46 0x6240d881571472 0x119c596852710aa)))))) (q (q (q (q (q (w 0x119e25a81890162 0x28c2293c32f19ed 0x119c29381570006 0xa425a8189089a) (w 0x20520abc0290a52 0x206c3cb8803098e 0x131c1f1884288cf 0x206225ac32d0f32)) (q (w 0x25dc3ca8a1319ea 0x55c23384b5100a 0x226c36e88a91202 0x41444741578052) (w 0x21a408884c70eea 0x55c07c864f0d92 0x446014800108c2 0x5ac3ba832d0ef1))) (q (q (w 0x44600080290222 0xcb40abc9ab1071 0x1b740588901165a 0x1b24226889b1452) (w 0x338444b4461831a 0x1c52233c2a90bc6 0x80c23380d501ca 0x118407c89631526)) (q (w 0x11860c686c90552 0x6343648b991009 0x6240708250896b 0x6c447c88fc84a3) (w 0xcb41288799098e 0x63425a84610d92 0xdac5fa8cc2831b 0x3e408987b109c6)))) (q (q (q (w 0x6c63f687e914ea 0x9461d18ba11331 0x11a41d18ba102ad 0x14842c08afa82af) (w 0x342453784df09aa 0xcb40ab446183c6 0x28a436e80b11202 0x20e20abc44d1136)) (q (w 0x17c38a87cd1216 0x12d6271815900c6 0x177c103826b1565 0x22a424083c51076) (w 0x11ac38a86cf00be 0x12d405880d501ca 0xcb43db84e317ea 0x11340ab80f90226))) (q (q (w 0x177c2cd89ea82af 0x140c0d6883b069a 0x210c23685110316 0x153429b418b898e) (w 0x20ec4e185df0402 0x74c2808503059a 0x113466c8a530a22 0x13540c385b4835b)) (q (w 0xfb4537832709c6 0x20e40f187cd1802 0x185c3cc8251035a 0x6b6232860b098e) (w 0x9461d184611331 0x140c3db84e3194d 0x18842b685110316 0x63c2ff862512fe))))) (q (q (q (q (w 0x135457d418b88da 0x34240c7c58109be 0x1884128818b1072 0x6b442185fd0bfe) (w 0x19fc454832d089a 0x1b7445089010dca 0x62e44d86e10e1e 0x6b60ff82830435)) (q (w 0x17fc312897f0586 0x1c54263805f1086 0x38406a80e50f32 0x55c19682cf0316) (w 0x5bc0ce418b8002 0x1204646879902df 0x240445088a91462 0x266457f86bb0d72))) (q (q (w 0x17c38a87cd1072 0x11340ac805300c6 0x1892128c145039a 0x210c2ff826b92fe) (w 0x9440708799098e 0x4543db84e317ea 0x62c07c8113021e 0x6340d88157065a)) (q (w 0x11a20abc0010222 0x33ac480850b136a 0xa5c5cd838d0dba 0x20643ca84c7183e) (w 0x55c4028cf519ba 0x1134088818d0362 0x138c67d41118002 0x20bc08287b502af)))) (q (q (q (w 0x4143c6418b8eee 0x23fc67e818d8f96 0x254c07c818b0552 0x444226863b14ea) (w 0x3ac393418b8002 0x214a0d8c76d01b2 0x1ddc08287b509c6 0xf2c413425188fa)) (q (w 0x5444bf801915ca 0x71431284e308da 0x1ed426284c10182 0x20bc08285ff1662) (w 0x120401d83950eee 0x23c40c643cb889a 0xf2c154830b11fe 0x3e433789011152))) (q (q (w 0x29d4399872b0e52 0x40c5863b0bda 0x223a0c5c0290222 0x1dd453a81050c76) (w 0x62e08880010316 0x1dd431d8cbf0f19 0x29d4089876f09c6 0x40c5816b0222)) (q (w 0x63615485168317 0x30ac616821514dd 0x138c3e1854d0b1a 0xf141f4843909f6) (w 0x3e40ac8053077e 0xe8c5d089b68797 0x2cb467e8ab487db 0x23c454543ed87da)))))))) (q (q (q (q (q (q (q (w 0x147a230c7eb1002 0x148653784b58a92 0x149e26a884b1961 0x209c2ef8c031652) (w 0x20bc2ff83c516ce 0x14a467e8ccc8a53 0x11a436788a90902 0x1c5a2dac44d07da)) (q (w 0x2a2c172820311e2 0x120429485e30552 0x39423586cf1152 0x11842da80b101aa) (w 0x118653a80f9089a 0x25fc48489ab1755 0x20043d884e317ea 0x17f64d587c08b6b))) (q (q (w 0xf1453784b51115 0x12d61d18ab503c6 0xf140f185210c6d 0x12d40ab844d0bfa) (w 0x120405883a30b6a 0x2404454846b08d2 0x44c2f6872b0e52 0x29d407c8461059e)) (q (w 0x4440c5863b089a 0x26ac4ef44618002 0x17b43958901089a 0x1186088863b08c2) (w 0x3e43968c3f112d 0x200453a85e30bfe 0x80c38b45218fd6 0x1c4438084808b6b)))) (q (q (q (w 0x222c54883c50bfb 0x194c5cb81f3040a 0x149a311c145105e 0x2094450894309be) (w 0x12045b38b8d0dba 0x17fc22683ed0a52 0x1134311852119fa 0x29d407c852106fa)) (q (w 0x62c00081110c76 0x20bc2da8b9687db 0x1c8c02f81ac8a4f 0x237c54a82c312fe) (w 0xfb406a80e50a4e 0x18ec2908a7501f2 0x6b600081110316 0x1ec41f6c4e3197d))) (q (q (w 0x12d41e545219002 0x13044fb43cb8a42 0x38423687ad0812 0x73422683cb0162) (w 0x323423643cb828a 0x55c3c787c10752 0x17fc498844d171a 0x325a25ac145039a)) (q (w 0x7341f6878f0982 0x11b42ff8931028a 0x12041e584b50162 0x240445088a90d7e) (w 0x1cc4089810f022a 0x17b453a872b0e52 0x62c31d844d035a 0x6b623080010222))))) (q (q (q (q (w 0x11341e08c97195d 0x17f454843cb8982 0xb940f98811117a 0xa3c4ef8c091412) (w 0x200c2f1830b0afa 0x3e440c87e9089a 0x44431d81ad14ea 0xfac3ca44b58002)) (q (w 0x22a45fa84810796 0x1cac39484e31202 0x43c08a85ed0f66 0x29d407c84b50226) (w 0x18ec23081ad1032 0x4440c58145039a 0x1a42088c001089a 0x185425f87210a1a))) (q (q (w 0x2a7c235846d0902 0xae20c5c9130576 0x1e320d6c30f03aa 0x32c339446199ea) (w 0xa2c1c644b5818e 0x185428687208a43 0x24aa15ec7df057a 0x41407c890315e2)) (q (w 0x1f7c15e86908a4f 0x149c34542bd872a 0x12fc33982bd053a 0x1ca43998655153e) (w 0x1cac480846d08d6 0x11340008a750bda 0xaf60888029096a 0x138c3db8cdd0f1d)))) (q (q (q (w 0x11f4339810510a6 0xe5407f83ca8a4f 0x3fe226846b0076 0x12d407f84610ef1) (w 0x1cac48082bd0a4e 0x29d42f584650bda 0x3fe08880290002 0x3fc15ecb5d0901)) (q (w 0x28207fc001089a 0xf2c23540a18646 0x2fd4050876d12ee 0x2fcc24084e3036a) (w 0x1aa448088a90ede 0x1ca407c8113021e 0x1de453a87330e56 0x5ac2f68c430096))) (q (q (w 0x422680ff059e 0x28601481110566 0x137c26a857b1869 0x23341b986d11266) (w 0x31c195878d0bc6 0x444050863b0566 0x814295878481ff 0x2e1c174858903e6)) (q (w 0x16ec14e85e30da2 0xbd415d439586e6 0x1ddc3c683950f1a 0x1ccc32a80f90052) (w 0x29d4394863b12b6 0x2842f680ff0002 0x17ac12843958222 0x222a128ca7508ca)))))) (q (q (q (q (q (w 0xf141e5cab51862 0x1186226846d077e 0xea43e18c3118bd 0xa42308569078a) (w 0x22a4240863b077e 0x2404226846d0e52 0x29d408285ed0e56 0x28407f839504a2)) (q (w 0x18ec05040298002 0x9465fa83ea81ff 0x138c07c80ff0f1a 0x195414f8c590eda) (w 0x44c3b785ed0e66 0x5ac08880a114ea 0x1e92014c0010052 0x321c618883b132e))) (q (q (w 0xf1c3238c7f1356 0x11341df83c50782 0x2a02050c145039a 0x28415e40ff9346) (w 0x4226868b0d42 0x44406580cd0176 0x92c11c40a18052 0x6d419181710716)) (q (w 0x1e4c271836b17ea 0x1b0a0b8c7ed0f62 0x26ac64b82270bf2 0x12041e08c7f08d2) (w 0x1cac39486471152 0x28414f85ed1886 0x5140e68001089a 0xa408880cd0176)))) (q (q (q (w 0x22fc39e40a199a6 0x30f418541b5823a 0x2bec0da8227919a 0x1e6425684df09aa) (w 0x1a2c64f8b8f0ad2 0x2b941f541b586da 0x210c41d84e30497 0xf143308cdd0f6e)) (q (w 0x44c45481710902 0x17b453a872901f2 0x2c406580a1036a 0xa40888001089a) (w 0x2403d80328143 0x137c26a806301be 0x10f438a83a303ca 0x2e6423687991462))) (q (q (w 0x49c44d86dd1202 0x1a8422680f9023a 0xe8c67640338d16 0x1ee226846d1462) (w 0xf1441d89e71995 0x1b3c4548481077e 0x1a842268cdd00f6 0xd94290407b8d16)) (q (w 0x5c403d879882e3 0x1a2c35080330616 0xcc6698a9e8067 0xa40888001089a) (w 0x22a40c540338142 0x1cac39486551202 0xcc14f85ed0e66 0x7340888001089a))))) (q (q (q (q (w 0xce0508029028a 0xb7a03dc1b31461 0x20ec4f3818b987e 0x1b3c4548481078a) (w 0x63c31041b380f6 0x1ec51886d11266 0x240417988430bfe 0x178c226889b0dba)) (q (w 0x6ca03dc36d0cbe 0x8bc0b888430bfe 0x197c03d80f90616 0x22ca03dc44d06da) (w 0x11b400f824105e2 0x240448982bb08d6 0x1cac394810f0caa 0x17b46218a750e66))) (q (q (w 0x284019807b053e 0x7340888001089a 0x2002019c029028a 0x262a03dc7eb0882) (w 0x141c46f85390402 0x30fa050c5df0a92 0x209c2ef8a170a0a 0xefc41785ff078a)) (q (w 0x63e61e88cc82e3 0xf14158884d0f49 0x18c666818f0022 0x5c4617830b02b2) (w 0x1ca44ad80f900f6 0x32c058863b0bda 0x5c6271825080f7 0x63e40087b10f26)))) (q (q (q (w 0x15342c6828f0b55 0xf14660888a8367 0xb3c1df8aaf09c6 0x67c17e8a16836b) (w 0x26220cfc98b0472 0x7ee0fd8693069e 0x9744c58b07033d 0x2843e081ad03f6)) (q (w 0xf1414f81710f86 0x1ccc32a86a9036a 0x1914343864d077e 0x5140e6803b019a) (w 0x3e431d818f0176 0x120403d81130162 0x11342f687291152 0x32c000803314ea))) (q (q (w 0x45a0cfc0290222 0x1e3c2ff84e3078a 0x1ec089819f0f5a 0x22a4240863b0196) (w 0x29d422685ed0e52 0x44401480330002 0x45e0068ba280f7 0x20044ad80f90881)) (q (w 0x29d42f687290c76 0x67e3f580330002 0x20ba0d6c00d1961 0xbd45aa41b58796) (w 0x28441341fb839a 0x1b7c61f40a1936e 0x9462ff85e305c6 0xa7412880a10f2d))))))) (q (q (q (q (q (q (w 0x43432681d10e42 0xebc25881b503f6 0xf141e083a90756 0xefc07c8145039a) (w 0x11b423584090076 0xa8c64b40a1889a 0x67c0508c590982 0x1ccc32a8145039a)) (q (w 0x1ca445484810c76 0x11ac014800114ea 0x2404226807b08da 0x44401985ed0e56) (w 0x7c18788b28143 0x43c48982bb05e2 0x11ac23680a1053e 0x120401d863b00f6))) (q (q (w 0x1ca432a89011152 0x17b453a87330e56 0xa40a281cd0066 0x6000844d0222) (w 0x1fc2014c35b0471 0xce42685d10a9a 0xee67b8a891539 0x8e203dc2a91099)) (q (w 0x147a050c98b14c6 0xeac1f2410d83a6 0x42623281088223 0x252202ac05519ed) (w 0x7619d897f003a 0x67e02f812102b1 0xd720b7c11b02dd 0x6d61c4838f0516)))) (q (q (q (w 0xcd4192890f0281 0xd8401441b5836a 0x88c2a981f08053 0xeac62e41d18436) (w 0x81c2a4822083f7 0x2404281826e84a3 0x10fc27d426f9142 0x3343238c7e8517)) (q (w 0xaf623684690176 0x2e342a985751561 0x76e12081da85e3 0x7cc102852b1109) (w 0x2242179c5610abe 0x332441e863b0cca 0x204c3fd84cb1052 0xbcc528430f8002))) (q (q (w 0x1b0c454895b118a 0x15842b1872b0e52 0x18ec478889086c3 0xb8441e86d106db) (w 0xe5615485e314c2 0x2a4c545836d1079 0x1c44380889b01f2 0x20a4187839505e6)) (q (w 0xc3e00088130ff6 0x1fec31d832d1079 0x22121b6c0011026 0x1ca4601895b1236) (w 0x15842af85ed072b 0x41b688910bfe 0x1f121e5c4cb0783 0x224453a811302ae))))) (q (q (q (q (w 0x204c18783cb06da 0x2d9c42541578002 0x1bd41b688910782 0x204c0ab80e501aa) (w 0xc3c1e5816b0f0e 0x334452341578002 0x2ecc394416b99ee 0xe52187c29f0bda)) (q (w 0x18ec2f688910bfe 0xdb600085610abe 0x1c344808a9f1901 0x32744488a6105e6) (w 0x17341878829107a 0x132c1b6883d194a 0x55c18788290ff6 0xd82179c001089a))) (q (q (w 0x17b42f1872b1a0e 0x20a43fd85610ac6 0x42268157061e 0x23d4548400185e6) (w 0x1aec1f24157944e 0x1eac060878a85e7 0x7f44e18b08861f 0xaa42f1841305c2)) (q (w 0xdb651b853886c3 0x2a2a1cac5551299 0x288440843c18f3a 0xebe20483ae8797) (w 0xf02204c9c30849 0x216a1e0c1dd03c2 0x39406a879d0a2e 0x10f66348222884b)))) (q (q (q (w 0x2762212c2a90849 0x48442d444183be 0x164429b44618236 0x1af402983e48963) (w 0x74c0f986e10436 0xf1439d8157144e 0xa0c4d8854d1112 0x142c000844d0b2a)) (q (w 0xa0c4d844b58752 0x268c52f44c18b2a 0x31406745058472 0x1f4435188a908da) (w 0x2d0433486671202 0xea4226805b1186 0x13fa067c1bf0216 0x276c45c45178892))) (q (q (w 0x149e226846d0a43 0x2f3a294c9a11345 0x714290452b9776 0x1134187878b1436) (w 0x25fc49d45218f56 0x138426b80890ebe 0x2265fe844913fe 0x222439d855b02ad)) (q (w 0x55e141844d08ee 0x164462885b30b5d 0x74c10c873b1112 0x216c15680d50592) (w 0xa0c0ab806300be 0x11de23e897f0652 0x216a2a4c4e10515 0x35407282c31616)))))) (q (q (q (q (q (w 0x5ec04742c382b2 0x1d7c10c86ac811f 0xab406a808f0592 0xb0c031805f10b6) (w 0x23e44a897f0506 0x18a4300857b0ebd 0x22542a4808f0c4a 0x1d7a044c8950112)) (q (w 0x238c4d5408f89d2 0xa0c679417b889a 0x2e844e1851d082a 0x78c07082cd14de) (w 0x241c3e442c38aa6 0x9b44448a7f06a6 0x8740f989bd04e2 0x270c19383390506))) (q (q (w 0x1586022885a8ab7 0x107406c8225043a 0x156c60282cd1132 0xf6a2adc1e30aa6) (w 0x240433685638e02 0x22222d9c6a50d4e 0x22a41288485078a 0x29a442d86cf00be)) (q (w 0x1194161883301ca 0x1f3430581e3089a 0x564031885a84a3 0x154c28e45b5833e) (w 0x160c11c45f98aea 0x29b44ec82388bfb 0x894132897f180a 0x155c4a646158442)))) (q (q (q (w 0x18c02f87168c47 0x3844e182cc8c6f 0x335c00a8a408c9f 0x1b5c4ce83e51356) (w 0x1bfc38388a90d7e 0x1cec28a810f022a 0x113428183c51782 0x78c30a410f8752)) (q (w 0xf842c489ae822b 0xb5230ac3c512ba 0x71429346538d4a 0x1f543d1465f8182) (w 0x2bb2330c0b10182 0xbe28f851d005e 0x19962e185c70592 0xb6e1e681f705b5))) (q (q (w 0xb3415581dd0471 0xe3a339c9c3058e 0x11a2343c141049e 0x23bc3e4468b8e86) (w 0x12ac28b8769019e 0x43c5847d08ca 0x1da40e488c2819f 0x1e2c23e84ab0a2e)) (q (w 0x8a41e388aa8d23 0x1b2659d814e8d43 0xee2366c5ff1459 0x147420886e783ca) (w 0x155431085c90a36 0x1bbe5a78ab28dd3 0x421283c10591 0x4416878b0552))))) (q (q (q (q (w 0xf041158b7a8783 0xdd420486d08783 0x80c2f1840985c2 0xd8406c80eb10b6) (w 0xaa400084c70f56 0x41447f87c8884b 0x80c20446f181f2 0xd8406c80eb10b6)) (q (w 0xd8600085e30552 0x2b24204c8cf1111 0xc3c0e289e300a6 0x210437883610f56) (w 0x5142268425065a 0x55a1b0c2a90002 0x220411c80f90086 0x22d442d860314b6))) (q (q (w 0x23c44a3898f1262 0x22246478666884b 0x874029854d0292 0x179c25846f38436) (w 0x251410c88890a02 0x22041d481571782 0x7f437981d303c6 0x1134194897f083a)) (q (w 0x28c52d41578002 0x2c2456b862501ea 0x743e440f58552 0x40ab80f9020a) (w 0x1eac18781c501ea 0x51423288f1084a 0x3d200ec001112a 0xde19887d3006e)))) (q (q (q (w 0x119401b801d1081 0xd840008895028a 0x763118001105a 0x15540f186650be1) (w 0x7600e83c0806f 0x1f2207ac61716c1 0x171c2e6811316d2 0x193c164822f096a)) (q (w 0x2a420abc00101c2 0x18344ad85bf05a2 0x5ec34586cf0dae 0x55c3d584c71356) (w 0xea4281810f03a6 0x154c2a688811112 0x182c167804b089a 0x43e0a2801d0002))) (q (q (w 0x55c33981dd0981 0x55e000888101c2 0x140c30a856d0d15 0x1af4367895b0752) (w 0x86622689ab0daa 0xaac565820106f5 0x18c46018a0509c6 0xb462c685df0d3a)) (q (w 0x16a4616843916f1 0x11bc42d856d040e 0xb4405880e501aa 0x1d1410c88890b1a) (w 0x26ac36a86d70d7a 0x55c3d584c7062e 0x422688810752 0x55e1be860b059e))))))))) (q (q (q (q (q (q (q (q (w 0x28b41b8841d0449 0x17241d087c900be 0x1994017811301ca 0x1f3416182511066) (w 0x1194087815703c6 0x400e860b06fa 0x42c2ad8880821f 0x43c3c58521019e)) (q (w 0x74167804b089a 0xcb442040cf8002 0x11da067c001019e 0x2243e4410f8676) (w 0xe82044c0f90226 0x4542fc806300be 0x4560f187cd0aa6 0x237a0abcc031111))) (q (q (w 0x43e08a8881021e 0x22600088950112 0x1f8c49d8a4b0ebd 0xea432f87ab067a) (w 0x17245c642078002 0x9460f182198bf2 0x1e2c25582071102 0x225423e84650112)) (q (w 0x166437540898002 0x2240bb8840840f 0x400e80cf112a 0x12ac54d8690803b) (w 0x42c226847d08ca 0x1d7a044c0010f16 0x23a067c4d509be 0x3d436e408f89e2)))) (q (q (q (w 0xb0e0f185f881eb 0x205a00ec6230039 0x26c2168c0010c46 0xd8619183330b2a) (w 0x289a00ec01d05a1 0x3d6281817b01ea 0x10e43ab805b07cd 0x12c2168c4fb17fa)) (q (w 0x180c1bdc239137a 0x24043ed43c18b92 0x1134513873b0dba 0x1452212c5030752) (w 0x2284361846d056a 0x107421e42b59202 0xcc15788b70862 0x16d2019c205109a))) (q (q (w 0x7243b4443d82de 0x12d60dd867488ef 0x22a433686d707b5 0xf6e45286990d3e) (w 0x2222260c5c30a3d 0x14560f982051522 0x2692290ca370739 0x156e1e386a1006a)) (q (w 0x8422ccc93f18b1 0xd4c62345b584ca 0x18563548c648b7f 0x197e26184bf122d) (w 0x216a286c50d08d9 0x184c28846738562 0x140c1d4842502f6 0x113451386dd1142))))) (q (q (q (q (w 0xa3c07f852e8c27 0x8940f981fd05ba 0x22042a981e50442 0x289c370870f0c26) (w 0x11345648889078a 0x18c07c85e30002 0x1e2c44a801d0f3a 0x138c5f240ff8002)) (q (w 0x74c5e088808a5f 0x80c5b2821b0aa6 0x56405880d310b6 0x222425a87ab046e) (w 0xc2c147844d1592 0x1c2c28a44b58002 0xee2345c0010752 0x15e467685b10886))) (q (q (w 0x85c1e2868b1102 0xac442682e51112 0x14c031805f10b6 0x178c232828f096a) (w 0x429787c90616 0x44208895003a 0x3fe000878b01fe 0xff42e483d50a69)) (q (w 0x177c2a68c030b1a 0x11f428586131112 0x23ca25ac001112a 0x79403c8225051e) (w 0x18c25a88810aa6 0x427184610242 0x27c15e407981f2 0x133448087011932)))) (q (q (q (w 0x311c35286a7099e 0x113450383531196 0x1e43e4409f8626 0x225442c801d013e) (w 0x1e6000882d1082 0xaf614f8599153d 0x43c580ff00f1 0x12d61b889b280f3)) (q (w 0xea431380b10879 0x8dc1dc8ced1102 0x2c743e4844d08ca 0x10fc3af443d8002) (w 0x2c740ce84fb02e6 0x12d421e82388b33 0x43e484e317ea 0xa7c1898859013e))) (q (q (w 0x3fc41682bd0f56 0x113400e88951082 0x1e603c80010f16 0x22045138acf1111) (w 0x19a433385671152 0x145c3b481c90296 0x12ac0638313089a 0x27e232814508fa)) (q (w 0xddc31985cd0de1 0x27c08287c909c6 0x514044882d0bc6 0x1e444a8001003a) (w 0x102203cc0011082 0x44c06584c70366 0x1f2441687ab04ae 0x24945cc8cdd113e)))))) (q (q (q (q (q (w 0xa5c000838f071a 0x1e40008895003a 0x1384463875e80f3 0x1d7a044c4f909ae) (w 0x31c1ed409f89aa 0x6fc0a540ff8216 0xf6e08589e0857b 0x1f5a204c29f0fad)) (q (w 0x185221ec8d5131a 0x11b429386d906fe 0x31c22683a901fe 0x6fc1a988b089c3) (w 0x184e1b789368a4f 0x57c05880531305 0x7c2180c4a90602 0x188c03c4615804a))) (q (q (w 0x1a2e1a5878280f3 0x16cc1838a7718c9 0x19cc42645b381fe 0xd41f34237846e) (w 0xb6c01082ba806b 0x1a34363834f0612 0x24e413786c307e2 0xa7c03c860b089a)) (q (w 0x1f5a137c503003a 0x9bc32942db988a 0xd2137c01d053e 0xf1c37089a50d7a) (w 0x132424240358452 0x1c0462c846d08d6 0x1a9435389391202 0x8a614f844d05aa)))) (q (q (q (w 0xa0614682810471 0x12b20c1c1831135 0xd4c13743098996 0x26ac25783ef09a2) (w 0x1e4305801d089a 0x1134125888911c6 0x1eac265885900f2 0x18c564426f8002)) (q (w 0x22242a680330f3a 0x11b436788a9144e 0xd3e226847d0752 0x11341d482f50c4d) (w 0xea431342f5853e 0x84376826e87df 0x20b421c829f006a 0x32c3d5830909f6))) (q (q (w 0x216403c801d089a 0x1e2a010c0010996 0xd60108001069e 0x9be3d5831107dd) (w 0x8401a82f51059 0x860008079003a 0x1f2201accf51081 0xc2441681130b32)) (q (w 0x405880cb0f56 0xf8217ac0f90996 0x1b5435e84fb0872 0x11fc17a83a908da) (w 0x7422680350042 0x86265800100f2 0x60c32381d50801 0x222414f855b0e76))))) (q (q (q (q (w 0xfac125882d04ba 0x216422683a9095a 0x1e406680bb0042 0x400e80cb0f56) (w 0x942cf853a84bb 0x15343c8879d0916 0x22fc3ce4237846e 0xb6a17ac227023a)) (q (w 0x1d7c17a882d053e 0x138c26f84d50f92 0x2c406587ab04ba 0x843c58079003a) (w 0x24043ee425d8002 0x113444d86dd05b7 0x1eaa12ec02104ba 0x24043ee80cb183a))) (q (q (w 0x974420889b0dba 0x8403c801d089a 0x89c41640218002 0x3e40b887c90226) (w 0x7405880cb0f56 0x89e010800100f2 0x1b3c4ad85150315 0x89c22683a908da)) (q (w 0x3e4185822f0bfe 0x62e00080790042 0x5c212ec57d0471 0x44c3e4826f01f2) (w 0x11340c5882d053e 0x840008079003a 0x44c4164171844e 0x21040da803b0f92)))) (q (q (q (w 0x1e401080f902e2 0xde44f540218002 0x220201dc5df0b36 0x1e4010817191ca) (w 0xd4c11440218002 0x110c59f418b899a 0x862113c549171a 0x50a114c79d03ca)) (q (w 0x15d4310821903be 0x16c4301841c8287 0x154c2ba8227171a 0x11942558088844f) (w 0x840a2808988fa 0x133c1d7426f8002 0xb6c33442f5899a 0x1f2408281bf0296))) (q (q (w 0x84063844d04de 0x42216dc001003a 0x2312084c14508fa 0xc1c15d846d05ea) (w 0x237c49c89011152 0x52c4f086690cce 0x9bc3e48105037e 0x2164305844d0312)) (q (w 0x1e400e8021018e 0x110c05e426f8002 0x207c1788601087e 0xdf41598b8d0432) (w 0xb6c13780791102 0x229205ec001003a 0x60c1bf86e50caa 0xa7c0638bcd1136))))))) (q (q (q (q (q (q (w 0x1e210cc1090216 0x405e884115aa 0xb6e1a6899a84df 0xbb4116c2410459) (w 0x22944df825f0322 0x1b94354865505ae 0x2f3444d8a290306 0x20b414f810b0212)) (q (w 0x31c03c860b04de 0x405e801d0042 0x1e625484fc8043 0x1b742fb88a117d5) (w 0xea42268a27084a 0x17dc5f541098a06 0xaf20c1c8a1056a 0x188c0104191820a))) (q (q (w 0x9be4c586248483 0x16fa15ac3eb12ed 0x5e4572876f0996 0x281a0bcc2b3056a) (w 0x138c312876f060e 0x2e443c281790f52 0xea40c141798bfe 0x31c2d941838a06)) (q (w 0x237441242b58216 0xbd62e088d2857b 0xc02184c0050771 0x113408483a901f2) (w 0x1dcc1a58b83078a 0x936133824c8213 0x2f1a084c6230211 0x24ca084c1090c46)))) (q (q (q (w 0xc062ff86310866 0x1fa2185c3310fd1 0xd3e2e08a65164a 0xd3c5d7887f0fd1) (w 0x1fb408486230616 0x28c17241098c46 0x7ee1c981fa8617 0xd3e1708649176d)) (q (w 0xaec3f5829d0dbd 0x237c1838a9d114a 0x6e40a586691272 0x41461087930182) (w 0x17fc2eb8b270f62 0xdfc50c87e886ff 0x188c3f681090c46 0xdfe2be889e8213))) (q (q (w 0x2f3a1c9cbe90211 0x5321d7c14d07ba 0xd2c3c243dd8d36 0x1764084853d0a82) (w 0x237434543ef8726 0xfbe084853d07de 0x1b3c33788a9075d 0x3041d4846d0db2)) (q (w 0x209c0858c210f4a 0x17642e08109089a 0x15041f783930bba 0xad415e43af8212) (w 0xe4c1f783af0bba 0x1fa41988a64856b 0x203a15ec5c10fee 0xad415e88dd02ee))))) (q (q (q (q (w 0x42215ac393075e 0xe4c2ec883b0a82 0x237441c4109856a 0x1f9a084c2b50212) (w 0xc40f683b9066a 0x15d42a3851b0a3a 0x843ff40318a0e 0x1f220f6c1090002)) (q (w 0xdfc2d542b58226 0xaf654b858d142e 0xd608480350ffd 0x7ac1bfc7e70771) (w 0xc428e851b0662 0x2e743fb85070aea 0xdfc28d43938a7a 0x141c2fc857503ca))) (q (q (w 0x1514488839286ff 0x2fb41ea43af88ca 0x31442ba84290f06 0x2a742c885af0b56) (w 0xc9419a89bd052e 0x9d41c643ef88fa 0xa5c54e85750b56 0xe4c1d783ef10f6)) (q (w 0x7b429e84650a8a 0xfbc1bf41ed806a 0x14f42a287fb10fa 0x7b444688850002) (w 0x1ffa0f6c10908ca 0x25821d7c1091222 0x15041c6888104ea 0x1ffc010890f0a7a)))) (q (q (q (w 0x7b41d78325153a 0x21d7c109111a 0x7b41d783ef8a86 0xebe1b187c883db) (w 0x2cca1f8c1050f91 0x14fc3fc440195b2 0x26fc0ed88a4884b 0xafa219c68103b7)) (q (w 0x16545c3447f8d36 0x16ac2c88a9c895b 0x236414b837f86fe 0x14f43058ac51022) (w 0x209c2ba837e895f 0xdfe56a8297104a 0xdfa0c2c18516b1 0x12bc46f830701fe))) (q (q (w 0xe4c2a1853d03da 0x119401a80010a8a 0x42a2839302ee 0x16c201ac465006a) (w 0x1e4440f40ff8532 0x146c0f283b90822 0x20ec2ba85070bf2 0x14f42a285431072)) (q (w 0x15f40d941ed8fda 0x21040f680008367 0x7b601a84650212 0x16c21bdc5df06f5) (w 0x1514000437f8af6 0x42401a88410727 0x141c2a1883a895f 0x15d43f681e30a3a)))))) (q (q (q (q (q (w 0x429e84af1072 0x7b408480351082 0x4262f38ba4806b 0x12b20f6c2650b55) (w 0x7b219fc98b067e 0x2e42d641ed84e2 0x31f4127851c8173 0x15d42e085c314ca)) (q (w 0x91c28e42718aa2 0x9c45d7424798fa 0x15b41df89ca84e3 0x2cd411c44ad8872) (w 0x19bc0c88406895f 0xb3c30580350db2 0x11341d480c708da 0x1e2203cb8b0ee6))) (q (q (w 0xf8424084390996 0xf140c186bb0dba 0x1dcc51087f90a82 0xea420387eb09c2) (w 0x1e63f48035089a 0x1e603c82710fed 0x1ffa0c1c5471759 0x180c2fe407980f2)) (q (w 0x101e2c0862084e3 0x262c31282710c51 0x132614f8c5884e3 0x27a268c59b0e5d) (w 0x160461f86330602 0x17fc46f862118a6 0xc0625b8186813f 0x2aea25bc4e5149d)))) (q (q (q (w 0xaa462b44e18552 0x156e24c8c848a2b 0x2b722ccc5e71669 0x13bc5a14397872e) (w 0x14164e185048b67 0x149a2ecc2a919fd 0xdac18f45278206 0x17de05f8688863f)) (q (w 0xeea019c54d0065 0x10542fa851917ae 0x188425185c508e6 0x25721ddca1f0b82) (w 0x34c0b745198a82 0x5be19b836081a7 0x2a5436885831211 0x177436f8bb703de))) (q (q (w 0x7be51080790552 0x1e4a1b0c3711689 0xd44ee81c51262 0x2e443b943718bfe) (w 0x1fe43f583c506e2 0x7be03c8a2103de 0x9721b8c53d0481 0x97631286290c06)) (q (w 0x9022c1c3b90a45 0x9022fac53d0aba 0x15040bc45f990fa 0xd43ba87870482) (w 0x17f62a0824082f3 0x1b5438285f51299 0x7bc22683a90fba 0x14f42aa85f88beb))))) (q (q (q (q (w 0x7be0f785f5129a 0x15560e4805b02a1 0x17d637482830b61 0x22207fc44901fd) (w 0x7bc10c408983de 0xfac04f4219806a 0x289c440888909a2 0x178c48088a90fba)) (q (w 0x4140c886690cce 0xdf422680890f92 0xd403c80bd0a7a 0x1e2c10c882d111a) (w 0x682044c1ef102e 0x15040ab409f80fe 0x1e405e85ff09c6 0x8660f7888d006a))) (q (q (w 0x1e410c82271101 0x184c5c2421983de 0x163450b879d004a 0x15044448033040a) (w 0x20b429e88e51102 0x44c0c585be87d7 0x86405e87c907d6 0x11f440b80790112)) (q (w 0x7bc42c888d0c16 0x16444bf4089806a 0xee422187e70b52 0x141c0c1851b03d6) (w 0x14b20c5c5750a8e 0xd8450b4219969a 0x220201dc5ff0076 0xec08a88890a82)))) (q (q (q (w 0x44c08587c90f16 0x220208ac3e3105a 0x22242e185410586 0x17fc01d808f19f2) (w 0x1e2a01dcb6711e2 0x1f2408a88f7021e 0x223401a80bd0076 0xee0f780890ffe)) (q (w 0x300c444854102e1 0x1ffc05e803b0996 0x17fc01a81ef111a 0x22606087928077) (w 0x42c29585bb1349 0x2f61368c6a811f 0x10020b8c6610f05 0x171c3a441ef867a))) (q (q (w 0x1dca161c4a90be6 0x7bc16180898112 0x237403c803b0162 0x30fc13385ae80f3) (w 0x1e603c87fe83df 0x744d685410795 0xec06380791026 0x212c0078bb08587)) (q (w 0x17d21b0c4df09aa 0x142c232860b11b2 0x14f4161897704e2 0x1e40638813003a) (w 0x5e419542c38076 0x1e1c120853d1572 0x5e6161803b00f2 0x1e0c13885750be9)))))))) (q (q (q (q (q (q (w 0x1e1c120853d02f2 0x25dc03c84650586 0x5e603c822b0076 0x9c63c280c10f49) (w 0x1cec120810b0f0d 0x74c13881710a82 0x171c49882c90b46 0xd2c2f88ab90b82)) (q (w 0x119401b803b0162 0x5c603c81790a9e 0x14641d48b530e19 0x9042af888510fa) (w 0xdc2a781710a7a 0x5c603c817908ca 0x8dc01285a709f5 0x1e4401982050f3a))) (q (q (w 0x2204114814282f3 0x30bc0bc88890a82 0x164462841438a7a 0x1e442be80a1046a) (w 0x22041ea85411112 0x14f41138549033e 0xf142ff81568143 0x1f242df843d0996)) (q (w 0x50c416829f0142 0x2234010803508fa 0x2c403c80cb0f56 0x5c401d80c70f16) (w 0x1f5201ac171102e 0x28601a803b0162 0x1e40108115021d 0x2841878035111a)))) (q (q (q (w 0x1fda010c03b02e2 0x15143fb4035884a 0x1e601080010077 0x429e824712a9) (w 0x1e428385750042 0x42328b9d0316 0x1b4203cc0790042 0xdea050ca170366)) (q (w 0x1cd2087c41d0466 0x2400787bb188e 0x138c26581ad1096 0x15ec2d4411589aa) (w 0xd3405081150886 0x163460185df1652 0x429e85ff142e 0x82050c0790042))) (q (q (w 0x150c43d41158726 0x405081150287 0x15140a140a18042 0x28647280a0822b) (w 0x8e20a1c5431021 0x30aa0abc97f15ee 0x3c00483a1073a 0x2d9c26a84df1096)) (q (w 0x14f42ff858d1806 0x408a80210002 0x1e405082510042 0x11d203cc7f30043) (w 0x25a050c0db08b6 0x9341c740db850a 0x9412981f082e3 0x99c11c4025843a))))) (q (q (q (q (w 0xe841ce87f082f3 0x6ce15082ba833f 0xecc006800f0735 0xe7c23c41f1876e) (w 0x245a3800f044f 0x11644c34229801a 0x72461342378c02 0x9364b5800e848f)) (q (w 0x27b2128c33f1275 0x115424142538216 0x21e043809284cf 0x24e1cf839b08e5) (w 0x110c0068009001e 0x129427f8a4b0d82 0x1a5418c82ba84e3 0x24e461d835706aa))) (q (q (w 0xa7c25d86690cce 0x12f43af4285817e 0x24cc31a85c50b26 0x2f9a150cb670bfe) (w 0xf52161c14b0d36 0x231415d4319885e 0x19a433389391152 0x33bc2f642bb8296)) (q (w 0x16ac2ba80248657 0xa821abc54d137a 0xdcc61f823905f2 0x22a461c42a18bfe) (w 0x17b439987290d52 0xe4e1d6864486f7 0x18421d6c05b0ed1 0x5c41e5c335113e)))) (q (q (q (w 0x2dc423c41718bae 0xa9c04e867c87c7 0x44c085876e813b 0xe7c0798478854f) (w 0x7c40078009001a 0xde461f43eb8b02 0x3e462543798bfe 0xb8e17082e303e6)) (q (w 0xf9a200c47f02a1 0x18040f8442593aa 0x2e32217cb8d05e2 0x16e410c44558c02) (w 0x23c2de89a505ae 0x86620a847a811f 0xc9444f8b590719 0xc9646688df0afa))) (q (q (w 0x63c3f583530655 0x62419f8237027e 0xbe43608341094a 0x182c3f684d50cb2) (w 0x300a09fc45908fa 0x4fc01a818f89aa 0x7ba01ac57d0c3e 0x164c2ef86350ab2)) (q (w 0x4fe21f8b2909be 0x187c2bd8035022e 0x1ffc3f48325119a 0xf8a01ac8e511be) (w 0x19640bf800701ba 0xfb409f811708b2 0x1f642ff8b67119a 0x239401a88df0652)))))) (q (q (w 0x4fe54e825c806b 0x110420e88ed0471 0x154c2ba85c90c06 0x1eec37a828483df) (w 0x240078427035a 0x138c4258c3519ce 0x178c31a84cb09aa 0x237c1e5859506d2)) (q (w 0x9c45b381771772 0xda46054237827e 0x1d3c11b825d8b2e 0x4fc1be860b0c7a) (w 0x46f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1031427681043259561),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(13,12953452716),(14,6235476935654773530676),(16,16979255381),(18,71637415128336662732808358),(20,106115691372716),(22,792726454291046533),(23,8560320698774942154901),(24,76473081517828224966885544),(25,1040449173949063318),(26,1139547059462144087),(27,1121522215525195945),(29,125355600846953),(30,864777998263328798),(31,124824173590529663033212935),(37,1491011),(38,118758464233607),(42,1139516820879122591),(48,972877035583185029),(60,139102449369175),(61,1040432131384615062),(67,6494042123604541374599),(68,756690509506453525),(69,932341890560434316),(71,257522661221262924918764544022),(73,972894627299377284),(78,28412155085388391460806675),(79,61662153550823260607873156),(80,118761551274131),(86,14497276112),(87,8080475631340185878675),(89,14942159953224739758086),(92,792353564936710433623025090592),(94,127008962502831),(100,7084207323526202368121),(103,136354408792184),(104,207993875794555023565875363844),(105,999886538988003475),(109,7674714831655569309836),(118,1031443076219117701),(122,2535558723118196651330078335598614),(125,10330559504839942021139),(127,129757942718609),(132,8781695141205171814550),(134,1044961022799544357),(135,589329584920792354773838282921),(136,12101532533448654258181),(138,126459139006569),(139,119860593524904),(140,421964425521710937570674693505602948218884),(151,968373436358566035),(158,864790092891234356),(159,16980123822),(160,106114684649631),(161,1035926878462746676),(163,8449424029661579591814),(171,139100369043628),(173,14899724399),(180,703177750965524787600768081940),(181,106115154387101),(183,8560316177031829520541),(184,139104932602047),(186,13208620918393862373446),(187,139101174407337),(188,105015844151468),(189,3800484193329906098198),(192,257522057164172478927826354196),(193,129757876101284),(194,1139536612759666865),(197,1139537714687410357),(198,824258248953741447),(199,16779108571),(200,10330568530181138620436),(206,8191070527389791600788),(207,70126220757662196286144644),(214,981897982156128310),(215,9076770979996205965462),(216,6678405983748827086872),(217,1387141674538803220),(218,139101174309023),(219,6715299436706505596949),(229,12953452605),(230,548888),(231,27918278760),(232,54408155911284314405404804),(236,1315079681447600132),(237,762659319474357768217977626628),(246,129757942767783),(247,1139548709803647145),(248,1031444175731146949),(252,59485062437019034444379789088444694532),(253,32039855016569794759639046),(259,139103724880079),(263,8486326530506013008022),(268,1067471873238474900),(275,7859195762300893053060),(276,8412697199442136760468),(277,16711491737),(278,307041168638452088749129244700),(281,8781695134059420057773),(283,1139527816666488919),(284,12483674284),(288,761166618121920597),(289,881501563393400308432514744324),(291,1261043631469543441),(293,139103724880029),(294,9224371949235441213587),(296,139101979730077),(297,819741999438700567),(302,13893116079),(305,13208337187768711503919),(307,1540282755446136851),(309,139104999612590),(311,139104999555229),(312,16980287641),(320,102266461036689),(324,815248850004713617),(325,1818831),(328,3456759802610970293228846808983953707041439748),(336,9335169516063096684664),(339,711652309847171095),(346,9150296695277598728215),(347,102762089250996398223433765),(349,232759023736076107084845989908),(350,139103792062657),(352,130857722839185),(353,18135916674775919785852948),(360,99140108373473431596204057),(364,18740379517029239962648584),(365,106114683756605),(367,104465886920854),(369,609123930057148818479163097175),(371,99517413433477),(376,139103590449321),(377,1873554624288948232),(378,16846364841),(384,1004404982089474194),(385,135254829916315),(388,116561924366471),(389,9076622340864584360083),(391,9150287705672744869909),(396,122609909424262),(399,1108007567077138589),(401,106115557081245),(405,36573843357957120254713887),(406,12953493673),(415,139100905988253),(418,1135012671898681500),(421,16712007833),(423,609136019684333936175377432744),(424,13134550211474074664996),(427,626469599487903020087214702761),(428,1769687),(430,106115691282591),(432,122609238179892),(435,13208364209916567396422),(438,609136625549358419929361334407),(440,1049431629024125013),(441,2072749),(444,16980107423),(445,36573843389496062011432982),(447,1139538263033880752),(449,139104731275454),(450,16980590797),(456,80273342496835),(457,14499595743435652481030),(458,16711983273),(459,32039670540121858879045636),(460,13208413748962578186278),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,13134644787616005505101),(470,1116971880478351369),(471,9150454360303662465054),(476,116561924366468),(477,16980582613),(478,125358554259588),(480,76473819464163364680597673),(488,74357129229057803783684231),(490,117661570228358),(491,126457663250566),(492,126458200121478),(493,227807264501402406704774324244),(494,1391626030229389320),(501,5132036482521540800242596785127576),(502,16980025503),(503,66527366406229),(504,9150296695277598482455),(506,112709740839044),(508,113809252466820),(510,138554036224207),(511,120406322233476),(512,18135842811238431282331656),(513,968374537145360519),(515,139105000005837),(516,11437373174605322559519),(518,107598235323386772811522116),(521,7047480494406002516116),(526,12483698857),(529,13208337187768711651407),(530,31435023104301719850500104),(533,5608458752490387791896),(535,1139536614101991593),(537,960734561463297070718536327172),(542,26297272838398426908868639),(554,16980418779),(560,9150301217023463555192),(561,108211478896886720403791879),(563,100617461874836),(567,63140865368410444705342629295335899156),(571,9150233644881338966041),(581,14966907031),(583,118210789040281),(584,116561924366501),(586,11363464594523139842073),(589,136904768676053),(592,16711868569),(595,138003005079700),(598,71636566447463096424087620),(599,74357498236005666696650924),(600,9076843046387410395302),(602,999901932285042838),(603,120410953269398),(605,10330568523584068886553),(608,1112516666678870180),(612,11363577191111229612061),(624,959367338091946117),(627,1126020317795573917),(635,139102919516314),(642,815247201609703581),(644,15436906723),(646,102762421355449467036540948),(650,1031424932129742981),(651,1769617),(652,1612349146651205719),(656,9076694401208206639236),(659,3136239256746529644569),(660,1130534363924660398),(663,12282224793),(664,139101979811997),(669,1071984270166769830),(676,1695903),(677,131405666902150),(682,1261043631469527057),(685,14430150789),(686,1603340298196131908),(688,9150337241971252297848),(689,1062255322732092060519150829588),(690,13134550210373489418276),(691,15385039467769401614361),(692,16980041887),(693,36573843357958767911313428),(697,1639370194458083372),(705,71335183677954199131553924),(707,1135037413527748780),(709,201218077605934),(716,1044962122311065775),(729,139102650802335),(730,1035927981732978822),(735,28412966877254317213392927),(748,9335052405979573805214),(759,9298230997419579539660),(763,36573843357952170841579545),(765,15237573608719084118071),(766,6235476935105957257301),(772,9076816018191838306482),(778,574473093641755076055350427813),(785,2039977),(789,8296352310013454361379438493581316),(794,15973728446),(795,9297920205609078169724),(796,864774699728445464),(800,1751936540138848260),(801,2810165),(803,1787965337157812228),(805,1751958533056086060),(806,1823994134176776196),(807,815247201072816281),(808,113945243463828613737652292),(810,3547445),(811,14352044320389790793794),(812,14698561690),(814,14499618272979467206722),(815,2535563671855448907461402672087084),(817,13208337187768711176199),(818,9113736533434378395812),(822,3514649),(823,3547417),(826,309516142871316449359024087069),(827,3547421),(828,3383583),(829,2048756128993477166661839752503318),(831,3547423),(833,3252517),(835,106114684592287),(839,1783483730447679532),(841,1819512527466643500),(846,1130509071734243476),(849,3383607),(852,3547447),(853,684615316571127832),(854,139103791849648),(855,972870438513442949),(858,3547457),(859,3187055),(862,3481929),(863,3514697),(866,14610298737421724516418),(868,31435023095294520595759112),(869,3219821),(870,139104731250847),(872,12819292332),(873,9298023808193663434908),(875,3514709),(877,1108016912255041711),(881,14020088505352483135548),(883,8449563661043385049253),(887,135254829793439),(892,92368775725188),(893,1026900988382969956),(894,954843394345042004),(896,3514711),(897,3121509),(898,3481957),(906,864771401797632064),(907,1134987379439861884),(908,215511728767022),(909,963850593599782998),(911,118757524684933),(913,819735405523927094),(914,1035908187637710950),(915,684627416702812184),(922,810728206269186100),(923,657604719426961424),(924,1139540462594072772),(927,3416445),(928,1134992872366907445),(942,544994935452770340),(943,1117012568181407864),(947,36573843348953219870400537),(957,122058073063596),(958,887309742174822532),(973,9076798003793396162695),(974,9150409303414520447096),(983,2040037),(988,16711876777),(989,711649014467035166),(995,1302673),(999,118761551470739),(1000,15385147564608570695757),(1003,11437373174605322534943),(1004,139102516584605),(1006,1531279404348096532),(1007,4464580473187864035348),(1010,9224480048822248685746),(1022,1531279404482338836),(1028,1477295583722520584),(1038,7674768869354344947848),(1045,130856783372447),(1055,15503646879),(1059,130857454837965),(1062,1040432131183288470),(1063,1540287703248216083),(1064,923334691171475592),(1065,1117014767741599896),(1066,106115154485405),(1067,100617260728470),(1069,1116972980930379896),(1082,93091900287288364071419924),(1097,12544240880419607060505),(1099,1107989974220185750),(1100,846776247090651269),(1102,779213455781740692),(1103,12953575596),(1104,3416421),(1105,28412966809682178847457288),(1106,11363577188362450542617),(1107,972895731106570438),(1108,3383639),(1110,19647073881740212246355976),(1111,1265545583842967574),(1112,25691961310803128658108438),(1115,1071984270166614182),(1117,15973728467),(1118,1035926876180766772),(1119,65894021045722573658275973),(1120,1265559329550417942),(1123,1769677),(1124,1396149973036736534),(1125,11437373172956055117855),(1126,2072812),(1127,3800443658184345960468),(1128,609136020754357694537386868870),(1131,11363568183911840456729),(1133,1067469668241670228),(1135,2072764),(1138,2072805),(1139,119308287156308),(1140,16980123829),(1141,1544781406935744532),(1144,16980025517),(1145,127008492585119),(1149,100616455315606),(1151,100617260621974),(1152,3416405),(1154,13909259409475521249300),(1155,15973466271),(1158,689132662241525788),(1160,12953551017),(1161,1387138925356941332),(1162,16980418748),(1164,2040023),(1165,13208364209916567371863),(1166,16711876791),(1167,106115624304809),(1170,12953452703),(1171,3088693),(1172,26297272838392929216364569),(1175,127557309161648),(1177,139104731513022),(1179,105015844151461),(1180,3416373),(1182,1265544484197122068),(1183,2793781),(1184,25692699239112873404039188),(1189,1031423832416747653),(1190,2040040),(1191,959366238378950809),(1192,16980082797),(1195,11437260579116945760281),(1196,972895730300870806),(1197,3383655),(1202,15384967400829514850324),(1203,2040024),(1204,1071984268623323333),(1205,1126021967331434643),(1206,12953567401),(1207,2287643992258964013076),(1208,968374537145335958),(1209,139101174366365),(1210,1026940575633997924),(1211,810733705034899477),(1212,1387154318989631508),(1213,139104731644126),(1215,139100905971886),(1216,100617461989524),(1220,1396149973036736550),(1225,9335160511064878760114),(1226,14430150852),(1227,12953510045),(1228,1026926273861558336),(1231,869299743658180662),(1232,130857454665901),(1233,16845750444),(1234,26297162157928486757777430),(1235,28412966809694825110355993),(1236,106114684543133),(1237,1531279404817883218),(1240,9298230997419579277484),(1243,1026920776303419446),(1244,103366375415972),(1247,11363577185613537116185),(1248,106115557138606),(1249,103915996954781),(1251,120410617405597),(1252,1261083214357930004),(1254,1108005919353659590),(1255,756695457309204614),(1256,99517749108884),(1257,11363577184513824161817),(1259,92368640614409),(1265,227806659927586938473215590408),(1266,954862087519248519),(1268,11437373174605322436639),(1271,1477288985042141192),(1272,99139776467212283572437000),(1273,8560320698775009263749),(1274,1540278906014556182),(1276,9224480046622218576019),(1277,1108016365116547231),(1278,1121500773102297223),(1280,1044961020786090148),(1281,7084252354570109820981),(1283,26296534923593984560586772),(1284,129757875667113),(1285,130857454641328),(1286,113260906135695),(1287,124825649627337670324174870),(1290,12544348967910376710169),(1291,16980435134),(1292,139101174407336),(1294,227806659411078104409348145160),(1295,16712122581),(1296,2040039),(1297,9150553435095270719608),(1298,9298203975272059502796),(1299,1540287703248683030),(1300,3468402264857574031380),(1301,137454927274174),(1302,137455463809183),(1305,1040432131183132807),(1306,2941269),(1310,100617461948569),(1311,96766755192968),(1313,972877037260972165),(1314,1581237),(1316,12953551007),(1317,1769679),(1318,14497276111),(1322,106115624198311),(1324,972895729159970963),(1325,9335183005420965167254),(1326,106115490046097),(1328,106115154460838),(1331,118207768871048),(1333,20871848040),(1334,124807187701924),(1335,124806717800596),(1336,139102718107836),(1337,986407080079966358),(1340,12953510069),(1341,16712122521),(1342,12953493677),(1345,74357498236005667501957255),(1347,1040435979809628310),(1349,100617462055062),(1350,96766755176584),(1351,117108257128581),(1352,1612345298226176038),(1355,15503728817),(1356,138004749852849),(1357,1769567),(1358,139101174472878),(1359,12544348966810663952413),(1360,1135011022027219100),(1362,9076870068535266418886),(1363,7969952822021810364549),(1364,1540287703718486098),(1365,135254829940908),(1367,9297978755151536250903),(1369,1108007565802176671),(1370,1135032458745126981),(1371,12544240884268098887705),(1372,16712007863),(1374,824258248953725061),(1375,1026920778719633462),(1376,1026937271394050132),(1377,959382732328190084),(1378,1026919679208005684),(1379,1135032458745421929),(1382,1040457420756091049),(1384,122058744193205),(1385,14429986975),(1387,103366241173637),(1389,9076667379610442629270),(1391,1540287703718486038),(1392,1265562078530797588),(1393,27808430103891370167140360),(1395,1139531116677685405),(1397,1396149973036507155),(1399,139103120842942),(1400,106115690315806),(1401,846844681832268996679970267158),(1402,227806659189820762165157765140),(1405,981897982156210240),(1406,106115489988767),(1408,8412674679794597789828),(1409,11437260579116744433689),(1410,609136020754362200886062203014),(1411,16980082861),(1412,103366375415956),(1414,981902380337037398),(1416,118211594469526),(1417,13208337187768711766095),(1418,1697874653382606856),(1419,4464580457792821968904),(1420,127558852673712),(1421,13134568226422474448964),(1422,1818829),(1423,15503966398),(1424,16980590701),(1425,118211795894468),(1427,137455463833759),(1428,16980558031),(1429,124808865546388),(1431,1108007567077392572),(1435,10330469432297236119560),(1436,135254829965484),(1438,12101532542244747280389),(1440,10330568530181138620424),(1443,1026940575633998021),(1444,9261373541367982907558),(1445,9076870068535266361542),(1448,9076797987298372477085),(1451,118209782390943),(1452,12953534641),(1453,127008492732591),(1454,23019331688),(1455,9076798001593969074199),(1457,564557484106178380711255556244),(1459,2072781),(1461,959366238379032733),(1462,12544348966810663755801),(1463,11437274089915626545177),(1464,130307430326404),(1465,4706088535477877643381044008779910),(1466,11437445232199360462895),(1467,11437445226701466550279),(1470,9076798003793396162710),(1472,9150292209824074612856),(1476,100617462005910),(1478,16980590821),(1479,16980123831),(1480,2039961),(1482,756690505009897493),(1484,12953510057),(1486,126455112474729),(1487,118757524668551),(1491,1044961022799421613),(1492,2150158272886700134584118252052486),(1495,16712122597),(1498,1612380482732597335),(1499,74357424264358147099312296),(1500,16980123805),(1502,118761551708229),(1503,139104932970718),(1505,3800484189481279455252),(1508,1031423832416821381),(1511,12617964804669589348377),(1513,3088695),(1514,1107986124788383891),(1516,27808430103891370167156756),(1517,16711983287),(1518,15504023750),(1520,139104127328388),(1521,201218077605927),(1523,1387141674270367764),(1527,1535760461839351828),(1528,14899601567),(1529,93698872323617310477033496),(1530,122057536037014),(1531,14899929241),(1532,981901280825409620),(1534,1818769),(1535,923324245609709713),(1537,16779108574),(1538,1031427681311695017),(1539,9076798002144061571207),(1542,1695934),(1543,16712007895),(1544,15385134050509878386741),(1545,1139538264443338916),(1546,70126147164364328817426564),(1547,11363577188362316300317),(1548,954848886466486293),(1549,139104060186781),(1552,139104999710877),(1553,16711983320),(1554,1040435979809603750),(1556,972895727280783495),(1557,1071984270166999238),(1558,127558852591782),(1559,824251650810216583),(1560,1040457421293019305),(1561,14430109849),(1562,981897982155882520),(1563,1135026966690889852),(1567,139104999694510),(1568,120411020517574),(1572,4464580457792821968916),(1575,16711606441),(1578,13134550210374361849892),(1580,11363577191111095369757),(1581,8560104494653659848837),(1584,16980304062),(1585,2039913),(1586,11437373172956055117849),(1587,9334903781686459678748),(1589,15504023718),(1590,10330307299411780313096),(1591,118757524660360),(1592,10330316306611035054088),(1593,10330316306611169271816),(1594,1878051627853299780),(1595,137455665529022),(1596,11400326545377130127382),(1597,116561924366485),(1598,71335183677961894102401192),(1601,13909236883231651323929),(1604,1107989974220185766),(1605,16778715295),(1607,1860043276791988246),(1608,15384967400829514850329),(1609,11437841561061196996633),(1610,28317776302989068642130713966038496449290116964356),(1617,16779108542),(1618,137453853221047),(1620,129757876101316),(1621,6678424000340991131676),(1625,1139538264443093156),(1627,122058004938768),(1628,756690507694350397),(1629,1035947774888738918),(1630,1139548159577858207),(1637,127006881947814),(1639,14899667116),(1645,12819202207),(1646,12953395357),(1650,130307497402559),(1651,981897982156111924),(1652,125909249401001),(1654,125907236135081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2142c0bf17cd 0x135431a4237846e 0x2d9c2ca83690ebe 0x167427d4325827e) (w 0x4fc12e83248797 0x1f5c5f8876e84bb 0x1ccc17c86a90472 0x17b422c84d50cb2)) (q (w 0x237c1b98545186a 0x9c43bc878316ce 0x9c43ba4325853e 0x110c27a4325864a) (w 0x30d426a893287c7 0x2d9c1b985e30da2 0xc9619282710eee 0x1ccc31a86a91925))) (q (q (w 0x45411c85ed0b2a 0x135432c8c0305f2 0x15143ef441588b2 0x105411489750162) (w 0xb4220ac307053e 0x1cc460186bf117a 0x2b1467385ed09aa 0x2d9c46f8373082a)) (q (w 0x16c5a042d18bfe 0x1ed46338cb70cde 0x2fc40c4833f0e66 0x45411c83410bda) (w 0x135432c8c0305f2 0xdcc46f85ff08b2 0x3c19f80f286e7 0xdcc0d680090452)))) (q (q (q (w 0xc940a28b6711be 0x2c020d6c32505a2 0x19640bf800701ba 0x15ac39342d188b2) (w 0x3a42a280b10f76 0x24114800d001e 0xfb41688afb12ea 0x55c11a87d916ce)) (q (w 0xa2a0abc1ad11e2 0x55e0ab81ad89be 0x9601285a509f5 0x9b401287d905a1) (w 0xa0c2ca8bf10c6a 0x135432c82a105f2 0x233446f875f08b2 0x8dc01a815716ce))) (q (q (w 0x7bc2174025835a 0xd40128157971a 0xd6085808e804b 0x320c507834d02b5) (w 0x1ce2047c10b0e52 0xe7a0adc1f107d6 0x3b42e58407001a 0x7c40ad84730142)) (q (w 0x961dd80248143 0x153415e407980f2 0x44c1bd40ed90ca 0x2aaa0adc34d0f7a) (w 0x95c5fc86d109aa 0x17fc31286210af6 0x81a0f7c5e31652 0xe4c1f0420789be))))) (q (q (q (q (w 0x162c589842304ce 0x1464548846304c2 0x1afc07683c50a06 0x1ca439888a912b6) (w 0x1d343a585ed0d6e 0x2114305837d0c7a 0x3b62a28021004a 0x8a627183790c69)) (q (w 0x44c3eb85bd144d 0x14642c482290f7a 0x56a11bc0250042 0x300c50b82290996) (w 0x256c11b88650b1a 0x1ccc39486a91152 0x17fc07688350bda 0x3b62a280250042))) (q (q (w 0x20820adc1b50f79 0x9401080ed03de 0x94431886b00f2 0xefc57940798042) (w 0x199c29d86a31152 0x42c16c814f03e6 0x6d62ca8c3e81db 0x2fe426a8bbf1266)) (q (w 0x175c59486210af6 0x288443241ef8bfe 0x8401281ee8453 0x62c018402580f2) (w 0x22a426584868063 0x1e60858729011e 0x2a72012c8e50049 0xcc463e408f850e)))) (q (q (q (w 0x2e3448a85c9066a 0x1464442418b8aea 0x98438c41ef8abe 0x7bc28c8a910cba) (w 0x8de1e2807883df 0xe7a130c5451071 0x11644e342678012 0x1e645e80788543)) (q (w 0x7e215ec0591679 0x53a0fcc3c5109e 0xf52168c1050372 0xb6629a853700a2) (w 0xc9610285e71911 0x7e20b8c1710705 0x8e20fcc8a912b6 0x181c2cc85350466))) (q (q (w 0x2a5c51585c90c0a 0x252a198c3650b1a 0x1264246437381e2 0x2c542f6437988ae) (w 0xe0e1d4855c86f7 0x11aa1c9c58f1549 0x103c03743eb92f2 0xfb6205857280df)) (q (w 0x108c21085b90901 0x14d4028820c880f 0xc845ac420d8a6e 0xc8653e8a490282) (w 0x102e33686d70ac5 0x103e0658bef153d 0x312220ac26d14a9 0x8ac3fa44278206)))))) (q (q (q (q (q (w 0x94430442f90ee 0x53c5af83e68883 0x1ccc398866f0d7e 0x214c02d85ed08c7) (w 0x1d840de85eb0872 0x11fe25c84fb0efe 0x11fe23f84f70881 0x2ff423f85e10881)) (q (w 0x2b9c220447f8f7a 0x2e34560447f88fe 0xffa23fc60108fe 0xedc3b18281010e) (w 0x21bc029805b0fea 0x228435f8b1b07d2 0x150c2f6872b0e62 0x10e41d1824b10e2))) (q (q (w 0x6642b684fb08f2 0x12f413782f9032e 0x12643c086250c42 0x25ac23f802508b2) (w 0x2dc2043c4f90c02 0x2940cbc479171a 0xbe4310817f000e 0x2e3443741998c4a)) (q (w 0x1543fa424b8a8a 0x92c3ef829f1046 0xbe412b83410332 0x189431084bd060e) (w 0x1e044068459017e 0x21c30088610f42 0x180465e4055804a 0x1c06e81968333)))) (q (q (q (w 0x116425e819902fe 0x1884194802510c2 0x21c30080550c4a 0x21e0da897a80ab) (w 0x2c9a0cbc5e115de 0x65c02a41998bc2 0x127c22040558c02 0x15627c8055094a)) (q (w 0x65e0e481bf0ea5 0x65c3db81bd0eb5 0x92e19a8b06836b 0x3292137c3350c51) (w 0x1364145428189aa 0xbe61d48b1a8517 0x1fd21a0c4310b59 0xc45ce43b78042))) (q (q (w 0xede1db87f28063 0x10c6586802117f1 0x25ea220cbd31311 0x2e545f344798bc2) (w 0x45a23fc307066e 0x1ccc32a847f14e2 0xea23fca4b0bda 0x12843ff847f0062)) (q (w 0x1fcc24f84f909a6 0x11943f48b8f0fd6 0x11fe1cd89948063 0x286401882710fe5) (w 0xf5c539800e8063 0xd5c4f280f702a6 0x5dc24f827103a2 0x25cc20a8235045e))))) (q (q (q (q (w 0xc413f838d04ea 0x54c2218c3282a7 0x32c49c8be682a7 0xa7c16a86fd0d4a) (w 0xe7c008873508ea 0x2e7c07c811f0e46 0x127c5c7815302ba 0xe3c183897302ee)) (q (w 0xc413f838d069a 0x54c01686ae82a7 0xc424f827f082a 0x54e26984f8805b) (w 0xc40168a9d1221 0xa12016c49f149a 0xc6431a4031863a 0x540a5417797ba))) (q (q (w 0xf3401a4015829e 0x9c10f41d183ee 0xd7211ac1e50a3e 0x1446354285866a) (w 0x7c4239433597ba 0xd762a683c086af 0xf060f58a6f13e5 0xf361ce839f0919)) (q (w 0x120641180211041 0x1fca241c2af16b1 0x12cc0f744b9989e 0x22a44ad83a7144e) (w 0x19a433384211142 0x1494451814f084a 0x10861e285410a06 0x60a212c0251019)))) (q (q (q (w 0x136c23c44b38aea 0x108c1e183e089a3 0x2ec06681188847 0x10a41eb40bb853e) (w 0x13de3218bce8233 0xc1c2dc89510a21 0x4944ac450b8fba 0x3143264125893e)) (q (w 0x2a641c440b7816e 0x259a295c635071a 0x129423d452d8946 0x153e2698c0688f7) (w 0x1814303810f1855 0x300c2c6854d0b92 0x15660128894821f 0x6322afc2030435))) (q (q (w 0x3a4163418d824e 0x12941d488608ac7 0x113427b88a48ae7 0x103e18e840e89ef) (w 0x2404450856508d1 0x16402b81f88acb 0xe4e1e7839283f3 0x1ee22bec5770a35)) (q (w 0x40c63c45818946 0x32422c5c0bf1226 0x165e48088a10a16 0x167625986e71951) (w 0x11ea2d1c4d316f9 0x8ac400447b81c6 0x11d40138ac28b4b 0x171623d8b9f02c2))))))) (q (q (q (q (q (q (w 0x171e2bb85530b61 0x2422e5c3f7117d 0x9d411c427784ee 0xdfe223837e8be3) (w 0x17ce21f844319cd 0x16c42d782570be1 0xf241f245f185ee 0x17e6191838a8beb)) (q (w 0xe1a18fc4ef063d 0x188c3f443878906 0x292414383228907 0x2a740c246039352) (w 0x17941c94185850e 0x7c42bb8ca8850f 0x31043cd83d68727 0x4dc2f484968c23))) (q (q (w 0x9de21a8276892f 0x10d602c80570c8d 0x184e5ee833507a9 0x206230fc143158a) (w 0x22ec45346278c76 0x2dda216c42d0852 0x13ac23c463d8cc6 0x151c14344798b26)) (q (w 0x3141cb8468850f 0x19162f08b388c87 0x17a4158813105c9 0xb0614d82c08c8f) (w 0xd62073c0e7154d 0x21c31946498932 0xbf40bc40878bfe 0x1c06f85ca8ca7)))) (q (q (q (w 0xac20b83b88b97 0x101e20f84068057 0x105e093811d0df9 0x5e617b824902f1) (w 0x22dc29d848b05d1 0x9262f3854d040a 0x7ba20fc9d70299 0x16e40c041ef8a4a)) (q (w 0x197617b8b088917 0x29c32e80ab150d 0x2c240518a86814f 0x29c2ea82fb05fe) (w 0x29e15485070bce 0x141c1048ba70471 0xaa418540ab814e 0xb2a185c5e70156))) (q (q (w 0x19760f4851d04ae 0xc2c32e86db0471 0x179c05380ab0a6e 0x252a053c2a90a0e) (w 0x1972055c1eb005e 0xaa428381e9005e 0x179c105836c8617 0x1be21b6c2a90a0e)) (q (w 0x2ac053836d033e 0x32055c2a90a0e 0x175422c81f10afa 0xf5402782e905fe) (w 0x2e9c11c82a90a66 0x179c05585070b32 0x27cc1cd404f8b1e 0x30c437c419f8a3e))))) (q (q (q (q (w 0x14e4105819f03d6 0x2ac28380a7009e 0x7ac0cf404f8bce 0x14dc29a820b073a) (w 0x179c05580a70a0e 0x78c0a3404f809e 0x2ae28380a7033e 0x67e2f383d31505)) (q (w 0xe6c1da858f0011 0x82c0a3851e8417 0x82418582390c12 0x179c29c8c310a6a) (w 0x67c05580a70552 0x12ba0a3c507009e 0x147c1da80090c12 0x179c185839d03d6))) (q (q (w 0x67c05580a70552 0x13c0a383cf0a0e 0x11744c9404f8a8e 0x2ae0df878e814f) (w 0x1e020a3c1271465 0x210a0cfc77f0042 0x7ae15c87411406 0x103a0f8c1f10a35)) (q (w 0x8443b4209889a 0xabc49b420b90d6 0xba605f8c6c8573 0x1fb2137c58504dd) (w 0x2f8c1b342ff821e 0xf5c249430b8732 0xdb620185e9109a 0x1ba1ccc64308e1)))) (q (q (q (w 0x3c41e0406f848a 0xa063028280848b 0x15ca1e0c45d0a9d 0x13ac21643cf893e) (w 0xcc62f1833087a7 0x17c21aec5c106b9 0x15d42ce442d82f2 0x12be1d485648927)) (q (w 0x2ea0bbc33502ed 0x31c2cb40bb839a 0x2541348090839b 0x150c44540958136) (w 0x13ae2a1882684d3 0x14ce3c680c71031 0x34004839d17b9 0x18140c74539801e))) (q (q (w 0x2be15880ae831f 0x20ea2a7c4d709f5 0x25a42f745658c76 0x15f654b8b188ae7) (w 0x17244d182650a6d 0x15144ba42658bbe 0x268421f84430a72 0x14de29e858d031e)) (q (w 0x110c1dc80270449 0x15e467681df0b62 0x14dc5ce8115051e 0xa5c2b245378a7a) (w 0x222c65d84430b8e 0x15965ce81150a73 0x163412481770075 0x5dc2a1856482ef)))))) (q (q (q (q (q (w 0x333c36884df09aa 0x429b802108fa 0xfbc29c417788ca 0x840008b9d022a) (w 0x2a5c31d82608493 0x16343098ac71362 0x11f426f84d50492 0x429b853d0042)) (q (w 0x2f44d1424988ca 0x43c60186350076 0x10fc21b40bd8b1a 0x15dc1098c1484c3) (w 0x32109c5a90b5e 0x98410984430cb2 0x12417e862f0b86 0x8e44d1800500a2))) (q (q (w 0x22ec232826d0422 0x2c40d240498c6a 0x2abc089803c80a3 0xd0c0bf805112de) (w 0x78c0a1865905fa 0x181431784c103a6 0x112400683b900fe 0x14f4010843f0886)) (q (w 0x2f42758115173a 0x227c1a688bb02ee 0x14dc124863519b6 0x1400584650002) (w 0x232c01e8aae80a3 0x7ac34c86a305aa 0x92402884fa807b 0x1fe2a18cba80a3)))) (q (q (q (w 0x16bc13982990119 0xf2046c43f086e 0xffc126829f0042 0x74c0f181e50286) (w 0x1fc2758115173a 0x194c32c403d8002 0xf428f83b9046a 0x1fc302862f0b86)) (q (w 0x1441ec8847011a 0xd3444f8cdb0092 0x14f423e86351176 0x92405e8115173a) (w 0x40bb84650a6e 0x1262a187a4807b 0x1d0431d8a070f95 0x210a028c0cb0042))) (q (q (w 0x40248051081e 0x12614f844d0042 0xbc28f802b0345 0xbdc17e86590b9e) (w 0x124602814280a3 0x4545ce853d00a2 0x164c03f817709d6 0x336c44f8249017a)) (q (w 0xf42ca823905ee 0x14600084650a6e 0x50c0248bfd013d 0xbdc02881e303ca) (w 0x2e7444f8cdb05fa 0x8e40bb84eb022a 0x92405e803d0b2a 0x12600084650a6e))))) (q (q (q (q (w 0x7941dc83cb0a35 0xf408a8b9d0a7a 0x12455585c3017a 0x412484650a6e) (w 0x167c0028b7280a3 0x130428e83b9004e 0x12455585c300a2 0x4545ce81770a7a)) (q (w 0x119429b8249017a 0x2c7401e85950002 0xa5c01d403d8492 0x14611786d28093) (w 0x1fe437802110c5 0x144a046c57f0835 0x4c4468409f847a 0x1aa05ec5e90016))) (q (q (w 0x20da003c0070016 0x5de4208835007a 0xb520bfc31d0929 0x301a0d1c2ef05da) (w 0x303a0f5c5e109b6 0xf443c42138aa2 0x129424f823590da 0xe5c21a85f4847b)) (q (w 0x113c22884230d8a 0x11344758a268493 0x42c55c882e849b 0x155c43c834b0f1a) (w 0xf7c0a642619002 0x220c01b8533049a 0x1b94337878d0a82 0x904436844d144e)))) (q (q (q (w 0x21b42d28a211116 0x98443c88011122 0x98648c88010b02 0x30da139c05b0ed5) (w 0x296411a42ed8886 0x8d611e86370f9e 0x8f6130803d1129 0xa5c5048ce51599)) (q (w 0x1814274863285df 0x39c2e98a4285fb 0x4a408f871681cf 0x200411a81608687) (w 0x3a413084a5112a 0x39406a8520846b 0x296431b434b8552 0x21b411e887902c2))) (q (q (w 0x8f443c849f046a 0x7ea1e5c23510da 0x299a0fdc44f08a2 0x39406a83430c6e) (w 0x21b411e88790796 0x7ec2354235846a 0xaa44b841fb88e2 0x8d611a88008687)) (q (w 0x96612c84190b0d 0x25c04d804104ed 0x231c1b084f88797 0xf66212862686c3) (w 0x6821efc1bd0f65 0x27d416a43ef8ca6 0x2eda207c6a31152 0x23045a044198db6)))))))) (q (q (q (q (q (q (q (w 0x2dc349441b820a 0x178c26d8086816f 0x205c31d8819084a 0xac12d44258906) (w 0x113e5cc87e8886f 0x2012243c105090d 0x2c62212c425089e 0xd82227c2970a9a)) (q (w 0x136c5fb4361894a 0x202c01e880d092b 0xd86241881706c2 0x178426d80871031) (w 0x120c09e88168983 0x13a60228210827b 0x154c0ef821d044a 0x4f4260451d851e))) (q (q (w 0x120c1ec8816827b 0x1e209ec805027a 0x200c24188170286 0xf7a03cc811084a) (w 0x181402d84630332 0x11242f9875708ba 0x178426d813d0872 0x16b42bf801a8287)) (q (w 0x63c2c685f319ce 0x6b42f68079152e 0x19244068483102e 0x187c40b401b827a) (w 0x19240d6801b0906 0x4f429b86448037 0x202c01e880d09b6 0x13ea03cc483102e)))) (q (q (q (w 0x136c03c85ed0286 0x6c405803d101a 0x1dd200dc483102e 0x2c5a00dc01b06c2) (w 0x1efa03cc05b037a 0x4f61a6836b1606 0x50e2ff83851619 0x135402a8b2105f1)) (q (w 0x22842ff81ad0286 0x150c43785ed0e56 0x18a40bc85ac8287 0x81c58684430af6) (w 0x21c450b818f0b1a 0x6a0a1c8e50286 0x113c3fa4199948a 0xd5464a42078886))) (q (q (w 0x255c5f3829f04c6 0xe2c41181d5060e 0xcb414b8b990036 0x14fc281884910e6) (w 0xf3c00f87810fea 0x1954450895b0a22 0x1ccc39587290d52 0x15fc44f85ed0eba)) (q (w 0x21bc29f85030ada 0x16b4316896c803f 0x21c400f87f5052e 0x13fc27187bf040e) (w 0x18ec41b844309f6 0x5ba00fc14310f2 0x1e8431a838b0b42 0xc614f8031027a))))) (q (q (q (q (w 0x75c30b83971355 0xd4458d842310c2 0xc43c083cf094a 0x256c35f83a70c7a) (w 0x1aa432a89011142 0x1ccc39587290e62 0xa5c00d829f0bda 0x208c27c8873065a)) (q (w 0x21e431d88370502 0x21c429f85030286 0x135427d886f031e 0x1fd400f81ad161a) (w 0xcd418c8b1e803f 0x151c106403197ba 0x4f62ef858d0a0e 0x25b41b4851d113d))) (q (q (w 0x5be16787f505de 0x5bc4118b990fe9 0x81e26a84f882df 0x18ec41b816f003d) (w 0x6a00fc14310f2 0x11042f641439382 0x15626a805482df 0x83626a84df1619)) (q (w 0x98e2838547174d 0x2bea140c49902a5 0x1a7400d42ef8726 0x39e0aa80e68633) (w 0x55643c823d10d9 0x8b2196c3ed08e1 0xb5c16a81a304be 0x8b626d8cce8347)))) (q (q (q (w 0x241212fc387069d 0xf43cf42d7818e 0xf45fc434f8f42 0x29e400d4351961a) (w 0x11402182de86c3 0xe1614d809886d3 0x7a11ac2350f19 0x944374387804a)) (q (w 0xe4e1da80088717 0x161a1dac44509fd 0x9fc10e43cf84ae 0x19540bf43d98402) (w 0xfb64e387b687bf 0x133426783c71751 0x12c2df843d140e 0x2ea1e3c29f059e))) (q (q (w 0xa7c16a82d30072 0x130c1d28c748177 0x113420483c70d4a 0xb1e163801a85a7) (w 0x20021d2c3a90fe5 0x13c431743c79972 0xf1e1e387ec884b 0x20da220c103166d)) (q (w 0x99a227c8350042 0xd4c57a4267801a 0x122e24589408907 0x13063f984f70fe9) (w 0x80413f861507b1 0xf740bf427f845e 0x6e416143d9817e 0x130e2ed89cc87bb)))))) (q (q (q (q (q (w 0x1ec410785cd1915 0x83e51080f9020a 0x265c3d881bf0fd9 0x19bc20f814b0f8e) (w 0x113410784850dca 0x107e51087f9078a 0x273c04a8075022d 0x135427984e30eaa)) (q (w 0x1dec12389fd09be 0xaa44e887ed0da2 0x6c48e88551302 0x19bc20f80b1018e) (w 0x113410784850dca 0x1dcc51087f9078a 0x132c2e682e280eb 0xd942eb863518ee))) (q (q (w 0x6c1ef8792812b 0xa7415483230e26 0x162420c85951236 0x97c3fc8503012a) (w 0x5c44008a2106ca 0xcbc00d40958bae 0x1a7c3258432841f 0x102c0fa83a50756)) (q (w 0xc3418d89a5049a 0x1304226823d018e 0xa7c3fd87f3076e 0x97e3fa83c50216) (w 0x175c51087f9143e 0x150404a429d8332 0xa743f58bdb0fee 0x2563fa8a210ff2)))) (q (q (q (w 0x175c04a8a7b0ee5 0x1a140ed40959232 0x75c0c041db8c9a 0xa6c40e41818762) (w 0x14f41988b9c853b 0xc6e56b801a85c7 0x2022197c10500f1 0x2c7c3fc84fb078a)) (q (w 0xcbc3d884e306d6 0x1fd42f687310d7e 0x1d5404a87ff0932 0x1194473877313ae) (w 0x4f41368030865f 0x2e7401d82e318d6 0x66c16887928063 0xdac12b81870f62))) (q (q (w 0x28aa01dc89f06be 0x8c013803b094e 0x14c003804100d6 0x151c12c809b012e) (w 0x63c2c6857d0582 0x112401288e70ee6 0x1ccc337832f0536 0x12643fa80310bda)) (q (w 0x1e04a87ff08ca 0x13ec3d884cb090d 0x1c3fc83c50f8e 0xcbc39484491152) (w 0x1fd43b980310bda 0x2543ff849911ce 0x81c08b400788ca 0xc646384ff087e))))) (q (q (q (q (w 0xc201dc10300f1 0x31c1bd4007800e 0xec3f58ad10036 0x191429b805b037a) (w 0x1fcc01e87f509b6 0xc600380950ffe 0xee0fa81f7016d 0x136c0188bfd0ea9)) (q (w 0x1ffc3f9803d0fea 0x1ec2018c007012a 0xf43fa803115a6 0x2543ff80070fe6) (w 0x1e6c08c8c408063 0x29342218117031e 0xc43b9849f1866 0xf43fa84db0bc2))) (q (q (w 0x2543ff80070fe6 0xe340478388800f 0x16e428689d28063 0x240439986550b76) (w 0x6a020c0c70e56 0x231c08b406b81de 0x5b40d5408f949a 0x26430e8081097e)) (q (w 0xc541c08279047e 0x14c21a803b0ce2 0x64407d85b7054a 0x10f41a9841b13d2) (w 0x1aa435a810b037e 0x1cfc372867f0cde 0x2f3c36e890116da 0x45a01dc44d078a)))) (q (q (q (w 0x153c58e80730116 0x138c5f885050512 0x1e4c224803b0f62 0x24041238b6d0eaa) (w 0x6c37286dd0cde 0x1fbc12f810b179e 0xf1404a87ed0ff6 0x1fcc2268a210ff2)) (q (w 0xa54546403b8fea 0x2acc3aa805300da 0x5440ca84e317e2 0x19bc33b87b10aaa) (w 0x285446786d9020a 0x2241e381c5098e 0xec3f580750f26 0x128c25487f30ee6))) (q (q (w 0x9440085d712ce 0x1fb451087f90fea 0x23a01dc919012a 0xe940e6406d82a6) (w 0x239413587f70036 0x17b439585ff0fe6 0x318413a858d173a 0x126424f877309a2)) (q (w 0x1b601d87ff00da 0x1e31d80070fd9 0x2004012806d0fe9 0x1e01d87ff000e) (w 0x6a01dc4ef0ddd 0x1394308406d81c2 0xab400d407587f6 0x2261e98c328103))))))) (q (q (q (q (q (q (w 0x6a045c3390035 0x77400d408f83ce 0x25e162801a812b 0x6a04cc2c90035) (w 0x225c00d40b785ce 0x3a6074801a81c3 0x6a077c2cb0035 0x226400d40fb859a)) (q (w 0x3ce15980f2822f 0x3da075c0eb0035 0x36400d40f78566 0x35606a801a81b3) (w 0x6a06ec0dd0035 0x3c400d40e581ca 0x4660f0801a81e3 0xd2209ec2a90035))) (q (q (w 0xaac00d416d8566 0x66e193801a830f 0x6a0eec3290035 0x7a400d41e183c6) (w 0x79e159834483c7 0x6a0f4c33d0035 0x26e400d425f8676 0x9d64e1801a84d7)) (q (w 0x6a144c9810035 0x28f400d429594fa 0xaa64bf801a8537 0x6a155ca8b0035) (w 0x29bc00d42ad94da 0xb161598aa08583 0x6a097c12f0035 0x16cc00d42c9957a)))) (q (q (q (w 0xb365a8801a8597 0x6a168cb6b0035 0x2d5c00d42e396c6 0xc565e4801a85cf) (w 0x6a193cc5b0035 0x18400d4329929e 0xcbe270801a80c3 0x6a198c5150035)) (q (w 0x2e2400d433994b6 0xcf62ec801a8677 0x6a1a2c2b312ed 0x1ec00d41b18362) (w 0xd26282801a80f7 0x6a001c0030035 0x32ac00d435f8826 0xe26327801a86f7))) (q (q (w 0x6a1d2c6650035 0xc9400d4037806e 0x28615980a0864b 0x6a122c2450035) (w 0x158c00d43218642 0x6360c6801a8763 0x6a1dbc4670035 0xdcc00d43c7974e)) (q (w 0x13e027801a86e7 0x6a1a1c3430035 0x8d400d434b8696 0xf4e474801a846b) (w 0x6a073c0e70035 0xacc13f401b84c6 0x11b42de89d284c7 0x21da00cc019002e))))) (q (q (q (q (w 0x8a4435427f803e 0x1d624f80748453 0xba2159c29f182d 0x104429142e980b6) (w 0x21c21efc5770b62 0xc92205c2290042 0x66c077441186be 0x5943204413830e)) (q (w 0x115c1ab441b8d02 0x12942e243578932 0x6460c88840883f 0x11ba219c4d517f9) (w 0x27a21ecb1b0e06 0x1394317409f847e 0x265211fc5e10c0a 0x119e314855b17c2))) (q (q (w 0x20e2236c0210479 0x2884420854505de 0x11be09583b685df 0x1ffa1a7c34f0f55) (w 0x11f451480f90066 0x222423684c70196 0x2a7c36788a91552 0x11b44cb87ab089a)) (q (w 0xd942958ca48067 0x20b41b080330996 0x1dc06d4033807a 0xdb43af8069088a) (w 0x168c0af81af0122 0x8c4117845f093e 0x17a442d82b115b6 0x1ffa034c1a70256)))) (q (q (q (w 0x11940c480f7185e 0x5ac3ff400b8016 0x2e034800b0f56 0x2c095849f0e3d) (w 0x1a649e814a8017 0x24649c890107d5 0xcc416800b10ed 0x1d1c371846a8017)) (q (w 0xce34f86550dae 0xc601882851491 0xc1c189862910f1 0x36e00f842e8197) (w 0x1e6207bc3971125 0x99a0b5cafb07da 0xb0a0d7c45b08b2 0x78c29142678216))) (q (q (w 0x37404c42858af2 0xd8636886308587 0x62a1b6c02510ed 0x33c27e418b85e2) (w 0x22c04780ee85e3 0x3be0f180ee811f 0x6921f5c0c70aa9 0xb5a038c07101d6)) (q (w 0x1ccc32a80c710ea 0x2ee06380ba85af 0x127426183c107ad 0xf0651083fb0bb6) (w 0xe64c480391191 0xade48082b7095d 0xf6a1ebc61b08e1 0x131c22680c1038a)))))) (q (q (q (q (q (w 0x178404343db88da 0x249c489408789b6 0x1aa40d143ed8bda 0x109c3ef87330372) (w 0xa7c08185ed07da 0x86010801e8347 0xdb20b8c5d702e1 0x12641b643fb870e)) (q (w 0x12641c38a4b0946 0x2b7c43b44279496 0xe1e0168386888b 0x1db41a2850b0565) (w 0xa2c0cf42b38752 0x1e2a22cc427070e 0x1164213819f1232 0xb4012842e88b7))) (q (q (w 0x82a22cc45908b6 0x5c60b884270516 0x56a018c0310f79 0x30620adc007084e) (w 0x15140ad81a31772 0x5c422c837d0c16 0x306a0adc42710ce 0x109c0ad860b11b6)) (q (w 0x74c259886488b7 0x1e7c0d1858b0a86 0xdf4305845b1832 0x218c433817108b2) (w 0x109c018842702b6 0x157420680f68063 0xea402081d7056e 0x3de39588a11202)))) (q (q (q (w 0x5c4018828b0041 0x12602486ac8063 0x1c09fc263027d 0xa5c35684930a7a) (w 0x32ea0adc53d000e 0x1ab40ad811508aa 0x150c29e8031052e 0x55c1c5415b800e)) (q (w 0x2840248b4682e3 0xb44ca849902a6 0x1514003815b02e2 0x1a024c53d0062) (w 0x1504310888906ba 0x1d7c4408b7104de 0x126424d81530142 0xb429e89950ab6))) (q (q (w 0x1d7c5108cba8143 0xf0409f888882b7 0xc4024854102b6 0x4fe29e82970d5a) (w 0x1a0b8cc0f1101 0x12429e8171027e 0x1ab41c983b8827f 0x18840c2818b0c02)) (q (w 0x28429e813f0aea 0xdb2050c0310092 0x12602480a118c6 0x94003862310ed) (w 0x4fe269875e8143 0x92c26d889f15dd 0xd143bf40a18142 0x18a41838be71832))))) (q (q (q (q (w 0x1ccc32a857b0a62 0x5c605080490bda 0x144202ac05517f1 0x22843e083a90082) (w 0xe0c43e41858e56 0x24542b681850346 0x22841be860b0c52 0x229418380c70e56)) (q (w 0x1242f687330caa 0x169c1c741858142 0x61426e862909f6 0x1ccc32a88a5060e) (w 0x61605080490bda 0x2e343c18c210565 0xc40c28c350c02 0x228448087330caa))) (q (q (w 0x28402485ed0e56 0xc40b880550042 0x8605083870142 0x231c19b800f01e5) (w 0x1264233828108ea 0x7c138855b08ae 0xc40508021004a 0x941dd88768043)) (q (w 0x8601083d28063 0x1b32024c11901f5 0x189202ac34d0bae 0x922050c3fb05ea) (w 0x2adc3ee8059098a 0x256c35f86d702a2 0x1c2437f87070cde 0x3041d485030a82)))) (q (q (q (w 0x155c0f6821c8183 0x31542b681d3083a 0x150428180c105f2 0x28841dd887110c2) (w 0x71443982cf0096 0xaa413f8021106e 0x9443787a10f02 0x36c05081e903ba)) (q (w 0xeec42040a1804a 0x135c58640f3889e 0x10745fe837f0a92 0xa441f582eb0ec6) (w 0x1a943348b7515d6 0x21cc167804b039a 0x149c3df85030302 0xa7c1d4848b03aa))) (q (q (w 0x1efc02a80c70a82 0x67c01288610a4e 0x2884205822b0aae 0x3cc018807f0416) (w 0x3da018c0a10042 0xea42b389bf0846 0x1cc435f86550e56 0x140c39986a90c7a)) (q (w 0x156394895b053e 0xc6012801f0061 0xd54465407f800e 0x178c1af82e08143) (w 0xc9400340f3827a 0x5c60ef800681ef 0x6162838ce9000d 0x1a0c5c553000d))))))))) (q (q (q (q (q (q (q (q (w 0xd9431c407b80f6 0xe0018006833f 0x1a0d1c205000d 0xbe2087c4db021e) (w 0x41c32041cd8a82 0xf441140fd81fa 0x136c17f41d79042 0x1fe2a8807e83bb)) (q (w 0x19b41f580ff0ec5 0xdc06588a50d3e 0xc42ba815710c2 0x8403f8837000e) (w 0xc62f5842f0f02 0xc44118c4f000d 0xde06380688063 0x1a03fc54d000d))) (q (q (w 0x89400340cb8232 0x126024800681ff 0x1a08cc095000d 0x55e0af805f80be) (w 0x1a0efc91f000d 0x174416341e183c2 0x354040809883d3 0x8ae030876883db)) (q (w 0x4a608f812910b5 0x1a124c1870609 0x804003421b8436 0x92e2e682c68403) (w 0x1a131c623000d 0x3374003426f8aae 0xa064b6800684e3 0x107a145c6030f69)))) (q (q (q (w 0xa5c2e340e381c6 0x88400342b3800e 0x2a5c21485ae8443 0x151c5ee858d0c26) (w 0x96e149825a856f 0x9d2044c49f0111 0xa4e09e82e103fa 0x1062163c32f000d)) (q (w 0x2534483853d0482 0x178c09e803d0f16 0x2eda120c3770f0e 0x14609e831b00a2) (w 0x1dfc296863b0f15 0x8d409b87810482 0x178c1bb80e10ad2 0x22c03981a48483))) (q (q (w 0x1c9c054824885d7 0xbac08b824b0472 0x3cc070829303fa 0x1db42f181b106be) (w 0xa3404a855e822f 0x80c02e82e10da2 0x7043a88007022e 0x4f4120876f0376)) (q (w 0x4ac533405d8bc6 0x1e9c00e87a1022f 0x45c3df41b18f3e 0x6ec3e287bd003a) (w 0xca41c4853d0362 0x8bc1468095044a 0x28fa00ec065027a 0x1941fc8299141a))))) (q (q (q (q (w 0x45e07282c880cb 0xaac170811d00ca 0x178c09e801d0da2 0x7602e818d0536) (w 0x19639b81c10f75 0x19408e80d5076d 0x740c6829b022e 0x216a00ec00700ba)) (q (w 0x11ec20b405d8456 0x47409380110efa 0x184073876080cb 0x196486816100ca) (w 0xf43b180610e35 0x4ac48e805d00ca 0x38202ec11d024e 0x6fc2f1878f06ee))) (q (q (w 0x1eea032c01d038a 0xd7c10180b701b2 0x38447f82e50556 0x178c09e8065000e) (w 0x9aa032c01d037e 0xb840fe8349012a 0xddc2f1813d0526 0x17f43e04095800e)) (q (w 0x1f1429683950972 0x7f407940b78f7e 0xf43de806b05a2 0x1efc00380b70f92) (w 0x2ff2035c7c3027a 0x2540cb806b09b6 0x142035c01d037e 0x1e7c1a7894d06e2)))) (q (q (q (w 0x1e843d385e306fa 0x4cc0968011058e 0x1e3c1bb8569026e 0x6fc0e2806500d6) (w 0xddc07b401d803a 0x110c0464051803a 0xc9c164406580fa 0x4f4665854d0a42)) (q (w 0x7400382050bc6 0x9d444e80fa80d7 0x1dba03ec3750da2 0x3c5ff81b50856) (w 0x166c31a84d509be 0x104403e82e304ea 0x1ac051811d0152 0x74027837d027a))) (q (q (w 0x6ec3b7406b80a2 0x2ac3b6407d838a 0x129402e408d80fa 0x28840dd81c1069e) (w 0x144035808d003a 0x1ef4252806080bb 0x1eec0e3803d0ea6 0x2341bd87c90f7e)) (q (w 0x2340a3811d00ba 0x288409e82cf00d6 0x9d202ec051003a 0x67c030c07116b6) (w 0x1e2c39386ab0ea2 0x7451081bf0382 0x1f409c813109b6 0x14402e812b011a)))))) (q (q (q (q (q (w 0xbac368806080d7 0x1dbc3dd819701d6 0x4c409c808d00d6 0x14402e812b09b6) (w 0x7600e807b003a 0x1d8c3b4803d0ec1 0x4f4201800680a3 0x1f240df878a80bb)) (q (w 0x1ae101800680c3 0x1c63d581c50f15 0x255a03dc11904d5 0x414578407d94d6) (w 0x8f43cb84c7119e 0xe544db408d818e 0xa2c082824d000e 0x31c5108827011a))) (q (q (w 0x1ddc41184811042 0x236254849d0946 0x25655f82b709d5 0x694052830117f9) (w 0x1d6419980730342 0x4142fb80790f2e 0x208c4cf8231034e 0x75c2528777012a)) (q (w 0x81a046c08d105a 0x87c00340a3894a 0x2a60128716814b 0x2a6054847f0e35) (w 0x832055c0250061 0x285423640b789b6 0x386224838481ab 0x2f2073c4470539)))) (q (q (q (w 0x178403a40bd88be 0xee2f0803a80eb 0x11b2079c5e306c1 0x3340c040f78cea) (w 0x45e29f830a819b 0x62095c2d308d9 0x113407a4019818a 0x3161d4846d0a82)) (q (w 0x1a07ac28f000d 0xa640034137852e 0x51e14180068273 0x1a031c063000d) (w 0x7f40034181842e 0x65e0ff8006831b 0x1a0cfc1e5000d 0x87400341a1842a))) (q (q (w 0x1e1118006834b 0xfe41ff80870861 0x2a6054871707ea 0xfb20d8c1e10a3d) (w 0x1c8c37e80c7021a 0x49424b87271646 0xe6c1d081b109ba 0x1eec0c5839f073a)) (q (w 0x150c5ee8724821b 0x216a086c10d073a 0x4360c5810d181e 0x2c44246849f0275) (w 0x11f42f0822d016e 0x4940b88a00824b 0xfd41cf839d0736 0x43608681a70316))))) (q (q (q (q (w 0x2a2092c18b0a3d 0xbdc0b6413b8c76 0x4dc23d838f071a 0x4940b8863b0e2a) (w 0x2a430583a10736 0x2a409b80c8824b 0xcac1b28722834f 0xdac3dd41b5869a)) (q (w 0x17841bc41b5836a 0xe340da871b016e 0x15140d3813b0e2a 0x49437d839d07ea) (w 0x2dc0cc80c8816f 0x62c0d840b78152 0x66406480a8824b 0x136c2f083cc8193))) (q (q (w 0xffc1fc8351093e 0x216a05bc0b707ea 0x1bea05bc0b71722 0x4342f681a78a8a) (w 0x7341eb85668363 0x228448080c70752 0x143c1eb8766836b 0x1cac48080c705ae)) (q (w 0x7141d48510838b 0x6c439580411142 0x2dc39380a9034e 0x216a020c10d0df6) (w 0x1bf2020c0411232 0xa02020c0410c92 0x2f9c391810d86c6 0xd8c6328722834f)))) (q (q (q (w 0x1c6c05b8727069a 0xc1c0ef41b18082 0x1aa40d88655034e 0x128c42d813b0e2a) (w 0x2c7c39241a78126 0x17b42a184e306d6 0x4ec38a81a70e66 0x69e04984a310b6)) (q (w 0x151439282b70df5 0x6c602085ed0a86 0x16bc2d6818b0b0d 0x38404d827700e6) (w 0x1cdc07381370892 0x53400881bd00a6 0x1ccc33784bb0296 0x69c3dd81050362))) (q (q (w 0x2a4305813b0e2a 0x128c42d80410e36 0x4605b87270126 0x44058839b044d) (w 0x1c8c0e584f68023 0x1c6c09b83c51572 0x1c9c00886fd0082 0x2884392826f016e)) (q (w 0x1c941e284f68127 0xc4c020871b1442 0x2dc39380110dfa 0x7e417940e18152) (w 0xea40da83c50d9e 0x1bec2a087fd0a06 0x38439185dd175e 0x288439280930e2a))))))) (q (q (q (q (q (q (w 0x1bf406380a90722 0x1c9c020871b0022 0xf438d4093816e 0x4600886fd0082) (w 0x46008809310b5 0x1bec391810b0189 0xe6c13781251572 0x4405b87270742)) (q (w 0x1bf2020ca210e4a 0x10642d80410a5a 0x216c02089190e35 0x10400880c88083) (w 0x114c315871c8127 0xf144ad81ef022e 0x2a32054c8a9109e 0x1fc05240b78272))) (q (q (w 0x5c405240c98346 0x6408840a581ea 0x1cac48087330caa 0x23a00cc7310d7e) (w 0x5a2047c5cd01d6 0x3fa070c7ab061e 0x51c11c411181ea 0xc4c5f3411781ea)) (q (w 0x6045ea8092824b 0x10f209dc06300be 0x121a0b4c4c70752 0x4fa0c0c877078a) (w 0xecc291413f89b2 0x4e42d841a78aee 0x1a7c33685550ed2 0x1e2c4208313057e)))) (q (q (q (w 0xaca0d8c0b10886 0xfc445141c58886 0x22520e3c4cb09c6 0x74c0f086210362) (w 0x7c429185c91656 0xfdc1f985770316 0x71425183b3094a 0x208c56f88268363)) (q (w 0x77e06b815c8397 0x24a0f2c063151d 0x49e637815f024e 0x24a0afc11d03bd) (w 0x49e0f2812700be 0x30a20efc0250f19 0x35c04941ef80be 0x48408d809281af))) (q (q (w 0x12607280488237 0x39607f85b50441 0x1a07bc1bb01ed 0x7c616f82e50572) (w 0xabc16f818d0471 0x1020fec8570da2 0x23fc47d82b100d6 0x7fe0f082888083)) (q (w 0x1a101c19f0441 0x6ca003c1a300fe 0x7c411041b3861a 0x15c40ea851283e3) (w 0x816214834083ab 0x8fa103c5e1063d 0x46407f420d8b2a 0x1160cb80450472))))) (q (q (q (q (w 0x12c20cbc1190349 0x24a10ac07f0402 0x85e004800d001e 0x21e0128087003d) (w 0x146c60986ad0921 0x2e3417d85c9022e 0x8760c58575122a 0x16ba10fc34b08dd)) (q (w 0x14ec28085ab095a 0x8042c88215028e 0x2c1c667420180fe 0x13fc2218afa8447) (w 0x16b2113ca4d044b 0x292c176422b822e 0x2b624f8075015a 0x62c2bc80f50b61))) (q (q (w 0x8f626d84fa8463 0x117402d81c908c5 0x110c2248c370ed6 0x17b411e843f0872) (w 0x18ec13480ad0f1a 0x2b604385e109b6 0x89e24f8075044d 0x10fc57d845d02d5)) (q (w 0x16c1748151037a 0x8f422184490eb6 0x31c2f687330cde 0x31ec04c416b8a86) (w 0x78c1e382850ba2 0xf241e1839883c7 0x256c58d83670c2e 0x1ae448088a10fa2)))) (q (q (q (w 0x266441c83e90d76 0x1684181823903c6 0x16c32c85890b2a 0x2bec3ad845d047e) (w 0x10e421f84430892 0x89c3bc816b047a 0x20f4421883b0a86 0x178426d80ad106a)) (q (w 0x7ac58240ad810e 0x5da0b5c5e109b6 0x17ac05681550c76 0x29340b540ad810e) (w 0x2b40b5c4570932 0xf840d78bbc83c7 0x292c27a84390886 0x1afc1e280ad094a))) (q (q (w 0x7c13485ed0e62 0x21c31d888b03c6 0x13544638c3683d7 0x21c31d81eb09be) (w 0x13e20f5c0ad094a 0x892113c0ad094a 0x7ac11384df09aa 0xf9a056c0ad094a)) (q (w 0x8c421c844904e6 0x8dc35f882f199e 0x7c1e285ed0e62 0x21c31d888b03c6) (w 0x89611b85ec83d7 0x18ec44581e3003e 0x20ac3e54227810e 0x7e428c8b410b12)))))) (q (q (q (q (q (w 0x1ccc394866f12b6 0x7ac44185ed0a06 0x222c42e81e3003e 0x18ec0438227105e) (w 0x89e5ae848683d7 0x7ac26584e30f96 0x222c13481df078a 0x7c05680870c76)) (q (w 0x16c3ad41df83c6 0x8c421c844907ce 0x8dc35f881b199e 0x2b43bc85ed0e62) (w 0x150c0f1801f078a 0x206a0f5c1df1076 0x2a2112c543044a 0xe9c15e83e7080e))) (q (q (w 0x22a44ad81f90d7e 0x1cac39487311142 0x17b42818543078a 0x150c41881eb1072) (w 0x1de44218225059e 0x7c05681df1076 0x1eda054c08703c6 0x2a426584e3044e)) (q (w 0x20ec3bc83c50a86 0x78c00f80ad03be 0xa1c4238c368153 0x8cc4d140ad8a8e) (w 0x1fc10081170a6a 0x181c2e485df0b1a 0x2b455a8883158e 0x55426d8c030b1a)))) (q (q (q (w 0x2a40c7863b10da 0x9b429441df810e 0x31ac05683d50852 0x63c2a3833517ba) (w 0x2b62c686351806 0x13d424c807f05b1 0x16340c78c370886 0x300c2e481df0bbe)) (q (w 0x78e04380a90c76 0x2b40f1807f07f9 0x2b604380a90c76 0x2c4252856b0f19) (w 0x15cc2e78b2b08e6 0x7c2ef858d05b2 0x184c56384e30f96 0x30dc22181df09b6))) (q (q (w 0x63c31d80ad09be 0x2a403f80870152 0x77e2a38846815b 0x2a405681dd02ed) (w 0x268413241dd8bd6 0x2a20f1c58d1632 0x1de20f5c0ad05fe 0x206c25282a700f2)) (q (w 0x173c079875b08e6 0x15cc16c81e30272 0x163403f8a0b1342 0x138c3db86130bbe) (w 0x136c00f81dd05de 0x7ac26f8afb0886 0x21c054818f015a 0x8e011806680f3))))) (q (q (q (q (w 0x31c5f3861903f5 0x20bc03e87ca80cf 0x185c0e6407d8f1a 0x2b61c680788153) (w 0xd341b5849500f9 0x21c0aa8269015a 0x4203ec079026e 0x26004800f001a)) (q (w 0x1afc31e8423072d 0x1cc460886a912b6 0x334399872b0e52 0xa7c2f683a90a06) (w 0x1dfc3c287770f06 0x6d40e7400d8f0e 0x3e4108827104a 0x22043c28100f1))) (q (q (w 0x1e0a03ac08900ea 0xefc0238367014a 0x12dc2a585a10b12 0x11e26d84fb047e) (w 0x16b43c1856d0399 0x2421f85930462 0x256c16a80f9008e 0x1cac39486a91142)) (q (w 0x5bc2f681f30e66 0x1dfc3c28777053e 0x227c29b834d026e 0x11e03c8075010e) (w 0xac4b2830704b5 0x17b4291872b0746 0x3c0c581710af2 0xa42007c821036e)))) (q (q (q (w 0x7d40d983c30032 0x1ef43e180bb00ce 0xe45818aeb0f8a 0x1cac35486551202) (w 0xa7c0b785ed0e66 0x12c03a8047001e 0x8ec1b5834d00fa 0x1e4043889f0a6e)) (q (w 0xea4328401988fa 0x1e0c2f6860f0c1a 0x1f02006c77f001a 0x2c0c3de87c300aa) (w 0xa7c2f687330d52 0x12540e2800d001e 0xd3403e8019080a 0x21c44f853706d6))) (q (q (w 0xcac3de400d80f2 0x3400f81d7007a 0xd3444f836b0a6e 0x1e2006c079010e) (w 0x5ac006c00d0332 0x28c5258008801f 0x262528199118e 0x2bc40e5808d1535)) (q (w 0x22a45f98c6504a6 0x17b439987290d52 0xdac1a6800f003e 0x16c639401980f2) (w 0x150c3c287c30eca 0x232422486a70cda 0x25408a82a70462 0xd3444f836b0032)))))))) (q (q (q (q (q (q (q (w 0x1e40068009010e 0x692006c00f003e 0xa5444f400f808a 0x3603c800d010e) (w 0x282c00cc43f042d 0x63c03f81371632 0x1e4006801f8b1a 0x341b28280801b)) (q (w 0x293410b400d80f2 0x12940af81268057 0x9541e5822a8073 0xd6c014836304ae) (w 0xa62248a5d071a 0x4602f80630021 0x97c03d40458562 0x15608c8388808f))) (q (q (w 0x19e0c582850075 0x3c07f80630125 0x1b41c48413028e 0x3e0f081ed0316) (w 0x1d660682fd042d 0xf7c10b843f125d 0x139a03cc18b03c2 0x1541a4407b8c0a)) (q (w 0x1f62bc858280ab 0xcfc10b84e50445 0x442043c47904a2 0x87c24740898232) (w 0x5e410d408d8bc2 0x45c003409585ba 0x309408e836f0022 0x1fc0d188b70212)))) (q (q (q (w 0x61c04c40078b1a 0x78410a802f0472 0x6e03f85070036 0x6a056c5df1695) (w 0x45c11940bb8bbe 0x138c4fd88f3015a 0x63c03f858d0bbe 0x1b4408b8196815b)) (q (w 0x4f40d18c2506de 0x22c07740cd80fe 0x3be0c386088117 0x16340c781df042d) (w 0x42609a83d081e7 0x32ca088c1a31859 0x22041d181d30316 0x31c2b38965057e))) (q (q (w 0x10dc29141159272 0x49e07a857902e2 0x246409ac64910d5 0x214403089c8828f) (w 0x2ff409c84dd027e 0x1e2c06383eb0ed2 0x6b458e821682bf 0x65e26d807b02df)) (q (w 0x74c1d1818b1401 0x6d42008c911102 0x21c11688950626 0x43c4448527105a) (w 0x1da41d683eb0cd2 0x136c3c580c717fa 0x51c0cb87c900c2 0x110c09f40879232))))) (q (q (q (q (w 0x4fe24f84ff09f2 0xaa043c919010e 0x4d2015c3e302a6 0x2ff43b44147898e) (w 0x45433483eb02a7 0x126443584c7112a 0x1eac3c5831106b2 0x4fc48c808709b6)) (q (w 0x39c1d640879232 0x288c0fe40e780a6 0x134c26c8356822b 0x22540a387aa8367) (w 0x51e043884104ba 0xd340de81031161 0x17e43b4882d0f92 0x21ac5fe8997040e))) (q (q (w 0x19143248147045e 0x210409b878b09b6 0x420a3c919010e 0x51c0b0815d023e) (w 0x7bc0f280d6823f 0x4a40ab40d7893e 0x131c3d580df1702 0x127c08f80d710d6)) (q (w 0x21040a3802d112a 0xb60a384a1010e 0x31c2043c4830f91 0x22ba06bc769075a) (w 0x2cbc0ed834d020e 0xc1c22883a90756 0x2404048846b08e2 0x31c14f86691272)))) (q (q (q (w 0x53402980b681bf 0x1f2406b810300e6 0x2adc196803280e7 0x1924365823b10d6) (w 0x178426d874d1672 0x5fc34f86d70c7e 0x225401680bf063a 0x1e2c14f884104ba)) (q (w 0x37c0398b388067 0x31c2f084db040e 0xcc3d5864910d6 0x21043c58859005a) (w 0x24433482e88067 0x2fc016864910d6 0x265c3d5831d0f16 0xa43b4825d112a))) (q (q (w 0x210409b8033105a 0x12640d9802a8067 0x1f22039c21d0057 0x8b401d882d0a4e) (w 0x79c324886b024e 0xdf43c5818b00e6 0x150458d40b78066 0x32432d888900de)) (q (w 0x20b415181d3086a 0x316415f81950272 0xeb402c805b0992 0x195433b870500a6) (w 0xea436c86d515c6 0x1e2c05f8859156e 0x2dc44081350622 0xcc01687ab00e2)))))) (q (q (q (q (q (w 0xfac26d815280df 0x21ac06380910cd2 0x1cc44a83130c92 0x1ce3c58033005a) (w 0x31c1d48ae102bd 0x1e2c016864910d6 0x1bc03988810066 0x3fc02f8210805b)) (q (w 0x4fc0164033834a 0x13a407f402d9232 0x70c0a4406f834a 0x21da039c769075a) (w 0xf72048c02d0ab2 0x16f464740b7817e 0x64403480c78cce 0x21dc082831306fa))) (q (q (w 0xb41b64069805a 0x103c16d8be68193 0x53433486671272 0x1cc06383d881af) (w 0x2fc0168877075a 0x241a063c78b0f8e 0x1eac57e83230b2a 0x22541b58137018e)) (q (w 0x7c42088890192 0x43441640c79082 0x21dc3c580c70216 0x2da063c841005a) (w 0x1af44f840b7863a 0x53c06b866b0162 0x2ff40d78439075a 0xf140d68b1d09f6)))) (q (q (q (w 0x1f240168877020a 0x326420878b018e 0x37e06780e7038d 0x37c064892910d5) (w 0x41405b87ab078a 0x31c3e4802d10ee 0x1e2c420825d112a 0x75405082908193)) (q (w 0x1aa445080c3016a 0x7d406b85030a82 0x39c44086e50dba 0x33c0d88181134e) (w 0x216427d85170996 0x1eac1e2829f111a 0xb443b8105016e 0x1124420825d112a))) (q (q (w 0x1e2c06481bd0ed2 0xbc2050c0c70f92 0x112405084ab076a 0x1f2406481bd0ed2) (w 0x286016878b018e 0x17342c4817514c1 0x132c1b28ca50c6a 0x256c51384450b72)) (q (w 0x2fc03986671152 0x20b44cb80290f56 0x41444483c50142 0xb443b80c70f92) (w 0x7c42081370f16 0xc7415d40299082 0x1ce08280bf0372 0x162411885191101))))) (q (q (q (q (w 0x222403a86350886 0x2b466785e306ee 0x20b4265866712b6 0x21dc3d580bf04ce) (w 0xc4c3c5802d00e2 0x1d2050c0290122 0x333c2f1837700ee 0x14c22481390136)) (q (w 0x28417481510ed2 0x2fc133882d0996 0xb403888770f56 0xa404883130f16) (w 0x1fc0d18b4880ef 0x22242c685df1806 0x20b403b87c900d2 0x1eac03880bf04ce))) (q (q (w 0xc4c3c5802d10ee 0x1a626580290122 0xdc43582a102dd 0x21dc416829f0216) (w 0x244189878b005a 0x2c7403a40378052 0xdc03bc5e306ee 0x54a034c0690996)) (q (w 0xa43c580690392 0x10e44f740698996 0x8c42bc81710a46 0xf1421088810316) (w 0x8cc616409b90b2 0x1fc0d1858d031e 0x333c07a809b1112 0x1a8c35e8409105a)))) (q (q (q (w 0x4145a086670cd6 0xb443b80290f16 0x2ff41d6409b8122 0x1a43e480610136) (w 0x1a626580290f16 0x1dc5fe8477006d 0x2aa441f8888806f 0x199c49c88a911ae)) (q (w 0x5443e4882d0cd2 0x1c405f807304ce 0x1e2c01688770f56 0x1a401480910626) (w 0x1e2c271803680ef 0x20b201bc0770052 0x2224204807f0222 0x199c1df83c50d46))) (q (q (w 0x1840828b411146 0xb443b80370f92 0xa603480290f16 0x1eac03987c70f91) (w 0x1a4048802d10ee 0xde3c58029075a 0xdc42880cf09f5 0x14c1d684490272)) (q (w 0x7c2014c78b0052 0x1fc0d182e5008a 0x5ec44040378bce 0x1f240c584c70226) (w 0x2494444803310d6 0x5b4127801f0012 0xb443b87ab058a 0xbdc12e8895105a))))))) (q (q (w 0xa409b838f071a 0x2642082711082 0x129446380cf09f1 0xc24291401f8052) (w 0x2940b885790422 0x24fc3fe40338316 0x672022c46d024a 0x2c4271816f02e6)) (q (w 0x8e40198881008a 0x2c745f880ad096a 0x223409587c909c6 0x2410487ab0626) (w 0x21ac236882d053e 0x1160168877003e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,125906699345972),(3,127005875183669),(4,1116992771199598645),(5,614076595801589187450920935455),(6,121),(7,125904618725428),(8,84122438541365),(10,1261025489527685125),(12,14631444684),(13,1108012517295816756),(14,100609676443681),(15,136353737015349),(16,16980123703),(17,684629066641383558),(18,2072663),(20,136349643374645),(21,15369691349),(22,14429388853),(23,8560320698774942154901),(24,139104932773974),(25,569521636896786185617919025288),(26,31435871731111196889497625),(27,1040432129505411125),(28,14295687321),(29,14429814943),(30,8120885333),(31,124824173590529663033212935),(32,824246153050620024),(34,9150404798164618903605),(35,139100503253044),(36,103364361756724),(37,1491011),(38,118758464233607),(39,127008962437172),(40,1117010369560313872),(42,783713756874219572),(46,118209782014004),(47,10268778631),(48,9150296712871999447073),(49,10268778629),(50,112713096601757),(51,1031442525322469428),(53,12282290311),(54,86321931657268),(55,8560325178182897877156),(56,9150287705672744706081),(58,135253621981343),(60,125908712554548),(61,120410952949917),(62,70126147101309533907353732),(63,1908967),(64,12013690932),(67,41209272787183186882526661726322237460),(68,127554959769652),(69,8449410521610939695156),(70,118209782161460),(71,1130498624762978356),(73,9798992004),(74,7047507517102942773384),(75,103366039732276),(76,97867541938228),(78,28412155085388391460806675),(79,13134550210374361554989),(81,14698586265),(83,9335160511064878801074),(84,13134644787066249650261),(85,16980582614),(86,1892511),(87,8080498149338322731155),(89,14942159953224739758086),(92,792353564936710433623025090592),(93,127008962674740),(94,8486502191234995904659),(96,7241082702925541322189292259483673),(98,463926292795531286),(101,11074052148),(102,15503646772),(103,136354408792184),(104,207993875794555023565875363844),(105,999886538988003475),(106,1531271707766267929),(108,86321663205428),(109,14362550358),(110,117107988783156),(112,386601978054487695099226113023435073650719),(113,14295474329),(114,8560325178182092259462),(116,117108257234996),(117,86321663090740),(118,4827787959666002072814074915397640),(119,9076816018191838306356),(120,117107988668468),(121,15504023758),(122,1450157),(123,31133049971387232722083869),(125,103365100077108),(126,14351864157159685283844),(127,127555161325704),(132,74357129229057803783757959),(135,1892567),(138,9150553435096680005752),(139,1523889),(140,11611185204),(141,87421443301508),(147,1044961021859954861),(149,262469585601316495958607306783),(151,968361341596360756),(155,1581233),(156,1450129),(157,9076847523593859547273),(158,12282388532),(159,136353871503480),(160,106114684649631),(161,106115557081140),(169,136354340995088),(170,138552828133500),(173,981897982155620454),(180,2535568626940816239302622966947860),(181,15436800213),(187,1117010369560707136),(188,12819341489),(193,129757876101284),(194,15504023725),(195,12550823988),(197,1908965),(198,12282355879),(199,1892571),(203,14429708445),(204,1581108),(205,103916399468596),(207,15369281669),(208,11208532105),(209,15503646887),(210,127555161342116),(211,1044961021927202980),(215,117112150016204),(230,1603340847884836949),(232,3837386685925652897799),(235,963886880704634934),(236,1315079681447600132),(240,15369281588),(241,138004280434896),(244,124807187431476),(246,90170222338100),(248,9076843019995104592008),(252,8376892688969767052951997208797193),(254,12282331286),(255,125906363514932),(257,1044961018772521093),(258,129756265242800),(260,4612077878327770497053),(261,1139547059529613432),(262,14698602671),(263,106115556941876),(265,16711983319),(266,135255434215599),(267,14631420108),(268,1067471873238474900),(269,96768164659336),(272,127554490237064),(276,116556286443604),(278,14429905068),(280,15369633965),(282,138546787024920),(284,12483674284),(289,881501563393400308432514744324),(290,1044961021926613044),(291,1261043631469543441),(300,138554371768461),(304,16913473660),(305,249),(309,103366375276596),(314,103915527053364),(319,16644751446),(320,1581246),(323,127008962699471),(339,711652309847171095),(340,139100905914420),(342,124807187562548),(346,9150296695277598728215),(352,124805576818740),(353,959364588171845684),(357,139102650622004),(358,9076797987296896065588),(360,959364588843016244),(364,74357719601440902302318798),(371,118209782210612),(391,9150287705672744869909),(394,1031422181739896884),(396,1130509070056456244),(397,103366039478324),(400,12953313332),(404,959364588171894836),(408,1031424930250530868),(412,9335183005420361007156),(413,100616455241780),(414,9335052405979439415348),(417,968374536339898420),(420,783720903834050612),(423,1117010369560412188),(436,104465886683271),(438,139104865665144),(441,1031441424602669108),(452,783716505653289012),(460,6896281736338326593711902633959430),(466,9113736533434378256436),(470,1116971880478351369),(471,9150454360303662465054),(472,959370086669557812),(478,125358554259588),(483,1044961022799355956),(487,1135037413527748797),(493,3210116310531607601177),(495,1044961021390094500),(503,7047503010205317439628),(510,138554036224207),(519,15237402456538739040278),(521,842263300809064500),(522,12953444519),(525,88556251396616849887117316),(528,2535556246633138567323417024053256),(530,1126035162746445983),(534,127557309030589),(537,1794193),(544,10330469445491778330632),(560,9150301217023463555192),(566,8322211925),(572,16980304079),(616,16980492503),(644,15436906723),(663,12282224793),(688,9150337241971252297848),(741,923324795566891141),(765,15237573608719084118071),(800,1751936540138848260),(803,118209782268051),(804,1761493),(805,1751958533056086060),(811,14352044320389790793794),(812,14698561690),(815,2535563671855448907461402672087084),(822,3514649),(823,3547417),(827,3547421),(828,3383583),(829,2048756128993477166661839752503318),(833,3252517),(835,106114684592287),(839,1783483730447679532),(849,3383607),(862,3481929),(868,31435023095294520595759112),(872,12819292332),(896,3514711),(898,3481957),(943,1117012568181407864),(974,9150409303414520447096),(983,2040037),(995,1302673),(1000,15385147564608570695757),(1010,9224480048822248685746),(1069,1116972980930379896),(1104,3416421),(1108,3383639),(1110,19647073881740212246355976),(1117,15973728467),(1127,3800443658184345960468),(1138,2072805),(1152,3416405),(1165,13208364209916567371863),(1197,3383655),(1232,130857454665901),(1237,1531279404817883218),(1265,227806659927586938473215590408),(1276,9224480046622218576019),(1285,130857454641328),(1294,227806659411078104409348145160),(1296,2040039),(1297,9150553435095270719608),(1298,9298203975272059502796),(1299,1540287703248683030),(1302,137455463809183),(1306,2941269),(1352,1612345298226176038),(1364,1540287703718486098),(1371,12544240884268098887705),(1372,16712007863),(1393,27808430103891370167140360),(1402,227806659189820762165157765140),(1416,118211594469526),(1422,1818829),(1459,2072781),(1463,11437274089915626545177),(1472,9150292209824074612856),(1480,2039961),(1495,16712122597),(1498,1612380482732597335),(1505,3800484189481279455252),(1516,27808430103891370167156756),(1528,14899601567),(1530,122057536037014),(1534,1818769),(1537,16779108574),(1542,1695934),(1543,16712007895),(1553,16711983320),(1578,13134550210374361849892),(1584,16980304062),(1605,16778715295),(1617,16779108542),(1639,14899667116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x844440818b0405 0x3e42308121018a 0x2fc40568889008a 0x4ac3e4802909c6) (w 0x21dc2368313111a 0x21ac4168009005a 0x34c0084045803e 0xa7c10487ab008a)) (q (w 0x4ac3e4802909c6 0x242368313111a 0x21dc00f886b105a 0x2c1d74009805a) (w 0xa401c886b0502 0x2202005c009059e 0x86c0c581d31786 0x2c45c0806b03e2))) (q (q (w 0x3d407b87ab02b2 0x178c29781fd0f92 0xa400480371112 0x21ac226800b1082) (w 0xe60168877003e 0x3fc06780f5199d 0x1eac0c5819f0b96 0x222406280f71102)) (q (w 0x48c3ce87c9000e 0xa4004803901f2 0x7c435800b1082 0x1f2003c02d10ee) (w 0x1943af403987be 0x2bc01c83bd07fa 0x68407b87ab1702 0x4ec17287c901ea)))) (q (q (q (w 0x22242f1852f03fa 0x18c08e82b1006e 0x82c003801100be 0x2c420801f10d6) (w 0xa4004802d10ee 0x260188878800f 0x4cc020812d0125 0x7e41f2400b8082)) (q (w 0x504117806e8023 0x98c003401f8d0e 0xb3c00f82a6800f 0xa62768108803f) (w 0xb82003c00d000d 0x110c00c402d831a 0x137c0f18c028033 0x3ba018c0f3087e))) (q (q (w 0xac1b64037800e 0x984020c00d112a 0x10401580aa808b 0x36c3c0402b808a) (w 0x3c1e383468083 0x1e2a022c0070316 0x61c0224065801a 0xac30581990652)) (q (w 0x3a40f082c101f6 0xb0a015c065000e 0x192443b40458102 0x1c0224069801a) (w 0x3fc2b081a4808b 0x1140c58137048a 0x1ce420800703c2 0x19640be83c70471))))) (q (q (q (q (w 0x2fc40d7875f0b86 0x1f240678c0d00ea 0x1d6003834d06a6 0x91c3b480cf17f9) (w 0x42c1e2840f0cce 0x69c03a802b00d2 0x1c006818b03c2 0xac01888888057)) (q (w 0x34039800d0316 0x8840bc83688057 0x62c034c06b034a 0x1141b9885b00e7) (w 0x20b409e81e10006 0xae003800d0056 0xae01584a31846 0x116049806301c9))) (q (q (w 0x1c1e385d10115 0x3ec156802e80eb 0x62c0f0802b041e 0x164c2124077800e) (w 0x26236800880fb 0x1dfc040c4a91845 0x34435408b8056 0x22e015808b0123)) (q (w 0x26204bc007012d 0x1c07d4099800e 0x28600380dc8137 0x762052c00701e1) (w 0x1c09e40ab800e 0x2d60038186815f 0x9aa05bc0070335 0x1c13a40bf800e)))) (q (q (q (w 0x31e00381428187 0x4ba064c0070551 0x1c18c40cf800e 0x35e00382ca81a7) (w 0x34206dc0070599 0x1c16840d1800e 0x37e003819881bb 0xb9a072c0070635)) (q (w 0x1c18a40e7800e 0x3c6003833081df 0xcea079c0070671 0x1c19e40f7800e) (w 0x41e003834881f7 0xe92084c0070711 0x1c1d8410d800e 0x47600382428223))) (q (q (w 0xd0a027c007009d 0x1c11a411f800e 0x36600380d88243 0x3a2036c00700d9) (w 0x1c07540e9800e 0x48e003832081d7 0x782092c0070825 0x1c0f44129800e)) (q (w 0x32e00380ca8257 0x46200ec0070039 0x1c0f64119800e 0x3e003800e825b) (w 0xa03cc00700f1 0x1c0ff4003800e 0x1260038048825f 0x11a02ac00700a9)))))) (q (q (q (q (q (w 0x1c0444047800e 0x19e00380668113 0x23a02ec00700b9 0x1c00d408f800e) (w 0x236003808c8037 0x2ea066c0070199 0x23940904007800e 0x88424f804c8177)) (q (w 0x4a4096804500be 0x28b415a88ce809b 0xd3c01e84c7021a 0x2c45c8804d0082) (w 0x25c04c82f705f6 0x17c07f8117016a 0xac007812d008a 0x3e0c581290a4a))) (q (q (w 0x3c0c58c0f00c9 0x2eba022c08b0176 0x1e0401e878b021a 0x4a40c5800f008a) (w 0x3e05d808b0056 0x3c44485470061 0x192018c00d0102 0x3c01887851442)) (q (w 0xac472886c801f 0x239400688948063 0x58c0d5403d8426 0x117430284bd0106) (w 0x9e413d80790cbe 0x2dbc15286190702 0x7d433c86a30d66 0x110445686670cda)))) (q (q (q (w 0x7240cb87c90206 0x22345fe83ad0ed2 0x84c015886b09b6 0xec06d8126808b) (w 0x1362f0818b0056 0x45c11c820d00f1 0x62c0948075024a 0x2c40228af480bf)) (q (w 0x1f24030805f06a6 0xac4358145009a 0xca022c4db0426 0x3d401c83df004e) (w 0xac01d806717e2 0x131c043818b0252 0x1143d5830f00e2 0x1494006886b09b6))) (q (q (w 0x3c0a2804b0056 0x56a013c03d0426 0x60c11c8577006e 0x61414385e5042a) (w 0xce09488890a0e 0x9e1098027001a 0x41a01bc0eb0125 0x10cc03c403997e2)) (q (w 0x19bc12387690272 0x1c4448a270dca 0x21ac43b810b089a 0x9c006802b0f5e) (w 0x10540374007801e 0xcc09b8525034a 0x4a40c5800d1082 0x5da013c213000e))))) (q (q (q (q (w 0x278a019c02b0f5e 0x1f2402984c70372 0x3fc1a7830f089a 0x21dc4358123003e) (w 0x62c3d7813700ee 0x840aa81450252 0x1494019801f8056 0x3c0038027001a)) (q (w 0x20ec51081768043 0x7c086801a8067 0xcc01581290316 0x9c006802b0042) (w 0x20b2003c00f000e 0x3e0038213001a 0x3c0eb87af1059 0x82a003c0070056))) (q (q (w 0xf400681550012 0x24a004c02b0062 0x1c09480f1025a 0x17400dc065001f) (w 0x6a00fc213000e 0x17ac000853d00d2 0x10400380030252 0x1e2c039800e8003)) (q (w 0x1ebc00380030252 0x6045801f0002 0x62c0068ab910d5 0x8a007c0070056) (w 0x8b411880890892 0x1c097805d0316 0x24a00dc001028a 0x4bc05780ef01b2)))) (q (q (q (w 0x322c3e4401f800e 0x233c55485c90352 0x19dc4548193005e 0x131c06a86d90d9e) (w 0x62c034801f069e 0xac43b8889089a 0xc1838129009e 0x1c00e812f0162)) (q (w 0x3c006801b0012 0x692000c7af0002 0x5dc09b80c7031a 0x4a4015818b0f5e) (w 0x6c00080070006 0x28405280928003 0x29406580988007 0x2606c8036800f))) (q (q (w 0x3e04780290125 0x11d200dc09f04f9 0x34440401f8ba6 0x584031811a8043) (w 0x68c3f2402382ba 0x117c098864701e6 0x17402380e50126 0x9e00080af0bd2)) (q (w 0xa648087d10731 0xc3c26383a915c5 0xae3d5814510d6 0xc3c26383a91439) (w 0xbe3d5814510d6 0x8e25280e90045 0xc632586810155 0x442010c0010041))))))) (q (q (q (q (q (q (w 0x3ec053401f803e 0x11e45b3862d042e 0xdf42f084d118c2 0x21dc44a85250a12) (w 0x21dc44a80d70002 0x3444a8025001a 0x1e2c09f88768067 0x14940b54037801a)) (q (w 0xa201dc00d10ee 0x7dc21d88a10152 0x91c45686c90cd2 0x40c1d4854100b6) (w 0x22340108153037e 0x21dc019882d09b6 0x3401d8091006e 0x1f445d800e8053))) (q (q (w 0x2c7401c82170b26 0xa43e480cf00f6 0x3443b84db0bc2 0x47407e8680801f) (w 0x304263805917b2 0x1eac038802b061e 0xec04883a9001e 0x34446882d0a82)) (q (w 0x140c0258037028a 0xf3a007c0210066 0x1222014c0010432 0x13d422587010996) (w 0x162448d84750e22 0x152015c3c50032 0x44c3e484e317ea 0x38c04880c501f2)))) (q (q (q (w 0x1e2c416800f0042 0xac05c4037801a 0x6ec20786b10032 0x1f24014811306a6) (w 0x12940518023003e 0x20b4305850301d2 0xc5c1e285410f16 0x3c00680370f56)) (q (w 0xc2011c0210066 0x7340fa80170ae2 0x1c1454883e518aa 0x1b544ad85fb0d7a) (w 0xea426384690d9e 0x1eac0118091089a 0x140c2a083c5006e 0x223400780210066))) (q (q (w 0x27200bc00d105a 0x6240688bfd0996 0xe0434b801a8047 0x8c3d583170166) (w 0x54123814b0ed2 0x103c35886670dfe 0x140c02581bf06a6 0x42c06281d10066)) (q (w 0x5c1e2803503ea 0x20b40108541001e 0x16c2104015801a 0x1f1c3b4401b8392) (w 0x42c00a87c90036 0x3c006882d002e 0x3e02580210066 0x5604980d313f1))))) (q (q (q (q (w 0x178c05783750059 0x178c0018014802f 0x46404a80be8007 0xb9417080430da2) (w 0x1c06e800300d6 0xe00b85e3015e 0x1e2a003c0c9004d 0x56006800f011a)) (q (w 0x6e08c80cb0229 0x2600480c30135 0x2c4407a82050179 0x15040b4856d09b6) (w 0x288c04981fd08be 0x540a2830f1102 0x6c00487ab062e 0x9fc003889500ba))) (q (q (w 0x340018091002e 0xdf42928509001e 0x15c01f40218002 0x190404283c30202) (w 0x1a04341868f0cae 0x64c08e816502ce 0x15bc33b870501c2 0x5a436c86cf0daa)) (q (w 0x8ec2a083a9156e 0x7408f81fd03e6 0x22042818859111a 0x51418780e70f92) (w 0x1eac2638317002a 0x225402e801b0012 0x24400b827f000e 0x1424007800d0006)))) (q (q (q (w 0x84009837d0a4a 0x106c08e40238002 0x15c33b87050326 0x2adc01786d90daa) (w 0x8c07c85410752 0xc5c26380210026 0x6c00487ab061e 0x1c44a8015028a)) (q (w 0x9fc073805d0f92 0x5c2818859003a 0x142400780030122 0x34440837d0a4a) (w 0x28d44d540078002 0x4243d584c71522 0x3dc0fe81f30232 0x11b400b88810f3a))) (q (q (w 0x14240018091089a 0x2ed2009c0010a4a 0x3e436780f712b6 0x1eac26380c51356) (w 0x1e2c00980490186 0x113423680171102 0x340018091000e 0xdf42928509001e)) (q (w 0x41406240138002 0x4c440800b0f92 0x3c00680030122 0x1c1be85250a12) (w 0xea4008400b8002 0x1b5435e8541078a 0x243d580d50d9e 0x4c00580050196)))))) (q (q (q (q (w 0x5c0018091000e 0x3442c88810a06 0x1494284800f059e 0x2892001c00106fa) (w 0x16340c780191416 0x2222002c00100fe 0x3443b8003021e 0x18c4216801e800f)) (q (w 0x177c03f858d0032 0x34c05184a501d2 0xdf43c580e301d2 0x2600680031112) (w 0x1841d6835301d9 0x163405681390f92 0x514012800500fe 0xc444882d0012))) (q (q (w 0x1eaa004c00d000e 0xb6433d812b00da 0x144265842d0382 0x44c1a98c031946) (w 0xff43e481e30272 0x2b40c78019000a 0x177c440807f0b1a 0xc114882d1112)) (q (w 0x1c23e80090416 0x2e000800d0f16 0x96431880b707dd 0x26842d481e3022e) (w 0x16340c78019000a 0x2c1ed87ab00fe 0x11f400482290416 0x20b444485df000e)))) (q (w 0x60008003001a 0x400680cd1111 0x2102000c2630006 0x98c000800d01be) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h64 h80 h81 h92 h100 h110 h112 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4032 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u101 Z1901 101),(R u121 Z3137 121)⟩,⟨⟨Z300,Z4145,Z300,Z300⟩,Z1214,(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨Z517,(R u85 Z1490 85),Z2488,Z3776⟩,⟨(R Z666 u69 69),(R Z1627 u28 28),Z2796,Z3930⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u92 92),(R u37 Z1960 37),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z429,(R u57 Z1242 57),Z2259,Z3570⟩,⟨Z543,Z1527,(R Z2592 u122 122),Z3833⟩,⟨(R (R Z721 u80 80) u110 110),(R u101 (R u65 Z1704 65) 101),(R u120 Z2891 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u120 Z2047 120),Z3317⟩,⟨Z472,Z1320,Z2336,Z3661⟩,⟨Z563,Z1547,(R u36 Z2650 36),Z3875⟩,⟨Z785,(R u36 Z1770 36),(R u121 Z2935 121),Z3973⟩⟩,⟨⟨⟨Z178,Z4114,Z178,Z178⟩,(R u21 Z1142 21),(R u121 Z2109 121),Z3413⟩,⟨Z497,(R Z1389 u92 92),(R u112 Z2417 112),Z3721⟩,⟨(R (R Z617 u80 80) u92 92),Z1584,(R u37 (R u21 Z2719 21) 37),Z3907⟩,⟨Z923,(R (R u36 Z1839 36) u44 44),(R u127 (R u121 Z3037 121) 127),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R u37 Z1910 37),(R u121 Z3150 121)⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,(R u120 Z1218 120),(R Z2196 u59 59),Z3503⟩,⟨Z521,Z1501,(R Z2537 u81 81),Z3783⟩,⟨Z671,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2806,Z3935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4059,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u101 Z1985 101),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u65 Z443 65),(R u121 Z1265 121),(R u112 Z2268 112),Z3579⟩,⟨Z547,Z1533,(R Z2615 u59 59),Z3858⟩,⟨Z737,(R u36 Z1726 36),(R (R u120 Z2906 120) u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4083,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u120 (R u112 Z2057 112) 120),Z3322⟩,⟨Z477,(R (R Z1338 u92 92) u122 122),(R Z2353 u48 48),Z3668⟩,⟨(R Z587 u44 44),Z1551,Z2677,Z3881⟩,⟨Z794,(R u36 Z1775 36),(R u121 Z2939 121),Z3978⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4119,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1158 85),(R (R Z2138 u44 44) u58 58),Z3433⟩,⟨Z501,Z1393,(R u127 Z2424 127),Z3745⟩,⟨Z622,(R u127 Z1588 127),(R u101 (R u85 Z2745 85) 101),Z3915⟩,⟨Z927,(R (R u36 Z1844 36) u44 44),(R u121 Z3041 121),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4043,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z988 u81 81),(R u101 Z1932 101),(R u64 Z3162 64)⟩,⟨⟨(R Z352 u69 69),Z4158,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,Z2219,Z3522⟩,⟨Z530,Z1512,(R Z2562 u58 58),Z3791⟩,⟨Z687,Z1659,(R u120 Z2839 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R (R u127 Z3259 127) u128 128)⟩,⟨Z459,(R u121 Z1277 121),(R u37 Z2284 37),Z3614⟩,⟨Z554,Z1539,(R Z2620 u59 59),Z3863⟩,⟨(R Z771 u80 80),Z1732,(R (R u120 Z2911 120) u128 128),(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u57 Z2074 57),Z3328⟩,⟨Z484,Z1355,(R (R Z2406 u48 48) u63 63),Z3708⟩,⟨(R (R Z591 u28 28) u44 44),Z1558,(R u120 Z2684 120),Z3895⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u121 Z2943 121),Z3985⟩⟩,⟨⟨⟨Z284,Z4126,Z284,Z284⟩,(R u85 Z1168 85),(R (R Z2143 u44 44) u58 58),Z3445⟩,⟨Z505,(R u21 Z1456 21),(R u127 Z2428 127),Z3754⟩,⟨Z647,(R u127 Z1595 127),Z2771,Z3920⟩,⟨(R Z934 u81 81),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4021 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1031,(R u101 Z1941 101),(R u64 Z3174 64)⟩,⟨(R Z404 u80 80),(R u120 Z1227 120),(R u112 Z2250 112),Z3563⟩,⟨Z534,Z1517,Z2579,Z3820⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),(R u127 Z2849 127),Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,(R u127 Z3263 127)⟩,⟨Z466,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3652⟩,⟨Z558,Z1543,Z2644,Z3870⟩,⟨Z778,(R Z1760 u100 100),(R u57 Z2926 57),Z3967⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4097,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1112 85),(R u121 Z2096 121),Z3341⟩,⟨Z491,(R (R Z1366 u28 28) u59 59),(R u112 Z2413 112),Z3715⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1577 u63 63),(R Z2697 u100 100),Z3902⟩,⟨(R Z904 u20 20),(R Z1815 u100 100),(R u121 Z3027 121),Z3995⟩⟩,⟨⟨⟨Z290,Z4131,Z290,Z290⟩,Z1182,(R (R Z2168 u110 110) u122 122),Z3460⟩,⟨Z512,(R u85 Z1481 85),(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z3763⟩,⟨Z656,(R u127 Z1599 127),(R u120 Z2792 120),Z3925⟩,⟨(R Z957 u20 20),(R u101 Z1894 101),(R u57 Z3111 57),(R Z4027 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121)⟩,⟨⟨Z309,Z4146,Z309,Z309⟩,(R u120 Z1215 120),(R (R Z2193 u44 44) u59 59),Z3491⟩,⟨Z518,(R u85 Z1493 85),(R u57 Z2490 57),Z3778⟩,⟨(R Z668 u69 69),Z1634,Z2797,Z3932⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),(R u37 Z1961 37),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),(R u112 Z2261 112),Z3572⟩,⟨Z544,Z1529,(R Z2593 u122 122),Z3835⟩,⟨(R Z722 u110 110),Z1712,(R u120 Z2892 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u120 (R u112 Z2051 112) 120),Z3318⟩,⟨Z473,Z1331,Z2346,Z3663⟩,⟨Z564,Z1548,(R u36 Z2655 36),Z3876⟩,⟨Z788,(R u36 Z1771 36),(R u121 Z2936 121),Z3974⟩⟩,⟨⟨⟨Z181,Z4116,Z181,Z181⟩,(R u21 Z1144 21),Z2112,Z3417⟩,⟨Z498,(R Z1390 u92 92),(R u127 (R u112 Z2418 112) 127),Z3722⟩,⟨Z618,Z1585,(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨Z924,(R (R u36 Z1840 36) u44 44),(R u127 (R u121 Z3038 121) 127),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u37 Z1911 37),Z3158⟩,⟨⟨Z335,Z4152,Z335,Z335⟩,Z1219,Z2214,Z3505⟩,⟨Z522,Z1506,Z2541,Z3784⟩,⟨Z678,(R (R Z1656 u80 80) u128 128),(R (R Z2830 u56 56) u63 63),Z3937⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1053 21),(R u101 Z1986 101),(R u127 Z3256 127)⟩,⟨(R u65 Z447 65),(R u121 Z1268 121),(R Z2273 u100 100),Z3602⟩,⟨Z548,Z1536,(R Z2616 u59 59),Z3859⟩,⟨Z745,(R u36 Z1727 36),(R (R u120 Z2907 120) u128 128),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),Z2064,Z3323⟩,⟨Z478,(R Z1339 u122 122),Z2382,Z3670⟩,⟨(R (R Z588 u28 28) u44 44),Z1552,(R u120 Z2678 120),Z3887⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R u121 Z2940 121),Z3979⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4121,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1159 85),(R (R Z2140 u44 44) u58 58),Z3436⟩,⟨Z502,Z1447,(R u127 Z2425 127),Z3746⟩,⟨(R Z642 u5 5),(R u127 Z1589 127),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨Z929,(R u37 Z1873 37),Z3052,(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,Z1016,(R u101 Z1934 101),Z3166⟩,⟨⟨(R Z400 u80 80),Z4159,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u120 Z1223 120),Z2220,Z3524⟩,⟨Z531,Z1513,(R Z2563 u58 58),Z3792⟩,⟨Z694,(R u37 (R u1 Z1666 1) 37),(R u127 (R u120 Z2840 120) 127),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,(R u85 Z1064 85),(R u101 Z1998 101),(R (R u127 Z3260 127) u128 128)⟩,⟨Z460,Z1288,(R u37 Z2287 37),Z3618⟩,⟨Z555,Z1540,Z2639,Z3864⟩,⟨(R Z772 u80 80),Z1755,(R u57 Z2923 57),Z3964⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u85 Z1109 85),(R u57 Z2076 57),Z3331⟩,⟨Z486,(R (R Z1363 u28 28) u59 59),(R u112 Z2409 112),Z3710⟩,⟨Z593,Z1559,(R u120 Z2686 120),Z3897⟩,⟨Z883,Z1811,(R u121 Z2944 121),Z3987⟩⟩,⟨⟨⟨Z287,Z4127,Z287,Z287⟩,(R u85 Z1169 85),(R (R Z2164 u110 110) u122 122),Z3449⟩,⟨Z506,(R u21 Z1461 21),(R u112 Z2466 112),Z3755⟩,⟨Z648,Z1596,(R Z2776 u56 56),(R Z3922 u20 20)⟩,⟨Z936,(R u101 Z1889 101),(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z4023 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1036 u92 92),(R Z1957 u110 110),Z3178⟩,⟨(R Z405 u80 80),(R u120 Z1228 120),Z2252,Z3564⟩,⟨Z539,Z1518,(R Z2588 u122 122),Z3823⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1692 65) 101),(R u127 Z2850 127),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u36 Z2018 36),(R u64 Z3277 64)⟩,⟨Z469,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),Z3653⟩,⟨Z559,Z1544,Z2645,Z3871⟩,⟨Z780,(R Z1761 u100 100),(R u57 Z2927 57),Z3968⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4098,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1128,(R u121 Z2100 121),Z3375⟩,⟨Z492,(R Z1367 u59 59),(R u127 (R u112 Z2414 112) 127),Z3716⟩,⟨(R Z613 u80 80),Z1580,Z2700,Z3903⟩,⟨(R Z906 u20 20),(R u36 Z1822 36),(R u121 Z3028 121),Z3997⟩⟩,⟨⟨⟨Z291,Z4141,Z291,Z291⟩,Z1196,(R (R Z2169 u110 110) u122 122),Z3463⟩,⟨Z513,(R u85 Z1482 85),(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z3773⟩,⟨Z657,Z1600,(R u120 Z2793 120),Z3926⟩,⟨(R Z959 u20 20),(R u101 Z1895 101),(R u57 Z3112 57),(R Z4028 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,Z1905,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z320,Z4148,Z320,Z320⟩,Z1216,(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨Z519,Z1496,Z2511,Z3780⟩,⟨(R Z669 u69 69),(R (R Z1653 u80 80) u92 92),Z2799,Z3933⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u37 Z1969 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u65 Z437 65),(R u57 Z1248 57),(R u112 Z2262 112),Z3574⟩,⟨Z545,Z1530,Z2594,Z3840⟩,⟨(R (R Z723 u80 80) u110 110),(R u36 Z1723 36),(R u120 Z2897 120),Z3954⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1086 21),(R u112 Z2052 112),Z3319⟩,⟨Z474,(R (R Z1336 u92 92) u122 122),Z2347,Z3665⟩,⟨Z565,Z1549,(R u36 Z2661 36),Z3878⟩,⟨Z789,(R u36 Z1773 36),(R u121 Z2937 121),Z3975⟩⟩,⟨⟨⟨Z184,Z4117,Z184,Z184⟩,(R u85 Z1156 85),Z2117,Z3427⟩,⟨Z499,(R Z1391 u92 92),(R u127 Z2420 127),Z3724⟩,⟨Z619,(R u127 Z1586 127),(R u101 (R u85 Z2736 85) 101),Z3911⟩,⟨Z925,(R (R u36 Z1842 36) u44 44),(R u121 Z3039 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u81 81),(R u37 Z1913 37),(R u64 Z3160 64)⟩,⟨⟨(R Z347 u69 69),Z4156,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1220,Z2217,Z3517⟩,⟨Z525,Z1507,Z2551,Z3786⟩,⟨Z681,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u127 (R u120 Z2837 120) 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u127 Z3257 127)⟩,⟨(R u65 Z450 65),(R u121 Z1271 121),Z2276,Z3610⟩,⟨Z550,Z1537,(R Z2618 u59 59),Z3861⟩,⟨Z747,(R u36 Z1728 36),(R (R u120 Z2909 120) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4087,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u57 Z2067 57),Z3325⟩,⟨Z479,(R (R Z1340 u92 92) u122 122),Z2395,Z3689⟩,⟨(R (R Z589 u28 28) u44 44),Z1553,(R u120 Z2680 120),Z3888⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,(R u121 Z2941 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z247,Z4122,Z247,Z247⟩,(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),Z3437⟩,⟨Z503,(R u21 Z1449 21),Z2426,Z3749⟩,⟨(R Z643 u5 5),Z1591,Z2753,Z3918⟩,⟨(R Z930 u81 81),(R u37 Z1875 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1018,(R u101 Z1937 101),Z3168⟩,⟨⟨(R Z401 u80 80),Z4165,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u120 Z1224 120),Z2221,Z3525⟩,⟨Z532,Z1515,(R Z2565 u58 58),Z3811⟩,⟨Z697,(R u37 (R u1 Z1672 1) 37),(R u127 (R u120 Z2841 120) 127),Z3944⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4068,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R (R u127 Z3261 127) u128 128)⟩,⟨Z462,Z1296,(R u37 Z2290 37),Z3619⟩,⟨Z556,Z1541,Z2641,Z3866⟩,⟨(R Z773 u80 80),Z1757,(R u57 Z2924 57),Z3965⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4092,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1110 85),(R u57 Z2080 57),Z3339⟩,⟨Z488,(R (R Z1364 u28 28) u59 59),(R u127 (R u112 Z2411 112) 127),Z3712⟩,⟨Z600,Z1565,Z2688,(R Z3900 u20 20)⟩,⟨Z901,(R Z1813 u100 100),(R (R u121 Z2945 121) u122 122),Z3989⟩⟩,⟨⟨⟨Z288,Z4128,Z288,Z288⟩,(R u85 Z1170 85),(R (R Z2166 u110 110) u122 122),Z3454⟩,⟨Z507,(R u21 Z1462 21),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3756⟩,⟨Z651,(R u127 Z1597 127),(R u120 Z2790 120),Z3923⟩,⟨Z954,(R u101 Z1890 101),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4024 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),Z1958,(R Z3183 u58 58)⟩,⟨(R u1 Z411 1),Z1235,(R u112 Z2255 112),Z3568⟩,⟨Z541,Z1519,(R Z2589 u122 122),Z3825⟩,⟨(R (R Z719 u80 80) u110 110),(R u101 (R u65 Z1698 65) 101),(R u120 Z2888 120),Z3948⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R (R Z2035 u48 48) u56 56),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨Z470,(R (R Z1312 u28 28) u58 58),(R Z2325 u110 110),Z3656⟩,⟨Z560,Z1545,Z2647,Z3872⟩,⟨Z782,(R Z1762 u100 100),(R u57 Z2928 57),Z3970⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,Z1129,(R u121 Z2102 121),Z3408⟩,⟨Z495,Z1384,(R u112 Z2415 112),Z3718⟩,⟨(R (R Z614 u80 80) u92 92),Z1582,(R u37 (R u21 Z2710 21) 37),Z3904⟩,⟨Z920,(R u36 Z1828 36),(R u121 Z3029 121),Z4001⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,(R (R Z1205 u20 20) u56 56),Z2170,Z3465⟩,⟨Z515,(R u85 Z1487 85),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3774⟩,⟨Z660,Z1606,(R u120 Z2794 120),Z3927⟩,⟨Z967,(R u101 Z1896 101),(R Z3129 u63 63),(R Z4029 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u37 Z1907 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,(R u120 Z1217 120),(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨Z520,Z1500,(R u121 Z2516 121),Z3782⟩,⟨(R Z670 u69 69),(R (R Z1654 u92 92) u128 128),Z2804,Z3934⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1049 21),(R u37 Z1972 37),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u65 Z441 65),(R u57 Z1251 57),Z2265,Z3578⟩,⟨Z546,Z1532,Z2610,Z3854⟩,⟨Z724,(R u36 Z1724 36),(R u120 Z2901 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u120 Z2053 120),Z3321⟩,⟨Z475,(R (R Z1337 u92 92) u122 122),Z2348,Z3666⟩,⟨Z576,Z1550,(R u120 Z2674 120),Z3879⟩,⟨Z791,(R u36 Z1774 36),(R u121 Z2938 121),Z3976⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4118,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1157 85),Z2135,Z3432⟩,⟨Z500,(R Z1392 u92 92),Z2421,Z3742⟩,⟨Z621,Z1587,(R u101 (R u85 Z2742 85) 101),Z3913⟩,⟨Z926,(R (R u36 Z1843 36) u44 44),(R u121 Z3040 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z985 u81 81),(R u37 Z1915 37),(R u64 Z3161 64)⟩,⟨⟨(R Z349 u69 69),Z4157,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1221 120),Z2218,Z3521⟩,⟨Z528,Z1511,Z2560,Z3789⟩,⟨Z684,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2838 120),Z3940⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R (R u127 Z3258 127) u128 128)⟩,⟨Z455,(R u121 Z1274 121),(R u37 Z2278 37),Z3613⟩,⟨Z551,Z1538,(R Z2619 u59 59),Z3862⟩,⟨Z766,Z1729,(R (R u120 Z2910 120) u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u57 Z2070 57),Z3327⟩,⟨Z480,Z1341,Z2400,Z3707⟩,⟨(R (R Z590 u28 28) u44 44),Z1554,Z2682,Z3892⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u121 Z2942 121),Z3983⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4125,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),(R Z2142 u58 58),Z3439⟩,⟨Z504,(R u21 Z1452 21),(R u127 Z2427 127),Z3752⟩,⟨Z645,(R u127 Z1592 127),Z2770,Z3919⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),(R (R Z3099 u122 122) u128 128),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4047,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,(R u101 Z1938 101),(R u64 Z3172 64)⟩,⟨(R Z403 u80 80),(R u120 Z1226 120),Z2222,Z3550⟩,⟨Z533,Z1516,(R Z2567 u58 58),Z3818⟩,⟨Z703,(R u37 (R u1 Z1677 1) 37),(R u120 Z2842 120),Z3945⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4069,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),Z2009,(R (R u127 Z3262 127) u128 128)⟩,⟨Z463,Z1305,(R u101 Z2317 101),Z3620⟩,⟨Z557,Z1542,Z2642,Z3868⟩,⟨(R Z775 u80 80),Z1758,(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4093,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1111 85),(R u121 Z2093 121),Z3340⟩,⟨Z489,(R (R Z1365 u28 28) u59 59),(R u112 Z2412 112),Z3713⟩,⟨Z606,Z1570,(R u120 Z2691 120),Z3901⟩,⟨Z903,(R Z1814 u100 100),(R u127 (R u121 Z3026 121) 127),Z3990⟩⟩,⟨⟨⟨Z289,Z4130,Z289,Z289⟩,(R u85 Z1171 85),(R Z2167 u122 122),Z3458⟩,⟨Z510,(R u85 Z1475 85),(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3757⟩,⟨Z654,(R u127 Z1598 127),(R u120 Z2791 120),Z3924⟩,⟨Z956,(R u101 Z1891 101),Z3105,(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u37 Z1959 37),Z3193⟩,⟨(R u1 Z414 1),(R u57 Z1239 57),(R u112 Z2256 112),Z3569⟩,⟨Z542,Z1524,(R Z2591 u122 122),Z3830⟩,⟨(R (R Z720 u80 80) u110 110),(R u101 (R u65 Z1703 65) 101),(R u120 Z2889 120),Z3950⟩⟩,⟨⟨⟨Z113,Z4074,Z113,Z113⟩,(R u21 Z1080 21),(R u120 (R u112 Z2045 112) 120),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64)⟩,⟨Z471,(R (R Z1314 u28 28) u58 58),Z2335,Z3658⟩,⟨Z561,Z1546,Z2649,Z3874⟩,⟨Z783,Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3971⟩⟩,⟨⟨⟨Z175,Z4100,Z175,Z175⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3412⟩,⟨Z496,(R Z1388 u92 92),(R u127 (R u112 Z2416 112) 127),Z3719⟩,⟨(R (R Z616 u80 80) u92 92),(R u127 Z1583 127),(R u37 (R u21 Z2716 21) 37),Z3905⟩,⟨Z922,(R u36 Z1834 36),(R u127 (R u121 Z3036 121) 127),Z4003⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4143,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1213,Z2188,Z3467⟩,⟨Z516,(R u85 Z1488 85),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3775⟩,⟨(R Z665 u69 69),Z1609,(R u120 Z2795 120),Z3929⟩,⟨Z968,(R u101 Z1898 101),(R u127 (R u121 Z3132 121) 127),(R Z4031 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
